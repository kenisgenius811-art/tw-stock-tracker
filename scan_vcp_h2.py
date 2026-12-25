#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
TW-Alpha 台股 VCP 突破優化版回溯掃描與出場策略回測腳本 (scan_vcp_h2.py v2.0)

核心升級（v2.0）：
  1. 優化版 VCP 進場濾網（可透過 --algo opt / orig 切換比較）：
     - Buy Zone 追高上限：收盤價距樞紐價 <= 8%（--max-ext 8.0），避免追高接刀
     - 突破量能強化：量比 >= 2.0x 50日均量（--vol-mult 2.0）
     - 紅 K 強勢收高：收紅 K (close > open) 且收盤位於當日振幅前 40%（(C-L)/(H-L) >= 0.60）
     - 淺底與俐落結構：首波回檔 T1 <= 25%（--max-t1 25.0）、收縮段數 <= 3 段（--max-waves 3）
     - 單日過熱標記：當日全市場同時突破家數 > 10 檔（--max-daily 10）時標記過熱，並另算排除過熱日後績效

  2. 真實逐日 K 線路徑出場回測（Day-by-Day Path-Accurate Backtester）：
     從進場隔日 (i+1) 開始逐根 K 線依序檢查停損 / 停利 / 20MA 跌破順序，
     同一根 K 線同時觸及停損與停利時保守判定「先停損」；跳空開低跌破停損時以實際開盤價成交。
     同步比較四套策略：
       (A) 固定 +20% 停利 / -7% 停損（預設 --tp 20 --sl 7，可自由調整）
       (B) +20% 先停利一半（剩餘保本並沿 20MA 移動停利）/ -7% 停損
       (C) 純 20MA 移動停利 / -7% 停損
       (D) 買進持有至今（Buy & Hold 對照組）
"""

import argparse
import csv
import json
import os
import re
import statistics
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

import requests

TZ_TW = timezone(timedelta(hours=8))
TW_ALL_DATA_PATH = Path("tw_all_data.json")
OUT_CSV = Path("vcp_breakouts_h2.csv")
OUT_MD = Path("vcp_breakouts_h2.md")

YAHOO_CHART_URL = "https://query1.finance.yahoo.com/v8/finance/chart/{symbol}"
TWSE_DAY_ALL_URL = "https://openapi.twse.com.tw/v1/exchangeReport/STOCK_DAY_ALL"
FINMIND_API = "https://api.finmindtrade.com/api/v4/data"

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36"
    ),
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "zh-TW,zh;q=0.9,en;q=0.8",
}

DEFAULT_OPT_PARAMS = {
    "maxFinal": 8.0,
    "decayRatio": 0.75,
    "volMult": 2.0,
    "minDays": 15,
    "stopPct": 7.0,
    "maxExtPct": 8.0,
    "maxT1Depth": 25.0,
    "maxWaves": 3,
    "requireStrongClose": True,
    "minClosePos": 0.60,
}

DEFAULT_ORIG_PARAMS = {
    "maxFinal": 8.0,
    "decayRatio": 0.75,
    "volMult": 1.3,
    "minDays": 15,
    "stopPct": 7.0,
    "maxExtPct": 999.0,
    "maxT1Depth": 999.0,
    "maxWaves": 99,
    "requireStrongClose": False,
    "minClosePos": 0.0,
}


def calc_sma(arr: List[float], period: int) -> List[Optional[float]]:
    out: List[Optional[float]] = [None] * len(arr)
    s = 0.0
    for i, v in enumerate(arr):
        s += v
        if i >= period:
            s -= arr[i - period]
        if i >= period - 1:
            out[i] = s / period
    return out


def find_swings(ohlc: List[dict], pct_threshold: float = 0.025) -> List[Tuple[int, str, float]]:
    if len(ohlc) < 10:
        return []
    swings: List[Tuple[int, str, float]] = []
    mode: Optional[str] = None
    lh_idx, lh = 0, ohlc[0]["high"]
    ll_idx, ll = 0, ohlc[0]["low"]
    for i in range(1, len(ohlc)):
        h, l = ohlc[i]["high"], ohlc[i]["low"]
        if mode is None:
            if h > lh:
                lh_idx, lh = i, h
            if l < ll:
                ll_idx, ll = i, l
            if (lh - ll) / max(ll, 1e-9) >= pct_threshold:
                if lh_idx > ll_idx:
                    swings.append((ll_idx, "L", ll))
                    mode = "up"
                else:
                    swings.append((lh_idx, "H", lh))
                    mode = "down"
        elif mode == "up":
            if h >= lh:
                lh_idx, lh = i, h
            elif (lh - l) / lh >= pct_threshold:
                swings.append((lh_idx, "H", lh))
                ll_idx, ll = i, l
                mode = "down"
        else:
            if l <= ll:
                ll_idx, ll = i, l
            elif (h - ll) / ll >= pct_threshold:
                swings.append((ll_idx, "L", ll))
                lh_idx, lh = i, h
                mode = "up"
    if mode == "up":
        swings.append((lh_idx, "H", lh))
    elif mode == "down":
        swings.append((ll_idx, "L", ll))
    return swings


def analyze_vcp(ohlc: List[dict], params: dict) -> dict:
    """嚴格版／優化版 VCP 判斷核心。"""
    n = len(ohlc)
    if n < 60:
        return {
            "status": "none", "stage2": False, "contractions": [],
            "pivot": None, "stopLoss": None, "volRatio": 1.0,
            "daysSpan": 0, "lastTroughDate": None, "extPct": 0.0,
        }
    closes = [b["close"] for b in ohlc]
    highs = [b["high"] for b in ohlc]
    lows = [b["low"] for b in ohlc]
    vols = [b["volume"] for b in ohlc]

    ma50 = calc_sma(closes, 50)
    ma150 = calc_sma(closes, 150)
    ma200 = calc_sma(closes, 200)
    vma50 = calc_sma(vols, 50)

    last_bar = ohlc[-1]
    last_c = last_bar["close"]
    c50, c150, c200 = ma50[-1], ma150[-1], ma200[-1]
    c200_prev = ma200[-21] if n > 220 else (ma200[199] if n >= 200 else None)
    hi52 = max(highs[-min(n, 252):])
    lo52 = min(lows[-min(n, 252):])

    ck1 = bool(c150 and c200 and last_c > c150 and last_c > c200)
    ck2 = bool(c150 and c200 and c150 > c200)
    ck3 = bool(c200 and c200_prev and c200 > c200_prev)
    ck4 = bool(c50 and last_c > c50)
    ck5 = bool(last_c >= hi52 * 0.75 and last_c >= lo52 * 1.30)
    stage2 = ck1 and ck2 and ck3 and ck4 and ck5

    base_start = max(0, n - 130)
    sub = ohlc[base_start:]
    swings = find_swings(sub, 0.025)
    waves = []
    for i in range(len(swings) - 1):
        ai, at, ap = swings[i]
        bi, bt, bp = swings[i + 1]
        if at == "H" and bt == "L" and ap > 0:
            depth = (ap - bp) / ap * 100.0
            if depth >= 2.0:
                waves.append({
                    "hIdx": base_start + ai, "hPrice": ap,
                    "lIdx": base_start + bi, "lPrice": bp,
                    "depth": round(depth, 1),
                })

    best_seq = []
    for s in range(len(waves)):
        seq = [waves[s]]
        for k in range(s + 1, len(waves)):
            prev_w, cur_w = seq[-1], waves[k]
            if cur_w["depth"] <= prev_w["depth"] * params["decayRatio"] and cur_w["lPrice"] >= prev_w["lPrice"] * 0.985:
                seq.append(cur_w)
        if len(seq) >= 2:
            if len(seq) > len(best_seq) or (len(seq) == len(best_seq) and seq[-1]["lIdx"] > best_seq[-1]["lIdx"]):
                best_seq = seq

    valid_seq = best_seq if (len(best_seq) >= 2 and (n - 1 - best_seq[-1]["lIdx"]) <= 30) else []
    days_span = (n - 1 - valid_seq[0]["hIdx"]) if valid_seq else 0
    first_depth = valid_seq[0]["depth"] if valid_seq else None
    final_depth = valid_seq[-1]["depth"] if valid_seq else None
    pivot = max(valid_seq[-1]["hPrice"], valid_seq[-2]["hPrice"]) if len(valid_seq) >= 2 else None
    last_trough = valid_seq[-1]["lPrice"] if valid_seq else None
    last_trough_date = ohlc[valid_seq[-1]["lIdx"]]["date"] if valid_seq else None

    avg_vol50 = vma50[-1] or (sum(vols[-min(n, 20):]) / min(n, 20))
    vol_ratio = (vols[-1] / avg_vol50) if avg_vol50 > 0 else 1.0
    tight = final_depth is not None and final_depth <= params["maxFinal"]
    span_ok = days_span >= params["minDays"]
    higher_lows = len(valid_seq) >= 2 and all(
        valid_seq[i]["lPrice"] >= valid_seq[i - 1]["lPrice"] * 0.985 for i in range(1, len(valid_seq))
    )

    # 優化條件檢核：T1 首波深度上限、波段數上限、買點追高上限、紅 K 強勢收盤
    t1_ok = first_depth is not None and first_depth <= params.get("maxT1Depth", 999.0)
    waves_ok = 2 <= len(valid_seq) <= params.get("maxWaves", 99)
    ext_pct = ((last_c / pivot - 1.0) * 100.0) if (pivot and pivot > 0) else 0.0
    ext_ok = bool(pivot and last_c >= pivot and ext_pct <= params.get("maxExtPct", 999.0))

    strong_close_ok = True
    if params.get("requireStrongClose", False):
        bar_rng = last_bar["high"] - last_bar["low"]
        close_pos = ((last_c - last_bar["low"]) / bar_rng) if bar_rng > 1e-9 else 1.0
        strong_close_ok = bool(last_c > last_bar["open"] and close_pos >= params.get("minClosePos", 0.60))

    stop_loss = None
    if pivot is not None:
        fixed_stop = pivot * (1.0 - params["stopPct"] / 100.0)
        stop_loss = max(last_trough * 0.992, fixed_stop) if last_trough else fixed_stop

    status = "none"
    if stage2 and waves_ok and tight and span_ok and higher_lows and t1_ok:
        if ext_ok and vol_ratio >= params["volMult"] and strong_close_ok:
            status = "breakout"

    contractions = [f"-{w['depth']:.1f}%" for w in valid_seq]
    return {
        "status": status,
        "stage2": stage2,
        "contractions": contractions,
        "pivot": round(pivot, 2) if pivot is not None else None,
        "stopLoss": round(stop_loss, 2) if stop_loss is not None else None,
        "volRatio": round(vol_ratio, 2),
        "daysSpan": int(days_span),
        "lastTroughDate": last_trough_date,
        "extPct": round(ext_pct, 2),
    }


def simulate_exits(
    ohlc: List[dict],
    ma20: List[Optional[float]],
    entry_idx: int,
    tp_pct: float = 20.0,
    sl_pct: float = 7.0,
) -> dict:
    """
    真實逐日路徑出場回測（從進場隔日 entry_idx + 1 起逐日檢核）：
      - 策略 A (fixed_tp): 固定 +tp_pct% 停利 / -sl_pct% 硬停損
      - 策略 B (half_tp_ma20): 觸及 +tp_pct% 先賣一半，剩餘 50% 上移保本並沿 20MA 移動停利 / -sl_pct% 硬停損
      - 策略 C (ma20_trail): 純 20MA 移動停利（進場滿 3 日起收盤跌破 20MA 出場） / -sl_pct% 硬停損
      - 策略 D (hold): 買進持有至今
    保守原則：若同一根 K 線同時觸及停損與停利，一律判定先觸發停損；跳空開低跌破停損以實際開盤價計。
    """
    n = len(ohlc)
    entry_px = ohlc[entry_idx]["close"]
    latest_px = ohlc[-1]["close"]
    latest_date = ohlc[-1]["date"]

    tp_px = entry_px * (1.0 + tp_pct / 100.0)
    sl_px = entry_px * (1.0 - sl_pct / 100.0)

    # --- 策略 A：固定 +TP / -SL ---
    a_exit_date = latest_date
    a_exit_px = latest_px
    a_reason = "持有中"
    a_days = (n - 1) - entry_idx

    for j in range(entry_idx + 1, n):
        b = ohlc[j]
        if b["open"] <= sl_px:
            a_exit_date, a_exit_px, a_reason, a_days = b["date"], b["open"], "跳空停損", j - entry_idx
            break
        if b["low"] <= sl_px:
            a_exit_date, a_exit_px, a_reason, a_days = b["date"], sl_px, "觸及停損", j - entry_idx
            break
        if b["open"] >= tp_px:
            a_exit_date, a_exit_px, a_reason, a_days = b["date"], b["open"], f"跳空停利(+{tp_pct:.0f}%)", j - entry_idx
            break
        if b["high"] >= tp_px:
            a_exit_date, a_exit_px, a_reason, a_days = b["date"], tp_px, f"停利(+{tp_pct:.0f}%)", j - entry_idx
            break

    a_ret = round((a_exit_px / entry_px - 1.0) * 100.0, 2) if entry_px > 0 else 0.0

    # --- 策略 B：+TP 賣一半 + 剩餘保本沿 20MA 移動停利 / -SL ---
    half_taken = False
    half_ret = 0.0
    rem_ret = round((latest_px / entry_px - 1.0) * 100.0, 2) if entry_px > 0 else 0.0
    b_reason = "持有中"
    b_exit_date = latest_date

    for j in range(entry_idx + 1, n):
        b = ohlc[j]
        if not half_taken:
            if b["open"] <= sl_px:
                rem_ret = round((b["open"] / entry_px - 1.0) * 100.0, 2)
                b_reason, b_exit_date = "全數跳空停損", b["date"]
                break
            if b["low"] <= sl_px:
                rem_ret = -sl_pct
                b_reason, b_exit_date = "全數停損", b["date"]
                break
            if b["open"] >= tp_px or b["high"] >= tp_px:
                fill_tp = b["open"] if b["open"] >= tp_px else tp_px
                half_ret = (fill_tp / entry_px - 1.0) * 100.0
                half_taken = True
                b_reason = "半倉停利＋半倉持有"
        else:
            # 剩餘半倉：保本停損 (entry_px) 或 收盤跌破 20MA
            if b["open"] <= entry_px:
                rem_ret = round((b["open"] / entry_px - 1.0) * 100.0, 2)
                b_reason, b_exit_date = "半倉停利＋半倉保本出", b["date"]
                break
            if b["low"] <= entry_px:
                rem_ret = 0.0
                b_reason, b_exit_date = "半倉停利＋半倉保本出", b["date"]
                break
            if ma20[j] is not None and b["close"] < ma20[j]:
                rem_ret = round((b["close"] / entry_px - 1.0) * 100.0, 2)
                b_reason, b_exit_date = "半倉停利＋半倉破20MA", b["date"]
                break

    b_ret = round((half_ret + rem_ret) / 2.0, 2) if half_taken else round(rem_ret, 2)

    # --- 策略 C：純 20MA 移動停利 / -SL ---
    c_exit_px = latest_px
    c_reason = "持有中"
    c_exit_date = latest_date
    for j in range(entry_idx + 1, n):
        b = ohlc[j]
        if b["open"] <= sl_px:
            c_exit_px, c_reason, c_exit_date = b["open"], "跳空停損", b["date"]
            break
        if b["low"] <= sl_px:
            c_exit_px, c_reason, c_exit_date = sl_px, "觸及停損", b["date"]
            break
        if (j - entry_idx) >= 3 and ma20[j] is not None and b["close"] < ma20[j]:
            c_exit_px, c_reason, c_exit_date = b["close"], "破20MA出場", b["date"]
            break
    c_ret = round((c_exit_px / entry_px - 1.0) * 100.0, 2) if entry_px > 0 else 0.0

    # --- 策略 D：買進持有至今與期間最高 ---
    future_high = max(b["high"] for b in ohlc[entry_idx:]) if entry_idx < n else entry_px
    max_gain = round((future_high / entry_px - 1.0) * 100.0, 2) if entry_px > 0 else 0.0
    cur_gain = round((latest_px / entry_px - 1.0) * 100.0, 2) if entry_px > 0 else 0.0

    return {
        "tpExitDate": a_exit_date,
        "tpExitPrice": round(a_exit_px, 2),
        "tpReason": a_reason,
        "tpHoldDays": int(a_days),
        "tpRetPct": a_ret,
        "halfRetPct": b_ret,
        "halfReason": b_reason,
        "ma20RetPct": c_ret,
        "ma20Reason": c_reason,
        "curGainPct": cur_gain,
        "maxGainPct": max_gain,
    }


def scan_stock_breakouts(
    code: str,
    name: str,
    market: str,
    ohlc: List[dict],
    start_date: str,
    end_date: str,
    min_vol_lots: int = 300,
    cooldown_days: int = 15,
    params: dict = DEFAULT_OPT_PARAMS,
    tp_pct: float = 20.0,
    sl_pct: float = 7.0,
) -> List[dict]:
    """逐日回溯進場點並附帶完整四策略逐日出場模擬。"""
    n = len(ohlc)
    if n < 220:
        return []

    try:
        warmup_date = (datetime.strptime(start_date, "%Y-%m-%d") - timedelta(days=45)).strftime("%Y-%m-%d")
    except Exception:
        warmup_date = start_date

    closes = [b["close"] for b in ohlc]
    highs = [b["high"] for b in ohlc]
    lows = [b["low"] for b in ohlc]
    vols = [b["volume"] for b in ohlc]

    ma20 = calc_sma(closes, 20)
    ma50 = calc_sma(closes, 50)
    ma150 = calc_sma(closes, 150)
    ma200 = calc_sma(closes, 200)
    vma50 = calc_sma(vols, 50)

    hits: List[dict] = []
    seen_bases: Set[Tuple[Optional[float], Optional[str]]] = set()
    last_hit_idx = -9999
    latest_close = closes[-1]

    for i in range(200, n):
        d = ohlc[i]["date"]
        if d < warmup_date:
            continue
        if end_date and d > end_date:
            break

        if min_vol_lots > 0 and vols[i] < min_vol_lots:
            continue

        b = ohlc[i]
        c = b["close"]
        if params.get("requireStrongClose", False):
            if c <= b["open"]:
                continue
            br = b["high"] - b["low"]
            if br > 1e-9 and ((c - b["low"]) / br) < params.get("minClosePos", 0.60):
                continue

        c50, c150, c200 = ma50[i], ma150[i], ma200[i]
        c200_prev = ma200[i - 20] if i >= 220 else ma200[199]
        if not (c50 and c150 and c200 and c200_prev):
            continue
        if not (c > c150 and c > c200 and c150 > c200 and c200 > c200_prev and c > c50):
            continue

        avg_v50 = vma50[i] or (sum(vols[max(0, i - 19):i + 1]) / min(i + 1, 20))
        if avg_v50 <= 0 or (vols[i] / avg_v50) < params["volMult"]:
            continue

        win_lo = max(0, i - 251)
        hi52 = max(highs[win_lo:i + 1])
        lo52 = min(lows[win_lo:i + 1])
        if not (c >= hi52 * 0.75 and c >= lo52 * 1.30):
            continue

        res = analyze_vcp(ohlc[:i + 1], params=params)
        if res["status"] == "breakout":
            base_sig = (res["pivot"], res["lastTroughDate"])
            if base_sig in seen_bases:
                continue
            seen_bases.add(base_sig)
            if d < start_date:
                last_hit_idx = i
                continue
            if i - last_hit_idx < cooldown_days:
                continue
            last_hit_idx = i

            sim = simulate_exits(ohlc, ma20, i, tp_pct=tp_pct, sl_pct=sl_pct)
            hits.append({
                "date": d,
                "code": code,
                "name": name,
                "market": market,
                "entryClose": round(c, 2),
                "pivot": res["pivot"],
                "extPct": res["extPct"],
                "stopLoss": res["stopLoss"],
                "volLots": int(vols[i]),
                "volRatio": res["volRatio"],
                "contractions": "→".join(res["contractions"]),
                "daysSpan": res["daysSpan"],
                "latestClose": round(latest_close, 2),
                **sim,
            })

    return hits


def fetch_yahoo_2y(session: requests.Session, code: str, market_hint: str) -> List[dict]:
    """抓取完整 2 年日 K（不截斷為 260 根），確保 7 月起每日都有充足 MA200 與 52 週回看天數。"""
    suffixes = [".TWO", ".TW"] if market_hint == "TPEx" else [".TW", ".TWO"]
    for suf in suffixes:
        url = YAHOO_CHART_URL.format(symbol=f"{code}{suf}")
        for attempt in range(2):
            try:
                r = session.get(url, params={"range": "2y", "interval": "1d"}, headers=HEADERS, timeout=15)
                if r.status_code == 429:
                    time.sleep(1.2)
                    continue
                if r.status_code != 200:
                    break
                payload = r.json()
                res = (payload.get("chart") or {}).get("result") or []
                if not res:
                    break
                item = res[0]
                ts_list = item.get("timestamp") or []
                quote = ((item.get("indicators") or {}).get("quote") or [{}])[0]
                opens = quote.get("open") or []
                highs = quote.get("high") or []
                lows = quote.get("low") or []
                closes = quote.get("close") or []
                vols = quote.get("volume") or []
                bars: List[dict] = []
                for i, ts in enumerate(ts_list):
                    c = closes[i] if i < len(closes) else None
                    if c is None or c <= 0:
                        continue
                    o = opens[i] if (i < len(opens) and opens[i] is not None) else c
                    h = highs[i] if (i < len(highs) and highs[i] is not None) else max(o, c)
                    l = lows[i] if (i < len(lows) and lows[i] is not None) else min(o, c)
                    v = vols[i] if (i < len(vols) and vols[i] is not None) else 0
                    d_iso = datetime.fromtimestamp(ts, tz=TZ_TW).strftime("%Y-%m-%d")
                    bars.append({
                        "date": d_iso,
                        "open": round(float(o), 2),
                        "high": round(float(h), 2),
                        "low": round(float(l), 2),
                        "close": round(float(c), 2),
                        "volume": int(round(float(v) / 1000.0)),
                    })
                if len(bars) >= 220:
                    return bars
                break
            except Exception:
                if attempt == 0:
                    time.sleep(0.5)
    return []


def load_tw_universe(session: requests.Session) -> List[Tuple[str, str, str, float]]:
    universe: Dict[str, Tuple[str, str, float]] = {}

    if TW_ALL_DATA_PATH.exists():
        try:
            with TW_ALL_DATA_PATH.open("r", encoding="utf-8") as f:
                data = json.load(f)
            stocks = data.get("stocks") or {}
            for code, st in stocks.items():
                if not isinstance(st, dict) or st.get("isEtf"):
                    continue
                if not re.fullmatch(r"[1-9]\d{3}", str(code)):
                    continue
                universe[code] = (
                    str(st.get("name") or code),
                    str(st.get("market") or "TWSE"),
                    float(st.get("turnoverYi") or 0.0),
                )
            if universe:
                print(f"[INFO] 從 tw_all_data.json 載入全上市櫃普通股：{len(universe)} 檔")
        except Exception as exc:
            print(f"[WARN] 讀取 tw_all_data.json 失敗：{exc}")

    if len(universe) < 500:
        try:
            r = session.get(TWSE_DAY_ALL_URL, headers=HEADERS, timeout=20)
            if r.status_code == 200:
                for row in r.json():
                    c = str(row.get("Code", "")).strip()
                    if re.fullmatch(r"[1-9]\d{3}", c):
                        universe.setdefault(c, (str(row.get("Name", c)).strip(), "TWSE", 0.0))
        except Exception as exc:
            print(f"[WARN] TWSE 清單失敗：{exc}")

        try:
            r = session.get(FINMIND_API, params={"dataset": "TaiwanStockInfo"}, headers=HEADERS, timeout=20)
            if r.status_code == 200:
                for row in (r.json().get("data") or []):
                    c = str(row.get("stock_id", "")).strip()
                    t = str(row.get("type", "")).strip().lower()
                    if re.fullmatch(r"[1-9]\d{3}", c) and t in ("twse", "tpex"):
                        mkt = "TPEx" if t == "tpex" else "TWSE"
                        universe.setdefault(c, (str(row.get("stock_name") or c).strip(), mkt, 0.0))
        except Exception as exc:
            print(f"[WARN] FinMind 清單失敗：{exc}")

    items = [(c, v[0], v[1], v[2]) for c, v in universe.items()]
    items.sort(key=lambda x: (-x[3], x[0]))
    return items


def calc_strategy_stats(rows: List[dict], key: str) -> dict:
    if not rows:
        return {
            "n": 0, "winRate": 0.0, "avg": 0.0, "med": 0.0,
            "avgWin": 0.0, "avgLoss": 0.0, "pf": 0.0, "best": 0.0, "worst": 0.0,
        }
    vals = [float(r[key]) for r in rows]
    wins = [v for v in vals if v > 0]
    losses = [v for v in vals if v < 0]
    gross_win = sum(wins)
    gross_loss = abs(sum(losses))
    pf = round(gross_win / gross_loss, 2) if gross_loss > 1e-9 else (99.9 if gross_win > 0 else 0.0)
    return {
        "n": len(vals),
        "winRate": round(len(wins) / len(vals) * 100.0, 1),
        "avg": round(sum(vals) / len(vals), 2),
        "med": round(statistics.median(vals), 2),
        "avgWin": round(sum(wins) / len(wins), 2) if wins else 0.0,
        "avgLoss": round(sum(losses) / len(losses), 2) if losses else 0.0,
        "pf": pf,
        "best": round(max(vals), 2),
        "worst": round(min(vals), 2),
    }


def write_outputs(
    hits: List[dict],
    start_date: str,
    end_date: str,
    scanned: int,
    total: int,
    algo_name: str,
    params: dict,
    tp_pct: float,
    sl_pct: float,
    max_daily: int,
):
    # 計算每日突破家數與過熱標記
    day_counter = Counter(h["date"] for h in hits)
    for h in hits:
        dc = day_counter[h["date"]]
        h["dayCount"] = dc
        h["isOverheatDay"] = bool(max_daily > 0 and dc > max_daily)

    hits.sort(key=lambda x: (x["date"], x["volRatio"]), reverse=True)
    cool_hits = [h for h in hits if not h["isOverheatDay"]]

    # 1. CSV (UTF-8 BOM)
    fieldnames = [
        "進場日期", "代碼", "股票", "市場", "突破價", "樞紐價", "距樞紐%", "建議停損",
        "突破量(張)", "量比(50日)", "收縮序列", "整理天數", "當日突破家數", "過熱日",
        f"TP{tp_pct:.0f}_出場日", f"TP{tp_pct:.0f}_出場價", f"TP{tp_pct:.0f}_原因", f"TP{tp_pct:.0f}_持有天數", f"TP{tp_pct:.0f}_報酬%",
        f"半倉TP{tp_pct:.0f}+20MA_報酬%", "純20MA_報酬%", "最新價", "至今報酬%", "期間最高%",
    ]
    with OUT_CSV.open("w", encoding="utf-8-sig", newline="") as f:
        w = csv.writer(f)
        w.writerow(fieldnames)
        for h in hits:
            w.writerow([
                h["date"], h["code"], h["name"], h["market"],
                h["entryClose"], h["pivot"], h["extPct"], h["stopLoss"],
                h["volLots"], h["volRatio"], h["contractions"], h["daysSpan"],
                h["dayCount"], "是" if h["isOverheatDay"] else "否",
                h["tpExitDate"], h["tpExitPrice"], h["tpReason"], h["tpHoldDays"], h["tpRetPct"],
                h["halfRetPct"], h["ma20RetPct"], h["latestClose"], h["curGainPct"], h["maxGainPct"],
            ])

    # 2. Markdown Report + Strategy Comparison
    now_str = datetime.now(TZ_TW).strftime("%Y-%m-%d %H:%M:%S")
    algo_desc = (
        f"優化版 (量比≥{params['volMult']}x / 距樞紐≤{params['maxExtPct']}% / 紅K收前40% / T1≤{params['maxT1Depth']}% / ≤{params['maxWaves']}段)"
        if algo_name == "opt"
        else f"原版 (量比≥{params['volMult']}x / 末段≤{params['maxFinal']}%)"
    )

    lines = [
        f"# 🔥 台股 VCP 突破回溯與 +{tp_pct:.0f}% 停利回測報告（{start_date} ～ {end_date}）",
        "",
        f"- 掃描時間：{now_str} (CST) ｜ 成功抓取 `{scanned}/{total}` 檔完整 2 年日 K",
        f"- 進場演算法：`{algo_desc}`",
        f"- 符合筆數：全體 **{len(hits)} 筆**（{len(set(h['code'] for h in hits))} 檔獨立個股） ｜ 排除單日過熱（>{max_daily}檔）後 **{len(cool_hits)} 筆**",
        f"- 出場回測規則：進場隔日起逐日檢核，同日觸及停利/停損時保守判定先停損，跳空開低以開盤價成交。",
        "",
        "## 1. 四套出場策略績效總表（全體訊號）",
        "",
        "| 出場策略 | 筆數 | 勝率 | 平均報酬 | 中位數 | 平均獲利 | 平均虧損 | 獲利因子 PF | 最佳 / 最差 |",
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]

    strat_defs = [
        (f"🎯 固定 +{tp_pct:.0f}% 停利 / -{sl_pct:.0f}% 停損", "tpRetPct"),
        (f"⚖️ +{tp_pct:.0f}% 賣半倉＋剩餘破20MA / -{sl_pct:.0f}% 停損", "halfRetPct"),
        (f"📈 純破 20MA 移動停利 / -{sl_pct:.0f}% 停損", "ma20RetPct"),
        ("🪨 買進持有至今（Buy & Hold）", "curGainPct"),
    ]
    for label, key in strat_defs:
        st = calc_strategy_stats(hits, key)
        lines.append(
            f"| {label} | {st['n']} | {st['winRate']:.1f}% | **{st['avg']:+.2f}%** | {st['med']:+.2f}% | "
            f"{st['avgWin']:+.1f}% | {st['avgLoss']:+.1f}% | **{st['pf']:.2f}** | {st['best']:+.1f}% / {st['worst']:+.1f}% |"
        )

    if max_daily > 0 and len(cool_hits) != len(hits):
        lines.extend([
            "",
            f"## 2. 排除「單日過熱日（>{max_daily} 檔）」後績效（共 {len(cool_hits)} 筆）",
            "",
            "| 出場策略 | 筆數 | 勝率 | 平均報酬 | 中位數 | 平均獲利 | 平均虧損 | 獲利因子 PF | 最佳 / 最差 |",
            "| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
        ])
        for label, key in strat_defs:
            st = calc_strategy_stats(cool_hits, key)
            lines.append(
                f"| {label} | {st['n']} | {st['winRate']:.1f}% | **{st['avg']:+.2f}%** | {st['med']:+.2f}% | "
                f"{st['avgWin']:+.1f}% | {st['avgLoss']:+.1f}% | **{st['pf']:.2f}** | {st['best']:+.1f}% / {st['worst']:+.1f}% |"
            )

    # 固定 +TP 停利出場原因拆解
    reason_cnt = Counter(h["tpReason"] for h in hits)
    lines.extend([
        "",
        f"## 3. 固定 +{tp_pct:.0f}% 停利 / -{sl_pct:.0f}% 停損：各月份表現與出場分佈",
        "",
        "- 出場原因統計：" + " ｜ ".join(f"`{k}`: **{v} 筆**" for k, v in reason_cnt.most_common()),
        "",
        "| 進場月份 | 筆數 | TP勝率 | TP平均報酬 | 半倉+20MA均報酬 | 買進持有均報酬 | 達標停利筆數 |",
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    months = sorted({h["date"][:7] for h in hits})
    for m in months:
        sub = [h for h in hits if h["date"].startswith(m)]
        st_a = calc_strategy_stats(sub, "tpRetPct")
        st_b = calc_strategy_stats(sub, "halfRetPct")
        st_d = calc_strategy_stats(sub, "curGainPct")
        tp_hits = sum(1 for h in sub if "停利" in h["tpReason"])
        lines.append(
            f"| {m} | {len(sub)} | {st_a['winRate']:.1f}% | **{st_a['avg']:+.2f}%** | "
            f"{st_b['avg']:+.2f}% | {st_d['avg']:+.2f}% | {tp_hits} ({tp_hits / len(sub) * 100:.0f}%) |"
        )

    lines.extend([
        "",
        "## 4. 完整個股進場與出場明細",
        "",
        f"| 進場日期 | 代碼 | 股票 | 市場 | 突破價 | 距樞紐 | 量比 | 收縮序列 | TP{tp_pct:.0f}出場日 | TP{tp_pct:.0f}原因 | TP{tp_pct:.0f}報酬 | 半倉20MA | 至今報酬 | 期間最高 |",
        "| :--- | :--- | :--- | :--- | ---: | ---: | ---: | :--- | :--- | :--- | ---: | ---: | ---: | ---: |",
    ])
    for h in hits:
        ov_mark = "⚠️" if h["isOverheatDay"] else ""
        lines.append(
            f"| {h['date']}{ov_mark} | {h['code']} | {h['name']} | {h['market']} | "
            f"{h['entryClose']:.2f} | +{h['extPct']:.1f}% | {h['volRatio']:.2f}x | {h['contractions']} | "
            f"{h['tpExitDate']} | {h['tpReason']} | {h['tpRetPct']:+.1f}% | {h['halfRetPct']:+.1f}% | "
            f"{h['curGainPct']:+.1f}% | {h['maxGainPct']:+.1f}% |"
        )
    if not hits:
        lines.append("| — | — | 本區間無符合條件之標的 | — | — | — | — | — | — | — | — | — | — | — |")

    md_text = "\n".join(lines) + "\n"
    OUT_MD.write_text(md_text, encoding="utf-8")

    summary_path = os.environ.get("GITHUB_STEP_SUMMARY", "").strip()
    if summary_path:
        try:
            with open(summary_path, "a", encoding="utf-8") as sf:
                sf.write(md_text)
        except Exception as exc:
            print(f"[WARN] 寫入 GITHUB_STEP_SUMMARY 失敗：{exc}")

    st_tp = calc_strategy_stats(hits, "tpRetPct")
    print(
        f"[DONE] 輸出完成：{OUT_CSV} / {OUT_MD} | 共 {len(hits)} 筆 | "
        f"TP+{tp_pct:.0f}%/SL-{sl_pct:.0f}% 勝率={st_tp['winRate']}% 均報酬={st_tp['avg']:+.2f}% PF={st_tp['pf']}"
    )


def main():
    now_tw = datetime.now(TZ_TW)
    parser = argparse.ArgumentParser(description="台股 VCP 突破優化版歷史回測與出場模擬器")
    parser.add_argument("--algo", choices=["opt", "orig"], default="opt", help="演算法版本：opt(優化版) / orig(原版)")
    parser.add_argument("--start", default=f"{now_tw.year}-07-01", help="起算日期 YYYY-MM-DD")
    parser.add_argument("--end", default=now_tw.strftime("%Y-%m-%d"), help="結束日期 YYYY-MM-DD")
    parser.add_argument("--tp", type=float, default=20.0, help="固定停利百分比（預設 20.0）")
    parser.add_argument("--sl", type=float, default=7.0, help="硬停損百分比（預設 7.0）")
    parser.add_argument("--vol-mult", type=float, default=None, help="覆寫量比門檻（優化版預設 2.0，原版 1.3）")
    parser.add_argument("--max-ext", type=float, default=None, help="覆寫距樞紐買點上限%（優化版預設 8.0）")
    parser.add_argument("--max-t1", type=float, default=None, help="覆寫首波深度 T1 上限%（優化版預設 25.0）")
    parser.add_argument("--max-waves", type=int, default=None, help="覆寫收縮波段數上限（優化版預設 3）")
    parser.add_argument("--max-daily", type=int, default=10, help="單日過熱警戒家數門檻（預設 10，設 0 不標記）")
    parser.add_argument("--min-vol", type=int, default=300, help="突破日最低成交張數（預設 300）")
    parser.add_argument("--cooldown", type=int, default=15, help="同股冷卻交易日（預設 15）")
    parser.add_argument("--limit", type=int, default=0, help="限制掃描檔數（0=全市場）")
    parser.add_argument("--workers", type=int, default=8, help="並行執行緒數（預設 8）")
    args = parser.parse_args()

    params = dict(DEFAULT_OPT_PARAMS if args.algo == "opt" else DEFAULT_ORIG_PARAMS)
    if args.vol_mult is not None:
        params["volMult"] = args.vol_mult
    if args.max_ext is not None:
        params["maxExtPct"] = args.max_ext
    if args.max_t1 is not None:
        params["maxT1Depth"] = args.max_t1
    if args.max_waves is not None:
        params["maxWaves"] = args.max_waves
    params["stopPct"] = args.sl

    session = requests.Session()
    universe = load_tw_universe(session)
    if args.limit > 0:
        universe = universe[:args.limit]

    print(
        f"[START] 模式={args.algo} | 掃描 {len(universe)} 檔 | 區間 {args.start}~{args.end} | "
        f"TP=+{args.tp}% SL=-{args.sl}% | volMult={params['volMult']}x maxExt={params['maxExtPct']}%"
    )

    all_hits: List[dict] = []
    scanned_ok = 0

    def worker(item: Tuple[str, str, str, float]):
        code, name, mkt, _ = item
        bars = fetch_yahoo_2y(session, code, mkt)
        if not bars:
            return False, []
        hits = scan_stock_breakouts(
            code, name, mkt, bars,
            start_date=args.start,
            end_date=args.end,
            min_vol_lots=args.min_vol,
            cooldown_days=args.cooldown,
            params=params,
            tp_pct=args.tp,
            sl_pct=args.sl,
        )
        return True, hits

    with ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(worker, it) for it in universe]
        done = 0
        for fut in as_completed(futs):
            ok, hits = fut.result()
            if ok:
                scanned_ok += 1
            if hits:
                all_hits.extend(hits)
            done += 1
            if done % 150 == 0 or done == len(universe):
                print(f"[PROGRESS] {done}/{len(universe)} (成功K線={scanned_ok}, 累計命中={len(all_hits)})")

    write_outputs(
        all_hits, args.start, args.end, scanned_ok, len(universe),
        args.algo, params, args.tp, args.sl, args.max_daily,
    )


if __name__ == "__main__":
    main()
