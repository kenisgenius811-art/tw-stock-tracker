#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
TW-Alpha 台股 VCP 突破 v3.0 SEPA 精選優化版回溯與三代演算法對決回測腳本 (scan_vcp_h2.py)

v3.0 核心升級（跑一次自動產出三代演算法正面對決 + 停利敏感度測試）：
  1. 新增三道正統 SEPA 關鍵濾網（零未來函數 / Zero Look-Ahead Bias）：
     - 大盤多空開關：先抓加權指數 (^TWII，備援 0050.TW) 2 年日 K，僅在「大盤收盤 >= 20MA」時允許新突破進場，避開系統性派發
     - 跨市場當日 RS 相對強度 >= 80：於每個交易日即時計算全上市櫃 IBD 加權相對強度百分位 (1~99)，剔除牛皮股與弱勢股
     - 右側整理量縮窒息 (Volume Dry-Up)：突破前 4 日均量 <= 50 日均量 × 0.95，確保洗盤乾淨後再放量突破

  2. 一鍵同場對決三代演算法（同一份日 K 記憶體內並行回測）：
     - [原版 Orig]      ：現行 App 預設 (量比≥1.3x / 無追高上限 / 無量縮 / 無 RS / 無大盤濾網)
     - [技術優化 v2.0]  ：量比≥2.0x ＋ 距樞紐≤8% ＋ 紅K收前40% ＋ T1≤25% ＋ ≤3段
     - [SEPA 精選 v3.0] ：v2.0 全部條件 ＋ 右側量縮窒息 ＋ RS≥80 ＋ 大盤站上月線

  3. 逐日路徑出場模擬（四策略＋停利敏感度測試）：
     - 固定 +20% 停利 / -7% 硬停損（同日觸及保守先判停損，跳空開低以開盤價成交）
     - +20% 賣半倉＋剩餘保本沿 20MA 移動停利 / -7% 硬停損
     - 純 20MA 移動停利 / -7% 硬停損
     - 買進持有至今 (Buy & Hold)
     - 額外加測 SEPA 精選版在 +15% / +20% / +25% / +30% 四種固定停利門檻下的勝率與獲利因子 (PF)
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
from urllib.parse import quote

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

PRESET_ORIG = {
    "name": "原版 VCP (v1.0)",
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
    "requireDryUp": False,
    "maxDryUpRatio": 99.0,
    "minRsRank": 0,
    "requireMarketBull": False,
}

PRESET_OPT = {
    "name": "技術優化版 (v2.0)",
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
    "requireDryUp": False,
    "maxDryUpRatio": 99.0,
    "minRsRank": 0,
    "requireMarketBull": False,
}

PRESET_SEPA = {
    "name": "SEPA 精選版 (v3.0)",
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
    "requireDryUp": True,
    "maxDryUpRatio": 0.95,
    "minRsRank": 80,
    "requireMarketBull": True,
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
    """VCP 判斷核心（支援原版 / v2.0 技術優化 / v3.0 SEPA 精選）。"""
    n = len(ohlc)
    if n < 60:
        return {
            "status": "none", "stage2": False, "contractions": [],
            "pivot": None, "stopLoss": None, "volRatio": 1.0,
            "dryUpRatio": 1.0, "daysSpan": 0, "lastTroughDate": None, "extPct": 0.0,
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

    # 右側整理量縮比：突破前 4 個交易日均量 / 50 日均量
    rec_slice = vols[-5:-1] if n >= 6 else vols[-1:]
    recent_vol = sum(rec_slice) / max(1, len(rec_slice))
    dry_up_ratio = (recent_vol / avg_vol50) if avg_vol50 > 0 else 1.0
    dry_up_ok = (not params.get("requireDryUp", False)) or (dry_up_ratio <= params.get("maxDryUpRatio", 0.95))

    tight = final_depth is not None and final_depth <= params["maxFinal"]
    span_ok = days_span >= params["minDays"]
    higher_lows = len(valid_seq) >= 2 and all(
        valid_seq[i]["lPrice"] >= valid_seq[i - 1]["lPrice"] * 0.985 for i in range(1, len(valid_seq))
    )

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
    if stage2 and waves_ok and tight and span_ok and higher_lows and t1_ok and dry_up_ok:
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
        "dryUpRatio": round(dry_up_ratio, 2),
        "daysSpan": int(days_span),
        "lastTroughDate": last_trough_date,
        "extPct": round(ext_pct, 2),
    }


def compute_cross_sectional_rs(
    bars_map: Dict[str, Tuple[str, str, List[dict]]],
    warmup_date: str,
    end_date: str,
) -> Dict[str, Dict[str, int]]:
    """
    計算每日無未來函數的跨市場 IBD 加權 RS 相對強度百分位 (1~99)。
    公式：0.40 * 3M報酬 + 0.20 * 6M報酬 + 0.20 * 9M報酬 + 0.20 * 12M報酬（不足區間自動依權重歸一化）。
    回傳：{code: {date: rs_rank_1_to_99}}
    """
    date_scores: Dict[str, List[Tuple[float, str]]] = {}

    for code, (_, _, bars) in bars_map.items():
        n = len(bars)
        if n < 80:
            continue
        closes = [b["close"] for b in bars]
        for i in range(63, n):
            d = bars[i]["date"]
            if d < warmup_date:
                continue
            if end_date and d > end_date:
                break
            c = closes[i]
            if c <= 0:
                continue
            w_sum = 0.0
            r_sum = 0.0
            for lookback, w in ((63, 0.40), (126, 0.20), (189, 0.20), (252, 0.20)):
                if i >= lookback and closes[i - lookback] > 0:
                    r_sum += (c / closes[i - lookback] - 1.0) * w
                    w_sum += w
            if w_sum > 0:
                date_scores.setdefault(d, []).append((r_sum / w_sum, code))

    rs_by_code: Dict[str, Dict[str, int]] = {}
    for d, items in date_scores.items():
        m = len(items)
        if m == 0:
            continue
        items.sort(key=lambda x: x[0])
        denom = max(1, m - 1)
        for rank_idx, (_, code) in enumerate(items):
            pct = 1 + int(round(rank_idx / denom * 98.0))
            rs_by_code.setdefault(code, {})[d] = pct

    return rs_by_code


def build_market_regime(taiex_bars: List[dict]) -> Dict[str, dict]:
    """
    計算台股加權指數每日多空濾網：
      bull = (收盤 >= 20MA)
    """
    if len(taiex_bars) < 25:
        return {}
    closes = [b["close"] for b in taiex_bars]
    ma20 = calc_sma(closes, 20)
    ma50 = calc_sma(closes, 50)
    regime: Dict[str, dict] = {}
    for i, b in enumerate(taiex_bars):
        m20 = ma20[i]
        m50 = ma50[i]
        bull = True if m20 is None else bool(b["close"] >= m20)
        regime[b["date"]] = {
            "close": b["close"],
            "ma20": round(m20, 1) if m20 is not None else None,
            "ma50": round(m50, 1) if m50 is not None else None,
            "bull": bull,
        }
    return regime


def simulate_fixed_tp_sl(ohlc: List[dict], entry_idx: int, tp_pct: float, sl_pct: float) -> Tuple[str, float, str, int, float]:
    """逐日模擬固定 +TP% 停利 / -SL% 停損（同日保守先判停損，跳空開低以開盤價計）。"""
    n = len(ohlc)
    entry_px = ohlc[entry_idx]["close"]
    tp_px = entry_px * (1.0 + tp_pct / 100.0)
    sl_px = entry_px * (1.0 - sl_pct / 100.0)

    exit_date = ohlc[-1]["date"]
    exit_px = ohlc[-1]["close"]
    reason = "持有中"
    hold_days = (n - 1) - entry_idx

    for j in range(entry_idx + 1, n):
        b = ohlc[j]
        if b["open"] <= sl_px:
            exit_date, exit_px, reason, hold_days = b["date"], b["open"], "跳空停損", j - entry_idx
            break
        if b["low"] <= sl_px:
            exit_date, exit_px, reason, hold_days = b["date"], sl_px, "觸及停損", j - entry_idx
            break
        if b["open"] >= tp_px:
            exit_date, exit_px, reason, hold_days = b["date"], b["open"], f"跳空停利(+{tp_pct:.0f}%)", j - entry_idx
            break
        if b["high"] >= tp_px:
            exit_date, exit_px, reason, hold_days = b["date"], tp_px, f"停利(+{tp_pct:.0f}%)", j - entry_idx
            break

    ret_pct = round((exit_px / entry_px - 1.0) * 100.0, 2) if entry_px > 0 else 0.0
    return exit_date, round(exit_px, 2), reason, int(hold_days), ret_pct


def simulate_exits(
    ohlc: List[dict],
    ma20: List[Optional[float]],
    entry_idx: int,
    tp_pct: float = 20.0,
    sl_pct: float = 7.0,
) -> dict:
    """
    真實逐日路徑出場回測：
      - 策略 A: 固定 +tp_pct% 停利 / -sl_pct% 停損（另計算 +15% / +20% / +25% / +30% 敏感度）
      - 策略 B: +tp_pct% 賣半倉＋剩餘保本沿 20MA 移動停利 / -sl_pct% 停損
      - 策略 C: 純 20MA 移動停利（進場滿 3 日起收盤跌破 20MA 出場）/ -sl_pct% 停損
      - 策略 D: 買進持有至今
    """
    n = len(ohlc)
    entry_px = ohlc[entry_idx]["close"]
    latest_px = ohlc[-1]["close"]

    tp_px = entry_px * (1.0 + tp_pct / 100.0)
    sl_px = entry_px * (1.0 - sl_pct / 100.0)

    a_exit_date, a_exit_px, a_reason, a_days, a_ret = simulate_fixed_tp_sl(ohlc, entry_idx, tp_pct, sl_pct)
    _, _, _, _, ret_tp15 = simulate_fixed_tp_sl(ohlc, entry_idx, 15.0, sl_pct)
    _, _, _, _, ret_tp20 = simulate_fixed_tp_sl(ohlc, entry_idx, 20.0, sl_pct)
    _, _, _, _, ret_tp25 = simulate_fixed_tp_sl(ohlc, entry_idx, 25.0, sl_pct)
    _, _, _, _, ret_tp30 = simulate_fixed_tp_sl(ohlc, entry_idx, 30.0, sl_pct)

    # 策略 B：+TP 賣半倉 + 剩餘保本沿 20MA
    half_taken = False
    half_ret = 0.0
    rem_ret = round((latest_px / entry_px - 1.0) * 100.0, 2) if entry_px > 0 else 0.0
    b_reason = "持有中"
    for j in range(entry_idx + 1, n):
        b = ohlc[j]
        if not half_taken:
            if b["open"] <= sl_px:
                rem_ret = round((b["open"] / entry_px - 1.0) * 100.0, 2)
                b_reason = "全數跳空停損"
                break
            if b["low"] <= sl_px:
                rem_ret = -sl_pct
                b_reason = "全數停損"
                break
            if b["open"] >= tp_px or b["high"] >= tp_px:
                fill_tp = b["open"] if b["open"] >= tp_px else tp_px
                half_ret = (fill_tp / entry_px - 1.0) * 100.0
                half_taken = True
                b_reason = "半倉停利＋半倉持有"
        else:
            if b["open"] <= entry_px:
                rem_ret = round((b["open"] / entry_px - 1.0) * 100.0, 2)
                b_reason = "半倉停利＋半倉保本出"
                break
            if b["low"] <= entry_px:
                rem_ret = 0.0
                b_reason = "半倉停利＋半倉保本出"
                break
            if ma20[j] is not None and b["close"] < ma20[j]:
                rem_ret = round((b["close"] / entry_px - 1.0) * 100.0, 2)
                b_reason = "半倉停利＋半倉破20MA"
                break
    b_ret = round((half_ret + rem_ret) / 2.0, 2) if half_taken else round(rem_ret, 2)

    # 策略 C：純 20MA 移動停利 / -SL
    c_exit_px = latest_px
    c_reason = "持有中"
    for j in range(entry_idx + 1, n):
        b = ohlc[j]
        if b["open"] <= sl_px:
            c_exit_px, c_reason = b["open"], "跳空停損"
            break
        if b["low"] <= sl_px:
            c_exit_px, c_reason = sl_px, "觸及停損"
            break
        if (j - entry_idx) >= 3 and ma20[j] is not None and b["close"] < ma20[j]:
            c_exit_px, c_reason = b["close"], "破20MA出場"
            break
    c_ret = round((c_exit_px / entry_px - 1.0) * 100.0, 2) if entry_px > 0 else 0.0

    # 策略 D：買進持有至今與期間最高
    future_high = max(b["high"] for b in ohlc[entry_idx:]) if entry_idx < n else entry_px
    max_gain = round((future_high / entry_px - 1.0) * 100.0, 2) if entry_px > 0 else 0.0
    cur_gain = round((latest_px / entry_px - 1.0) * 100.0, 2) if entry_px > 0 else 0.0

    return {
        "tpExitDate": a_exit_date,
        "tpExitPrice": a_exit_px,
        "tpReason": a_reason,
        "tpHoldDays": a_days,
        "tpRetPct": a_ret,
        "tp15RetPct": ret_tp15,
        "tp20RetPct": ret_tp20,
        "tp25RetPct": ret_tp25,
        "tp30RetPct": ret_tp30,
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
    min_vol_lots: int,
    cooldown_days: int,
    params: dict,
    tp_pct: float,
    sl_pct: float,
    rs_map: Optional[Dict[str, int]] = None,
    market_regime: Optional[Dict[str, dict]] = None,
) -> List[dict]:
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

    min_rs = int(params.get("minRsRank", 0))
    req_mkt_bull = bool(params.get("requireMarketBull", False))
    req_dry_up = bool(params.get("requireDryUp", False))
    max_dry_up = float(params.get("maxDryUpRatio", 0.95))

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

        # 預篩 1：大盤多頭濾網（僅限制 start_date 後正式進場，不阻擋預熱期底部去重）
        mkt_info = market_regime.get(d) if market_regime else None
        mkt_bull = True if mkt_info is None else bool(mkt_info["bull"])
        if req_mkt_bull and d >= start_date and not mkt_bull:
            continue

        # 預篩 2：當日 RS 相對強度
        rs_val = rs_map.get(d, 50) if rs_map else 50
        if min_rs > 0 and d >= start_date and rs_val < min_rs:
            continue

        # 預篩 3：強勢紅 K 收高
        b = ohlc[i]
        c = b["close"]
        if params.get("requireStrongClose", False):
            if c <= b["open"]:
                continue
            br = b["high"] - b["low"]
            if br > 1e-9 and ((c - b["low"]) / br) < params.get("minClosePos", 0.60):
                continue

        # 預篩 4：Stage 2 五條件 + 突破量比 + 右側量縮
        c50, c150, c200 = ma50[i], ma150[i], ma200[i]
        c200_prev = ma200[i - 20] if i >= 220 else ma200[199]
        if not (c50 and c150 and c200 and c200_prev):
            continue
        if not (c > c150 and c > c200 and c150 > c200 and c200 > c200_prev and c > c50):
            continue

        avg_v50 = vma50[i] or (sum(vols[max(0, i - 19):i + 1]) / min(i + 1, 20))
        if avg_v50 <= 0 or (vols[i] / avg_v50) < params["volMult"]:
            continue

        if req_dry_up:
            rec_slice = vols[max(0, i - 4):i]
            rec_v = sum(rec_slice) / max(1, len(rec_slice))
            if (rec_v / avg_v50) > max_dry_up:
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
                "dryUpRatio": res["dryUpRatio"],
                "rsRank": int(rs_val),
                "mktBull": mkt_bull,
                "contractions": "→".join(res["contractions"]),
                "daysSpan": res["daysSpan"],
                "latestClose": round(latest_close, 2),
                **sim,
            })

    return hits


def fetch_yahoo_symbol_2y(session: requests.Session, symbol: str, divide_lots: bool = True) -> List[dict]:
    url = YAHOO_CHART_URL.format(symbol=quote(symbol, safe=""))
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
            quote_d = ((item.get("indicators") or {}).get("quote") or [{}])[0]
            opens = quote_d.get("open") or []
            highs = quote_d.get("high") or []
            lows = quote_d.get("low") or []
            closes = quote_d.get("close") or []
            vols = quote_d.get("volume") or []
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
                    "volume": int(round(float(v) / 1000.0)) if divide_lots else int(round(float(v))),
                })
            if len(bars) >= 60:
                return bars
            break
        except Exception:
            if attempt == 0:
                time.sleep(0.5)
    return []


def fetch_yahoo_2y(session: requests.Session, code: str, market_hint: str) -> List[dict]:
    suffixes = [".TWO", ".TW"] if market_hint == "TPEx" else [".TW", ".TWO"]
    for suf in suffixes:
        bars = fetch_yahoo_symbol_2y(session, f"{code}{suf}", divide_lots=True)
        if len(bars) >= 220:
            return bars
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


def annotate_overheat(hits: List[dict], max_daily: int) -> List[dict]:
    day_counter = Counter(h["date"] for h in hits)
    for h in hits:
        dc = day_counter[h["date"]]
        h["dayCount"] = dc
        h["isOverheatDay"] = bool(max_daily > 0 and dc > max_daily)
    hits.sort(key=lambda x: (x["date"], x["volRatio"]), reverse=True)
    return hits


def write_outputs(
    results_by_mode: Dict[str, List[dict]],
    primary_mode: str,
    start_date: str,
    end_date: str,
    scanned: int,
    total: int,
    tp_pct: float,
    sl_pct: float,
    max_daily: int,
    taiex_label: str,
    market_regime: Dict[str, dict],
):
    for m_key in results_by_mode:
        annotate_overheat(results_by_mode[m_key], max_daily)

    primary_hits = results_by_mode[primary_mode]
    cool_hits = [h for h in primary_hits if not h["isOverheatDay"]]

    mkt_days = [v for d, v in market_regime.items() if start_date <= d <= end_date]
    bull_days = sum(1 for v in mkt_days if v["bull"])
    bear_days = len(mkt_days) - bull_days

    # 1. CSV (UTF-8 BOM)
    fieldnames = [
        "進場日期", "代碼", "股票", "市場", "突破價", "樞紐價", "距樞紐%", "建議停損",
        "突破量(張)", "量比(50日)", "前4日量縮比", "RS強度", "收縮序列", "整理天數",
        "當日突破家數", "過熱日",
        f"TP{tp_pct:.0f}_出場日", f"TP{tp_pct:.0f}_出場價", f"TP{tp_pct:.0f}_原因", f"TP{tp_pct:.0f}_持有天數", f"TP{tp_pct:.0f}_報酬%",
        f"半倉TP{tp_pct:.0f}+20MA_報酬%", "純20MA_報酬%", "最新價", "至今報酬%", "期間最高%",
    ]
    with OUT_CSV.open("w", encoding="utf-8-sig", newline="") as f:
        w = csv.writer(f)
        w.writerow(fieldnames)
        for h in primary_hits:
            w.writerow([
                h["date"], h["code"], h["name"], h["market"],
                h["entryClose"], h["pivot"], h["extPct"], h["stopLoss"],
                h["volLots"], h["volRatio"], h["dryUpRatio"], h["rsRank"],
                h["contractions"], h["daysSpan"],
                h["dayCount"], "是" if h["isOverheatDay"] else "否",
                h["tpExitDate"], h["tpExitPrice"], h["tpReason"], h["tpHoldDays"], h["tpRetPct"],
                h["halfRetPct"], h["ma20RetPct"], h["latestClose"], h["curGainPct"], h["maxGainPct"],
            ])

    # 2. Markdown 綜合對決報告
    now_str = datetime.now(TZ_TW).strftime("%Y-%m-%d %H:%M:%S")
    mode_titles = {
        "orig": "① 原版 VCP (v1.0)",
        "opt": "② 技術優化版 (v2.0)",
        "sepa": "③ SEPA 精選版 (v3.0)",
    }

    lines = [
        f"# 🏆 台股 VCP 三代演算法優化對決與 +{tp_pct:.0f}% 停利回測報告（{start_date} ～ {end_date}）",
        "",
        f"- 掃描時間：{now_str} (CST) ｜ 成功抓取 `{scanned}/{total}` 檔完整 2 年日 K",
        f"- 大盤多空濾網基準：`{taiex_label}`（區間內站上 20MA 共 **{bull_days} 天**，跌破 20MA 暫停進場共 **{bear_days} 天**）",
        f"- 出場回測規則：固定 `+{tp_pct:.0f}%` 停利 ／ `-{sl_pct:.0f}%` 硬停損；同日觸及保守先判停損，跳空開低以實際開盤價計。",
        "",
        f"## 1. 三代演算法正面對決（固定 +{tp_pct:.0f}% 停利 / -{sl_pct:.0f}% 停損）",
        "",
        "| 演算法版本 | 訊號筆數 | 獨立檔數 | 勝率 | 平均報酬 | 中位數 | 獲利因子 PF | 買進持有均報酬 | 期間最高≥20% |",
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for m_key in ("orig", "opt", "sepa"):
        rows = results_by_mode[m_key]
        st_tp = calc_strategy_stats(rows, "tpRetPct")
        st_bh = calc_strategy_stats(rows, "curGainPct")
        hit20 = (sum(1 for r in rows if r["maxGainPct"] >= 20.0) / len(rows) * 100.0) if rows else 0.0
        uniq = len(set(r["code"] for r in rows))
        lines.append(
            f"| **{mode_titles[m_key]}** | {len(rows)} | {uniq} | **{st_tp['winRate']:.1f}%** | "
            f"**{st_tp['avg']:+.2f}%** | {st_tp['med']:+.2f}% | **{st_tp['pf']:.2f}** | "
            f"{st_bh['avg']:+.2f}% | {hit20:.1f}% |"
        )

    if max_daily > 0 and len(cool_hits) != len(primary_hits):
        st_c = calc_strategy_stats(cool_hits, "tpRetPct")
        st_cbh = calc_strategy_stats(cool_hits, "curGainPct")
        hit20_c = (sum(1 for r in cool_hits if r["maxGainPct"] >= 20.0) / len(cool_hits) * 100.0) if cool_hits else 0.0
        lines.append(
            f"| ⭐ **{mode_titles[primary_mode]}（排除過熱>{max_daily}檔日）** | {len(cool_hits)} | "
            f"{len(set(r['code'] for r in cool_hits))} | **{st_c['winRate']:.1f}%** | "
            f"**{st_c['avg']:+.2f}%** | {st_c['med']:+.2f}% | **{st_c['pf']:.2f}** | "
            f"{st_cbh['avg']:+.2f}% | {hit20_c:.1f}% |"
        )

    lines.extend([
        "",
        f"## 2. {mode_titles[primary_mode]}：四套出場策略比較（全體 {len(primary_hits)} 筆）",
        "",
        "| 出場策略 | 筆數 | 勝率 | 平均報酬 | 中位數 | 平均獲利 | 平均虧損 | 獲利因子 PF | 最佳 / 最差 |",
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    strat_defs = [
        (f"🎯 固定 +{tp_pct:.0f}% 停利 / -{sl_pct:.0f}% 停損", "tpRetPct"),
        (f"⚖️ +{tp_pct:.0f}% 賣半倉＋剩餘破20MA / -{sl_pct:.0f}% 停損", "halfRetPct"),
        (f"📈 純破 20MA 移動停利 / -{sl_pct:.0f}% 停損", "ma20RetPct"),
        ("🪨 買進持有至今（Buy & Hold）", "curGainPct"),
    ]
    for label, key in strat_defs:
        st = calc_strategy_stats(primary_hits, key)
        lines.append(
            f"| {label} | {st['n']} | {st['winRate']:.1f}% | **{st['avg']:+.2f}%** | {st['med']:+.2f}% | "
            f"{st['avgWin']:+.1f}% | {st['avgLoss']:+.1f}% | **{st['pf']:.2f}** | {st['best']:+.1f}% / {st['worst']:+.1f}% |"
        )

    lines.extend([
        "",
        f"## 3. {mode_titles[primary_mode]}：不同停利點敏感度比較（固定停損 -{sl_pct:.0f}%）",
        "",
        "| 固定停利目標 | 勝率 | 平均報酬 | 中位數 | 平均獲利 | 平均虧損 | 獲利因子 PF |",
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    for tp_lbl, tp_key in (("+15% 停利", "tp15RetPct"), ("+20% 停利", "tp20RetPct"), ("+25% 停利", "tp25RetPct"), ("+30% 停利", "tp30RetPct")):
        st = calc_strategy_stats(primary_hits, tp_key)
        lines.append(
            f"| {tp_lbl} | {st['winRate']:.1f}% | **{st['avg']:+.2f}%** | {st['med']:+.2f}% | "
            f"{st['avgWin']:+.1f}% | {st['avgLoss']:+.1f}% | **{st['pf']:.2f}** |"
        )

    reason_cnt = Counter(h["tpReason"] for h in primary_hits)
    lines.extend([
        "",
        f"## 4. {mode_titles[primary_mode]}：各月份勝率與出場分佈",
        "",
        "- 出場原因統計：" + (" ｜ ".join(f"`{k}`: **{v} 筆**" for k, v in reason_cnt.most_common()) if reason_cnt else "無"),
        "",
        f"| 進場月份 | 筆數 | TP{tp_pct:.0f}勝率 | TP{tp_pct:.0f}均報酬 | 半倉20MA均報酬 | 買進持有均報酬 | 達標停利筆數 |",
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    months = sorted({h["date"][:7] for h in primary_hits})
    for m in months:
        sub = [h for h in primary_hits if h["date"].startswith(m)]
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
        f"## 5. {mode_titles[primary_mode]} 完整個股進出場明細",
        "",
        f"| 進場日期 | 代碼 | 股票 | 突破價 | 距樞紐 | 量比 | 量縮比 | RS | 收縮序列 | TP{tp_pct:.0f}出場日 | TP{tp_pct:.0f}原因 | TP{tp_pct:.0f}報酬 | 半倉20MA | 期間最高 |",
        "| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- | :--- | :--- | ---: | ---: | ---: |",
    ])
    for h in primary_hits:
        ov_mark = "⚠️" if h["isOverheatDay"] else ""
        lines.append(
            f"| {h['date']}{ov_mark} | {h['code']} | {h['name']} | "
            f"{h['entryClose']:.2f} | +{h['extPct']:.1f}% | {h['volRatio']:.2f}x | {h['dryUpRatio']:.2f}x | {h['rsRank']} | "
            f"{h['contractions']} | {h['tpExitDate']} | {h['tpReason']} | "
            f"{h['tpRetPct']:+.1f}% | {h['halfRetPct']:+.1f}% | {h['maxGainPct']:+.1f}% |"
        )
    if not primary_hits:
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

    for m_key in ("orig", "opt", "sepa"):
        st = calc_strategy_stats(results_by_mode[m_key], "tpRetPct")
        print(f"[SUMMARY] {mode_titles[m_key]} | n={st['n']} | 勝率={st['winRate']}% | 均報酬={st['avg']:+.2f}% | PF={st['pf']}")


def main():
    now_tw = datetime.now(TZ_TW)
    parser = argparse.ArgumentParser(description="台股 VCP v3.0 SEPA 精選回測與三代對決工具")
    parser.add_argument("--algo", choices=["sepa", "opt", "orig"], default="sepa", help="主報告輸出模式（仍會自動跑三代對決）")
    parser.add_argument("--start", default=f"{now_tw.year}-07-01", help="起算日期 YYYY-MM-DD")
    parser.add_argument("--end", default=now_tw.strftime("%Y-%m-%d"), help="結束日期 YYYY-MM-DD")
    parser.add_argument("--tp", type=float, default=20.0, help="固定停利百分比（預設 20.0）")
    parser.add_argument("--sl", type=float, default=7.0, help="硬停損百分比（預設 7.0）")
    parser.add_argument("--min-rs", type=int, default=80, help="SEPA 版最低 RS 強度（預設 80）")
    parser.add_argument("--max-dry-up", type=float, default=0.95, help="SEPA 版突破前 4 日量縮比上限（預設 0.95）")
    parser.add_argument("--max-daily", type=int, default=10, help="單日過熱警戒家數（預設 10）")
    parser.add_argument("--min-vol", type=int, default=300, help="突破日最低成交張數（預設 300）")
    parser.add_argument("--cooldown", type=int, default=15, help="同股冷卻交易日（預設 15）")
    parser.add_argument("--limit", type=int, default=0, help="限制掃描檔數（0=全市場）")
    parser.add_argument("--workers", type=int, default=8, help="並行執行緒數（預設 8）")
    args = parser.parse_args()

    session = requests.Session()

    # Step 1: 抓取大盤加權指數 (^TWII) 作為多空濾網
    taiex_label = "^TWII (台股加權指數)"
    taiex_bars = fetch_yahoo_symbol_2y(session, "^TWII", divide_lots=False)
    if len(taiex_bars) < 200:
        taiex_label = "0050.TW (元大台灣50 備援)"
        taiex_bars = fetch_yahoo_symbol_2y(session, "0050.TW", divide_lots=True)
    market_regime = build_market_regime(taiex_bars)
    print(f"[INFO] 大盤基準 {taiex_label} 載入 {len(taiex_bars)} 日 K 線")

    # Step 2: 抓取全上市櫃普通股 2 年日 K
    universe = load_tw_universe(session)
    if args.limit > 0:
        universe = universe[:args.limit]
    print(f"[START] 抓取 {len(universe)} 檔台股 2 年日 K | 區間 {args.start}~{args.end} | TP=+{args.tp}% SL=-{args.sl}%")

    bars_map: Dict[str, Tuple[str, str, List[dict]]] = {}

    def fetch_worker(item: Tuple[str, str, str, float]):
        code, name, mkt, _ = item
        bars = fetch_yahoo_2y(session, code, mkt)
        return code, name, mkt, bars

    with ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(fetch_worker, it) for it in universe]
        done = 0
        for fut in as_completed(futs):
            code, name, mkt, bars = fut.result()
            if bars:
                bars_map[code] = (name, mkt, bars)
            done += 1
            if done % 150 == 0 or done == len(universe):
                print(f"[FETCH] {done}/{len(universe)} (成功取得 2 年 K 線={len(bars_map)})")

    # Step 3: 計算每日跨市場 RS 相對強度 (1~99)
    try:
        warmup_date = (datetime.strptime(args.start, "%Y-%m-%d") - timedelta(days=45)).strftime("%Y-%m-%d")
    except Exception:
        warmup_date = args.start
    print("[INFO] 計算每日跨市場 RS 相對強度 (1~99)...")
    rs_by_code = compute_cross_sectional_rs(bars_map, warmup_date, args.end)

    # Step 4: 同場回測三代演算法 (orig / opt / sepa)
    presets = {
        "orig": dict(PRESET_ORIG, stopPct=args.sl),
        "opt": dict(PRESET_OPT, stopPct=args.sl),
        "sepa": dict(PRESET_SEPA, stopPct=args.sl, minRsRank=args.min_rs, maxDryUpRatio=args.max_dry_up),
    }

    results_by_mode: Dict[str, List[dict]] = {"orig": [], "opt": [], "sepa": []}
    for m_key, p_cfg in presets.items():
        mode_hits: List[dict] = []
        for code, (name, mkt, bars) in bars_map.items():
            hits = scan_stock_breakouts(
                code, name, mkt, bars,
                start_date=args.start,
                end_date=args.end,
                min_vol_lots=args.min_vol,
                cooldown_days=args.cooldown,
                params=p_cfg,
                tp_pct=args.tp,
                sl_pct=args.sl,
                rs_map=rs_by_code.get(code),
                market_regime=market_regime,
            )
            if hits:
                mode_hits.extend(hits)
        results_by_mode[m_key] = mode_hits
        print(f"[SCAN] {p_cfg['name']} 完成：{len(mode_hits)} 筆訊號")

    write_outputs(
        results_by_mode, args.algo, args.start, args.end,
        len(bars_map), len(universe), args.tp, args.sl, args.max_daily,
        taiex_label, market_regime,
    )


if __name__ == "__main__":
    main()
