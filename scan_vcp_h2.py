#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
TW-Alpha 台股 VCP 突破 v4.0：三年多空循環與真實複利投報率回測引擎 (scan_vcp_h2.py)

v4.0 核心升級：
  1. 抓取完整 5 年日 K（range=5y，約 1,200 根），支援完整回測近 3 年（預設 2024-01-01 起）
     且在 2024-01-01 首日即具備完整 252 日歷史資料（零未來函數計算 MA200、52 週位階與跨市場 RS）。
  2. 真實複利資金曲線與 3 年總投報率模擬（Portfolio Compounding Simulator）：
     - 假設期初本金 100 萬，預設最多同時持有 5 檔（每檔投入 1/5 總淨值），同日多檔訊號依 RS 強度優先排序
     - 扣除真實台股交易成本（預設來回 0.585%：買進 0.1425%＋賣出 0.1425%＋證交稅 0.30%）
     - 逐日依各持股收盤價結算帳面淨值（Mark-to-Market），精準算出「3 年總投報率 (ROI)」、「年化報酬率 (CAGR)」、「最大回撤 (MDD)」
     - 自動抓取台股加權指數 (^TWII) 與元大台灣 50 (0050.TW 含息還原價) 同期間報酬與最大回撤作為基準對照
  3. 逐年與半年度績效拆解（2024 / 2025 / 2026H1 / 2026H2），直接驗證多頭年 vs. 修正期的表現差異。
  4. 一次執行同場對決三代演算法（原版 v1.0 / 技術優化 v2.0 / SEPA 精選 v3.0）與多種出場策略。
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
    """計算每日無未來函數的跨市場 IBD 加權 RS 相對強度百分位 (1~99)。"""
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
    """計算大盤每日多空狀態（收盤 >= 20MA）。"""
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
    """真實逐日路徑出場回測，同時保留每套策略的精確出場日期與價格，以供複利資金曲線使用。"""
    n = len(ohlc)
    entry_px = ohlc[entry_idx]["close"]
    latest_px = ohlc[-1]["close"]
    latest_date = ohlc[-1]["date"]

    tp_px = entry_px * (1.0 + tp_pct / 100.0)
    sl_px = entry_px * (1.0 - sl_pct / 100.0)

    a_exit_date, a_exit_px, a_reason, a_days, a_ret = simulate_fixed_tp_sl(ohlc, entry_idx, tp_pct, sl_pct)
    tp15_dt, _, _, _, ret_tp15 = simulate_fixed_tp_sl(ohlc, entry_idx, 15.0, sl_pct)
    tp20_dt, _, _, _, ret_tp20 = simulate_fixed_tp_sl(ohlc, entry_idx, 20.0, sl_pct)
    tp25_dt, _, _, _, ret_tp25 = simulate_fixed_tp_sl(ohlc, entry_idx, 25.0, sl_pct)
    tp30_dt, _, _, _, ret_tp30 = simulate_fixed_tp_sl(ohlc, entry_idx, 30.0, sl_pct)

    # 策略 B：+TP 賣半倉 + 剩餘保本沿 20MA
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

    # 策略 C：純 20MA 移動停利 / -SL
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
        "tp15ExitDate": tp15_dt, "tp15RetPct": ret_tp15,
        "tp20ExitDate": tp20_dt, "tp20RetPct": ret_tp20,
        "tp25ExitDate": tp25_dt, "tp25RetPct": ret_tp25,
        "tp30ExitDate": tp30_dt, "tp30RetPct": ret_tp30,
        "halfExitDate": b_exit_date, "halfRetPct": b_ret, "halfReason": b_reason,
        "ma20ExitDate": c_exit_date, "ma20RetPct": c_ret, "ma20Reason": c_reason,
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

        mkt_info = market_regime.get(d) if market_regime else None
        mkt_bull = True if mkt_info is None else bool(mkt_info["bull"])
        if req_mkt_bull and d >= start_date and not mkt_bull:
            continue

        rs_val = rs_map.get(d, 50) if rs_map else 50
        if min_rs > 0 and d >= start_date and rs_val < min_rs:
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

        res = analyze_vcp(ohlc[max(0, i - 259):i + 1], params=params)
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


def simulate_portfolio(
    hits: List[dict],
    ret_key: str,
    exit_date_key: str,
    trading_dates: List[str],
    price_lookup: Dict[str, Dict[str, float]],
    initial_capital: float = 1_000_000.0,
    max_positions: int = 5,
    fee_pct: float = 0.585,
) -> dict:
    """
    真實資金複利與逐日淨值 (Mark-to-Market) 投報率回測：
      - 最多同時持有 max_positions 檔，每筆分配 min(可用現金, 當前總淨值 / max_positions)
      - 同日多筆訊號依 (RS 強度, 量比) 降冪優先進場；已持有同檔不重複加碼
      - 出場時扣除來回交易稅費 fee_pct%（預設台股 0.585%）
      - 逐日以收盤價估算未實現淨值，計算精確最大回撤 (MDD) 與逐年投報率
    """
    if not trading_dates:
        return {
            "executed": 0, "skipped": 0, "totalRoiPct": 0.0, "cagrPct": 0.0,
            "mddPct": 0.0, "endEquity": initial_capital, "winRate": 0.0,
            "pf": 0.0, "yearlyRoi": {}, "half2026Roi": {},
        }

    entries_by_date: Dict[str, List[dict]] = {}
    for h in hits:
        entries_by_date.setdefault(h["date"], []).append(h)
    for d in entries_by_date:
        entries_by_date[d].sort(key=lambda x: (x.get("rsRank", 50), x.get("volRatio", 1.0)), reverse=True)

    cash = initial_capital
    open_pos: List[dict] = []
    executed_rets: List[float] = []
    skipped = 0

    equity_curve: List[Tuple[str, float]] = []
    peak_eq = initial_capital
    max_dd = 0.0

    for d in trading_dates:
        # 1. 處理當日（或之前）到期出場
        still_open: List[dict] = []
        for pos in open_pos:
            if pos["exitDate"] <= d:
                net_mult = (1.0 + pos["grossRet"] / 100.0) * (1.0 - fee_pct / 100.0)
                cash += pos["alloc"] * max(0.0, net_mult)
                executed_rets.append(round((net_mult - 1.0) * 100.0, 2))
            else:
                still_open.append(pos)
        open_pos = still_open

        def mark_equity(cur_d: str) -> float:
            eq = cash
            for p in open_pos:
                px_map = price_lookup.get(p["code"])
                cur_px = px_map.get(cur_d) if px_map else None
                if cur_px is not None and cur_px > 0:
                    p["lastPx"] = cur_px
                eq += p["alloc"] * (p["lastPx"] / p["entryPx"])
            return eq

        # 2. 處理當日新進場
        day_cands = entries_by_date.get(d)
        if day_cands:
            cur_eq = mark_equity(d)
            held_codes = {p["code"] for p in open_pos}
            for h in day_cands:
                if len(open_pos) >= max_positions or h["code"] in held_codes:
                    skipped += 1
                    continue
                target_alloc = cur_eq / max_positions
                alloc = min(cash, target_alloc)
                if alloc < cur_eq * 0.02:
                    skipped += 1
                    continue
                cash -= alloc
                open_pos.append({
                    "code": h["code"],
                    "entryDate": d,
                    "entryPx": h["entryClose"],
                    "lastPx": h["entryClose"],
                    "alloc": alloc,
                    "exitDate": h[exit_date_key],
                    "grossRet": float(h[ret_key]),
                })
                held_codes.add(h["code"])

        # 3. 紀錄當日收盤淨值與最大回撤
        eq_today = mark_equity(d)
        if eq_today > peak_eq:
            peak_eq = eq_today
        dd = (eq_today / peak_eq - 1.0) * 100.0 if peak_eq > 0 else 0.0
        if dd < max_dd:
            max_dd = dd
        equity_curve.append((d, eq_today))

    final_eq = equity_curve[-1][1] if equity_curve else initial_capital
    for pos in open_pos:
        net_mult = (1.0 + pos["grossRet"] / 100.0) * (1.0 - fee_pct / 100.0)
        executed_rets.append(round((net_mult - 1.0) * 100.0, 2))

    total_roi = (final_eq / initial_capital - 1.0) * 100.0
    try:
        dt0 = datetime.strptime(trading_dates[0], "%Y-%m-%d")
        dt1 = datetime.strptime(trading_dates[-1], "%Y-%m-%d")
        years_span = max(0.1, (dt1 - dt0).days / 365.25)
    except Exception:
        years_span = max(0.1, len(trading_dates) / 245.0)
    cagr = ((final_eq / initial_capital) ** (1.0 / years_span) - 1.0) * 100.0 if final_eq > 0 else -100.0

    yearly_roi: Dict[str, float] = {}
    years = sorted({d[:4] for d, _ in equity_curve})
    prev_yr_end = initial_capital
    for yr in years:
        yr_pts = [eq for d, eq in equity_curve if d.startswith(yr)]
        if yr_pts:
            yr_end = yr_pts[-1]
            yearly_roi[yr] = round((yr_end / prev_yr_end - 1.0) * 100.0, 2)
            prev_yr_end = yr_end

    half2026: Dict[str, float] = {}
    eq_2025_end = initial_capital
    pts_2025 = [eq for d, eq in equity_curve if d < "2026-01-01"]
    if pts_2025:
        eq_2025_end = pts_2025[-1]
    pts_26h1 = [eq for d, eq in equity_curve if "2026-01-01" <= d <= "2026-06-30"]
    pts_26h2 = [eq for d, eq in equity_curve if d >= "2026-07-01"]
    if pts_26h1:
        half2026["2026H1"] = round((pts_26h1[-1] / eq_2025_end - 1.0) * 100.0, 2)
    if pts_26h2:
        base_h2 = pts_26h1[-1] if pts_26h1 else eq_2025_end
        half2026["2026H2"] = round((pts_26h2[-1] / base_h2 - 1.0) * 100.0, 2)

    wins = [v for v in executed_rets if v > 0]
    losses = [v for v in executed_rets if v < 0]
    gross_w = sum(wins)
    gross_l = abs(sum(losses))
    pf = round(gross_w / gross_l, 2) if gross_l > 1e-9 else (99.9 if gross_w > 0 else 0.0)
    win_rate = round(len(wins) / len(executed_rets) * 100.0, 1) if executed_rets else 0.0

    return {
        "executed": len(executed_rets),
        "skipped": skipped,
        "totalRoiPct": round(total_roi, 2),
        "cagrPct": round(cagr, 2),
        "mddPct": round(max_dd, 2),
        "endEquity": round(final_eq, 0),
        "winRate": win_rate,
        "pf": pf,
        "yearlyRoi": yearly_roi,
        "half2026Roi": half2026,
    }


def compute_benchmark_stats(bars: List[dict], start_date: str, end_date: str) -> dict:
    """計算基準指數（^TWII 或 0050.TW）同期間總投報率、CAGR、MDD、逐年與 2026 上下半年報酬。"""
    sub = [b for b in bars if start_date <= b["date"] <= end_date]
    if len(sub) < 2:
        return {"totalRoiPct": 0.0, "cagrPct": 0.0, "mddPct": 0.0, "yearlyRoi": {}, "half2026Roi": {}}

    start_px = sub[0]["close"]
    end_px = sub[-1]["close"]
    total_roi = (end_px / start_px - 1.0) * 100.0

    dt0 = datetime.strptime(sub[0]["date"], "%Y-%m-%d")
    dt1 = datetime.strptime(sub[-1]["date"], "%Y-%m-%d")
    yrs = max(0.1, (dt1 - dt0).days / 365.25)
    cagr = ((end_px / start_px) ** (1.0 / yrs) - 1.0) * 100.0

    peak = start_px
    mdd = 0.0
    for b in sub:
        if b["close"] > peak:
            peak = b["close"]
        dd = (b["close"] / peak - 1.0) * 100.0
        if dd < mdd:
            mdd = dd

    yearly_roi: Dict[str, float] = {}
    years = sorted({b["date"][:4] for b in sub})
    prev_end = start_px
    for yr in years:
        y_bars = [b for b in sub if b["date"].startswith(yr)]
        if y_bars:
            yearly_roi[yr] = round((y_bars[-1]["close"] / prev_end - 1.0) * 100.0, 2)
            prev_end = y_bars[-1]["close"]

    half2026: Dict[str, float] = {}
    pre26 = [b for b in sub if b["date"] < "2026-01-01"]
    base26 = pre26[-1]["close"] if pre26 else start_px
    h1 = [b for b in sub if "2026-01-01" <= b["date"] <= "2026-06-30"]
    h2 = [b for b in sub if b["date"] >= "2026-07-01"]
    if h1:
        half2026["2026H1"] = round((h1[-1]["close"] / base26 - 1.0) * 100.0, 2)
    if h2:
        b_h2 = h1[-1]["close"] if h1 else base26
        half2026["2026H2"] = round((h2[-1]["close"] / b_h2 - 1.0) * 100.0, 2)

    return {
        "totalRoiPct": round(total_roi, 2),
        "cagrPct": round(cagr, 2),
        "mddPct": round(mdd, 2),
        "yearlyRoi": yearly_roi,
        "half2026Roi": half2026,
    }


def fetch_yahoo_symbol(
    session: requests.Session,
    symbol: str,
    range_str: str = "5y",
    divide_lots: bool = True,
    use_adjclose: bool = False,
) -> List[dict]:
    url = YAHOO_CHART_URL.format(symbol=quote(symbol, safe=""))
    for attempt in range(2):
        try:
            r = session.get(url, params={"range": range_str, "interval": "1d"}, headers=HEADERS, timeout=18)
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
            adj_list = (((item.get("indicators") or {}).get("adjclose") or [{}])[0]).get("adjclose") or []
            opens = quote_d.get("open") or []
            highs = quote_d.get("high") or []
            lows = quote_d.get("low") or []
            closes = quote_d.get("close") or []
            vols = quote_d.get("volume") or []
            bars: List[dict] = []
            for i, ts in enumerate(ts_list):
                c = (
                    adj_list[i]
                    if (use_adjclose and i < len(adj_list) and adj_list[i] is not None)
                    else (closes[i] if i < len(closes) else None)
                )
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


def fetch_yahoo_stock(session: requests.Session, code: str, market_hint: str, range_str: str = "5y") -> List[dict]:
    suffixes = [".TWO", ".TW"] if market_hint == "TPEx" else [".TW", ".TWO"]
    for suf in suffixes:
        bars = fetch_yahoo_symbol(session, f"{code}{suf}", range_str=range_str, divide_lots=True, use_adjclose=False)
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


def write_outputs(
    results_by_mode: Dict[str, List[dict]],
    primary_mode: str,
    start_date: str,
    end_date: str,
    scanned: int,
    total: int,
    tp_pct: float,
    sl_pct: float,
    max_pos: int,
    fee_pct: float,
    taiex_label: str,
    market_regime: Dict[str, dict],
    trading_dates: List[str],
    price_lookup: Dict[str, Dict[str, float]],
    bench_taiex: dict,
    bench_0050: dict,
):
    for m_key in results_by_mode:
        results_by_mode[m_key].sort(key=lambda x: (x["date"], x["volRatio"]), reverse=True)

    primary_hits = results_by_mode[primary_mode]

    # 1. CSV (UTF-8 BOM — 保留 100% 完整交易紀錄)
    fieldnames = [
        "進場日期", "代碼", "股票", "市場", "突破價", "樞紐價", "距樞紐%", "建議停損",
        "突破量(張)", "量比(50日)", "前4日量縮比", "RS強度", "收縮序列", "整理天數",
        f"TP{tp_pct:.0f}_出場日", f"TP{tp_pct:.0f}_出場價", f"TP{tp_pct:.0f}_原因", f"TP{tp_pct:.0f}_持有天數", f"TP{tp_pct:.0f}_報酬%",
        "TP25_報酬%", f"半倉TP{tp_pct:.0f}+20MA_報酬%", "純20MA_報酬%", "最新價", "至今報酬%", "期間最高%",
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
                h["tpExitDate"], h["tpExitPrice"], h["tpReason"], h["tpHoldDays"], h["tpRetPct"],
                h["tp25RetPct"], h["halfRetPct"], h["ma20RetPct"], h["latestClose"], h["curGainPct"], h["maxGainPct"],
            ])

    # 2. 執行所有組合的複利投報率模擬
    pf_orig_tp = simulate_portfolio(results_by_mode["orig"], "tpRetPct", "tpExitDate", trading_dates, price_lookup, 1_000_000.0, max_pos, fee_pct)
    pf_opt_tp = simulate_portfolio(results_by_mode["opt"], "tpRetPct", "tpExitDate", trading_dates, price_lookup, 1_000_000.0, max_pos, fee_pct)
    pf_sepa_tp = simulate_portfolio(results_by_mode["sepa"], "tpRetPct", "tpExitDate", trading_dates, price_lookup, 1_000_000.0, max_pos, fee_pct)
    pf_sepa_tp15 = simulate_portfolio(results_by_mode["sepa"], "tp15RetPct", "tp15ExitDate", trading_dates, price_lookup, 1_000_000.0, max_pos, fee_pct)
    pf_sepa_tp25 = simulate_portfolio(results_by_mode["sepa"], "tp25RetPct", "tp25ExitDate", trading_dates, price_lookup, 1_000_000.0, max_pos, fee_pct)
    pf_sepa_tp30 = simulate_portfolio(results_by_mode["sepa"], "tp30RetPct", "tp30ExitDate", trading_dates, price_lookup, 1_000_000.0, max_pos, fee_pct)
    pf_sepa_half = simulate_portfolio(results_by_mode["sepa"], "halfRetPct", "halfExitDate", trading_dates, price_lookup, 1_000_000.0, max_pos, fee_pct)
    pf_sepa_ma20 = simulate_portfolio(results_by_mode["sepa"], "ma20RetPct", "ma20ExitDate", trading_dates, price_lookup, 1_000_000.0, max_pos, fee_pct)

    mkt_days = [v for d, v in market_regime.items() if start_date <= d <= end_date]
    bull_days = sum(1 for v in mkt_days if v["bull"])
    bear_days = len(mkt_days) - bull_days

    now_str = datetime.now(TZ_TW).strftime("%Y-%m-%d %H:%M:%S")
    mode_titles = {
        "orig": "① 原版 VCP (v1.0)",
        "opt": "② 技術優化版 (v2.0)",
        "sepa": "③ SEPA 精選版 (v3.0)",
    }

    lines = [
        f"# 📈 台股 VCP 三年多空循環與真實複利投報率報告（{start_date} ～ {end_date}）",
        "",
        f"- 掃描時間：{now_str} (CST) ｜ 成功抓取 `{scanned}/{total}` 檔完整 5 年日 K（含回測期前 1 年預熱）",
        f"- 大盤多空狀態（`{taiex_label}`）：站上 20MA 共 **{bull_days} 天**（{bull_days / max(1, len(mkt_days)) * 100:.1f}%），跌破 20MA 共 **{bear_days} 天**",
        f"- 資金複利規則：期初本金 **100 萬**，最多同時持有 **{max_pos} 檔**（每檔投入 1/{max_pos} 總淨值），每筆扣除台股來回稅費 **{fee_pct:.3f}%**；同日多訊號依 RS 強度優先排序。",
        "",
        "## 1. 三年總投報率總對決（vs. 大盤加權指數 & 0050）",
        "",
        "| 策略 / 基準 | 總訊號 / 實作筆數 | 3年總投報率 (ROI) | 年化報酬 (CAGR) | 最大回撤 (MDD) | 期末淨值 (100萬起) | 單筆勝率 | 獲利因子 PF |",
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
        f"| 🏛 **台股加權指數 ({taiex_label.split()[0]})** | Buy & Hold | **{bench_taiex['totalRoiPct']:+.2f}%** | **{bench_taiex['cagrPct']:+.2f}%** | {bench_taiex['mddPct']:.2f}% | {100 * (1 + bench_taiex['totalRoiPct']/100):.1f} 萬 | — | — |",
    ]
    if bench_0050.get("totalRoiPct", 0.0) != 0.0 or bench_0050.get("mddPct", 0.0) != 0.0:
        lines.append(
            f"| 🏛 **0050 元大台灣50 (含息還原)** | Buy & Hold | **{bench_0050['totalRoiPct']:+.2f}%** | **{bench_0050['cagrPct']:+.2f}%** | {bench_0050['mddPct']:.2f}% | {100 * (1 + bench_0050['totalRoiPct']/100):.1f} 萬 | — | — |"
        )

    bench_rows = [
        (f"① 原版 VCP (TP+{tp_pct:.0f}%/SL-{sl_pct:.0f}%)", len(results_by_mode["orig"]), pf_orig_tp),
        (f"② 技術優化 v2.0 (TP+{tp_pct:.0f}%/SL-{sl_pct:.0f}%)", len(results_by_mode["opt"]), pf_opt_tp),
        (f"③ **SEPA 精選 v3.0 (TP+{tp_pct:.0f}%/SL-{sl_pct:.0f}%)**", len(results_by_mode["sepa"]), pf_sepa_tp),
        (f"③ **SEPA 精選 v3.0 (TP+25%/SL-{sl_pct:.0f}%)**", len(results_by_mode["sepa"]), pf_sepa_tp25),
        (f"③ **SEPA 精選 v3.0 (半倉TP+{tp_pct:.0f}%+20MA)**", len(results_by_mode["sepa"]), pf_sepa_half),
        (f"③ **SEPA 精選 v3.0 (純破20MA/SL-{sl_pct:.0f}%)**", len(results_by_mode["sepa"]), pf_sepa_ma20),
    ]
    for lbl, tot_sig, pf in bench_rows:
        lines.append(
            f"| {lbl} | {tot_sig} / {pf['executed']} | **{pf['totalRoiPct']:+.2f}%** | **{pf['cagrPct']:+.2f}%** | "
            f"{pf['mddPct']:.2f}% | {pf['endEquity']/10000:.1f} 萬 | {pf['winRate']:.1f}% | **{pf['pf']:.2f}** |"
        )

    # 2. 逐年與 2026 上下半年績效對比表
    all_years = sorted({d[:4] for d in trading_dates})
    yr_cols = all_years + (["2026H1", "2026H2"] if "2026" in all_years else [])
    lines.extend([
        "",
        "## 2. 逐年度投報率拆解（驗證多頭年 vs. 2026 下半年修正期）",
        "",
        "| 策略 / 基準 | " + " | ".join(yr_cols) + " |",
        "| :--- | " + " | ".join("---:" for _ in yr_cols) + " |",
    ])

    def fmt_yr_row(title: str, stats_obj: dict) -> str:
        vals = []
        for col in yr_cols:
            if col in ("2026H1", "2026H2"):
                v = stats_obj.get("half2026Roi", {}).get(col)
            else:
                v = stats_obj.get("yearlyRoi", {}).get(col)
            vals.append(f"**{v:+.1f}%**" if v is not None else "—")
        return f"| {title} | " + " | ".join(vals) + " |"

    lines.append(fmt_yr_row("🏛 加權指數 (^TWII)", bench_taiex))
    if bench_0050.get("yearlyRoi"):
        lines.append(fmt_yr_row("🏛 0050 元大台灣50 (含息)", bench_0050))
    lines.append(fmt_yr_row(f"③ SEPA v3.0 (固定 +{tp_pct:.0f}% 停利)", pf_sepa_tp))
    lines.append(fmt_yr_row("③ SEPA v3.0 (固定 +25% 停利)", pf_sepa_tp25))
    lines.append(fmt_yr_row("③ SEPA v3.0 (純破 20MA 移動停利)", pf_sepa_ma20))
    lines.append(fmt_yr_row(f"② 技術優化 v2.0 (固定 +{tp_pct:.0f}% 停利)", pf_opt_tp))

    # 3. 單筆統計 & 停利點敏感度（SEPA v3.0 全體訊號）
    sepa_hits = results_by_mode["sepa"]
    lines.extend([
        "",
        f"## 3. ③ SEPA 精選版 (v3.0)：不同停利點敏感度（全體 {len(sepa_hits)} 筆訊號，SL -{sl_pct:.0f}%）",
        "",
        "| 出場設定 | 單筆勝率 | 單筆平均報酬 | 單筆獲利因子 PF | 3年複利總投報率 | 年化 CAGR | 最大回撤 MDD |",
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    sens_list = [
        ("固定 +15% 停利", "tp15RetPct", pf_sepa_tp15),
        ("固定 +20% 停利", "tp20RetPct", pf_sepa_tp),
        ("固定 +25% 停利", "tp25RetPct", pf_sepa_tp25),
        ("固定 +30% 停利", "tp30RetPct", pf_sepa_tp30),
        (f"半倉 +{tp_pct:.0f}% ＋ 破20MA", "halfRetPct", pf_sepa_half),
        ("純破 20MA 移動停利", "ma20RetPct", pf_sepa_ma20),
    ]
    for lbl, rkey, pf_o in sens_list:
        st = calc_strategy_stats(sepa_hits, rkey)
        lines.append(
            f"| {lbl} | {st['winRate']:.1f}% | {st['avg']:+.2f}% | {st['pf']:.2f} | "
            f"**{pf_o['totalRoiPct']:+.2f}%** | **{pf_o['cagrPct']:+.2f}%** | {pf_o['mddPct']:.2f}% |"
        )

    # 4. 各年度單筆訊號品質統計
    lines.extend([
        "",
        f"## 4. {mode_titles[primary_mode]}：各年度訊號數與單筆品質",
        "",
        f"| 年度 | 訊號筆數 | TP{tp_pct:.0f}勝率 | TP{tp_pct:.0f}均報酬 | TP25均報酬 | 純20MA均報酬 | 期間最高≥20%比例 |",
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    for yr in sorted({h["date"][:4] for h in primary_hits}):
        sub = [h for h in primary_hits if h["date"].startswith(yr)]
        sa = calc_strategy_stats(sub, "tpRetPct")
        s25 = calc_strategy_stats(sub, "tp25RetPct")
        sm = calc_strategy_stats(sub, "ma20RetPct")
        h20 = sum(1 for h in sub if h["maxGainPct"] >= 20.0) / len(sub) * 100.0
        lines.append(
            f"| **{yr}** | {len(sub)} | {sa['winRate']:.1f}% | {sa['avg']:+.2f}% | "
            f"**{s25['avg']:+.2f}%** | {sm['avg']:+.2f}% | {h20:.1f}% |"
        )

    # 5. 最新 100 筆交易明細
    show_rows = primary_hits[:100]
    lines.extend([
        "",
        f"## 5. {mode_titles[primary_mode]} 最新 {len(show_rows)} 筆進出場明細（共 {len(primary_hits)} 筆，完整清單請見 `vcp_breakouts_h2.csv`）",
        "",
        f"| 進場日期 | 代碼 | 股票 | 突破價 | 距樞紐 | 量比 | 量縮比 | RS | TP{tp_pct:.0f}出場日 | TP{tp_pct:.0f}原因 | TP{tp_pct:.0f}報酬 | TP25報酬 | 純20MA | 期間最高 |",
        "| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- | :--- | ---: | ---: | ---: | ---: |",
    ])
    for h in show_rows:
        lines.append(
            f"| {h['date']} | {h['code']} | {h['name']} | {h['entryClose']:.2f} | +{h['extPct']:.1f}% | "
            f"{h['volRatio']:.2f}x | {h['dryUpRatio']:.2f}x | {h['rsRank']} | {h['tpExitDate']} | {h['tpReason']} | "
            f"{h['tpRetPct']:+.1f}% | {h['tp25RetPct']:+.1f}% | {h['ma20RetPct']:+.1f}% | {h['maxGainPct']:+.1f}% |"
        )
    if not show_rows:
        lines.append("| — | — | 本區間無符合條件之標的 | — | — | — | — | — | — | — | — | — | — | — |")

    lines.extend([
        "",
        "> **回測限制說明**：(1) 股票池採現行上市櫃名單，不含 2024～2025 年間已下市標的（具輕微存活者偏差）；(2) Yahoo Finance 日 K 價格採收盤價進場，實盤若改掛樞紐價附近進場通常滑價更低；(3) 複利投報率已扣除每筆來回 `0.585%` 台股手續費與證交稅。",
    ])

    md_text = "\n".join(lines) + "\n"
    OUT_MD.write_text(md_text, encoding="utf-8")

    summary_path = os.environ.get("GITHUB_STEP_SUMMARY", "").strip()
    if summary_path:
        try:
            with open(summary_path, "a", encoding="utf-8") as sf:
                sf.write(md_text)
        except Exception as exc:
            print(f"[WARN] 寫入 GITHUB_STEP_SUMMARY 失敗：{exc}")

    print(
        f"[DONE] 3年回測完成 | SEPA TP+{tp_pct:.0f}% ROI={pf_sepa_tp['totalRoiPct']:+.2f}% (CAGR {pf_sepa_tp['cagrPct']:+.2f}%, MDD {pf_sepa_tp['mddPct']:.2f}%) | "
        f"SEPA TP+25% ROI={pf_sepa_tp25['totalRoiPct']:+.2f}% | SEPA 20MA ROI={pf_sepa_ma20['totalRoiPct']:+.2f}% | "
        f"TAIEX ROI={bench_taiex['totalRoiPct']:+.2f}%"
    )


def main():
    now_tw = datetime.now(TZ_TW)
    parser = argparse.ArgumentParser(description="台股 VCP v4.0 三年多空循環與真實複利投報率回測工具")
    parser.add_argument("--algo", choices=["sepa", "opt", "orig"], default="sepa", help="主報告明細版本")
    parser.add_argument("--start", default=f"{now_tw.year - 2}-01-01", help="起算日期 YYYY-MM-DD（預設 3 年前年初 2024-01-01）")
    parser.add_argument("--end", default=now_tw.strftime("%Y-%m-%d"), help="結束日期 YYYY-MM-DD")
    parser.add_argument("--range", dest="yahoo_range", default="5y", help="Yahoo K 線抓取區間（預設 5y）")
    parser.add_argument("--tp", type=float, default=20.0, help="固定停利百分比（預設 20.0）")
    parser.add_argument("--sl", type=float, default=7.0, help="硬停損百分比（預設 7.0）")
    parser.add_argument("--max-pos", type=int, default=5, help="複利模擬最多同時持股檔數（預設 5 檔，每檔 20% 資金）")
    parser.add_argument("--fee", type=float, default=0.585, help="單筆來回手續費＋證交稅 %（預設 0.585）")
    parser.add_argument("--min-rs", type=int, default=80, help="SEPA 版最低 RS 強度（預設 80）")
    parser.add_argument("--max-dry-up", type=float, default=0.95, help="SEPA 版突破前 4 日量縮比上限（預設 0.95）")
    parser.add_argument("--min-vol", type=int, default=300, help="突破日最低成交張數（預設 300）")
    parser.add_argument("--cooldown", type=int, default=15, help="同股冷卻交易日（預設 15）")
    parser.add_argument("--limit", type=int, default=0, help="限制掃描檔數（0=全市場）")
    parser.add_argument("--workers", type=int, default=10, help="並行執行緒數（預設 10）")
    args = parser.parse_args()

    session = requests.Session()

    taiex_label = "^TWII (台股加權指數)"
    taiex_bars = fetch_yahoo_symbol(session, "^TWII", range_str=args.yahoo_range, divide_lots=False, use_adjclose=False)
    etf0050_bars = fetch_yahoo_symbol(session, "0050.TW", range_str=args.yahoo_range, divide_lots=True, use_adjclose=True)
    if len(taiex_bars) < 200 and len(etf0050_bars) >= 200:
        taiex_label = "0050.TW (元大台灣50 備援)"
        taiex_bars = etf0050_bars
    market_regime = build_market_regime(taiex_bars)
    bench_taiex = compute_benchmark_stats(taiex_bars, args.start, args.end)
    bench_0050 = compute_benchmark_stats(etf0050_bars, args.start, args.end) if etf0050_bars else {}
    trading_dates = [b["date"] for b in taiex_bars if args.start <= b["date"] <= args.end]
    print(f"[INFO] 基準 {taiex_label} 載入 {len(taiex_bars)} 日（回測期 {len(trading_dates)} 個交易日，期間報酬 {bench_taiex['totalRoiPct']:+.2f}%）")

    universe = load_tw_universe(session)
    if args.limit > 0:
        universe = universe[:args.limit]
    print(f"[START] 抓取 {len(universe)} 檔台股 {args.yahoo_range} 日 K | 區間 {args.start}~{args.end} | maxPos={args.max_pos} fee={args.fee}%")

    bars_map: Dict[str, Tuple[str, str, List[dict]]] = {}

    def fetch_worker(item: Tuple[str, str, str, float]):
        code, name, mkt, _ = item
        bars = fetch_yahoo_stock(session, code, mkt, range_str=args.yahoo_range)
        return code, name, mkt, bars

    with ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(fetch_worker, it) for it in universe]
        done = 0
        for fut in as_completed(futs):
            code, name, mkt, bars = fut.result()
            if bars:
                bars_map[code] = (name, mkt, bars)
            done += 1
            if done % 200 == 0 or done == len(universe):
                print(f"[FETCH] {done}/{len(universe)} (成功取得 5 年 K 線={len(bars_map)})")

    if not trading_dates and bars_map:
        all_ds = sorted({b["date"] for _, _, bs in bars_map.values() for b in bs if args.start <= b["date"] <= args.end})
        trading_dates = all_ds

    price_lookup: Dict[str, Dict[str, float]] = {
        code: {b["date"]: b["close"] for b in bs if b["date"] >= args.start}
        for code, (_, _, bs) in bars_map.items()
    }

    try:
        warmup_date = (datetime.strptime(args.start, "%Y-%m-%d") - timedelta(days=45)).strftime("%Y-%m-%d")
    except Exception:
        warmup_date = args.start
    print("[INFO] 計算 3 年每日跨市場 RS 相對強度 (1~99)...")
    rs_by_code = compute_cross_sectional_rs(bars_map, warmup_date, args.end)

    presets = {
        "orig": dict(PRESET_ORIG, stopPct=args.sl),
        "opt": dict(PRESET_OPT, stopPct=args.sl),
        "sepa": dict(PRESET_SEPA, stopPct=args.sl, minRsRank=args.min_rs, maxDryUpRatio=args.max_dry_up),
    }

    results_by_mode: Dict[str, List[dict]] = {"orig": [], "opt": [], "sepa": []}
    for m_key, p_cfg in presets.items():
        t0 = time.time()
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
        print(f"[SCAN] {p_cfg['name']} 完成：{len(mode_hits)} 筆訊號（耗時 {time.time() - t0:.1f}s）")

    write_outputs(
        results_by_mode, args.algo, args.start, args.end,
        len(bars_map), len(universe), args.tp, args.sl, args.max_pos, args.fee,
        taiex_label, market_regime, trading_dates, price_lookup, bench_taiex, bench_0050,
    )


if __name__ == "__main__":
    main()
