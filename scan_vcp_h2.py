#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
TW-Alpha 台股 VCP 突破歷史回溯掃描腳本 (scan_vcp_h2.py)
用途：
  完全沿用 fetch_daily_data.py 的嚴格版 VCP 演算法與預設參數 (VCP_PARAMS)，
  針對台股全上市 (TWSE) ＋ 上櫃 (TPEx) 普通股，逐日回溯指定區間（預設 2026-07-01 起）
  所有符合「🔥 VCP 突破」條件的標的，精準定位每個底部型態的「首次突破進場日」，輸出：
    1. vcp_breakouts_h2.csv（UTF-8 BOM，Excel 開啟不亂碼）
    2. vcp_breakouts_h2.md（Markdown 總表，可直接在 GitHub 瀏覽）
    3. 若在 GitHub Actions 執行，自動將完整結果表輸出至 Job Summary（手機點進排程頁即可直接看表）

關鍵精度設計：
  1. 抓取完整 2 年日 K（range=2y，約 480~500 根，不截斷為 260 根），確保 2026-07-01 當日就能完整計算
     MA150 / MA200、MA200 近 20 日斜率與 52 週高低點。
  2. 往前預熱 45 天紀錄已突破之底部（pivot + 末段波谷日期），確保：
     - 同一組底部型態只抓「第一根真正突破日」作為進場日，不會重複計算；
     - 6 月下旬已突破、7 月初仍在高檔放量的股票，不會誤判成 7 月初進場。
"""

import argparse
import csv
import json
import os
import re
import time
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

# 與 fetch_daily_data.py / index.html 完全一致的嚴格版 VCP 參數
VCP_PARAMS = {
    "maxFinal": 8.0,
    "decayRatio": 0.75,
    "volMult": 1.3,
    "minDays": 15,
    "stopPct": 7.0,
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


def analyze_strict_vcp(ohlc: List[dict], params: dict = VCP_PARAMS) -> dict:
    """與 fetch_daily_data.py 完全一致的嚴格版 VCP 判斷核心。"""
    n = len(ohlc)
    if n < 60:
        return {
            "status": "none", "stage2": False, "contractions": [],
            "pivot": None, "stopLoss": None, "volRatio": 1.0,
            "daysSpan": 0, "lastTroughDate": None,
        }
    closes = [b["close"] for b in ohlc]
    highs = [b["high"] for b in ohlc]
    lows = [b["low"] for b in ohlc]
    vols = [b["volume"] for b in ohlc]

    ma50 = calc_sma(closes, 50)
    ma150 = calc_sma(closes, 150)
    ma200 = calc_sma(closes, 200)
    vma50 = calc_sma(vols, 50)

    last_c = closes[-1]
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

    stop_loss = None
    if pivot is not None:
        fixed_stop = pivot * (1.0 - params["stopPct"] / 100.0)
        stop_loss = max(last_trough * 0.992, fixed_stop) if last_trough else fixed_stop

    status = "none"
    if stage2 and len(valid_seq) >= 2 and tight and span_ok and higher_lows:
        if last_c >= pivot and vol_ratio >= params["volMult"]:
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
    params: dict = VCP_PARAMS,
) -> List[dict]:
    """
    在 [start_date, end_date] 內逐交易日回溯「🔥 VCP 突破」的首次進場日。
    往前預熱 45 天紀錄已觸發之同一底部 (pivot, lastTroughDate)，避免同一組整理區重複進場或誤抓 6 月舊突破。
    """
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

        c = closes[i]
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

        res = analyze_strict_vcp(ohlc[:i + 1], params=params)
        if res["status"] == "breakout":
            base_sig = (res["pivot"], res["lastTroughDate"])
            if base_sig in seen_bases:
                continue
            seen_bases.add(base_sig)
            if d < start_date:
                # 預熱期（start_date 之前）已經突破過同一個底部，記錄起來不計入區間內新進場
                last_hit_idx = i
                continue
            if i - last_hit_idx < cooldown_days:
                continue
            last_hit_idx = i
            future_high = max(highs[i:]) if i < n else c
            max_gain = round((future_high / c - 1.0) * 100.0, 2) if c > 0 else 0.0
            cur_gain = round((latest_close / c - 1.0) * 100.0, 2) if c > 0 else 0.0
            hits.append({
                "date": d,
                "code": code,
                "name": name,
                "market": market,
                "entryClose": round(c, 2),
                "pivot": res["pivot"],
                "stopLoss": res["stopLoss"],
                "volLots": int(vols[i]),
                "volRatio": res["volRatio"],
                "contractions": "→".join(res["contractions"]),
                "daysSpan": res["daysSpan"],
                "latestClose": round(latest_close, 2),
                "curGainPct": cur_gain,
                "maxGainPct": max_gain,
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
    """
    載入全台灣上市＋上櫃普通股清單 (code, name, market, turnoverYi)。
    優先讀取倉庫內已產出的 tw_all_data.json，若無則即時向 TWSE OpenAPI ＋ FinMind 補抓。
    """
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
            print(f"[INFO] 補抓 TWSE 清單後累計：{len(universe)} 檔")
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
            print(f"[INFO] 補抓 FinMind 清單後累計：{len(universe)} 檔")
        except Exception as exc:
            print(f"[WARN] FinMind 清單失敗：{exc}")

    items = [(c, v[0], v[1], v[2]) for c, v in universe.items()]
    items.sort(key=lambda x: (-x[3], x[0]))
    return items


def write_outputs(hits: List[dict], start_date: str, end_date: str, scanned: int, total: int):
    # 依進場日期新到舊排序（同日依量比高到低）
    hits.sort(key=lambda x: (x["date"], x["volRatio"]), reverse=True)

    # 1. CSV (UTF-8 BOM)
    fieldnames = [
        "進場日期", "代碼", "股票", "市場", "突破價", "樞紐價", "建議停損",
        "突破量(張)", "量比(50日)", "收縮序列", "整理天數", "最新價", "至今報酬%", "期間最高%",
    ]
    with OUT_CSV.open("w", encoding="utf-8-sig", newline="") as f:
        w = csv.writer(f)
        w.writerow(fieldnames)
        for h in hits:
            w.writerow([
                h["date"], h["code"], h["name"], h["market"],
                h["entryClose"], h["pivot"], h["stopLoss"],
                h["volLots"], h["volRatio"], h["contractions"], h["daysSpan"],
                h["latestClose"], h["curGainPct"], h["maxGainPct"],
            ])

    # 2. Markdown Report
    now_str = datetime.now(TZ_TW).strftime("%Y-%m-%d %H:%M:%S")
    lines = [
        f"# 🔥 台股 VCP 突破回溯清單（{start_date} ～ {end_date}）",
        "",
        f"- 掃描時間：{now_str} (CST)",
        f"- 掃描範圍：上市＋上櫃普通股（成功抓取 `{scanned}/{total}` 檔完整 2 年日 K）",
        f"- 演算法參數：`Stage 2 五條件` ＋ `波段遞減 ≤{VCP_PARAMS['decayRatio']}x` ＋ `末段 ≤{VCP_PARAMS['maxFinal']}%` ＋ `整理 ≥{VCP_PARAMS['minDays']}日` ＋ `帶量 ≥{VCP_PARAMS['volMult']}x`",
        f"- 符合條件筆數：**{len(hits)} 筆**（共 {len(set(h['code'] for h in hits))} 檔獨立個股）",
        "",
        "| 進場日期 | 代碼 | 股票 | 市場 | 突破價 | 樞紐價 | 量比 | 收縮序列 | 至今報酬 | 期間最高 |",
        "| :--- | :--- | :--- | :--- | ---: | ---: | ---: | :--- | ---: | ---: |",
    ]
    for h in hits:
        cur_s = f"{h['curGainPct']:+.1f}%"
        max_s = f"{h['maxGainPct']:+.1f}%"
        lines.append(
            f"| {h['date']} | {h['code']} | {h['name']} | {h['market']} | "
            f"{h['entryClose']:.2f} | {h['pivot']:.2f} | {h['volRatio']:.2f}x | "
            f"{h['contractions']} | {cur_s} | {max_s} |"
        )
    if not hits:
        lines.append("| — | — | 本區間無符合嚴格版 VCP 突破條件之標的 | — | — | — | — | — | — | — |")

    md_text = "\n".join(lines) + "\n"
    OUT_MD.write_text(md_text, encoding="utf-8")

    # 3. GitHub Actions Job Summary（手機點進排程紀錄可直接閱讀表格）
    summary_path = os.environ.get("GITHUB_STEP_SUMMARY", "").strip()
    if summary_path:
        try:
            with open(summary_path, "a", encoding="utf-8") as sf:
                sf.write(md_text)
        except Exception as exc:
            print(f"[WARN] 寫入 GITHUB_STEP_SUMMARY 失敗：{exc}")

    print(f"[DONE] 輸出完成：{OUT_CSV} / {OUT_MD}，共 {len(hits)} 筆 VCP 突破紀錄")


def main():
    now_tw = datetime.now(TZ_TW)
    parser = argparse.ArgumentParser(description="台股 VCP 突破歷史區間掃描器")
    parser.add_argument("--start", default=f"{now_tw.year}-07-01", help="起算日期 YYYY-MM-DD（預設今年 07-01）")
    parser.add_argument("--end", default=now_tw.strftime("%Y-%m-%d"), help="結束日期 YYYY-MM-DD（預設今日）")
    parser.add_argument("--min-vol", type=int, default=300, help="突破當日最低成交張數門檻（預設 300 張，設 0 不限）")
    parser.add_argument("--cooldown", type=int, default=15, help="同一檔個股兩次進場訊號間隔交易日（預設 15 日）")
    parser.add_argument("--limit", type=int, default=0, help="限制掃描檔數（0=全市場上市櫃普通股）")
    parser.add_argument("--workers", type=int, default=8, help="並行抓取執行緒數（預設 8）")
    args = parser.parse_args()

    session = requests.Session()
    universe = load_tw_universe(session)
    if args.limit > 0:
        universe = universe[:args.limit]

    print(f"[START] 開始掃描 {len(universe)} 檔台股 | 區間 {args.start} ~ {args.end} | 最低量 {args.min_vol} 張")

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
            params=VCP_PARAMS,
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

    write_outputs(all_hits, args.start, args.end, scanned_ok, len(universe))


if __name__ == "__main__":
    main()
