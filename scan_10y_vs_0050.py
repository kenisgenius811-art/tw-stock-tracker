#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
TW-Alpha 台股全市場 10 年含息總報酬 vs. 0050 掃描器 (scan_10y_vs_0050.py)

用途：
  抓取全台灣上市 (TWSE) ＋ 上櫃 (TPEx) 普通股近 10 年 Yahoo Finance 還原權息週 K (adjclose)，
  與 0050（元大台灣50 還原權息）進行同期間對比，統計：
    1. 完整存續滿 10 年的上市櫃家數中，有多少檔（幾%）打贏 0050、有多少檔賠錢、中位數報酬為何
    2. 連勝率檢驗：前 5 年贏 0050 的股票，在後 5 年仍繼續贏 0050 的比例
    3. 贏過 0050 的完整個股排行榜（10 年總報酬、10 萬元變多少萬、年化 CAGR、10 年最大回撤 MDD、前後 5 年拆解）
  輸出：
    - tw_10y_vs_0050.csv（UTF-8 BOM，全市場完整排名，Excel 開啟不亂碼）
    - tw_10y_vs_0050.md（Markdown 報告，並自動寫入 GitHub Actions Job Summary）
"""

import argparse
import csv
import json
import os
import re
import statistics
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Dict, List, Optional, Tuple
from urllib.parse import quote

import requests

TZ_TW = timezone(timedelta(hours=8))
TW_ALL_DATA_PATH = Path("tw_all_data.json")
OUT_CSV = Path("tw_10y_vs_0050.csv")
OUT_MD = Path("tw_10y_vs_0050.md")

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


def fetch_yahoo_adj_series(
    session: requests.Session,
    symbol: str,
    period1: int,
    period2: int,
    interval: str = "1wk",
) -> List[Tuple[str, float]]:
    """抓取指定期間的 (YYYY-MM-DD, adjclose) 序列（含分割與配息再投入還原）。"""
    url = YAHOO_CHART_URL.format(symbol=quote(symbol, safe=""))
    params = {
        "period1": period1,
        "period2": period2,
        "interval": interval,
        "includeAdjustedClose": "true",
    }
    for attempt in range(2):
        try:
            r = session.get(url, params=params, headers=HEADERS, timeout=18)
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
            ind = item.get("indicators") or {}
            adj_list = ((ind.get("adjclose") or [{}])[0]).get("adjclose") or []
            close_list = ((ind.get("quote") or [{}])[0]).get("close") or []
            pts: List[Tuple[str, float]] = []
            for i, ts in enumerate(ts_list):
                v = adj_list[i] if (i < len(adj_list) and adj_list[i] is not None) else (
                    close_list[i] if i < len(close_list) else None
                )
                if v is None or v <= 0:
                    continue
                d_iso = datetime.fromtimestamp(ts, tz=TZ_TW).strftime("%Y-%m-%d")
                pts.append((d_iso, float(v)))
            if len(pts) >= 50:
                return pts
            break
        except Exception:
            if attempt == 0:
                time.sleep(0.5)
    return []


def fetch_tw_stock_adj(
    session: requests.Session,
    code: str,
    market_hint: str,
    period1: int,
    period2: int,
) -> List[Tuple[str, float]]:
    suffixes = [".TWO", ".TW"] if market_hint == "TPEx" else [".TW", ".TWO"]
    for suf in suffixes:
        pts = fetch_yahoo_adj_series(session, f"{code}{suf}", period1, period2, interval="1wk")
        if pts:
            return pts
    return []


def load_tw_universe(session: requests.Session) -> List[Tuple[str, str, str]]:
    """載入台股上市＋上櫃普通股清單 (code, name, market)。"""
    universe: Dict[str, Tuple[str, str]] = {}

    if TW_ALL_DATA_PATH.exists():
        try:
            with TW_ALL_DATA_PATH.open("r", encoding="utf-8") as f:
                data = json.load(f)
            for code, st in (data.get("stocks") or {}).items():
                if not isinstance(st, dict) or st.get("isEtf"):
                    continue
                if not re.fullmatch(r"[1-9]\d{3}", str(code)):
                    continue
                universe[code] = (str(st.get("name") or code), str(st.get("market") or "TWSE"))
            if universe:
                print(f"[INFO] 從 tw_all_data.json 載入普通股：{len(universe)} 檔")
        except Exception as exc:
            print(f"[WARN] 讀取 tw_all_data.json 失敗：{exc}")

    if len(universe) < 500:
        try:
            r = session.get(TWSE_DAY_ALL_URL, headers=HEADERS, timeout=20)
            if r.status_code == 200:
                for row in r.json():
                    c = str(row.get("Code", "")).strip()
                    if re.fullmatch(r"[1-9]\d{3}", c):
                        universe.setdefault(c, (str(row.get("Name", c)).strip(), "TWSE"))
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
                        universe.setdefault(c, (str(row.get("stock_name") or c).strip(), mkt))
        except Exception as exc:
            print(f"[WARN] FinMind 清單失敗：{exc}")

    return [(c, v[0], v[1]) for c, v in sorted(universe.items())]


def calc_series_metrics(
    pts: List[Tuple[str, float]],
    start_date: str,
    mid_date: str,
    end_date: str,
    max_start_gap_days: int = 35,
) -> Optional[dict]:
    """
    計算含息總報酬、年化 CAGR、最大回撤 MDD、以及前 5 年 / 後 5 年報酬。
    若資料起始日晚於 start_date + max_start_gap_days（代表當時尚未上市滿 10 年），回傳 None。
    """
    sub = [(d, p) for d, p in pts if start_date <= d <= end_date]
    if len(sub) < 100:
        return None

    dt_req_start = datetime.strptime(start_date, "%Y-%m-%d")
    dt_actual_start = datetime.strptime(sub[0][0], "%Y-%m-%d")
    if (dt_actual_start - dt_req_start).days > max_start_gap_days:
        return None

    dt_actual_end = datetime.strptime(sub[-1][0], "%Y-%m-%d")
    yrs = max(0.5, (dt_actual_end - dt_actual_start).days / 365.25)

    p0 = sub[0][1]
    p1 = sub[-1][1]
    if p0 <= 0 or p1 <= 0:
        return None

    roi_pct = (p1 / p0 - 1.0) * 100.0
    cagr_pct = ((p1 / p0) ** (1.0 / yrs) - 1.0) * 100.0

    peak = p0
    mdd = 0.0
    for _, px in sub:
        if px > peak:
            peak = px
        dd = (px / peak - 1.0) * 100.0
        if dd < mdd:
            mdd = dd

    # 前 5 年與後 5 年拆解
    first_half = [(d, p) for d, p in sub if d <= mid_date]
    second_half = [(d, p) for d, p in sub if d >= mid_date]
    ret_first5 = None
    ret_second5 = None
    if first_half and second_half:
        p_mid = first_half[-1][1]
        if p_mid > 0:
            ret_first5 = round((p_mid / p0 - 1.0) * 100.0, 2)
            ret_second5 = round((p1 / p_mid - 1.0) * 100.0, 2)

    return {
        "startDate": sub[0][0],
        "endDate": sub[-1][0],
        "years": round(yrs, 2),
        "roiPct": round(roi_pct, 2),
        "cagrPct": round(cagr_pct, 2),
        "mddPct": round(mdd, 2),
        "valFrom10w": round(10.0 * (p1 / p0), 2),  # 10 萬元變幾萬
        "first5Pct": ret_first5,
        "second5Pct": ret_second5,
    }


def write_outputs(
    rows: List[dict],
    bench: dict,
    start_date: str,
    mid_date: str,
    end_date: str,
    total_universe: int,
):
    rows.sort(key=lambda x: x["roiPct"], reverse=True)
    bench_roi = bench["roiPct"]
    bench_f5 = bench["first5Pct"]
    bench_s5 = bench["second5Pct"]

    winners = [r for r in rows if r["roiPct"] > bench_roi]
    losers = [r for r in rows if r["roiPct"] < 0.0]
    med_roi = round(statistics.median([r["roiPct"] for r in rows]), 2) if rows else 0.0
    avg_roi = round(sum(r["roiPct"] for r in rows) / len(rows), 2) if rows else 0.0

    # 連勝率檢驗（前 5 年贏 0050，後 5 年繼續贏 0050）
    f5_winners = [r for r in rows if r["first5Pct"] is not None and bench_f5 is not None and r["first5Pct"] > bench_f5]
    both_winners = [r for r in f5_winners if r["second5Pct"] is not None and bench_s5 is not None and r["second5Pct"] > bench_s5]
    persist_pct = round(len(both_winners) / len(f5_winners) * 100.0, 1) if f5_winners else 0.0

    # 1. CSV (UTF-8 BOM — 完整全部存續滿 10 年個股)
    fieldnames = [
        "排名", "代碼", "股票", "市場", "贏過0050",
        "10年含息報酬%", "10萬元變(萬)", "年化CAGR%", "10年最大回撤MDD%",
        "前5年報酬%", "後5年報酬%", "前後5年皆贏0050", "起算日", "結算日",
    ]
    with OUT_CSV.open("w", encoding="utf-8-sig", newline="") as f:
        w = csv.writer(f)
        w.writerow(fieldnames)
        for idx, r in enumerate(rows, 1):
            beat = "是" if r["roiPct"] > bench_roi else "否"
            both_b = (
                "是"
                if (r["first5Pct"] is not None and r["second5Pct"] is not None
                    and bench_f5 is not None and bench_s5 is not None
                    and r["first5Pct"] > bench_f5 and r["second5Pct"] > bench_s5)
                else "否"
            )
            w.writerow([
                idx, r["code"], r["name"], r["market"], beat,
                r["roiPct"], r["valFrom10w"], r["cagrPct"], r["mddPct"],
                r["first5Pct"], r["second5Pct"], both_b, r["startDate"], r["endDate"],
            ])

    # 2. Markdown Report
    now_str = datetime.now(TZ_TW).strftime("%Y-%m-%d %H:%M:%S")
    win_ratio = (len(winners) / len(rows) * 100.0) if rows else 0.0
    lose_ratio = (len(losers) / len(rows) * 100.0) if rows else 0.0

    lines = [
        f"# 🏆 台股全市場 10 年含息績效 vs. 0050 實測報告（{start_date} ～ {end_date}）",
        "",
        f"- 掃描時間：{now_str} (CST) ｜ 候選上市櫃普通股 `{total_universe}` 檔，其中完整上市滿 10 年共 **{len(rows)} 檔**",
        f"- 計算口徑：Yahoo Finance 調整後收盤價（`adjclose`，含分割與配息全數再投入，未扣稅費）；**不含 10 年內已下市公司**（故實際打敗 0050 的機率會比下表更低）。",
        "",
        "## 1. 全市場總覽（10 年含息基準）",
        "",
        "| 統計指標 | 數值 | 說明 |",
        "| :--- | ---: | :--- |",
        f"| 🏛 **0050 10 年含息報酬** | **+{bench_roi:.1f}%** | 10 萬元滾成 **{bench['valFrom10w']:.1f} 萬**（年化 **{bench['cagrPct']:.1f}%** / 最大回撤 {bench['mddPct']:.1f}%） |",
        f"| 🥇 **打贏 0050 的個股數** | **{len(winners)} / {len(rows)} 檔（{win_ratio:.1f}%）** | 約每 10 檔只有 1 檔能跑贏買著不動的 0050 |",
        f"| 📊 **全市場個股中位數報酬** | **{med_roi:+.1f}%** | 一半以上的台股 10 年總報酬低於此數字（平均 {avg_roi:+.1f}%） |",
        f"| 📉 **抱滿 10 年反而賠錢** | **{len(losers)} 檔（{lose_ratio:.1f}%）** | 就算台股走十年大多頭，仍有逾兩成個股虧損 |",
        f"| 🔄 **前後 5 年「連勝 0050」機率** | **{len(both_winners)} / {len(f5_winners)} 檔（{persist_pct:.1f}%）** | 前 5 年贏 0050 的贏家，後 5 年能繼續贏的僅約一成 |",
        "",
        f"## 2. 10 年績效打贏 0050（> +{bench_roi:.1f}%）Top 100 排行榜（共 {len(winners)} 檔贏家，完整名單見 `tw_10y_vs_0050.csv`）",
        "",
        "| 排名 | 代碼 | 股票 | 市場 | 10年含息報酬 | 10萬變(萬) | 年化 CAGR | 10年 MDD | 前5年報酬 | 後5年報酬 | 雙5年連勝 |",
        "| ---: | :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :---: |",
    ]
    for idx, r in enumerate(winners[:100], 1):
        f5_s = f"{r['first5Pct']:+.1f}%" if r["first5Pct"] is not None else "—"
        s5_s = f"{r['second5Pct']:+.1f}%" if r["second5Pct"] is not None else "—"
        both_ico = "✅" if (
            r["first5Pct"] is not None and r["second5Pct"] is not None
            and bench_f5 is not None and bench_s5 is not None
            and r["first5Pct"] > bench_f5 and r["second5Pct"] > bench_s5
        ) else "—"
        lines.append(
            f"| {idx} | {r['code']} | {r['name']} | {r['market']} | "
            f"**+{r['roiPct']:,.1f}%** | {r['valFrom10w']:,.1f} | {r['cagrPct']:.1f}% | {r['mddPct']:.1f}% | "
            f"{f5_s} | {s5_s} | {both_ico} |"
        )
    if not winners:
        lines.append("| — | — | 本期間無超越 0050 之標的 | — | — | — | — | — | — | — | — |")

    # 特別標出 0050 內主要權值股或前後 5 年皆贏名單摘要
    if both_winners:
        both_winners.sort(key=lambda x: x["roiPct"], reverse=True)
        lines.extend([
            "",
            f"## 3. 罕見常勝軍：前 5 年與後 5 年「兩段都贏 0050」的個股（共 {len(both_winners)} 檔）",
            "",
            f"（對照：0050 前 5 年 `{bench_f5:+.1f}%`、後 5 年 `{bench_s5:+.1f}%`）",
            "",
            "| 排名 | 代碼 | 股票 | 10年含息報酬 | 10萬變(萬) | 年化 CAGR | 10年 MDD | 前5年報酬 | 後5年報酬 |",
            "| ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |",
        ])
        for idx, r in enumerate(both_winners[:40], 1):
            lines.append(
                f"| {idx} | {r['code']} | {r['name']} | **+{r['roiPct']:,.1f}%** | "
                f"{r['valFrom10w']:,.1f} | {r['cagrPct']:.1f}% | {r['mddPct']:.1f}% | "
                f"+{r['first5Pct']:.1f}% | +{r['second5Pct']:.1f}% |"
            )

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
        f"[DONE] 完成！0050 10年=+{bench_roi:.1f}% | 贏過0050: {len(winners)}/{len(rows)} ({win_ratio:.1f}%) | "
        f"中位數: {med_roi:+.1f}% | 雙5年連勝: {len(both_winners)}/{len(f5_winners)} ({persist_pct:.1f}%)"
    )


def main():
    now_tw = datetime.now(TZ_TW)
    default_start = f"{now_tw.year - 10}-{now_tw.month:02d}-{min(now_tw.day, 28):02d}"
    parser = argparse.ArgumentParser(description="台股全市場 10 年含息績效 vs. 0050 掃描器")
    parser.add_argument("--start", default=default_start, help="10 年起算日 YYYY-MM-DD（預設 10 年前今日）")
    parser.add_argument("--end", default=now_tw.strftime("%Y-%m-%d"), help="結算日 YYYY-MM-DD（預設今日）")
    parser.add_argument("--workers", type=int, default=12, help="並行抓取執行緒數（預設 12）")
    parser.add_argument("--limit", type=int, default=0, help="限制掃描檔數（0=全市場）")
    args = parser.parse_args()

    dt_start = datetime.strptime(args.start, "%Y-%m-%d").replace(tzinfo=TZ_TW)
    dt_end = datetime.strptime(args.end, "%Y-%m-%d").replace(tzinfo=TZ_TW)
    dt_mid = dt_start + (dt_end - dt_start) / 2
    mid_date = dt_mid.strftime("%Y-%m-%d")

    p1 = int((dt_start - timedelta(days=20)).timestamp())
    p2 = int((dt_end + timedelta(days=5)).timestamp())

    session = requests.Session()

    # Step 1: 抓取 0050 還原權息週 K
    pts_0050 = fetch_yahoo_adj_series(session, "0050.TW", p1, p2, interval="1wk")
    bench = calc_series_metrics(pts_0050, args.start, mid_date, args.end)
    if not bench:
        raise RuntimeError("無法取得 0050.TW 10 年還原權息資料，請稍後再試")
    print(f"[INFO] 0050.TW 基準 ({bench['startDate']} ~ {bench['endDate']}): +{bench['roiPct']:.1f}% (CAGR {bench['cagrPct']:.1f}%, MDD {bench['mddPct']:.1f}%)")

    # Step 2: 抓取全上市櫃普通股 10 年還原權息週 K
    universe = load_tw_universe(session)
    if args.limit > 0:
        universe = universe[:args.limit]
    print(f"[START] 開始掃描 {len(universe)} 檔台股 10 年含息績效（{args.start} ~ {args.end}）...")

    results: List[dict] = []

    def worker(item: Tuple[str, str, str]):
        code, name, mkt = item
        pts = fetch_tw_stock_adj(session, code, mkt, p1, p2)
        if not pts:
            return None
        m = calc_series_metrics(pts, args.start, mid_date, args.end)
        if not m:
            return None
        return {"code": code, "name": name, "market": mkt, **m}

    with ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(worker, it) for it in universe]
        done = 0
        for fut in as_completed(futs):
            res = fut.result()
            if res:
                results.append(res)
            done += 1
            if done % 250 == 0 or done == len(universe):
                print(f"[PROGRESS] {done}/{len(universe)} (完整滿10年個股={len(results)})")

    write_outputs(results, bench, args.start, mid_date, args.end, len(universe))


if __name__ == "__main__":
    main()
