#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
TW-Alpha 每日 17:00 盤後日結抓取腳本 (fetch_daily_data.py)
資料來源：
  1. 證交所 TWSE OpenAPI (STOCK_DAY_ALL)：一次取得全市場真實收盤價、漲跌與成交量
  2. 證交所 TWSE RWD T86：取得全市場當日三大法人買賣超張數
  3. FinMind REST API v4：補齊近 380 日 K 線、近 20 日法人、近 6 季財報與近 12 個月營收
演算法：
  對齊 Mark Minervini SEPA / 市場先生嚴格版 VCP（Stage 2 五大條件 + ZigZag 真實波段收縮）
輸出：
  ./data.json（供 GitHub Pages 上的 index.html 秒開讀取）
"""

import json
import os
import sys
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import requests

TZ_TW = timezone(timedelta(hours=8))
DATA_PATH = Path("data.json")
FINMIND_TOKEN = os.environ.get("FINMIND_TOKEN", "").strip()
FINMIND_API = "https://api.finmindtrade.com/api/v4/data"
TWSE_DAY_ALL_URL = "https://openapi.twse.com.tw/v1/exchangeReport/STOCK_DAY_ALL"
TWSE_T86_URL = "https://www.twse.com.tw/rwd/zh/fund/T86"

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
    ),
    "Accept": "application/json, text/plain, */*",
}

# 0050 完整 50 檔成分股清單（代號: (名稱, 產業)）
ETF_0050_STOCKS: Dict[str, Tuple[str, str]] = {
    "2330": ("台積電", "半導體"), "2345": ("智邦", "網通AI"), "2383": ("台光電", "PCB材料"),
    "2308": ("台達電", "電源散熱"), "3017": ("奇鋐", "AI散熱"), "6669": ("緯穎", "AI伺服器"),
    "2317": ("鴻海", "電子代工"), "2454": ("聯發科", "IC設計"), "2382": ("廣達", "AI伺服器"),
    "3711": ("日月光投控", "封測"), "2303": ("聯電", "晶圓代工"), "2412": ("中華電", "電信"),
    "2881": ("富邦金", "金融"), "2882": ("國泰金", "金融"), "2891": ("中信金", "金融"),
    "3231": ("緯創", "AI伺服器"), "2357": ("華碩", "電腦品牌"), "2379": ("瑞昱", "IC設計"),
    "3034": ("聯詠", "IC設計"), "2327": ("國巨", "被動元件"), "3008": ("大立光", "光學鏡頭"),
    "2603": ("長榮", "航運"), "1216": ("統一", "食品"), "2395": ("研華", "工業電腦"),
    "3661": ("世芯-KY", "ASIC設計"), "2886": ("兆豐金", "金融"), "2884": ("玉山金", "金融"),
    "2885": ("元大金", "金融"), "2892": ("第一金", "金融"), "2880": ("華南金", "金融"),
    "5880": ("合庫金", "金融"), "2890": ("永豐金", "金融"), "2883": ("凱基金", "金融"),
    "2887": ("台新金", "金融"), "2801": ("彰銀", "金融"), "2002": ("中鋼", "鋼鐵"),
    "2609": ("陽明", "航運"), "2615": ("萬海", "航運"), "2207": ("和泰車", "汽車"),
    "2912": ("統一超", "通路"), "3045": ("台灣大", "電信"), "4904": ("遠傳", "電信"),
    "2301": ("光寶科", "電源AI"), "5871": ("中租-KY", "租賃"), "1301": ("台塑", "塑化"),
    "1303": ("南亞", "塑化電子"), "1326": ("台化", "塑化"), "1101": ("台泥", "水泥綠能"),
    "2353": ("宏碁", "PC品牌"), "4938": ("和碩", "電子代工"),
}

# 預設主動型 ETF 清單（若既有 data.json 內已有資料會優先保留）
DEFAULT_ACTIVE_ETFS = {
    "00980A": {"name": "主動野村臺灣優選", "trades": {}},
    "00981A": {"name": "主動統一台股增長", "trades": {}},
    "00982A": {"name": "主動群益台灣強棒", "trades": {}},
    "00984A": {"name": "主動安聯台灣高息", "trades": {}},
    "00985A": {"name": "主動野村台灣50", "trades": {}},
    "00986A": {"name": "主動台新龍頭成長", "trades": {}},
    "00987A": {"name": "主動台新優勢成長", "trades": {}},
    "00990A": {"name": "主動元大AI新經濟", "trades": {}},
    "00992A": {"name": "主動群益科技創新", "trades": {}},
}

# 嚴格版 VCP 預設參數（對齊 index.html）
VCP_PARAMS = {
    "maxFinal": 8.0,
    "decayRatio": 0.75,
    "volMult": 1.3,
    "minDays": 15,
    "stopPct": 7.0,
}


def safe_float(val) -> Optional[float]:
    if val is None:
        return None
    s = str(val).strip().replace(",", "").replace("+", "")
    if not s or s in ("--", "-", "N/A", "X0.00"):
        return None
    # TWSE Change 欄有時會帶前綴 'X' 表示除權息不比價
    if s.startswith("X"):
        s = s[1:].strip()
    try:
        return float(s)
    except ValueError:
        return None


def parse_roc_date(roc_str: str) -> Optional[str]:
    """將民國日期（例如 '1151222' 或 '115/12/22'）轉為 'YYYY-MM-DD'。"""
    if not roc_str:
        return None
    s = str(roc_str).strip().replace("/", "").replace("-", "")
    if len(s) == 7 and s.isdigit():
        year = int(s[:3]) + 1911
        return f"{year:04d}-{s[3:5]}-{s[5:7]}"
    if len(s) == 8 and s.isdigit():
        return f"{s[:4]}-{s[4:6]}-{s[6:8]}"
    return None


def load_existing_data() -> dict:
    if not DATA_PATH.exists():
        return {}
    try:
        with DATA_PATH.open("r", encoding="utf-8") as f:
            return json.load(f)
    except Exception as exc:
        print(f"[WARN] 無法讀取既有 data.json：{exc}")
        return {}


def fetch_twse_day_all(session: requests.Session) -> Tuple[Dict[str, dict], Optional[str]]:
    """一次抓取 TWSE 全市場最新收盤報價。"""
    out: Dict[str, dict] = {}
    market_date: Optional[str] = None
    try:
        r = session.get(TWSE_DAY_ALL_URL, headers=HEADERS, timeout=20)
        r.raise_for_status()
        rows = r.json()
        if not isinstance(rows, list):
            return out, market_date
        for row in rows:
            code = str(row.get("Code", "")).strip()
            if not code:
                continue
            close = safe_float(row.get("ClosingPrice"))
            if close is None or close <= 0:
                continue
            open_p = safe_float(row.get("OpeningPrice")) or close
            high_p = safe_float(row.get("HighestPrice")) or close
            low_p = safe_float(row.get("LowestPrice")) or close
            chg = safe_float(row.get("Change"))
            if chg is None:
                chg = 0.0
            vol_shares = safe_float(row.get("TradeVolume")) or 0.0
            prev_c = close - chg
            chg_pct = round((chg / prev_c) * 100.0, 2) if prev_c > 0 else 0.0
            if market_date is None and row.get("Date"):
                market_date = parse_roc_date(str(row.get("Date")))
            out[code] = {
                "code": code,
                "name": str(row.get("Name", "")).strip(),
                "date": market_date or datetime.now(TZ_TW).strftime("%Y-%m-%d"),
                "open": round(open_p, 2),
                "high": round(high_p, 2),
                "low": round(low_p, 2),
                "close": round(close, 2),
                "change": round(chg, 2),
                "changePct": chg_pct,
                "volume": int(round(vol_shares / 1000.0)),  # 換算為「張」
            }
        print(f"[INFO] TWSE STOCK_DAY_ALL 成功取得 {len(out)} 檔報價（日期：{market_date}）")
    except Exception as exc:
        print(f"[WARN] TWSE STOCK_DAY_ALL 抓取失敗：{exc}")
    return out, market_date


def fetch_twse_t86(session: requests.Session, date_iso: str) -> Dict[str, dict]:
    """抓取指定交易日（YYYY-MM-DD）的 TWSE 三大法人買賣超（單位：張）。"""
    out: Dict[str, dict] = {}
    ymd = date_iso.replace("-", "")
    try:
        r = session.get(
            TWSE_T86_URL,
            params={"response": "json", "selectType": "ALLBUT0999", "date": ymd},
            headers=HEADERS,
            timeout=20,
        )
        r.raise_for_status()
        payload = r.json()
        if payload.get("stat") != "OK" or not payload.get("data"):
            print(f"[INFO] TWSE T86 ({date_iso}) 無資料或休市：{payload.get('stat')}")
            return out
        fields = [str(x) for x in payload.get("fields", [])]

        def find_col(keyword_list: List[str], fallback: int) -> int:
            for idx, name in enumerate(fields):
                if all(kw in name for kw in keyword_list):
                    return idx
            return fallback

        c_foreign = find_col(["外陸資買賣超"], 4)
        c_foreign_dealer = find_col(["外資自營商買賣超"], 7)
        c_trust = find_col(["投信買賣超"], 10)
        c_dealer = find_col(["自營商買賣超"], 11)
        c_total = find_col(["三大法人買賣超"], -1)

        for row in payload["data"]:
            code = str(row[0]).strip()
            if not code:
                continue
            f_net = ((safe_float(row[c_foreign]) or 0.0) + (safe_float(row[c_foreign_dealer]) or 0.0)) / 1000.0
            t_net = (safe_float(row[c_trust]) or 0.0) / 1000.0
            d_net = (safe_float(row[c_dealer]) or 0.0) / 1000.0
            tot_net = (safe_float(row[c_total]) / 1000.0) if (0 <= c_total < len(row) and safe_float(row[c_total]) is not None) else (f_net + t_net + d_net)
            out[code] = {
                "date": date_iso,
                "foreign": round(f_net, 1),
                "trust": round(t_net, 1),
                "dealer": round(d_net, 1),
                "total": round(tot_net, 1),
            }
        print(f"[INFO] TWSE T86 ({date_iso}) 成功取得 {len(out)} 檔三大法人")
    except Exception as exc:
        print(f"[WARN] TWSE T86 ({date_iso}) 抓取失敗：{exc}")
    return out


def fetch_finmind(
    session: requests.Session,
    dataset: str,
    stock_id: str,
    start_date: str,
    end_date: Optional[str] = None,
) -> Optional[List[dict]]:
    """呼叫 FinMind REST API v4，含重試與額度保護。"""
    params = {
        "dataset": dataset,
        "data_id": stock_id,
        "start_date": start_date,
    }
    if end_date:
        params["end_date"] = end_date
    if FINMIND_TOKEN:
        params["token"] = FINMIND_TOKEN

    for attempt in range(2):
        try:
            r = session.get(FINMIND_API, params=params, headers=HEADERS, timeout=20)
            if r.status_code == 429 or r.status_code == 402:
                print(f"[WARN] FinMind 觸發限流 ({r.status_code})：{dataset} {stock_id}")
                return None
            r.raise_for_status()
            body = r.json()
            if body.get("status") != 200:
                msg = body.get("msg", "")
                if "upper limit" in str(msg).lower() or "token" in str(msg).lower():
                    print(f"[WARN] FinMind 額度訊息：{msg}")
                    return None
                return []
            return body.get("data", []) or []
        except Exception as exc:
            if attempt == 0:
                time.sleep(0.8)
            else:
                print(f"[WARN] FinMind 失敗 ({dataset} {stock_id}): {exc}")
    return None


def parse_finmind_ohlc(rows: List[dict]) -> List[dict]:
    out = []
    for r in rows:
        close = safe_float(r.get("close"))
        if close is None or close <= 0:
            continue
        out.append({
            "date": str(r.get("date", ""))[:10],
            "open": round(safe_float(r.get("open")) or close, 2),
            "high": round(safe_float(r.get("max")) or close, 2),
            "low": round(safe_float(r.get("min")) or close, 2),
            "close": round(close, 2),
            "volume": int(round((safe_float(r.get("Trading_Volume")) or 0.0) / 1000.0)),
        })
    out.sort(key=lambda x: x["date"])
    return out


def parse_finmind_inst(rows: List[dict]) -> List[dict]:
    by_date: Dict[str, dict] = {}
    for r in rows:
        d = str(r.get("date", ""))[:10]
        if not d:
            continue
        if d not in by_date:
            by_date[d] = {"date": d, "foreign": 0.0, "trust": 0.0, "dealer": 0.0, "total": 0.0}
        net_lots = ((safe_float(r.get("buy")) or 0.0) - (safe_float(r.get("sell")) or 0.0)) / 1000.0
        name = str(r.get("name", ""))
        if name in ("Foreign_Investor", "Foreign_Dealer_Self"):
            by_date[d]["foreign"] += net_lots
        elif name == "Investment_Trust":
            by_date[d]["trust"] += net_lots
        else:
            by_date[d]["dealer"] += net_lots
    result = []
    for d in sorted(by_date.keys(), reverse=True)[:20]:
        item = by_date[d]
        f_v = round(item["foreign"], 1)
        t_v = round(item["trust"], 1)
        d_v = round(item["dealer"], 1)
        result.append({
            "date": d,
            "foreign": f_v,
            "trust": t_v,
            "dealer": d_v,
            "total": round(f_v + t_v + d_v, 1),
        })
    return result


def date_to_quarter(date_str: str) -> str:
    try:
        y, m = int(date_str[:4]), int(date_str[5:7])
        q = (m - 1) // 3 + 1
        return f"{y}Q{q}"
    except Exception:
        return date_str[:7]


def parse_finmind_financials(rows: List[dict]) -> List[dict]:
    by_date: Dict[str, Dict[str, float]] = {}
    for r in rows:
        d = str(r.get("date", ""))[:10]
        t = str(r.get("type", ""))
        v = safe_float(r.get("value"))
        if d and t and v is not None:
            by_date.setdefault(d, {})[t] = v
    out = []
    for d in sorted(by_date.keys(), reverse=True)[:6]:
        vals = by_date[d]
        rev = vals.get("Revenue")
        gp = vals.get("GrossProfit")
        oi = vals.get("OperatingIncome")
        eps = vals.get("EPS")
        out.append({
            "quarter": date_to_quarter(d),
            "revenue": round(rev / 1e8, 2) if rev else None,
            "grossMargin": round(gp / rev * 100.0, 2) if (rev and gp is not None) else None,
            "opMargin": round(oi / rev * 100.0, 2) if (rev and oi is not None) else None,
            "eps": round(eps, 2) if eps is not None else None,
        })
    return out


def parse_finmind_monthly_rev(rows: List[dict]) -> List[dict]:
    rev_map: Dict[str, float] = {}
    parsed = []
    for r in rows:
        y = r.get("revenue_year")
        m = r.get("revenue_month")
        rev = safe_float(r.get("revenue"))
        if y is None or m is None or rev is None:
            continue
        yi, mi = int(y), int(m)
        ym = f"{yi:04d}-{mi:02d}"
        rev_map[ym] = rev
        parsed.append((yi, mi, ym, rev))
    parsed.sort(key=lambda x: x[2])
    out = []
    for yi, mi, ym, rev in reversed(parsed[-12:]):
        prev_y = f"{yi - 1:04d}-{mi:02d}"
        prev_m = f"{yi - 1:04d}-12" if mi == 1 else f"{yi:04d}-{mi - 1:02d}"
        yoy = round((rev / rev_map[prev_y] - 1.0) * 100.0, 2) if rev_map.get(prev_y) else None
        mom = round((rev / rev_map[prev_m] - 1.0) * 100.0, 2) if rev_map.get(prev_m) else None
        out.append({
            "month": ym,
            "revenue": round(rev / 1e8, 2),
            "yoy": yoy,
            "mom": mom,
        })
    return out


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
    """與 index.html 一致的嚴格版 VCP 曲線演算法（SEPA Stage 2 + ZigZag 收縮）。"""
    n = len(ohlc)
    if n < 60:
        return {
            "status": "none",
            "label": "資料不足",
            "stage2": False,
            "contractions": [],
            "pivot": None,
            "stopLoss": None,
            "volRatio": 1.0,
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

    stage2 = bool(
        c50 and c150 and c200 and c200_prev
        and last_c > c150 and last_c > c200
        and c150 > c200
        and c200 > c200_prev
        and last_c > c50
        and last_c >= hi52 * 0.75
        and last_c >= lo52 * 1.30
    )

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
            prev_w = seq[-1]
            cur_w = waves[k]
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

    avg_vol50 = vma50[-1] or (sum(vols[-min(n, 20):]) / min(n, 20))
    rec_slice = vols[-5:-1] if n >= 6 else vols[-1:]
    recent_vol = sum(rec_slice) / max(1, len(rec_slice))
    vol_ratio = (vols[-1] / avg_vol50) if avg_vol50 > 0 else 1.0
    dry_up = recent_vol < avg_vol50 * 0.95 if avg_vol50 > 0 else False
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
    label = "無 VCP 型態"
    if stage2 and len(valid_seq) >= 2 and tight and span_ok and higher_lows:
        if last_c >= pivot and vol_ratio >= params["volMult"]:
            status = "breakout"
            label = "🔥 VCP 突破"
        elif last_c >= pivot * 0.93 and dry_up:
            status = "watch"
            label = "🎯 VCP 蓄勢"

    return {
        "status": status,
        "label": label,
        "stage2": stage2,
        "contractions": [f"-{w['depth']:.1f}%" for w in valid_seq],
        "pivot": round(pivot, 2) if pivot is not None else None,
        "stopLoss": round(stop_loss, 2) if stop_loss is not None else None,
        "volRatio": round(vol_ratio, 2),
    }


def merge_ohlc(existing: List[dict], new_bars: List[dict], max_bars: int = 260) -> List[dict]:
    by_date = {b["date"]: b for b in existing if isinstance(b, dict) and b.get("date")}
    for b in new_bars:
        if b.get("date") and b.get("close", 0) > 0:
            by_date[b["date"]] = b
    merged = [by_date[d] for d in sorted(by_date.keys())]
    return merged[-max_bars:]


def merge_inst(existing: List[dict], new_rows: List[dict], max_days: int = 20) -> List[dict]:
    by_date = {r["date"]: r for r in existing if isinstance(r, dict) and r.get("date")}
    for r in new_rows:
        if r.get("date"):
            by_date[r["date"]] = r
    return [by_date[d] for d in sorted(by_date.keys(), reverse=True)[:max_days]]


def main():
    now_tw = datetime.now(TZ_TW)
    today_iso = now_tw.strftime("%Y-%m-%d")
    start_price_full = (now_tw - timedelta(days=390)).strftime("%Y-%m-%d")
    start_inst_short = (now_tw - timedelta(days=40)).strftime("%Y-%m-%d")
    start_fin = (now_tw - timedelta(days=760)).strftime("%Y-%m-%d")
    start_rev = (now_tw - timedelta(days=800)).strftime("%Y-%m-%d")

    existing = load_existing_data()
    old_stocks = existing.get("stocks", {}) if isinstance(existing.get("stocks"), dict) else {}

    session = requests.Session()

    # 1. 抓全市場最新收盤價（TWSE STOCK_DAY_ALL，單一請求無需 Token）
    twse_quotes, market_date = fetch_twse_day_all(session)
    data_date = market_date or existing.get("date") or today_iso

    # 2. 抓當日三大法人（TWSE T86，單一請求無需 Token）
    twse_inst = fetch_twse_t86(session, data_date)

    # 判斷本次是否還需要從 FinMind 抓全量歷史 / 財報
    # （若已有 >= 200 根真實歷史 K 線且月份未變，增量更新節省額度）
    is_monday_or_first = (now_tw.weekday() == 0) or (len(old_stocks) < 40)
    fm_rate_limited = False
    fm_hits = 0

    stocks_out: Dict[str, dict] = {}
    target_codes = list(ETF_0050_STOCKS.keys())

    for idx, code in enumerate(target_codes):
        name, sector = ETF_0050_STOCKS[code]
        old_s = old_stocks.get(code, {}) if isinstance(old_stocks.get(code), dict) else {}
        old_ohlc = old_s.get("ohlc", []) if isinstance(old_s.get("ohlc"), list) else []
        old_inst = old_s.get("institutional", []) if isinstance(old_s.get("institutional"), list) else []
        old_fin = old_s.get("financials", []) if isinstance(old_s.get("financials"), list) else []
        old_rev = old_s.get("monthlyRevenue", []) if isinstance(old_s.get("monthlyRevenue"), list) else []

        # 過濾掉測試範例日期（判斷是否已有真實長度歷史）
        need_full_ohlc = len(old_ohlc) < 200 or str(existing.get("source", "")).startswith("盤後日結測試範例")
        if str(existing.get("source", "")).startswith("盤後日結測試範例"):
            old_ohlc, old_inst, old_fin, old_rev = [], [], [], []

        new_ohlc: List[dict] = []
        new_inst: List[dict] = []
        new_fin = old_fin
        new_rev = old_rev

        if not fm_rate_limited:
            # 抓取日 K 線（首次抓 390 天，之後增量抓近 20 天）
            sd_p = start_price_full if need_full_ohlc else (now_tw - timedelta(days=20)).strftime("%Y-%m-%d")
            p_rows = fetch_finmind(session, "TaiwanStockPrice", code, sd_p)
            if p_rows is None:
                fm_rate_limited = True
            elif p_rows:
                new_ohlc = parse_finmind_ohlc(p_rows)
                fm_hits += 1

            # 抓取三大法人（若沒被限流）
            if not fm_rate_limited and (len(old_inst) < 15 or not twse_inst.get(code)):
                i_rows = fetch_finmind(session, "TaiwanStockInstitutionalInvestorsBuySell", code, start_inst_short)
                if i_rows is None:
                    fm_rate_limited = True
                elif i_rows:
                    new_inst = parse_finmind_inst(i_rows)

            # 財報與月營收：首次、資料缺漏或每週一更新（避免每日浪費額度）
            if not fm_rate_limited and (len(old_fin) < 4 or is_monday_or_first):
                f_rows = fetch_finmind(session, "TaiwanStockFinancialStatements", code, start_fin)
                if f_rows is None:
                    fm_rate_limited = True
                elif f_rows:
                    new_fin = parse_finmind_financials(f_rows)

            if not fm_rate_limited and (len(old_rev) < 6 or is_monday_or_first):
                r_rows = fetch_finmind(session, "TaiwanStockMonthRevenue", code, start_rev)
                if r_rows is None:
                    fm_rate_limited = True
                elif r_rows:
                    new_rev = parse_finmind_monthly_rev(r_rows)

            # 免費額度友善間隔
            time.sleep(0.15 if FINMIND_TOKEN else 0.45)

        # 合併 TWSE 最新當日 K 棒（確保收盤價與漲跌幅與證交所一致）
        q = twse_quotes.get(code)
        if q:
            new_ohlc.append({
                "date": q["date"],
                "open": q["open"],
                "high": q["high"],
                "low": q["low"],
                "close": q["close"],
                "volume": q["volume"],
            })
        merged_ohlc = merge_ohlc(old_ohlc, new_ohlc, max_bars=260)

        # 合併 TWSE T86 當日法人
        if twse_inst.get(code):
            new_inst.append(twse_inst[code])
        merged_inst = merge_inst(old_inst, new_inst, max_days=20)

        # 決定列表收盤價／漲跌幅／成交量
        if q:
            price, chg, chg_pct, vol = q["close"], q["change"], q["changePct"], q["volume"]
        elif merged_ohlc:
            last_b = merged_ohlc[-1]
            prev_b = merged_ohlc[-2] if len(merged_ohlc) >= 2 else last_b
            price = last_b["close"]
            chg = round(price - prev_b["close"], 2)
            chg_pct = round(chg / prev_b["close"] * 100.0, 2) if prev_b["close"] else 0.0
            vol = last_b["volume"]
        else:
            price = old_s.get("close", old_s.get("price", 0.0))
            chg = old_s.get("change", 0.0)
            chg_pct = old_s.get("changePct", 0.0)
            vol = old_s.get("volume", 0)

        vcp = analyze_strict_vcp(merged_ohlc, VCP_PARAMS)

        stocks_out[code] = {
            "code": code,
            "name": name,
            "sector": sector,
            "price": price,
            "close": price,
            "change": chg,
            "changePct": chg_pct,
            "volume": vol,
            "vcp": vcp,
            "ohlc": merged_ohlc,
            "institutional": merged_inst,
            "financials": new_fin,
            "monthlyRevenue": new_rev,
        }

        if (idx + 1) % 10 == 0:
            print(f"[INFO] 進度 {idx + 1}/{len(target_codes)}（FinMind 命中 {fm_hits} 檔）")

    # 3. 保留主動型 ETF 既有追蹤明細，並同步最新收盤價與漲跌幅
    #    （註：主動式 ETF 每日 PCF 持股增減須各投信官網爬蟲，後續可再擴充模組）
    active_etfs = existing.get("active_etfs")
    if not isinstance(active_etfs, dict) or not active_etfs:
        active_etfs = DEFAULT_ACTIVE_ETFS

    union_map: Dict[str, dict] = {}
    for etf_code, info in active_etfs.items():
        trades = info.get("trades", {}) if isinstance(info, dict) else {}
        for s_code, net_lots in trades.items():
            lots = float(net_lots)
            st = stocks_out.get(s_code, {})
            if s_code not in union_map:
                union_map[s_code] = {
                    "code": s_code,
                    "name": st.get("name") or s_code,
                    "price": st.get("close", 0),
                    "changePct": st.get("changePct", 0),
                    "totalNetLots": 0,
                    "buyers": [],
                }
            union_map[s_code]["totalNetLots"] += lots
            union_map[s_code]["buyers"].append({"etf": etf_code, "lots": lots})

    for item in union_map.values():
        item["totalNetLots"] = round(item["totalNetLots"], 1)
        item["buyers"].sort(key=lambda x: x["lots"], reverse=True)

    active_etf_union = sorted(union_map.values(), key=lambda x: x["totalNetLots"], reverse=True)

    # 4. 決定資料來源標示
    src_parts = []
    if twse_quotes:
        src_parts.append(f"TWSE OpenAPI ({len(twse_quotes)}檔)")
    if twse_inst:
        src_parts.append("TWSE T86 法人")
    if fm_hits > 0:
        src_parts.append(f"FinMind v4 ({fm_hits}檔)")
    if fm_rate_limited:
        src_parts.append("FinMind 達限流已沿用快取")
    source_desc = " + ".join(src_parts) if src_parts else "沿用既有快取資料（外部 API 暫無回應）"

    payload = {
        "version": "2.0",
        "date": data_date,
        "updated_at": now_tw.strftime("%Y-%m-%d %H:%M:%S"),
        "source": source_desc,
        "stocks": stocks_out,
        "active_etfs": active_etfs,
        "active_etf_union": active_etf_union,
    }

    with DATA_PATH.open("w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, separators=(",", ":"))

    size_kb = DATA_PATH.stat().st_size / 1024.0
    print(f"[DONE] 已輸出 data.json ({size_kb:.1f} KB) | 股數: {len(stocks_out)} | 日期: {data_date} | 來源: {source_desc}")


if __name__ == "__main__":
    main()
