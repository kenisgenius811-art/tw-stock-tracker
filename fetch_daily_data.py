#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
TW-Alpha 台美股領航終端 v7.9 盤後抓取腳本 (fetch_daily_data.py)
支援執行模式：
  - python fetch_daily_data.py              （預設 --mode all，同時更新台股＋美股）
  - python fetch_daily_data.py --mode tw    （僅更新台股 data.json 與主動 ETF 快照）
  - python fetch_daily_data.py --mode us    （僅更新美股 us_data.json：標普500 ＋ SOXX）

資料來源：
  [台股 data.json]
    1. TWSE OpenAPI (STOCK_DAY_ALL)：上市全市場收盤價、漲跌、成交量
    2. TPEx OpenAPI：上櫃全市場收盤價、漲跌、成交量
    3. TWSE RWD T86：上市三大法人買賣超＋全市場投信買超前 30 名
    4. 台灣主動型 ETF 每日持股異動（15 檔，三層免費備援＋跨日快照防空值覆蓋）：
       xiaoyu-etf.pages.dev → etfinfo.tw → MoneyDJ Basic0007B
    5. 0050 全 50 檔 ＋ 主動 ETF 買賣池前 110 檔 ＋ T86 額外 20 檔：
       FinMind v4（主）＋ Yahoo Finance v8（備援）補齊 K 線並計算嚴格版 VCP

  [美股 us_data.json — 鎖定 標普500 (S&P 500) 與 SOXX 兩大候選池]
    1. 成分股清單：
       - S&P 500：GitHub datasets CSV → Wikipedia 備援 → 內建核心清單
       - SOXX：iShares 官方 CSV → 內建核心清單
       - 另納入大盤與半導體基準 ETF：SPY、SOXX
    2. 歷史日 K 線：Yahoo Finance v8 Chart API（免 Token，多執行緒抓取近 2 年日 K）
    3. 數據分析與 VCP 篩選：
       - Mark Minervini SEPA 嚴格版 VCP（Stage 2 五大條件 ＋ ZigZag 波浪收斂 T1→T2→T3）
       - 動能與強度分析：RS 相對強度百分位 (1~99)、1M / 3M / 6M / YTD 報酬、
         距 52 週高低點、14 日 ATR%、20 日均成交額 ($M)、MA50/150/200 排列
    4. 輕量化輸出：全部標的皆含即時報價、完整 VCP 檢核與數據分析；
       內嵌 260 日精簡 K 線於 SPY/SOXX、SOXX 全成分股、所有 VCP 突破/蓄勢股及核心權值股。
"""

import argparse
import csv
import io
import json
import os
import re
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

import requests

try:
    from bs4 import BeautifulSoup
    HAS_BS4 = True
except ImportError:
    HAS_BS4 = False

TZ_TW = timezone(timedelta(hours=8))
DATA_PATH = Path("data.json")
US_DATA_PATH = Path("us_data.json")
TW_ALL_DATA_PATH = Path("tw_all_data.json")
TW_FIN_DATA_PATH = Path("tw_fin_data.json")
SNAPSHOT_PATH = Path("etf_snapshots.json")
INST_HIST_PATH = Path("tw_inst_history.json")

FINMIND_TOKEN = os.environ.get("FINMIND_TOKEN", "").strip()
US_SCAN_LIMIT = int(os.environ.get("US_SCAN_LIMIT", "530"))
TW_ALL_VCP_LIMIT = int(os.environ.get("TW_ALL_VCP_LIMIT", "800"))
INST_TARGET_DAYS = int(os.environ.get("INST_TARGET_DAYS", "65"))  # 近 3 個月（約 65 個交易日）

FINMIND_API = "https://api.finmindtrade.com/api/v4/data"
TWSE_DAY_ALL_URL = "https://openapi.twse.com.tw/v1/exchangeReport/STOCK_DAY_ALL"
TPEX_DAY_ALL_URL = "https://www.tpex.org.tw/openapi/v1/tpex_mainboard_daily_close_quotes"
TWSE_T86_URL = "https://www.twse.com.tw/rwd/zh/fund/T86"
TWSE_MARGIN_OPENAPI_URL = "https://openapi.twse.com.tw/v1/exchangeReport/MI_MARGN"
TWSE_MARGIN_RWD_URL = "https://www.twse.com.tw/rwd/zh/marginTrading/MI_MARGN"
TPEX_MARGIN_OPENAPI_URL = "https://www.tpex.org.tw/openapi/v1/tpex_mainboard_margin_balance"
TPEX_3INSTI_OPENAPI_URL = "https://www.tpex.org.tw/openapi/v1/tpex_3insti_daily_trading"
MOPS_INCOME_URLS = [
    "https://mopsov.twse.com.tw/mops/web/ajax_t163sb04",
    "https://mops.twse.com.tw/mops/web/ajax_t163sb04",
]
TWSE_FIN_OPENAPI_URLS = [
    "https://openapi.twse.com.tw/v1/opendata/t187ap06_L_ci",
    "https://openapi.twse.com.tw/v1/opendata/t187ap06_L_basi",
    "https://openapi.twse.com.tw/v1/opendata/t187ap06_L_fh",
    "https://openapi.twse.com.tw/v1/opendata/t187ap06_L_ins",
    "https://openapi.twse.com.tw/v1/opendata/t187ap06_L_bd",
    "https://openapi.twse.com.tw/v1/opendata/t187ap06_L_mim",
]
YAHOO_CHART_URL = "https://query1.finance.yahoo.com/v8/finance/chart/{symbol}"

SP500_CSV_URL = "https://raw.githubusercontent.com/datasets/s-and-p-500-companies/main/data/constituents.csv"
SP500_WIKI_URL = "https://en.wikipedia.org/wiki/List_of_S%26P_500_companies"
ISHARES_SOXX_CSV_URL = (
    "https://www.ishares.com/us/products/239705/ishares-phlx-semiconductor-etf/"
    "1467271812596.ajax?fileType=csv&fileName=SOXX_holdings&dataType=fund"
)

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36"
    ),
    "Accept": "application/json, text/html, text/csv, text/plain, */*",
    "Accept-Language": "zh-TW,zh;q=0.9,en;q=0.8",
}

# 0050 完整 50 檔成分股
ETF_0050_STOCKS: Dict[str, Tuple[str, str]] = {
    "2330": ("台積電", "半導體"), "2345": ("智邦", "網通AI"), "2383": ("台光電", "PCB材料"),
    "2308": ("台達電", "電源散熱"), "3017": ("奇鋐", "AI散熱"), "6669": ("緯穎", "AI伺服器"),
    "2317": ("鴻海", "電子代工"), "2454": ("聯發科", "IC設計"), "2382": ("廣達", "AI伺服器"),
    "3711": ("日月光投控", "封測"), "2303": ("聯電", "晶圓代工"), "2412": ("中華電", "電信"),
    "2881": ("富邦金", "金融"), "2882": ("國泰金", "金融"), "2891": ("中信金", "金融"),
    "3231": ("緯創", "AI伺服器"), "2357": ("華碩", "電腦品牌"), "2379": ("瑞昱", "IC設計"),
    "3034": ("聯詠", "IC設計"), "2327": ("國巨*", "被動元件"), "3008": ("大立光", "光學鏡頭"),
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

# 15 檔台灣主流股票型主動式 ETF
ACTIVE_ETF_TARGETS: Dict[str, str] = {
    "00980A": "主動野村臺灣優選",
    "00981A": "主動統一台股增長",
    "00982A": "主動群益台灣強棒",
    "00984A": "主動安聯台灣高息",
    "00985A": "主動野村台灣50",
    "00986A": "主動台新龍頭成長",
    "00987A": "主動台新優勢成長",
    "00990A": "主動元大AI新經濟",
    "00991A": "主動復華未來50",
    "00992A": "主動群益科技創新",
    "00400A": "主動國泰動能高息",
    "00403A": "主動統一升級50",
    "00405A": "主動富邦台灣龍耀",
    "00406A": "主動中信台灣收益",
    "00407A": "主動凱基台灣",
}

# 美股備援清單（當動態抓 S&P 500 / SOXX CSV 失敗時啟用）
FALLBACK_SP500: List[Tuple[str, str, str]] = [
    ("AAPL", "Apple", "科技"), ("MSFT", "Microsoft", "科技"), ("NVDA", "NVIDIA", "半導體"),
    ("AMZN", "Amazon", "非必需消費"), ("GOOGL", "Alphabet A", "通訊服務"), ("META", "Meta Platforms", "通訊服務"),
    ("BRK-B", "Berkshire Hathaway", "金融"), ("AVGO", "Broadcom", "半導體"), ("TSLA", "Tesla", "非必需消費"),
    ("LLY", "Eli Lilly", "醫療保健"), ("JPM", "JPMorgan Chase", "金融"), ("V", "Visa", "金融"),
    ("WMT", "Walmart", "必需消費"), ("XOM", "Exxon Mobil", "能源"), ("MA", "Mastercard", "金融"),
    ("UNH", "UnitedHealth", "醫療保健"), ("COST", "Costco", "必需消費"), ("ORCL", "Oracle", "科技"),
    ("PG", "Procter & Gamble", "必需消費"), ("HD", "Home Depot", "非必需消費"), ("JNJ", "Johnson & Johnson", "醫療保健"),
    ("NFLX", "Netflix", "通訊服務"), ("BAC", "Bank of America", "金融"), ("ABBV", "AbbVie", "醫療保健"),
    ("CRM", "Salesforce", "科技"), ("KO", "Coca-Cola", "必需消費"), ("TMUS", "T-Mobile US", "通訊服務"),
    ("CVX", "Chevron", "能源"), ("MRK", "Merck", "醫療保健"), ("AMD", "AMD", "半導體"),
    ("PEP", "PepsiCo", "必需消費"), ("CSCO", "Cisco", "科技"), ("TMO", "Thermo Fisher", "醫療保健"),
    ("ACN", "Accenture", "科技"), ("LIN", "Linde", "原物料"), ("ABT", "Abbott Labs", "醫療保健"),
    ("ADBE", "Adobe", "科技"), ("MCD", "McDonald's", "非必需消費"), ("WFC", "Wells Fargo", "金融"),
    ("PM", "Philip Morris", "必需消費"), ("TXN", "Texas Instruments", "半導體"), ("QCOM", "Qualcomm", "半導體"),
    ("NOW", "ServiceNow", "科技"), ("ISRG", "Intuitive Surgical", "醫療保健"), ("GE", "GE Aerospace", "工業"),
    ("INTU", "Intuit", "科技"), ("IBM", "IBM", "科技"), ("CAT", "Caterpillar", "工業"),
    ("GS", "Goldman Sachs", "金融"), ("DIS", "Walt Disney", "通訊服務"), ("PLTR", "Palantir", "科技"),
    ("AMAT", "Applied Materials", "半導體"), ("UBER", "Uber", "工業"), ("RTX", "RTX Corp", "工業"),
    ("BKNG", "Booking Holdings", "非必需消費"), ("VZ", "Verizon", "通訊服務"), ("T", "AT&T", "通訊服務"),
    ("BLK", "BlackRock", "金融"), ("MS", "Morgan Stanley", "金融"), ("AXP", "American Express", "金融"),
    ("PANW", "Palo Alto Networks", "資安"), ("SYK", "Stryker", "醫療保健"), ("NEE", "NextEra Energy", "公用事業"),
    ("LOW", "Lowe's", "非必需消費"), ("HON", "Honeywell", "工業"), ("ETN", "Eaton", "工業"),
    ("UNP", "Union Pacific", "工業"), ("LMT", "Lockheed Martin", "工業"), ("DE", "Deere & Co", "工業"),
    ("COP", "ConocoPhillips", "能源"), ("PFE", "Pfizer", "醫療保健"), ("MU", "Micron Tech", "半導體"),
    ("ADI", "Analog Devices", "半導體"), ("LRCX", "Lam Research", "半導體"), ("KLAC", "KLA Corp", "半導體"),
    ("INTC", "Intel", "半導體"), ("SNPS", "Synopsys", "半導體"), ("CDNS", "Cadence", "半導體"),
    ("MPWR", "Monolithic Power", "半導體"), ("NXPI", "NXP Semi", "半導體"), ("MCHP", "Microchip", "半導體"),
    ("ON", "ON Semiconductor", "半導體"), ("TER", "Teradyne", "半導體"), ("SWKS", "Skyworks", "半導體"),
    ("CEG", "Constellation Energy", "公用事業"), ("VST", "Vistra", "公用事業"), ("GEV", "GE Vernova", "工業"),
    ("ANET", "Arista Networks", "網通AI"), ("CRWD", "CrowdStrike", "資安"), ("APH", "Amphenol", "電子"),
]

FALLBACK_SOXX: List[Tuple[str, str]] = [
    ("NVDA", "NVIDIA"), ("AVGO", "Broadcom"), ("AMD", "AMD"), ("TXN", "Texas Instruments"),
    ("QCOM", "Qualcomm"), ("MU", "Micron Tech"), ("AMAT", "Applied Materials"),
    ("LRCX", "Lam Research"), ("KLAC", "KLA Corp"), ("ADI", "Analog Devices"),
    ("INTC", "Intel"), ("NXPI", "NXP Semi"), ("MCHP", "Microchip"), ("MRVL", "Marvell Tech"),
    ("MPWR", "Monolithic Power"), ("ON", "ON Semiconductor"), ("TER", "Teradyne"),
    ("ENTG", "Entegris"), ("SWKS", "Skyworks"), ("QRVO", "Qorvo"), ("TSM", "TSMC ADR"),
    ("ASML", "ASML ADR"), ("ARM", "Arm Holdings"), ("SNPS", "Synopsys"), ("CDNS", "Cadence"),
    ("GFS", "GlobalFoundries"), ("LSCC", "Lattice Semi"), ("UMC", "UMC ADR"),
    ("STM", "STMicroelectronics"), ("CRUS", "Cirrus Logic"),
]

US_EMBED_CORE_SET: Set[str] = {
    "VOO", "SOXX", "AAPL", "MSFT", "NVDA", "AMZN", "GOOGL", "META", "AVGO", "TSLA",
    "LLY", "JPM", "BRK-B", "V", "WMT", "COST", "NFLX", "ORCL", "PLTR", "AMD",
    "TSM", "ASML", "QCOM", "MU", "LRCX", "KLAC", "AMAT", "MRVL", "TXN", "INTC",
    "CEG", "GEV", "ANET", "CRWD", "PANW", "KO", "XOM", "UNH", "HD", "MA",
}

VCP_PARAMS = {
    "maxFinal": 8.0,
    "decayRatio": 0.75,
    "volMult": 1.3,
    "minDays": 15,
    "stopPct": 7.0,
}

MAX_EXTRA_POOL_STOCKS = 110


def safe_float(val) -> Optional[float]:
    if val is None:
        return None
    s = str(val).strip().replace(",", "").replace("+", "").replace("張", "").replace("%", "")
    s = s.replace("−", "-").replace("–", "-")
    if not s or s in ("--", "-", "—", "N/A", "X0.00"):
        return None
    if s.startswith("X"):
        s = s[1:].strip()
    try:
        return float(s)
    except ValueError:
        return None


def parse_any_date(date_str: str) -> Optional[str]:
    if not date_str:
        return None
    s = str(date_str).strip()
    m_iso = re.search(r"(20\d{2})[/-](\d{1,2})[/-](\d{1,2})", s)
    if m_iso:
        return f"{int(m_iso.group(1)):04d}-{int(m_iso.group(2)):02d}-{int(m_iso.group(3)):02d}"
    digits = re.sub(r"[^0-9]", "", s)
    if len(digits) == 7:
        year = int(digits[:3]) + 1911
        return f"{year:04d}-{digits[3:5]}-{digits[5:7]}"
    if len(digits) == 8 and digits.startswith("20"):
        return f"{digits[:4]}-{digits[4:6]}-{digits[6:8]}"
    return None


def norm_us_ticker(sym: str) -> str:
    s = str(sym or "").strip().upper().replace(".", "-")
    return re.sub(r"[^A-Z0-9\-]", "", s)



GICS_SECTOR_ZH: Dict[str, str] = {
    "information technology": "資訊科技 (IT)",
    "health care": "醫療保健",
    "financials": "金融",
    "consumer discretionary": "非必需消費",
    "communication services": "通訊服務",
    "industrials": "工業",
    "consumer staples": "必需消費",
    "energy": "能源",
    "utilities": "公用事業",
    "real estate": "房地產",
    "materials": "原物料",
    "semiconductors": "資訊科技 (IT)",
    "科技": "資訊科技 (IT)",
    "半導體": "資訊科技 (IT)",
    "網通ai": "資訊科技 (IT)",
    "資安": "資訊科技 (IT)",
    "電子": "資訊科技 (IT)",
    "金融": "金融",
    "醫療保健": "醫療保健",
    "非必需消費": "非必需消費",
    "通訊服務": "通訊服務",
    "工業": "工業",
    "必需消費": "必需消費",
    "能源": "能源",
    "公用事業": "公用事業",
    "原物料": "原物料",
    "房地產": "房地產",
}


def normalize_gics_sector(raw: str) -> str:
    s = str(raw or "").strip()
    if not s:
        return "其他"
    return GICS_SECTOR_ZH.get(s.lower(), s)


def load_json_file(path: Path) -> dict:
    if not path.exists():
        return {}
    try:
        with path.open("r", encoding="utf-8") as f:
            data = json.load(f)
            return data if isinstance(data, dict) else {}
    except Exception as exc:
        print(f"[WARN] 無法讀取 {path}: {exc}")
        return {}


def is_demo_source(existing: dict) -> bool:
    src = str(existing.get("source", ""))
    return src.startswith("盤後日結測試範例") or src.startswith("內建預覽範例")


# ============================================================
# 1. 台股上市 (TWSE) / 上櫃 (TPEx) 收盤價與三大法人
# ============================================================

def fetch_twse_day_all(session: requests.Session) -> Tuple[Dict[str, dict], Optional[str]]:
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
                market_date = parse_any_date(str(row.get("Date")))
            out[code] = {
                "code": code, "name": str(row.get("Name", "")).strip(), "market": "TWSE",
                "date": market_date or datetime.now(TZ_TW).strftime("%Y-%m-%d"),
                "open": round(open_p, 2), "high": round(high_p, 2),
                "low": round(low_p, 2), "close": round(close, 2),
                "change": round(chg, 2), "changePct": chg_pct,
                "volume": int(round(vol_shares / 1000.0)),
            }
        print(f"[INFO] TWSE STOCK_DAY_ALL 成功 {len(out)} 檔（日期：{market_date}）")
    except Exception as exc:
        print(f"[WARN] TWSE STOCK_DAY_ALL 失敗：{exc}")
    return out, market_date


def fetch_tpex_day_all(session: requests.Session) -> Tuple[Dict[str, dict], Optional[str]]:
    out: Dict[str, dict] = {}
    market_date: Optional[str] = None
    # 1. Primary: TPEx OpenAPI (with retry)
    for attempt in range(2):
        try:
            r = session.get(TPEX_DAY_ALL_URL, headers=HEADERS, timeout=25)
            r.raise_for_status()
            rows = r.json()
            if not isinstance(rows, list) or not rows:
                continue
            s0 = rows[0] if isinstance(rows[0], dict) else {}
            k_code = _pick_key(s0, ["SecuritiesCompanyCode", "Code", "代號", "股票代號"], ["code"])
            k_name = _pick_key(s0, ["CompanyName", "Name", "名稱", "公司名稱"], ["name"])
            k_close = _pick_key(s0, ["Close", "ClosingPrice", "收盤"], ["close"])
            k_open = _pick_key(s0, ["Open", "OpeningPrice", "開盤"], ["open"])
            k_high = _pick_key(s0, ["High", "HighestPrice", "最高"], ["high"])
            k_low = _pick_key(s0, ["Low", "LowestPrice", "最低"], ["low"])
            k_chg = _pick_key(s0, ["Change", "漲跌"], ["change"])
            k_vol = _pick_key(s0, ["TradingShares", "TradeVolume", "成交股數"], ["share"]) or _pick_key(s0, [], ["vol"])
            k_date = _pick_key(s0, ["Date", "資料日期", "日期"])
            for row in rows:
                if not isinstance(row, dict) or not k_code or not k_close:
                    continue
                code = str(row.get(k_code) or "").strip()
                if not re.fullmatch(r"[0-9A-Z]{4,6}", code):
                    continue
                close = safe_float(row.get(k_close))
                if close is None or close <= 0:
                    continue
                open_p = (safe_float(row.get(k_open)) if k_open else None) or close
                high_p = (safe_float(row.get(k_high)) if k_high else None) or close
                low_p = (safe_float(row.get(k_low)) if k_low else None) or close
                chg = (safe_float(row.get(k_chg)) if k_chg else None)
                if chg is None:
                    chg = 0.0
                vol_shares = (safe_float(row.get(k_vol)) if k_vol else None) or 0.0
                prev_c = close - chg
                chg_pct = round((chg / prev_c) * 100.0, 2) if prev_c > 0 else 0.0
                if market_date is None and k_date and row.get(k_date):
                    market_date = parse_any_date(str(row.get(k_date)))
                out[code] = {
                    "code": code, "name": str((row.get(k_name) if k_name else None) or code).strip(), "market": "TPEx",
                    "date": market_date or datetime.now(TZ_TW).strftime("%Y-%m-%d"),
                    "open": round(open_p, 2), "high": round(high_p, 2),
                    "low": round(low_p, 2), "close": round(close, 2),
                    "change": round(chg, 2), "changePct": chg_pct,
                    "volume": int(round(vol_shares / 1000.0)),
                }
            if out:
                print(f"[INFO] TPEx OpenAPI 收盤行情成功 {len(out)} 檔（日期：{market_date}）")
                return out, market_date
        except Exception as exc:
            print(f"[WARN] TPEx OpenAPI 第 {attempt + 1} 次失敗：{exc}")
            time.sleep(1.0)

    # 2. Fallback: TPEx afterTrading JSON API (works even when OpenAPI is slow/empty)
    try:
        r = session.get(
            "https://www.tpex.org.tw/www/zh-tw/afterTrading/otc",
            params={"type": "EW", "response": "json"},
            headers=HEADERS, timeout=25,
        )
        r.raise_for_status()
        payload = r.json()
        dt_str = parse_any_date(str(payload.get("date") or ""))
        tables = payload.get("tables") or []
        for tbl in tables:
            for row in (tbl.get("data") or []):
                if not isinstance(row, list) or len(row) < 8:
                    continue
                code = str(row[0]).strip()
                if not re.fullmatch(r"[0-9A-Z]{4,6}", code):
                    continue
                close = safe_float(row[2])
                if close is None or close <= 0:
                    continue
                chg = safe_float(row[3]) or 0.0
                open_p = safe_float(row[4]) or close
                high_p = safe_float(row[5]) or close
                low_p = safe_float(row[6]) or close
                vol_shares = safe_float(row[7]) or 0.0
                prev_c = close - chg
                chg_pct = round((chg / prev_c) * 100.0, 2) if prev_c > 0 else 0.0
                if market_date is None and dt_str:
                    market_date = dt_str
                out[code] = {
                    "code": code, "name": str(row[1]).strip() or code, "market": "TPEx",
                    "date": market_date or datetime.now(TZ_TW).strftime("%Y-%m-%d"),
                    "open": round(open_p, 2), "high": round(high_p, 2),
                    "low": round(low_p, 2), "close": round(close, 2),
                    "change": round(chg, 2), "changePct": chg_pct,
                    "volume": int(round(vol_shares / 1000.0)),
                }
        if out:
            print(f"[INFO] TPEx afterTrading 備援成功 {len(out)} 檔（日期：{market_date}）")
    except Exception as exc:
        print(f"[WARN] TPEx afterTrading 備援失敗：{exc}")

    # 3. Cloudflare 403 終極備援（不走 tpex.org.tw）：FinMind/TWSE-ISIN 上櫃清單 + TWSE MIS (otc_) + Yahoo (.TWO)
    if not out:
        print("[INFO] tpex.org.tw 無法連線（可能為 Cloudflare 擋雲端 IP），自動切換 MIS + Yahoo 上櫃備援管道...")
        catalog = fetch_tpex_catalog(session)
        if catalog:
            fb_date = datetime.now(TZ_TW).strftime("%Y-%m-%d")
            out, market_date = fetch_tpex_via_mis_and_yahoo(session, catalog, fb_date)

    return out, market_date

def fetch_tpex_catalog(session: requests.Session) -> Dict[str, Tuple[str, str]]:
    """
    不經過 tpex.org.tw，改由 FinMind TaiwanStockInfo 與 TWSE ISIN (strMode=4) 取得全台灣上櫃股票＋上櫃ETF清單。
    回傳：{code: (name, sector)}
    """
    catalog: Dict[str, Tuple[str, str]] = {}

    # 1. FinMind TaiwanStockInfo (免費免 Token，含全部 tpex 代號、名稱與產業別)
    try:
        params = {"dataset": "TaiwanStockInfo"}
        if FINMIND_TOKEN:
            params["token"] = FINMIND_TOKEN
        r = session.get(FINMIND_API, params=params, headers=HEADERS, timeout=20)
        if r.status_code == 200:
            body = r.json()
            for row in (body.get("data") or []):
                if str(row.get("type", "")).strip().lower() != "tpex":
                    continue
                code = str(row.get("stock_id", "")).strip()
                if not (re.fullmatch(r"[1-9]\d{3}", code) or re.fullmatch(r"00\d{2,4}[A-Z]?", code)):
                    continue
                name = str(row.get("stock_name") or code).strip()
                sec = str(row.get("industry_category") or ("台股ETF" if code.startswith("00") else "上櫃")).strip()
                catalog[code] = (name, sec)
            if catalog:
                print(f"[INFO] FinMind TaiwanStockInfo 取得上櫃清單：{len(catalog)} 檔")
    except Exception as exc:
        print(f"[WARN] FinMind TaiwanStockInfo 上櫃清單失敗：{exc}")

    # 2. TWSE ISIN 國際證券辨識碼查詢 (strMode=4 全部上櫃有價證券，走 isin.twse.com.tw 不走 tpex.org.tw)
    if len(catalog) < 500:
        try:
            r = session.get("https://isin.twse.com.tw/isin/C_public.jsp?strMode=4", headers=HEADERS, timeout=25)
            if r.status_code == 200:
                r.encoding = "big5"
                html = r.text
                if HAS_BS4:
                    soup = BeautifulSoup(html, "html.parser")
                    for tr in soup.find_all("tr"):
                        tds = [td.get_text(" ", strip=True) for td in tr.find_all("td")]
                        if len(tds) < 5:
                            continue
                        m = re.match(r"^([0-9A-Z]{4,6})\s+(.+)$", tds[0].replace("\u3000", " ").strip())
                        if not m:
                            continue
                        code, name = m.group(1).strip(), m.group(2).strip()
                        if not (re.fullmatch(r"[1-9]\d{3}", code) or re.fullmatch(r"00\d{2,4}[A-Z]?", code)):
                            continue
                        sec = tds[4].strip() if len(tds) > 4 and tds[4].strip() else ("台股ETF" if code.startswith("00") else "上櫃")
                        catalog.setdefault(code, (name, sec))
                else:
                    for m in re.finditer(r"<td[^>]*>([0-9A-Z]{4,6})[\u3000\s]+([^<]+)</td>", html):
                        code, name = m.group(1).strip(), m.group(2).strip()
                        if re.fullmatch(r"[1-9]\d{3}", code) or re.fullmatch(r"00\d{2,4}[A-Z]?", code):
                            catalog.setdefault(code, (name, "台股ETF" if code.startswith("00") else "上櫃"))
                print(f"[INFO] TWSE ISIN (strMode=4) 補齊後上櫃清單共：{len(catalog)} 檔")
        except Exception as exc:
            print(f"[WARN] TWSE ISIN (strMode=4) 失敗：{exc}")

    return catalog


def fetch_tpex_via_mis_and_yahoo(
    session: requests.Session,
    catalog: Dict[str, Tuple[str, str]],
    fallback_date: str,
) -> Tuple[Dict[str, dict], Optional[str]]:
    """
    繞過 tpex.org.tw Cloudflare 封鎖：
      1) 先以證交所 mis.twse.com.tw 批次抓全部 otc_XXXX.tw 最新收盤價、漲跌、量（約 6 秒）
      2) 剩餘漏網或無成交價 (z == '-') 之普通股，改用 Yahoo Finance (.TWO) 5 日線並行補齊
    """
    out: Dict[str, dict] = {}
    market_date: Optional[str] = None
    codes = sorted(catalog.keys())
    if not codes:
        return out, market_date

    # 先取得 MIS cookie（部分時段需要）
    mis_headers = dict(HEADERS)
    mis_headers["Referer"] = "https://mis.twse.com.tw/stock/fibest.jsp"
    try:
        session.get("https://mis.twse.com.tw/stock/index.jsp", headers=mis_headers, timeout=10)
    except Exception:
        pass

    batch_size = 55
    for i in range(0, len(codes), batch_size):
        chunk = codes[i:i + batch_size]
        ex_ch = "|".join(f"otc_{c}.tw" for c in chunk)
        try:
            r = session.get(
                "https://mis.twse.com.tw/stock/api/getStockInfo.jsp",
                params={"ex_ch": ex_ch, "json": "1", "delay": "0"},
                headers=mis_headers,
                timeout=15,
            )
            if r.status_code != 200:
                continue
            payload = r.json()
            for row in (payload.get("msgArray") or []):
                code = str(row.get("c") or "").strip()
                if code not in catalog:
                    continue
                prev_c = safe_float(row.get("y"))
                close = safe_float(row.get("z"))
                if close is None or close <= 0:
                    # 盤後若 z 為 '-'，嘗試取最後買/賣價或昨收（平盤無成交）
                    b_first = str(row.get("b") or "").split("_")[0]
                    close = safe_float(b_first) or prev_c
                if close is None or close <= 0:
                    continue
                open_p = safe_float(row.get("o")) or close
                high_p = safe_float(row.get("h")) or max(open_p, close)
                low_p = safe_float(row.get("l")) or min(open_p, close)
                vol_lots = int(round(safe_float(row.get("v")) or 0.0))
                chg = round(close - prev_c, 2) if (prev_c and prev_c > 0) else 0.0
                chg_pct = round((chg / prev_c) * 100.0, 2) if (prev_c and prev_c > 0) else 0.0
                d_iso = parse_any_date(str(row.get("d") or "")) or fallback_date
                if market_date is None and d_iso:
                    market_date = d_iso
                cat_name, cat_sec = catalog[code]
                out[code] = {
                    "code": code,
                    "name": str(row.get("n") or cat_name).strip() or cat_name,
                    "market": "TPEx",
                    "sector": cat_sec,
                    "date": d_iso,
                    "open": round(open_p, 2),
                    "high": round(high_p, 2),
                    "low": round(low_p, 2),
                    "close": round(close, 2),
                    "change": chg,
                    "changePct": chg_pct,
                    "volume": vol_lots,
                }
        except Exception as exc:
            print(f"[WARN] MIS OTC 批次 {i // batch_size + 1} 失敗：{exc}")
        time.sleep(0.35)

    print(f"[INFO] TWSE MIS (otc_) 備援成功取得上櫃行情：{len(out)}/{len(codes)} 檔")

    # 3. Yahoo Finance (.TWO) 補齊 MIS 漏抓之普通股（避免上櫃出現缺漏）
    missing = [c for c in codes if c not in out]
    if missing:
        print(f"[INFO] 以 Yahoo (.TWO) 並行補齊剩餘 {len(missing)} 檔上櫃行情...")

        def _yh_otc(c: str):
            bars, _ = fetch_yahoo_chart(session, f"{c}.TWO", rng="5d")
            return c, bars

        yh_ok = 0
        with ThreadPoolExecutor(max_workers=8) as ex:
            futs = [ex.submit(_yh_otc, c) for c in missing]
            for fut in as_completed(futs):
                c, bars = fut.result()
                if not bars:
                    continue
                lb = bars[-1]
                pb = bars[-2] if len(bars) >= 2 else lb
                close = float(lb["close"])
                prev_c = float(pb["close"]) if pb["close"] else close
                chg = round(close - prev_c, 2)
                chg_pct = round((chg / prev_c) * 100.0, 2) if prev_c > 0 else 0.0
                if market_date is None or lb["date"] > market_date:
                    market_date = lb["date"]
                cat_name, cat_sec = catalog[c]
                out[c] = {
                    "code": c,
                    "name": cat_name,
                    "market": "TPEx",
                    "sector": cat_sec,
                    "date": lb["date"],
                    "open": lb["open"],
                    "high": lb["high"],
                    "low": lb["low"],
                    "close": round(close, 2),
                    "change": chg,
                    "changePct": chg_pct,
                    "volume": int(lb["volume"]),
                }
                yh_ok += 1
        print(f"[INFO] Yahoo (.TWO) 補齊上櫃行情：{yh_ok}/{len(missing)} 檔（上櫃合計 {len(out)} 檔）")

    return out, market_date



def fetch_twse_t86(session: requests.Session, date_iso: str) -> Dict[str, dict]:
    out: Dict[str, dict] = {}
    ymd = date_iso.replace("-", "")
    try:
        r = session.get(
            TWSE_T86_URL,
            params={"response": "json", "selectType": "ALLBUT0999", "date": ymd},
            headers=HEADERS, timeout=20,
        )
        r.raise_for_status()
        payload = r.json()
        if payload.get("stat") != "OK" or not payload.get("data"):
            print(f"[INFO] TWSE T86 ({date_iso}) 尚無資料或休市：{payload.get('stat')}")
            return out
        fields = [str(x) for x in payload.get("fields", [])]

        def find_col(keywords: List[str], fallback: int, exclude: Optional[List[str]] = None) -> int:
            for idx, name in enumerate(fields):
                if all(kw in name for kw in keywords):
                    if exclude and any(ex in name for ex in exclude):
                        continue
                    return idx
            return fallback

        c_foreign = find_col(["外陸資買賣超"], 4, exclude=["自營"])
        c_foreign_dealer = find_col(["外資自營商買賣超"], 7)
        c_trust = find_col(["投信買賣超"], 10)
        c_dealer = find_col(["自營商買賣超"], -1, exclude=["外資", "自行", "避險"])
        c_dealer_self = find_col(["自營商買賣超", "自行"], -1, exclude=["外資"])
        c_dealer_hedge = find_col(["自營商買賣超", "避險"], -1, exclude=["外資"])
        c_total = find_col(["三大法人買賣超"], -1)

        for row in payload["data"]:
            code = str(row[0]).strip()
            if not (re.fullmatch(r"[1-9]\d{3}", code) or re.fullmatch(r"00\d{2,4}[A-Z]?", code)):
                continue
            name = str(row[1]).strip() if len(row) > 1 else code
            f_net = ((safe_float(row[c_foreign]) or 0.0) + (safe_float(row[c_foreign_dealer]) or 0.0)) / 1000.0
            t_net = (safe_float(row[c_trust]) or 0.0) / 1000.0
            if 0 <= c_dealer < len(row):
                d_net = (safe_float(row[c_dealer]) or 0.0) / 1000.0
            elif (0 <= c_dealer_self < len(row)) or (0 <= c_dealer_hedge < len(row)):
                d_s = (safe_float(row[c_dealer_self]) or 0.0) if 0 <= c_dealer_self < len(row) else 0.0
                d_h = (safe_float(row[c_dealer_hedge]) or 0.0) if 0 <= c_dealer_hedge < len(row) else 0.0
                d_net = (d_s + d_h) / 1000.0
            else:
                d_net = (safe_float(row[11]) or 0.0) / 1000.0 if len(row) > 11 else 0.0
            tot_val = safe_float(row[c_total]) if 0 <= c_total < len(row) else None
            tot_net = (tot_val / 1000.0) if tot_val is not None else (f_net + t_net + d_net)
            out[code] = {
                "date": date_iso, "name": name,
                "foreign": round(f_net, 1), "trust": round(t_net, 1),
                "dealer": round(d_net, 1), "total": round(tot_net, 1),
            }
        print(f"[INFO] TWSE T86 ({date_iso}) 成功 {len(out)} 檔法人")
    except Exception as exc:
        print(f"[WARN] TWSE T86 ({date_iso}) 失敗：{exc}")
    return out




def _pick_key(row: dict, candidates: List[str], contains: Optional[List[str]] = None) -> Optional[str]:
    for c in candidates:
        if c in row and row[c] not in (None, ""):
            return c
    if contains:
        for k in row.keys():
            kl = str(k).lower()
            if all(sub.lower() in kl for sub in contains):
                return k
    return None


def fetch_tpex_3insti(session: requests.Session, fallback_date: str) -> Tuple[Dict[str, dict], Optional[str]]:
    """抓取櫃買中心 TPEx 上櫃三大法人當日買賣超（轉張數）。"""
    out: Dict[str, dict] = {}
    data_date: Optional[str] = None
    try:
        r = session.get(TPEX_3INSTI_OPENAPI_URL, headers=HEADERS, timeout=20)
        r.raise_for_status()
        rows = r.json()
        if not isinstance(rows, list) or not rows:
            return out, data_date
        sample = rows[0] if isinstance(rows[0], dict) else {}
        k_code = _pick_key(sample, ["SecuritiesCompanyCode", "Code", "代號", "股票代號"], ["code"])
        k_date = _pick_key(sample, ["Date", "資料日期", "日期"])
        k_for = _pick_key(
            sample,
            ["ForeignInvestorsDiff", "ForeignInvestorsNet", "外資及陸資(不含外資自營商)-買賣超股數", "外資及陸資買賣超股數", "外資買賣超股數"],
            ["foreign", "diff"],
        ) or _pick_key(sample, [], ["外資", "買賣超"])
        k_for_d = _pick_key(sample, ["ForeignDealersDiff", "外資自營商-買賣超股數"], ["外資自營商", "買賣超"])
        k_trust = _pick_key(
            sample,
            ["InvestmentTrustDiff", "InvestmentTrustNet", "投信-買賣超股數", "投信買賣超股數"],
            ["trust", "diff"],
        ) or _pick_key(sample, [], ["投信", "買賣超"])
        k_dealer = _pick_key(
            sample,
            ["DealersDiff", "DealerDiff", "自營商-買賣超股數合計", "自營商買賣超股數"],
            ["dealer", "diff"],
        ) or _pick_key(sample, [], ["自營商", "買賣超"])
        k_total = _pick_key(
            sample,
            ["TotalDiff", "三大法人買賣超股數合計", "三大法人買賣超股數"],
            ["三大法人", "買賣超"],
        )

        # TPEx 3insti OpenAPI 單位多為股數（若欄位名未標張，除以 1000）
        div = 1.0 if (k_for and "張" in k_for) else 1000.0
        for row in rows:
            if not isinstance(row, dict) or not k_code:
                continue
            code = str(row.get(k_code, "")).strip()
            if not (re.fullmatch(r"[1-9]\d{3}", code) or re.fullmatch(r"00\d{2,4}[A-Z]?", code)):
                continue
            if data_date is None and k_date and row.get(k_date):
                data_date = parse_any_date(str(row.get(k_date)))
            fv = ((safe_float(row.get(k_for)) or 0.0) + (safe_float(row.get(k_for_d)) or 0.0)) / div
            tv = (safe_float(row.get(k_trust)) or 0.0) / div
            dv = (safe_float(row.get(k_dealer)) or 0.0) / div
            tot_raw = safe_float(row.get(k_total)) if k_total else None
            totv = (tot_raw / div) if tot_raw is not None else (fv + tv + dv)
            out[code] = {
                "date": data_date or fallback_date,
                "foreign": round(fv, 1),
                "trust": round(tv, 1),
                "dealer": round(dv, 1),
                "total": round(totv, 1),
            }
        print(f"[INFO] TPEx 三大法人成功 {len(out)} 檔（日期：{data_date or fallback_date}）")
    except Exception as exc:
        print(f"[WARN] TPEx 三大法人失敗：{exc}")
    return out, data_date


def _day_map_has_complete_3inst(day_map, min_cnt: int = 500) -> bool:
    """檢查本地快取某日是否已有完整 3 欄位 [外資, 投信, 自營]（舊版僅 2 欄位會自動重抓補齊自營商）。"""
    if not isinstance(day_map, dict) or len(day_map) < min_cnt:
        return False
    checked = 0
    for v in day_map.values():
        if not (isinstance(v, list) and len(v) >= 3):
            return False
        checked += 1
        if checked >= 30:
            break
    return checked > 0


def fetch_recent_twse_t86_days(
    session: requests.Session,
    market_date: str,
    existing_hist: Dict[str, dict],
    target_days: int = INST_TARGET_DAYS,
) -> Dict[str, Dict[str, dict]]:
    """補抓近 3 個月（預設 65 個交易日）TWSE T86；本地已完整快取 [外資,投信,自營] 之歷史日自動跳過。"""
    results: Dict[str, Dict[str, dict]] = {}
    try:
        cur_d = datetime.strptime(market_date, "%Y-%m-%d")
    except Exception:
        cur_d = datetime.now(TZ_TW).replace(tzinfo=None)

    found = 0
    skipped = 0
    consec_empty = 0
    max_lookback = max(115, int(target_days * 1.85))
    for offset in range(max_lookback):
        if found >= target_days:
            break
        d_obj = cur_d - timedelta(days=offset)
        if d_obj.weekday() >= 5:
            continue
        d_iso = d_obj.strftime("%Y-%m-%d")
        # 若非今日且本地快照已有該日超過 500 檔「含自營商 3 欄位」法人紀錄，直接跳過節省時間
        if offset > 0 and _day_map_has_complete_3inst(existing_hist.get(d_iso), 500):
            found += 1
            skipped += 1
            consec_empty = 0
            continue
        day_data = fetch_twse_t86(session, d_iso)
        if day_data:
            results[d_iso] = day_data
            found += 1
            consec_empty = 0
            time.sleep(0.5)
        else:
            consec_empty += 1
            time.sleep(0.25)
            # 若連續 10 個平日都失敗（例如遇 TWSE 暫時限流），提前結束保留已抓進度
            if consec_empty >= 10:
                print(f"[WARN] TWSE T86 連續 {consec_empty} 日無資料，暫停回補（本次已補 {len(results)} 日 / 快取 {skipped} 日）")
                break
    print(f"[INFO] TWSE T86 近 3 個月回補完成：新抓 {len(results)} 日 + 沿用快取 {skipped} 日 = 共 {found} 個交易日")
    return results


def fetch_tpex_3insti_by_date(session: requests.Session, date_iso: str) -> Tuple[Dict[str, dict], bool]:
    """嘗試抓取指定日期之櫃買 TPEx 上櫃三大法人買賣超；回傳 (data_map, had_network_error)。"""
    out: Dict[str, dict] = {}
    try:
        d_slash = date_iso.replace("-", "/")
        r = session.get(
            "https://www.tpex.org.tw/www/zh-tw/insti/dailyTrade",
            params={"type": "Daily", "sect": "EW", "date": d_slash, "response": "json"},
            headers=HEADERS, timeout=15,
        )
        if r.status_code != 200:
            return out, True
        payload = r.json()
        tables = payload.get("tables") or []
        for tbl in tables:
            fields = [str(x) for x in (tbl.get("fields") or [])]
            rows = tbl.get("data") or []
            if not rows:
                continue

            def _fcol(kws: List[str], fb: int, excl: Optional[List[str]] = None) -> int:
                for idx, nm in enumerate(fields):
                    if all(k in nm for k in kws):
                        if excl and any(ex in nm for ex in excl):
                            continue
                        return idx
                return fb

            i_for = _fcol(["外資及陸資", "買賣超"], 4, ["自營"])
            i_ford = _fcol(["外資自營商", "買賣超"], 7)
            i_tr = _fcol(["投信", "買賣超"], 13)
            i_dl = _fcol(["自營商", "買賣超", "合計"], -1, ["外資"])
            if i_dl < 0:
                i_dl = _fcol(["自營商", "買賣超"], 22, ["外資", "自行", "避險"])
            i_tot = _fcol(["三大法人", "買賣超"], -1)
            for row in rows:
                if not isinstance(row, list) or len(row) < 14:
                    continue
                code = str(row[0]).strip()
                if not (re.fullmatch(r"[1-9]\d{3}", code) or re.fullmatch(r"00\d{2,4}[A-Z]?", code)):
                    continue
                fv = ((safe_float(row[i_for]) if 0 <= i_for < len(row) else 0.0) or 0.0)
                if 0 <= i_ford < len(row):
                    fv += (safe_float(row[i_ford]) or 0.0)
                fv /= 1000.0
                tv = ((safe_float(row[i_tr]) if 0 <= i_tr < len(row) else 0.0) or 0.0) / 1000.0
                dv = ((safe_float(row[i_dl]) if 0 <= i_dl < len(row) else 0.0) or 0.0) / 1000.0
                tot_raw = safe_float(row[i_tot]) if 0 <= i_tot < len(row) else None
                totv = (tot_raw / 1000.0) if tot_raw is not None else (fv + tv + dv)
                out[code] = {
                    "date": date_iso,
                    "foreign": round(fv, 1), "trust": round(tv, 1),
                    "dealer": round(dv, 1), "total": round(totv, 1),
                }
        return out, False
    except Exception:
        return out, True


def fetch_recent_tpex_3insti_days(
    session: requests.Session,
    target_dates: List[str],
    existing_hist: Dict[str, dict],
) -> Dict[str, Dict[str, dict]]:
    """補抓指定交易日清單之上櫃三大法人（若遭 Cloudflare 阻擋會於連續 2 次失敗後自動快速略過）。"""
    results: Dict[str, Dict[str, dict]] = {}
    consec_err = 0
    for d_iso in sorted(target_dates, reverse=True):
        # 若該日已有超過 1300 檔完整 3 欄位（上市+上櫃皆齊），直接跳過
        if _day_map_has_complete_3inst(existing_hist.get(d_iso), 1300):
            continue
        day_map, err = fetch_tpex_3insti_by_date(session, d_iso)
        if err:
            consec_err += 1
            if consec_err >= 2:
                print("[INFO] TPEx 歷史法人接口暫時無法連線（可能受 Cloudflare 限制），上櫃歷史將改由 FinMind 補齊")
                break
        else:
            consec_err = 0
            if day_map:
                results[d_iso] = day_map
        time.sleep(0.35)
    if results:
        print(f"[INFO] TPEx 歷史三大法人成功補回 {len(results)} 日")
    return results


def build_live_inst_history(
    existing_hist: Dict[str, dict],
    t86_by_date: Dict[str, Dict[str, dict]],
    tpex_by_date: Dict[str, Dict[str, dict]],
    tpex_inst: Dict[str, dict],
    tpex_date: Optional[str],
    max_days: int = INST_TARGET_DAYS,
) -> Dict[str, Dict[str, list]]:
    """先行整併既有快取與本次新抓之上市/上櫃官方三大法人（儲存 [外資, 投信, 自營]），供個股直接讀取近 3 個月明細。"""
    hist: Dict[str, Dict[str, list]] = {}
    for d, day_map in (existing_hist or {}).items():
        if re.fullmatch(r"20\d{2}-\d{2}-\d{2}", str(d)) and isinstance(day_map, dict):
            hist[d] = dict(day_map)

    for d_iso, day_map in t86_by_date.items():
        slot = hist.setdefault(d_iso, {})
        for code, row in day_map.items():
            slot[code] = [
                round(float(row.get("foreign", 0.0)), 1),
                round(float(row.get("trust", 0.0)), 1),
                round(float(row.get("dealer", 0.0)), 1),
            ]

    for d_iso, day_map in tpex_by_date.items():
        slot = hist.setdefault(d_iso, {})
        for code, row in day_map.items():
            slot[code] = [
                round(float(row.get("foreign", 0.0)), 1),
                round(float(row.get("trust", 0.0)), 1),
                round(float(row.get("dealer", 0.0)), 1),
            ]

    if tpex_inst and tpex_date:
        slot = hist.setdefault(tpex_date, {})
        for code, row in tpex_inst.items():
            slot[code] = [
                round(float(row.get("foreign", 0.0)), 1),
                round(float(row.get("trust", 0.0)), 1),
                round(float(row.get("dealer", 0.0)), 1),
            ]

    sorted_dates = sorted(hist.keys())[-max_days:]
    return {d: hist[d] for d in sorted_dates}


def extract_inst_rows_from_hist(hist: Dict[str, Dict[str, list]], code: str, max_days: int = INST_TARGET_DAYS) -> List[dict]:
    """從全市場歷史法人快取提取單檔近 3 個月三大法人明細（僅提取具完整 3 欄之紀錄）。"""
    rows: List[dict] = []
    for d in sorted(hist.keys(), reverse=True):
        val = hist[d].get(code)
        if isinstance(val, list) and len(val) >= 3:
            fv, tv, dv = round(float(val[0]), 1), round(float(val[1]), 1), round(float(val[2]), 1)
            rows.append({
                "date": d,
                "foreign": fv,
                "trust": tv,
                "dealer": dv,
                "total": round(fv + tv + dv, 1),
            })
            if len(rows) >= max_days:
                break
    return rows


def update_inst_history_and_streaks(
    live_hist: Dict[str, Dict[str, list]],
    stocks_out: Dict[str, dict],
    max_days: int = INST_TARGET_DAYS,
) -> Tuple[Dict[str, dict], Dict[str, dict]]:
    """整合 TWSE/TPEx 與 FinMind 每日法人並計算全市場外資與投信連續買超天數、近 5 日累計張數。"""
    hist: Dict[str, Dict[str, list]] = {d: dict(day_map) for d, day_map in (live_hist or {}).items()}

    # 同時用 stocks_out 的 FinMind 法人紀錄補齊（不覆蓋已有的官方 3 欄日資料）
    for code, st in stocks_out.items():
        for r in (st.get("institutional") or [])[:max_days]:
            d = str(r.get("date", ""))[:10]
            if not re.fullmatch(r"20\d{2}-\d{2}-\d{2}", d):
                continue
            slot = hist.setdefault(d, {})
            cur = slot.get(code)
            if not (isinstance(cur, list) and len(cur) >= 3):
                slot[code] = [
                    round(float(r.get("foreign", 0.0)), 1),
                    round(float(r.get("trust", 0.0)), 1),
                    round(float(r.get("dealer", 0.0)), 1),
                ]

    # 保留最近 65 個交易日（近 3 個月）
    sorted_dates = sorted(hist.keys())[-max_days:]
    trimmed_hist = {d: hist[d] for d in sorted_dates}

    # 計算每一檔的連買／連賣天數與近 5 日累計
    all_codes = set()
    for d in sorted_dates:
        all_codes.update(trimmed_hist[d].keys())

    streaks: Dict[str, dict] = {}
    for code in all_codes:
        seq_f: List[float] = []
        seq_t: List[float] = []
        for d in sorted_dates:
            pair = trimmed_hist[d].get(code)
            if isinstance(pair, list) and len(pair) >= 2:
                seq_f.append(float(pair[0]))
                seq_t.append(float(pair[1]))

        def calc_streak(vals: List[float]) -> int:
            if not vals:
                return 0
            last = vals[-1]
            if abs(last) < 0.5:
                return 0
            sgn = 1 if last > 0 else -1
            cnt = 0
            for v in reversed(vals):
                if (sgn > 0 and v >= 0.5) or (sgn < 0 and v <= -0.5):
                    cnt += 1
                else:
                    break
            return cnt * sgn

        streaks[code] = {
            "foreignStreak": calc_streak(seq_f),
            "trustStreak": calc_streak(seq_t),
            "foreign5d": round(sum(seq_f[-5:]), 1),
            "trust5d": round(sum(seq_t[-5:]), 1),
            "foreignLots": round(seq_f[-1], 1) if seq_f else None,
            "trustLots": round(seq_t[-1], 1) if seq_t else None,
        }

    print(
        f"[INFO] 法人連續買賣統計完成：{len(streaks)} 檔（累積 {len(sorted_dates)} 日） | "
        f"投信連買≥2日={sum(1 for x in streaks.values() if x['trustStreak'] >= 2)} | "
        f"外資連買≥2日={sum(1 for x in streaks.values() if x['foreignStreak'] >= 2)}"
    )
    return trimmed_hist, streaks


def fetch_twse_margin(session: requests.Session, date_iso: str) -> Dict[str, dict]:
    """抓取上市 TWSE 融資融券餘額（OpenAPI 為主，RWD 為備援），單位：張。"""
    out: Dict[str, dict] = {}
    # 1. OpenAPI MI_MARGN
    try:
        r = session.get(TWSE_MARGIN_OPENAPI_URL, headers=HEADERS, timeout=20)
        r.raise_for_status()
        rows = r.json()
        if isinstance(rows, list) and rows:
            s0 = rows[0] if isinstance(rows[0], dict) else {}
            k_code = _pick_key(s0, ["股票代號", "Code", "代號"])
            k_mb = _pick_key(s0, ["融資今日餘額", "MarginPurchaseTodayBalance"], ["融資", "今日餘額"])
            k_mp = _pick_key(s0, ["融資前日餘額", "MarginPurchasePrevBalance"], ["融資", "前日餘額"])
            k_ml = _pick_key(s0, ["融資限額", "MarginPurchaseLimit"], ["融資", "限額"])
            k_sb = _pick_key(s0, ["融券今日餘額", "ShortSaleTodayBalance"], ["融券", "今日餘額"])
            k_sp = _pick_key(s0, ["融券前日餘額", "ShortSalePrevBalance"], ["融券", "前日餘額"])
            for row in rows:
                if not isinstance(row, dict) or not k_code:
                    continue
                code = str(row.get(k_code, "")).strip()
                if not re.fullmatch(r"[0-9A-Z]{4,6}", code):
                    continue
                mb = safe_float(row.get(k_mb)) if k_mb else None
                sb = safe_float(row.get(k_sb)) if k_sb else None
                if mb is None and sb is None:
                    continue
                mb_v = int(round(mb or 0.0))
                sb_v = int(round(sb or 0.0))
                mp_v = safe_float(row.get(k_mp)) if k_mp else None
                sp_v = safe_float(row.get(k_sp)) if k_sp else None
                ml_v = safe_float(row.get(k_ml)) if k_ml else None
                out[code] = {
                    "marginBal": mb_v,
                    "marginChg": int(round(mb_v - mp_v)) if mp_v is not None else 0,
                    "shortBal": sb_v,
                    "shortChg": int(round(sb_v - sp_v)) if sp_v is not None else 0,
                    "shortRatio": round(sb_v / mb_v * 100.0, 2) if mb_v > 0 else (0.0 if sb_v == 0 else None),
                    "marginUtil": round(mb_v / ml_v * 100.0, 1) if (ml_v and ml_v > 0) else None,
                }
            if out:
                print(f"[INFO] TWSE MI_MARGN OpenAPI 成功 {len(out)} 檔融資融券")
                return out
    except Exception as exc:
        print(f"[WARN] TWSE MI_MARGN OpenAPI 失敗：{exc}")

    # 2. Fallback: TWSE RWD MI_MARGN
    try:
        r = session.get(
            TWSE_MARGIN_RWD_URL,
            params={"response": "json", "selectType": "ALL", "date": date_iso.replace("-", "")},
            headers=HEADERS, timeout=20,
        )
        r.raise_for_status()
        payload = r.json()
        tables = payload.get("tables") or []
        for tbl in tables:
            fields = [str(x) for x in (tbl.get("fields") or [])]
            data_rows = tbl.get("data") or []
            if len(fields) < 13 or not data_rows:
                continue
            if "代號" not in fields[0] and "股票" not in fields[0]:
                continue
            # 標準 TWSE MI_MARGN 欄位順序：[0]代號 [1]名稱 [5]融資前日 [6]融資今日 [7]融資限額 [11]融券前日 [12]融券今日
            for row in data_rows:
                code = str(row[0]).strip()
                if not re.fullmatch(r"[0-9A-Z]{4,6}", code):
                    continue
                mp_v = safe_float(row[5]) or 0.0
                mb_v = int(round(safe_float(row[6]) or 0.0))
                ml_v = safe_float(row[7])
                sp_v = safe_float(row[11]) or 0.0
                sb_v = int(round(safe_float(row[12]) or 0.0))
                out[code] = {
                    "marginBal": mb_v,
                    "marginChg": int(round(mb_v - mp_v)),
                    "shortBal": sb_v,
                    "shortChg": int(round(sb_v - sp_v)),
                    "shortRatio": round(sb_v / mb_v * 100.0, 2) if mb_v > 0 else (0.0 if sb_v == 0 else None),
                    "marginUtil": round(mb_v / ml_v * 100.0, 1) if (ml_v and ml_v > 0) else None,
                }
        if out:
            print(f"[INFO] TWSE MI_MARGN RWD 備援成功 {len(out)} 檔融資融券")
    except Exception as exc:
        print(f"[WARN] TWSE MI_MARGN RWD 備援失敗：{exc}")
    return out


def fetch_tpex_margin(session: requests.Session) -> Dict[str, dict]:
    """抓取上櫃 TPEx 融資融券餘額（OpenAPI），單位：張。"""
    out: Dict[str, dict] = {}
    try:
        r = session.get(TPEX_MARGIN_OPENAPI_URL, headers=HEADERS, timeout=20)
        r.raise_for_status()
        rows = r.json()
        if not isinstance(rows, list) or not rows:
            return out
        s0 = rows[0] if isinstance(rows[0], dict) else {}
        k_code = _pick_key(s0, ["SecuritiesCompanyCode", "Code", "代號", "股票代號"], ["code"])
        k_mb = _pick_key(s0, ["MarginPurchaseTodayBalance", "MarginBalance", "資餘額", "融資今日餘額", "融資餘額"], ["margin", "balance"]) or _pick_key(s0, [], ["資", "餘額"])
        k_mp = _pick_key(s0, ["MarginPurchasePrevBalance", "PrevMarginBalance", "前資餘額", "融資前日餘額"], ["prev", "margin"]) or _pick_key(s0, [], ["前", "資"])
        k_ml = _pick_key(s0, ["MarginPurchaseLimit", "MarginLimit", "資限額", "融資限額"], ["margin", "limit"]) or _pick_key(s0, [], ["資", "限額"])
        k_sb = _pick_key(s0, ["ShortSaleTodayBalance", "ShortBalance", "券餘額", "融券今日餘額", "融券餘額"], ["short", "balance"]) or _pick_key(s0, [], ["券", "餘額"])
        k_sp = _pick_key(s0, ["ShortSalePrevBalance", "PrevShortBalance", "前券餘額", "融券前日餘額"], ["prev", "short"]) or _pick_key(s0, [], ["前", "券"])
        for row in rows:
            if not isinstance(row, dict) or not k_code:
                continue
            code = str(row.get(k_code, "")).strip()
            if not re.fullmatch(r"[0-9A-Z]{4,6}", code):
                continue
            mb = safe_float(row.get(k_mb)) if k_mb else None
            sb = safe_float(row.get(k_sb)) if k_sb else None
            if mb is None and sb is None:
                continue
            mb_v = int(round(mb or 0.0))
            sb_v = int(round(sb or 0.0))
            mp_v = safe_float(row.get(k_mp)) if k_mp else None
            sp_v = safe_float(row.get(k_sp)) if k_sp else None
            ml_v = safe_float(row.get(k_ml)) if k_ml else None
            out[code] = {
                "marginBal": mb_v,
                "marginChg": int(round(mb_v - mp_v)) if mp_v is not None else 0,
                "shortBal": sb_v,
                "shortChg": int(round(sb_v - sp_v)) if sp_v is not None else 0,
                "shortRatio": round(sb_v / mb_v * 100.0, 2) if mb_v > 0 else (0.0 if sb_v == 0 else None),
                "marginUtil": round(mb_v / ml_v * 100.0, 1) if (ml_v and ml_v > 0) else None,
            }
        print(f"[INFO] TPEx 融資融券 OpenAPI 成功 {len(out)} 檔")
    except Exception as exc:
        print(f"[WARN] TPEx 融資融券 OpenAPI 失敗：{exc}")
    return out


# ============================================================
# 2. 主動式 ETF 每日持股與異動（三層備援＋快照保護）
# ============================================================

def clean_stock_name(raw_name: str) -> Tuple[str, str]:
    name = re.sub(r"\s+", "", raw_name or "")
    hint = ""
    if any(k in name for k in ("新進", "新增", "建倉")):
        hint = "new"
        name = re.sub(r"(新進|新增|新建倉|建倉)$", "", name)
    elif any(k in name for k in ("清空", "出清", "刪除", "移除")):
        hint = "exit"
        name = re.sub(r"(清空|出清|刪除|移除)$", "", name)
    return name.strip(), hint


def parse_xiaoyu_html(html: str, etf_code: str) -> Optional[dict]:
    if not HAS_BS4 or not html or "目前是「範例資料」" in html:
        return None
    soup = BeautifulSoup(html, "html.parser")
    text_all = soup.get_text(" ", strip=True)
    m_date = (
        re.search(r"持股資料日\s*(20\d{2}[/-]\d{2}[/-]\d{2})", text_all)
        or re.search(r"資料日\s*(20\d{2}[/-]\d{2}[/-]\d{2})", text_all)
    )
    data_date = parse_any_date(m_date.group(1)) if m_date else None
    m_prev = re.search(r"統計區間\s*(20\d{2}[/-]\d{2}[/-]\d{2})\s*[→>-]+\s*(20\d{2}[/-]\d{2}[/-]\d{2})", text_all)
    prev_date = parse_any_date(m_prev.group(1)) if m_prev else None
    if not data_date and m_prev:
        data_date = parse_any_date(m_prev.group(2))

    target_table = None
    col_map: Dict[str, int] = {}
    for tbl in soup.find_all("table"):
        hdr_tr = tbl.find("tr")
        if not hdr_tr:
            continue
        headers = [th.get_text(" ", strip=True) for th in hdr_tr.find_all(["th", "td"])]
        joined = " ".join(headers)
        if "代號" in joined and "張數" in joined:
            target_table = tbl
            for idx, h in enumerate(headers):
                if "代號" in h:
                    col_map["code"] = idx
                elif "名稱" in h:
                    col_map["name"] = idx
                elif "權重" in h or "比例" in h:
                    col_map["weight"] = idx
                elif "增減" in h or "異動" in h:
                    col_map["delta"] = idx
                elif "張數" in h:
                    col_map["lots"] = idx
            break

    if not target_table or "code" not in col_map:
        return None

    holdings, weights, names, trades, trade_details = {}, {}, {}, {}, {}
    row_count = 0
    for tr in target_table.find_all("tr")[1:]:
        cells = [td.get_text(" ", strip=True) for td in tr.find_all(["td", "th"])]
        if len(cells) <= max(col_map.values()):
            continue
        m_code = re.search(r"\b(\d{4})\b", cells[col_map["code"]].strip())
        if not m_code:
            continue
        code = m_code.group(1)
        row_count += 1
        name, hint = clean_stock_name(cells[col_map["name"]] if "name" in col_map else code)
        names[code] = name or code
        lots = safe_float(cells[col_map["lots"]]) if "lots" in col_map else 0.0
        wt = safe_float(cells[col_map["weight"]]) if "weight" in col_map else None
        delta = safe_float(cells[col_map["delta"]]) if "delta" in col_map else None
        if lots is not None and lots > 0:
            holdings[code] = round(lots, 2)
        if wt is not None:
            weights[code] = round(wt, 2)
        if delta is not None and abs(delta) > 0:
            d_val = round(delta, 2)
            trades[code] = d_val
            if hint in ("new", "exit"):
                act = hint
            elif d_val > 0 and lots is not None and lots <= d_val + 0.01:
                act = "new"
            elif d_val < 0 and (lots is None or lots <= 0):
                act = "exit"
            else:
                act = "add" if d_val > 0 else "trim"
            trade_details[code] = {
                "name": name or code, "deltaLots": d_val,
                "holdingLots": round(lots or 0.0, 2),
                "weight": round(wt, 2) if wt is not None else None,
                "action": act,
            }

    if row_count == 0 or not data_date:
        return None
    return {
        "source": "xiaoyu", "dataDate": data_date, "prevDate": prev_date,
        "holdings": holdings, "weights": weights, "names": names,
        "trades": trades, "tradeDetails": trade_details, "holdingsCount": len(holdings),
    }


def parse_etfinfo_html(html: str, etf_code: str) -> Optional[dict]:
    if not HAS_BS4 or not html:
        return None
    soup = BeautifulSoup(html, "html.parser")
    text_all = soup.get_text(" ", strip=True)
    m_snap = re.search(r"(20\d{2}-\d{2}-\d{2})\s*[→>-]+\s*(20\d{2}-\d{2}-\d{2})", text_all)
    if not m_snap:
        return None
    prev_date, data_date = m_snap.group(1), m_snap.group(2)
    trades, trade_details, names = {}, {}, {}
    for tbl in soup.find_all("table"):
        hdr_tr = tbl.find("tr")
        if not hdr_tr:
            continue
        hdr_text = hdr_tr.get_text(" ", strip=True)
        if "股票" not in hdr_text or ("類型" not in hdr_text and "張數" not in hdr_text):
            continue
        for tr in tbl.find_all("tr")[1:]:
            tds = [td.get_text(" ", strip=True) for td in tr.find_all(["td", "th"])]
            if len(tds) < 2:
                continue
            m_stk = re.match(r"^\s*(\d{4})\s*(.+?)\s*$", tds[0])
            if not m_stk:
                continue
            code = m_stk.group(1)
            name, _ = clean_stock_name(m_stk.group(2))
            row_txt = " ".join(tds[1:])
            m_lots = re.search(r"([+-]?[\d,]+(?:\.\d+)?)\s*張", row_txt)
            if not m_lots:
                continue
            delta = safe_float(m_lots.group(1))
            if delta is None or abs(delta) == 0:
                continue
            if "新增" in row_txt or "新進" in row_txt:
                act, delta = "new", abs(delta)
            elif "刪除" in row_txt or "出清" in row_txt:
                act, delta = "exit", -abs(delta)
            elif "減碼" in row_txt:
                act, delta = "trim", -abs(delta)
            else:
                act = "add" if delta > 0 else "trim"
            names[code] = name or code
            trades[code] = round(delta, 2)
            trade_details[code] = {
                "name": name or code, "deltaLots": round(delta, 2),
                "holdingLots": None, "weight": None, "action": act,
            }
        if trades:
            break
    return {
        "source": "etfinfo", "dataDate": data_date, "prevDate": prev_date,
        "holdings": {}, "weights": {}, "names": names,
        "trades": trades, "tradeDetails": trade_details, "holdingsCount": 0,
    }


def parse_moneydj_html(html: str) -> Optional[dict]:
    if not HAS_BS4 or not html:
        return None
    soup = BeautifulSoup(html, "html.parser")
    text_all = soup.get_text(" ", strip=True)
    m_date = re.search(r"(?:資料日期|更新日期|日期)[：:\s]*(20\d{2}[/-]\d{1,2}[/-]\d{1,2})", text_all)
    data_date = parse_any_date(m_date.group(1)) if m_date else None
    if not data_date:
        return None
    holdings, weights, names = {}, {}, {}
    for tbl in soup.find_all("table"):
        hdr = tbl.find("tr")
        if not hdr:
            continue
        htxt = hdr.get_text(" ", strip=True)
        if ("股票" in htxt or "持股" in htxt) and ("比例" in htxt or "權重" in htxt) and "股數" in htxt:
            cols = [th.get_text(" ", strip=True) for th in hdr.find_all(["th", "td"])]
            i_name = next((i for i, c in enumerate(cols) if "名稱" in c or "股票" in c or "持股" in c), 0)
            i_wt = next((i for i, c in enumerate(cols) if "比例" in c or "權重" in c), -1)
            i_sh = next((i for i, c in enumerate(cols) if "股數" in c), -1)
            for tr in tbl.find_all("tr")[1:]:
                tds = [td.get_text(" ", strip=True) for td in tr.find_all(["td", "th"])]
                if len(tds) <= max(i_name, i_wt, i_sh):
                    continue
                m_c = re.search(r"\((\d{4})\)|\b(\d{4})\b", tds[i_name])
                if not m_c:
                    continue
                code = m_c.group(1) or m_c.group(2)
                raw_n = re.sub(r"\(\d{4}\)", "", tds[i_name]).strip()
                sh = safe_float(tds[i_sh]) if i_sh >= 0 else None
                wt = safe_float(tds[i_wt]) if i_wt >= 0 else None
                if sh is not None and sh > 0:
                    holdings[code] = round(sh / 1000.0, 2)
                    names[code] = raw_n or code
                if wt is not None:
                    weights[code] = round(wt, 2)
            if holdings:
                break
    if not holdings:
        return None
    return {
        "source": "moneydj", "dataDate": data_date, "prevDate": None,
        "holdings": holdings, "weights": weights, "names": names,
        "trades": {}, "tradeDetails": {}, "holdingsCount": len(holdings),
    }


def compute_diff_from_snapshots(new_h, prev_h, names, weights):
    trades, details = {}, {}
    if not prev_h or not new_h:
        return trades, details
    for code in sorted(set(new_h.keys()) | set(prev_h.keys())):
        old_v, new_v = float(prev_h.get(code, 0.0)), float(new_h.get(code, 0.0))
        diff = round(new_v - old_v, 2)
        if abs(diff) < 0.5:
            continue
        act = "new" if (old_v <= 0 and new_v > 0) else ("exit" if (new_v <= 0 and old_v > 0) else ("add" if diff > 0 else "trim"))
        trades[code] = diff
        details[code] = {
            "name": names.get(code, code), "deltaLots": diff,
            "holdingLots": round(new_v, 2), "weight": weights.get(code), "action": act,
        }
    return trades, details


def fetch_single_active_etf(session: requests.Session, etf_code: str, target_date: str) -> Optional[dict]:
    candidates: List[dict] = []
    try:
        r = session.get(f"https://xiaoyu-etf.pages.dev/etf/{etf_code}", headers=HEADERS, timeout=15)
        if r.status_code == 200:
            r.encoding = "utf-8"
            parsed = parse_xiaoyu_html(r.text, etf_code)
            if parsed:
                candidates.append(parsed)
    except Exception as exc:
        print(f"[WARN] xiaoyu {etf_code} 失敗：{exc}")

    best_so_far = max(candidates, key=lambda x: x["dataDate"]) if candidates else None
    if not best_so_far or best_so_far["dataDate"] < target_date or not best_so_far["trades"]:
        try:
            r = session.get(f"https://www.etfinfo.tw/etf/{etf_code}/active", headers=HEADERS, timeout=15)
            if r.status_code == 200:
                r.encoding = "utf-8"
                parsed = parse_etfinfo_html(r.text, etf_code)
                if parsed:
                    candidates.append(parsed)
        except Exception as exc:
            print(f"[WARN] etfinfo {etf_code} 失敗：{exc}")

    if not candidates:
        try:
            r = session.get(
                f"https://www.moneydj.com/ETF/X/Basic/Basic0007B.xdjhtm?etfid={etf_code}.TW",
                headers=HEADERS, timeout=15,
            )
            if r.status_code == 200:
                parsed = parse_moneydj_html(r.text)
                if parsed:
                    candidates.append(parsed)
        except Exception as exc:
            print(f"[WARN] MoneyDJ {etf_code} 失敗：{exc}")

    if not candidates:
        return None
    candidates.sort(key=lambda x: (x["dataDate"], len(x.get("trades", {})), x.get("holdingsCount", 0)), reverse=True)
    return candidates[0]


def merge_etf_with_snapshot(etf_code, etf_name, fetched, snap, market_date):
    old_date = snap.get("dataDate") or ""
    old_h = snap.get("latestHoldings") or {}
    old_ph = snap.get("prevHoldings") or {}
    old_t = snap.get("latestTrades") or {}
    old_d = snap.get("latestTradeDetails") or {}
    old_n = snap.get("stockNames") or {}
    old_pd = snap.get("prevDate")
    old_src = snap.get("source") or "cache"
    old_cnt = snap.get("holdingsCount") or len(old_h)

    if fetched:
        f_date = fetched["dataDate"]
        f_h = fetched.get("holdings") or {}
        f_w = fetched.get("weights") or {}
        f_n = {**old_n, **(fetched.get("names") or {})}
        f_t = fetched.get("trades") or {}
        f_d = fetched.get("tradeDetails") or {}
        if not f_t and f_h:
            if f_date > old_date and old_h:
                f_t, f_d = compute_diff_from_snapshots(f_h, old_h, f_n, f_w)
            elif f_date == old_date and old_ph:
                f_t, f_d = compute_diff_from_snapshots(f_h, old_ph, f_n, f_w)
        if not old_date or f_date > old_date:
            new_snap = {
                "dataDate": f_date,
                "prevDate": fetched.get("prevDate") or (old_date if old_date else None),
                "source": fetched["source"],
                "holdingsCount": fetched.get("holdingsCount") or len(f_h) or old_cnt,
                "latestHoldings": f_h or old_h,
                "prevHoldings": old_h if (f_h and old_h) else old_ph,
                "latestTrades": f_t,
                "latestTradeDetails": f_d,
                "stockNames": f_n,
            }
        elif f_date == old_date:
            use_new = len(f_t) > len(old_t) or (len(f_t) == len(old_t) and not old_t and f_t)
            new_snap = {
                "dataDate": old_date,
                "prevDate": fetched.get("prevDate") or old_pd,
                "source": fetched["source"] if use_new else old_src,
                "holdingsCount": max(old_cnt, len(f_h)),
                "latestHoldings": f_h if len(f_h) >= len(old_h) else old_h,
                "prevHoldings": old_ph,
                "latestTrades": f_t if use_new else old_t,
                "latestTradeDetails": f_d if use_new else old_d,
                "stockNames": f_n,
            }
        else:
            new_snap = snap
    else:
        new_snap = {
            "dataDate": old_date, "prevDate": old_pd, "source": old_src, "holdingsCount": old_cnt,
            "latestHoldings": old_h, "prevHoldings": old_ph, "latestTrades": old_t,
            "latestTradeDetails": old_d, "stockNames": old_n,
        }

    eff_date = new_snap.get("dataDate") or ""
    eff_t = new_snap.get("latestTrades") or {}
    eff_d = new_snap.get("latestTradeDetails") or {}
    is_stale = bool(eff_date and market_date and eff_date < market_date)
    if not eff_date:
        note = "尚無資料（等待投信公布）"
    elif is_stale:
        note = f"今日尚未公布，暫顯示最近資料 {eff_date}"
    elif not eff_t:
        note = f"資料日 {eff_date}（當日無明顯換股）"
    else:
        note = f"資料日 {eff_date}（{len(eff_t)} 筆異動）"

    return {
        "name": etf_name, "dataDate": eff_date or None, "prevDate": new_snap.get("prevDate"),
        "source": new_snap.get("source") or "none", "isStale": is_stale,
        "holdingsCount": int(new_snap.get("holdingsCount") or 0),
        "statusNote": note, "trades": eff_t, "tradeDetails": eff_d,
    }, new_snap


# ============================================================
# 3. 歷史 K 線、法人、財報與嚴格版 VCP（台美股共用引擎）
# ============================================================

def fetch_finmind(session, dataset, stock_id, start_date):
    params = {"dataset": dataset, "data_id": stock_id, "start_date": start_date}
    if FINMIND_TOKEN:
        params["token"] = FINMIND_TOKEN
    for attempt in range(2):
        try:
            r = session.get(FINMIND_API, params=params, headers=HEADERS, timeout=18)
            if r.status_code in (402, 429):
                return None
            r.raise_for_status()
            body = r.json()
            if body.get("status") != 200:
                msg = str(body.get("msg", ""))
                if any(k in msg.lower() for k in ("upper limit", "token", "quota")):
                    return None
                return []
            return body.get("data", []) or []
        except Exception:
            if attempt == 0:
                time.sleep(0.5)
    return None


def fetch_yahoo_chart(session: requests.Session, symbol: str, rng: str = "2y") -> Tuple[List[dict], dict]:
    url = YAHOO_CHART_URL.format(symbol=symbol)
    for attempt in range(2):
        try:
            r = session.get(url, params={"range": rng, "interval": "1d"}, headers=HEADERS, timeout=15)
            if r.status_code == 429:
                time.sleep(1.0)
                continue
            if r.status_code != 200:
                return [], {}
            payload = r.json()
            res = (payload.get("chart") or {}).get("result") or []
            if not res:
                return [], {}
            item = res[0]
            meta = item.get("meta") or {}
            ts_list = item.get("timestamp") or []
            quote = ((item.get("indicators") or {}).get("quote") or [{}])[0]
            opens = quote.get("open") or []
            highs = quote.get("high") or []
            lows = quote.get("low") or []
            closes = quote.get("close") or []
            vols = quote.get("volume") or []
            is_tw = symbol.endswith(".TW") or symbol.endswith(".TWO")
            bars: List[dict] = []
            for i, ts in enumerate(ts_list):
                c = closes[i] if i < len(closes) else None
                if c is None or c <= 0:
                    continue
                o = opens[i] if (i < len(opens) and opens[i] is not None) else c
                h = highs[i] if (i < len(highs) and highs[i] is not None) else max(o, c)
                l = lows[i] if (i < len(lows) and lows[i] is not None) else min(o, c)
                v = vols[i] if (i < len(vols) and vols[i] is not None) else 0
                d_iso = datetime.fromtimestamp(ts, tz=TZ_TW if is_tw else timezone.utc).strftime("%Y-%m-%d")
                bars.append({
                    "date": d_iso,
                    "open": round(float(o), 2), "high": round(float(h), 2),
                    "low": round(float(l), 2), "close": round(float(c), 2),
                    "volume": int(round(float(v) / 1000.0)) if is_tw else int(round(float(v))),
                })
            return bars[-260:], meta
        except Exception:
            if attempt == 0:
                time.sleep(0.5)
    return [], {}


def fetch_yahoo_ohlc_tw(session: requests.Session, code: str, market_hint: Optional[str] = None) -> List[dict]:
    suffixes = [".TWO", ".TW"] if market_hint == "TPEx" else [".TW", ".TWO"]
    for suf in suffixes:
        bars, _ = fetch_yahoo_chart(session, f"{code}{suf}", rng="2y")
        if len(bars) >= 40:
            return bars
    return []




def fetch_yahoo_intraday(session: requests.Session, symbol: str, max_pts: int = 20) -> List[float]:
    """抓取最新一個交易日的 15 分鐘分時收盤點位（供卡片內迷你當日股價走勢圖使用）。"""
    url = YAHOO_CHART_URL.format(symbol=symbol)
    try:
        r = session.get(url, params={"range": "1d", "interval": "15m"}, headers=HEADERS, timeout=10)
        if r.status_code != 200:
            return []
        payload = r.json()
        res = (payload.get("chart") or {}).get("result") or []
        if not res:
            return []
        quote = ((res[0].get("indicators") or {}).get("quote") or [{}])[0]
        closes = quote.get("close") or []
        pts = [round(float(c), 2) for c in closes if c is not None and float(c) > 0]
        if len(pts) < 2:
            return []
        if len(pts) > max_pts:
            step = (len(pts) - 1) / float(max_pts - 1)
            pts = [pts[int(round(i * step))] for i in range(max_pts)]
        return pts
    except Exception:
        return []


def batch_fetch_intraday(
    session: requests.Session,
    items: List[Tuple[str, str]],
    max_workers: int = 8,
) -> Dict[str, List[float]]:
    """並行抓取分時走勢，items 為 [(key, yahoo_symbol), ...]。"""
    out: Dict[str, List[float]] = {}
    if not items:
        return out

    def _job(pair: Tuple[str, str]):
        k, ysym = pair
        pts = fetch_yahoo_intraday(session, ysym)
        return k, pts

    with ThreadPoolExecutor(max_workers=max_workers) as ex:
        futs = [ex.submit(_job, it) for it in items]
        for fut in as_completed(futs):
            k, pts = fut.result()
            if pts:
                out[k] = pts
    return out


def parse_finmind_ohlc(rows):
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


def parse_finmind_inst(rows, max_days: int = INST_TARGET_DAYS):
    by_date: Dict[str, dict] = {}
    for r in rows:
        d = str(r.get("date", ""))[:10]
        if not d:
            continue
        by_date.setdefault(d, {"date": d, "foreign": 0.0, "trust": 0.0, "dealer": 0.0, "total": 0.0})
        net_lots = ((safe_float(r.get("buy")) or 0.0) - (safe_float(r.get("sell")) or 0.0)) / 1000.0
        name = str(r.get("name", ""))
        if name in ("Foreign_Investor", "Foreign_Dealer_Self"):
            by_date[d]["foreign"] += net_lots
        elif name == "Investment_Trust":
            by_date[d]["trust"] += net_lots
        else:
            by_date[d]["dealer"] += net_lots
    result = []
    for d in sorted(by_date.keys(), reverse=True)[:max_days]:
        it = by_date[d]
        fv, tv, dv = round(it["foreign"], 1), round(it["trust"], 1), round(it["dealer"], 1)
        result.append({"date": d, "foreign": fv, "trust": tv, "dealer": dv, "total": round(fv + tv + dv, 1)})
    return result


def date_to_quarter(date_str: str) -> str:
    try:
        y, m = int(date_str[:4]), int(date_str[5:7])
        return f"{y}Q{(m - 1) // 3 + 1}"
    except Exception:
        return date_str[:7]


def parse_finmind_financials(rows):
    by_date: Dict[str, Dict[str, float]] = {}
    for r in rows:
        d, t, v = str(r.get("date", ""))[:10], str(r.get("type", "")), safe_float(r.get("value"))
        if d and t and v is not None:
            by_date.setdefault(d, {})[t] = v
    out = []
    for d in sorted(by_date.keys(), reverse=True)[:20]:
        vals = by_date[d]
        rev = vals.get("Revenue")
        gp = vals.get("GrossProfit")
        oi = vals.get("OperatingIncome")
        ni = vals.get("EquityAttributableToOwnersOfParent")
        if ni is None:
            ni = vals.get("IncomeAfterTaxes")
        eps = vals.get("EPS")
        out.append({
            "quarter": date_to_quarter(d),
            "revenue": round(rev / 1e8, 2) if rev else None,
            "grossMargin": round(gp / rev * 100.0, 2) if (rev and gp is not None) else None,
            "opMargin": round(oi / rev * 100.0, 2) if (rev and oi is not None) else None,
            "netMargin": round(ni / rev * 100.0, 2) if (rev and ni is not None) else None,
            "eps": round(eps, 2) if eps is not None else None,
        })
    return out


def parse_finmind_monthly_rev(rows):
    rev_map: Dict[str, float] = {}
    parsed = []
    for r in rows:
        y, m, rev = r.get("revenue_year"), r.get("revenue_month"), safe_float(r.get("revenue"))
        if y is None or m is None or rev is None:
            continue
        yi, mi = int(y), int(m)
        ym = f"{yi:04d}-{mi:02d}"
        rev_map[ym] = rev
        parsed.append((yi, mi, ym, rev))
    parsed.sort(key=lambda x: x[2])
    # 保留最近 72 個月（至少 5 年完整年度＋當年度累計），並附帶單月 YoY/MoM
    out = []
    for yi, mi, ym, rev in reversed(parsed[-72:]):
        prev_y = f"{yi - 1:04d}-{mi:02d}"
        prev_m = f"{yi - 1:04d}-12" if mi == 1 else f"{yi:04d}-{mi - 1:02d}"
        yoy = round((rev / rev_map[prev_y] - 1.0) * 100.0, 2) if rev_map.get(prev_y) else None
        mom = round((rev / rev_map[prev_m] - 1.0) * 100.0, 2) if rev_map.get(prev_m) else None
        out.append({"month": ym, "revenue": round(rev / 1e8, 2), "yoy": yoy, "mom": mom})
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


def analyze_strict_vcp(ohlc: List[dict], params: dict = VCP_PARAMS, include_checks: bool = False) -> dict:
    n = len(ohlc)
    if n < 60:
        res = {
            "status": "none", "label": "資料不足", "stage2": False,
            "contractions": [], "pivot": None, "stopLoss": None, "volRatio": 1.0,
        }
        if include_checks:
            res.update({"s2Checks": [], "vcpChecks": [], "daysSpan": 0, "dryUp": False, "summary": "歷史 K 線不足 60 根"})
        return res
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

    avg_vol50 = vma50[-1] or (sum(vols[-min(n, 20):]) / min(n, 20))
    rec_slice = vols[-5:-1] if n >= 6 else vols[-1:]
    recent_vol = sum(rec_slice) / max(1, len(rec_slice))
    vol_ratio = (vols[-1] / avg_vol50) if avg_vol50 > 0 else 1.0
    dry_up = (recent_vol < avg_vol50 * 0.95) if avg_vol50 > 0 else False
    tight = final_depth is not None and final_depth <= params["maxFinal"]
    span_ok = days_span >= params["minDays"]
    higher_lows = len(valid_seq) >= 2 and all(
        valid_seq[i]["lPrice"] >= valid_seq[i - 1]["lPrice"] * 0.985 for i in range(1, len(valid_seq))
    )

    stop_loss = None
    if pivot is not None:
        fixed_stop = pivot * (1.0 - params["stopPct"] / 100.0)
        stop_loss = max(last_trough * 0.992, fixed_stop) if last_trough else fixed_stop

    status, label = "none", "無 VCP 型態"
    if stage2 and len(valid_seq) >= 2 and tight and span_ok and higher_lows:
        if last_c >= pivot and vol_ratio >= params["volMult"]:
            status, label = "breakout", "🔥 VCP 突破"
        elif last_c >= pivot * 0.93 and dry_up:
            status, label = "watch", "🎯 VCP 蓄勢"

    contractions = [f"-{w['depth']:.1f}%" for w in valid_seq]
    out = {
        "status": status, "label": label, "stage2": stage2,
        "contractions": contractions,
        "pivot": round(pivot, 2) if pivot is not None else None,
        "stopLoss": round(stop_loss, 2) if stop_loss is not None else None,
        "volRatio": round(vol_ratio, 2),
        "daysSpan": int(days_span),
        "dryUp": bool(dry_up),
    }
    if include_checks:
        summary = (
            f"符合 Stage 2＋{len(valid_seq)} 段收斂，帶量 ({vol_ratio:.2f}x) 突破樞紐 {pivot:.2f}" if status == "breakout"
            else (f"符合 Stage 2 與右側量縮，距樞紐 {pivot:.2f} 尚差 {max(0.0, (pivot / last_c - 1) * 100):.1f}%" if status == "watch"
                  else ("未完全符合 Stage 2 長期上升趨勢" if not stage2 else "近 130 日未偵測到合格遞減收斂波段"))
        )
        out["summary"] = summary
        out["s2Checks"] = [
            {"label": "股價 > MA150 且 > MA200", "ok": ck1, "val": f"{last_c:.1f} / {c150:.1f} / {c200:.1f}" if (c150 and c200) else "不足200日"},
            {"label": "MA150 > MA200", "ok": ck2, "val": f"{c150:.1f} vs {c200:.1f}" if (c150 and c200) else "不足200日"},
            {"label": "MA200 近 20 日上揚", "ok": ck3, "val": f"{((c200 - c200_prev) / c200_prev * 100):+.2f}%" if (c200 and c200_prev) else "—"},
            {"label": "股價 > MA50", "ok": ck4, "val": f"{last_c:.1f} vs {c50:.1f}" if c50 else "—"},
            {"label": "52週位階（距高-25%內且距低+30%上）", "ok": ck5, "val": f"距高 {(last_c / hi52 - 1) * 100:.1f}% / 距低 +{(last_c / lo52 - 1) * 100:.1f}%"},
        ]
        out["vcpChecks"] = [
            {"label": "真實收縮波段數 (≥2段)", "ok": len(valid_seq) >= 2, "val": f"{len(valid_seq)} 段 ({'→'.join(contractions)})" if contractions else "0 段"},
            {"label": f"整理期間壓縮 (≥{params['minDays']}日)", "ok": span_ok, "val": f"{days_span} 日"},
            {"label": "底部逐步墊高 (Higher Lows)", "ok": higher_lows, "val": ("成立" if higher_lows else "未墊高") if len(valid_seq) >= 2 else "—"},
            {"label": f"末段波幅緊縮 (≤{params['maxFinal']}%)", "ok": tight, "val": f"{final_depth:.1f}%" if final_depth is not None else "—"},
            {"label": "右側整理量縮 (低於50日均量)", "ok": dry_up, "val": "量縮窒息" if dry_up else "量能偏熱"},
            {"label": f"突破日量能確認 (≥{params['volMult']}x)", "ok": vol_ratio >= params["volMult"], "val": f"{vol_ratio:.2f}x"},
        ]
    return out


def compute_us_metrics(ohlc: List[dict]) -> dict:
    if not ohlc:
        return {}
    closes = [b["close"] for b in ohlc]
    highs = [b["high"] for b in ohlc]
    lows = [b["low"] for b in ohlc]
    vols = [b["volume"] for b in ohlc]
    n = len(closes)
    last_c = closes[-1]
    hi52 = max(highs[-min(n, 252):])
    lo52 = min(lows[-min(n, 252):])

    def ret_n(days: int) -> Optional[float]:
        if n <= days or closes[-1 - days] <= 0:
            return None
        return round((last_c / closes[-1 - days] - 1.0) * 100.0, 2)

    cur_yr = ohlc[-1]["date"][:4]
    ytd_base = None
    for b in ohlc:
        if b["date"].startswith(cur_yr):
            break
        ytd_base = b["close"]
    ret_ytd = round((last_c / ytd_base - 1.0) * 100.0, 2) if (ytd_base and ytd_base > 0) else None

    atr_pct = None
    if n >= 16:
        trs = [
            max(highs[i] - lows[i], abs(highs[i] - closes[i - 1]), abs(lows[i] - closes[i - 1]))
            for i in range(n - 14, n)
        ]
        atr_pct = round((sum(trs) / len(trs)) / last_c * 100.0, 2) if last_c > 0 else None

    v20 = sum(vols[-min(n, 20):]) / min(n, 20)
    avg_dv_m = round(v20 * last_c / 1e6, 1)
    ma50_v = sum(closes[-50:]) / 50 if n >= 50 else None
    ma150_v = sum(closes[-150:]) / 150 if n >= 150 else None
    ma200_v = sum(closes[-200:]) / 200 if n >= 200 else None

    r1, r3, r6, r12 = ret_n(21), ret_n(63), ret_n(126), ret_n(250)
    # IBD / Minervini 風格加權相對強度原始分（近 3 個月權重最高）
    rs_raw = 0.0
    w_sum = 0.0
    for val, w in ((r3, 0.40), (r6, 0.20), (r1, 0.20), (r12 if r12 is not None else ret_ytd, 0.20)):
        if val is not None:
            rs_raw += val * w
            w_sum += w
    rs_raw = round(rs_raw / w_sum, 2) if w_sum > 0 else 0.0

    return {
        "ret1m": r1, "ret3m": r3, "ret6m": r6, "retYtd": ret_ytd,
        "rsRaw": rs_raw, "rsRank": 50,
        "hi52": round(hi52, 2), "lo52": round(lo52, 2),
        "distHi52": round((last_c / hi52 - 1.0) * 100.0, 2) if hi52 > 0 else None,
        "distLo52": round((last_c / lo52 - 1.0) * 100.0, 2) if lo52 > 0 else None,
        "atrPct": atr_pct,
        "avgVol20": int(round(v20)),
        "avgDollarVolM": avg_dv_m,
        "ma50": round(ma50_v, 2) if ma50_v else None,
        "ma150": round(ma150_v, 2) if ma150_v else None,
        "ma200": round(ma200_v, 2) if ma200_v else None,
    }






def compute_tw_signals(ohlc: List[dict]) -> dict:
    """
    計算台股進階技術篩選訊號：
      - maBull: 均線多頭排列（收盤 > MA5 > MA10 > MA20 > MA60 且 MA20 較 5 日前上揚）
      - ma5Riding: 沿著五日線上揚（收盤 >= MA5、MA5 連 3 日上揚、近 5 日至少 4 日收盤 >= 當日 MA5、乖離率 0% ~ +6.5%）
      - volBreakout: 爆量長紅（收紅 K、單日漲幅 >= 4.0%、成交量 >= 20 日均量 * 2.0）
    """
    n = len(ohlc)
    if n < 22:
        return {"maBull": False, "ma5Riding": False, "volBreakout": False, "ma5": None, "ma5Bias": None, "volRatio20": None}
    closes = [b["close"] for b in ohlc]
    vols = [b["volume"] for b in ohlc]
    ma5 = calc_sma(closes, 5)
    ma10 = calc_sma(closes, 10)
    ma20 = calc_sma(closes, 20)
    ma60 = calc_sma(closes, 60)
    vma20 = calc_sma(vols, 20)

    last_b = ohlc[-1]
    prev_c = closes[-2]
    c = closes[-1]
    m5, m10, m20, m60 = ma5[-1], ma10[-1], ma20[-1], ma60[-1]

    # 1. 均線多頭排列
    m20_prev5 = ma20[-6] if n >= 26 else None
    ma_bull = bool(
        m5 and m10 and m20 and m60
        and c > m5 > m10 > m20 > m60
        and (m20_prev5 is None or m20 > m20_prev5)
    )

    # 2. 沿著五日線上揚
    ma5_bias = round((c / m5 - 1.0) * 100.0, 2) if (m5 and m5 > 0) else None
    ma5_up3 = bool(ma5[-1] and ma5[-2] and ma5[-3] and ma5[-1] > ma5[-2] > ma5[-3])
    above5_cnt = sum(
        1 for i in range(n - 5, n)
        if ma5[i] is not None and closes[i] >= ma5[i] * 0.995
    )
    ma5_riding = bool(
        m5 and c >= m5 and ma5_up3 and above5_cnt >= 4
        and ma5_bias is not None and -0.5 <= ma5_bias <= 6.5
    )

    # 3. 爆量長紅
    chg_pct = ((c - prev_c) / prev_c * 100.0) if prev_c > 0 else 0.0
    v20 = vma20[-1] or 0.0
    vr20 = round(vols[-1] / v20, 2) if v20 > 0 else None
    vol_breakout = bool(
        c > last_b["open"]
        and chg_pct >= 4.0
        and vr20 is not None and vr20 >= 2.0
    )

    return {
        "maBull": ma_bull,
        "ma5Riding": ma5_riding,
        "volBreakout": vol_breakout,
        "ma5": round(m5, 2) if m5 else None,
        "ma5Bias": ma5_bias,
        "volRatio20": vr20,
    }




def compute_weakness_signals(
    ohlc: List[dict],
    trust_streak: int = 0,
    foreign_streak: int = 0,
) -> dict:
    """
    判斷股票轉弱／轉空訊號（結合 2B 假突破、跌破頸線／123 法則、均線空頭與高檔爆量長黑出貨日）：
      1. falseBreakout (2B 假突破)：近 10 日曾突破前波高點 ([n-65:n-8])，但收盤跌回前高之下且距高點回落。
      2. necklineBreak (跌破頸線)：收盤跌破近 65 日波段回檔頸線低點（近 15 日內原在頸線之上）。
      3. maBear / maBearAlign (破月季線／均線轉空)：收盤低於 MA20 與 MA60、月線下彎且均線轉空。
      4. volDump (爆量長黑／出貨日)：近 3 日出現跌幅 >= 3% 且量能 >= 20 日均量 1.6x 之黑 K，且未站回中值。
      5. instSell (法人連賣)：投信或外資連續賣超 >= 3 日（台股）。
    """
    base = {
        "isWeak": False, "level": "none", "score": 0,
        "falseBreakout": False, "necklineBreak": False,
        "maBear": False, "maBearAlign": False, "volDump": False, "instSell": False,
        "priorHigh": None, "priorHighDate": None,
        "neckline": None, "necklineDate": None,
        "dumpDate": None, "dumpVolRatio": None,
        "ma20": None, "ma60": None,
        "tags": [], "reasons": [],
    }
    n = len(ohlc)
    if n < 35:
        return base

    closes = [b["close"] for b in ohlc]
    highs = [b["high"] for b in ohlc]
    lows = [b["low"] for b in ohlc]
    vols = [b["volume"] for b in ohlc]
    last_c = closes[-1]

    ma5 = calc_sma(closes, 5)
    ma10 = calc_sma(closes, 10)
    ma20 = calc_sma(closes, 20)
    ma60 = calc_sma(closes, 60)
    vma20 = calc_sma(vols, 20)
    m5, m10, m20, m60 = ma5[-1], ma10[-1], ma20[-1], ma60[-1]
    m20_prev5 = ma20[-6] if n >= 26 else None

    # 1. 突破前高失敗 / 2B 假突破
    prior_start = max(0, n - 65)
    prior_end = max(prior_start + 5, n - 10)
    prior_high = None
    prior_high_date = None
    if prior_end > prior_start:
        ph_idx = max(range(prior_start, prior_end), key=lambda idx: highs[idx])
        prior_high = round(float(highs[ph_idx]), 2)
        prior_high_date = ohlc[ph_idx]["date"]
    recent_slice = ohlc[max(0, n - 10):]
    rec_max_h = max(b["high"] for b in recent_slice)
    false_breakout = bool(
        prior_high is not None and prior_high > 0
        and rec_max_h >= prior_high * 1.003
        and last_c < prior_high * 0.992
        and last_c < rec_max_h * 0.968
    )

    # 2. 跌破頸線（利用近 90 日 3% ZigZag 波段找出前波高點間之頸線低點）
    neck_price = None
    neck_date = None
    neck_break = False
    win_start = max(0, n - 90)
    swings = find_swings(ohlc[win_start:], 0.03)
    # 找位於兩個高點之間，或位於前波高點之後、距離今日 5~65 根內的波段低點作為頸線
    cand_necks = []
    for si, (rel_i, stype, sprice) in enumerate(swings):
        if stype != "L":
            continue
        gi = win_start + rel_i
        if not (n - 65 <= gi <= n - 5):
            continue
        has_prev_h = any(swings[j][1] == "H" for j in range(0, si))
        has_next_h = any(swings[j][1] == "H" for j in range(si + 1, len(swings)))
        if has_prev_h and has_next_h:
            cand_necks.append((gi, sprice, 2))
        elif has_prev_h:
            cand_necks.append((gi, sprice, 1))
    if cand_necks:
        # 優先取雙頂之間的頸線（priority=2），其次取最新且明確跌破或最接近現價者
        cand_necks.sort(key=lambda x: (x[2], x[0]), reverse=True)
        for gi, sp, _ in cand_necks:
            rec15_max_c = max(closes[max(0, n - 15):n - 1]) if n >= 16 else max(closes[:-1])
            if rec15_max_c >= sp * 1.015:
                neck_price = round(float(sp), 2)
                neck_date = ohlc[gi]["date"]
                if last_c < sp * 0.992:
                    neck_break = True
                break
    # 若 ZigZag 未命中但有明顯區間支撐跌破（20~55 日低點失守）
    if not neck_break and n >= 45:
        box_start = max(0, n - 55)
        box_end = n - 8
        box_low_idx = min(range(box_start, box_end), key=lambda idx: lows[idx])
        box_low = lows[box_low_idx]
        rec12_high_c = max(closes[max(0, n - 12):n - 1])
        if box_low > 0 and rec12_high_c >= box_low * 1.04 and last_c < box_low * 0.99:
            neck_price = round(float(box_low), 2)
            neck_date = ohlc[box_low_idx]["date"]
            neck_break = True

    # 3. 跌破月季線／均線空頭
    ma_bear = bool(
        m20 is not None and m60 is not None
        and last_c < m20 and last_c < m60
        and (m20_prev5 is not None and m20 < m20_prev5)
        and ((m5 is not None and m5 < m20) or m20 < m60)
    )
    ma_bear_align = bool(
        m5 is not None and m10 is not None and m20 is not None and m60 is not None
        and last_c < m5 < m10 < m20 < m60
    )

    # 4. 近 3 日爆量長黑／出貨日 (Distribution Day)
    vol_dump = False
    dump_date = None
    dump_vr = None
    for off in (1, 2, 3):
        idx = n - off
        if idx < 1:
            continue
        b = ohlc[idx]
        pc = closes[idx - 1]
        v20_i = vma20[idx] or 0.0
        if pc <= 0 or v20_i <= 0:
            continue
        dpct = (b["close"] - pc) / pc * 100.0
        vr = b["volume"] / v20_i
        mid_body = (b["open"] + b["close"]) / 2.0
        if b["close"] < b["open"] and dpct <= -3.0 and vr >= 1.6 and last_c <= mid_body:
            vol_dump = True
            dump_date = b["date"]
            dump_vr = round(vr, 2)
            break

    # 5. 法人連賣（台股）
    inst_sell = bool(trust_streak <= -3 or foreign_streak <= -3)

    score = 0
    tags: List[str] = []
    reasons: List[str] = []
    if neck_break:
        score += 35
        tags.append("破頸線")
        reasons.append(f"收盤 {last_c:.2f} 跌破頸線 {neck_price:.2f}（{neck_date}），頭部成型")
    if false_breakout:
        score += 30
        tags.append("假突破")
        reasons.append(f"近 10 日突破前高 {prior_high:.2f}（{prior_high_date}）後跌回下方（2B 反轉）")
    if ma_bear:
        score += 25
        tags.append("空頭排列" if ma_bear_align else "破月季線")
        if ma_bear_align:
            score += 10
            reasons.append(f"均線空頭排列且跌破月線 {m20:.2f}／季線 {m60:.2f}")
        else:
            reasons.append(f"股價跌破月線 {m20:.2f} 與季線 {m60:.2f} 且月線下彎")
    if vol_dump:
        score += 20
        tags.append("爆量長黑")
        reasons.append(f"{dump_date} 爆量長黑出貨（量比 {dump_vr:.1f}x），尚未站回黑K中值")
    if inst_sell:
        score += 15
        tags.append("法人連賣")
        parts = []
        if trust_streak <= -3:
            parts.append(f"投信連賣 {abs(trust_streak)} 日")
        if foreign_streak <= -3:
            parts.append(f"外資連賣 {abs(foreign_streak)} 日")
        reasons.append("／".join(parts) + "，籌碼鬆動")

    score = min(100, score)
    level = "high" if score >= 55 else ("warn" if score >= 30 else "none")
    return {
        "isWeak": score >= 30,
        "level": level,
        "score": score,
        "falseBreakout": false_breakout,
        "necklineBreak": neck_break,
        "maBear": ma_bear,
        "maBearAlign": ma_bear_align,
        "volDump": vol_dump,
        "instSell": inst_sell,
        "priorHigh": prior_high,
        "priorHighDate": prior_high_date,
        "neckline": neck_price,
        "necklineDate": neck_date,
        "dumpDate": dump_date,
        "dumpVolRatio": dump_vr,
        "ma20": round(float(m20), 2) if m20 is not None else None,
        "ma60": round(float(m60), 2) if m60 is not None else None,
        "tags": tags,
        "reasons": reasons,
    }


def compute_tw_metrics(ohlc: List[dict]) -> dict:
    """計算台股多週期動能、RS 原始分、52 週位階、ATR% 與均線（台股 volume 單位為張）。"""
    if not ohlc:
        return {}
    closes = [b["close"] for b in ohlc]
    highs = [b["high"] for b in ohlc]
    lows = [b["low"] for b in ohlc]
    vols = [b["volume"] for b in ohlc]
    n = len(closes)
    last_c = closes[-1]
    hi52 = max(highs[-min(n, 252):])
    lo52 = min(lows[-min(n, 252):])

    def ret_n(days: int) -> Optional[float]:
        if n <= days or closes[-1 - days] <= 0:
            return None
        return round((last_c / closes[-1 - days] - 1.0) * 100.0, 2)

    cur_yr = ohlc[-1]["date"][:4]
    ytd_base = None
    for b in ohlc:
        if b["date"].startswith(cur_yr):
            break
        ytd_base = b["close"]
    ret_ytd = round((last_c / ytd_base - 1.0) * 100.0, 2) if (ytd_base and ytd_base > 0) else None

    atr_pct = None
    if n >= 16:
        trs = [
            max(highs[i] - lows[i], abs(highs[i] - closes[i - 1]), abs(lows[i] - closes[i - 1]))
            for i in range(n - 14, n)
        ]
        atr_pct = round((sum(trs) / len(trs)) / last_c * 100.0, 2) if last_c > 0 else None

    v20 = sum(vols[-min(n, 20):]) / min(n, 20)
    avg_turn_yi = round(v20 * last_c * 1000.0 / 1e8, 2)
    ma50_v = sum(closes[-50:]) / 50 if n >= 50 else None
    ma150_v = sum(closes[-150:]) / 150 if n >= 150 else None
    ma200_v = sum(closes[-200:]) / 200 if n >= 200 else None

    r1, r3, r6, r12 = ret_n(21), ret_n(63), ret_n(126), ret_n(250)
    rs_raw = 0.0
    w_sum = 0.0
    for val, w in ((r3, 0.40), (r6, 0.20), (r1, 0.20), (r12 if r12 is not None else ret_ytd, 0.20)):
        if val is not None:
            rs_raw += val * w
            w_sum += w
    rs_raw = round(rs_raw / w_sum, 2) if w_sum > 0 else 0.0

    return {
        "ret1m": r1, "ret3m": r3, "ret6m": r6, "retYtd": ret_ytd,
        "rsRaw": rs_raw, "rsRank": None,
        "hi52": round(hi52, 2), "lo52": round(lo52, 2),
        "distHi52": round((last_c / hi52 - 1.0) * 100.0, 2) if hi52 > 0 else None,
        "distLo52": round((last_c / lo52 - 1.0) * 100.0, 2) if lo52 > 0 else None,
        "atrPct": atr_pct,
        "avgVol20": int(round(v20)),
        "avgTurnYi": avg_turn_yi,
        "ma50": round(ma50_v, 2) if ma50_v else None,
        "ma150": round(ma150_v, 2) if ma150_v else None,
        "ma200": round(ma200_v, 2) if ma200_v else None,
    }


def build_tw_all_market_file(
    session: requests.Session,
    now_tw: datetime,
    market_date: str,
    all_quotes: Dict[str, dict],
    twse_inst: Dict[str, dict],
    tpex_inst: Dict[str, dict],
    inst_streaks: Dict[str, dict],
    all_margins: Dict[str, dict],
    stocks_out: Dict[str, dict],
):
    """產出 tw_all_data.json：涵蓋全台灣上市(TWSE)與上櫃(TPEx)所有個股＋ETF，並對流動性前段標的自動做嚴格版 VCP 掃描。"""
    old_all = load_json_file(TW_ALL_DATA_PATH)
    old_map = old_all.get("stocks") if isinstance(old_all.get("stocks"), dict) else {}

    # 篩出所有上市櫃普通股 (1000~9999) 與 台股 ETF (00xxx)
    universe: Dict[str, dict] = {}
    for code, q in all_quotes.items():
        is_common = bool(re.fullmatch(r"[1-9]\d{3}", code))
        is_etf = bool(re.fullmatch(r"00\d{2,4}[A-Z]?", code))
        if not (is_common or is_etf):
            continue
        close = float(q.get("close") or 0.0)
        vol = int(q.get("volume") or 0)
        turn_yi = round(close * vol * 1000.0 / 1e8, 2) if close > 0 else 0.0
        inst = twse_inst.get(code) or tpex_inst.get(code) or {}
        stk_info = inst_streaks.get(code) or {}
        old_e0 = old_map.get(code) if isinstance(old_map.get(code), dict) else {}
        mg = all_margins.get(code) or (old_e0.get("margin") if isinstance(old_e0.get("margin"), dict) else None)
        base_name, base_sec = ETF_0050_STOCKS.get(code, (None, None))
        universe[code] = {
            "code": code,
            "name": base_name or q.get("name") or code,
            "market": q.get("market") or "TWSE",
            "sector": base_sec or q.get("sector") or ("台股ETF" if is_etf else ("上市" if q.get("market") == "TWSE" else "上櫃")),
            "isEtf": is_etf,
            "in0050": code in ETF_0050_STOCKS,
            "open": round(float(q.get("open") or close), 2),
            "high": round(float(q.get("high") or close), 2),
            "low": round(float(q.get("low") or close), 2),
            "price": round(close, 2),
            "close": round(close, 2),
            "change": round(float(q.get("change") or 0.0), 2),
            "changePct": round(float(q.get("changePct") or 0.0), 2),
            "volume": vol,
            "turnoverYi": turn_yi,
            "trustLots": inst.get("trust") if inst.get("trust") is not None else stk_info.get("trustLots"),
            "foreignLots": inst.get("foreign") if inst.get("foreign") is not None else stk_info.get("foreignLots"),
            "instTotal": inst.get("total"),
            "trustStreak": int(stk_info.get("trustStreak") or 0),
            "foreignStreak": int(stk_info.get("foreignStreak") or 0),
            "trust5d": stk_info.get("trust5d"),
            "foreign5d": stk_info.get("foreign5d"),
            "margin": mg,
            "dataDate": q.get("date") or market_date,
        }

    # 找出尚未在 stocks_out 掃描過、但今日成交額最高的上市櫃普通股做並行 VCP 掃描
    candidates = [
        (code, u["market"], u["turnoverYi"], u["volume"])
        for code, u in universe.items()
        if (not u["isEtf"]) and (code not in stocks_out) and u["volume"] >= 100
    ]
    candidates.sort(key=lambda x: (x[2], x[3]), reverse=True)
    scan_targets = candidates[:TW_ALL_VCP_LIMIT]
    print(f"[TW-ALL] 全市場收錄 {len(universe)} 檔，準備額外並行 VCP 掃描前 {len(scan_targets)} 檔熱門上市櫃個股...")

    def worker(item):
        c, mkt = item[0], item[1]
        suf = ".TWO" if mkt == "TPEx" else ".TW"
        bars, _ = fetch_yahoo_chart(session, f"{c}{suf}", rng="2y")
        if len(bars) < 40:
            alt = ".TW" if suf == ".TWO" else ".TWO"
            bars, _ = fetch_yahoo_chart(session, f"{c}{alt}", rng="2y")
        return c, bars

    extra_bars_map: Dict[str, List[dict]] = {}
    if scan_targets:
        with ThreadPoolExecutor(max_workers=6) as ex:
            futs = [ex.submit(worker, it) for it in scan_targets]
            done_c = 0
            for fut in as_completed(futs):
                c, bars = fut.result()
                if bars:
                    extra_bars_map[c] = bars
                done_c += 1
                if done_c % 100 == 0:
                    print(f"[TW-ALL] VCP 掃描進度 {done_c}/{len(scan_targets)} (成功 {len(extra_bars_map)})")

    out_stocks: Dict[str, dict] = {}
    twse_cnt = 0
    tpex_cnt = 0
    etf_cnt = 0
    scanned_cnt = 0
    s2_cnt = 0
    brk_cnt = 0
    wat_cnt = 0
    embed_cnt = 0

    for code, u in universe.items():
        if u["isEtf"]:
            etf_cnt += 1
        elif u["market"] == "TPEx":
            tpex_cnt += 1
        else:
            twse_cnt += 1

        entry = dict(u)
        bars: List[dict] = []
        in_core = code in stocks_out

        if in_core and isinstance(stocks_out[code].get("ohlc"), list) and stocks_out[code]["ohlc"]:
            bars = stocks_out[code]["ohlc"]
        elif code in extra_bars_map:
            bars = list(extra_bars_map[code])
            # 確保最後一根為今日 TWSE/TPEx 官方收盤價
            q = all_quotes.get(code)
            if q and bars:
                if bars[-1]["date"] == q["date"]:
                    bars[-1] = {
                        "date": q["date"], "open": q["open"], "high": q["high"],
                        "low": q["low"], "close": q["close"], "volume": q["volume"],
                    }
                elif q["date"] > bars[-1]["date"]:
                    bars.append({
                        "date": q["date"], "open": q["open"], "high": q["high"],
                        "low": q["low"], "close": q["close"], "volume": q["volume"],
                    })
                    bars = bars[-260:]

        if len(bars) >= 60:
            vcp = analyze_strict_vcp(bars, VCP_PARAMS, include_checks=True)
            metrics = compute_tw_metrics(bars)
            signals = compute_tw_signals(bars)
            weakness = compute_weakness_signals(
                bars,
                trust_streak=int(entry.get("trustStreak") or 0),
                foreign_streak=int(entry.get("foreignStreak") or 0),
            )
            scanned_cnt += 1
            if vcp.get("stage2"):
                s2_cnt += 1
            if vcp.get("status") == "breakout":
                brk_cnt += 1
            elif vcp.get("status") == "watch":
                wat_cnt += 1
            entry["vcp"] = vcp
            entry["metrics"] = metrics
            entry["signals"] = signals
            entry["weakness"] = weakness
            entry["scanned"] = True
            # 若為突破/蓄勢或高度轉弱（假突破/破頸線）且不在核心池中，內嵌精簡 K 線供手機秒開畫圖
            need_weak_embed = bool(weakness.get("falseBreakout") or weakness.get("necklineBreak")) and embed_cnt < 180
            if (not in_core) and (vcp.get("status") in ("breakout", "watch") or need_weak_embed):
                entry["ohlcC"] = [[b["date"], b["open"], b["high"], b["low"], b["close"], b["volume"]] for b in bars]
                entry["hasOhlc"] = True
                embed_cnt += 1
            else:
                entry["hasOhlc"] = bool(in_core)
        else:
            old_e = old_map.get(code) if isinstance(old_map.get(code), dict) else None
            if old_e and old_e.get("scanned"):
                entry["vcp"] = old_e.get("vcp")
                entry["metrics"] = old_e.get("metrics") or {}
                entry["signals"] = old_e.get("signals") or {"maBull": False, "ma5Riding": False, "volBreakout": False}
                entry["weakness"] = old_e.get("weakness") or compute_weakness_signals([])
                entry["scanned"] = True
                entry["hasOhlc"] = bool(old_e.get("hasOhlc"))
                if old_e.get("ohlcC"):
                    entry["ohlcC"] = old_e["ohlcC"]
                    embed_cnt += 1
                scanned_cnt += 1
                if (entry["vcp"] or {}).get("stage2"):
                    s2_cnt += 1
                if (entry["vcp"] or {}).get("status") == "breakout":
                    brk_cnt += 1
                elif (entry["vcp"] or {}).get("status") == "watch":
                    wat_cnt += 1
            else:
                entry["vcp"] = {"status": "none", "label": "未掃描", "stage2": False, "contractions": []}
                entry["metrics"] = {}
                entry["signals"] = {"maBull": False, "ma5Riding": False, "volBreakout": False}
                entry["weakness"] = compute_weakness_signals([])
                entry["scanned"] = False
                entry["hasOhlc"] = False

        out_stocks[code] = entry

    # 計算全市場已掃描標的之 RS 相對強度百分位 (1~99)
    rs_list = sorted(
        [
            (c, float((st.get("metrics") or {}).get("rsRaw", 0.0)))
            for c, st in out_stocks.items()
            if st.get("scanned") and not st.get("isEtf")
        ],
        key=lambda x: x[1],
    )
    tot_rs = max(1, len(rs_list))
    for i, (c, _) in enumerate(rs_list):
        out_stocks[c]["metrics"]["rsRank"] = max(1, min(99, int(round((i + 1) / tot_rs * 99))))

    # 補抓熱門／VCP／轉弱／0050 標的之真實當日分時走勢（最多 220 檔，約 10~15 秒）
    intra_cands = []
    for c, st in out_stocks.items():
        if st.get("intraday"):
            continue
        if c in stocks_out and stocks_out[c].get("intraday"):
            st["intraday"] = stocks_out[c]["intraday"]
            continue
        v_st = (st.get("vcp") or {}).get("status")
        w_st = (st.get("weakness") or {}).get("isWeak")
        prio = 3 if v_st in ("breakout", "watch") else (2 if w_st else (1 if st.get("in0050") else 0))
        intra_cands.append((prio, float(st.get("turnoverYi") or 0.0), c, st.get("market") or "TWSE"))
    intra_cands.sort(key=lambda x: (x[0], x[1]), reverse=True)
    intra_jobs = [(c, f"{c}.TWO" if mkt == "TPEx" else f"{c}.TW") for _, _, c, mkt in intra_cands[:220]]
    intra_map = batch_fetch_intraday(session, intra_jobs, max_workers=8)
    for c, pts in intra_map.items():
        if c in out_stocks:
            out_stocks[c]["intraday"] = pts
    print(f"[TW-ALL] 當日分時走勢補齊：{len(intra_map)}/{len(intra_jobs)} 檔")

    tw_all_payload = {
        "version": "7.9",
        "date": market_date,
        "updated_at": now_tw.strftime("%Y-%m-%d %H:%M:%S"),
        "source": f"TWSE({twse_cnt}) + TPEx({tpex_cnt}) + ETF({etf_cnt}) | VCP掃描 {scanned_cnt}檔",
        "tw_all_meta": {
            "total": len(out_stocks),
            "commonCount": twse_cnt + tpex_cnt,
            "twseCount": twse_cnt,
            "tpexCount": tpex_cnt,
            "etfCount": etf_cnt,
            "scannedCount": scanned_cnt,
            "stage2Count": s2_cnt,
            "vcpBreakoutCount": brk_cnt,
            "vcpWatchCount": wat_cnt,
            "ohlcEmbeddedCount": embed_cnt,
            "maBullCount": sum(1 for x in out_stocks.values() if (x.get("signals") or {}).get("maBull")),
            "ma5RidingCount": sum(1 for x in out_stocks.values() if (x.get("signals") or {}).get("ma5Riding")),
            "volBreakoutCount": sum(1 for x in out_stocks.values() if (x.get("signals") or {}).get("volBreakout")),
            "trustStreakCount": sum(1 for x in out_stocks.values() if (x.get("trustStreak") or 0) >= 2),
            "foreignStreakCount": sum(1 for x in out_stocks.values() if (x.get("foreignStreak") or 0) >= 2),
            "marginCount": sum(1 for x in out_stocks.values() if x.get("margin")),
            "weakCount": sum(1 for x in out_stocks.values() if (x.get("weakness") or {}).get("isWeak")),
            "falseBreakoutCount": sum(1 for x in out_stocks.values() if (x.get("weakness") or {}).get("falseBreakout")),
            "necklineBreakCount": sum(1 for x in out_stocks.values() if (x.get("weakness") or {}).get("necklineBreak")),
        },
        "stocks": out_stocks,
    }
    with TW_ALL_DATA_PATH.open("w", encoding="utf-8") as f:
        json.dump(tw_all_payload, f, ensure_ascii=False, separators=(",", ":"))
    print(
        f"[DONE-TW-ALL] tw_all_data.json={TW_ALL_DATA_PATH.stat().st_size / 1024:.1f}KB | "
        f"上市={twse_cnt}/上櫃={tpex_cnt}/ETF={etf_cnt} | VCP掃描={scanned_cnt} (突破={brk_cnt}/蓄勢={wat_cnt})"
    )


def merge_ohlc(existing: List[dict], new_bars: List[dict], max_bars: int = 260) -> List[dict]:
    by_date = {b["date"]: b for b in existing if isinstance(b, dict) and b.get("date")}
    for b in new_bars:
        if b.get("date") and b.get("close", 0) > 0:
            by_date[b["date"]] = b
    return [by_date[d] for d in sorted(by_date.keys())][-max_bars:]


def merge_inst(existing: List[dict], new_rows: List[dict], max_days: int = INST_TARGET_DAYS) -> List[dict]:
    by_date = {r["date"]: r for r in existing if isinstance(r, dict) and r.get("date")}
    for r in new_rows:
        if r.get("date"):
            by_date[r["date"]] = r
    return [by_date[d] for d in sorted(by_date.keys(), reverse=True)[:max_days]]


# ============================================================
# 4. 美股候選池：標普500 (S&P 500) + SOXX
# ============================================================

def fetch_sp500_list(session: requests.Session) -> Tuple[Dict[str, Tuple[str, str]], str]:
    out: Dict[str, Tuple[str, str]] = {}
    try:
        r = session.get(SP500_CSV_URL, headers=HEADERS, timeout=15)
        if r.status_code == 200 and "Symbol" in r.text[:200]:
            for row in csv.DictReader(io.StringIO(r.text)):
                sym = norm_us_ticker(row.get("Symbol", ""))
                if sym:
                    out[sym] = (str(row.get("Security", sym)).strip(), str(row.get("GICS Sector", "US Equity")).strip())
            if len(out) >= 400:
                print(f"[US] S&P 500 清單 (GitHub CSV)：{len(out)} 檔")
                return out, "github_sp500_csv"
    except Exception as exc:
        print(f"[WARN] S&P 500 CSV 失敗：{exc}")

    if HAS_BS4:
        try:
            r = session.get(SP500_WIKI_URL, headers=HEADERS, timeout=15)
            if r.status_code == 200:
                soup = BeautifulSoup(r.text, "html.parser")
                tbl = soup.find("table", {"id": "constituents"})
                if tbl:
                    for tr in tbl.find_all("tr")[1:]:
                        tds = tr.find_all("td")
                        if len(tds) >= 3:
                            sym = norm_us_ticker(tds[0].get_text(strip=True))
                            if sym:
                                out[sym] = (tds[1].get_text(strip=True), tds[2].get_text(strip=True))
                if len(out) >= 400:
                    print(f"[US] S&P 500 清單 (Wikipedia)：{len(out)} 檔")
                    return out, "wikipedia_sp500"
        except Exception as exc:
            print(f"[WARN] S&P 500 Wikipedia 失敗：{exc}")

    for sym, name, sec in FALLBACK_SP500:
        out[sym] = (name, sec)
    print(f"[US] 使用內建 S&P 500 核心清單：{len(out)} 檔")
    return out, "fallback_core"


def fetch_soxx_list(session: requests.Session) -> Tuple[Dict[str, str], str]:
    out: Dict[str, str] = {}
    try:
        r = session.get(ISHARES_SOXX_CSV_URL, headers=HEADERS, timeout=15)
        if r.status_code == 200 and "Ticker" in r.text[:2500]:
            lines = r.text.splitlines()
            hdr_idx = next((i for i, ln in enumerate(lines) if ln.startswith("Ticker,")), -1)
            if hdr_idx >= 0:
                for row in csv.DictReader(io.StringIO("\n".join(lines[hdr_idx:]))):
                    asset = str(row.get("Asset Class", "")).strip()
                    if asset and "Equity" not in asset:
                        continue
                    sym = norm_us_ticker(row.get("Ticker", ""))
                    if sym and sym != "-" and len(sym) <= 6:
                        out[sym] = str(row.get("Name", sym)).strip()
                if len(out) >= 15:
                    print(f"[US] SOXX 成分股 (iShares CSV)：{len(out)} 檔")
                    return out, "ishares_soxx_csv"
    except Exception as exc:
        print(f"[WARN] iShares SOXX CSV 失敗：{exc}")

    for sym, name in FALLBACK_SOXX:
        out[sym] = name
    print(f"[US] 使用內建 SOXX 核心清單：{len(out)} 檔")
    return out, "fallback_soxx"



def fetch_usd_twd_fx(session: requests.Session, fallback_rate: float = 32.50) -> Tuple[float, Optional[str]]:
    bars, meta = fetch_yahoo_chart(session, "TWD=X", rng="5d")
    px = meta.get("regularMarketPrice")
    if px and float(px) > 20.0:
        d = bars[-1]["date"] if bars else datetime.now(TZ_TW).strftime("%Y-%m-%d")
        return round(float(px), 3), d
    if bars and bars[-1]["close"] > 20.0:
        return round(float(bars[-1]["close"]), 3), bars[-1]["date"]
    return fallback_rate, None


def run_us_pipeline(session: requests.Session, now_tw: datetime):
    old_us = load_json_file(US_DATA_PATH)
    old_fx = float(((old_us.get("fx") or {}).get("usdTwd")) or 32.50)
    fx_rate, fx_date = fetch_usd_twd_fx(session, fallback_rate=old_fx)
    print(f"[US] USD/TWD 匯率：{fx_rate} ({fx_date or '沿用快取'})")
    sp500_map, sp500_src = fetch_sp500_list(session)
    soxx_map, soxx_src = fetch_soxx_list(session)

    pool_info: Dict[str, dict] = {
        "VOO": {"name": "Vanguard S&P 500 ETF", "sector": "大盤基準ETF", "pools": ["SP500", "VOO"], "isEtf": True},
        "SOXX": {"name": "iShares Semiconductor ETF", "sector": "半導體ETF", "pools": ["SOXX"], "isEtf": True},
    }
    for sym, (name, sec) in sp500_map.items():
        pool_info[sym] = {"name": name, "sector": normalize_gics_sector(sec), "pools": ["SP500", "VOO"], "isEtf": False}
    for sym, name in soxx_map.items():
        if sym in pool_info:
            if "SOXX" not in pool_info[sym]["pools"]:
                pool_info[sym]["pools"].append("SOXX")
        else:
            pool_info[sym] = {"name": name, "sector": "資訊科技 (IT)", "pools": ["SOXX"], "isEtf": False}

    priority_syms = ["VOO", "SOXX"] + [s for s in soxx_map.keys() if s not in ("VOO", "SOXX")]
    rest_syms = [s for s in pool_info.keys() if s not in priority_syms]
    ordered_syms = (priority_syms + [s for s in rest_syms if s in US_EMBED_CORE_SET] + [s for s in rest_syms if s not in US_EMBED_CORE_SET])[:US_SCAN_LIMIT]

    print(f"[US] 準備掃描美股池共 {len(ordered_syms)} 檔（S&P 500={len(sp500_map)}, SOXX={len(soxx_map)}）")

    def worker(sym: str):
        bars, meta = fetch_yahoo_chart(session, sym, rng="2y")
        return sym, bars, meta

    fetched_map: Dict[str, Tuple[List[dict], dict]] = {}
    with ThreadPoolExecutor(max_workers=6) as ex:
        futs = [ex.submit(worker, s) for s in ordered_syms]
        done_cnt = 0
        for fut in as_completed(futs):
            sym, bars, meta = fut.result()
            if bars:
                fetched_map[sym] = (bars, meta)
            done_cnt += 1
            if done_cnt % 100 == 0:
                print(f"[US] 抓取進度 {done_cnt}/{len(ordered_syms)} (成功 {len(fetched_map)})")

    old_stocks = old_us.get("stocks") if isinstance(old_us.get("stocks"), dict) else {}
    us_stocks_out: Dict[str, dict] = {}
    vcp_brk_cnt = 0
    vcp_wat_cnt = 0
    s2_cnt = 0
    market_date = None

    for sym in ordered_syms:
        info = pool_info[sym]
        pair = fetched_map.get(sym)
        old_s = old_stocks.get(sym) if isinstance(old_stocks.get(sym), dict) else {}
        if pair:
            bars, _ = pair
            last_b = bars[-1]
            prev_b = bars[-2] if len(bars) >= 2 else last_b
            price = round(float(last_b["close"]), 2)
            prev_c = float(prev_b["close"]) if prev_b["close"] else price
            chg = round(price - prev_c, 2)
            chg_pct = round((chg / prev_c) * 100.0, 2) if prev_c > 0 else 0.0
            vol = int(last_b["volume"])
            if not market_date or last_b["date"] > market_date:
                market_date = last_b["date"]
            vcp = analyze_strict_vcp(bars, VCP_PARAMS, include_checks=True)
            metrics = compute_us_metrics(bars)
            weakness = compute_weakness_signals(bars)
            if vcp["status"] == "breakout":
                vcp_brk_cnt += 1
            elif vcp["status"] == "watch":
                vcp_wat_cnt += 1
            if vcp.get("stage2"):
                s2_cnt += 1

            embed_ohlc = (
                info["isEtf"]
                or ("SOXX" in info["pools"])
                or (sym in US_EMBED_CORE_SET)
                or (vcp["status"] in ("breakout", "watch"))
                or bool(weakness.get("falseBreakout") or weakness.get("necklineBreak"))
            )
            entry = {
                "code": sym, "name": info["name"], "sector": info["sector"],
                "pools": info["pools"], "isEtf": info["isEtf"],
                "open": round(float(last_b["open"]), 2), "high": round(float(last_b["high"]), 2), "low": round(float(last_b["low"]), 2),
                "price": price, "close": price, "change": chg, "changePct": chg_pct,
                "volume": vol, "dataDate": last_b["date"],
                "vcp": vcp, "metrics": metrics, "weakness": weakness, "hasOhlc": bool(embed_ohlc),
            }
            if embed_ohlc:
                entry["ohlcC"] = [[b["date"], b["open"], b["high"], b["low"], b["close"], b["volume"]] for b in bars]
            us_stocks_out[sym] = entry
        elif old_s:
            us_stocks_out[sym] = old_s
            st_v = (old_s.get("vcp") or {}).get("status")
            if st_v == "breakout":
                vcp_brk_cnt += 1
            elif st_v == "watch":
                vcp_wat_cnt += 1
            if (old_s.get("vcp") or {}).get("stage2"):
                s2_cnt += 1

    # 計算全樣本池 RS 相對強度百分位 (1~99)
    rs_items = sorted(
        [(sym, float((st.get("metrics") or {}).get("rsRaw", 0.0))) for sym, st in us_stocks_out.items()],
        key=lambda x: x[1],
    )
    total_rs = max(1, len(rs_items))
    for rank_i, (sym, _) in enumerate(rs_items):
        pct = max(1, min(99, int(round((rank_i + 1) / total_rs * 99))))
        if "metrics" in us_stocks_out[sym]:
            us_stocks_out[sym]["metrics"]["rsRank"] = pct

    # 補抓美股核心／SOXX／VCP／轉弱／高成交額前 200 檔當日分時走勢
    us_intra_cands = []
    for sym, st in us_stocks_out.items():
        v_st = (st.get("vcp") or {}).get("status")
        w_st = (st.get("weakness") or {}).get("isWeak")
        prio = 4 if st.get("isEtf") else (3 if v_st in ("breakout", "watch") else (2 if ("SOXX" in (st.get("pools") or []) or w_st) else (1 if sym in US_EMBED_CORE_SET else 0)))
        dv = float((st.get("metrics") or {}).get("avgDollarVolM") or 0.0)
        us_intra_cands.append((prio, dv, sym))
    us_intra_cands.sort(key=lambda x: (x[0], x[1]), reverse=True)
    us_intra_jobs = [(sym, sym) for _, _, sym in us_intra_cands[:200]]
    us_intra_map = batch_fetch_intraday(session, us_intra_jobs, max_workers=8)
    for sym, pts in us_intra_map.items():
        if sym in us_stocks_out:
            us_stocks_out[sym]["intraday"] = pts
    print(f"[US] 當日分時走勢補齊：{len(us_intra_map)}/{len(us_intra_jobs)} 檔")

    us_payload = {
        "version": "7.9",
        "date": market_date or now_tw.strftime("%Y-%m-%d"),
        "updated_at": now_tw.strftime("%Y-%m-%d %H:%M:%S"),
        "fx": {"usdTwd": fx_rate, "date": fx_date or now_tw.strftime("%Y-%m-%d")},
        "source": f"Yahoo Finance v8 ({len(fetched_map)}檔) | SP500:{sp500_src} | SOXX:{soxx_src}",
        "us_meta": {
            "total": len(us_stocks_out),
            "sp500Count": sum(1 for x in us_stocks_out.values() if "SP500" in x.get("pools", [])),
            "soxxCount": sum(1 for x in us_stocks_out.values() if "SOXX" in x.get("pools", [])),
            "overlapCount": sum(1 for x in us_stocks_out.values() if "SP500" in x.get("pools", []) and "SOXX" in x.get("pools", [])),
            "stage2Count": s2_cnt,
            "vcpBreakoutCount": vcp_brk_cnt,
            "vcpWatchCount": vcp_wat_cnt,
            "weakCount": sum(1 for x in us_stocks_out.values() if (x.get("weakness") or {}).get("isWeak")),
            "falseBreakoutCount": sum(1 for x in us_stocks_out.values() if (x.get("weakness") or {}).get("falseBreakout")),
            "necklineBreakCount": sum(1 for x in us_stocks_out.values() if (x.get("weakness") or {}).get("necklineBreak")),
            "ohlcEmbeddedCount": sum(1 for x in us_stocks_out.values() if x.get("hasOhlc")),
            "sp500Source": sp500_src,
            "soxxSource": soxx_src,
        },
        "stocks": us_stocks_out,
    }
    with US_DATA_PATH.open("w", encoding="utf-8") as f:
        json.dump(us_payload, f, ensure_ascii=False, separators=(",", ":"))
    kb_us = US_DATA_PATH.stat().st_size / 1024.0
    print(
        f"[DONE-US] us_data.json={kb_us:.1f}KB | 總檔數={len(us_stocks_out)} | "
        f"Stage2={s2_cnt} | VCP突破={vcp_brk_cnt}/蓄勢={vcp_wat_cnt} | 內嵌K線={us_payload['us_meta']['ohlcEmbeddedCount']}"
    )


def run_tw_pipeline(session: requests.Session, now_tw: datetime):
    today_iso = now_tw.strftime("%Y-%m-%d")
    start_price_full = (now_tw - timedelta(days=390)).strftime("%Y-%m-%d")
    start_inst_3m = (now_tw - timedelta(days=110)).strftime("%Y-%m-%d")
    start_fin = f"{now_tw.year - 5}-01-01"
    start_rev = f"{now_tw.year - 6}-01-01"

    existing = load_json_file(DATA_PATH)
    snapshots = load_json_file(SNAPSHOT_PATH)
    old_stocks = {} if is_demo_source(existing) else (existing.get("stocks") or {})
    if not isinstance(old_stocks, dict):
        old_stocks = {}

    twse_quotes, twse_date = fetch_twse_day_all(session)
    tpex_quotes, tpex_date = fetch_tpex_day_all(session)
    all_quotes: Dict[str, dict] = {**tpex_quotes, **twse_quotes}
    market_date = twse_date or tpex_date or existing.get("date") or today_iso
    market_quotes_compact: Dict[str, list] = {}
    for code, q in all_quotes.items():
        if re.fullmatch(r"[0-9A-Z]{4,6}", code):
            market_quotes_compact[code] = [q["close"], q["changePct"], q["name"]]
    inst_hist_old = load_json_file(INST_HIST_PATH)
    t86_by_date = fetch_recent_twse_t86_days(session, market_date, inst_hist_old, target_days=INST_TARGET_DAYS)
    twse_inst = t86_by_date.get(market_date) or (t86_by_date[max(t86_by_date.keys())] if t86_by_date else {})
    tpex_inst, tpex_inst_date = fetch_tpex_3insti(session, market_date)
    tpex_target_dates = sorted(set(list(t86_by_date.keys()) + list(inst_hist_old.keys())))[-INST_TARGET_DAYS:]
    tpex_by_date = fetch_recent_tpex_3insti_days(session, tpex_target_dates, inst_hist_old)
    live_inst_hist = build_live_inst_history(
        inst_hist_old, t86_by_date, tpex_by_date, tpex_inst, tpex_inst_date or market_date, max_days=INST_TARGET_DAYS
    )
    twse_margins = fetch_twse_margin(session, market_date)
    tpex_margins = fetch_tpex_margin(session)
    all_margins: Dict[str, dict] = {**tpex_margins, **twse_margins}

    active_etfs_out: Dict[str, dict] = {}
    new_snapshots: Dict[str, dict] = dict(snapshots)
    etf_name_map: Dict[str, str] = {}
    etf_sources_used = set()
    fresh_etf_cnt = 0
    etf_dates_seen: List[str] = []

    for etf_code, etf_name in ACTIVE_ETF_TARGETS.items():
        snap = snapshots.get(etf_code) if isinstance(snapshots.get(etf_code), dict) else {}
        fetched = fetch_single_active_etf(session, etf_code, market_date)
        pub_entry, upd_snap = merge_etf_with_snapshot(etf_code, etf_name, fetched, snap, market_date)
        active_etfs_out[etf_code] = pub_entry
        new_snapshots[etf_code] = upd_snap
        for sc, sn in (upd_snap.get("stockNames") or {}).items():
            if sn and sc not in etf_name_map:
                etf_name_map[sc] = sn
        if pub_entry["source"] not in ("none", "cache"):
            etf_sources_used.add(pub_entry["source"])
        if pub_entry["dataDate"]:
            etf_dates_seen.append(pub_entry["dataDate"])
            if pub_entry["dataDate"] >= market_date:
                fresh_etf_cnt += 1
        print(f"[ETF] {etf_code} {etf_name} -> {pub_entry['statusNote']} (src={pub_entry['source']})")
        time.sleep(0.35)

    union_map: Dict[str, dict] = {}
    for etf_code, info in active_etfs_out.items():
        trades = info.get("trades") or {}
        details = info.get("tradeDetails") or {}
        e_date = info.get("dataDate")
        for s_code, net_lots in trades.items():
            if not re.fullmatch(r"\d{4}", str(s_code)):
                continue
            lots = float(net_lots)
            if abs(lots) < 0.01:
                continue
            det = details.get(s_code) or {}
            act = det.get("action") or ("add" if lots > 0 else "trim")
            q = all_quotes.get(s_code)
            st_name = (
                (ETF_0050_STOCKS.get(s_code) or (None, None))[0]
                or det.get("name")
                or etf_name_map.get(s_code)
                or (q["name"] if q else s_code)
            )
            if s_code not in union_map:
                union_map[s_code] = {
                    "code": s_code, "name": st_name,
                    "totalNetLots": 0.0, "buyLots": 0.0, "sellLots": 0.0,
                    "buyerCount": 0, "sellerCount": 0,
                    "hasNew": False, "hasExit": False,
                    "latestDate": e_date, "buyers": [],
                }
            u = union_map[s_code]
            u["totalNetLots"] += lots
            if lots > 0:
                u["buyLots"] += lots
                u["buyerCount"] += 1
            else:
                u["sellLots"] += lots
                u["sellerCount"] += 1
            if act == "new":
                u["hasNew"] = True
            if act == "exit":
                u["hasExit"] = True
            if e_date and (not u["latestDate"] or e_date > u["latestDate"]):
                u["latestDate"] = e_date
            u["buyers"].append({"etf": etf_code, "lots": round(lots, 1), "action": act, "date": e_date})

    pool_extra_sorted = sorted(
        [c for c in union_map.keys() if c not in ETF_0050_STOCKS],
        key=lambda c: abs(union_map[c]["totalNetLots"]) * (all_quotes.get(c, {}).get("close") or 50.0),
        reverse=True,
    )[:MAX_EXTRA_POOL_STOCKS]

    target_codes = list(ETF_0050_STOCKS.keys()) + pool_extra_sorted
    trust_top_buy_raw = sorted(
        [dict(v, code=k) for k, v in twse_inst.items() if v.get("trust", 0) > 0],
        key=lambda x: x["trust"], reverse=True,
    )[:30]
    trust_top_codes = [x["code"] for x in trust_top_buy_raw if x["code"] not in target_codes]
    target_codes_full = target_codes + trust_top_codes[:20]

    is_monday_or_first = (now_tw.weekday() == 0) or (len(old_stocks) < 40)
    fm_rate_limited = False
    fm_hits, yh_hits = 0, 0
    stocks_out: Dict[str, dict] = {}

    for idx, code in enumerate(target_codes_full):
        in_0050 = code in ETF_0050_STOCKS
        q = all_quotes.get(code)
        base_name, base_sector = ETF_0050_STOCKS.get(code, (None, None))
        name = base_name or (union_map.get(code) or {}).get("name") or (q["name"] if q else code)
        sector = base_sector or ("上櫃" if (q and q.get("market") == "TPEx") else "主動ETF池")

        old_s = old_stocks.get(code, {}) if isinstance(old_stocks.get(code), dict) else {}
        old_ohlc = old_s.get("ohlc", []) if isinstance(old_s.get("ohlc"), list) else []
        old_inst = old_s.get("institutional", []) if isinstance(old_s.get("institutional"), list) else []
        old_fin = old_s.get("financials", []) if isinstance(old_s.get("financials"), list) else []
        old_rev = old_s.get("monthlyRevenue", []) if isinstance(old_s.get("monthlyRevenue"), list) else []

        need_full_ohlc = len(old_ohlc) < 200
        new_ohlc, new_inst = [], []
        new_fin, new_rev = old_fin, old_rev

        if not fm_rate_limited and (in_0050 or FINMIND_TOKEN or need_full_ohlc):
            sd_p = start_price_full if need_full_ohlc else (now_tw - timedelta(days=20)).strftime("%Y-%m-%d")
            p_rows = fetch_finmind(session, "TaiwanStockPrice", code, sd_p)
            if p_rows is None:
                fm_rate_limited = True
            elif p_rows:
                new_ohlc = parse_finmind_ohlc(p_rows)
                fm_hits += 1

            hist_inst_rows = extract_inst_rows_from_hist(live_inst_hist, code, max_days=INST_TARGET_DAYS)
            if not fm_rate_limited and len(hist_inst_rows) < 45 and len(old_inst) < 45:
                i_rows = fetch_finmind(session, "TaiwanStockInstitutionalInvestorsBuySell", code, start_inst_3m)
                if i_rows is None:
                    fm_rate_limited = True
                elif i_rows:
                    new_inst = parse_finmind_inst(i_rows, max_days=INST_TARGET_DAYS)

            if not fm_rate_limited and (in_0050 or FINMIND_TOKEN):
                if not fm_rate_limited and in_0050 and (len(old_fin) < 16 or is_monday_or_first):
                    f_rows = fetch_finmind(session, "TaiwanStockFinancialStatements", code, start_fin)
                    if f_rows is None:
                        fm_rate_limited = True
                    elif f_rows:
                        new_fin = parse_finmind_financials(f_rows)
                if not fm_rate_limited and in_0050 and (len(old_rev) < 60 or is_monday_or_first):
                    r_rows = fetch_finmind(session, "TaiwanStockMonthRevenue", code, start_rev)
                    if r_rows is None:
                        fm_rate_limited = True
                    elif r_rows:
                        new_rev = parse_finmind_monthly_rev(r_rows)
            time.sleep(0.10 if FINMIND_TOKEN else 0.25)

        if len(merge_ohlc(old_ohlc, new_ohlc)) < 200:
            yh_bars = fetch_yahoo_ohlc_tw(session, code, q.get("market") if q else None)
            if yh_bars:
                new_ohlc = yh_bars
                yh_hits += 1
                time.sleep(0.12)

        if q:
            new_ohlc.append({
                "date": q["date"], "open": q["open"], "high": q["high"],
                "low": q["low"], "close": q["close"], "volume": q["volume"],
            })
        merged_ohlc = merge_ohlc(old_ohlc, new_ohlc, max_bars=260)

        # 直接從全市場近 3 個月官方法人快取（含修復後之自營商欄位）覆寫並補齊至 65 個交易日
        hist_inst_final = extract_inst_rows_from_hist(live_inst_hist, code, max_days=INST_TARGET_DAYS)
        if hist_inst_final:
            new_inst.extend(hist_inst_final)
        elif not fm_rate_limited and len(old_inst) < 45 and not new_inst:
            # 若不在官方快取（例如上櫃個股且遭 TPEx Cloudflare 擋）則再嘗試 FinMind 補抓近 3 個月
            i_rows = fetch_finmind(session, "TaiwanStockInstitutionalInvestorsBuySell", code, start_inst_3m)
            if i_rows is None:
                fm_rate_limited = True
            elif i_rows:
                new_inst = parse_finmind_inst(i_rows, max_days=INST_TARGET_DAYS)
        if twse_inst.get(code):
            inst_row = dict(twse_inst[code])
            inst_row.pop("name", None)
            new_inst.append(inst_row)
        elif tpex_inst.get(code):
            inst_row = dict(tpex_inst[code])
            inst_row.pop("name", None)
            new_inst.append(inst_row)
        merged_inst = merge_inst(old_inst, new_inst, max_days=INST_TARGET_DAYS)

        if q:
            price, chg, chg_pct, vol = q["close"], q["change"], q["changePct"], q["volume"]
        elif merged_ohlc:
            lb = merged_ohlc[-1]
            pb = merged_ohlc[-2] if len(merged_ohlc) >= 2 else lb
            price = lb["close"]
            chg = round(price - pb["close"], 2)
            chg_pct = round(chg / pb["close"] * 100.0, 2) if pb["close"] else 0.0
            vol = lb["volume"]
        else:
            price = old_s.get("close", old_s.get("price", 0.0))
            chg = old_s.get("change", 0.0)
            chg_pct = old_s.get("changePct", 0.0)
            vol = old_s.get("volume", 0)

        vcp = analyze_strict_vcp(merged_ohlc, VCP_PARAMS)
        sigs = compute_tw_signals(merged_ohlc)
        mg_item = all_margins.get(code) or (old_s.get("margin") if isinstance(old_s.get("margin"), dict) else None)
        day_o = q["open"] if q else (merged_ohlc[-1]["open"] if merged_ohlc else price)
        day_h = q["high"] if q else (merged_ohlc[-1]["high"] if merged_ohlc else price)
        day_l = q["low"] if q else (merged_ohlc[-1]["low"] if merged_ohlc else price)
        stocks_out[code] = {
            "code": code, "name": name, "sector": sector,
            "market": (q.get("market") if q else old_s.get("market", "TWSE")),
            "in0050": in_0050, "open": day_o, "high": day_h, "low": day_l, "price": price, "close": price,
            "change": chg, "changePct": chg_pct, "volume": vol,
            "vcp": vcp, "signals": sigs, "margin": mg_item,
            "ohlc": merged_ohlc,
            "institutional": merged_inst, "financials": new_fin, "monthlyRevenue": new_rev,
        }
        if (idx + 1) % 25 == 0:
            print(f"[TW] 進度 {idx + 1}/{len(target_codes_full)} (FM={fm_hits}, YH={yh_hits})")

    new_inst_hist, inst_streaks = update_inst_history_and_streaks(
        live_inst_hist, stocks_out, max_days=INST_TARGET_DAYS
    )
    for sc, st in stocks_out.items():
        sk = inst_streaks.get(sc) or {}
        st["trustStreak"] = int(sk.get("trustStreak") or 0)
        st["foreignStreak"] = int(sk.get("foreignStreak") or 0)
        st["trust5d"] = sk.get("trust5d")
        st["foreign5d"] = sk.get("foreign5d")
        st["weakness"] = compute_weakness_signals(
            st.get("ohlc") or [],
            trust_streak=st["trustStreak"],
            foreign_streak=st["foreignStreak"],
        )

    active_etf_union = []
    vcp_brk_pool, vcp_watch_pool = 0, 0
    for s_code, u in union_map.items():
        st = stocks_out.get(s_code)
        q = all_quotes.get(s_code)
        price = st["close"] if st else (q["close"] if q else 0.0)
        chg_pct = st["changePct"] if st else (q["changePct"] if q else 0.0)
        vcp_obj = st["vcp"] if st else {"status": "none", "label": "無 VCP", "stage2": False, "contractions": []}
        if vcp_obj.get("status") == "breakout":
            vcp_brk_pool += 1
        elif vcp_obj.get("status") == "watch":
            vcp_watch_pool += 1
        net_lots = round(u["totalNetLots"], 1)
        net_est_yi = round(net_lots * price * 1000.0 / 1e8, 2) if price > 0 else 0.0
        u["buyers"].sort(key=lambda x: abs(x["lots"]), reverse=True)
        active_etf_union.append({
            "code": s_code, "name": u["name"], "price": price, "changePct": chg_pct,
            "totalNetLots": net_lots, "buyLots": round(u["buyLots"], 1), "sellLots": round(u["sellLots"], 1),
            "netEstYi": net_est_yi, "buyerCount": u["buyerCount"], "sellerCount": u["sellerCount"],
            "hasNew": u["hasNew"], "hasExit": u["hasExit"], "in0050": s_code in ETF_0050_STOCKS,
            "dataDate": u["latestDate"], "vcp": vcp_obj, "buyers": u["buyers"],
        })
    active_etf_union.sort(key=lambda x: x["totalNetLots"], reverse=True)

    trust_top_buy = []
    for row in trust_top_buy_raw:
        sc = row["code"]
        st = stocks_out.get(sc)
        q = all_quotes.get(sc)
        price = st["close"] if st else (q["close"] if q else 0.0)
        chg_pct = st["changePct"] if st else (q["changePct"] if q else 0.0)
        trust_top_buy.append({
            "code": sc, "name": (st["name"] if st else row.get("name") or sc),
            "price": price, "changePct": chg_pct,
            "trustLots": row["trust"], "foreignLots": row["foreign"],
            "dealerLots": row["dealer"], "totalLots": row["total"],
            "netEstYi": round(row["trust"] * price * 1000.0 / 1e8, 2) if price > 0 else 0.0,
            "in0050": sc in ETF_0050_STOCKS,
            "vcp": st["vcp"] if st else {"status": "none", "label": "未掃描", "stage2": False, "contractions": []},
        })

    latest_etf_date = max(etf_dates_seen) if etf_dates_seen else None
    oldest_etf_date = min(etf_dates_seen) if etf_dates_seen else None
    etf_meta = {
        "marketDate": market_date, "latestEtfDate": latest_etf_date, "oldestEtfDate": oldest_etf_date,
        "freshCount": fresh_etf_cnt, "totalEtfs": len(ACTIVE_ETF_TARGETS),
        "tradedStockCount": len(active_etf_union),
        "vcpBreakoutCount": vcp_brk_pool, "vcpWatchCount": vcp_watch_pool,
        "hasStale": bool(fresh_etf_cnt < len(ACTIVE_ETF_TARGETS)),
        "sources": sorted(etf_sources_used), "t86Date": market_date if twse_inst else None,
    }

    src_parts = []
    if twse_quotes:
        src_parts.append(f"TWSE ({len(twse_quotes)}檔)")
    if tpex_quotes:
        src_parts.append(f"TPEx ({len(tpex_quotes)}檔)")
    if twse_inst:
        src_parts.append("T86法人")
    if etf_sources_used:
        src_parts.append(f"主動ETF:{'/'.join(sorted(etf_sources_used))}")
    if fm_hits:
        src_parts.append(f"FinMind({fm_hits})")
    if yh_hits:
        src_parts.append(f"Yahoo({yh_hits})")
    source_desc = " + ".join(src_parts) if src_parts else "沿用既有快取（外部 API 暫無回應）"

    # 替 0050 全 50 檔與主動 ETF 前 60 檔抓取真實當日 15m 分時走勢
    tw_core_intra_codes = list(ETF_0050_STOCKS.keys()) + [u["code"] for u in active_etf_union[:60] if u["code"] in stocks_out and u["code"] not in ETF_0050_STOCKS]
    tw_core_jobs = [
        (c, f"{c}.TWO" if (stocks_out[c].get("market") == "TPEx") else f"{c}.TW")
        for c in tw_core_intra_codes if c in stocks_out
    ]
    tw_core_intra = batch_fetch_intraday(session, tw_core_jobs, max_workers=8)
    for c, pts in tw_core_intra.items():
        stocks_out[c]["intraday"] = pts
    print(f"[TW] 核心池當日分時走勢成功：{len(tw_core_intra)}/{len(tw_core_jobs)} 檔")

    payload = {
        "version": "7.9",
        "date": market_date,
        "updated_at": now_tw.strftime("%Y-%m-%d %H:%M:%S"),
        "source": source_desc,
        "etf_meta": etf_meta,
        "stocks": stocks_out,
        "market_quotes": market_quotes_compact,
        "active_etfs": active_etfs_out,
        "active_etf_union": active_etf_union,
        "trust_top_buy": trust_top_buy,
    }

    with DATA_PATH.open("w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, separators=(",", ":"))
    with SNAPSHOT_PATH.open("w", encoding="utf-8") as f:
        json.dump(new_snapshots, f, ensure_ascii=False, separators=(",", ":"))
    with INST_HIST_PATH.open("w", encoding="utf-8") as f:
        json.dump(new_inst_hist, f, ensure_ascii=False, separators=(",", ":"))
    print(
        f"[DONE-TW] data.json={DATA_PATH.stat().st_size / 1024:.1f}KB | "
        f"ETF異動池={len(active_etf_union)} (VCP突破={vcp_brk_pool}/蓄勢={vcp_watch_pool})"
    )

    # 產出台股全市場（上市＋上櫃＋ETF）資料檔 tw_all_data.json
    build_tw_all_market_file(session, now_tw, market_date, all_quotes, twse_inst, tpex_inst, inst_streaks, all_margins, stocks_out)

    # 增量更新全台灣上市櫃公司近五年財報資料檔 tw_fin_data.json
    extra_fin_map = {c: st.get("financials") for c, st in stocks_out.items() if st.get("financials")}
    run_tw_fin_pipeline(session, now_tw, extra_fin_by_code=extra_fin_map)




# ============================================================
# 5. 全市場上市櫃近五年財報資料 (tw_fin_data.json)
#    主來源：MOPS 公開資訊觀測站綜合損益表彙總 (ajax_t163sb04)
#    一次 POST 抓整個上市 (sii) 或上櫃 (otc) 單季所有公司，並將 YTD 累計換算為單季
# ============================================================

def _norm_hdr(text: str) -> str:
    return re.sub(r"\s+", "", str(text or "")).replace("(", "（").replace(")", "）")


def _find_col_idx(headers: List[str], exact_list: List[str], sub_list: Optional[List[str]] = None) -> Optional[int]:
    for cand in exact_list:
        nc = _norm_hdr(cand)
        for i, h in enumerate(headers):
            if h == nc:
                return i
    if sub_list:
        for cand in sub_list:
            nc = _norm_hdr(cand)
            for i, h in enumerate(headers):
                if nc in h:
                    return i
    return None


def parse_mops_income_html(html: str) -> Dict[str, dict]:
    """解析 MOPS ajax_t163sb04 回傳的多張產業綜合損益彙總表（一般業／金控／銀行／保險／證券／異業）。"""
    out: Dict[str, dict] = {}
    if not HAS_BS4 or not html:
        return out
    if any(k in html for k in ("查無資料", "查詢無資料", "資料庫中查無需求資料", "過於頻繁")):
        return out
    soup = BeautifulSoup(html, "html.parser")
    for tbl in soup.find_all("table"):
        trs = tbl.find_all("tr")
        if len(trs) < 2:
            continue
        hdr_cells = None
        data_start = 1
        for ri, tr in enumerate(trs[:4]):
            ths = tr.find_all("th")
            if ths and any("公司代號" in _norm_hdr(th.get_text()) for th in ths):
                hdr_cells = [_norm_hdr(th.get_text()) for th in ths]
                data_start = ri + 1
                break
        if not hdr_cells:
            continue

        i_code = _find_col_idx(hdr_cells, ["公司代號"])
        if i_code is None:
            continue
        i_rev = _find_col_idx(
            hdr_cells,
            ["營業收入", "淨收益", "收益", "收益合計", "營業收入合計", "營業收益"],
            ["營業收入", "淨收益"],
        )
        i_gp = _find_col_idx(
            hdr_cells,
            ["營業毛利（毛損）淨額", "營業毛利（毛損）", "營業毛利"],
            ["營業毛利"],
        )
        i_oi = _find_col_idx(
            hdr_cells,
            ["營業利益（損失）", "營業利益", "繼續營業單位稅前淨利（淨損）", "繼續營業單位稅前損益", "稅前淨利（淨損）"],
            ["營業利益", "繼續營業單位稅前"],
        )
        i_ni = _find_col_idx(
            hdr_cells,
            ["歸屬於母公司業主之淨利（損）", "母公司業主（淨利／損）", "本期稅後淨利（淨損）", "本期淨利（淨損）", "稅後淨利（淨損）"],
            ["歸屬於母公司", "本期稅後淨利", "本期淨利"],
        )
        i_eps = _find_col_idx(
            hdr_cells,
            ["基本每股盈餘（元）", "基本每股盈餘"],
            ["基本每股盈餘"],
        )

        for tr in trs[data_start:]:
            tds = [td.get_text(" ", strip=True) for td in tr.find_all("td")]
            if not tds or i_code >= len(tds):
                continue
            code = tds[i_code].strip()
            if not re.fullmatch(r"[1-9]\d{3}", code):
                continue

            def _get(idx: Optional[int]) -> Optional[float]:
                if idx is None or idx >= len(tds):
                    return None
                return safe_float(tds[idx])

            rev_k = _get(i_rev)
            gp_k = _get(i_gp)
            oi_k = _get(i_oi)
            ni_k = _get(i_ni)
            eps = _get(i_eps)
            if rev_k is None and eps is None and ni_k is None:
                continue
            out[code] = {
                "revK": rev_k,
                "gpK": gp_k,
                "oiK": oi_k,
                "niK": ni_k,
                "eps": eps,
            }
    return out


def fetch_mops_income_quarter(session: requests.Session, typek: str, ad_year: int, season: int) -> Dict[str, dict]:
    """向 MOPS 抓取單一市場 (sii/otc) 單一季度的全市場綜合損益表（原始為 YTD 累計，單位千元）。"""
    roc_year = ad_year - 1911
    payload = {
        "encodeURIComponent": "1",
        "step": "1",
        "firstin": "1",
        "off": "1",
        "isQuery": "Y",
        "TYPEK": typek,
        "year": str(roc_year),
        "season": f"{season:02d}",
    }
    mops_headers = dict(HEADERS)
    mops_headers["Content-Type"] = "application/x-www-form-urlencoded"
    mops_headers["Referer"] = "https://mopsov.twse.com.tw/mops/web/t163sb04"

    for url in MOPS_INCOME_URLS:
        for attempt in range(2):
            try:
                try:
                    r = session.post(url, data=payload, headers=mops_headers, timeout=28)
                except requests.exceptions.SSLError:
                    import urllib3
                    urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)
                    r = session.post(url, data=payload, headers=mops_headers, timeout=28, verify=False)
                if r.status_code != 200:
                    time.sleep(1.5)
                    continue
                r.encoding = "utf-8"
                txt = r.text
                if "過於頻繁" in txt or "查詢過於頻繁" in txt:
                    time.sleep(4.0)
                    continue
                parsed = parse_mops_income_html(txt)
                if parsed:
                    return parsed
                if any(k in txt for k in ("查無資料", "查詢無資料", "資料庫中查無需求資料")):
                    return {}
            except Exception as exc:
                print(f"[WARN] MOPS {typek} {ad_year}Q{season} ({url}) 第{attempt + 1}次失敗：{exc}")
                time.sleep(2.0)
    return {}


def fetch_twse_openapi_latest_fin(session: requests.Session) -> Tuple[Optional[str], Dict[str, dict]]:
    """TWSE OpenAPI 最新季綜合損益表備援（當 MOPS 無法連線時使用，僅含最新一季 YTD）。"""
    out: Dict[str, dict] = {}
    q_label: Optional[str] = None
    for url in TWSE_FIN_OPENAPI_URLS:
        try:
            r = session.get(url, headers=HEADERS, timeout=20)
            if r.status_code != 200:
                continue
            rows = r.json()
            if not isinstance(rows, list) or not rows:
                continue
            s0 = rows[0] if isinstance(rows[0], dict) else {}
            k_code = _pick_key(s0, ["公司代號", "Code"])
            k_yr = _pick_key(s0, ["年度"])
            k_q = _pick_key(s0, ["季別"])
            k_rev = _pick_key(s0, ["營業收入", "淨收益", "收益", "收益合計"], ["營業收入"])
            k_gp = _pick_key(s0, ["營業毛利（毛損）淨額", "營業毛利（毛損）", "營業毛利"], ["營業毛利"])
            k_oi = _pick_key(s0, ["營業利益（損失）", "營業利益", "繼續營業單位稅前淨利（淨損）"], ["營業利益"])
            k_ni = _pick_key(s0, ["歸屬於母公司業主之淨利（損）", "本期稅後淨利（淨損）", "本期淨利（淨損）"], ["稅後淨利"])
            k_eps = _pick_key(s0, ["基本每股盈餘（元）", "基本每股盈餘"], ["基本每股盈餘"])
            for row in rows:
                if not isinstance(row, dict) or not k_code:
                    continue
                code = str(row.get(k_code) or "").strip()
                if not re.fullmatch(r"[1-9]\d{3}", code):
                    continue
                if q_label is None and k_yr and k_q:
                    yr_v = safe_float(row.get(k_yr))
                    q_v = safe_float(row.get(k_q))
                    if yr_v and q_v:
                        ad_y = int(yr_v) + 1911 if int(yr_v) < 1900 else int(yr_v)
                        q_label = f"{ad_y}Q{int(q_v)}"
                out[code] = {
                    "revK": safe_float(row.get(k_rev)) if k_rev else None,
                    "gpK": safe_float(row.get(k_gp)) if k_gp else None,
                    "oiK": safe_float(row.get(k_oi)) if k_oi else None,
                    "niK": safe_float(row.get(k_ni)) if k_ni else None,
                    "eps": safe_float(row.get(k_eps)) if k_eps else None,
                }
        except Exception:
            continue
    return q_label, out


def build_target_quarters(now_tw: datetime, years_back: int = 5) -> List[Tuple[int, int]]:
    """回傳近 5 年以上已公布（或可能剛公布）之季度清單，依時間由舊到新排序。"""
    y, m = now_tw.year, now_tw.month
    if m >= 11:
        end_y, end_q = y, 3
    elif m >= 8:
        end_y, end_q = y, 2
    elif m >= 5:
        end_y, end_q = y, 1
    elif m >= 3:
        end_y, end_q = y - 1, 4
    else:
        end_y, end_q = y - 1, 3

    start_y = end_y - years_back
    quarters: List[Tuple[int, int]] = []
    for yr in range(start_y, end_y + 1):
        max_q = end_q if yr == end_y else 4
        for q in range(1, max_q + 1):
            quarters.append((yr, q))
    return quarters


def ytd_to_single_quarter(cur: dict, prev: Optional[dict], season: int) -> Optional[list]:
    """將 MOPS YTD 累計綜合損益（千元）換算為單季 [revYi, grossMargin, opMargin, netMargin, eps]。"""
    rev_k = cur.get("revK")
    gp_k = cur.get("gpK")
    oi_k = cur.get("oiK")
    ni_k = cur.get("niK")
    eps = cur.get("eps")

    if season > 1 and prev is not None:
        p_rev = prev.get("revK")
        # 正常曆年制公司累計營收應大於等於前季（留 5% 容差防銷貨退回/重分類）
        if rev_k is not None and p_rev is not None and (p_rev <= 0 or rev_k >= p_rev * 0.95):
            rev_k = rev_k - p_rev
            if gp_k is not None and prev.get("gpK") is not None:
                gp_k = gp_k - prev["gpK"]
            if oi_k is not None and prev.get("oiK") is not None:
                oi_k = oi_k - prev["oiK"]
            if ni_k is not None and prev.get("niK") is not None:
                ni_k = ni_k - prev["niK"]
            if eps is not None and prev.get("eps") is not None:
                eps = eps - prev["eps"]
        elif rev_k is None and eps is not None and prev.get("eps") is not None:
            eps = eps - prev["eps"]

    rev_yi = round(rev_k / 1e5, 2) if rev_k is not None else None
    gm = round(gp_k / rev_k * 100.0, 2) if (rev_k and rev_k > 0 and gp_k is not None) else None
    om = round(oi_k / rev_k * 100.0, 2) if (rev_k and rev_k > 0 and oi_k is not None) else None
    nm = round(ni_k / rev_k * 100.0, 2) if (rev_k and rev_k > 0 and ni_k is not None) else None
    eps_v = round(eps, 2) if eps is not None else None

    if rev_yi is None and eps_v is None:
        return None
    # 防極端異常毛利率/營益率數值破壞圖表座標
    if gm is not None and abs(gm) > 999:
        gm = None
    if om is not None and abs(om) > 999:
        om = None
    if nm is not None and abs(nm) > 999:
        nm = None
    return [rev_yi, gm, om, nm, eps_v]


def run_tw_fin_pipeline(
    session: requests.Session,
    now_tw: datetime,
    extra_fin_by_code: Optional[Dict[str, List[dict]]] = None,
):
    """抓取全台灣上市(TWSE)＋上櫃(TPEx)公司近 5 年季報，採增量快取寫入 tw_fin_data.json。"""
    existing = load_json_file(TW_FIN_DATA_PATH)
    old_stocks = existing.get("stocks") if isinstance(existing.get("stocks"), dict) else {}
    old_meta = existing.get("fin_meta") if isinstance(existing.get("fin_meta"), dict) else {}
    fetched_meta: Dict[str, dict] = dict(old_meta.get("fetchedQuarters") or {})

    # 還原既有快取為 {code: {quarter: [revYi, gm, om, nm, eps]}}
    fin_by_code: Dict[str, Dict[str, list]] = {}
    for code, rows in old_stocks.items():
        if not isinstance(rows, list):
            continue
        qmap: Dict[str, list] = {}
        for row in rows:
            if isinstance(row, list) and len(row) >= 6:
                qmap[str(row[0])] = row[1:6]
        if qmap:
            fin_by_code[code] = qmap

    target_quarters = build_target_quarters(now_tw, years_back=5)
    latest_two = {f"{yr}Q{q}" for yr, q in target_quarters[-2:]}

    # 決定本次需要抓取的季度（已完成之歷史季直接沿用快取，僅補缺漏與最新 2 季）
    to_fetch: Set[Tuple[int, int]] = set()
    for yr, q in target_quarters:
        qlbl = f"{yr}Q{q}"
        fm = fetched_meta.get(qlbl) if isinstance(fetched_meta.get(qlbl), dict) else {}
        done_both = (fm.get("sii", 0) >= 200 and fm.get("otc", 0) >= 200)
        if (not done_both) or (qlbl in latest_two):
            to_fetch.add((yr, q))
            if q > 1:
                # 換算單季需用到同年度前一季 YTD
                to_fetch.add((yr, q - 1))

    fetch_ordered = sorted(to_fetch)
    print(f"[TW-FIN] 目標近 5 年共 {len(target_quarters)} 季，本次需自 MOPS 抓取 {len(fetch_ordered)} 季（其餘沿用快取）")

    ytd_cache: Dict[Tuple[int, int], Dict[str, dict]] = {}
    mops_ok_quarters = 0
    for yr, q in fetch_ordered:
        qlbl = f"{yr}Q{q}"
        sii_map = fetch_mops_income_quarter(session, "sii", yr, q)
        time.sleep(1.1)
        otc_map = fetch_mops_income_quarter(session, "otc", yr, q)
        time.sleep(1.1)
        merged = {**otc_map, **sii_map}
        if merged:
            ytd_cache[(yr, q)] = merged
            mops_ok_quarters += 1
            fetched_meta[qlbl] = {"sii": len(sii_map), "otc": len(otc_map)}
            print(f"[TW-FIN] MOPS {qlbl}: 上市 {len(sii_map)} 家 / 上櫃 {len(otc_map)} 家")
        else:
            print(f"[TW-FIN] MOPS {qlbl}: 無資料或尚未申報")

    # 將本次抓到的 YTD 轉換成單季並寫入 fin_by_code
    for yr, q in fetch_ordered:
        cur_map = ytd_cache.get((yr, q))
        if not cur_map:
            continue
        prev_map = ytd_cache.get((yr, q - 1)) if q > 1 else None
        # 若為 Q2/Q3/Q4 但前一季沒抓到，就不要錯誤存入累計值當單季（改由備援補齊）
        if q > 1 and not prev_map:
            continue
        qlbl = f"{yr}Q{q}"
        for code, cur_rec in cur_map.items():
            prev_rec = prev_map.get(code) if prev_map else None
            vals = ytd_to_single_quarter(cur_rec, prev_rec, q)
            if vals is not None:
                fin_by_code.setdefault(code, {})[qlbl] = vals

    # 若 MOPS 完全失敗，至少嘗試 TWSE OpenAPI 補齊最新季（避免空檔）
    if mops_ok_quarters == 0 and not fin_by_code:
        qlbl_fb, fb_map = fetch_twse_openapi_latest_fin(session)
        if qlbl_fb and fb_map:
            season_fb = int(qlbl_fb[-1]) if qlbl_fb[-1].isdigit() else 1
            for code, cur_rec in fb_map.items():
                if season_fb == 1:
                    vals = ytd_to_single_quarter(cur_rec, None, 1)
                    if vals is not None:
                        fin_by_code.setdefault(code, {})[qlbl_fb] = vals
            print(f"[TW-FIN] TWSE OpenAPI 備援寫入 {len(fb_map)} 家 ({qlbl_fb})")

    # 合併 0050 / data.json 的 FinMind 季報作為補充（不覆蓋已有 MOPS 資料，若缺才補）
    if extra_fin_by_code:
        for code, fin_list in extra_fin_by_code.items():
            if not isinstance(fin_list, list):
                continue
            slot = fin_by_code.setdefault(code, {})
            for r in fin_list:
                qlbl = str(r.get("quarter") or "")
                if not re.fullmatch(r"20\d{2}Q[1-4]", qlbl):
                    continue
                if qlbl not in slot:
                    slot[qlbl] = [
                        r.get("revenue"),
                        r.get("grossMargin"),
                        r.get("opMargin"),
                        r.get("netMargin"),
                        r.get("eps"),
                    ]

    # 依季度新到舊輸出（每檔保留最近 24 季 = 6 年，確保至少 5 年完整年度）
    out_stocks: Dict[str, List[list]] = {}
    all_q_seen: Set[str] = set()
    for code in sorted(fin_by_code.keys()):
        qmap = fin_by_code[code]
        sorted_qs = sorted(qmap.keys(), reverse=True)[:24]
        rows = []
        for qk in sorted_qs:
            v = qmap[qk]
            rows.append([qk, v[0], v[1], v[2], v[3], v[4]])
            all_q_seen.add(qk)
        if rows:
            out_stocks[code] = rows

    sorted_all_qs = sorted(all_q_seen)
    fin_payload = {
        "version": "7.9",
        "date": now_tw.strftime("%Y-%m-%d"),
        "updated_at": now_tw.strftime("%Y-%m-%d %H:%M:%S"),
        "source": f"MOPS 公開資訊觀測站全市場綜合損益彙總 ({len(out_stocks)}家 / {len(sorted_all_qs)}季)",
        "fin_meta": {
            "stockCount": len(out_stocks),
            "quarterCount": len(sorted_all_qs),
            "minQuarter": sorted_all_qs[0] if sorted_all_qs else None,
            "maxQuarter": sorted_all_qs[-1] if sorted_all_qs else None,
            "fetchedQuarters": fetched_meta,
        },
        "stocks": out_stocks,
    }
    with TW_FIN_DATA_PATH.open("w", encoding="utf-8") as f:
        json.dump(fin_payload, f, ensure_ascii=False, separators=(",", ":"))
    print(
        f"[DONE-TW-FIN] tw_fin_data.json={TW_FIN_DATA_PATH.stat().st_size / 1024:.1f}KB | "
        f"涵蓋上市櫃={len(out_stocks)} 家 | 季度範圍={fin_payload['fin_meta']['minQuarter']}~{fin_payload['fin_meta']['maxQuarter']} ({len(sorted_all_qs)}季)"
    )


def main():
    parser = argparse.ArgumentParser(description="TW-Alpha 台美股盤後抓取與 VCP 分析腳本")
    parser.add_argument("--mode", choices=["all", "tw", "us", "fin"], default="all", help="執行範圍：all / tw / us / fin")
    args = parser.parse_args()

    now_tw = datetime.now(TZ_TW)
    session = requests.Session()
    if args.mode in ("all", "tw"):
        run_tw_pipeline(session, now_tw)
    elif args.mode == "fin":
        existing_tw = load_json_file(DATA_PATH)
        ex_stocks = existing_tw.get("stocks") if isinstance(existing_tw.get("stocks"), dict) else {}
        extra_fin_map = {c: st.get("financials") for c, st in ex_stocks.items() if isinstance(st, dict) and st.get("financials")}
        run_tw_fin_pipeline(session, now_tw, extra_fin_by_code=extra_fin_map)
    if args.mode in ("all", "us"):
        run_us_pipeline(session, now_tw)


if __name__ == "__main__":
    main()
