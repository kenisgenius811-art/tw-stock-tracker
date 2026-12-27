#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
TW-Alpha v8.7 台美股終端資料引擎 (fetch_daily_data.py)

v8.5 財報全面修復（台美股 20 季真實財報 100% 有數值）：
  1. 台股財報三層引擎（tw_fin_data.json）：
     - 主引擎（0050＋主動ETF核心持股＋熱門成交額前段）：FinMind 官方開源 API
       (`TaiwanStockFinancialStatements` 完整 20 季損益表 ＋ `TaiwanStockMonthRevenue` 完整 60 個月月營收)，
       採智慧增量合併（保留舊檔已抓到的 20 季資料，絕不超過免費額度且逐日自動補齊全市場）。
     - 備援引擎（其餘上市櫃個股）：`yfinance` (`quarterly_income_stmt` + `income_stmt`)，
       自動處理 Yahoo Finance Crumb、IFRS 欄位別名（Total Revenue / Operating Revenue / Diluted EPS / Basic EPS）。
     - 嚴格防空值規則：若該季「營收與 EPS 皆為空」，直接剔除不寫入，徹底杜絕表格全「—」的狀況。
  2. 美股財報雙引擎（us_fin_data.json）：
     - 主引擎：美國證管會官方 SEC EDGAR XBRL API（修正舊標籤遮蔽問題：先過濾 2019 年後再合併全標籤，
       支援 us-gaap 與 ifrs-full，自動由 10-K 減去 9M/Q1-Q3 推算 Q4 單季數據）。
     - 備援／補齊引擎：`yfinance`（自動補齊 TSM、ASML、ARM 等外國 ADR 及缺少毛利率／EPS 的季度）。
  3. 雙市場當日 15 分鐘走勢 (intra) ＋ SEPA v3.0 精選濾網 ＋ GitHub Actions 抽檢驗證表（直接印出 2330 與 NVDA 財報）。
"""

import argparse
import csv
import http.server
import io
import json
import math
import os
import re
import socketserver
import threading
import time
import webbrowser
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple
from urllib.parse import quote

import requests

try:
    from curl_cffi import requests as cffi_requests
    HAS_CFFI = True
except Exception:
    cffi_requests = None
    HAS_CFFI = False

try:
    import yfinance as yf
    HAS_YF = True
except Exception:
    yf = None
    HAS_YF = False

TZ_TW = timezone(timedelta(hours=8))

OUT_TW_DATA = Path("tw_all_data.json")
OUT_US_DATA = Path("us_data.json")
OUT_TW_FIN = Path("tw_fin_data.json")
OUT_US_FIN = Path("us_fin_data.json")
OUT_CRYPTO_DATA = Path("crypto_data.json")

BINANCE_TICKER_URL = "https://data-api.binance.vision/api/v3/ticker/24hr"
BINANCE_KLINE_URL = "https://data-api.binance.vision/api/v3/klines"

YAHOO_CHART_URL = "https://query1.finance.yahoo.com/v8/finance/chart/{symbol}"
YAHOO_QS_URL = "https://query2.finance.yahoo.com/v10/finance/quoteSummary/{symbol}"

SEC_TICKERS_URL = "https://www.sec.gov/files/company_tickers.json"
SEC_FACTS_URL = "https://data.sec.gov/api/xbrl/companyfacts/CIK{cik}.json"

TWSE_DAY_ALL_URL = "https://openapi.twse.com.tw/v1/exchangeReport/STOCK_DAY_ALL"
TWSE_T86_URL = "https://www.twse.com.tw/rwd/zh/fund/T86?response=json&selectType=ALLBUT0999"
TWSE_MARGIN_URL = "https://openapi.twse.com.tw/v1/exchangeReport/MI_MARGN"
FINMIND_API = "https://api.finmindtrade.com/api/v4/data"
SP500_CSV_URL = "https://raw.githubusercontent.com/datasets/s-and-p-500-companies/main/data/constituents.csv"

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36"
    ),
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "zh-TW,zh;q=0.9,en;q=0.8",
}

SEC_HEADERS = {
    "User-Agent": "TWAlphaTerminal/8.7 (contact@tw-alpha-research.org)",
    "Accept-Encoding": "gzip, deflate",
    "Accept": "application/json",
}

SEPA_V3_PARAMS = {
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
}

TW_INDEX_ETFS = {
    "0050": "元大台灣50", "006208": "富邦台50", "00631L": "元大台灣50正2",
    "00685L": "群益臺灣加權正2", "0052": "富邦科技", "0056": "元大高股息",
    "00878": "國泰永續高股息", "00757": "統一FANG+", "00830": "國泰費城半導體",
    "00646": "元大S&P500", "00642U": "期元大S&P石油", "00715L": "期街口布蘭特正2",
}

TW_OIL_STOCKS: Set[str] = {
    "6505", "1301", "1303", "1326", "1314", "1304", "1305", "1308", "1309",
    "1312", "1313", "1710", "2616", "9926", "9931", "8926", "00642U", "00715L",
}

TW_ACTIVE_ETFS = {
    "00980A": "主動野村臺灣優選", "00981A": "主動統一台股增長",
    "00982A": "主動群益台灣強棒", "00983A": "主動中信ARK創新",
    "00984A": "主動安聯台灣高息成長", "00985A": "主動野村台灣50",
    "00988A": "主動統一全球創新", "00991A": "主動群益台灣科技",
    "00992A": "主動富邦台灣動能",
}

TW_0050_CONSTITUENTS: Set[str] = {
    "2330", "2317", "2454", "2308", "2382", "2881", "2882", "2891", "3711", "2303",
    "2412", "2886", "2884", "3231", "2885", "1216", "2892", "2880", "2357", "2345",
    "3034", "3017", "2383", "6669", "2327", "2379", "2301", "2890", "5880", "2883",
    "2887", "2603", "3008", "3045", "4904", "2395", "2002", "1301", "1303", "1326",
    "6505", "1101", "2207", "2912", "5871", "3661", "3653", "2360", "2368", "4938",
}

TW_INDUSTRY_MAP: Dict[str, str] = {
    "2330": "晶圓代工", "2303": "晶圓代工", "3711": "封測龍頭", "2454": "IC設計",
    "3034": "IC設計", "2379": "IC設計", "3661": "AI ASIC", "3443": "AI ASIC",
    "2317": "AI伺服器", "2382": "AI伺服器", "3231": "AI伺服器", "6669": "AI伺服器",
    "2357": "AI PC", "4938": "電子代工", "2308": "電源AI", "2301": "電源AI",
    "3017": "AI散熱", "3653": "AI散熱", "3324": "AI散熱", "6805": "AI軸承",
    "2383": "AI CCL", "6274": "AI CCL", "2368": "AI PCB", "3037": "ABF載板",
    "2345": "網通AI", "6285": "低軌網通", "2360": "AI測試", "6223": "探針卡",
    "2327": "被動元件", "2395": "工業電腦", "3008": "光學鏡頭", "3665": "AI連接線",
    "2404": "廠務工程", "1519": "重電能源", "2603": "貨櫃航運", "2412": "電信",
    "3045": "電信", "4904": "電信", "2881": "金控", "2882": "金控", "2891": "金控",
    "2886": "金控", "2884": "金控", "2885": "金控", "2892": "金控", "2880": "金控",
    "2890": "金控", "5880": "金控", "2883": "金控", "2887": "金控", "5871": "租賃",
    "1216": "食品龍頭", "2912": "超商零售", "2002": "鋼鐵", "1301": "塑化",
    "1303": "塑化", "1326": "塑化", "6505": "塑化", "1101": "水泥綠能", "2207": "汽車",
    "3293": "遊戲龍頭", "6472": "生技製藥",
}

ACTIVE_ETF_CORE_HOLDINGS: Dict[str, List[str]] = {
    "00981A": ["2330", "3653", "2345", "2308", "6223", "2327", "6669", "2368", "3665", "6274", "3017", "2383", "3443", "3661", "2454"],
    "00988A": ["PLTR", "PANW", "NET", "APP", "NVDA", "AVGO", "MSFT", "GEV", "CEG", "COIN", "3443", "2330"],
    "00980A": ["2330", "2454", "2317", "2308", "2382", "3017", "2345", "3653", "2383", "6669"],
    "00982A": ["2330", "2454", "2308", "3017", "2383", "2368", "3661", "6223", "3665", "2345"],
}

US_CORE_ETFS = {
    "VOO": "Vanguard 標普500 ETF", "SPY": "SPDR 標普500 ETF", "SPYM": "SPDR 迷你標普500",
    "QQQ": "Invesco 那斯達克100", "QQQM": "Invesco 迷你那斯達克", "SOXX": "iShares 費城半導體",
    "SMH": "VanEck 半導體 ETF", "CSPX.L": "iShares 愛爾蘭S&P500", "SPYL.L": "SPDR 愛爾蘭S&P500",
    "VWRA.L": "Vanguard 全球股票", "INDA": "iShares 印度ETF", "IWM": "iShares 羅素2000",
    "TLT": "iShares 20年美債", "GLD": "SPDR 黃金ETF",
    "USO": "美國原油基金 ETF", "BNO": "布蘭特原油 ETF", "XLE": "標普能源類股 ETF",
    "XOP": "美國油氣開採 ETF", "OIH": "油田服務 ETF",
}

US_OIL_FUTURES = {
    "CL=F": "WTI 西德州原油期貨",
    "BZ=F": "Brent 布蘭特原油期貨",
    "NG=F": "美國天然氣期貨",
    "RB=F": "RBOB 汽油期貨",
}

US_OIL_ETFS_SET: Set[str] = {"USO", "BNO", "XLE", "XOP", "OIH"}

US_OIL_STOCKS_SET: Set[str] = {
    "XOM", "CVX", "COP", "OXY", "EOG", "SLB", "HAL", "BKR", "MPC", "VLO",
    "PSX", "DVN", "FANG", "KMI", "WMB", "OKE", "BP", "SHEL", "TTE", "PBR",
    "EQT", "APA", "CTRA", "TRGP", "HES",
}

CRYPTO_UNIVERSE = [
    ("BTC", "比特幣 Bitcoin", "major", "BTCUSDT", "BTC-USD"),
    ("ETH", "以太幣 Ethereum", "major", "ETHUSDT", "ETH-USD"),
    ("SOL", "Solana", "major", "SOLUSDT", "SOL-USD"),
    ("BNB", "幣安幣 BNB", "major", "BNBUSDT", "BNB-USD"),
    ("XRP", "瑞波幣 XRP", "major", "XRPUSDT", "XRP-USD"),
    ("ADA", "艾達幣 Cardano", "major", "ADAUSDT", "ADA-USD"),
    ("TRX", "波場 TRON", "major", "TRXUSDT", "TRX-USD"),
    ("TON", "Toncoin", "major", "TONUSDT", "TON11419-USD"),
    ("AVAX", "雪崩協議 AVAX", "layer", "AVAXUSDT", "AVAX-USD"),
    ("SUI", "Sui 公鏈", "layer", "SUIUSDT", "SUI20947-USD"),
    ("LINK", "Chainlink 預言機", "defi", "LINKUSDT", "LINK-USD"),
    ("DOT", "波卡 Polkadot", "layer", "DOTUSDT", "DOT-USD"),
    ("NEAR", "NEAR Protocol", "ai", "NEARUSDT", "NEAR-USD"),
    ("APT", "Aptos", "layer", "APTUSDT", "APT21794-USD"),
    ("ARB", "Arbitrum L2", "layer", "ARBUSDT", "ARB11841-USD"),
    ("OP", "Optimism L2", "layer", "OPUSDT", "OP-USD"),
    ("DOGE", "狗狗幣 Dogecoin", "meme", "DOGEUSDT", "DOGE-USD"),
    ("SHIB", "柴犬幣 Shiba", "meme", "SHIBUSDT", "SHIB-USD"),
    ("PEPE", "Pepe 迷因幣", "meme", "PEPEUSDT", "PEPE24478-USD"),
    ("LTC", "萊特幣 Litecoin", "major", "LTCUSDT", "LTC-USD"),
    ("BCH", "比特幣現金 BCH", "major", "BCHUSDT", "BCH-USD"),
    ("UNI", "Uniswap DeFi", "defi", "UNIUSDT", "UNI7083-USD"),
    ("AAVE", "Aave 借貸", "defi", "AAVEUSDT", "AAVE-USD"),
    ("TAO", "Bittensor AI", "ai", "TAOUSDT", "TAO22974-USD"),
    ("RENDER", "Render AI算力", "ai", "RENDERUSDT", "RENDER-USD"),
    ("FET", "ASI 聯盟 AI", "ai", "FETUSDT", "FET-USD"),
]

US_ZH_NAMES = {
    "NVDA": "輝達 NVIDIA", "AAPL": "蘋果 Apple", "MSFT": "微軟 Microsoft",
    "GOOGL": "谷歌 Alphabet", "AMZN": "亞馬遜 Amazon", "META": "Meta 臉書",
    "TSLA": "特斯拉 Tesla", "AVGO": "博通 Broadcom", "TSM": "台積電ADR",
    "AMD": "超微 AMD", "MU": "美光 Micron", "INTC": "英特爾 Intel",
    "QCOM": "高通 Qualcomm", "TXN": "德州儀器 TI", "AMAT": "應材 AMAT",
    "LRCX": "科林研發 LRCX", "KLAC": "科磊 KLA", "ASML": "艾司摩爾 ASML",
    "ARM": "安謀 ARM", "MRVL": "邁威爾 Marvell", "ADI": "亞德諾 ADI",
    "NXPI": "恩智浦 NXP", "ON": "安森美 ON", "MPWR": "芯源系統 MPS",
    "CRDO": "Credo 互連", "ALAB": "Astera Labs", "COHR": "Coherent 光通訊",
    "LITE": "Lumentum 光通訊", "AXTI": "AXT 基板", "AOSL": "萬代半導體",
    "ANET": "Arista 網通", "CIEN": "Ciena 光纖", "CEG": "星座能源 CEG",
    "VST": "Vistra 電力", "LEU": "Centrus 核能", "GEV": "GE Vernova",
    "OKLO": "Oklo 核能", "SMR": "NuScale 核能", "NET": "Cloudflare",
    "CRWD": "CrowdStrike", "PANW": "Palo Alto", "PLTR": "Palantir AI",
    "APP": "AppLovin AI", "NFLX": "網飛 Netflix", "ORCL": "甲骨文 Oracle",
    "CRM": "Salesforce", "NOW": "ServiceNow", "SNOW": "Snowflake",
    "DDOG": "Datadog", "MDB": "MongoDB", "WMT": "沃爾瑪 Walmart",
    "COST": "好市多 Costco", "LLY": "禮來 Eli Lilly", "UNH": "聯合健康",
    "JPM": "摩根大通", "V": "Visa", "MA": "MasterCard", "BRK-B": "波克夏",
    "XOM": "艾克森美孚", "CAT": "卡特彼勒", "UBER": "Uber", "SPOT": "Spotify",
    "SHOP": "Shopify", "MELI": "美客多", "COIN": "Coinbase", "MSTR": "微策略",
    "SMCI": "美超微", "DELL": "戴爾 Dell", "VRT": "Vertiv 液冷",
    "WDC": "威騰 WDC", "STX": "希捷 STX", "RKLB": "Rocket Lab",
    "ASTS": "AST 衛星", "IONQ": "IonQ 量子", "HIMS": "Hims 醫療",
    "HOOD": "Robinhood", "SOFI": "SoFi",
    "CVX": "雪佛龍 Chevron", "COP": "康菲石油 Conoco", "OXY": "西方石油 Occidental",
    "EOG": "EOG 能源", "SLB": "斯倫貝謝 SLB", "HAL": "哈里伯頓 Halliburton",
    "BKR": "貝克休斯 Baker", "MPC": "馬拉松原油 MPC", "VLO": "瓦萊羅煉油 Valero",
    "PSX": "菲利普66 PSX", "DVN": "德文能源 Devon", "FANG": "響尾蛇能源 FANG",
    "KMI": "金德摩根管線", "WMB": "威廉斯管線", "OKE": "ONEOK 管線",
    "BP": "英國石油 BP", "SHEL": "殼牌石油 Shell", "TTE": "道達爾能源 Total",
    "PBR": "巴西石油 Petrobras",
}

US_TAG_OVERRIDES = {
    "NVDA": "AI晶片", "AVGO": "AI ASIC", "TSM": "晶圓代工", "AMD": "AI晶片",
    "MU": "HBM記憶體", "ASML": "曝光設備", "AMAT": "半導體設備", "LRCX": "半導體設備",
    "KLAC": "半導體檢測", "ARM": "矽智財IP", "MRVL": "AI ASIC", "CRDO": "高速互連",
    "ALAB": "AI連接晶片", "COHR": "CPO光通訊", "LITE": "CPO光通訊", "AXTI": "磷化銦基板",
    "AOSL": "功率半導體", "ANET": "AI交換器", "CEG": "核電AI", "VST": "核電AI",
    "LEU": "濃縮鈾核能", "GEV": "電力設備", "OKLO": "小型核能", "SMR": "小型核能",
    "VRT": "AI液冷電力", "NET": "雲端資安", "CRWD": "資安軟體", "PANW": "資安軟體",
    "PLTR": "AI軟體", "APP": "AI廣告", "AAPL": "消費電子", "MSFT": "雲端AI",
    "GOOGL": "雲端AI", "AMZN": "雲端電商", "META": "社群AI", "TSLA": "電動車AI",
    "WMT": "零售巨頭", "COST": "量販零售", "LLY": "減肥藥生技",
    "XOM": "綜合石油", "CVX": "綜合石油", "COP": "油氣開採", "OXY": "油氣開採",
    "EOG": "頁岩油氣", "SLB": "油田服務", "HAL": "油田服務", "BKR": "油田服務",
    "MPC": "石油煉油", "VLO": "石油煉油", "PSX": "石油煉油", "DVN": "頁岩油氣",
    "FANG": "頁岩油氣", "KMI": "油氣管線", "WMB": "天然氣管線", "OKE": "油氣管線",
    "BP": "歐洲油企", "SHEL": "歐洲油企", "TTE": "歐洲油企", "PBR": "南美油企",
    "USO": "原油ETF", "BNO": "布蘭特ETF", "XLE": "能源ETF", "XOP": "油氣ETF", "OIH": "油服ETF",
    "CL=F": "原油期貨", "BZ=F": "原油期貨", "NG=F": "天然氣期貨", "RB=F": "汽油期貨",
}

US_SECTOR_ZH = {
    "Technology": "科技股", "Communication Services": "通訊服務",
    "Consumer Cyclical": "非必需消費", "Consumer Defensive": "必需消費",
    "Healthcare": "醫療生技", "Financial Services": "金融股",
    "Industrials": "工業製造", "Energy": "能源石油",
    "Utilities": "公用電力", "Basic Materials": "原物料", "Real Estate": "不動產",
}

US_SEMI_SET: Set[str] = {
    "NVDA", "AVGO", "TSM", "AMD", "MU", "INTC", "QCOM", "TXN", "AMAT", "LRCX",
    "KLAC", "ASML", "ARM", "MRVL", "ADI", "NXPI", "ON", "MPWR", "MCHP", "SWKS",
    "QRVO", "TER", "SNPS", "CDNS", "CRDO", "ALAB", "COHR", "LITE", "AXTI", "AOSL",
    "STM", "GFS", "ENTG", "WOLF", "LSCC", "RMBS", "SMCI",
}

US_GICS_ZH = {
    "Information Technology": "科技軟體",
    "Technology": "科技軟體",
    "Communication Services": "通訊網路",
    "Consumer Discretionary": "非必需消費",
    "Consumer Cyclical": "非必需消費",
    "Consumer Staples": "必需消費",
    "Consumer Defensive": "必需消費",
    "Health Care": "醫療生技",
    "Healthcare": "醫療生技",
    "Financials": "金融",
    "Financial Services": "金融",
    "Industrials": "工業航太",
    "Energy": "能源核電",
    "Utilities": "能源核電",
    "Materials": "原物料/地產",
    "Basic Materials": "原物料/地產",
    "Real Estate": "原物料/地產",
}

US_NUCLEAR_POWER_SET: Set[str] = {"CEG", "VST", "LEU", "OKLO", "SMR", "GEV", "VRT"}

def map_tw_sector(raw_ind: str, tag_label: str, category: str) -> str:
    if category == "active_etf":
        return "主動ETF"
    if category == "etf":
        return "指數ETF"
    s = f"{raw_ind} {tag_label}"
    if any(k in s for k in ("半導體", "晶圓", "IC設計", "封測", "ASIC", "探針卡")):
        return "半導體"
    if any(k in s for k in ("電腦", "伺服器", "散熱", "AI PC", "工業電腦", "代工")):
        return "AI/電腦"
    if any(k in s for k in ("零組件", "PCB", "CCL", "載板", "電源", "被動元件", "連接線", "軸承", "其他電子", "測試", "廠務")):
        return "電子零組件"
    if any(k in s for k in ("通信", "網路", "光電", "光學", "網通", "電信")):
        return "網通光電"
    if any(k in s for k in ("金融", "保險", "金控", "租賃")):
        return "金融保險"
    if any(k in s for k in ("電機", "重電", "電器", "電纜", "綠能", "環保")):
        return "電機重電"
    if any(k in s for k in ("航運", "貨櫃")):
        return "航運交通"
    if any(k in s for k in ("生技", "醫療", "製藥")):
        return "生技醫療"
    if any(k in s for k in ("資訊", "數位", "雲端", "文創", "文化", "遊戲", "軟體")):
        return "資訊軟體"
    if any(k in s for k in ("食品", "百貨", "超商", "零售", "觀光", "餐旅", "居家", "運動", "休閒")):
        return "消費內需"
    if any(k in s for k in ("塑膠", "塑化", "鋼鐵", "水泥", "化學", "橡膠", "紡織", "造紙", "玻璃", "油電", "建材", "營造", "汽車")):
        return "傳產原物料"
    return "其他產業"

def map_us_sector(sym: str, raw_sector: str, category: str) -> str:
    if category in ("etf", "active_etf"):
        return "美股ETF"
    if sym in US_SEMI_SET:
        return "半導體"
    if sym in US_NUCLEAR_POWER_SET:
        return "能源核電"
    return US_GICS_ZH.get(raw_sector, "科技軟體" if sym in ("PLTR", "APP", "NET", "CRWD", "PANW", "SNOW", "DDOG", "MDB", "SHOP", "ANET", "IONQ") else "其他美股")

def is_fin_fresh(rec: Optional[dict], max_age_days: int = 7) -> bool:
    if not isinstance(rec, dict):
        return False
    fd = str(rec.get("finDate") or "").strip()
    if len(fd) < 10:
        return False
    try:
        dt = datetime.strptime(fd[:10], "%Y-%m-%d").replace(tzinfo=TZ_TW)
        return (datetime.now(TZ_TW) - dt).days < max_age_days
    except Exception:
        return False


US_EXTRA_TICKERS = [
    "TSM", "ASML", "ARM", "CRDO", "ALAB", "COHR", "LITE", "AXTI", "AOSL",
    "LEU", "OKLO", "SMR", "VRT", "NET", "APP", "SNOW", "DDOG", "MDB",
    "SPOT", "SHOP", "MELI", "COIN", "MSTR", "RKLB", "ASTS", "IONQ",
    "HIMS", "HOOD", "SOFI", "OKTA", "CLS", "FN", "MOD", "FIX", "NBIS", "IREN",
    "MRVL", "KLAC", "LRCX", "AMAT", "MU", "AVGO", "NVDA", "AMD", "PLTR",
    "CEG", "VST", "GEV", "WMT", "COST", "LLY", "CRWD", "PANW", "ANET",
    "XOM", "CVX", "COP", "OXY", "EOG", "SLB", "HAL", "BKR", "MPC", "VLO",
    "PSX", "DVN", "FANG", "KMI", "WMB", "OKE", "BP", "SHEL", "TTE", "PBR",
]


def sanitize_json(obj: Any) -> Any:
    if isinstance(obj, float):
        return None if (math.isnan(obj) or math.isinf(obj)) else obj
    if isinstance(obj, dict):
        return {k: sanitize_json(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [sanitize_json(v) for v in obj]
    return obj


def safe_write_json(path: Path, payload: dict, count_val: int, min_count: int = 1):
    if count_val < min_count and path.exists() and path.stat().st_size > 1000:
        print(f"[PROTECT] {path.name} 本次僅抓到 {count_val} 筆（低於安全門檻 {min_count}），保留原檔！")
        return False
    clean = sanitize_json(payload)
    text = json.dumps(clean, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
    path.write_text(text, encoding="utf-8")
    print(f"[SAVED] {path.name} ({path.stat().st_size / 1e6:.2f} MB) | {count_val} 檔")
    return True


def has_valid_fin_numbers(fin_rec: Optional[dict]) -> bool:
    """確認財報紀錄至少有一季具有真實營收或 EPS 數值（杜絕空殼「—」表格）。"""
    if not isinstance(fin_rec, dict):
        return False
    for r in (fin_rec.get("quarterly") or []):
        if r.get("rev") is not None or r.get("eps") is not None:
            return True
    for r in (fin_rec.get("annual") or []):
        if r.get("rev") is not None or r.get("eps") is not None:
            return True
    return False


def append_github_summary():
    """把四份資料庫筆數與 2330 / NVDA 財報抽檢直接印進 GitHub Actions Summary。"""
    sp = os.environ.get("GITHUB_STEP_SUMMARY", "").strip()
    if not sp:
        return
    rows = []
    sample_lines = []
    for p, label, sample_code in (
        (OUT_TW_DATA, "台股盤後 (`tw_all_data.json`)", None),
        (OUT_US_DATA, "美股盤後 (`us_data.json`)", None),
        (OUT_TW_FIN, "台股 5 年財報 (`tw_fin_data.json`)", "2330"),
        (OUT_US_FIN, "美股 5 年財報 (`us_fin_data.json`)", "NVDA"),
        (OUT_CRYPTO_DATA, "加密貨幣行情 (`crypto_data.json`)", None),
    ):
        if p.exists():
            try:
                j = json.loads(p.read_text(encoding="utf-8"))
                cnt = j.get("count") or len(j.get("stocks") or j.get("financials") or j.get("coins") or {})
                sz = f"{p.stat().st_size / 1e6:.2f} MB"
                upd = j.get("updatedAt") or "—"
                rows.append(f"| {label} | **{cnt} 檔** | {sz} | {upd} |")
                if sample_code:
                    fin_d = (j.get("financials") or {}).get(sample_code)
                    if fin_d and fin_d.get("quarterly"):
                        q0 = fin_d["quarterly"][0]
                        sample_lines.append(
                            f"- **{sample_code} ({fin_d.get('source', '?')}, 共 {len(fin_d['quarterly'])} 季)**："
                            f"最新 `{q0.get('period')}` ｜ 營收 `{q0.get('rev')}億` ｜ 毛利率 `{q0.get('gm')}%` ｜ 營益率 `{q0.get('om')}%` ｜ EPS `{q0.get('eps')}`"
                        )
                    else:
                        sample_lines.append(f"- **{sample_code}**：⚠️ 未取得有效季報")
            except Exception as exc:
                rows.append(f"| {label} | 讀取失敗 ({exc}) | — | — |")
        else:
            rows.append(f"| {label} | 尚未建立 | — | — |")

    md = (
        "\n### 📊 TW-Alpha v8.7 資料庫更新與財報抽檢摘要\n\n"
        "| 資料庫 | 檔數 | 檔案大小 | 更新時間 |\n"
        "| :--- | ---: | ---: | :--- |\n"
        + "\n".join(rows)
        + ("\n\n**🔍 指標股季報數值抽檢：**\n" + "\n".join(sample_lines) if sample_lines else "")
        + "\n"
    )
    try:
        with open(sp, "a", encoding="utf-8") as f:
            f.write(md)
    except Exception:
        pass


# ============================================================
# 1. 台股官方 20 季財報主力：FinMind API 解析器
# ============================================================
class FinMindClient:
    def __init__(self):
        self.session = requests.Session()
        self.session.headers.update(HEADERS)
        self.token = os.environ.get("FINMIND_TOKEN", "").strip()
        self.rate_limited = False

    def _get(self, dataset: str, data_id: str, start_date: str) -> List[dict]:
        if self.rate_limited:
            return []
        params = {"dataset": dataset, "data_id": data_id, "start_date": start_date}
        if self.token:
            params["token"] = self.token
        try:
            r = self.session.get(FINMIND_API, params=params, timeout=15)
            if r.status_code in (402, 429):
                print(f"[FINMIND] 已達每小時免費上限 (HTTP {r.status_code})，其餘個股自動交由 yfinance 處理")
                self.rate_limited = True
                return []
            if r.status_code != 200:
                return []
            j = r.json()
            if j.get("status") in (402, 429):
                self.rate_limited = True
                return []
            return j.get("data") or []
        except Exception:
            return []

    @staticmethod
    def parse_statements(rows: List[dict]) -> dict:
        """將 FinMind TaiwanStockFinancialStatements 轉為近 20 季完整季報 + 近 5 年彙總年報 + 累積營收。"""
        if not rows:
            return {}
        by_date: Dict[str, Dict[str, float]] = {}
        for row in rows:
            dt = str(row.get("date") or "").strip()
            t = str(row.get("type") or "").strip()
            orig = str(row.get("origin_name") or "").strip()
            val = row.get("value")
            if not dt or val is None:
                continue
            try:
                fval = float(val)
                if math.isnan(fval) or math.isinf(fval):
                    continue
            except Exception:
                continue

            rec = by_date.setdefault(dt, {})
            # 1. 營收
            if t in ("Revenue", "OperatingRevenue") or ("營業收入" in orig and "其他" not in orig and "營業外" not in orig):
                rec.setdefault("rev", fval)
                if t == "Revenue":
                    rec["rev"] = fval
            elif t in ("NetRevenue", "NetInterestIncome", "TotalOperatingIncome") or ("淨收益" in orig and "其他" not in orig):
                rec.setdefault("rev_alt", fval)
            # 2. 毛利 / 成本
            elif t in ("GrossProfit", "GrossProfitLoss") or ("營業毛利" in orig and "未實現" not in orig and "已實現" not in orig):
                rec.setdefault("gp", fval)
                if t == "GrossProfit":
                    rec["gp"] = fval
            elif t in ("CostOfGoodsSold", "OperatingCosts") or ("營業成本" in orig and "其他" not in orig):
                rec.setdefault("cogs", fval)
            # 3. 營業利益
            elif t in ("OperatingIncome", "OperatingIncomeLoss") or ("營業利益" in orig or "營業損益" in orig):
                rec.setdefault("oi", fval)
                if t == "OperatingIncome":
                    rec["oi"] = fval
            # 4. 稅後淨利
            elif t in ("IncomeAfterTaxes", "EquityAttributableToOwnersOfParent", "NetIncome") or ("本期淨利" in orig or "稅後淨利" in orig):
                rec.setdefault("ni", fval)
                if t == "IncomeAfterTaxes":
                    rec["ni"] = fval
            # 5. EPS
            elif t == "EPS" or ("基本每股盈餘" in orig):
                rec.setdefault("eps", fval)
                if t == "EPS":
                    rec["eps"] = fval

        dates_sorted = sorted(d for d in by_date.keys() if d >= "2020-01-01")
        q_rows: List[dict] = []
        q_raw_revs: List[Tuple[str, float]] = []
        by_yr_agg: Dict[str, dict] = {}

        for idx, dt in enumerate(dates_sorted):
            r = by_date[dt]
            rev = r.get("rev") if r.get("rev") is not None else r.get("rev_alt")
            gp = r.get("gp")
            if gp is None and rev is not None and r.get("cogs") is not None:
                gp = rev - r["cogs"]
            oi = r.get("oi")
            ni = r.get("ni")
            eps = r.get("eps")
            if rev is None and eps is None:
                continue

            yoy = None
            if rev is not None and idx >= 4:
                pr = by_date[dates_sorted[idx - 4]]
                prev_rev = pr.get("rev") if pr.get("rev") is not None else pr.get("rev_alt")
                if prev_rev and prev_rev > 0:
                    yoy = round((rev / prev_rev - 1.0) * 100.0, 1)

            gm = round(gp / rev * 100.0, 1) if (gp is not None and rev and rev > 0) else None
            om = round(oi / rev * 100.0, 1) if (oi is not None and rev and rev > 0) else None
            nm = round(ni / rev * 100.0, 1) if (ni is not None and rev and rev > 0) else None

            yr = dt[:4]
            q_num = (int(dt[5:7]) - 1) // 3 + 1
            q_rows.append({
                "period": f"{yr}Q{q_num}",
                "rev": round(rev / 1e8, 2) if rev is not None else None,
                "yoy": yoy,
                "eps": round(eps, 2) if eps is not None else None,
                "gm": gm, "om": om, "nm": nm, "roe": None,
            })
            if rev is not None:
                q_raw_revs.append((dt, rev))

            # 彙整年度數據（滿 4 季視為完整年度）
            ag = by_yr_agg.setdefault(yr, {"cnt": 0, "rev": 0.0, "gp": 0.0, "has_gp": False, "oi": 0.0, "has_oi": False, "ni": 0.0, "has_ni": False, "eps": 0.0, "has_eps": False})
            ag["cnt"] += 1
            if rev is not None:
                ag["rev"] += rev
            if gp is not None:
                ag["gp"] += gp
                ag["has_gp"] = True
            if oi is not None:
                ag["oi"] += oi
                ag["has_oi"] = True
            if ni is not None:
                ag["ni"] += ni
                ag["has_ni"] = True
            if eps is not None:
                ag["eps"] += eps
                ag["has_eps"] = True

        q_rows = q_rows[-20:]
        if not q_rows:
            return {}

        # 由滿 4 季的年份建立 5 年年報
        full_yrs = sorted(y for y, a in by_yr_agg.items() if a["cnt"] >= 4 and a["rev"] > 0)
        ann_rows: List[dict] = []
        for idx, yr in enumerate(full_yrs):
            a = by_yr_agg[yr]
            yoy = None
            if idx >= 1:
                p_rev = by_yr_agg[full_yrs[idx - 1]]["rev"]
                if p_rev > 0:
                    yoy = round((a["rev"] / p_rev - 1.0) * 100.0, 1)
            ann_rows.append({
                "period": yr,
                "rev": round(a["rev"] / 1e8, 2),
                "yoy": yoy,
                "eps": round(a["eps"], 2) if a["has_eps"] else None,
                "gm": round(a["gp"] / a["rev"] * 100.0, 1) if a["has_gp"] else None,
                "om": round(a["oi"] / a["rev"] * 100.0, 1) if a["has_oi"] else None,
                "nm": round(a["ni"] / a["rev"] * 100.0, 1) if a["has_ni"] else None,
                "roe": None,
            })

        # 預設季累積營收（若後續抓到月營收會升級為月累積）
        by_yr_q: Dict[str, Dict[int, float]] = {}
        for dt, rev in q_raw_revs[-20:]:
            by_yr_q.setdefault(dt[:4], {})[(int(dt[5:7]) - 1) // 3 + 1] = rev
        cum_rev: Dict[str, List[Optional[float]]] = {}
        for yr in sorted(by_yr_q.keys())[-5:]:
            run = 0.0
            pts: List[Optional[float]] = []
            for qi in (1, 2, 3, 4):
                if qi in by_yr_q[yr]:
                    run += by_yr_q[yr][qi]
                    pts.append(round(run / 1e8, 2))
                else:
                    pts.append(None)
            if any(p is not None for p in pts):
                cum_rev[yr] = pts

        return {
            "annual": list(reversed(ann_rows[-5:])),
            "quarterly": list(reversed(q_rows)),
            "cumRev": cum_rev,
            "cumType": "quarterly",
            "source": "FinMind",
            "finDate": datetime.now(TZ_TW).strftime("%Y-%m-%d"),
        }

    def fetch_tw_financials(self, code: str, need_monthly: bool = True) -> dict:
        start_yr = datetime.now(TZ_TW).year - 5
        rows = self._get("TaiwanStockFinancialStatements", code, f"{start_yr}-01-01")
        parsed = self.parse_statements(rows)
        if not parsed:
            return {}
        if need_monthly and not self.rate_limited:
            m_rows = self._get("TaiwanStockMonthRevenue", code, f"{start_yr + 1}-01-01")
            if m_rows:
                by_yr_m: Dict[int, Dict[int, float]] = {}
                for mr in m_rows:
                    y, m, rv = mr.get("revenue_year"), mr.get("revenue_month"), mr.get("revenue")
                    if y and m and rv is not None:
                        try:
                            by_yr_m.setdefault(int(y), {})[int(m)] = float(rv)
                        except Exception:
                            pass
                cum_m: Dict[str, List[Optional[float]]] = {}
                for y in sorted(by_yr_m.keys())[-5:]:
                    run = 0.0
                    arr: List[Optional[float]] = []
                    for mo in range(1, 13):
                        if mo in by_yr_m[y]:
                            run += by_yr_m[y][mo]
                            arr.append(round(run / 1e8, 2))
                        else:
                            arr.append(None)
                    if any(v is not None for v in arr):
                        cum_m[str(y)] = arr
                if cum_m:
                    parsed["cumRev"] = cum_m
                    parsed["cumType"] = "monthly"
        return parsed


# ============================================================
# 2. 美股官方 20 季財報主力：SEC EDGAR XBRL API（修正舊標籤遮蔽）
# ============================================================
class SECClient:
    REV_TAGS = [
        "RevenueFromContractWithCustomerExcludingAssessedTax",
        "Revenues",
        "SalesRevenueNet",
        "SalesRevenueGoodsNet",
        "RevenueFromContractWithCustomerIncludingAssessedTax",
        "RevenuesNetOfInterestExpense",
        "RegulatedAndUnregulatedOperatingRevenue",
        "InterestAndDividendIncomeOperating",
        "TotalRevenuesAndOtherIncome",
        "Revenue",
    ]
    COGS_TAGS = [
        "CostOfGoodsAndServicesSold",
        "CostOfRevenue",
        "CostOfGoodsSold",
        "CostOfGoodsAndServiceExcludingDepreciationDepletionAndAmortization",
        "CostOfSales",
    ]
    GP_TAGS = ["GrossProfit"]
    OP_TAGS = [
        "OperatingIncomeLoss",
        "ProfitLossFromOperatingActivities",
        "IncomeLossFromContinuingOperationsBeforeIncomeTaxesExtraordinaryItemsNoncontrollingInterest",
    ]
    NI_TAGS = [
        "NetIncomeLoss",
        "ProfitLoss",
        "NetIncomeLossAvailableToCommonStockholdersBasic",
        "ProfitLossAttributableToOwnersOfParent",
    ]
    EPS_TAGS = [
        "EarningsPerShareDiluted",
        "EarningsPerShareBasic",
        "DilutedEarningsLossPerShare",
        "BasicEarningsLossPerShare",
    ]
    EQ_TAGS = [
        "StockholdersEquity",
        "StockholdersEquityIncludingPortionAttributableToNoncontrollingInterest",
        "Equity",
    ]

    def __init__(self):
        self._tls = threading.local()
        self.cik_map: Dict[str, str] = {}
        self._rate_lock = threading.Lock()
        self._last_req = 0.0

    def _sess(self) -> requests.Session:
        s = getattr(self._tls, "session", None)
        if s is None:
            s = requests.Session()
            s.headers.update(SEC_HEADERS)
            self._tls.session = s
        return s

    def _throttle(self):
        with self._rate_lock:
            now = time.monotonic()
            wait = 0.135 - (now - self._last_req)
            if wait > 0:
                time.sleep(wait)
            self._last_req = time.monotonic()

    def load_cik_map(self) -> int:
        if self.cik_map:
            return len(self.cik_map)
        try:
            self._throttle()
            r = self._sess().get(SEC_TICKERS_URL, timeout=20)
            if r.status_code == 200:
                for entry in r.json().values():
                    tk = str(entry.get("ticker", "")).upper().strip()
                    cik = str(entry.get("cik_str", "")).strip()
                    if tk and cik:
                        cik10 = cik.zfill(10)
                        self.cik_map[tk] = cik10
                        if "-" in tk:
                            self.cik_map[tk.replace("-", ".")] = cik10
                        if "." in tk:
                            self.cik_map[tk.replace(".", "-")] = cik10
                print(f"[SEC] 載入官方 SEC CIK 對應表成功（{len(self.cik_map)} 筆）")
        except Exception as exc:
            print(f"[WARN] SEC CIK 清單載入失敗：{exc}")
        return len(self.cik_map)

    @staticmethod
    def parse_companyfacts(facts_json: dict) -> dict:
        facts_root = facts_json.get("facts") or {}
        # 同時支援美股 us-gaap 與外國公司 ifrs-full
        ns_dict = {}
        for ns in ("ifrs-full", "us-gaap"):
            if isinstance(facts_root.get(ns), dict):
                ns_dict.update(facts_root[ns])
        if not ns_dict:
            return {}

        def extract_duration_facts(tags: List[str], unit_keys: Tuple[str, ...]):
            q_map: Dict[str, Tuple[str, str, float, int]] = {}
            y9_map: Dict[str, Tuple[str, str, float, int]] = {}
            a_map: Dict[str, Tuple[str, str, float, int]] = {}
            for rank, tag in enumerate(tags):
                concept = ns_dict.get(tag)
                if not concept:
                    continue
                units = concept.get("units") or {}
                items = None
                for uk in unit_keys:
                    if uk in units and units[uk]:
                        items = units[uk]
                        break
                if not items:
                    continue
                for ent in items:
                    form = str(ent.get("form") or "")
                    if not (form.startswith("10-Q") or form.startswith("10-K") or form.startswith("20-F") or form.startswith("6-K")):
                        continue
                    st, en, val, filed = ent.get("start"), ent.get("end"), ent.get("val"), str(ent.get("filed") or "")
                    if not st or not en or val is None or en < "2019-01-01":
                        continue
                    try:
                        days = (datetime.strptime(en, "%Y-%m-%d") - datetime.strptime(st, "%Y-%m-%d")).days
                    except Exception:
                        continue
                    if 70 <= days <= 115:
                        bucket = q_map
                    elif 245 <= days <= 295:
                        bucket = y9_map
                    elif 330 <= days <= 390:
                        bucket = a_map
                    else:
                        continue
                    prev = bucket.get(en)
                    # 優先序：同日期保留較高優先標籤（rank 較小），同標籤保留最新申報日
                    if prev is None or rank < prev[3] or (rank == prev[3] and filed >= prev[1]):
                        bucket[en] = (st, filed, float(val), rank)
            return q_map, y9_map, a_map

        def extract_instant_facts(tags: List[str]) -> Dict[str, float]:
            inst: Dict[str, Tuple[str, float]] = {}
            for tag in tags:
                concept = ns_dict.get(tag)
                if not concept:
                    continue
                for ent in ((concept.get("units") or {}).get("USD") or []):
                    en, val, filed = ent.get("end"), ent.get("val"), str(ent.get("filed") or "")
                    if not en or val is None or en < "2019-01-01":
                        continue
                    prev = inst.get(en)
                    if prev is None or filed > prev[0]:
                        inst[en] = (filed, float(val))
            return {k: v[1] for k, v in inst.items()}

        rev_q, rev_9, rev_a = extract_duration_facts(SECClient.REV_TAGS, ("USD",))
        gp_q, gp_9, gp_a = extract_duration_facts(SECClient.GP_TAGS, ("USD",))
        cogs_q, cogs_9, cogs_a = extract_duration_facts(SECClient.COGS_TAGS, ("USD",))
        op_q, op_9, op_a = extract_duration_facts(SECClient.OP_TAGS, ("USD",))
        ni_q, ni_9, ni_a = extract_duration_facts(SECClient.NI_TAGS, ("USD",))
        eps_q, eps_9, eps_a = extract_duration_facts(SECClient.EPS_TAGS, ("USD/shares",))
        eq_inst = extract_instant_facts(SECClient.EQ_TAGS)

        if not rev_a and not rev_q:
            return {}

        def fill_q4(q_map, y9_map, a_map):
            for a_end, (a_start, a_filed, a_val, a_rank) in a_map.items():
                if a_end in q_map:
                    continue
                try:
                    dt_a_st = datetime.strptime(a_start, "%Y-%m-%d")
                    dt_a_en = datetime.strptime(a_end, "%Y-%m-%d")
                except Exception:
                    continue
                found_9 = None
                for y9_end, (y9_st, _, y9_val, _) in y9_map.items():
                    try:
                        if abs((datetime.strptime(y9_st, "%Y-%m-%d") - dt_a_st).days) <= 10:
                            gap = (dt_a_en - datetime.strptime(y9_end, "%Y-%m-%d")).days
                            if 75 <= gap <= 110:
                                found_9 = y9_val
                                break
                    except Exception:
                        continue
                if found_9 is not None:
                    q_map[a_end] = ("derived_q4", a_filed, a_val - found_9, a_rank)
                    continue
                in_fy = []
                for q_end, (q_st, _, q_val, _) in q_map.items():
                    if q_end == a_end or q_st == "derived_q4":
                        continue
                    try:
                        d_qs = datetime.strptime(q_st, "%Y-%m-%d")
                        d_qe = datetime.strptime(q_end, "%Y-%m-%d")
                        if d_qs >= dt_a_st - timedelta(days=7) and d_qe < dt_a_en - timedelta(days=45):
                            in_fy.append(q_val)
                    except Exception:
                        continue
                if len(in_fy) == 3:
                    q_map[a_end] = ("derived_q4", a_filed, a_val - sum(in_fy), a_rank)

        for qm, y9m, am in ((rev_q, rev_9, rev_a), (gp_q, gp_9, gp_a), (cogs_q, cogs_9, cogs_a),
                            (op_q, op_9, op_a), (ni_q, ni_9, ni_a), (eps_q, eps_9, eps_a)):
            fill_q4(qm, y9m, am)

        def build_rows(is_quarterly: bool):
            r_src = rev_q if is_quarterly else rev_a
            g_src = gp_q if is_quarterly else gp_a
            c_src = cogs_q if is_quarterly else cogs_a
            o_src = op_q if is_quarterly else op_a
            n_src = ni_q if is_quarterly else ni_a
            e_src = eps_q if is_quarterly else eps_a

            all_dates = sorted(set(r_src.keys()) | set(e_src.keys()))
            dedup: List[str] = []
            for dt in all_dates:
                if dedup:
                    try:
                        if (datetime.strptime(dt, "%Y-%m-%d") - datetime.strptime(dedup[-1], "%Y-%m-%d")).days < 25:
                            dedup[-1] = dt
                            continue
                    except Exception:
                        pass
                dedup.append(dt)

            rows: List[dict] = []
            raw_revs: List[Tuple[str, float]] = []
            for idx, dt in enumerate(dedup):
                rev = r_src[dt][2] if dt in r_src else None
                gp = g_src[dt][2] if dt in g_src else None
                if gp is None and rev is not None and dt in c_src:
                    gp = rev - c_src[dt][2]
                oi = o_src[dt][2] if dt in o_src else None
                ni = n_src[dt][2] if dt in n_src else None
                eps = e_src[dt][2] if dt in e_src else None
                eq = eq_inst.get(dt)
                # 嚴格檢查：至少要有營收或 EPS，杜絕空殼列
                if rev is None and eps is None:
                    continue

                yoy = None
                step = 4 if is_quarterly else 1
                if rev is not None and idx >= step:
                    prev_dt = dedup[idx - step]
                    prev_rev = r_src[prev_dt][2] if prev_dt in r_src else None
                    if prev_rev and prev_rev > 0:
                        yoy = round((rev / prev_rev - 1.0) * 100.0, 1)

                gm = round(gp / rev * 100.0, 1) if (gp is not None and rev and rev > 0) else None
                om = round(oi / rev * 100.0, 1) if (oi is not None and rev and rev > 0) else None
                nm = round(ni / rev * 100.0, 1) if (ni is not None and rev and rev > 0) else None
                roe = round((ni * (4 if is_quarterly else 1)) / eq * 100.0, 1) if (ni is not None and eq and eq > 0) else None

                yr = dt[:4]
                q_num = (int(dt[5:7]) - 1) // 3 + 1
                rows.append({
                    "period": f"{yr}Q{q_num}" if is_quarterly else yr,
                    "rev": round(rev / 1e8, 2) if rev is not None else None,
                    "yoy": yoy,
                    "eps": round(eps, 2) if eps is not None else None,
                    "gm": gm, "om": om, "nm": nm, "roe": roe,
                })
                if is_quarterly and rev is not None:
                    raw_revs.append((dt, rev))
            return rows, raw_revs

        annual, _ = build_rows(False)
        quarterly, q_raw_revs = build_rows(True)
        annual = annual[-5:]
        quarterly = quarterly[-20:]
        if not quarterly and not annual:
            return {}

        by_yr_q: Dict[str, Dict[int, float]] = {}
        for dt, rev in q_raw_revs[-20:]:
            by_yr_q.setdefault(dt[:4], {})[(int(dt[5:7]) - 1) // 3 + 1] = rev
        cum_rev: Dict[str, List[Optional[float]]] = {}
        for yr in sorted(by_yr_q.keys())[-5:]:
            running = 0.0
            pts: List[Optional[float]] = []
            for qi in (1, 2, 3, 4):
                if qi in by_yr_q[yr]:
                    running += by_yr_q[yr][qi]
                    pts.append(round(running / 1e8, 2))
                else:
                    pts.append(None)
            if any(p is not None for p in pts):
                cum_rev[yr] = pts

        return {
            "annual": list(reversed(annual)),
            "quarterly": list(reversed(quarterly)),
            "cumRev": cum_rev,
            "cumType": "quarterly",
            "source": "SEC",
        }

    def fetch_us_financials(self, ticker: str) -> dict:
        cik = self.cik_map.get(ticker.upper()) or self.cik_map.get(ticker.upper().replace("-", "."))
        if not cik:
            return {}
        url = SEC_FACTS_URL.format(cik=cik)
        for attempt in range(2):
            try:
                self._throttle()
                r = self._sess().get(url, timeout=18)
                if r.status_code == 429:
                    time.sleep(1.5)
                    continue
                if r.status_code != 200:
                    return {}
                return self.parse_companyfacts(r.json())
            except Exception:
                if attempt == 0:
                    time.sleep(0.5)
        return {}


# ============================================================
# 3. yfinance 財報備援引擎（台股非前段 + 美股外國 ADR 皆 100% 穩健）
# ============================================================
def parse_yfinance_income_df(df, is_quarterly: bool) -> Tuple[List[dict], List[Tuple[str, float]]]:
    """將 yfinance 的 income_stmt / quarterly_income_stmt DataFrame 轉為標準財報陣列。"""
    if df is None or getattr(df, "empty", True):
        return [], []

    # 建構不分大小寫與空白的指標列索引
    row_lookup: Dict[str, Any] = {}
    for idx_lbl in df.index:
        norm_k = re.sub(r"[^a-z0-9]", "", str(idx_lbl).lower())
        row_lookup[norm_k] = idx_lbl

    def get_val(col, keys: Tuple[str, ...]) -> Optional[float]:
        for k in keys:
            lbl = row_lookup.get(k)
            if lbl is None:
                continue
            try:
                v = df.at[lbl, col]
                if v is None:
                    continue
                fv = float(v)
                if not math.isnan(fv) and not math.isinf(fv):
                    return fv
            except Exception:
                continue
        return None

    # 依時間由舊到新排序欄位
    cols_sorted = sorted(df.columns, key=lambda c: str(c))
    out: List[dict] = []
    raw_revs: List[Tuple[str, float]] = []
    revs_by_idx: List[Optional[float]] = []

    for idx, col in enumerate(cols_sorted):
        dt_str = str(col)[:10]
        if len(dt_str) < 7 or not dt_str[:4].isdigit():
            revs_by_idx.append(None)
            continue
        rev = get_val(col, ("totalrevenue", "operatingrevenue", "revenues", "revenue"))
        gp = get_val(col, ("grossprofit",))
        cogs = get_val(col, ("costofrevenue", "reconciledcostofrevenue", "costofgoodsandservicessold"))
        if gp is None and rev is not None and cogs is not None:
            gp = rev - cogs
        oi = get_val(col, ("operatingincome", "totaloperatingincomeasreported", "ebit"))
        ni = get_val(col, ("netincome", "netincomecommonstockholders", "netincomecontinuousoperations"))
        eps = get_val(col, ("dilutedeps", "basiceps"))
        revs_by_idx.append(rev)

        if rev is None and eps is None:
            continue

        yoy = None
        step = 4 if is_quarterly else 1
        if rev is not None and idx >= step:
            prev_r = revs_by_idx[idx - step]
            if prev_r and prev_r > 0:
                yoy = round((rev / prev_r - 1.0) * 100.0, 1)

        gm = round(gp / rev * 100.0, 1) if (gp is not None and rev and rev > 0) else None
        om = round(oi / rev * 100.0, 1) if (oi is not None and rev and rev > 0) else None
        nm = round(ni / rev * 100.0, 1) if (ni is not None and rev and rev > 0) else None

        yr = dt_str[:4]
        mo = int(dt_str[5:7])
        q_num = (mo - 1) // 3 + 1
        out.append({
            "period": f"{yr}Q{q_num}" if is_quarterly else yr,
            "rev": round(rev / 1e8, 2) if rev is not None else None,
            "yoy": yoy,
            "eps": round(eps, 2) if eps is not None else None,
            "gm": gm, "om": om, "nm": nm, "roe": None,
        })
        if is_quarterly and rev is not None:
            raw_revs.append((dt_str, rev))

    return out, raw_revs


def fetch_financials_via_yfinance(symbol: str) -> dict:
    """使用官方 yfinance 套件抓取年報與季報（自動繞過原始 timeseries 欄位遺失問題）。"""
    if not HAS_YF:
        return {}
    try:
        tk = yf.Ticker(symbol)
        q_df = tk.quarterly_income_stmt
        a_df = tk.income_stmt
        q_rows, q_raw = parse_yfinance_income_df(q_df, True)
        a_rows, _ = parse_yfinance_income_df(a_df, False)
        if not q_rows and not a_rows:
            return {}

        by_yr_q: Dict[str, Dict[int, float]] = {}
        for dt, rev in q_raw[-20:]:
            by_yr_q.setdefault(dt[:4], {})[(int(dt[5:7]) - 1) // 3 + 1] = rev
        cum_rev: Dict[str, List[Optional[float]]] = {}
        for yr in sorted(by_yr_q.keys())[-5:]:
            run = 0.0
            pts: List[Optional[float]] = []
            for qi in (1, 2, 3, 4):
                if qi in by_yr_q[yr]:
                    run += by_yr_q[yr][qi]
                    pts.append(round(run / 1e8, 2))
                else:
                    pts.append(None)
            if any(p is not None for p in pts):
                cum_rev[yr] = pts

        return {
            "annual": list(reversed(a_rows[-5:])),
            "quarterly": list(reversed(q_rows[-20:])),
            "cumRev": cum_rev,
            "cumType": "quarterly",
            "source": "Yahoo",
        }
    except Exception:
        return {}


# ============================================================
# 執行緒安全 YahooClient（日 K ＋ 當日走勢 ＋ 美股籌碼估值）
# ============================================================
class YahooClient:
    def __init__(self):
        self._tls = threading.local()
        self.std_session = requests.Session()
        self.std_session.headers.update(HEADERS)
        self._crumb_lock = threading.Lock()
        self._global_crumb: Optional[str] = None
        self._global_cookies: Dict[str, str] = {}
        self._crumb_tried = False
        if HAS_CFFI:
            print("[INFO] 偵測到 curl_cffi，已啟用每執行緒獨立 Chrome TLS 指紋連線")

    def _get_thread_session(self):
        sess = getattr(self._tls, "y_sess", None)
        if sess is None:
            if HAS_CFFI:
                sess = cffi_requests.Session(impersonate="chrome")
            else:
                sess = requests.Session()
                sess.headers.update(HEADERS)
            if self._global_cookies:
                try:
                    for k, v in self._global_cookies.items():
                        sess.cookies.set(k, v)
                except Exception:
                    pass
            self._tls.y_sess = sess
        return sess

    def ensure_crumb(self) -> Optional[str]:
        with self._crumb_lock:
            if self._global_crumb or self._crumb_tried:
                return self._global_crumb
            self._crumb_tried = True
            sess = self._get_thread_session()
            try:
                sess.get("https://fc.yahoo.com", timeout=10, allow_redirects=True)
                r = sess.get("https://query1.finance.yahoo.com/v1/test/getcrumb", timeout=10)
                if r.status_code == 200 and r.text and "<html" not in r.text.lower():
                    self._global_crumb = r.text.strip()
                    try:
                        self._global_cookies = dict(sess.cookies)
                    except Exception:
                        self._global_cookies = {}
                    print("[INFO] Yahoo Crumb 驗證成功")
            except Exception as exc:
                print(f"[WARN] Yahoo Crumb 取得失敗：{exc}")
            return self._global_crumb

    def fetch_chart_2y(self, symbol: str, divide_lots: bool = False) -> List[dict]:
        url = YAHOO_CHART_URL.format(symbol=quote(symbol, safe=""))
        sess = self._get_thread_session()
        for attempt in range(2):
            try:
                r = sess.get(url, params={"range": "2y", "interval": "1d"}, timeout=15)
                if r.status_code == 429:
                    time.sleep(1.0)
                    continue
                if r.status_code != 200:
                    break
                res = ((r.json().get("chart") or {}).get("result") or [])
                if not res:
                    break
                item = res[0]
                ts_list = item.get("timestamp") or []
                qd = ((item.get("indicators") or {}).get("quote") or [{}])[0]
                opens, highs, lows, closes, vols = (
                    qd.get("open") or [], qd.get("high") or [],
                    qd.get("low") or [], qd.get("close") or [], qd.get("volume") or []
                )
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
                    vol_val = int(round(float(v) / 1000.0)) if divide_lots else int(round(float(v)))
                    bars.append({
                        "date": d_iso, "open": round(float(o), 2), "high": round(float(h), 2),
                        "low": round(float(l), 2), "close": round(float(c), 2), "volume": vol_val,
                    })
                if len(bars) >= 15:
                    return bars
                break
            except Exception:
                if attempt == 0:
                    time.sleep(0.3)
        return []

    def fetch_intraday_spark(self, symbol: str, max_pts: int = 20) -> Tuple[Optional[float], List[float]]:
        url = YAHOO_CHART_URL.format(symbol=quote(symbol, safe=""))
        sess = self._get_thread_session()
        try:
            r = sess.get(url, params={"range": "1d", "interval": "15m"}, timeout=10)
            if r.status_code != 200:
                return None, []
            res = ((r.json().get("chart") or {}).get("result") or [])
            if not res:
                return None, []
            item = res[0]
            meta = item.get("meta") or {}
            prev_c = meta.get("chartPreviousClose") or meta.get("previousClose")
            closes = (((item.get("indicators") or {}).get("quote") or [{}])[0]).get("close") or []
            pts = [round(float(v), 2) for v in closes if v is not None and v > 0]
            if len(pts) > max_pts:
                step = (len(pts) - 1) / (max_pts - 1)
                pts = [pts[int(round(i * step))] for i in range(max_pts)]
            return (round(float(prev_c), 2) if prev_c else None), pts
        except Exception:
            return None, []

    def fetch_us_quote_summary(self, symbol: str) -> dict:
        crumb = self.ensure_crumb()
        if not crumb:
            return {}
        sess = self._get_thread_session()
        url = YAHOO_QS_URL.format(symbol=quote(symbol, safe=""))
        params = {"modules": "defaultKeyStatistics,financialData,summaryDetail,assetProfile", "crumb": crumb}
        try:
            r = sess.get(url, params=params, timeout=12)
            if r.status_code != 200:
                return {}
            res = ((r.json().get("quoteSummary") or {}).get("result") or [])
            if not res:
                return {}
            d = res[0]
            ks, fd, sd, ap = (
                d.get("defaultKeyStatistics") or {}, d.get("financialData") or {},
                d.get("summaryDetail") or {}, d.get("assetProfile") or {}
            )

            def raw(obj: dict, key: str) -> Optional[float]:
                v = obj.get(key)
                if isinstance(v, dict):
                    v = v.get("raw")
                return float(v) if isinstance(v, (int, float)) and not math.isnan(v) and not math.isinf(v) else None

            inst_pct, insider_pct = raw(ks, "heldPercentInstitutions"), raw(ks, "heldPercentInsiders")
            short_pct, short_ratio = raw(ks, "shortPercentOfFloat"), raw(ks, "shortRatio")
            shares_short, shares_short_prev = raw(ks, "sharesShort"), raw(ks, "sharesShortPriorMonth")
            short_chg_pct = round((shares_short / shares_short_prev - 1.0) * 100.0, 1) if (shares_short and shares_short_prev and shares_short_prev > 0) else None
            cur_px, tgt_px = raw(fd, "currentPrice"), raw(fd, "targetMeanPrice")
            upside_pct = round((tgt_px / cur_px - 1.0) * 100.0, 1) if (cur_px and tgt_px and cur_px > 0) else None
            mkt_cap, fwd_pe = raw(sd, "marketCap"), (raw(sd, "forwardPE") or raw(ks, "forwardPE"))

            return {
                "sector": ap.get("sector") or "", "industry": ap.get("industry") or "",
                "mktCapB": round(mkt_cap / 1e9, 2) if mkt_cap else None,
                "instPct": round(inst_pct * 100.0, 1) if inst_pct is not None else None,
                "insiderPct": round(insider_pct * 100.0, 1) if insider_pct is not None else None,
                "shortPct": round(short_pct * 100.0, 2) if short_pct is not None else None,
                "shortRatio": round(short_ratio, 2) if short_ratio is not None else None,
                "shortChgPct": short_chg_pct,
                "recKey": fd.get("recommendationKey") or "",
                "targetPrice": round(tgt_px, 2) if tgt_px else None, "upsidePct": upside_pct,
                "pe": round(raw(sd, "trailingPE"), 1) if raw(sd, "trailingPE") else None,
                "fwdPe": round(fwd_pe, 1) if fwd_pe else None,
                "roePct": round(raw(fd, "returnOnEquity") * 100.0, 1) if raw(fd, "returnOnEquity") is not None else None,
                "grossMarginPct": round(raw(fd, "grossMargins") * 100.0, 1) if raw(fd, "grossMargins") is not None else None,
                "opMarginPct": round(raw(fd, "operatingMargins") * 100.0, 1) if raw(fd, "operatingMargins") is not None else None,
                "netMarginPct": round(raw(fd, "profitMargins") * 100.0, 1) if raw(fd, "profitMargins") is not None else None,
                "revGrowthPct": round(raw(fd, "revenueGrowth") * 100.0, 1) if raw(fd, "revenueGrowth") is not None else None,
            }
        except Exception:
            return {}


def fetch_tw_mops_monthly_rev_5y() -> Dict[str, Dict[str, List[Optional[float]]]]:
    now = datetime.now(TZ_TW)
    start_yr = now.year - 4
    ym_list: List[Tuple[int, int]] = []
    for y in range(start_yr, now.year + 1):
        max_m = 12 if y < now.year else max(1, now.month - 1)
        for m in range(1, max_m + 1):
            ym_list.append((y, m))

    test_y, test_m = ym_list[-1]
    test_url = f"https://mops.twse.com.tw/nas/t21/sii/t21sc03_{test_y - 1911}_{test_m}_0.html"
    try:
        tr = requests.get(test_url, headers=HEADERS, timeout=8)
        if tr.status_code != 200 or len(tr.content) < 5000:
            return {}
    except Exception:
        return {}

    print(f"[TW-MREV] 抓取 MOPS {start_yr}～{now.year} 全上市櫃月營收...")
    row_re = re.compile(
        r"<tr[^>]*>\s*<td[^>]*>\s*([1-9]\d{3})\s*</td>\s*<td[^>]*>[^<]*</td>\s*<td[^>]*>\s*([0-9,]+)\s*</td>",
        re.IGNORECASE,
    )
    monthly_raw: Dict[str, Dict[int, Dict[int, float]]] = {}

    def fetch_page(mkt_seg: str, y: int, m: int):
        url = f"https://mops.twse.com.tw/nas/t21/{mkt_seg}/t21sc03_{y - 1911}_{m}_0.html"
        try:
            r = requests.get(url, headers=HEADERS, timeout=10)
            if r.status_code != 200:
                return y, m, []
            html = r.content.decode("cp950", errors="ignore")
            out = []
            for code, rev_s in row_re.findall(html):
                try:
                    out.append((code, float(rev_s.replace(",", ""))))
                except Exception:
                    pass
            return y, m, out
        except Exception:
            return y, m, []

    tasks = [(seg, y, m) for y, m in ym_list for seg in ("sii", "otc")]
    with ThreadPoolExecutor(max_workers=8) as ex:
        for fut in as_completed([ex.submit(fetch_page, seg, y, m) for seg, y, m in tasks]):
            y, m, items = fut.result()
            for code, rev_k in items:
                monthly_raw.setdefault(code, {}).setdefault(y, {})[m] = rev_k

    cum_by_code: Dict[str, Dict[str, List[Optional[float]]]] = {}
    for code, yr_map in monthly_raw.items():
        yr_out: Dict[str, List[Optional[float]]] = {}
        for y in sorted(yr_map.keys())[-5:]:
            m_map = yr_map[y]
            running = 0.0
            arr: List[Optional[float]] = []
            for mo in range(1, 13):
                if mo in m_map:
                    running += m_map[mo]
                    arr.append(round(running / 100000.0, 2))
                else:
                    arr.append(None)
            if any(v is not None for v in arr):
                yr_out[str(y)] = arr
        if yr_out:
            cum_by_code[code] = yr_out
    print(f"[TW-MREV] 取得 {len(cum_by_code)} 檔近 5 年月累積營收")
    return cum_by_code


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


def calc_ema(arr: List[float], period: int) -> List[float]:
    if not arr:
        return []
    k = 2.0 / (period + 1.0)
    out = [arr[0]]
    for v in arr[1:]:
        out.append(v * k + out[-1] * (1.0 - k))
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


def analyze_vcp_multi(ohlc: List[dict], rs_rank: int, params: dict = SEPA_V3_PARAMS) -> dict:
    n = len(ohlc)
    if n < 60:
        return {
            "status": "none", "v2": "none", "v1": "none", "stage2": False,
            "contractions": [], "pivot": None, "stopLoss": None,
            "volRatio": 1.0, "dryUpRatio": 1.0, "daysSpan": 0, "extPct": 0.0,
        }

    closes, highs, lows, vols = [b["close"] for b in ohlc], [b["high"] for b in ohlc], [b["low"] for b in ohlc], [b["volume"] for b in ohlc]
    ma50, ma150, ma200, vma50 = calc_sma(closes, 50), calc_sma(closes, 150), calc_sma(closes, 200), calc_sma(vols, 50)
    last_bar, last_c = ohlc[-1], ohlc[-1]["close"]
    c50, c150, c200 = ma50[-1], ma150[-1], ma200[-1]
    c200_prev = ma200[-21] if n > 220 else (ma200[199] if n >= 200 else None)
    hi52, lo52 = max(highs[-min(n, 252):]), min(lows[-min(n, 252):])

    stage2 = bool(
        c150 and c200 and c50 and c200_prev and last_c > c150 and last_c > c200
        and c150 > c200 and c200 > c200_prev and last_c > c50
        and last_c >= hi52 * 0.75 and last_c >= lo52 * 1.30
    )

    base_start = max(0, n - 130)
    swings = find_swings(ohlc[base_start:], 0.025)
    waves = []
    for i in range(len(swings) - 1):
        ai, at, ap = swings[i]
        bi, bt, bp = swings[i + 1]
        if at == "H" and bt == "L" and ap > 0:
            depth = (ap - bp) / ap * 100.0
            if depth >= 2.0:
                waves.append({"hIdx": base_start + ai, "hPrice": ap, "lIdx": base_start + bi, "lPrice": bp, "depth": round(depth, 1)})

    best_seq = []
    for s in range(len(waves)):
        seq = [waves[s]]
        for k in range(s + 1, len(waves)):
            prev_w, cur_w = seq[-1], waves[k]
            if cur_w["depth"] <= prev_w["depth"] * params["decayRatio"] and cur_w["lPrice"] >= prev_w["lPrice"] * 0.985:
                seq.append(cur_w)
        if len(seq) >= 2 and (len(seq) > len(best_seq) or (len(seq) == len(best_seq) and seq[-1]["lIdx"] > best_seq[-1]["lIdx"])):
            best_seq = seq

    valid_seq = best_seq if (len(best_seq) >= 2 and (n - 1 - best_seq[-1]["lIdx"]) <= 30) else []
    days_span = (n - 1 - valid_seq[0]["hIdx"]) if valid_seq else 0
    first_depth = valid_seq[0]["depth"] if valid_seq else None
    final_depth = valid_seq[-1]["depth"] if valid_seq else None
    pivot = max(valid_seq[-1]["hPrice"], valid_seq[-2]["hPrice"]) if len(valid_seq) >= 2 else None
    last_trough = valid_seq[-1]["lPrice"] if valid_seq else None

    avg_vol50 = vma50[-1] or (sum(vols[-min(n, 20):]) / max(1, min(n, 20)))
    vol_ratio = (vols[-1] / avg_vol50) if avg_vol50 > 0 else 1.0
    rec_slice = vols[-5:-1] if n >= 6 else vols[-1:]
    dry_up_ratio = ((sum(rec_slice) / max(1, len(rec_slice))) / avg_vol50) if avg_vol50 > 0 else 1.0
    cur_dry_ratio = ((sum(vols[-4:]) / max(1, len(vols[-4:]))) / avg_vol50) if avg_vol50 > 0 else 1.0

    tight = final_depth is not None and final_depth <= params["maxFinal"]
    span_ok = days_span >= params["minDays"]
    higher_lows = len(valid_seq) >= 2 and all(valid_seq[i]["lPrice"] >= valid_seq[i - 1]["lPrice"] * 0.985 for i in range(1, len(valid_seq)))
    t1_ok = first_depth is not None and first_depth <= params["maxT1Depth"]
    waves_ok = 2 <= len(valid_seq) <= params["maxWaves"]
    ext_pct = ((last_c / pivot - 1.0) * 100.0) if (pivot and pivot > 0) else 0.0

    bar_rng = last_bar["high"] - last_bar["low"]
    close_pos = ((last_c - last_bar["low"]) / bar_rng) if bar_rng > 1e-9 else 1.0
    strong_close_ok = bool(last_c > last_bar["open"] and close_pos >= params["minClosePos"])

    stop_loss = None
    if pivot is not None:
        fixed_stop = pivot * (1.0 - params["stopPct"] / 100.0)
        stop_loss = max(last_trough * 0.992, fixed_stop) if last_trough else fixed_stop

    base_v1 = stage2 and len(valid_seq) >= 2 and tight and span_ok and higher_lows
    base_v2 = base_v1 and waves_ok and t1_ok
    base_v3 = base_v2 and (rs_rank >= params["minRsRank"])

    st_v1 = "breakout" if (base_v1 and pivot and last_c >= pivot and vol_ratio >= 1.3) else ("watch" if (base_v1 and pivot and -6.0 <= ext_pct < 2.0) else "none")
    st_v2 = "breakout" if (base_v2 and pivot and last_c >= pivot and ext_pct <= params["maxExtPct"] and vol_ratio >= params["volMult"] and strong_close_ok) else ("watch" if (base_v2 and pivot and -6.0 <= ext_pct < 2.0) else "none")
    st_v3 = "breakout" if (base_v3 and pivot and last_c >= pivot and ext_pct <= params["maxExtPct"] and vol_ratio >= params["volMult"] and strong_close_ok and dry_up_ratio <= params["maxDryUpRatio"]) else ("watch" if (base_v3 and pivot and -6.0 <= ext_pct < 2.0 and cur_dry_ratio <= 0.95) else "none")

    return {
        "status": st_v3, "v2": st_v2, "v1": st_v1, "stage2": stage2,
        "contractions": [f"-{w['depth']:.1f}%" for w in valid_seq],
        "pivot": round(pivot, 2) if pivot is not None else None,
        "stopLoss": round(stop_loss, 2) if stop_loss is not None else None,
        "volRatio": round(vol_ratio, 2), "dryUpRatio": round(dry_up_ratio, 2),
        "daysSpan": int(days_span), "extPct": round(ext_pct, 2),
    }


def compute_ibd_rs_ranks(bars_map: Dict[str, List[dict]]) -> Dict[str, int]:
    scores: List[Tuple[float, str]] = []
    for sym, bars in bars_map.items():
        n = len(bars)
        if n < 65 or bars[-1]["close"] <= 0:
            continue
        c = bars[-1]["close"]
        w_sum, r_sum = 0.0, 0.0
        for lb, w in ((63, 0.40), (126, 0.20), (189, 0.20), (252, 0.20)):
            if n > lb and bars[-1 - lb]["close"] > 0:
                r_sum += (c / bars[-1 - lb]["close"] - 1.0) * w
                w_sum += w
        if w_sum > 0:
            scores.append((r_sum / w_sum, sym))
    scores.sort(key=lambda x: x[0])
    denom = max(1, len(scores) - 1)
    return {sym: 1 + int(round(idx / denom * 98.0)) for idx, (_, sym) in enumerate(scores)}


def build_stock_record(
    code: str, name: str, market_tag: str, bars: List[dict], rs_rank: int,
    category: str = "stock", chips: Optional[dict] = None,
    intra_prev: Optional[float] = None, intra_pts: Optional[List[float]] = None,
    keep_ohlc_bars: int = 120, raw_sector: str = "",
) -> dict:
    n = len(bars)
    closes, highs, lows, vols = [b["close"] for b in bars], [b["high"] for b in bars], [b["low"] for b in bars], [b["volume"] for b in bars]
    ma5, ma10, ma20, ma60 = calc_sma(closes, 5), calc_sma(closes, 10), calc_sma(closes, 20), calc_sma(closes, 60)
    vma20, vma50 = calc_sma(vols, 20), calc_sma(vols, 50)

    last = bars[-1]
    prev_c = bars[-2]["close"] if n >= 2 else last["close"]
    chg_amt = round(last["close"] - prev_c, 2)
    chg_pct = round((last["close"] / prev_c - 1.0) * 100.0, 2) if prev_c > 0 else 0.0

    ma5_streak = 0
    for idx in range(n - 1, 5, -1):
        if ma5[idx] and ma5[idx - 1] and closes[idx] >= ma5[idx] and ma5[idx] >= ma5[idx - 1]:
            ma5_streak += 1
        else:
            break
    bias5 = round((last["close"] / ma5[-1] - 1.0) * 100.0, 2) if ma5[-1] else 0.0
    bias20 = round((last["close"] / ma20[-1] - 1.0) * 100.0, 2) if ma20[-1] else 0.0

    v20_ref = vma20[-1] or 1.0
    accum_days = sum(1 for b in bars[max(0, n - 5):] if b["close"] > b["open"] and b["volume"] >= v20_ref * 0.9)

    warnings: List[str] = []
    if ma20[-1] and last["close"] < ma20[-1]:
        warnings.append("剛破月線(20MA)" if (n >= 2 and ma20[-2] and bars[-2]["close"] >= ma20[-2]) else "月線之下")
    if ma60[-1] and last["close"] < ma60[-1]:
        warnings.append("季線之下(轉空)")
    if ma20[-1] and ma60[-1] and ma20[-1] < ma60[-1] and last["close"] < ma20[-1]:
        warnings.append("均線空頭排列")
    if chg_pct <= -3.5 and (last["volume"] / v20_ref) >= 1.8 and last["close"] < last["open"]:
        warnings.append("爆量長黑")

    trend_alert = "bear" if (("季線之下(轉空)" in warnings and "月線之下" in warnings) or "爆量長黑" in warnings) else ("weak" if ("剛破月線(20MA)" in warnings or "月線之下" in warnings) else "ok")

    ema12, ema26 = calc_ema(closes, 12), calc_ema(closes, 26)
    dif = [a - b for a, b in zip(ema12, ema26)]
    dea = calc_ema(dif, 9)
    macd_hist = round((dif[-1] - dea[-1]) * 2.0, 2) if dif else 0.0

    k_val, d_val = 50.0, 50.0
    for idx in range(max(0, n - 60), n):
        w_lo = max(0, idx - 8)
        hi9, lo9 = max(highs[w_lo:idx + 1]), min(lows[w_lo:idx + 1])
        rsv = ((closes[idx] - lo9) / (hi9 - lo9) * 100.0) if (hi9 - lo9) > 1e-9 else 50.0
        k_val = (2.0 / 3.0) * k_val + (1.0 / 3.0) * rsv
        d_val = (2.0 / 3.0) * d_val + (1.0 / 3.0) * k_val
    j_val = 3.0 * k_val - 2.0 * d_val

    is_etf = category in ("etf", "active_etf", "future")
    vcp = analyze_vcp_multi(bars, rs_rank) if not is_etf else {
        "status": "none", "v2": "none", "v1": "none", "stage2": False,
        "contractions": [], "pivot": None, "stopLoss": None,
        "volRatio": round((last["volume"] / (vma50[-1] or 1.0)), 2),
        "dryUpRatio": 1.0, "daysSpan": 0, "extPct": 0.0,
    }

    oil_group = ""
    if market_tag in ("TWSE", "TPEx"):
        turnover = round(last["close"] * last["volume"] * 1000.0 / 1e8, 2)
        tag_label = "主動ETF" if category == "active_etf" else ("石油ETF" if code in ("00642U", "00715L") else ("指數ETF" if category == "etf" else TW_INDUSTRY_MAP.get(code, raw_sector.replace("業", "") if raw_sector else market_tag)))
        sector_label = map_tw_sector(raw_sector, tag_label, category)
        if code in ("00642U", "00715L"):
            oil_group = "etf"
        elif code in TW_OIL_STOCKS or any(k in raw_sector for k in ("油電燃氣", "塑膠")):
            oil_group = "tw"
    else:
        turnover = round(last["close"] * last["volume"] / 1e6, 2)
        sec_raw = (chips or {}).get("sector") or raw_sector or ""
        if category == "future":
            tag_label = US_TAG_OVERRIDES.get(code, "能源期貨")
            sector_label = "原油期貨"
            oil_group = "future"
        elif code in US_OIL_ETFS_SET:
            tag_label = US_TAG_OVERRIDES.get(code, "石油ETF")
            sector_label = "美股ETF"
            oil_group = "etf"
        else:
            tag_label = "美股ETF" if is_etf else US_TAG_OVERRIDES.get(code, US_GICS_ZH.get(sec_raw, "美股"))
            sector_label = map_us_sector(code, sec_raw, category)
            if code in US_OIL_STOCKS_SET or sec_raw == "Energy":
                oil_group = "us"

    active_tags = [etf_c for etf_c, members in ACTIVE_ETF_CORE_HOLDINGS.items() if code in members]
    ohlc_compact = [[b["date"], b["open"], b["high"], b["low"], b["close"], b["volume"]] for b in bars[-keep_ohlc_bars:]]
    intra_ref = intra_prev if intra_prev is not None else prev_c
    intra_arr = intra_pts if (intra_pts and len(intra_pts) >= 3) else ([last["open"], last["low"], last["high"], last["close"]] if last["close"] >= last["open"] else [last["open"], last["high"], last["low"], last["close"]])

    return {
        "code": code, "name": name, "market": market_tag, "category": category, "tag": tag_label, "sector": sector_label,
        "isEtf": is_etf, "oilGroup": oil_group, "in0050": code in TW_0050_CONSTITUENTS, "activeTags": active_tags,
        "date": last["date"], "price": last["close"], "prevClose": round(intra_ref, 2),
        "chgAmt": chg_amt, "chgPct": chg_pct, "vol": int(last["volume"]),
        "volRatio": vcp["volRatio"], "turnover": turnover, "rs": int(rs_rank),
        "ma5": round(ma5[-1], 2) if ma5[-1] else None, "ma10": round(ma10[-1], 2) if ma10[-1] else None,
        "ma20": round(ma20[-1], 2) if ma20[-1] else None, "ma60": round(ma60[-1], 2) if ma60[-1] else None,
        "ma5Streak": ma5_streak, "bias5": bias5, "bias20": bias20, "accumDays": accum_days,
        "macdHist": macd_hist, "kdj": [round(k_val, 1), round(d_val, 1), round(j_val, 1)],
        "trendAlert": trend_alert, "warnings": warnings, "vcp": vcp,
        "chips": chips or {}, "intra": intra_arr, "ohlc": ohlc_compact,
    }


def build_index_regime(client: YahooClient, symbol: str, label: str) -> dict:
    bars = client.fetch_chart_2y(symbol, divide_lots=False)
    if len(bars) < 25:
        return {"symbol": symbol, "label": label, "bull": True, "close": None, "chgPct": 0.0, "ma20": None, "ma50": None, "date": ""}
    closes = [b["close"] for b in bars]
    ma20, ma50 = calc_sma(closes, 20)[-1], calc_sma(closes, 50)[-1]
    c, prev = closes[-1], (closes[-2] if len(closes) >= 2 else closes[-1])
    return {
        "symbol": symbol, "label": label, "date": bars[-1]["date"],
        "close": round(c, 2), "chgPct": round((c / prev - 1.0) * 100.0, 2) if prev > 0 else 0.0,
        "ma20": round(ma20, 2) if ma20 else None, "ma50": round(ma50, 2) if ma50 else None,
        "bull": bool(ma20 and c >= ma20),
    }


def load_tw_universe(session: requests.Session) -> List[Tuple[str, str, str, str, str]]:
    uni: Dict[str, List[str]] = {}  # code -> [name, market, category, raw_industry]
    for code, nm in TW_INDEX_ETFS.items():
        uni[code] = [nm, "TWSE", "etf", ""]
    for code, nm in TW_ACTIVE_ETFS.items():
        uni[code] = [nm, "TWSE", "active_etf", ""]
    try:
        r = session.get(TWSE_DAY_ALL_URL, timeout=20)
        if r.status_code == 200:
            for row in r.json():
                c, nm = str(row.get("Code", "")).strip(), str(row.get("Name", "")).strip()
                if re.fullmatch(r"00\d{3}A", c):
                    uni[c] = [nm or c, "TWSE", "active_etf", ""]
                elif re.fullmatch(r"[1-9]\d{3}", c):
                    uni[c] = [nm or c, "TWSE", "stock", ""]
    except Exception as exc:
        print(f"[WARN] TWSE 清單抓取失敗：{exc}")
    try:
        r = session.get(FINMIND_API, params={"dataset": "TaiwanStockInfo"}, timeout=20)
        if r.status_code == 200:
            for row in (r.json().get("data") or []):
                c = str(row.get("stock_id", "")).strip()
                t = str(row.get("type", "")).strip().lower()
                nm = str(row.get("stock_name") or c).strip()
                ind = str(row.get("industry_category") or "").strip()
                if re.fullmatch(r"00\d{3}A", c):
                    if c not in uni:
                        uni[c] = [nm, "TPEx" if t == "tpex" else "TWSE", "active_etf", ind]
                elif re.fullmatch(r"[1-9]\d{3}", c) and t in ("twse", "tpex"):
                    if c in uni:
                        if ind:
                            uni[c][3] = ind
                    else:
                        uni[c] = [nm, "TPEx" if t == "tpex" else "TWSE", "stock", ind]
    except Exception as exc:
        print(f"[WARN] FinMind 清單抓取失敗：{exc}")
    return [(c, v[0], v[1], v[2], v[3]) for c, v in sorted(uni.items())]


def fetch_tw_chips(session: requests.Session) -> Dict[str, dict]:
    chips: Dict[str, dict] = {}
    try:
        r = session.get(TWSE_MARGIN_URL, timeout=20)
        if r.status_code == 200:
            for row in r.json():
                c = str(row.get("股票代號", "")).strip()
                if not c:
                    continue
                def to_int(k: str) -> int:
                    try:
                        return int(float(str(row.get(k, "0")).replace(",", "").strip()))
                    except Exception:
                        return 0
                m_bal, m_prev = to_int("融資今日餘額"), to_int("融資前日餘額")
                s_bal, s_prev = to_int("融券今日餘額"), to_int("融券前日餘額")
                chips[c] = {
                    "marginBal": m_bal, "marginChg": m_bal - m_prev,
                    "shortBal": s_bal, "shortChg": s_bal - s_prev,
                    "shortMarginRatio": round(s_bal / m_bal * 100.0, 1) if m_bal > 0 else 0.0,
                }
    except Exception as exc:
        print(f"[WARN] TWSE 融資融券抓取失敗：{exc}")

    daily_inst: List[Dict[str, Tuple[int, int, int, int]]] = []
    cur_dt = datetime.now(TZ_TW)
    for offset in range(18):
        if len(daily_inst) >= 10:
            break
        d_str = (cur_dt - timedelta(days=offset)).strftime("%Y%m%d")
        try:
            r = session.get(f"{TWSE_T86_URL}&date={d_str}", timeout=15)
            if r.status_code != 200:
                continue
            rows = (r.json().get("data") or [])
            if not rows:
                continue
            day_map: Dict[str, Tuple[int, int, int, int]] = {}
            for row in rows:
                c = str(row[0]).strip()
                if not c:
                    continue
                def p_int(idx: int) -> int:
                    try:
                        return int(round(float(str(row[idx]).replace(",", "").strip()) / 1000.0))
                    except Exception:
                        return 0
                f_net, t_net, d_net = p_int(4), p_int(10), p_int(11)
                day_map[c] = (f_net, t_net, d_net, p_int(18) if len(row) > 18 else (f_net + t_net + d_net))
            if day_map:
                daily_inst.append(day_map)
            time.sleep(0.22)
        except Exception:
            continue

    if daily_inst:
        latest_day = daily_inst[0]
        for c, (f_net, t_net, d_net, tot_net) in latest_day.items():
            f_streak = 0
            for dm in daily_inst:
                if dm.get(c, (0, 0, 0, 0))[0] > 0:
                    f_streak += 1
                else:
                    break
            t_streak = 0
            for dm in daily_inst:
                if dm.get(c, (0, 0, 0, 0))[1] > 0:
                    t_streak += 1
                else:
                    break
            chips.setdefault(c, {}).update({
                "foreignNet": f_net, "trustNet": t_net, "dealerNet": d_net, "totalInstNet": tot_net,
                "foreignStreak": f_streak, "trustStreak": t_streak,
            })
        print(f"[TW] 成功取得最近 {len(daily_inst)} 日三大法人資料")
    return chips


def run_tw_daily(client: YahooClient, limit: int = 0, workers: int = 12):
    print("[TW] 抓取台股大盤多空燈號與全市場清單...")
    regime = {
        "primary": build_index_regime(client, "^TWII", "台股加權指數"),
        "indices": [
            build_index_regime(client, "^TWII", "加權指數"),
            build_index_regime(client, "0050.TW", "0050 元大台灣50"),
        ],
    }
    chips_map = fetch_tw_chips(client.std_session)
    universe = load_tw_universe(client.std_session)
    if limit > 0:
        universe = universe[:limit]
    print(f"[TW] 開始抓取 {len(universe)} 檔台股日 K...")

    bars_map: Dict[str, List[dict]] = {}
    ysym_map: Dict[str, str] = {}
    meta_map: Dict[str, Tuple[str, str, str, str]] = {}

    def worker(item: Tuple[str, str, str, str, str]):
        code, name, mkt, cat, ind = item
        sufs = [".TWO", ".TW"] if mkt == "TPEx" else [".TW", ".TWO"]
        for s in sufs:
            ysym = f"{code}{s}"
            bs = client.fetch_chart_2y(ysym, divide_lots=True)
            if len(bs) >= 15:
                return code, name, mkt, cat, ind, ysym, bs
        return code, name, mkt, cat, ind, "", []

    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(worker, it) for it in universe]
        done = 0
        for fut in as_completed(futs):
            code, name, mkt, cat, ind, ysym, bs = fut.result()
            if bs:
                bars_map[code] = bs
                ysym_map[code] = ysym
                meta_map[code] = (name, mkt, cat, ind)
            done += 1
            if done % 250 == 0 or done == len(universe):
                print(f"[TW] 日K進度 {done}/{len(universe)} (成功={len(bars_map)})")

    turn_rank = sorted(bars_map.keys(), key=lambda c: bars_map[c][-1]["close"] * bars_map[c][-1]["volume"], reverse=True)
    hot_tw = set(TW_0050_CONSTITUENTS) | set(TW_INDEX_ETFS.keys()) | set(TW_ACTIVE_ETFS.keys()) | set(TW_OIL_STOCKS) | set(turn_rank[:200])
    for members in ACTIVE_ETF_CORE_HOLDINGS.values():
        hot_tw |= set(members)
    hot_list = [c for c in hot_tw if c in ysym_map]
    print(f"[TW] 抓取 {len(hot_list)} 檔重點／熱門台股當日 15 分鐘走勢...")

    intra_map: Dict[str, Tuple[Optional[float], List[float]]] = {}
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(client.fetch_intraday_spark, ysym_map[c]): c for c in hot_list}
        for fut in as_completed(futs):
            intra_map[futs[fut]] = fut.result()

    rs_ranks = compute_ibd_rs_ranks(bars_map)
    stocks_out: Dict[str, dict] = {}
    for code, bs in bars_map.items():
        name, mkt, cat, ind = meta_map[code]
        prev_i, pts_i = intra_map.get(code, (None, []))
        rec = build_stock_record(
            code, name, mkt, bs, rs_rank=rs_ranks.get(code, 50), category=cat,
            chips=chips_map.get(code, {}), intra_prev=prev_i, intra_pts=pts_i, keep_ohlc_bars=120, raw_sector=ind,
        )
        if cat == "stock" and rec["vcp"]["v1"] == "none" and not rec["in0050"] and not rec["activeTags"] and rec["ma5Streak"] < 3 and rec["turnover"] < 3.0:
            rec["ohlc"] = rec["ohlc"][-65:]
        stocks_out[code] = rec

    payload = {
        "version": "8.7", "market": "TW",
        "updatedAt": datetime.now(TZ_TW).strftime("%Y-%m-%d %H:%M:%S CST"),
        "tradeDate": regime["primary"].get("date") or datetime.now(TZ_TW).strftime("%Y-%m-%d"),
        "regime": regime, "activeCoreHoldings": ACTIVE_ETF_CORE_HOLDINGS,
        "count": len(stocks_out), "stocks": stocks_out,
    }
    safe_write_json(OUT_TW_DATA, payload, len(stocks_out), min_count=30)


def load_us_universe(session: requests.Session) -> List[Tuple[str, str, str, str, str]]:
    uni: Dict[str, Tuple[str, str, str, str]] = {}  # sym -> (name, market, category, gics_sector)
    for sym, nm in US_OIL_FUTURES.items():
        uni[sym] = (nm, "FUT", "future", "Energy")
    for sym, nm in US_CORE_ETFS.items():
        uni[sym] = (nm, "LSE" if sym.endswith(".L") else "US", "etf", "")
    try:
        r = session.get(SP500_CSV_URL, timeout=20)
        if r.status_code == 200:
            for row in csv.DictReader(io.StringIO(r.text)):
                sym = (row.get("Symbol") or "").strip().replace(".", "-")
                nm = (row.get("Security") or sym).strip()
                gics = (row.get("GICS Sector") or "").strip()
                if sym:
                    uni.setdefault(sym, (US_ZH_NAMES.get(sym, nm), "US", "stock", gics))
    except Exception as exc:
        print(f"[WARN] S&P 500 CSV 抓取失敗：{exc}")
    for sym in US_EXTRA_TICKERS:
        uni.setdefault(sym, (US_ZH_NAMES.get(sym, sym), "US", "stock", ""))
    for sym, nm in US_ZH_NAMES.items():
        uni.setdefault(sym, (nm, "US", "stock", ""))
    return [(s, v[0], v[1], v[2], v[3]) for s, v in sorted(uni.items())]


def run_us_daily(client: YahooClient, limit: int = 0, workers: int = 10):
    print("[US] 抓取美股三大指數與個股日 K ＋ 籌碼估值...")
    sp_reg = build_index_regime(client, "^GSPC", "S&P 500")
    ixic_reg = build_index_regime(client, "^IXIC", "那斯達克")
    sox_reg = build_index_regime(client, "^SOX", "費城半導體")
    regime = {"primary": sp_reg, "indices": [sp_reg, ixic_reg, sox_reg]}

    client.ensure_crumb()
    universe = load_us_universe(client.std_session)
    if limit > 0:
        universe = universe[:limit]

    bars_map: Dict[str, List[dict]] = {}
    meta_map: Dict[str, Tuple[str, str, str, str]] = {}
    chips_map: Dict[str, dict] = {}

    def worker(item: Tuple[str, str, str, str, str]):
        sym, name, mkt, cat, gics = item
        bs = client.fetch_chart_2y(sym, divide_lots=False)
        if len(bs) < 20:
            return sym, name, mkt, cat, gics, [], {}
        chip = {} if cat in ("etf", "future") else client.fetch_us_quote_summary(sym)
        return sym, name, mkt, cat, gics, bs, chip

    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(worker, it) for it in universe]
        done = 0
        for fut in as_completed(futs):
            sym, name, mkt, cat, gics, bs, chip = fut.result()
            if bs:
                bars_map[sym] = bs
                meta_map[sym] = (name, mkt, cat, gics)
                if chip:
                    chips_map[sym] = chip
            done += 1
            if done % 100 == 0 or done == len(universe):
                print(f"[US] 進度 {done}/{len(universe)} (成功={len(bars_map)}, 含估值={len(chips_map)})")

    turn_rank = sorted(bars_map.keys(), key=lambda s: bars_map[s][-1]["close"] * bars_map[s][-1]["volume"], reverse=True)
    hot_us = set(US_OIL_FUTURES.keys()) | set(US_CORE_ETFS.keys()) | set(US_OIL_STOCKS_SET) | set(US_ZH_NAMES.keys()) | set(turn_rank[:200])
    hot_list = [s for s in hot_us if s in bars_map]
    print(f"[US] 抓取 {len(hot_list)} 檔熱門美股當日 15 分鐘走勢...")

    intra_map: Dict[str, Tuple[Optional[float], List[float]]] = {}
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(client.fetch_intraday_spark, s): s for s in hot_list}
        for fut in as_completed(futs):
            intra_map[futs[fut]] = fut.result()

    rs_ranks = compute_ibd_rs_ranks(bars_map)
    stocks_out: Dict[str, dict] = {}
    for sym, bs in bars_map.items():
        name, mkt, cat, gics = meta_map[sym]
        prev_i, pts_i = intra_map.get(sym, (None, []))
        stocks_out[sym] = build_stock_record(
            sym, name, mkt, bs, rs_rank=rs_ranks.get(sym, 50), category=cat,
            chips=chips_map.get(sym, {}), intra_prev=prev_i, intra_pts=pts_i, keep_ohlc_bars=120, raw_sector=gics,
        )

    payload = {
        "version": "8.7", "market": "US",
        "updatedAt": datetime.now(TZ_TW).strftime("%Y-%m-%d %H:%M:%S CST"),
        "tradeDate": sp_reg.get("date") or datetime.now(TZ_TW).strftime("%Y-%m-%d"),
        "regime": regime, "count": len(stocks_out), "stocks": stocks_out,
    }
    safe_write_json(OUT_US_DATA, payload, len(stocks_out), min_count=30)


def run_financials(client: YahooClient, market: str = "both", limit: int = 0, workers: int = 8):
    # ---------------- 1. 台股財報（FinMind 20季主力 + MOPS 月營收 + yfinance 備援） ----------------
    if market in ("both", "tw") and OUT_TW_DATA.exists():
        tw_mrev_map = fetch_tw_mops_monthly_rev_5y()
        tw_json = json.loads(OUT_TW_DATA.read_text(encoding="utf-8"))

        # 載入既有有效財報做增量保留（只保留有真實數值的紀錄）
        tw_fin_out: Dict[str, dict] = {}
        if OUT_TW_FIN.exists():
            try:
                old_fin = json.loads(OUT_TW_FIN.read_text(encoding="utf-8")).get("financials") or {}
                for k, v in old_fin.items():
                    if has_valid_fin_numbers(v):
                        tw_fin_out[k] = v
            except Exception:
                pass

        # 優先順序：0050 50檔 > 主動ETF持股 > 成交額高到低
        active_members = set()
        for arr in ACTIVE_ETF_CORE_HOLDINGS.values():
            active_members |= set(arr)

        tw_items = []
        for code, st in (tw_json.get("stocks") or {}).items():
            if st.get("isEtf"):
                continue
            prio = 0 if code in TW_0050_CONSTITUENTS else (1 if code in active_members else 2)
            ysym = f"{code}.TWO" if st.get("market") == "TPEx" else f"{code}.TW"
            tw_items.append((prio, -float(st.get("turnover") or 0), code, ysym))
        tw_items.sort()
        if limit > 0:
            tw_items = tw_items[:limit]

        # 步驟 A：用 FinMind 抓前段核心股完整 20 季財報（避開 300 req/hr 免費上限）
        fm = FinMindClient()
        has_mops = len(tw_mrev_map) > 500
        fm_budget = 240 if (has_mops or fm.token) else 125
        today_str = datetime.now(TZ_TW).strftime("%Y-%m-%d")
        fm_hits = 0

        print(f"[FIN-TW] Step A: FinMind 抓取核心台股完整 20 季財報（本次配額 {fm_budget} 檔，7天冷卻跳過，MOPS月營收={'已取得' if has_mops else '由FinMind補抓'}）...")
        fm_tried = 0
        def _fm_sort_key(item):
            prio, neg_turn, code, _ = item
            ex = tw_fin_out.get(code) or {}
            # 只承認 FinMind 的 finDate；尚未升級成 FinMind 的熱門股永遠視為 "" 優先依成交額補齊
            fm_date = str(ex.get("finDate") or "") if (ex.get("source") == "FinMind" and len(ex.get("quarterly") or []) >= 12) else ""
            return (prio > 1, fm_date, neg_turn)

        fm_order = sorted(tw_items, key=_fm_sort_key)
        for _, _, code, _ in fm_order:
            if fm.rate_limited or fm_tried >= fm_budget:
                break
            ex_rec = tw_fin_out.get(code)
            # 若已有 7 天內更新過的 FinMind 20 季資料則跳過，把 100% 配額留給還沒建檔／過期的股票
            if ex_rec and ex_rec.get("source") == "FinMind" and len(ex_rec.get("quarterly") or []) >= 12 and is_fin_fresh(ex_rec, 7):
                continue
            fm_tried += 1
            res = fm.fetch_tw_financials(code, need_monthly=(code not in tw_mrev_map))
            if has_valid_fin_numbers(res):
                if code in tw_mrev_map:
                    res["cumRev"] = tw_mrev_map[code]
                    res["cumType"] = "monthly"
                tw_fin_out[code] = res
                fm_hits += 1
            if fm_tried % 40 == 0:
                print(f"[FIN-TW-FinMind] 已處理 {fm_tried}/{fm_budget} (成功={fm_hits})")
        print(f"[FIN-TW-FinMind] 完成：本次新增/更新 {fm_hits} 檔 20 季台股財報")

        # 步驟 B：尚未有 7 天內有效財報的熱門台股（前 550 檔），交給 yfinance 補齊季報
        yh_targets = [
            (code, ysym) for _, _, code, ysym in tw_items[:550]
            if (tw_fin_out.get(code) or {}).get("source") != "FinMind"
            and not (has_valid_fin_numbers(tw_fin_out.get(code)) and is_fin_fresh(tw_fin_out.get(code), 7))
        ]
        yh_hits = 0
        if yh_targets and HAS_YF:
            print(f"[FIN-TW] Step B: yfinance 補齊其餘 {len(yh_targets)} 檔熱門台股季報...")
            with ThreadPoolExecutor(max_workers=min(6, workers)) as ex:
                futs = {ex.submit(fetch_financials_via_yfinance, ysym): code for code, ysym in yh_targets}
                done = 0
                for fut in as_completed(futs):
                    code = futs[fut]
                    res = fut.result()
                    if has_valid_fin_numbers(res):
                        if code in tw_mrev_map:
                            res["cumRev"] = tw_mrev_map[code]
                            res["cumType"] = "monthly"
                        res["finDate"] = today_str
                        tw_fin_out[code] = res
                        yh_hits += 1
                    done += 1
                    if done % 150 == 0 or done == len(yh_targets):
                        print(f"[FIN-TW-YF] 進度 {done}/{len(yh_targets)} (成功={yh_hits})")

        # 補上 MOPS 月累積營收給所有其他個股
        for code, m_cum in tw_mrev_map.items():
            if code in tw_fin_out:
                tw_fin_out[code]["cumRev"] = m_cum
                tw_fin_out[code]["cumType"] = "monthly"
            elif code in (tw_json.get("stocks") or {}):
                tw_fin_out[code] = {"annual": [], "quarterly": [], "cumRev": m_cum, "cumType": "monthly", "source": "MOPS"}

        safe_write_json(OUT_TW_FIN, {
            "version": "8.7", "market": "TW",
            "updatedAt": datetime.now(TZ_TW).strftime("%Y-%m-%d %H:%M:%S CST"),
            "count": len(tw_fin_out), "financials": tw_fin_out,
        }, len(tw_fin_out), min_count=20)

    # ---------------- 2. 美股財報（官方 SEC EDGAR 20 季主力 ＋ yfinance 外國 ADR 備援） ----------------
    if market in ("both", "us") and OUT_US_DATA.exists():
        sec = SECClient()
        sec.load_cik_map()
        us_json = json.loads(OUT_US_DATA.read_text(encoding="utf-8"))
        us_items = [
            (sym, float(st.get("turnover") or 0))
            for sym, st in (us_json.get("stocks") or {}).items() if not st.get("isEtf")
        ]
        us_items.sort(key=lambda x: -x[1])
        if limit > 0:
            us_items = us_items[:limit]

        old_us: Dict[str, dict] = {}
        if OUT_US_FIN.exists():
            try:
                old_us = json.loads(OUT_US_FIN.read_text(encoding="utf-8")).get("financials") or {}
            except Exception:
                pass
        today = datetime.now(TZ_TW).strftime("%Y-%m-%d")

        print(f"[FIN-US] 抓取 {len(us_items)} 檔美股近 5 年（20 季）財報（SEC EDGAR 官方主力＋yfinance 備援）...")
        us_fin_out: Dict[str, dict] = {}
        sec_hits, yh_hits = 0, 0

        def worker_us_fin(sym: str):
            old = old_us.get(sym)
            # 已有 7 天內有效 8 季以上美股財報則沿用，節省每日排程時間並避免被限流
            if has_valid_fin_numbers(old) and len(old.get("quarterly") or []) >= 8 and is_fin_fresh(old, 7):
                return sym, old, old.get("source") or "SEC"
            res = sec.fetch_us_financials(sym)
            if has_valid_fin_numbers(res) and len(res.get("quarterly") or []) >= 4:
                res["finDate"] = today
                return sym, res, "SEC"
            res2 = fetch_financials_via_yfinance(sym)
            if has_valid_fin_numbers(res2):
                res2["finDate"] = today
                return sym, res2, "Yahoo"
            if has_valid_fin_numbers(res):
                res["finDate"] = today
                return sym, res, "SEC"
            if has_valid_fin_numbers(old):
                return sym, old, old.get("source") or "SEC"
            return sym, {}, ""

        with ThreadPoolExecutor(max_workers=6) as ex:
            futs = [ex.submit(worker_us_fin, sym) for sym, _ in us_items]
            done = 0
            for fut in as_completed(futs):
                sym, res, src_lbl = fut.result()
                if res:
                    res.setdefault("finDate", today)  # 沿用舊資料時保留原日期
                    us_fin_out[sym] = res
                    if src_lbl == "SEC":
                        sec_hits += 1
                    else:
                        yh_hits += 1
                done += 1
                if done % 100 == 0 or done == len(us_items):
                    print(f"[FIN-US] 進度 {done}/{len(us_items)} (成功={len(us_fin_out)} | SEC={sec_hits} Yahoo={yh_hits})")

        safe_write_json(OUT_US_FIN, {
            "version": "8.7", "market": "US",
            "updatedAt": datetime.now(TZ_TW).strftime("%Y-%m-%d %H:%M:%S CST"),
            "count": len(us_fin_out), "financials": us_fin_out,
        }, len(us_fin_out), min_count=20)



def run_crypto_daily(client: YahooClient):
    """抓取主流加密貨幣 24H 行情與近期走勢作為 crypto_data.json 離線保底（前端開啟時會再即時直連 Binance/CoinGecko）。"""
    print("[CRYPTO] 抓取 26 檔主流加密貨幣即時行情與走勢保底...")
    coins_out: Dict[str, dict] = {}
    bn_map: Dict[str, dict] = {}
    try:
        syms = json.dumps([pair for _, _, _, pair, _ in CRYPTO_UNIVERSE], separators=(",", ":"))
        r = client.std_session.get(BINANCE_TICKER_URL, params={"symbols": syms}, timeout=15)
        if r.status_code == 200:
            for row in r.json():
                if isinstance(row, dict) and row.get("symbol"):
                    bn_map[row["symbol"]] = row
            print(f"[CRYPTO] Binance 批次行情成功（{len(bn_map)} 檔）")
    except Exception as exc:
        print(f"[WARN] Binance 批次行情抓取失敗（改用 Yahoo 備援）：{exc}")

    def fetch_coin(item: Tuple[str, str, str, str, str]):
        code, name, grp, bn_pair, yf_sym = item
        if bn_pair in bn_map:
            row = bn_map[bn_pair]
            try:
                px = float(row.get("lastPrice") or 0)
                pct = round(float(row.get("priceChangePercent") or 0), 2)
                hi = float(row.get("highPrice") or px)
                lo = float(row.get("lowPrice") or px)
                qvol = float(row.get("quoteVolume") or 0)
                op = float(row.get("openPrice") or px)
                # 抓 24 根 1h K 作為走勢點位
                intra = [op, lo, hi, px] if px >= op else [op, hi, lo, px]
                try:
                    kr = client.std_session.get(BINANCE_KLINE_URL, params={"symbol": bn_pair, "interval": "1h", "limit": 24}, timeout=10)
                    if kr.status_code == 200:
                        k_pts = [float(k[4]) for k in kr.json() if len(k) > 4]
                        if len(k_pts) >= 4:
                            intra = k_pts
                except Exception:
                    pass
                return code, {
                    "code": code, "name": name, "group": grp, "pair": bn_pair,
                    "price": px, "prevClose": op, "chgPct": pct,
                    "high24h": hi, "low24h": lo,
                    "turnover": round(qvol / 1e6, 2),  # 百萬美元 (M$)
                    "intra": intra, "source": "Binance",
                }
            except Exception:
                pass

        # Yahoo Finance 備援
        bs = client.fetch_chart_2y(yf_sym, divide_lots=False)
        if len(bs) >= 2:
            last, prev = bs[-1], bs[-2]
            px, op = last["close"], prev["close"]
            pct = round((px / op - 1.0) * 100.0, 2) if op > 0 else 0.0
            qvol = px * last["volume"]
            _, pts_i = client.fetch_intraday_spark(yf_sym)
            intra = pts_i if len(pts_i) >= 3 else ([last["open"], last["low"], last["high"], px] if px >= last["open"] else [last["open"], last["high"], last["low"], px])
            return code, {
                "code": code, "name": name, "group": grp, "pair": bn_pair,
                "price": px, "prevClose": op, "chgPct": pct,
                "high24h": last["high"], "low24h": last["low"],
                "turnover": round(qvol / 1e6, 2),
                "intra": intra, "source": "Yahoo",
            }
        return code, None

    with ThreadPoolExecutor(max_workers=8) as ex:
        for fut in as_completed([ex.submit(fetch_coin, it) for it in CRYPTO_UNIVERSE]):
            code, rec = fut.result()
            if rec:
                coins_out[code] = rec

    payload = {
        "version": "8.7", "market": "CRYPTO",
        "updatedAt": datetime.now(TZ_TW).strftime("%Y-%m-%d %H:%M:%S CST"),
        "count": len(coins_out), "coins": coins_out,
    }
    safe_write_json(OUT_CRYPTO_DATA, payload, len(coins_out), min_count=5)


def start_local_server(port: int = 8000):
    with socketserver.TCPServer(("", port), http.server.SimpleHTTPRequestHandler) as httpd:
        url = f"http://localhost:{port}"
        print(f"\n[SERVE] TW-Alpha v8.7 本機看盤已啟動：{url}（按 Ctrl+C 關閉）\n")
        try:
            webbrowser.open(url)
        except Exception:
            pass
        try:
            httpd.serve_forever()
        except KeyboardInterrupt:
            print("\n[SERVE] 已關閉伺服器。")


def main():
    parser = argparse.ArgumentParser(description="TW-Alpha v8.7 台美股終端資料更新引擎")
    parser.add_argument("--mode", choices=["all", "tw", "us", "fin", "tw_fin", "us_fin", "crypto"], default="all")
    parser.add_argument("--limit", type=int, default=0)
    parser.add_argument("--workers", type=int, default=12)
    parser.add_argument("--serve", action="store_true")
    parser.add_argument("--only-serve", action="store_true")
    parser.add_argument("--port", type=int, default=8000)
    args = parser.parse_args()

    if args.only_serve:
        start_local_server(args.port)
        return

    client = YahooClient()
    t0 = time.time()
    if args.mode in ("all", "tw"):
        run_tw_daily(client, limit=args.limit, workers=args.workers)
    if args.mode in ("all", "us"):
        run_us_daily(client, limit=args.limit, workers=min(10, args.workers))
    if args.mode in ("all", "crypto", "us"):
        run_crypto_daily(client)
    if args.mode in ("all", "fin"):
        run_financials(client, market="both", limit=args.limit, workers=min(8, args.workers))
    elif args.mode == "tw_fin":
        run_financials(client, market="tw", limit=args.limit, workers=min(8, args.workers))
    elif args.mode == "us_fin":
        run_financials(client, market="us", limit=args.limit, workers=min(8, args.workers))

    append_github_summary()
    print(f"[ALL DONE] 總耗時 {time.time() - t0:.1f} 秒")
    if args.serve:
        start_local_server(args.port)


if __name__ == "__main__":
    main()
