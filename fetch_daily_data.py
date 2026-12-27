#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
TW-Alpha v8.3 台美股終端資料引擎 (fetch_daily_data.py)

v8.3 重大升級：
  1. 解決 GitHub Actions 美股財報抓取失敗問題（雙引擎架構）：
     - 主引擎：美國證管會官方 SEC EDGAR XBRL API (data.sec.gov/api/xbrl/companyfacts/)
       免金鑰、免 Crumb、雲端 IP 永不封鎖，完整取得近 5 年（20 季）營收、毛利率、營益率、淨利率、EPS、ROE
       並自動由 10-K 年報減去 Q1~Q3（或 9M 累積）精準推算 Q4 單季數據！
     - 備援引擎：Yahoo Finance（自動優先使用 curl_cffi 瀏覽器 TLS 指紋，補齊 TSM/ASML/ARM 等外國 ADR 及台股財報）。
  2. 新增「當日股價走勢 (intra)」迷你圖資料：
     - 台股與美股同步抓取最新交易日 15 分鐘走勢點位（含昨收價基準），壓縮為 ~20 個點位供卡片內直接繪製當日股價走勢圖。
  3. 保留完整三代 VCP / SEPA v3.0 標記、大盤 20MA 多空燈號、台股三大法人／融資融券與美股機構／放空／估值數據。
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
from typing import Dict, List, Optional, Set, Tuple
from urllib.parse import quote

import requests

try:
    from curl_cffi import requests as cffi_requests
    HAS_CFFI = True
except Exception:
    cffi_requests = None
    HAS_CFFI = False

TZ_TW = timezone(timedelta(hours=8))

OUT_TW_DATA = Path("tw_all_data.json")
OUT_US_DATA = Path("us_data.json")
OUT_TW_FIN = Path("tw_fin_data.json")
OUT_US_FIN = Path("us_fin_data.json")

YAHOO_CHART_URL = "https://query1.finance.yahoo.com/v8/finance/chart/{symbol}"
YAHOO_TS_URLS = [
    "https://query1.finance.yahoo.com/ws/fundamentals-timeseries/v1/finance/timeseries/{symbol}",
    "https://query2.finance.yahoo.com/ws/fundamentals-timeseries/v1/finance/timeseries/{symbol}",
]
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
    "User-Agent": "TWAlphaTerminal/8.3 (contact@tw-alpha-research.org)",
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
    "0050": "元大台灣50",
    "006208": "富邦台50",
    "00631L": "元大台灣50正2",
    "00685L": "群益臺灣加權正2",
    "0052": "富邦科技",
    "0056": "元大高股息",
    "00878": "國泰永續高股息",
    "00757": "統一FANG+",
    "00830": "國泰費城半導體",
    "00646": "元大S&P500",
}

TW_ACTIVE_ETFS = {
    "00980A": "主動野村臺灣優選",
    "00981A": "主動統一台股增長",
    "00982A": "主動群益台灣強棒",
    "00983A": "主動中信ARK創新",
    "00984A": "主動安聯台灣高息成長",
    "00985A": "主動野村台灣50",
    "00988A": "主動統一全球創新",
    "00991A": "主動群益台灣科技",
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
    "VOO": "Vanguard 標普500 ETF",
    "SPY": "SPDR 標普500 ETF",
    "SPYM": "SPDR 迷你標普500",
    "QQQ": "Invesco 那斯達克100",
    "QQQM": "Invesco 迷你那斯達克",
    "SOXX": "iShares 費城半導體",
    "SMH": "VanEck 半導體 ETF",
    "CSPX.L": "iShares 愛爾蘭S&P500",
    "SPYL.L": "SPDR 愛爾蘭S&P500",
    "VWRA.L": "Vanguard 全球股票",
    "INDA": "iShares 印度ETF",
    "IWM": "iShares 羅素2000",
    "TLT": "iShares 20年美債",
    "GLD": "SPDR 黃金ETF",
}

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
}

US_SECTOR_ZH = {
    "Technology": "科技股", "Communication Services": "通訊服務",
    "Consumer Cyclical": "非必需消費", "Consumer Defensive": "必需消費",
    "Healthcare": "醫療生技", "Financial Services": "金融股",
    "Industrials": "工業製造", "Energy": "能源石油",
    "Utilities": "公用電力", "Basic Materials": "原物料", "Real Estate": "不動產",
}

US_EXTRA_TICKERS = [
    "TSM", "ASML", "ARM", "CRDO", "ALAB", "COHR", "LITE", "AXTI", "AOSL",
    "LEU", "OKLO", "SMR", "VRT", "NET", "APP", "SNOW", "DDOG", "MDB",
    "SPOT", "SHOP", "MELI", "COIN", "MSTR", "RKLB", "ASTS", "IONQ",
    "HIMS", "HOOD", "SOFI", "OKTA", "CLS", "FN", "MOD", "FIX", "NBIS", "IREN",
    "MRVL", "KLAC", "LRCX", "AMAT", "MU", "AVGO", "NVDA", "AMD", "PLTR",
    "CEG", "VST", "GEV", "WMT", "COST", "LLY", "CRWD", "PANW", "ANET",
]


# ============================================================
# 官方 SEC EDGAR XBRL 財報解析引擎（美股 20 季財報主力，免 Crumb 永不封鎖）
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
    ]
    COGS_TAGS = [
        "CostOfGoodsAndServicesSold",
        "CostOfRevenue",
        "CostOfGoodsSold",
        "CostOfGoodsAndServiceExcludingDepreciationDepletionAndAmortization",
    ]
    GP_TAGS = ["GrossProfit"]
    OP_TAGS = [
        "OperatingIncomeLoss",
        "IncomeLossFromContinuingOperationsBeforeIncomeTaxesExtraordinaryItemsNoncontrollingInterest",
    ]
    NI_TAGS = [
        "NetIncomeLoss",
        "ProfitLoss",
        "NetIncomeLossAvailableToCommonStockholdersBasic",
    ]
    EPS_TAGS = ["EarningsPerShareDiluted", "EarningsPerShareBasic"]
    EQ_TAGS = [
        "StockholdersEquity",
        "StockholdersEquityIncludingPortionAttributableToNoncontrollingInterest",
    ]

    def __init__(self):
        self.session = requests.Session()
        self.session.headers.update(SEC_HEADERS)
        self.cik_map: Dict[str, str] = {}
        self._rate_lock = threading.Lock()
        self._last_req = 0.0

    def _throttle(self):
        # SEC 官方限制每秒 <= 10 次，保守控制在 7.5 次/秒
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
            r = self.session.get(SEC_TICKERS_URL, timeout=20)
            if r.status_code == 200:
                data = r.json()
                for entry in data.values():
                    tk = str(entry.get("ticker", "")).upper().strip()
                    cik = str(entry.get("cik_str", "")).strip()
                    if tk and cik:
                        cik10 = cik.zfill(10)
                        self.cik_map[tk] = cik10
                        if "-" in tk:
                            self.cik_map[tk.replace("-", ".")] = cik10
                        if "." in tk:
                            self.cik_map[tk.replace(".", "-")] = cik10
                print(f"[SEC] 載入官方 SEC CIK 對應表成功（共 {len(self.cik_map)} 個美股代碼）")
        except Exception as exc:
            print(f"[WARN] SEC CIK 清單載入失敗：{exc}")
        return len(self.cik_map)

    @staticmethod
    def parse_companyfacts(facts_json: dict) -> dict:
        """
        從 SEC companyfacts JSON 精準提取近 5 年年報 + 近 20 季完整季報（含 Q4 自動推算）與歷年累積營收。
        """
        us_gaap = (facts_json.get("facts") or {}).get("us-gaap") or {}
        if not us_gaap:
            return {}

        def extract_duration_facts(tags: List[str], unit_keys: Tuple[str, ...]) -> Tuple[Dict[str, Tuple[str, str, float]], Dict[str, Tuple[str, str, float]], Dict[str, Tuple[str, str, float]]]:
            """回傳 (quarterly_map, ytd9_map, annual_map)，key=end_date, val=(start_date, filed, value)。"""
            q_map: Dict[str, Tuple[str, str, float]] = {}
            y9_map: Dict[str, Tuple[str, str, float]] = {}
            a_map: Dict[str, Tuple[str, str, float]] = {}

            for rank, tag in enumerate(tags):
                concept = us_gaap.get(tag)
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
                    if not (form.startswith("10-Q") or form.startswith("10-K") or form.startswith("20-F")):
                        continue
                    st = ent.get("start")
                    en = ent.get("end")
                    val = ent.get("val")
                    filed = str(ent.get("filed") or "")
                    if not st or not en or val is None:
                        continue
                    try:
                        d_st = datetime.strptime(st, "%Y-%m-%d")
                        d_en = datetime.strptime(en, "%Y-%m-%d")
                        days = (d_en - d_st).days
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
                    # 優先採用較新申報日或較高優先序標籤
                    if prev is None or (filed > prev[1] and rank == 0) or (prev[0] == "" and filed >= prev[1]):
                        bucket[en] = (st, filed, float(val))
                    elif filed > prev[1] and rank <= 2:
                        bucket[en] = (st, filed, float(val))
                # 如果已取得足夠多的近期數據就不必被冷門備用標籤覆蓋
                if len(q_map) >= 12 and len(a_map) >= 4:
                    break
            return q_map, y9_map, a_map

        def extract_instant_facts(tags: List[str]) -> Dict[str, float]:
            inst: Dict[str, Tuple[str, float]] = {}
            for tag in tags:
                concept = us_gaap.get(tag)
                if not concept:
                    continue
                items = (concept.get("units") or {}).get("USD") or []
                for ent in items:
                    en = ent.get("end")
                    val = ent.get("val")
                    filed = str(ent.get("filed") or "")
                    if not en or val is None:
                        continue
                    prev = inst.get(en)
                    if prev is None or filed > prev[0]:
                        inst[en] = (filed, float(val))
                if len(inst) >= 12:
                    break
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

        def fill_q4(q_map: Dict[str, Tuple[str, str, float]], y9_map: Dict[str, Tuple[str, str, float]], a_map: Dict[str, Tuple[str, str, float]]):
            """若 10-K 結算日缺少單季 Q4，自動以 Annual - 9M YTD 或 Annual - (Q1+Q2+Q3) 補齊。"""
            for a_end, (a_start, a_filed, a_val) in a_map.items():
                if a_end in q_map:
                    continue
                try:
                    dt_a_st = datetime.strptime(a_start, "%Y-%m-%d")
                    dt_a_en = datetime.strptime(a_end, "%Y-%m-%d")
                except Exception:
                    continue
                # 方法 1：找同財年內（start 接近 a_start）的 9 個月累積 (y9_map)
                found_9 = None
                for y9_end, (y9_st, _, y9_val) in y9_map.items():
                    try:
                        if abs((datetime.strptime(y9_st, "%Y-%m-%d") - dt_a_st).days) <= 10:
                            dt_y9_en = datetime.strptime(y9_end, "%Y-%m-%d")
                            gap = (dt_a_en - dt_y9_en).days
                            if 75 <= gap <= 110:
                                found_9 = y9_val
                                break
                    except Exception:
                        continue
                if found_9 is not None:
                    q_map[a_end] = ("derived_q4", a_filed, a_val - found_9)
                    continue
                # 方法 2：找同財年內的 3 個單季 (Q1+Q2+Q3)
                in_fy = []
                for q_end, (q_st, _, q_val) in q_map.items():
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
                    q_map[a_end] = ("derived_q4", a_filed, a_val - sum(in_fy))

        fill_q4(rev_q, rev_9, rev_a)
        fill_q4(gp_q, gp_9, gp_a)
        fill_q4(cogs_q, cogs_9, cogs_a)
        fill_q4(op_q, op_9, op_a)
        fill_q4(ni_q, ni_9, ni_a)
        fill_q4(eps_q, eps_9, eps_a)

        def build_rows(is_quarterly: bool) -> List[dict]:
            r_src = rev_q if is_quarterly else rev_a
            g_src = gp_q if is_quarterly else gp_a
            c_src = cogs_q if is_quarterly else cogs_a
            o_src = op_q if is_quarterly else op_a
            n_src = ni_q if is_quarterly else ni_a
            e_src = eps_q if is_quarterly else eps_a

            all_dates = sorted(set(r_src.keys()) | set(n_src.keys()) | set(e_src.keys()))
            # 僅保留 2019 年後資料（方便計算近 5 年 YoY）
            all_dates = [d for d in all_dates if d >= "2019-01-01"]
            # 移除相距不到 25 天的重複鄰近結算日（保留後者）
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
            for idx, dt in enumerate(dedup):
                rev = r_src[dt][2] if dt in r_src else None
                gp = g_src[dt][2] if dt in g_src else None
                if gp is None and rev is not None and dt in c_src:
                    gp = rev - c_src[dt][2]
                oi = o_src[dt][2] if dt in o_src else None
                ni = n_src[dt][2] if dt in n_src else None
                eps = e_src[dt][2] if dt in e_src else None
                eq = eq_inst.get(dt)
                if rev is None and eps is None and ni is None:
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
                period_lbl = f"{yr}Q{q_num}" if is_quarterly else yr
                rows.append({
                    "period": period_lbl,
                    "date": dt,
                    "rev": round(rev / 1e8, 2) if rev is not None else None,
                    "revRaw": round(rev, 0) if rev is not None else None,
                    "yoy": yoy,
                    "eps": round(eps, 2) if eps is not None else None,
                    "gm": gm, "om": om, "nm": nm, "roe": roe,
                })
            return rows

        annual = build_rows(False)[-5:]
        quarterly = build_rows(True)[-20:]
        if not quarterly and not annual:
            return {}

        # 建構近 5 年 Q1~Q4 累積營收折線資料
        by_yr_q: Dict[str, Dict[int, float]] = {}
        for q in quarterly:
            if q["revRaw"] is None:
                continue
            yr = q["date"][:4]
            q_idx = (int(q["date"][5:7]) - 1) // 3 + 1
            by_yr_q.setdefault(yr, {})[q_idx] = q["revRaw"]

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
                r = self.session.get(url, timeout=18)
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
# Yahoo Finance 客戶端（優先 curl_cffi 模擬 Chrome TLS 指紋防 401/429）
# ============================================================
class YahooClient:
    def __init__(self):
        if HAS_CFFI:
            self.session = cffi_requests.Session(impersonate="chrome")
            print("[INFO] 偵測到 curl_cffi，已啟用 Chrome TLS 指紋防封鎖連線")
        else:
            self.session = requests.Session()
            self.session.headers.update(HEADERS)
        self.crumb: Optional[str] = None
        self._lock = threading.Lock()
        self._crumb_tried = False

    def ensure_crumb(self) -> Optional[str]:
        with self._lock:
            if self.crumb or self._crumb_tried:
                return self.crumb
            self._crumb_tried = True
            try:
                self.session.get("https://fc.yahoo.com", timeout=10, allow_redirects=True)
                r = self.session.get("https://query1.finance.yahoo.com/v1/test/getcrumb", timeout=10)
                if r.status_code == 200 and r.text and "<html" not in r.text.lower():
                    self.crumb = r.text.strip()
                    print("[INFO] Yahoo Crumb 驗證成功")
            except Exception as exc:
                print(f"[WARN] Yahoo Crumb 取得失敗：{exc}")
            return self.crumb

    def fetch_chart_2y(self, symbol: str, divide_lots: bool = False) -> List[dict]:
        url = YAHOO_CHART_URL.format(symbol=quote(symbol, safe=""))
        for attempt in range(2):
            try:
                r = self.session.get(url, params={"range": "2y", "interval": "1d"}, timeout=15)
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
                        "date": d_iso,
                        "open": round(float(o), 2),
                        "high": round(float(h), 2),
                        "low": round(float(l), 2),
                        "close": round(float(c), 2),
                        "volume": vol_val,
                    })
                if len(bars) >= 15:
                    return bars
                break
            except Exception:
                if attempt == 0:
                    time.sleep(0.35)
        return []

    def fetch_intraday_spark(self, symbol: str, max_pts: int = 24) -> Tuple[Optional[float], List[float]]:
        """
        抓取最新交易日的 15 分鐘盤中走勢（回傳 (昨收價 prevClose, [p1, p2, ..., pN])），
        用於首頁精簡卡片內的「當日股價走勢圖」。
        """
        url = YAHOO_CHART_URL.format(symbol=quote(symbol, safe=""))
        try:
            r = self.session.get(url, params={"range": "1d", "interval": "15m"}, timeout=10)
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
        url = YAHOO_QS_URL.format(symbol=quote(symbol, safe=""))
        params = {"modules": "defaultKeyStatistics,financialData,summaryDetail,assetProfile", "crumb": crumb}
        try:
            r = self.session.get(url, params=params, timeout=12)
            if r.status_code != 200:
                return {}
            res = ((r.json().get("quoteSummary") or {}).get("result") or [])
            if not res:
                return {}
            d = res[0]
            ks = d.get("defaultKeyStatistics") or {}
            fd = d.get("financialData") or {}
            sd = d.get("summaryDetail") or {}
            ap = d.get("assetProfile") or {}

            def raw(obj: dict, key: str) -> Optional[float]:
                v = obj.get(key)
                if isinstance(v, dict):
                    v = v.get("raw")
                return float(v) if isinstance(v, (int, float)) and not math.isnan(v) else None

            inst_pct = raw(ks, "heldPercentInstitutions")
            insider_pct = raw(ks, "heldPercentInsiders")
            short_pct = raw(ks, "shortPercentOfFloat")
            short_ratio = raw(ks, "shortRatio")
            shares_short = raw(ks, "sharesShort")
            shares_short_prev = raw(ks, "sharesShortPriorMonth")
            short_chg_pct = None
            if shares_short and shares_short_prev and shares_short_prev > 0:
                short_chg_pct = round((shares_short / shares_short_prev - 1.0) * 100.0, 1)

            cur_px = raw(fd, "currentPrice")
            tgt_px = raw(fd, "targetMeanPrice")
            upside_pct = round((tgt_px / cur_px - 1.0) * 100.0, 1) if (cur_px and tgt_px and cur_px > 0) else None
            mkt_cap = raw(sd, "marketCap")

            return {
                "sector": ap.get("sector") or "",
                "industry": ap.get("industry") or "",
                "mktCapB": round(mkt_cap / 1e9, 2) if mkt_cap else None,
                "instPct": round(inst_pct * 100.0, 1) if inst_pct is not None else None,
                "insiderPct": round(insider_pct * 100.0, 1) if insider_pct is not None else None,
                "shortPct": round(short_pct * 100.0, 2) if short_pct is not None else None,
                "shortRatio": round(short_ratio, 2) if short_ratio is not None else None,
                "shortChgPct": short_chg_pct,
                "recKey": fd.get("recommendationKey") or "",
                "targetPrice": round(tgt_px, 2) if tgt_px else None,
                "upsidePct": upside_pct,
                "pe": round(raw(sd, "trailingPE"), 1) if raw(sd, "trailingPE") else None,
                "fwdPe": round(raw(sd, "forwardPE") or raw(ks, "forwardPE"), 1) if (raw(sd, "forwardPE") or raw(ks, "forwardPE")) else None,
                "roePct": round(raw(fd, "returnOnEquity") * 100.0, 1) if raw(fd, "returnOnEquity") is not None else None,
                "grossMarginPct": round(raw(fd, "grossMargins") * 100.0, 1) if raw(fd, "grossMargins") is not None else None,
                "opMarginPct": round(raw(fd, "operatingMargins") * 100.0, 1) if raw(fd, "operatingMargins") is not None else None,
                "netMarginPct": round(raw(fd, "profitMargins") * 100.0, 1) if raw(fd, "profitMargins") is not None else None,
                "revGrowthPct": round(raw(fd, "revenueGrowth") * 100.0, 1) if raw(fd, "revenueGrowth") is not None else None,
            }
        except Exception:
            return {}

    def fetch_5y_financials_yahoo(self, symbol: str) -> dict:
        """Yahoo Finance 近 5 年財報備援引擎（支援 crumb + 雙主機輪詢 + 429 重試）。"""
        now_ts = int(time.time())
        start_ts = now_ts - int(6.3 * 365.25 * 86400)
        types = [
            "annualTotalRevenue", "annualGrossProfit", "annualOperatingIncome",
            "annualNetIncome", "annualDilutedEPS", "annualStockholdersEquity",
            "quarterlyTotalRevenue", "quarterlyGrossProfit", "quarterlyOperatingIncome",
            "quarterlyNetIncome", "quarterlyDilutedEPS", "quarterlyStockholdersEquity",
        ]
        crumb = self.ensure_crumb()
        params = {"type": ",".join(types), "period1": start_ts, "period2": now_ts}
        if crumb:
            params["crumb"] = crumb

        series_list = []
        for base_url in YAHOO_TS_URLS:
            url = base_url.format(symbol=quote(symbol, safe=""))
            try:
                r = self.session.get(url, params=params, timeout=15)
                if r.status_code == 429:
                    time.sleep(1.0)
                    continue
                if r.status_code == 200:
                    series_list = ((r.json().get("timeseries") or {}).get("result") or [])
                    if series_list:
                        break
            except Exception:
                continue

        if not series_list:
            return {}

        ann_map: Dict[str, dict] = {}
        qtr_map: Dict[str, dict] = {}
        for item in series_list:
            t_names = (item.get("meta") or {}).get("type") or []
            if not t_names:
                continue
            t_name = t_names[0]
            is_q = t_name.startswith("quarterly")
            field = t_name[9:] if is_q else t_name[6:]
            target = qtr_map if is_q else ann_map
            for ent in (item.get(t_name) or []):
                if not isinstance(ent, dict):
                    continue
                as_of = ent.get("asOfDate")
                rv = (ent.get("reportedValue") or {}).get("raw")
                if not as_of or rv is None:
                    continue
                target.setdefault(as_of, {"date": as_of})[field] = float(rv)

        def finalize_rows(raw_map: Dict[str, dict], is_quarterly: bool) -> List[dict]:
            dates_sorted = sorted(raw_map.keys())
            out: List[dict] = []
            for idx, dt in enumerate(dates_sorted):
                rec = raw_map[dt]
                rev = rec.get("TotalRevenue")
                gp = rec.get("GrossProfit")
                oi = rec.get("OperatingIncome")
                ni = rec.get("NetIncome")
                eps = rec.get("DilutedEPS")
                eq = rec.get("StockholdersEquity")
                if rev is None and eps is None and ni is None:
                    continue
                yoy = None
                step = 4 if is_quarterly else 1
                if rev and idx >= step:
                    prev_rev = raw_map[dates_sorted[idx - step]].get("TotalRevenue")
                    if prev_rev and prev_rev > 0:
                        yoy = round((rev / prev_rev - 1.0) * 100.0, 1)
                gm = round(gp / rev * 100.0, 1) if (gp is not None and rev and rev > 0) else None
                om = round(oi / rev * 100.0, 1) if (oi is not None and rev and rev > 0) else None
                nm = round(ni / rev * 100.0, 1) if (ni is not None and rev and rev > 0) else None
                roe = round((ni * (4 if is_quarterly else 1)) / eq * 100.0, 1) if (ni is not None and eq and eq > 0) else None
                yr = dt[:4]
                q_num = (int(dt[5:7]) - 1) // 3 + 1
                period_lbl = f"{yr}Q{q_num}" if is_quarterly else yr
                out.append({
                    "period": period_lbl, "date": dt,
                    "rev": round(rev / 1e8, 2) if rev is not None else None,
                    "revRaw": round(rev, 0) if rev is not None else None,
                    "yoy": yoy,
                    "eps": round(eps, 2) if eps is not None else None,
                    "gm": gm, "om": om, "nm": nm, "roe": roe,
                })
            return out

        annual = finalize_rows(ann_map, False)[-5:]
        quarterly = finalize_rows(qtr_map, True)[-20:]
        if not annual and not quarterly:
            return {}

        by_yr_q: Dict[str, Dict[int, float]] = {}
        for q in quarterly:
            if q["revRaw"] is None:
                continue
            yr = q["date"][:4]
            q_idx = (int(q["date"][5:7]) - 1) // 3 + 1
            by_yr_q.setdefault(yr, {})[q_idx] = q["revRaw"]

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
            "source": "Yahoo",
        }


def fetch_tw_mops_monthly_rev_5y(session) -> Dict[str, Dict[str, List[Optional[float]]]]:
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
        tr = session.get(test_url, timeout=8)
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
            r = session.get(url, timeout=10)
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

    stage2 = bool(
        c150 and c200 and c50 and c200_prev
        and last_c > c150 and last_c > c200 and c150 > c200
        and c200 > c200_prev and last_c > c50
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

    avg_vol50 = vma50[-1] or (sum(vols[-min(n, 20):]) / max(1, min(n, 20)))
    vol_ratio = (vols[-1] / avg_vol50) if avg_vol50 > 0 else 1.0
    rec_slice = vols[-5:-1] if n >= 6 else vols[-1:]
    dry_up_ratio = ((sum(rec_slice) / max(1, len(rec_slice))) / avg_vol50) if avg_vol50 > 0 else 1.0
    cur_4d_vol = sum(vols[-4:]) / max(1, len(vols[-4:]))
    cur_dry_ratio = (cur_4d_vol / avg_vol50) if avg_vol50 > 0 else 1.0

    tight = final_depth is not None and final_depth <= params["maxFinal"]
    span_ok = days_span >= params["minDays"]
    higher_lows = len(valid_seq) >= 2 and all(
        valid_seq[i]["lPrice"] >= valid_seq[i - 1]["lPrice"] * 0.985 for i in range(1, len(valid_seq))
    )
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

    st_v1 = "none"
    if base_v1 and pivot:
        if last_c >= pivot and vol_ratio >= 1.3:
            st_v1 = "breakout"
        elif -6.0 <= ext_pct < 2.0:
            st_v1 = "watch"

    st_v2 = "none"
    if base_v2 and pivot:
        if last_c >= pivot and ext_pct <= params["maxExtPct"] and vol_ratio >= params["volMult"] and strong_close_ok:
            st_v2 = "breakout"
        elif -6.0 <= ext_pct < 2.0:
            st_v2 = "watch"

    st_v3 = "none"
    if base_v3 and pivot:
        if (last_c >= pivot and ext_pct <= params["maxExtPct"] and vol_ratio >= params["volMult"]
                and strong_close_ok and dry_up_ratio <= params["maxDryUpRatio"]):
            st_v3 = "breakout"
        elif -6.0 <= ext_pct < 2.0 and cur_dry_ratio <= 0.95:
            st_v3 = "watch"

    return {
        "status": st_v3, "v2": st_v2, "v1": st_v1, "stage2": stage2,
        "contractions": [f"-{w['depth']:.1f}%" for w in valid_seq],
        "pivot": round(pivot, 2) if pivot is not None else None,
        "stopLoss": round(stop_loss, 2) if stop_loss is not None else None,
        "volRatio": round(vol_ratio, 2),
        "dryUpRatio": round(dry_up_ratio, 2),
        "daysSpan": int(days_span),
        "extPct": round(ext_pct, 2),
    }


def compute_ibd_rs_ranks(bars_map: Dict[str, List[dict]]) -> Dict[str, int]:
    scores: List[Tuple[float, str]] = []
    for sym, bars in bars_map.items():
        n = len(bars)
        if n < 65:
            continue
        c = bars[-1]["close"]
        if c <= 0:
            continue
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
    code: str,
    name: str,
    market_tag: str,
    bars: List[dict],
    rs_rank: int,
    category: str = "stock",
    chips: Optional[dict] = None,
    intra_prev: Optional[float] = None,
    intra_pts: Optional[List[float]] = None,
    keep_ohlc_bars: int = 120,
) -> dict:
    n = len(bars)
    closes = [b["close"] for b in bars]
    highs = [b["high"] for b in bars]
    lows = [b["low"] for b in bars]
    vols = [b["volume"] for b in bars]

    ma5 = calc_sma(closes, 5)
    ma10 = calc_sma(closes, 10)
    ma20 = calc_sma(closes, 20)
    ma60 = calc_sma(closes, 60)
    vma20 = calc_sma(vols, 20)
    vma50 = calc_sma(vols, 50)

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

    accum_days = 0
    v20_ref = vma20[-1] or 1.0
    for idx in range(max(0, n - 5), n):
        b = bars[idx]
        if b["close"] > b["open"] and b["volume"] >= v20_ref * 0.9:
            accum_days += 1

    warnings: List[str] = []
    if ma20[-1] and last["close"] < ma20[-1]:
        if n >= 2 and ma20[-2] and bars[-2]["close"] >= ma20[-2]:
            warnings.append("剛破月線(20MA)")
        else:
            warnings.append("月線之下")
    if ma60[-1] and last["close"] < ma60[-1]:
        warnings.append("季線之下(轉空)")
    if ma20[-1] and ma60[-1] and ma20[-1] < ma60[-1] and last["close"] < ma20[-1]:
        warnings.append("均線空頭排列")
    vr20 = (last["volume"] / v20_ref) if v20_ref > 0 else 1.0
    if chg_pct <= -3.5 and vr20 >= 1.8 and last["close"] < last["open"]:
        warnings.append("爆量長黑")

    if ("季線之下(轉空)" in warnings and "月線之下" in warnings) or "爆量長黑" in warnings:
        trend_alert = "bear"
    elif "剛破月線(20MA)" in warnings or "月線之下" in warnings:
        trend_alert = "weak"
    else:
        trend_alert = "ok"

    ema12 = calc_ema(closes, 12)
    ema26 = calc_ema(closes, 26)
    dif = [a - b for a, b in zip(ema12, ema26)]
    dea = calc_ema(dif, 9)
    macd_hist = round((dif[-1] - dea[-1]) * 2.0, 2) if dif else 0.0

    k_val, d_val = 50.0, 50.0
    for idx in range(max(0, n - 60), n):
        w_lo = max(0, idx - 8)
        hi9 = max(highs[w_lo:idx + 1])
        lo9 = min(lows[w_lo:idx + 1])
        rsv = ((closes[idx] - lo9) / (hi9 - lo9) * 100.0) if (hi9 - lo9) > 1e-9 else 50.0
        k_val = (2.0 / 3.0) * k_val + (1.0 / 3.0) * rsv
        d_val = (2.0 / 3.0) * d_val + (1.0 / 3.0) * k_val
    j_val = 3.0 * k_val - 2.0 * d_val

    is_etf = category in ("etf", "active_etf")
    vcp = analyze_vcp_multi(bars, rs_rank) if not is_etf else {
        "status": "none", "v2": "none", "v1": "none", "stage2": False,
        "contractions": [], "pivot": None, "stopLoss": None,
        "volRatio": round((last["volume"] / (vma50[-1] or 1.0)), 2),
        "dryUpRatio": 1.0, "daysSpan": 0, "extPct": 0.0,
    }

    if market_tag in ("TWSE", "TPEx"):
        turnover = round(last["close"] * last["volume"] * 1000.0 / 1e8, 2)
        tag_label = "主動ETF" if category == "active_etf" else ("指數ETF" if category == "etf" else TW_INDUSTRY_MAP.get(code, market_tag))
    else:
        turnover = round(last["close"] * last["volume"] / 1e6, 2)
        sec_en = (chips or {}).get("sector") or ""
        tag_label = "美股ETF" if is_etf else US_TAG_OVERRIDES.get(code, US_SECTOR_ZH.get(sec_en, "美股"))

    active_tags = [etf_c for etf_c, members in ACTIVE_ETF_CORE_HOLDINGS.items() if code in members]
    tail = bars[-keep_ohlc_bars:]
    ohlc_compact = [[b["date"], b["open"], b["high"], b["low"], b["close"], b["volume"]] for b in tail]

    # 當日走勢：優先真實盤中 15m 點位；若無則以今日 OHLC 合成 4 點走勢
    intra_ref = intra_prev if intra_prev is not None else prev_c
    if intra_pts and len(intra_pts) >= 3:
        intra_arr = intra_pts
    else:
        if last["close"] >= last["open"]:
            intra_arr = [last["open"], last["low"], last["high"], last["close"]]
        else:
            intra_arr = [last["open"], last["high"], last["low"], last["close"]]

    return {
        "code": code,
        "name": name,
        "market": market_tag,
        "category": category,
        "tag": tag_label,
        "isEtf": is_etf,
        "in0050": code in TW_0050_CONSTITUENTS,
        "activeTags": active_tags,
        "date": last["date"],
        "price": last["close"],
        "prevClose": round(intra_ref, 2),
        "chgAmt": chg_amt,
        "chgPct": chg_pct,
        "vol": int(last["volume"]),
        "volRatio": vcp["volRatio"],
        "turnover": turnover,
        "rs": int(rs_rank),
        "ma5": round(ma5[-1], 2) if ma5[-1] else None,
        "ma10": round(ma10[-1], 2) if ma10[-1] else None,
        "ma20": round(ma20[-1], 2) if ma20[-1] else None,
        "ma60": round(ma60[-1], 2) if ma60[-1] else None,
        "ma5Streak": ma5_streak,
        "bias5": bias5,
        "bias20": bias20,
        "accumDays": accum_days,
        "macdHist": macd_hist,
        "kdj": [round(k_val, 1), round(d_val, 1), round(j_val, 1)],
        "trendAlert": trend_alert,
        "warnings": warnings,
        "vcp": vcp,
        "chips": chips or {},
        "intra": intra_arr,
        "ohlc": ohlc_compact,
    }


def build_index_regime(client: YahooClient, symbol: str, label: str) -> dict:
    bars = client.fetch_chart_2y(symbol, divide_lots=False)
    if len(bars) < 25:
        return {"symbol": symbol, "label": label, "bull": True, "close": None, "chgPct": 0.0, "ma20": None, "ma50": None, "date": ""}
    closes = [b["close"] for b in bars]
    ma20 = calc_sma(closes, 20)[-1]
    ma50 = calc_sma(closes, 50)[-1]
    c = closes[-1]
    prev = closes[-2] if len(closes) >= 2 else c
    chg = round((c / prev - 1.0) * 100.0, 2) if prev > 0 else 0.0
    return {
        "symbol": symbol, "label": label, "date": bars[-1]["date"],
        "close": round(c, 2), "chgPct": chg,
        "ma20": round(ma20, 2) if ma20 else None,
        "ma50": round(ma50, 2) if ma50 else None,
        "bull": bool(ma20 and c >= ma20),
    }


def load_tw_universe(session) -> List[Tuple[str, str, str, str]]:
    uni: Dict[str, Tuple[str, str, str]] = {}
    for code, nm in TW_INDEX_ETFS.items():
        uni[code] = (nm, "TWSE", "etf")
    for code, nm in TW_ACTIVE_ETFS.items():
        uni[code] = (nm, "TWSE", "active_etf")

    try:
        r = session.get(TWSE_DAY_ALL_URL, timeout=20)
        if r.status_code == 200:
            for row in r.json():
                c = str(row.get("Code", "")).strip()
                nm = str(row.get("Name", c)).strip()
                if re.fullmatch(r"00\d{3}A", c):
                    uni[c] = (nm, "TWSE", "active_etf")
                elif re.fullmatch(r"[1-9]\d{3}", c):
                    uni[c] = (nm, "TWSE", "stock")
    except Exception as exc:
        print(f"[WARN] TWSE 清單抓取失敗：{exc}")

    try:
        r = session.get(FINMIND_API, params={"dataset": "TaiwanStockInfo"}, timeout=20)
        if r.status_code == 200:
            for row in (r.json().get("data") or []):
                c = str(row.get("stock_id", "")).strip()
                t = str(row.get("type", "")).strip().lower()
                nm = str(row.get("stock_name") or c).strip()
                if re.fullmatch(r"00\d{3}A", c):
                    uni.setdefault(c, (nm, "TPEx" if t == "tpex" else "TWSE", "active_etf"))
                elif re.fullmatch(r"[1-9]\d{3}", c) and t in ("twse", "tpex"):
                    uni.setdefault(c, (nm, "TPEx" if t == "tpex" else "TWSE", "stock"))
    except Exception as exc:
        print(f"[WARN] FinMind 清單抓取失敗：{exc}")

    return [(c, v[0], v[1], v[2]) for c, v in sorted(uni.items())]


def fetch_tw_chips(session) -> Dict[str, dict]:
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
                m_bal = to_int("融資今日餘額")
                m_prev = to_int("融資前日餘額")
                s_bal = to_int("融券今日餘額")
                s_prev = to_int("融券前日餘額")
                ratio = round(s_bal / m_bal * 100.0, 1) if m_bal > 0 else 0.0
                chips[c] = {
                    "marginBal": m_bal, "marginChg": m_bal - m_prev,
                    "shortBal": s_bal, "shortChg": s_bal - s_prev,
                    "shortMarginRatio": ratio,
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
                tot_net = p_int(18) if len(row) > 18 else (f_net + t_net + d_net)
                day_map[c] = (f_net, t_net, d_net, tot_net)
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
            rec = chips.setdefault(c, {})
            rec["foreignNet"] = f_net
            rec["trustNet"] = t_net
            rec["dealerNet"] = d_net
            rec["totalInstNet"] = tot_net
            rec["foreignStreak"] = f_streak
            rec["trustStreak"] = t_streak
        print(f"[TW] 成功取得最近 {len(daily_inst)} 日三大法人資料")

    return chips


def run_tw_daily(client: YahooClient, limit: int = 0, workers: int = 14):
    print("[TW] 抓取台股大盤多空燈號與全市場清單...")
    regime = {
        "primary": build_index_regime(client, "^TWII", "台股加權指數"),
        "indices": [
            build_index_regime(client, "^TWII", "加權指數"),
            build_index_regime(client, "0050.TW", "0050 元大台灣50"),
        ],
    }
    chips_map = fetch_tw_chips(client.session)
    universe = load_tw_universe(client.session)
    if limit > 0:
        universe = universe[:limit]
    print(f"[TW] 開始抓取 {len(universe)} 檔台股日 K ＋ 當日走勢...")

    bars_map: Dict[str, List[dict]] = {}
    intra_map: Dict[str, Tuple[Optional[float], List[float]]] = {}
    meta_map: Dict[str, Tuple[str, str, str]] = {}

    def worker(item: Tuple[str, str, str, str]):
        code, name, mkt, cat = item
        sufs = [".TWO", ".TW"] if mkt == "TPEx" else [".TW", ".TWO"]
        for s in sufs:
            ysym = f"{code}{s}"
            bs = client.fetch_chart_2y(ysym, divide_lots=True)
            if len(bs) >= 15:
                prev_i, pts_i = client.fetch_intraday_spark(ysym)
                return code, name, mkt, cat, bs, prev_i, pts_i
        return code, name, mkt, cat, [], None, []

    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(worker, it) for it in universe]
        done = 0
        for fut in as_completed(futs):
            code, name, mkt, cat, bs, prev_i, pts_i = fut.result()
            if bs:
                bars_map[code] = bs
                meta_map[code] = (name, mkt, cat)
                intra_map[code] = (prev_i, pts_i)
            done += 1
            if done % 250 == 0 or done == len(universe):
                print(f"[TW] 進度 {done}/{len(universe)} (成功={len(bars_map)})")

    rs_ranks = compute_ibd_rs_ranks(bars_map)
    stocks_out: Dict[str, dict] = {}
    for code, bs in bars_map.items():
        name, mkt, cat = meta_map[code]
        prev_i, pts_i = intra_map.get(code, (None, []))
        rec = build_stock_record(
            code, name, mkt, bs,
            rs_rank=rs_ranks.get(code, 50),
            category=cat,
            chips=chips_map.get(code, {}),
            intra_prev=prev_i,
            intra_pts=pts_i,
            keep_ohlc_bars=120,
        )
        if cat == "stock" and rec["vcp"]["v1"] == "none" and not rec["in0050"] and not rec["activeTags"] and rec["ma5Streak"] < 3 and rec["turnover"] < 3.0:
            rec["ohlc"] = rec["ohlc"][-75:]
        stocks_out[code] = rec

    payload = {
        "version": "8.3",
        "market": "TW",
        "updatedAt": datetime.now(TZ_TW).strftime("%Y-%m-%d %H:%M:%S CST"),
        "tradeDate": regime["primary"].get("date") or datetime.now(TZ_TW).strftime("%Y-%m-%d"),
        "regime": regime,
        "activeCoreHoldings": ACTIVE_ETF_CORE_HOLDINGS,
        "count": len(stocks_out),
        "stocks": stocks_out,
    }
    OUT_TW_DATA.write_text(json.dumps(payload, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    print(f"[TW DONE] 寫入 {OUT_TW_DATA} ({OUT_TW_DATA.stat().st_size / 1e6:.2f} MB) | 共 {len(stocks_out)} 檔")


def load_us_universe(session) -> List[Tuple[str, str, str, str]]:
    uni: Dict[str, Tuple[str, str, str]] = {}
    for sym, nm in US_CORE_ETFS.items():
        uni[sym] = (nm, "LSE" if sym.endswith(".L") else "US", "etf")

    try:
        r = session.get(SP500_CSV_URL, timeout=20)
        if r.status_code == 200:
            for row in csv.DictReader(io.StringIO(r.text)):
                sym = (row.get("Symbol") or "").strip().replace(".", "-")
                nm = (row.get("Security") or sym).strip()
                if sym:
                    uni.setdefault(sym, (US_ZH_NAMES.get(sym, nm), "US", "stock"))
    except Exception as exc:
        print(f"[WARN] S&P 500 CSV 抓取失敗：{exc}")

    for sym in US_EXTRA_TICKERS:
        uni.setdefault(sym, (US_ZH_NAMES.get(sym, sym), "US", "stock"))
    for sym, nm in US_ZH_NAMES.items():
        uni.setdefault(sym, (nm, "US", "stock"))

    return [(s, v[0], v[1], v[2]) for s, v in sorted(uni.items())]


def run_us_daily(client: YahooClient, limit: int = 0, workers: int = 12):
    print("[US] 抓取美股三大指數與個股日 K ＋ 當日走勢 ＋ 籌碼估值...")
    sp_reg = build_index_regime(client, "^GSPC", "S&P 500")
    ixic_reg = build_index_regime(client, "^IXIC", "那斯達克")
    sox_reg = build_index_regime(client, "^SOX", "費城半導體")
    regime = {"primary": sp_reg, "indices": [sp_reg, ixic_reg, sox_reg]}

    client.ensure_crumb()
    universe = load_us_universe(client.session)
    if limit > 0:
        universe = universe[:limit]

    bars_map: Dict[str, List[dict]] = {}
    intra_map: Dict[str, Tuple[Optional[float], List[float]]] = {}
    meta_map: Dict[str, Tuple[str, str, str]] = {}
    chips_map: Dict[str, dict] = {}

    def worker(item: Tuple[str, str, str, str]):
        sym, name, mkt, cat = item
        bs = client.fetch_chart_2y(sym, divide_lots=False)
        if len(bs) < 20:
            return sym, name, mkt, cat, [], None, [], {}
        prev_i, pts_i = client.fetch_intraday_spark(sym)
        chip = {} if cat == "etf" else client.fetch_us_quote_summary(sym)
        return sym, name, mkt, cat, bs, prev_i, pts_i, chip

    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(worker, it) for it in universe]
        done = 0
        for fut in as_completed(futs):
            sym, name, mkt, cat, bs, prev_i, pts_i, chip = fut.result()
            if bs:
                bars_map[sym] = bs
                meta_map[sym] = (name, mkt, cat)
                intra_map[sym] = (prev_i, pts_i)
                if chip:
                    chips_map[sym] = chip
            done += 1
            if done % 100 == 0 or done == len(universe):
                print(f"[US] 進度 {done}/{len(universe)} (成功={len(bars_map)}, 含估值={len(chips_map)})")

    rs_ranks = compute_ibd_rs_ranks(bars_map)
    stocks_out: Dict[str, dict] = {}
    for sym, bs in bars_map.items():
        name, mkt, cat = meta_map[sym]
        prev_i, pts_i = intra_map.get(sym, (None, []))
        stocks_out[sym] = build_stock_record(
            sym, name, mkt, bs,
            rs_rank=rs_ranks.get(sym, 50),
            category=cat,
            chips=chips_map.get(sym, {}),
            intra_prev=prev_i,
            intra_pts=pts_i,
            keep_ohlc_bars=120,
        )

    payload = {
        "version": "8.3",
        "market": "US",
        "updatedAt": datetime.now(TZ_TW).strftime("%Y-%m-%d %H:%M:%S CST"),
        "tradeDate": sp_reg.get("date") or datetime.now(TZ_TW).strftime("%Y-%m-%d"),
        "regime": regime,
        "count": len(stocks_out),
        "stocks": stocks_out,
    }
    OUT_US_DATA.write_text(json.dumps(payload, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    print(f"[US DONE] 寫入 {OUT_US_DATA} ({OUT_US_DATA.stat().st_size / 1e6:.2f} MB) | 共 {len(stocks_out)} 檔")


def run_financials(client: YahooClient, market: str = "both", limit: int = 0, workers: int = 10):
    # 1. 台股財報（MOPS 5 年月營收 + Yahoo 20 季財報）
    if market in ("both", "tw") and OUT_TW_DATA.exists():
        tw_mrev_map = fetch_tw_mops_monthly_rev_5y(client.session)
        tw_json = json.loads(OUT_TW_DATA.read_text(encoding="utf-8"))
        tw_items = [
            (code, f"{code}.TWO" if st.get("market") == "TPEx" else f"{code}.TW", float(st.get("turnover") or 0))
            for code, st in (tw_json.get("stocks") or {}).items() if not st.get("isEtf")
        ]
        tw_items.sort(key=lambda x: -x[2])
        if limit > 0:
            tw_items = tw_items[:limit]

        print(f"[FIN-TW] 抓取 {len(tw_items)} 檔台股近 5 年季報與月累積營收...")
        tw_fin_out: Dict[str, dict] = {}
        with ThreadPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(lambda p: (p[0], client.fetch_5y_financials_yahoo(p[1])), (c, ysym)) for c, ysym, _ in tw_items]
            done = 0
            for fut in as_completed(futs):
                code, res = fut.result()
                if code in tw_mrev_map:
                    res = res or {"annual": [], "quarterly": []}
                    res["cumRev"] = tw_mrev_map[code]
                    res["cumType"] = "monthly"
                if res:
                    tw_fin_out[code] = res
                done += 1
                if done % 200 == 0 or done == len(tw_items):
                    print(f"[FIN-TW] 進度 {done}/{len(tw_items)} (成功={len(tw_fin_out)})")

        OUT_TW_FIN.write_text(json.dumps({
            "version": "8.3", "market": "TW",
            "updatedAt": datetime.now(TZ_TW).strftime("%Y-%m-%d %H:%M:%S CST"),
            "count": len(tw_fin_out), "financials": tw_fin_out,
        }, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
        print(f"[FIN-TW DONE] 寫入 {OUT_TW_FIN} ({OUT_TW_FIN.stat().st_size / 1e6:.2f} MB) | 共 {len(tw_fin_out)} 檔")

    # 2. 美股財報（官方 SEC EDGAR XBRL 主引擎 + Yahoo 備援外國 ADR）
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

        print(f"[FIN-US] 開始抓取 {len(us_items)} 檔美股近 5 年（20 季）財報（SEC EDGAR 官方主力＋Yahoo 備援）...")
        us_fin_out: Dict[str, dict] = {}
        sec_hits = 0
        yh_hits = 0

        def worker_us_fin(sym: str):
            res = sec.fetch_us_financials(sym)
            if res and (res.get("quarterly") or res.get("annual")):
                return sym, res, "SEC"
            res2 = client.fetch_5y_financials_yahoo(sym)
            if res2 and (res2.get("quarterly") or res2.get("annual")):
                return sym, res2, "Yahoo"
            return sym, {}, ""

        with ThreadPoolExecutor(max_workers=6) as ex:
            futs = [ex.submit(worker_us_fin, sym) for sym, _ in us_items]
            done = 0
            for fut in as_completed(futs):
                sym, res, src_lbl = fut.result()
                if res:
                    us_fin_out[sym] = res
                    if src_lbl == "SEC":
                        sec_hits += 1
                    else:
                        yh_hits += 1
                done += 1
                if done % 100 == 0 or done == len(us_items):
                    print(f"[FIN-US] 進度 {done}/{len(us_items)} (成功={len(us_fin_out)} | SEC={sec_hits} Yahoo={yh_hits})")

        OUT_US_FIN.write_text(json.dumps({
            "version": "8.3", "market": "US",
            "updatedAt": datetime.now(TZ_TW).strftime("%Y-%m-%d %H:%M:%S CST"),
            "count": len(us_fin_out), "financials": us_fin_out,
        }, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
        print(f"[FIN-US DONE] 寫入 {OUT_US_FIN} ({OUT_US_FIN.stat().st_size / 1e6:.2f} MB) | 共 {len(us_fin_out)} 檔 (SEC={sec_hits}, Yahoo={yh_hits})")


def start_local_server(port: int = 8000):
    with socketserver.TCPServer(("", port), http.server.SimpleHTTPRequestHandler) as httpd:
        url = f"http://localhost:{port}"
        print(f"\n[SERVE] TW-Alpha v8.3 本機看盤已啟動：{url}（按 Ctrl+C 關閉）\n")
        try:
            webbrowser.open(url)
        except Exception:
            pass
        try:
            httpd.serve_forever()
        except KeyboardInterrupt:
            print("\n[SERVE] 已關閉伺服器。")


def main():
    parser = argparse.ArgumentParser(description="TW-Alpha v8.3 台美股終端資料更新引擎")
    parser.add_argument("--mode", choices=["all", "tw", "us", "fin", "tw_fin", "us_fin"], default="all")
    parser.add_argument("--limit", type=int, default=0)
    parser.add_argument("--workers", type=int, default=14)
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
        run_us_daily(client, limit=args.limit, workers=min(12, args.workers))
    if args.mode in ("all", "fin"):
        run_financials(client, market="both", limit=args.limit, workers=min(10, args.workers))
    elif args.mode == "tw_fin":
        run_financials(client, market="tw", limit=args.limit, workers=min(10, args.workers))
    elif args.mode == "us_fin":
        run_financials(client, market="us", limit=args.limit, workers=min(10, args.workers))

    print(f"[ALL DONE] 總耗時 {time.time() - t0:.1f} 秒")
    if args.serve:
        start_local_server(args.port)


if __name__ == "__main__":
    main()
