# tw-stock-tracker
tw-stock-tracker
tw-stock-tracker/
├── index.html                        # 把 tw_stock_tracker.html 改名成 index.html
├── data.json                         # 先上傳剛才的測試檔，之後由排程自動覆蓋
├── fetch_daily_data.py               # 盤後抓取與 VCP 運算的 Python 腳本
└── .github/
    └── workflows/
        └── daily_update.yml          # 週一～五 17:00 自動執行排程檔