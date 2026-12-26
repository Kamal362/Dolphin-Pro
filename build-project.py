import os

APP_PY = r'''import os
import io
import csv
import json
import time
import threading
from collections import deque
from datetime import datetime
from flask import Flask, render_template, request, jsonify, Response
import MetaTrader5 as mt5
import requests

app = Flask(__name__)

CONFIG_FILE = "config.json"
REPORT_FILE = "trades_report.json"
MAGIC_NUMBER = 20260401

KNOWN_SERVERS = [
    "Deriv-Demo",
    "Deriv-Server",
    "Deriv-Server-02",
    "DerivSVG-Server",
    "DerivBVI-Server",
    "DerivVU-Server",
    "Exness-MT5Trial",
    "Exness-MT5Trial2",
    "Exness-MT5Trial3",
    "Exness-MT5Trial4",
    "Exness-MT5Trial5",
    "Exness-MT5Trial6",
    "Exness-MT5Trial7",
    "Exness-MT5Real",
    "Exness-MT5Real2",
    "Exness-MT5Real3",
    "Exness-MT5Real4",
    "Exness-MT5Real5",
    "Exness-MT5Real6",
    "Exness-MT5Real7",
    "Exness-MT5Real8",
    "Exness-MT5Real9",
    "Exness-MT5Real10",
    "Exness-MT5Real11",
    "Exness-MT5Real12",
    "Exness-MT5Real14",
    "Exness-MT5Real15",
]

RECOMMENDED_DEFAULTS = {
    "atr_timeframe": "M1",
    "atr_period": 14,
    "atr_sl_multiplier": 1.2,
    "atr_tp_multiplier": 3.0,
    "atr_be_trigger_ratio": 0.50,
    "atr_be_lock_ratio": 0.20,
    "atr_trail_start_ratio": 0.80,
    "atr_trail_distance_ratio": 0.40,
    "pullback_min_profit_usd": 4.50,
    "pullback_retrace_ratio": 0.35,
    "max_lot_scale_mult": 1.0,
    "max_lot_cap": 0.20,
    "max_total_trades": 3,
    "daily_profit_target_usd": 0.0,
    "profit_lock_activate_usd": 3.00,
    "profit_lock_ratio": 0.60,
    "floor_min_profit_usd": 1.00,
    "max_drawdown_usd": 25.00,
    "max_trade_seconds": 600,
}

DEFAULT_CONFIG = {
    "account": "",
    "password": "",
    "server": "Deriv-Demo",
    "saved_accounts": [],
    "known_servers": list(KNOWN_SERVERS),
    "selected_symbols": [
        "Step Index",
        "Step Index 200",
        "Volatility 50 (1s) Index",
        "Volatility 50 Index",
        "Volatility 90 (1s) Index",
        "Volatility 25 (1s) Index"
    ],
    "strategy_mode": "pure_ticks",
    "use_bos_idm_whitelist": True,
    "bos_idm_allowed_pairs": "EURUSD,GBPUSD,XAUUSD,USDJPY,GBPJPY,NAS100,US30",
    "enforce_recommended_defaults": True,
    "invert_signals": False,
    "use_broker_min_lot": True,
    "auto_scale_by_confidence": False,
    "max_lot_scale_mult": 1.0,
    "auto_blacklist_losers": True,
    "require_min_impulse": True,
    "min_impulse_spread_mult": 1.5,
    "min_tick_consensus": 6,
    "loss_bias_lock_seconds": 120,
    "use_m5_filter": True,
    "use_breakeven_lock": True,
    "use_trailing_stop": True,
    "use_pullback_close": True,
    "pullback_min_profit_usd": 4.50,
    "pullback_retrace_ratio": 0.35,
    "use_stale_exit": True,
    "use_target_spread_guard": True,
    "max_spread_tp_ratio": 0.20,
    "max_trade_seconds": 600,
    "lot_size": 0.01,
    "auto_compound": False,
    "compound_step_usd": 1000.0,
    "max_lot_cap": 0.20,
    # --- Dynamic ATR Exit Settings ---
    "atr_timeframe": "M1",
    "atr_period": 14,
    "atr_sl_multiplier": 1.2,
    "atr_tp_multiplier": 3.0,
    "atr_be_trigger_ratio": 0.50,
    "atr_be_lock_ratio": 0.20,
    "atr_trail_start_ratio": 0.80,
    "atr_trail_distance_ratio": 0.40,
    # --- Continuous Daily Profit Protection ---
    "daily_profit_target_usd": 0.0,
    "profit_lock_activate_usd": 3.00,
    "profit_lock_ratio": 0.60,
    "floor_min_profit_usd": 1.00,
    "max_drawdown_usd": 25.00,
    "max_trades_per_pair": 1,
    "max_total_trades": 3,
    "cooldown_seconds": 20,
    "win_cooldown_seconds": 10,
    "tg_token": "",
    "tg_chat_id": "",
    "history_reset_timestamp": 0
}

BOS_MODE_SET = ("bos_trend", "bos_idm", "breaker_flip", "hybrid_bos_idm", "hybrid_all")
BOS_SYNTH_INCLUDE = ("VOLATILITY", "STEP INDEX", "JUMP")
BOS_SYNTH_EXCLUDE = ("BOOM", "CRASH", "RANGE BREAK", "DRIFT", "DEX")

cfg = DEFAULT_CONFIG.copy()
bot_running = False
bot_thread = None
connected = False
logs = deque(maxlen=1000)
tick_history = {}
symbol_cooldowns = {}
last_loss_bias = {}  # {symbol: {"dir": "BUY"|"SELL", "until": float}}
consec_losses = {}
blacklisted_symbols = set()
breakeven_armed = set()
position_peaks = {}
position_meta = {}
trade_history = []
total_trades_opened = 0
daily_start_equity = None
daily_peak_equity = None
daily_floor_equity = None
daily_start_date = None
floor_armed = False


def net_pos_profit(pos):
    return float(pos.profit) + float(getattr(pos, "swap", 0.0) or 0.0)


def record_loss_bias(symbol, side, hold_seconds=None):
    if symbol and side in ("BUY", "SELL"):
        ttl = float(hold_seconds if hold_seconds is not None else cfg.get("loss_bias_lock_seconds", 120))
        if ttl > 0:
            last_loss_bias[symbol] = {"dir": side, "until": time.time() + ttl}


def apply_recommended_if_enabled():
    if cfg.get("enforce_recommended_defaults", False):
        for k, v in RECOMMENDED_DEFAULTS.items():
            cfg[k] = v


def load_config():
    global cfg
    if os.path.exists(CONFIG_FILE):
        try:
            with open(CONFIG_FILE, "r", encoding="utf-8") as f:
                loaded = json.load(f)
            merged = DEFAULT_CONFIG.copy()
            merged.update(loaded)
            existing_srv = set(merged.get("known_servers", []))
            for s in KNOWN_SERVERS:
                existing_srv.add(s)
            merged["known_servers"] = sorted(existing_srv)
            cfg = merged
            apply_recommended_if_enabled()
        except Exception as e:
            add_log(f"Config load error: {e}")
    else:
        save_config()


def save_config():
    try:
        with open(CONFIG_FILE, "w", encoding="utf-8") as f:
            json.dump(cfg, f, indent=2)
    except Exception as e:
        add_log(f"Config save error: {e}")


def register_connected_account(info, password_used):
    acc_str = str(info.login)
    srv_str = str(info.server).strip()
    company = str(getattr(info, "company", "") or "").strip()

    servers = set(cfg.get("known_servers", []))
    servers.add(srv_str)
    cfg["known_servers"] = sorted(servers)

    saved = list(cfg.get("saved_accounts", []))
    updated = False
    for item in saved:
        if str(item.get("account")) == acc_str and str(item.get("server")) == srv_str:
            item["password"] = password_used
            item["company"] = company
            item["last_used"] = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            updated = True
            break
    if not updated:
        saved.append({
            "account": acc_str,
            "server": srv_str,
            "password": password_used,
            "company": company,
            "last_used": datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        })

    cfg["saved_accounts"] = saved
    cfg["account"] = acc_str
    cfg["server"] = srv_str
    if password_used:
        cfg["password"] = password_used
    save_config()


def classify_symbol(name, path=""):
    n = (name or "").upper()
    p = (path or "").upper()

    synth_keys = (
        "VOLATILITY", "BOOM", "CRASH", "JUMP", "STEP", "RANGE BREAK",
        "DRIFT", "DEX ", "V10", "V25", "V50", "V75", "V100", "SYNTHETIC", "DERIVED"
    )
    if any(k in n for k in synth_keys) or "SYNTHETIC" in p or "DERIVED" in p:
        return "synthetic"

    metal_keys = ("XAU", "XAG", "XPT", "XPD", "GOLD", "SILVER", "PLATINUM", "PALLADIUM", "METAL")
    if any(k in n for k in metal_keys) or "METAL" in p:
        return "metal"

    crypto_keys = (
        "BTC", "ETH", "LTC", "XRP", "BCH", "ADA", "DOT", "LINK", "BNB", "SOL",
        "DOGE", "AVAX", "MATIC", "AAVE", "UNI", "SNX", "BAT", "SHIB", "TRX",
        "XLM", "XMR", "ZEC", "DSH", "DASH", "EOS", "NEO", "IOT", "CRYPTO"
    )
    if any(k in n for k in crypto_keys) or "CRYPTO" in p:
        return "crypto"

    fx_ccys = {"EUR", "USD", "GBP", "JPY", "CHF", "CAD", "AUD", "NZD", "SGD", "HKD", "ZAR", "MXN", "TRY", "SEK", "NOK", "DKK", "PLN", "CNH", "CZK", "HUF"}
    clean = n.rstrip("M._-0123456789")
    if "FOREX" in p or "FX" in p or (len(clean) >= 6 and clean[:3] in fx_ccys and clean[3:6] in fx_ccys):
        return "forex"

    return "other"


def load_report():
    global trade_history, total_trades_opened
    if os.path.exists(REPORT_FILE):
        try:
            with open(REPORT_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict):
                trade_history = data.get("trades", [])
                total_trades_opened = int(data.get("total_trades_opened", len(trade_history)))
        except Exception as e:
            add_log(f"Report load error: {e}")


def save_report():
    try:
        with open(REPORT_FILE, "w", encoding="utf-8") as f:
            json.dump({
                "total_trades_opened": total_trades_opened,
                "trades": trade_history
            }, f, indent=2)
    except Exception as e:
        add_log(f"Report save error: {e}")


def send_telegram(msg):
    token = cfg.get("tg_token", "").strip()
    chat_id = cfg.get("tg_chat_id", "").strip()
    if not token or not chat_id:
        return
    try:
        url = f"https://api.telegram.org/bot{token}/sendMessage"
        requests.post(url, json={"chat_id": chat_id, "text": msg}, timeout=5)
    except Exception:
        pass


def add_log(message, notify_tg=False):
    ts = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    line = f"[{ts}] {message}"
    logs.appendleft(line)
    print(line, flush=True)
    if notify_tg:
        send_telegram(f"Dolphin Pro: {message}")


def reset_daily_equity_tracking(equity):
    global daily_start_equity, daily_peak_equity, daily_floor_equity, daily_start_date, floor_armed
    daily_start_date = datetime.now().date()
    daily_start_equity = float(equity)
    daily_peak_equity = float(equity)
    daily_floor_equity = None
    floor_armed = False


def connect_mt5(acc_override=None, pwd_override=None, srv_override=None):
    global connected
    acc = str(acc_override if acc_override is not None else cfg.get("account", "")).strip()
    pwd = str(pwd_override if pwd_override is not None else cfg.get("password", "")).strip()
    srv = str(srv_override if srv_override is not None else cfg.get("server", "Deriv-Demo")).strip()

    try:
        mt5.shutdown()
    except Exception:
        pass

    init_ok = False
    if acc and pwd and srv:
        try:
            acc_int = int(acc)
        except ValueError:
            add_log("Invalid account number (must be numeric).")
            connected = False
            return False, "Invalid account number (must be numeric)."

        init_ok = mt5.initialize(login=acc_int, password=pwd, server=srv, timeout=8000)
        if not init_ok:
            if mt5.initialize(timeout=8000):
                init_ok = mt5.login(login=acc_int, password=pwd, server=srv, timeout=8000)
    else:
        init_ok = mt5.initialize(timeout=8000)

    if not init_ok:
        err = mt5.last_error()
        add_log(f"MT5 connect failed for {acc} @ {srv}: {err}")
        connected = False
        return False, f"Connection failed ({srv}): {err}"

    info = mt5.account_info()
    if info is None:
        err = mt5.last_error()
        add_log(f"Could not read MT5 account info: {err}")
        connected = False
        return False, f"Could not read MT5 account info: {err}"

    connected = True
    reset_daily_equity_tracking(info.equity)
    register_connected_account(info, pwd)
    add_log(f"Connected to {info.company} | {info.server} | Account {info.login} | Equity ${info.equity:.2f}")
    return True, ""


def sync_mt5_history_deals():
    global total_trades_opened
    reset_ts = float(cfg.get("history_reset_timestamp", 0) or 0)
    from_dt = datetime.fromtimestamp(reset_ts) if reset_ts > 0 else datetime(2026, 1, 1)
    to_dt = datetime.now()
    deals = mt5.history_deals_get(from_dt, to_dt)
    if not deals:
        return

    existing_tickets = {int(t["ticket"]) for t in trade_history if t.get("ticket") is not None}
    added = 0

    for d in deals:
        if d.magic != MAGIC_NUMBER or d.entry not in (1, 2, 3):
            continue
        if reset_ts > 0 and d.time <= reset_ts:
            continue
        pos_id = int(d.position_id)
        if pos_id in existing_tickets:
            continue

        profit = round(float(d.profit + d.swap + d.commission), 2)
        side = "BUY" if d.type == mt5.DEAL_TYPE_SELL else "SELL"
        comment = d.comment or ""
        if "PullbackLock" in comment:
            reason = "PullbackLock"
        elif "ProfitFloorLock" in comment:
            reason = "ProfitFloorLock"
        elif "StaleTimeExit" in comment:
            reason = "StaleTimeExit"
        elif "EmergencyProfitClose" in comment:
            reason = "EmergencyProfitClose"
        elif "DailyTargetLock" in comment:
            reason = "DailyTargetLock"
        else:
            reason = "ServerTP" if profit > 0 else "ServerSL"

        meta = position_meta.pop(pos_id, {})
        position_peaks.pop(pos_id, None)
        breakeven_armed.discard(pos_id)

        if profit < 0:
            record_loss_bias(d.symbol, side)
            consec_losses[d.symbol] = consec_losses.get(d.symbol, 0) + 1
            if cfg.get("auto_blacklist_losers", True) and consec_losses[d.symbol] >= 3:
                blacklisted_symbols.add(d.symbol)
        else:
            consec_losses[d.symbol] = 0

        entry = {
            "ticket": pos_id,
            "symbol": d.symbol,
            "type": side,
            "volume": round(float(d.volume), 4),
            "profit": profit,
            "reason": reason,
            "confidence": round(float(meta.get("confidence", 0.0)), 2),
            "closed_at": datetime.fromtimestamp(d.time).strftime("%Y-%m-%d %H:%M:%S")
        }
        trade_history.append(entry)
        existing_tickets.add(pos_id)
        added += 1

    open_bot = [p for p in (mt5.positions_get() or []) if p.magic == MAGIC_NUMBER]
    min_opened = len(trade_history) + len(open_bot)
    if total_trades_opened < min_opened:
        total_trades_opened = min_opened

    if added > 0:
        save_report()
        add_log(f"MT5 HISTORY SYNC: Recovered {added} missing closed trade(s) into report.")


def get_lot_for_symbol(symbol, confidence=0.5):
    info = mt5.symbol_info(symbol)
    if not info:
        return None
    vol_min = info.volume_min
    vol_max = info.volume_max
    vol_step = info.volume_step

    if cfg.get("use_broker_min_lot", True):
        lot = vol_min
        if cfg.get("auto_scale_by_confidence", False) and not cfg.get("enforce_recommended_defaults", False):
            max_mult = max(1.0, float(cfg.get("max_lot_scale_mult", 1.0)))
            if confidence >= 0.85:
                mult = max_mult
            elif confidence >= 0.72:
                mult = min(max_mult, 1.5)
            else:
                mult = 1.0
            lot = vol_min * mult
    else:
        lot = float(cfg.get("lot_size", vol_min))
        if cfg.get("auto_compound", False):
            acc = mt5.account_info()
            step_usd = max(float(cfg.get("compound_step_usd", 1000.0)), 100.0)
            if acc:
                lot *= max(1.0, acc.balance / step_usd)
            lot = min(lot, float(cfg.get("max_lot_cap", 0.20)))

    steps = round(lot / vol_step)
    lot = max(vol_min, min(vol_max, steps * vol_step))
    lot = min(lot, float(cfg.get("max_lot_cap", vol_max)))
    lot = max(vol_min, lot)
    return round(lot, 4)


def compute_rsi(closes, period=14):
    if len(closes) < period + 1:
        return 50.0
    gains, losses = [], []
    for i in range(1, len(closes)):
        diff = closes[i] - closes[i - 1]
        gains.append(max(diff, 0.0))
        losses.append(max(-diff, 0.0))
    avg_gain = sum(gains[-period:]) / period
    avg_loss = sum(losses[-period:]) / period
    if avg_loss == 0:
        return 100.0
    rs = avg_gain / avg_loss
    return 100.0 - (100.0 / (1.0 + rs))


def compute_ema(values, period):
    if not values or len(values) < period:
        return values[-1] if values else 0.0
    k = 2.0 / (period + 1)
    ema = sum(values[:period]) / period
    for v in values[period:]:
        ema = (v * k) + (ema * (1.0 - k))
    return ema


def get_m5_bias(symbol):
    rates = mt5.copy_rates_from_pos(symbol, mt5.TIMEFRAME_M5, 0, 25)
    if rates is None or len(rates) < 20:
        return "NEUTRAL"
    closes = [r['close'] for r in rates]
    ema_fast = compute_ema(closes, 8)
    ema_slow = compute_ema(closes, 20)
    if ema_fast > ema_slow:
        return "BULL"
    if ema_fast < ema_slow:
        return "BEAR"
    return "NEUTRAL"


def get_symbol_atr(symbol, period=14, tf_str="M1"):
    tf_map = {"M1": mt5.TIMEFRAME_M1, "M5": mt5.TIMEFRAME_M5, "M15": mt5.TIMEFRAME_M15}
    timeframe = tf_map.get(tf_str, mt5.TIMEFRAME_M1)
    rates = mt5.copy_rates_from_pos(symbol, timeframe, 0, period + 2)
    if rates is None or len(rates) < period + 1:
        return None
    true_ranges = []
    for i in range(1, len(rates) - 1):
        high, low, prev_close = rates[i]['high'], rates[i]['low'], rates[i - 1]['close']
        true_ranges.append(max(high - low, abs(high - prev_close), abs(low - prev_close)))
    if len(true_ranges) < period:
        return None
    return sum(true_ranges[-period:]) / period


def is_bos_respecting_symbol(symbol):
    sym_u = (symbol or "").upper()
    if any(ex in sym_u for ex in BOS_SYNTH_EXCLUDE):
        return False
    raw = str(cfg.get("bos_idm_allowed_pairs", "")).upper()
    allowed = [x.strip() for x in raw.split(",") if x.strip()]
    if any(p in sym_u for p in allowed):
        return True
    if any(inc in sym_u for inc in BOS_SYNTH_INCLUDE):
        return True
    return False


def is_bos_pair_allowed(symbol):
    if not cfg.get("use_bos_idm_whitelist", True):
        return True
    return is_bos_respecting_symbol(symbol)


def detect_and_add_bos_synthetics():
    """Scan broker symbols for BOS+IDM respecting synthetics and add them to selected_symbols."""
    if not connected:
        return []
    syms = mt5.symbols_get() or []
    current = set(cfg.get("selected_symbols", []))
    added = []
    for s in syms:
        name = s.name
        name_u = name.upper()
        if any(ex in name_u for ex in BOS_SYNTH_EXCLUDE):
            continue
        if any(inc in name_u for inc in BOS_SYNTH_INCLUDE):
            if name not in current:
                current.add(name)
                added.append(name)
    if added:
        cfg["selected_symbols"] = sorted(current)
        save_config()
        add_log(f"BOS/IDM AUTO-DETECT: Added {len(added)} synthetic pair(s): {', '.join(added[:10])}{'...' if len(added) > 10 else ''}")
    return added


def get_auto_route_strategy(symbol):
    """Pick the single best-fitting strategy for the given symbol's market behavior."""
    sym_u = (symbol or "").upper()

    # 1. Spike / mean-reverting synthetics -> EMA Pullback avoids fake BOS triggers
    if any(ex in sym_u for ex in BOS_SYNTH_EXCLUDE):
        return "ema_pullback"

    # 2. Clean algorithmic synthetics -> Trend-Following BOS
    if any(inc in sym_u for inc in BOS_SYNTH_INCLUDE):
        return "bos_trend"

    # 3. FX, Metals, Major Indices -> Hybrid BOS + IDM (with M5 bias)
    return "hybrid_bos_idm"


def detect_bos_idm_strategy(symbol, mode):
    if not is_bos_pair_allowed(symbol):
        return None, 0.0

    rates = mt5.copy_rates_from_pos(symbol, mt5.TIMEFRAME_M1, 0, 50)
    if rates is None or len(rates) < 35:
        return None, 0.0

    highs = [r['high'] for r in rates]
    lows = [r['low'] for r in rates]
    closes = [r['close'] for r in rates]
    opens = [r['open'] for r in rates]

    prior_high = max(highs[-30:-6])
    prior_low = min(lows[-30:-6])
    last_close = closes[-2]
    cur_high, cur_low, cur_close, cur_open = highs[-2], lows[-2], closes[-2], opens[-2]

    recent_bos_bull = any(closes[i] > prior_high for i in range(-8, -2))
    recent_bos_bear = any(closes[i] < prior_low for i in range(-8, -2))

    idm_bull = min(lows[-6:-2])
    idm_bear = max(highs[-6:-2])

    bull_idm_swept = (cur_low < idm_bull and cur_close > idm_bull)
    bear_idm_swept = (cur_high > idm_bear and cur_close < idm_bear)

    bull_breaker = recent_bos_bull and cur_low <= prior_high and cur_close > prior_high
    bear_breaker = recent_bos_bear and cur_high >= prior_low and cur_close < prior_low

    bias = get_m5_bias(symbol) if cfg.get("use_m5_filter", True) else "BOTH"
    raw_sig, score = None, 0.0

    if mode == "bos_trend":
        if recent_bos_bull and bias in ("BULL", "BOTH") and cur_close > cur_open and last_close > prior_high:
            raw_sig, score = "BUY", 0.72
        elif recent_bos_bear and bias in ("BEAR", "BOTH") and cur_close < cur_open and last_close < prior_low:
            raw_sig, score = "SELL", 0.72

    elif mode == "bos_idm":
        if recent_bos_bull and bull_idm_swept:
            raw_sig, score = "BUY", 0.85
        elif recent_bos_bear and bear_idm_swept:
            raw_sig, score = "SELL", 0.85

    elif mode == "breaker_flip":
        if bull_breaker and cur_close > cur_open:
            raw_sig, score = "BUY", 0.80
        elif bear_breaker and cur_close < cur_open:
            raw_sig, score = "SELL", 0.80

    elif mode == "hybrid_bos_idm":
        if recent_bos_bull and bull_idm_swept and bias in ("BULL", "BOTH"):
            raw_sig, score = "BUY", 0.88
        elif recent_bos_bear and bear_idm_swept and bias in ("BEAR", "BOTH"):
            raw_sig, score = "SELL", 0.88

    elif mode == "hybrid_all":
        if recent_bos_bull and bull_idm_swept and bull_breaker and bias in ("BULL", "BOTH"):
            raw_sig, score = "BUY", 0.95
        elif recent_bos_bear and bear_idm_swept and bear_breaker and bias in ("BEAR", "BOTH"):
            raw_sig, score = "SELL", 0.95

    if raw_sig and cfg.get("invert_signals", False):
        raw_sig = "SELL" if raw_sig == "BUY" else "BUY"
    return raw_sig, score


def detect_tick_consensus(symbol, use_m1_ema_gate=False):
    tick = mt5.symbol_info_tick(symbol)
    if not tick:
        return None, 0.0
    mid = (tick.ask + tick.bid) / 2.0
    spread = max(tick.ask - tick.bid, 0.0)
    buf = tick_history.setdefault(symbol, deque(maxlen=15))
    if not buf or buf[-1] != mid:
        buf.append(mid)

    min_consensus = max(3, int(cfg.get("min_tick_consensus", 6)))
    window = max(min_consensus + 2, 8)
    if len(buf) < window:
        return None, 0.0

    recent = list(buf)[-window:]
    ups = sum(1 for i in range(1, len(recent)) if recent[i] > recent[i - 1])
    downs = sum(1 for i in range(1, len(recent)) if recent[i] < recent[i - 1])
    net_move = abs(recent[-1] - recent[0])

    if cfg.get("require_min_impulse", True) and spread > 0:
        min_imp = spread * float(cfg.get("min_impulse_spread_mult", 1.5))
        if net_move < min_imp:
            return None, 0.0

    raw_sig = None
    score = 0.0
    if ups >= min_consensus and recent[-1] > recent[0]:
        raw_sig = "BUY"
        score = round(min(1.0, 0.55 + (ups / max(len(recent) - 1, 1)) * 0.45), 2)
    elif downs >= min_consensus and recent[-1] < recent[0]:
        raw_sig = "SELL"
        score = round(min(1.0, 0.55 + (downs / max(len(recent) - 1, 1)) * 0.45), 2)

    if not raw_sig:
        return None, 0.0

    if use_m1_ema_gate:
        m1_rates = mt5.copy_rates_from_pos(symbol, mt5.TIMEFRAME_M1, 0, 25)
        if m1_rates is not None and len(m1_rates) >= 20:
            closes = [r['close'] for r in m1_rates]
            ema20 = compute_ema(closes, 20)
            if raw_sig == "BUY" and mid < ema20:
                return None, 0.0
            if raw_sig == "SELL" and mid > ema20:
                return None, 0.0

    if cfg.get("invert_signals", False):
        raw_sig = "SELL" if raw_sig == "BUY" else "BUY"

    # Block repeating the same direction that recently closed at a loss on this asset
    bias_lock = last_loss_bias.get(symbol)
    if bias_lock and time.time() < bias_lock["until"] and raw_sig == bias_lock["dir"]:
        return None, 0.0

    return raw_sig, score


def detect_pullback_entry(symbol):
    tick = mt5.symbol_info_tick(symbol)
    if not tick:
        return None, 0.0
    mid = (tick.ask + tick.bid) / 2.0
    buf = tick_history.setdefault(symbol, deque(maxlen=15))
    if not buf or buf[-1] != mid:
        buf.append(mid)
    if len(buf) < 4:
        return None, 0.0

    m1_rates = mt5.copy_rates_from_pos(symbol, mt5.TIMEFRAME_M1, 0, 30)
    if m1_rates is None or len(m1_rates) < 22:
        return None, 0.0
    closes = [r['close'] for r in m1_rates]
    ema_fast = compute_ema(closes, 9)
    ema_slow = compute_ema(closes, 21)
    rsi = compute_rsi(closes, 14)
    atr = get_symbol_atr(symbol, period=int(cfg.get("atr_period", 14)), tf_str=cfg.get("atr_timeframe", "M1"))
    if not atr or atr <= 0:
        return None, 0.0

    bias = get_m5_bias(symbol) if cfg.get("use_m5_filter", True) else "BOTH"
    dist_to_ema = mid - ema_fast
    ticks = list(buf)
    turning_up = ticks[-1] > ticks[-2] and ticks[-2] <= ticks[-3]
    turning_down = ticks[-1] < ticks[-2] and ticks[-2] >= ticks[-3]

    raw_sig, score = None, 0.0
    if bias in ("BULL", "BOTH") and ema_fast > ema_slow and 35 <= rsi <= 62:
        if (-0.6 * atr) <= dist_to_ema <= (0.35 * atr) and turning_up:
            raw_sig = "BUY"
            prox = max(0.0, 1.0 - abs(dist_to_ema) / max(atr, 1e-9))
            score = round(min(1.0, 0.55 + prox * 0.30 + (0.15 if bias == "BULL" else 0.0)), 2)

    elif bias in ("BEAR", "BOTH") and ema_fast < ema_slow and 38 <= rsi <= 65:
        if (-0.35 * atr) <= dist_to_ema <= (0.6 * atr) and turning_down:
            raw_sig = "SELL"
            prox = max(0.0, 1.0 - abs(dist_to_ema) / max(atr, 1e-9))
            score = round(min(1.0, 0.55 + prox * 0.30 + (0.15 if bias == "BEAR" else 0.0)), 2)

    if raw_sig and cfg.get("invert_signals", False):
        raw_sig = "SELL" if raw_sig == "BUY" else "BUY"
    return raw_sig, score


def detect_entry(symbol):
    mode = str(cfg.get("strategy_mode", "pure_ticks")).lower()
    if mode == "auto_route":
        mode = get_auto_route_strategy(symbol)
    if mode in BOS_MODE_SET:
        return detect_bos_idm_strategy(symbol, mode)
    if mode == "ema_pullback":
        return detect_pullback_entry(symbol)
    if mode == "hybrid":
        return detect_tick_consensus(symbol, use_m1_ema_gate=True)
    return detect_tick_consensus(symbol, use_m1_ema_gate=False)


def get_filling_mode(info):
    if info is None:
        return mt5.ORDER_FILLING_FOK
    filling = info.filling_mode
    if filling & 1:
        return mt5.ORDER_FILLING_FOK
    if filling & 2:
        return mt5.ORDER_FILLING_IOC
    return mt5.ORDER_FILLING_RETURN


def open_trade(symbol, direction, lot, confidence=0.5):
    global total_trades_opened
    info = mt5.symbol_info(symbol)
    tick = mt5.symbol_info_tick(symbol)
    if not info or not tick:
        return False
    digits, point = info.digits, info.point
    spread_price = max(tick.ask - tick.bid, 0.0)
    broker_level = max(getattr(info, "trade_stops_level", 0), getattr(info, "trade_freeze_level", 0))
    min_stop_dist = (broker_level * point) + (spread_price * 2.0) + (point * 10)
    atr = get_symbol_atr(symbol, period=int(cfg.get("atr_period", 14)), tf_str=cfg.get("atr_timeframe", "M1"))
    if atr is None or atr <= 0:
        add_log(f"SKIP {symbol}: unable to calculate ATR.")
        symbol_cooldowns[symbol] = time.time() + 10
        return False
    sl_dist = max(atr * float(cfg.get("atr_sl_multiplier", 1.2)), min_stop_dist)
    tp_dist = max(atr * float(cfg.get("atr_tp_multiplier", 3.0)), min_stop_dist)
    max_spread_ratio = float(cfg.get("max_spread_tp_ratio", 0.20))
    if cfg.get("use_target_spread_guard", True) and tp_dist > 0 and spread_price >= (tp_dist * max_spread_ratio):
        symbol_cooldowns[symbol] = time.time() + 10
        add_log(f"SPREAD GUARD {symbol}: spread {spread_price:.{digits}f} >= {int(max_spread_ratio*100)}% of TP {tp_dist:.{digits}f}")
        return False
    if direction == "BUY":
        order_type, entry_price = mt5.ORDER_TYPE_BUY, tick.ask
        sl_price = round(min(entry_price - sl_dist, tick.bid - min_stop_dist), digits)
        tp_price = round(max(entry_price + tp_dist, tick.ask + min_stop_dist), digits)
    else:
        order_type, entry_price = mt5.ORDER_TYPE_SELL, tick.bid
        sl_price = round(max(entry_price + sl_dist, tick.ask + min_stop_dist), digits)
        tp_price = round(min(entry_price - tp_dist, tick.bid - min_stop_dist), digits)
    mode = str(cfg.get("strategy_mode", "pure_ticks"))
    active_mode = get_auto_route_strategy(symbol) if mode == "auto_route" else mode
    request = {
        "action": mt5.TRADE_ACTION_DEAL, "symbol": symbol, "volume": float(lot), "type": order_type,
        "price": entry_price, "sl": sl_price, "tp": tp_price, "deviation": 30, "magic": MAGIC_NUMBER,
        "comment": f"DolphinPro_{active_mode[:6]}", "type_time": mt5.ORDER_TIME_GTC, "type_filling": get_filling_mode(info),
    }
    result = mt5.order_send(request)
    if result is None or result.retcode != mt5.TRADE_RETCODE_DONE:
        err = result.comment if result else mt5.last_error()
        symbol_cooldowns[symbol] = time.time() + 12
        add_log(f"ORDER FAILED {symbol} {direction} (lot={lot}): {err}")
        return False
    ticket = result.order
    total_trades_opened += 1
    position_meta[ticket] = {"confidence": confidence, "opened_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S")}
    save_report()
    add_log(f"OPEN [{active_mode}] {direction} {symbol} lot={lot} (conf={int(confidence*100)}%) @ {entry_price:.{digits}f} | SL={sl_price:.{digits}f} | TP={tp_price:.{digits}f}", notify_tg=True)
    return True


def modify_position_sl(pos, new_sl):
    info = mt5.symbol_info(pos.symbol)
    tick = mt5.symbol_info_tick(pos.symbol)
    if not info or not tick:
        return False
    point, spread = info.point, max(tick.ask - tick.bid, 0.0)
    min_dist = max(getattr(info, "trade_stops_level", 0), getattr(info, "trade_freeze_level", 0)) * point + spread
    if pos.type == mt5.ORDER_TYPE_BUY and (tick.bid - new_sl) < min_dist:
        return False
    if pos.type == mt5.ORDER_TYPE_SELL and (new_sl - tick.ask) < min_dist:
        return False
    res = mt5.order_send({"action": mt5.TRADE_ACTION_SLTP, "position": pos.ticket, "symbol": pos.symbol, "sl": round(new_sl, info.digits), "tp": pos.tp})
    return res is not None and res.retcode == mt5.TRADE_RETCODE_DONE


def record_closed_trade(symbol, side, volume, profit, reason, ticket=None, confidence=0.0):
    if ticket is not None and any(t.get("ticket") == ticket for t in trade_history):
        return
    trade_history.append({
        "ticket": ticket, "symbol": symbol, "type": side, "volume": float(volume),
        "profit": round(float(profit), 2), "reason": reason,
        "confidence": round(float(confidence), 2), "closed_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    })
    save_report()


def close_trade(pos, reason="Manual", loss_cooldown_sec=20):
    info = mt5.symbol_info(pos.symbol)
    tick = mt5.symbol_info_tick(pos.symbol)
    if not tick:
        return False
    if pos.type == mt5.ORDER_TYPE_BUY:
        order_type, price, side = mt5.ORDER_TYPE_SELL, tick.bid, "BUY"
    else:
        order_type, price, side = mt5.ORDER_TYPE_BUY, tick.ask, "SELL"
    res = mt5.order_send({
        "action": mt5.TRADE_ACTION_DEAL, "position": pos.ticket, "symbol": pos.symbol,
        "volume": pos.volume, "type": order_type, "price": price, "deviation": 30,
        "magic": MAGIC_NUMBER, "comment": f"Close_{reason}", "type_time": mt5.ORDER_TIME_GTC,
        "type_filling": get_filling_mode(info),
    })
    if res is None or res.retcode != mt5.TRADE_RETCODE_DONE:
        add_log(f"CLOSE FAILED {pos.symbol} #{pos.ticket}: {res.comment if res else mt5.last_error()}")
        return False
    meta = position_meta.pop(pos.ticket, {})
    position_peaks.pop(pos.ticket, None)
    breakeven_armed.discard(pos.ticket)
    profit = round(net_pos_profit(pos), 2)
    record_closed_trade(pos.symbol, side, pos.volume, profit, reason, pos.ticket, meta.get("confidence", 0.0))
    if profit < 0:
        record_loss_bias(pos.symbol, side)
        symbol_cooldowns[pos.symbol] = time.time() + loss_cooldown_sec
        consec_losses[pos.symbol] = consec_losses.get(pos.symbol, 0) + 1
        add_log(f"CLOSED [{reason}] {pos.symbol} (${profit:.2f}) | Locked {side} bias", notify_tg=True)
        if cfg.get("auto_blacklist_losers", True) and consec_losses[pos.symbol] >= 3:
            blacklisted_symbols.add(pos.symbol)
            add_log(f"BLACKLISTED {pos.symbol} after 3 consecutive losses.", notify_tg=True)
    else:
        consec_losses[pos.symbol] = 0
        symbol_cooldowns[pos.symbol] = time.time() + float(cfg.get("win_cooldown_seconds", 10))
        add_log(f"BANKED [{reason}] {pos.symbol} (+${profit:.2f})", notify_tg=True)
    return True


def compute_stats():
    total = len(trade_history)
    wins = [t for t in trade_history if t["profit"] > 0]
    losses = [t for t in trade_history if t["profit"] < 0]
    gross_profit = sum(t["profit"] for t in wins)
    gross_loss = abs(sum(t["profit"] for t in losses))
    net_pnl = sum(t["profit"] for t in trade_history)
    win_rate = (len(wins) / total * 100.0) if total > 0 else 0.0
    profit_factor = (gross_profit / gross_loss) if gross_loss > 0 else (99.9 if gross_profit > 0 else 0.0)
    by_symbol = {}
    for t in trade_history:
        s = t["symbol"]
        b = by_symbol.setdefault(s, {"symbol": s, "trades": 0, "wins": 0, "pnl": 0.0})
        b["trades"] += 1
        if t["profit"] > 0:
            b["wins"] += 1
        b["pnl"] = round(b["pnl"] + t["profit"], 2)
    sym_list = sorted(by_symbol.values(), key=lambda x: x["pnl"], reverse=True)
    for b in sym_list:
        b["win_rate"] = round((b["wins"] / b["trades"] * 100.0) if b["trades"] else 0.0, 1)
    return {
        "total_opened": total_trades_opened, "total_closed": total, "wins": len(wins), "losses": len(losses),
        "win_rate": round(win_rate, 1), "net_pnl": round(net_pnl, 2),
        "gross_profit": round(gross_profit, 2), "gross_loss": round(gross_loss, 2),
        "profit_factor": round(profit_factor, 2), "by_symbol": sym_list,
        "recent_trades": list(reversed(trade_history[-100:]))
    }


def trading_worker():
    global bot_running, daily_start_equity, daily_peak_equity, daily_floor_equity, daily_start_date, floor_armed
    add_log(f"Dolphin Pro worker started (Strategy: {cfg.get('strategy_mode', 'pure_ticks')}).", notify_tg=True)
    while bot_running:
        try:
            acc = mt5.account_info()
            if acc is None:
                time.sleep(2)
                continue
            today = datetime.now().date()
            if daily_start_date != today or daily_start_equity is None:
                reset_daily_equity_tracking(acc.equity)

            # Update High-Water Mark & Dynamic Daily Profit Floor
            if acc.equity > daily_peak_equity:
                daily_peak_equity = acc.equity
            gained_peak = daily_peak_equity - daily_start_equity
            lock_activate = float(cfg.get("profit_lock_activate_usd", 3.00))
            lock_ratio = max(0.10, min(0.95, float(cfg.get("profit_lock_ratio", 0.60))))
            min_bank_usd = float(cfg.get("floor_min_profit_usd", 1.00))

            if gained_peak >= lock_activate:
                candidate_floor = daily_start_equity + (gained_peak * lock_ratio)
                if daily_floor_equity is None or candidate_floor > daily_floor_equity:
                    daily_floor_equity = candidate_floor
                if acc.equity > daily_floor_equity:
                    floor_armed = True

            max_dd = float(cfg.get("max_drawdown_usd", 25.0))
            if (daily_start_equity - acc.equity) >= max_dd:
                add_log(f"DAILY DRAWDOWN LIMIT HIT (${max_dd:.2f}). Stopping Dolphin Pro.", notify_tg=True)
                bot_running = False
                break

            daily_target = float(cfg.get("daily_profit_target_usd", 0.0))
            if daily_target > 0 and (acc.equity - daily_start_equity) >= daily_target:
                gained = round(acc.equity - daily_start_equity, 2)
                add_log(f"DAILY PROFIT TARGET HIT (+${gained:.2f} >= ${daily_target:.2f}). Stopping Dolphin Pro.", notify_tg=True)
                bot_running = False
                break

            sync_mt5_history_deals()
            positions = mt5.positions_get() or []
            bot_positions = [p for p in positions if p.magic == MAGIC_NUMBER]

            if floor_armed and daily_floor_equity is not None and acc.equity <= daily_floor_equity and bot_positions:
                profitable = [p for p in bot_positions if net_pos_profit(p) >= min_bank_usd]
                if profitable:
                    banked = 0.0
                    for p in profitable:
                        pv = net_pos_profit(p)
                        if close_trade(p, reason="ProfitFloorLock", loss_cooldown_sec=float(cfg.get("cooldown_seconds", 20))):
                            banked += pv
                    if banked > 0:
                        locked_gain = daily_floor_equity - daily_start_equity
                        add_log(f"PROFIT FLOOR HIT (+${locked_gain:.2f} floor). Banked +${banked:.2f} & re-scouting!", notify_tg=True)
                        bot_positions = [p for p in (mt5.positions_get() or []) if p.magic == MAGIC_NUMBER]
                floor_armed = False

            active_counts = {}
            for p in bot_positions:
                active_counts[p.symbol] = active_counts.get(p.symbol, 0) + 1
            bot_open_total = len(bot_positions)

            use_be = cfg.get("use_breakeven_lock", True)
            be_trigger_ratio = float(cfg.get("atr_be_trigger_ratio", 0.50))
            be_lock_ratio = float(cfg.get("atr_be_lock_ratio", 0.20))
            use_trail = cfg.get("use_trailing_stop", True)
            trail_start_ratio = float(cfg.get("atr_trail_start_ratio", 0.80))
            trail_dist_ratio = float(cfg.get("atr_trail_distance_ratio", 0.40))
            use_pullback = cfg.get("use_pullback_close", True)
            pb_min_profit = float(cfg.get("pullback_min_profit_usd", 4.50))
            pb_retrace = float(cfg.get("pullback_retrace_ratio", 0.35))
            use_stale = cfg.get("use_stale_exit", True)
            max_dur = float(cfg.get("max_trade_seconds", 600))
            cooldown_sec = float(cfg.get("cooldown_seconds", 20))

            for pos in bot_positions:
                tick = mt5.symbol_info_tick(pos.symbol)
                info = mt5.symbol_info(pos.symbol)
                if not tick or not info:
                    continue
                net_pnl = net_pos_profit(pos)
                pk = position_peaks.setdefault(pos.ticket, {
                    "peak_profit": net_pnl, "last_profit": net_pnl, "symbol": pos.symbol,
                    "type": "BUY" if pos.type == mt5.ORDER_TYPE_BUY else "SELL", "volume": pos.volume
                })
                pk["last_profit"] = net_pnl
                if net_pnl > pk["peak_profit"]:
                    pk["peak_profit"] = net_pnl

                if use_pullback and pk["peak_profit"] >= pb_min_profit and net_pnl > 0:
                    if net_pnl <= pk["peak_profit"] * (1.0 - pb_retrace):
                        if close_trade(pos, reason="PullbackLock", loss_cooldown_sec=cooldown_sec):
                            active_counts[pos.symbol] = max(0, active_counts.get(pos.symbol, 1) - 1)
                            bot_open_total = max(0, bot_open_total - 1)
                            continue

                if pos.type == mt5.ORDER_TYPE_BUY and pos.tp > pos.price_open:
                    tp_dist = pos.tp - pos.price_open
                    progress = tick.bid - pos.price_open
                    if use_be and pos.ticket not in breakeven_armed and progress >= (tp_dist * be_trigger_ratio):
                        be_sl_price = pos.price_open + (tp_dist * be_lock_ratio)
                        if modify_position_sl(pos, be_sl_price):
                            breakeven_armed.add(pos.ticket)
                            add_log(f"BE LOCKED {pos.symbol} #{pos.ticket} SL -> {be_sl_price:.{info.digits}f}")
                    elif use_trail and pos.ticket in breakeven_armed and progress >= (tp_dist * trail_start_ratio):
                        trail_sl = round(tick.bid - (tp_dist * trail_dist_ratio), info.digits)
                        if trail_sl > pos.sl + (info.point * 2):
                            if modify_position_sl(pos, trail_sl):
                                add_log(f"TRAIL LOCKED {pos.symbol} #{pos.ticket} SL -> {trail_sl:.{info.digits}f}")

                elif pos.type == mt5.ORDER_TYPE_SELL and 0 < pos.tp < pos.price_open:
                    tp_dist = pos.price_open - pos.tp
                    progress = pos.price_open - tick.ask
                    if use_be and pos.ticket not in breakeven_armed and progress >= (tp_dist * be_trigger_ratio):
                        be_sl_price = pos.price_open - (tp_dist * be_lock_ratio)
                        if modify_position_sl(pos, be_sl_price):
                            breakeven_armed.add(pos.ticket)
                            add_log(f"BE LOCKED {pos.symbol} #{pos.ticket} SL -> {be_sl_price:.{info.digits}f}")
                    elif use_trail and pos.ticket in breakeven_armed and progress >= (tp_dist * trail_start_ratio):
                        trail_sl = round(tick.ask + (tp_dist * trail_dist_ratio), info.digits)
                        if (pos.sl == 0 or trail_sl < pos.sl - (info.point * 2)):
                            if modify_position_sl(pos, trail_sl):
                                add_log(f"TRAIL LOCKED {pos.symbol} #{pos.ticket} SL -> {trail_sl:.{info.digits}f}")

                if use_stale and (time.time() - pos.time) >= max_dur and pos.ticket not in breakeven_armed and net_pnl <= 0:
                    if close_trade(pos, reason="StaleTimeExit", loss_cooldown_sec=cooldown_sec):
                        active_counts[pos.symbol] = max(0, active_counts.get(pos.symbol, 1) - 1)
                        bot_open_total = max(0, bot_open_total - 1)

            max_total = int(cfg.get("max_total_trades", 3))
            max_per_pair = int(cfg.get("max_trades_per_pair", 1))
            selected = list(cfg.get("selected_symbols", []))
            if bot_open_total < max_total:
                for sym in selected:
                    if bot_open_total >= max_total:
                        break
                    if sym in blacklisted_symbols or time.time() < symbol_cooldowns.get(sym, 0) or active_counts.get(sym, 0) >= max_per_pair:
                        continue
                    mt5.symbol_select(sym, True)
                    sig, conf = detect_entry(sym)
                    if sig in ("BUY", "SELL"):
                        lot = get_lot_for_symbol(sym, confidence=conf)
                        if lot and open_trade(sym, sig, lot, confidence=conf):
                            active_counts[sym] = active_counts.get(sym, 0) + 1
                            bot_open_total += 1
                            symbol_cooldowns[sym] = time.time() + 10
        except Exception as e:
            add_log(f"Worker error: {e}")
        time.sleep(0.5)
    add_log("Dolphin Pro worker stopped.", notify_tg=True)


@app.route("/")
def index():
    return render_template("index.html")


@app.route("/api/connect", methods=["POST"])
def api_connect():
    data = request.json or {}
    acc = str(data.get("account", "")).strip()
    pwd = str(data.get("password", "")).strip()
    srv = str(data.get("server", "Deriv-Demo")).strip()
    ok, err = connect_mt5(acc, pwd, srv)
    if ok:
        sync_mt5_history_deals()
        info = mt5.account_info()
        return jsonify({
            "ok": True,
            "login": info.login if info else "",
            "server": info.server if info else "",
            "company": getattr(info, "company", "") if info else "",
            "saved_accounts": cfg.get("saved_accounts", []),
            "known_servers": cfg.get("known_servers", [])
        })
    return jsonify({"ok": False, "error": err})


@app.route("/api/status", methods=["GET"])
def api_status():
    if connected and not bot_running:
        sync_mt5_history_deals()
    acc = mt5.account_info() if connected else None
    positions, floating_pnl = [], 0.0
    if connected:
        for p in (mt5.positions_get() or []):
            if p.magic == MAGIC_NUMBER:
                pk = position_peaks.get(p.ticket, {})
                net_pnl = net_pos_profit(p)
                floating_pnl += net_pnl
                positions.append({
                    "ticket": p.ticket, "symbol": p.symbol,
                    "type": "BUY" if p.type == mt5.ORDER_TYPE_BUY else "SELL",
                    "volume": p.volume, "price_open": p.price_open, "sl": p.sl, "tp": p.tp,
                    "profit": round(net_pnl, 2), "peak_profit": round(pk.get("peak_profit", net_pnl), 2),
                    "be_locked": p.ticket in breakeven_armed
                })
    daily_pnl = round(acc.equity - daily_start_equity, 2) if (acc and daily_start_equity is not None) else 0.0
    daily_floor_pnl = round(daily_floor_equity - daily_start_equity, 2) if (daily_floor_equity is not None and daily_start_equity is not None) else None
    return jsonify({
        "connected": connected, "running": bot_running,
        "balance": round(acc.balance, 2) if acc else 0.0,
        "equity": round(acc.equity, 2) if acc else 0.0,
        "daily_pnl": daily_pnl,
        "daily_floor_pnl": daily_floor_pnl,
        "floating_pnl": round(floating_pnl, 2), "positions": positions,
        "blacklisted": sorted(list(blacklisted_symbols)), "config": cfg,
        "recommended_defaults": RECOMMENDED_DEFAULTS,
        "saved_accounts": cfg.get("saved_accounts", []),
        "known_servers": cfg.get("known_servers", KNOWN_SERVERS),
        "stats": compute_stats(), "logs": list(logs)[:100]
    })


@app.route("/api/symbols", methods=["GET"])
def api_symbols():
    if not connected:
        return jsonify({"symbols": [], "items": [], "counts": {}})
    syms = mt5.symbols_get() or []
    items = []
    seen = set()
    for s in syms:
        if s.name in seen:
            continue
        seen.add(s.name)
        cat = classify_symbol(s.name, getattr(s, "path", ""))
        items.append({
            "name": s.name,
            "category": cat,
            "visible": bool(getattr(s, "visible", False))
        })
    items.sort(key=lambda x: x["name"])
    counts = {"all": len(items), "forex": 0, "synthetic": 0, "metal": 0, "crypto": 0, "other": 0}
    for it in items:
        counts[it["category"]] = counts.get(it["category"], 0) + 1
    return jsonify({
        "symbols": [it["name"] for it in items],
        "items": items,
        "counts": counts
    })


@app.route("/api/config", methods=["POST"])
def api_config():
    data = request.json or {}
    changed = []
    if "enforce_recommended_defaults" in data:
        new_flag = bool(data["enforce_recommended_defaults"])
        if cfg.get("enforce_recommended_defaults") != new_flag:
            cfg["enforce_recommended_defaults"] = new_flag
            changed.append("enforce_recommended_defaults")
        if new_flag:
            for k, v in RECOMMENDED_DEFAULTS.items():
                if cfg.get(k) != v:
                    cfg[k] = v
                    changed.append(k)
    for k, v in data.items():
        if k == "enforce_recommended_defaults":
            continue
        if cfg.get("enforce_recommended_defaults", False) and k in RECOMMENDED_DEFAULTS:
            continue
        if k in DEFAULT_CONFIG and cfg.get(k) != v:
            cfg[k] = v
            changed.append(k)
    save_config()
    auto_added = []
    cur_mode = str(cfg.get("strategy_mode", "")).lower()
    if "strategy_mode" in changed and (cur_mode in BOS_MODE_SET or cur_mode == "auto_route"):
        auto_added = detect_and_add_bos_synthetics()
    if changed and bot_running:
        add_log(f"LIVE UPDATE applied immediately: {', '.join(changed)}")
    return jsonify({"ok": True, "config": cfg, "changed": changed, "auto_added_synthetics": auto_added})


@app.route("/api/start", methods=["POST"])
def api_start():
    global bot_running, bot_thread
    if not connected:
        ok, err = connect_mt5()
        if not ok:
            return jsonify({"ok": False, "error": err or "Not connected to MT5"})
    if not bot_running:
        bot_running = True
        bot_thread = threading.Thread(target=trading_worker, daemon=True)
        bot_thread.start()
    return jsonify({"ok": True, "running": True})


@app.route("/api/stop", methods=["POST"])
def api_stop():
    global bot_running
    bot_running = False
    return jsonify({"ok": True, "running": False})


@app.route("/api/close_profitable", methods=["POST"])
def api_close_profitable():
    if not connected:
        ok, err = connect_mt5()
        if not ok:
            return jsonify({"ok": False, "error": err or "Not connected to MT5"})
    positions = [p for p in (mt5.positions_get() or []) if p.magic == MAGIC_NUMBER and net_pos_profit(p) > 0]
    if not positions:
        add_log("EMERGENCY PROFIT CLOSE: No profitable open bot positions found.")
        return jsonify({"ok": True, "closed": 0, "total_profit": 0.0})
    closed_count = 0
    total_profit = 0.0
    for pos in positions:
        p_val = net_pos_profit(pos)
        if close_trade(pos, reason="EmergencyProfitClose", loss_cooldown_sec=float(cfg.get("cooldown_seconds", 20))):
            closed_count += 1
            total_profit += p_val
    total_profit = round(total_profit, 2)
    add_log(f"EMERGENCY PROFIT CLOSE: Closed {closed_count} profitable trade(s) (+${total_profit:.2f}).", notify_tg=True)
    return jsonify({"ok": True, "closed": closed_count, "total_profit": total_profit})


@app.route("/api/reset_drawdown", methods=["POST"])
def api_reset_drawdown():
    global bot_running, bot_thread
    global trade_history, total_trades_opened, position_peaks, position_meta
    global breakeven_armed, symbol_cooldowns, last_loss_bias, consec_losses, blacklisted_symbols, logs
    if not connected:
        ok, err = connect_mt5()
        if not ok:
            return jsonify({"ok": False, "error": err or "Not connected to MT5"})
    acc = mt5.account_info()
    if acc is None:
        return jsonify({"ok": False, "error": "Could not read MT5 account info."})
    trade_history, total_trades_opened = [], 0
    position_peaks.clear(); position_meta.clear(); breakeven_armed.clear()
    symbol_cooldowns.clear(); last_loss_bias.clear(); consec_losses.clear(); blacklisted_symbols.clear(); logs.clear()
    cfg["history_reset_timestamp"] = time.time()
    save_config(); save_report()
    reset_daily_equity_tracking(acc.equity)
    add_log(f"FULL RESET COMPLETED. All previous records cleared. New baseline equity: ${daily_start_equity:.2f}. Starting fresh.", notify_tg=True)
    if not bot_running:
        bot_running = True
        bot_thread = threading.Thread(target=trading_worker, daemon=True)
        bot_thread.start()
    return jsonify({"ok": True, "running": True, "new_baseline_equity": round(daily_start_equity, 2)})


@app.route("/api/download/logs", methods=["GET"])
def download_logs():
    content = "\n".join(reversed(list(logs)))
    filename = f"dolphin_pro_logs_{datetime.now().strftime('%Y%m%d_%H%M%S')}.txt"
    return Response(content, mimetype="text/plain", headers={"Content-Disposition": f"attachment; filename={filename}"})


@app.route("/api/download/report", methods=["GET"])
def download_report():
    output = io.StringIO()
    writer = csv.writer(output)
    stats = compute_stats()
    writer.writerow(["DOLPHIN PRO SUMMARY REPORT"])
    writer.writerow(["Total Opened", stats["total_opened"], "Total Closed", stats["total_closed"], "Win Rate %", stats["win_rate"], "Net P/L ($)", stats["net_pnl"], "Profit Factor", stats["profit_factor"]])
    writer.writerow([])
    writer.writerow(["Ticket", "Symbol", "Type", "Volume", "Profit ($)", "Reason", "Confidence", "Closed At"])
    for t in trade_history:
        writer.writerow([t.get("ticket"), t.get("symbol"), t.get("type"), t.get("volume"), t.get("profit"), t.get("reason"), t.get("confidence"), t.get("closed_at")])
    filename = f"dolphin_pro_report_{datetime.now().strftime('%Y%m%d_%H%M%S')}.csv"
    return Response(output.getvalue(), mimetype="text/csv", headers={"Content-Disposition": f"attachment; filename={filename}"})


if __name__ == "__main__":
    load_config()
    load_report()
    threading.Thread(target=connect_mt5, daemon=True).start()
    app.run(host="0.0.0.0", port=5000, debug=False)
'''

INDEX_HTML = r'''<!DOCTYPE html>
<html lang="en" data-theme="dark">
<head>
  <meta charset="UTF-8">
  <title>Dolphin Pro — MT5 Scalping Dashboard</title>
  <meta name="viewport" content="width=device-width, initial-scale=1, maximum-scale=1">
  <style>
    :root, [data-theme="dark"] {
      --bg: #0b1120;
      --card: #131c31;
      --card-border: #1e293b;
      --input-bg: #0b1120;
      --input-border: #334155;
      --text: #e2e8f0;
      --muted: #94a3b8;
      --log-bg: #060a14;
      --hover-bg: #1e293b;
      --green: #10b981;
      --red: #ef4444;
      --blue: #3b82f6;
      --cyan: #06b6d4;
      --amber: #f59e0b;
      --slate: #283548;
      --emerald-btn: #059669;
    }
    [data-theme="light"] {
      --bg: #f1f5f9;
      --card: #ffffff;
      --card-border: #cbd5e1;
      --input-bg: #f8fafc;
      --input-border: #cbd5e1;
      --text: #0f172a;
      --muted: #475569;
      --log-bg: #f8fafc;
      --hover-bg: #e2e8f0;
      --green: #059669;
      --red: #dc2626;
      --blue: #2563eb;
      --cyan: #0891b2;
      --amber: #d97706;
      --slate: #e2e8f0;
      --emerald-btn: #047857;
    }
    * { box-sizing: border-box; -webkit-tap-highlight-color: transparent; }
    html, body { width: 100%; max-width: 100%; overflow-x: hidden; margin: 0; padding: 0; }
    body {
      font-family: system-ui, -apple-system, sans-serif;
      background: var(--bg); color: var(--text); padding: 14px;
      transition: background 0.2s, color 0.2s;
      user-select: none; -webkit-user-select: none;
    }
    input, select, textarea, .logs { user-select: text; -webkit-user-select: text; }
    .container { width: 100%; max-width: 1440px; min-width: 0; margin: 0 auto; }

    .topbar {
      display: flex; justify-content: space-between; align-items: center; gap: 12px;
      background: var(--card); border: 1px solid var(--card-border); border-radius: 12px;
      padding: 14px 18px; margin-bottom: 12px;
    }
    .brand { display: flex; align-items: center; gap: 12px; min-width: 0; }
    .logo-wrap {
      width: 44px; height: 44px; border-radius: 12px;
      background: linear-gradient(135deg, #0ea5e9, #06b6d4);
      display: flex; align-items: center; justify-content: center;
      box-shadow: 0 4px 14px rgba(6, 182, 212, 0.35); flex-shrink: 0;
    }
    .brand h1 { margin: 0; font-size: 20px; letter-spacing: -0.01em; line-height: 1.2; }
    .brand h1 span { color: var(--cyan); }
    .brand .sub { font-size: 12px; color: var(--muted); margin-top: 3px; word-break: break-word; }

    .theme-select {
      width: auto; min-width: 145px; padding: 8px 12px; border-radius: 8px;
      border: 1px solid var(--input-border); background: var(--input-bg);
      color: var(--text); font-size: 12.5px; font-weight: 600; cursor: pointer;
    }

    .action-bar {
      display: grid; grid-template-columns: repeat(6, minmax(0, 1fr)); gap: 10px;
      background: var(--card); border: 1px solid var(--card-border); border-radius: 12px;
      padding: 12px; margin-bottom: 16px;
    }
    .action-bar button { width: 100%; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; padding: 10px 12px; }
    @media (max-width: 1100px) { .action-bar { grid-template-columns: repeat(3, minmax(0, 1fr)); } }

    button { padding: 9px 14px; border: none; border-radius: 8px; cursor: pointer; font-weight: 600; font-size: 13px; transition: opacity 0.15s, transform 0.1s; }
    button:hover { opacity: 0.92; }
    button:active { transform: scale(0.98); }
    button:disabled { opacity: 0.35; cursor: not-allowed; filter: grayscale(70%); }
    .btn-green { background: var(--green); color: #ffffff; }
    .btn-emerald { background: var(--emerald-btn); color: #ffffff; }
    .btn-red { background: var(--red); color: #ffffff; }
    .btn-blue { background: var(--blue); color: #ffffff; }
    .btn-cyan { background: var(--cyan); color: #042f2e; }
    .btn-amber { background: var(--amber); color: #1e1b0a; }
    .btn-slate { background: var(--slate); color: var(--text); }

    .kpi-grid {
      display: grid;
      grid-template-columns: repeat(9, minmax(0, 1fr));
      gap: 8px;
      margin-bottom: 16px;
    }
    .kpi {
      background: var(--card);
      border: 1px solid var(--card-border);
      border-radius: 10px;
      padding: 10px 10px;
      min-width: 0;
    }
    .kpi .k-label {
      font-size: 10px;
      text-transform: uppercase;
      letter-spacing: 0.03em;
      color: var(--muted);
      white-space: nowrap;
      overflow: hidden;
      text-overflow: ellipsis;
    }
    .kpi .k-val {
      font-size: 17px;
      font-weight: 700;
      margin-top: 4px;
      white-space: nowrap;
      overflow: hidden;
      text-overflow: ellipsis;
    }
    @media (max-width: 1180px) {
      .kpi-grid { grid-template-columns: repeat(3, minmax(0, 1fr)); }
    }
    .pos { color: var(--green); }
    .neg { color: var(--red); }

    .main-grid { display: grid; grid-template-columns: minmax(0, 1fr) minmax(0, 1.35fr); gap: 16px; align-items: start; }
    @media (max-width: 980px) { .main-grid { grid-template-columns: minmax(0, 1fr); } }

    .card { background: var(--card); border: 1px solid var(--card-border); border-radius: 12px; padding: 16px; margin-bottom: 16px; }
    .card-header { display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 8px; margin-bottom: 10px; }
    .card-header.collapsible { cursor: pointer; margin-bottom: 0; flex-wrap: wrap; align-items: flex-start; }
    .card-header.collapsible h2 { flex: 1 1 200px; min-width: 0; overflow-wrap: anywhere; }
    .card-header.collapsible .header-right { display: flex; align-items: center; gap: 8px; flex-shrink: 0; margin-left: auto; }
    .card-body { margin-top: 12px; }
    .card.collapsed .card-body { display: none; }
    .card h2 { margin: 0; font-size: 16px; }
    .collapse-btn {
      display: inline-flex; align-items: center; justify-content: center; width: 26px; height: 26px;
      padding: 0; border-radius: 6px; border: 1px solid var(--input-border);
      background: var(--input-bg); color: var(--muted); font-size: 12px;
    }
    .card.collapsed .collapse-btn { transform: rotate(-90deg); }

    .broker-saved-row { display: grid; grid-template-columns: 1fr; gap: 8px; margin-bottom: 10px; }
    .broker-bar { display: grid; grid-template-columns: 1fr 1fr 1fr auto; gap: 10px; align-items: end; }
    @media (max-width: 780px) { .broker-bar { grid-template-columns: 1fr; } }

    .strategy-box {
      display: flex; align-items: center; justify-content: space-between; gap: 12px;
      padding: 10px 12px; margin-bottom: 12px; border-radius: 10px;
      background: rgba(16, 185, 129, 0.10); border: 1px solid rgba(16, 185, 129, 0.35);
    }
    .strategy-box select { width: auto; min-width: 240px; font-weight: 600; }

    .switch-banner {
      display: flex; align-items: center; justify-content: space-between; gap: 12px;
      padding: 10px 12px; margin-bottom: 12px; border-radius: 10px;
      background: rgba(6, 182, 212, 0.10); border: 1px solid rgba(6, 182, 212, 0.35);
    }
    .switch-banner .sw-title, .strategy-box .sw-title { font-size: 13px; font-weight: 700; color: var(--text); }
    .switch-banner .sw-sub, .strategy-box .sw-sub { font-size: 11px; color: var(--muted); margin-top: 2px; }
    .toggle-switch { position: relative; display: inline-block; width: 44px; height: 24px; flex-shrink: 0; margin: 0; }
    .toggle-switch input { opacity: 0; width: 0; height: 0; }
    .toggle-slider {
      position: absolute; cursor: pointer; inset: 0; background-color: var(--input-border);
      transition: 0.2s; border-radius: 24px;
    }
    .toggle-slider:before {
      position: absolute; content: ""; height: 18px; width: 18px; left: 3px; bottom: 3px;
      background-color: #ffffff; transition: 0.2s; border-radius: 50%;
    }
    .toggle-switch input:checked + .toggle-slider { background-color: var(--cyan); }
    .toggle-switch input:checked + .toggle-slider:before { transform: translateX(20px); }

    .form-grid {
      display: grid; grid-template-columns: repeat(auto-fit, minmax(140px, 1fr)); gap: 10px;
      transition: opacity 0.2s ease, filter 0.2s ease;
      padding: 4px; border-radius: 8px;
    }
    .form-grid.is-locked {
      opacity: 0.35;
      filter: grayscale(85%);
      background: rgba(148, 163, 184, 0.08);
      pointer-events: none;
      cursor: not-allowed;
    }
    .form-grid.is-locked label { color: var(--muted); }
    .form-grid.is-locked input, .form-grid.is-locked select {
      background: rgba(148, 163, 184, 0.12);
      border-color: rgba(148, 163, 184, 0.25);
      color: var(--muted);
      cursor: not-allowed;
    }

    label { font-size: 11px; color: var(--muted); display: block; margin-bottom: 4px; }
    input, select {
      width: 100%; padding: 8px 10px; border-radius: 7px; border: 1px solid var(--input-border);
      background: var(--input-bg); color: var(--text); font-size: 13px;
    }

    .sym-toolbar { display: flex; gap: 8px; align-items: center; margin-bottom: 10px; }
    .sym-filters { display: flex; flex-wrap: wrap; gap: 6px; margin-bottom: 10px; }
    .filter-chip {
      padding: 5px 11px; border-radius: 999px; border: 1px solid var(--input-border);
      background: var(--input-bg); color: var(--muted); font-size: 11.5px; font-weight: 600; cursor: pointer;
    }
    .filter-chip.active { background: rgba(6, 182, 212, 0.18); border-color: var(--cyan); color: var(--cyan); }
    .sym-grid {
      display: grid; grid-template-columns: repeat(auto-fill, minmax(185px, 1fr)); gap: 6px;
      max-height: 240px; overflow-y: auto; background: var(--input-bg); padding: 10px;
      border-radius: 8px; border: 1px solid var(--input-border);
    }
    .sym-item { display: flex; align-items: center; gap: 8px; font-size: 12px; color: var(--text); cursor: pointer; padding: 5px 7px; border-radius: 6px; }
    .sym-item:hover { background: var(--hover-bg); }
    .sym-item.selected-item { background: rgba(6, 182, 212, 0.12); border: 1px solid rgba(6, 182, 212, 0.25); }
    .sym-item input[type="checkbox"] { width: auto; margin: 0; }
    .sym-cat { margin-left: auto; font-size: 10px; text-transform: uppercase; color: var(--muted); opacity: 0.75; }

    .table-tools { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; margin-bottom: 8px; }
    .table-tools input { flex: 1; min-width: 130px; padding: 6px 9px; font-size: 12px; }
    .table-tools select { width: auto; min-width: 100px; padding: 6px 8px; font-size: 12px; }
    .table-wrap { width: 100%; overflow-x: auto; overflow-y: auto; max-height: 220px; border: 1px solid var(--card-border); border-radius: 8px; }
    table { width: 100%; border-collapse: collapse; font-size: 12.5px; }
    th, td { padding: 8px 10px; border-bottom: 1px solid var(--card-border); text-align: left; white-space: nowrap; }
    th { color: var(--muted); font-weight: 600; position: sticky; top: 0; background: var(--card); z-index: 1; }

    .badge { display: inline-block; padding: 2px 7px; border-radius: 999px; font-size: 11px; font-weight: 600; }
    .badge-on { background: rgba(16,185,129,0.2); color: var(--green); }
    .badge-off { background: rgba(239,68,68,0.2); color: var(--red); }

    .logs {
      background: var(--log-bg); border: 1px solid var(--card-border); padding: 10px; border-radius: 8px;
      height: 230px; overflow-y: auto; font-family: ui-monospace, SFMono-Regular, monospace; font-size: 12px; line-height: 1.45;
    }
    .muted { font-size: 12px; color: var(--muted); }
    .live-pill { font-size: 11px; padding: 2px 8px; border-radius: 999px; background: rgba(6,182,212,0.18); color: var(--cyan); font-weight: 600; }

    .modal-backdrop { position: fixed; inset: 0; background: rgba(6, 10, 20, 0.72); backdrop-filter: blur(3px); display: none; align-items: center; justify-content: center; padding: 16px; z-index: 9999; }
    .modal-backdrop.open { display: flex; }
    .modal-card { background: var(--card); border: 1px solid var(--card-border); border-radius: 14px; max-width: 440px; width: 100%; padding: 22px; }
    .modal-card.danger { border-color: var(--red); }
    .modal-actions { display: flex; justify-content: flex-end; gap: 10px; }
    .toast-wrap { position: fixed; bottom: 20px; right: 20px; display: flex; flex-direction: column; gap: 8px; z-index: 10000; }
    .toast { background: var(--card); border: 1px solid var(--cyan); color: var(--text); padding: 10px 14px; border-radius: 10px; font-size: 13px; font-weight: 500; }

    @media (max-width: 640px) {
      body { padding: 10px; }
      .topbar { flex-direction: column; align-items: stretch; }
      .theme-select { width: 100%; }
      .action-bar { grid-template-columns: repeat(2, minmax(0, 1fr)) !important; }
      .action-bar button { white-space: normal; line-height: 1.2; min-height: 40px; }
      .kpi-grid { grid-template-columns: repeat(2, minmax(0, 1fr)) !important; }
      .kpi .k-val { font-size: 15px; white-space: normal; overflow-wrap: anywhere; }
      .strategy-box, .switch-banner { flex-direction: column; align-items: stretch; }
      .strategy-box select { width: 100%; min-width: 0; }
      .sym-grid { grid-template-columns: 1fr !important; }
      .sym-item span:first-of-type { overflow-wrap: anywhere; }
    }
  </style>
</head>
<body>
<div class="container">
  <div class="topbar">
    <div class="brand">
      <div class="logo-wrap" aria-label="Dolphin Pro Logo">
        <svg width="28" height="28" viewBox="0 0 64 64" fill="none" xmlns="http://www.w3.org/2000/svg">
          <path d="M52 24C47 13 35 10 24 14C17 16.5 11.5 22 9 29C7.5 33 6 36 4 38C8 39 11 38 14 35.5C16.5 40 21 43 27 44C23 47 19 49 16 50C22 51.5 28 50 32 45C36 44 40.5 41.5 44 37.5C47.5 37.5 51.5 38.5 55 41C54.5 36.5 52.5 33 49.5 30.5C52.5 29 56.5 29 60 30C58 26.5 55.2 24.5 52 24Z" fill="#FFFFFF"/>
          <path d="M35 13C34 8 31 5.5 27 5C28.5 8 28.5 11.5 27.5 14" fill="#E0F2FE"/>
          <circle cx="43" cy="23.5" r="2.2" fill="#0B1120"/>
          <path d="M18 30C23 25 32 23 40 26" stroke="#0EA5E9" stroke-width="2.5" stroke-linecap="round"/>
        </svg>
      </div>
      <div>
        <h1>Dolphin <span>Pro</span></h1>
        <div class="sub" id="statusSub">Connecting...</div>
      </div>
    </div>

    <select class="theme-select" id="themeSelect" onchange="setTheme(this.value)">
      <option value="system">System Default</option>
      <option value="dark">Night</option>
      <option value="light">Day</option>
    </select>
  </div>

  <div class="action-bar">
    <button class="btn-green" onclick="startBot()">Start Bot</button>
    <button class="btn-emerald" onclick="closeProfitableTrades()">Close Profitable</button>
    <button class="btn-red" onclick="stopBot()">Stop Bot</button>
    <button class="btn-amber" onclick="openResetModal()">Reset &amp; Fresh</button>
    <button class="btn-amber" onclick="window.location='/api/download/report'">Report (.csv)</button>
    <button class="btn-blue" onclick="window.location='/api/download/logs'">Logs (.txt)</button>
  </div>

  <div class="card" id="cardBroker">
    <div class="card-header collapsible" onclick="toggleCard('cardBroker')">
      <h2>Broker Connection (MT5)</h2>
      <div class="header-right">
        <span class="muted" id="brokerMsg">Enter your broker credentials or pick a saved account.</span>
        <button type="button" class="collapse-btn">&#9662;</button>
      </div>
    </div>
    <div class="card-body">
      <div class="broker-saved-row">
        <div>
          <label>Saved Accounts (auto-saved on connect)</label>
          <select id="savedAccountSelect" onchange="onSelectSavedAccount(this.value)">
            <option value="">-- Select a saved account --</option>
          </select>
        </div>
      </div>
      <div class="broker-bar">
        <div><label>MT5 Account Number</label><input type="text" id="broker_account" placeholder="e.g. 41326567"></div>
        <div><label>Password</label><input type="password" id="broker_password" placeholder="••••••••"></div>
        <div>
          <label>Server</label>
          <select id="broker_server_select" onchange="onSelectServer(this.value)"></select>
          <input type="text" id="broker_server_custom" placeholder="Type exact server name..." style="display:none; margin-top:6px;">
        </div>
        <div><button class="btn-cyan" onclick="connectBroker()">Connect Broker</button></div>
      </div>
    </div>
  </div>

  <div class="kpi-grid">
    <div class="kpi"><div class="k-label">Balance</div><div class="k-val" id="kBalance">$0.00</div></div>
    <div class="kpi"><div class="k-label">Equity</div><div class="k-val" id="kEquity">$0.00</div></div>
    <div class="kpi"><div class="k-label">Daily P/L</div><div class="k-val" id="kDaily">$0.00</div></div>
    <div class="kpi"><div class="k-label">Daily Profit Floor</div><div class="k-val" id="kFloor">--</div></div>
    <div class="kpi"><div class="k-label">Floating P/L</div><div class="k-val" id="kFloat">$0.00</div></div>
    <div class="kpi"><div class="k-label">Closed Net P/L</div><div class="k-val" id="kNet">$0.00</div></div>
    <div class="kpi"><div class="k-label">Trades Opened</div><div class="k-val" id="kOpened">0</div></div>
    <div class="kpi"><div class="k-label">Closed (W / L)</div><div class="k-val" id="kWL">0 / 0</div></div>
    <div class="kpi"><div class="k-label">Win Rate</div><div class="k-val" id="kWR">0%</div></div>
  </div>

  <div class="main-grid">
    <div>
      <div class="card" id="cardSymbols">
        <div class="card-header collapsible" onclick="toggleCard('cardSymbols')">
          <h2>Trading Symbols</h2>
          <div class="header-right">
            <span class="muted" id="symCount">Selected: 0</span>
            <button type="button" class="collapse-btn">&#9662;</button>
          </div>
        </div>
        <div class="card-body">
          <div class="sym-toolbar">
            <input type="text" id="symSearch" placeholder="Filter symbols..." oninput="renderSymbols()">
          </div>
          <div class="sym-filters" id="symFilters">
            <button class="filter-chip active" data-cat="all" onclick="setSymbolFilter('all')">All (0)</button>
            <button class="filter-chip" data-cat="favorites" onclick="setSymbolFilter('favorites')">&#9733; Favorites (0)</button>
            <button class="filter-chip" data-cat="forex" onclick="setSymbolFilter('forex')">Forex (0)</button>
            <button class="filter-chip" data-cat="synthetic" onclick="setSymbolFilter('synthetic')">Synthetic (0)</button>
            <button class="filter-chip" data-cat="metal" onclick="setSymbolFilter('metal')">Metal (0)</button>
            <button class="filter-chip" data-cat="crypto" onclick="setSymbolFilter('crypto')">Crypto (0)</button>
          </div>
          <div class="sym-grid" id="symGrid">Loading symbols...</div>
          <div style="margin-top:10px; display:flex; align-items:center; gap:10px;">
            <button class="btn-blue" onclick="saveSymbols()">Save Selected Symbols</button>
            <span class="live-pill">Live Sync On</span>
          </div>
        </div>
      </div>

      <div class="card" id="cardControls">
        <div class="card-header collapsible" onclick="toggleCard('cardControls')">
          <h2>ATR, Lot Scaling &amp; Exit Controls</h2>
          <div class="header-right">
            <span class="live-pill">Auto-Applies Live</span>
            <button type="button" class="collapse-btn">&#9662;</button>
          </div>
        </div>
        <div class="card-body">
          <div class="strategy-box">
            <div>
              <div class="sw-title">Entry Strategy Mode</div>
              <div class="sw-sub">Switch live anytime (auto-adds respecting synthetics for BOS/IDM &amp; Auto-Router).</div>
            </div>
            <select id="strategy_mode" onchange="onChangeStrategy(this.value)">
              <option value="pure_ticks">Pure Ticks (Default)</option>
              <option value="hybrid">Hybrid (Ticks + M1 EMA)</option>
              <option value="ema_pullback">EMA Pullback</option>
              <option value="bos_trend">Trend-Following BOS</option>
              <option value="bos_idm">BOS + Inducement (IDM) Sweep</option>
              <option value="breaker_flip">Key Zone Breaker Flip</option>
              <option value="hybrid_bos_idm">Hybrid: Trend-BOS + IDM</option>
              <option value="hybrid_all">Hybrid: Full Confluence (All 3)</option>
              <option value="auto_route">Auto-Router (Best Fit Per Asset)</option>
            </select>
          </div>

          <div class="switch-banner">
            <div>
              <div class="sw-title">Enforce Recommended Defaults</div>
              <div class="sw-sub">No daily profit cap, armed 60% Profit Floor Lock (min $1/trade). Inputs are pale &amp; locked when ON.</div>
            </div>
            <label class="toggle-switch">
              <input type="checkbox" id="enforce_recommended_defaults" onchange="onToggleRecommendedDefaults(this.checked)">
              <span class="toggle-slider"></span>
            </label>
          </div>

          <div class="form-grid" id="controlsGrid">
            <div><label>ATR Timeframe</label>
              <select id="atr_timeframe" onchange="saveConfig(true)"><option value="M1">M1</option><option value="M5">M5</option><option value="M15">M15</option></select>
            </div>
            <div><label>ATR Period</label><input type="number" id="atr_period" onchange="saveConfig(true)"></div>
            <div><label>SL Multiplier</label><input type="number" step="0.1" id="atr_sl_multiplier" onchange="saveConfig(true)"></div>
            <div><label>TP Multiplier</label><input type="number" step="0.1" id="atr_tp_multiplier" onchange="saveConfig(true)"></div>
            <div><label>BE Trigger Ratio</label><input type="number" step="0.05" id="atr_be_trigger_ratio" onchange="saveConfig(true)"></div>
            <div><label>BE Lock Ratio</label><input type="number" step="0.05" id="atr_be_lock_ratio" onchange="saveConfig(true)"></div>
            <div><label>Trail Start Ratio</label><input type="number" step="0.05" id="atr_trail_start_ratio" onchange="saveConfig(true)"></div>
            <div><label>Trail Distance Ratio</label><input type="number" step="0.05" id="atr_trail_distance_ratio" onchange="saveConfig(true)"></div>
            <div><label>Pullback Min Profit ($)</label><input type="number" step="0.05" id="pullback_min_profit_usd" onchange="saveConfig(true)"></div>
            <div><label>Pullback Retrace (0.35=35%)</label><input type="number" step="0.05" id="pullback_retrace_ratio" onchange="saveConfig(true)"></div>
            <div><label>Max Lot Scale Mult</label><input type="number" step="0.5" id="max_lot_scale_mult" onchange="saveConfig(true)"></div>
            <div><label>Max Lot Cap</label><input type="number" step="0.05" id="max_lot_cap" onchange="saveConfig(true)"></div>
            <div><label>Max Total Trades</label><input type="number" id="max_total_trades" onchange="saveConfig(true)"></div>
            <div><label>Daily Profit Target (0=No Cap)</label><input type="number" step="1" id="daily_profit_target_usd" onchange="saveConfig(true)"></div>
            <div><label>Profit Lock Activate ($)</label><input type="number" step="0.5" id="profit_lock_activate_usd" onchange="saveConfig(true)"></div>
            <div><label>Profit Lock Ratio (0.60=60%)</label><input type="number" step="0.05" min="0.1" max="0.95" id="profit_lock_ratio" onchange="saveConfig(true)"></div>
            <div><label>Floor Min Bank ($/trade)</label><input type="number" step="0.25" min="0.1" id="floor_min_profit_usd" onchange="saveConfig(true)"></div>
            <div><label>Max Drawdown ($)</label><input type="number" step="1" id="max_drawdown_usd" onchange="saveConfig(true)"></div>
            <div><label>Max Trade Sec</label><input type="number" id="max_trade_seconds" onchange="saveConfig(true)"></div>
            <div><label>Loss Bias Lock (sec)</label><input type="number" step="10" min="0" id="loss_bias_lock_seconds" onchange="saveConfig(true)"></div>
          </div>
          <div style="margin-top:12px;">
            <button class="btn-blue" id="saveSettingsBtn" onclick="saveConfig(false)">Save Settings</button>
          </div>
        </div>
      </div>
    </div>

    <div>
      <div class="card" id="cardPositions">
        <div class="card-header collapsible" onclick="toggleCard('cardPositions')">
          <h2>Open Positions</h2>
          <div class="header-right">
            <span class="muted" id="posCount">0 shown</span>
            <button type="button" class="collapse-btn">&#9662;</button>
          </div>
        </div>
        <div class="card-body">
          <div class="table-tools">
            <input type="text" id="posSearch" placeholder="Search symbol or ticket..." oninput="renderTables()">
            <select id="posTypeFilter" onchange="renderTables()">
              <option value="ALL">All Types</option><option value="BUY">BUY</option><option value="SELL">SELL</option>
            </select>
            <select id="posBeFilter" onchange="renderTables()">
              <option value="ALL">BE: All</option><option value="YES">BE: Locked</option><option value="NO">BE: Unlocked</option>
            </select>
          </div>
          <div class="table-wrap">
            <table>
              <thead><tr><th>Ticket</th><th>Symbol</th><th>Type</th><th>Vol</th><th>Open</th><th>SL</th><th>TP</th><th>Peak</th><th>P&amp;L</th><th>BE</th></tr></thead>
              <tbody id="posTable"></tbody>
            </table>
          </div>
        </div>
      </div>

      <div class="card" id="cardSymStats">
        <div class="card-header collapsible" onclick="toggleCard('cardSymStats')">
          <h2>Performance by Symbol</h2>
          <div class="header-right">
            <span class="muted" id="symStatsCount">0 shown</span>
            <button type="button" class="collapse-btn">&#9662;</button>
          </div>
        </div>
        <div class="card-body">
          <div class="table-tools">
            <input type="text" id="symStatsSearch" placeholder="Search symbol..." oninput="renderTables()">
            <select id="symStatsPnlFilter" onchange="renderTables()">
              <option value="ALL">All P/L</option><option value="POS">Profitable</option><option value="NEG">Losing</option>
            </select>
          </div>
          <div class="table-wrap">
            <table>
              <thead><tr><th>Symbol</th><th>Trades</th><th>Wins</th><th>Win Rate</th><th>Net P/L</th></tr></thead>
              <tbody id="symStatsTable"></tbody>
            </table>
          </div>
        </div>
      </div>

      <div class="card" id="cardRecent">
        <div class="card-header collapsible" onclick="toggleCard('cardRecent')">
          <h2>Recent Closed Trades</h2>
          <div class="header-right">
            <span class="muted" id="recentCount">0 shown</span>
            <button type="button" class="collapse-btn">&#9662;</button>
          </div>
        </div>
        <div class="card-body">
          <div class="table-tools">
            <input type="text" id="recentSearch" placeholder="Search symbol or reason..." oninput="renderTables()">
            <select id="recentTypeFilter" onchange="renderTables()">
              <option value="ALL">All Types</option><option value="BUY">BUY</option><option value="SELL">SELL</option>
            </select>
            <select id="recentResultFilter" onchange="renderTables()">
              <option value="ALL">All Results</option><option value="WIN">Wins Only</option><option value="LOSS">Losses Only</option>
            </select>
          </div>
          <div class="table-wrap">
            <table>
              <thead><tr><th>Time</th><th>Symbol</th><th>Type</th><th>Vol</th><th>Conf</th><th>Reason</th><th>P/L</th></tr></thead>
              <tbody id="recentTable"></tbody>
            </table>
          </div>
        </div>
      </div>
    </div>
  </div>

  <div class="card" id="cardLogs">
    <div class="card-header collapsible" onclick="toggleCard('cardLogs')">
      <h2>Live Execution Logs</h2>
      <div class="header-right">
        <button class="btn-blue" onclick="event.stopPropagation(); window.location='/api/download/logs'">Download Logs (.txt)</button>
        <button type="button" class="collapse-btn">&#9662;</button>
      </div>
    </div>
    <div class="card-body">
      <div class="logs" id="logBox"></div>
    </div>
  </div>
</div>

<div class="modal-backdrop" id="resetModal" onclick="if(event.target===this) closeResetModal()">
  <div class="modal-card danger" role="dialog" aria-modal="true">
    <h3>&#9888;&#65039; Confirm Full Reset</h3>
    <p>Are you sure you want to reset everything and start afresh?</p>
    <div class="modal-actions">
      <button class="btn-slate" onclick="closeResetModal()">Cancel</button>
      <button class="btn-red" onclick="confirmResetDrawdownAndRestart()">Accept &amp; Reset</button>
    </div>
  </div>
</div>

<div class="modal-backdrop" id="noticeModal" onclick="if(event.target===this) closeNoticeModal()">
  <div class="modal-card" role="dialog" aria-modal="true">
    <h3 id="noticeTitle">Dolphin Pro</h3>
    <p id="noticeText"></p>
    <div class="modal-actions">
      <button class="btn-cyan" onclick="closeNoticeModal()">OK</button>
    </div>
  </div>
</div>

<div class="toast-wrap" id="toastWrap"></div>

<script>
const CONTROL_FIELDS = [
  'atr_timeframe', 'atr_period', 'atr_sl_multiplier', 'atr_tp_multiplier',
  'atr_be_trigger_ratio', 'atr_be_lock_ratio', 'atr_trail_start_ratio',
  'atr_trail_distance_ratio', 'pullback_min_profit_usd', 'pullback_retrace_ratio',
  'max_lot_scale_mult', 'max_lot_cap', 'max_total_trades',
  'daily_profit_target_usd', 'profit_lock_activate_usd', 'profit_lock_ratio',
  'floor_min_profit_usd', 'max_drawdown_usd', 'max_trade_seconds',
  'loss_bias_lock_seconds'
];

let recommendedDefaults = {};

function applySettingsLock(locked) {
  const grid = document.getElementById('controlsGrid');
  const saveBtn = document.getElementById('saveSettingsBtn');
  if (locked) grid.classList.add('is-locked');
  else grid.classList.remove('is-locked');
  CONTROL_FIELDS.forEach(f => {
    const el = document.getElementById(f);
    if (el) el.disabled = locked;
  });
  if (saveBtn) saveBtn.disabled = locked;
}

async function onChangeStrategy(mode) {
  const res = await fetch('/api/config', {
    method: 'POST', headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ strategy_mode: mode })
  });
  const d = await res.json();
  const names = {
    pure_ticks: 'Pure Ticks',
    hybrid: 'Hybrid (Ticks + M1 EMA)',
    ema_pullback: 'EMA Pullback',
    bos_trend: 'Trend-Following BOS',
    bos_idm: 'BOS + Inducement (IDM) Sweep',
    breaker_flip: 'Key Zone Breaker Flip',
    hybrid_bos_idm: 'Hybrid: Trend-BOS + IDM',
    hybrid_all: 'Hybrid: Full Confluence (All 3)',
    auto_route: 'Auto-Router (Best Fit)'
  };
  let msg = `Strategy switched live to ${names[mode] || mode}`;
  if (d.auto_added_synthetics && d.auto_added_synthetics.length > 0) {
    d.auto_added_synthetics.forEach(s => selectedSymbols.add(s));
    renderSymbols();
    msg += ` (+${d.auto_added_synthetics.length} synthetic pair(s) auto-added)`;
  }
  showToast(msg);
  refresh();
}

async function onToggleRecommendedDefaults(checked) {
  if (checked && recommendedDefaults) {
    CONTROL_FIELDS.forEach(f => {
      const el = document.getElementById(f);
      if (el && recommendedDefaults[f] !== undefined) el.value = recommendedDefaults[f];
    });
  }
  applySettingsLock(checked);
  await fetch('/api/config', {
    method: 'POST', headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ enforce_recommended_defaults: checked })
  });
  showToast(checked ? 'Recommended defaults enforced & locked!' : 'Settings unlocked for manual editing.');
  refresh();
}

const mediaDark = window.matchMedia('(prefers-color-scheme: dark)');
function applyTheme(mode) {
  document.documentElement.setAttribute('data-theme', mode === 'system' ? (mediaDark.matches ? 'dark' : 'light') : mode);
}
function setTheme(mode) { localStorage.setItem('dolphin_theme', mode); applyTheme(mode); }
(function initTheme() {
  const saved = localStorage.getItem('dolphin_theme') || 'system';
  document.getElementById('themeSelect').value = saved;
  applyTheme(saved);
})();

function toggleCard(cardId) {
  const el = document.getElementById(cardId);
  if (!el) return;
  const isCollapsed = el.classList.toggle('collapsed');
  try { localStorage.setItem('dolphin_collapse_' + cardId, isCollapsed ? '1' : '0'); } catch (e) {}
}

function showNotice(title, message) {
  document.getElementById('noticeTitle').innerText = title;
  document.getElementById('noticeText').innerText = message;
  document.getElementById('noticeModal').classList.add('open');
}
function closeNoticeModal() { document.getElementById('noticeModal').classList.remove('open'); }
function openResetModal() { document.getElementById('resetModal').classList.add('open'); }
function closeResetModal() { document.getElementById('resetModal').classList.remove('open'); }

function showToast(message) {
  const wrap = document.getElementById('toastWrap');
  const el = document.createElement('div');
  el.className = 'toast';
  el.innerText = message;
  wrap.appendChild(el);
  setTimeout(() => { el.remove(); }, 3000);
}

let allSymbolItems = [], selectedSymbols = new Set(), activeSymbolFilter = 'all';
let configLoadedOnce = false, latestPositions = [], latestBySymbol = [], latestRecent = [];
let savedAccountsList = [], knownServersList = [];

function fmtMoney(v) {
  const n = Number(v || 0);
  return (n >= 0 ? '$' : '-$') + Math.abs(n).toFixed(2);
}
function setColoredMoney(id, val) {
  const el = document.getElementById(id);
  const n = Number(val || 0);
  el.innerText = fmtMoney(n);
  el.className = 'k-val ' + (n > 0 ? 'pos' : (n < 0 ? 'neg' : ''));
}

function renderSavedAccountsAndServers(accounts, servers, currentServer) {
  savedAccountsList = accounts || [];
  knownServersList = servers || [];
  const accSel = document.getElementById('savedAccountSelect');
  accSel.innerHTML = '<option value="">-- Select a saved account --</option>' +
    savedAccountsList.map((a, idx) => `<option value="${idx}">${a.account} | ${a.server}</option>`).join('');
  const srvSel = document.getElementById('broker_server_select');
  const srvCustom = document.getElementById('broker_server_custom');
  const cur = currentServer || 'Deriv-Demo';
  srvSel.innerHTML = knownServersList.map(s => `<option value="${s}">${s}</option>`).join('') + '<option value="__CUSTOM__">+ Custom Server...</option>';
  if (knownServersList.includes(cur)) { srvSel.value = cur; srvCustom.style.display = 'none'; }
  else { srvSel.value = '__CUSTOM__'; srvCustom.style.display = 'block'; srvCustom.value = cur; }
}
function onSelectServer(val) {
  document.getElementById('broker_server_custom').style.display = (val === '__CUSTOM__') ? 'block' : 'none';
}
function onSelectSavedAccount(idx) {
  if (idx === '') return;
  const a = savedAccountsList[Number(idx)];
  if (!a) return;
  document.getElementById('broker_account').value = a.account || '';
  document.getElementById('broker_password').value = a.password || '';
  renderSavedAccountsAndServers(savedAccountsList, knownServersList, a.server || 'Deriv-Demo');
}

async function connectBroker() {
  const srvSel = document.getElementById('broker_server_select').value;
  const server = (srvSel === '__CUSTOM__' ? document.getElementById('broker_server_custom').value.trim() : srvSel) || 'Deriv-Demo';
  const res = await fetch('/api/connect', {
    method: 'POST', headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ account: document.getElementById('broker_account').value.trim(), password: document.getElementById('broker_password').value, server })
  });
  const d = await res.json();
  if (d.ok) {
    renderSavedAccountsAndServers(d.saved_accounts, d.known_servers, d.server);
    showToast(`Connected to ${d.login} (${d.server})`);
    await loadSymbols();
  } else showNotice('Connection Failed', d.error || 'Could not connect.');
  refresh();
}

function renderTables() {
  const pq = document.getElementById('posSearch').value.trim().toLowerCase();
  const pt = document.getElementById('posTypeFilter').value;
  const pbe = document.getElementById('posBeFilter').value;
  const filteredPos = latestPositions.filter(p =>
    (!pq || String(p.symbol || '').toLowerCase().includes(pq) || String(p.ticket || '').includes(pq)) &&
    (pt === 'ALL' || p.type === pt) &&
    (pbe === 'ALL' || (pbe === 'YES' ? p.be_locked : !p.be_locked))
  );
  document.getElementById('posCount').innerText = `${filteredPos.length} shown`;
  document.getElementById('posTable').innerHTML = filteredPos.length
    ? filteredPos.map(p => `<tr><td>${p.ticket}</td><td>${p.symbol}</td><td>${p.type}</td><td>${p.volume}</td><td>${p.price_open}</td><td>${p.sl}</td><td>${p.tp}</td><td>${fmtMoney(p.peak_profit)}</td><td class="${p.profit>=0?'pos':'neg'}">${fmtMoney(p.profit)}</td><td>${p.be_locked?'Yes':'-'}</td></tr>`).join('')
    : '<tr><td colspan="10" class="muted">No matching open positions</td></tr>';

  const sq = document.getElementById('symStatsSearch').value.trim().toLowerCase();
  const spnl = document.getElementById('symStatsPnlFilter').value;
  const filteredSym = latestBySymbol.filter(b =>
    (!sq || String(b.symbol || '').toLowerCase().includes(sq)) &&
    (spnl === 'ALL' || (spnl === 'POS' ? b.pnl >= 0 : b.pnl < 0))
  );
  document.getElementById('symStatsCount').innerText = `${filteredSym.length} shown`;
  document.getElementById('symStatsTable').innerHTML = filteredSym.length
    ? filteredSym.map(b => `<tr><td>${b.symbol}</td><td>${b.trades}</td><td>${b.wins}</td><td>${b.win_rate}%</td><td class="${b.pnl>=0?'pos':'neg'}">${fmtMoney(b.pnl)}</td></tr>`).join('')
    : '<tr><td colspan="5" class="muted">No matching symbol stats</td></tr>';

  const rq = document.getElementById('recentSearch').value.trim().toLowerCase();
  const rt = document.getElementById('recentTypeFilter').value;
  const rr = document.getElementById('recentResultFilter').value;
  const filteredRec = latestRecent.filter(t =>
    (!rq || String(t.symbol || '').toLowerCase().includes(rq) || String(t.reason || '').toLowerCase().includes(rq)) &&
    (rt === 'ALL' || t.type === rt) &&
    (rr === 'ALL' || (rr === 'WIN' ? t.profit > 0 : t.profit < 0))
  );
  document.getElementById('recentCount').innerText = `${filteredRec.length} shown`;
  document.getElementById('recentTable').innerHTML = filteredRec.length
    ? filteredRec.map(t => `<tr><td>${(t.closed_at||'').slice(11)}</td><td>${t.symbol}</td><td>${t.type}</td><td>${t.volume}</td><td>${Math.round((t.confidence||0)*100)}%</td><td>${t.reason}</td><td class="${t.profit>=0?'pos':'neg'}">${fmtMoney(t.profit)}</td></tr>`).join('')
    : '<tr><td colspan="7" class="muted">No matching closed trades</td></tr>';
}

async function refresh() {
  const res = await fetch('/api/status');
  const d = await res.json();
  const s = d.stats || {};
  recommendedDefaults = d.recommended_defaults || {};

  const stratLabels = {
    pure_ticks: 'Pure Ticks',
    hybrid: 'Hybrid',
    ema_pullback: 'EMA Pullback',
    bos_trend: 'Trend-BOS',
    bos_idm: 'BOS+IDM',
    breaker_flip: 'Breaker Flip',
    hybrid_bos_idm: 'Hybrid BOS+IDM',
    hybrid_all: 'Full Confluence',
    auto_route: 'Auto-Router (Best Fit)'
  };
  const stratName = stratLabels[d.config.strategy_mode] || 'Pure Ticks';

  document.getElementById('statusSub').innerHTML =
    `MT5: <span class="badge ${d.connected ? 'badge-on' : 'badge-off'}">${d.connected ? 'Connected' : 'Offline'}</span> ` +
    `Bot: <span class="badge ${d.running ? 'badge-on' : 'badge-off'}">${d.running ? 'Running' : 'Stopped'}</span> ` +
    `| Strategy: <strong>${stratName}</strong> | Active Pairs: ${(d.config.selected_symbols || []).length} | Blacklisted: ${d.blacklisted.join(', ') || 'None'}`;

  document.getElementById('kBalance').innerText = fmtMoney(d.balance);
  document.getElementById('kEquity').innerText = fmtMoney(d.equity);
  setColoredMoney('kDaily', d.daily_pnl);
  const floorEl = document.getElementById('kFloor');
  if (d.daily_floor_pnl !== null && d.daily_floor_pnl !== undefined) {
    floorEl.innerText = fmtMoney(d.daily_floor_pnl);
    floorEl.className = 'k-val pos';
  } else {
    floorEl.innerText = '--';
    floorEl.className = 'k-val';
  }
  setColoredMoney('kFloat', d.floating_pnl);
  setColoredMoney('kNet', s.net_pnl);
  document.getElementById('kOpened').innerText = s.total_opened ?? 0;
  document.getElementById('kWL').innerText = `${s.wins ?? 0} / ${s.losses ?? 0}`;
  document.getElementById('kWR').innerText = `${s.win_rate ?? 0}%`;

  if (!configLoadedOnce && d.config) {
    configLoadedOnce = true;
    selectedSymbols = new Set(d.config.selected_symbols || []);
    document.getElementById('broker_account').value = d.config.account || '';
    document.getElementById('broker_password').value = d.config.password || '';
    renderSavedAccountsAndServers(d.saved_accounts, d.known_servers, d.config.server || 'Deriv-Demo');
    document.getElementById('strategy_mode').value = d.config.strategy_mode || 'pure_ticks';
    const enforce = !!d.config.enforce_recommended_defaults;
    document.getElementById('enforce_recommended_defaults').checked = enforce;
    CONTROL_FIELDS.forEach(f => {
      const el = document.getElementById(f);
      if (el && d.config[f] !== undefined) el.value = d.config[f];
    });
    applySettingsLock(enforce);
    await loadSymbols();
  }

  latestPositions = d.positions || [];
  latestBySymbol = s.by_symbol || [];
  latestRecent = s.recent_trades || [];
  renderTables();
  document.getElementById('logBox').innerHTML = (d.logs || []).map(l => `<div>${l}</div>`).join('');
}

async function loadSymbols() {
  const res = await fetch('/api/symbols');
  const d = await res.json();
  allSymbolItems = d.items || (d.symbols || []).map(n => ({ name: n, category: 'other', visible: false }));
  updateSymbolFilterCounts();
  renderSymbols();
}

function setSymbolFilter(cat) {
  activeSymbolFilter = cat;
  document.querySelectorAll('#symFilters .filter-chip').forEach(btn => btn.classList.toggle('active', btn.dataset.cat === cat));
  renderSymbols();
}

function updateSymbolFilterCounts() {
  const availSet = new Set(allSymbolItems.map(i => i.name));
  const counts = { all: allSymbolItems.length, favorites: 0, forex: 0, synthetic: 0, metal: 0, crypto: 0 };
  allSymbolItems.forEach(it => {
    if (selectedSymbols.has(it.name)) counts.favorites++;
    if (counts[it.category] !== undefined) counts[it.category]++;
  });
  const labels = {
    all: `All (${counts.all})`, favorites: `&#9733; Favorites (${counts.favorites})`,
    forex: `Forex (${counts.forex})`, synthetic: `Synthetic (${counts.synthetic})`,
    metal: `Metal (${counts.metal})`, crypto: `Crypto (${counts.crypto})`
  };
  document.querySelectorAll('#symFilters .filter-chip').forEach(btn => { if (labels[btn.dataset.cat]) btn.innerHTML = labels[btn.dataset.cat]; });
  document.getElementById('symCount').innerText = `Selected: ${Array.from(selectedSymbols).filter(n => availSet.has(n)).length}`;
}

function renderSymbols() {
  const q = document.getElementById('symSearch').value.trim().toLowerCase();
  const filtered = allSymbolItems.filter(it =>
    (!q || it.name.toLowerCase().includes(q)) &&
    (activeSymbolFilter === 'all' || (activeSymbolFilter === 'favorites' ? selectedSymbols.has(it.name) : it.category === activeSymbolFilter))
  ).sort((a, b) => (selectedSymbols.has(a.name) ? 0 : 1) - (selectedSymbols.has(b.name) ? 0 : 1) || a.name.localeCompare(b.name));
  const grid = document.getElementById('symGrid');
  grid.innerHTML = filtered.length ? filtered.map(it => {
    const safe = it.name.replace(/"/g, '&quot;');
    const isSel = selectedSymbols.has(it.name);
    return `<label class="sym-item ${isSel?'selected-item':''}"><input type="checkbox" value="${safe}" ${isSel?'checked':''} onchange="onToggleSym(this)"> <span>${it.name}</span><span class="sym-cat">${it.category}</span></label>`;
  }).join('') : '<div class="muted">No matching symbols found.</div>';
  updateSymbolFilterCounts();
}

async function onToggleSym(el) {
  if (el.checked) selectedSymbols.add(el.value); else selectedSymbols.delete(el.value);
  renderSymbols();
  const list = Array.from(selectedSymbols).sort();
  await fetch('/api/config', { method:'POST', headers:{'Content-Type':'application/json'}, body: JSON.stringify({ selected_symbols: list }) });
  showToast(`Live updated: ${list.length} symbol(s) active`);
}

async function saveSymbols() {
  const list = Array.from(selectedSymbols).sort();
  await fetch('/api/config', { method:'POST', headers:{'Content-Type':'application/json'}, body: JSON.stringify({ selected_symbols: list }) });
  showNotice('Symbols Saved', `Successfully saved and synced ${list.length} symbol(s).`);
  refresh();
}

async function startBot() { await fetch('/api/start', {method:'POST'}); showToast('Dolphin Pro started'); refresh(); }
async function stopBot() { await fetch('/api/stop', {method:'POST'}); showToast('Dolphin Pro stopped'); refresh(); }
async function closeProfitableTrades() {
  const d = await (await fetch('/api/close_profitable', { method: 'POST' })).json();
  if (!d.ok) showNotice('Close Failed', d.error || 'Error');
  else if (d.closed === 0) showToast('No profitable open trades');
  else showNotice('Profits Banked', `Closed ${d.closed} trade(s) for +$${Number(d.total_profit).toFixed(2)}.`);
  refresh();
}
async function confirmResetDrawdownAndRestart() {
  closeResetModal();
  const d = await (await fetch('/api/reset_drawdown', {method:'POST'})).json();
  if (!d.ok) showNotice('Reset Failed', d.error || 'Failed to reset.');
  else showToast('Full reset complete!');
  refresh();
}

async function saveConfig(isLive = false) {
  if (document.getElementById('enforce_recommended_defaults').checked) return;
  const payload = {
    atr_timeframe: document.getElementById('atr_timeframe').value,
    atr_period: parseInt(document.getElementById('atr_period').value),
    atr_sl_multiplier: parseFloat(document.getElementById('atr_sl_multiplier').value),
    atr_tp_multiplier: parseFloat(document.getElementById('atr_tp_multiplier').value),
    atr_be_trigger_ratio: parseFloat(document.getElementById('atr_be_trigger_ratio').value),
    atr_be_lock_ratio: parseFloat(document.getElementById('atr_be_lock_ratio').value),
    atr_trail_start_ratio: parseFloat(document.getElementById('atr_trail_start_ratio').value),
    atr_trail_distance_ratio: parseFloat(document.getElementById('atr_trail_distance_ratio').value),
    pullback_min_profit_usd: parseFloat(document.getElementById('pullback_min_profit_usd').value),
    pullback_retrace_ratio: parseFloat(document.getElementById('pullback_retrace_ratio').value),
    max_lot_scale_mult: parseFloat(document.getElementById('max_lot_scale_mult').value),
    max_lot_cap: parseFloat(document.getElementById('max_lot_cap').value),
    max_total_trades: parseInt(document.getElementById('max_total_trades').value),
    daily_profit_target_usd: parseFloat(document.getElementById('daily_profit_target_usd').value),
    profit_lock_activate_usd: parseFloat(document.getElementById('profit_lock_activate_usd').value),
    profit_lock_ratio: parseFloat(document.getElementById('profit_lock_ratio').value),
    floor_min_profit_usd: parseFloat(document.getElementById('floor_min_profit_usd').value),
    max_drawdown_usd: parseFloat(document.getElementById('max_drawdown_usd').value),
    max_trade_seconds: parseInt(document.getElementById('max_trade_seconds').value),
    loss_bias_lock_seconds: parseInt(document.getElementById('loss_bias_lock_seconds').value)
  };
  await fetch('/api/config', {method:'POST', headers:{'Content-Type':'application/json'}, body: JSON.stringify(payload)});
  if (isLive) showToast('Settings applied live!');
  else showNotice('Settings Saved', 'All settings saved and applied.');
}

setInterval(refresh, 2000);
refresh();
</script>
</body>
</html>
'''

REQUIREMENTS_TXT = """flask>=3.0.0
MetaTrader5>=5.0.45
requests>=2.31.0
"""

def build():
    os.makedirs("templates", exist_ok=True)
    with open("app.py", "w", encoding="utf-8") as f:
        f.write(APP_PY.lstrip())
    with open(os.path.join("templates", "index.html"), "w", encoding="utf-8") as f:
        f.write(INDEX_HTML.lstrip())
    with open("requirements.txt", "w", encoding="utf-8") as f:
        f.write(REQUIREMENTS_TXT.lstrip())
    print("Dolphin Pro built successfully: app.py, templates/index.html, requirements.txt")

if __name__ == "__main__":
    build()