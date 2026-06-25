/-!
# Poly-OKX-5m-Bot 策略形式化模型

本文件将 `poly-okx-5m-bot` 项目中 `strategy.py` 的核心交易策略逻辑
移植到 Lean 4，作为形式化验证的基础。

对应 Python 源文件：`src/poly_okx_5m_bot/strategy.py`
-/

namespace PolyLeanVerify

/-- 方向：Up 或 Down，对应 Polymarket BTC 5 分钟市场的两个 outcome -/
inductive Direction where
  | up | down
  deriving Repr

/-- 风控参数，对应 Python `Settings` 中的 paper trading 参数 -/
structure Settings where
  /-- 单笔最大 USDC 投入 (`PAPER_MAX_USDC_PER_TRADE`) -/
  paper_max_usdc_per_trade : Float
  /-- 最小 edge 阈值 (`PAPER_MIN_EDGE`) -/
  paper_min_edge : Float
  /-- 最大可接受 ask 价 (`PAPER_MAX_ASK`) -/
  paper_max_ask : Float
  /-- 最大可接受 spread (`PAPER_MAX_SPREAD`) -/
  paper_max_spread : Float
  /-- 冷却期秒数 (`PAPER_COOLDOWN_SECONDS`) -/
  paper_cooldown_seconds : Float
  /-- 距收盘最小秒数 (`PAPER_MIN_SECONDS_BEFORE_CLOSE`) -/
  paper_min_seconds_before_close : Float
  deriving Repr

/-- 盘口最优报价，对应 Python `TopOfBook` -/
structure TopOfBook where
  bid : Option Float
  ask : Option Float
  deriving Repr

/-- spread：`max 0 (ask - bid)`（若两者都存在），否则无定义 -/
def TopOfBook.spread (b : TopOfBook) : Option Float :=
  match b.bid, b.ask with
  | some bid, some ask => some (max 0 (ask - bid))
  | _, _ => none

/-- OKX 行情快照，对应 Python `OkxTicker`（仅保留策略用到的 `last` 字段） -/
structure OkxTicker where
  last : Float
  deriving Repr

/-- 模拟交易信号，对应 Python `PaperSignal` -/
structure PaperSignal where
  direction : Direction
  ask : Float
  size_usdc : Float
  edge : Float
  deriving Repr

/-- Float 绝对值（Lean 4 core 未为 Float 自动提供 `abs`） -/
def floatAbs (x : Float) : Float := if x < 0 then -x else x

/--
置信度计算，对应 Python:
```python
distance = abs(ticker.last - start_price)
confidence = min(0.95, 0.50 + distance / max(start_price, 1.0) * 100)
```
-/
def confidence (last start_price : Float) : Float :=
  min 0.95 (0.50 + floatAbs (last - start_price) / max start_price 1.0 * 100)

/--
内部信号生成逻辑（通过 ask 守卫后的部分），对应 Python
`PaperStrategy._signal_for_book` 中 spread 检查之后的逻辑。
-/
def signalForBookInner (s : Settings) (dir : Direction) (ticker : OkxTicker)
    (start_price : Float) (ask : Float) : Option PaperSignal :=
  if confidence ticker.last start_price - ask < s.paper_min_edge then
    none
  else
    some ⟨dir, ask, s.paper_max_usdc_per_trade, confidence ticker.last start_price - ask⟩

/--
核心信号生成逻辑，对应 Python `PaperStrategy._signal_for_book`。

返回 `some signal` 表示发出模拟买入信号，`none` 表示不交易。
守卫链：ask 存在 → ask ≤ max_ask → spread 未超限 → edge ≥ min_edge。
-/
def signalForBook (s : Settings) (dir : Direction) (book : TopOfBook)
    (ticker : OkxTicker) (start_price : Float) : Option PaperSignal :=
  match book.ask with
  | none => none
  | some ask =>
    if ask > s.paper_max_ask then
      none
    else
      match book.spread with
      | some sp => if sp > s.paper_max_spread then none
                   else signalForBookInner s dir ticker start_price ask
      | none => signalForBookInner s dir ticker start_price ask

/--
方向判定，对应 Python `evaluate` 中的：
```python
direction = "Up" if ticker.last >= market.start_price else "Down"
```
-/
def direction (last start_price : Float) : Direction :=
  if last ≥ start_price then Direction.up else Direction.down

/-! ## 完整策略模型

以下结构和函数对应 Python `strategy.py` 中 `evaluate` 的完整逻辑，
包括冷却期、市场过期、start_price 缺失三层守卫。
-/

/-- Polymarket 市场信息，对应 Python `PolyMarket`（仅保留策略用到的字段） -/
structure PolyMarket where
  /-- 起始价（可能缺失） -/
  start_price : Option Float
  /-- 市场开始时间戳（秒） -/
  start_ts : Float
  /-- 市场结束时间戳（秒） -/
  end_ts : Float
  deriving Repr

/-- 双向盘口，对应 Python `MarketBooks` -/
structure MarketBooks where
  up : TopOfBook
  down : TopOfBook
  deriving Repr

/-- 策略状态，对应 Python `PaperStrategy`（含 `_last_trade_at` 状态字段） -/
structure PaperStrategy where
  settings : Settings
  /-- 上次交易时间戳，对应 Python `_last_trade_at` -/
  last_trade_at : Float
  deriving Repr

/-- 距收盘剩余秒数，对应 Python `seconds_before_close` -/
def secondsBeforeClose (market : PolyMarket) (now : Float) : Float :=
  market.end_ts - now

/--
完整策略评估，对应 Python `PaperStrategy.evaluate`。

守卫链：冷却期 → 市场未过期 → start_price 存在 → 方向判定 → signalForBook。

返回 `some signal` 表示发出模拟买入信号，`none` 表示不交易。
Python 中的状态更新 (`_last_trade_at = now`) 在此纯函数模型中省略，
安全性质仅依赖于守卫链结构，与状态更新无关。
-/
def evaluate (strategy : PaperStrategy) (market : PolyMarket) (books : MarketBooks)
    (ticker : OkxTicker) (now : Float) : Option PaperSignal :=
  if now - strategy.last_trade_at < strategy.settings.paper_cooldown_seconds then
    none
  else if secondsBeforeClose market now < strategy.settings.paper_min_seconds_before_close then
    none
  else match market.start_price with
    | none => none
    | some start_price =>
      match direction ticker.last start_price with
      | Direction.up => signalForBook strategy.settings Direction.up books.up ticker start_price
      | Direction.down => signalForBook strategy.settings Direction.down books.down ticker start_price

end PolyLeanVerify
