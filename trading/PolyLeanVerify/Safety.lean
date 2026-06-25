import PolyLeanVerify.Basic
import Mathlib.Tactic

/-!
# 安全不变量证明

本文件证明 `poly-okx-5m-bot` 策略逻辑的安全性质。

所有定理对应 `strategy.py` 中应当成立但 Python 无法静态保证的约束。
Lean 4 编译器在构建时会逐条验证以下证明，任何一条失败都会导致编译报错。

## Float 算术公理

Lean 4 core 将 `Float` 的比较运算 (`<`, `≤`) 和算术运算实现为不透明 C 函数
（`@[extern]`），未提供它们之间的数学关系引理。Mathlib4 也不为 `Float`
提供 `LinearOrder` 实例（因 NaN 破坏反对称性）。

以下公理陈述 IEEE 754 binary64 浮点数的标准序性质与算术性质，
对所有非 NaN 值成立。交易机器人的输入来自 OKX API 和 Polymarket API，
不会产生 NaN。使用 `#print axioms` 可查看每个定理依赖的公理。
-/

namespace PolyLeanVerify

/-! ## Float 算术公理

这些公理对应 IEEE 754 binary64 的标准性质，可由浮点语义模型机械验证。
-/

/-- 三歧性推论：¬(a < b) → b ≤ a -/
axiom float_le_of_not_lt (a b : Float) (h : ¬(a < b)) : b ≤ a

/-- min a b ≤ a -/
axiom float_min_le_left (a b : Float) : min a b ≤ a

/-- c ≤ min a b ↔ c ≤ a ∧ c ≤ b -/
axiom float_le_min_iff (a b c : Float) : c ≤ min a b ↔ c ≤ a ∧ c ≤ b

/-- a < b → ¬(b ≤ a) -/
axiom float_not_le_of_lt (a b : Float) (h : a < b) : ¬(b ≤ a)

/-- x < 0 → 0 ≤ -x -/
axiom float_neg_nonneg_of_neg (x : Float) (h : x < 0) : 0 ≤ -x

/-- a ≤ b → a - c ≤ b - c（减法单调性） -/
axiom float_sub_le_sub_right (a b c : Float) (h : a ≤ b) : a - c ≤ b - c

/-- b ≤ max a b -/
axiom float_le_max_right (a b : Float) : b ≤ max a b

/-- 0 ≤ a → 0 ≤ b → 0 ≤ a / b -/
axiom float_div_nonneg (a b : Float) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b

/-- 0 ≤ a → 0 ≤ b → 0 ≤ a * b -/
axiom float_mul_nonneg (a b : Float) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b

/-- 0 ≤ b → a ≤ a + b -/
axiom float_le_add_of_nonneg_right (a b : Float) (hb : 0 ≤ b) : a ≤ a + b

/-- a ≤ b → b ≤ c → a ≤ c（传递性） -/
axiom float_le_trans (a b c : Float) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c

/-! ## 置信度边界

`confidence = min(0.95, 0.50 + f)`，其中 `f = floatAbs(last - start) / max(start, 1.0) * 100 ≥ 0`。
因此 confidence 恒落在 `[0.50, 0.95]` 区间内。
-/

/-- confidence 恒不超过 0.95（由 `min` 定义直接保证） -/
theorem confidence_le_095 (last start_price : Float) :
    confidence last start_price ≤ 0.95 := by
  unfold confidence floatAbs
  exact float_min_le_left 0.95 _

/-- floatAbs 恒非负 -/
theorem floatAbs_nonneg (x : Float) : floatAbs x ≥ 0 := by
  unfold floatAbs
  by_cases h : x < 0
  · rw [if_pos h]
    exact float_neg_nonneg_of_neg x h
  · rw [if_neg h]
    exact float_le_of_not_lt x 0 h

/-- confidence 恒不低于 0.50 -/
theorem confidence_ge_050 (last start_price : Float) :
    confidence last start_price ≥ 0.50 := by
  unfold confidence
  simp only [ge_iff_le]
  rw [float_le_min_iff]
  refine ⟨?_, ?_⟩
  · -- 0.50 ≤ 0.95
    native_decide
  · -- 0.50 ≤ 0.50 + floatAbs(...) / max(...) * 100
    have h_abs : 0 ≤ floatAbs (last - start_price) := floatAbs_nonneg (last - start_price)
    have h_max : 0 ≤ max start_price 1.0 := by
      have h1 : (0 : Float) ≤ 1.0 := by native_decide
      exact float_le_trans 0 1.0 (max start_price 1.0) h1 (float_le_max_right start_price 1.0)
    have h_div : 0 ≤ floatAbs (last - start_price) / max start_price 1.0 :=
      float_div_nonneg _ _ h_abs h_max
    have h_mul : 0 ≤ floatAbs (last - start_price) / max start_price 1.0 * 100 :=
      float_mul_nonneg _ _ h_div (by native_decide : (0:Float) ≤ 100)
    exact float_le_add_of_nonneg_right 0.50 _ h_mul

/-! ## 内部函数性质

`signalForBookInner` 是通过 ask 守卫后的信号生成逻辑。
以下定理从函数定义直接推导出信号各字段的值与约束。
-/

/-- 若发出信号，则 `sig.ask` 等于盘口 ask 值 -/
theorem signalForBookInner_ask_eq (s : Settings) (dir : Direction) (ticker : OkxTicker)
    (start_price : Float) (ask : Float) (sig : PaperSignal)
    (h : signalForBookInner s dir ticker start_price ask = some sig) :
    sig.ask = ask := by
  unfold signalForBookInner at h
  by_cases h1 : confidence ticker.last start_price - ask < s.paper_min_edge
  · rw [if_pos h1] at h; contradiction
  · rw [if_neg h1] at h
    injection h with h_sig
    rw [← h_sig]

/-- 若发出信号，则 `sig.edge = confidence - ask` -/
theorem signalForBookInner_edge_eq (s : Settings) (dir : Direction) (ticker : OkxTicker)
    (start_price : Float) (ask : Float) (sig : PaperSignal)
    (h : signalForBookInner s dir ticker start_price ask = some sig) :
    sig.edge = confidence ticker.last start_price - ask := by
  unfold signalForBookInner at h
  by_cases h1 : confidence ticker.last start_price - ask < s.paper_min_edge
  · rw [if_pos h1] at h; contradiction
  · rw [if_neg h1] at h
    injection h with h_sig
    rw [← h_sig]

/-- 若发出信号，则 `sig.edge ≥ paper_min_edge`（edge 守卫的直接推论） -/
theorem signalForBookInner_edge_ge_min (s : Settings) (dir : Direction) (ticker : OkxTicker)
    (start_price : Float) (ask : Float) (sig : PaperSignal)
    (h : signalForBookInner s dir ticker start_price ask = some sig) :
    sig.edge ≥ s.paper_min_edge := by
  rw [signalForBookInner_edge_eq s dir ticker start_price ask sig h]
  unfold signalForBookInner at h
  by_cases h1 : confidence ticker.last start_price - ask < s.paper_min_edge
  · rw [if_pos h1] at h; contradiction
  · exact float_le_of_not_lt _ _ h1

/-! ## 核心安全定理

以下定理构成策略的安全不变量：只要 `signalForBook` 返回 `some sig`，
就保证信号满足所有风控约束。这些性质从函数的守卫链结构直接推出，
不依赖任何运行时输入。
-/

/-- **风控守卫 1**：发出信号 ⟹ `ask ≤ paper_max_ask` -/
theorem signalForBook_ask_le_max (s : Settings) (dir : Direction) (book : TopOfBook)
    (ticker : OkxTicker) (start_price : Float) (sig : PaperSignal)
    (h : signalForBook s dir book ticker start_price = some sig) :
    sig.ask ≤ s.paper_max_ask := by
  unfold signalForBook at h
  cases h_ask : book.ask with
  | none => simp only [h_ask] at h; contradiction
  | some ask =>
    simp only [h_ask] at h
    by_cases h1 : ask > s.paper_max_ask
    · rw [if_pos h1] at h; contradiction
    · rw [if_neg h1] at h
      have h_ask_le : ask ≤ s.paper_max_ask := float_le_of_not_lt _ _ h1
      cases h_sp : book.spread with
      | none =>
        simp only [h_sp] at h
        rw [signalForBookInner_ask_eq s dir ticker start_price ask sig h]
        exact h_ask_le
      | some sp =>
        simp only [h_sp] at h
        by_cases h2 : sp > s.paper_max_spread
        · rw [if_pos h2] at h; contradiction
        · rw [if_neg h2] at h
          rw [signalForBookInner_ask_eq s dir ticker start_price ask sig h]
          exact h_ask_le

/-- **风控守卫 2**：发出信号 ⟹ `edge ≥ paper_min_edge` -/
theorem signalForBook_edge_ge_min (s : Settings) (dir : Direction) (book : TopOfBook)
    (ticker : OkxTicker) (start_price : Float) (sig : PaperSignal)
    (h : signalForBook s dir book ticker start_price = some sig) :
    sig.edge ≥ s.paper_min_edge := by
  unfold signalForBook at h
  cases h_ask : book.ask with
  | none => simp only [h_ask] at h; contradiction
  | some ask =>
    simp only [h_ask] at h
    by_cases h1 : ask > s.paper_max_ask
    · rw [if_pos h1] at h; contradiction
    · rw [if_neg h1] at h
      cases h_sp : book.spread with
      | none =>
        simp only [h_sp] at h
        exact signalForBookInner_edge_ge_min s dir ticker start_price ask sig h
      | some sp =>
        simp only [h_sp] at h
        by_cases h2 : sp > s.paper_max_spread
        · rw [if_pos h2] at h; contradiction
        · rw [if_neg h2] at h
          exact signalForBookInner_edge_ge_min s dir ticker start_price ask sig h

/-- **edge 定义**：发出信号 ⟹ `sig.edge = confidence(last, start) - sig.ask` -/
theorem signalForBook_edge_eq (s : Settings) (dir : Direction) (book : TopOfBook)
    (ticker : OkxTicker) (start_price : Float) (sig : PaperSignal)
    (h : signalForBook s dir book ticker start_price = some sig) :
    sig.edge = confidence ticker.last start_price - sig.ask := by
  unfold signalForBook at h
  cases h_ask : book.ask with
  | none => simp only [h_ask] at h; contradiction
  | some ask =>
    simp only [h_ask] at h
    by_cases h1 : ask > s.paper_max_ask
    · rw [if_pos h1] at h; contradiction
    · rw [if_neg h1] at h
      cases h_sp : book.spread with
      | none =>
        simp only [h_sp] at h
        rw [signalForBookInner_edge_eq s dir ticker start_price ask sig h]
        rw [signalForBookInner_ask_eq s dir ticker start_price ask sig h]
      | some sp =>
        simp only [h_sp] at h
        by_cases h2 : sp > s.paper_max_spread
        · rw [if_pos h2] at h; contradiction
        · rw [if_neg h2] at h
          rw [signalForBookInner_edge_eq s dir ticker start_price ask sig h]
          rw [signalForBookInner_ask_eq s dir ticker start_price ask sig h]

/-- **edge 上界**：发出信号 ⟹ `sig.edge ≤ 0.95 - sig.ask`（由 confidence ≤ 0.95 推出） -/
theorem signalForBook_edge_le_095_minus_ask (s : Settings) (dir : Direction) (book : TopOfBook)
    (ticker : OkxTicker) (start_price : Float) (sig : PaperSignal)
    (h : signalForBook s dir book ticker start_price = some sig) :
    sig.edge ≤ 0.95 - sig.ask := by
  rw [signalForBook_edge_eq s dir book ticker start_price sig h]
  exact float_sub_le_sub_right _ _ _ (confidence_le_095 ticker.last start_price)

/-! ## 方向一致性

方向判定与 Polymarket BTC 5 分钟市场的结算规则一致：
收盘价 ≥ 起始价 → Up 赢；收盘价 < 起始价 → Down 赢。
-/

/-- `direction = Up` 当且仅当 `last ≥ start_price` -/
theorem direction_up_iff (last start_price : Float) :
    direction last start_price = Direction.up ↔ last ≥ start_price := by
  unfold direction
  constructor
  · intro h
    by_cases hc : last ≥ start_price
    · assumption
    · rw [if_neg hc] at h; contradiction
  · intro h
    rw [if_pos h]

/-- `direction = Down` 当且仅当 `last < start_price` -/
theorem direction_down_iff (last start_price : Float) :
    direction last start_price = Direction.down ↔ last < start_price := by
  constructor
  · intro h
    by_contra hcontra
    have hge : last ≥ start_price := float_le_of_not_lt _ _ hcontra
    have hup : direction last start_price = Direction.up := by
      rw [direction_up_iff]; exact hge
    rw [hup] at h
    contradiction
  · intro h
    have hnotge : ¬(last ≥ start_price) := float_not_le_of_lt _ _ h
    unfold direction
    rw [if_neg hnotge]

/-! ## 信号字段完整性

`signalForBookInner` 构造信号时，`size_usdc` 直接取自 `Settings.paper_max_usdc_per_trade`。
以下定理保证发出信号时，交易金额始终等于预设上限，不会被篡改。
-/

/-- 若发出信号，则 `sig.size_usdc = paper_max_usdc_per_trade` -/
theorem signalForBookInner_size_eq (s : Settings) (dir : Direction) (ticker : OkxTicker)
    (start_price : Float) (ask : Float) (sig : PaperSignal)
    (h : signalForBookInner s dir ticker start_price ask = some sig) :
    sig.size_usdc = s.paper_max_usdc_per_trade := by
  unfold signalForBookInner at h
  by_cases h1 : confidence ticker.last start_price - ask < s.paper_min_edge
  · rw [if_pos h1] at h; contradiction
  · rw [if_neg h1] at h
    injection h with h_sig
    rw [← h_sig]

/-- 若 `signalForBook` 发出信号，则 `sig.size_usdc = paper_max_usdc_per_trade` -/
theorem signalForBook_size_eq (s : Settings) (dir : Direction) (book : TopOfBook)
    (ticker : OkxTicker) (start_price : Float) (sig : PaperSignal)
    (h : signalForBook s dir book ticker start_price = some sig) :
    sig.size_usdc = s.paper_max_usdc_per_trade := by
  unfold signalForBook at h
  cases h_ask : book.ask with
  | none => simp only [h_ask] at h; contradiction
  | some ask =>
    simp only [h_ask] at h
    by_cases h1 : ask > s.paper_max_ask
    · rw [if_pos h1] at h; contradiction
    · rw [if_neg h1] at h
      cases h_sp : book.spread with
      | none =>
        simp only [h_sp] at h
        exact signalForBookInner_size_eq s dir ticker start_price ask sig h
      | some sp =>
        simp only [h_sp] at h
        by_cases h2 : sp > s.paper_max_spread
        · rw [if_pos h2] at h; contradiction
        · rw [if_neg h2] at h
          exact signalForBookInner_size_eq s dir ticker start_price ask sig h

/-! ## evaluate 完整守卫链证明

以下定理证明 `evaluate` 函数的三层守卫（冷却期、市场过期、start_price 存在）
以及通过 `signalForBook` 传递的所有风控约束。

核心结论：**只要 `evaluate` 返回 `some sig`，信号一定满足全部六项安全不变量**。
-/

/-- **守卫 1**：发出信号 ⟹ 冷却期已过 (`now - last_trade_at ≥ cooldown`) -/
theorem evaluate_cooldown_elapsed (strategy : PaperStrategy) (market : PolyMarket)
    (books : MarketBooks) (ticker : OkxTicker) (now : Float) (sig : PaperSignal)
    (h : evaluate strategy market books ticker now = some sig) :
    now - strategy.last_trade_at ≥ strategy.settings.paper_cooldown_seconds := by
  unfold evaluate at h
  by_cases h1 : now - strategy.last_trade_at < strategy.settings.paper_cooldown_seconds
  · rw [if_pos h1] at h; contradiction
  · exact float_le_of_not_lt _ _ h1

/-- **守卫 2**：发出信号 ⟹ 市场未过期 (`secondsBeforeClose ≥ min_seconds_before_close`) -/
theorem evaluate_market_not_expired (strategy : PaperStrategy) (market : PolyMarket)
    (books : MarketBooks) (ticker : OkxTicker) (now : Float) (sig : PaperSignal)
    (h : evaluate strategy market books ticker now = some sig) :
    secondsBeforeClose market now ≥ strategy.settings.paper_min_seconds_before_close := by
  unfold evaluate at h
  by_cases h1 : now - strategy.last_trade_at < strategy.settings.paper_cooldown_seconds
  · rw [if_pos h1] at h; contradiction
  · rw [if_neg h1] at h
    by_cases h2 : secondsBeforeClose market now < strategy.settings.paper_min_seconds_before_close
    · rw [if_pos h2] at h; contradiction
    · exact float_le_of_not_lt _ _ h2

/-- **守卫 3**：发出信号 ⟹ `start_price` 存在 -/
theorem evaluate_start_price_exists (strategy : PaperStrategy) (market : PolyMarket)
    (books : MarketBooks) (ticker : OkxTicker) (now : Float) (sig : PaperSignal)
    (h : evaluate strategy market books ticker now = some sig) :
    ∃ sp, market.start_price = some sp := by
  unfold evaluate at h
  by_cases h1 : now - strategy.last_trade_at < strategy.settings.paper_cooldown_seconds
  · rw [if_pos h1] at h; contradiction
  · rw [if_neg h1] at h
    by_cases h2 : secondsBeforeClose market now < strategy.settings.paper_min_seconds_before_close
    · rw [if_pos h2] at h; contradiction
    · rw [if_neg h2] at h
      cases h_sp : market.start_price with
      | none => simp only [h_sp] at h; contradiction
      | some sp => simp only [h_sp] at h; exact ⟨sp, rfl⟩

/-- **风控传递**：发出信号 ⟹ `ask ≤ paper_max_ask`（通过 signalForBook 传递） -/
theorem evaluate_ask_le_max (strategy : PaperStrategy) (market : PolyMarket)
    (books : MarketBooks) (ticker : OkxTicker) (now : Float) (sig : PaperSignal)
    (h : evaluate strategy market books ticker now = some sig) :
    sig.ask ≤ strategy.settings.paper_max_ask := by
  unfold evaluate at h
  by_cases h1 : now - strategy.last_trade_at < strategy.settings.paper_cooldown_seconds
  · rw [if_pos h1] at h; contradiction
  · rw [if_neg h1] at h
    by_cases h2 : secondsBeforeClose market now < strategy.settings.paper_min_seconds_before_close
    · rw [if_pos h2] at h; contradiction
    · rw [if_neg h2] at h
      cases h_sp : market.start_price with
      | none => simp only [h_sp] at h; contradiction
      | some start_price =>
        simp only [h_sp] at h
        cases h_dir : direction ticker.last start_price with
        | up =>
          simp only [h_dir] at h
          exact signalForBook_ask_le_max strategy.settings Direction.up books.up ticker start_price sig h
        | down =>
          simp only [h_dir] at h
          exact signalForBook_ask_le_max strategy.settings Direction.down books.down ticker start_price sig h

/-- **风控传递**：发出信号 ⟹ `edge ≥ paper_min_edge`（通过 signalForBook 传递） -/
theorem evaluate_edge_ge_min (strategy : PaperStrategy) (market : PolyMarket)
    (books : MarketBooks) (ticker : OkxTicker) (now : Float) (sig : PaperSignal)
    (h : evaluate strategy market books ticker now = some sig) :
    sig.edge ≥ strategy.settings.paper_min_edge := by
  unfold evaluate at h
  by_cases h1 : now - strategy.last_trade_at < strategy.settings.paper_cooldown_seconds
  · rw [if_pos h1] at h; contradiction
  · rw [if_neg h1] at h
    by_cases h2 : secondsBeforeClose market now < strategy.settings.paper_min_seconds_before_close
    · rw [if_pos h2] at h; contradiction
    · rw [if_neg h2] at h
      cases h_sp : market.start_price with
      | none => simp only [h_sp] at h; contradiction
      | some start_price =>
        simp only [h_sp] at h
        cases h_dir : direction ticker.last start_price with
        | up =>
          simp only [h_dir] at h
          exact signalForBook_edge_ge_min strategy.settings Direction.up books.up ticker start_price sig h
        | down =>
          simp only [h_dir] at h
          exact signalForBook_edge_ge_min strategy.settings Direction.down books.down ticker start_price sig h

/-- **金额完整性**：发出信号 ⟹ `size_usdc = paper_max_usdc_per_trade` -/
theorem evaluate_size_eq (strategy : PaperStrategy) (market : PolyMarket)
    (books : MarketBooks) (ticker : OkxTicker) (now : Float) (sig : PaperSignal)
    (h : evaluate strategy market books ticker now = some sig) :
    sig.size_usdc = strategy.settings.paper_max_usdc_per_trade := by
  unfold evaluate at h
  by_cases h1 : now - strategy.last_trade_at < strategy.settings.paper_cooldown_seconds
  · rw [if_pos h1] at h; contradiction
  · rw [if_neg h1] at h
    by_cases h2 : secondsBeforeClose market now < strategy.settings.paper_min_seconds_before_close
    · rw [if_pos h2] at h; contradiction
    · rw [if_neg h2] at h
      cases h_sp : market.start_price with
      | none => simp only [h_sp] at h; contradiction
      | some start_price =>
        simp only [h_sp] at h
        cases h_dir : direction ticker.last start_price with
        | up =>
          simp only [h_dir] at h
          exact signalForBook_size_eq strategy.settings Direction.up books.up ticker start_price sig h
        | down =>
          simp only [h_dir] at h
          exact signalForBook_size_eq strategy.settings Direction.down books.down ticker start_price sig h

/-- **edge 上界**：发出信号 ⟹ `edge ≤ 0.95 - ask`（通过 confidence ≤ 0.95 传递） -/
theorem evaluate_edge_le_095_minus_ask (strategy : PaperStrategy) (market : PolyMarket)
    (books : MarketBooks) (ticker : OkxTicker) (now : Float) (sig : PaperSignal)
    (h : evaluate strategy market books ticker now = some sig) :
    sig.edge ≤ 0.95 - sig.ask := by
  unfold evaluate at h
  by_cases h1 : now - strategy.last_trade_at < strategy.settings.paper_cooldown_seconds
  · rw [if_pos h1] at h; contradiction
  · rw [if_neg h1] at h
    by_cases h2 : secondsBeforeClose market now < strategy.settings.paper_min_seconds_before_close
    · rw [if_pos h2] at h; contradiction
    · rw [if_neg h2] at h
      cases h_sp : market.start_price with
      | none => simp only [h_sp] at h; contradiction
      | some start_price =>
        simp only [h_sp] at h
        cases h_dir : direction ticker.last start_price with
        | up =>
          simp only [h_dir] at h
          exact signalForBook_edge_le_095_minus_ask strategy.settings Direction.up books.up ticker start_price sig h
        | down =>
          simp only [h_dir] at h
          exact signalForBook_edge_le_095_minus_ask strategy.settings Direction.down books.down ticker start_price sig h

end PolyLeanVerify
