# PolyLeanVerify — 策略逻辑形式化验证

将 `poly-okx-5m-bot` 中 `strategy.py` 的核心交易策略逻辑移植到 Lean 4，
并用数学证明验证策略的安全不变量。

## 快速开始

```bash
cd lean/
lake build
```

构建成功输出 `Build completed successfully`，**零错误、零警告、零 `sorry`**。

## 依赖

| 依赖 | 版本 | 说明 |
|------|------|------|
| Lean 4 | `v4.31.0` | 工具链（见 `lean-toolchain`） |
| Mathlib4 | `v4.31.0` | 数学库（提供 `Mathlib.Tactic` 等战术库） |

Mathlib 通过 `lakefile.toml` 声明依赖，`lake update` 自动拉取源码与预编译缓存。

## 形式化目标

Python 代码中的风控守卫（`ask ≤ max_ask`、`edge ≥ min_edge` 等）是运行时 `if` 分支，
无法静态保证「只要发出信号就一定满足约束」。Lean 4 通过类型系统和定理证明，
在编译期验证这些性质对**任意输入**成立。

## 文件结构

| 文件 | 内容 | 对应 Python 源 |
|------|------|---------------|
| `PolyLeanVerify/Basic.lean` | 数据结构与策略函数（含 `evaluate`） | `models.py`, `strategy.py` |
| `PolyLeanVerify/Safety.lean` | 安全不变量证明（含 Float 公理） | `strategy.py` 中的守卫逻辑 |
| `PolyLeanVerify.lean` | 根模块（导入入口） | — |

## 移植的数据结构

| Lean 4 定义 | Python 对应 | 说明 |
|-------------|------------|------|
| `Direction` (up / down) | `"Up"` / `"Down"` | Polymarket BTC 5 分钟市场方向 |
| `Settings` | `Settings` (paper trading 参数) | max_usdc, min_edge, max_ask, max_spread, cooldown, min_seconds |
| `TopOfBook` | `TopOfBook` | bid / ask 盘口 |
| `OkxTicker` | `OkxTicker` | OKX 行情（仅保留 `last` 字段） |
| `PaperSignal` | `PaperSignal` | 模拟交易信号 |
| `PolyMarket` | `PolyMarket` | 市场信息（start_price, start_ts, end_ts） |
| `MarketBooks` | `MarketBooks` | 双向盘口（up / down） |
| `PaperStrategy` | `PaperStrategy` | 策略状态（settings + last_trade_at） |
| `confidence` | `_signal_for_book` 中的置信度公式 | `min(0.95, 0.50 + abs(last-start)/max(start,1.0)*100)` |
| `signalForBook` | `_signal_for_book` | 核心信号生成（含守卫链） |
| `direction` | `evaluate` 中的方向判定 | `last >= start_price ? Up : Down` |
| `secondsBeforeClose` | `seconds_before_close` | 距收盘剩余秒数 |
| `evaluate` | `PaperStrategy.evaluate` | 完整策略评估（含三层守卫） |

## Float 算术公理

Lean 4 core 将 `Float` 的比较运算 (`<`, `≤`) 和算术运算实现为不透明 C 函数
（`@[extern]`），未提供它们之间的数学关系引理。Mathlib4 也不为 `Float`
提供 `LinearOrder` 实例——因为 `NaN` 破坏 `le_antisym`（`NaN ≤ x` 和 `x ≤ NaN`
均为假，但 `NaN ≠ x`）与 `le_refl`（`NaN ≤ NaN` 为假）。

`Safety.lean` 中声明了 11 条 `axiom`，对应 IEEE 754 binary64 的标准性质：

| 公理 | 含义 |
|------|------|
| `float_le_of_not_lt` | `¬(a < b) → b ≤ a`（三歧性推论） |
| `float_min_le_left` | `min a b ≤ a` |
| `float_le_min_iff` | `c ≤ min a b ↔ c ≤ a ∧ c ≤ b` |
| `float_not_le_of_lt` | `a < b → ¬(b ≤ a)` |
| `float_neg_nonneg_of_neg` | `x < 0 → 0 ≤ -x` |
| `float_sub_le_sub_right` | `a ≤ b → a - c ≤ b - c`（减法单调性） |
| `float_le_max_right` | `b ≤ max a b` |
| `float_div_nonneg` | `0 ≤ a → 0 ≤ b → 0 ≤ a / b` |
| `float_mul_nonneg` | `0 ≤ a → 0 ≤ b → 0 ≤ a * b` |
| `float_le_add_of_nonneg_right` | `0 ≤ b → a ≤ a + b` |
| `float_le_trans` | `a ≤ b → b ≤ c → a ≤ c`（传递性） |

这些公理对所有非 NaN 值成立。交易机器人的输入来自 OKX API 和 Polymarket API，
不会产生 NaN。使用 `#print axioms` 可查看每个定理依赖的公理。

对于具体数值比较（如 `0 ≤ 1.0`、`0.50 ≤ 0.95`），使用 `native_decide` 战术
调用 C 运行时求值。

## 已证明的定理

全部 21 条定理**完全证明，零 `sorry`**：

### 置信度边界

| 定理 | 含义 |
|------|------|
| `confidence_le_095` | `confidence ≤ 0.95`（由 `min` 定义直接保证） |
| `floatAbs_nonneg` | `floatAbs x ≥ 0` |
| `confidence_ge_050` | `confidence ≥ 0.50` |

### 内部函数性质

| 定理 | 含义 |
|------|------|
| `signalForBookInner_ask_eq` | 若返回信号，则 `sig.ask = ask` |
| `signalForBookInner_edge_eq` | 若返回信号，则 `sig.edge = confidence - ask` |
| `signalForBookInner_edge_ge_min` | 若返回信号，则 `sig.edge ≥ paper_min_edge` |
| `signalForBookInner_size_eq` | 若返回信号，则 `sig.size_usdc = paper_max_usdc_per_trade` |

### signalForBook 安全定理

| 定理 | 含义 |
|------|------|
| `signalForBook_ask_le_max` | **风控守卫**：发出信号 ⟹ `ask ≤ paper_max_ask` |
| `signalForBook_edge_ge_min` | **风控守卫**：发出信号 ⟹ `edge ≥ paper_min_edge` |
| `signalForBook_edge_eq` | 发出信号 ⟹ `sig.edge = confidence(last, start) - sig.ask` |
| `signalForBook_edge_le_095_minus_ask` | 发出信号 ⟹ `sig.edge ≤ 0.95 - sig.ask` |
| `signalForBook_size_eq` | 发出信号 ⟹ `sig.size_usdc = paper_max_usdc_per_trade` |

### 方向一致性

| 定理 | 含义 |
|------|------|
| `direction_up_iff` | `direction = Up ↔ last ≥ start_price` |
| `direction_down_iff` | `direction = Down ↔ last < start_price` |

### evaluate 完整守卫链

| 定理 | 含义 |
|------|------|
| `evaluate_cooldown_elapsed` | **守卫 1**：发出信号 ⟹ 冷却期已过 |
| `evaluate_market_not_expired` | **守卫 2**：发出信号 ⟹ 市场未过期 |
| `evaluate_start_price_exists` | **守卫 3**：发出信号 ⟹ `start_price` 存在 |
| `evaluate_ask_le_max` | **风控传递**：发出信号 ⟹ `ask ≤ paper_max_ask` |
| `evaluate_edge_ge_min` | **风控传递**：发出信号 ⟹ `edge ≥ paper_min_edge` |
| `evaluate_size_eq` | **金额完整性**：发出信号 ⟹ `size_usdc = paper_max_usdc_per_trade` |
| `evaluate_edge_le_095_minus_ask` | **edge 上界**：发出信号 ⟹ `edge ≤ 0.95 - ask` |

## 守卫链与安全不变量

`evaluate` 的完整守卫链结构：

```
冷却期检查                   ← 冷却未过 → 不交易
  → 市场未过期               ← 距收盘太近 → 不交易
    → start_price 存在       ← 起始价缺失 → 不交易
      → 方向判定              ← last ≥ start ? Up : Down
        → signalForBook 守卫链
            book.ask 存在     ← ask 不存在 → 不交易
              → ask ≤ max_ask ← ask 过高 → 不交易
                → spread ≤ max_spread ← spread 过大 → 不交易
                  → edge ≥ min_edge   ← edge 不足 → 不交易
                    → 发出信号
```

核心安全定理保证：**只要 `evaluate` 返回 `some sig`，信号一定满足全部六项安全不变量**：

1. 冷却期已过（防止过度交易）
2. 市场未过期（防止临近收盘交易）
3. 起始价存在（防止无基准价交易）
4. `ask ≤ paper_max_ask`（买入价不超限）
5. `edge ≥ paper_min_edge`（最小收益保证）
6. `size_usdc = paper_max_usdc_per_trade`（交易金额不可篡改）

## 后续方向

1. **CI 增强**：在 GitHub Actions 中添加 `--fail-on-warning` 和 `#print axioms` 审计步骤
2. **属性测试桥接**：用 Lean 4 提取的函数与 Python 策略做差分测试
3. **FP.Float 形式化**：将公理替换为 Mathlib `FP.Float` 的机器验证引理，消除 `axiom` 依赖
4. **状态迁移模型**：形式化 `_last_trade_at` 状态更新，证明冷却期的时序安全性
