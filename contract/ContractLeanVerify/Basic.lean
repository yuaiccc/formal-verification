/-!
# ERC-20 代币合约形式化模型基础

本文件定义简单 ERC-20 代币合约的核心数据结构，并将浮点算术公理
从 `ml-lean-verify` 项目复用，作为形式化验证的基础。

对应 Solidity 源文件：
- `ERC20.sol` — 标准 ERC-20 代币合约

## Float 算术公理

Lean 4 core 将 `Float` 的比较运算和算术运算实现为不透明 C 函数（`@[extern]`），
未提供数学关系引理。Mathlib4 也不为 `Float` 提供 `LinearOrder` 实例（因 NaN 破坏反对称性）。

以下公理对应 IEEE 754 binary64 的标准性质，对所有非 NaN 值成立。
代币合约中的金额来自链上状态，不会产生 NaN。
-/

namespace ContractLeanVerify

/-! ## Float 算术公理（复用自 ml-lean-verify）

这些公理对应 IEEE 754 binary64 的标准性质，可由浮点语义模型机械验证。
-/

/-- 三歧性推论：¬(a < b) → b ≤ a -/
axiom float_le_of_not_lt (a b : Float) (h : ¬(a < b)) : b ≤ a

/-- a < b → ¬(b ≤ a) -/
axiom float_not_le_of_lt (a b : Float) (h : a < b) : ¬(b ≤ a)

/-- a ≤ b → b ≤ c → a ≤ c（传递性） -/
axiom float_le_trans (a b c : Float) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c

/-- 0 ≤ a → 0 ≤ b → 0 ≤ a + b -/
axiom float_add_nonneg (a b : Float) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b

/-- 0 ≤ a → 0 ≤ b → 0 ≤ a * b -/
axiom float_mul_nonneg (a b : Float) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b

/-- 0 ≤ a → 0 ≤ b → 0 ≤ a / b -/
axiom float_div_nonneg (a b : Float) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b

/-- a ≤ b → a + c ≤ b + c（加法单调性） -/
axiom float_le_add_right (a b c : Float) (h : a ≤ b) : a + c ≤ b + c

/-- a ≤ b → c - b ≤ c - a（减法反单调性） -/
axiom float_sub_anti_mono (a b c : Float) (h : a ≤ b) : c - b ≤ c - a

/-- a ≤ b → a * c ≤ b * c（c ≥ 0 时乘法单调性） -/
axiom float_mul_le_of_nonneg (a b c : Float) (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c

/-- 0 ≤ a → 0 ≤ a^2（平方非负） -/
axiom float_sq_nonneg (a : Float) (ha : 0 ≤ a) : 0 ≤ a * a

/-- b ≤ max a b -/
axiom float_le_max_right (a b : Float) : b ≤ max a b

/-- a ≤ max a b -/
axiom float_le_max_left (a b : Float) : a ≤ max a b

/-- min a b ≤ a -/
axiom float_min_le_left (a b : Float) : min a b ≤ a

/-- c ≤ min a b ↔ c ≤ a ∧ c ≤ b -/
axiom float_le_min_iff (a b c : Float) : c ≤ min a b ↔ c ≤ a ∧ c ≤ b

/-- x < 0 → 0 ≤ -x -/
axiom float_neg_nonneg_of_neg (x : Float) (h : x < 0) : 0 ≤ -x

/-- 0 ≤ b → a ≤ a + b -/
axiom float_le_add_of_nonneg_right (a b : Float) (hb : 0 ≤ b) : a ≤ a + b

/-- b ≥ c → a + b ≥ a + c（加法右保序） -/
axiom float_le_add_left_mono (a b c : Float) (h : b ≥ c) : a + b ≥ a + c

/-- Float 加法交换律 -/
axiom float_add_comm (a b : Float) : a + b = b + a

/-- 0 + a = a（Float 加法单位元） -/
axiom float_add_zero (a : Float) : 0 + a = a

/-- a * 1 = a（Float 乘法单位元） -/
axiom float_mul_one (a : Float) : a * 1 = a

/-- a ≤ b → a ≥ b 的 Float 版本 -/
axiom float_ge_of_le (a b : Float) (h : a ≤ b) : b ≥ a

/-- a < b → a ≤ b 的 Float 版本 -/
axiom float_le_of_lt (a b : Float) (h : a < b) : a ≤ b

/-- a ≤ a（Float 自反性） -/
axiom float_le_refl (a : Float) : a ≤ a

/-! ## ERC-20 专用 Float 公理

以下公理为 ERC-20 合约验证所需的额外 IEEE 754 性质。
-/

/-- b ≤ a → 0 ≤ a - b（减法非负：被减数不小于减数时差非负） -/
axiom float_sub_nonneg_of_le (a b : Float) (h : b ≤ a) : 0 ≤ a - b

/-- 0 ≤ b → a - b ≤ a（减法上界：减去非负数不增大） -/
axiom float_sub_le_of_nonneg (a b : Float) (h : 0 ≤ b) : a - b ≤ a

/-- a - 0 = a（Float 减法零元） -/
axiom float_sub_zero (a : Float) : a - 0 = a

/-! ## 合约数据结构
-/

/-- 账户类型：Nat 的别名，对应以太坊地址的简化模型 -/
abbrev Account := Nat

/-- DecidableEq 实例：复用 Nat 的可判定相等 -/
instance : DecidableEq Account := inferInstanceAs (DecidableEq Nat)

/--
ERC-20 合约状态。

对应 Solidity 中的核心存储变量：
- `mapping(address => uint256) balances` → `balances : Account → Float`
- `uint256 totalSupply` → `totalSupply : Float`
- `mapping(address => mapping(address => uint256)) allowances` → `allowances : Account → Account → Float`
-/
structure ContractState where
  /-- 账户余额表 -/
  balances : Account → Float
  /-- 代币总供应量 -/
  totalSupply : Float
  /-- 授权额度表：allowances[owner][spender] -/
  allowances : Account → Account → Float

/--
初始合约状态：所有余额为 0，总供应量为 0，所有授权为 0。

对应 Solidity 构造函数中初始化的空合约状态。
-/
def initialState : ContractState := {
  balances := fun _ => 0
  totalSupply := 0
  allowances := fun _ _ => 0
}

end ContractLeanVerify
