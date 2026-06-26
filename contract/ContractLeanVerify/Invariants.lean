import ContractLeanVerify.Basic
import ContractLeanVerify.ERC20
import ContractLeanVerify.Safety

/-!
# ERC-20 合约状态不变量

本文件定义合约状态的有效性谓词 `validState`，并证明所有 ERC-20 操作
在满足前置条件时保持该不变量。

## 不变量定义

`validState state` 要求：
1. 总供应量非负：`0 ≤ state.totalSupply`
2. 所有账户余额非负：`∀ acc, 0 ≤ state.balances acc`
3. 所有授权额度非负：`∀ o s, 0 ≤ state.allowances o s`

## 不变量保持定理

- `initialState_valid` — 初始状态满足不变量
- `transfer_preserves_validState` — 转账保持不变量
- `approve_preserves_validState` — 授权保持不变量
- `transferFrom_preserves_validState` — 代扣转账保持不变量
- `mint_preserves_validState` — 铸币保持不变量
- `burn_preserves_validState` — 销毁保持不变量
-/

namespace ContractLeanVerify

/-! ## 不变量谓词
-/

/--
合约状态有效性谓词。

一个有效的合约状态满足以下三条性质：
1. 总供应量非负
2. 所有账户余额非负
3. 所有授权额度非负

这对应 Solidity 中 `uint256` 的自然非负性约束。
-/
def validState (state : ContractState) : Prop :=
  0 ≤ state.totalSupply ∧
  (∀ acc, 0 ≤ state.balances acc) ∧
  (∀ o s, 0 ≤ state.allowances o s)

/-! ## 初始状态有效性
-/

/-- 初始状态（空合约）满足不变量 -/
theorem initialState_valid : validState initialState := by
  unfold validState initialState
  refine ⟨?_, ?_, ?_⟩
  · exact float_le_refl 0          -- 0 ≤ 0
  · intro acc; exact float_le_refl 0  -- (fun _ => 0) acc = 0, 0 ≤ 0
  · intro o s; exact float_le_refl 0  -- (fun _ _ => 0) o s = 0, 0 ≤ 0

/-! ## 转账保持不变量
-/

/--
转账保持状态有效性。

前置条件：
- `h_valid` : 原状态有效
- `h_amount` : 转账金额非负
- `h_from_bal` : 转账方有足够余额
- `h_ne` : 转账方 ≠ 接收方
-/
theorem transfer_preserves_validState (state : ContractState) (from' to : Account)
    (amount : Float)
    (h_valid : validState state)
    (_h_amount : 0 ≤ amount)
    (h_from_bal : amount ≤ state.balances from')
    (_h_ne : from' ≠ to) :
    validState (transfer state from' to amount) := by
  unfold validState at h_valid ⊢
  refine ⟨?_, ?_, ?_⟩
  · -- 1. 总供应量不变
    rw [transfer_totalSupply_eq]
    exact h_valid.1
  · -- 2. 所有账户余额非负
    intro acc
    rw [transfer_balances_eq]
    if h : acc = from' then
      -- acc = from'：余额 = 原余额 - amount ≥ 0（由 h_from_bal）
      rw [if_pos h, h]
      exact float_sub_nonneg_of_le _ _ h_from_bal
    else
      rw [if_neg h]
      if h2 : acc = to then
        -- acc = to：余额 = 原余额 + amount ≥ 0（由 h_valid 和 h_amount）
        rw [if_pos h2]
        exact float_add_nonneg _ _ (h_valid.2.1 acc) h_amount
      else
        -- acc ≠ from', acc ≠ to：余额不变
        rw [if_neg h2]
        exact h_valid.2.1 acc
  · -- 3. 授权额度不变
    intro o s
    rw [transfer_allowances_eq]
    exact h_valid.2.2 o s

/-! ## 授权保持不变量
-/

/--
授权保持状态有效性。

前置条件：
- `h_valid` : 原状态有效
- `h_amount` : 授权金额非负
-/
theorem approve_preserves_validState (state : ContractState) (owner spender : Account)
    (amount : Float)
    (h_valid : validState state)
    (h_amount : 0 ≤ amount) :
    validState (approve state owner spender amount) := by
  unfold validState at h_valid ⊢
  refine ⟨?_, ?_, ?_⟩
  · -- 1. 总供应量不变
    rw [approve_totalSupply_eq]
    exact h_valid.1
  · -- 2. 余额不变
    intro acc
    rw [approve_balances_eq]
    exact h_valid.2.1 acc
  · -- 3. 授权额度非负
    intro o s
    rw [approve_allowances_eq]
    if h : o = owner ∧ s = spender then
      -- 被授权的账户对：额度 = amount ≥ 0
      rw [if_pos h]
      exact h_amount
    else
      -- 其他账户对：额度不变
      rw [if_neg h]
      exact h_valid.2.2 o s

/-! ## 代扣转账保持不变量
-/

/--
代扣转账保持状态有效性。

由于 `transferFrom` 的代币移动语义与 `transfer` 相同，
此证明直接复用 `transfer_preserves_validState`。

前置条件：
- `h_valid` : 原状态有效
- `h_amount` : 转账金额非负
- `h_from_bal` : 转账方有足够余额
- `h_ne` : 转账方 ≠ 接收方
-/
theorem transferFrom_preserves_validState (state : ContractState) (from' to : Account)
    (amount : Float)
    (h_valid : validState state)
    (h_amount : 0 ≤ amount)
    (h_from_bal : amount ≤ state.balances from')
    (h_ne : from' ≠ to) :
    validState (transferFrom state from' to amount) := by
  exact transfer_preserves_validState state from' to amount h_valid h_amount h_from_bal h_ne

/-! ## 铸币保持不变量
-/

/--
铸币保持状态有效性。

前置条件：
- `h_valid` : 原状态有效
- `h_amount` : 铸币金额非负
-/
theorem mint_preserves_validState (state : ContractState) (to : Account)
    (amount : Float)
    (h_valid : validState state)
    (h_amount : 0 ≤ amount) :
    validState (mint state to amount) := by
  unfold validState at h_valid ⊢
  refine ⟨?_, ?_, ?_⟩
  · -- 1. 总供应量 = 原总供应量 + amount ≥ 0
    rw [mint_totalSupply_eq]
    exact float_add_nonneg _ _ h_valid.1 h_amount
  · -- 2. 所有账户余额非负
    intro acc
    rw [mint_balances_eq]
    if h : acc = to then
      -- acc = to：余额 = 原余额 + amount ≥ 0
      rw [if_pos h]
      exact float_add_nonneg _ _ (h_valid.2.1 acc) h_amount
    else
      -- acc ≠ to：余额不变
      rw [if_neg h]
      exact h_valid.2.1 acc
  · -- 3. 授权额度不变
    intro o s
    rw [mint_allowances_eq]
    exact h_valid.2.2 o s

/-! ## 销毁保持不变量
-/

/--
销毁保持状态有效性。

前置条件：
- `h_valid` : 原状态有效
- `h_amount` : 销毁金额非负
- `h_from_bal` : 销毁方有足够余额
- `h_total` : 销毁金额 ≤ 总供应量
-/
theorem burn_preserves_validState (state : ContractState) (from' : Account)
    (amount : Float)
    (h_valid : validState state)
    (_h_amount : 0 ≤ amount)
    (h_from_bal : amount ≤ state.balances from')
    (h_total : amount ≤ state.totalSupply) :
    validState (burn state from' amount) := by
  unfold validState at h_valid ⊢
  refine ⟨?_, ?_, ?_⟩
  · -- 1. 总供应量 = 原总供应量 - amount ≥ 0（由 h_total）
    rw [burn_totalSupply_eq]
    exact float_sub_nonneg_of_le _ _ h_total
  · -- 2. 所有账户余额非负
    intro acc
    rw [burn_balances_eq]
    if h : acc = from' then
      -- acc = from'：余额 = 原余额 - amount ≥ 0（由 h_from_bal）
      rw [if_pos h, h]
      exact float_sub_nonneg_of_le _ _ h_from_bal
    else
      -- acc ≠ from'：余额不变
      rw [if_neg h]
      exact h_valid.2.1 acc
  · -- 3. 授权额度不变
    intro o s
    rw [burn_allowances_eq]
    exact h_valid.2.2 o s

end ContractLeanVerify
