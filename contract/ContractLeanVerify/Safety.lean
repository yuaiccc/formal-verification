import ContractLeanVerify.Basic
import ContractLeanVerify.ERC20

/-!
# ERC-20 安全定理

本文件证明 ERC-20 代币合约的 8 条核心安全不变量，所有证明零 sorry。

证明策略与 `ml-lean-verify` 一致：使用 IEEE 754 Float 公理处理浮点算术，
使用特征化引理（`*_eq`）展开函数应用后的字段值，再用 `if_pos`/`if_neg` 处理分支。

## 安全定理列表

a. `transfer_preserves_totalSupply` — 转账不改变总供应量
b. `transfer_nonneg_balance` — 转账后双方余额非负
c. `mint_increases_totalSupply` — 铸币增加总供应量
d. `burn_decreases_totalSupply` — 销毁减少总供应量
e. `burn_nonneg_balance` — 销毁后余额非负
f. `transferFrom_preserves_totalSupply` — 代扣转账不改变总供应量
g. `totalSupply_nonneg` — 铸币后总供应量非负
h. `mint_balance_increases` — 铸币后接收方余额增加
-/

namespace ContractLeanVerify

/-! ## a. 转账不改变总供应量

转账仅在两个账户间移动代币，不创造或销毁代币，因此总供应量不变。
-/
theorem transfer_preserves_totalSupply (state : ContractState) (from' to : Account)
    (amount : Float) :
    (transfer state from' to amount).totalSupply = state.totalSupply := by
  rfl

/-! ## b. 转账后双方余额非负

在转账方有足够余额、接收方余额非负、转账金额非负且转账方≠接收方的前提下，
转账后双方余额均非负。
-/
theorem transfer_nonneg_balance (state : ContractState) (from' to : Account)
    (amount : Float)
    (h_from_bal : amount ≤ state.balances from')  -- 转账方有足够余额
    (h_to_bal : 0 ≤ state.balances to)            -- 接收方余额非负
    (h_amount : 0 ≤ amount)                        -- 转账金额非负
    (h_ne : from' ≠ to) :                           -- 转账方≠接收方
    0 ≤ (transfer state from' to amount).balances from' ∧
    0 ≤ (transfer state from' to amount).balances to := by
  refine ⟨?_, ?_⟩
  · -- 转账方余额 = 原余额 - amount ≥ 0（由 h_from_bal）
    rw [transfer_balances_eq state from' to amount from', if_pos rfl]
    exact float_sub_nonneg_of_le _ _ h_from_bal
  · -- 接收方余额 = 原余额 + amount ≥ 0（由 h_to_bal 和 h_amount）
    rw [transfer_balances_eq state from' to amount to, if_neg (Ne.symm h_ne), if_pos rfl]
    exact float_add_nonneg _ _ h_to_bal h_amount

/-! ## c. 铸币增加总供应量

铸币向接收方增加代币并同步增加总供应量，因此总供应量不减。
-/
theorem mint_increases_totalSupply (state : ContractState) (to : Account)
    (amount : Float)
    (h_amount : 0 ≤ amount) :  -- 铸币金额非负
    (mint state to amount).totalSupply ≥ state.totalSupply := by
  rw [mint_totalSupply_eq]
  exact float_le_add_of_nonneg_right _ _ h_amount

/-! ## d. 销毁减少总供应量

销毁从账户减少代币并同步减少总供应量，因此总供应量不增。
-/
theorem burn_decreases_totalSupply (state : ContractState) (from' : Account)
    (amount : Float)
    (h_amount : 0 ≤ amount) :  -- 销毁金额非负
    (burn state from' amount).totalSupply ≤ state.totalSupply := by
  rw [burn_totalSupply_eq]
  exact float_sub_le_of_nonneg _ _ h_amount

/-! ## e. 销毁后余额非负

在销毁方有足够余额的前提下，销毁后其余额非负。
-/
theorem burn_nonneg_balance (state : ContractState) (from' : Account)
    (amount : Float)
    (h_from_bal : amount ≤ state.balances from') :  -- 销毁方有足够余额
    0 ≤ (burn state from' amount).balances from' := by
  rw [burn_balances_eq state from' amount from', if_pos rfl]
  exact float_sub_nonneg_of_le _ _ h_from_bal

/-! ## f. 代扣转账不改变总供应量

代扣转账在转账基础上扣减授权额度，不创造或销毁代币，因此总供应量不变。
-/
theorem transferFrom_preserves_totalSupply (state : ContractState) (from' to : Account)
    (amount : Float) :
    (transferFrom state from' to amount).totalSupply = state.totalSupply := by
  rfl

/-! ## g. 铸币后总供应量非负

在原总供应量非负且铸币金额非负的前提下，铸币后总供应量仍非负。
-/
theorem totalSupply_nonneg (state : ContractState) (to : Account)
    (amount : Float)
    (h_state : 0 ≤ state.totalSupply)  -- 原总供应量非负
    (h_amount : 0 ≤ amount) :           -- 铸币金额非负
    0 ≤ (mint state to amount).totalSupply := by
  rw [mint_totalSupply_eq]
  exact float_add_nonneg _ _ h_state h_amount

/-! ## h. 铸币后接收方余额增加

在铸币金额非负的前提下，铸币后接收方余额不小于原余额。
-/
theorem mint_balance_increases (state : ContractState) (to : Account)
    (amount : Float)
    (h_amount : 0 ≤ amount) :  -- 铸币金额非负
    (mint state to amount).balances to ≥ state.balances to := by
  rw [mint_balances_eq state to amount to, if_pos rfl]
  exact float_le_add_of_nonneg_right _ _ h_amount

end ContractLeanVerify
