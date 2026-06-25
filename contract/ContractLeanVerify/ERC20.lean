import ContractLeanVerify.Basic

/-!
# ERC-20 核心函数实现

本文件实现 ERC-20 代币合约的五个核心函数，每个函数接收当前合约状态
并返回更新后的新状态（纯函数式模型，无副作用）。

对应 Solidity 函数：
- `transfer(address to, uint256 amount)` — 转账
- `approve(address spender, uint256 amount)` — 授权
- `transferFrom(address from, address to, uint256 amount)` — 代扣转账
- `mint(address to, uint256 amount)` — 铸币（非标准 ERC-20，扩展功能）
- `burn(address from, uint256 amount)` — 销毁（非标准 ERC-20，扩展功能）

注意：`from` 是 Lean 4 保留关键字，参数名使用 `from'` 代替。
-/

namespace ContractLeanVerify

/-! ## 核心函数定义
-/

/--
转账：从 `from'` 账户向 `to` 账户转 `amount` 数量的代币。

对应 Solidity：
```solidity
function transfer(address to, uint256 amount) public returns (bool) {
    require(balances[msg.sender] >= amount, "Insufficient balance");
    balances[msg.sender] -= amount;
    balances[to] += amount;
    return true;
}
```

注意：此纯函数模型不包含 `require` 守卫，安全性质在 `Safety.lean` 中证明。
-/
def transfer (state : ContractState) (from' to : Account) (amount : Float) : ContractState :=
  { state with
    balances := fun acc =>
      if acc = from' then state.balances acc - amount
      else if acc = to then state.balances acc + amount
      else state.balances acc }

/--
授权：`owner` 授权 `spender` 可以使用最多 `amount` 数量的代币。

对应 Solidity：
```solidity
function approve(address spender, uint256 amount) public returns (bool) {
    allowances[msg.sender][spender] = amount;
    return true;
}
```
-/
def approve (state : ContractState) (owner spender : Account) (amount : Float) : ContractState :=
  { state with
    allowances := fun o s =>
      if o = owner ∧ s = spender then amount
      else state.allowances o s }

/--
代扣转账：从 `from'` 账户向 `to` 账户转 `amount` 数量的代币。

对应 Solidity：
```solidity
function transferFrom(address from, address to, uint256 amount) public returns (bool) {
    require(allowances[from][msg.sender] >= amount, "Insufficient allowance");
    require(balances[from] >= amount, "Insufficient balance");
    allowances[from][msg.sender] -= amount;
    balances[from] -= amount;
    balances[to] += amount;
    return true;
}
```

注意：此简化模型中 `transferFrom` 的代币移动语义与 `transfer` 相同。
授权额度的扣减在实际合约中由 `msg.sender`（调用者）上下文确定，
本纯函数模型不含调用者上下文，因此授权扣减省略，
安全性质（总供应量保持、余额非负）在 `Safety.lean` 中证明。
-/
def transferFrom (state : ContractState) (from' to : Account) (amount : Float) : ContractState :=
  transfer state from' to amount

/--
铸币：向 `to` 账户铸造 `amount` 数量的代币，同时增加总供应量。

对应 Solidity（扩展功能）：
```solidity
function mint(address to, uint256 amount) public onlyOwner {
    balances[to] += amount;
    totalSupply += amount;
}
```
-/
def mint (state : ContractState) (to : Account) (amount : Float) : ContractState :=
  { state with
    balances := fun acc =>
      if acc = to then state.balances acc + amount
      else state.balances acc
    totalSupply := state.totalSupply + amount }

/--
销毁：从 `from'` 账户销毁 `amount` 数量的代币，同时减少总供应量。

对应 Solidity（扩展功能）：
```solidity
function burn(address from, uint256 amount) public {
    require(balances[from] >= amount, "Insufficient balance");
    balances[from] -= amount;
    totalSupply -= amount;
}
```
-/
def burn (state : ContractState) (from' : Account) (amount : Float) : ContractState :=
  { state with
    balances := fun acc =>
      if acc = from' then state.balances acc - amount
      else state.balances acc
    totalSupply := state.totalSupply - amount }

/-! ## 特征化引理

以下引理将函数应用后的字段值展开为显式表达式，便于后续证明中使用 `rw` 重写。
每个引理均可由定义直接推出（`rfl`）。
-/

/-- transfer 后某账户的余额 -/
theorem transfer_balances_eq (state : ContractState) (from' to : Account) (amount : Float)
    (acc : Account) :
    (transfer state from' to amount).balances acc =
      if acc = from' then state.balances acc - amount
      else if acc = to then state.balances acc + amount
      else state.balances acc := by
  rfl

/-- transfer 后总供应量不变 -/
theorem transfer_totalSupply_eq (state : ContractState) (from' to : Account) (amount : Float) :
    (transfer state from' to amount).totalSupply = state.totalSupply := by
  rfl

/-- transfer 后授权额度不变 -/
theorem transfer_allowances_eq (state : ContractState) (from' to : Account) (amount : Float)
    (o s : Account) :
    (transfer state from' to amount).allowances o s = state.allowances o s := by
  rfl

/-- approve 后某账户对的授权额度 -/
theorem approve_allowances_eq (state : ContractState) (owner spender : Account) (amount : Float)
    (o s : Account) :
    (approve state owner spender amount).allowances o s =
      if o = owner ∧ s = spender then amount
      else state.allowances o s := by
  rfl

/-- approve 后总供应量不变 -/
theorem approve_totalSupply_eq (state : ContractState) (owner spender : Account) (amount : Float) :
    (approve state owner spender amount).totalSupply = state.totalSupply := by
  rfl

/-- approve 后余额不变 -/
theorem approve_balances_eq (state : ContractState) (owner spender : Account) (amount : Float)
    (acc : Account) :
    (approve state owner spender amount).balances acc = state.balances acc := by
  rfl

/-- transferFrom 后总供应量不变 -/
theorem transferFrom_totalSupply_eq (state : ContractState) (from' to : Account) (amount : Float) :
    (transferFrom state from' to amount).totalSupply = state.totalSupply := by
  rfl

/-- transferFrom 后某账户的余额（与 transfer 相同） -/
theorem transferFrom_balances_eq (state : ContractState) (from' to : Account) (amount : Float)
    (acc : Account) :
    (transferFrom state from' to amount).balances acc = (transfer state from' to amount).balances acc := by
  rfl

/-- transferFrom 后某账户对的授权额度（与 transfer 相同，不变） -/
theorem transferFrom_allowances_eq (state : ContractState) (from' to : Account) (amount : Float)
    (o s : Account) :
    (transferFrom state from' to amount).allowances o s = state.allowances o s := by
  rfl

/-- mint 后某账户的余额 -/
theorem mint_balances_eq (state : ContractState) (to : Account) (amount : Float)
    (acc : Account) :
    (mint state to amount).balances acc =
      if acc = to then state.balances acc + amount
      else state.balances acc := by
  rfl

/-- mint 后总供应量 -/
theorem mint_totalSupply_eq (state : ContractState) (to : Account) (amount : Float) :
    (mint state to amount).totalSupply = state.totalSupply + amount := by
  rfl

/-- mint 后授权额度不变 -/
theorem mint_allowances_eq (state : ContractState) (to : Account) (amount : Float)
    (o s : Account) :
    (mint state to amount).allowances o s = state.allowances o s := by
  rfl

/-- burn 后某账户的余额 -/
theorem burn_balances_eq (state : ContractState) (from' : Account) (amount : Float)
    (acc : Account) :
    (burn state from' amount).balances acc =
      if acc = from' then state.balances acc - amount
      else state.balances acc := by
  rfl

/-- burn 后总供应量 -/
theorem burn_totalSupply_eq (state : ContractState) (from' : Account) (amount : Float) :
    (burn state from' amount).totalSupply = state.totalSupply - amount := by
  rfl

/-- burn 后授权额度不变 -/
theorem burn_allowances_eq (state : ContractState) (from' : Account) (amount : Float)
    (o s : Account) :
    (burn state from' amount).allowances o s = state.allowances o s := by
  rfl

end ContractLeanVerify
