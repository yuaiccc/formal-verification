import ContractLeanVerify.Basic
import ContractLeanVerify.ERC20
import ContractLeanVerify.Safety
import ContractLeanVerify.Invariants

/-!
# ContractLeanVerify — ERC-20 代币合约形式化验证

本模块是 `ContractLeanVerify` 库的根模块，导入所有子模块。

## 模块结构

- `ContractLeanVerify.Basic` — 合约状态类型定义与 Float 算术公理
- `ContractLeanVerify.ERC20` — ERC-20 核心函数实现与特征化引理
- `ContractLeanVerify.Safety` — 8 条安全定理（零 sorry）
- `ContractLeanVerify.Invariants` — 状态不变量定义与保持定理
-/
