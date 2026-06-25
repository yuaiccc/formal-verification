# Formal Verification Portfolio

> 用 **Lean 4** 和 **Z3 SMT** 在编译期数学证明软件安全性质 ——
> 从交易策略风控到 Transformer 架构到智能合约安全，三个领域，一套方法论。

## 这是什么

传统测试回答"我测的输入对不对"，形式化验证回答一个根本性更强的命题：
**对于所有可能的输入（包括攻击者能构造的任意输入），安全性质是否始终成立？**

本仓库包含三个独立的形式化验证子项目，共用同一套方法论（Lean 4 定理证明 + Float 公理策略 + 差分测试），
覆盖金融科技、AI 架构、区块链三个领域：

| 子项目 | 目录 | 领域 | 验证对象 | 定理数 | Mathlib |
|--------|------|------|---------|--------|---------|
| 交易策略风控 | `trading/` | 金融科技 | Polymarket BTC 5 分钟涨跌交易策略 | 25 | 依赖 |
| Transformer 架构 + SMT | `ml/` | AI 架构 | Transformer 组件 + MNIST 网络鲁棒性 | 25 + 30 SMT | 依赖 |
| ERC-20 合约 | `contract/` | 区块链 | 代币转账/铸币/销毁安全不变量 | 14 + 15 引理 | 不依赖 |

```
总定理数: 64 + 30 SMT 查询
sorry: 0
警告: 0
差分测试: 1700+ 轮全通过
```

## 目录结构

```
formal-verification/
├── trading/               # 交易策略风控验证 (Lean 4 + Mathlib4)
│   ├── lakefile.toml
│   ├── PolyLeanVerify.lean
│   └── PolyLeanVerify/
│       ├── Basic.lean     # 策略数据结构 + Float 公理 + 状态迁移
│       └── Safety.lean    # 25 条安全定理（风控守卫 + 时序安全）
├── ml/                    # Transformer 架构 + SMT 鲁棒性验证
│   ├── lakefile.toml
│   ├── PolyLeanVerify.lean
│   ├── PolyLeanVerify/
│   │   ├── Basic.lean     # Float 公理 + 向量操作
│   │   ├── Attention.lean # softmax + attention
│   │   ├── MoE.lean       # 专家混合路由
│   │   ├── Normalization.lean
│   │   ├── PosEncoding.lean
│   │   ├── Residual.lean
│   │   └── Safety.lean    # 25 条定理（零 sorry）
│   ├── Main.lean          # 差分测试可执行端
│   ├── diff_test.py       # 1200 轮差分测试
│   └── smt_verify/        # Z3 SMT + PGD + IBP 训练
│       ├── train_model.py         # 训练 MNIST TinyMLP
│       ├── train_robust_model.py  # IBP 认证鲁棒性训练
│       ├── verify_robustness.py   # Z3 SMT L∞ 鲁棒性验证
│       ├── verify_robust_model.py # IBP 模型 Z3 验证
│       ├── pgd_attack.py          # PGD 对抗攻击
│       └── visualize.py           # 结果可视化
├── contract/              # ERC-20 合约验证 (纯 Lean 4 core)
│   ├── lakefile.toml
│   ├── ContractLeanVerify.lean
│   └── ContractLeanVerify/
│       ├── Basic.lean     # 合约状态 + Float 公理
│       ├── ERC20.lean     # 5 个核心函数 + 15 条引理
│       ├── Safety.lean    # 8 条安全定理
│       └── Invariants.lean # 6 条不变量保持定理
├── scripts/
│   ├── build_all.sh       # 一键构建全部三个项目
│   └── check_sorry.sh     # 扫描所有 .lean 文件中的 sorry
└── .github/workflows/
    └── verify.yml         # GitHub Actions CI
```

## 快速开始

### 前置条件

- [elan](https://github.com/leanprover/elan) — Lean 4 版本管理器
- Lean 4 工具链 `v4.31.0`（由各子目录的 `lean-toolchain` 自动指定）

### 一键构建全部

```bash
./scripts/build_all.sh
```

### 单独构建

```bash
# 交易策略风控（需要 Mathlib4，首次构建约 30 分钟）
cd trading && lake build

# Transformer 架构（需要 Mathlib4）
cd ml && lake build

# ERC-20 合约（纯 Lean 4 core，秒级构建）
cd contract && lake build
```

### 差分测试 + SMT 验证

```bash
cd ml
lake build diff_test
python3 diff_test.py --iterations 200    # 差分测试

cd smt_verify
python3 verify_robustness.py             # Z3 SMT 验证
python3 pgd_attack.py                    # PGD 对抗攻击
python3 train_robust_model.py            # IBP 认证训练
python3 verify_robust_model.py           # IBP 模型 Z3 验证
```

## 验证的安全性质

### 交易策略风控（trading/）

| 不变量 | 含义 |
|--------|------|
| `ask ≤ paper_max_ask` | 报价不超过最大允许值 |
| `edge ≥ paper_min_edge` | 预期收益不低于最小边际 |
| `size = paper_max_usdc_per_trade` | 交易量等于固定值 |
| `market not expired` | 市场未过期 |
| `cooldown observed` | 冷却期已过 |
| `no repeat during cooldown` | 冷却期内不重复交易（时序安全） |

### Transformer 架构（ml/）

| 组件 | 证明的性质 |
|------|-----------|
| Attention | softmax 分量非负 + 和为 1（概率分布） |
| MoE | Top-k 稀疏激活占比上界 |
| Normalization | RMSNorm 纯缩放，缩放因子恒正 |
| Position Encoding | RoPE 旋转角正确，频率递减 |
| Residual | 所有残差变体梯度 ≥ 1（防梯度消失） |

### SMT 神经网络鲁棒性（ml/smt_verify/）

| 模型 | SAFE | UNSAFE | UNKNOWN |
|------|------|--------|---------|
| 原始模型 | 2/15 | 0/15 | 13/15 |
| IBP 训练模型 | 6/15 | 0/15 | 9/15 |

### ERC-20 合约（contract/）

| 定理 | 含义 |
|------|------|
| `transfer_preserves_totalSupply` | 转账不改变总供应量 |
| `transfer_nonneg_balance` | 转账后余额非负 |
| `mint_increases_totalSupply` | 铸币增加总供应量 |
| `burn_decreases_totalSupply` | 销毁减少总供应量 |
| `totalSupply_nonneg` | 总供应量始终非负 |

## 方法论

### Float 公理策略

Lean 4 core 将 `Float` 的运算实现为不透明 C 函数，Mathlib4 不提供 `LinearOrder` 实例（NaN 破坏反对称性）。
解决方案：声明一组对应 IEEE 754 binary64 标准性质的公理，对所有非 NaN 值成立。
交易 API、神经网络推理、链上状态都不会产生 NaN，因此这些公理是安全的。

### 差分测试

将 Lean 4 函数编译为可执行代码，与 Python 参考实现进行随机输入对比，验证模型行为一致。

### CI 自动化

GitHub Actions 在每次 push 时自动构建三个项目 + 检查 sorry + 运行差分测试 + SMT 验证。

## 相关技能方向

- **AI 安全与形式化保证**（Anthropic、DeepMind）
- **区块链安全 / 智能合约验证**（CertiK、成都链安）
- **芯片形式化验证**（NVIDIA、AMD、海光）
- **金融科技基础设施**（量化交易公司）

## License

MIT
