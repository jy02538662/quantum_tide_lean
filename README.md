# quantum_tide_lean

[![Lean Action CI](https://github.com/jy02538662/quantum_tide_lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/jy02538662/quantum_tide_lean/actions/workflows/lean_action_ci.yml)

量子潮水理论的 Lean 4 形式化验证项目。按 vault 路线图 [[Lean形式化验证路线图（分模块·从数学核心到物理骨架）]] 分模块推进，每个模块独立成仓、独立发布（Zenodo DOI）。

**现状一句话（2026-01-01）**：三个招牌定理（M1 Kramers 偶重数、M3 C₂(z) 偶 m 禁戒、**M16 SM 一代内容唯一性（全新定理）**）+ 三个热身（W1/W2/W3）全部过 Lean 4 内核，`lake build` 18469 jobs 全绿零警告 zero-sorry。按路线图 §三，M16 收口 = Lean 主线「差不多」，后续预算转实验组对接与数学评审。

## 工具链

- Lean 4（v4.37.1，elan 管理）
- Mathlib（rev `v4.37.1`，lake-manifest 锁定）
- 构建：`lake build`

## 范围声明（每个模块 README 与文件头都有）

**形式化验证的是「演绎」，不验证「公设/定义的物理有效性」**（那一关仍是实验领域）。
只形式化定理，绝不形式化数值候选（207/κ/c*/40.7 meV 等一律不进 Lean）。

## 模块状态（2026-01-01）

| 模块 | 内容 | 状态 |
| --- | --- | --- |
| W1 | S₃ 恰有 3 个共轭类（`decide` 内核可查） | ✅ 已编译 |
| W2 | 谱恒等式 4−δ² = (2+δ)·λ_min（`ring`） | ✅ 已编译 |
| W3 | e^{3ih}=s 整数解族（3h = 2πk / π(1+2k')）+ {0,1,2} 代表的 9 分支 + **最小范数/最小绕数唯一解 = diag(0, π/3, π/3)**（`decide` 闭命题枚举 + π²/9 缩放桥） | ✅ 已编译 |
| M1 | **内禀 Kramers 偶重数（完整收口）**：L1–L8 全链 + 主定理 `intrinsic_kramers_even_multiplicity`（J²=−I、JD=DJ ⟹ 每个实特征值重数偶）+ 推论 `even_dim_of_j_sq_neg_one`（J²=−1 ⟹ n 偶）+ 蓝图完整物理语境包装 `intrinsic_kramers_even_multiplicity_full` | ✅ 已编译 |
| M2 | **自对偶 ⟺ 反幺 T′（L1+L2+L3 完整收口）**：L1 `skew_two_by_two_sq_neg_one_eq_sigma`（2×2 实反对称 J、J²=−1 ⟹ J=±σ，唯一到 ±）+ L2 `block_sigma`/`construction_complex_structure`（J=V(diag⊕σ)Vᵀ 构造侧：J²=−1、Jᵀ=−J、JJᵀ=1）+ **L3 逆方向 `exists_complex_structure_of_even`（Even finrank ⟹ ∃J，抽象核心）+ `exists_J_of_even_multiplicities`（D 对称 + 偶重 ⟹ ∃J：J²=−1、JD=DJ，谱定理 diagonalization 装配）**——与 M1 正向合拢 ⟺ 双向闭合 | ✅ 已编译 |
| M2-strong | **L3 强版（正交反对称，完整收口）**：`orthonormal_block_complex_structure`（ONB 辛块构造 J²=−1、J.adjoint=−J、JJ.adjoint=1）+ `exists_orthogonal_complex_structure_of_even`（Even finrank ⟹ ∃正交反对称 J，`stdOrthonormalBasis` 包装）+ `toLpLin_symm_adjoint_eq_transpose`（LinearMap adjoint ↦ 矩阵转置，自证桥接）+ **`exists_orthogonal_J_of_even_multiplicities`（LinearMap 层：D 对称 + 偶重 ⟹ ∃J：J²=−1、J.adjoint=−J、JJ.adjoint=1、JD=DJ）+ `exists_orthogonal_J_of_even_multiplicities_matrix`（矩阵层：Jᵀ=−J、J·Jᵀ=1）** | ✅ 已编译 |
| M3 | **C₂(z) 偶 m 禁戒（B0–B6 主线全部收口）**：B0–B3（`M3_C2zParity.lean`）`c2`（(x,y,z)↦(−x,−y,z)，`piLpCongrRight` 逐坐标构造）+ 对合 `c2_comp_c2`/`c2_symm_self` + 保测 `c2_measurePreserving` + **抽象反演选择定则 `integral_mul_eq_zero_of_antipodal`（保测 e、f 反不变、g 不变 ⟹ ∫f·g=0，PR 候选）+ ℝ³ 单极矩 `integral_eq_zero_of_c2_odd`**；B4–B6（`M3_Weight.lean`）**S¹ 圆作用 `rotate`/`IsWeight m`（`MvPolynomial.aeval` 构造 + `rotate_zero`/`rotate_comp`/`rotate_comp_neg`/`rotate_neg_comp` 群律闭环）+ 宇称=权推论 `c2_smul_weight`（`IsWeight m p ⟹ R_π p = (−1)^m • p`，`Complex.exp_intCast_mul` + `exp_pi_mul_I`）+ 偶 m 选择定则 `integral_eq_zero_of_c2_odd_weight_even` + 纵向奇 m 版 `integral_eq_zero_of_c2_even_weight_odd`（预印本 1.26 定理一 + 推论二）**。B7（权生成元/HarmonicPolynomial/Δ_{S²} 识别）延后另立项 | ✅ 已编译 |
| M16 | **SM 一代内容唯一性（全新定理，全部收口）**：T0（SM 五条反常全零，Slots/Content 双层）+ L1（二重态多子被奇偶杀死 `n12_even_of_doublet_pair`）+ L2/L7（奇偶计数 `odd_sum_iff_odd_length` + **Witten 偶数自动 `wittenOK_of_parity_su2u1`**：奇偶 + SU(2)²U(1) ⟹ 二重态总数偶）+ L3（六型分解 `sum_map_eq_sum_types` + 五方程提取 + P1 + 结构确定 `structure_of_dim_le_fifteen`：三分支 omega case 分析 + 三条矢形排除引理）+ **T1 主定理 `content_dim_ge_fifteen`**（多重数 ≤2 + 奇偶 + 五方程 + 手征 + 含二重态 ⟹ **dim ≥ 15**）+ `content_dim_eq_fifteen_shape`（dim = 15 ⟹ 型多重集 = SM 型或整体共轭型）+ **L4 立方方程 `pair_cubic_family`**（x+y = 2a ∧ x³+y³ = 56a³ ∧ a ≠ 0 ⟹ {x,y} = {4a,−2a}）+ **T2 n 值两族 `content_family`**（dim = 15 ⟹ ∃ a 奇，槽级 n 值 = {a, −3a, 4a, −2a, −6a}，|n| 无界 1 参数族）+ **T3 最小量级条件定理 `minimal_magnitude`/`minimal_magnitude_param`**（量级最小 ⟹ Σ\|n\| = 16 ⟹ a = ±1）+ L6 反射法验算 `four_minimal_solutions_verified`（SM/负 SM/共轭/负共轭四个最小解全在搜索空间 S 内，decide 复核） | ✅ 已编译 |

**M1 关键发现**（比蓝图强）：偶重数不需要 D 对称、J 反对称/正交——只依赖 J²=−1 与 JD=DJ；蓝图 L5/L6（谱定理）不需要。抽象核心 `even_finrank_of_complex_structure`（复结构 ⟹ 实维数偶）已公开导出，供 M2 直接复用。

**M2-strong 关键教训（实例菱形）**：`Jp.adjoint = -Jp` 在子模纤维 PiLp（`PiLp 2 (fun μ => eigenspace T μ)`）上**语句本身定不上型**——adjoint 的实例栈（`PiLp.normedAddCommGroup → InnerProductSpace.toNormedSpace`）与 `-Jp` 的栈（`WithLp.instAddCommGroup / instModule`）是真菱形不 defeq（EuclideanSpace `fun _ => ℝ` 那条栈被 mathlib 对齐过所以没事）。绕法：Jp 层只证 inner 斜对称（不出现 `Jp.adjoint`），J 层用 `eq_adjoint_iff` + 等距保内积。详见 M2_Strong.lean 文件头与 docstring。

**M16 诚实边界（三档，与预印本 1.35-1 一致）**：
- T1 的输入含**多重数 ≤2（C1，真约束）**——反例 `exoticContent`（dim 11 的手征解，7 条性质全机器验证）坐实它不可消解；若允许任意多重数，「dim ≥ 15」为假。
- T3 的「最小量级/最小绕数」原则本身是**候选档**，不进 Lean——Lean 只证「若要求量级最小，则 a = ±1」这个条件定理。
- |n| 无上界截断：n 值两族是纯代数解出的 1 参数族（比源脚本的有界枚举更强）。

**M16 关键发现（源脚本枚举的静默剪枝）**：源脚本 `exp_C1_flavor_anomaly_enumeration` 在 (3̄,1) 循环之前做的 partial SU(3)²U(1) 检查（只查 2n32+2n32b−n31a−n31b = 0）**结构性排除所有 (3̄,2)/(3̄,1) 型解**——SU(3)³ 逼 (3̄,2) 型解必含 (3̄,1)×2 且 (3,1) 槽空，partial 检查恒失败。Lean 全量定理证明代数最小解实为 **4 个（到列表置换）**：{(3,2) 型, (3̄,2) 型} × {正, 负}，到整体共轭 = 2 个；源脚本的「恰 2 个最小解」在 (3,2) 型扇区内成立。物理排除 (3̄,2) 分支的是 **Yukawa 内容约定（u_R ∈ (3,1) 非 (3̄,1)）**，不是反常方程——脚本结论不变，但排除理由从（实现 bug 的）静默剪枝变成（约定的）显式输入。这是「形式化暴露隐性假设」的正面案例。

构建：`lake build`（18469 jobs 全绿、零警告、zero-sorry）。模块文件用 `module` + `@[expose] public section` 头，跨模块可 import。

## 目录结构

- `QuantumTideLean/` 模块文件：
  - `Basic.lean`
  - `W1_S3Conjugacy.lean`（S₃ 共轭类）
  - `W2_SpectralIdentity.lean`（谱恒等式）
  - `W3_RhoColor.lean`（e^{3ih}=s 解族 + 最小绕数）
  - `M1_Kramers.lean`（内禀 Kramers 偶重数）
  - `M2_SelfDual.lean`（自对偶 ⟺ 反幺 T′，唯一到 ±）
  - `M2_Strong.lean`（正交反对称强版）
  - `M3_C2zParity.lean`（C₂ 定义 + 反演选择定则）
  - `M3_Weight.lean`（S¹ 权 + 偶 m 禁戒）
  - `M16_SMContentUniqueness.lean`（SM 内容唯一性，双层模型）
- 命名约定与 vault 路线图 §四对齐（模块名 ↔ 源脚本名）

## 许可

MIT License（见 LICENSE）——代码与证明自由使用 / 修改 / 再发布，保留版权声明即可。依赖的 mathlib 是 Apache-2.0，本仓库只 import 不复制其代码，两许可兼容；若未来把引理递 Mathlib PR，该部分按 mathlib 的 Apache-2.0 单独授权。
