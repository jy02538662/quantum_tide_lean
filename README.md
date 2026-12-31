# quantum_tide_lean

[![Lean Action CI](https://github.com/jy02538662/quantum_tide_lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/jy02538662/quantum_tide_lean/actions/workflows/lean_action_ci.yml)

量子潮水理论的 Lean 4 形式化验证项目。按 vault 路线图 [[Lean形式化验证路线图（分模块·从数学核心到物理骨架）]] 分模块推进，每个模块独立成仓、独立发布（Zenodo DOI）。

## 工具链

- Lean 4（v4.37.1，elan 管理）
- Mathlib（rev `v4.37.1`，lake-manifest 锁定）
- 构建：`lake build`

## 范围声明（每个模块 README 与文件头都有）

**形式化验证的是「演绎」，不验证「公设/定义的物理有效性」**（那一关仍是实验领域）。
只形式化定理，绝不形式化数值候选（207/κ/c*/40.7 meV 等一律不进 Lean）。

## 模块状态（2026-12-31）

| 模块 | 内容 | 状态 |
| --- | --- | --- |
| W1 | S₃ 恰有 3 个共轭类（`decide` 内核可查） | ✅ 已编译 |
| W2 | 谱恒等式 4−δ² = (2+δ)·λ_min（`ring`） | ✅ 已编译 |
| M1 | **内禀 Kramers 偶重数（完整收口）**：L1–L8 全链 + 主定理 `intrinsic_kramers_even_multiplicity`（J²=−I、JD=DJ ⟹ 每个实特征值重数偶）+ 推论 `even_dim_of_j_sq_neg_one`（J²=−1 ⟹ n 偶）+ 蓝图完整物理语境包装 `intrinsic_kramers_even_multiplicity_full` | ✅ 已编译 |
| M2 | **自对偶 ⟺ 反幺 T′（L1+L2+L3 完整收口）**：L1 `skew_two_by_two_sq_neg_one_eq_sigma`（2×2 实反对称 J、J²=−1 ⟹ J=±σ，唯一到 ±）+ L2 `block_sigma`/`construction_complex_structure`（J=V(diag⊕σ)Vᵀ 构造侧：J²=−1、Jᵀ=−J、JJᵀ=1）+ **L3 逆方向 `exists_complex_structure_of_even`（Even finrank ⟹ ∃J，抽象核心）+ `exists_J_of_even_multiplicities`（D 对称 + 偶重 ⟹ ∃J：J²=−1、JD=DJ，谱定理 diagonalization 装配）**——与 M1 正向合拢 ⟺ 双向闭合 | ✅ 已编译 |
| M2-strong | **L3 强版（正交反对称，完整收口）**：`orthonormal_block_complex_structure`（ONB 辛块构造 J²=−1、J.adjoint=−J、JJ.adjoint=1）+ `exists_orthogonal_complex_structure_of_even`（Even finrank ⟹ ∃正交反对称 J，`stdOrthonormalBasis` 包装）+ `toLpLin_symm_adjoint_eq_transpose`（LinearMap adjoint ↦ 矩阵转置，自证桥接）+ **`exists_orthogonal_J_of_even_multiplicities`（LinearMap 层：D 对称 + 偶重 ⟹ ∃J：J²=−1、J.adjoint=−J、JJ.adjoint=1、JD=DJ）+ `exists_orthogonal_J_of_even_multiplicities_matrix`（矩阵层：Jᵀ=−J、J·Jᵀ=1）** | ✅ 已编译 |
| M3 | **C₂(z) 偶 m 禁戒（B0–B6 主线全部收口，`lake build` 18465 jobs 全绿零警告）**：B0–B3（`M3_C2zParity.lean`）`c2`（(x,y,z)↦(−x,−y,z)，`piLpCongrRight` 逐坐标构造）+ 对合 `c2_comp_c2`/`c2_symm_self` + 保测 `c2_measurePreserving` + **抽象反演选择定则 `integral_mul_eq_zero_of_antipodal`（保测 e、f 反不变、g 不变 ⟹ ∫f·g=0，PR 候选）+ ℝ³ 单极矩 `integral_eq_zero_of_c2_odd`**；B4–B6（`M3_Weight.lean`）**S¹ 圆作用 `rotate`/`IsWeight m`（`MvPolynomial.aeval` 构造 + `rotate_zero`/`rotate_comp`/`rotate_comp_neg`/`rotate_neg_comp` 群律闭环）+ 宇称=权推论 `c2_smul_weight`（`IsWeight m p ⟹ R_π p = (−1)^m • p`，`Complex.exp_intCast_mul` + `exp_pi_mul_I`）+ 偶 m 选择定则 `integral_eq_zero_of_c2_odd_weight_even` + 纵向奇 m 版 `integral_eq_zero_of_c2_even_weight_odd`（预印本 1.26 定理一 + 推论二）**。B7（权生成元/HarmonicPolynomial/Δ_{S²} 识别）延后另立项 | ✅ 已编译 |

**M1 关键发现**（比蓝图强）：偶重数不需要 D 对称、J 反对称/正交——只依赖 J²=−1 与 JD=DJ；蓝图 L5/L6（谱定理）不需要。抽象核心 `even_finrank_of_complex_structure`（复结构 ⟹ 实维数偶）已公开导出，供 M2 直接复用。

**M2-strong 关键教训（实例菱形）**：`Jp.adjoint = -Jp` 在子模纤维 PiLp（`PiLp 2 (fun μ => eigenspace T μ)`）上**语句本身定不上型**——adjoint 的实例栈（`PiLp.normedAddCommGroup → InnerProductSpace.toNormedSpace`）与 `-Jp` 的栈（`WithLp.instAddCommGroup / instModule`）是真菱形不 defeq（EuclideanSpace `fun _ => ℝ` 那条栈被 mathlib 对齐过所以没事）。绕法：Jp 层只证 inner 斜对称（不出现 `Jp.adjoint`），J 层用 `eq_adjoint_iff` + 等距保内积。详见 M2_Strong.lean 文件头与 docstring。

构建：`lake build`（18465 jobs 全绿、零警告）。模块文件用 `module` + `@[expose] public section` 头，跨模块可 import。

## 目录结构

- `QuantumTideLean/` 模块文件（`W1_S3Conjugacy` / `W2_SpectralIdentity` / `M1_Kramers` / …）
- 命名约定与 vault 路线图 §四对齐（模块名 ↔ 源脚本名）

## 许可

MIT License（见 LICENSE）——代码与证明自由使用 / 修改 / 再发布，保留版权声明即可。依赖的 mathlib 是 Apache-2.0，本仓库只 import 不复制其代码，两许可兼容；若未来把引理递 Mathlib PR，该部分按 mathlib 的 Apache-2.0 单独授权。
