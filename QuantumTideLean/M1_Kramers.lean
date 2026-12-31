module

public import Mathlib

set_option linter.style.header false
set_option linter.style.haveILetI false

@[expose] public section

/-!
# M1：内禀 Kramers 偶重数定理（矩阵形式）

对应预印本 1.27《内禀 Kramers 简并：spinless π-flux 系统的涌现 T²=−1 及其对破 T 的鲁棒性》。

**目标定理**（本模块已完成）：D、J 为 n×n 实矩阵，J²=−I、JD=DJ ⟹ D 的每个实特征值的重数为偶
（Kramers 简并）。

**引理链与路线图 §八 蓝图的对应**（2026-12-31 收口）：
- L1（矩阵层 J⁻¹=−J）：本文件顶部 `l1_j_inv`。
- L2（复结构）：抽象核心引理 `even_finrank_of_complex_structure` 内，用 `Complex.liftAux`
  （Mathlib 现成万有构造：任意 ℝ-代数 A 中平方为 −1 的元素给出 ℂ →ₐ[ℝ] A）接 `Module.compHom`
  得 `Module ℂ W`。蓝图预估的「30–50 行自建」实为一行库调用。
- L3（ℂ-维数 = n/2）：未单独陈述；等价内容（塔律 `finrank ℝ W = 2 * finrank ℂ W`）已作为核心引理
  的内部步骤证明。推论 `even_dim_of_j_sq_neg_one` 给出 n 为偶（蓝图 `[Fact (Even n)]` 实为推论而非假设）。
- L4（JD=DJ ⟹ D ℂ-线性）：收窄为「JD=DJ ⟹ eigenspace 在 J 下不变」（主定理内 `hJinv`）——对偶重数这是全部所需。
- L5/L6（Hermitian 自伴 + 谱定理）：**不需要**——偶重数只依赖 J²=−1 与 JD=DJ，与 D 是否对称/可对角化无关。
  对称性只在物理语境中保证「谱为实」，不影响本定理陈述。
- L7（核心：ℂ-线性 ⟹ ℝ-重数偶）：即抽象核心引理（塔律 `Module.finrank_mul_finrank` + `Complex.finrank_real_complex`）。
- L8（组合收口）：`intrinsic_kramers_even_multiplicity`。

**比蓝图更强的发现**：定理不需要 D 实对称（`D.IsSymm`）、不需要 J 反对称/正交——偶重数由
J²=−1 与 JD=DJ 单独推出。主定理只列这两个假设；蓝图 §八 的完整物理语境陈述
（`intrinsic_kramers_even_multiplicity_full`）作为包装定理保留，三个多余假设显式标注「未被使用」。

**形式化范围声明**：验证的是「演绎」（J²=−1 + 对易 ⟹ 偶重）；「π 磁通 D 与 J 满足假设」是数值/物理层
（`exp_C1_kramers_pair_site_v4`，1e-14 级）。

**关键 Mathlib API**：`Complex.liftAux`、`Module.compHom`、`Module.finrank_mul_finrank`、
`Complex.finrank_real_complex`、`Module.Free.of_divisionRing`（除环上模自动自由）、
`Matrix.mulVecLin`（`toLin'` 已弃用）、`Submodule.restrict`、`Module.End.eigenspace` 系列
（eigenspace 的命名空间是 `Module.End`，不是 `LinearMap`）。

**编码约定**：特征值参数名用 `mu`——`λ` 在 Lean 4 里是 lambda 记号的保留 token，不能作标识符。
-/

open Matrix
open Module

variable {n : ℕ}

/-- L1：J² = −1 ⟹ J 可逆，且 J⁻¹ = −J（矩阵层）。 -/
lemma l1_j_inv (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J * J = -1) :
    J * (-J) = 1 ∧ (-J) * J = 1 := by
  constructor
  · calc
      J * (-J) = -(J * J) := by simp [mul_neg]
      _ = -(-1) := by rw [hJ]
      _ = (1 : Matrix (Fin n) (Fin n) ℝ) := by simp
  · calc
      (-J) * J = -(J * J) := by simp [neg_mul]
      _ = -(-1) := by rw [hJ]
      _ = (1 : Matrix (Fin n) (Fin n) ℝ) := by simp

/-- **L2+L7 抽象核心**：实向量空间 W 上给定 J² = −1 的线性映射 J ⟹ W 的实维数为偶。
证明 = 用 `Complex.liftAux` 把 J 变成复结构（`Module ℂ W`），再用塔律
`finrank ℝ W = 2 * finrank ℂ W`。这是整个 Kramers 定理的核心一步，数学上即「ℂ-线性 ⟹ ℝ-重数偶」。 -/
theorem even_finrank_of_complex_structure {W : Type*} [AddCommGroup W] [Module ℝ W]
    [Module.Finite ℝ W] (J : W →ₗ[ℝ] W) (hJ : J * J = -1) :
    Even (Module.finrank ℝ W) := by
  let φ : ℂ →ₐ[ℝ] Module.End ℝ W := Complex.liftAux J hJ
  letI : Module ℂ W := Module.compHom W φ.toRingHom
  letI : IsScalarTower ℝ ℂ W :=
    { smul_assoc := by
        intro r c w
        change φ (r • c) • w = r • (φ c • w)
        change φ (r • c) w = r • (φ c w)
        rw [LinearMapClass.map_smul φ r c]
        rfl }
  have hdim : Module.finrank ℝ W = 2 * Module.finrank ℂ W := by
    rw [← Module.finrank_mul_finrank ℝ ℂ W, Complex.finrank_real_complex]
  refine ⟨Module.finrank ℂ W, ?_⟩
  rw [hdim, two_mul]

/-- 矩阵 J² = −1 ⟹ 对应线性映射（`mulVecLin`）自乘 = −1。 -/
lemma mulVecLin_sq_neg_one (J : Matrix (Fin n) (Fin n) ℝ) (hJsq : J * J = -1) :
    J.mulVecLin * J.mulVecLin = (-1 : Module.End ℝ (Fin n → ℝ)) := by
  apply LinearMap.ext
  intro v
  calc
    (J.mulVecLin * J.mulVecLin) v = J.mulVecLin (J.mulVecLin v) := rfl
    _ = (J * J).mulVecLin v := by simp [Matrix.mulVecLin_mul]
    _ = ((-1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin) v := by rw [hJsq]
    _ = (-1 : Module.End ℝ (Fin n → ℝ)) v := by simp

/-- 矩阵对易 D*J = J*D ⟹ 对应线性映射对易。 -/
lemma mulVecLin_comm_of_mul_comm (D J : Matrix (Fin n) (Fin n) ℝ) (hcomm : D * J = J * D) :
    D.mulVecLin * J.mulVecLin = J.mulVecLin * D.mulVecLin := by
  apply LinearMap.ext
  intro v
  calc
    (D.mulVecLin * J.mulVecLin) v = D.mulVecLin (J.mulVecLin v) := rfl
    _ = (D * J).mulVecLin v := by simp [Matrix.mulVecLin_mul]
    _ = (J * D).mulVecLin v := by rw [hcomm]
    _ = J.mulVecLin (D.mulVecLin v) := by simp [Matrix.mulVecLin_mul]
    _ = (J.mulVecLin * D.mulVecLin) v := rfl

/-- **L7+L8 收口（主定理）**：J² = −I 且 JD = DJ ⟹ D 的每个实特征值的重数为偶。
比蓝图 §八 的陈述更强：不需要 D 对称、J 反对称/正交。 -/
theorem intrinsic_kramers_even_multiplicity {n : ℕ} (D J : Matrix (Fin n) (Fin n) ℝ)
    (hJsq : J * J = -1) (hcomm : D * J = J * D) (mu : ℝ) :
    Even (Module.finrank ℝ (Module.End.eigenspace D.mulVecLin mu)) := by
  let W : Submodule ℝ (Fin n → ℝ) := Module.End.eigenspace D.mulVecLin mu
  have hJend : J.mulVecLin * J.mulVecLin = (-1 : Module.End ℝ (Fin n → ℝ)) :=
    mulVecLin_sq_neg_one J hJsq
  have hcommEnd : D.mulVecLin * J.mulVecLin = J.mulVecLin * D.mulVecLin :=
    mulVecLin_comm_of_mul_comm D J hcomm
  have hJinv : ∀ x ∈ W, J.mulVecLin x ∈ W := by
    intro x hx
    dsimp [W] at hx ⊢
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    calc
      D.mulVecLin (J.mulVecLin x) = (D.mulVecLin * J.mulVecLin) x := rfl
      _ = (J.mulVecLin * D.mulVecLin) x := by rw [hcommEnd]
      _ = J.mulVecLin (D.mulVecLin x) := rfl
      _ = J.mulVecLin (mu • x) := by rw [hx]
      _ = mu • J.mulVecLin x := by exact (J.mulVecLin).map_smul mu x
  let JW : W →ₗ[ℝ] W := J.mulVecLin.restrict hJinv
  have hJWs : JW * JW = (-1 : Module.End ℝ W) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    calc
      ((JW * JW) x : Fin n → ℝ) = (JW (JW x) : Fin n → ℝ) := rfl
      _ = J.mulVecLin (J.mulVecLin (x : Fin n → ℝ)) := by
        simp [JW, LinearMap.restrict_apply]
      _ = (J.mulVecLin * J.mulVecLin) (x : Fin n → ℝ) := rfl
      _ = (-1 : Module.End ℝ (Fin n → ℝ)) (x : Fin n → ℝ) := by rw [hJend]
      _ = -((x : Fin n → ℝ)) := rfl
  simpa [W] using even_finrank_of_complex_structure JW hJWs

/-- J² = −1 ⟹ n 为偶：复结构自动迫使偶维数（蓝图 §八 的 `[Fact (Even n)]` 实为推论）。 -/
theorem even_dim_of_j_sq_neg_one {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (hJsq : J * J = -1) :
    Even n := by
  have h := even_finrank_of_complex_structure J.mulVecLin (mulVecLin_sq_neg_one J hJsq)
  simpa [Module.finrank_pi_fintype, Fintype.card_fin] using h

/-- 蓝图 §八 的完整物理语境陈述：D 实对称、J 反对称且正交、J²=−I、JD=DJ ⟹ 所有实特征值重数偶。
前三个假设在证明中**未被使用**（见主定理 `intrinsic_kramers_even_multiplicity`）——它们属于
物理语境（对称 D 保证实谱、正交 J 保证酉反演），不是偶重数演绎的前提。 -/
theorem intrinsic_kramers_even_multiplicity_full {n : ℕ}
    {D J : Matrix (Fin n) (Fin n) ℝ}
    (_hD : Dᵀ = D) (_hJskew : Jᵀ = -J) (_hJorth : J * Jᵀ = 1)
    (hJsq : J * J = -1) (hcomm : D * J = J * D) :
    ∀ mu : ℝ, Even (Module.finrank ℝ (Module.End.eigenspace D.mulVecLin mu)) :=
  fun mu => intrinsic_kramers_even_multiplicity D J hJsq hcomm mu

end
