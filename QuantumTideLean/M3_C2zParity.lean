module

public import Mathlib

set_option linter.style.header false
set_option linter.style.haveILetI false

@[expose] public section

/-!
# M3：C₂(z) 偶 m 禁戒（B0–B3：对合保测 + 抽象反演选择定则 + 单极矩）

对应预印本 1.26《C₂(z) 偶 m 禁戒：从 Hopfion 的离散对称性到可观测的材料签名》§4.2 三步证明
（展开 → 方位角变换规则 → 正交性 → 偶 m 系数为零）。本文件 = 路线图 §十 B 路线（solid
harmonics，外援确认）的 **B0–B3**。

- **B0 `c2`**：C₂(z) = EuclideanSpace ℝ (Fin 3) 上 (x,y,z) ↦ (−x,−y,z)。由
  `LinearIsometryEquiv.piLpCongrRight` 逐坐标作用族构造（坐标 0、1 取 `neg`，坐标 2 取 `refl`）。
  对合 = `c2_comp_c2` / `c2_symm_self`。
- **B1 `c2_measurePreserving`**：`LinearIsometryEquiv.measurePreserving`（Haar/InnerProductSpace，
  现成，一行）。
- **B2 `integral_mul_eq_zero_of_antipodal`**：抽象层——测度保持的 `MeasurableEquiv` e，
  f 反不变（f∘e = −f）、g 不变（g∘e = g）⟹ ∫ f·g = 0。注意：**不需要 e 是对合**，也不需要
  可积性假设（Bochner 积分的 `integral_map_equiv` 无假设）。mathlib 无现成（已查），PR 候选。
- **B3 `integral_eq_zero_of_c2_odd`**：ℝ³ 版单极矩——f∘c2 = −f ⟹ ∫ f = 0（B2 取 g=1）。
  S² `toSphere` 版本待球面测度等变性（路线图 §十 B1 备注），届时用同一 B2 装配。

**下一步（B4–B6）**：✅ 已收口，见 [[QuantumTideLean.M3_Weight]]——S¹ 圆作用 R_φ + `IsWeight m p`
（`MvPolynomial.aeval` 构造）→ `c2_smul_weight`（宇称 = 权的推论）→ 偶 m 选择定则
（B2+B5 装配）+ 纵向奇 m 版（论文推论二）。

**关键 Mathlib API**：`LinearIsometryEquiv.piLpCongrRight`（PiLp 逐坐标等距）、
`LinearIsometryEquiv.neg/refl`、`LinearIsometryEquiv.measurePreserving`、
`LinearIsometryEquiv.toMeasurableEquiv`、`MeasureTheory.integral_map_equiv`、
`MeasurePreserving.map_eq`、`PiLp.ext`、`PiLp.toLp_apply`。
-/

open MeasureTheory
open scoped Real

noncomputable section

/-- B0：C₂(z) = 绕 z 轴转 π：(x, y, z) ↦ (−x, −y, z)，作为 EuclideanSpace ℝ (Fin 3) 的
线性等距等价。坐标 0、1 取负，坐标 2（z 轴）不动。 -/
def c2 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight (p := 2)
    (fun i => if i = 2 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)

@[simp]
lemma c2_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    c2 x i = if i = 2 then x i else - x i := by
  by_cases hi : i = 2
  · subst hi
    simp [c2, LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply]
  · simp [c2, LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply, hi]

/-- B0 之对合：C₂(z) 是 180° 旋转，作用两次 = 恒等。 -/
lemma c2_comp_c2 (x : EuclideanSpace ℝ (Fin 3)) : c2 (c2 x) = x := by
  apply PiLp.ext
  intro i
  by_cases hi : i = 2
  · subst hi
    simp [c2_apply]
  · simp [c2_apply, hi]

/-- B0 之对合（equiv 形式）：c2 自逆。 -/
lemma c2_symm_self : c2.symm = c2 := by
  apply LinearIsometryEquiv.ext
  intro x
  have h := congrArg (fun y => c2 y) (LinearIsometryEquiv.apply_symm_apply c2 x)
  rw [c2_comp_c2] at h
  exact h

/-- B1：C₂(z) 保 ℝ³ 体积（Haar 测度）。 -/
lemma c2_measurePreserving : MeasurePreserving c2 :=
  LinearIsometryEquiv.measurePreserving c2

/-- B1（MeasurableEquiv 形态）：`c2.toMeasurableEquiv` 保体积（B2/B6 换元用）。 -/
lemma c2_toMeasurableEquiv_measurePreserving :
    MeasurePreserving c2.toMeasurableEquiv volume volume := by
  simpa [LinearIsometryEquiv.toMeasurableEquiv, LinearIsometryEquiv.toHomeomorph]
    using (LinearIsometryEquiv.measurePreserving c2)

/-- B2：抽象反演选择定则。e 保测（**不需要对合**），f 在 e 下反不变，g 不变 ⟹ ∫ f·g = 0。
证明 = 换元一次把符号抽出来：∫ f·g = ∫ (f∘e)·(g∘e) = ∫ (−f)·g = −∫ f·g。 -/
lemma integral_mul_eq_zero_of_antipodal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) {f g : X → ℂ}
    (hf : ∀ x, f (e x) = -f x) (hg : ∀ x, g (e x) = g x) :
    ∫ x, f x * g x ∂μ = 0 := by
  have hcomp : ∫ x, f x * g x ∂μ = ∫ x, f (e x) * g (e x) ∂μ := by
    rw [← MeasureTheory.integral_map_equiv e (fun x => f x * g x), he.map_eq]
  have hneg : ∫ x, f (e x) * g (e x) ∂μ = -∫ x, f x * g x ∂μ := by
    rw [show (fun x : X => f (e x) * g (e x)) = (fun x => -(f x * g x)) from by
      funext x
      rw [hf x, hg x, neg_mul]]
    exact integral_neg (fun x => f x * g x)
  have hzero : ∫ x, f x * g x ∂μ = -∫ x, f x * g x ∂μ := hcomp.trans hneg
  have hdouble : (2 : ℂ) * (∫ x, f x * g x ∂μ) = 0 := by
    calc
      (2 : ℂ) * (∫ x, f x * g x ∂μ) = (∫ x, f x * g x ∂μ) + (∫ x, f x * g x ∂μ) := by
        rw [two_mul]
      _ = (∫ x, f x * g x ∂μ) + (-∫ x, f x * g x ∂μ) := by
        nth_rewrite 2 [hzero]
        rfl
      _ = 0 := by simp
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  exact mul_eq_zero.mp hdouble |>.resolve_left h2

/-- B3：单极矩为零（ℝ³ 版）。f 在 C₂(z) 下反不变 ⟹ ∫ f = 0。
S² `toSphere` 版本待球面测度在 c2 下等变（路线图 §十 B1 备注），届时用同一 B2 装配。 -/
theorem integral_eq_zero_of_c2_odd {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : ∀ x, f (c2 x) = -f x) :
    ∫ x, f x = 0 := by
  have hg : ∀ x, (fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℂ)) (c2 x) =
      (fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℂ)) x := by
    intro x
    rfl
  have hzero := integral_mul_eq_zero_of_antipodal (e := c2.toMeasurableEquiv)
    c2_toMeasurableEquiv_measurePreserving (f := f) (g := fun _ => (1 : ℂ)) hf hg
  simpa using hzero
