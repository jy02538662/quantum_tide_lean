module

public import QuantumTideLean.M3_C2zParity

set_option linter.style.header false
set_option linter.style.haveILetI false

@[expose] public section

/-!
# M3：C₂(z) 偶 m 禁戒（B4–B6：S¹ 权 + 宇称推论 + 偶 m 选择定则）

对应预印本 1.26《C₂(z) 偶 m 禁戒：从 Hopfion 的离散对称性到可观测的材料签名》§4.2 三步证明的
**多项式层**。B0–B3（[[QuantumTideLean.M3_C2zParity]]）已把「测度保对合 + 抽象反演选择定则 +
单极矩」收口；本文件走路线图 §十 B 路线（solid harmonics，外援确认）的**权分解**段：

- **B4 `rotate` / `IsWeight`**：绕 z 轴 S¹ 圆作用 R_φ（`MvPolynomial.aeval` 构造，
  变量 (x,y,z) ↦ (cos φ·x − sin φ·y, sin φ·x + cos φ·y, z)）；权 m 分量 =
  `∀ φ, R_φ p = exp(i·m·φ) • p`。配套 `rotate_zero`（恒等）、`rotate_comp`
  （R_φ₂∘R_φ₁ = R_{φ₁+φ₂}，三角加法 + ring）、`rotate_comp_neg`/`rotate_neg_comp`
  （R_{−φ} 是 R_φ 的逆）——圆作用的群律闭环，R_φ 实为代数自同构。
- **B5 `c2_smul_weight`**：宇称 = 权的推论。`IsWeight m p ⟹ R_π p = (−1)^m • p`。
  核心 = `exp(i·m·π) = (−1)^m`：`Complex.exp_intCast_mul` + `Complex.exp_pi_mul_I` 一步。
  **R_π 就是 C₂(z) 在多项式层的拉回**（φ=π：cos π=−1、sin π=0）。
- **B6 `integral_eq_zero_of_c2_odd_weight_even`**：主定理（预印本 1.26 定理一）——
  f 在 C₂(z) 下反不变（⟺ f 只含奇 m 权分量）+ p 是偶权 m 的多项式 ⟹ ∫ f·conj p(x) = 0。
  装配 = B2 抽象选择定则 + `evalAt_c2`（「C₂ 拉回（坐标层）= R_π（多项式层）」的求值桥）。
  **m = 0 即单极推论的多项式配对版**。
- **B6 纵向版 `integral_eq_zero_of_c2_even_weight_odd`**：f 偶（C₂ 不变）⟹ 与奇权 m 分量
  配对为零（论文推论二）。装配 = B2 交换 f/g 角色（g = conj·p 是奇函数）。

**关键 Mathlib API**：`MvPolynomial.aeval`/`aeval_X`/`comp_aeval_apply`/`algHom_ext`、
`MvPolynomial.C`、`Complex.exp_intCast_mul`、`Complex.exp_pi_mul_I`、`Even.neg_one_zpow`、
`Odd.neg_one_zpow`、`Real.cos_pi/sin_pi/cos_zero/sin_zero/cos_add/sin_add`。

**踩坑清单（本文件，后续模块直接省时间）**：
1. `(cos φ : ℂ) * X i` 定不上型——ℂ 不会自动 coerce 进 `MvPolynomial σ ℂ`。
   **用 `MvPolynomial.C (Real.cos φ : ℂ) * X i`**（纯环乘法，`ring` 能收）；`•` 形式
   更简洁但 rotate_comp 的三角装配是 ℂ-模等式，`ring` 不收（要 `module` 战术），C 形式
   `ring` 一步关；
2. `ext i` 对 `MvPolynomial σ ℂ →ₐ[ℂ] …` 的 AlgHom 等式**过度递归**（一路钻到 `.coeff`，
   M1 老坑再犯）——用 `apply MvPolynomial.algHom_ext; intro i` 停在 X 层；
3. `cos`/`sin` 不带 `open Real` 是 unknown（π 记法是 `open scoped Real`，cos/sin 不是）
   ——写 `Real.cos`/`Real.sin` 全名；
4. `rw [def]` 对「多处出现的 def」只重写**部分**出现（rotate_comp 里 `rw [rotate]` 只动了
   `.comp` 左侧），展开 def 一律 `simp only [def]`；
5. rw 链最后若目标是自反，`rw` 会**自动关闭**（B5 末尾补 `rfl` 反而报「No goals to be
   solved」）——这与 B0–B3 踩坑 #3 的 `nth_rewrite` 不自动关相反，别混；
6. 用编辑器/工具写文件**不带 BOM**（write 工具默认带 BOM，Lean 报「expected token」，
   落盘后检查首三字节）；
7. `(0 : Fin 3) ≠ 2` 等闭命题：`decide` 显式证（simp 对 `2 ≠ 0`/`2 ≠ 1`/`2 = 2` 能自关，
   但 `0 ≠ 2`/`1 ≠ 2` 要显式 `have … := by decide` 喂给 simp）。
-/

open MeasureTheory
open scoped Real ComplexConjugate

noncomputable section

/-! ## B4：S¹ 圆作用与权 -/

/-- 圆作用对变量的作用：(x, y, z) ↦ (cos φ·x − sin φ·y, sin φ·x + cos φ·y, z)。
坐标 2（z 轴）不动。 -/
def rotVars (φ : ℝ) (i : Fin 3) : MvPolynomial (Fin 3) ℂ :=
  if i = 0 then MvPolynomial.C (Real.cos φ : ℂ) * MvPolynomial.X 0
    - MvPolynomial.C (Real.sin φ : ℂ) * MvPolynomial.X 1
  else if i = 1 then MvPolynomial.C (Real.sin φ : ℂ) * MvPolynomial.X 0
    + MvPolynomial.C (Real.cos φ : ℂ) * MvPolynomial.X 1
  else MvPolynomial.X 2

/-- B4：绕 z 轴转 φ 的 S¹ 圆作用，作为 `MvPolynomial (Fin 3) ℂ` 的代数自同态
（`MvPolynomial.aeval` 构造：变量按 `rotVars φ` 代入）。由 `rotate_comp_neg`/
`rotate_neg_comp` 知 R_φ 可逆（R_{−φ} 是逆），实为代数自同构。 -/
def rotate (φ : ℝ) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval (rotVars φ)

@[simp]
lemma rotate_X (φ : ℝ) (i : Fin 3) :
    rotate φ (MvPolynomial.X i) = rotVars φ i := by
  simp [rotate]

/-- 圆作用的恒等元：R_0 = id（cos 0 = 1、sin 0 = 0）。 -/
lemma rotate_zero : rotate 0 = AlgHom.id ℂ (MvPolynomial (Fin 3) ℂ) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [rotate, rotVars, Real.cos_zero, Real.sin_zero]

/-- 圆作用的群律：R_φ₂ ∘ R_φ₁ = R_{φ₁+φ₂}（`Real.cos_add`/`Real.sin_add` + ring）。 -/
lemma rotate_comp (φ₁ φ₂ : ℝ) :
    (rotate φ₂).comp (rotate φ₁) = rotate (φ₁ + φ₂) := by
  simp only [rotate]
  rw [MvPolynomial.comp_aeval]
  congr 1
  funext i
  fin_cases i <;> simp [rotVars, Real.cos_add, Real.sin_add] <;> ring

/-- R_φ 可逆，R_{−φ} 是其逆（群律 + 恒等元的直接推论）——圆作用实为代数自同构。 -/
lemma rotate_comp_neg (φ : ℝ) :
    (rotate (-φ)).comp (rotate φ) = AlgHom.id ℂ (MvPolynomial (Fin 3) ℂ) := by
  rw [rotate_comp, add_neg_cancel, rotate_zero]

lemma rotate_neg_comp (φ : ℝ) :
    (rotate φ).comp (rotate (-φ)) = AlgHom.id ℂ (MvPolynomial (Fin 3) ℂ) := by
  rw [rotate_comp, neg_add_cancel, rotate_zero]

/-- B4：权 m 的定义。p 是权 m 的多项式分量，当且仅当它在圆作用 R_φ 下按特征标
`exp(i·m·φ)` 缩放。exp 参数写成 `(m : ℂ) * ((φ : ℂ) * I)`（此括号顺序让 B5 直接套
`Complex.exp_intCast_mul`，不需要 `zsmul_eq_mul` 桥）。 -/
def IsWeight (m : ℤ) (p : MvPolynomial (Fin 3) ℂ) : Prop :=
  ∀ φ : ℝ, rotate φ p = Complex.exp ((m : ℂ) * ((φ : ℂ) * Complex.I)) • p

/-! ## B5：宇称引理 = 权的推论 -/

/-- B5：宇称引理 = 权的推论（预印本 1.26 §4.2 方位角变换规则的权形式）。
权 m 的分量在 R_π（= C₂(z) 在多项式层的拉回）下按 (−1)^m 缩放。
核心 = `exp(i·m·π) = (−1)^m`：`Complex.exp_intCast_mul` + `Complex.exp_pi_mul_I`。 -/
theorem c2_smul_weight {m : ℤ} {p : MvPolynomial (Fin 3) ℂ} (hp : IsWeight m p) :
    rotate π p = ((-1 : ℂ) ^ m) • p := by
  rw [hp π]
  congr 1
  rw [Complex.exp_intCast_mul m ((π : ℂ) * Complex.I), Complex.exp_pi_mul_I]

/-! ## B6：偶 m 选择定则 -/

/-- 多项式 p 在 ℝ³ 点 x 的取值（坐标复化后求值）。 -/
def evalAt (x : EuclideanSpace ℝ (Fin 3)) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (fun i : Fin 3 => (x i : ℂ))

/-- B6 桥之核：C₂(z) 点的坐标取值 = R_π 变量映射的取值。
（x、y 坐标 ↦ −x、−y，z 不变；cos π = −1、sin π = 0。） -/
lemma evalAt_rotVars_pi (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    evalAt x (rotVars π i) = ((c2 x) i : ℂ) := by
  fin_cases i
  · have h : (0 : Fin 3) ≠ 2 := by decide
    simp [evalAt, rotVars, c2_apply, h, Real.cos_pi, Real.sin_pi]
  · have h : (1 : Fin 3) ≠ 2 := by decide
    simp [evalAt, rotVars, c2_apply, h, Real.cos_pi, Real.sin_pi]
  · simp [evalAt, rotVars, c2_apply]

/-- B6 桥：在 C₂(z) 点取值 = R_π 变换后的多项式在原点的取值。
即「C₂ 拉回（坐标层面）= R_π（多项式层面）」的求值表达（`MvPolynomial.comp_aeval_apply`）。 -/
lemma evalAt_c2 (x : EuclideanSpace ℝ (Fin 3)) (p : MvPolynomial (Fin 3) ℂ) :
    evalAt (c2 x) p = evalAt x (rotate π p) := by
  simp only [evalAt, rotate]
  rw [MvPolynomial.comp_aeval_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp only [MvPolynomial.aeval_X]
  exact (evalAt_rotVars_pi x i).symm

/-- B6：偶 m 选择定则（主定理，预印本 1.26 定理一的多项式层）。
f 在 C₂(z) 下反不变（⟺ f 只含奇 m 权分量）+ p 是偶权 m 的多项式
⟹ 配对 ∫ f · conj p(x) = 0。m = 0 即单极推论的多项式配对版；f 不需要任何可积性假设
（B2 同款）。 -/
theorem integral_eq_zero_of_c2_odd_weight_even
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ∀ x, f (c2 x) = -f x)
    {m : ℤ} {p : MvPolynomial (Fin 3) ℂ} (hm : Even m) (hp : IsWeight m p) :
    ∫ x, f x * conj (evalAt x p) = 0 := by
  refine integral_mul_eq_zero_of_antipodal (e := c2.toMeasurableEquiv)
    c2_toMeasurableEquiv_measurePreserving (f := f) (g := fun x => conj (evalAt x p)) hf ?_
  intro x
  change conj (evalAt (c2 x) p) = conj (evalAt x p)
  rw [evalAt_c2, c2_smul_weight hp, map_smul, Even.neg_one_zpow hm, one_smul]

/-- B6 纵向版（预印本 1.26 推论二）：f 偶（C₂ 不变）⟹ 与奇权 m 分量配对为零。
装配 = B2 交换 f/g 角色（g = conj·p 在 C₂ 下反不变）。 -/
theorem integral_eq_zero_of_c2_even_weight_odd
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ∀ x, f (c2 x) = f x)
    {m : ℤ} {p : MvPolynomial (Fin 3) ℂ} (hm : Odd m) (hp : IsWeight m p) :
    ∫ x, f x * conj (evalAt x p) = 0 := by
  have hg_odd : ∀ x, conj (evalAt (c2 x) p) = -conj (evalAt x p) := by
    intro x
    rw [evalAt_c2, c2_smul_weight hp, map_smul, Odd.neg_one_zpow hm, neg_one_smul, map_neg]
  have hzero := integral_mul_eq_zero_of_antipodal (e := c2.toMeasurableEquiv)
    c2_toMeasurableEquiv_measurePreserving (f := fun x => conj (evalAt x p)) (g := f) hg_odd hf
  rw [show (fun x => f x * conj (evalAt x p)) = (fun x => conj (evalAt x p) * f x) from by
    funext x
    ring]
  exact hzero

end
