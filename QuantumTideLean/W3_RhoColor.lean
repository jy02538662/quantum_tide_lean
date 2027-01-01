module

public import Mathlib

set_option linter.style.header false
set_option linter.style.haveILetI false

@[expose] public section

/-!
# W3：e^{3ih} = s 的整数解族与最小绕数唯一解

对应脚本 `exp_C1_rho_color_minimal_winding`（C-1 续攻 · ρ 颜色谱 {1, e^{π/3}, e^{π/3}} 的
最小绕数推导，2026-12-18）的 **B 步（绕数枚举）** 谱层面。

**口径（谱层面）**：h 在 3-循环基下对角——单态本征值 h_s、二重态本征值 h_d（二重）。
s = 2P_sing − I₃ 的谱 = {+1, −1, −1}（环四 `exp_dd_scale_key_3cycle_bridge` 已坐实，不在本模块）：
`e^{3i·h_s} = +1`（单态）、`e^{3i·h_d} = −1`（二重态）。

**形式化范围声明**：本模块验证「演绎」——① e^{3ih} = ±1 的全部实数解 = 整数解族
（h_s = 2πk/3、h_d = π(1+2k')/3，k, k' : ℤ）；② {0,1,2} 代表的 9 个分支中，范数² 唯一最小
= (k,k') = (0,0)，即 h = diag(0, π/3, π/3)。「无偏好 ⟹ 最小绕数（最短模流路径）」原则本身
是候选（非推导，脚本 stepE 诚实边界），不在本模块范围。三档：9 分支枚举【严格】；最小绕数
原则【候选】。

**关键 Mathlib API**：`Complex.exp_eq_one_iff`、`Complex.exp_eq_exp_iff_exists_int`、
`Complex.exp_pi_mul_I`、`Complex.I_ne_zero`、`Complex.ofReal_inj`、`Complex.ext_iff`。

**实现备注（踩坑）**：解族主定理用「3h = 2πk / 3h = π + 2πk」形式（避免 ℂ 除法消元——
norm_num 会把 `↑(x/3)` 推成 `↑x/3`，`ofReal_mul` 不是 [simp]），`/3` 形式作推论（纯 ℝ `ring`）。
-/

open Complex
open scoped Real

noncomputable section

/-! ## 1. 连续表征：e^{3ih} = ±1 的全部实数解 -/

/-- 铸造桥（单态）：3·h = 2πk（ℝ）⟹ (3:ℂ)·(h:ℂ) = ↑(2πk)（ℂ）。 -/
lemma three_mul_cast_eq (h : ℝ) (k : ℤ) (hk : 3 * h = 2 * π * k) :
    (3 : ℂ) * (h : ℂ) = ((2 * π * k : ℝ) : ℂ) := by
  rw [Complex.ext_iff]
  constructor <;> simp [hk]

/-- 铸造桥（二重态）：3·h = π + 2πk（ℝ）⟹ (3:ℂ)·(h:ℂ) = ↑(π + 2πk)（ℂ）。 -/
lemma three_mul_cast_eq_doublet (h : ℝ) (k : ℤ) (hk : 3 * h = π + 2 * π * k) :
    (3 : ℂ) * (h : ℂ) = ((π + 2 * π * k : ℝ) : ℂ) := by
  rw [Complex.ext_iff]
  constructor <;> simp [hk]

/-- 纯铸造：↑(π + 2πk) = π + 2·π·k（ℂ）。 -/
lemma cast_pi_add_two_pi_k (k : ℤ) :
    ((π + 2 * π * k : ℝ) : ℂ) = (π : ℂ) + 2 * (π : ℂ) * (k : ℂ) := by
  rw [Complex.ext_iff]
  constructor <;> simp

/-- 纯铸造：↑(2πk) = 2·π·k（ℂ）。 -/
lemma cast_two_pi_k (k : ℤ) : ((2 * π * k : ℝ) : ℂ) = 2 * (π : ℂ) * (k : ℂ) := by
  rw [Complex.ext_iff]
  constructor <;> simp

/-- 单态分支：`e^{3ih} = 1 ⟺ ∃ k : ℤ, 3h = 2πk`（谱层面，h : ℝ）。
正方向用 `Complex.exp_eq_one_iff` 后除以 I 消元 + `re` 回实数；反向 = 纯环等式
（exp 一侧由 `exp_eq_one_iff` 的 mpr 方向承担）。 -/
theorem exp_three_mul_I_mul_eq_one_iff (h : ℝ) :
    exp ((3 : ℂ) * I * (h : ℂ)) = 1 ↔ ∃ k : ℤ, 3 * h = 2 * π * k := by
  rw [exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hcancel : (3 : ℂ) * (h : ℂ) = (2 * (π : ℂ)) * (n : ℂ) := by
      have hdiv := congrArg (fun z : ℂ => z / I) hn
      field_simp [I_ne_zero] at hdiv
      ring_nf at hdiv ⊢
      exact hdiv
    have hR : 3 * h = 2 * π * n := by
      simpa using congrArg Complex.re hcancel
    exact hR
  · rintro ⟨k, hk⟩
    have harg : (3 : ℂ) * I * (h : ℂ) = ((k : ℤ) : ℂ) * (2 * π * I) := by
      calc
        (3 : ℂ) * I * (h : ℂ) = I * ((3 : ℂ) * (h : ℂ)) := by ring
        _ = I * (((2 * π * k : ℝ) : ℂ)) := by
          apply congrArg (fun z : ℂ => I * z)
          exact three_mul_cast_eq h k hk
        _ = ((k : ℤ) : ℂ) * (2 * π * I) := by
          rw [cast_two_pi_k]
          ring
    exact ⟨k, harg⟩

/-- 二重态分支：`e^{3ih} = −1 ⟺ ∃ k : ℤ, 3h = π + 2πk`。
正方向：`Complex.exp_eq_exp_iff_exists_int`（与 exp(πI) = −1 比较）+ 除以 I 消元 + `re` 回实数；
反向 = 纯环等式。 -/
theorem exp_three_mul_I_mul_eq_neg_one_iff (h : ℝ) :
    exp ((3 : ℂ) * I * (h : ℂ)) = -1 ↔ ∃ k : ℤ, 3 * h = π + 2 * π * k := by
  rw [← Complex.exp_pi_mul_I]
  rw [exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hcancel : (3 : ℂ) * (h : ℂ) = (π : ℂ) + 2 * (π : ℂ) * (n : ℂ) := by
      have hdiv := congrArg (fun z : ℂ => z / I) hn
      field_simp [I_ne_zero] at hdiv
      ring_nf at hdiv ⊢
      exact hdiv
    have hR : 3 * h = π + 2 * π * n := by
      simpa using congrArg Complex.re hcancel
    exact hR
  · rintro ⟨k, hk⟩
    have harg : (3 : ℂ) * I * (h : ℂ) = π * I + ((k : ℤ) : ℂ) * (2 * π * I) := by
      calc
        (3 : ℂ) * I * (h : ℂ) = I * ((3 : ℂ) * (h : ℂ)) := by ring
        _ = I * (((π + 2 * π * k : ℝ) : ℂ)) := by
          apply congrArg (fun z : ℂ => I * z)
          exact three_mul_cast_eq_doublet h k hk
        _ = π * I + ((k : ℤ) : ℂ) * (2 * π * I) := by
          rw [cast_pi_add_two_pi_k]
          ring
    exact ⟨k, harg⟩

/-- 除以 3 的形式（脚本原陈述）：`e^{3ih} = 1 ⟺ h = 2πk/3`。 -/
theorem exp_three_mul_I_mul_eq_one_iff_div (h : ℝ) :
    exp ((3 : ℂ) * I * (h : ℂ)) = 1 ↔ ∃ k : ℤ, h = 2 * π * k / 3 := by
  rw [exp_three_mul_I_mul_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc
      h = (3 * h) / 3 := by ring
      _ = (2 * π * k) / 3 := by rw [hk]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc
      3 * h = 3 * (2 * π * k / 3) := by rw [hk]
      _ = 2 * π * k := by ring

/-- 除以 3 的形式（脚本原陈述）：`e^{3ih} = −1 ⟺ h = π(1+2k)/3`。 -/
theorem exp_three_mul_I_mul_eq_neg_one_iff_div (h : ℝ) :
    exp ((3 : ℂ) * I * (h : ℂ)) = -1 ↔ ∃ k : ℤ, h = π * (1 + 2 * k) / 3 := by
  rw [exp_three_mul_I_mul_eq_neg_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc
      h = (3 * h) / 3 := by ring
      _ = (π * (1 + 2 * k)) / 3 := by rw [hk]; ring
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc
      3 * h = 3 * (π * (1 + 2 * k) / 3) := by rw [hk]
      _ = π + 2 * π * k := by ring

/-! ## 2. 有限分支：{0,1,2} 代表的 9 个分支 -/

/-- 单态分支代表：h_s(k) = 2πk/3，k : Fin 3（{0,1,2} 代表，模 2π 周期）。 -/
def hS (k : Fin 3) : ℝ := 2 * π * (k : ℝ) / 3

/-- 二重态分支代表：h_d(k') = π(1+2k')/3。 -/
def hD (k : Fin 3) : ℝ := π * (1 + 2 * (k : ℝ)) / 3

/-- 单态分支：e^{3i·h_s(k)} = +1（s 单态本征值，k : Fin 3 三支全验证）。 -/
theorem branch_singlet (k : Fin 3) : exp ((3 : ℂ) * I * (hS k : ℂ)) = 1 := by
  fin_cases k
  · rw [exp_three_mul_I_mul_eq_one_iff_div]; refine ⟨0, by norm_num [hS]⟩
  · rw [exp_three_mul_I_mul_eq_one_iff_div]; refine ⟨1, by norm_num [hS]⟩
  · rw [exp_three_mul_I_mul_eq_one_iff_div]; refine ⟨2, by norm_num [hS]⟩

/-- 二重态分支：e^{3i·h_d(k')} = −1（s 二重态本征值，k' : Fin 3 三支全验证）。 -/
theorem branch_doublet (k : Fin 3) : exp ((3 : ℂ) * I * (hD k : ℂ)) = -1 := by
  fin_cases k
  · rw [exp_three_mul_I_mul_eq_neg_one_iff_div]; refine ⟨0, by norm_num [hD]⟩
  · rw [exp_three_mul_I_mul_eq_neg_one_iff_div]; refine ⟨1, by norm_num [hD]⟩
  · rw [exp_three_mul_I_mul_eq_neg_one_iff_div]; refine ⟨2, by norm_num [hD]⟩

/-! ## 3. 最小范数/最小绕数唯一解 -/

/-- 绕数量（ℕ 版，供 `decide` 有限枚举）：g(k,k') = 4k² + 2(1+2k')²。
norm² = (π²/9)·g（见 `windingNormSq_eq`）。脚本的次级判据「绕数 |k|+2|k'|」因 norm² 已唯一
最小而未启用（口径）。 -/
def windingMetricN (k k' : Fin 3) : ℕ := 4 * (k : ℕ) ^ 2 + 2 * (1 + 2 * (k' : ℕ)) ^ 2

/-- 绕数量（ℝ 版）：同一表达式的 ℝ 形式。 -/
def windingMetric (k k' : Fin 3) : ℝ := 4 * (k : ℝ) ^ 2 + 2 * (1 + 2 * (k' : ℝ)) ^ 2

/-- ℕ → ℝ 桥（同一表达式）。 -/
theorem windingMetric_eq_natCast (k k' : Fin 3) :
    (windingMetricN k k' : ℝ) = windingMetric k k' := by
  norm_num [windingMetricN, windingMetric]

/-- 9 分支中 g 唯一最小：g ≥ 2，等号 ⟺ k = 0 ∧ k' = 0（`decide` 有限枚举，闭命题 9 例）。 -/
theorem winding_metric_min_unique :
    (∀ k k' : Fin 3, 2 ≤ windingMetricN k k') ∧
    (∀ k k' : Fin 3, windingMetricN k k' = 2 ↔ k = 0 ∧ k' = 0) := by
  decide

/-- norm²：范数平方 norm²(k,k') = h_s(k)² + 2·h_d(k')²。 -/
def windingNormSq (k k' : Fin 3) : ℝ := (hS k) ^ 2 + 2 * (hD k') ^ 2

/-- norm² = (π²/9)·g——纯代数（ring），把实数比较归约到整数 g 的比较。 -/
theorem windingNormSq_eq (k k' : Fin 3) :
    windingNormSq k k' = (π ^ 2 / 9) * windingMetric k k' := by
  unfold windingNormSq hS hD windingMetric
  ring

/-- 9 分支中 norm² 唯一最小 = windingNormSq 0 0 = 2π²/9，即 h = diag(0, π/3, π/3)。
「最小范数/最小绕数唯一解」（脚本 stepB：norm²=2π²/9，winding=0）。 -/
theorem norm_sq_min_unique :
    (∀ k k' : Fin 3, (2 * π ^ 2 / 9) ≤ windingNormSq k k') ∧
    (∀ k k' : Fin 3, windingNormSq k k' = 2 * π ^ 2 / 9 ↔ k = 0 ∧ k' = 0) := by
  constructor
  · intro k k'
    have hgn : 2 ≤ windingMetricN k k' := winding_metric_min_unique.1 k k'
    have hg : (2 : ℝ) ≤ windingMetric k k' := by
      rw [← windingMetric_eq_natCast]
      exact_mod_cast hgn
    have hpos : (0 : ℝ) ≤ π ^ 2 / 9 := by positivity
    calc
      2 * π ^ 2 / 9 = (π ^ 2 / 9) * (2 : ℝ) := by ring
      _ ≤ (π ^ 2 / 9) * windingMetric k k' := mul_le_mul_of_nonneg_left hg hpos
      _ = windingNormSq k k' := by rw [windingNormSq_eq]
  · intro k k'
    constructor
    · intro hEq
      have hw : windingMetric k k' = 2 := by
        have hmul : (π ^ 2 / 9) * windingMetric k k' = (π ^ 2 / 9) * (2 : ℝ) := by
          rw [← windingNormSq_eq, hEq]
          ring
        exact (mul_left_cancel₀ (by positivity : (π ^ 2 / 9 : ℝ) ≠ 0)) hmul
      have hwN : windingMetricN k k' = 2 := by
        rw [← windingMetric_eq_natCast] at hw
        exact_mod_cast hw
      exact (winding_metric_min_unique.2 k k').1 hwN
    · rintro ⟨rfl, rfl⟩
      unfold windingNormSq hS hD
      norm_num
      ring_nf

end
