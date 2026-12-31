module

public import Mathlib

set_option linter.style.header false

@[expose] public section

/-!
# W2：谱恒等式 4 − δ² = λ_min · (2 + δ)

对应脚本 `exp_C1_jones_tower_no_selection`（预印本 1.12 量子化=有限截断线）。

**形式化范围声明**：本模块验证的是「演绎」——给定 λ_min := 2 − δ，恒等式成立；
「λ_min(N) = 2−δ_N 的谱来源」是定义/物理层，不在本模块范围。
-/

/-- 恒等式：λ_min = 2 − δ ⟹ (2 + δ)·λ_min = 4 − δ²（实数域，任意 δ）。 -/
theorem w2_spectral_identity (δ lmin : ℝ) (hmin : lmin = 2 - δ) :
    (2 + δ) * lmin = 4 - δ ^ 2 := by
  rw [hmin]
  ring

/-- 直接形式：任意实数 δ，(2 + δ)(2 − δ) = 4 − δ²——不依赖 δ 的具体取值。 -/
example (δ : ℝ) : (2 + δ) * (2 - δ) = 4 - δ ^ 2 := by
  ring

end
