module

public import Mathlib

set_option linter.style.header false

@[expose] public section

/-!
# W1：S₃ 恰有 3 个共轭类

S₃ = `Equiv.Perm (Fin 3)`。目标：共轭类总数 = 3（{e}、{转置}×3、{3-循环}×2）。
对应 `exp_C1_generation_S3_derivation`；连带「为什么三代 = S₃ 共轭类」（预印本 1.35-1 的连带陈述）。

**形式化范围声明**：只验证「S₃ 有 3 个共轭类」这个群论事实；
「代 = 共轭类」是物理识别层，不在本模块范围。
-/

/-- 热身自检：S₃ 的元素数 = 3! = 6。 -/
example : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide

/-- S₃ 的共轭类总数 = 3。 -/
theorem s3_conjClasses_three :
    Fintype.card (ConjClasses (Equiv.Perm (Fin 3))) = 3 := by
  decide

end
