module

public import Mathlib

set_option linter.style.header false
set_option linter.style.haveILetI false

@[expose] public section

/-!
# M16：SM 一代内容唯一性（立项文件，2026-01-01）

**源脚本**：`exp_C1_flavor_anomaly_enumeration`（C-1 续攻 · 味因子 8 的内容层：反常消除 +
3Y 奇偶=手征 + 最小性 的唯一解枚举，2026-12-18）。**对应预印本**：1.38-3（反常消除恒等式）
+ 新定理（枚举唯一性）。**定位**：路线图 §三收口点——M16 收口 = Lean 主线「差不多」，
预算转实验组对接 + 数学评审。

**形式化范围声明**：本模块验证「演绎」——给定内容（哪些基本表示、乘几、n = 3Y 值）与
五条反常方程，搜索空间 S 内的枚举唯一性成立。「反常消除 ⟸ 无外部观察者」是候选链，
不在本模块范围（源脚本 honest_conclusion 同口径）。

## 立项节：定理陈述（2026-01-01 王超拍板「按最利于证明理论的方向」；同日核查修正：|n| 上界消解、多重数 ≤2 保留）

- **T0（M22 地基砖，本文件已证，双层）**：SM 一代超荷赋值满足五条反常方程全零 +
  奇偶/手征/含二重态/dim 15（Slots 层 `smContent_*` + Content 层 `smContentList_*`）。
- **T1（结构下界 + 唯一性，|n| 无界，待证）**：内容（6 型、**多重数 ≤2（= 1.35-1 C1
  输入）**、**任意 n**）满足奇偶 + 五方程 + 手征 + 含二重态 ⟹ dim ≥ 15；且 dim = 15 ⟹
  内容 = SM 型 {(3,2)¹,(1,2)¹,(3,1)²,(1,1)¹} 或整体共轭型。**|n| 上界已消解**（比脚本
  的有界枚举更强）；**多重数 ≤2 不可消解**——反例（§9 `exoticContent`，dim 11）坐实它是
  真约束（若允许 (1,2)×4、(1,1)×3，存在比 SM 更小的手征反常消除解）。
- **T2（n 值两族，|n| 无界，待证）**：dim=15 解 ⟹ ∃ a : ℤ, Odd a，n 值 =
  {a, −3a, 4a, −2a, −6a}（SM 族）或 {−a, 3a, −4a, 2a, 6a}（共轭族）——无界 n 下是 1 参数
  族，「恰 2 解」需要 T3。
- **T3（b=1 归一化，条件定理，待证）**：「最小量级（Σ|n| 最小）」⟹ a = ±1 ⟹ 恰 2 解
  = SM/共轭。**诚实边界**：最小量级原则本身 = 最小绕数【候选档】不进 Lean——Lean 只证
  「若要求最小量级则唯一」这个条件定理（与 1.35-1 三档定位一致）。
- **Witten 偶数条件（第六条口径，L7）**：奇偶 + SU(2)²U(1) ⟹ 二重态总数偶（P1 计数），
  存活解恰 3+1 = 4 个二重态——1.38-3「六条恒等式」的第六条，全量版显式证，五条/六条
  口径统一。

```lean
-- 待证（下一段）：
-- theorem content_dim_ge_fifteen {c : Content} :
--   c.multiplicityLE2 → c.parityOK → c.anomalyFree → c.isChiral → c.hasDoublet → 15 ≤ c.dim
-- theorem content_dim_eq_fifteen_shape {c : Content} :
--   … → c.dim = 15 → c 的型多重集 = SM 型 {(3,2),(1,2),(3,1),(3,1),(1,1)} 或共轭型
-- theorem content_n_family {c : Content} : … → c.dim = 15 → ∃ a : ℤ, Odd a ∧ (n 值两族)
```

## 双层模型（口径）

- **Content 层（主定理层）**：任意 (type, n) 列表——T1/T2/T3 的载体；T1 的输入含**多重数 ≤2
  （C1，真约束，反例见 §9）**，|n| 无截断（本文件 §7–§9）。
- **Slots 层（反射验算层）**：脚本 loop 的精确 8 槽模型——T0/L1 已证；角色 = L6 反射法
  验算（界内 decide 复核，与脚本 8480 解互相印证）。|n|≤9/8 是验算盒子尺寸，不是定理
  输入（1.35-1 的 C2「|n|≤8」同理是枚举实现细节，无需改预印本）。
- 脚本搜索空间 S 的口径（Slots 层，与源脚本 loop 一一对应）：六型基本表示；二重态各 ≤1 槽
  n 奇 |n|≤9；单态各 ≤2 槽 n 偶 |n|≤8；(1,2) 槽 n12 = −3·(n32+n32b)（SU(2)²U(1) 消元）。
- **内容约定**：u_R/d_R ∈ (3,1) 非 (3̄,1)（Yukawa ū_R Q_L 不变性）；n = 3Y 单位
  （3Y = 6Y_std 双倍约定）；反常 = 左手 − 右手（二重态左手、单态右手）。

## 五条反常方程（n = 3Y 单位，3Y = 6Y_std 双倍约定；左手 − 右手，二重态左手、单态右手；
u_R/d_R ∈ (3,1) 非 (3̄,1)，Yukawa ū_R Q_L 不变性约定）
- SU(3)³：2·m32 − 2·m32b − m31 + m31b = 0（n 无关）；
- SU(2)²U(1)：3·n32 + 3·n32b + n12 = 0；
- SU(3)²U(1)：2·n32 + 2·n32b − Σn(3,1) − Σn(3̄,1) = 0；
- U(1)-引力²：6·n32 + 6·n32b + 2·n12 − 3·Σn(3,1) − 3·Σn(3̄,1) − Σn(1,1) = 0；
- U(1)³：6·n32³ + 6·n32b³ + 2·n12³ − 3·Σn(3,1)³ − 3·Σn(3̄,1)³ − Σn(1,1)³ = 0。
-/

/-! ## 1. 基本表示与槽位模型 -/

/-- 六型基本表示（SM 一代内容层）：(3,2) (3̄,2) (3,1) (3̄,1) (1,2) (1,1)。 -/
inductive RepType where
  | c32 | c32b | c31 | c31b | c12 | c11
deriving DecidableEq, Repr

namespace RepType

/-- 表示维度。 -/
def dim : RepType → ℕ
  | c32 | c32b => 6
  | c31 | c31b => 3
  | c12 => 2
  | c11 => 1

/-- 是否 SU(2) 二重态（左手）。 -/
def isDoublet : RepType → Bool
  | c32 | c32b | c12 => true
  | c31 | c31b | c11 => false

/-- 共轭表示。 -/
def conj : RepType → RepType
  | c32 => c32b
  | c32b => c32
  | c31 => c31b
  | c31b => c31
  | c12 => c12
  | c11 => c11

end RepType

/-- 搜索空间的槽位模型（与源脚本 loop 一一对应）：n32 = (3,2) 槽、n32b = (3̄,2) 槽（各 ≤1）；
n31a/n31b = (3,1) 两槽、n31c/n31d = (3̄,1) 两槽、s1/s2 = (1,1) 两槽（各 ≤2）。`none` = 槽空。
n = 3Y ∈ ℤ（3Y = 6Y_std 双倍约定；二重态奇、单态偶）。 -/
structure Slots where
  n32 : Option ℤ
  n32b : Option ℤ
  n31a : Option ℤ
  n31b : Option ℤ
  n31c : Option ℤ
  n31d : Option ℤ
  s1 : Option ℤ
  s2 : Option ℤ

namespace Slots

/-- 槽值（空槽 = 0）。 -/
def val (o : Option ℤ) : ℤ := o.getD 0

/-- 槽计数（空槽 = 0，占用 = 1）。 -/
def count (o : Option ℤ) : ℤ := if o.isSome then 1 else 0

/-- (1,2) 槽 n12 = −3·(n32 + n32b)——SU(2)²U(1) 方程的消元结果（脚本 loop 内置）。 -/
def n12 (c : Slots) : ℤ := -3 * (val c.n32 + val c.n32b)

/-- 二重态槽奇偶：空槽或奇值。 -/
def oddOpt (o : Option ℤ) : Prop := o = none ∨ Odd (o.getD 0)

/-- 单态槽奇偶：空槽或偶值。 -/
def evenOpt (o : Option ℤ) : Prop := o = none ∨ Even (o.getD 0)

/-- 逐粒子奇偶约束（3Y 奇偶=手征）：二重态槽奇、单态槽偶。 -/
def parityOK (c : Slots) : Prop :=
  oddOpt c.n32 ∧ oddOpt c.n32b ∧ evenOpt c.n31a ∧ evenOpt c.n31b ∧
  evenOpt c.n31c ∧ evenOpt c.n31d ∧ evenOpt c.s1 ∧ evenOpt c.s2

/-- |n| 上界：二重态 ≤9、单态 ≤8（与源脚本代码口径一致；getD 版：空槽值 0 自动满足）。 -/
def boundsOK (c : Slots) : Prop :=
  |val c.n32| ≤ 9 ∧ |val c.n32b| ≤ 9 ∧
  |val c.n31a| ≤ 8 ∧ |val c.n31b| ≤ 8 ∧ |val c.n31c| ≤ 8 ∧ |val c.n31d| ≤ 8 ∧
  |val c.s1| ≤ 8 ∧ |val c.s2| ≤ 8

/-- n12 奇偶约束：n12 = 0（(1,2) 不出现）或奇（脚本 `n12 % 2` 检查）。 -/
def n12ParityOK (c : Slots) : Prop := c.n12 = 0 ∨ Odd c.n12

/-- 搜索空间 S（脚本 loop 的完整口径）。 -/
def inSearchSpace (c : Slots) : Prop := c.parityOK ∧ c.boundsOK ∧ c.n12ParityOK

/-! ## 2. 五条反常方程（n = 3Y 单位，左手 − 右手） -/

/-- SU(3)³（n 无关）：2m32 − 2m32b − m31 + m31b = 0。 -/
def su3Cubic (c : Slots) : Prop :=
  2 * count c.n32 - 2 * count c.n32b - count c.n31a - count c.n31b
    + count c.n31c + count c.n31d = 0

/-- SU(2)²U(1)：3n32 + 3n32b + n12 = 0（n12 消元后自动成立，仍显式保留）。 -/
def su2U1 (c : Slots) : Prop := 3 * val c.n32 + 3 * val c.n32b + c.n12 = 0

/-- SU(3)²U(1)：2n32 + 2n32b − Σn(3,1) − Σn(3̄,1) = 0。 -/
def su3U1 (c : Slots) : Prop :=
  2 * val c.n32 + 2 * val c.n32b - val c.n31a - val c.n31b
    - val c.n31c - val c.n31d = 0

/-- U(1)-引力²：6n32 + 6n32b + 2n12 − 3Σn(3,1) − 3Σn(3̄,1) − Σn(1,1) = 0。 -/
def gravU1 (c : Slots) : Prop :=
  6 * val c.n32 + 6 * val c.n32b + 2 * c.n12
    - 3 * (val c.n31a + val c.n31b) - 3 * (val c.n31c + val c.n31d)
    - (val c.s1 + val c.s2) = 0

/-- U(1)³：6n32³ + 6n32b³ + 2n12³ − 3Σn(3,1)³ − 3Σn(3̄,1)³ − Σn(1,1)³ = 0。 -/
def u1Cubic (c : Slots) : Prop :=
  6 * val c.n32 ^ 3 + 6 * val c.n32b ^ 3 + 2 * c.n12 ^ 3
    - 3 * (val c.n31a ^ 3 + val c.n31b ^ 3)
    - 3 * (val c.n31c ^ 3 + val c.n31d ^ 3)
    - (val c.s1 ^ 3 + val c.s2 ^ 3) = 0

/-- 五条反常方程全零。 -/
def anomalyFree (c : Slots) : Prop :=
  c.su3Cubic ∧ c.su2U1 ∧ c.su3U1 ∧ c.gravU1 ∧ c.u1Cubic

/-! ## 3. 内容 / 手征过滤 / 含二重态 / 维度 -/

/-- (type, n) 内容列表（present 槽；n12 仅当 ≠ 0 计入——脚本 content.append 口径）。 -/
def content (c : Slots) : List (RepType × ℤ) :=
  (if c.n32.isSome then [(RepType.c32, val c.n32)] else [])
  ++ (if c.n32b.isSome then [(RepType.c32b, val c.n32b)] else [])
  ++ (if c.n31a.isSome then [(RepType.c31, val c.n31a)] else [])
  ++ (if c.n31b.isSome then [(RepType.c31, val c.n31b)] else [])
  ++ (if c.n31c.isSome then [(RepType.c31b, val c.n31c)] else [])
  ++ (if c.n31d.isSome then [(RepType.c31b, val c.n31d)] else [])
  ++ (if c.n12 ≠ 0 then [(RepType.c12, c.n12)] else [])
  ++ (if c.s1.isSome then [(RepType.c11, val c.s1)] else [])
  ++ (if c.s2.isSome then [(RepType.c11, val c.s2)] else [])

/-- 整体共轭对：(type, n) ↦ (conj type, −n)。 -/
def conjOf (x : RepType × ℤ) : RepType × ℤ := (x.1.conj, -x.2)

/-- 矢形：每个 present 对都有共轭对。 -/
def vectorLike (c : Slots) : Prop := ∀ x ∈ c.content, conjOf x ∈ c.content

/-- 手征过滤：非矢形（脚本的手征过滤口径）。 -/
def isChiral (c : Slots) : Prop := ¬ c.vectorLike

/-- 含二重态（区分完备性过滤：ℍ 块必须有承载，脚本 P2' 口径）。 -/
def hasDoublet (c : Slots) : Prop := c.n32.isSome ∨ c.n32b.isSome ∨ c.n12 ≠ 0

/-- 内容总维度。 -/
def dim (c : Slots) : ℕ := (c.content.map (fun x => (x.1).dim)).sum

/-! ## 4. SM 一代与整体共轭 -/

/-- SM 一代（不含 ν_R）：Q(3,2,+1)、L(1,2,−3)、u_R(3,1,+4)、d_R(3,1,−2)、e_R(1,1,−6)。
n12 = −3·(1+0) = −3 由消元给出。 -/
def smContent : Slots :=
  { n32 := some 1, n32b := none, n31a := some 4, n31b := some (-2),
    n31c := none, n31d := none, s1 := some (-6), s2 := none }

/-- 整体共轭解（脚本 conj_sol）。 -/
def conjContent : Slots :=
  { n32 := some (-1), n32b := none, n31a := some (-4), n31b := some 2,
    n31c := none, n31d := none, s1 := some 6, s2 := none }

/-! ## 5. T0（M22 地基砖）：SM 一代满足五条反常方程（整数算术，机器验证） -/

/-- SM 一代满足逐粒子奇偶约束。 -/
theorem smContent_parityOK : smContent.parityOK := by
  unfold Slots.parityOK Slots.oddOpt Slots.evenOpt smContent
  norm_num

/-- SM 一代满足 |n| 上界。 -/
theorem smContent_boundsOK : smContent.boundsOK := by
  unfold Slots.boundsOK smContent Slots.val
  norm_num

/-- SM 一代满足 n12 奇偶约束（n12 = −3 奇）。 -/
theorem smContent_n12ParityOK : smContent.n12ParityOK := by
  unfold Slots.n12ParityOK smContent Slots.n12 Slots.val
  norm_num

/-- T0 核心（= M22）：SM 一代满足五条反常方程全零。 -/
theorem smContent_anomalyFree : Slots.anomalyFree smContent := by
  unfold Slots.anomalyFree Slots.su3Cubic Slots.su2U1 Slots.su3U1 Slots.gravU1
    Slots.u1Cubic smContent Slots.n12 Slots.val Slots.count
  norm_num

/-- SM 一代非矢形（手征过滤通过）。 -/
theorem smContent_isChiral : Slots.isChiral smContent := by
  unfold Slots.isChiral Slots.vectorLike smContent Slots.content Slots.val
    Slots.conjOf RepType.conj Slots.n12
  decide

/-- SM 一代含二重态。 -/
theorem smContent_hasDoublet : Slots.hasDoublet smContent := by
  unfold Slots.hasDoublet smContent
  norm_num

/-- SM 一代维度 = 15 = 6+2+3+3+1。 -/
theorem smContent_dim : Slots.dim smContent = 15 := by
  unfold Slots.dim smContent Slots.content Slots.val Slots.n12 RepType.dim
  decide

/-- 整体共轭解也满足五条反常方程全零。 -/
theorem conjContent_anomalyFree : conjContent.anomalyFree := by
  unfold Slots.anomalyFree Slots.su3Cubic Slots.su2U1 Slots.su3U1 Slots.gravU1
    Slots.u1Cubic conjContent Slots.n12 Slots.val Slots.count
  norm_num

/-- 整体共轭解非矢形（手征过滤通过）。 -/
theorem conjContent_isChiral : conjContent.isChiral := by
  unfold Slots.isChiral Slots.vectorLike conjContent Slots.content Slots.val
    Slots.conjOf RepType.conj Slots.n12
  decide

/-- 整体共轭解维度 = 15。 -/
theorem conjContent_dim : conjContent.dim = 15 := by
  unfold Slots.dim conjContent Slots.content Slots.val Slots.n12 RepType.dim
  decide

/-! ## 6. L1：二重态多子被奇偶约束杀死（源脚本「两奇 n 之和为偶 ⟹ 无解」注释的机器版） -/

/-- 两个二重态槽均奇 ⟹ n12 = −3(n32+n32b) 为偶。n12 偶非零 ⟹ 违反 n12ParityOK；
n12 = 0 ⟹ n32 = −n32b（对 (3,2,n32) 的共轭配对由 (3̄,2,n32b) 承担 → 矢形配对候选，
手征过滤杀）。 -/
theorem n12_even_of_doublet_pair {a b : ℤ} (ha : Odd a) (hb : Odd b) : Even (-3 * (a + b)) := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  unfold Even
  refine ⟨-3 * (ka + kb + 1), ?_⟩
  ring

end Slots

/-! ## 7. Content 层：任意多重数的内容模型（T1–T3 的载体，全量无界） -/

/-- SU(3)³ 系数（n 无关）：(3,2):+2、(3̄,2):−2、(3,1):−1、(3̄,1):+1，其余 0。 -/
def RepType.su3cubicCoeff : RepType → ℤ
  | c32 => 2 | c32b => -2 | c31 => -1 | c31b => 1 | c12 => 0 | c11 => 0

/-- SU(3)²U(1) 系数：二重态 +2、单态 −1。 -/
def RepType.su3u1Coeff : RepType → ℤ
  | c32 | c32b => 2 | c31 | c31b => -1 | c12 | c11 => 0

/-- SU(2)²U(1) 系数：二重态 (3,2)/(3̄,2) +3、(1,2) +1，单态 0。 -/
def RepType.su2u1Coeff : RepType → ℤ
  | c32 | c32b => 3 | c12 => 1 | c31 | c31b | c11 => 0

/-- U(1)-引力² 系数：左手（二重态）+dim、右手（单态）−dim。 -/
def RepType.gravU1Coeff : RepType → ℤ
  | c32 | c32b => 6 | c12 => 2 | c31 | c31b => -3 | c11 => -1

/-- U(1)³ 系数：同 gravU1Coeff（dim 加权，左减右）。 -/
def RepType.u1cCoeff : RepType → ℤ
  | c32 | c32b => 6 | c12 => 2 | c31 | c31b => -3 | c11 => -1

/-- Witten 系数 = 该型贡献的 SU(2) 二重态个数：(3,2)/(3̄,2) 各 3（三色）、(1,2) 1，单态 0。 -/
def RepType.wittenCoeff : RepType → ℤ
  | c32 | c32b => 3 | c12 => 1 | c31 | c31b | c11 => 0

/-- 一般内容 = (type, n) 对列表（任意多重数、任意 n；n = 3Y 单位）。 -/
abbrev Content := List (RepType × ℤ)

namespace Content

/-- 维度。 -/
def dim (c : Content) : ℕ := (c.map (fun x => (x.1).dim)).sum

/-- 逐粒子奇偶约束（3Y 奇偶=手征）：二重态奇、单态偶。 -/
def parityOK (c : Content) : Prop :=
  ∀ x ∈ c, if x.1.isDoublet then Odd x.2 else Even x.2

/-- 五条反常方程全零（左减右；U(1)-引力² 与 U(1)³ 的系数按 dim 加权）。 -/
def anomalyFree (c : Content) : Prop :=
  (c.map (fun x => (x.1).su3cubicCoeff)).sum = 0 ∧
  (c.map (fun x => (x.1).su2u1Coeff * x.2)).sum = 0 ∧
  (c.map (fun x => (x.1).su3u1Coeff * x.2)).sum = 0 ∧
  (c.map (fun x => (x.1).gravU1Coeff * x.2)).sum = 0 ∧
  (c.map (fun x => (x.1).u1cCoeff * x.2 ^ 3)).sum = 0

/-- Witten 反常消除（第六条口径）：SU(2) 二重态总数为偶。 -/
def wittenOK (c : Content) : Prop := Even (c.map (fun x => (x.1).wittenCoeff)).sum

/-- 矢形：每个对都有共轭对。 -/
def vectorLike (c : Content) : Prop := ∀ x ∈ c, (x.1.conj, -x.2) ∈ c

/-- 手征过滤：非矢形。 -/
def isChiral (c : Content) : Prop := ¬ c.vectorLike

/-- 含二重态（区分完备性：ℍ 块必须有承载，脚本 P2' 口径）。 -/
def hasDoublet (c : Content) : Prop := ∃ x ∈ c, x.1.isDoublet

end Content

/-- SM 一代（Content 层）：Q(3,2,+1)、L(1,2,−3)、u_R(3,1,+4)、d_R(3,1,−2)、e_R(1,1,−6)。 -/
def smContentList : Content :=
  [(RepType.c32, 1), (RepType.c12, -3), (RepType.c31, 4), (RepType.c31, -2), (RepType.c11, -6)]

/-- 整体共轭解（Content 层）。 -/
def conjContentList : Content :=
  [(RepType.c32b, -1), (RepType.c12, 3), (RepType.c31b, -4), (RepType.c31b, 2), (RepType.c11, 6)]

/-! ## 8. T0（Content 层）：SM 一代满足全部约束（任意多重数模型上的机器验证） -/

/-- SM 一代（Content 层）满足逐粒子奇偶约束。 -/
theorem smContentList_parityOK : Content.parityOK smContentList := by
  unfold Content.parityOK smContentList RepType.isDoublet
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

/-- SM 一代（Content 层）满足五条反常方程全零。 -/
theorem smContentList_anomalyFree : Content.anomalyFree smContentList := by
  unfold Content.anomalyFree smContentList RepType.su3cubicCoeff RepType.su2u1Coeff
    RepType.su3u1Coeff RepType.gravU1Coeff RepType.u1cCoeff
  decide

/-- SM 一代（Content 层）满足 Witten 偶数条件（第六条口径：3+1 = 4 个二重态）。 -/
theorem smContentList_wittenOK : Content.wittenOK smContentList := by
  unfold Content.wittenOK smContentList RepType.wittenCoeff
  change Even 4
  norm_num

/-- SM 一代（Content 层）非矢形（手征过滤通过）。 -/
theorem smContentList_isChiral : Content.isChiral smContentList := by
  unfold Content.isChiral Content.vectorLike smContentList RepType.conj
  decide

/-- SM 一代（Content 层）含二重态。 -/
theorem smContentList_hasDoublet : Content.hasDoublet smContentList := by
  refine ⟨(RepType.c32, 1), ?_, rfl⟩
  decide

/-- 多重数 ≤2（1.35-1 C1 输入约束）：每个基本表示类型至多出现 2 次。 -/
def multiplicityLE2 (c : Content) : Prop :=
  ∀ t : RepType, (c.filter (fun x => x.1 = t)).length ≤ 2

/-- SM 一代（Content 层）满足多重数 ≤2。 -/
theorem smContentList_multiplicityLE2 : multiplicityLE2 smContentList := by
  unfold multiplicityLE2 smContentList
  intro t
  cases t <;> decide

/-- SM 一代（Content 层）维度 = 15。 -/
theorem smContentList_dim : Content.dim smContentList = 15 := by
  unfold Content.dim smContentList RepType.dim
  decide

/-! ## 9. 反例（诚实资产）：多重数 ≤2 是真约束——dim 11 的奇异手征解（机器验证） -/

/-- 奇异解：{(1,2)⁴: n=1,5,−3,−3; (1,1)³: n=6,−2,−4}——五条反常方程全零 + 奇偶 + 手征 +
含二重态 + Witten 偶数（4 二重态），但 **dim = 11 < 15**。**结论**：多重数 ≤2（C1）不可从
定理中消解——若允许 (1,2)×4、(1,1)×3，存在比 SM 更小的手征反常消除解。脚本的 8 槽模型
（(1,2) 单槽、(1,1) 双槽）结构性排除了这类解，所以 8480 总解里没有它（口径一致）。 -/
def exoticContent : Content :=
  [(RepType.c12, 1), (RepType.c12, 5), (RepType.c12, -3), (RepType.c12, -3),
   (RepType.c11, 6), (RepType.c11, -2), (RepType.c11, -4)]

/-- 奇异解满足逐粒子奇偶约束。 -/
theorem exoticContent_parityOK : Content.parityOK exoticContent := by
  unfold Content.parityOK exoticContent RepType.isDoublet
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

/-- 奇异解满足五条反常方程全零。 -/
theorem exoticContent_anomalyFree : Content.anomalyFree exoticContent := by
  unfold Content.anomalyFree exoticContent RepType.su3cubicCoeff RepType.su2u1Coeff
    RepType.su3u1Coeff RepType.gravU1Coeff RepType.u1cCoeff
  decide

/-- 奇异解非矢形（手征过滤通过——(1,2,1) 的共轭 (1,2,−1) 不在内容里）。 -/
theorem exoticContent_isChiral : Content.isChiral exoticContent := by
  unfold Content.isChiral Content.vectorLike exoticContent RepType.conj
  decide

/-- 奇异解含二重态。 -/
theorem exoticContent_hasDoublet : Content.hasDoublet exoticContent := by
  refine ⟨(RepType.c12, 1), ?_, rfl⟩
  decide

/-- 奇异解满足 Witten 偶数条件（4 个二重态）。 -/
theorem exoticContent_wittenOK : Content.wittenOK exoticContent := by
  unfold Content.wittenOK exoticContent RepType.wittenCoeff
  change Even 4
  norm_num

/-- 奇异解维度 = 11 < 15——dim ≥ 15 的声称在无多重数约束下不成立。 -/
theorem exoticContent_dim : Content.dim exoticContent = 11 := by
  unfold Content.dim exoticContent RepType.dim
  decide

/-- 奇异解违反多重数 ≤2（(1,2) 出现 4 次）——C1 是它被排除的唯一边界。 -/
theorem exotic_not_multiplicityLE2 : ¬ multiplicityLE2 exoticContent := by
  intro h
  have h12 : (List.filter (fun x => x.1 = RepType.c12) exoticContent).length ≤ 2 :=
    h RepType.c12
  change 4 ≤ 2 at h12
  norm_num at h12

/-! ## 10. L2/L7：奇偶计数与 Witten 偶数（第六条口径的机器证明） -/

/-- 奇 × 奇 = 奇（ℤ）。 -/
lemma odd_mul_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) : Odd (a * b) := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  refine ⟨2 * ka * kb + ka + kb, ?_⟩
  ring

/-- Odd(n+1) ↔ Even n。 -/
lemma odd_succ_iff_even (n : ℤ) : Odd (n + 1) ↔ Even n := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    omega
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    omega

/-- Odd(奇数 + x) ↔ Even x。 -/
lemma odd_add_odd_iff_even {a b : ℤ} (ha : Odd a) : Odd (a + b) ↔ Even b := by
  rcases ha with ⟨ka, rfl⟩
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k - ka, ?_⟩
    omega
  · rintro ⟨k, hk⟩
    refine ⟨ka + k, ?_⟩
    omega

/-- 全奇数列表：和的奇偶 = 长度的奇偶。 -/
theorem odd_sum_iff_odd_length {l : List ℤ} (h : ∀ x ∈ l, Odd x) :
    Odd ((l.length : ℤ)) ↔ Odd l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : Odd a := h a (by simp)
    have ht : ∀ x ∈ t, Odd x := by
      intro x hx
      exact h x (by simp [hx])
    have ih' : Odd ((t.length : ℤ)) ↔ Odd t.sum := ih ht
    change Odd (((t.length + 1 : ℕ) : ℤ)) ↔ Odd (a + t.sum)
    rw [Nat.cast_add, Nat.cast_one]
    rw [odd_succ_iff_even, odd_add_odd_iff_even ha]
    rw [← Int.not_odd_iff_even, ← Int.not_odd_iff_even]
    exact ih'.not

/-- 非二重态的 su2u1 系数 = 0。 -/
lemma su2u1Coeff_eq_zero_of_not_doublet (t : RepType) (h : ¬ t.isDoublet) :
    t.su2u1Coeff = 0 := by
  cases t
  · exfalso
    exact h rfl
  · exfalso
    exact h rfl
  · rfl
  · rfl
  · exfalso
    exact h rfl
  · rfl

/-- 非二重态的 Witten 系数 = 0。 -/
lemma wittenCoeff_eq_zero_of_not_doublet (t : RepType) (h : ¬ t.isDoublet) :
    t.wittenCoeff = 0 := by
  cases t
  · exfalso
    exact h rfl
  · exfalso
    exact h rfl
  · rfl
  · rfl
  · exfalso
    exact h rfl
  · rfl

/-- 二重态的 su2u1 系数是奇数（3、3、1）。 -/
lemma odd_su2u1Coeff (t : RepType) (h : t.isDoublet) : Odd t.su2u1Coeff := by
  cases t
  · decide
  · decide
  · cases h
  · cases h
  · decide
  · cases h

/-- 二重态的 Witten 系数是奇数（3、3、1）。 -/
lemma odd_wittenCoeff (t : RepType) (h : t.isDoublet) : Odd t.wittenCoeff := by
  cases t
  · decide
  · decide
  · cases h
  · cases h
  · decide
  · cases h

/-- su2u1 加权和 = 二重态部分的加权和（单态系数 0 不贡献）。 -/
lemma sum_su2u1_eq_doublet (c : Content) :
    (c.map (fun x => (x.1).su2u1Coeff * x.2)).sum =
      ((c.filter (fun x => x.1.isDoublet)).map (fun x => (x.1).su2u1Coeff * x.2)).sum := by
  induction c with
  | nil => rfl
  | cons a t ih =>
    rw [List.filter_cons]
    by_cases h : a.1.isDoublet
    · simp [h, ih]
    · have hc : a.1.su2u1Coeff = 0 := su2u1Coeff_eq_zero_of_not_doublet a.1 h
      simp [h, hc, ih]

/-- Witten 加权和 = 二重态部分的加权和。 -/
lemma sum_witten_eq_doublet (c : Content) :
    (c.map (fun x => (x.1).wittenCoeff)).sum =
      ((c.filter (fun x => x.1.isDoublet)).map (fun x => (x.1).wittenCoeff)).sum := by
  induction c with
  | nil => rfl
  | cons a t ih =>
    rw [List.filter_cons]
    by_cases h : a.1.isDoublet
    · simp [h, ih]
    · have hc : a.1.wittenCoeff = 0 := wittenCoeff_eq_zero_of_not_doublet a.1 h
      simp [h, hc, ih]

/-- 二重态子列表的 su2u1 加数全奇（奇系数 × 奇 n）。 -/
lemma odd_summands_su2u1 {c : Content} (hp : Content.parityOK c) :
    ∀ x ∈ (c.filter (fun x => x.1.isDoublet)), Odd ((x.1).su2u1Coeff * x.2) := by
  intro x hx
  have hxd : x.1.isDoublet := (List.mem_filter.mp hx).2
  have hn : Odd x.2 := by
    unfold Content.parityOK at hp
    have := hp x (List.mem_filter.mp hx).1
    simpa [hxd] using this
  exact odd_mul_odd (odd_su2u1Coeff x.1 hxd) hn

/-- 二重态子列表的 Witten 加数全奇。 -/
lemma odd_summands_witten (c : Content) :
    ∀ x ∈ (c.filter (fun x => x.1.isDoublet)), Odd (x.1).wittenCoeff := by
  intro x hx
  exact odd_wittenCoeff x.1 (List.mem_filter.mp hx).2

/-- L7（第六条口径）：奇偶 + SU(2)²U(1) 全零 ⟹ Witten 偶数（二重态总数为偶）。
证明：su2u1 加权和 = 二重态奇加数之和 = 0 ⟹ 二重态个数偶（奇数和奇偶 = 长度奇偶）⟹
Witten 加权和（同为二重态奇加数之和）偶。 -/
theorem wittenOK_of_parity_su2u1 {c : Content} (hp : Content.parityOK c)
    (hsu2 : (c.map (fun x => (x.1).su2u1Coeff * x.2)).sum = 0) :
    Content.wittenOK c := by
  unfold Content.wittenOK
  let d := c.filter (fun x => x.1.isDoublet)
  have hsum_d : ((d.map (fun x => (x.1).su2u1Coeff * x.2)).sum) = 0 := by
    dsimp [d]
    rw [← sum_su2u1_eq_doublet c]
    exact hsu2
  have hoddlen : ¬ Odd ((d.length : ℤ)) := by
    intro hlen
    have hsumOdd : Odd ((d.map (fun x => (x.1).su2u1Coeff * x.2)).sum) := by
      refine (odd_sum_iff_odd_length (l := d.map (fun x => (x.1).su2u1Coeff * x.2)) ?_).mp ?_
      · intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact odd_summands_su2u1 hp x hx
      · simpa using hlen
    have hoddZero : Odd (0 : ℤ) := by
      rwa [hsum_d] at hsumOdd
    rcases hoddZero with ⟨k, hk⟩
    omega
  rw [sum_witten_eq_doublet c]
  have hnot : ¬ Odd ((d.map (fun x => (x.1).wittenCoeff)).sum) := by
    intro h
    have hlenOdd : Odd (((d.map (fun x => (x.1).wittenCoeff)).length : ℤ)) := by
      refine (odd_sum_iff_odd_length (l := d.map (fun x => (x.1).wittenCoeff)) ?_).mpr h
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact odd_summands_witten c x hx
    exact hoddlen (by simpa using hlenOdd)
  exact Int.not_odd_iff_even.mp hnot

/-- 两项和为 0 ⟹ 互为相反数。 -/
lemma eq_neg_of_add_eq_zero {a b : ℤ} (h : a + b = 0) : b = -a := by
  omega

/-- 长度 ≤2 且和为 0 的整数列表：每个元素都有相反数在列（矢形配对，L5 用）。 -/
lemma mem_neg_of_sum_zero_length_le_two {l : List ℤ} (hlen : l.length ≤ 2) (hsum : l.sum = 0) :
    ∀ x ∈ l, -x ∈ l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil =>
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst x
      have ha : a = 0 := by simpa using hsum
      simp [ha]
    | cons b u =>
      have hu : u = [] := by
        apply List.length_eq_zero_iff.mp
        have hlen' : u.length + 2 ≤ 2 := by simpa using hlen
        omega
      subst u
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · have hsum' : x + b = 0 := by simpa using hsum
        have hb : b = -x := by omega
        simp [hb]
      · have hsum' : a + x = 0 := by simpa using hsum
        have hx' : a = -x := by omega
        simp [hx']

/-! ## 11. L3：多重数提取与五方程提取（T1a 的机器层） -/

/-- 六型基本表示枚举（提取用）。 -/
def repTypes : List RepType :=
  [RepType.c32, RepType.c32b, RepType.c31, RepType.c31b, RepType.c12, RepType.c11]

/-- 类型 t 的计数。 -/
def countOf (t : RepType) (c : Content) : ℤ := (c.filter (fun x => x.1 = t)).length

/-- 类型 t 的 n 求和。 -/
def nSumOf (t : RepType) (c : Content) : ℤ := ((c.filter (fun x => x.1 = t)).map (fun x => x.2)).sum

/-- 类型 t 的 n³ 求和。 -/
def nCubSumOf (t : RepType) (c : Content) : ℤ :=
  ((c.filter (fun x => x.1 = t)).map (fun x => x.2 ^ 3)).sum

/-- (t, n) ∈ c 的 t-槽 ⟺ n ∈ t-槽 n 值列表。 -/
lemma mem_pair_iff_mem_snd_filter {t : RepType} {c : Content} {n : ℤ} :
    (t, n) ∈ c.filter (fun x => x.1 = t) ↔
      n ∈ ((c.filter (fun x => x.1 = t)).map (fun x => x.2)) := by
  constructor
  · intro h
    exact List.mem_map.mpr ⟨(t, n), h, rfl⟩
  · intro h
    rcases List.mem_map.mp h with ⟨x, hx, hxs⟩
    rcases x with ⟨tx, nx⟩
    have hxt : tx = t := of_decide_eq_true (List.mem_filter.mp hx).2
    have hxs' : nx = n := by simpa using hxs
    simpa [hxt, hxs'] using hx

/-- (map (fun _ => 1)).sum = length（ℤ）。 -/
lemma sum_map_one_eq_length {l : List α} : (l.map (fun _ => (1 : ℤ))).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp
    ring

/-- 六型分解主定理：Σ_x w(type x)·g(n x) = Σ_t w t · Σ_{x : type t} g(n x)。 -/
lemma sum_map_eq_sum_types {c : Content} (w : RepType → ℤ) (g : ℤ → ℤ) :
    (c.map (fun x => w x.1 * g x.2)).sum =
      (repTypes.map
        (fun t => w t * ((c.filter (fun x => x.1 = t)).map (fun x => g x.2)).sum)).sum := by
  induction c with
  | nil => simp [repTypes]
  | cons a t ih =>
    rcases a with ⟨ta, na⟩
    cases ta with
    | c32 => simp [repTypes, ih]; ring
    | c32b => simp [repTypes, ih]; ring
    | c31 => simp [repTypes, ih]; ring
    | c31b => simp [repTypes, ih]; ring
    | c12 => simp [repTypes, ih]; ring
    | c11 => simp [repTypes, ih]; ring

/-- SU(3)³ 提取：2m32 − 2m32b − m31 + m31b = 0。 -/
lemma su3cubic_eq {c : Content} (h : (c.map (fun x => (x.1).su3cubicCoeff)).sum = 0) :
    2 * countOf RepType.c32 c - 2 * countOf RepType.c32b c
      - countOf RepType.c31 c + countOf RepType.c31b c = 0 := by
  have hdec := sum_map_eq_sum_types (c := c) (w := RepType.su3cubicCoeff) (g := fun _ => 1)
  have hdec' : (c.map (fun x => (x.1).su3cubicCoeff)).sum =
      (repTypes.map (fun t => RepType.su3cubicCoeff t * countOf t c)).sum := by
    simpa [countOf, sum_map_one_eq_length] using hdec
  calc
    2 * countOf RepType.c32 c - 2 * countOf RepType.c32b c - countOf RepType.c31 c
        + countOf RepType.c31b c
        = (repTypes.map (fun t => RepType.su3cubicCoeff t * countOf t c)).sum := by
      simp only [repTypes, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
        RepType.su3cubicCoeff]
      ring
    _ = (c.map (fun x => (x.1).su3cubicCoeff)).sum := by rw [hdec']
    _ = 0 := h

/-- SU(2)²U(1) 提取：3S32 + 3S32b + S12 = 0。 -/
lemma su2u1_eq {c : Content} (h : (c.map (fun x => (x.1).su2u1Coeff * x.2)).sum = 0) :
    3 * nSumOf RepType.c32 c + 3 * nSumOf RepType.c32b c + nSumOf RepType.c12 c = 0 := by
  have hdec := sum_map_eq_sum_types (c := c) (w := RepType.su2u1Coeff) (g := fun n => n)
  calc
    3 * nSumOf RepType.c32 c + 3 * nSumOf RepType.c32b c + nSumOf RepType.c12 c
        = (repTypes.map (fun t => RepType.su2u1Coeff t * nSumOf t c)).sum := by
      simp only [repTypes, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
        RepType.su2u1Coeff]
      ring
    _ = (c.map (fun x => (x.1).su2u1Coeff * x.2)).sum := by
      simpa [nSumOf] using hdec.symm
    _ = 0 := h

/-- SU(3)²U(1) 提取：2S32 + 2S32b − S31 − S31b = 0。 -/
lemma su3u1_eq {c : Content} (h : (c.map (fun x => (x.1).su3u1Coeff * x.2)).sum = 0) :
    2 * nSumOf RepType.c32 c + 2 * nSumOf RepType.c32b c
      - nSumOf RepType.c31 c - nSumOf RepType.c31b c = 0 := by
  have hdec := sum_map_eq_sum_types (c := c) (w := RepType.su3u1Coeff) (g := fun n => n)
  calc
    2 * nSumOf RepType.c32 c + 2 * nSumOf RepType.c32b c - nSumOf RepType.c31 c
        - nSumOf RepType.c31b c
        = (repTypes.map (fun t => RepType.su3u1Coeff t * nSumOf t c)).sum := by
      simp only [repTypes, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
        RepType.su3u1Coeff]
      ring
    _ = (c.map (fun x => (x.1).su3u1Coeff * x.2)).sum := by
      simpa [nSumOf] using hdec.symm
    _ = 0 := h

/-- U(1)-引力² 提取：6S32 + 6S32b + 2S12 − 3S31 − 3S31b − S11 = 0。 -/
lemma gravU1_eq {c : Content} (h : (c.map (fun x => (x.1).gravU1Coeff * x.2)).sum = 0) :
    6 * nSumOf RepType.c32 c + 6 * nSumOf RepType.c32b c + 2 * nSumOf RepType.c12 c
      - 3 * nSumOf RepType.c31 c - 3 * nSumOf RepType.c31b c - nSumOf RepType.c11 c = 0 := by
  have hdec := sum_map_eq_sum_types (c := c) (w := RepType.gravU1Coeff) (g := fun n => n)
  calc
    6 * nSumOf RepType.c32 c + 6 * nSumOf RepType.c32b c + 2 * nSumOf RepType.c12 c
        - 3 * nSumOf RepType.c31 c - 3 * nSumOf RepType.c31b c - nSumOf RepType.c11 c
        = (repTypes.map (fun t => RepType.gravU1Coeff t * nSumOf t c)).sum := by
      simp only [repTypes, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
        RepType.gravU1Coeff]
      ring
    _ = (c.map (fun x => (x.1).gravU1Coeff * x.2)).sum := by
      simpa [nSumOf] using hdec.symm
    _ = 0 := h

/-- U(1)³ 提取：6T32 + 6T32b + 2T12 − 3T31 − 3T31b − T11 = 0。 -/
lemma u1cCubic_eq {c : Content} (h : (c.map (fun x => (x.1).u1cCoeff * x.2 ^ 3)).sum = 0) :
    6 * nCubSumOf RepType.c32 c + 6 * nCubSumOf RepType.c32b c + 2 * nCubSumOf RepType.c12 c
      - 3 * nCubSumOf RepType.c31 c - 3 * nCubSumOf RepType.c31b c
      - nCubSumOf RepType.c11 c = 0 := by
  have hdec := sum_map_eq_sum_types (c := c) (w := RepType.u1cCoeff) (g := fun n => n ^ 3)
  calc
    6 * nCubSumOf RepType.c32 c + 6 * nCubSumOf RepType.c32b c + 2 * nCubSumOf RepType.c12 c
        - 3 * nCubSumOf RepType.c31 c - 3 * nCubSumOf RepType.c31b c
        - nCubSumOf RepType.c11 c
        = (repTypes.map (fun t => RepType.u1cCoeff t * nCubSumOf t c)).sum := by
      simp only [repTypes, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
        RepType.u1cCoeff]
      ring
    _ = (c.map (fun x => (x.1).u1cCoeff * x.2 ^ 3)).sum := by
      simpa [nCubSumOf] using hdec.symm
    _ = 0 := h

/-- P1：奇偶 + SU(2)²U(1) 全零 ⟹ 二重态类型计数和为偶（m32 + m32b + m12 偶）。 -/
lemma even_count_doublets_of_parity_su2u1 {c : Content} (hp : Content.parityOK c)
    (hsu2 : (c.map (fun x => (x.1).su2u1Coeff * x.2)).sum = 0) :
    Even (countOf RepType.c32 c + countOf RepType.c32b c + countOf RepType.c12 c) := by
  have hw := wittenOK_of_parity_su2u1 hp hsu2
  have hw' : Even ((repTypes.map (fun t => RepType.wittenCoeff t * countOf t c)).sum) := by
    unfold Content.wittenOK at hw
    have hdec := sum_map_eq_sum_types (c := c) (w := RepType.wittenCoeff) (g := fun _ => 1)
    have hdec' : (c.map (fun x => (x.1).wittenCoeff)).sum =
        (repTypes.map (fun t => RepType.wittenCoeff t * countOf t c)).sum := by
      simpa [countOf, sum_map_one_eq_length] using hdec
    rwa [hdec'] at hw
  rcases hw' with ⟨k, hk⟩
  simp only [repTypes, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
    RepType.wittenCoeff] at hk
  unfold Even
  refine ⟨k - (countOf RepType.c32 c + countOf RepType.c32b c), ?_⟩
  omega

/-- 含二重态 ⟹ 二重态类型计数和 ≥ 1。 -/
lemma count_doublet_pos_of_hasDoublet {c : Content} (hd : Content.hasDoublet c) :
    1 ≤ countOf RepType.c32 c + countOf RepType.c32b c + countOf RepType.c12 c := by
  unfold Content.hasDoublet at hd
  rcases hd with ⟨x, hx, hdx⟩
  cases hx1 : x.1 with
  | c32 =>
    have hxf : x ∈ c.filter (fun y => y.1 = RepType.c32) :=
      List.mem_filter.mpr ⟨hx, by simpa using hx1⟩
    have hlen : 0 < (c.filter (fun y => y.1 = RepType.c32)).length := by
      rw [List.length_pos_iff]
      exact List.ne_nil_of_mem hxf
    unfold countOf
    omega
  | c32b =>
    have hxf : x ∈ c.filter (fun y => y.1 = RepType.c32b) :=
      List.mem_filter.mpr ⟨hx, by simpa using hx1⟩
    have hlen : 0 < (c.filter (fun y => y.1 = RepType.c32b)).length := by
      rw [List.length_pos_iff]
      exact List.ne_nil_of_mem hxf
    unfold countOf
    omega
  | c12 =>
    have hxf : x ∈ c.filter (fun y => y.1 = RepType.c12) :=
      List.mem_filter.mpr ⟨hx, by simpa using hx1⟩
    have hlen : 0 < (c.filter (fun y => y.1 = RepType.c12)).length := by
      rw [List.length_pos_iff]
      exact List.ne_nil_of_mem hxf
    unfold countOf
    omega
  | c31 => rw [hx1] at hdx; cases hdx
  | c31b => rw [hx1] at hdx; cases hdx
  | c11 => rw [hx1] at hdx; cases hdx

/-- dim 的 ℤ 形式分解：dim = Σ (dim x.1)。 -/
lemma dim_eq_zsum {c : Content} :
    (Content.dim c : ℤ) = (c.map (fun x => ((x.1).dim : ℤ))).sum := by
  unfold Content.dim
  induction c with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- dim 的计数分解（ℤ）。 -/
lemma dim_eq_counts {c : Content} :
    (Content.dim c : ℤ) = (repTypes.map (fun t => (t.dim : ℤ) * countOf t c)).sum := by
  rw [dim_eq_zsum]
  have hdec := sum_map_eq_sum_types (c := c) (w := fun t => (t.dim : ℤ)) (g := fun _ => 1)
  have hdec' : (c.map (fun x => ((x.1).dim : ℤ))).sum =
      (repTypes.map (fun t => (t.dim : ℤ) * countOf t c)).sum := by
    simpa [countOf, sum_map_one_eq_length] using hdec
  exact hdec'

/-! ## 12. L3–L5：槽提取机器 + 手征排除 + 结构 case 分析（T1 主定理） -/

/-- 类型 t 的 n 值槽（按出现顺序）。 -/
def slotVals (t : RepType) (c : Content) : List ℤ :=
  ((c.filter (fun x => x.1 = t)).map (fun x => x.2))

/-- 类型 t 的计数（ℕ 版）。 -/
def countOfNat (t : RepType) (c : Content) : ℕ := (c.filter (fun x => x.1 = t)).length

/-- countOf 与 countOfNat 的关系（rfl）。 -/
lemma countOf_eq_countOfNat (t : RepType) (c : Content) : countOf t c = countOfNat t c := rfl

/-- countOf = n ⟹ countOfNat = n（cast 桥，ℕ 结论）。 -/
lemma countOfNat_eq_of_countOf (t : RepType) (c : Content) (n : ℕ) (h : countOf t c = n) :
    countOfNat t c = n := by
  exact_mod_cast (countOf_eq_countOfNat t c ▸ h)

/-- 计数非负。 -/
lemma countOf_nonneg (t : RepType) (c : Content) : 0 ≤ countOf t c := by
  unfold countOf
  exact_mod_cast Nat.zero_le _

/-- 多重数 ≤2 ⟹ 计数 ≤2。 -/
lemma countOf_le_two_of_multiplicityLE2 {c : Content} (hm : multiplicityLE2 c) (t : RepType) :
    countOf t c ≤ 2 := by
  unfold countOf
  exact_mod_cast (hm t)

/-- 槽长度 = 计数。 -/
lemma slotVals_length (t : RepType) (c : Content) : (slotVals t c).length = countOfNat t c := by
  unfold slotVals countOfNat
  simp

/-- 计数 0 ⟹ 槽空。 -/
lemma slotVals_eq_nil_of_count_zero {t : RepType} {c : Content} (h : countOfNat t c = 0) :
    slotVals t c = [] := by
  unfold slotVals
  have hnil : c.filter (fun x => x.1 = t) = [] := List.length_eq_zero_iff.mp h
  simp [hnil]

/-- 计数 1 ⟹ 槽 = 单元素。 -/
lemma slotVals_eq_singleton_of_count_one {t : RepType} {c : Content} (h : countOfNat t c = 1) :
    ∃ n : ℤ, slotVals t c = [n] := by
  unfold slotVals
  have hlen : (c.filter (fun x => x.1 = t)).length = 1 := h
  rcases List.length_eq_one_iff.mp hlen with ⟨a, ha⟩
  rcases a with ⟨ta, na⟩
  exact ⟨na, by simp [ha]⟩

/-- 计数 2 ⟹ 槽 = 两元素。 -/
lemma slotVals_eq_two_of_count_two {t : RepType} {c : Content} (h : countOfNat t c = 2) :
    ∃ x y : ℤ, slotVals t c = [x, y] := by
  have hlen : (c.filter (fun x => x.1 = t)).length = 2 := by
    unfold countOfNat at h
    exact h
  rcases List.length_eq_two.mp hlen with ⟨a, b, hab⟩
  rcases a with ⟨ta, na⟩
  rcases b with ⟨tb, nb⟩
  exact ⟨na, nb, by
    unfold slotVals
    simp [hab]⟩

/-- nSumOf = 槽求和（rfl）。 -/
lemma nSumOf_eq_slot_sum (t : RepType) (c : Content) : nSumOf t c = (slotVals t c).sum := rfl

/-- nCubSumOf = 槽立方求和（经 List.map_map）。 -/
lemma nCubSumOf_eq_slot_sum (t : RepType) (c : Content) :
    nCubSumOf t c = ((slotVals t c).map (fun n => n ^ 3)).sum := by
  unfold nCubSumOf slotVals
  rw [List.map_map]
  rfl

/-- 槽成员 ⟹ (t, n) ∈ c。 -/
lemma mem_of_mem_slotVals {t : RepType} {c : Content} {n : ℤ} (h : n ∈ slotVals t c) :
    (t, n) ∈ c := by
  have hf : (t, n) ∈ c.filter (fun x => x.1 = t) := mem_pair_iff_mem_snd_filter.mpr h
  exact (List.mem_filter.mp hf).1

/-- 计数 0 ⟹ 该型无元素。 -/
lemma not_mem_of_count_zero {t : RepType} {c : Content} {n : ℤ} (h : countOfNat t c = 0) :
    ¬ (t, n) ∈ c := by
  intro hm
  have hf : (t, n) ∈ c.filter (fun x => x.1 = t) := List.mem_filter.mpr ⟨hm, by simp⟩
  have hnil : c.filter (fun x => x.1 = t) = [] := List.length_eq_zero_iff.mp h
  rw [hnil] at hf
  exact List.not_mem_nil hf

/-- 计数 ≤2 且槽和 = 0 ⟹ 每个 (t, n) 都有 (t, −n) 配对（矢形排除的通用弹药）。 -/
lemma pair_neg_of_count_le_two_sum_zero {t : RepType} {c : Content}
    (hcount : countOfNat t c ≤ 2) (hsum : nSumOf t c = 0) :
    ∀ n : ℤ, (t, n) ∈ c → (t, -n) ∈ c := by
  intro n hn
  have hlen : (slotVals t c).length ≤ 2 := by
    rw [slotVals_length]
    exact hcount
  have hsum' : (slotVals t c).sum = 0 := by
    rw [← nSumOf_eq_slot_sum]
    exact hsum
  have hmem : n ∈ slotVals t c :=
    mem_pair_iff_mem_snd_filter.mp (List.mem_filter.mpr ⟨hn, by simp⟩)
  have hneg := mem_neg_of_sum_zero_length_le_two (l := slotVals t c) hlen hsum' n hmem
  exact mem_of_mem_slotVals hneg

/-! ### L5a：无 (3,2)/(3̄,2)、无 (3,1)/(3̄,1)、(1,2)×2 ⟹ 矢形 -/

lemma vectorLike_of_zero_doublets {c : Content} (hm : multiplicityLE2 c)
    (hm32 : countOfNat RepType.c32 c = 0) (hm32b : countOfNat RepType.c32b c = 0)
    (hm31 : countOfNat RepType.c31 c = 0) (hm31b : countOfNat RepType.c31b c = 0)
    (hm12 : countOfNat RepType.c12 c = 2)
    (han : Content.anomalyFree c) :
    Content.vectorLike c := by
  unfold Content.vectorLike
  intro x hx
  rcases x with ⟨t, n⟩
  cases t with
  | c32 => exact False.elim (not_mem_of_count_zero hm32 hx)
  | c32b => exact False.elim (not_mem_of_count_zero hm32b hx)
  | c31 => exact False.elim (not_mem_of_count_zero hm31 hx)
  | c31b => exact False.elim (not_mem_of_count_zero hm31b hx)
  | c12 =>
      have hS32 : nSumOf RepType.c32 c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm32]
        rfl
      have hS32b : nSumOf RepType.c32b c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm32b]
        rfl
      have hS12 : nSumOf RepType.c12 c = 0 := by
        have h := su2u1_eq (han.2.1)
        simpa [hS32, hS32b] using h
      have hpair := pair_neg_of_count_le_two_sum_zero (t := RepType.c12)
        (by omega) hS12 n hx
      simpa [RepType.conj] using hpair
  | c11 =>
      have hS32 : nSumOf RepType.c32 c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm32]
        rfl
      have hS32b : nSumOf RepType.c32b c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm32b]
        rfl
      have hS31 : nSumOf RepType.c31 c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm31]
        rfl
      have hS31b : nSumOf RepType.c31b c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm31b]
        rfl
      have hS12 : nSumOf RepType.c12 c = 0 := by
        have h := su2u1_eq (han.2.1)
        simpa [hS32, hS32b] using h
      have hS11 : nSumOf RepType.c11 c = 0 := by
        have h := gravU1_eq (han.2.2.2.1)
        simpa [hS32, hS32b, hS12, hS31, hS31b] using h
      have hpair := pair_neg_of_count_le_two_sum_zero (t := RepType.c11) (hm RepType.c11)
        hS11 n hx
      simpa [RepType.conj] using hpair

/-! ### L5b：无 (3,2)/(3̄,2)、(3,1)×1 + (3̄,1)×1、(1,2)×2 ⟹ 矢形 -/

lemma vectorLike_of_zero_doublets_singlet_pair {c : Content} (hm : multiplicityLE2 c)
    (hm32 : countOfNat RepType.c32 c = 0) (hm32b : countOfNat RepType.c32b c = 0)
    (hm31 : countOfNat RepType.c31 c = 1) (hm31b : countOfNat RepType.c31b c = 1)
    (hm12 : countOfNat RepType.c12 c = 2)
    (han : Content.anomalyFree c) :
    Content.vectorLike c := by
  unfold Content.vectorLike
  intro x hx
  rcases x with ⟨t, n⟩
  cases t with
  | c32 => exact False.elim (not_mem_of_count_zero hm32 hx)
  | c32b => exact False.elim (not_mem_of_count_zero hm32b hx)
  | c31 =>
      rcases slotVals_eq_singleton_of_count_one hm31 with ⟨n31, hs31⟩
      rcases slotVals_eq_singleton_of_count_one hm31b with ⟨n31b, hs31b⟩
      have hS32 : nSumOf RepType.c32 c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm32]
        rfl
      have hS32b : nSumOf RepType.c32b c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm32b]
        rfl
      have hS31 : nSumOf RepType.c31 c = n31 := by
        rw [nSumOf_eq_slot_sum, hs31]
        simp
      have hS31b : nSumOf RepType.c31b c = n31b := by
        rw [nSumOf_eq_slot_sum, hs31b]
        simp
      have hsum : n31 + n31b = 0 := by
        have h := su3u1_eq (han.2.2.1)
        have h' : -(n31) - n31b = 0 := by simpa [hS32, hS32b, hS31, hS31b] using h
        omega
      have hnm : n = n31 := by
        have : n ∈ slotVals RepType.c31 c :=
          mem_pair_iff_mem_snd_filter.mp (List.mem_filter.mpr ⟨hx, by simp⟩)
        rw [hs31] at this
        simpa using this
      have hn31bm : n31b = -n := by omega
      have hmem : (RepType.c31b, -n) ∈ c := by
        have : n31b ∈ slotVals RepType.c31b c := by
          rw [hs31b]
          simp
        have hf := mem_pair_iff_mem_snd_filter.mpr this
        have hc := (List.mem_filter.mp hf).1
        simpa [hn31bm] using hc
      simpa [RepType.conj] using hmem
  | c31b =>
      rcases slotVals_eq_singleton_of_count_one hm31 with ⟨n31, hs31⟩
      rcases slotVals_eq_singleton_of_count_one hm31b with ⟨n31b, hs31b⟩
      have hS32 : nSumOf RepType.c32 c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm32]
        rfl
      have hS32b : nSumOf RepType.c32b c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm32b]
        rfl
      have hS31 : nSumOf RepType.c31 c = n31 := by
        rw [nSumOf_eq_slot_sum, hs31]
        simp
      have hS31b : nSumOf RepType.c31b c = n31b := by
        rw [nSumOf_eq_slot_sum, hs31b]
        simp
      have hsum : n31 + n31b = 0 := by
        have h := su3u1_eq (han.2.2.1)
        have h' : -(n31) - n31b = 0 := by simpa [hS32, hS32b, hS31, hS31b] using h
        omega
      have hnm : n = n31b := by
        have : n ∈ slotVals RepType.c31b c :=
          mem_pair_iff_mem_snd_filter.mp (List.mem_filter.mpr ⟨hx, by simp⟩)
        rw [hs31b] at this
        simpa using this
      have hn31m : n31 = -n := by omega
      have hmem : (RepType.c31, -n) ∈ c := by
        have : n31 ∈ slotVals RepType.c31 c := by
          rw [hs31]
          simp
        have hf := mem_pair_iff_mem_snd_filter.mpr this
        have hc := (List.mem_filter.mp hf).1
        simpa [hn31m] using hc
      simpa [RepType.conj] using hmem
  | c12 =>
      have hS32 : nSumOf RepType.c32 c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm32]
        rfl
      have hS32b : nSumOf RepType.c32b c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm32b]
        rfl
      have hS12 : nSumOf RepType.c12 c = 0 := by
        have h := su2u1_eq (han.2.1)
        simpa [hS32, hS32b] using h
      have hpair := pair_neg_of_count_le_two_sum_zero (t := RepType.c12)
        (by omega) hS12 n hx
      simpa [RepType.conj] using hpair
  | c11 =>
      have hS32 : nSumOf RepType.c32 c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm32]
        rfl
      have hS32b : nSumOf RepType.c32b c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm32b]
        rfl
      have hS31sum : nSumOf RepType.c31 c + nSumOf RepType.c31b c = 0 := by
        have h := su3u1_eq (han.2.2.1)
        have h' : -nSumOf RepType.c31 c - nSumOf RepType.c31b c = 0 := by
          simpa [hS32, hS32b] using h
        omega
      have hS12 : nSumOf RepType.c12 c = 0 := by
        have h := su2u1_eq (han.2.1)
        simpa [hS32, hS32b] using h
      have hS11 : nSumOf RepType.c11 c = 0 := by
        have h := gravU1_eq (han.2.2.2.1)
        have h' : -3 * nSumOf RepType.c31 c - 3 * nSumOf RepType.c31b c
            - nSumOf RepType.c11 c = 0 := by
          simpa [hS32, hS32b, hS12] using h
        omega
      have hpair := pair_neg_of_count_le_two_sum_zero (t := RepType.c11) (hm RepType.c11)
        hS11 n hx
      simpa [RepType.conj] using hpair

/-! ### L5c：(3,2)×1 + (3̄,2)×1、无 (3,1)/(3̄,1)/(1,2) ⟹ 矢形 -/

lemma vectorLike_of_two_32_doublets {c : Content} (hm : multiplicityLE2 c)
    (hm32 : countOfNat RepType.c32 c = 1) (hm32b : countOfNat RepType.c32b c = 1)
    (hm31 : countOfNat RepType.c31 c = 0) (hm31b : countOfNat RepType.c31b c = 0)
    (hm12 : countOfNat RepType.c12 c = 0)
    (han : Content.anomalyFree c) :
    Content.vectorLike c := by
  unfold Content.vectorLike
  intro x hx
  rcases x with ⟨t, n⟩
  cases t with
  | c32 =>
      rcases slotVals_eq_singleton_of_count_one hm32 with ⟨n32, hs32⟩
      rcases slotVals_eq_singleton_of_count_one hm32b with ⟨n32b, hs32b⟩
      have hS32 : nSumOf RepType.c32 c = n32 := by
        rw [nSumOf_eq_slot_sum, hs32]
        simp
      have hS32b : nSumOf RepType.c32b c = n32b := by
        rw [nSumOf_eq_slot_sum, hs32b]
        simp
      have hS12 : nSumOf RepType.c12 c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm12]
        rfl
      have hsum : n32 + n32b = 0 := by
        have h := su2u1_eq (han.2.1)
        have h' : 3 * n32 + 3 * n32b = 0 := by simpa [hS32, hS32b, hS12] using h
        omega
      have hnm : n = n32 := by
        have : n ∈ slotVals RepType.c32 c :=
          mem_pair_iff_mem_snd_filter.mp (List.mem_filter.mpr ⟨hx, by simp⟩)
        rw [hs32] at this
        simpa using this
      have hn32bm : n32b = -n := by omega
      have hmem : (RepType.c32b, -n) ∈ c := by
        have : n32b ∈ slotVals RepType.c32b c := by
          rw [hs32b]
          simp
        have hf := mem_pair_iff_mem_snd_filter.mpr this
        have hc := (List.mem_filter.mp hf).1
        simpa [hn32bm] using hc
      simpa [RepType.conj] using hmem
  | c32b =>
      rcases slotVals_eq_singleton_of_count_one hm32 with ⟨n32, hs32⟩
      rcases slotVals_eq_singleton_of_count_one hm32b with ⟨n32b, hs32b⟩
      have hS32 : nSumOf RepType.c32 c = n32 := by
        rw [nSumOf_eq_slot_sum, hs32]
        simp
      have hS32b : nSumOf RepType.c32b c = n32b := by
        rw [nSumOf_eq_slot_sum, hs32b]
        simp
      have hS12 : nSumOf RepType.c12 c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm12]
        rfl
      have hsum : n32 + n32b = 0 := by
        have h := su2u1_eq (han.2.1)
        have h' : 3 * n32 + 3 * n32b = 0 := by simpa [hS32, hS32b, hS12] using h
        omega
      have hnm : n = n32b := by
        have : n ∈ slotVals RepType.c32b c :=
          mem_pair_iff_mem_snd_filter.mp (List.mem_filter.mpr ⟨hx, by simp⟩)
        rw [hs32b] at this
        simpa using this
      have hn32m : n32 = -n := by omega
      have hmem : (RepType.c32, -n) ∈ c := by
        have : n32 ∈ slotVals RepType.c32 c := by
          rw [hs32]
          simp
        have hf := mem_pair_iff_mem_snd_filter.mpr this
        have hc := (List.mem_filter.mp hf).1
        simpa [hn32m] using hc
      simpa [RepType.conj] using hmem
  | c31 => exact False.elim (not_mem_of_count_zero hm31 hx)
  | c31b => exact False.elim (not_mem_of_count_zero hm31b hx)
  | c12 => exact False.elim (not_mem_of_count_zero hm12 hx)
  | c11 =>
      rcases slotVals_eq_singleton_of_count_one hm32 with ⟨n32, hs32⟩
      rcases slotVals_eq_singleton_of_count_one hm32b with ⟨n32b, hs32b⟩
      have hS32 : nSumOf RepType.c32 c = n32 := by
        rw [nSumOf_eq_slot_sum, hs32]
        simp
      have hS32b : nSumOf RepType.c32b c = n32b := by
        rw [nSumOf_eq_slot_sum, hs32b]
        simp
      have hS12 : nSumOf RepType.c12 c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm12]
        rfl
      have hS31 : nSumOf RepType.c31 c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm31]
        rfl
      have hS31b : nSumOf RepType.c31b c = 0 := by
        rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm31b]
        rfl
      have hsum : n32 + n32b = 0 := by
        have h := su2u1_eq (han.2.1)
        have h' : 3 * n32 + 3 * n32b = 0 := by simpa [hS32, hS32b, hS12] using h
        omega
      have hS11 : nSumOf RepType.c11 c = 0 := by
        have h := gravU1_eq (han.2.2.2.1)
        have h' : 6 * n32 + 6 * n32b - nSumOf RepType.c11 c = 0 := by
          simpa [hS32, hS32b, hS12, hS31, hS31b] using h
        omega
      have hpair := pair_neg_of_count_le_two_sum_zero (t := RepType.c11) (hm RepType.c11)
        hS11 n hx
      simpa [RepType.conj] using hpair

/-! ### L3：结构确定（多重数 ≤2 + 奇偶 + 五方程 + 手征 + 含二重态 + dim ≤ 15） -/

/-- 结构确定主引理：dim ≤ 15 下，(m32,m32b,m31,m31b,m12) = (1,0,2,0,1) 或 (0,1,0,2,1)。 -/
lemma structure_of_dim_le_fifteen {c : Content} (hm : multiplicityLE2 c) (hp : Content.parityOK c)
    (han : Content.anomalyFree c) (hch : Content.isChiral c) (hdb : Content.hasDoublet c)
    (hdim : Content.dim c ≤ 15) :
    (countOf RepType.c32 c = 1 ∧ countOf RepType.c32b c = 0 ∧ countOf RepType.c31 c = 2 ∧
      countOf RepType.c31b c = 0 ∧ countOf RepType.c12 c = 1) ∨
    (countOf RepType.c32 c = 0 ∧ countOf RepType.c32b c = 1 ∧ countOf RepType.c31 c = 0 ∧
      countOf RepType.c31b c = 2 ∧ countOf RepType.c12 c = 1) := by
  let m32 := countOf RepType.c32 c
  let m32b := countOf RepType.c32b c
  let m31 := countOf RepType.c31 c
  let m31b := countOf RepType.c31b c
  let m12 := countOf RepType.c12 c
  let m11 := countOf RepType.c11 c
  have hm32ge : 0 ≤ m32 := by dsimp [m32]; exact countOf_nonneg RepType.c32 c
  have hm32bge : 0 ≤ m32b := by dsimp [m32b]; exact countOf_nonneg RepType.c32b c
  have hm31ge : 0 ≤ m31 := by dsimp [m31]; exact countOf_nonneg RepType.c31 c
  have hm31bge : 0 ≤ m31b := by dsimp [m31b]; exact countOf_nonneg RepType.c31b c
  have hm12ge : 0 ≤ m12 := by dsimp [m12]; exact countOf_nonneg RepType.c12 c
  have hm11ge : 0 ≤ m11 := by dsimp [m11]; exact countOf_nonneg RepType.c11 c
  have hm32le : m32 ≤ 2 := by dsimp [m32]; exact countOf_le_two_of_multiplicityLE2 hm RepType.c32
  have hm32ble : m32b ≤ 2 := by
    dsimp [m32b]
    exact countOf_le_two_of_multiplicityLE2 hm RepType.c32b
  have hm31le : m31 ≤ 2 := by dsimp [m31]; exact countOf_le_two_of_multiplicityLE2 hm RepType.c31
  have hm31ble : m31b ≤ 2 := by
    dsimp [m31b]
    exact countOf_le_two_of_multiplicityLE2 hm RepType.c31b
  have hm12le : m12 ≤ 2 := by dsimp [m12]; exact countOf_le_two_of_multiplicityLE2 hm RepType.c12
  have hsu3 := su3cubic_eq (han.1)
  have hsu3' : 2 * m32 - 2 * m32b - m31 + m31b = 0 := by
    simpa [m32, m32b, m31, m31b] using hsu3
  have hp1 := even_count_doublets_of_parity_su2u1 hp (han.2.1)
  have hp1' : Even (m32 + m32b + m12) := by simpa [m32, m32b, m12] using hp1
  rcases hp1' with ⟨k, hk⟩
  have hdbl := count_doublet_pos_of_hasDoublet hdb
  have hdbl' : 1 ≤ m32 + m32b + m12 := by simpa [m32, m32b, m12] using hdbl
  have hdimZ : (Content.dim c : ℤ) ≤ 15 := by exact_mod_cast hdim
  have hdimc := dim_eq_counts (c := c)
  have hdim' : 6 * m32 + 6 * m32b + 3 * m31 + 3 * m31b + 2 * m12 + m11 ≤ 15 := by
    rw [hdimc] at hdimZ
    simp only [repTypes, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      RepType.dim, add_zero] at hdimZ
    have hdimZ' : 6 * countOf RepType.c32 c + 6 * countOf RepType.c32b c
        + 3 * countOf RepType.c31 c + 3 * countOf RepType.c31b c
        + 2 * countOf RepType.c12 c + countOf RepType.c11 c ≤ 15 := by
      omega
    simpa [m32, m32b, m31, m31b, m12, m11] using hdimZ'
  have hsum32le : m32 + m32b ≤ 2 := by omega
  have hcases : m32 + m32b = 0 ∨ m32 + m32b = 1 ∨ m32 + m32b = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hm32z : m32 = 0 := by omega
    have hm32bz : m32b = 0 := by omega
    have hm12e : m12 = 2 := by omega
    have hm31eq : m31 = m31b := by omega
    have hm31le' : m31 ≤ 1 := by omega
    have hcases31 : m31 = 0 ∨ m31 = 1 := by omega
    rcases hcases31 with hm31z | hm31o
    · have hm31bz : m31b = 0 := by omega
      have hv := vectorLike_of_zero_doublets hm
        (countOfNat_eq_of_countOf RepType.c32 c 0 (by simpa [m32] using hm32z))
        (countOfNat_eq_of_countOf RepType.c32b c 0 (by simpa [m32b] using hm32bz))
        (countOfNat_eq_of_countOf RepType.c31 c 0 (by simpa [m31] using hm31z))
        (countOfNat_eq_of_countOf RepType.c31b c 0 (by simpa [m31b] using hm31bz))
        (countOfNat_eq_of_countOf RepType.c12 c 2 (by simpa [m12] using hm12e)) han
      unfold Content.isChiral at hch
      exact False.elim (hch hv)
    · have hm31bo : m31b = 1 := by omega
      have hv := vectorLike_of_zero_doublets_singlet_pair hm
        (countOfNat_eq_of_countOf RepType.c32 c 0 (by simpa [m32] using hm32z))
        (countOfNat_eq_of_countOf RepType.c32b c 0 (by simpa [m32b] using hm32bz))
        (countOfNat_eq_of_countOf RepType.c31 c 1 (by simpa [m31] using hm31o))
        (countOfNat_eq_of_countOf RepType.c31b c 1 (by simpa [m31b] using hm31bo))
        (countOfNat_eq_of_countOf RepType.c12 c 2 (by simpa [m12] using hm12e)) han
      unfold Content.isChiral at hch
      exact False.elim (hch hv)
  · have hcases10 : (m32 = 1 ∧ m32b = 0) ∨ (m32 = 0 ∧ m32b = 1) := by omega
    rcases hcases10 with h10 | h01
    · left
      have hm31v : m31 = 2 := by omega
      have hm31bv : m31b = 0 := by omega
      have hm12v : m12 = 1 := by omega
      simpa [m32, m32b, m31, m31b, m12] using ⟨h10.1, h10.2, hm31v, hm31bv, hm12v⟩
    · right
      have hm31v : m31 = 0 := by omega
      have hm31bv : m31b = 2 := by omega
      have hm12v : m12 = 1 := by omega
      simpa [m32, m32b, m31, m31b, m12] using ⟨h01.1, h01.2, hm31v, hm31bv, hm12v⟩
  · have hcases2 : (m32 = 2 ∧ m32b = 0) ∨ (m32 = 0 ∧ m32b = 2) ∨ (m32 = 1 ∧ m32b = 1) :=
      by omega
    rcases hcases2 with h20 | h02 | h11
    · omega
    · omega
    · have hm31z : m31 = 0 := by omega
      have hm31bz : m31b = 0 := by omega
      have hm12z : m12 = 0 := by omega
      have hv := vectorLike_of_two_32_doublets hm
        (countOfNat_eq_of_countOf RepType.c32 c 1 (by simpa [m32] using h11.1))
        (countOfNat_eq_of_countOf RepType.c32b c 1 (by simpa [m32b] using h11.2))
        (countOfNat_eq_of_countOf RepType.c31 c 0 (by simpa [m31] using hm31z))
        (countOfNat_eq_of_countOf RepType.c31b c 0 (by simpa [m31b] using hm31bz))
        (countOfNat_eq_of_countOf RepType.c12 c 0 (by simpa [m12] using hm12z)) han
      unfold Content.isChiral at hch
      exact False.elim (hch hv)

/-! ### T1：dim ≥ 15（主定理）与 dim = 15 形状 -/

/-- 左分支（m32=1,m32b=0,m31=2,m31b=0,m12=1）且无 (1,1)：方程逼 n32 = 0，与奇偶矛盾。 -/
lemma left_branch_no_singlet_contradicts {c : Content} (hp : Content.parityOK c)
    (han : Content.anomalyFree c)
    (hm32 : countOfNat RepType.c32 c = 1) (hm32b : countOfNat RepType.c32b c = 0)
    (_hm31 : countOfNat RepType.c31 c = 2) (hm31b : countOfNat RepType.c31b c = 0)
    (hm12 : countOfNat RepType.c12 c = 1) (hm11 : countOfNat RepType.c11 c = 0) :
    False := by
  rcases slotVals_eq_singleton_of_count_one hm32 with ⟨n32, hs32⟩
  rcases slotVals_eq_singleton_of_count_one hm12 with ⟨n12, hs12⟩
  have hS32 : nSumOf RepType.c32 c = n32 := by
    rw [nSumOf_eq_slot_sum, hs32]
    simp
  have hS32b : nSumOf RepType.c32b c = 0 := by
    rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm32b]
    rfl
  have hS31b : nSumOf RepType.c31b c = 0 := by
    rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm31b]
    rfl
  have hS11 : nSumOf RepType.c11 c = 0 := by
    rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm11]
    rfl
  have hS12 : nSumOf RepType.c12 c = n12 := by
    rw [nSumOf_eq_slot_sum, hs12]
    simp
  have hsu2 : 3 * n32 + n12 = 0 := by
    have h := su2u1_eq (han.2.1)
    simpa [hS32, hS32b, hS12] using h
  have hn12 : n12 = -3 * n32 := by omega
  have hsu3 : 2 * n32 - nSumOf RepType.c31 c = 0 := by
    have h := su3u1_eq (han.2.2.1)
    simpa [hS32, hS32b, hS31b] using h
  have hgr : 6 * n32 + 2 * n12 - 3 * nSumOf RepType.c31 c = 0 := by
    have h := gravU1_eq (han.2.2.2.1)
    simpa [hS32, hS32b, hS12, hS31b, hS11] using h
  have hn32z : n32 = 0 := by omega
  have hodd : Odd n32 := by
    have hm : (RepType.c32, n32) ∈ c := mem_of_mem_slotVals (by rw [hs32]; simp)
    unfold Content.parityOK at hp
    have hpar := hp (RepType.c32, n32) hm
    simpa [RepType.isDoublet] using hpar
  rcases hodd with ⟨ko, hko⟩
  omega

/-- 右分支（m32=0,m32b=1,m31=0,m31b=2,m12=1）且无 (1,1)：方程逼 n32b = 0，与奇偶矛盾。 -/
lemma right_branch_no_singlet_contradicts {c : Content} (hp : Content.parityOK c)
    (han : Content.anomalyFree c)
    (hm32 : countOfNat RepType.c32 c = 0) (hm32b : countOfNat RepType.c32b c = 1)
    (hm31 : countOfNat RepType.c31 c = 0) (_hm31b : countOfNat RepType.c31b c = 2)
    (hm12 : countOfNat RepType.c12 c = 1) (hm11 : countOfNat RepType.c11 c = 0) :
    False := by
  rcases slotVals_eq_singleton_of_count_one hm32b with ⟨n32b, hs32b⟩
  rcases slotVals_eq_singleton_of_count_one hm12 with ⟨n12, hs12⟩
  have hS32 : nSumOf RepType.c32 c = 0 := by
    rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm32]
    rfl
  have hS32b : nSumOf RepType.c32b c = n32b := by
    rw [nSumOf_eq_slot_sum, hs32b]
    simp
  have hS31 : nSumOf RepType.c31 c = 0 := by
    rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm31]
    rfl
  have hS11 : nSumOf RepType.c11 c = 0 := by
    rw [nSumOf_eq_slot_sum, slotVals_eq_nil_of_count_zero hm11]
    rfl
  have hS12 : nSumOf RepType.c12 c = n12 := by
    rw [nSumOf_eq_slot_sum, hs12]
    simp
  have hsu2 : 3 * n32b + n12 = 0 := by
    have h := su2u1_eq (han.2.1)
    simpa [hS32, hS32b, hS12] using h
  have hn12 : n12 = -3 * n32b := by omega
  have hsu3 : 2 * n32b - nSumOf RepType.c31b c = 0 := by
    have h := su3u1_eq (han.2.2.1)
    simpa [hS32, hS32b, hS31] using h
  have hgr : 6 * n32b + 2 * n12 - 3 * nSumOf RepType.c31b c = 0 := by
    have h := gravU1_eq (han.2.2.2.1)
    simpa [hS32, hS32b, hS12, hS31, hS11] using h
  have hn32bz : n32b = 0 := by omega
  have hodd : Odd n32b := by
    have hm : (RepType.c32b, n32b) ∈ c := mem_of_mem_slotVals (by rw [hs32b]; simp)
    unfold Content.parityOK at hp
    have hpar := hp (RepType.c32b, n32b) hm
    simpa [RepType.isDoublet] using hpar
  rcases hodd with ⟨ko, hko⟩
  omega

/-- T1 主定理：多重数 ≤2 + 奇偶 + 五方程 + 手征 + 含二重态 ⟹ dim ≥ 15。 -/
theorem content_dim_ge_fifteen {c : Content} (hm : multiplicityLE2 c) (hp : Content.parityOK c)
    (han : Content.anomalyFree c) (hch : Content.isChiral c) (hdb : Content.hasDoublet c) :
    15 ≤ Content.dim c := by
  by_contra hnot
  have hle15 : Content.dim c ≤ 15 := by omega
  have hle14z : (Content.dim c : ℤ) ≤ 14 := by omega
  rcases structure_of_dim_le_fifteen hm hp han hch hdb hle15 with hL | hR
  · have hm11 : countOfNat RepType.c11 c = 0 := by
      have hdimc := dim_eq_counts (c := c)
      have h14 : 6 * countOf RepType.c32 c + 6 * countOf RepType.c32b c
          + 3 * countOf RepType.c31 c + 3 * countOf RepType.c31b c
          + 2 * countOf RepType.c12 c + countOf RepType.c11 c ≤ 14 := by
        rw [hdimc] at hle14z
        simp only [repTypes, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
          RepType.dim, add_zero] at hle14z
        omega
      have hm11z : countOf RepType.c11 c = 0 := by
        have hge : 0 ≤ countOf RepType.c11 c := countOf_nonneg RepType.c11 c
        omega
      exact countOfNat_eq_of_countOf RepType.c11 c 0 hm11z
    exact left_branch_no_singlet_contradicts hp han (countOfNat_eq_of_countOf RepType.c32 c 1 hL.1)
      (countOfNat_eq_of_countOf RepType.c32b c 0 hL.2.1)
      (countOfNat_eq_of_countOf RepType.c31 c 2 hL.2.2.1)
      (countOfNat_eq_of_countOf RepType.c31b c 0 hL.2.2.2.1)
      (countOfNat_eq_of_countOf RepType.c12 c 1 hL.2.2.2.2) hm11
  · have hm11 : countOfNat RepType.c11 c = 0 := by
      have hdimc := dim_eq_counts (c := c)
      have h14 : 6 * countOf RepType.c32 c + 6 * countOf RepType.c32b c
          + 3 * countOf RepType.c31 c + 3 * countOf RepType.c31b c
          + 2 * countOf RepType.c12 c + countOf RepType.c11 c ≤ 14 := by
        rw [hdimc] at hle14z
        simp only [repTypes, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
          RepType.dim, add_zero] at hle14z
        omega
      have hm11z : countOf RepType.c11 c = 0 := by
        have hge : 0 ≤ countOf RepType.c11 c := countOf_nonneg RepType.c11 c
        omega
      exact countOfNat_eq_of_countOf RepType.c11 c 0 hm11z
    exact right_branch_no_singlet_contradicts hp han (countOfNat_eq_of_countOf RepType.c32 c 0 hR.1)
      (countOfNat_eq_of_countOf RepType.c32b c 1 hR.2.1)
      (countOfNat_eq_of_countOf RepType.c31 c 0 hR.2.2.1)
      (countOfNat_eq_of_countOf RepType.c31b c 2 hR.2.2.2.1)
      (countOfNat_eq_of_countOf RepType.c12 c 1 hR.2.2.2.2) hm11

/-- T1 形状：dim = 15 ⟹ 型计数 = (1,0,2,0,1,1) 或 (0,1,0,2,1,1)（SM 型或整体共轭型）。 -/
theorem content_dim_eq_fifteen_shape {c : Content} (hm : multiplicityLE2 c)
    (hp : Content.parityOK c) (han : Content.anomalyFree c) (hch : Content.isChiral c)
    (hdb : Content.hasDoublet c) (hdim : Content.dim c = 15) :
    (countOf RepType.c32 c = 1 ∧ countOf RepType.c32b c = 0 ∧ countOf RepType.c31 c = 2 ∧
      countOf RepType.c31b c = 0 ∧ countOf RepType.c12 c = 1 ∧ countOf RepType.c11 c = 1) ∨
    (countOf RepType.c32 c = 0 ∧ countOf RepType.c32b c = 1 ∧ countOf RepType.c31 c = 0 ∧
      countOf RepType.c31b c = 2 ∧ countOf RepType.c12 c = 1 ∧ countOf RepType.c11 c = 1) := by
  have hle15 : Content.dim c ≤ 15 := le_of_eq hdim
  rcases structure_of_dim_le_fifteen hm hp han hch hdb hle15 with hL | hR
  · left
    have hm11 : countOf RepType.c11 c = 1 := by
      have hdimc := dim_eq_counts (c := c)
      have h15z : (Content.dim c : ℤ) = 15 := by exact_mod_cast hdim
      have h15 : 6 * countOf RepType.c32 c + 6 * countOf RepType.c32b c
          + 3 * countOf RepType.c31 c + 3 * countOf RepType.c31b c
          + 2 * countOf RepType.c12 c + countOf RepType.c11 c = 15 := by
        rw [hdimc] at h15z
        simp only [repTypes, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
          RepType.dim, add_zero] at h15z
        omega
      have hge : 0 ≤ countOf RepType.c11 c := countOf_nonneg RepType.c11 c
      omega
    exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2, hm11⟩
  · right
    have hm11 : countOf RepType.c11 c = 1 := by
      have hdimc := dim_eq_counts (c := c)
      have h15z : (Content.dim c : ℤ) = 15 := by exact_mod_cast hdim
      have h15 : 6 * countOf RepType.c32 c + 6 * countOf RepType.c32b c
          + 3 * countOf RepType.c31 c + 3 * countOf RepType.c31b c
          + 2 * countOf RepType.c12 c + countOf RepType.c11 c = 15 := by
        rw [hdimc] at h15z
        simp only [repTypes, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
          RepType.dim, add_zero] at h15z
        omega
      have hge : 0 ≤ countOf RepType.c11 c := countOf_nonneg RepType.c11 c
      omega
    exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2, hm11⟩

/-! ### L4 + T2：立方方程两族（n 值两族的代数核心） -/

/-- 奇数 ⟹ 非零。 -/
lemma odd_ne_zero {a : ℤ} (ha : Odd a) : a ≠ 0 := by
  rcases ha with ⟨k, hk⟩
  omega

/-- 立方方程：x + y = 2a 且 x³ + y³ = 56a³ 且 a ≠ 0 ⟹ (x,y) = (4a,−2a) 或 (−2a,4a)。
代数核心：x³ + (2a−x)³ = 56a³ ⟹ 6a(x−4a)(x+2a) = 0。 -/
lemma pair_cubic_family {x y a : ℤ} (hxy : x + y = 2 * a) (hc : x ^ 3 + y ^ 3 = 56 * a ^ 3)
    (ha : a ≠ 0) :
    (x = 4 * a ∧ y = -2 * a) ∨ (x = -2 * a ∧ y = 4 * a) := by
  have hy : y = 2 * a - x := by omega
  have hx : 6 * a * (x - 4 * a) * (x + 2 * a) = 0 := by
    have hc' : x ^ 3 + (2 * a - x) ^ 3 = 56 * a ^ 3 := by
      rwa [hy] at hc
    have hpoly : 6 * a * x ^ 2 - 12 * a ^ 2 * x - 48 * a ^ 3 = 0 := by
      nlinarith [hc']
    have hsame : 6 * a * (x - 4 * a) * (x + 2 * a)
        = 6 * a * x ^ 2 - 12 * a ^ 2 * x - 48 * a ^ 3 := by
      ring
    rw [hsame, hpoly]
  have hk : (x - 4 * a) * (x + 2 * a) = 0 := by
    have hm := mul_eq_zero.mp hx
    rcases hm with hz | hz'
    · rcases mul_eq_zero.mp hz with h6 | hxm
      · have haz : a = 0 := by
          rcases mul_eq_zero.mp h6 with hz6 | haz6
          · norm_num at hz6
          · exact haz6
        exact False.elim (ha haz)
      · exact mul_eq_zero.mpr (Or.inl hxm)
    · exact mul_eq_zero.mpr (Or.inr hz')
  have hroot : x - 4 * a = 0 ∨ x + 2 * a = 0 := mul_eq_zero.mp hk
  rcases hroot with hx4 | hxm2
  · left
    constructor <;> omega
  · right
    constructor <;> omega

/-- T2：dim = 15 ⟹ n 值两族（槽级）。左型：c32=[a], c12=[−3a], c11=[−6a], c31 Perm [4a,−2a]；
右型：c32b=[a], c12=[−3a], c11=[−6a], c31b Perm [4a,−2a]；a 奇。 -/
theorem content_family {c : Content} (hm : multiplicityLE2 c) (hp : Content.parityOK c)
    (han : Content.anomalyFree c) (hch : Content.isChiral c) (hdb : Content.hasDoublet c)
    (hdim : Content.dim c = 15) :
    ∃ a : ℤ, Odd a ∧
      ((slotVals RepType.c32 c = [a] ∧ slotVals RepType.c32b c = [] ∧
        slotVals RepType.c31b c = [] ∧ slotVals RepType.c12 c = [-3 * a] ∧
        slotVals RepType.c11 c = [-6 * a] ∧ List.Perm (slotVals RepType.c31 c) [4 * a, -2 * a]) ∨
       (slotVals RepType.c32b c = [a] ∧ slotVals RepType.c32 c = [] ∧
        slotVals RepType.c31 c = [] ∧ slotVals RepType.c12 c = [-3 * a] ∧
        slotVals RepType.c11 c = [-6 * a] ∧
        List.Perm (slotVals RepType.c31b c) [4 * a, -2 * a])) := by
  rcases content_dim_eq_fifteen_shape hm hp han hch hdb hdim with hL | hR
  · rcases slotVals_eq_singleton_of_count_one
      (countOfNat_eq_of_countOf RepType.c32 c 1 hL.1) with ⟨a, hs32⟩
    have hodd : Odd a := by
      have hm : (RepType.c32, a) ∈ c := mem_of_mem_slotVals (by rw [hs32]; simp)
      unfold Content.parityOK at hp
      have hpar := hp (RepType.c32, a) hm
      simpa [RepType.isDoublet] using hpar
    refine ⟨a, hodd, ?_⟩
    left
    have hs32b : slotVals RepType.c32b c = [] :=
      slotVals_eq_nil_of_count_zero (countOfNat_eq_of_countOf RepType.c32b c 0 hL.2.1)
    have hs31b : slotVals RepType.c31b c = [] :=
      slotVals_eq_nil_of_count_zero (countOfNat_eq_of_countOf RepType.c31b c 0 hL.2.2.2.1)
    rcases slotVals_eq_singleton_of_count_one
      (countOfNat_eq_of_countOf RepType.c12 c 1 hL.2.2.2.2.1) with ⟨n12, hs12⟩
    rcases slotVals_eq_singleton_of_count_one
      (countOfNat_eq_of_countOf RepType.c11 c 1 hL.2.2.2.2.2) with ⟨n11, hs11⟩
    rcases slotVals_eq_two_of_count_two
      (countOfNat_eq_of_countOf RepType.c31 c 2 hL.2.2.1) with ⟨x, y, hs31⟩
    have hS32 : nSumOf RepType.c32 c = a := by
      rw [nSumOf_eq_slot_sum, hs32]
      simp
    have hS32b : nSumOf RepType.c32b c = 0 := by
      rw [nSumOf_eq_slot_sum, hs32b]
      rfl
    have hS31 : nSumOf RepType.c31 c = x + y := by
      rw [nSumOf_eq_slot_sum, hs31]
      simp
    have hS31b : nSumOf RepType.c31b c = 0 := by
      rw [nSumOf_eq_slot_sum, hs31b]
      rfl
    have hS12 : nSumOf RepType.c12 c = n12 := by
      rw [nSumOf_eq_slot_sum, hs12]
      simp
    have hS11 : nSumOf RepType.c11 c = n11 := by
      rw [nSumOf_eq_slot_sum, hs11]
      simp
    have hn12 : n12 = -3 * a := by
      have h := su2u1_eq (han.2.1)
      have h' : 3 * a + n12 = 0 := by simpa [hS32, hS32b, hS12] using h
      omega
    have hxy : x + y = 2 * a := by
      have h := su3u1_eq (han.2.2.1)
      have h' : 2 * a - (x + y) = 0 := by simpa [hS32, hS32b, hS31, hS31b] using h
      omega
    have hn11 : n11 = -6 * a := by
      have h := gravU1_eq (han.2.2.2.1)
      have h' : 6 * a + 2 * n12 - 3 * (x + y) - n11 = 0 := by
        simpa [hS32, hS32b, hS12, hS31, hS31b, hS11] using h
      omega
    have hT31 : x ^ 3 + y ^ 3 = 56 * a ^ 3 := by
      have h := u1cCubic_eq (han.2.2.2.2)
      have hT32 : nCubSumOf RepType.c32 c = a ^ 3 := by
        rw [nCubSumOf_eq_slot_sum, hs32]
        simp
      have hT32b : nCubSumOf RepType.c32b c = 0 := by
        rw [nCubSumOf_eq_slot_sum, hs32b]
        rfl
      have hT31 : nCubSumOf RepType.c31 c = x ^ 3 + y ^ 3 := by
        rw [nCubSumOf_eq_slot_sum, hs31]
        simp
      have hT31b : nCubSumOf RepType.c31b c = 0 := by
        rw [nCubSumOf_eq_slot_sum, hs31b]
        rfl
      have hT12 : nCubSumOf RepType.c12 c = n12 ^ 3 := by
        rw [nCubSumOf_eq_slot_sum, hs12]
        simp
      have hT11 : nCubSumOf RepType.c11 c = n11 ^ 3 := by
        rw [nCubSumOf_eq_slot_sum, hs11]
        simp
      have h' : 6 * a ^ 3 + 2 * n12 ^ 3 - 3 * (x ^ 3 + y ^ 3) - n11 ^ 3 = 0 := by
        simpa [hT32, hT32b, hT31, hT31b, hT12, hT11] using h
      have hfinal : 168 * a ^ 3 - 3 * (x ^ 3 + y ^ 3) = 0 := by
        rw [hn12, hn11] at h'
        have hpoly : 168 * a ^ 3 - 3 * x ^ 3 - 3 * y ^ 3 = 0 := by
          nlinarith
        nlinarith
      nlinarith
    have ha0 : a ≠ 0 := odd_ne_zero hodd
    have hperm : List.Perm (slotVals RepType.c31 c) [4 * a, -2 * a] := by
      rcases pair_cubic_family hxy hT31 ha0 with hpair | hpair
      · rw [hs31]
        rw [hpair.1, hpair.2]
      · rw [hs31]
        rw [hpair.1, hpair.2]
        exact List.Perm.swap (4 * a) (-2 * a) []
    exact ⟨hs32, hs32b, hs31b, by rw [hs12, hn12], by rw [hs11, hn11], hperm⟩
  · rcases slotVals_eq_singleton_of_count_one
      (countOfNat_eq_of_countOf RepType.c32b c 1 hR.2.1) with ⟨a, hs32b⟩
    have hodd : Odd a := by
      have hm : (RepType.c32b, a) ∈ c := mem_of_mem_slotVals (by rw [hs32b]; simp)
      unfold Content.parityOK at hp
      have hpar := hp (RepType.c32b, a) hm
      simpa [RepType.isDoublet] using hpar
    refine ⟨a, hodd, ?_⟩
    right
    have hs32 : slotVals RepType.c32 c = [] :=
      slotVals_eq_nil_of_count_zero (countOfNat_eq_of_countOf RepType.c32 c 0 hR.1)
    have hs31 : slotVals RepType.c31 c = [] :=
      slotVals_eq_nil_of_count_zero (countOfNat_eq_of_countOf RepType.c31 c 0 hR.2.2.1)
    rcases slotVals_eq_singleton_of_count_one
      (countOfNat_eq_of_countOf RepType.c12 c 1 hR.2.2.2.2.1) with ⟨n12, hs12⟩
    rcases slotVals_eq_singleton_of_count_one
      (countOfNat_eq_of_countOf RepType.c11 c 1 hR.2.2.2.2.2) with ⟨n11, hs11⟩
    rcases slotVals_eq_two_of_count_two
      (countOfNat_eq_of_countOf RepType.c31b c 2 hR.2.2.2.1) with ⟨x, y, hs31b⟩
    have hS32 : nSumOf RepType.c32 c = 0 := by
      rw [nSumOf_eq_slot_sum, hs32]
      rfl
    have hS32b : nSumOf RepType.c32b c = a := by
      rw [nSumOf_eq_slot_sum, hs32b]
      simp
    have hS31 : nSumOf RepType.c31 c = 0 := by
      rw [nSumOf_eq_slot_sum, hs31]
      rfl
    have hS31b : nSumOf RepType.c31b c = x + y := by
      rw [nSumOf_eq_slot_sum, hs31b]
      simp
    have hS12 : nSumOf RepType.c12 c = n12 := by
      rw [nSumOf_eq_slot_sum, hs12]
      simp
    have hS11 : nSumOf RepType.c11 c = n11 := by
      rw [nSumOf_eq_slot_sum, hs11]
      simp
    have hn12 : n12 = -3 * a := by
      have h := su2u1_eq (han.2.1)
      have h' : 3 * a + n12 = 0 := by simpa [hS32, hS32b, hS12] using h
      omega
    have hxy : x + y = 2 * a := by
      have h := su3u1_eq (han.2.2.1)
      have h' : 2 * a - (x + y) = 0 := by simpa [hS32, hS32b, hS31, hS31b] using h
      omega
    have hn11 : n11 = -6 * a := by
      have h := gravU1_eq (han.2.2.2.1)
      have h' : 6 * a + 2 * n12 - 3 * (x + y) - n11 = 0 := by
        simpa [hS32, hS32b, hS12, hS31, hS31b, hS11] using h
      omega
    have hT31 : x ^ 3 + y ^ 3 = 56 * a ^ 3 := by
      have h := u1cCubic_eq (han.2.2.2.2)
      have hT32 : nCubSumOf RepType.c32 c = 0 := by
        rw [nCubSumOf_eq_slot_sum, hs32]
        rfl
      have hT32b : nCubSumOf RepType.c32b c = a ^ 3 := by
        rw [nCubSumOf_eq_slot_sum, hs32b]
        simp
      have hT31 : nCubSumOf RepType.c31 c = 0 := by
        rw [nCubSumOf_eq_slot_sum, hs31]
        rfl
      have hT31b : nCubSumOf RepType.c31b c = x ^ 3 + y ^ 3 := by
        rw [nCubSumOf_eq_slot_sum, hs31b]
        simp
      have hT12 : nCubSumOf RepType.c12 c = n12 ^ 3 := by
        rw [nCubSumOf_eq_slot_sum, hs12]
        simp
      have hT11 : nCubSumOf RepType.c11 c = n11 ^ 3 := by
        rw [nCubSumOf_eq_slot_sum, hs11]
        simp
      have h' : 6 * a ^ 3 + 2 * n12 ^ 3 - 3 * (x ^ 3 + y ^ 3) - n11 ^ 3 = 0 := by
        simpa [hT32, hT32b, hT31, hT31b, hT12, hT11] using h
      have hfinal : 168 * a ^ 3 - 3 * (x ^ 3 + y ^ 3) = 0 := by
        rw [hn12, hn11] at h'
        have hpoly : 168 * a ^ 3 - 3 * x ^ 3 - 3 * y ^ 3 = 0 := by
          nlinarith
        nlinarith
      nlinarith
    have ha0 : a ≠ 0 := odd_ne_zero hodd
    have hperm : List.Perm (slotVals RepType.c31b c) [4 * a, -2 * a] := by
      rcases pair_cubic_family hxy hT31 ha0 with hpair | hpair
      · rw [hs31b]
        rw [hpair.1, hpair.2]
      · rw [hs31b]
        rw [hpair.1, hpair.2]
        exact List.Perm.swap (4 * a) (-2 * a) []
    exact ⟨hs32b, hs32, hs31, by rw [hs12, hn12], by rw [hs11, hn11], hperm⟩

/-! ### T3：最小量级（b=1 归一化，条件定理） -/

/-- 量级和：Σ|n|。 -/
def magSum (c : Content) : ℤ := (c.map (fun x => |x.2|)).sum

/-- magSum 的槽分解。 -/
lemma magSum_eq_slot_abs_sum (c : Content) :
    magSum c = (repTypes.map (fun t => ((slotVals t c).map (fun n => |n|)).sum)).sum := by
  have hdec := sum_map_eq_sum_types (c := c) (w := fun _ => 1) (g := fun n => |n|)
  have hdec' : magSum c =
      (repTypes.map (fun t => ((c.filter (fun x => x.1 = t)).map (fun x => |x.2|)).sum)).sum := by
    simpa [magSum] using hdec
  rw [hdec']
  simp only [slotVals, List.map_map]
  rfl

/-- List.Perm 保持 sum。 -/
lemma perm_sum_eq {l l' : List ℤ} (h : List.Perm l l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [add_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- 解族量级 = 16|a|（左右两型统一）。 -/
lemma magSum_of_family {c : Content} {a : ℤ}
    (hfam :
      (slotVals RepType.c32 c = [a] ∧ slotVals RepType.c32b c = [] ∧
        slotVals RepType.c31b c = [] ∧ slotVals RepType.c12 c = [-3 * a] ∧
        slotVals RepType.c11 c = [-6 * a] ∧ List.Perm (slotVals RepType.c31 c) [4 * a, -2 * a]) ∨
      (slotVals RepType.c32b c = [a] ∧ slotVals RepType.c32 c = [] ∧
        slotVals RepType.c31 c = [] ∧ slotVals RepType.c12 c = [-3 * a] ∧
        slotVals RepType.c11 c = [-6 * a] ∧
        List.Perm (slotVals RepType.c31b c) [4 * a, -2 * a])) :
    magSum c = 16 * |a| := by
  rcases hfam with hL | hR
  · rw [magSum_eq_slot_abs_sum]
    simp only [repTypes, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
    have h32 : ((slotVals RepType.c32 c).map (fun n => |n|)).sum = |a| := by
      rw [hL.1]
      simp
    have h32b : ((slotVals RepType.c32b c).map (fun n => |n|)).sum = 0 := by
      rw [hL.2.1]
      rfl
    have h31 : ((slotVals RepType.c31 c).map (fun n => |n|)).sum = 6 * |a| := by
      have hpermabs := List.Perm.map (f := fun n : ℤ => |n|) hL.2.2.2.2.2
      have hsum := perm_sum_eq hpermabs
      rw [hsum]
      simp [abs_neg, abs_mul]
      ring
    have h31b : ((slotVals RepType.c31b c).map (fun n => |n|)).sum = 0 := by
      rw [hL.2.2.1]
      rfl
    have h12 : ((slotVals RepType.c12 c).map (fun n => |n|)).sum = 3 * |a| := by
      rw [hL.2.2.2.1]
      simp [abs_neg, abs_mul]
    have h11 : ((slotVals RepType.c11 c).map (fun n => |n|)).sum = 6 * |a| := by
      rw [hL.2.2.2.2.1]
      simp [abs_neg, abs_mul]
    rw [h32, h32b, h31, h31b, h12, h11]
    ring
  · rw [magSum_eq_slot_abs_sum]
    simp only [repTypes, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
    have h32 : ((slotVals RepType.c32 c).map (fun n => |n|)).sum = 0 := by
      rw [hR.2.1]
      rfl
    have h32b : ((slotVals RepType.c32b c).map (fun n => |n|)).sum = |a| := by
      rw [hR.1]
      simp
    have h31 : ((slotVals RepType.c31 c).map (fun n => |n|)).sum = 0 := by
      rw [hR.2.2.1]
      rfl
    have h31b : ((slotVals RepType.c31b c).map (fun n => |n|)).sum = 6 * |a| := by
      have hpermabs := List.Perm.map (f := fun n : ℤ => |n|) hR.2.2.2.2.2
      have hsum := perm_sum_eq hpermabs
      rw [hsum]
      simp [abs_neg, abs_mul]
      ring
    have h12 : ((slotVals RepType.c12 c).map (fun n => |n|)).sum = 3 * |a| := by
      rw [hR.2.2.2.1]
      simp [abs_neg, abs_mul]
    have h11 : ((slotVals RepType.c11 c).map (fun n => |n|)).sum = 6 * |a| := by
      rw [hR.2.2.2.2.1]
      simp [abs_neg, abs_mul]
    rw [h32, h32b, h31, h31b, h12, h11]
    ring

/-- T3（b=1 归一化，条件定理）：dim=15 解中量级最小者 ⟹ magSum = 16（= SM 的 Σ|n|）。
「最小量级」原则本身【候选档】不进 Lean——本定理只证「若最小则唯一」的条件方向。 -/
theorem minimal_magnitude {c : Content} (hm : multiplicityLE2 c) (hp : Content.parityOK c)
    (han : Content.anomalyFree c) (hch : Content.isChiral c) (hdb : Content.hasDoublet c)
    (hdim : Content.dim c = 15)
    (hmin : ∀ c' : Content, multiplicityLE2 c' → Content.parityOK c' → Content.anomalyFree c' →
      Content.isChiral c' → Content.hasDoublet c' → Content.dim c' = 15 → magSum c ≤ magSum c') :
    magSum c = 16 := by
  rcases content_family hm hp han hch hdb hdim with ⟨a, hodd, hfam⟩
  have hmag : magSum c = 16 * |a| := magSum_of_family hfam
  have hapos : 1 ≤ |a| := by
    exact Int.one_le_abs (odd_ne_zero hodd)
  have hge : 16 ≤ magSum c := by
    rw [hmag]
    nlinarith
  have hle : magSum c ≤ 16 := by
    have hle' := hmin smContentList smContentList_multiplicityLE2 smContentList_parityOK
      smContentList_anomalyFree smContentList_isChiral smContentList_hasDoublet smContentList_dim
    have hsm : magSum smContentList = 16 := by
      unfold magSum smContentList
      norm_num
    rw [hsm] at hle'
    exact hle'
  omega

/-- T3 参数归一：最小量级 ⟹ a = ±1（恰 2 解到整体共轭）。 -/
theorem minimal_magnitude_param {c : Content} (hm : multiplicityLE2 c) (hp : Content.parityOK c)
    (han : Content.anomalyFree c) (hch : Content.isChiral c) (hdb : Content.hasDoublet c)
    (hdim : Content.dim c = 15)
    (hmin : ∀ c' : Content, multiplicityLE2 c' → Content.parityOK c' → Content.anomalyFree c' →
      Content.isChiral c' → Content.hasDoublet c' → Content.dim c' = 15 → magSum c ≤ magSum c') :
    ∃ a : ℤ, Odd a ∧ (a = 1 ∨ a = -1) ∧
      ((slotVals RepType.c32 c = [a] ∧ slotVals RepType.c32b c = [] ∧
        slotVals RepType.c31b c = [] ∧ slotVals RepType.c12 c = [-3 * a] ∧
        slotVals RepType.c11 c = [-6 * a] ∧ List.Perm (slotVals RepType.c31 c) [4 * a, -2 * a]) ∨
       (slotVals RepType.c32b c = [a] ∧ slotVals RepType.c32 c = [] ∧
        slotVals RepType.c31 c = [] ∧ slotVals RepType.c12 c = [-3 * a] ∧
        slotVals RepType.c11 c = [-6 * a] ∧
        List.Perm (slotVals RepType.c31b c) [4 * a, -2 * a])) := by
  rcases content_family hm hp han hch hdb hdim with ⟨a, hodd, hfam⟩
  have hmag : magSum c = 16 * |a| := magSum_of_family hfam
  have hle : magSum c ≤ 16 := by
    have hle' := hmin smContentList smContentList_multiplicityLE2 smContentList_parityOK
      smContentList_anomalyFree smContentList_isChiral smContentList_hasDoublet smContentList_dim
    have hsm : magSum smContentList = 16 := by
      unfold magSum smContentList
      norm_num
    rwa [hsm] at hle'
  have haeq : |a| = 1 := by
    have h1 : 16 * |a| ≤ 16 := by rwa [hmag] at hle
    have hapos : 1 ≤ |a| := by
      exact Int.one_le_abs (odd_ne_zero hodd)
    nlinarith
  have ha : a = 1 ∨ a = -1 := by
    exact (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp haeq
  exact ⟨a, hodd, ha, hfam⟩

/-! ### L6：反射法验算（Slots 层界内 decide 复核，与脚本 8480 解互相印证） -/

/-- 负 SM 解（n 全翻转；脚本 conj_sol 的型口径）。 -/
def negContent : Slots :=
  { n32 := some (-1), n32b := none, n31a := some (-4), n31b := some 2,
    n31c := none, n31d := none, s1 := some 6, s2 := none }

/-- 负共轭解（(3̄,·) 型 + n 全翻转）。 -/
def negConjContent : Slots :=
  { n32 := none, n32b := some 1, n31a := none, n31b := none,
    n31c := some 4, n31d := some (-2), s1 := some (-6), s2 := none }

/-- 负 SM 解满足五条反常方程全零。 -/
theorem negContent_anomalyFree : Slots.anomalyFree negContent := by
  unfold Slots.anomalyFree Slots.su3Cubic Slots.su2U1 Slots.su3U1 Slots.gravU1
    Slots.u1Cubic negContent Slots.n12 Slots.val Slots.count
  norm_num

/-- 负 SM 解在搜索空间 S 内（奇偶 + 上界 + n12 奇偶）。 -/
theorem negContent_inSearchSpace : Slots.inSearchSpace negContent := by
  unfold Slots.inSearchSpace Slots.parityOK Slots.oddOpt Slots.evenOpt Slots.boundsOK
    Slots.n12ParityOK negContent Slots.n12 Slots.val
  norm_num

/-- 负 SM 解非矢形（手征过滤通过）。 -/
theorem negContent_isChiral : Slots.isChiral negContent := by
  unfold Slots.isChiral Slots.vectorLike negContent Slots.content Slots.val
    Slots.conjOf RepType.conj Slots.n12
  decide

/-- 负 SM 解含二重态。 -/
theorem negContent_hasDoublet : Slots.hasDoublet negContent := by
  unfold Slots.hasDoublet negContent
  norm_num

/-- 负 SM 解维度 = 15。 -/
theorem negContent_dim : Slots.dim negContent = 15 := by
  unfold Slots.dim negContent Slots.content Slots.val Slots.n12 RepType.dim
  decide

/-- 负共轭解满足五条反常方程全零。 -/
theorem negConjContent_anomalyFree : Slots.anomalyFree negConjContent := by
  unfold Slots.anomalyFree Slots.su3Cubic Slots.su2U1 Slots.su3U1 Slots.gravU1
    Slots.u1Cubic negConjContent Slots.n12 Slots.val Slots.count
  norm_num

/-- 负共轭解在搜索空间 S 内。 -/
theorem negConjContent_inSearchSpace : Slots.inSearchSpace negConjContent := by
  unfold Slots.inSearchSpace Slots.parityOK Slots.oddOpt Slots.evenOpt Slots.boundsOK
    Slots.n12ParityOK negConjContent Slots.n12 Slots.val
  norm_num

/-- 负共轭解非矢形。 -/
theorem negConjContent_isChiral : Slots.isChiral negConjContent := by
  unfold Slots.isChiral Slots.vectorLike negConjContent Slots.content Slots.val
    Slots.conjOf RepType.conj Slots.n12
  decide

/-- 负共轭解含二重态。 -/
theorem negConjContent_hasDoublet : Slots.hasDoublet negConjContent := by
  unfold Slots.hasDoublet negConjContent
  norm_num

/-- 负共轭解维度 = 15。 -/
theorem negConjContent_dim : Slots.dim negConjContent = 15 := by
  unfold Slots.dim negConjContent Slots.content Slots.val Slots.n12 RepType.dim
  decide

/-- 共轭解在搜索空间 S 内（补充 conjContent 的 inSearchSpace）。 -/
theorem conjContent_inSearchSpace : Slots.inSearchSpace Slots.conjContent := by
  unfold Slots.inSearchSpace Slots.parityOK Slots.oddOpt Slots.evenOpt Slots.boundsOK
    Slots.n12ParityOK Slots.conjContent Slots.n12 Slots.val
  norm_num

/-- 共轭解含二重态（补充）。 -/
theorem conjContent_hasDoublet : Slots.hasDoublet Slots.conjContent := by
  unfold Slots.hasDoublet Slots.conjContent
  norm_num

/-- SM 一代在搜索空间 S 内（组合 §5 三条）。 -/
theorem smContent_inSearchSpace : Slots.inSearchSpace Slots.smContent := by
  unfold Slots.inSearchSpace
  exact ⟨Slots.smContent_parityOK, Slots.smContent_boundsOK, Slots.smContent_n12ParityOK⟩

/-- L6 反射法验算总结：四个最小解（SM / 负 SM / 共轭 / 负共轭）全在搜索空间 S 内、
满足五条反常方程 + 手征 + 含二重态 + dim 15。 -/
theorem four_minimal_solutions_verified :
    Slots.anomalyFree Slots.smContent ∧ Slots.inSearchSpace Slots.smContent ∧
      Slots.isChiral Slots.smContent ∧ Slots.hasDoublet Slots.smContent ∧
      Slots.dim Slots.smContent = 15 ∧
    Slots.anomalyFree negContent ∧ Slots.inSearchSpace negContent ∧
      Slots.isChiral negContent ∧ Slots.hasDoublet negContent ∧ Slots.dim negContent = 15 ∧
    Slots.anomalyFree Slots.conjContent ∧ Slots.inSearchSpace Slots.conjContent ∧
      Slots.isChiral Slots.conjContent ∧ Slots.hasDoublet Slots.conjContent ∧
      Slots.dim Slots.conjContent = 15 ∧
    Slots.anomalyFree negConjContent ∧ Slots.inSearchSpace negConjContent ∧
      Slots.isChiral negConjContent ∧ Slots.hasDoublet negConjContent ∧
      Slots.dim negConjContent = 15 := by
  exact ⟨Slots.smContent_anomalyFree, smContent_inSearchSpace, Slots.smContent_isChiral,
    Slots.smContent_hasDoublet, Slots.smContent_dim,
    negContent_anomalyFree, negContent_inSearchSpace, negContent_isChiral,
    negContent_hasDoublet, negContent_dim,
    Slots.conjContent_anomalyFree, conjContent_inSearchSpace, Slots.conjContent_isChiral,
    conjContent_hasDoublet, Slots.conjContent_dim,
    negConjContent_anomalyFree, negConjContent_inSearchSpace, negConjContent_isChiral,
    negConjContent_hasDoublet, negConjContent_dim⟩

/-- 负 SM 解（Content 层）。 -/
def negContentList : Content :=
  [(RepType.c32, -1), (RepType.c12, 3), (RepType.c31, -4), (RepType.c31, 2), (RepType.c11, 6)]

/-- 负共轭解（Content 层）。 -/
def negConjContentList : Content :=
  [(RepType.c32b, 1), (RepType.c12, -3), (RepType.c31b, 4), (RepType.c31b, -2), (RepType.c11, -6)]

/-- 负 SM 解（Content 层）满足逐粒子奇偶约束。 -/
theorem negContentList_parityOK : Content.parityOK negContentList := by
  unfold Content.parityOK negContentList RepType.isDoublet
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

/-- 负 SM 解（Content 层）满足五条反常方程全零。 -/
theorem negContentList_anomalyFree : Content.anomalyFree negContentList := by
  unfold Content.anomalyFree negContentList RepType.su3cubicCoeff RepType.su2u1Coeff
    RepType.su3u1Coeff RepType.gravU1Coeff RepType.u1cCoeff
  decide

/-- 负 SM 解（Content 层）非矢形。 -/
theorem negContentList_isChiral : Content.isChiral negContentList := by
  unfold Content.isChiral Content.vectorLike negContentList RepType.conj
  decide

/-- 负 SM 解（Content 层）维度 = 15。 -/
theorem negContentList_dim : Content.dim negContentList = 15 := by
  unfold Content.dim negContentList RepType.dim
  decide

/-- 负共轭解（Content 层）满足逐粒子奇偶约束。 -/
theorem negConjContentList_parityOK : Content.parityOK negConjContentList := by
  unfold Content.parityOK negConjContentList RepType.isDoublet
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

/-- 负共轭解（Content 层）满足五条反常方程全零。 -/
theorem negConjContentList_anomalyFree : Content.anomalyFree negConjContentList := by
  unfold Content.anomalyFree negConjContentList RepType.su3cubicCoeff RepType.su2u1Coeff
    RepType.su3u1Coeff RepType.gravU1Coeff RepType.u1cCoeff
  decide

/-- 负共轭解（Content 层）非矢形。 -/
theorem negConjContentList_isChiral : Content.isChiral negConjContentList := by
  unfold Content.isChiral Content.vectorLike negConjContentList RepType.conj
  decide

/-- 负共轭解（Content 层）维度 = 15。 -/
theorem negConjContentList_dim : Content.dim negConjContentList = 15 := by
  unfold Content.dim negConjContentList RepType.dim
  decide

end
