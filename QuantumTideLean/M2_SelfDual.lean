module

public import Mathlib

set_option linter.style.header false
set_option linter.style.haveILetI false

@[expose] public section

/-!
# M2：自对偶 ⟺ 反幺 T′（构造侧 + 唯一到 ±）

对应预印本 1.27 §2.2《自对偶性 ⟺ 涌现 T²=−1》。

**M1 已证明（单向）**：∃ 实 J（J²=−1、JD=DJ）⟹ D 的每个实特征值重数为偶
（`QuantumTideLean.M1_Kramers.intrinsic_kramers_even_multiplicity`）。

**M2 补另外两个方向**，闭合等价链：

$$D\ \text{自对偶}\ \iff\ \exists\ \text{反幺 }T',\ T'^2=-1,\ [T',D]=0\ \iff\ \text{所有重数为偶}$$

- **L1（唯一到 ±）**：2×2 实反对称 J 且 J²=−1 ⟹ J=±σ（σ=[[0,1],[−1,0]]）。
- **L2（构造侧）**：J = V(diag(⊕σ))Vᵀ 的性质（给定 V 正交、Λ 块标量）。
- **L3（逆方向）**：偶重 ⟹ ∃ J——抽象核心 `exists_complex_structure_of_even`
  （Even finrank ⟹ ∃J，基重编号为 `Fin 2 × Fin m` 配成辛块）+ 矩阵层主定理
  `exists_J_of_even_multiplicities`（D 对称 + 偶重 ⟹ ∃J，J²=−1、JD=DJ；
  谱定理 `diagonalization` 装配，每个本征空间放一个复结构）。

**形式化范围声明**：验证的是「演绎」（唯一性 / 构造性质 / 偶重 ⟹ 存在性）；
「π 磁通 D 确实自对偶（偶数尺寸）」是数值/物理层（`exp_kramers_J`，1e-16 级），不进 Lean。

**编码约定**：沿用 M1 的踩坑清单（`λ` 是保留 token → 用 `mu`；`Matrix.mulVecLin`；`ext` 手动 intro 等）。
-/

open Matrix
open Module

/-- 2×2 标准辛矩阵 σ = [[0,1],[-1,0]]（生成 Kramers 结构的 2×2 块）。 -/
def sigma2 : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  if i = j then 0 else if i = 0 then 1 else -1

lemma sigma2_apply : sigma2 = !![0, 1; -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sigma2]

lemma sigma2_sq : sigma2 * sigma2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sigma2, Matrix.mul_apply]

lemma sigma2_skew : sigma2ᵀ = -sigma2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sigma2, Matrix.transpose_apply]

lemma sigma2_orth : sigma2 * sigma2ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [sigma2, Matrix.mul_apply, Matrix.transpose_apply]

/-- **L1（唯一到 ±）**：2×2 实反对称矩阵 J 满足 J²=−1 ⟹ J = σ 或 J = −σ。
即「二重块上的实反对称正交 J 到符号唯一」（预印本 1.27 §2.2）。 -/
theorem skew_two_by_two_sq_neg_one_eq_sigma (J : Matrix (Fin 2) (Fin 2) ℝ)
    (hskew : Jᵀ = -J) (hsq : J * J = -1) :
    J = sigma2 ∨ J = -sigma2 := by
  -- 反对称 ⟹ 对角为零、J 1 0 = -(J 0 1)
  have h00 : J 0 0 = 0 := by
    have h : J 0 0 = -J 0 0 := by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hskew 0) 0
    nlinarith
  have h11 : J 1 1 = 0 := by
    have h : J 1 1 = -J 1 1 := by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hskew 1) 1
    nlinarith
  have h10 : J 1 0 = -(J 0 1) := by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hskew 0) 1
  -- J²=−1 ⟹ (J*J) 0 0 = -1 ⟹ a * (-a) = -1 ⟹ a² = 1
  have hsq00 : (J * J) 0 0 = -1 := by
    simpa [Matrix.neg_apply, Matrix.one_apply] using congr_fun (congr_fun hsq 0) 0
  have hsq00' : J 0 0 * J 0 0 + J 0 1 * J 1 0 = -1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using hsq00
  have ha_sq : (J 0 1) * (J 0 1) = 1 := by
    rw [h00, h10] at hsq00'
    norm_num at hsq00'
    nlinarith
  have ha : J 0 1 = 1 ∨ J 0 1 = -1 := by
    have : (J 0 1) ^ 2 = 1 := by simpa [sq] using ha_sq
    exact sq_eq_one_iff.mp this
  rcases ha with h1 | hm1
  · left
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigma2, h00, h11, h10, h1]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigma2, h00, h11, h10, hm1]

/-! ## L2：构造 J = V(diag(⊕σ))Vᵀ 的性质 -/

/-- m 个 2×2 辛块 σ 的块对角矩阵：每个二重块放一个 σ。即预印本 1.27 §2.2 的 `diag(⊕σ)`。
用 Mathlib 现成的 `Matrix.blockDiagonal` 定义（索引类型 `Fin 2 × Fin m`）。 -/
def block_sigma (m : ℕ) : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ :=
  Matrix.blockDiagonal (fun _ : Fin m => sigma2)

lemma blockDiagonal_one_fin2 (m : ℕ) :
    Matrix.blockDiagonal (fun _ : Fin m => (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (1 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) := by
  ext ⟨a, k⟩ ⟨b, l⟩
  fin_cases a <;> fin_cases b <;> by_cases hkl : k = l <;>
    simp [Matrix.blockDiagonal, hkl, Matrix.one_apply]

lemma block_sigma_sq (m : ℕ) : block_sigma m * block_sigma m = -1 := by
  simp only [block_sigma]
  rw [← Matrix.blockDiagonal_mul]
  rw [sigma2_sq]
  change Matrix.blockDiagonal (-(fun _ : Fin m => (1 : Matrix (Fin 2) (Fin 2) ℝ))) = -1
  rw [Matrix.blockDiagonal_neg]
  rw [blockDiagonal_one_fin2]

lemma block_sigma_skew (m : ℕ) : (block_sigma m)ᵀ = -block_sigma m := by
  simp only [block_sigma]
  rw [Matrix.blockDiagonal_transpose]
  rw [sigma2_skew]
  change Matrix.blockDiagonal (-(fun _ : Fin m => sigma2)) =
    -Matrix.blockDiagonal (fun _ : Fin m => sigma2)
  rw [Matrix.blockDiagonal_neg]

lemma block_sigma_orth (m : ℕ) : block_sigma m * (block_sigma m)ᵀ = 1 := by
  simp only [block_sigma]
  rw [Matrix.blockDiagonal_transpose]
  rw [← Matrix.blockDiagonal_mul]
  rw [sigma2_orth]
  rw [blockDiagonal_one_fin2]

/-- **L2（构造侧）**：给定正交 V（VᵀV = VVᵀ = 1），则 J = V·(block_sigma m)·Vᵀ
是复结构：J²=−1、Jᵀ=−J、JJᵀ=1。这是预印本 1.27 §2.2 的 J = V(diag(⊕σ))Vᵀ 构造的抽象性质。 -/
theorem construction_complex_structure (m : ℕ)
    (V : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ)
    (hVorth : Vᵀ * V = 1) (hVorth' : V * Vᵀ = 1) :
    let J := V * block_sigma m * Vᵀ
    J * J = -1 ∧ Jᵀ = -J ∧ J * Jᵀ = 1 := by
  intro J
  constructor
  · calc
      J * J = (V * block_sigma m * Vᵀ) * (V * block_sigma m * Vᵀ) := rfl
      _ = V * block_sigma m * (Vᵀ * V) * block_sigma m * Vᵀ := by
        simp [Matrix.mul_assoc]
      _ = V * block_sigma m * 1 * block_sigma m * Vᵀ := by rw [hVorth]
      _ = V * (block_sigma m * block_sigma m) * Vᵀ := by
        simp [Matrix.mul_assoc]
      _ = V * (-1) * Vᵀ := by rw [block_sigma_sq]
      _ = -(V * Vᵀ) := by
        simp
      _ = -1 := by rw [hVorth']
  constructor
  · calc
      Jᵀ = (V * block_sigma m * Vᵀ)ᵀ := rfl
      _ = V * (block_sigma m)ᵀ * Vᵀ := by
        simp [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = V * (-block_sigma m) * Vᵀ := by rw [block_sigma_skew]
      _ = -(V * block_sigma m * Vᵀ) := by
        simp [Matrix.mul_assoc]
  · calc
      J * Jᵀ = (V * block_sigma m * Vᵀ) * (V * block_sigma m * Vᵀ)ᵀ := rfl
      _ = V * block_sigma m * (Vᵀ * V) * (block_sigma m)ᵀ * Vᵀ := by
        simp [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = V * block_sigma m * 1 * (block_sigma m)ᵀ * Vᵀ := by rw [hVorth]
      _ = V * (block_sigma m * (block_sigma m)ᵀ) * Vᵀ := by
        simp [Matrix.mul_assoc]
      _ = V * 1 * Vᵀ := by rw [block_sigma_orth]
      _ = 1 := by simp [hVorth']

/-! ## L3：逆方向（偶重 ⟹ ∃J） -/

noncomputable section

/-- **L3 抽象核心（逆方向）**：实向量空间 W 的实维数为偶 ⟹ 存在复结构 J（J² = −1）。
这是 M1 `even_finrank_of_complex_structure` 的镜像；两者合起来 = 抽象层 ⟺：

$$(\exists J,\ J^2=-1)\ \iff\ \text{Even }(\text{finrank}_{\mathbb R} W)$$

构造（路线图 §九已探明）：`Module.Free.chooseBasis` 给 `Fin (finrank)` 基 →
`Even ⟹ finrank = 2m` → `finCongr` 重编号 → `finProdFinEquiv : Fin 2 × Fin m ≃ Fin (2m)` →
按 2×2 辛块 σ 的模式（`e_0 ↦ -e_1`、`e_1 ↦ e_0`）用 `Basis.constr` 定义 J。

**注意**：此构造用任意基（不要求正交），故只保证 J²=−1；正交/反对称（Jᵀ=−J、JJᵀ=1）
需要从正交基出发（见后续 ONB 版本）。 -/
theorem exists_complex_structure_of_even {W : Type*} [AddCommGroup W] [Module ℝ W]
    [Module.Finite ℝ W] (h : Even (Module.finrank ℝ W)) :
    ∃ J : W →ₗ[ℝ] W, J * J = -1 := by
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp h
  -- hm : Module.finrank ℝ W = 2 * m
  let b₀ : Basis (Free.ChooseBasisIndex ℝ W) ℝ W := Module.Free.chooseBasis ℝ W
  let e₁ : Free.ChooseBasisIndex ℝ W ≃ Fin (Module.finrank ℝ W) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex ℝ W).symm
  let b₁ : Basis (Fin (Module.finrank ℝ W)) ℝ W := b₀.reindex e₁
  let b₂ : Basis (Fin (2 * m)) ℝ W := b₁.reindex (finCongr hm)
  let B : Basis (Fin 2 × Fin m) ℝ W := b₂.reindex finProdFinEquiv.symm
  let f : Fin 2 × Fin m → W := fun p =>
    if h0 : p.1 = 0 then -B ⟨1, p.2⟩ else B ⟨0, p.2⟩
  let J : W →ₗ[ℝ] W := B.constr ℝ f
  have hf0 : ∀ k : Fin m, J (B ⟨0, k⟩) = -B ⟨1, k⟩ := by
    intro k
    change (B.constr ℝ f) (B ⟨0, k⟩) = -B ⟨1, k⟩
    rw [Basis.constr_basis]
    dsimp [f]
  have hf1 : ∀ k : Fin m, J (B ⟨1, k⟩) = B ⟨0, k⟩ := by
    intro k
    change (B.constr ℝ f) (B ⟨1, k⟩) = B ⟨0, k⟩
    rw [Basis.constr_basis]
    dsimp [f]
  refine ⟨J, ?_⟩
  apply B.ext
  intro ⟨a, k⟩
  fin_cases a
  · calc
      (J * J) (B ⟨0, k⟩) = J (J (B ⟨0, k⟩)) := rfl
      _ = J (-B ⟨1, k⟩) := by rw [hf0]
      _ = -(J (B ⟨1, k⟩)) := by simp
      _ = -(B ⟨0, k⟩) := by rw [hf1]
  · calc
      (J * J) (B ⟨1, k⟩) = J (J (B ⟨1, k⟩)) := rfl
      _ = J (B ⟨0, k⟩) := by rw [hf1]
      _ = -B ⟨1, k⟩ := by rw [hf0]

variable {n : ℕ}

/-- 桥接：`mulVecLin`（裸 `Fin n → ℝ` 层）与 `toEuclideanLin`（EuclideanSpace/WithLp 层）
的本征空间同构，故 finrank 相等。 -/
lemma finrank_eigenspace_mulVecLin_eq (D : Matrix (Fin n) (Fin n) ℝ) (mu : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace D.mulVecLin mu) =
      Module.finrank ℝ (Module.End.eigenspace D.toEuclideanLin mu) := by
  classical
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Fin n → ℝ := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have heq : (Module.End.eigenspace D.toEuclideanLin mu).map e.toLinearMap =
      Module.End.eigenspace D.mulVecLin mu := by
    ext v
    constructor
    · rw [Submodule.mem_map]
      rintro ⟨w, hw, rfl⟩
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      change e (D.toEuclideanLin w) = mu • e w
      rw [hw]
      exact e.map_smul mu w
    · intro hv
      rw [Submodule.mem_map]
      refine ⟨e.symm v, ?_, by simp⟩
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      change D.toEuclideanLin (e.symm v) = mu • e.symm v
      apply e.injective
      change D.mulVecLin (e (e.symm v)) = e (mu • e.symm v)
      rw [e.apply_symm_apply, e.map_smul, e.apply_symm_apply]
      exact hv
  rw [← heq]
  exact LinearEquiv.finrank_map_eq e (Module.End.eigenspace D.toEuclideanLin mu)

/-- **L3-full（矩阵层主定理，弱版：J²=−1 且 JD=DJ，不要求正交）**：
D 实对称、每个本征空间偶重数 ⟹ ∃ J 复结构与 D 对易。

装配 = 谱定理 `LinearMap.IsSymmetric.diagonalization`（E ≃ₗᵢ 本征空间直和）+
每个本征空间上用 `exists_complex_structure_of_even` 取复结构 J_μ + 分量组装
（Π 层 `LinearMap.pi`/`proj` → PiLp 层 `LinearMap.withLpMap` → 全空间共轭）
+ `(toLpLin 2 2).symm` 转回矩阵层。

与 M1 `intrinsic_kramers_even_multiplicity`（偶重 ⟹ J 存在）合起来，
「D 对称 + 偶重 ⟺ ∃J（J²=−1、JD=DJ）」双向闭合。 -/
theorem exists_J_of_even_multiplicities (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsSymm)
    (heven : ∀ mu : ℝ, Even (Module.finrank ℝ (Module.End.eigenspace D.mulVecLin mu))) :
    ∃ J : Matrix (Fin n) (Fin n) ℝ, J * J = -1 ∧ D * J = J * D := by
  classical
  let hT : D.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hD
  -- 每个本征空间上的复结构（弱版，任意基构造）
  let Jμ : ∀ μ : Module.End.Eigenvalues D.toEuclideanLin,
      Module.End.eigenspace D.toEuclideanLin μ →ₗ[ℝ] Module.End.eigenspace D.toEuclideanLin μ :=
    fun μ => Classical.choose (exists_complex_structure_of_even
      (W := Module.End.eigenspace D.toEuclideanLin μ)
      (by simpa [finrank_eigenspace_mulVecLin_eq D (μ : ℝ)] using heven (μ : ℝ)))
  have hJμ : ∀ μ : Module.End.Eigenvalues D.toEuclideanLin, Jμ μ * Jμ μ = -1 := fun μ =>
    Classical.choose_spec (exists_complex_structure_of_even
      (W := Module.End.eigenspace D.toEuclideanLin μ)
      (by simpa [finrank_eigenspace_mulVecLin_eq D (μ : ℝ)] using heven (μ : ℝ)))
  -- 分量层（Π 型）：Jp' v μ = Jμ μ (v μ)
  let Jp' : (Π μ : Module.End.Eigenvalues D.toEuclideanLin,
      Module.End.eigenspace D.toEuclideanLin μ) →ₗ[ℝ]
      (Π μ : Module.End.Eigenvalues D.toEuclideanLin,
      Module.End.eigenspace D.toEuclideanLin μ) :=
    LinearMap.pi (fun μ => (Jμ μ).comp (LinearMap.proj μ))
  have hJp' : Jp' * Jp' = -1 := by
    apply LinearMap.ext
    intro v
    funext μ
    change (Jp' (Jp' v)) μ = -(v μ)
    calc
      (Jp' (Jp' v)) μ = (Jμ μ) ((Jμ μ) (v μ)) := by
        simp [Jp', LinearMap.pi_apply]
      _ = -(v μ) := by
        change (Jμ μ) ((Jμ μ) (v μ)) =
          (-1 : Module.End.eigenspace D.toEuclideanLin μ →ₗ[ℝ]
            Module.End.eigenspace D.toEuclideanLin μ) (v μ)
        rw [← hJμ μ]
        rfl
  -- PiLp 层：经 WithLp 换层
  let Jp : PiLp 2 (fun μ : Module.End.Eigenvalues D.toEuclideanLin =>
      Module.End.eigenspace D.toEuclideanLin μ) →ₗ[ℝ]
      PiLp 2 (fun μ : Module.End.Eigenvalues D.toEuclideanLin =>
      Module.End.eigenspace D.toEuclideanLin μ) :=
    LinearMap.withLpMap 2 Jp'
  have hJp : Jp * Jp = -1 := by
    apply LinearMap.ext
    intro w
    calc
      (Jp * Jp) w = (LinearMap.withLpMap 2 Jp' * LinearMap.withLpMap 2 Jp') w := by
        dsimp [Jp]
      _ = WithLp.map 2 (⇑Jp') (WithLp.map 2 (⇑Jp') w) := by
        change LinearMap.withLpMap 2 Jp' (LinearMap.withLpMap 2 Jp' w) =
          WithLp.map 2 (⇑Jp') (WithLp.map 2 (⇑Jp') w)
        rfl
      _ = WithLp.map 2 (⇑Jp' ∘ ⇑Jp') w := by
        change (WithLp.map 2 (⇑Jp') ∘ WithLp.map 2 (⇑Jp')) w =
          WithLp.map 2 (⇑Jp' ∘ ⇑Jp') w
        rw [← WithLp.map_comp]
      _ = -w := by
        change WithLp.toLp 2 ((⇑Jp' ∘ ⇑Jp') w.ofLp) = -w
        change WithLp.toLp 2 ((Jp' * Jp') w.ofLp) = -w
        rw [hJp']
        change WithLp.toLp 2 (-(w.ofLp)) = -w
        rw [WithLp.toLp_neg]
  -- 全空间：经 diagonalization 共轭回 E
  let J : Module.End ℝ (EuclideanSpace ℝ (Fin n)) :=
    hT.diagonalization.symm.toLinearMap ∘ₗ Jp ∘ₗ hT.diagonalization.toLinearMap
  have hJsq : J * J = -1 := by
    apply LinearMap.ext
    intro v
    calc
      (J * J) v = J (J v) := rfl
      _ = hT.diagonalization.symm (Jp (Jp (hT.diagonalization v))) := by
        dsimp [J]
        rw [LinearIsometryEquiv.apply_symm_apply]
      _ = hT.diagonalization.symm (-(hT.diagonalization v)) := by
        change hT.diagonalization.symm ((Jp * Jp) (hT.diagonalization v)) =
          hT.diagonalization.symm (-(hT.diagonalization v))
        rw [hJp]
        rfl
      _ = -(hT.diagonalization.symm (hT.diagonalization v)) := by
        rw [map_neg]
      _ = -v := by
        rw [LinearIsometryEquiv.symm_apply_apply]
  have hJcomm : D.toEuclideanLin * J = J * D.toEuclideanLin := by
    apply LinearMap.ext
    intro v
    apply (hT.diagonalization).injective
    apply PiLp.ext
    intro μ
    calc
      (hT.diagonalization ((D.toEuclideanLin * J) v)) μ
          = (μ : ℝ) • (hT.diagonalization (J v)) μ := by
        change (hT.diagonalization (D.toEuclideanLin (J v))) μ =
          (μ : ℝ) • (hT.diagonalization (J v)) μ
        exact hT.diagonalization_apply_self_apply (J v) μ
      _ = (μ : ℝ) • (Jμ μ) ((hT.diagonalization v) μ) := by
        congr 1
        change (hT.diagonalization (hT.diagonalization.symm (Jp (hT.diagonalization v)))) μ =
          (Jμ μ) ((hT.diagonalization v) μ)
        rw [LinearIsometryEquiv.apply_symm_apply]
        change (WithLp.map 2 (⇑Jp') (hT.diagonalization v)) μ =
          (Jμ μ) ((hT.diagonalization v) μ)
        simp [WithLp.map, Jp', LinearMap.pi_apply]
      _ = (Jμ μ) ((μ : ℝ) • (hT.diagonalization v) μ) := by
        rw [← (Jμ μ).map_smul]
      _ = (Jμ μ) ((hT.diagonalization (D.toEuclideanLin v)) μ) := by
        rw [← hT.diagonalization_apply_self_apply v μ]
      _ = (hT.diagonalization ((J * D.toEuclideanLin) v)) μ := by
        change (Jμ μ) ((hT.diagonalization (D.toEuclideanLin v)) μ) =
          (hT.diagonalization (J (D.toEuclideanLin v))) μ
        dsimp [J]
        rw [LinearIsometryEquiv.apply_symm_apply]
        change (WithLp.map 2 (⇑Jp') (hT.diagonalization (D.toEuclideanLin v))) μ =
          (Jμ μ) ((hT.diagonalization (D.toEuclideanLin v)) μ)
        simp [WithLp.map, Jp', LinearMap.pi_apply]
  -- 转回矩阵层
  let Jmat : Matrix (Fin n) (Fin n) ℝ := (toLpLin 2 2).symm J
  refine ⟨Jmat, ?_, ?_⟩
  · change ((toLpLin 2 2).symm J) * ((toLpLin 2 2).symm J) = -1
    rw [← toLpLin_symm_comp (p := 2) (q := 2) (r := 2) J J]
    have hJcomp : J ∘ₗ J = -1 := by
      apply LinearMap.ext
      intro v
      change (J * J) v = (-1 : Module.End ℝ (EuclideanSpace ℝ (Fin n))) v
      rw [hJsq]
    rw [hJcomp]
    rw [map_neg]
    change -(toLpLin 2 2).symm LinearMap.id = -1
    rw [toLpLin_symm_id (p := 2) (n := Fin n) (R := ℝ)]
  · change D * ((toLpLin 2 2).symm J) = ((toLpLin 2 2).symm J) * D
    have hDl : (toLpLin 2 2).symm D.toEuclideanLin = D := by
      simp
    rw [← hDl]
    rw [← toLpLin_symm_comp (p := 2) (q := 2) (r := 2) D.toEuclideanLin J]
    rw [← toLpLin_symm_comp (p := 2) (q := 2) (r := 2) J D.toEuclideanLin]
    have hJcomm' : D.toEuclideanLin ∘ₗ J = J ∘ₗ D.toEuclideanLin := by
      apply LinearMap.ext
      intro v
      change (D.toEuclideanLin * J) v = (J * D.toEuclideanLin) v
      rw [hJcomm]
    rw [hJcomm']

end

end
