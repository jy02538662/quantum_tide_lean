module

public import QuantumTideLean.M2_SelfDual

set_option linter.style.header false
set_option linter.style.haveILetI false

@[expose] public section

/-!
# M2-L3 强版：正交反对称复结构（J²=−1、J.adjoint=−J、J·J.adjoint=1）

弱版（[[QuantumTideLean.M2_SelfDual]]）只保证 J²=−1、JD=DJ；物理上「反幺 T′」还要求
J 正交反对称。强版从正交基出发构造，得到完整三条性质。

- **L3b 核心**：`orthonormal_block_complex_structure`——ONB `B : OrthonormalBasis (Fin 2 × Fin m) ℝ W`
  上按辛块模式（e₀↦−e₁、e₁↦e₀）构造 J，J²=−1 ∧ J.adjoint=−J ∧ J·J.adjoint=1。
- **L3b 抽象包装**：`exists_orthogonal_complex_structure_of_even`——有限维实内积空间实维数为偶
  ⟹ 存在正交反对称复结构（`stdOrthonormalBasis` + 重编号）。
- **矩阵层桥接**：`toLpLin_symm_adjoint_eq_transpose`——`(toLpLin 2 2).symm` 把 LinearMap 层的
  adjoint 映到矩阵转置（mathlib 没有，自证；`toLpLin = Matrix.toLin (PiLp.basisFun ...)` 是 rfl）。
- **LinearMap 层主定理**：`exists_orthogonal_J_of_even_multiplicities`——D 对称 + 偶重 ⟹
  ∃ J : End (EuclideanSpace ℝ (Fin n))，J²=−1 ∧ J.adjoint=−J ∧ J·J.adjoint=1 ∧ DJ=JD。
- **矩阵层主定理**：`exists_orthogonal_J_of_even_multiplicities_matrix`——同上，J : Matrix，
  J²=−1 ∧ Jᵀ=−J ∧ J·Jᵀ=1 ∧ DJ=JD。

装配 = 弱版 `exists_J_of_even_multiplicities` 的 diagonalization 路线，Jμ 换强版核心，
多证两条 adjoint 链（`hJp_skew` 分量化 + `hJadj` 复合化）。
-/

open Matrix
open Module

noncomputable section

variable {n : ℕ}

/-! ## L3b 核心：ONB 上辛块构造 -/

/-- **L3b 核心**：内积空间 W 的正交基 `B : OrthonormalBasis (Fin 2 × Fin m) ℝ W` 上
按辛块模式（e₀↦−e₁、e₁↦e₀）构造 J：J²=−1、J.adjoint=−J（反对称）、J·J.adjoint=1（正交）。
预印本 1.27 §2.2 块辛 J 的抽象正交基实现。 -/
theorem orthonormal_block_complex_structure (m : ℕ)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (B : OrthonormalBasis (Fin 2 × Fin m) ℝ W) :
    ∃ J : W →ₗ[ℝ] W, J * J = -1 ∧ J.adjoint = -J ∧ J * J.adjoint = 1 := by
  let b : Basis (Fin 2 × Fin m) ℝ W := B.toBasis
  let f : Fin 2 × Fin m → W := fun p =>
    if h0 : p.1 = 0 then -b ⟨1, p.2⟩ else b ⟨0, p.2⟩
  let J : W →ₗ[ℝ] W := b.constr ℝ f
  have hf0 : ∀ k : Fin m, J (b ⟨0, k⟩) = -b ⟨1, k⟩ := by
    intro k
    change (b.constr ℝ f) (b ⟨0, k⟩) = -b ⟨1, k⟩
    rw [Basis.constr_basis]
    dsimp [f]
  have hf1 : ∀ k : Fin m, J (b ⟨1, k⟩) = b ⟨0, k⟩ := by
    intro k
    change (b.constr ℝ f) (b ⟨1, k⟩) = b ⟨0, k⟩
    rw [Basis.constr_basis]
    dsimp [f]
  -- B（ONB 系）与 b（toBasis）在 rw 匹配下不同（classical 局部实例），先转换到 B 上
  have hJb0 : ∀ k : Fin m, J (B ⟨0, k⟩) = -B ⟨1, k⟩ := by
    intro k
    exact hf0 k
  have hJb1 : ∀ k : Fin m, J (B ⟨1, k⟩) = B ⟨0, k⟩ := by
    intro k
    exact hf1 k
  have hJsq : J * J = -1 := by
    apply b.ext
    intro ⟨a, k⟩
    fin_cases a
    · calc
        (J * J) (b ⟨0, k⟩) = J (J (b ⟨0, k⟩)) := rfl
        _ = J (-b ⟨1, k⟩) := by rw [hf0]
        _ = -(J (b ⟨1, k⟩)) := by simp
        _ = -(b ⟨0, k⟩) := by rw [hf1]
    · calc
        (J * J) (b ⟨1, k⟩) = J (J (b ⟨1, k⟩)) := rfl
        _ = J (b ⟨0, k⟩) := by rw [hf1]
        _ = -b ⟨1, k⟩ := by rw [hf0]
  -- 矩阵元 = 内积 δ 计算（用 toMatrixOrthonormal_apply_apply 避开 repr 求和）
  have hmat : LinearMap.toMatrix b b J = block_sigma m := by
    ext ⟨a, k⟩ ⟨c, l⟩
    change LinearMap.toMatrixOrthonormal B J (a, k) (c, l) = block_sigma m (a, k) (c, l)
    rw [LinearMap.toMatrixOrthonormal_apply_apply]
    fin_cases c
    · change inner ℝ (B (a, k)) (J (B ((0 : Fin 2), l))) =
          block_sigma m (a, k) ((0 : Fin 2), l)
      rw [hJb0]
      fin_cases a <;> by_cases hkl : k = l <;>
        simp [orthonormal_iff_ite.mp B.orthonormal, block_sigma, Matrix.blockDiagonal, sigma2,
          inner_neg_right, hkl]
    · change inner ℝ (B (a, k)) (J (B ((1 : Fin 2), l))) =
          block_sigma m (a, k) ((1 : Fin 2), l)
      rw [hJb1]
      fin_cases a <;> by_cases hkl : k = l <;>
        simp [orthonormal_iff_ite.mp B.orthonormal, block_sigma, Matrix.blockDiagonal, sigma2,
          hkl]
  have hJadj : J.adjoint = -J := by
    apply (LinearMap.toMatrix b b).injective
    calc
      LinearMap.toMatrix b b J.adjoint
          = (LinearMap.toMatrix b b J)ᴴ := by
        rw [LinearMap.toMatrix_adjoint B B J]
      _ = (block_sigma m)ᴴ := by rw [hmat]
      _ = -block_sigma m := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        exact block_sigma_skew m
      _ = -(LinearMap.toMatrix b b J) := by rw [hmat]
      _ = LinearMap.toMatrix b b (-J) := by rw [map_neg]
  have hJorth : J * J.adjoint = 1 := by
    rw [hJadj]
    apply LinearMap.ext
    intro x
    calc
      (J * (-J)) x = J ((-J) x) := rfl
      _ = J (-(J x)) := rfl
      _ = -(J (J x)) := by rw [map_neg]
      _ = -((J * J) x) := rfl
      _ = -((-1 : W →ₗ[ℝ] W) x) := by rw [hJsq]
      _ = -(-x) := rfl
      _ = x := by simp
      _ = (1 : W →ₗ[ℝ] W) x := rfl
  exact ⟨J, hJsq, hJadj, hJorth⟩

/-- **L3b 强版抽象核心**：有限维实内积空间 W 的实维数为偶 ⟹ 存在正交反对称复结构 J。
构造 = `stdOrthonormalBasis`（Gram–Schmidt 存在性）+ 重编号 `Fin 2 × Fin m` + 块辛模式。 -/
theorem exists_orthogonal_complex_structure_of_even {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (h : Even (Module.finrank ℝ W)) :
    ∃ J : W →ₗ[ℝ] W, J * J = -1 ∧ J.adjoint = -J ∧ J * J.adjoint = 1 := by
  classical
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp h
  let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
  let b₂ : OrthonormalBasis (Fin (2 * m)) ℝ W := b₀.reindex (finCongr hm)
  let B : OrthonormalBasis (Fin 2 × Fin m) ℝ W := b₂.reindex finProdFinEquiv.symm
  exact orthonormal_block_complex_structure m B

/-! ## 矩阵层桥接：adjoint ↦ 转置 -/

/-- 桥接：`(toLpLin 2 2).symm`（End(EuclideanSpace) → 矩阵）把 LinearMap 层的 adjoint
映到矩阵转置。mathlib 没有这条，自证：`toLpLin = Matrix.toLin (PiLp.basisFun ...)` 是 rfl，
`Matrix.toLin_symm` 转到 `LinearMap.toMatrix`，再用 `LinearMap.toMatrix_adjoint`
（ONB 版，⋆-代数等价）和 ℝ 上 `Mᴴ = Mᵀ`。 -/
lemma toLpLin_symm_adjoint_eq_transpose (A : Module.End ℝ (EuclideanSpace ℝ (Fin n))) :
    (toLpLin 2 2).symm A.adjoint = ((toLpLin 2 2).symm A)ᵀ := by
  rw [Matrix.toLpLin_eq_toLin]
  rw [Matrix.toLin_symm]
  rw [← EuclideanSpace.basisFun_toBasis]
  rw [LinearMap.toMatrix_adjoint (EuclideanSpace.basisFun (Fin n) ℝ)
    (EuclideanSpace.basisFun (Fin n) ℝ) A]
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]

/-! ## L3-strong：装配（diagonalization 路线，Jμ 换强版） -/

set_option synthInstance.maxHeartbeats 100000 in
-- 原因：子模纤维 PiLp 的 InnerProductSpace / NormedAddCommGroup / FiniteDimensional 实例合成
-- （Fintype (End.Eigenvalues T) 经 Set.Finite.fintype finite_hasEigenvalue + 每个子模的范数/内积链）
-- 单次超过默认 20000 heartbeats，需放宽（数学合法，仅类型类搜索耗时）。
/-- **L3-strong（LinearMap 层主定理）**：D 实对称、每个本征空间偶重数 ⟹
存在正交反对称复结构 J（J²=−1、J.adjoint=−J、J·J.adjoint=1）与 D 对易。
装配同弱版（谱定理 `diagonalization` + 每本征空间放强版 Jμ）。
**注意（实例菱形教训）**：`Jp.adjoint = -Jp` 这条语句**本身定不上型**——子模纤维 PiLp 上
`adjoint` 走的实例栈（`PiLp.normedAddCommGroup → InnerProductSpace.toNormedSpace`）与 `-Jp`
的栈（`WithLp.instAddCommGroup / instModule`）是真菱形（不 defeq），EuclideanSpace（`fun _ => ℝ`）
那条栈被对齐过所以没事。绕法：Jp 层只证 inner 斜对称 `∀ x y, ⟪Jp x, y⟫ = ⟪x, -(Jp y)⟫`（不出现
`Jp.adjoint`），J 层用 `eq_adjoint_iff` + 等距保内积推到 `J.adjoint = -J`。 -/
theorem exists_orthogonal_J_of_even_multiplicities (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsSymm)
    (heven : ∀ mu : ℝ, Even (Module.finrank ℝ (Module.End.eigenspace D.mulVecLin mu))) :
    ∃ J : Module.End ℝ (EuclideanSpace ℝ (Fin n)),
      J * J = -1 ∧ J.adjoint = -J ∧ J * J.adjoint = 1 ∧
        D.toEuclideanLin * J = J * D.toEuclideanLin := by
  classical
  let hT : D.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hD
  -- 每个本征空间上的正交反对称复结构（强版，正交基构造）
  let Jμ : ∀ μ : Module.End.Eigenvalues D.toEuclideanLin,
      Module.End.eigenspace D.toEuclideanLin μ →ₗ[ℝ] Module.End.eigenspace D.toEuclideanLin μ :=
    fun μ => Classical.choose (exists_orthogonal_complex_structure_of_even
      (W := Module.End.eigenspace D.toEuclideanLin μ)
      (by simpa [finrank_eigenspace_mulVecLin_eq D (μ : ℝ)] using heven (μ : ℝ)))
  have hJμ : ∀ μ : Module.End.Eigenvalues D.toEuclideanLin,
      (Jμ μ) * (Jμ μ) = -1 ∧ (Jμ μ).adjoint = -Jμ μ ∧ (Jμ μ) * (Jμ μ).adjoint = 1 := fun μ =>
    Classical.choose_spec (exists_orthogonal_complex_structure_of_even
      (W := Module.End.eigenspace D.toEuclideanLin μ)
      (by simpa [finrank_eigenspace_mulVecLin_eq D (μ : ℝ)] using heven (μ : ℝ)))
  have hJμ_sq : ∀ μ : Module.End.Eigenvalues D.toEuclideanLin, (Jμ μ) * (Jμ μ) = -1 :=
    fun μ => (hJμ μ).1
  have hJμ_skew : ∀ μ : Module.End.Eigenvalues D.toEuclideanLin, (Jμ μ).adjoint = -Jμ μ :=
    fun μ => (hJμ μ).2.1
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
        rw [← hJμ_sq μ]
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
  -- Jp 的分量公式（hJp_skew 用）
  have hJp_apply : ∀ (x : PiLp 2 (fun μ : Module.End.Eigenvalues D.toEuclideanLin =>
        Module.End.eigenspace D.toEuclideanLin μ)) μ,
      (Jp x) μ = (Jμ μ) (x μ) := by
    intro x μ
    dsimp [Jp]
    simp [Jp', LinearMap.pi_apply]
  -- 强版新增：Jp 层 inner 斜对称（不写 Jp.adjoint 等式——子模纤维 PiLp 实例栈菱形，Eq 定不上型）
  have hJp_skew_inner : ∀ x y, inner ℝ (Jp x) y = inner ℝ x (-(Jp y)) := by
    intro x y
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro μ hμ
    calc
      inner ℝ ((Jp x) μ) (y μ) = inner ℝ ((Jμ μ) (x μ)) (y μ) := by rw [hJp_apply]
      _ = inner ℝ (x μ) ((Jμ μ).adjoint (y μ)) := by
        rw [← LinearMap.adjoint_inner_right]
      _ = inner ℝ (x μ) (-(Jμ μ) (y μ)) := by rw [hJμ_skew, LinearMap.neg_apply]
      _ = -inner ℝ (x μ) ((Jμ μ) (y μ)) := by rw [inner_neg_right]
      _ = -inner ℝ (x μ) ((Jp y) μ) := by rw [hJp_apply]
      _ = inner ℝ (x μ) (-(Jp y) μ) := by rw [← inner_neg_right]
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
  -- 强版新增：J.adjoint = -J
  -- E 层（实例栈已对齐）用 eq_adjoint_iff 转 inner，经等距保内积 + hJp_skew_inner 逐层推。
  have hJadj : J.adjoint = -J := by
    apply Eq.symm
    rw [LinearMap.eq_adjoint_iff]
    intro v w
    calc
      inner ℝ ((-J) v) w = inner ℝ (-(J v)) w := rfl
      _ = -inner ℝ (J v) w := by rw [inner_neg_left]
      _ = -inner ℝ (hT.diagonalization.symm (Jp (hT.diagonalization v))) w := by
        dsimp [J]
      _ = -inner ℝ (Jp (hT.diagonalization v)) (hT.diagonalization w) := by
        rw [← LinearIsometryEquiv.symm_apply_apply hT.diagonalization w]
        rw [LinearIsometryEquiv.inner_map_map hT.diagonalization.symm
          (Jp (hT.diagonalization v)) (hT.diagonalization w)]
        rw [LinearIsometryEquiv.apply_symm_apply]
      _ = inner ℝ (hT.diagonalization v) (Jp (hT.diagonalization w)) := by
        rw [hJp_skew_inner, inner_neg_right, neg_neg]
      _ = inner ℝ v (hT.diagonalization.symm (Jp (hT.diagonalization w))) := by
        rw [← LinearIsometryEquiv.inner_map_map hT.diagonalization v
          (hT.diagonalization.symm (Jp (hT.diagonalization w)))]
        rw [LinearIsometryEquiv.apply_symm_apply]
      _ = inner ℝ v (J w) := by
        dsimp [J]
  -- J·J.adjoint = 1（由 J²=−1 + 反对称直接推出）
  have hJorth : J * J.adjoint = 1 := by
    rw [hJadj]
    apply LinearMap.ext
    intro x
    calc
      (J * (-J)) x = J ((-J) x) := rfl
      _ = J (-(J x)) := rfl
      _ = -(J (J x)) := by rw [map_neg]
      _ = -((J * J) x) := rfl
      _ = -((-1 : Module.End ℝ (EuclideanSpace ℝ (Fin n))) x) := by rw [hJsq]
      _ = -(-x) := rfl
      _ = x := by simp
      _ = (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n))) x := rfl
  exact ⟨J, hJsq, hJadj, hJorth, hJcomm⟩

/-- **L3-strong（矩阵层主定理）**：D 实对称、每个本征空间偶重数 ⟹ 存在矩阵 J，
J²=−1、Jᵀ=−J、J·Jᵀ=1、DJ=JD。由 LinearMap 层主定理经 `(toLpLin 2 2).symm` 转回矩阵层，
反对称用桥接 `toLpLin_symm_adjoint_eq_transpose`。 -/
theorem exists_orthogonal_J_of_even_multiplicities_matrix (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsSymm)
    (heven : ∀ mu : ℝ, Even (Module.finrank ℝ (Module.End.eigenspace D.mulVecLin mu))) :
    ∃ J : Matrix (Fin n) (Fin n) ℝ, J * J = -1 ∧ Jᵀ = -J ∧ J * Jᵀ = 1 ∧ D * J = J * D := by
  classical
  obtain ⟨J, hJsq, hJskew, hJorth, hJcomm⟩ :=
    exists_orthogonal_J_of_even_multiplicities D hD heven
  let Jmat : Matrix (Fin n) (Fin n) ℝ := (toLpLin 2 2).symm J
  refine ⟨Jmat, ?_, ?_, ?_, ?_⟩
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
  · change ((toLpLin 2 2).symm J)ᵀ = -((toLpLin 2 2).symm J)
    rw [← toLpLin_symm_adjoint_eq_transpose J]
    rw [hJskew]
    rw [map_neg]
  · change ((toLpLin 2 2).symm J) * ((toLpLin 2 2).symm J)ᵀ = 1
    rw [← toLpLin_symm_adjoint_eq_transpose J]
    rw [← toLpLin_symm_comp (p := 2) (q := 2) (r := 2) J J.adjoint]
    have hJorth_comp : J ∘ₗ J.adjoint = 1 := by
      apply LinearMap.ext
      intro v
      change (J * J.adjoint) v = (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n))) v
      rw [hJorth]
    rw [hJorth_comp]
    change (toLpLin 2 2).symm LinearMap.id = 1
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
