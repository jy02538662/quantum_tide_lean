# quantum_tide_lean

[![Lean Action CI](https://github.com/jy02538662/quantum_tide_lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/jy02538662/quantum_tide_lean/actions/workflows/lean_action_ci.yml)

Lean 4 formal verification for the **Quantum Tide Theory**. Modules follow the formalization roadmap and are compiled independently, each released separately (Zenodo DOI).

> **Entry point**: the full map of the theory — all 93 Zenodo records and the six code repositories — is the [Quantum Tide Theory 3.0 Preprint Navigation Guide](https://doi.org/10.5281/zenodo.25871357) (DOI 10.5281/zenodo.25871357).

> **Status (2026-01-01)**: three signature theorems — **M1 intrinsic Kramers even multiplicity**, **M3 C₂(z) even-m selection rule**, **M16 Standard-Model one-generation content uniqueness (a new theorem)** — plus three warm-ups (W1/W2/W3) all pass the Lean 4 kernel. `lake build`: **18,469 jobs, all green, zero warnings, zero `sorry`**. Per the roadmap §3, closing M16 marks the Lean main line "essentially done"; the remaining budget shifts to the experimental-group interface and mathematical review.

## Toolchain

- Lean 4 (v4.37.1, managed by elan)
- Mathlib (rev `v4.37.1`, pinned in lake-manifest)
- Build: `lake build`

## Scope statement (repeated in every module README and file header)

**Formal verification verifies the deduction, not the physical validity of the axioms/definitions** (that gate belongs to experiment). Only theorems are formalized; numerical candidates (207 / κ / c* / 40.7 meV, etc.) never enter Lean.

## Module status (2026-01-01)

| Module | Content | Status |
| --- | --- | --- |
| W1 | S₃ has exactly 3 conjugacy classes (`decide`, kernel-checkable) | ✅ compiled |
| W2 | Spectral identity 4−δ² = (2+δ)·λ_min (`ring`) | ✅ compiled |
| W3 | Integer solution family of e^{3ih}=s (3h = 2πk / π(1+2k′)) + 9 branches with representatives {0,1,2} + **minimal-norm/minimal-winding unique solution = diag(0, π/3, π/3)** (`decide` closed-proposition enumeration + π²/9 scaling bridge) | ✅ compiled |
| M1 | **Intrinsic Kramers even multiplicity (fully closed)**: L1–L8 chain + main theorem `intrinsic_kramers_even_multiplicity` (J²=−I, JD=DJ ⟹ every real eigenvalue has even multiplicity) + corollary `even_dim_of_j_sq_neg_one` (J²=−1 ⟹ n even) + blueprint-grade physical-context wrapper `intrinsic_kramers_even_multiplicity_full` | ✅ compiled |
| M2 | **Self-dual ⟺ antiunitary T′ (L1+L2+L3 fully closed)**: L1 `skew_two_by_two_sq_neg_one_eq_sigma` (2×2 real antisymmetric J with J²=−1 ⟹ J=±σ, unique up to sign) + L2 `block_sigma`/`construction_complex_structure` (construction side J=V(diag⊕σ)Vᵀ) + **L3 converse `exists_complex_structure_of_even` (even finrank ⟹ ∃J, abstract core) + `exists_J_of_even_multiplicities` (D symmetric + even multiplicities ⟹ ∃J with J²=−1, JD=DJ)** — with M1 this closes the equivalence both ways | ✅ compiled |
| M2-strong | **Strong L3 (orthogonal antisymmetric, fully closed)**: `orthonormal_block_complex_structure` + `exists_orthogonal_complex_structure_of_even` + `toLpLin_symm_adjoint_eq_transpose` + **`exists_orthogonal_J_of_even_multiplicities` (LinearMap layer) + `exists_orthogonal_J_of_even_multiplicities_matrix` (matrix layer: Jᵀ=−J, J·Jᵀ=1)** | ✅ compiled |
| M3 | **C₂(z) even-m selection rule (B0–B6 main line fully closed)**: B0–B3 (`M3_C2zParity.lean`) `c2` ((x,y,z)↦(−x,−y,z), constructed coordinate-wise) + involution `c2_comp_c2`/`c2_symm_self` + measure-preservation `c2_measurePreserving` + **abstract inversion selection rule `integral_mul_eq_zero_of_antipodal` (measure-preserving e, f anti-invariant, g invariant ⟹ ∫f·g=0, PR candidate) + ℝ³ monopole moment `integral_eq_zero_of_c2_odd`**; B4–B6 (`M3_Weight.lean`) **S¹ circle action `rotate`/`IsWeight m` (built via `MvPolynomial.aeval` + full group-law closure) + parity = weight corollary `c2_smul_weight` (IsWeight m p ⟹ R_π p = (−1)^m • p) + even-m selection rule `integral_eq_zero_of_c2_odd_weight_even` + vertical odd-m version `integral_eq_zero_of_c2_even_weight_odd`** (preprint 1.26 Theorem 1 + Corollary 2). B7 (weight generators / HarmonicPolynomial / Δ_{S²} identification) deferred to a separate project | ✅ compiled |
| M16 | **SM one-generation content uniqueness (a new theorem, fully closed)**: T0 (SM five anomalies all zero, Slots/Content two-layer model) + L1 (`n12_even_of_doublet_pair`) + L2/L7 (parity counting `odd_sum_iff_odd_length` + **Witten-even automatic `wittenOK_of_parity_su2u1`**) + L3 (six-type decomposition + five-equation extraction + P1 + `structure_of_dim_le_fifteen` with three-branch case analysis + three arrow-shaped exclusion lemmas) + **T1 main theorem `content_dim_ge_fifteen`** (multiplicity ≤2 + parity + five equations + chirality + contains a doublet ⟹ **dim ≥ 15**) + `content_dim_eq_fifteen_shape` (dim = 15 ⟹ the type multiset = the SM type or its global conjugate) + **L4 cubic equation `pair_cubic_family`** (x+y = 2a ∧ x³+y³ = 56a³ ∧ a ≠ 0 ⟹ {x,y} = {4a,−2a}) + **T2 two n-value families `content_family`** (dim = 15 ⟹ ∃ odd a, slot n-values = {a, −3a, 4a, −2a, −6a}, an unbounded one-parameter family in \|n\|) + **T3 minimal-magnitude theorem `minimal_magnitude`/`minimal_magnitude_param`** (minimal magnitude ⟹ Σ\|n\| = 16 ⟹ a = ±1) + L6 reflection-method check `four_minimal_solutions_verified` | ✅ compiled |

**M1 key finding** (stronger than the blueprint): even multiplicity needs neither D symmetric nor J antisymmetric/orthogonal — only J²=−1 and JD=DJ; the blueprint L5/L6 (spectral theorem) is unnecessary. The abstract core `even_finrank_of_complex_structure` (complex structure ⟹ even real dimension) is exported and reused by M2.

**M2-strong key lesson (instance diamond)**: `Jp.adjoint = -Jp` on the submodule fiber PiLp does not typecheck as a statement — the adjoint instance stack (PiLp.normedAddCommGroup → InnerProductSpace.toNormedSpace) and the stack of `-Jp` (WithLp.instAddCommGroup / instModule) form a genuine diamond, not defeq. Workaround: on the Jp layer only prove inner-product skew-symmetry (never mentioning `Jp.adjoint`); on the J layer use `eq_adjoint_iff` + isometry-preserves-inner-product. See the file header and docstrings of M2_Strong.lean.

**M16 honest boundary (three tiers, consistent with preprint 1.35-1)**:
- T1's input includes **multiplicity ≤ 2 (C1, a genuine constraint)** — the counterexample `exoticContent` (a chiral solution of dim 11, all 7 properties machine-verified) shows it is not removable; without the multiplicity bound, "dim ≥ 15" is false.
- T3's "minimal magnitude / minimal winding" principle is itself a **candidate tier** and does not enter Lean — Lean only proves the conditional theorem "if the magnitude is required minimal, then a = ±1".
- No upper-bound truncation in |n|: the two n-value families are solved purely algebraically as a one-parameter family (stronger than the bounded enumeration of the source script).

**M16 key finding (silent pruning in the source script)**: the source script `exp_C1_flavor_anomaly_enumeration` performed a partial SU(3)²U(1) check before the (3̄,1) loop that **structurally excluded all (3̄,2)/(3̄,1)-type solutions**. The Lean full theorem shows the algebraic minimal solutions are actually **4 (up to list permutation)**: {(3,2)-type, (3̄,2)-type} × {positive, negative} — 2 up to global conjugation; the source script's "exactly 2 minimal solutions" holds within the (3,2) sector. What physically excludes the (3̄,2) branch is the **Yukawa content convention (u_R ∈ (3,1), not (3̄,1))**, not the anomaly equations — the script's conclusion is unchanged, but the exclusion reason goes from a (buggy) silent pruning to an (explicit, conventional) input. A positive case of "formalization exposes hidden assumptions".

Build: `lake build` (18,469 jobs, all green, zero warnings, zero `sorry`). Module files use `module` + `@[expose] public section` headers; cross-module import works.

## Directory structure

- `QuantumTideLean/` module files:
  - `Basic.lean`
  - `W1_S3Conjugacy.lean` (S₃ conjugacy classes)
  - `W2_SpectralIdentity.lean` (spectral identity)
  - `W3_RhoColor.lean` (e^{3ih}=s solution family + minimal winding)
  - `M1_Kramers.lean` (intrinsic Kramers even multiplicity)
  - `M2_SelfDual.lean` (self-dual ⟺ antiunitary T′, unique up to sign)
  - `M2_Strong.lean` (orthogonal antisymmetric strong version)
  - `M3_C2zParity.lean` (C₂ definition + inversion selection rule)
  - `M3_Weight.lean` (S¹ weights + even-m selection rule)
  - `M16_SMContentUniqueness.lean` (SM content uniqueness, two-layer model)
- Naming convention aligned with the formalization roadmap §4 (module names ↔ source script names)

## License

MIT License (see LICENSE) — the code and proofs are free to use / modify / redistribute with the copyright notice retained. The mathlib dependency is Apache-2.0; this repository only imports it without copying its code, and the two licenses are compatible. If lemmas are later submitted as Mathlib PRs, that part will be licensed separately under mathlib's Apache-2.0.

**Related**: preprint *Three Theorems of Quantum Tide in Lean 4 Formal Verification: Intrinsic Kramers Degeneracy, C₂(z) Even m Selection Rule, and Standard Model Content Uniqueness* — DOI [10.5281/zenodo.25867289](https://doi.org/10.5281/zenodo.25867289). Archived copy of this repository: [10.5281/zenodo.25866432](https://doi.org/10.5281/zenodo.25866432).
