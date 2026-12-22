/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.Nat
import Math3.Core
import Math3.N7.Ch02HilbertSpaces
import Math3.N7.Ch09CompactFredholm

/-!
# N7 Chapter 10: The spectral theorem for compact operators

The statements of Chapter 10 of N7 Functional Analysis. The chapter shows that a compact self-
adjoint operator on a Hilbert space is diagonal: it has an orthonormal system of eigenvectors
whose eigenvalues tend to `0`. It then gives the min-max principle, the square root, the singular
values and the Schmidt expansion, the Hilbert-Schmidt and the trace class operators, and the
string as an example.

The eigenvalues `μ_1, μ_2, …` form a finite or infinite list. In Lean the list is a function on an
initial part `I` of the natural numbers, so the first index is `0`. `CstSystem T I μ e` says that
the numbers `μ_n` and the vectors `e_n` are as in the spectral theorem.

Not stated here:

* `prop:cst-volterra-norm`, `prop:cst-min-kernel`: Mathlib has no completeness of the systems
  `√2 cos((n - 1/2) π x)` and `√2 sin((n - 1/2) π x)` in `L²[0, 1]`.
* `thm:cst-hilbert-schmidt-kernel`: Mathlib has no integral operators with a kernel in `L²` and no
  complete system of products in `L²([0, 1]²)`.
* `thm:cst-mercer`, `thm:cst-hilbert-schmidt-solution`: Mathlib has no Mercer theorem, and both
  need continuous representatives of eigenfunctions in `L²[a, b]`.
* `prop:cst-sturm-liouville`, `prop:cst-strm-minmax`: they rest on the theory of regular
  Sturm-Liouville problems of N4 Chapter 8, which Mathlib does not have.
-/

namespace Math3.N7

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

universe u v w w'

section Spectral

variable {𝕜 : Type u} [RCLike 𝕜] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-! ### The spectral theorem -/

/-- **Proposition (an eigenvalue of largest modulus).** Let `H ≠ 0` be a Hilbert space, and let
`T ∈ B(H)` be compact and self-adjoint. Then `‖T‖` or `-‖T‖` is an eigenvalue of `T`. -/
@[book "prop:cst-norm-eigenvalue"]
theorem cst_norm_eigenvalue [CompleteSpace H] [Nontrivial H] {T : H →L[𝕜] H}
    (hT : IsCompactOperator T) (hs : IsSelfAdjoint T) :
    (∃ x, x ≠ 0 ∧ T x = ((‖T‖ : ℝ) : 𝕜) • x) ∨ ∃ x, x ≠ 0 ∧ T x = ((-‖T‖ : ℝ) : 𝕜) • x := by
  rcases eq_or_ne T 0 with rfl | hT0
  · obtain ⟨x, hx⟩ := exists_ne (0 : H)
    refine Or.inl ⟨x, hx, ?_⟩
    rw [norm_zero, RCLike.ofReal_zero, zero_smul, zero_apply]
  have h0 : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  by_contra h
  rw [not_or] at h
  have key : ∀ r : ℝ, r ≠ 0 → (¬ ∃ x, x ≠ 0 ∧ T x = (r : 𝕜) • x) →
      algebraMap ℝ 𝕜 r ∈ resolventSet 𝕜 T := fun r hr h1 => by
    refine (hT.hasEigenvalue_or_mem_resolventSet
      ((map_ne_zero (algebraMap ℝ 𝕜)).mpr hr)).resolve_left fun h2 => h1 ?_
    obtain ⟨x, hx⟩ := h2.exists_hasEigenvector
    exact ⟨x, hx.2, Module.End.mem_eigenspace_iff.mp hx.1⟩
  have h3 := key (-‖T‖) (neg_ne_zero.mpr h0.ne') h.2
  rw [map_neg] at h3
  obtain ⟨ε, hε, h4⟩ :=
    T.abs_rayleighQuotient_le_of_norm_mem_resolventSet (key ‖T‖ h0.ne' h.1) h3
  have h5 : ‖T‖ ≤ ‖T‖ - ε :=
    (T.norm_eq_iSup_rayleighQuotient hs.isSymmetric).le.trans (ciSup_le h4)
  linarith

/-- **Proposition (invariant orthogonal complements).** Let `T ∈ B(H)` be self-adjoint, and let `E`
be a subspace of `H` with `T(E) ⊆ E`. Then `T(E^⊥) ⊆ E^⊥`. If moreover `T` is compact, then the
restriction of `T` to the closed subspace `E^⊥` is a compact self-adjoint operator on the Hilbert
space `E^⊥`. -/
@[book "prop:cst-invariant"]
theorem cst_invariant [CompleteSpace H] {T : H →L[𝕜] H} (hs : IsSelfAdjoint T)
    {E : Submodule 𝕜 H} (hE : ∀ x ∈ E, T x ∈ E) :
    (∀ y ∈ Eᗮ, T y ∈ Eᗮ) ∧
    ∃ S : Eᗮ →L[𝕜] Eᗮ, (∀ y, (S y : H) = T y) ∧ IsSelfAdjoint S ∧
      (IsCompactOperator T → IsCompactOperator S) := by
  have h1 : ∀ y ∈ Eᗮ, T y ∈ Eᗮ := fun y hy x hx => by
    have h2 := hs.isSymmetric x y
    change ⟪T x, y⟫_𝕜 = ⟪x, T y⟫_𝕜 at h2
    rw [← h2]
    exact hy _ (hE x hx)
  refine ⟨h1, T.restrict h1, fun y => rfl, ?_, fun hT => hT.restrict' h1⟩
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y => ?_
  exact hs.isSymmetric (x : H) (y : H)

/-- A positive function on `ι` with only finitely many values above each `ε > 0` can be put in
decreasing order. -/
private theorem cst_sort {ι : Type w} {f : ι → ℝ} (h0 : ∀ i, 0 < f i)
    (h : ∀ ε, 0 < ε → {i | ε ≤ f i}.Finite) :
    ∃ (I : Set ℕ) (e : I ≃ ι), IsLowerSet I ∧ ∀ m n : I, m ≤ n → f (e n) ≤ f (e m) := by
  have hc : Countable ι := by
    refine countable_univ_iff.mp (Countable.mono (fun i _ => ?_)
      (countable_iUnion fun n : ℕ => (h (1 / ((n : ℝ) + 1)) (by positivity)).countable))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (h0 i)
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  obtain ⟨g, hg⟩ := exists_injective_nat ι
  let lt : ι → ι → Prop := fun i j => f j < f i ∨ (f i = f j ∧ g i < g j)
  have htr : ∀ i j k, lt i j → lt j k → lt i k := by
    rintro i j k (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
    · exact Or.inl (h3.trans h1)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1 ▸ h3)
    · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩
  have hirr : ∀ i, ¬ lt i i := by
    rintro i (h1 | ⟨-, h1⟩)
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h1
  have htot : ∀ i j, i ≠ j → lt i j ∨ lt j i := fun i j hij => by
    rcases lt_trichotomy (f i) (f j) with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · rcases lt_or_gt_of_ne (hg.ne hij) with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inl (Or.inl h1)
  have hfin : ∀ j, {i | lt i j}.Finite := fun j => (h (f j) (h0 j)).subset fun i hi =>
    hi.elim (fun h1 => h1.le) fun h1 => h1.1.ge
  let r : ι → ℕ := fun j => {i | lt i j}.ncard
  have hmono : ∀ i j, lt i j → r i < r j := fun i j hij =>
    ncard_lt_ncard ⟨fun k hk => htr k i j hk hij, fun h1 => hirr i (h1 hij)⟩ (hfin j)
  have hinj : Function.Injective r := fun i j hij => by
    by_contra h1
    rcases htot i j h1 with h2 | h2
    · exact (hmono i j h2).ne hij
    · exact (hmono j i h2).ne hij.symm
  have hstep : ∀ n j, r j = n + 1 → ∃ i, r i = n := fun n j hj => by
    have hne : {i | lt i j}.Nonempty := by
      refine nonempty_of_ncard_ne_zero ?_
      change r j ≠ 0
      omega
    obtain ⟨i, hi, hmax⟩ := exists_max_image _ r (hfin j) hne
    have h1 : {k | lt k j} = insert i {k | lt k i} := by
      refine Subset.antisymm (fun k hk => ?_) (insert_subset hi fun k hk => htr k i j hk hi)
      rcases eq_or_ne k i with rfl | hki
      · exact mem_insert _ _
      · refine mem_insert_of_mem _ ((htot k i hki).resolve_right fun h2 => ?_)
        exact absurd (hmono i k h2) (not_lt.mpr (hmax k hk))
    have h2 : r j = r i + 1 := by
      change {k | lt k j}.ncard = _
      rw [h1, ncard_insert_of_notMem (hirr i) (hfin i)]
    exact ⟨i, by omega⟩
  have hlow : ∀ n, n ∈ range r → ∀ m ≤ n, m ∈ range r := by
    intro n
    induction n with
    | zero => exact fun h1 m hm => Nat.le_zero.mp hm ▸ h1
    | succ n ih =>
      rintro ⟨j, hj⟩ m hm
      rcases Nat.le_succ_iff.mp hm with h1 | rfl
      · obtain ⟨i, hi⟩ := hstep n j hj
        exact ih ⟨i, hi⟩ m h1
      · exact ⟨j, hj⟩
  refine ⟨range r, (Equiv.ofInjective r hinj).symm, fun a b hab ha => hlow a ha b hab,
    fun m n hmn => ?_⟩
  by_contra h1
  have h2 := hmono _ _ (Or.inl (not_le.mp h1))
  rw [Equiv.apply_ofInjective_symm hinj, Equiv.apply_ofInjective_symm hinj] at h2
  exact absurd h2 (not_lt.mpr hmn)

/-- The numbers `μ_n` and the vectors `e_n` are a system for `T` as in the spectral theorem. The set
`I` of the indices is `{0, …, N - 1}` or the set of all natural numbers. The `e_n` are orthonormal,
`T e_n = μ_n e_n` with real `μ_n ≠ 0`, the numbers `|μ_n|` decrease, and
`T x = ∑ μ_n ⟨e_n, x⟩ e_n` for each `x`. -/
structure CstSystem (T : H →L[𝕜] H) (I : Set ℕ) (μ : I → ℝ) (e : I → H) : Prop where
  /-- The indices are an initial part of the natural numbers. -/
  lower : IsLowerSet I
  /-- The vectors are orthonormal. -/
  orthonormal : Orthonormal 𝕜 e
  /-- The numbers are not zero. -/
  ne_zero : ∀ n, μ n ≠ 0
  /-- The vectors are eigenvectors. -/
  apply_eq : ∀ n, T (e n) = (μ n : 𝕜) • e n
  /-- The absolute values of the numbers decrease. -/
  antitone : ∀ m n, m ≤ n → |μ n| ≤ |μ m|
  /-- The expansion of `T`. -/
  hasSum : ∀ x, HasSum (fun n => ((μ n : 𝕜) * ⟪e n, x⟫_𝕜) • e n) (T x)

/-- A compact operator has only finitely many orthonormal eigenvectors with `|μ| ≥ ε`. -/
private theorem cst_finite {ι : Type w} {T : H →L[𝕜] H} (hT : IsCompactOperator T) {μ : ι → ℝ}
    {e : ι → H} (he : Orthonormal 𝕜 e) (h : ∀ n, T (e n) = (μ n : 𝕜) • e n) {ε : ℝ} (hε : 0 < ε) :
    {n | ε ≤ |μ n|}.Finite := by
  by_contra hinf
  let g := Set.Infinite.natEmbedding _ hinf
  refine fred_seq_false hT (x := fun k => e (g k)) (R := 1) hε (fun n => (he.1 _).le)
    fun j k hjk => ?_
  have h1 : (g k : ι) ≠ g j := fun h2 => hjk.ne' (g.injective (Subtype.ext h2))
  have h2 : ε ≤ |μ (g k)| := (g k).2
  have h3 : ‖T (e (g k)) - T (e (g j))‖ ^ 2 = |μ (g k)| ^ 2 + |μ (g j)| ^ 2 := by
    rw [h, h, norm_sub_sq (𝕜 := 𝕜), inner_smul_left, inner_smul_right, he.2 h1, mul_zero, mul_zero,
      map_zero, mul_zero, sub_zero, norm_smul, norm_smul, he.1, he.1, mul_one, mul_one,
      RCLike.norm_ofReal, RCLike.norm_ofReal]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h3]
  have h4 : ε ^ 2 ≤ |μ (g k)| ^ 2 := pow_le_pow_left₀ hε.le h2 2
  linarith [sq_nonneg |μ (g j)|]

/-- For an orthonormal family of eigenvectors, `⟨e_n, T x⟩ = μ_n ⟨e_n, x⟩`. -/
private theorem cst_inner [CompleteSpace H] {ι : Type w} {T : H →L[𝕜] H} (hs : IsSelfAdjoint T)
    {μ : ι → ℝ} {e : ι → H} (h : ∀ n, T (e n) = (μ n : 𝕜) • e n) (n : ι) (x : H) :
    ⟪e n, T x⟫_𝕜 = (μ n : 𝕜) * ⟪e n, x⟫_𝕜 := by
  have h1 := hs.isSymmetric (e n) x
  change ⟪T (e n), x⟫_𝕜 = ⟪e n, T x⟫_𝕜 at h1
  rw [← h1, h, inner_smul_left, RCLike.conj_ofReal]

/-- The part of `x` in the closed span of an orthonormal family. -/
private theorem cst_project [CompleteSpace H] {ι : Type w} {e : ι → H} (he : Orthonormal 𝕜 e)
    (x : H) : ∃ p, HasSum (fun n => ⟪e n, x⟫_𝕜 • e n) p ∧ ∀ n, ⟪e n, x - p⟫_𝕜 = 0 := by
  classical
  have h1 : Summable fun n => ⟪e n, x⟫_𝕜 • e n :=
    (he.orthogonalFamily.summable_iff_norm_sq_summable fun n => ⟪e n, x⟫_𝕜).mpr
      (he.inner_products_summable x)
  obtain ⟨p, hp⟩ := h1
  refine ⟨p, hp, fun n => ?_⟩
  have h2 := hp.mapL (innerSL 𝕜 (e n))
  have h3 : HasSum (fun m => innerSL 𝕜 (e n) (⟪e m, x⟫_𝕜 • e m)) ⟪e n, x⟫_𝕜 := by
    refine (hasSum_ite_eq n ⟪e n, x⟫_𝕜).congr_fun fun m => ?_
    rw [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.mp he]
    split_ifs with h4 h5 h5
    · rw [mul_one, h4]
    · exact absurd h4.symm h5
    · exact absurd h5.symm h4
    · exact mul_zero _
  have h4 : ⟪e n, p⟫_𝕜 = ⟪e n, x⟫_𝕜 := h2.unique h3
  rw [inner_sub_right, h4, sub_self]

/-- A compact self-adjoint operator has a system as in the spectral theorem. -/
theorem cst_exists_system [CompleteSpace H] {T : H →L[𝕜] H} (hT : IsCompactOperator T)
    (hs : IsSelfAdjoint T) : ∃ (I : Set ℕ) (μ : I → ℝ) (e : I → H), CstSystem T I μ e := by
  let J := {ν : 𝕜 // ν ≠ 0 ∧ Module.End.HasEigenvalue (T : Module.End 𝕜 H) ν}
  have hf : ∀ ν : J, FiniteDimensional 𝕜 (Module.End.eigenspace (T : Module.End 𝕜 H) (ν : 𝕜)) :=
    fun ν => T.finite_dimensional_eigenspace hT ν ν.2.1
  let ι := Σ ν : J, Fin (Module.finrank 𝕜 (Module.End.eigenspace (T : Module.End 𝕜 H) (ν : 𝕜)))
  let v : ι → H := fun a => (stdOrthonormalBasis 𝕜
    (Module.End.eigenspace (T : Module.End 𝕜 H) (a.1 : 𝕜)) a.2 : H)
  have hv : Orthonormal 𝕜 v := by
    have h1 : OrthogonalFamily 𝕜
        (fun ν : J => Module.End.eigenspace (T : Module.End 𝕜 H) (ν : 𝕜))
        fun ν => (Module.End.eigenspace (T : Module.End 𝕜 H) (ν : 𝕜)).subtypeₗᵢ :=
      hs.isSymmetric.orthogonalFamily_eigenspaces.comp Subtype.coe_injective
    exact h1.orthonormal_sigma_orthonormal fun ν => (stdOrthonormalBasis 𝕜 _).orthonormal
  have hre : ∀ ν : J, ((RCLike.re (ν : 𝕜) : ℝ) : 𝕜) = ν := fun ν =>
    RCLike.conj_eq_iff_re.mp (hs.isSymmetric.conj_eigenvalue_eq_self ν.2.2)
  let m : ι → ℝ := fun a => RCLike.re (a.1 : 𝕜)
  have hm : ∀ a, T (v a) = (m a : 𝕜) • v a := fun a => by
    rw [hre a.1]
    exact Module.End.mem_eigenspace_iff.mp (stdOrthonormalBasis 𝕜
      (Module.End.eigenspace (T : Module.End 𝕜 H) (a.1 : 𝕜)) a.2).2
  have hm0 : ∀ a, m a ≠ 0 := fun a h1 => a.1.2.1 (by
    rw [← hre a.1]
    change ((m a : ℝ) : 𝕜) = 0
    rw [h1, RCLike.ofReal_zero])
  obtain ⟨I, σ, hI, hσ⟩ := cst_sort (f := fun a => |m a|) (fun a => abs_pos.mpr (hm0 a))
    fun ε hε => cst_finite hT hv hm hε
  have hker : ∀ x, (∀ a, ⟪v a, x⟫_𝕜 = 0) → T x = 0 := fun x hx => by
    have h1 : T x ∈ (⨆ ν, Module.End.eigenspace (T : Module.End 𝕜 H) ν)ᗮ := by
      rw [← Submodule.iInf_orthogonal]
      refine (Submodule.mem_iInf _).mpr fun ν y hy => ?_
      have h2 : T y = ν • y := Module.End.mem_eigenspace_iff.mp hy
      have h3 := hs.isSymmetric y x
      change ⟪T y, x⟫_𝕜 = ⟪y, T x⟫_𝕜 at h3
      rw [← h3, h2, inner_smul_left]
      rcases eq_or_ne ν 0 with rfl | hν
      · rw [map_zero, zero_mul]
      rcases eq_or_ne y 0 with rfl | hy0
      · rw [inner_zero_left, mul_zero]
      let ν' : J := ⟨ν, hν, Module.End.hasEigenvalue_of_hasEigenvector ⟨hy, hy0⟩⟩
      have h4 := (stdOrthonormalBasis 𝕜
        (Module.End.eigenspace (T : Module.End 𝕜 H) (ν' : 𝕜))).sum_repr ⟨y, hy⟩
      have h5 : y = ∑ i, (stdOrthonormalBasis 𝕜 (Module.End.eigenspace
          (T : Module.End 𝕜 H) (ν' : 𝕜))).repr ⟨y, hy⟩ i • v ⟨ν', i⟩ := by
        have h6 := congrArg (Submodule.subtype _) h4
        rw [map_sum] at h6
        exact h6.symm
      rw [h5, sum_inner, Finset.sum_eq_zero, mul_zero]
      intro i _
      rw [inner_smul_left, hx, mul_zero]
    rw [T.orthogonalComplement_iSup_eigenspaces_eq_bot hT hs.isSymmetric] at h1
    exact (Submodule.mem_bot 𝕜).mp h1
  refine ⟨I, m ∘ σ, v ∘ σ, hI, hv.comp σ σ.injective, fun n => hm0 _, fun n => hm _, hσ,
    fun x => ?_⟩
  obtain ⟨p, hp, h1⟩ := cst_project (hv.comp σ σ.injective) x
  have h2 : T (x - p) = 0 := hker _ fun a => by
    have h3 := h1 (σ.symm a)
    rwa [Function.comp_apply, σ.apply_symm_apply] at h3
  rw [map_sub, sub_eq_zero] at h2
  rw [h2]
  refine (hp.mapL T).congr_fun fun n => ?_
  have h3 : T ((v ∘ σ) n) = (m (σ n) : 𝕜) • (v ∘ σ) n := hm _
  rw [map_smul, h3, smul_smul]
  exact congrArg (fun c : 𝕜 => c • (v ∘ σ) n) (mul_comm _ _)

namespace CstSystem

variable {T : H →L[𝕜] H} {I : Set ℕ} {μ : I → ℝ} {e : I → H}

/-- The vectors that are orthogonal to each `e_n` form the kernel of `T`. -/
theorem ker_iff [CompleteSpace H] (h : CstSystem T I μ e) (hs : IsSelfAdjoint T) (x : H) :
    T x = 0 ↔ ∀ n, ⟪e n, x⟫_𝕜 = 0 := by
  refine ⟨fun hx n => ?_, fun hx => ?_⟩
  · have h1 := cst_inner hs h.apply_eq n x
    rw [hx, inner_zero_right] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (RCLike.ofReal_ne_zero.mpr (h.ne_zero n))
  · refine (h.hasSum x).unique (hasSum_zero.congr_fun fun n => ?_)
    rw [hx n, mul_zero, zero_smul]

/-- The numbers `μ_n` tend to `0`. -/
theorem finite (h : CstSystem T I μ e) (hT : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε) :
    {n | ε ≤ |μ n|}.Finite :=
  cst_finite hT h.orthonormal h.apply_eq hε

theorem tendsto (h : CstSystem T I μ e) (hT : IsCompactOperator T) :
    Tendsto μ cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  refine (h.finite hT hε).subset fun n hn => ?_
  rw [mem_compl_iff, mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hn
  exact hn

theorem finite_eq (h : CstSystem T I μ e) (hT : IsCompactOperator T) {ν : ℝ} (hν : ν ≠ 0) :
    {n | μ n = ν}.Finite :=
  (h.finite hT (abs_pos.mpr hν)).subset fun _ hn => (congrArg abs (Eq.symm hn)).le

/-- An eigenvector for `ν ≠ 0` is a combination of the finitely many `e_n` with `μ_n = ν`. -/
theorem mem_span [CompleteSpace H] (h : CstSystem T I μ e) (hT : IsCompactOperator T)
    (hs : IsSelfAdjoint T) {ν : ℝ} (hν : ν ≠ 0) {x : H} (hx : T x = (ν : 𝕜) • x) :
    x ∈ Submodule.span 𝕜 (e '' {n | μ n = ν}) := by
  have hν' : (ν : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hν
  have h1 : ∀ n, μ n ≠ ν → ⟪e n, x⟫_𝕜 = 0 := fun n hn => by
    have h2 := cst_inner hs h.apply_eq n x
    rw [hx, inner_smul_right] at h2
    by_contra h3
    exact hn (RCLike.ofReal_injective (mul_right_cancel₀ h3 h2)).symm
  have h2 := h.hasSum x
  have h3 : HasSum (fun n => ((μ n : 𝕜) * ⟪e n, x⟫_𝕜) • e n)
      (∑ n ∈ (h.finite_eq hT hν).toFinset, ((μ n : 𝕜) * ⟪e n, x⟫_𝕜) • e n) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by
      rw [h1 n fun h4 => hn ((h.finite_eq hT hν).mem_toFinset.mpr h4), mul_zero, zero_smul]
  have h4 : (ν : 𝕜) • x ∈ Submodule.span 𝕜 (e '' {n | μ n = ν}) := by
    rw [← hx, h2.unique h3]
    refine Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨n, (h.finite_eq hT hν).mem_toFinset.mp hn, rfl⟩
  have h5 := Submodule.smul_mem _ (ν : 𝕜)⁻¹ h4
  rwa [smul_smul, inv_mul_cancel₀ hν', one_smul] at h5

theorem exists_eq [CompleteSpace H] (h : CstSystem T I μ e) (hT : IsCompactOperator T)
    (hs : IsSelfAdjoint T) {ν : ℝ} (hν : ν ≠ 0) {x : H} (hx0 : x ≠ 0) (hx : T x = (ν : 𝕜) • x) :
    ∃ n, μ n = ν := by
  by_contra h1
  have h2 : {n | μ n = ν} = ∅ := eq_empty_of_forall_notMem fun n hn => h1 ⟨n, hn⟩
  have h3 := h.mem_span hT hs hν hx
  rw [h2, image_empty, Submodule.span_empty] at h3
  exact hx0 ((Submodule.mem_bot 𝕜).mp h3)

end CstSystem

private theorem cst_real [CompleteSpace H] {T : H →L[𝕜] H} (hs : IsSelfAdjoint T) {ν : 𝕜} {x : H}
    (hx0 : x ≠ 0) (hx : T x = ν • x) : ((RCLike.re ν : ℝ) : 𝕜) = ν :=
  RCLike.conj_eq_iff_re.mp (hs.isSymmetric.conj_eigenvalue_eq_self
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩))

/-- **Theorem (spectral theorem for compact self-adjoint operators).** Let `H` be a Hilbert space
over `ℝ` or `ℂ`, and let `T ∈ B(H)` be compact and self-adjoint. There are an orthonormal sequence
`(e_n)` in `H`, finite or infinite, and real numbers `μ_n ≠ 0` with `T e_n = μ_n e_n` and
`|μ_1| ≥ |μ_2| ≥ …`, such that:

1. if the sequence is infinite, then `μ_n → 0`;
2. `T x = ∑ μ_n ⟨e_n, x⟩ e_n` for each `x ∈ H`;
3. `H` is the orthogonal sum of `ker T` and the closed span of the `e_n`;
4. each eigenvalue `μ ≠ 0` of `T` equals some `μ_n`, and its eigenspace is spanned by the finitely
   many `e_n` with `μ_n = μ`.

In Lean: `CstSystem` holds the orthonormal sequence, the order of the numbers and part 2, and its
indices start at `0`. In part 1, `μ_n → 0` means that only finitely many `|μ_n|` are at least `ε`,
for each `ε > 0`. Part 3 says that `ker T` is the orthogonal complement of the `e_n`, and that each
`x` is the sum of a vector of `ker T` and of the series `∑ ⟨e_n, x⟩ e_n`. -/
@[book "thm:cst-spectral"]
theorem cst_spectral [CompleteSpace H] {T : H →L[𝕜] H} (hT : IsCompactOperator T)
    (hs : IsSelfAdjoint T) :
    ∃ (I : Set ℕ) (μ : I → ℝ) (e : I → H), CstSystem T I μ e ∧
      Tendsto μ cofinite (𝓝 0) ∧
      ((Submodule.span 𝕜 (range e))ᗮ = T.ker ∧
        ∀ x, ∃ z ∈ T.ker, HasSum (fun n => ⟪e n, x⟫_𝕜 • e n) (x - z)) ∧
      ∀ ν : 𝕜, ν ≠ 0 → (∃ x, x ≠ 0 ∧ T x = ν • x) →
        (∃ n, (μ n : 𝕜) = ν) ∧ {n | (μ n : 𝕜) = ν}.Finite ∧
        ∀ x, T x = ν • x ↔ x ∈ Submodule.span 𝕜 (e '' {n | (μ n : 𝕜) = ν}) := by
  obtain ⟨I, μ, e, h⟩ := cst_exists_system hT hs
  refine ⟨I, μ, e, h, h.tendsto hT, ⟨?_, fun x => ?_⟩, fun ν hν hx => ?_⟩
  · ext x
    refine Iff.trans ?_ (h.ker_iff hs x).symm
    refine ⟨fun hx n => hx _ (Submodule.subset_span ⟨n, rfl⟩), fun hx y hy => ?_⟩
    have h1 : Submodule.span 𝕜 (range e) ≤ (Submodule.span 𝕜 {x})ᗮ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hx n)
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (h1 hy)
  · obtain ⟨p, hp, h1⟩ := cst_project h.orthonormal x
    exact ⟨x - p, (h.ker_iff hs _).mpr h1, by rwa [sub_sub_cancel]⟩
  · obtain ⟨x, hx0, hx⟩ := hx
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : 𝕜) = ν := ⟨_, cst_real hs hx0 hx⟩
    have hr : r ≠ 0 := RCLike.ofReal_ne_zero.mp hν
    have h1 : {n | (μ n : 𝕜) = r} = {n | μ n = r} := by
      ext n
      exact RCLike.ofReal_inj
    rw [h1]
    refine ⟨?_, h.finite_eq hT hr, fun y => ⟨h.mem_span hT hs hr, fun hy => ?_⟩⟩
    · obtain ⟨n, hn⟩ := h.exists_eq hT hs hr hx0 hx
      exact ⟨n, congrArg _ hn⟩
    · have h2 : Submodule.span 𝕜 (e '' {n | μ n = r}) ≤
          Module.End.eigenspace (T : Module.End 𝕜 H) (r : 𝕜) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨n, hn, rfl⟩
        refine Module.End.mem_eigenspace_iff.mpr ?_
        change T (e n) = _
        rw [h.apply_eq, show μ n = r from hn]
      exact Module.End.mem_eigenspace_iff.mp (h2 hy)

private theorem cst_countable [TopologicalSpace.SeparableSpace H] {ι : Type w} {e : ι → H}
    (he : Orthonormal 𝕜 e) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (e i) (1 / 2)) ?_
    (fun i => Metric.isOpen_ball) fun i => ⟨e i, Metric.mem_ball_self (by norm_num)⟩
  intro i j hij
  refine Metric.ball_disjoint_ball ?_
  have h1 := norm_sub_sq (𝕜 := 𝕜) (e i) (e j)
  rw [he.1 i, he.1 j, he.2 hij, map_zero] at h1
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (e i - e j)]

/-- **Corollary (a complete system of eigenvectors).** Let `H` be separable, and let `T ∈ B(H)` be
compact and self-adjoint. Then `H` has a countable complete orthonormal system of eigenvectors of
`T`. If `ker T = 0`, the `e_n` of the spectral theorem form such a system.

In Lean: the complete system is a set of vectors. -/
@[book "cor:cst-eigenbasis"]
theorem cst_eigenbasis [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {T : H →L[𝕜] H}
    (hT : IsCompactOperator T) (hs : IsSelfAdjoint T) :
    (∃ w : Set H, w.Countable ∧ HilbCompleteSystem 𝕜 ((↑) : w → H) ∧
      ∀ x ∈ w, ∃ ν : ℝ, T x = (ν : 𝕜) • x) ∧
    ∀ (I : Set ℕ) (μ : I → ℝ) (e : I → H), CstSystem T I μ e → T.ker = ⊥ →
      HilbCompleteSystem 𝕜 e := by
  refine ⟨?_, fun I μ e h hk => ⟨h.orthonormal, fun x hx => ?_⟩⟩
  · obtain ⟨I, μ, e, h⟩ := cst_exists_system hT hs
    obtain ⟨w, b, hw, hb⟩ := h.orthonormal.toSubtypeRange.exists_hilbertBasis_extension
    have h1 : HilbCompleteSystem 𝕜 ((↑) : w → H) := hb ▸ hilb_completeSystem_of_basis b
    refine ⟨w, countable_coe_iff.mp (cst_countable h1.orthonormal), h1, fun x hx => ?_⟩
    by_cases h2 : x ∈ range e
    · obtain ⟨n, rfl⟩ := h2
      exact ⟨μ n, h.apply_eq n⟩
    · refine ⟨0, ?_⟩
      rw [RCLike.ofReal_zero, zero_smul]
      refine (h.ker_iff hs x).mpr fun n => ?_
      have h3 : (⟨e n, hw ⟨n, rfl⟩⟩ : w) ≠ ⟨x, hx⟩ := fun h4 =>
        h2 ⟨n, congrArg Subtype.val h4⟩
      exact h1.orthonormal.2 h3
  · have h1 : x ∈ T.ker := (h.ker_iff hs x).mpr hx
    rw [hk] at h1
    exact (Submodule.mem_bot 𝕜).mp h1

/-! ### The min-max principle -/

/-- The Rayleigh quotient `⟨x, T x⟩ / ⟨x, x⟩` of an operator `T`. For a self-adjoint `T` the number
`⟨x, T x⟩` is real, and the definition takes its real part. -/
noncomputable def cstRayleigh (T : H →L[𝕜] H) (x : H) : ℝ :=
  RCLike.re ⟪x, T x⟫_𝕜 / ‖x‖ ^ 2

/-- The numbers `ν_n` are the positive eigenvalues of `T` in decreasing order, each as often as the
dimension of its eigenspace, and the `u_n` are orthonormal eigenvectors for them. -/
structure CstPositive (T : H →L[𝕜] H) (J : Set ℕ) (ν : J → ℝ) (u : J → H) : Prop where
  /-- The indices are an initial part of the natural numbers. -/
  lower : IsLowerSet J
  /-- The vectors are orthonormal. -/
  orthonormal : Orthonormal 𝕜 u
  /-- The numbers are positive. -/
  pos : ∀ n, 0 < ν n
  /-- The vectors are eigenvectors. -/
  apply_eq : ∀ n, T (u n) = (ν n : 𝕜) • u n
  /-- The numbers decrease. -/
  antitone : ∀ m n, m ≤ n → ν n ≤ ν m
  /-- The eigenspace of each positive eigenvalue is spanned by the vectors for it. -/
  mem_span : ∀ (r : ℝ) (x : H), 0 < r → T x = (r : 𝕜) • x →
    x ∈ Submodule.span 𝕜 (u '' {n | ν n = r})

/-- A compact self-adjoint operator has such a list of its positive eigenvalues. -/
theorem cst_exists_positive [CompleteSpace H] {T : H →L[𝕜] H} (hT : IsCompactOperator T)
    (hs : IsSelfAdjoint T) : ∃ (J : Set ℕ) (ν : J → ℝ) (u : J → H), CstPositive T J ν u := by
  obtain ⟨I, μ, e, h⟩ := cst_exists_system hT hs
  obtain ⟨J, σ, hJ, hσ⟩ := cst_sort (ι := {n : I // 0 < μ n}) (f := fun n => μ n) (fun n => n.2)
    fun ε hε => by
      refine ((h.finite hT hε).preimage (f := ((↑) : {n : I // 0 < μ n} → I))
        Subtype.val_injective.injOn).subset fun n hn => ?_
      have h1 : ε ≤ μ n := hn
      exact h1.trans (le_abs_self _)
  refine ⟨J, fun n => μ (σ n), fun n => e (σ n), hJ,
    h.orthonormal.comp _ (Subtype.val_injective.comp σ.injective), fun n => (σ n).2,
    fun n => h.apply_eq _, hσ, fun r x hr hx => ?_⟩
  refine Submodule.span_mono ?_ (h.mem_span hT hs hr.ne' hx)
  rintro _ ⟨n, hn, rfl⟩
  have h1 : 0 < μ n := by
    rw [show μ n = r from hn]
    exact hr
  refine ⟨σ.symm ⟨n, h1⟩, ?_, ?_⟩
  · change μ (σ (σ.symm ⟨n, h1⟩)) = r
    rw [σ.apply_symm_apply]
    exact hn
  · change e (σ (σ.symm ⟨n, h1⟩)) = e n
    rw [σ.apply_symm_apply]

/-- The expansion of `⟨x, T x⟩`. -/
theorem CstSystem.quadratic {T : H →L[𝕜] H} {I : Set ℕ} {μ : I → ℝ} {e : I → H}
    (h : CstSystem T I μ e) (x : H) :
    HasSum (fun n => μ n * ‖⟪e n, x⟫_𝕜‖ ^ 2) (RCLike.re ⟪x, T x⟫_𝕜) := by
  have h1 := ((h.hasSum x).mapL (innerSL 𝕜 x)).mapL (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)
  refine h1.congr_fun fun n => ?_
  change _ = RCLike.re ⟪x, ((μ n : 𝕜) * ⟪e n, x⟫_𝕜) • e n⟫_𝕜
  rw [inner_smul_right, mul_assoc, ← inner_conj_symm x (e n), RCLike.mul_conj, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- If each `μ_n` with `⟨e_n, x⟩ ≠ 0` is at most `C`, then `⟨x, T x⟩ ≤ C ‖x‖²`. -/
private theorem cst_quadratic_le {T : H →L[𝕜] H} {I : Set ℕ} {μ : I → ℝ} {e : I → H}
    (h : CstSystem T I μ e) {C : ℝ} (hC : 0 ≤ C) {x : H}
    (hx : ∀ n, ⟪e n, x⟫_𝕜 ≠ 0 → μ n ≤ C) : RCLike.re ⟪x, T x⟫_𝕜 ≤ C * ‖x‖ ^ 2 := by
  have h1 := (h.orthonormal.inner_products_summable x).hasSum.mul_left C
  refine (hasSum_le (fun n => ?_) (h.quadratic x) h1).trans
    (mul_le_mul_of_nonneg_left (h.orthonormal.tsum_inner_products_le x) hC)
  rcases eq_or_ne ⟪e n, x⟫_𝕜 0 with h2 | h2
  · rw [h2, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (hx n h2) (sq_nonneg _)

private theorem cst_rayleigh_eigen {T : H →L[𝕜] H} {ν : ℝ} {x : H} (hx0 : x ≠ 0)
    (hx : T x = (ν : 𝕜) • x) : cstRayleigh T x = ν := by
  have h1 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) 2
  rw [cstRayleigh, hx, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_div_assoc, div_self h1.ne', mul_one]

/-- **Proposition (the Rayleigh quotient and the largest eigenvalue).** Let `T ∈ B(H)` be compact
and self-adjoint, and suppose that `T` has a positive eigenvalue. Then `R_T(x) ≤ μ_1^+` for each
`x ≠ 0`, with equality when `x` is an eigenvector for `μ_1^+`. So `μ_1^+` is the maximum of `R_T`.

In Lean: the list of the positive eigenvalues starts at `0`, and `T` has a positive eigenvalue when
`0` is an index of the list. -/
@[book "prop:cst-rayleigh-bound"]
theorem cst_rayleigh_bound [CompleteSpace H] {T : H →L[𝕜] H} (hT : IsCompactOperator T)
    (hs : IsSelfAdjoint T) {J : Set ℕ} {ν : J → ℝ} {u : J → H} (hp : CstPositive T J ν u)
    (h0 : 0 ∈ J) :
    (∀ x, x ≠ 0 → cstRayleigh T x ≤ ν ⟨0, h0⟩) ∧
    (∀ x, x ≠ 0 → T x = (ν ⟨0, h0⟩ : 𝕜) • x → cstRayleigh T x = ν ⟨0, h0⟩) ∧
    IsGreatest (cstRayleigh T '' {0}ᶜ) (ν ⟨0, h0⟩) := by
  obtain ⟨I, μ, e, h⟩ := cst_exists_system hT hs
  have h1 : ∀ x, x ≠ 0 → cstRayleigh T x ≤ ν ⟨0, h0⟩ := fun x hx => by
    refine (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mpr
      (cst_quadratic_le h (hp.pos _).le fun n _ => ?_)
    rcases le_or_gt (μ n) 0 with h2 | h2
    · exact h2.trans (hp.pos _).le
    have h3 := hp.mem_span (μ n) (e n) h2 (h.apply_eq n)
    obtain ⟨k, hk⟩ : {k | ν k = μ n}.Nonempty := by
      refine nonempty_iff_ne_empty.mpr fun h4 => h.orthonormal.ne_zero n ?_
      rw [h4, image_empty, Submodule.span_empty] at h3
      exact (Submodule.mem_bot 𝕜).mp h3
    rw [← show ν k = μ n from hk]
    exact hp.antitone _ _ (Nat.zero_le _)
  refine ⟨h1, fun x hx => cst_rayleigh_eigen hx,
    ⟨u ⟨0, h0⟩, hp.orthonormal.ne_zero _, ?_⟩, ?_⟩
  · exact cst_rayleigh_eigen (hp.orthonormal.ne_zero _) (hp.apply_eq _)
  · rintro _ ⟨x, hx, rfl⟩
    exact h1 x hx

/-- On a subspace of finite dimension the Rayleigh quotient has a minimum. -/
private theorem cst_rayleigh_min (T : H →L[𝕜] H) (E : Submodule 𝕜 H) [FiniteDimensional 𝕜 E]
    (hE : E ≠ ⊥) : ∃ t, IsLeast (cstRayleigh T '' {x | x ∈ E ∧ x ≠ 0}) t := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
  have hP : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have h1 : IsCompact (((↑) : E → H) '' Metric.sphere (0 : E) 1) :=
    (isCompact_sphere (0 : E) 1).image continuous_subtype_val
  have hnorm : ∀ y : H, y ≠ 0 → ‖(((‖y‖ : ℝ) : 𝕜)⁻¹ • y : H)‖ = 1 := fun y hy => by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hmem : ∀ y ∈ E, y ≠ 0 →
      ((‖y‖ : ℝ) : 𝕜)⁻¹ • y ∈ ((↑) : E → H) '' Metric.sphere (0 : E) 1 := fun y hy hy0 =>
    ⟨⟨_, E.smul_mem _ hy⟩, mem_sphere_zero_iff_norm.mpr (hnorm y hy0), rfl⟩
  have hc : Continuous fun y => RCLike.re ⟪y, T y⟫_𝕜 :=
    RCLike.continuous_re.comp (continuous_id.inner T.continuous)
  obtain ⟨z, ⟨z', hz', rfl⟩, hz⟩ := h1.exists_isMinOn ⟨_, hmem x hx hx0⟩ hc.continuousOn
  have hz1 : ‖(z' : H)‖ = 1 := mem_sphere_zero_iff_norm.mp hz'
  have hR : ∀ y : H, y ≠ 0 →
      cstRayleigh T y = RCLike.re ⟪((‖y‖ : ℝ) : 𝕜)⁻¹ • y, T (((‖y‖ : ℝ) : 𝕜)⁻¹ • y)⟫_𝕜 :=
    fun y hy => by
      rw [map_smul, inner_smul_left, inner_smul_right, ← RCLike.ofReal_inv, RCLike.conj_ofReal,
        ← mul_assoc, ← RCLike.ofReal_mul, RCLike.re_ofReal_mul, cstRayleigh]
      field_simp
  refine ⟨cstRayleigh T z', ⟨z', ⟨z'.2, fun h2 => ?_⟩, rfl⟩, ?_⟩
  · rw [h2, norm_zero] at hz1
    exact zero_ne_one hz1
  · rintro _ ⟨y, ⟨hy, hy0⟩, rfl⟩
    rw [hR y hy0, cstRayleigh, hz1, one_pow, div_one]
    exact hz (hmem y hy hy0)

/-- **Theorem (the min-max principle).** Let `T ∈ B(H)` be compact and self-adjoint, let `n ≥ 1`,
and suppose that `T` has at least `n` positive eigenvalues, counted with multiplicity. Then `μ_n^+`
is the maximum, over the subspaces `E` of `H` of dimension `n`, of the minimum of `R_T(x)` over the
`x ∈ E` with `x ≠ 0`. The maximum is attained at the span of `e_1^+, …, e_n^+`.

In Lean: the list of the positive eigenvalues starts at `0`, so `ν n` is the number `μ_{n+1}^+`, and
the subspaces have the dimension `n + 1`. The first part says that the minimum on `E` exists and is
at most `ν n`. The second part gives the subspace where it is `ν n`. -/
@[book "thm:cst-min-max"]
theorem cst_min_max [CompleteSpace H] {T : H →L[𝕜] H} (hT : IsCompactOperator T)
    (hs : IsSelfAdjoint T) {J : Set ℕ} {ν : J → ℝ} {u : J → H} (hp : CstPositive T J ν u) (n : J) :
    (∀ E : Submodule 𝕜 H, Module.finrank 𝕜 E = n + 1 →
      ∃ t, IsLeast (cstRayleigh T '' {x | x ∈ E ∧ x ≠ 0}) t ∧ t ≤ ν n) ∧
    Module.finrank 𝕜 (Submodule.span 𝕜 (u '' Iic n)) = n + 1 ∧
    IsLeast (cstRayleigh T '' {x | x ∈ Submodule.span 𝕜 (u '' Iic n) ∧ x ≠ 0}) (ν n) := by
  obtain ⟨I, μ, e, h⟩ := cst_exists_system hT hs
  have hfin : (Iic n : Set J).Finite :=
    Finite.preimage Subtype.val_injective.injOn (finite_Iic (n : ℕ))
  have hcard : (Iic n : Set J).ncard = n + 1 := by
    have h1 : ((↑) : J → ℕ) '' Iic n = Iic (n : ℕ) := by
      ext k
      refine ⟨?_, fun hk => ⟨⟨k, hp.lower hk n.2⟩, hk, rfl⟩⟩
      rintro ⟨k, hk, rfl⟩
      exact hk
    rw [← ncard_image_of_injective _ Subtype.val_injective, h1, ncard_Iic_nat]
  refine ⟨fun E hE => ?_, ?_, ⟨u n, ⟨Submodule.subset_span ⟨n, self_mem_Iic, rfl⟩,
    hp.orthonormal.ne_zero n⟩, cst_rayleigh_eigen (hp.orthonormal.ne_zero n) (hp.apply_eq n)⟩, ?_⟩
  · have hEf : FiniteDimensional 𝕜 E := FiniteDimensional.of_finrank_pos (by omega)
    have hE0 : E ≠ ⊥ := fun h1 => by
      rw [h1, finrank_bot] at hE
      omega
    obtain ⟨t, ht⟩ := cst_rayleigh_min T E hE0
    refine ⟨t, ht, ?_⟩
    have hlt : (Iio n : Set J).Finite := hfin.subset Iio_subset_Iic_self
    have hFn : Fintype (Iio n : Set J) := hlt.fintype
    let L : E →ₗ[𝕜] (↥(Iio n : Set J) → 𝕜) :=
      LinearMap.pi fun k : ↥(Iio n : Set J) =>
        ((innerSL 𝕜 (u k) : H →L[𝕜] 𝕜) : H →ₗ[𝕜] 𝕜).comp E.subtype
    have hcard' : Fintype.card (Iio n : Set J) < n + 1 := by
      rw [← hcard, ← Nat.card_eq_fintype_card]
      exact ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨Iio_subset_Iic_self, fun h1 =>
        lt_irrefl n (h1.symm ▸ self_mem_Iic : n ∈ Iio n)⟩) hfin
    have h1 : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [Module.finrank_fintype_fun_eq_card, hE]
      exact hcard')
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    have hx1 : ∀ k, k < n → ⟪u k, (x : H)⟫_𝕜 = 0 := fun k hk =>
      congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩
    have hx2 : (x : H) ≠ 0 := fun h2 => hx0 (Subtype.ext h2)
    refine (ht.2 ⟨x, ⟨x.2, hx2⟩, rfl⟩).trans ?_
    refine (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx2) 2)).mpr
      (cst_quadratic_le h (hp.pos n).le fun i hi => ?_)
    by_contra h2
    rw [not_le] at h2
    refine hi ?_
    have h3 := hp.mem_span (μ i) (e i) ((hp.pos n).trans h2) (h.apply_eq i)
    have h4 : Submodule.span 𝕜 (u '' {k | ν k = μ i}) ≤ (Submodule.span 𝕜 {(x : H)})ᗮ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, hk, rfl⟩
      refine Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hx1 k ?_)
      by_contra h5
      have h6 := hp.antitone _ _ (not_lt.mp h5)
      rw [show ν k = μ i from hk] at h6
      exact absurd h2 (not_lt.mpr h6)
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (h4 h3)
  · have hFn : Fintype (Iic n : Set J) := hfin.fintype
    have h1 : LinearIndependent 𝕜 fun k : (Iic n : Set J) => u k :=
      (hp.orthonormal.comp _ Subtype.val_injective).linearIndependent
    have h2 := finrank_span_eq_card h1
    rw [show range (fun k : (Iic n : Set J) => u k) = u '' Iic n from by
      rw [← image_eq_range]] at h2
    rw [h2, ← Nat.card_eq_fintype_card]
    exact hcard
  · rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
    refine (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx0) 2)).mpr ?_
    obtain ⟨c, hc, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination 𝕜).mp hx
    have h1 : Finsupp.linearCombination 𝕜 u c = ∑ k ∈ c.support, c k • u k := rfl
    have h2 : T (Finsupp.linearCombination 𝕜 u c) = ∑ k ∈ c.support, ((ν k : 𝕜) * c k) • u k := by
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hp.apply_eq, smul_smul, mul_comm]
    have h3 := hp.orthonormal.inner_sum c (fun k => (ν k : 𝕜) * c k) c.support
    have h4 := hp.orthonormal.inner_sum c c c.support
    have h5 : ‖Finsupp.linearCombination 𝕜 u c‖ ^ 2 = ∑ k ∈ c.support, ‖c k‖ ^ 2 := by
      refine RCLike.ofReal_injective (K := 𝕜) ?_
      rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), h1, h4, RCLike.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [RCLike.conj_mul, RCLike.ofReal_pow]
    rw [h5, h2, h1, h3, map_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have h6 : (starRingEnd 𝕜) (c k) * ((ν k : 𝕜) * c k) = ((ν k * ‖c k‖ ^ 2 : ℝ) : 𝕜) := by
      rw [mul_left_comm, RCLike.conj_mul, RCLike.ofReal_mul, RCLike.ofReal_pow]
    rw [h6, RCLike.ofReal_re]
    exact mul_le_mul_of_nonneg_right (hp.antitone _ _ ((Finsupp.mem_supported 𝕜 c).mp hc hk))
      (sq_nonneg _)

end Spectral

/-! ### Functions of a compact operator and singular values -/

section Functions

variable {𝕜 : Type u} [RCLike 𝕜] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {G : Type w} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- The norm of the sum of an orthogonal series. -/
private theorem cst_norm_sq {ι : Type w'} {f : ι → G} (hf : Orthonormal 𝕜 f) {c : ι → 𝕜} {y : G}
    (h : HasSum (fun n => c n • f n) y) : HasSum (fun n => ‖c n‖ ^ 2) (‖y‖ ^ 2) := by
  refine (h.norm.pow 2).congr fun s => ?_
  refine RCLike.ofReal_injective (K := 𝕜) ?_
  rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), hf.inner_sum, RCLike.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [RCLike.conj_mul, RCLike.ofReal_pow]

/-- An operator `D x = ∑ a_n ⟨e_n, x⟩ f_n` with `|a_n| ≤ C` has the norm at most `C`. -/
private theorem cst_diag_norm {ι : Type w'} {e : ι → H} {f : ι → G} (he : Orthonormal 𝕜 e)
    (hf : Orthonormal 𝕜 f) {a : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ n, |a n| ≤ C)
    {D : H →L[𝕜] G} (hD : ∀ x, HasSum (fun n => ((a n : 𝕜) * ⟪e n, x⟫_𝕜) • f n) (D x)) :
    ‖D‖ ≤ C := by
  refine D.opNorm_le_bound hC fun x => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
  have h1 := (he.inner_products_summable x).hasSum.mul_left (C ^ 2)
  rw [mul_pow]
  refine (hasSum_le (fun n => ?_) (cst_norm_sq hf (hD x)) h1).trans
    (mul_le_mul_of_nonneg_left (he.tsum_inner_products_le x) (sq_nonneg _))
  rw [norm_mul, mul_pow, RCLike.norm_ofReal]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha n) 2) (sq_nonneg _)

/-- The part of a diagonal operator for finitely many indices. -/
private noncomputable def cstPart {ι : Type w'} (e : ι → H) (f : ι → G) (a : ι → ℝ)
    (s : Finset ι) : H →L[𝕜] G :=
  ∑ n ∈ s, (innerSL 𝕜 (e n)).smulRight ((a n : 𝕜) • f n)

private theorem cstPart_apply {ι : Type w'} (e : ι → H) (f : ι → G) (a : ι → ℝ)
    (s : Finset ι) (x : H) :
    cstPart (𝕜 := 𝕜) e f a s x = ∑ n ∈ s, ((a n : 𝕜) * ⟪e n, x⟫_𝕜) • f n := by
  rw [cstPart, sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, mul_comm]

private theorem cst_tail_hasSum {ι : Type w'} {e : ι → H} {f : ι → G} {a : ι → ℝ} {D : H →L[𝕜] G}
    (hD : ∀ x, HasSum (fun n => ((a n : 𝕜) * ⟪e n, x⟫_𝕜) • f n) (D x)) (s : Finset ι)
    [DecidableEq ι] (x : H) :
    HasSum (fun n => (((if n ∈ s then 0 else a n : ℝ) : 𝕜) * ⟪e n, x⟫_𝕜) • f n)
      ((D - cstPart e f a s : H →L[𝕜] G) x) := by
  have h1 : HasSum (fun n => if n ∈ s then ((a n : 𝕜) * ⟪e n, x⟫_𝕜) • f n else 0)
      (∑ n ∈ s, if n ∈ s then ((a n : 𝕜) * ⟪e n, x⟫_𝕜) • f n else 0) :=
    hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right hn
  rw [Finset.sum_congr rfl fun n hn => ite_eq_left hn] at h1
  rw [sub_apply, cstPart_apply]
  refine ((hD x).sub h1).congr_fun fun n => ?_
  split_ifs
  · rw [sub_self, RCLike.ofReal_zero, zero_mul, zero_smul]
  · rw [sub_zero]

private theorem cst_tail_norm {ι : Type w'} {e : ι → H} {f : ι → G} (he : Orthonormal 𝕜 e)
    (hf : Orthonormal 𝕜 f) {a : ι → ℝ} {D : H →L[𝕜] G}
    (hD : ∀ x, HasSum (fun n => ((a n : 𝕜) * ⟪e n, x⟫_𝕜) • f n) (D x)) (s : Finset ι) {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, n ∉ s → |a n| ≤ C) : ‖D - cstPart e f a s‖ ≤ C := by
  classical
  refine cst_diag_norm he hf hC (fun n => ?_) (cst_tail_hasSum hD s)
  split_ifs with h
  · rwa [abs_zero]
  · exact ha n h

/-- A diagonal operator is compact if its numbers tend to `0`. -/
private theorem cst_diag_compact [CompleteSpace G] {ι : Type w'} {e : ι → H} {f : ι → G}
    (he : Orthonormal 𝕜 e) (hf : Orthonormal 𝕜 f) {a : ι → ℝ} {D : H →L[𝕜] G}
    (hD : ∀ x, HasSum (fun n => ((a n : 𝕜) * ⟪e n, x⟫_𝕜) • f n) (D x))
    (ha : ∀ ε, 0 < ε → {n | ε ≤ |a n|}.Finite) : IsCompactOperator D := by
  classical
  refine isCompactOperator_of_tendsto (l := atTop) (F := fun s => cstPart (𝕜 := 𝕜) e f a s) ?_
    (Eventually.of_forall fun s => ?_)
  · refine Metric.tendsto_atTop.mpr fun ε hε =>
      ⟨(ha (ε / 2) (half_pos hε)).toFinset, fun s hs => ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine (cst_tail_norm he hf hD s (half_pos hε).le fun n hn => ?_).trans_lt (half_lt_self hε)
    by_contra h
    exact hn (hs ((ha _ (half_pos hε)).mem_toFinset.mpr (not_le.mp h).le))
  · have h1 : (cstPart (𝕜 := 𝕜) e f a s).range ≤ Submodule.span 𝕜 (f '' s) := by
      rintro _ ⟨x, rfl⟩
      change cstPart (𝕜 := 𝕜) e f a s x ∈ _
      rw [cstPart_apply]
      exact Submodule.sum_mem _ fun n hn =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
    have h2 : FiniteDimensional 𝕜 (Submodule.span 𝕜 (f '' s)) :=
      FiniteDimensional.span_of_finite 𝕜 (s.finite_toSet.image f)
    exact fred_finite_rank_compact (Submodule.finiteDimensional_of_le h1)

/-- The diagonal operator with bounded numbers exists. -/
private theorem cst_diag_exists [CompleteSpace H] {ι : Type w'} {e : ι → H} (he : Orthonormal 𝕜 e)
    {a : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ n, |a n| ≤ C) :
    ∃ D : H →L[𝕜] H, ∀ x, HasSum (fun n => ((a n : 𝕜) * ⟪e n, x⟫_𝕜) • e n) (D x) := by
  have h1 : ∀ x, Summable fun n => ((a n : 𝕜) * ⟪e n, x⟫_𝕜) • e n := fun x => by
    refine (he.orthogonalFamily.summable_iff_norm_sq_summable
      fun n => (a n : 𝕜) * ⟪e n, x⟫_𝕜).mpr ?_
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
      ((he.inner_products_summable x).mul_left (C ^ 2))
    rw [norm_mul, mul_pow, RCLike.norm_ofReal]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha n) 2) (sq_nonneg _)
  let L : H →ₗ[𝕜] H :=
    { toFun := fun x => ∑' n, ((a n : 𝕜) * ⟪e n, x⟫_𝕜) • e n
      map_add' := fun x y => by
        rw [← (h1 x).tsum_add (h1 y)]
        exact tsum_congr fun n => by rw [inner_add_right, mul_add, add_smul]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← (h1 x).tsum_const_smul c]
        exact tsum_congr fun n => by rw [inner_smul_right, smul_smul, mul_left_comm] }
  refine ⟨L.mkContinuous C fun x => ?_, fun x => (h1 x).hasSum⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
  have h2 := (he.inner_products_summable x).hasSum.mul_left (C ^ 2)
  rw [mul_pow]
  refine (hasSum_le (fun n => ?_) (cst_norm_sq he (h1 x).hasSum) h2).trans
    (mul_le_mul_of_nonneg_left (he.tsum_inner_products_le x) (sq_nonneg _))
  rw [norm_mul, mul_pow, RCLike.norm_ofReal]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha n) 2) (sq_nonneg _)

private theorem cst_diag_inner {ι : Type w'} {e : ι → H} {a : ι → ℝ} {D : H →L[𝕜] H}
    (hD : ∀ x, HasSum (fun n => ((a n : 𝕜) * ⟪e n, x⟫_𝕜) • e n) (D x)) (x y : H) :
    HasSum (fun n => (a n : 𝕜) * (⟪x, e n⟫_𝕜 * ⟪e n, y⟫_𝕜)) ⟪x, D y⟫_𝕜 := by
  refine ((hD y).mapL (innerSL 𝕜 x)).congr_fun fun n => ?_
  rw [innerSL_apply_apply, inner_smul_right, mul_assoc, mul_comm ⟪e n, y⟫_𝕜]

/-- **Proposition (the square root of a positive compact operator).** Let `T ∈ B(H)` be compact,
self-adjoint and positive. Then the operator `R x = ∑ √μ_n ⟨e_n, x⟩ e_n` is compact, self-adjoint
and positive, and `R² = T`. It is the only positive operator in `B(H)` whose square is `T`.

In Lean: `IsPositive` contains that the operator is self-adjoint. -/
@[book "prop:cst-square-root"]
theorem cst_square_root [CompleteSpace H] {T : H →L[𝕜] H} (hT : IsCompactOperator T)
    (hp : T.IsPositive) {I : Set ℕ} {μ : I → ℝ} {e : I → H} (h : CstSystem T I μ e) :
    ∃ R : H →L[𝕜] H, (∀ x, HasSum (fun n => ((√(μ n) : 𝕜) * ⟪e n, x⟫_𝕜) • e n) (R x)) ∧
      IsCompactOperator R ∧ IsSelfAdjoint R ∧ R.IsPositive ∧ R * R = T ∧
      ∀ S : H →L[𝕜] H, S.IsPositive → S * S = T → S = R := by
  have hs : IsSelfAdjoint T := hp.isSelfAdjoint
  have hpos : ∀ n, 0 < μ n := fun n => by
    have h1 := hp.re_inner_nonneg_right (e n)
    rw [h.apply_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, h.orthonormal.1,
      RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re] at h1
    exact lt_of_le_of_ne h1 (h.ne_zero n).symm
  have hb : ∀ n, |√(μ n)| ≤ √‖T‖ := fun n => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have h1 := T.le_opNorm (e n)
    rw [h.apply_eq, norm_smul, h.orthonormal.1, mul_one, mul_one, RCLike.norm_ofReal] at h1
    exact (le_abs_self _).trans h1
  obtain ⟨R, hR⟩ := cst_diag_exists h.orthonormal (Real.sqrt_nonneg _) hb
  have hRe : ∀ n, R (e n) = (√(μ n) : 𝕜) • e n := fun n => by
    refine (hR (e n)).unique ((hasSum_ite_eq n ((√(μ n) : 𝕜) • e n)).congr_fun fun m => ?_)
    rw [orthonormal_iff_ite.mp h.orthonormal]
    split_ifs with h1
    · rw [mul_one, h1]
    · rw [mul_zero, zero_smul]
  have hRc : IsCompactOperator R := by
    refine cst_diag_compact h.orthonormal h.orthonormal hR fun ε hε => ?_
    refine (h.finite hT (pow_pos hε 2)).subset fun n hn => ?_
    rw [mem_ofPred_eq, abs_of_nonneg (Real.sqrt_nonneg _)] at hn
    exact ((Real.le_sqrt' hε).mp hn).trans (le_abs_self _)
  have hRs : IsSelfAdjoint R := by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y => ?_
    change ⟪R x, y⟫_𝕜 = ⟪x, R y⟫_𝕜
    refine HasSum.unique ?_ (cst_diag_inner hR x y)
    have h1 := (cst_diag_inner hR y x).mapL (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).toContinuousLinearMap
    change HasSum (fun n => starRingEnd 𝕜 ((√(μ n) : 𝕜) * (⟪y, e n⟫_𝕜 * ⟪e n, x⟫_𝕜)))
      (starRingEnd 𝕜 ⟪y, R x⟫_𝕜) at h1
    rw [inner_conj_symm] at h1
    refine h1.congr_fun fun n => ?_
    rw [map_mul, map_mul, inner_conj_symm, inner_conj_symm, RCLike.conj_ofReal,
      mul_comm ⟪x, e n⟫_𝕜]
  have hRp : R.IsPositive := by
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hRs, fun x => ?_⟩
    have h1 := (cst_diag_inner hR x x).mapL (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)
    change 0 ≤ RCLike.re ⟪R x, x⟫_𝕜
    rw [inner_re_symm]
    refine h1.nonneg fun n => ?_
    change 0 ≤ RCLike.re ((√(μ n) : 𝕜) * (⟪x, e n⟫_𝕜 * ⟪e n, x⟫_𝕜))
    rw [← inner_conj_symm x (e n), RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
      RCLike.ofReal_re]
    positivity
  have hsq : ∀ n, (√(μ n) : 𝕜) * (√(μ n) : 𝕜) = μ n := fun n => by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hpos n).le]
  have hR2 : R * R = T := by
    refine ContinuousLinearMap.ext fun x => ?_
    refine HasSum.unique ((hR x).mapL R) ((h.hasSum x).congr_fun fun n => ?_)
    rw [map_smul, hRe, smul_smul, mul_right_comm, hsq]
  refine ⟨R, hR, hRc, hRs, hRp, hR2, fun S hS hS2 => ?_⟩
  have hSs := hS.isSelfAdjoint
  have hSn : ∀ x, ‖S x‖ ^ 2 = RCLike.re ⟪x, T x⟫_𝕜 := fun x => by
    have h1 := hSs.isSymmetric x (S x)
    change ⟪S x, S x⟫_𝕜 = ⟪x, S (S x)⟫_𝕜 at h1
    rw [← hS2, ← inner_self_eq_norm_sq (𝕜 := 𝕜), h1]
    rfl
  have hSe : ∀ n, S (e n) = (√(μ n) : 𝕜) • e n := fun n => by
    set r := √(μ n) with hr
    have hr0 : 0 < r := Real.sqrt_pos.mpr (hpos n)
    set y := S (e n) - (r : 𝕜) • e n with hy
    have h1 : S (S (e n)) = (r : 𝕜) • (r : 𝕜) • e n := by
      rw [smul_smul, hsq, ← h.apply_eq, ← hS2]
      rfl
    have h2 : S y = -((r : 𝕜) • y) := by
      rw [hy, map_sub, map_smul, h1, smul_sub, neg_sub]
    have h3 := hS.re_inner_nonneg_right y
    rw [h2, inner_neg_right, inner_smul_right, map_neg, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re] at h3
    have h4 : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4))
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨p, hp1, hp2⟩ := cst_project h.orthonormal x
  have h1 : S (x - p) = 0 := by
    have h2 := hSn (x - p)
    rw [(h.ker_iff hs _).mpr hp2, inner_zero_right, map_zero] at h2
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  rw [map_sub, sub_eq_zero] at h1
  rw [h1]
  refine (hp1.mapL S).unique ((hR x).congr_fun fun n => ?_)
  rw [map_smul, hSe, smul_smul, mul_comm]

variable [CompleteSpace H] [CompleteSpace G]

/-- Let `T : H → G` be a compact operator between Hilbert spaces. The **singular values** of `T` are
the numbers `s_1 ≥ s_2 ≥ … > 0` whose squares are the nonzero eigenvalues of `T* T`, each listed as
often as the dimension of its eigenspace.

In Lean: `CstSingular T I s` says that the list `s`, with the indices in `I`, is this list. The
squares are the numbers of a system for `T* T` as in the spectral theorem. -/
@[book "def:cst-singular-values"]
structure CstSingular (T : H →L[𝕜] G) (I : Set ℕ) (s : I → ℝ) : Prop where
  /-- The singular values are positive. -/
  pos : ∀ n, 0 < s n
  /-- The squares are the eigenvalues of `T* T`. -/
  system : ∃ e : I → H, CstSystem (T.adjoint ∘L T) I (fun n => s n ^ 2) e

private theorem cst_gram_symm (T : H →L[𝕜] G) : IsSelfAdjoint (T.adjoint ∘L T) :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSelfAdjoint

private theorem cst_gram_compact {T : H →L[𝕜] G} (hT : IsCompactOperator T) :
    IsCompactOperator (T.adjoint ∘L T) := hT.clm_comp T.adjoint

private theorem cst_gram_inner (T : H →L[𝕜] G) (x y : H) :
    ⟪x, (T.adjoint ∘L T) y⟫_𝕜 = ⟪T x, T y⟫_𝕜 :=
  ContinuousLinearMap.adjoint_inner_right T x (T y)

private theorem cst_gram_ker (T : H →L[𝕜] G) {x : H} (h : (T.adjoint ∘L T) x = 0) : T x = 0 := by
  have h1 := cst_gram_inner T x x
  rw [h, inner_zero_right] at h1
  exact inner_self_eq_zero.mp h1.symm

/-- A compact operator has singular values. -/
theorem cst_exists_singular {T : H →L[𝕜] G} (hT : IsCompactOperator T) :
    ∃ (I : Set ℕ) (s : I → ℝ), CstSingular T I s := by
  obtain ⟨I, μ, e, h⟩ := cst_exists_system (cst_gram_compact hT) (cst_gram_symm T)
  have hpos : ∀ n, 0 < μ n := fun n => by
    refine lt_of_le_of_ne ?_ (h.ne_zero n).symm
    have h1 := cst_gram_inner T (e n) (e n)
    rw [h.apply_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, h.orthonormal.1,
      RCLike.ofReal_one, one_pow, mul_one] at h1
    have h2 := congrArg RCLike.re h1
    rw [RCLike.ofReal_re] at h2
    rw [h2]
    exact inner_self_nonneg
  refine ⟨I, fun n => √(μ n), fun n => Real.sqrt_pos.mpr (hpos n), e, ?_⟩
  rwa [show (fun n => √(μ n) ^ 2) = μ from funext fun n => Real.sq_sqrt (hpos n).le]

/-- **Theorem (Schmidt expansion).** Let `T : H → G` be a compact operator between Hilbert spaces,
with the singular values `s_n`. Let `(e_n)` be orthonormal eigenvectors of `T* T` with
`T* T e_n = s_n² e_n`, as in the spectral theorem, and let `f_n = T e_n / s_n`. Then `(f_n)` is
orthonormal in `G`, and `T x = ∑ s_n ⟨e_n, x⟩ f_n` for each `x ∈ H`. If there are infinitely many
`s_n`, then the sum of the first `N` terms differs from `T` by an operator of norm `s_{N+1}`.

In Lean: the indices start at `0`, so the last part has the number `s N`. It holds for each index
`N` of the list, also for a finite list. -/
@[book "thm:cst-schmidt"]
theorem cst_schmidt {T : H →L[𝕜] G} {I : Set ℕ} {s : I → ℝ} (hs : ∀ n, 0 < s n) {e : I → H}
    (h : CstSystem (T.adjoint ∘L T) I (fun n => s n ^ 2) e) :
    Orthonormal 𝕜 (fun n => (s n : 𝕜)⁻¹ • T (e n)) ∧
    (∀ x, HasSum (fun n => ((s n : 𝕜) * ⟪e n, x⟫_𝕜) • (s n : 𝕜)⁻¹ • T (e n)) (T x)) ∧
    ∀ N : I, ‖T - ∑ n : Fin N, (innerSL 𝕜 (e ⟨n, h.lower n.2.le N.2⟩)).smulRight
      (T (e ⟨n, h.lower n.2.le N.2⟩))‖ = s N := by
  have hs0 : ∀ n, (s n : 𝕜) ≠ 0 := fun n => RCLike.ofReal_ne_zero.mpr (hs n).ne'
  have h1 : Orthonormal 𝕜 fun n => (s n : 𝕜)⁻¹ • T (e n) := by
    refine orthonormal_iff_ite.mpr fun m n => ?_
    rw [inner_smul_left, inner_smul_right, ← cst_gram_inner, h.apply_eq, inner_smul_right,
      orthonormal_iff_ite.mp h.orthonormal, map_inv₀, RCLike.conj_ofReal]
    split_ifs with hmn
    · subst hmn
      have h2 := hs0 m
      push_cast
      field_simp
    · rw [mul_zero, mul_zero, mul_zero]
  have h2 : ∀ x, HasSum (fun n => ((s n : 𝕜) * ⟪e n, x⟫_𝕜) • (s n : 𝕜)⁻¹ • T (e n)) (T x) :=
    fun x => by
      obtain ⟨p, hp1, hp2⟩ := cst_project h.orthonormal x
      have h3 := cst_gram_ker T ((h.ker_iff (cst_gram_symm T) _).mpr hp2)
      rw [map_sub, sub_eq_zero] at h3
      rw [h3]
      refine (hp1.mapL T).congr_fun fun n => ?_
      rw [map_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ (hs0 n), one_mul]
  refine ⟨h1, h2, fun N => ?_⟩
  classical
  let g : Fin N ↪ I := ⟨fun n => ⟨n, h.lower n.2.le N.2⟩, fun m n hmn =>
    Fin.ext (congrArg Subtype.val hmn)⟩
  have h3 : ∑ n : Fin N, (innerSL 𝕜 (e ⟨n, h.lower n.2.le N.2⟩)).smulRight
      (T (e ⟨n, h.lower n.2.le N.2⟩)) =
      cstPart (𝕜 := 𝕜) e (fun n => (s n : 𝕜)⁻¹ • T (e n)) s (Finset.univ.map g) := by
    rw [cstPart, Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_smul, mul_inv_cancel₀ (hs0 _), one_smul]
    rfl
  have hN : N ∉ Finset.univ.map g := fun h4 => by
    obtain ⟨n, -, hn⟩ := Finset.mem_map.mp h4
    exact n.2.ne (congrArg Subtype.val hn)
  rw [h3]
  refine le_antisymm ?_ ?_
  · refine cst_tail_norm h.orthonormal h1 h2 _ (hs N).le fun n hn => ?_
    rw [abs_of_pos (hs n)]
    have h4 : N ≤ n := by
      by_contra h5
      exact hn (Finset.mem_map.mpr ⟨⟨n, not_le.mp h5⟩, Finset.mem_univ _, rfl⟩)
    have h5 := h.antitone N n h4
    rw [abs_of_pos (pow_pos (hs _) 2), abs_of_pos (pow_pos (hs _) 2)] at h5
    exact le_of_sq_le_sq h5 (hs N).le
  · have h4 : (T - cstPart (𝕜 := 𝕜) e (fun n => (s n : 𝕜)⁻¹ • T (e n)) s
        (Finset.univ.map g)) (e N) = T (e N) := by
      rw [sub_apply, cstPart_apply, Finset.sum_eq_zero, sub_zero]
      intro n hn
      rw [h.orthonormal.2 fun h5 : n = N => hN (h5 ▸ hn), mul_zero, zero_smul]
    have h5 := (T - cstPart (𝕜 := 𝕜) e (fun n => (s n : 𝕜)⁻¹ • T (e n)) s
      (Finset.univ.map g)).le_opNorm (e N)
    have h6 := h1.1 N
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hs N),
      inv_mul_eq_one₀ (hs N).ne'] at h6
    rwa [h4, ← h6, h.orthonormal.1, mul_one] at h5

/-! ### Hilbert-Schmidt operators -/

/-- Let `T ∈ B(H, G)`, and let `(u_n)` be a countable complete orthonormal system of `H`. Then `T`
is a **Hilbert-Schmidt operator** if `‖T‖_HS² = ∑ ‖T u_n‖² < ∞`.

In Lean: the system may have any index set. `cst_hs_independent` shows that the sum is the same for
each system. -/
@[book "def:cst-hilbert-schmidt"]
def CstHilbertSchmidt {ι : Type w'} (T : H →L[𝕜] G) (u : ι → H) : Prop :=
  HilbCompleteSystem 𝕜 u ∧ Summable fun i => ‖T (u i)‖ ^ 2

/-- The Hilbert-Schmidt norm of `T`, which is the square root of `∑ ‖T u_n‖²`. -/
@[book "def:cst-hilbert-schmidt"]
noncomputable def cstHsNorm {ι : Type w'} (T : H →L[𝕜] G) (u : ι → H) : ℝ :=
  √(∑' i, ‖T (u i)‖ ^ 2)

omit [CompleteSpace G] in
private theorem cst_parseval {ι : Type w'} (b : HilbertBasis ι 𝕜 G) (y : G) :
    ‖y‖ₑ ^ 2 = ∑' i, ‖⟪b i, y⟫_𝕜‖ₑ ^ 2 := by
  have h1 := cst_norm_sq (𝕜 := 𝕜) b.orthonormal (c := fun i => ⟪b i, y⟫_𝕜) (y := y) (by
    simpa only [b.repr_apply_apply] using b.hasSum_repr y)
  have h2 := ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h1.summable
  rw [h1.tsum_eq] at h2
  simpa only [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)] using h2

private theorem cst_hs_adjoint {ι : Type w'} {κ : Type*} (T : H →L[𝕜] G) (b : HilbertBasis ι 𝕜 H)
    (d : HilbertBasis κ 𝕜 G) : ∑' i, ‖T (b i)‖ₑ ^ 2 = ∑' j, ‖T.adjoint (d j)‖ₑ ^ 2 := by
  rw [tsum_congr fun i => cst_parseval d (T (b i)),
    tsum_congr fun j => cst_parseval b (T.adjoint (d j)), tsum_comm]
  refine tsum_congr fun j => tsum_congr fun i => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, RCLike.eNorm_conj]

/-- The sum `∑ ‖T u_n‖²` does not depend on the complete orthonormal system. -/
theorem cst_hs_independent {ι κ : Type*} (T : H →L[𝕜] G) {u : ι → H} {v : κ → H}
    (hu : HilbCompleteSystem 𝕜 u) (hv : HilbCompleteSystem 𝕜 v) :
    ∑' i, ‖T (u i)‖ₑ ^ 2 = ∑' i, ‖T (v i)‖ₑ ^ 2 := by
  obtain ⟨b, rfl⟩ := hu.exists_basis
  obtain ⟨c, rfl⟩ := hv.exists_basis
  obtain ⟨w, d, -⟩ := exists_hilbertBasis 𝕜 G
  rw [cst_hs_adjoint T b d, cst_hs_adjoint T c d]

omit [CompleteSpace H] [CompleteSpace G] in
private theorem cst_hs_enorm {ι : Type*} {T : H →L[𝕜] G} {u : ι → H}
    (h : Summable fun i => ‖T (u i)‖ ^ 2) :
    ∑' i, ‖T (u i)‖ₑ ^ 2 = ENNReal.ofReal (∑' i, ‖T (u i)‖ ^ 2) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h]
  exact tsum_congr fun i => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem cst_hs_bound {ι : Type*} {T : H →L[𝕜] G} {u : ι → H}
    (hu : HilbCompleteSystem 𝕜 u) (h : Summable fun i => ‖T (u i)‖ ^ 2) :
    ‖T‖ ^ 2 ≤ ∑' i, ‖T (u i)‖ ^ 2 := by
  have h0 : 0 ≤ ∑' i, ‖T (u i)‖ ^ 2 := tsum_nonneg fun i => sq_nonneg _
  have h1 := cst_hs_enorm h
  obtain ⟨b, rfl⟩ := hu.exists_basis
  obtain ⟨w, d, -⟩ := exists_hilbertBasis 𝕜 G
  rw [cst_hs_adjoint T b d] at h1
  refine (pow_le_pow_left₀ (norm_nonneg _) (T.opNorm_le_bound (Real.sqrt_nonneg _)
    fun x => ?_) 2).trans (Real.sq_sqrt h0).le
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt h0, ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg h0 (sq_nonneg _)),
    ENNReal.ofReal_mul h0, ← h1, ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, cst_parseval d (T x),
    ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun j => ?_
  rw [← mul_pow, ← ContinuousLinearMap.adjoint_inner_left]
  refine pow_le_pow_left' ?_ 2
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)

omit [CompleteSpace G] in
private theorem cst_hs_diag {ι κ : Type*} {T : H →L[𝕜] G} {u : ι → H}
    (hu : HilbCompleteSystem 𝕜 u) {e : κ → H} {f : κ → G} (he : Orthonormal 𝕜 e)
    (hf : Orthonormal 𝕜 f) {a : κ → ℝ}
    (hT : ∀ x, HasSum (fun n => ((a n : 𝕜) * ⟪e n, x⟫_𝕜) • f n) (T x))
    (h : Summable fun i => ‖T (u i)‖ ^ 2) :
    HasSum (fun n => a n ^ 2) (∑' i, ‖T (u i)‖ ^ 2) := by
  have h0 : 0 ≤ ∑' i, ‖T (u i)‖ ^ 2 := tsum_nonneg fun i => sq_nonneg _
  have h1 := cst_hs_enorm h
  obtain ⟨b, rfl⟩ := hu.exists_basis
  have h2 : ∀ i, ‖T (b i)‖ₑ ^ 2 = ∑' n, ENNReal.ofReal (a n ^ 2) * ‖⟪b i, e n⟫_𝕜‖ₑ ^ 2 :=
    fun i => by
      have h3 := cst_norm_sq hf (hT (b i))
      have h4 := ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) h3.summable
      rw [h3.tsum_eq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h4
      rw [h4]
      refine tsum_congr fun n => ?_
      rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs, ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), norm_inner_symm, ofReal_norm]
  have h5 : ∑' n, ENNReal.ofReal (a n ^ 2) = ENNReal.ofReal (∑' i, ‖T (b i)‖ ^ 2) := by
    rw [← h1, tsum_congr h2, tsum_comm]
    refine tsum_congr fun n => ?_
    rw [ENNReal.tsum_mul_left, ← cst_parseval b (e n), ← ofReal_norm, he.1, ENNReal.ofReal_one,
      one_pow, mul_one]
  have h6 : Summable fun n => a n ^ 2 := by
    have h7 := ENNReal.summable_toReal (h5.trans_ne ENNReal.ofReal_ne_top)
    exact h7.congr fun n => ENNReal.toReal_ofReal (sq_nonneg _)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) h6,
    ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun n => sq_nonneg _) h0] at h5
  rw [← h5]
  exact h6.hasSum

/-- **Proposition (Hilbert-Schmidt operators are compact).** Let `T ∈ B(H, G)` be a Hilbert-Schmidt
operator. Then `‖T‖ ≤ ‖T‖_HS`, `T` is compact, and `‖T‖_HS² = ∑ s_n(T)²`. If `G = H` and `T` is
self-adjoint, then `‖T‖_HS² = ∑ μ_n²`.

In Lean: the last part is about each self-adjoint Hilbert-Schmidt operator `S` on `H`. -/
@[book "prop:cst-hs-compact"]
theorem cst_hs_compact {ι : Type*} {u : ι → H} :
    (∀ T : H →L[𝕜] G, CstHilbertSchmidt T u → ‖T‖ ≤ cstHsNorm T u ∧ IsCompactOperator T ∧
      ∀ (I : Set ℕ) (s : I → ℝ), CstSingular T I s →
        HasSum (fun n => s n ^ 2) (cstHsNorm T u ^ 2)) ∧
    ∀ S : H →L[𝕜] H, CstHilbertSchmidt S u → IsSelfAdjoint S →
      ∀ (I : Set ℕ) (μ : I → ℝ) (e : I → H), CstSystem S I μ e →
        HasSum (fun n => μ n ^ 2) (cstHsNorm S u ^ 2) := by
  classical
  refine ⟨fun T hT => ⟨?_, ?_, fun I s hs => ?_⟩, fun S hS _ I μ e h => ?_⟩
  · exact Real.le_sqrt_of_sq_le (cst_hs_bound hT.1 hT.2)
  · let F : Finset ι → H →L[𝕜] G := fun s => ∑ i ∈ s, (innerSL 𝕜 (u i)).smulRight (T (u i))
    have hF : ∀ s i, (T - F s) (u i) = if i ∈ s then 0 else T (u i) := fun s i => by
      have h1 : F s (u i) = ∑ j ∈ s, if j = i then T (u i) else 0 := by
        rw [sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          orthonormal_iff_ite.mp hT.1.orthonormal]
        split_ifs with h2
        · rw [one_smul, h2]
        · rw [zero_smul]
      rw [sub_apply, h1, Finset.sum_ite_eq']
      split_ifs
      · rw [sub_self]
      · rw [sub_zero]
    have hS : ∀ s : Finset ι, HasSum (fun i => ‖(T - F s) (u i)‖ ^ 2)
        (∑' i, ‖T (u i)‖ ^ 2 - ∑ i ∈ s, ‖T (u i)‖ ^ 2) := fun s => by
      have h1 : HasSum (fun i => if i ∈ s then ‖T (u i)‖ ^ 2 else 0)
          (∑ i ∈ s, if i ∈ s then ‖T (u i)‖ ^ 2 else 0) :=
        hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right hn
      rw [Finset.sum_congr rfl fun n hn => ite_eq_left hn] at h1
      refine (hT.2.hasSum.sub h1).congr_fun fun i => ?_
      rw [hF]
      split_ifs
      · rw [norm_zero, sub_self, zero_pow two_ne_zero]
      · rw [sub_zero]
    refine isCompactOperator_of_tendsto (l := atTop) (F := F) ?_ (Eventually.of_forall fun s => ?_)
    · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have h1 : Tendsto (fun s : Finset ι => √(∑' i, ‖T (u i)‖ ^ 2 - ∑ i ∈ s, ‖T (u i)‖ ^ 2))
          atTop (𝓝 0) := by
        have h2 := (tendsto_const_nhds (x := ∑' i, ‖T (u i)‖ ^ 2)).sub hT.2.hasSum
        rw [sub_self] at h2
        have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
        rwa [Real.sqrt_zero] at h3
      refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) h1
      rw [norm_sub_rev, ← (hS s).tsum_eq]
      exact Real.le_sqrt_of_sq_le (cst_hs_bound hT.1 (hS s).summable)
    · have h1 : (F s).range ≤ Submodule.span 𝕜 ((fun i => T (u i)) '' s) := by
        rintro _ ⟨x, rfl⟩
        change F s x ∈ _
        rw [sum_apply]
        exact Submodule.sum_mem _ fun n hn =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
      have h2 : FiniteDimensional 𝕜 (Submodule.span 𝕜 ((fun i => T (u i)) '' s)) :=
        FiniteDimensional.span_of_finite 𝕜 (s.finite_toSet.image _)
      exact fred_finite_rank_compact (Submodule.finiteDimensional_of_le h1)
  · obtain ⟨e, he⟩ := hs.system
    have h1 := cst_schmidt hs.pos he
    rw [cstHsNorm, Real.sq_sqrt (tsum_nonneg fun i => sq_nonneg _)]
    exact cst_hs_diag hT.1 he.orthonormal h1.1 h1.2.1 hT.2
  · rw [cstHsNorm, Real.sq_sqrt (tsum_nonneg fun i => sq_nonneg _)]
    exact cst_hs_diag hS.1 h.orthonormal h.orthonormal h.hasSum hS.2

/-- A compact operator `T : H → G` between Hilbert spaces is a **trace class operator** if
`∑ s_n(T) < ∞`. -/
@[book "def:cst-trace-class"]
structure CstTraceClass (T : H →L[𝕜] G) : Prop where
  /-- The operator is compact. -/
  compact : IsCompactOperator T
  /-- The sum of the singular values is finite. -/
  summable : ∃ (I : Set ℕ) (s : I → ℝ), CstSingular T I s ∧ Summable s

/-- If `T ∈ B(H)` is positive and of trace class, its **trace** is `tr T = ∑ μ_n`.

In Lean: `CstHasTrace T t` says that `T` has the trace `t`. -/
@[book "def:cst-trace-class"]
structure CstHasTrace (T : H →L[𝕜] H) (t : ℝ) : Prop where
  /-- The operator is positive. -/
  positive : T.IsPositive
  /-- The operator is of trace class. -/
  traceClass : CstTraceClass T
  /-- The number `t` is the sum of the eigenvalues. -/
  hasSum : ∃ (I : Set ℕ) (μ : I → ℝ) (e : I → H), CstSystem T I μ e ∧ HasSum μ t

/-- A continuous function `k` on `[a, b]²` is a **Mercer kernel** if `k(y, x)` is the conjugate of
`k(x, y)` for all `x, y`, and if `∑ conj(c_i) k(x_i, x_j) c_j ≥ 0` for all points
`x_1, …, x_m ∈ [a, b]` and all numbers `c_1, …, c_m`.

In Lean: `k` is a function on all pairs of real numbers, and only its values on `[a, b]²` count. A
number of `𝕜` is `≥ 0` if its real part is `≥ 0` and its imaginary part is `0`. The imaginary part
of the sum is `0` by the second condition, so only the real part is in the definition. -/
@[book "def:cst-positive-kernel"]
structure CstMercerKernel (a b : ℝ) (k : ℝ → ℝ → 𝕜) : Prop where
  /-- The kernel is continuous. -/
  continuousOn : ContinuousOn (Function.uncurry k) (Icc a b ×ˢ Icc a b)
  /-- The kernel is hermitian. -/
  conj_symm : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, k y x = starRingEnd 𝕜 (k x y)
  /-- The sums are not negative. -/
  nonneg : ∀ (m : ℕ) (x : Fin m → ℝ) (c : Fin m → 𝕜), (∀ i, x i ∈ Icc a b) →
    0 ≤ RCLike.re (∑ i, ∑ j, starRingEnd 𝕜 (c i) * k (x i) (x j) * c j)

end Functions

/-- **Proposition (the sum of `1/n²`).** `∑_{n ≥ 1} 1/n² = π²/6`.

In Lean: the index starts at `0`. The proof is that of Chapter 2. -/
@[book "prop:cst-basel"]
theorem cst_basel : HasSum (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) :=
  hilb_basel

/-! ### The string -/

section String

/-- The function `u` is a solution of the problem of the string with the number `l`: it is twice
continuously differentiable on `[0, 1]`, with `-u'' = l u` and `u(0) = u(1) = 0`.

In Lean: `v` is the derivative of `u`. At the ends of the interval the derivatives are one-sided.
The second derivative is `-l u`, which is continuous since `u` is. -/
def CstString (l : ℂ) (u : ℝ → ℂ) : Prop :=
  ∃ v : ℝ → ℂ, (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (v x) (Icc 0 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (-(l * u x)) (Icc 0 1) x) ∧ u 0 = 0 ∧ u 1 = 0

private theorem cst_const {f : ℝ → ℂ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f 0 (Icc 0 1) x) : ∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 :=
  constant_of_has_deriv_right_zero (fun x hx => (h x hx).continuousWithinAt) fun x hx =>
    (h x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1))

/-- The solution of `-w'' = v`, `w(0) = w(1) = 0` by the integral with the kernel. -/
private theorem cst_green {v : ℝ → ℂ} (hv : Continuous v) :
    ∃ w w' : ℝ → ℂ, (∀ x, HasDerivAt w (w' x) x) ∧ (∀ x, HasDerivAt w' (-v x) x) ∧
      w 0 = 0 ∧ w 1 = 0 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, w x = ∫ y in (0 : ℝ)..1, ((min x y - x * y : ℝ) : ℂ) * v y := by
  let A : ℝ → ℂ := fun x => ∫ y in (0 : ℝ)..x, (y : ℂ) * v y
  let B : ℝ → ℂ := fun x => ∫ y in (0 : ℝ)..x, (1 - (y : ℂ)) * v y
  have hc1 : Continuous fun y : ℝ => (y : ℂ) * v y := by fun_prop
  have hc2 : Continuous fun y : ℝ => (1 - (y : ℂ)) * v y := by fun_prop
  have hA : ∀ x : ℝ, HasDerivAt A ((x : ℂ) * v x) x := fun x => hc1.integral_hasStrictDerivAt 0 x
    |>.hasDerivAt
  have hB : ∀ x : ℝ, HasDerivAt B ((1 - (x : ℂ)) * v x) x := fun x =>
    hc2.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  have hx : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := fun x =>
    (hasDerivAt_id x).ofReal_comp
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  refine ⟨fun x => (1 - (x : ℂ)) * A x + (x : ℂ) * (B 1 - B x), fun x => B 1 - B x - A x,
    fun x => ?_, fun x => ?_, ?_, ?_, fun x hx1 => ?_⟩
  · refine ((((hx x).const_sub 1).mul (hA x)).add ((hx x).mul ((hB x).const_sub (B 1)))).congr_deriv
      ?_
    ring
  · refine (((hB x).const_sub (B 1)).sub (hA x)).congr_deriv ?_
    ring
  · change (1 - ((0 : ℝ) : ℂ)) * A 0 + ((0 : ℝ) : ℂ) * (B 1 - B 0) = 0
    rw [hA0, Complex.ofReal_zero, zero_mul, mul_zero, zero_add]
  · change (1 - ((1 : ℝ) : ℂ)) * A 1 + ((1 : ℝ) : ℂ) * (B 1 - B 1) = 0
    rw [Complex.ofReal_one, sub_self, sub_self, zero_mul, mul_zero, zero_add]
  · have hc : Continuous fun y : ℝ => ((min x y - x * y : ℝ) : ℂ) * v y := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
      (hc.intervalIntegrable x 1)]
    have h1 : ∫ y in (0 : ℝ)..x, ((min x y - x * y : ℝ) : ℂ) * v y = (1 - (x : ℂ)) * A x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hx1.1] at hy
      rw [min_eq_right hy.2]
      push_cast
      ring
    have h2 : ∫ y in x..1, ((min x y - x * y : ℝ) : ℂ) * v y = (x : ℂ) * (B 1 - B x) := by
      have h3 : B 1 - B x = ∫ y in x..1, (1 - (y : ℂ)) * v y :=
        intervalIntegral.integral_interval_sub_left (hc2.intervalIntegrable 0 1)
          (hc2.intervalIntegrable 0 x)
      rw [h3, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hx1.2] at hy
      rw [min_eq_left hy.1]
      push_cast
      ring
    rw [h1, h2]

/-- **Proposition (the string and the operator `K`).** Let `l ∈ ℂ`, and let `u` be a continuous
function on `[0, 1]`. Then `u` is twice continuously differentiable with `-u'' = l u` and
`u(0) = u(1) = 0` if and only if `u = l K u`. Here `K` is the integral operator with the kernel
`min(x, y) - x y`. -/
@[book "prop:cst-string"]
theorem cst_string {l : ℂ} {u : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1)) :
    CstString l u ↔ ∀ x ∈ Icc (0 : ℝ) 1,
      u x = l * ∫ y in (0 : ℝ)..1, ((min x y - x * y : ℝ) : ℂ) * u y := by
  let v : ℝ → ℂ := IccExtend (zero_le_one' ℝ) ((Icc (0 : ℝ) 1).domRestrict u)
  have hv : Continuous v := (continuousOn_iff_continuous_domRestrict.mp hu).Icc_extend'
  have hvu : ∀ x ∈ Icc (0 : ℝ) 1, v x = u x := fun x hx =>
    IccExtend_of_mem (zero_le_one' ℝ) ((Icc (0 : ℝ) 1).domRestrict u) hx
  obtain ⟨w, w', h1, h2, h3, h4, h5⟩ := cst_green hv
  have h6 : ∀ x ∈ Icc (0 : ℝ) 1,
      ∫ y in (0 : ℝ)..1, ((min x y - x * y : ℝ) : ℂ) * u y = w x := fun x hx => by
    rw [h5 x hx]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (zero_le_one' ℝ)] at hy
    rw [hvu y hy]
  have hl0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hl1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  constructor
  · rintro ⟨u', hu1, hu2, hu3, hu4⟩ x hx
    rw [h6 x hx]
    have h7 := cst_const (f := fun x => u' x - l * w' x) fun x hx => by
      refine ((hu2 x hx).sub ((h2 x).hasDerivWithinAt.const_mul l)).congr_deriv ?_
      rw [hvu x hx]
      ring
    have h8 := cst_const (f := fun x => u x - l * w x - (u' 0 - l * w' 0) * (x : ℂ)) fun x hx => by
      have h9 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
      refine (((hu1 x hx).sub ((h1 x).hasDerivWithinAt.const_mul l)).sub
        (h9.hasDerivWithinAt.const_mul (u' 0 - l * w' 0))).congr_deriv ?_
      rw [← h7 x hx]
      ring
    have h9 := h8 1 hl1
    have h10 := h8 x hx
    simp only [hu3, hu4, h3, h4, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, mul_one,
      sub_zero, zero_sub, neg_eq_zero] at h9 h10
    rw [h9, zero_mul, sub_zero] at h10
    exact sub_eq_zero.mp h10
  · intro h
    have h7 : ∀ x ∈ Icc (0 : ℝ) 1, u x = l * w x := fun x hx => by rw [h x hx, h6 x hx]
    refine ⟨fun x => l * w' x, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
    · exact ((h1 x).hasDerivWithinAt.const_mul l).congr h7 (h7 x hx)
    · refine ((h2 x).hasDerivWithinAt.const_mul l).congr_deriv ?_
      rw [hvu x hx, mul_neg]
    · rw [h7 0 hl0, h3, mul_zero]
    · rw [h7 1 hl1, h4, mul_zero]

/-- The problem of the string has a solution other than `0` exactly for the numbers `n² π²` with
`n ≥ 1`. -/
theorem cst_string_eigenvalue (l : ℂ) :
    (∃ u, CstString l u ∧ ∃ x ∈ Icc (0 : ℝ) 1, u x ≠ 0) ↔
      ∃ n : ℕ, 1 ≤ n ∧ l = (n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 := by
  have hl1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  constructor
  · rintro ⟨u, hu, x, hx, hx0⟩
    have hl : l ≠ 0 := by
      rintro rfl
      have hc : ContinuousOn u (Icc 0 1) := by
        obtain ⟨u', h1, -⟩ := hu
        exact fun x hx => (h1 x hx).continuousWithinAt
      exact hx0 (((cst_string hc).mp hu x hx).trans (zero_mul _))
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq l two_pos
    have hw0 : w ≠ 0 := fun h => hl (by rw [← hw, h, zero_pow two_ne_zero])
    obtain ⟨u', h1, h2, h3, h4⟩ := hu
    have key : ∀ c : ℂ, c ^ 2 = -l → ∀ y ∈ Icc (0 : ℝ) 1,
        u' y + c * u y = u' 0 * Complex.exp (c * y) := fun c hc y hy => by
      have h5 := cst_const (f := fun y => (u' y + c * u y) * Complex.exp (-(c * (y : ℂ))))
        (fun y hy => by
          have h6 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
          refine (((h2 y hy).add ((h1 y hy).const_mul c)).mul
            ((h6.const_mul c).neg.cexp.hasDerivWithinAt)).congr_deriv ?_
          have h7 : l = -c ^ 2 := by rw [hc, neg_neg]
          rw [h7]
          simp only [Pi.neg_apply, Pi.add_apply]
          ring) y hy
      simp only [h3, Complex.ofReal_zero, mul_zero, add_zero, neg_zero, Complex.exp_zero,
        mul_one] at h5
      rw [← h5, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hI : (w * Complex.I) ^ 2 = -l := by
      rw [mul_pow, Complex.I_sq, hw, mul_neg_one]
    have k1 := key (w * Complex.I) hI
    have k2 := key (-(w * Complex.I)) (by rw [neg_sq, hI])
    have hu0 : u' 0 ≠ 0 := fun h => by
      have h5 := k1 x hx
      have h6 := k2 x hx
      rw [h, zero_mul] at h5 h6
      have h7 : 2 * (w * Complex.I) * u x = 0 := by linear_combination h5 - h6
      exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hw0 Complex.I_ne_zero)) hx0 h7
    have h5 := k1 1 hl1
    have h6 := k2 1 hl1
    rw [h4, mul_zero, add_zero, Complex.ofReal_one, mul_one] at h5 h6
    have h7 := mul_left_cancel₀ hu0 (h6.symm.trans h5)
    have h8 : Complex.sin w = 0 := by
      rw [Complex.sin, neg_mul, h7, sub_self, zero_mul, zero_div]
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h8
    refine ⟨k.natAbs, Nat.one_le_iff_ne_zero.mpr fun h9 => hw0 ?_, ?_⟩
    · rw [hk, Int.natAbs_eq_zero.mp h9, Int.cast_zero, zero_mul]
    · have h9 : ((k.natAbs : ℂ)) ^ 2 = (k : ℂ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
      rw [← hw, hk, mul_pow, h9]
  · rintro ⟨n, hn, rfl⟩
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (n : ℂ) * (Real.pi : ℂ) * (y : ℂ))
        ((n : ℂ) * (Real.pi : ℂ)) y := fun y => by
      have h6 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
      exact (h6.const_mul _).congr_deriv (mul_one _)
    refine ⟨fun y => Complex.sin ((n : ℂ) * (Real.pi : ℂ) * (y : ℂ)),
      ⟨fun y => Complex.cos ((n : ℂ) * (Real.pi : ℂ) * (y : ℂ)) * ((n : ℂ) * (Real.pi : ℂ)),
        fun y _ => ((Complex.hasDerivAt_sin _).comp y (hd y)).hasDerivWithinAt,
        fun y _ => ?_, ?_, ?_⟩, 1 / (2 * n), ⟨?_, ?_⟩, ?_⟩
    · refine (((Complex.hasDerivAt_cos _).comp y (hd y)).mul_const
        ((n : ℂ) * (Real.pi : ℂ))).hasDerivWithinAt.congr_deriv ?_
      change -Complex.sin ((n : ℂ) * (Real.pi : ℂ) * (y : ℂ)) * ((n : ℂ) * (Real.pi : ℂ)) *
        ((n : ℂ) * (Real.pi : ℂ)) = -((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 *
          Complex.sin ((n : ℂ) * (Real.pi : ℂ) * (y : ℂ)))
      ring
    · change Complex.sin ((n : ℂ) * (Real.pi : ℂ) * ((0 : ℝ) : ℂ)) = 0
      rw [Complex.ofReal_zero, mul_zero, Complex.sin_zero]
    · change Complex.sin ((n : ℂ) * (Real.pi : ℂ) * ((1 : ℝ) : ℂ)) = 0
      rw [Complex.ofReal_one, mul_one, Complex.sin_nat_mul_pi]
    · positivity
    · rw [div_le_one (by positivity)]
      have h7 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      linarith
    · change Complex.sin ((n : ℂ) * (Real.pi : ℂ) * ((1 / (2 * n) : ℝ) : ℂ)) ≠ 0
      have h7 : (n : ℂ) * (Real.pi : ℂ) * ((1 / (2 * n) : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by
        have h8 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
        push_cast
        field_simp
      rw [h7, Complex.sin_pi_div_two]
      exact one_ne_zero

/-- The number `N(t)` of the `l ≤ t` for which the problem of the string has a solution other than
`0`. -/
noncomputable def cstStringCount (t : ℝ) : ℕ :=
  {l : ℝ | l ≤ t ∧ ∃ u, CstString l u ∧ ∃ x ∈ Icc (0 : ℝ) 1, u x ≠ 0}.ncard

/-- **Proposition (Weyl's law for the string).** For `t ≥ 0`, `N(t) = ⌊√t / π⌋`. In particular
`N(t) / √t → 1/π` as `t → ∞`. -/
@[book "prop:cst-weyl-string"]
theorem cst_weyl_string : (∀ t, 0 ≤ t → cstStringCount t = ⌊√t / Real.pi⌋₊) ∧
    Tendsto (fun t => (cstStringCount t : ℝ) / √t) atTop (𝓝 (1 / Real.pi)) := by
  have hpi := Real.pi_pos
  have h0 : ∀ t, 0 ≤ t → cstStringCount t = ⌊√t / Real.pi⌋₊ := fun t ht => by
    have h1 : {l : ℝ | l ≤ t ∧ ∃ u, CstString l u ∧ ∃ x ∈ Icc (0 : ℝ) 1, u x ≠ 0} =
        (fun n : ℕ => (n : ℝ) ^ 2 * Real.pi ^ 2) '' (Finset.Icc 1 ⌊√t / Real.pi⌋₊ : Finset ℕ) := by
      ext l
      have h2 : ∀ n : ℕ, (n : ℝ) ^ 2 * Real.pi ^ 2 ≤ t ↔ n ≤ ⌊√t / Real.pi⌋₊ := fun n => by
        rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hpi, ← mul_pow,
          Real.le_sqrt (by positivity) ht]
      constructor
      · rintro ⟨hl, h3⟩
        obtain ⟨n, hn, h4⟩ := (cst_string_eigenvalue _).mp h3
        have h5 : l = (n : ℝ) ^ 2 * Real.pi ^ 2 := by exact_mod_cast h4
        exact ⟨n, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hn, (h2 n).mp (h5 ▸ hl)⟩), h5.symm⟩
      · rintro ⟨n, hn, rfl⟩
        have h3 := Finset.mem_Icc.mp (Finset.mem_coe.mp hn)
        exact ⟨(h2 n).mpr h3.2, (cst_string_eigenvalue _).mpr ⟨n, h3.1, by push_cast; rfl⟩⟩
    rw [cstStringCount, h1, ncard_image_of_injective, ncard_coe_finset, Nat.card_Icc,
      Nat.add_sub_cancel]
    intro m n hmn
    have h2 := mul_right_cancel₀ (pow_ne_zero 2 hpi.ne') hmn
    exact Nat.cast_injective ((pow_left_inj₀ (Nat.cast_nonneg m) (Nat.cast_nonneg n)
      two_ne_zero).mp h2)
  refine ⟨h0, ?_⟩
  have h1 : Tendsto (fun t => √t / Real.pi) atTop atTop :=
    Real.tendsto_sqrt_atTop.atTop_div_const hpi
  have h2 := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp h1).mul_const (1 / Real.pi)
  rw [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h3 : 0 < √t := Real.sqrt_pos.mpr ht
  rw [h0 t ht.le]
  change (⌊√t / Real.pi⌋₊ : ℝ) / (√t / Real.pi) * (1 / Real.pi) = _
  field_simp

end String

end Math3.N7
