/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Math3.Exercises.F4.Ch09FormalizingLinearMaps

/-!
# F4 Formal Mathematics, Chapter 9: solutions

The solutions of the exercises in `Math3.Exercises.F4.Ch09FormalizingLinearMaps`. Each solution
is a theorem that proves the statement of the exercise, and carries the same label of the book.
-/

open Module Matrix

namespace Math3.Solutions.F4

open Math3.Exercises.F4

/-- The rank-nullity theorem of Section 9.6, from the quotient by the kernel. -/
theorem rank_nullity {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [FiniteDimensional K V] (T : V →ₗ[K] W) :
    finrank K V = finrank K (LinearMap.ker T) + finrank K (LinearMap.range T) := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker T)
  have h2 := LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange T)
  omega

/-- Solution of the exercise `exr:fla-state-five`. Each statement holds: (a) by `map_sub`, (b) by
`LinearMap.finrank_le_finrank_of_injective`, (c) by `Module.Basis.constr`, (d) by
`LinearEquiv.ofBijective`, and (e) since the trace of a product does not depend on the order. -/
@[book "exr:fla-state-five"]
theorem flaStateFive : FlaStateFive := by
  intro K _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ h
    rw [LinearMap.mem_ker, map_sub, h, sub_eq_zero]
  · intro _ _ _ hT
    exact LinearMap.finrank_le_finrank_of_injective hT
  · intro _ b w
    refine ⟨b.constr K w, fun i => b.constr_basis K w i, ?_⟩
    intro S hS
    apply b.ext
    intro i
    rw [hS, b.constr_basis]
  · intro T hT
    let e := LinearEquiv.ofBijective T hT
    exact ⟨e.symm.toLinearMap, fun w => e.apply_symm_apply w, fun v => e.symm_apply_apply v⟩
  · intro _ _ P hP
    have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hd, Matrix.one_mul]

/-- The right shift on sequences: the value at `0` is `0`, and the value at `n + 1` is `f n`. -/
def rightShift : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun f n := if n = 0 then 0 else f (n - 1)
  map_add' f g := by
    funext n
    by_cases h : n = 0 <;> simp [h]
  map_smul' c f := by
    funext n
    by_cases h : n = 0 <;> simp [h]

/-- Solution of the exercise `exr:fla-read-statement`. The text tries to formalize the case of an
operator of "injective is surjective", and it lacks `[FiniteDimensional K V]`. The right shift on
the sequences is injective, and no sequence goes to the constant sequence `1`. -/
@[book "exr:fla-read-statement"]
theorem flaReadStatement : FlaReadStatement := by
  refine ⟨rightShift, ?_, ?_⟩
  · intro f g h
    funext n
    have := congrFun h (n + 1)
    simpa [rightShift] using this
  · intro hs
    obtain ⟨f, hf⟩ := hs (fun _ => 1)
    have := congrFun hf 0
    simp [rightShift] at this

/-- Solution of the exercise `exr:fla-eval-matrix`. The lines print `![0, 2]`, `!![2, 1; 4, 3]`
and `![12, 26]`. -/
@[book "exr:fla-eval-matrix"]
theorem flaEvalMatrix : FlaEvalMatrix := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · ext i
    fin_cases i <;> norm_num

/-- Solution of the exercise `exr:fla-ker-member`. The vector `![1, 0]` is the first column, so
`![1, 0, 0]` goes to it. -/
@[book "exr:fla-ker-member"]
theorem flaKerMember : FlaKerMember := by
  refine ⟨?_, ⟨![1, 0, 0], ?_⟩⟩
  · rw [LinearMap.mem_ker]
    ext i
    fin_cases i <;> norm_num
  · ext i
    fin_cases i <;> simp

/-- A `LinMap` sends `0` to `0`. -/
theorem linMap_map_zero {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (T : LinMap K V W) : T 0 = 0 := by
  have h := T.map_smul 0 0
  rwa [zero_smul, zero_smul] at h

/-- A `LinMap` sends a finite sum to the sum of the values. -/
theorem linMap_map_sum {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (T : LinMap K V W) {ι : Type*} (s : Finset ι) (f : ι → V) :
    T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using linMap_map_zero T
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, T.map_add, ih]

/-- Solution of the exercise `exr:fla-linear-map-rules`. Induction on the finset, then
`map_smul` in each term. -/
@[book "exr:fla-linear-map-rules"]
theorem flaLinearMapRules : FlaLinearMapRules := by
  intro _ _ _ _ _ _ _ _ T
  refine ⟨fun _ s f => linMap_map_sum T s f, fun _ c v => ?_⟩
  rw [linMap_map_sum]
  simp only [T.map_smul]

/-- Solution of the exercise `exr:fla-projection-kernel`. The projection is built by hand, and
both sets are compared member by member. -/
@[book "exr:fla-projection-kernel"]
theorem flaProjectionKernel : FlaProjectionKernel := by
  intro _ _
  refine ⟨⟨⟨fun p => (p.1, 0), fun _ _ => by simp, fun _ _ => by simp⟩, fun _ => rfl⟩, ?_⟩
  intro proj hp
  constructor
  · ext p
    change proj p = 0 ↔ p.1 = 0
    rw [hp]
    simp [Prod.ext_iff]
  · ext w
    change (∃ p, proj p = w) ↔ w.2 = 0
    constructor
    · rintro ⟨p, rfl⟩
      rw [hp]
    · intro hw
      exact ⟨w, by rw [hp]; exact Prod.ext rfl hw.symm⟩

/-- Solution of the exercise `exr:fla-rotation`. After `simp` with the addition formulas, each
coordinate is an equation of polynomials, and `ring` proves it. -/
@[book "exr:fla-rotation"]
theorem flaRotation : FlaRotation := by
  refine ⟨fun _ _ A => ⟨⟨fun x => A *ᵥ x, fun x y => Matrix.mulVec_add A x y,
    fun c x => Matrix.mulVec_smul A c x⟩, fun _ => rfl⟩, ?_⟩
  intro rot hrot
  constructor
  · intro θ
    rw [hrot]
    ext i
    fin_cases i <;> simp
  · intro θ φ x
    rw [hrot, hrot, hrot]
    ext i
    fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Solution of the exercise `exr:fla-zero-map`. Part 4 of the example on kernels and images in
A1 states both facts. The rank is `0` and the nullity is `dim V`, so the rank-nullity theorem
becomes `dim V = dim V + 0`. -/
@[book "exr:fla-zero-map"]
theorem flaZeroMap : FlaZeroMap := by
  intro _ _ _ _ _ _ _ _
  refine ⟨⟨⟨fun _ => 0, fun _ _ => by simp, fun _ _ => by simp⟩, fun _ => rfl⟩, ?_⟩
  intro Z hZ
  constructor
  · ext v
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hZ v
  · ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, rfl⟩
      exact hZ v
    · rintro rfl
      exact ⟨0, hZ 0⟩

/-- Solution of the exercise `exr:fla-equiv-id`. Both sides are structures built from the same
function and from proofs. The functions agree by unfolding the definitions, and the proofs agree
by proof irrelevance, so `rfl` proves both. -/
@[book "exr:fla-equiv-id"]
theorem flaEquivId : FlaEquivId :=
  fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩

/-- Solution of the exercise `exr:fla-dimension-bounds`. For an injective map the kernel is `⊥`,
and for a surjective map the image is `⊤`; the rank-nullity theorem does the rest. -/
@[book "exr:fla-dimension-bounds"]
theorem flaDimensionBounds : FlaDimensionBounds := by
  intro _ _ _ _ _ _ _ _ _ _ T
  constructor
  · intro h
    have h1 := rank_nullity T
    have h2 := Submodule.finrank_le (LinearMap.range T)
    rw [LinearMap.ker_eq_bot.mpr h, finrank_bot] at h1
    omega
  · intro h
    have h1 := rank_nullity T
    rw [LinearMap.range_eq_top.mpr h, finrank_top] at h1
    omega

/-- Solution of the exercise `exr:fla-map-from-basis`. The map is `b.constr K w`, and
`Module.Basis.ext` gives the uniqueness. -/
@[book "exr:fla-map-from-basis"]
theorem flaMapFromBasis : FlaMapFromBasis := by
  intro K _ _ _ _ _ _ _ _ b w
  refine ⟨b.constr K w, fun i => b.constr_basis K w i, ?_⟩
  intro S hS
  apply b.ext
  intro i
  rw [hS, b.constr_basis]

/-- Solution of the exercise `exr:fla-matrix-rank-nullity`. The rank of `A` is the dimension of
the range of `A.mulVecLin`. This is the count of A1, Chapter 2: the rank plus the number of free
variables is the number of unknowns. -/
@[book "exr:fla-matrix-rank-nullity"]
theorem flaMatrixRankNullity : FlaMatrixRankNullity := by
  intro _ _ _ _ A
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

/-- Solution of the exercise `exr:fla-nonzero-kernel`. A zero kernel gives
`dim V = dim (range T) ≤ dim W`. For a matrix with more columns than rows, the homogeneous system
has a solution that is not zero. -/
@[book "exr:fla-nonzero-kernel"]
theorem flaNonzeroKernel : FlaNonzeroKernel := by
  intro _ _ _ _ _ _ _ _ _ _ T h
  have h1 := rank_nullity T
  have h2 := Submodule.finrank_le (LinearMap.range T)
  have h3 : LinearMap.ker T ≠ ⊥ := by
    intro hk
    rw [hk, finrank_bot] at h1
    omega
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  exact ⟨v, hne, hv⟩

/-- Solution of the exercise `exr:fla-inverse-linear`. The inverse is `Function.surjInv h.2`, and
each law follows after `T` by the injectivity `h.1`. -/
@[book "exr:fla-inverse-linear"]
theorem flaInverseLinear : FlaInverseLinear := by
  intro _ _ _ _ _ _ _ _ T h
  have hr : ∀ w, T (Function.surjInv h.2 w) = w := Function.surjInv_eq h.2
  refine ⟨⟨Function.surjInv h.2, fun u w => h.1 ?_, fun c w => h.1 ?_⟩, hr, fun v => h.1 ?_⟩
  · rw [T.map_add, hr, hr, hr]
  · rw [T.map_smul, hr, hr]
  · exact hr (T v)

/-- Solution of the exercise `exr:fla-change-of-basis`. The inverse of `b.toMatrix b'` is
`b'.toMatrix b`, and `basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix` is the change of
basis. -/
@[book "exr:fla-change-of-basis"]
theorem flaChangeOfBasis : FlaChangeOfBasis := by
  intro _ _ _ _ _ _ b b' T
  have hinv : (b.toMatrix b')⁻¹ = b'.toMatrix b :=
    Matrix.inv_eq_left_inv (b'.toMatrix_mul_toMatrix_flip b)
  rw [hinv, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]

/-- Solution of the exercise `exr:fla-section-six`. The inverse comes from
`LinearEquiv.ofBijective`. Mathlib has the other two results as
`FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq` and
`LinearMap.injective_iff_surjective_of_finrank_eq_finrank`, for more general rings and modules. -/
@[book "exr:fla-section-six"]
theorem flaSectionSix : FlaSectionSix := by
  intro _ _ _ _ _ _ _ _
  refine ⟨?_, fun _ _ => FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq,
    fun _ _ => LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl⟩
  intro T hT
  let e := LinearEquiv.ofBijective T hT
  exact ⟨e.symm.toLinearMap, fun w => e.apply_symm_apply w, fun v => e.symm_apply_apply v⟩

end Math3.Solutions.F4
