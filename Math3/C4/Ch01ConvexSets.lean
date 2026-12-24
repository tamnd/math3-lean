/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Matrix.Mul
import Math3.Core

/-!
# C4 Chapter 1: Convex sets

This module states and proves results of Chapter 1 of the volume C4.

* Convex combinations, the operations that keep convexity, and the segment principle.
* The convex hull, the hull as the set of convex combinations, Carathéodory's theorem and the
  compactness of the hull of a compact set.
* Affine hull, relative interior, convex cones and the dual cone.
* The projection onto a closed convex set, its obtuse angle test and its nonexpansiveness.
* Separation of a point from a closed convex set, closed convex sets as intersections of
  half-spaces, the projection onto a cone, the bidual cone and supporting hyperplanes.
* Polyhedra, polytopes and extreme points.

Not stated here: Carathéodory's theorem for cones, closed and self-dual cones, the projections
onto a box, a ball and the simplex with their algorithms, the separation of two disjoint convex
sets, Farkas's lemma with its corollaries and Gordan's theorem, the active constraints at the
extreme points of a polyhedron and the algorithm for its vertices, pointed cones, Minkowski's
theorem and the theorem of Minkowski and Weyl for bounded polyhedra.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.C4.Cvxs

open Set Module
open scoped RealInnerProductSpace Pointwise

section Combinations

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Definition (convex combination).** Let `x_1, ..., x_k ∈ ℝ^n`. A convex combination of
`x_1, ..., x_k` is a point `λ_1 x_1 + ... + λ_k x_k` with `λ_i ≥ 0` and
`λ_1 + ... + λ_k = 1`.

In Lean: `IsConvexCombination x p` says that `p` is a convex combination of the points
`x : Fin k → E`. -/
@[book "def:cvxs-convex-combination"]
def IsConvexCombination {k : ℕ} (x : Fin k → E) (p : E) : Prop :=
  ∃ w : Fin k → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • x i = p

/-- **Lemma (convex sets contain their convex combinations).** A set `C` is convex if and only
if it contains every convex combination of finitely many of its points. -/
@[book "lem:cvxs-combinations"]
theorem convex_iff_combinations (C : Set E) :
    Convex ℝ C ↔ ∀ (k : ℕ) (x : Fin k → E) (p : E), (∀ i, x i ∈ C) →
      IsConvexCombination x p → p ∈ C := by
  constructor
  · rintro hC k x p hx ⟨w, hw0, hw1, rfl⟩
    exact hC.sum_mem (fun i _ => hw0 i) hw1 (fun i _ => hx i)
  · intro h a ha b hb s t hs ht hst
    refine h 2 ![a, b] _ (fun i => by fin_cases i <;> assumption)
      ⟨![s, t], fun i => by fin_cases i <;> assumption, ?_, ?_⟩
    · simpa [Fin.sum_univ_two] using hst
    · simp [Fin.sum_univ_two]

/-- **Proposition (operations that keep convexity), part 1.** The intersection of any family
of convex sets is convex. -/
@[book "prop:cvxs-operations"]
theorem ops_sInter {S : Set (Set E)} (h : ∀ s ∈ S, Convex ℝ s) : Convex ℝ (⋂₀ S) :=
  convex_sInter h

/-- **Proposition (operations that keep convexity), part 2.** If `C ⊆ ℝ^n` is convex and
`F : ℝ^n → ℝ^m` is affine, then the image `F(C)` is convex. If `D ⊆ ℝ^m` is convex, then the
preimage `F^{-1}(D)` is convex. -/
@[book "prop:cvxs-operations"]
theorem ops_affine {E' : Type*} [AddCommGroup E'] [Module ℝ E'] (F : E →ᵃ[ℝ] E')
    {C : Set E} {D : Set E'} (hC : Convex ℝ C) (hD : Convex ℝ D) :
    Convex ℝ (F '' C) ∧ Convex ℝ (F ⁻¹' D) :=
  ⟨hC.affine_image F, hD.affine_preimage F⟩

/-- **Proposition (operations that keep convexity), part 3.** If `A, B ⊆ ℝ^n` are convex and
`c ∈ ℝ`, then `A + B` and `cA` are convex. -/
@[book "prop:cvxs-operations"]
theorem ops_add_smul {A B : Set E} (hA : Convex ℝ A) (hB : Convex ℝ B) (c : ℝ) :
    Convex ℝ (A + B) ∧ Convex ℝ (c • A) :=
  ⟨hA.add hB, hA.smul c⟩

/-- **Proposition (operations that keep convexity), part 4.** If `A ⊆ ℝ^n` and `B ⊆ ℝ^m` are
convex, then `A × B` is convex. -/
@[book "prop:cvxs-operations"]
theorem ops_prod {E' : Type*} [AddCommGroup E'] [Module ℝ E'] {A : Set E} {B : Set E'}
    (hA : Convex ℝ A) (hB : Convex ℝ B) : Convex ℝ (A ×ˢ B) :=
  hA.prod hB

/-- **Definition (convex hull).** The convex hull `conv S` of a set `S ⊆ ℝ^n` is the
intersection of all convex sets that contain `S`.

In Lean: `hull S` is this intersection; `hull_eq_convexHull` shows that it is Mathlib's
`convexHull ℝ S`. -/
@[book "def:cvxs-convex-hull"]
def hull (S : Set E) : Set E :=
  ⋂₀ {C | Convex ℝ C ∧ S ⊆ C}

/-- The intersection of the convex sets that contain `S` is Mathlib's convex hull. -/
theorem hull_eq_convexHull (S : Set E) : hull S = convexHull ℝ S := by
  apply Subset.antisymm
  · exact sInter_subset_of_mem ⟨convex_convexHull ℝ S, subset_convexHull ℝ S⟩
  · exact convexHull_min (subset_sInter fun C hC => hC.2) (convex_sInter fun C hC => hC.1)

/-- A convex combination indexed by a finite type is a convex combination indexed by
`Fin k`. -/
theorem combination_of_fintype {ι : Type*} [Fintype ι] {S : Set E} (z : ι → E) (w : ι → ℝ)
    (hz : ∀ i, z i ∈ S) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∃ x : Fin (Fintype.card ι) → E, (∀ i, x i ∈ S) ∧
      IsConvexCombination x (∑ i, w i • z i) := by
  refine ⟨z ∘ (Fintype.equivFin ι).symm, fun i => hz _, w ∘ (Fintype.equivFin ι).symm,
    fun i => hw0 _, ?_, ?_⟩
  · rw [← hw1]
    exact (Fintype.equivFin ι).symm.sum_comp w
  · exact (Fintype.equivFin ι).symm.sum_comp (fun i => w i • z i)

/-- **Proposition (the hull is the set of convex combinations).** For every `S ⊆ ℝ^n`,
`conv S` is the set of all convex combinations of finitely many points of `S`. -/
@[book "prop:cvxs-hull-combinations"]
theorem mem_convexHull_iff_combination (S : Set E) (p : E) :
    p ∈ convexHull ℝ S ↔ ∃ (k : ℕ) (x : Fin k → E), (∀ i, x i ∈ S) ∧ IsConvexCombination x p := by
  constructor
  · intro hp
    obtain ⟨ι, _, z, w, hzS, -, hw0, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hp
    obtain ⟨x, hx, hc⟩ := combination_of_fintype (S := S) z w (fun i => hzS (mem_range_self i))
      (fun i => (hw0 i).le) hw1
    exact ⟨_, x, hx, hsum ▸ hc⟩
  · rintro ⟨k, x, hx, hc⟩
    exact (convex_iff_combinations _).1 (convex_convexHull ℝ S) k x p
      (fun i => subset_convexHull ℝ S (hx i)) hc

/-- **Theorem (Carathéodory's theorem).** Let `S ⊆ ℝ^n`. Every point of `conv S` is a convex
combination of at most `n + 1` points of `S`. -/
@[book "thm:cvxs-caratheodory"]
theorem caratheodory [FiniteDimensional ℝ E] {S : Set E} {p : E} (hp : p ∈ convexHull ℝ S) :
    ∃ k ≤ finrank ℝ E + 1, ∃ x : Fin k → E, (∀ i, x i ∈ S) ∧ IsConvexCombination x p := by
  obtain ⟨ι, _, z, w, hzS, hind, hw0, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hp
  obtain ⟨x, hx, hc⟩ := combination_of_fintype (S := S) z w (fun i => hzS (mem_range_self i))
    (fun i => (hw0 i).le) hw1
  exact ⟨_, hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1),
    x, hx, hsum ▸ hc⟩

end Combinations

section Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma (the segment principle).** Let `C ⊆ ℝ^n` be convex, let `x` be an interior point of
`C`, and let `y ∈ closure C`. Then every point `(1 - t) x + t y` with `0 ≤ t < 1` is an interior
point of `C`. -/
@[book "lem:cvxs-segment"]
theorem segment_principle {C : Set E} (hC : Convex ℝ C) {x y : E} (hx : x ∈ interior C)
    (hy : y ∈ closure C) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • x + t • y ∈ interior C :=
  hC.combo_interior_closure_mem_interior hx hy (by linarith) ht0 (by ring)

/-- The standard simplex `{w : w_i ≥ 0, ∑ w_i = 1}` in `ℝ^d` is compact. -/
theorem isCompact_simplex (d : ℕ) :
    IsCompact {w : Fin d → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
  have hset : {w : Fin d → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} =
      (⋂ i, {w : Fin d → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact Iff.rfl
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ ?_
  · rw [hset]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  · rintro w ⟨h0, h1⟩ i _
    exact ⟨h0 i, h1 ▸ Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)⟩

/-- **Proposition (the hull of a compact set is compact).** If `K ⊆ ℝ^n` is compact, then
`conv K` is compact.

In Lean: by Carathéodory's theorem the hull is the image of the compact set
`Δ × K^(n+1)` under `(w, z) ↦ ∑ w_i z_i`, where `Δ` is the standard simplex. -/
@[book "prop:cvxs-hull-compact"]
theorem isCompact_convexHull [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  classical
  have key : convexHull ℝ K =
      (fun p : (Fin (finrank ℝ E + 1) → ℝ) × (Fin (finrank ℝ E + 1) → E) =>
        ∑ i, p.1 i • p.2 i) ''
      ({w : Fin (finrank ℝ E + 1) → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} ×ˢ
        Set.pi univ (fun _ => K)) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hzK, hind, hw0, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ Fintype.card (Fin (finrank ℝ E + 1)) := by
        rw [Fintype.card_fin]
        exact hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      have hne : Nonempty ι := by
        by_contra h
        rw [not_nonempty_iff] at h
        simp at hw1
      obtain ⟨i0⟩ := hne
      refine ⟨(Function.extend e w 0, Function.extend e z (fun _ => z i0)),
        ⟨⟨fun j => ?_, ?_⟩, fun j _ => ?_⟩, ?_⟩
      · dsimp only
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [e.injective.extend_apply]
          exact (hw0 i).le
        · rw [Function.extend_apply' _ _ _ hj]
          exact le_rfl
      · dsimp only
        rw [← hw1]
        exact (Fintype.sum_of_injective e e.injective w _
          (fun j hj => by rw [Function.extend_apply' _ _ _ hj]; rfl)
          (fun i => by rw [e.injective.extend_apply])).symm
      · dsimp only
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [e.injective.extend_apply]
          exact hzK (mem_range_self i)
        · rw [Function.extend_apply' _ _ _ hj]
          exact hzK (mem_range_self i0)
      · dsimp only
        rw [← hsum]
        exact (Fintype.sum_of_injective e e.injective (fun i => w i • z i) _
          (fun j hj => by rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_smul])
          (fun i => by simp only [e.injective.extend_apply])).symm
    · rintro _ ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw0 i) hw1
        (fun i _ => subset_convexHull ℝ K (hz i (mem_univ i)))
  rw [key]
  exact ((isCompact_simplex (finrank ℝ E + 1)).prod
    (isCompact_univ_pi fun _ => hK)).image
    (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd))

/-- **Definition (affine hull).** The affine hull `aff S` of a set `S ⊆ ℝ^n` is the set of all
affine combinations of finitely many points of `S`.

In Lean: the points of Mathlib's `affineSpan ℝ S`, the least affine subspace that contains `S`;
Mathlib's `mem_affineSpan_iff_eq_affineCombination` shows that its points are the affine
combinations of points of `S`. -/
@[book "def:cvxs-affine-hull"]
def affHull (S : Set E) : Set E :=
  (affineSpan ℝ S : Set E)

/-- **Definition (relative interior).** The relative interior of a convex set `C ⊆ ℝ^n` is
`ri C = {x ∈ C : B(x, r) ∩ aff C ⊆ C for some r > 0}`.

In Lean: Mathlib's `intrinsicInterior ℝ C` is the same set, written as the interior of `C`
inside its affine span. -/
@[book "def:cvxs-relative-interior"]
def relInt (C : Set E) : Set E :=
  {x ∈ C | ∃ r > 0, Metric.ball x r ∩ affHull C ⊆ C}

end Topology

section Cones

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Definition (convex cone).** A nonempty set `K ⊆ ℝ^n` is a cone when `x ∈ K` and `t ≥ 0`
give `tx ∈ K`. A convex cone is a cone that is convex.

In Lean: `IsCone K` and `IsConvexCone K`. -/
@[book "def:cvxs-convex-cone"]
def IsCone (K : Set E) : Prop :=
  K.Nonempty ∧ ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → t • x ∈ K

/-- A convex cone is a cone that is convex. -/
@[book "def:cvxs-convex-cone"]
def IsConvexCone (K : Set E) : Prop :=
  IsCone K ∧ Convex ℝ K

/-- **Definition (conic combination).** A conic combination of `x_1, ..., x_k` is a point
`λ_1 x_1 + ... + λ_k x_k` with all `λ_i ≥ 0`. -/
@[book "def:cvxs-convex-cone"]
def IsConicCombination {k : ℕ} (x : Fin k → E) (p : E) : Prop :=
  ∃ w : Fin k → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i • x i = p

end Cones

section Projection

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Definition (dual cone).** The dual cone of a set `K ⊆ ℝ^n` is
`K* = {y ∈ ℝ^n : ⟨y, x⟩ ≥ 0 for all x ∈ K}`. -/
@[book "def:cvxs-dual-cone"]
def dualCone (K : Set F) : Set F :=
  {y | ∀ x ∈ K, 0 ≤ ⟪y, x⟫}

/-- The dual cone is the set of Mathlib's `ProperCone.innerDual K`. -/
theorem dualCone_eq_innerDual [CompleteSpace F] (K : Set F) :
    dualCone K = (ProperCone.innerDual K : Set F) := by
  ext y
  rw [SetLike.mem_coe, ProperCone.mem_innerDual]
  exact forall₂_congr fun x _ => by rw [real_inner_comm]

/-- `x` is a nearest point of `C` to `y`. -/
def IsNearest (C : Set F) (y x : F) : Prop :=
  x ∈ C ∧ ∀ z ∈ C, ‖y - x‖ ≤ ‖y - z‖

/-- **Theorem (projection onto a closed convex set), part 2.** A point `x ∈ C` is the nearest
point to `y` if and only if `⟨y - x, z - x⟩ ≤ 0` for all `z ∈ C`. -/
@[book "thm:cvxs-projection"]
theorem isNearest_iff_inner {C : Set F} (hC : Convex ℝ C) {y x : F} (hx : x ∈ C) :
    IsNearest C y x ↔ ∀ z ∈ C, ⟪y - x, z - x⟫ ≤ 0 := by
  rw [← norm_eq_iInf_iff_real_inner_le_zero hC hx]
  have : Nonempty C := ⟨⟨x, hx⟩⟩
  have hbdd : BddBelow (range fun w : C => ‖y - w‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  constructor
  · rintro ⟨-, h⟩
    exact le_antisymm (le_ciInf fun z => h z z.2) (ciInf_le hbdd ⟨x, hx⟩)
  · intro h
    refine ⟨hx, fun z hz => ?_⟩
    rw [h]
    exact ciInf_le hbdd ⟨z, hz⟩

/-- Two points that pass the obtuse angle test for `y` and `y'` satisfy
`‖x - x'‖² ≤ ⟨y - y', x - x'⟩`. -/
theorem norm_sq_le_inner_of_obtuse {C : Set F} {y y' x x' : F} (hx : x ∈ C) (hx' : x' ∈ C)
    (h : ∀ z ∈ C, ⟪y - x, z - x⟫ ≤ 0) (h' : ∀ z ∈ C, ⟪y' - x', z - x'⟫ ≤ 0) :
    ‖x - x'‖ ^ 2 ≤ ⟪y - y', x - x'⟫ := by
  have h1 := h x' hx'
  have h2 := h' x hx
  have e1 : y - y' = (x - x') + ((y - x) - (y' - x')) := by abel
  have e3 : ⟪y - x, x - x'⟫ = -⟪y - x, x' - x⟫ := by rw [← inner_neg_right, neg_sub]
  rw [e1, inner_add_left, real_inner_self_eq_norm_sq, inner_sub_left]
  linarith

/-- **Theorem (projection onto a closed convex set), part 1.** Let `C ⊆ ℝ^n` be nonempty,
closed and convex, and let `y ∈ ℝ^n`. There is exactly one point `x ∈ C` with
`‖y - x‖ ≤ ‖y - z‖` for all `z ∈ C`. -/
@[book "thm:cvxs-projection"]
theorem projection_existsUnique [CompleteSpace F] {C : Set F} (hne : C.Nonempty)
    (hcl : IsClosed C) (hC : Convex ℝ C) (y : F) : ∃! x, IsNearest C y x := by
  obtain ⟨x, hx, hxinf⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hC y
  have hxn : IsNearest C y x :=
    (isNearest_iff_inner hC hx).2 ((norm_eq_iInf_iff_real_inner_le_zero hC hx).1 hxinf)
  refine ⟨x, hxn, fun x' hx' => ?_⟩
  have h := norm_sq_le_inner_of_obtuse hx'.1 hx ((isNearest_iff_inner hC hx'.1).1 hx')
    ((isNearest_iff_inner hC hx).1 hxn)
  rw [sub_self, inner_zero_left] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
    (le_antisymm h (sq_nonneg _))))

open scoped Classical in
/-- **Definition (projection onto a closed convex set).** Let `C ⊆ ℝ^n` be nonempty, closed and
convex. The map `P_C : ℝ^n → C` that sends `y` to its nearest point in `C` is the projection
onto `C`.

In Lean: `proj C y` is the nearest point when it exists, and `y` otherwise. -/
@[book "def:cvxs-projection"]
noncomputable def proj (C : Set F) (y : F) : F :=
  if h : ∃ x, IsNearest C y x then h.choose else y

theorem proj_isNearest [CompleteSpace F] {C : Set F} (hne : C.Nonempty) (hcl : IsClosed C)
    (hC : Convex ℝ C) (y : F) : IsNearest C y (proj C y) := by
  have h : ∃ x, IsNearest C y x := (projection_existsUnique hne hcl hC y).exists
  rw [proj, dite_eq_left h]
  exact h.choose_spec

theorem proj_eq_iff [CompleteSpace F] {C : Set F} (hne : C.Nonempty) (hcl : IsClosed C)
    (hC : Convex ℝ C) {y x : F} : proj C y = x ↔ IsNearest C y x := by
  constructor
  · rintro rfl
    exact proj_isNearest hne hcl hC y
  · intro h
    exact (projection_existsUnique hne hcl hC y).unique (proj_isNearest hne hcl hC y) h

/-- **Proposition (the projection is nonexpansive).** Let `C` be nonempty, closed and convex.
For all `y, y'`, `‖P_C(y) - P_C(y')‖ ≤ ‖y - y'‖`. -/
@[book "prop:cvxs-nonexpansive"]
theorem proj_nonexpansive [CompleteSpace F] {C : Set F} (hne : C.Nonempty) (hcl : IsClosed C)
    (hC : Convex ℝ C) (y y' : F) : ‖proj C y - proj C y'‖ ≤ ‖y - y'‖ := by
  have hP := proj_isNearest hne hcl hC y
  have hP' := proj_isNearest hne hcl hC y'
  have h := norm_sq_le_inner_of_obtuse hP.1 hP'.1 ((isNearest_iff_inner hC hP.1).1 hP)
    ((isNearest_iff_inner hC hP'.1).1 hP')
  have h2 := real_inner_le_norm (y - y') (proj C y - proj C y')
  nlinarith [norm_nonneg (proj C y - proj C y'), norm_nonneg (y - y')]

/-- **Definition (separating hyperplane).** Let `A, B ⊆ ℝ^n`. The hyperplane
`H = {x : ⟨a, x⟩ = β}`, with `a ≠ 0`, is a separating hyperplane of `A` and `B` when
`⟨a, x⟩ ≤ β` for all `x ∈ A` and `⟨a, x⟩ ≥ β` for all `x ∈ B`. -/
@[book "def:cvxs-separating-hyperplane"]
def Separates (A B : Set F) (a : F) (β : ℝ) : Prop :=
  a ≠ 0 ∧ (∀ x ∈ A, ⟪a, x⟫ ≤ β) ∧ ∀ x ∈ B, β ≤ ⟪a, x⟫

/-- The hyperplane separates `A` and `B` strictly when there is `ε > 0` with
`⟨a, x⟩ ≤ β - ε` on `A` and `⟨a, x⟩ ≥ β + ε` on `B`. -/
@[book "def:cvxs-separating-hyperplane"]
def StrictlySeparates (A B : Set F) (a : F) (β : ℝ) : Prop :=
  a ≠ 0 ∧ ∃ ε > 0, (∀ x ∈ A, ⟪a, x⟫ ≤ β - ε) ∧ ∀ x ∈ B, β + ε ≤ ⟪a, x⟫

/-- **Theorem (separation of a point from a closed convex set).** Let `C ⊆ ℝ^n` be nonempty,
closed and convex, and let `y ∉ C`. Put `x = P_C(y)` and `a = y - x`. Then `a ≠ 0` and
`⟨a, z⟩ ≤ ⟨a, x⟩ < ⟨a, y⟩` for all `z ∈ C`. -/
@[book "thm:cvxs-separation"]
theorem separation_point [CompleteSpace F] {C : Set F} (hne : C.Nonempty) (hcl : IsClosed C)
    (hC : Convex ℝ C) {y : F} (hy : y ∉ C) :
    y - proj C y ≠ 0 ∧ (∀ z ∈ C, ⟪y - proj C y, z⟫ ≤ ⟪y - proj C y, proj C y⟫) ∧
      ⟪y - proj C y, proj C y⟫ < ⟪y - proj C y, y⟫ := by
  have hP := proj_isNearest hne hcl hC y
  have hob := (isNearest_iff_inner hC hP.1).1 hP
  have ha : y - proj C y ≠ 0 := fun h => hy (by rw [sub_eq_zero.1 h]; exact hP.1)
  refine ⟨ha, fun z hz => ?_, ?_⟩
  · have h := hob z hz
    rw [inner_sub_right] at h
    linarith
  · have h1 : 0 < ⟪y - proj C y, y - proj C y⟫ := real_inner_self_pos.2 ha
    rw [inner_sub_right] at h1
    linarith

/-- **Theorem (separation of a point from a closed convex set), last part.** The hyperplane
`⟨a, z⟩ = ⟨a, (x + y) / 2⟩` through the midpoint of `x` and `y` separates `C` and `{y}`
strictly. -/
@[book "thm:cvxs-separation"]
theorem strictlySeparates_point [CompleteSpace F] {C : Set F} (hne : C.Nonempty)
    (hcl : IsClosed C) (hC : Convex ℝ C) {y : F} (hy : y ∉ C) :
    StrictlySeparates C {y} (y - proj C y) ⟪y - proj C y, (1 / 2 : ℝ) • (proj C y + y)⟫ := by
  obtain ⟨ha, hz, hlt⟩ := separation_point hne hcl hC hy
  refine ⟨ha, (⟪y - proj C y, y⟫ - ⟪y - proj C y, proj C y⟫) / 2, by linarith,
    fun z hzC => ?_, fun z hz' => ?_⟩
  · rw [inner_smul_right, inner_add_right]
    have := hz z hzC
    linarith
  · rw [Set.mem_singleton_iff.1 hz', inner_smul_right, inner_add_right]
    linarith

/-- **Proposition (a closed convex set is an intersection of half-spaces).** A nonempty closed
convex set `C ⊆ ℝ^n` is the intersection of all closed half-spaces that contain it. -/
@[book "prop:cvxs-intersection-halfspaces"]
theorem eq_iInter_halfspaces [CompleteSpace F] {C : Set F} (hne : C.Nonempty)
    (hcl : IsClosed C) (hC : Convex ℝ C) :
    C = ⋂ (a : F) (β : ℝ) (_ : ∀ z ∈ C, ⟪a, z⟫ ≤ β), {x | ⟪a, x⟫ ≤ β} := by
  apply Subset.antisymm
  · intro x hx
    simp only [mem_iInter]
    intro a β h
    exact h x hx
  · intro y hy
    by_contra hyC
    obtain ⟨-, hz, hlt⟩ := separation_point hne hcl hC hyC
    have h := mem_iInter.1 (mem_iInter.1 (mem_iInter.1 hy (y - proj C y))
      ⟪y - proj C y, proj C y⟫) hz
    exact (not_le.2 hlt) h

/-- **Lemma (projection onto a closed convex cone).** Let `K` be a closed convex cone,
`b ∈ ℝ^n` and `x ∈ K`. Then `x = P_K(b)` if and only if `⟨b - x, x⟩ = 0` and
`⟨b - x, z⟩ ≤ 0` for all `z ∈ K`.

In Lean: a closed convex cone is a `ProperCone ℝ F`. -/
@[book "lem:cvxs-cone-projection"]
theorem proj_cone_iff [CompleteSpace F] (K : ProperCone ℝ F) (b : F) {x : F} (hx : x ∈ K) :
    proj (K : Set F) b = x ↔ ⟪b - x, x⟫ = 0 ∧ ∀ z ∈ K, ⟪b - x, z⟫ ≤ 0 := by
  rw [proj_eq_iff K.nonempty K.isClosed K.convex, isNearest_iff_inner K.convex hx]
  constructor
  · intro h
    have h0 := h 0 (zero_mem K)
    have h2 := h (x + x) (add_mem hx hx)
    rw [zero_sub, inner_neg_right] at h0
    rw [add_sub_cancel_right] at h2
    have hx0 : ⟪b - x, x⟫ = 0 := by linarith
    refine ⟨hx0, fun z hz => ?_⟩
    have := h z hz
    rw [inner_sub_right] at this
    linarith
  · rintro ⟨hx0, h⟩ z hz
    rw [inner_sub_right, hx0, sub_zero]
    exact h z hz

/-- **Proposition (the dual of the dual cone).** If `K ⊆ ℝ^n` is a closed convex cone, then
`K** = K`. -/
@[book "prop:cvxs-bidual-cone"]
theorem dualCone_dualCone [CompleteSpace F] (K : ProperCone ℝ F) :
    dualCone (dualCone (K : Set F)) = K := by
  rw [dualCone_eq_innerDual, dualCone_eq_innerDual, ProperCone.innerDual_innerDual]

/-- **Definition (supporting hyperplane).** Let `C ⊆ ℝ^n` and `x_0 ∈ ℝ^n`. The hyperplane
`{x : ⟨a, x⟩ = ⟨a, x_0⟩}`, with `a ≠ 0`, is a supporting hyperplane of `C` at `x_0` when
`⟨a, z⟩ ≤ ⟨a, x_0⟩` for all `z ∈ C`. -/
@[book "def:cvxs-supporting-hyperplane"]
def IsSupporting (C : Set F) (x₀ a : F) : Prop :=
  a ≠ 0 ∧ ∀ z ∈ C, ⟪a, z⟫ ≤ ⟪a, x₀⟫

/-- **Theorem (supporting hyperplane theorem).** Let `C ⊆ ℝ^n` be convex, and let `x_0` be a
point that is not an interior point of `C`. Then `C` has a supporting hyperplane at `x_0`.

In Lean: `C` is nonempty (for the empty set of `ℝ^0` there is no `a ≠ 0`). -/
@[book "thm:cvxs-supporting"]
theorem exists_supporting [FiniteDimensional ℝ F] {C : Set F} (hC : Convex ℝ C)
    (hne : C.Nonempty) {x₀ : F} (hx₀ : x₀ ∉ interior C) : ∃ a, IsSupporting C x₀ a := by
  rcases (interior C).eq_empty_or_nonempty with hint | hint
  · have htop : affineSpan ℝ C ≠ ⊤ := by
      intro h
      have h' := (interior_convexHull_nonempty_iff_affineSpan_eq_top (s := C)).2 h
      rw [hC.convexHull_eq, hint] at h'
      exact Set.not_nonempty_empty h'
    have hdir : vectorSpan ℝ C ≠ ⊤ := by
      rw [← direction_affineSpan]
      intro h
      exact htop ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ((affineSpan_nonempty ℝ).2 hne)).1 h)
    have hperp : (vectorSpan ℝ C)ᗮ ≠ ⊥ := fun h => hdir (Submodule.orthogonal_eq_bot_iff.1 h)
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
    obtain ⟨c, hc⟩ := hne
    have hconst : ∀ z ∈ C, ⟪a, z⟫ = ⟪a, c⟫ := by
      intro z hz
      have hmem : z - c ∈ vectorSpan ℝ C := by
        rw [← vsub_eq_sub]
        exact vsub_mem_vectorSpan ℝ hz hc
      have h0 : ⟪a, z - c⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hmem ha
      rw [inner_sub_right] at h0
      linarith
    rcases le_total ⟪a, c⟫ ⟪a, x₀⟫ with h | h
    · exact ⟨a, ha0, fun z hz => (hconst z hz).trans_le h⟩
    · refine ⟨-a, neg_ne_zero.2 ha0, fun z hz => ?_⟩
      rw [inner_neg_left, inner_neg_left, hconst z hz]
      linarith
  · obtain ⟨f, u, hf0, hfC, hfx⟩ := geometric_hahn_banach_of_nonempty_interior hC
      (convex_singleton x₀) (Set.disjoint_singleton_right.2 hx₀) hint (Set.singleton_nonempty x₀)
    refine ⟨(InnerProductSpace.toDual ℝ F).symm f, ?_, fun z hz => ?_⟩
    · intro h
      apply hf0
      rw [← (InnerProductSpace.toDual ℝ F).apply_symm_apply f, h, map_zero]
    · rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
      exact (hfC z hz).trans (hfx x₀ (Set.mem_singleton x₀))

end Projection

section Polyhedra

/-- **Definition (polyhedron and polytope).** A polyhedron is a set
`P = {x ∈ ℝ^n : Ax ≤ b}`, for an `m × n` matrix `A` and `b ∈ ℝ^m`, the intersection of
finitely many closed half-spaces. -/
@[book "def:cvxs-polyhedron"]
def polyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | A.mulVec x ≤ b}

/-- A polytope is the convex hull of finitely many points. -/
@[book "def:cvxs-polyhedron"]
def polytope {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Finset E) : Set E :=
  convexHull ℝ (S : Set E)

/-- A polyhedron is the intersection of the `m` closed half-spaces `⟨A_i, x⟩ ≤ b_i`. -/
theorem polyhedron_eq_iInter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    polyhedron A b = ⋂ i, {x | A i ⬝ᵥ x ≤ b i} := by
  ext x
  rw [Set.mem_iInter]
  exact Iff.rfl

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Definition (extreme point).** Let `C` be convex. A point `x ∈ C` is an extreme point of
`C` when it is not an inner point of a segment in `C`: if `x = (1 - t) y + t z` with
`y, z ∈ C` and `0 < t < 1`, then `y = z = x`. -/
@[book "def:cvxs-extreme-point"]
def IsExtremePoint (C : Set E) (x : E) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, ∀ z ∈ C, ∀ t : ℝ, 0 < t → t < 1 → x = (1 - t) • y + t • z → y = x ∧ z = x

/-- The extreme points are Mathlib's `Set.extremePoints ℝ C`. -/
theorem isExtremePoint_iff (C : Set E) (x : E) :
    IsExtremePoint C x ↔ x ∈ C.extremePoints ℝ := by
  rw [mem_extremePoints]
  refine and_congr_right fun _ => ⟨fun h y hy z hz hx => ?_,
    fun h y hy z hz t ht0 ht1 hx => h y hy z hz ⟨1 - t, t, by linarith, ht0, by ring, hx.symm⟩⟩
  obtain ⟨a, b, ha, hb, hab, hx⟩ := hx
  have hab' : a = 1 - b := by linarith
  subst hab'
  exact h y hy z hz b hb (by linarith) hx.symm

end Polyhedra

section Exercise

/-- **Exercise (the triangle as an intersection of half-planes).** The triangle `x ≥ 0`,
`y ≥ 0`, `x + y ≤ 1` is the intersection of three half-planes. -/
theorem triangle_eq :
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} =
      {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 1} := by
  ext p
  simp [and_assoc]

/-- **Exercise (the triangle is convex).** The triangle `x ≥ 0`, `y ≥ 0`, `x + y ≤ 1` is
convex. -/
theorem convex_triangle :
    Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
  rw [triangle_eq]
  refine Convex.inter (Convex.inter ?_ ?_) ?_
  · exact convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear 0
  · exact convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0
  · exact convex_halfSpace_le ((LinearMap.fst ℝ ℝ ℝ) + (LinearMap.snd ℝ ℝ ℝ)).isLinear 1

end Exercise

end Math3.C4.Cvxs
