/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Instances.Matrix
import Math3.Core

/-!
# C7 Chapter 2: Polyhedra, faces and the polytope of a problem

This module states and proves results of Chapter 2 of the volume C7 that need no duality.

* Incidence vectors and the polytope `P_𝓕` of a family of sets.
* A linear function over the convex hull of a finite set, and the corners of `P_𝓕`.
* The right system: a bounded polyhedron with the incidence vectors as corners is `P_𝓕`.
* Valid inequalities, faces, the dimension, facets, minimal faces, integral polyhedra.
* Total dual integrality and the separation problem.

The theorem of Farkas, linear programming duality, complementary slackness and the valid
inequalities of a polyhedron are in `Math3.C7.Ch02Duality`.

Not stated here: the theorems on faces, minimal faces, the dimension and facets, the integer
form of Farkas, the theorems of Edmonds and Giles and on total dual integrality, the Hilbert
bases of cones, the ellipsoid method, the theorem of Grötschel, Lovász and Schrijver, and the
cutting plane loop. The reasons are given in `Math3.C7.Ch02Duality`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.C7

open Set
open scoped Matrix

section Polytope

/-- **Definition (incidence vector).** "Let `E` be a finite set and `F ⊆ E`. The incidence
vector of `F` is the vector `χ^F ∈ ℝ^E` with `χ^F_e = 1` for `e ∈ F` and `χ^F_e = 0` for
`e ∈ E \ F`."

In Lean: `pldyChi F` for a finite set `F : Finset E`. The definition does not need `E` to be
finite; for a finite `E` each subset of `E` is a `Finset`.

Partial: The notation `x(F)` of the book is left out here; it is `pldySum`. -/
@[book "def:pldy-incidence-vector"]
def pldyChi {E : Type*} [DecidableEq E] (F : Finset E) : E → ℝ :=
  fun e => if e ∈ F then 1 else 0

/-- **Definition (incidence vector), the sum.** "For `x ∈ ℝ^E` we write `x(F) = ∑_{e ∈ F} x_e`."

In Lean: `pldySum x F`.

Partial: The incidence vector `χ^F` is left out here; it is `pldyChi`. -/
@[book "def:pldy-incidence-vector"]
def pldySum {E : Type*} (x : E → ℝ) (F : Finset E) : ℝ :=
  ∑ e ∈ F, x e

/-- **Definition (polytope of a problem).** "Let `𝓕` be a family of subsets of a finite set
`E`, the feasible sets of an instance of a problem. The polytope of the problem is
`P_𝓕 = conv {χ^F : F ∈ 𝓕} ⊆ ℝ^E`. It is empty if `𝓕` is empty."

In Lean: `pldyPolytope 𝓕`, the convex hull of the incidence vectors; `pldyPolytope_empty` is
the last sentence. -/
@[book "def:pldy-polytope-of-problem"]
def pldyPolytope {E : Type*} [DecidableEq E] (𝓕 : Set (Finset E)) : Set (E → ℝ) :=
  convexHull ℝ (pldyChi '' 𝓕)

/-- The polytope of the empty family is empty. -/
theorem pldyPolytope_empty {E : Type*} [DecidableEq E] :
    pldyPolytope (∅ : Set (Finset E)) = ∅ := by
  simp [pldyPolytope]

/-- Each coordinate of an incidence vector is `0` or `1`. -/
theorem pldyChi_eq_zero_or_one {E : Type*} [DecidableEq E] (F : Finset E) (e : E) :
    pldyChi F e = 0 ∨ pldyChi F e = 1 := by
  by_cases he : e ∈ F <;> simp [pldyChi, he]

/-- An incidence vector lies in the unit cube. -/
theorem pldyChi_mem_Icc {E : Type*} [DecidableEq E] (F : Finset E) :
    pldyChi F ∈ Icc (0 : E → ℝ) 1 := by
  refine Set.mem_Icc.2 ⟨fun e => ?_, fun e => ?_⟩
  · by_cases he : e ∈ F <;> simp [pldyChi, he]
  · by_cases he : e ∈ F <;> simp [pldyChi, he]

/-- If an inner point of a segment of `[0, 1]` is `0` or `1`, both ends are equal to it. -/
private lemma pldy_seg_scalar {a u v t : ℝ} (ha : 0 < a) (hb : 0 < 1 - a) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht : t = 0 ∨ t = 1)
    (h : a * u + (1 - a) * v = t) : u = t ∧ v = t := by
  rcases ht with rfl | rfl
  · have h1 : a * u = 0 := by nlinarith [mul_nonneg ha.le hu0, mul_nonneg hb.le hv0]
    have h2 : (1 - a) * v = 0 := by nlinarith [mul_nonneg ha.le hu0, mul_nonneg hb.le hv0]
    exact ⟨(mul_eq_zero.1 h1).resolve_left ha.ne', (mul_eq_zero.1 h2).resolve_left hb.ne'⟩
  · have h1 : a * (1 - u) = 0 := by
      nlinarith [mul_nonneg ha.le (sub_nonneg.2 hu1), mul_nonneg hb.le (sub_nonneg.2 hv1)]
    have h2 : (1 - a) * (1 - v) = 0 := by
      nlinarith [mul_nonneg ha.le (sub_nonneg.2 hu1), mul_nonneg hb.le (sub_nonneg.2 hv1)]
    exact ⟨(sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left ha.ne')).symm,
      (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hb.ne')).symm⟩

/-- An incidence vector is an extreme point of the unit cube. -/
theorem pldyChi_mem_extremePoints_Icc {E : Type*} [DecidableEq E] (F : Finset E) :
    pldyChi F ∈ (Icc (0 : E → ℝ) 1).extremePoints ℝ := by
  refine mem_extremePoints.2 ⟨pldyChi_mem_Icc F, ?_⟩
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ ⟨a, b, ha, hb, hab, hxy⟩
  obtain rfl : b = 1 - a := by linarith
  have key : ∀ e, x e = pldyChi F e ∧ y e = pldyChi F e := fun e =>
    pldy_seg_scalar ha hb (hx0 e) (hx1 e) (hy0 e) (hy1 e) (pldyChi_eq_zero_or_one F e)
      (by
        have h := congrFun hxy e
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h)
  exact ⟨funext fun e => (key e).1, funext fun e => (key e).2⟩

/-- **Proposition (linear functions over a convex hull), part 1, minimum.** "Let `S ⊆ ℝ^n` be
finite and not empty, and let `c` be a row vector. Then `min {cx : x ∈ conv S}` exists, and it
is equal to `min {cs : s ∈ S}`. The points of `conv S` with the smallest value form the hull of
the points of `S` with this value. The same holds for the maximum."

In Lean: there is a number `μ` that is the least value of `c` on `conv S` and on `S`, and the
points of `conv S` with value `μ` form the convex hull of the points of `S` with value `μ`.

Partial: The maximum in part 1 and the whole of part 2 are left out here; they are
`pldy_linear_over_hull_max` and `pldy_linear_over_hull_corners`. -/
@[book "prop:pldy-linear-over-hull"]
theorem pldy_linear_over_hull_min {n : ℕ} (S : Finset (Fin n → ℝ)) (hS : S.Nonempty)
    (c : Fin n → ℝ) :
    ∃ μ, IsLeast ((c ⬝ᵥ ·) '' convexHull ℝ (S : Set (Fin n → ℝ))) μ ∧
      IsLeast ((c ⬝ᵥ ·) '' (S : Set (Fin n → ℝ))) μ ∧
      {x ∈ convexHull ℝ (S : Set (Fin n → ℝ)) | c ⬝ᵥ x = μ} =
        convexHull ℝ {s ∈ (S : Set (Fin n → ℝ)) | c ⬝ᵥ s = μ} := by
  classical
  obtain ⟨s₀, hs₀, hmin⟩ := S.exists_min_image (fun s => c ⬝ᵥ s) hS
  have hmin' : ∀ y ∈ S, c ⬝ᵥ s₀ ≤ c ⬝ᵥ y := hmin
  generalize hμ : c ⬝ᵥ s₀ = μ at hmin'
  have hhalf : convexHull ℝ (S : Set (Fin n → ℝ)) ⊆ {x | μ ≤ c ⬝ᵥ x} := by
    refine convexHull_min (fun y hy => hmin' y hy) ?_
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hx hy ⊢
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have hT : {s ∈ (S : Set (Fin n → ℝ)) | c ⬝ᵥ s = μ} = ↑(S.filter fun s => c ⬝ᵥ s = μ) := by
    ext s
    simp
  refine ⟨μ, ⟨⟨s₀, subset_convexHull ℝ _ hs₀, hμ⟩, ?_⟩, ⟨⟨s₀, hs₀, hμ⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hhalf hx
  · rintro _ ⟨x, hx, rfl⟩
    exact hmin' x hx
  rw [hT]
  ext x
  constructor
  · rintro ⟨hx, hcx⟩
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
    have h1 : ∑ y ∈ S, w y * (c ⬝ᵥ y - μ) = c ⬝ᵥ x - μ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      rw [← hwx, dotProduct_sum]
      simp only [dotProduct_smul, smul_eq_mul]
    have hsum : ∑ y ∈ S, w y * (c ⬝ᵥ y - μ) = 0 := by
      rw [h1, hcx, sub_self]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
      mul_nonneg (hw0 y hy) (sub_nonneg.2 (hmin' y hy))).1 hsum
    have hne : ∀ y ∈ S, w y ≠ 0 → c ⬝ᵥ y = μ := fun y hy hwy =>
      sub_eq_zero.1 ((mul_eq_zero.1 (hz y hy)).resolve_left hwy)
    refine Finset.mem_convexHull'.2 ⟨w, fun y hy => hw0 y (Finset.mem_filter.1 hy).1, ?_, ?_⟩
    · rw [Finset.sum_filter_of_ne hne]
      exact hw1
    · rw [Finset.sum_filter_of_ne fun y hy h => hne y hy fun h0 => h (by rw [h0, zero_smul])]
      exact hwx
  · intro hx
    refine ⟨convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) hx, ?_⟩
    have hsub : convexHull ℝ ↑(S.filter fun s => c ⬝ᵥ s = μ) ⊆ {x | c ⬝ᵥ x = μ} := by
      refine convexHull_min (fun y hy => (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2) ?_
      intro y hy z hz a b _ _ hab
      simp only [mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hy hz ⊢
      rw [hy, hz]
      linear_combination μ * hab
    exact hsub hx

/-- A least value of `-c` gives a greatest value of `c`. -/
private lemma pldy_isGreatest_of_neg {n : ℕ} {T : Set (Fin n → ℝ)} {c : Fin n → ℝ} {μ : ℝ}
    (h : IsLeast ((-c ⬝ᵥ ·) '' T) μ) : IsGreatest ((c ⬝ᵥ ·) '' T) (-μ) := by
  obtain ⟨⟨x, hx, hxμ⟩, hlow⟩ := h
  refine ⟨⟨x, hx, ?_⟩, ?_⟩
  · simp only [neg_dotProduct] at hxμ
    linarith
  · rintro _ ⟨y, hy, rfl⟩
    have h2 := hlow ⟨y, hy, rfl⟩
    simp only [neg_dotProduct] at h2
    linarith

/-- **Proposition (linear functions over a convex hull), part 1, maximum.** "The same holds
for the maximum."

In Lean: there is a number `μ` that is the greatest value of `c` on `conv S` and on `S`, and
the points of `conv S` with value `μ` form the convex hull of the points of `S` with
value `μ`.

Partial: The minimum in part 1 and the whole of part 2 are left out here; they are
`pldy_linear_over_hull_min` and `pldy_linear_over_hull_corners`. -/
@[book "prop:pldy-linear-over-hull"]
theorem pldy_linear_over_hull_max {n : ℕ} (S : Finset (Fin n → ℝ)) (hS : S.Nonempty)
    (c : Fin n → ℝ) :
    ∃ μ, IsGreatest ((c ⬝ᵥ ·) '' convexHull ℝ (S : Set (Fin n → ℝ))) μ ∧
      IsGreatest ((c ⬝ᵥ ·) '' (S : Set (Fin n → ℝ))) μ ∧
      {x ∈ convexHull ℝ (S : Set (Fin n → ℝ)) | c ⬝ᵥ x = μ} =
        convexHull ℝ {s ∈ (S : Set (Fin n → ℝ)) | c ⬝ᵥ s = μ} := by
  obtain ⟨μ, h1, h2, h3⟩ := pldy_linear_over_hull_min S hS (-c)
  have hiff : ∀ x : Fin n → ℝ, c ⬝ᵥ x = -μ ↔ -c ⬝ᵥ x = μ := fun x => by
    rw [neg_dotProduct]
    constructor <;> intro h <;> linarith
  refine ⟨-μ, pldy_isGreatest_of_neg h1, pldy_isGreatest_of_neg h2, ?_⟩
  simpa only [hiff] using h3

/-- **Proposition (linear functions over a convex hull), part 2.** "Let `𝓕` be a family of
subsets of a finite set `E`. The corners of `P_𝓕` are the incidence vectors `χ^F` with
`F ∈ 𝓕`, and each of them is a corner."

In Lean: the set of extreme points of `pldyPolytope 𝓕` is the image of `𝓕` under `pldyChi`.
The set `E` need not be finite here.

Partial: Part 1, the minimum and the maximum over the hull, is left out here; it is
`pldy_linear_over_hull_min` and `pldy_linear_over_hull_max`. -/
@[book "prop:pldy-linear-over-hull"]
theorem pldy_linear_over_hull_corners {E : Type*} [DecidableEq E] (𝓕 : Set (Finset E)) :
    (pldyPolytope 𝓕).extremePoints ℝ = pldyChi '' 𝓕 := by
  apply Subset.antisymm
  · exact extremePoints_convexHull_subset
  · rintro _ ⟨F, hF, rfl⟩
    have hsub : pldyPolytope 𝓕 ⊆ Icc 0 1 := by
      refine convexHull_min ?_ (convex_Icc 0 1)
      rintro _ ⟨G, -, rfl⟩
      exact pldyChi_mem_Icc G
    exact inter_extremePoints_subset_extremePoints_of_subset hsub
      ⟨subset_convexHull ℝ _ ⟨F, hF, rfl⟩, pldyChi_mem_extremePoints_Icc F⟩

/-- **Corollary (the right system), first part.** "Let `Q = {x ∈ ℝ^E : Ax ≤ b}` be bounded, and
let the corners of `Q` be exactly the vectors `χ^F` with `F ∈ 𝓕`. Then `Q = P_𝓕`."

In Lean: `A` is a real matrix with rows `Fin m` and columns `E`, and `b` a real vector.

Partial: The second claim, for a system whose corners are integer points in the unit cube, is left
out here; it is `pldy_right_system_integer`. -/
@[book "cor:pldy-right-system"]
theorem pldy_right_system {E : Type*} [Fintype E] [DecidableEq E] {m : ℕ}
    (A : Matrix (Fin m) E ℝ) (b : Fin m → ℝ) (𝓕 : Set (Finset E))
    (hbdd : Bornology.IsBounded {x : E → ℝ | A *ᵥ x ≤ b})
    (hext : {x : E → ℝ | A *ᵥ x ≤ b}.extremePoints ℝ = pldyChi '' 𝓕) :
    {x : E → ℝ | A *ᵥ x ≤ b} = pldyPolytope 𝓕 := by
  have hclosed : IsClosed {x : E → ℝ | A *ᵥ x ≤ b} :=
    isClosed_le (continuous_const.matrix_mulVec continuous_id) continuous_const
  have hconv : Convex ℝ {x : E → ℝ | A *ᵥ x ≤ b} := by
    intro x hx y hy a c ha hc hac
    simp only [mem_ofPred_eq, Pi.le_def] at hx hy ⊢
    intro i
    have hxi := hx i
    have hyi := hy i
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    obtain rfl : c = 1 - a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxi ha, mul_le_mul_of_nonneg_left hyi hc]
  have hcomp : IsCompact {x : E → ℝ | A *ᵥ x ≤ b} :=
    Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hfin : (pldyChi '' 𝓕).Finite := (Set.toFinite 𝓕).image pldyChi
  rw [← closure_convexHull_extremePoints hcomp hconv, hext]
  exact (hfin.isCompact_convexHull ℝ).isClosed.closure_eq

/-- **Corollary (the right system), second part.** "If each corner of `Q` is an integer
point, `Q ⊆ [0, 1]^E`, and the integer points of `Q` are the vectors `χ^F` with `F ∈ 𝓕`, then
also `Q = P_𝓕`."

In Lean: each extreme point of `Q` is the cast of an integer vector, `Q` lies in the unit
cube, and the points of `Q` that are casts of integer vectors are the `pldyChi F`.

Partial: The first claim, for a system whose corners are given as the incidence vectors, is left out
here; it is `pldy_right_system`. -/
@[book "cor:pldy-right-system"]
theorem pldy_right_system_integer {E : Type*} [Fintype E] [DecidableEq E] {m : ℕ}
    (A : Matrix (Fin m) E ℝ) (b : Fin m → ℝ) (𝓕 : Set (Finset E))
    (hint : ∀ x ∈ {x : E → ℝ | A *ᵥ x ≤ b}.extremePoints ℝ,
      ∃ z : E → ℤ, x = fun e => (z e : ℝ))
    (hcube : {x : E → ℝ | A *ᵥ x ≤ b} ⊆ Icc 0 1)
    (hpts : {x ∈ {x : E → ℝ | A *ᵥ x ≤ b} | ∃ z : E → ℤ, x = fun e => (z e : ℝ)} =
      pldyChi '' 𝓕) :
    {x : E → ℝ | A *ᵥ x ≤ b} = pldyPolytope 𝓕 := by
  refine pldy_right_system A b 𝓕 ((Metric.isBounded_Icc 0 1).subset hcube) ?_
  apply Subset.antisymm
  · intro x hx
    rw [← hpts]
    exact ⟨extremePoints_subset hx, hint x hx⟩
  · rintro _ ⟨F, hF, rfl⟩
    have hmem : pldyChi F ∈
        {x ∈ {x : E → ℝ | A *ᵥ x ≤ b} | ∃ z : E → ℤ, x = fun e => (z e : ℝ)} := by
      rw [hpts]
      exact ⟨F, hF, rfl⟩
    exact inter_extremePoints_subset_extremePoints_of_subset hcube
      ⟨hmem.1, pldyChi_mem_extremePoints_Icc F⟩

end Polytope

section Faces

/-- **Definition (valid inequality and face), part 1.** "Let `P` be a polyhedron in `ℝ^n`, `c`
a row vector and `δ` a number. The inequality `cx ≤ δ` is a valid inequality for `P` if it
holds for each `x ∈ P`."

In Lean: `PldyValid P c δ`. The definition is stated for any set `P`; the book uses it for
polyhedra.

Partial: Part 2, the face of a polyhedron, is left out here; it is `IsPldyFace`. -/
@[book "def:pldy-face"]
def PldyValid {n : ℕ} (P : Set (Fin n → ℝ)) (c : Fin n → ℝ) (δ : ℝ) : Prop :=
  ∀ x ∈ P, c ⬝ᵥ x ≤ δ

/-- **Definition (valid inequality and face), part 2.** "A face of a polyhedron `P` is a
set `{x ∈ P : cx = δ}`, where `cx ≤ δ` is a valid inequality for `P`." The row `c = 0` is
allowed: `0x ≤ 0` gives `P` and `0x ≤ 1` gives `∅`, so both are faces.

In Lean: `IsPldyFace P F`; `isPldyFace_self` and `isPldyFace_empty` are the two edge cases.

Partial: Part 1, the valid inequality, is left out here as a separate notion; it is `PldyValid`. -/
@[book "def:pldy-face"]
def IsPldyFace {n : ℕ} (P F : Set (Fin n → ℝ)) : Prop :=
  ∃ c δ, PldyValid P c δ ∧ F = {x ∈ P | c ⬝ᵥ x = δ}

/-- The whole set is a face of itself, cut out by `0x ≤ 0`. -/
theorem isPldyFace_self {n : ℕ} (P : Set (Fin n → ℝ)) : IsPldyFace P P :=
  ⟨0, 0, fun x _ => by simp, by ext x; simp⟩

/-- The empty set is a face, cut out by `0x ≤ 1`. -/
theorem isPldyFace_empty {n : ℕ} (P : Set (Fin n → ℝ)) : IsPldyFace P ∅ :=
  ⟨0, 1, fun x _ => by simp, by ext x; simp⟩

/-- The dimension of a set of `ℝ^n` as in the book: the dimension of its affine hull if the
set is nonempty, and `-1` for the empty set. -/
noncomputable def pldyDim {n : ℕ} (S : Set (Fin n → ℝ)) : ℤ := by
  classical
  exact if S.Nonempty then (Module.finrank ℝ (vectorSpan ℝ S) : ℤ) else -1

/-- **Definition (facet).** "A facet of a polyhedron `P` is a nonempty face `F` of `P` with
`dim F = dim P - 1`."

In Lean: `IsPldyFacet P F`, with the dimension `pldyDim` of the affine hull. For a polyhedron
that is not full-dimensional the dimension is taken in its affine hull, as in the book. -/
@[book "def:pldy-facet"]
def IsPldyFacet {n : ℕ} (P F : Set (Fin n → ℝ)) : Prop :=
  IsPldyFace P F ∧ F.Nonempty ∧ pldyDim F = pldyDim P - 1

/-- A minimal face of `P`: a nonempty face of `P` that contains no other nonempty face. -/
def IsPldyMinFace {n : ℕ} (P F : Set (Fin n → ℝ)) : Prop :=
  IsPldyFace P F ∧ F.Nonempty ∧ ∀ G, IsPldyFace P G → G.Nonempty → G ⊆ F → G = F

/-- **Definition (integral polyhedron).** "A polyhedron `P ⊆ ℝ^n` is an integral polyhedron if
each minimal face of `P` contains a point of `ℤ^n`."

In Lean: `IsPldyIntegral P`, with the minimal faces `IsPldyMinFace`. -/
@[book "def:pldy-integral-polyhedron"]
def IsPldyIntegral {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  ∀ F, IsPldyMinFace P F → ∃ z : Fin n → ℤ, (fun i => (z i : ℝ)) ∈ F

/-- **Definition (total dual integrality).** "Let `A` and `b` be rational. The system `Ax ≤ b`
is totally dual integral if for each integer row `c` for which `max {cx : Ax ≤ b}` is finite,
the dual program `min {yb : y ≥ 0, yA = c}` has an integer optimal solution `y`."

In Lean: `A` and `b` have rational entries and the polyhedron is taken in `ℝ^n`. The maximum
is finite when the polyhedron is nonempty and `c` is bounded above on it. The integer `y`
is feasible for the dual and its value is at most the value of each real feasible `y'`. -/
@[book "def:pldy-tdi"]
def IsPldyTDI {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Prop :=
  ∀ c : Fin n → ℤ,
    {x : Fin n → ℝ | A.map ((↑) : ℚ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ)}.Nonempty →
    BddAbove ((fun x => (fun j => (c j : ℝ)) ⬝ᵥ x) ''
      {x : Fin n → ℝ | A.map ((↑) : ℚ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ)}) →
    ∃ y : Fin m → ℤ, 0 ≤ y ∧
      (fun i => (y i : ℝ)) ᵥ* A.map ((↑) : ℚ → ℝ) = (fun j => (c j : ℝ)) ∧
      ∀ y' : Fin m → ℝ, 0 ≤ y' → y' ᵥ* A.map ((↑) : ℚ → ℝ) = (fun j => (c j : ℝ)) →
        (fun i => (y i : ℝ)) ⬝ᵥ (fun i => (b i : ℝ)) ≤ y' ⬝ᵥ (fun i => (b i : ℝ))

/-- **Definition (separation problem), the answer.** "Let `K ⊆ ℝ^n` be a convex set. The
separation problem for `K` is: given a point `y ∈ ℝ^n`, say that `y ∈ K`, or find a row `c`
with `cx < cy` for all `x ∈ K`."

In Lean: `IsPldySepAnswer K y r` says that `r` is a right answer for `y`: `none` says
`y ∈ K`, and `some c` gives a separating row `c`. It makes sense for any `K` and is the book's
notion for a convex `K`.

Partial: The separation routine is left out here; it is `IsPldySepRoutine`. -/
@[book "def:pldy-separation-problem"]
def IsPldySepAnswer {n : ℕ} (K : Set (Fin n → ℝ)) (y : Fin n → ℝ) :
    Option (Fin n → ℝ) → Prop
  | none => y ∈ K
  | some c => ∀ x ∈ K, c ⬝ᵥ x < c ⬝ᵥ y

/-- **Definition (separation problem), the routine.** "A separation routine for `K` is an
algorithm that solves this problem."

In Lean: a routine is a function `f` that gives a right answer for each `y`. The running
time is not part of the definition.

Partial: The right answer for one point is left out here as a separate notion; it is
`IsPldySepAnswer`. -/
@[book "def:pldy-separation-problem"]
def IsPldySepRoutine {n : ℕ} (K : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Option (Fin n → ℝ)) :
    Prop :=
  ∀ y, IsPldySepAnswer K y (f y)

end Faces

end Math3.C7
