/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Math3.Core

/-!
# G2 Chapter 2: Isometries of the plane

The statements of Chapter 2 of G2 Classical Geometry. The plane is `EuclideanSpace ℝ (Fin 2)`,
written `𝔼²` here, with its distance `dist` and its inner product `⟪x, y⟫_ℝ`. A matrix `A` acts
on the plane by `A.toEuclideanLin`, the map `x ↦ Ax`, and the orthogonal group is Mathlib's
`Matrix.orthogonalGroup`. The facts on matrices and isometries that hold in each dimension are
stated for `EuclideanSpace ℝ (Fin n)`, so that Chapter 3 can use them in space.

Not stated: the three reflections theorem (`thm:ipl-three-reflections`), the congruent
triangles (`cor:ipl-triangles`), `E(2)` as a semidirect product (`prop:ipl-semidirect`), the
count of reflections (`cor:ipl-orientation`), the products of two reflections
(`prop:ipl-two-reflections`), the classification of plane isometries (`thm:ipl-chasles`), the
products of two rotations (`prop:ipl-rotation-product`), the conjugates of isometries
(`prop:ipl-conjugation`), the finite groups of isometries (`thm:ipl-leonardo`), and the
similarities in complex form (`prop:ipl-complex-form`). These need rotations about a point and
an angle between lines, and they are left for a later pass.
-/

namespace Math3.G2

open Module Real Set
open scoped InnerProductSpace

local notation "𝔼²" => EuclideanSpace ℝ (Fin 2)

/-! ### Isometries -/

/-- An isometry of the plane is a map `f` with `|f(P) f(Q)| = |PQ|` for all points `P` and `Q`.

In Lean: Mathlib's `Isometry f`, which `iplIsometry_iff` unfolds to this condition. -/
@[book "def:ipl-isometry"]
abbrev IplIsometry (f : 𝔼² → 𝔼²) : Prop := Isometry f

theorem iplIsometry_iff (f : 𝔼² → 𝔼²) : IplIsometry f ↔ ∀ P Q, dist (f P) (f Q) = dist P Q :=
  isometry_iff_dist_eq

/-- Three points are collinear exactly when one of them lies between the other two. -/
theorem collinear_iff_wbtw (A B C : 𝔼²) :
    Collinear ℝ {A, B, C} ↔ Wbtw ℝ A B C ∨ Wbtw ℝ B C A ∨ Wbtw ℝ C A B := by
  refine ⟨Collinear.wbtw_or_wbtw_or_wbtw, fun h => ?_⟩
  rcases h with h | h | h
  · exact h.collinear
  · have h' := h.collinear
    rwa [Set.pair_comm C A, Set.insert_comm B A] at h'
  · have h' := h.collinear
    rwa [Set.insert_comm C A, Set.pair_comm C B] at h'

/-- **Lemma (isometries keep lines).** Let `f` be an isometry of the plane. (1) If `B` lies on
the segment `AC`, then `f B` lies on the segment `f A f C`, and `f` maps the midpoint of `AC` to
the midpoint of `f A f C`. (2) Three points are on one line exactly when their images are on
one line. (3) `f` maps each line `AB` into the line `f A f B`. -/
@[book "lem:ipl-lines-to-lines"]
theorem ipl_lines_to_lines {f : 𝔼² → 𝔼²} (hf : Isometry f) :
    ((∀ A B C, Wbtw ℝ A B C → Wbtw ℝ (f A) (f B) (f C)) ∧
        ∀ A C, f (midpoint ℝ A C) = midpoint ℝ (f A) (f C)) ∧
      (∀ A B C, Collinear ℝ {A, B, C} ↔ Collinear ℝ {f A, f B, f C}) ∧
      ∀ A B, f '' (line[ℝ, A, B] : Set 𝔼²) ⊆ line[ℝ, f A, f B] := by
  have hw : ∀ A B C, Wbtw ℝ A B C ↔ Wbtw ℝ (f A) (f B) (f C) := fun A B C => by
    rw [← dist_add_dist_eq_iff, ← dist_add_dist_eq_iff, hf.dist_eq, hf.dist_eq, hf.dist_eq]
  set F := hf.affineIsometryOfStrictConvexSpace
  refine ⟨⟨fun A B C => (hw A B C).1, fun A C => ?_⟩, fun A B C => ?_, fun A B => ?_⟩
  · exact F.toAffineMap.apply_lineMap A C _
  · rw [collinear_iff_wbtw, collinear_iff_wbtw, hw A B C, hw B C A, hw C A B]
  · rintro y ⟨x, hx, rfl⟩
    have key : F.toAffineMap x ∈ (line[ℝ, A, B]).map F.toAffineMap :=
      AffineSubspace.mem_map.2 ⟨x, hx, rfl⟩
    rw [AffineSubspace.map_span, Set.image_pair] at key
    exact key

/-- **Lemma (the perpendicular bisector).** Let `P ≠ Q`. The points `X` with `|XP| = |XQ|` form
a line: Mathlib's perpendicular bisector `AffineSubspace.perpBisector P Q`. It passes through the
midpoint of `PQ`, its direction is the orthogonal complement of the line of `Q - P`, and this
direction has dimension `1`. -/
@[book "lem:ipl-bisector"]
theorem ipl_bisector {P Q : 𝔼²} (h : P ≠ Q) :
    {X | dist X P = dist X Q} = (AffineSubspace.perpBisector P Q : Set 𝔼²) ∧
      midpoint ℝ P Q ∈ AffineSubspace.perpBisector P Q ∧
      (AffineSubspace.perpBisector P Q).direction = (ℝ ∙ (Q - P))ᗮ ∧
      finrank ℝ (AffineSubspace.perpBisector P Q).direction = 1 := by
  have : Fact (finrank ℝ 𝔼² = 1 + 1) := ⟨by simp⟩
  have hd : (AffineSubspace.perpBisector P Q).direction = (ℝ ∙ (Q - P))ᗮ :=
    AffineSubspace.direction_perpBisector P Q
  refine ⟨?_, AffineSubspace.midpoint_mem_perpBisector P Q, hd, ?_⟩
  · ext X
    exact AffineSubspace.mem_perpBisector_iff_dist_eq.symm
  · rw [hd]
    exact Submodule.finrank_orthogonal_span_singleton (sub_ne_zero.2 h.symm)

/-- **Theorem (three points fix an isometry).** Let `A`, `B`, `C` be three points that are not on
one line. (1) An isometry that fixes `A`, `B` and `C` is the identity. (2) Two isometries that
agree at `A`, `B` and `C` are equal. -/
@[book "thm:ipl-three-point"]
theorem ipl_three_point {A B C : 𝔼²} (h : ¬ Collinear ℝ {A, B, C}) :
    (∀ f : 𝔼² → 𝔼², Isometry f → f A = A → f B = B → f C = C → f = id) ∧
      ∀ f g : 𝔼² → 𝔼², Isometry f → Isometry g → f A = g A → f B = g B → f C = g C → f = g := by
  have hspan : affineSpan ℝ ({A, B, C} : Set 𝔼²) = ⊤ := by
    have hi := affineIndependent_iff_not_collinear_set.2 h
    have := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty, Set.singleton_union, Set.singleton_union] at this
  have key : ∀ f g : 𝔼² → 𝔼², Isometry f → Isometry g → f A = g A → f B = g B → f C = g C →
      f = g := by
    intro f g hf hg hA hB hC
    have := AffineMap.ext_on (f := hf.affineIsometryOfStrictConvexSpace.toAffineMap)
      (g := hg.affineIsometryOfStrictConvexSpace.toAffineMap) hspan (by
        rintro x (rfl | rfl | rfl)
        · exact hA
        · exact hB
        · exact hC)
    funext x
    exact congrArg (fun F : 𝔼² →ᵃ[ℝ] 𝔼² => F x) this
  exact ⟨fun f hf hA hB hC => key f id hf isometry_id hA hB hC, key⟩

/-! ### Reflections -/

/-- The reflection of the plane in the line `ℓ` through the point `P` with the unit normal `n`:
`σ(x) = x - 2 ((x - P) · n) n`. The line `ℓ` is `iplLine P n`, its mirror. -/
@[book "def:ipl-reflection"]
noncomputable def iplReflection (P n x : 𝔼²) : 𝔼² := x - (2 * ⟪x - P, n⟫_ℝ) • n

/-- The line through `P` with the normal `n`: the points `x` with `(x - P) · n = 0`. -/
def iplLine (P n : 𝔼²) : Set 𝔼² := {x | ⟪x - P, n⟫_ℝ = 0}

theorem iplReflection_sub (P n x y : 𝔼²) :
    iplReflection P n x - iplReflection P n y = (x - y) - (2 * ⟪x - y, n⟫_ℝ) • n := by
  have h : ⟪x - y, n⟫_ℝ = ⟪x - P, n⟫_ℝ - ⟪y - P, n⟫_ℝ := by
    rw [← inner_sub_left]
    congr 1
    abel
  rw [h]
  simp only [iplReflection]
  module

theorem norm_sub_two_inner_smul {u n : 𝔼²} (hn : ‖n‖ = 1) :
    ‖u - (2 * ⟪u, n⟫_ℝ) • n‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul, hn,
    real_inner_smul_right, Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem inner_iplReflection_sub {P n : 𝔼²} (hn : ‖n‖ = 1) (x : 𝔼²) :
    ⟪iplReflection P n x - P, n⟫_ℝ = -⟪x - P, n⟫_ℝ := by
  have h : iplReflection P n x - P = (x - P) - (2 * ⟪x - P, n⟫_ℝ) • n := by
    simp only [iplReflection]
    abel
  rw [h, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  ring

/-- **Proposition (facts on reflections).** Let `ℓ` be the line through `P` with the unit
normal `n`. (1) `σ_ℓ` is an isometry, and its fixed points are the points of `ℓ`. (2) `σ_ℓ σ_ℓ`
is the identity. (3) If `P ≠ Q`, the perpendicular bisector of `PQ` is the line through the
midpoint `M` with the unit normal `n = (Q - P) / ‖Q - P‖`, and its reflection swaps `P` and
`Q`. -/
@[book "prop:ipl-reflection-facts"]
theorem ipl_reflection_facts :
    (∀ P n : 𝔼², ‖n‖ = 1 → Isometry (iplReflection P n) ∧
        ∀ x, iplReflection P n x = x ↔ x ∈ iplLine P n) ∧
      (∀ P n : 𝔼², ‖n‖ = 1 → Function.Involutive (iplReflection P n)) ∧
      ∀ P Q : 𝔼², P ≠ Q →
        ‖‖Q - P‖⁻¹ • (Q - P)‖ = 1 ∧
        iplLine (midpoint ℝ P Q) (‖Q - P‖⁻¹ • (Q - P)) = AffineSubspace.perpBisector P Q ∧
        iplReflection (midpoint ℝ P Q) (‖Q - P‖⁻¹ • (Q - P)) P = Q ∧
        iplReflection (midpoint ℝ P Q) (‖Q - P‖⁻¹ • (Q - P)) Q = P := by
  have hinv : ∀ P n : 𝔼², ‖n‖ = 1 → Function.Involutive (iplReflection P n) := by
    intro P n hn x
    rw [iplReflection, inner_iplReflection_sub hn]
    simp only [iplReflection]
    module
  refine ⟨fun P n hn => ⟨Isometry.of_dist_eq fun x y => ?_, fun x => ?_⟩, hinv, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, iplReflection_sub, norm_sub_two_inner_smul hn]
  · have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    simp only [iplReflection, iplLine, Set.mem_ofPred_eq, sub_eq_self, smul_eq_zero, mul_eq_zero,
      two_ne_zero, false_or, hn0, or_false]
  · intro P Q hPQ
    set d := ‖Q - P‖
    have hd : d ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hPQ.symm)
    have hn : ‖d⁻¹ • (Q - P)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd]
    have hPM : P - midpoint ℝ P Q = (-(1 / 2 : ℝ)) • (Q - P) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      module
    have hσP : iplReflection (midpoint ℝ P Q) (d⁻¹ • (Q - P)) P = Q := by
      have hi : ⟪P - midpoint ℝ P Q, d⁻¹ • (Q - P)⟫_ℝ = -(d / 2) := by
        rw [hPM, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        change -(1 / 2) * (d⁻¹ * d ^ 2) = -(d / 2)
        rw [pow_two, inv_mul_cancel_left₀ hd]
        ring
      rw [iplReflection, hi, smul_smul]
      have hc : 2 * -(d / 2) * d⁻¹ = -1 := by
        field_simp
      rw [hc, neg_one_smul, sub_neg_eq_add, add_sub_cancel]
    refine ⟨hn, ?_, hσP, ?_⟩
    · ext x
      rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_inner_eq_zero]
      simp only [iplLine, Set.mem_ofPred_eq, real_inner_smul_right, mul_eq_zero, inv_eq_zero, hd,
        false_or, vsub_eq_sub]
    · have h := hinv (midpoint ℝ P Q) _ hn P
      rwa [hσP] at h

/-! ### Isometries are affine -/

section Dim

variable {n : ℕ}

/-- The inner product of `Ax` and `Ay` is the inner product of `x` and `AᵀAy`. -/
theorem inner_toEuclideanLin (A : Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪A.toEuclideanLin x, A.toEuclideanLin y⟫_ℝ = ⟪x, (A.transpose * A).toEuclideanLin y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- A matrix keeps the norm of each vector exactly when it is orthogonal. -/
theorem norm_toEuclideanLin_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ x, ‖A.toEuclideanLin x‖ = ‖x‖) ↔ A ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  constructor
  · intro h
    let L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := ⟨A.toEuclideanLin, h⟩
    ext i j
    have h1 := L.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    change ⟪A.toEuclideanLin _, A.toEuclideanLin _⟫_ℝ = _ at h1
    rw [inner_toEuclideanLin, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left] at h1
    simpa [Matrix.toLpLin_apply, Matrix.one_apply, eq_comm, Matrix.mulVec, dotProduct,
      Matrix.mul_apply] using h1
  · intro h x
    have h1 := inner_toEuclideanLin A x x
    rw [h] at h1
    simp only [Matrix.toLpLin_one, LinearMap.id_apply] at h1
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, h1]

/-- A map of `ℝⁿ` is an isometry exactly when it is `x ↦ Ax + b` for an orthogonal matrix `A`
and a vector `b`. -/
theorem isometry_iff_exists_orthogonal (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Isometry f ↔
      ∃ A ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ b, ∀ x, f x = A.toEuclideanLin x + b := by
  constructor
  · intro hf
    set F := hf.affineIsometryOfStrictConvexSpace
    refine ⟨Matrix.toEuclideanLin.symm F.linearIsometry.toLinearMap, ?_, f 0, fun x => ?_⟩
    · rw [← norm_toEuclideanLin_iff]
      intro x
      rw [LinearEquiv.apply_symm_apply]
      exact F.linearIsometry.norm_map x
    · rw [LinearEquiv.apply_symm_apply]
      have h := F.map_vsub x 0
      simp only [vsub_eq_sub, sub_zero] at h
      change f x = F.linearIsometry x + F 0
      rw [h, sub_add_cancel]
      rfl
  · rintro ⟨A, hA, b, hf⟩
    refine Isometry.of_dist_eq fun x y => ?_
    rw [hf, hf, dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
    exact (norm_toEuclideanLin_iff A).2 hA (x - y)

/-- An isometry of `ℝⁿ` is a bijection. -/
theorem isometry_bijective {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Isometry f) : Function.Bijective f := by
  obtain ⟨A, hA, b, h⟩ := (isometry_iff_exists_orthogonal f).1 hf
  refine ⟨hf.injective, fun y => ?_⟩
  have hinj : Function.Injective A.toEuclideanLin := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [← norm_eq_zero, ← (norm_toEuclideanLin_iff A).2 hA v, hv, norm_zero]
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 hinj (y - b)
  exact ⟨x, by rw [h, hx, sub_add_cancel]⟩

end Dim

/-- **Theorem (isometries are affine).** A map `f` of the plane is an isometry exactly when
`f(x) = Ax + b` for an orthogonal matrix `A` and a vector `b`. The pair is unique: `b = f(O)`,
and the column `j` of `A`, the image of the unit vector `e_j`, is `f(e_j) - b`. -/
@[book "thm:ipl-affine"]
theorem ipl_affine (f : 𝔼² → 𝔼²) :
    (Isometry f ↔
        ∃ A ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∃ b, ∀ x, f x = A.toEuclideanLin x + b) ∧
      ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : 𝔼²), (∀ x, f x = A.toEuclideanLin x + b) →
        b = f 0 ∧ ∀ j, A.toEuclideanLin (EuclideanSpace.single j 1) =
          f (EuclideanSpace.single j 1) - b := by
  refine ⟨isometry_iff_exists_orthogonal f, fun A b h => ⟨?_, fun j => ?_⟩⟩
  · rw [h 0, map_zero, zero_add]
  · rw [h, add_sub_cancel_right]

/-- The orthogonal group `O(2)`: the orthogonal `2 × 2` matrices, with the product of matrices.
Its subgroup `SO(2)` of the matrices with determinant `1` is Mathlib's
`Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
@[book "def:ipl-orthogonal-group"]
abbrev iplO2 : Submonoid (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.orthogonalGroup (Fin 2) ℝ

/-- The rotation matrix `R_θ`. -/
noncomputable def rotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos θ, -sin θ; sin θ, cos θ]

/-- The matrix `S_φ` of the reflection in the line through `O` with the direction
`(cos φ, sin φ)`. -/
noncomputable def reflMatrix (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos (2 * φ), sin (2 * φ); sin (2 * φ), -cos (2 * φ)]

theorem exists_cos_sin {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) : ∃ θ, cos θ = a ∧ sin θ = c := by
  set z : ℂ := ⟨a, c⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, Real.sqrt_one]
  have hz0 : z ≠ 0 := by
    rintro h0
    rw [h0, norm_zero] at hz
    exact zero_ne_one hz
  exact ⟨Complex.arg z, by rw [Complex.cos_arg hz0, hz, div_one], by
    rw [Complex.sin_arg, hz, div_one]⟩

/-- **Proposition (the elements of `O(2)`).** Each element of `SO(2)` is a rotation matrix
`R_θ`. Each element of `O(2)` with determinant `-1` is a matrix `S_φ`, and `x ↦ S_φ x` is the
reflection in the line through `O` with the direction `(cos φ, sin φ)`, that is, with the unit
normal `(-sin φ, cos φ)`. -/
@[book "prop:ipl-o2"]
theorem ipl_o2 :
    (∀ A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∃ θ, A = rotMatrix θ) ∧
      (∀ A ∈ Matrix.orthogonalGroup (Fin 2) ℝ, A.det = -1 → ∃ φ, A = reflMatrix φ) ∧
      ∀ φ (x : 𝔼²), (reflMatrix φ).toEuclideanLin x =
        iplReflection 0 (WithLp.toLp 2 ![-sin φ, cos φ]) x := by
  refine ⟨fun A hA => ?_, fun A hA hdet => ?_, fun φ x => ?_⟩
  · rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff] at hA
    obtain ⟨h1, h2, h3⟩ := hA
    obtain ⟨θ, hc, hs⟩ := exists_cos_sin (a := A 0 0) (c := A 1 0) (by rw [← h3, h2]; ring)
    refine ⟨θ, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotMatrix, hc, hs, h1, h2]
  · rw [Matrix.mem_orthogonalGroup_iff] at hA
    have e00 : A 0 0 * A 0 0 + A 0 1 * A 0 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hA 0) 0
    have e01 : A 0 0 * A 1 0 + A 0 1 * A 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hA 0) 1
    have e11 : A 1 0 * A 1 0 + A 1 1 * A 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hA 1) 1
    rw [Matrix.det_fin_two] at hdet
    have hsq : (A 1 1 + A 0 0) ^ 2 + (A 0 1 - A 1 0) ^ 2 = 0 := by nlinarith
    have hd : A 1 1 = -A 0 0 := by nlinarith [sq_nonneg (A 1 1 + A 0 0), sq_nonneg (A 0 1 - A 1 0)]
    have hb : A 0 1 = A 1 0 := by nlinarith [sq_nonneg (A 1 1 + A 0 0), sq_nonneg (A 0 1 - A 1 0)]
    obtain ⟨θ, hc, hs⟩ := exists_cos_sin (a := A 0 0) (c := A 1 0) (by rw [← hb]; linarith)
    refine ⟨θ / 2, ?_⟩
    have h2 : 2 * (θ / 2) = θ := by ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reflMatrix, h2, hc, hs, hd, hb]
  · have hx : x 0 * sin φ ^ 2 + x 0 * cos φ ^ 2 = x 0 := by
      rw [← mul_add, sin_sq_add_cos_sq, mul_one]
    rw [reflMatrix, cos_two_mul, sin_two_mul]
    ext i
    fin_cases i
    · simp [iplReflection, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, PiLp.inner_apply]
      linarith [hx]
    · simp [iplReflection, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, PiLp.inner_apply]
      ring

/-- The Euclidean group `E(2)`: the isometries of the plane, with composition as the product.

In Lean: the group `𝔼² ≃ᵢ 𝔼²` of the bijective isometries. Each isometry of the plane is a
bijection, by `isometry_bijective`, so this is the group of all isometries. -/
@[book "def:ipl-euclidean-group"]
abbrev IplEuclideanGroup : Type := 𝔼² ≃ᵢ 𝔼²

/-- An isometry `x ↦ Ax + b` is direct when `det A = 1`. -/
@[book "def:ipl-direct"]
def IsDirectIsometry (f : 𝔼² → 𝔼²) : Prop :=
  ∃ A ∈ Matrix.orthogonalGroup (Fin 2) ℝ, A.det = 1 ∧ ∃ b, ∀ x, f x = A.toEuclideanLin x + b

/-- An isometry `x ↦ Ax + b` is opposite when `det A = -1`. -/
def IsOppositeIsometry (f : 𝔼² → 𝔼²) : Prop :=
  ∃ A ∈ Matrix.orthogonalGroup (Fin 2) ℝ, A.det = -1 ∧ ∃ b, ∀ x, f x = A.toEuclideanLin x + b

/-- A glide reflection is a map `τ_v σ_ℓ`, where `ℓ` is a line and `v ≠ 0` is a vector parallel
to `ℓ`. Here `ℓ` is the line through `P` with the unit normal `n`, so `v` is parallel to `ℓ`
when `v · n = 0`. The line `ℓ` is its axis. -/
@[book "def:ipl-glide"]
def IsGlideReflection (g : 𝔼² → 𝔼²) : Prop :=
  ∃ P n v : 𝔼², ‖n‖ = 1 ∧ v ≠ 0 ∧ ⟪v, n⟫_ℝ = 0 ∧ ∀ x, g x = iplReflection P n x + v

/-! ### Similarities -/

/-- A similarity transformation with ratio `k > 0` is a map `f` with `|f(P) f(Q)| = k |PQ|` for
all points `P` and `Q`. -/
@[book "def:ipl-similarity"]
def IsSimilarity (k : ℝ) (f : 𝔼² → 𝔼²) : Prop :=
  0 < k ∧ ∀ P Q, dist (f P) (f Q) = k * dist P Q

/-- The dilation with centre `C` and factor `k`: the map `x ↦ C + k (x - C)`. -/
@[book "def:ipl-dilation"]
def dilation (C : 𝔼²) (k : ℝ) (x : 𝔼²) : 𝔼² := C + k • (x - C)

/-- **Proposition (similarities are affine).** A map `f` is a similarity with ratio `k > 0`
exactly when `f(x) = kAx + b` for an orthogonal matrix `A` and a vector `b`. -/
@[book "prop:ipl-similarity-form"]
theorem ipl_similarity_form {k : ℝ} (hk : 0 < k) (f : 𝔼² → 𝔼²) :
    IsSimilarity k f ↔
      ∃ A ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∃ b, ∀ x, f x = k • A.toEuclideanLin x + b := by
  have hiso : IsSimilarity k f ↔ Isometry fun x => k⁻¹ • f x := by
    rw [isometry_iff_dist_eq]
    simp only [IsSimilarity, hk, true_and, dist_smul₀, Real.norm_eq_abs, abs_inv, abs_of_pos hk]
    constructor
    · intro h P Q
      rw [h, inv_mul_cancel_left₀ hk.ne']
    · intro h P Q
      rw [← h P Q, mul_inv_cancel_left₀ hk.ne']
  rw [hiso, isometry_iff_exists_orthogonal]
  constructor
  · rintro ⟨A, hA, b, h⟩
    refine ⟨A, hA, k • b, fun x => ?_⟩
    have h' := congrArg (k • ·) (h x)
    simp only [smul_smul, mul_inv_cancel₀ hk.ne', one_smul, smul_add] at h'
    exact h'
  · rintro ⟨A, hA, b, h⟩
    refine ⟨A, hA, k⁻¹ • b, fun x => ?_⟩
    rw [h, smul_add, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]

/-- **Theorem (the centre of a similarity).** A similarity `f` with ratio `k ≠ 1` has exactly one
fixed point. -/
@[book "thm:ipl-similarity-fixed-point"]
theorem ipl_similarity_fixed_point {k : ℝ} {f : 𝔼² → 𝔼²} (hf : IsSimilarity k f) (hk : k ≠ 1) :
    ∃! x, f x = x := by
  obtain ⟨A, hA, b, h⟩ := (ipl_similarity_form hf.1 f).1 hf
  set L := A.toEuclideanLin
  have hL : ∀ v, ‖L v‖ = ‖v‖ := (norm_toEuclideanLin_iff A).2 hA
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.2 hk
  let T : 𝔼² →ₗ[ℝ] 𝔼² := LinearMap.id - k • L
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun v hv => ?_
    have h1 : v = k • L v := by
      have hv' : v - k • L v = 0 := hv
      exact sub_eq_zero.1 hv'
    have h2 : ‖v‖ = k * ‖v‖ := by
      conv_lhs => rw [h1]
      rw [norm_smul, hL, Real.norm_of_nonneg hf.1.le]
    have h3 : (k - 1) * ‖v‖ = 0 := by linarith
    exact norm_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hk1)
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 hT b
  have hx' : x - k • L x = b := hx
  refine ⟨x, ?_, fun y (hy : f y = y) => ?_⟩
  · change f x = x
    rw [h, ← hx']
    abel
  · have hfx : f x = x := by
      rw [h, ← hx']
      abel
    have h1 := hf.2 y x
    rw [hy, hfx] at h1
    have h3 : (k - 1) * dist y x = 0 := by linarith
    exact dist_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hk1)

end Math3.G2
