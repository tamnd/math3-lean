/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment
import Math3.Core

/-!
# S23 Chapter 2: Vectors in coordinates

The plane with coordinates is `EuclideanSpace ℝ (Fin 2)`: a vector is a function `v` on
`{0, 1}`, with first component `v 0` and second component `v 1`, and the length is the
Euclidean norm. A point is also such a function, so the position vector of a point `A` is
`A -ᵥ 0 = A`.

Each statement of the book has the attribute `@[book "<label>"]` with its label.
-/

namespace Math3.S23

/-- The plane with coordinates. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- The unit vectors along the axes, `e 0` and `e 1` (the book writes `e₁` and `e₂`). -/
noncomputable abbrev e (j : Fin 2) : R2 := EuclideanSpace.single j 1

/-- The components of a vector `v = a e₁ + b e₂` are the numbers `a` and `b`. -/
@[book "def:coord-components"]
def components (v : R2) : ℝ × ℝ := (v 0, v 1)

/-- Each vector is `a e₁ + b e₂` with its components `a` and `b`. -/
theorem eq_components (v : R2) : v = (components v).1 • e 0 + (components v).2 • e 1 := by
  ext j; fin_cases j <;> simp [components]

/-- Two vectors are equal exactly when their components are equal. -/
@[book "prop:coord-equal"]
theorem coord_equal (u v : R2) : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext j; fin_cases j <;> simp [h0, h1]

/-- Add and multiply component by component. -/
@[book "prop:coord-rules"]
theorem coord_rules (u v : R2) (t : ℝ) (j : Fin 2) :
    (u + v) j = u j + v j ∧ (t • v) j = t * v j :=
  ⟨rfl, rfl⟩

/-- The position vector of the point `A` is the vector `OA` from the origin `O`. -/
@[book "def:coord-position-vector"]
noncomputable def positionVector (A : R2) : R2 := A -ᵥ (0 : R2)

/-- If `A` has coordinates `(a₁, a₂)`, its position vector has the components `(a₁, a₂)`. -/
@[book "prop:coord-position"]
theorem coord_position (A : R2) :
    positionVector A = A ∧ components (positionVector A) = (A 0, A 1) := by
  have h : positionVector A = A := by simp [positionVector]
  exact ⟨h, by rw [h, components]⟩

/-- `AB = b - a`, and in components `(b₁ - a₁, b₂ - a₂)`. -/
@[book "thm:coord-arrow"]
theorem head_minus_tail (A B : R2) :
    (B -ᵥ A : R2) = B - A ∧ (B -ᵥ A : R2) 0 = B 0 - A 0 ∧ (B -ᵥ A : R2) 1 = B 1 - A 1 :=
  ⟨vsub_eq_sub B A, rfl, rfl⟩

/-- Nonzero vectors `u` and `v` are parallel exactly when
`u₁ v₂ - u₂ v₁ = 0`. -/
@[book "prop:coord-parallel"]
theorem coord_parallel {u v : R2} (hu : u ≠ 0) (hv : v ≠ 0) :
    (∃ t : ℝ, v = t • u) ↔ u 0 * v 1 - u 1 * v 0 = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  · intro h
    by_cases h0 : u 0 = 0
    · have h1 : u 1 ≠ 0 := fun h1 => hu ((coord_equal u 0).mpr ⟨by simp [h0], by simp [h1]⟩)
      refine ⟨v 1 / u 1, (coord_equal _ _).mpr ⟨?_, ?_⟩⟩
      · simp only [PiLp.smul_apply, smul_eq_mul, h0, mul_zero]
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left h1
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp
    · refine ⟨v 0 / u 0, (coord_equal _ _).mpr ⟨?_, ?_⟩⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp; linarith

/-- `‖(a, b)‖ = √(a² + b²)`. -/
@[book "prop:coord-length"]
theorem coord_length (v : R2) : ‖v‖ = √(v 0 ^ 2 + v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

/-- The distance formula. -/
@[book "cor:coord-distance"]
theorem coord_distance (A B : R2) : dist A B = √((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) := by
  rw [dist_comm, dist_eq_norm, coord_length]; rfl

/-- For `t ≥ 0` the point `P = (1 - t) a + t b` has `AP = t AB`. -/
theorem coord_segment (A B : R2) (t : ℝ) (ht0 : 0 ≤ t) :
    dist A ((1 - t) • A + t • B) = t * dist A B := by
  rw [dist_eq_norm, dist_eq_norm,
    show A - ((1 - t) • A + t • B) = t • (A - B) by module, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht0]

/-- Part of `prop:coord-segment`: the segment `AB` is the set of the points `(1 - t) a + t b` with
`0 ≤ t ≤ 1`. -/
theorem coord_segment_eq (A B : R2) :
    segment ℝ A B = {P | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ P = (1 - t) • A + t • B} := by
  rw [segment_eq_image]
  ext P; simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨t, h0, h1, rfl⟩
  · rintro ⟨t, h0, h1, rfl⟩; exact ⟨t, ⟨h0, h1⟩, rfl⟩

/-- **Proposition (Points of a segment).** Let `A ≠ B` be points with position vectors `a` and
`b`. The points of the line `AB` are the points with position vectors `(1 - t) a + t b`, one for
each number `t`. The point lies on the segment `AB` exactly when `0 ≤ t ≤ 1`, and then
`AP = t · AB`.

In Lean: the line `AB` is Mathlib's `line[ℝ, A, B]`, the affine span of `A` and `B`, and the
segment is Mathlib's `segment ℝ A B`. "One for each number `t`" says that `t ↦ (1 - t) a + t b`
is injective. -/
@[book "prop:coord-segment"]
theorem coord_segment_line {A B : R2} (hAB : A ≠ B) :
    (line[ℝ, A, B] : Set R2) = {P | ∃ t : ℝ, P = (1 - t) • A + t • B} ∧
      Function.Injective (fun t : ℝ => (1 - t) • A + t • B) ∧
      (∀ t : ℝ, (1 - t) • A + t • B ∈ segment ℝ A B ↔ 0 ≤ t ∧ t ≤ 1) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → dist A ((1 - t) • A + t • B) = t * dist A B := by
  have hinj : Function.Injective (fun t : ℝ => (1 - t) • A + t • B) := by
    intro t t' h
    have h' : t • (B - A) = t' • (B - A) := by
      simp only at h
      linear_combination (norm := module) h
    exact smul_left_injective ℝ (sub_ne_zero.mpr hAB.symm) h'
  refine ⟨?_, hinj, fun t => ⟨fun h => ?_, fun ⟨h0, h1⟩ => ?_⟩,
    fun t ht0 _ => coord_segment A B t ht0⟩
  · ext P
    simp only [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq,
      AffineMap.lineMap_apply_module, Set.mem_ofPred_eq]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩
  · rw [coord_segment_eq] at h
    obtain ⟨s, hs0, hs1, hs⟩ := h
    have : t = s := hinj hs
    exact ⟨this ▸ hs0, this ▸ hs1⟩
  · rw [coord_segment_eq]
    exact ⟨t, h0, h1, rfl⟩

/-- The point that divides `AB` in the ratio `m : n` is
`(n a + m b) / (m + n)`. -/
@[book "thm:coord-section"]
theorem section_formula (A B P : R2) {m n : ℝ} (hmn : m + n ≠ 0)
    (hP : P - A = (m / (m + n)) • (B - A)) : P = (m + n)⁻¹ • (n • A + m • B) := by
  have : P = A + (m / (m + n)) • (B - A) := by rw [← hP]; abel
  rw [this]
  have h : (1 : ℝ) = (m + n)⁻¹ * (m + n) := (inv_mul_cancel₀ hmn).symm
  calc A + (m / (m + n)) • (B - A) = ((m + n)⁻¹ * (m + n)) • A + (m / (m + n)) • (B - A) := by
        rw [← h, one_smul]
    _ = (m + n)⁻¹ • (n • A + m • B) := by
        rw [div_eq_mul_inv]; module

end Math3.S23
