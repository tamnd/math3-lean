/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Math3.S23.Ch02Coordinates

/-!
# S23 Chapter 3: The dot product and the angle between two vectors

The dot product of the book is the inner product `⟪u, v⟫_ℝ` of `EuclideanSpace ℝ (Fin 2)`,
and the angle between two vectors is `InnerProductGeometry.angle`.

Each statement of the book has the attribute `@[book "<label>"]` with its label.
-/

namespace Math3.S23

open InnerProductGeometry InnerProductSpace

/-- The dot product in components, `u · v = u₁ v₁ + u₂ v₂`. -/
@[book "def:dot-coordinates"]
def dot (u v : R2) : ℝ := u 0 * v 0 + u 1 * v 1

/-- The dot product in components is the inner product `⟪u, v⟫_ℝ` of Mathlib. -/
theorem dot_eq_inner (u v : R2) : dot u v = ⟪u, v⟫_ℝ := by
  simp [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

/-- `⟪u, v⟫_ℝ = u₁ v₁ + u₂ v₂`. -/
theorem dot_coordinates (u v : R2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [← dot_eq_inner, dot]

/-- `v · v = ‖v‖²`. -/
@[book "prop:dot-self"]
theorem dot_self (v : R2) : ⟪v, v⟫_ℝ = ‖v‖ ^ 2 :=
  real_inner_self_eq_norm_sq v

/-- The dot product is symmetric, adds, takes out numbers, and
`v · v > 0` for `v ≠ 0`. -/
@[book "prop:dot-rules"]
theorem dot_rules (u v w : R2) (t : ℝ) :
    ⟪u, v⟫_ℝ = ⟪v, u⟫_ℝ ∧ ⟪u, v + w⟫_ℝ = ⟪u, v⟫_ℝ + ⟪u, w⟫_ℝ ∧
      ⟪t • u, v⟫_ℝ = t * ⟪u, v⟫_ℝ ∧ ⟪u, t • v⟫_ℝ = t * ⟪u, v⟫_ℝ ∧
      0 ≤ ⟪v, v⟫_ℝ ∧ (⟪v, v⟫_ℝ = 0 ↔ v = 0) :=
  ⟨real_inner_comm v u, inner_add_right u v w, real_inner_smul_left u v t,
    real_inner_smul_right u v t, real_inner_self_nonneg, inner_self_eq_zero⟩

/-- `u · v = ‖u‖ ‖v‖ cos θ`, with `θ` the angle between `u` and `v`. -/
@[book "thm:dot-cosine"]
theorem dot_cosine (u v : R2) : ⟪u, v⟫_ℝ = ‖u‖ * ‖v‖ * Real.cos (angle u v) := by
  rw [← cos_angle_mul_norm_mul_norm]; ring

/-- Two vectors meet at a right angle exactly when their dot
product is `0`. -/
@[book "cor:dot-perpendicular"]
theorem dot_perpendicular (u v : R2) : ⟪u, v⟫_ℝ = 0 ↔ angle u v = Real.pi / 2 :=
  inner_eq_zero_iff_angle_eq_pi_div_two u v

/-- If `O` is the midpoint of `AB` and `OP = OA`, then `PA · PB = 0`, so
the angle `APB` is a right angle. -/
@[book "thm:dot-thales"]
theorem dot_thales (A B P O : R2) (hO : O = (1 / 2 : ℝ) • (A + B))
    (hP : ‖P - O‖ = ‖A - O‖) : ⟪A - P, B - P⟫_ℝ = 0 := by
  have hB : B - O = -(A - O) := by rw [hO]; module
  have hA : A - P = (A - O) - (P - O) := by abel
  have hB' : B - P = -(A - O) - (P - O) := by rw [← hB]; abel
  rw [hA, hB']
  generalize A - O = u at hP ⊢
  generalize P - O = w at hP ⊢
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_right, inner_neg_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hP, real_inner_comm u w]
  ring

/-- The projection of `u` onto `v`. -/
@[book "def:dot-projection"]
noncomputable def proj (v u : R2) : R2 := (⟪u, v⟫_ℝ / ⟪v, v⟫_ℝ) • v

/-- `u - proj_v u` is perpendicular to `v`, and the projection is the
only multiple of `v` with this property. -/
@[book "thm:dot-projection"]
theorem dot_projection {v : R2} (hv : v ≠ 0) (u : R2) :
    ⟪u - proj v u, v⟫_ℝ = 0 ∧ ∀ t : ℝ, ⟪u - t • v, v⟫_ℝ = 0 → t • v = proj v u := by
  have hvv : ⟪v, v⟫_ℝ ≠ 0 := fun h => hv (inner_self_eq_zero.mp h)
  refine ⟨?_, fun t ht => ?_⟩
  · rw [proj, inner_sub_left, real_inner_smul_left]; field_simp; ring
  · rw [inner_sub_left, real_inner_smul_left, sub_eq_zero] at ht
    rw [proj, ht]; field_simp

end Math3.S23
