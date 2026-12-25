/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.CrossProduct
import Math3.S23.Ch04Lines

/-!
# S23 Chapter 5: Vectors in space

Space with coordinates is `EuclideanSpace ℝ (Fin 3)`. Lines in space are the lines of
Chapter 4, which hold in any real inner product space, and the distance to a plane is
`distance_to_level_set` of Chapter 4.

Each statement of the book has the attribute `@[book "<label>"]` with its label.
-/

namespace Math3.S23

open InnerProductSpace

/-- Space with coordinates. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Three axes `e₁`, `e₂`, `e₃` form a right-handed system when the quarter turn from `e₁` to
`e₂` is counterclockwise seen from the tip of `e₃`. In numbers: `e₃` is on the side of the plane
of `e₁` and `e₂` to which `e₁ × e₂` points, that is `(e₁ × e₂) · e₃ > 0`. -/
@[book "def:right-handed-system"]
def RightHanded (e₁ e₂ e₃ : Fin 3 → ℝ) : Prop := 0 < crossProduct e₁ e₂ ⬝ᵥ e₃

/-- The axes `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` form a right-handed system, and the cross
product of the first two is the third. -/
theorem right_handed :
    RightHanded ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] ∧
      crossProduct ![(1 : ℝ), 0, 0] ![0, 1, 0] = ![0, 0, 1] := by
  have h : crossProduct ![(1 : ℝ), 0, 0] ![0, 1, 0] = ![0, 0, 1] := by
    rw [cross_apply]
    simp
  refine ⟨?_, h⟩
  rw [RightHanded, h]
  simp [dotProduct, Fin.sum_univ_three]

/-- `‖(x, y, z)‖ = √(x² + y² + z²)`. -/
@[book "thm:space-length"]
theorem space_length (v : R3) : ‖v‖ = √(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]

/-- `cos θ = u · v / (‖u‖ ‖v‖)`, and `u ⟂ v` exactly when `u · v = 0`. -/
@[book "prop:space-angle"]
theorem space_angle (u v : R3) :
    Real.cos (InnerProductGeometry.angle u v) = ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) ∧
      (⟪u, v⟫_ℝ = 0 ↔ InnerProductGeometry.angle u v = Real.pi / 2) :=
  ⟨InnerProductGeometry.cos_angle u v,
    InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two u v⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two lines are skew when their directions are not parallel and they
have no common point. -/
@[book "def:skew-lines"]
def Skew (a d b e : E) : Prop := (∀ k : ℝ, e ≠ k • d) ∧ Disjoint (line a d) (line b e)

/-- Two lines in space meet in exactly one point, or are parallel
(the same line or apart), or are skew; and lines that meet in one point have directions
that are not parallel. -/
@[book "thm:space-two-lines"]
theorem space_two_lines {a b d e : E} (hd : d ≠ 0) (he : e ≠ 0) :
    ((∃! r, r ∈ line a d ∧ r ∈ line b e) ∨
      ((∃ k : ℝ, e = k • d) ∧ (line a d = line b e ∨ Disjoint (line a d) (line b e))) ∨
      Skew a d b e) ∧
    ((∃! r, r ∈ line a d ∧ r ∈ line b e) → ∀ k : ℝ, e ≠ k • d) := by
  have one_point_not_parallel : (∃! r, r ∈ line a d ∧ r ∈ line b e) → ∀ k : ℝ, e ≠ k • d := by
    rintro ⟨r, ⟨hra, hrb⟩, huniq⟩ k rfl
    have hk : k ≠ 0 := by rintro rfl; simp at he
    obtain ⟨t, rfl⟩ := hra
    have h2 : a + (t + 1) • d ∈ line a d ∧ a + (t + 1) • d ∈ line b (k • d) := by
      refine ⟨⟨t + 1, rfl⟩, ?_⟩
      obtain ⟨s, hs⟩ := hrb
      exact ⟨s + 1 / k, by rw [add_smul, one_smul, ← add_assoc, hs, add_smul,
        smul_smul (1 / k) k d, one_div, inv_mul_cancel₀ hk, one_smul, add_assoc]⟩
    have := huniq _ h2
    rw [add_right_inj, (smul_left_injective ℝ hd).eq_iff] at this
    linarith
  refine ⟨?_, one_point_not_parallel⟩
  by_cases hpar : ∃ k : ℝ, e = k • d
  · exact Or.inr (Or.inl ⟨hpar, parallel_lines_same_or_apart hd he hpar⟩)
  · simp only [not_exists] at hpar
    by_cases hmeet : ∃ r, r ∈ line a d ∧ r ∈ line b e
    · left
      obtain ⟨r, hr⟩ := hmeet
      refine ⟨r, hr, fun r' hr' => ?_⟩
      by_contra hne
      obtain ⟨⟨t, rfl⟩, ⟨s, hs⟩⟩ := hr
      obtain ⟨⟨t', rfl⟩, ⟨s', hs'⟩⟩ := hr'
      have ht : t' - t ≠ 0 := by
        intro h; apply hne; rw [sub_eq_zero.mp h]
      have key : (t' - t) • d = (s' - s) • e := by
        rw [sub_smul, sub_smul]
        calc t' • d - t • d = (a + t' • d) - (a + t • d) := by abel
          _ = (b + s' • e) - (b + s • e) := by rw [hs, hs']
          _ = s' • e - s • e := by abel
      have hss : s' - s ≠ 0 := by
        intro h
        rw [h, zero_smul] at key
        exact ht ((smul_eq_zero.mp key).resolve_right hd)
      apply hpar ((t' - t) / (s' - s))
      rw [div_eq_inv_mul, ← smul_smul, key, smul_smul, inv_mul_cancel₀ hss, one_smul]
    · right; right
      refine ⟨hpar, Set.disjoint_left.mpr fun r hra hrb => hmeet ⟨r, hra, hrb⟩⟩

/-- A point `p` lies on the plane through `a` with the normal
vector `n` exactly when `n · (p - a) = 0`, that is `n · p = c` with `c = n · a`. -/
theorem space_plane_equation (n a p : E) :
    ⟪n, p - a⟫_ℝ = 0 ↔ ⟪n, p⟫_ℝ = ⟪n, a⟫_ℝ := by
  rw [inner_sub_right, sub_eq_zero]

/-- **Proposition (Equation of a plane).** Let `A` be a point and `n = (n₁, n₂, n₃)` a nonzero
vector. A point `P` lies on the plane through `A` with the normal vector `n` if and only if
`n · (p - a) = 0`. With `p = (x, y, z)` and `c = n · a`, this is the equation
`n₁ x + n₂ y + n₃ z = c`. Conversely, for each nonzero `n` and each number `c`, the points with
`n₁ x + n₂ y + n₃ z = c` form a plane with the normal vector `n`.

In Lean: as in the book, the plane through `a` with the normal `n` is the set of the points `p`
with `n · (p - a) = 0`. -/
@[book "prop:space-plane-equation"]
theorem space_plane_equation_iff {n : R3} (hn : n ≠ 0) :
    (∀ a p : R3, ⟪n, p - a⟫_ℝ = 0 ↔ n 0 * p 0 + n 1 * p 1 + n 2 * p 2 = ⟪n, a⟫_ℝ) ∧
      ∀ c : ℝ, ∃ a : R3,
        {p : R3 | n 0 * p 0 + n 1 * p 1 + n 2 * p 2 = c} = {p | ⟪n, p - a⟫_ℝ = 0} := by
  have hdot : ∀ p : R3, ⟪n, p⟫_ℝ = n 0 * p 0 + n 1 * p 1 + n 2 * p 2 := by
    intro p
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    ring
  have hcomp : ∀ a p : R3, ⟪n, p - a⟫_ℝ = 0 ↔ n 0 * p 0 + n 1 * p 1 + n 2 * p 2 = ⟪n, a⟫_ℝ := by
    intro a p
    rw [space_plane_equation, hdot]
  have hnn : ⟪n, n⟫_ℝ ≠ 0 := fun h => hn (inner_self_eq_zero.mp h)
  refine ⟨hcomp, fun c => ⟨(c / ⟪n, n⟫_ℝ) • n, ?_⟩⟩
  ext p
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hcomp, real_inner_smul_right, div_mul_cancel₀ c hnn]

/-- The distance from `p` to the plane `n · x = c`, `n ≠ 0`, is
`|n · p - c| / ‖n‖`. -/
@[book "thm:space-distance-plane"]
theorem space_distance_plane (p : R3) {n : R3} (hn : n ≠ 0) (c : ℝ) :
    Metric.infDist p {x | ⟪n, x⟫_ℝ = c} = |⟪n, p⟫_ℝ - c| / ‖n‖ :=
  distance_to_level_set p hn c

end Math3.S23
