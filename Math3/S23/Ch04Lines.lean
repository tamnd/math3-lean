/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Math3.S23.Ch03DotProduct

/-!
# S23 Chapter 4: Lines in vector form

A line is given by a point `a` and a nonzero direction vector `d` as the set of the points
`a + t • d`. Most statements hold in any real inner product space, so they serve Chapter 5
(space) as well; the statements special to the plane use `R2` from Chapter 2.

Each statement of the book has the attribute `@[book "<label>"]` with its label.
-/

namespace Math3.S23

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The line through `a` along `d`, the points `a + t d`. -/
@[book "def:line-vector-equation"]
def line (a d : E) : Set E := {r | ∃ t : ℝ, r = a + t • d}

/-- The line `a + t (b - a)` passes through `a` at `t = 0`, through
`b` at `t = 1`, and through the midpoint at `t = 1/2`. -/
theorem line_two_points (a b : E) :
    a ∈ line a (b - a) ∧ b ∈ line a (b - a) ∧ (1 / 2 : ℝ) • (a + b) ∈ line a (b - a) :=
  ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨1 / 2, by module⟩⟩

/-- **Proposition (Line through two points).** Let `A` and `B` be different points with position
vectors `a` and `b`. The line `AB` has the vector equation `r = a + t (b - a)`. The value `t = 0`
gives `A`, the value `t = 1` gives `B`, and the values `0 ≤ t ≤ 1` give the points of the segment
`AB`. The value `t = 1/2` gives the midpoint of `AB`.

In Lean: the line is `line a (b - a)`, the segment is Mathlib's `segment ℝ a b`, and the midpoint
is Mathlib's `midpoint ℝ a b`. The statement holds for `a = b` too. -/
@[book "prop:line-two-points"]
theorem line_two_points_segment (a b : E) :
    a ∈ line a (b - a) ∧ b ∈ line a (b - a) ∧ a + (0 : ℝ) • (b - a) = a ∧
      a + (1 : ℝ) • (b - a) = b ∧
      segment ℝ a b = (fun t : ℝ => a + t • (b - a)) '' Set.Icc 0 1 ∧
      a + (1 / 2 : ℝ) • (b - a) = midpoint ℝ a b := by
  refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, by simp, by simp, segment_eq_image' ℝ a b, ?_⟩
  rw [midpoint_eq_smul_add]
  simp only [invOf_eq_inv]
  module

/-- For nonzero `d` and `e`, the lines `a + t d` and `b + s e` are
equal exactly when `e` is a multiple of `d` and `b` lies on the first line. -/
@[book "prop:line-same-line"]
theorem line_same_line {a b d e : E} (_hd : d ≠ 0) (he : e ≠ 0) :
    line a d = line b e ↔ (∃ k : ℝ, e = k • d) ∧ b ∈ line a d := by
  constructor
  · intro h
    have hb : b ∈ line a d := h ▸ ⟨0, by simp⟩
    have hbe : b + e ∈ line a d := h ▸ ⟨1, by simp⟩
    obtain ⟨t, ht⟩ := hb
    obtain ⟨s, hs⟩ := hbe
    refine ⟨⟨s - t, ?_⟩, ⟨t, ht⟩⟩
    have he' : e = (a + s • d) - b := by rw [← hs]; abel
    rw [he', ht, sub_smul]; abel
  · rintro ⟨⟨k, rfl⟩, ⟨t, rfl⟩⟩
    have hk : k ≠ 0 := by rintro rfl; simp at he
    ext r
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(u - t) / k, by rw [smul_smul, div_mul_cancel₀ _ hk, sub_smul]; abel⟩
    · rintro ⟨u, rfl⟩
      exact ⟨t + u * k, by rw [add_smul, smul_smul, add_assoc]⟩

/-- A point `p` lies on the line through `a` with the normal
vector `n = (n₁, n₂) ≠ 0` exactly when `n · (p - a) = 0`. The line runs along `(-n₂, n₁)`. -/
theorem line_normal_equation {n : R2} (hn : n ≠ 0) (a p : R2) :
    p ∈ line a (!₂[-n 1, n 0]) ↔ ⟪n, p - a⟫_ℝ = 0 := by
  rw [dot_coordinates]
  have hn' : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
    by_contra h
    simp only [not_or, ne_eq, not_not] at h
    exact hn ((coord_equal n 0).mpr ⟨by simp [h.1], by simp [h.2]⟩)
  constructor
  · rintro ⟨t, rfl⟩
    simp; ring
  · intro h
    simp only [PiLp.sub_apply] at h
    rcases hn' with h0 | h1
    · refine ⟨(p 1 - a 1) / n 0, (coord_equal _ _).mpr ⟨?_, ?_⟩⟩
      · simp; field_simp; linarith
      · simp; field_simp; ring
    · refine ⟨-(p 0 - a 0) / n 1, (coord_equal _ _).mpr ⟨?_, ?_⟩⟩
      · simp; field_simp; ring
      · simp; field_simp; linarith

/-- **Proposition (Normal equation of a line).** Let `ℓ` be the line through the point `A` with a
normal vector `n = (n₁, n₂)`. A point `P` lies on `ℓ` if and only if `n · (p - a) = 0`. In
components, with `p = (x, y)` and `c = n · a`, this is the equation `n₁ x + n₂ y = c`.
Conversely, for each nonzero vector `n` and each number `c`, the points `(x, y)` with
`n₁ x + n₂ y = c` form a line with the normal vector `n`.

In Lean: the line through `a` with the normal `n ≠ 0` is `line a (-n₂, n₁)`, and its direction
`(-n₂, n₁)` is at right angles to `n`. -/
@[book "prop:line-normal-equation"]
theorem line_normal_equation_iff {n : R2} (hn : n ≠ 0) :
    ⟪n, !₂[-n 1, n 0]⟫_ℝ = 0 ∧
      (∀ a p : R2, p ∈ line a (!₂[-n 1, n 0]) ↔ ⟪n, p - a⟫_ℝ = 0) ∧
      (∀ a p : R2, ⟪n, p - a⟫_ℝ = 0 ↔ n 0 * p 0 + n 1 * p 1 = ⟪n, a⟫_ℝ) ∧
      ∀ c : ℝ, ∃ a : R2, {p : R2 | n 0 * p 0 + n 1 * p 1 = c} = line a (!₂[-n 1, n 0]) := by
  have hcomp : ∀ a p : R2, ⟪n, p - a⟫_ℝ = 0 ↔ n 0 * p 0 + n 1 * p 1 = ⟪n, a⟫_ℝ := by
    intro a p
    rw [inner_sub_right, sub_eq_zero, dot_coordinates n p]
  have hnn : ⟪n, n⟫_ℝ ≠ 0 := fun h => hn (inner_self_eq_zero.mp h)
  refine ⟨by rw [dot_coordinates]; simp; ring, line_normal_equation hn, hcomp, fun c => ?_⟩
  refine ⟨(c / ⟪n, n⟫_ℝ) • n, ?_⟩
  ext p
  rw [Set.mem_ofPred_eq, line_normal_equation hn, hcomp, real_inner_smul_right,
    div_mul_cancel₀ c hnn]

/-- The angle `θ` between two lines with directions `d` and `e` has
`cos θ = |d · e| / (‖d‖ ‖e‖)`, the absolute value of the cosine of the angle between `d` and
`e`; the lines are perpendicular exactly when `d · e = 0`. -/
@[book "prop:line-angle"]
theorem line_angle {d e : E} (hd : d ≠ 0) (he : e ≠ 0) :
    |⟪d, e⟫_ℝ| / (‖d‖ * ‖e‖) = |Real.cos (InnerProductGeometry.angle d e)| ∧
      (⟪d, e⟫_ℝ = 0 ↔ InnerProductGeometry.angle d e = Real.pi / 2) := by
  refine ⟨?_, InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two d e⟩
  rw [InnerProductGeometry.cos_angle, abs_div,
    abs_of_pos (mul_pos (norm_pos_iff.mpr hd) (norm_pos_iff.mpr he))]

/-- In the plane, lines with directions that are not parallel meet in exactly one point. -/
theorem lines_meet_plane (a b : R2) {d e : R2} (hd : d ≠ 0)
    (hnp : ∀ k : ℝ, e ≠ k • d) : ∃! r, r ∈ line a d ∧ r ∈ line b e := by
  have hdet : d 0 * e 1 - d 1 * e 0 ≠ 0 := by
    intro h
    have he : e ≠ 0 := by rintro rfl; exact hnp 0 (by simp)
    exact (fun ⟨k, hk⟩ => hnp k hk) ((coord_parallel hd he).mpr h)
  -- solve a + t d = b + s e by Cramer's rule
  set D := d 0 * e 1 - d 1 * e 0
  set t := ((b 0 - a 0) * e 1 - (b 1 - a 1) * e 0) / D
  set s := ((b 0 - a 0) * d 1 - (b 1 - a 1) * d 0) / D
  have ht : t * D = (b 0 - a 0) * e 1 - (b 1 - a 1) * e 0 := div_mul_cancel₀ _ hdet
  have hs : s * D = (b 0 - a 0) * d 1 - (b 1 - a 1) * d 0 := div_mul_cancel₀ _ hdet
  have key : a + t • d = b + s • e := by
    rw [coord_equal]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> apply mul_right_cancel₀ hdet <;> simp only [D] at ht hs ⊢
    · linear_combination d 0 * ht - e 0 * hs
    · linear_combination d 1 * ht - e 1 * hs
  refine ⟨a + t • d, ⟨⟨t, rfl⟩, ⟨s, key⟩⟩, ?_⟩
  rintro r ⟨⟨t', rfl⟩, ⟨s', hs'⟩⟩
  rw [coord_equal] at hs' ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hs' ⊢
  have ht' : t' = t := by
    apply mul_right_cancel₀ hdet
    simp only [D] at ht ⊢
    linear_combination e 1 * hs'.1 - e 0 * hs'.2 - ht
  subst ht'
  exact ⟨rfl, rfl⟩

/-- Part of `thm:lines-meet-plane`: lines with parallel directions are the same line or have no
common point. -/
theorem parallel_lines_same_or_apart {a b d e : E} (hd : d ≠ 0) (he : e ≠ 0)
    (hpar : ∃ k : ℝ, e = k • d) :
    line a d = line b e ∨ Disjoint (line a d) (line b e) := by
  by_cases h : b ∈ line a d
  · exact Or.inl ((line_same_line hd he).mpr ⟨hpar, h⟩)
  · right
    rw [Set.disjoint_left]
    rintro r ⟨t, rfl⟩ ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := hpar
    exact h ⟨t - s * k, by rw [sub_smul, ← smul_smul, ← add_sub_assoc, hs]; abel⟩

/-- **Theorem (Two lines in the plane).** Let `ℓ` be the line `r = a + t d` and `m` the line
`r = b + s e` in the plane.

(a) If `d` and `e` are not parallel, the lines meet in exactly one point.

(b) If `d` and `e` are parallel, the lines are the same line or they have no common point.

In Lean: the directions `d` and `e` are nonzero, and `e` is parallel to `d` when `e = k d` for a
number `k`. Part (a) is `lines_meet_plane` and part (b) is `parallel_lines_same_or_apart`. -/
@[book "thm:lines-meet-plane"]
theorem two_lines_plane (a b : R2) {d e : R2} (hd : d ≠ 0) (he : e ≠ 0) :
    ((∀ k : ℝ, e ≠ k • d) → ∃! r, r ∈ line a d ∧ r ∈ line b e) ∧
      ((∃ k : ℝ, e = k • d) → line a d = line b e ∨ Disjoint (line a d) (line b e)) :=
  ⟨lines_meet_plane a b hd, parallel_lines_same_or_apart hd he⟩

/-- The foot `F = a + t₀ d` with `t₀ = d · (p - a) / (d · d)` makes `FP`
perpendicular to `d`, and every other point of the line is farther from `P`. -/
@[book "prop:line-foot"]
theorem line_foot (a p : E) {d : E} (hd : d ≠ 0) :
    let t₀ := ⟪d, p - a⟫_ℝ / ⟪d, d⟫_ℝ
    ⟪p - (a + t₀ • d), d⟫_ℝ = 0 ∧
      ∀ t : ℝ, t ≠ t₀ → dist p (a + t₀ • d) < dist p (a + t • d) := by
  intro t₀
  have hdd : ⟪d, d⟫_ℝ ≠ 0 := fun h => hd (inner_self_eq_zero.mp h)
  have hperp : ⟪p - (a + t₀ • d), d⟫_ℝ = 0 := by
    rw [show p - (a + t₀ • d) = (p - a) - t₀ • d by abel, inner_sub_left, real_inner_smul_left,
      real_inner_comm d (p - a)]
    simp only [t₀]; field_simp; ring
  refine ⟨hperp, fun t ht => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsplit : p - (a + t • d) = (p - (a + t₀ • d)) + (t₀ - t) • d := by
    rw [sub_smul]; abel
  have hpos : 0 < ‖(t₀ - t) • d‖ :=
    norm_pos_iff.mpr (smul_ne_zero (sub_ne_zero.mpr (Ne.symm ht)) hd)
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [hsplit, norm_add_sq_real, real_inner_smul_right, hperp]
  nlinarith [sq_nonneg ‖p - (a + t₀ • d)‖]

/-- The distance from `p` to the set `n · x = c`, for `n ≠ 0`, is `|n · p - c| / ‖n‖`. In the
plane this set is a line, in space a plane. -/
theorem distance_to_level_set (p : E) {n : E} (hn : n ≠ 0) (c : ℝ) :
    Metric.infDist p {x | ⟪n, x⟫_ℝ = c} = |⟪n, p⟫_ℝ - c| / ‖n‖ := by
  have hn0 : 0 < ‖n‖ := norm_pos_iff.mpr hn
  have hnn : ⟪n, n⟫_ℝ = ‖n‖ ^ 2 := real_inner_self_eq_norm_sq n
  set k := (⟪n, p⟫_ℝ - c) / ‖n‖ ^ 2
  set f := p - k • n
  have hf : f ∈ {x | ⟪n, x⟫_ℝ = c} := by
    change ⟪n, p - k • n⟫_ℝ = c
    rw [inner_sub_right, real_inner_smul_right, hnn]
    simp only [k]; field_simp; ring
  apply le_antisymm
  · calc Metric.infDist p {x | ⟪n, x⟫_ℝ = c} ≤ dist p f := Metric.infDist_le_dist_of_mem hf
      _ = |⟪n, p⟫_ℝ - c| / ‖n‖ := by
        rw [dist_eq_norm, show p - f = k • n by simp [f], norm_smul, Real.norm_eq_abs]
        simp only [k]; rw [abs_div, abs_of_pos (pow_pos hn0 2)]; field_simp
  · apply (Metric.le_infDist ⟨f, hf⟩).mpr
    intro x hx
    rw [div_le_iff₀ hn0, dist_eq_norm]
    have : ⟪n, p⟫_ℝ - c = ⟪n, p - x⟫_ℝ := by
      rw [inner_sub_right, show ⟪n, x⟫_ℝ = c from hx]
    rw [this, mul_comm]
    exact abs_real_inner_le_norm n (p - x)

/-- The distance from the point `p` to the line `n · x = c` in the plane, for `n ≠ 0`, is
`|n · p - c| / ‖n‖`. -/
@[book "thm:distance-point-line"]
theorem distance_point_line (p : R2) {n : R2} (hn : n ≠ 0) (c : ℝ) :
    Metric.infDist p {x | ⟪n, x⟫_ℝ = c} = |⟪n, p⟫_ℝ - c| / ‖n‖ :=
  distance_to_level_set p hn c

end Math3.S23
