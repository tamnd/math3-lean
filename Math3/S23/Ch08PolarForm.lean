/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Math3.Core

/-!
# S23 Chapter 8: The polar form

The polar form `r(cos α + i sin α)` of the book is `r * (cos α + sin α * I)` with `cos` and `sin`
the complex functions at a real `α`. The principal argument is `Complex.arg`, with values in
`(-π, π]`.

Each statement of the book has the attribute `@[book "<label>"]` with its label.
-/

namespace Math3.S23

open Complex
open scoped Real

/-- For `z = a + bi ≠ 0`, a real number `θ` is an argument of `z` when `cos θ = a / |z|` and
`sin θ = b / |z|`. -/
@[book "def:polar-argument"]
def IsArgument (z : ℂ) (θ : ℝ) : Prop :=
  Real.cos θ = z.re / ‖z‖ ∧ Real.sin θ = z.im / ‖z‖

/-- If `θ` is an argument of `z`, then `z = |z|(cos θ + i sin θ)`. -/
theorem eq_of_isArgument {z : ℂ} {θ : ℝ} (h : IsArgument z θ) (hz : z ≠ 0) :
    (‖z‖ * (cos θ + sin θ * I) : ℂ) = z := by
  have hn : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [← ofReal_cos, ← ofReal_sin, h.1, h.2]
  apply Complex.ext <;> simp <;> field_simp

/-- The principal argument `arg z` of `z ≠ 0` is the argument `θ` of `z` with `-π < θ ≤ π`. -/
@[book "def:polar-principal-argument"]
noncomputable def principalArg (z : ℂ) : ℝ := arg z

/-- The principal argument is `Complex.arg` of Mathlib: it is an argument of `z`, it lies in
`(-π, π]`, and it is the only argument of `z` there. -/
theorem polar_arg_range {z : ℂ} (hz : z ≠ 0) :
    principalArg z = arg z ∧ IsArgument z (principalArg z) ∧
      (-π < principalArg z ∧ principalArg z ≤ π) ∧
      ∀ θ : ℝ, IsArgument z θ → -π < θ → θ ≤ π → θ = principalArg z := by
  refine ⟨rfl, ⟨cos_arg hz, sin_arg z⟩, ⟨neg_pi_lt_arg z, arg_le_pi z⟩, fun θ h h1 h2 => ?_⟩
  have e := eq_of_isArgument h hz
  rw [principalArg, ← e, arg_real_mul _ (norm_pos_iff.mpr hz), arg_cos_add_sin_mul_I ⟨h1, h2⟩]

/-- The polar form `r(cos θ + i sin θ)`. -/
@[book "def:polar-form"]
noncomputable def polar (r θ : ℝ) : ℂ := r * (cos θ + sin θ * I)

/-- Each complex number is `|z|(cos θ + i sin θ)` with `θ = arg z`. -/
theorem polar_form (z : ℂ) : polar ‖z‖ (arg z) = z :=
  norm_mul_cos_add_sin_mul_I z

/-- The principal argument from the arctangent: for `z = a + bi ≠ 0`, `arg z` is `arctan (b/a)`
for `a > 0`, `arctan (b/a) + π` for `a < 0 ≤ b`, `arctan (b/a) - π` for `a < 0` and `b < 0`,
`π/2` for `a = 0 < b`, and `-π/2` for `a = 0 > b`. -/
@[book "prop:polar-arg-formula"]
theorem polar_arg_formula (z : ℂ) :
    (0 < z.re → arg z = Real.arctan (z.im / z.re)) ∧
      (z.re < 0 → 0 ≤ z.im → arg z = Real.arctan (z.im / z.re) + π) ∧
      (z.re < 0 → z.im < 0 → arg z = Real.arctan (z.im / z.re) - π) ∧
      (z.re = 0 → 0 < z.im → arg z = π / 2) ∧
      (z.re = 0 → z.im < 0 → arg z = -(π / 2)) := by
  have ht := tan_arg z
  refine ⟨fun ha => ?_, fun ha hb0 => ?_, fun ha hb0 => ?_, fun ha hb0 => ?_, fun ha hb0 => ?_⟩
  · rw [← ht, Real.arctan_tan (neg_pi_div_two_lt_arg_iff.mpr (Or.inl ha))
      (arg_lt_pi_div_two_iff.mpr (Or.inl ha))]
  · have h1 : π / 2 < arg z := not_le.mp fun h =>
      (arg_le_pi_div_two_iff.mp h).elim (fun h => absurd h (not_le.mpr ha))
        (fun h => absurd h (not_lt.mpr hb0))
    have h2 := arg_le_pi z
    rw [← ht, ← Real.tan_sub_pi, Real.arctan_tan (x := arg z - π) (by linarith) (by linarith)]
    ring
  · have h1 : arg z < -(π / 2) := not_le.mp fun h =>
      (neg_pi_div_two_le_arg_iff.mp h).elim (fun h => absurd h (not_le.mpr ha))
        (fun h => absurd h (not_le.mpr hb0))
    have h2 := neg_pi_lt_arg z
    rw [← ht, ← Real.tan_add_pi, Real.arctan_tan (x := arg z + π) (by linarith) (by linarith)]
    ring
  · have e : z = (z.im : ℂ) * I := by apply Complex.ext <;> simp [ha]
    rw [e, arg_real_mul _ hb0, arg_I]
  · have e : z = ((-z.im : ℝ) : ℂ) * (-I) := by apply Complex.ext <;> simp [ha]
    rw [e, arg_real_mul _ (by linarith), arg_neg_I]

/-- Two angles give the same point of the unit circle exactly when they differ by a whole
number of turns. -/
theorem polar_exp_eq_iff (α β : ℝ) :
    exp (α * I) = exp (β * I) ↔ ∃ k : ℤ, α - β = 2 * π * k := by
  rw [exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : (α : ℂ) - β = 2 * π * k := by
      linear_combination (-I) * hk + ((α : ℂ) - β - 2 * π * k) * I_sq
    exact_mod_cast h2
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : (α : ℂ) - β = 2 * π * k := by exact_mod_cast hk
    linear_combination I * h2

/-- For `r, s > 0`, `r(cos α + i sin α) = s(cos β + i sin β)` exactly when
`r = s` and `α - β = 2πk` for an integer `k`. -/
@[book "prop:polar-equal"]
theorem polar_equal {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (α β : ℝ) :
    r * (cos α + sin α * I) = s * (cos β + sin β * I) ↔
      r = s ∧ ∃ k : ℤ, α - β = 2 * π * k := by
  rw [← exp_mul_I, ← exp_mul_I, ← polar_exp_eq_iff]
  constructor
  · intro h
    have hrs : r = s := by
      have := congrArg norm h
      simpa [norm_exp_ofReal_mul_I, abs_of_pos hr, abs_of_pos hs] using this
    subst hrs
    exact ⟨rfl, mul_left_cancel₀ (ofReal_ne_zero.mpr hr.ne') h⟩
  · rintro ⟨rfl, h⟩
    rw [h]

/-- `r(cos α + i sin α) · s(cos β + i sin β) = rs(cos(α + β) + i sin(α + β))`. -/
@[book "thm:polar-product"]
theorem polar_product (r s α β : ℝ) :
    (r * (cos α + sin α * I)) * (s * (cos β + sin β * I)) =
      (r * s) * (cos (α + β) + sin (α + β) * I) := by
  rw [← exp_mul_I, ← exp_mul_I, ← exp_mul_I, add_mul, exp_add]
  ring

/-- `|zw| = |z| |w|`, and `arg z + arg w` is an argument of `zw`, as an
angle up to whole turns. -/
@[book "cor:polar-mod-arg"]
theorem polar_mod_arg {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z * w‖ = ‖z‖ * ‖w‖ ∧ (arg (z * w) : Real.Angle) = arg z + arg w :=
  ⟨norm_mul z w, arg_mul_coe_angle hz hw⟩

/-- `z / w = (r / s)(cos(α - β) + i sin(α - β))`. -/
@[book "prop:polar-quotient"]
theorem polar_quotient (r s α β : ℝ) (hs : s ≠ 0) :
    (r * (cos α + sin α * I)) / (s * (cos β + sin β * I)) =
      (r / s) * (cos (α - β) + sin (α - β) * I) := by
  rw [← exp_mul_I, ← exp_mul_I, ← exp_mul_I, sub_mul, exp_sub]
  have h1 := exp_ne_zero (β * I)
  have h2 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
  field_simp

/-- The turn about `c` through `α` keeps the distance to `c`. -/
theorem polar_rotate_about (c z : ℂ) (α : ℝ) :
    ‖(c + (cos α + sin α * I) * (z - c)) - c‖ = ‖z - c‖ := by
  rw [add_sub_cancel_left, norm_mul, ← exp_mul_I, norm_exp_ofReal_mul_I, one_mul]

/-- **Proposition (Rotation about a centre).** The rotation about the point `c` through the angle
`α` sends `z` to `z' = c + u (z - c)`, `u = cos α + i sin α`.

In Lean: as in the proof of the book, the rotation about `c` through `α` keeps the distance to
`c` and turns the arrow from `c` to `z` through `α`. For `z ≠ c` the point `c + u (z - c)` has
these two properties, and it is the only point that has them. An angle is an argument up to whole
turns, a `Real.Angle`. The rotation fixes `c`, since `c + u (c - c) = c`. -/
@[book "prop:polar-rotate-about"]
theorem polar_rotate_about_unique (c : ℂ) {z : ℂ} (hz : z ≠ c) (α : ℝ) :
    ‖(c + (cos α + sin α * I) * (z - c)) - c‖ = ‖z - c‖ ∧
      (arg ((c + (cos α + sin α * I) * (z - c)) - c) : Real.Angle) = arg (z - c) + α ∧
      ∀ w : ℂ, ‖w - c‖ = ‖z - c‖ → (arg (w - c) : Real.Angle) = arg (z - c) + α →
        w = c + (cos α + sin α * I) * (z - c) := by
  have hu0 : (cos α + sin α * I : ℂ) ≠ 0 := by
    rw [← exp_mul_I]
    exact exp_ne_zero _
  have hzc : z - c ≠ 0 := sub_ne_zero.mpr hz
  have hua : (arg (cos (α : ℂ) + sin α * I) : Real.Angle) = α := by
    have h := arg_cos_add_sin_mul_I_coe_angle (α : Real.Angle)
    rwa [Real.Angle.cos_coe, Real.Angle.sin_coe, ofReal_cos, ofReal_sin] at h
  have harg : (arg ((c + (cos α + sin α * I) * (z - c)) - c) : Real.Angle) =
      arg (z - c) + α := by
    rw [add_sub_cancel_left, arg_mul_coe_angle hu0 hzc, hua, add_comm]
  refine ⟨polar_rotate_about c z α, harg, fun w hw hwa => ?_⟩
  have h := ext_norm_arg (x := w - c) (y := (c + (cos α + sin α * I) * (z - c)) - c)
    (by rw [hw, polar_rotate_about]) (arg_coe_angle_eq_iff.mp (by rw [hwa, harg]))
  linear_combination h

end Math3.S23
