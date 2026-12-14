/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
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

/-- The principal argument lies in `(-π, π]`. -/
@[book "def:polar-principal-argument"]
theorem polar_arg_range (z : ℂ) : -π < arg z ∧ arg z ≤ π :=
  ⟨neg_pi_lt_arg z, arg_le_pi z⟩

/-- Each complex number is `|z|(cos θ + i sin θ)` with `θ = arg z`. -/
@[book "def:polar-form"]
theorem polar_form (z : ℂ) : (‖z‖ * (cos (arg z) + sin (arg z) * I) : ℂ) = z :=
  norm_mul_cos_add_sin_mul_I z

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
@[book "prop:polar-rotate-about"]
theorem polar_rotate_about (c z : ℂ) (α : ℝ) :
    ‖(c + (cos α + sin α * I) * (z - c)) - c‖ = ‖z - c‖ := by
  rw [add_sub_cancel_left, norm_mul, ← exp_mul_I, norm_exp_ofReal_mul_I, one_mul]

end Math3.S23
