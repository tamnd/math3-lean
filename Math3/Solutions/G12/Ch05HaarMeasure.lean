/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring
import Math3.Exercises.G12.Ch05HaarMeasure

/-!
# G12 Lie Groups, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of G12 Lie Groups, stated in
`Math3.Exercises.G12.Ch05HaarMeasure`. The proof here is complete.
-/

namespace Math3.Solutions.G12

open Math3.Exercises.G12

open MeasureTheory Set

/-- Solution of the exercise `exr:lhaa-lean`.
Mathlib has the substitution `x ↦ cx` for integrals over `(0, ∞)`. We apply it to `f(x)/x` and
use `1/(cx) = (1/c)(1/x)`. -/
@[book "exr:lhaa-lean"]
theorem lhaaLean : LhaaLean := by
  delta LhaaLean
  intro f c hc
  have h := integral_comp_mul_left_Ioi (fun x => f x * x⁻¹) 0 hc
  have e : ∀ x, f (c * x) * (c * x)⁻¹ = c⁻¹ * (f (c * x) * x⁻¹) := by
    intro x
    rw [mul_inv]
    ring
  simp only [e, integral_const_mul, mul_zero, smul_eq_mul] at h
  exact mul_left_cancel₀ (inv_ne_zero hc.ne') h

end Math3.Solutions.G12
