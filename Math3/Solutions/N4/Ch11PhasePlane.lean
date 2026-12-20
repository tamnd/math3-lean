/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Math3.Exercises.N4.Ch11PhasePlane

/-!
# N4 Ordinary Differential Equations, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of N4 Ordinary Differential Equations, stated in
`Math3.Exercises.N4.Ch11PhasePlane`. The proof here is complete.
-/

namespace Math3.Solutions.N4

open Real Math3.Exercises.N4

/-- Solution of the exercise `exr:phpl-lean`. The rule for powers gives the derivative `2 y(t) (-sin
x(t)) / 2` of the first term, and the chain rule the derivative `-sin x(t) y(t)` of `cos x(t)`. The
difference is `0`, which `ring` checks. A function on `ℝ` with the derivative `0` everywhere is
constant, `is_const_of_deriv_eq_zero`. -/
@[book "exr:phpl-lean"]
theorem phplLean : PhplLean := by
  intro x y hx hy
  have hd : ∀ t, HasDerivAt (fun s => y s ^ 2 / 2 - cos (x s)) 0 t := by
    intro t
    convert (((hy t).pow 2).div_const 2).sub (hx t).cos using 1
    push_cast
    ring
  exact ⟨hd, fun t =>
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0⟩

end Math3.Solutions.N4
