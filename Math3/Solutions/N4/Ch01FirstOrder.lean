/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Math3.Exercises.N4.Ch01FirstOrder

/-!
# N4 Ordinary Differential Equations, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of N4 Ordinary Differential Equations, stated in
`Math3.Exercises.N4.Ch01FirstOrder`. The proof here is complete.
-/

namespace Math3.Solutions.N4

open Math3.Exercises.N4

/-- Solution of the exercise `exr:foe-lean`. The chain rule `HasDerivAt.exp` gives the derivative
of `e^{2t}`, `HasDerivAt.const_mul` the one of `c e^{2t}`, and the product rule `HasDerivAt.mul`
the one of `e^{-t} e^t`. Each derivative is then put in the form of the statement with `ring`. -/
@[book "exr:foe-lean"]
theorem foeLean : FoeLean := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
    intro t
    have h := ((hasDerivAt_id' t).const_mul 2).exp
    convert h using 1
    ring
  refine ⟨h1, by simp, fun c t => ?_, fun t => ?_⟩
  · have h := (h1 t).const_mul c
    convert h using 1
    ring
  · have h := ((hasDerivAt_id' t).neg.exp).mul (Real.hasDerivAt_exp t)
    convert h using 1
    ring

end Math3.Solutions.N4
