/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N2.Ch16DifferentialForms

/-!
# N2 Multivariable Calculus, Chapter 16: solutions

The solutions of the Lean exercises of Chapter 16 of N2 Multivariable Calculus, stated in
`Math3.Exercises.N2.Ch16DifferentialForms`. Each proof here is complete.
-/

namespace Math3.Solutions.N2

open Math3.Exercises.N2

/-- Solution of the exercise `exr:df-lean`: apply `extDeriv_extDeriv`. Over `ℝ` the smoothness
`minSmoothness ℝ 2` is `2`, and `2 ≤ ∞`, so `simp` closes the side condition. For `E = ℝ^3` this
is the identity `div (curl F) = 0` of Chapter 15. -/
theorem dfLean_solution : DfLean :=
  fun _ _ _ _ h => extDeriv_extDeriv h (by simp)

end Math3.Solutions.N2
