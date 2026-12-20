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

/-- Solution of the exercise `exr:df-lean`: apply `extDeriv_extDeriv`. A form of class `C^∞` is of
class `C^2`, and over `ℝ` the smoothness `minSmoothness ℝ 2` is `2`. For `E = ℝ^3` this
is the identity `div (curl F) = 0` of Chapter 15. -/
@[book "exr:df-lean"]
theorem dfLean : DfLean :=
  fun _ _ _ _ h => extDeriv_extDeriv (r := 2) (by simpa using contDiff_infty.1 h 2) (by simp)

end Math3.Solutions.N2
