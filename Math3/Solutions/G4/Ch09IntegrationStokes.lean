/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G4.Ch09IntegrationStokes

/-!
# G4 Manifolds, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of G4 Manifolds, stated in
`Math3.Exercises.G4.Ch09IntegrationStokes`. The proof here is complete.
-/

namespace Math3.Solutions.G4

open Math3.Exercises.G4

/-- Solution of the exercise `exr:stk-lean`.
Mathlib's `intervalIntegral.integral_eq_sub_of_hasDerivAt` applies directly. -/
@[book "exr:stk-lean"]
theorem stkLean : StkLean := by
  delta StkLean
  intro f f' a b hf hint
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hf hint

end Math3.Solutions.G4
