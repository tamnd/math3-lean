/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G13.Ch10Smooth

/-!
# G13 Schemes, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of G13 Schemes, stated in
`Math3.Exercises.G13.Ch10Smooth`. The proof here is complete.
-/

namespace Math3.Solutions.G13

open Math3.Exercises.G13

/-- Solution of the exercise `exr:smo-lean`.
The differentials of the variables form the basis
`KaehlerDifferential.mvPolynomialBasis`. -/
@[book "exr:smo-lean"]
theorem smoLean : SmoLean := by
  delta SmoLean
  intro R I _
  exact Module.Free.of_basis (KaehlerDifferential.mvPolynomialBasis R I)

end Math3.Solutions.G13
