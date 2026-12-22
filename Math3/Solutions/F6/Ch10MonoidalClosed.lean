/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Math3.Exercises.F6.Ch10MonoidalClosed

/-!
# F6 Category Theory, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of F6 Category Theory, stated in
`Math3.Exercises.F6.Ch10MonoidalClosed`. The proof here is complete.
-/

namespace Math3.Solutions.F6

open CategoryTheory MonoidalCategory Math3.Exercises.F6

/-- Solution of the exercise `exr:mcc-lean`. The bijection of an adjunction is `homEquiv`, so
the bijection is `(ihom.adjunction A).homEquiv X Y`. -/
@[book "exr:mcc-lean"]
theorem mccLean : MccLean :=
  fun _ _ _ _ A X Y => ⟨(ihom.adjunction A).homEquiv X Y⟩

end Math3.Solutions.F6
