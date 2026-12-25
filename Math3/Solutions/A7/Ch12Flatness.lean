/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A7.Ch12Flatness

/-!
# A7 Commutative Algebra, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of A7 Commutative Algebra, stated in
`Math3.Exercises.A7.Ch12Flatness`. The proof here is complete.
-/

namespace Math3.Solutions.A7

open Math3.Exercises.A7

/-- Solution of the exercise `exr:flt-lean`.
The lemma `Module.free_of_flat_of_isLocalRing` asks only for a finitely generated module. Lean finds
that a finitely presented module is finitely generated. -/
@[book "exr:flt-lean"]
theorem fltLean : FltLean := by
  delta FltLean
  intro A M _ _ _ _ _ _
  exact Module.free_of_flat_of_isLocalRing

end Math3.Solutions.A7
