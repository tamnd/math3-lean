/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C8.Ch05SymmetryNoether

/-!
# C8 Classical Mechanics, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of C8 Classical Mechanics, stated in
`Math3.Exercises.C8.Ch05SymmetryNoether`. The proof here is complete.
-/

namespace Math3.Solutions.C8

open Math3.Exercises.C8

attribute [local instance] Cross.lieRing

/-- Solution of the exercise `exr:symn-lean`.
Both statements are in Mathlib. The second one expands the bracket of a bracket, and then the
bracket is the cross product by definition. -/
@[book "exr:symn-lean"]
theorem symnLean : SymnLean := by
  delta SymnLean
  refine ⟨jacobi_cross, fun a b c => ?_⟩
  rw [lie_lie]
  rfl

end Math3.Solutions.C8
