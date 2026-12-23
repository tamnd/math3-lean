/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A10.Ch01ChainComplexes

/-!
# A10 Homological Algebra, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of A10 Homological Algebra, stated in
`Math3.Exercises.A10.Ch01ChainComplexes`. The proof here is complete.
-/

universe u v

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

/-- Solution of the exercise `exr:chcx-lean-homotopy`.
Mathlib has this statement as the lemma `Homotopy.homologyMap_eq`. -/
@[book "exr:chcx-lean-homotopy"]
theorem chcxLeanHomotopy : ChcxLeanHomotopy.{u, v} := by
  delta ChcxLeanHomotopy
  intro V _ _ A B f g h i
  exact h.homologyMap_eq i

end Math3.Solutions.A10
