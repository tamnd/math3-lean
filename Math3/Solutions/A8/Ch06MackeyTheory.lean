/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A8.Ch06MackeyTheory

/-!
# A8 Representations of Finite Groups, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of A8 Representations of Finite Groups, stated in
`Math3.Exercises.A8.Ch06MackeyTheory`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

/-- Solution of the exercise `exr:mck-lean-double-coset`.
We have $a = 1 \cdot a \cdot 1$, and Mathlib has the claim as
`DoubleCoset.mem_doubleCoset_self`. -/
@[book "exr:mck-lean-double-coset"]
theorem mckLeanDoubleCoset : MckLeanDoubleCoset.{u} := by
  delta MckLeanDoubleCoset
  intro G _ H K a
  exact DoubleCoset.mem_doubleCoset_self H K a

end Math3.Solutions.A8
