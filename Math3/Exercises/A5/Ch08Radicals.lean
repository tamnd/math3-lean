/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.FieldTheory.AbelRuffini
import Math3.Core

/-!
# A5 Galois Theory, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of A5 Galois Theory. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A5.Ch08Radicals`.
-/

open Polynomial

namespace Math3.Exercises.A5

/-- **Exercise (the group of $x^5 - 2$ is solvable in Lean).** Prove in Lean that the Galois
group of $x^5 - 2$ over $\mathbb{Q}$ is solvable. -/
@[book "exr:kumm-lean-x5-minus-2"]
def KummLeanX5Minus2 : Prop :=
  Group.IsSolvable ((X ^ 5 - C (2 : ℚ)).Gal)

/-- Replace `sorry` by your proof. -/
theorem kummLeanX5Minus2 : KummLeanX5Minus2 := by
  sorry

end Math3.Exercises.A5
