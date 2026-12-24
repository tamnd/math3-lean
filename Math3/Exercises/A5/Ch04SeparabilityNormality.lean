/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Field.Rat
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.NormNum
import Math3.Core

/-!
# A5 Galois Theory, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of A5 Galois Theory. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A5.Ch04SeparabilityNormality`.
-/

open Polynomial

namespace Math3.Exercises.A5

/-- **Exercise (a separable polynomial in Lean).** Prove in Lean that $x^3 - 2$ is separable
over $\mathbb{Q}$. -/
@[book "exr:sepn-lean-separable"]
def SepnLeanSeparable : Prop :=
  (X ^ 3 - C (2 : ℚ)).Separable

/-- Replace `sorry` by your proof. -/
theorem sepnLeanSeparable : SepnLeanSeparable := by
  sorry

end Math3.Exercises.A5
