/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Computability.Halting
import Math3.Core

/-!
# F5 Computability, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of F5 Computability. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F5.Ch06HaltingProblem`.
-/

namespace Math3.Exercises.F5

/-- **Exercise (the halting problem in Lean).** Prove
`¬ComputablePred fun c => (Nat.Partrec.Code.eval c 0).Dom` from `ComputablePred.halting_problem`. -/
@[book "exr:halt-lean"]
def HaltLean : Prop :=
  ¬ComputablePred fun c => (Nat.Partrec.Code.eval c 0).Dom

/-- Replace `sorry` by your proof. -/
theorem haltLean : HaltLean := by
  sorry

end Math3.Exercises.F5
