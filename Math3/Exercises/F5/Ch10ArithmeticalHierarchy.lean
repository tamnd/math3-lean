/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Computability.Halting
import Math3.Core

/-!
# F5 Computability, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of F5 Computability. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F5.Ch10ArithmeticalHierarchy`.
-/

namespace Math3.Exercises.F5

/-- **Exercise (a c.e. set that is not decidable, in Lean).** Prove that the codes
`c : Nat.Partrec.Code` with `(c.eval 0).Dom` form a c.e. set that is not computable, with
`ComputablePred.halting_problem_re` and `ComputablePred.halting_problem`. -/
@[book "exr:ahier-lean"]
def AhierLean : Prop :=
  REPred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ∧
    ¬ComputablePred fun c : Nat.Partrec.Code => (c.eval 0).Dom

/-- Replace `sorry` by your proof. -/
theorem ahierLean : AhierLean := by
  sorry

end Math3.Exercises.F5
