/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Computability.RE
import Math3.Core

/-!
# F5 Computability, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of F5 Computability. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F5.Ch08ComputablyEnumerable`.
-/

namespace Math3.Exercises.F5

/-- **Exercise (the complement theorem in Lean).** Prove that a predicate `p : ℕ → Prop` with a
`DecidablePred` instance, `REPred p` and `REPred fun n => ¬p n` is computable, with
`ComputablePred.computable_iff_re_compl_re`. -/
@[book "exr:cenum-lean"]
def CenumLean : Prop :=
  ∀ (p : ℕ → Prop) [DecidablePred p], REPred p → REPred (fun n => ¬p n) → ComputablePred p

/-- Replace `sorry` by your proof. -/
theorem cenumLean : CenumLean := by
  sorry

end Math3.Exercises.F5
