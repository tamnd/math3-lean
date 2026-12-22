/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch07DependentTypes
import Math3.Core

/-!
# F7 Type Theory, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of F7 Type Theory. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.F7.Ch07DependentTypes`.
-/

namespace Math3.Exercises.F7

open Math3.F7

/-- **Exercise (a dependent pair in Lean).** Let `p : (n : Nat) × Fin (n + 1)` be `⟨3, 2⟩`. Prove in
Lean by `rfl` that `p.fst = 3` and `p.snd = 2`. Why is the second statement well formed, and what
type does the numeral `2` get?

In Lean: `p` is a variable with the hypothesis `p = ⟨3, 2⟩`, in place of a definition. -/
@[book "exr:dept-lean-sigma"]
def DeptLeanSigma : Prop :=
  ∀ p : (n : ℕ) × Fin (n + 1), p = ⟨3, 2⟩ → p.fst = 3 ∧ p.snd = 2

/-- Replace `sorry` by your proof. -/
theorem deptLeanSigma : DeptLeanSigma := by
  sorry

end Math3.Exercises.F7
