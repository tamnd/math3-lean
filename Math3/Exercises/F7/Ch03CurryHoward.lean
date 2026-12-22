/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch03CurryHoward
import Math3.Core

/-!
# F7 Type Theory, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of F7 Type Theory. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.F7.Ch03CurryHoward`.
-/

namespace Math3.Exercises.F7

open Math3.F7

/-- **Exercise (proof terms in Lean).** In Lean, prove these propositions with terms, not tactics.
Use `fun`, the anonymous constructor `⟨_, _⟩`, `.1`, `.2`, `Or.inl`, `Or.inr`, `Or.elim` and
`absurd`: `(p → q) ∧ (q → r) → p → r`, `p ∨ q → q ∨ p`, `¬(p ∨ q) → ¬p ∧ ¬q`, `¬p ∨ ¬q → ¬(p ∧ q)`
and `p → ¬p → q`. Use `#print axioms` to check that no proof uses an axiom. Then prove `¬¬p → p`
with `Classical.byContradiction`, and say what `#print axioms` prints for it and why. -/
@[book "exr:cuho-lean-terms"]
def CuhoLeanTerms : Prop :=
  ∀ p q r : Prop, ((p → q) ∧ (q → r) → p → r) ∧ (p ∨ q → q ∨ p) ∧
    (¬(p ∨ q) → ¬p ∧ ¬q) ∧ (¬p ∨ ¬q → ¬(p ∧ q)) ∧ (p → ¬p → q) ∧ (¬¬p → p)

/-- Replace `sorry` by your proof. -/
theorem cuhoLeanTerms : CuhoLeanTerms := by
  sorry

end Math3.Exercises.F7
