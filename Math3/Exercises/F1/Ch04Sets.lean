/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Basic
import Math3.Core

/-!
# F1 Proofs, Chapter 4: exercises

The Lean form of the exercises of Chapter 4 of F1 Proofs. Each exercise is a `def` of type `Prop`
that carries the label of the book, and next to it a stub with `sorry` for you to fill in. The
solutions are in `Math3.Solutions.F1.Ch04Sets`.
-/

namespace Math3.Exercises.F1

/-- **Exercise (laws of sets in Lean).** For sets `A B C : Set α`:

1. the first distributive law, `A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)`;
2. the first of De Morgan's laws, `(A ∪ B)ᶜ = Aᶜ ∩ Bᶜ`. -/
@[book "exr:sets-lean-laws"]
def SetsLeanLaws : Prop :=
  ∀ (α : Type) (A B C : Set α), A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) ∧ (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ

/-- Replace `sorry` by your proof. Start each part with `ext x`. -/
theorem setsLeanLaws : SetsLeanLaws := by
  sorry

/-- **Exercise (the number of subsets, a second way).** Let `a` be an element of a finite set `s`.
Then `s` has twice as many subsets as `s` without `a`: `|𝒫(s)| = 2 |𝒫(s \ {a})|`. -/
@[book "exr:sets-power-set-induction"]
def SetsPowerSetInduction : Prop :=
  ∀ (α : Type) [DecidableEq α] (s : Finset α) (a : α), a ∈ s →
    s.powerset.card = 2 * (s.erase a).powerset.card

/-- Replace `sorry` by your proof. -/
theorem setsPowerSetInduction : SetsPowerSetInduction := by
  sorry

end Math3.Exercises.F1
