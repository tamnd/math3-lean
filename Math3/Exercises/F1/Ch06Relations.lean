/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Init
import Math3.Core

/-!
# F1 Proofs, Chapter 6: exercises

The Lean form of the exercises of Chapter 6 of F1 Proofs. Each exercise is a `def` of type `Prop`
that carries the label of the book, and next to it a stub with `sorry` for you to fill in. The
solutions are in `Math3.Solutions.F1.Ch06Relations`.
-/

namespace Math3.Exercises.F1

/-- **Exercise (an equivalence relation in Lean).** "Same remainder on division by 3" is an
equivalence relation on `ℕ`, and so is "same remainder on division by 7". -/
@[book "exr:rel-lean-equivalence"]
def RelLeanEquivalence : Prop :=
  Equivalence (fun a b : ℕ => a % 3 = b % 3) ∧ Equivalence (fun a b : ℕ => a % 7 = b % 7)

/-- Replace `sorry` by your proof. Start with `constructor`, and prove each part with
`constructor` and the three steps of the book. -/
theorem relLeanEquivalence : RelLeanEquivalence := by
  sorry

/-- **Exercise (divisibility is transitive, in Lean).** For natural numbers `a`, `b` and `c`, if
`a ∣ b` and `b ∣ c`, then `a ∣ c`. -/
@[book "exr:rel-lean-dvd-trans"]
def RelLeanDvdTrans : Prop :=
  ∀ a b c : ℕ, a ∣ b → b ∣ c → a ∣ c

/-- Replace `sorry` by your proof. Start with `intro a b c h1 h2`, then
`obtain ⟨k, hk⟩ := h1`. -/
theorem relLeanDvdTrans : RelLeanDvdTrans := by
  sorry

end Math3.Exercises.F1
