/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Order.WellFounded
import Math3.Core

/-!
# D11 Olympiad Combinatorics, Chapter 3: exercises

The Lean form of the exercises of Chapter 3 of D11 Olympiad Combinatorics. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.D11.Ch03Monovariants`.
-/

namespace Math3.Exercises.D11

/-- **Exercise (monovariants in Lean).** In Lean 4 with Mathlib, state the theorem that a natural
monovariant stops the process for a relation `step` on a type of states and a function `f` to the
natural numbers with `f t < f s` whenever `step s t`. Prove that there is no function
`s : ℕ → σ` with `step (s n) (s (n + 1))` for all `n`. Then find the Mathlib statement that the
lexicographic order on pairs of natural numbers is well-founded.

In Lean: the two parts, with the order on pairs as `Prod.Lex (· < ·) (· < ·)`. -/
@[book "exr:mono-lean"]
def MonoLean : Prop :=
  (∀ (σ : Type) (step : σ → σ → Prop) (f : σ → ℕ), (∀ s t, step s t → f t < f s) →
      ¬∃ s : ℕ → σ, ∀ n, step (s n) (s (n + 1))) ∧
    WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop)

/-- Replace `sorry` by your proof. -/
theorem monoLean : MonoLean := by
  sorry

end Math3.Exercises.D11
