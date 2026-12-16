/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Fintype.CardEmbedding
import Math3.Core

/-!
# D1 Discrete Mathematics, Chapter 2: exercises

The Lean form of the exercises of Chapter 2 of D1 Discrete Mathematics. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.D1.Ch02PermutationsCombinations`.
-/

namespace Math3.Exercises.D1

/-- **Exercise (counting injections in Lean).** In Lean with Mathlib, `α ↪ β` is the type of
injective functions from `α` to `β`, and `Nat.descFactorial n k` is the falling factorial
`n^(k)`. The theorem `Fintype.card_embedding_eq` says that
`Fintype.card (α ↪ β) = (Fintype.card β).descFactorial (Fintype.card α)`.

1. Prove that the number of injections from `Fin 3` to `Fin 8` is 336.
2. State the count of injections for `Fin k ↪ Fin n` and prove it. -/
@[book "exr:sel-injections-lean"]
def SelInjectionsLean : Prop :=
  Fintype.card (Fin 3 ↪ Fin 8) = 336 ∧
    ∀ k n : ℕ, Fintype.card (Fin k ↪ Fin n) = n.descFactorial k

/-- Replace `sorry` by your proof. -/
theorem selInjectionsLean : SelInjectionsLean := by
  sorry

end Math3.Exercises.D1
