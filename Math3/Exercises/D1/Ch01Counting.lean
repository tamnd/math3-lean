/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Math3.Core

/-!
# D1 Discrete Mathematics, Chapter 1: exercises

The Lean form of the exercises of Chapter 1 of D1 Discrete Mathematics. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.D1.Ch01Counting`.
-/

namespace Math3.Exercises.D1

/-- **Exercise (the product rule in Lean).** In Lean with Mathlib, `Fintype.card α` is the number
of elements of a finite type `α`, and `α × β` is the type of pairs.

1. State the product rule for three finite types `α`, `β`, `γ` and prove it with
   `Fintype.card_prod` two times.
2. The theorem `Fintype.card_fun` says that the type `α → β` of functions has
   `Fintype.card β ^ Fintype.card α` elements. Use it to state the count of functions for
   `Fin m → Fin n`, and prove it with `simp`. -/
@[book "exr:cnt-product-rule-lean"]
def CntProductRuleLean : Prop :=
  (∀ (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ],
    Fintype.card (α × β × γ) = Fintype.card α * Fintype.card β * Fintype.card γ) ∧
  ∀ m n : ℕ, Fintype.card (Fin m → Fin n) = n ^ m

/-- Replace `sorry` by your proof. -/
theorem cntProductRuleLean : CntProductRuleLean := by
  sorry

end Math3.Exercises.D1
