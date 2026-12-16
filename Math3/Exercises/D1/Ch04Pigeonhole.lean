/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Fintype.Pigeonhole
import Math3.Core

/-!
# D1 Discrete Mathematics, Chapter 4: exercises

The Lean form of the exercises of Chapter 4 of D1 Discrete Mathematics. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.D1.Ch04Pigeonhole`.
-/

namespace Math3.Exercises.D1

/-- **Exercise (the pigeonhole principle in Lean).** In Lean with Mathlib,
`Fintype.exists_ne_map_eq_of_card_lt` says that for `f : α → β` with
`Fintype.card β < Fintype.card α` there are `x ≠ y` with `f x = f y`. The theorem
`Fintype.card_le_of_injective` says that an injective `f` has `Fintype.card α ≤ Fintype.card β`.
The theorem `Finite.exists_infinite_fiber` says that a map from an infinite type to a finite type
has an infinite fiber.

1. State and prove in Lean that for each `f : Fin 13 → Fin 12` there are `a ≠ b` with
   `f a = f b`: among 13 people, two have their birthday in the same month.
2. State and prove that no `f : Fin (n + 1) → Fin n` is injective.
3. State and prove that for each `f : ℕ → Fin 10` some fiber `f ⁻¹' {d}` is infinite, as for the
   digits of `π` in Section 6. -/
@[book "exr:pig-lean"]
def PigLean : Prop :=
  (∀ f : Fin 13 → Fin 12, ∃ a b, a ≠ b ∧ f a = f b) ∧
  (∀ (n : ℕ) (f : Fin (n + 1) → Fin n), ¬ Function.Injective f) ∧
  ∀ f : ℕ → Fin 10, ∃ d : Fin 10, (f ⁻¹' {d}).Infinite

/-- Replace `sorry` by your proof. -/
theorem pigLean : PigLean := by
  sorry

end Math3.Exercises.D1
