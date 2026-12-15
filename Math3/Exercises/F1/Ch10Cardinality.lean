/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Defs
import Math3.Core

/-!
# F1 Proofs, Chapter 10: exercises

The Lean form of the exercises of Chapter 10 of F1 Proofs. Each exercise is a `def` of type `Prop`
that carries the label of the book, and next to it a stub with `sorry` for you to fill in. The
solutions are in `Math3.Solutions.F1.Ch10Cardinality`.
-/

namespace Math3.Exercises.F1

/-- **Exercise (pigeonhole in Lean).** Complete the proof in Lean with Mathlib: each function
`f : Fin 10 → Fin 9` has two different points `x ≠ y` with `f x = f y`. -/
@[book "exr:card-lean-pigeonhole"]
def CardLeanPigeonhole : Prop :=
  ∀ f : Fin 10 → Fin 9, ∃ x y, x ≠ y ∧ f x = f y

/-- Replace `sorry` by your proof. -/
theorem cardLeanPigeonhole : CardLeanPigeonhole := by
  sorry

/-- **Exercise (the diagonal for any type).** The proof `diagonal` works for any type in place of
`ℕ`: for each type `α`, no function `f : α → α → Bool` is surjective. -/
@[book "exr:card-lean-cantor"]
def CardLeanCantor : Prop :=
  ∀ (α : Type) (f : α → α → Bool), ¬ Function.Surjective f

/-- Replace `sorry` by your proof. -/
theorem cardLeanCantor : CardLeanCantor := by
  sorry

/-- **Exercise (the odd numbers).** Follow `evenEquiv` and complete the bijection between `ℕ` and
the odd natural numbers, which sends `n` to `2 * n + 1` and has the inverse `m ↦ m / 2`.

In Lean: the exercise asks for an equivalence `e : ℕ ≃ {n : ℕ // Odd n}` with these two
functions. -/
@[book "exr:card-lean-odd"]
def CardLeanOdd : Prop :=
  ∃ e : ℕ ≃ {n : ℕ // Odd n}, (∀ n, (e n).1 = 2 * n + 1) ∧ ∀ m, e.symm m = m.1 / 2

/-- Replace `sorry` by your proof. -/
theorem cardLeanOdd : CardLeanOdd := by
  sorry

end Math3.Exercises.F1
