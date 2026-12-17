/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Fintype.Basic
import Math3.Core

/-!
# D1 Discrete Mathematics, Chapter 14: exercises

The Lean form of the exercises of Chapter 14 of D1 Discrete Mathematics. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.D1.Ch14Ramsey`.
-/

namespace Math3.Exercises.D1

/-- The coloring of the pentagon: the edge `{i, j}` is red (`true`) if `j - i ≡ ±1 (mod 5)`,
and blue (`false`) if `j - i ≡ ±2 (mod 5)`. -/
def ramPent (i j : Fin 5) : Bool :=
  decide (j - i = 1 ∨ j - i = 4)

/-- The three classes `{1, 4, 10, 13}`, `{2, 3, 11, 12}` and `{5, 6, 7, 8, 9}` of `{1, …, 13}`, as
the colors `0`, `1` and `2`. -/
def ramSchurCol (x : ℕ) : Fin 3 :=
  if x = 1 ∨ x = 4 ∨ x = 10 ∨ x = 13 then 0
  else if x = 2 ∨ x = 3 ∨ x = 11 ∨ x = 12 then 1 else 2

/-- **Exercise (Ramsey colorings in Lean).** Finite colorings can be checked by a computer, and
Lean's `decide` does this inside a proof.

1. Define the coloring of the pentagon as a function `pent : Fin 5 → Fin 5 → Bool`, where `true`
   means red. Prove with `decide` that no three distinct vertices span a monochromatic triangle.
2. Define the coloring of `{1, …, 13}` in three sum-free classes as a function on the natural
   numbers. Prove with `decide` that no `x, y ≥ 1` with `x + y ≤ 13` have `x`, `y` and `x + y` in
   one color.
3. Why can the same method not prove `R(4, 5) ≤ 25` in practice?

In Lean: the colorings are `ramPent` and `ramSchurCol`, and in part 2 the numbers `x` and `y`
range over `Fin 14`. Part 3 is a question in words: `K_25` has 300 edges, so `decide` would have
to check `2^300` colorings. -/
@[book "exr:ram-lean"]
def RamLean : Prop :=
  (∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k →
    ¬(ramPent i j = ramPent j k ∧ ramPent j k = ramPent i k)) ∧
  ∀ x y : Fin 14, 1 ≤ (x : ℕ) → 1 ≤ (y : ℕ) → (x : ℕ) + y ≤ 13 →
    ¬(ramSchurCol x = ramSchurCol y ∧ ramSchurCol y = ramSchurCol (x + y))

/-- Replace `sorry` by your proof. -/
theorem ramLean : RamLean := by
  sorry

end Math3.Exercises.D1
