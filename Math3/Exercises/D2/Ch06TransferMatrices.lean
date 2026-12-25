/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.D2.Ch06TransferMatrices
import Math3.Core

/-!
# D2 Combinatorics, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of D2 Combinatorics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.D2.Ch06TransferMatrices`.
-/

namespace Math3.Exercises.D2

/-- **Exercise (an automaton for the multiples of 3).** Read a word in 0 and 1 as a number in base
2, with the first letter as the highest digit. Build a finite automaton with the states 0, 1 and 2,
the remainder modulo 3 of the number read so far, that accepts the multiples of 3.

In Lean: part 1. A word is a list of `Bool`, and its value is
`w.foldl (fun k b => 2 * k + b.toNat) 0`.

Partial: Task 1 is stated and proved. Task 2, the number of words of length `n` that the automaton
accepts, is not proved in Lean. -/
@[book "exr:tfm-multiples-of-three"]
def TfmMultiplesOfThree : Prop :=
  ∃ M : DFA Bool (Fin 3), ∀ w : List Bool,
    w ∈ M.accepts ↔ 3 ∣ w.foldl (fun k b => 2 * k + b.toNat) 0

/-- Replace `sorry` by your proof. -/
theorem tfmMultiplesOfThree : TfmMultiplesOfThree := by
  sorry

end Math3.Exercises.D2
