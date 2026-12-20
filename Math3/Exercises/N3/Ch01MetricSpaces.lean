/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.InformationTheory.Hamming
import Math3.Core

/-!
# N3 Real Analysis, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of N3 Real Analysis. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.N3.Ch01MetricSpaces`.
-/

namespace Math3.Exercises.N3

/-- **Exercise (the Hamming distance in Lean).** In Mathlib, `hammingDist x y` is the Hamming
distance of two functions `x y : ι → β` on a finite type `ι`; a word of length `n` over the alphabet
`{0, 1}` is a function `Fin n → Bool`. Prove in Lean the triangle inequality and the symmetry of the
Hamming distance for these words, and the fact that `d_H(u, u) = 0`. -/
@[book "exr:ms-hamming-lean"]
def MsHammingLean : Prop :=
  ∀ n : ℕ, (∀ u v w : Fin n → Bool, hammingDist u w ≤ hammingDist u v + hammingDist v w) ∧
    (∀ u v : Fin n → Bool, hammingDist u v = hammingDist v u) ∧
    ∀ u : Fin n → Bool, hammingDist u u = 0

/-- Replace `sorry` by your proof. -/
theorem msHammingLean : MsHammingLean := by
  sorry

end Math3.Exercises.N3
