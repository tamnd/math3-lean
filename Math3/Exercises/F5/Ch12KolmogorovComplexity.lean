/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Ring.GeomSum
import Math3.Core

/-!
# F5 Computability, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of F5 Computability. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F5.Ch12KolmogorovComplexity`.
-/

namespace Math3.Exercises.F5

/-- **Exercise (counting short strings in Lean).** Prove `∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n` for
every natural number `n`, with `Nat.geomSum_eq`. -/
@[book "exr:kolm-lean"]
def KolmLean : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n

/-- Replace `sorry` by your proof. -/
theorem kolmLean : KolmLean := by
  sorry

end Math3.Exercises.F5
