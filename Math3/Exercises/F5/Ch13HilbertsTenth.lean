/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.PellMatiyasevic
import Math3.Core

/-!
# F5 Computability, Chapter 13: exercises

The Lean form of the Lean exercise of Chapter 13 of F5 Computability. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F5.Ch13HilbertsTenth`.
-/

namespace Math3.Exercises.F5

/-- **Exercise (the Pell equation in Lean).** Prove `(26 : ℤ) ^ 2 - 3 * 15 ^ 2 = 1` by `norm_num`.
Then use `Pell.pell_eq` to prove `x_n^2 - 3 y_n^2 = 1` for every pair `Pell.xn` and `Pell.yn` with
`a = 2`. -/
@[book "exr:mrdp-lean"]
def MrdpLean : Prop :=
  (26 : ℤ) ^ 2 - 3 * 15 ^ 2 = 1 ∧
    ∀ n, Pell.xn one_lt_two n ^ 2 - 3 * Pell.yn one_lt_two n ^ 2 = 1

/-- Replace `sorry` by your proof. -/
theorem mrdpLean : MrdpLean := by
  sorry

end Math3.Exercises.F5
