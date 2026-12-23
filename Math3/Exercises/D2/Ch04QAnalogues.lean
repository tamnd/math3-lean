/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.D2.Ch04QAnalogues
import Math3.Core

/-!
# D2 Combinatorics, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of D2 Combinatorics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.D2.Ch04QAnalogues`.
-/

namespace Math3.Exercises.D2

open Finset Polynomial

/-- **Exercise (alternating sums of Gaussian coefficients).** Show that `∑_{k=0}^{n} (-1)^k q^{C(k,
2)} C(n, k)_q = 0` for `n ≥ 1`.

In Lean: part 1, with `Math3.D2.gaussBook` for `C(n, k)_q`.

Partial: Task 1 is stated and proved. Task 2, on the sum without the factor `q^{C(k, 2)}`, is not
proved in Lean. -/
@[book "exr:qan-alternating-sum"]
def QanAlternatingSum : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∑ k ∈ range (n + 1), (-1 : ℤ[X]) ^ k * X ^ k.choose 2 * Math3.D2.gaussBook n k = 0

/-- Replace `sorry` by your proof. -/
theorem qanAlternatingSum : QanAlternatingSum := by
  sorry

end Math3.Exercises.D2
