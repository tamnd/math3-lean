/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Ring.Rat
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of N13 Harmonic Analysis. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.N13.Ch05LittlewoodPaley`.
-/

namespace Math3.Exercises.N13

/-- The sum of `(u ± a₁ ± ... ± a_N) ^ 4` over all `2 ^ N` signs, for the list `[a₁, ..., a_N]`. -/
def signSum : List ℚ → ℚ → ℚ
  | [], u => u ^ 4
  | a :: l, u => signSum l (u + a) + signSum l (u - a)

/-- The sum of the powers `a ^ k` over the list. -/
def powSum (k : ℕ) : List ℚ → ℚ
  | [] => 0
  | a :: l => a ^ k + powSum k l

/-- **Exercise (the fourth moment in Lean).** Let $S(u)$ be the sum of
$(u \pm a_1 \pm \dots \pm a_N)^4$ over all $2^N$ signs, for a list of rational numbers $a_j$.
Prove in Lean by induction over the list that
$S(u) = 2^N (u^4 + 6 u^2 \sigma^2 + 3 \sigma^4 - 2 \sum_j a_j^4)$ with
$\sigma^2 = \sum_j a_j^2$. Why does the induction need all $u$? -/
@[book "exr:hlp-lean"]
def HlpLean : Prop :=
  ∀ (l : List ℚ) (u : ℚ), signSum l u =
    2 ^ l.length * (u ^ 4 + 6 * u ^ 2 * powSum 2 l + 3 * powSum 2 l ^ 2 - 2 * powSum 4 l)

/-- Replace `sorry` by your proof. -/
theorem hlpLean : HlpLean := by
  sorry

end Math3.Exercises.N13
