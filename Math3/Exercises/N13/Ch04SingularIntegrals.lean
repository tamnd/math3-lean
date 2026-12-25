/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Rat
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of N13 Harmonic Analysis. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.N13.Ch04SingularIntegrals`.
-/

namespace Math3.Exercises.N13

/-- The sum of the table `a` over the block of length `2 ^ m` that starts at `s`. -/
def blockSum (a : ℕ → ℚ) (s m : ℕ) : ℚ :=
  ∑ i ∈ Finset.Ico s (s + 2 ^ m), a i

/-- The mean of the table `a` over the block of length `2 ^ m` that starts at `s`. -/
def blockMean (a : ℕ → ℚ) (s m : ℕ) : ℚ :=
  blockSum a s m / 2 ^ m

/-- The largest dyadic blocks inside the block of length `2 ^ m` that starts at `s` whose mean is
above `α`. A block is given by its start and the exponent of its length. If the mean of the whole
block is above `α`, the answer is the block itself; if not, the search goes on in the two halves.
-/
def czBlocks (a : ℕ → ℚ) (α : ℚ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, s => if α < blockMean a s 0 then [(s, 0)] else []
  | m + 1, s => if α < blockMean a s (m + 1) then [(s, m + 1)]
      else czBlocks a α m s ++ czBlocks a α m (s + 2 ^ m)

/-- **Exercise (the largest dyadic blocks in Lean).** A table of rational numbers $a_j \ge 0$ is
given. Write in Lean a recursive function that finds the largest dyadic blocks in a block of
length $2^m$ whose mean is above $\alpha$. Prove that each mean is above $\alpha$, that it is at
most $2\alpha$ if the mean over the whole block is at most $\alpha$, and that $a_j \le \alpha$
outside the blocks.

In Lean: the function is `czBlocks`.

Partial: The function and the three claims are stated and proved. The test on the example of one
cube is not done in Lean. -/
@[book "exr:hcz-lean"]
def HczLean : Prop :=
  ∀ (a : ℕ → ℚ) (α : ℚ), (∀ i, 0 ≤ a i) → ∀ m s : ℕ,
    (∀ b ∈ czBlocks a α m s, α < blockMean a b.1 b.2) ∧
    (blockMean a s m ≤ α → ∀ b ∈ czBlocks a α m s, blockMean a b.1 b.2 ≤ 2 * α) ∧
    (∀ i ∈ Finset.Ico s (s + 2 ^ m),
      (∀ b ∈ czBlocks a α m s, i ∉ Finset.Ico b.1 (b.1 + 2 ^ b.2)) → a i ≤ α)

/-- Replace `sorry` by your proof. -/
theorem hczLean : HczLean := by
  sorry

end Math3.Exercises.N13
