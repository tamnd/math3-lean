/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Matrix.Mul
import Math3.Core

/-!
# C4 Optimization, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of C4 Optimization. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C4.Ch05LinearProgramming`.
-/

namespace Math3.Exercises.C4

open scoped Matrix

/-- **Exercise (weak duality for linear programs in Lean).** Weak duality for linear programs,
in Lean. Here `A.mulVec x` is `Ax` and `u ⬝ᵥ v` is `⟨u, v⟩`. The lemmas `dotProduct_comm`,
`Matrix.dotProduct_mulVec`, `Matrix.mulVec_transpose` and `Finset.sum_le_sum` help. Prove the
statement: if `x ≥ 0`, `Ax = b` and `Aᵀ y ≤ c`, then `⟨b, y⟩ ≤ ⟨c, x⟩`. -/
@[book "exr:lpsx-lean-weak"]
def LpsxLeanWeak : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c x : Fin n → ℝ) (y : Fin m → ℝ),
    0 ≤ x → A.mulVec x = b → (∀ j, (A.transpose.mulVec y) j ≤ c j) → b ⬝ᵥ y ≤ c ⬝ᵥ x

/-- Replace `sorry` by your proof. -/
theorem lpsxLeanWeak : LpsxLeanWeak := by
  sorry

end Math3.Exercises.C4
