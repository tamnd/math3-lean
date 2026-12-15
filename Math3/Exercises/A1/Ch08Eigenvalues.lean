/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A1.Ch08Eigenvalues

/-!
# A1 Linear Algebra, Chapter 8: exercises

The Lean form of the exercises of Chapter 8 of A1 Linear Algebra. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.A1.Ch08Eigenvalues`.
-/

open Matrix

namespace Math3.Exercises.A1

open Math3.A1

/-- **Exercise (commuting matrices).** Let `A` and `B` be `n × n` matrices with `A B = B A`, and
let `A` have `n` distinct real eigenvalues.

1. `B` maps each eigenspace of `A` into itself.
2. Each eigenvector of `A` is an eigenvector of `B`.
3. One matrix `P` diagonalizes both `A` and `B`. -/
@[book "exr:eig-commuting"]
def EigCommuting : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A * B = B * A →
    (∃ c : Fin n → ℝ, Function.Injective c ∧ ∀ i, IsEigenvalue A (c i)) →
    (∀ (c : ℝ) (v : Fin n → ℝ), v ∈ eigenspace A c → B *ᵥ v ∈ eigenspace A c) ∧
    (∀ v : Fin n → ℝ, IsEigenvector A v → IsEigenvector B v) ∧
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ (P⁻¹ * A * P).IsDiag ∧ (P⁻¹ * B * P).IsDiag

/-- Replace `sorry` by your proof. -/
theorem eigCommuting : EigCommuting := by
  sorry

/-- **Exercise (Cayley and Hamilton).**

1. Each `2 × 2` matrix satisfies `A^2 - (tr A) A + (det A) I = 0`.
2. When `det A ≠ 0`, part 1 gives `A⁻¹ = (det A)⁻¹ ((tr A) I - A)`; for `A = [[4, 1], [2, 3]]`
   this is `[[3/10, -1/10], [-2/10, 4/10]]`.
3. A diagonalizable `n × n` matrix `A` satisfies `p_A(A) = 0`. -/
@[book "exr:eig-cayley-hamilton"]
def EigCayleyHamilton : Prop :=
  (∀ A : Matrix (Fin 2) (Fin 2) ℝ,
    A ^ 2 - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0) ∧
  (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.det ≠ 0 →
    A⁻¹ = A.det⁻¹ • (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)) ∧
  (!![4, 1; 2, 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![3 / 10, -1 / 10; -2 / 10, 4 / 10] ∧
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsDiagonalizable A →
    Polynomial.aeval A (charPoly A) = 0

/-- Replace `sorry` by your proof. -/
theorem eigCayleyHamilton : EigCayleyHamilton := by
  sorry

end Math3.Exercises.A1
