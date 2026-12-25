/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A1.Ch09MarkovGraphsOdes

/-!
# A1 Linear Algebra, Chapter 9: exercises

The Lean form of the exercises of Chapter 9 of A1 Linear Algebra. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.A1.Ch09MarkovGraphsOdes`.
-/

open Matrix

namespace Math3.Exercises.A1

open Math3.A1

/-- **Exercise (a second proof through the transpose).** Give a second proof of the theorem on
the eigenvalues of a stochastic matrix through the transpose. Show that `Pᵀ 1 = 1`. Then let
`Pᵀ w = λ w` with `w ≠ 0`, pick `i` with `|w_i|` largest, and compare the sizes of the two sides
of entry `i`. Why do `P` and `Pᵀ` have the same eigenvalues?

In Lean: `λ` and `w` are complex, and `Pᵀ.map (↑)` is the copy of `Pᵀ` over `ℂ`. -/
@[book "exr:mk-stochastic-proof"]
def MkStochasticProof : Prop :=
  ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ), IsMarkovMatrix P →
    Pᵀ *ᵥ (fun _ => 1) = (fun _ => 1) ∧
    (∀ (c : ℂ) (w : Fin n → ℂ), w ≠ 0 → Pᵀ.map ((↑) : ℝ → ℂ) *ᵥ w = c • w → ‖c‖ ≤ 1) ∧
    ∀ c : ℂ, IsEigenvalue (P.map ((↑) : ℝ → ℂ)) c ↔ IsEigenvalue (Pᵀ.map ((↑) : ℝ → ℂ)) c

/-- Replace `sorry` by your proof. -/
theorem mkStochasticProof : MkStochasticProof := by
  sorry

/-- **Exercise (the exponential of a sum).** Let `A = [0, 1; 0, 0]` and `B = [0, 0; 1, 0]`.

1. Compute `e^A`, `e^B` and `e^A e^B`.
2. Show that `(A + B)² = I`, and compute `e^{A+B}` with the series of `cosh 1` and `sinh 1`.
3. Conclude that `e^{A+B} ≠ e^A e^B`. Then prove that `e^{t(A+B)} = e^{tA} e^{tB}` for all `t`
   when `AB = BA`.

In Lean: the statement keeps the two claims of part 3.

Partial: Task 3 is stated and proved. The matrices of tasks 1 and 2 are not computed in Lean. -/
@[book "exr:dyn-exp-sum"]
def DynExpSum : Prop :=
  matrixExp (!![0, 1; 0, 0] + !![0, 0; 1, 0]) ≠
      matrixExp !![0, 1; 0, 0] * matrixExp !![0, 0; 1, 0] ∧
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A * B = B * A →
      ∀ t : ℝ, matrixExp (t • (A + B)) = matrixExp (t • A) * matrixExp (t • B)

/-- Replace `sorry` by your proof. -/
theorem dynExpSum : DynExpSum := by
  sorry

end Math3.Exercises.A1
