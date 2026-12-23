/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Math3.Core

/-!
# A2 Advanced Linear Algebra, Chapter 10: exercises

The Lean form of the exercises of Chapter 10 of A2 Advanced Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.A2.Ch10Forms`.
-/

namespace Math3.Exercises.A2

open Module

/-- **Exercise (the dimension of `W^⊥`).** Let `B` be a nondegenerate symmetric or alternating
form on a space `V` of finite dimension, and let `W` be a subspace. Prove that
`dim W + dim W^⊥ = dim V` and that `(W^⊥)^⊥ = W`. These are the first two claims of the exercise
in the book. -/
@[book "exr:form-perp-dim"]
def FormPerpDim : Prop :=
  ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V), B.Nondegenerate → (B.IsSymm ∨ B.IsAlt) →
    ∀ W : Submodule F V, finrank F W + finrank F (B.orthogonal W) = finrank F V ∧
      B.orthogonal (B.orthogonal W) = W

/-- Replace `sorry` by your proof. -/
theorem formPerpDim : FormPerpDim := by
  sorry

/-- **Exercise (odd skew-symmetric matrices).** Let `F` be a field with `1 + 1 ≠ 0`, and let `A` be
an `n × n` matrix over `F` with `Aᵀ = -A` and `n` odd. Prove that `det A = 0`.

Partial: This is the first task. That the claim fails over `𝔽₂` is not proved in Lean. -/
@[book "exr:form-odd-skew"]
def FormOddSkew : Prop :=
  ∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
    A.transpose = -A → Odd n → A.det = 0

/-- Replace `sorry` by your proof. -/
theorem formOddSkew : FormOddSkew := by
  sorry

end Math3.Exercises.A2
