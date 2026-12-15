/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A1.Ch10Orthogonality

/-!
# A1 Linear Algebra, Chapter 10: exercises

The Lean form of the exercises of Chapter 10 of A1 Linear Algebra. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.A1.Ch10Orthogonality`.
-/

open Matrix Module
open scoped InnerProductSpace

namespace Math3.Exercises.A1

open Math3.A1

/-- **Exercise (complements through an orthonormal basis).** Let `W` be a subspace of a
finite-dimensional inner product space `V`, of dimensions `k` and `n`.

1. Let `q 0, ..., q (k-1)` be an orthonormal basis of `W`, extended to an orthonormal basis
   `q 0, ..., q (n-1)` of `V`. Prove that `W^⊥ = span(q k, ..., q (n-1))`. Deduce the three
   claims of the complement theorem for `V` in place of `ℝ^n`: `V = W ⊕ W^⊥`,
   `dim W + dim W^⊥ = dim V` and `(W^⊥)^⊥ = W`.
2. Let `U` be a second subspace. Prove that `(U + W)^⊥ = U^⊥ ∩ W^⊥` and
   `(U ∩ W)^⊥ = U^⊥ + W^⊥`. -/
@[book "exr:orth-complement-proof"]
def OrthComplementProof : Prop :=
  (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (W : Submodule ℝ V) {k n : ℕ} (hk : k ≤ n) (q : Fin n → V), IsOrthonormalBasis q →
      Submodule.span ℝ (Set.range fun i : Fin k => q (Fin.castLE hk i)) = W →
      Wᗮ = Submodule.span ℝ (q '' {i | k ≤ i.val})) ∧
  (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (W : Submodule ℝ V), IsCompl W Wᗮ ∧ dim ℝ W + dim ℝ Wᗮ = dim ℝ V ∧ Wᗮᗮ = W) ∧
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (U W : Submodule ℝ V), (U ⊔ W)ᗮ = Uᗮ ⊓ Wᗮ ∧ (U ⊓ W)ᗮ = Uᗮ ⊔ Wᗮ

/-- Replace `sorry` by your proof. -/
theorem orthComplementProof : OrthComplementProof := by
  sorry

/-- **Exercise (the orthogonal group).**

1. Prove again that the product of two orthogonal `n × n` matrices is orthogonal and that
   `det Q = 1` or `det Q = -1` for each orthogonal `Q`.
2. Prove that an orthogonal matrix that is upper triangular is diagonal, with each diagonal
   entry `1` or `-1`.
3. Use part 2 to give a second proof of the uniqueness in the QR theorem for a square `A`: from
   `Q₁ R₁ = Q₂ R₂`, look at `Q₂ᵀ Q₁ = R₂ R₁⁻¹`. -/
@[book "exr:orth-group"]
def OrthGroup : Prop :=
  (∀ (n : ℕ) (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ), IsOrthogonalMatrix Q₁ →
      IsOrthogonalMatrix Q₂ → IsOrthogonalMatrix (Q₁ * Q₂)) ∧
  (∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ), IsOrthogonalMatrix Q → Q.det = 1 ∨ Q.det = -1) ∧
  (∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ), IsOrthogonalMatrix Q → Q.IsUpperTriangular →
      (∀ i j, i ≠ j → Q i j = 0) ∧ ∀ i, Q i i = 1 ∨ Q i i = -1) ∧
  ∀ (n : ℕ) (A Q₁ Q₂ R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), IsQR A Q₁ R₁ → IsQR A Q₂ R₂ →
      (∀ i, 0 < R₁ i i) → (∀ i, 0 < R₂ i i) → Q₁ = Q₂ ∧ R₁ = R₂

/-- Replace `sorry` by your proof. -/
theorem orthGroup : OrthGroup := by
  sorry

end Math3.Exercises.A1
