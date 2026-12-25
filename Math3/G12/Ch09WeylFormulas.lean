/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Math3.Core

/-!
# G12 Lie Groups, Chapter 9: The formulas of Weyl

The cocharacter lattice and the integral weights of a torus of matrices, and the patterns of
Gelfand and Tsetlin.

Not stated here: the denominator on the torus, the Weyl integration formula, the eigenvalues of
a random unitary matrix, the three lattices, dominant weights and their orbits, orthogonal
alternating sums, the Weyl character formula, the theorem of the highest weight, the Weyl
dimension formula, the characters of `U(n)`, the branching rule, the eigenvalues of the Laplace
operator and the theorem of Borel and Weil. The handbook gives the reasons. The Lean exercise of
the chapter, on the parity of `(a + 1)(b + 1)(a + b + 2)`, is in
`Math3.Exercises.G12.Ch09WeylFormulas`.
-/

namespace Math3.G12

section Lattices

variable {n : ℕ}

/-- The real linear map `X ↦ iX` on the complex `n × n` matrices. -/
noncomputable def mulI (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.restrictScalars ℝ
    (Complex.I • LinearMap.id : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)

/-- **Definition (cocharacter lattice).** The cocharacter lattice of `T` is
`X_*(T) = {H ∈ it : exp(2πiH) = e}`.

In Lean: for a torus of complex `n × n` matrices, given by its Lie algebra `t` as a real subspace
of the matrices. The exponential is the exponential of matrices.

Partial: `T` is a torus of complex `n × n` matrices, given by its Lie algebra `t`, and the
exponential is the exponential of matrices. A torus of a compact Lie group that is not given as
a group of matrices is not covered. -/
@[book "def:wint-cocharacter-lattice"]
def cocharacterLattice (t : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    Set (Matrix (Fin n) (Fin n) ℂ) :=
  {H | H ∈ t.map (mulI n) ∧ NormedSpace.exp ((2 * Real.pi * Complex.I) • H) = 1}

/-- **Definition (integral weights).** An analytically integral weight of `T` is an element of
`X^*(T) = {λ ∈ it* : λ(H) ∈ ℤ for all H ∈ X_*(T)}`.

In Lean: for a torus of matrices as in `cocharacterLattice`; a weight is a real linear form on
the space `it`.

Partial: The dominant weights, with `λ(α^∨) ≥ 0` for all positive roots `α`, are not defined
here. -/
@[book "def:wint-integral-weights"]
def integralWeights (t : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    Set (Module.Dual ℝ (t.map (mulI n))) :=
  {w | ∀ H : t.map (mulI n), (H : Matrix (Fin n) (Fin n) ℂ) ∈ cocharacterLattice t →
    ∃ m : ℤ, w H = m}

end Lattices

/-- **Definition (pattern).** A Gelfand-Tsetlin pattern with the top row
`λ = (λ₁, ..., λₙ)` is a triangle of integers with rows of the lengths `n, n - 1, ..., 1` and
with `λ` as the first row, in which any two neighboring rows satisfy
`λ₁ ≥ μ₁ ≥ λ₂ ≥ μ₂ ≥ ... ≥ μₙ₋₁ ≥ λₙ`.

In Lean: `x k i` is the entry at the place `i` of the row `k`, with rows and places counted from
`0`. The row `k` has the entries `x k i` with `i < n - k`; the other values of `x` play no
part. -/
@[book "def:wint-gelfand-tsetlin"]
def IsGelfandTsetlinPattern (n : ℕ) (top : ℕ → ℤ) (x : ℕ → ℕ → ℤ) : Prop :=
  (∀ i < n, x 0 i = top i) ∧
    ∀ k i, k + 1 < n → i + 1 < n - k → x (k + 1) i ≤ x k i ∧ x k (i + 1) ≤ x (k + 1) i

end Math3.G12
