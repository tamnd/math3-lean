/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Math3.C3.Ch01NormsConditioning
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 6: Eigenvalue Perturbation and Pseudospectra

This file states the chapter on the perturbation of eigenvalues. It covers:

* left eigenvectors,
* the departure from normality,
* canonical angles between subspaces,
* the pseudospectrum,
* the field of values and its first properties.

Not stated here: the theorems of Henrici, of Hoffman and Wielandt, of Kato and Temple, of Davis
and Kahan and of Kreiss, the residual bound, the three definitions of the pseudospectrum, the
pseudospectra of normal matrices, the elliptical range theorem and the theorem of Toeplitz and
Hausdorff. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Finset Matrix
open scoped ComplexOrder

namespace Math3.C3

/-- **Left eigenvector.** A left eigenvector of $A$ for the eigenvalue $\lambda$ is a nonzero
$y \in \mathbb{C}^n$ with $y^{*} A = \lambda y^{*}$. Equivalently, $A^{*} y = \bar{\lambda} y$.

In Lean: `EptLeftEigenvector A lam y`. The equivalent form is `ept_left_eigenvector_iff`. -/
@[book "def:ept-left-eigenvector"]
def EptLeftEigenvector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (y : Fin n → ℂ) :
    Prop :=
  y ≠ 0 ∧ star y ᵥ* A = lam • star y

/-- A left eigenvector for `lam` is an eigenvector of `Aᴴ` for the conjugate of `lam`. -/
theorem ept_left_eigenvector_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ)
    (y : Fin n → ℂ) : EptLeftEigenvector A lam y ↔ y ≠ 0 ∧ Aᴴ *ᵥ y = star lam • y := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have e := congrArg star h
    rwa [star_vecMul, star_star, star_smul, star_star] at e
  · have e := congrArg star h
    rwa [star_mulVec, conjTranspose_conjTranspose, star_smul, star_star] at e

/-- **Departure from normality.** The departure from normality of $A$ is
$\operatorname{dep}(A) = \lVert N \rVert_F$, where $A = Q (D + N) Q^{*}$ is a Schur form.

In Lean: `EptDeparture A d` says that `d` is the Frobenius norm of the strictly upper triangular
part `N` of some Schur form `A = Q (D + N) Qᴴ`, with `Q` unitary and `D` diagonal. -/
@[book "def:ept-departure"]
def EptDeparture {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (d : ℝ) : Prop :=
  ∃ Q ∈ unitaryGroup (Fin n) ℂ, ∃ D N : Matrix (Fin n) (Fin n) ℂ, D.IsDiag ∧
    (∀ i j, j ≤ i → N i j = 0) ∧ A = Q * (D + N) * Qᴴ ∧
    d = Real.sqrt (∑ i, ∑ j, ‖N i j‖ ^ 2)

/-- **Canonical angles.** Let $\cos \theta_1 \ge \dots \ge \cos \theta_k$ be the singular values
of $X^{*} Y$, with $0 \le \theta_1 \le \dots \le \theta_k \le \pi / 2$. The numbers $\theta_i$ are
the canonical angles between $\mathcal{X}$ and $\mathcal{Y}$. We write
$\Theta(\mathcal{X}, \mathcal{Y}) = \operatorname{diag}(\theta_1, \dots, \theta_k)$.

In Lean: `X` and `Y` are `n × k` matrices whose orthonormal columns span the two subspaces, and
the angles are the arc cosines of the singular values `condSingularValues (Xᴴ * Y)` of
Chapter 1, in the order of that function. -/
@[book "def:ept-canonical-angles"]
noncomputable def eptCanonicalAngles {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ) : Fin k → ℝ :=
  fun j => Real.arccos (condSingularValues (Xᴴ * Y) j)

/-- **Pseudospectrum.** Let $\varepsilon > 0$. The pseudospectrum $\Lambda_\varepsilon(A)$, or
$\varepsilon$-pseudospectrum, is the set of $z \in \mathbb{C}$ with
$\lVert (z I - A)^{-1} \rVert > 1 / \varepsilon$.

In Lean: for an element `a` of a complex normed algebra, such as the matrices with an operator
norm. The resolvent `resolvent a z` is `(z - a)⁻¹`; on the spectrum the norm of the inverse is
taken to be infinite, so the spectrum belongs to the set. -/
@[book "def:ept-pseudospectrum"]
noncomputable def eptPseudospectrum {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] (ε : ℝ)
    (a : 𝔸) : Set ℂ :=
  spectrum ℂ a ∪ {z | 1 / ε < ‖resolvent a z‖}

/-- **Field of values.** The field of values, or numerical range, of $A$ is the set
$$ W(A) = \{ x^{*} A x : x \in \mathbb{C}^n, \ \lVert x \rVert = 1 \} . $$

In Lean: `eptFieldOfValues A`, with `‖x‖ = 1` written as `x* x = 1`. -/
@[book "def:ept-field-of-values"]
def eptFieldOfValues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  {w | ∃ x : Fin n → ℂ, star x ⬝ᵥ x = 1 ∧ w = star x ⬝ᵥ A *ᵥ x}

theorem ept_fov_unitary_subset {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) :
    eptFieldOfValues (Uᴴ * A * U) ⊆ eptFieldOfValues A := by
  rintro w ⟨x, hx, rfl⟩
  refine ⟨U *ᵥ x, ?_, ?_⟩
  · rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
    exact hx
  · simp only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]

theorem ept_fov_affine_value {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (α β : ℂ)
    (x : Fin n → ℂ) (hx : star x ⬝ᵥ x = 1) :
    star x ⬝ᵥ (α • A + β • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x =
      α * (star x ⬝ᵥ A *ᵥ x) + β := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, hx, smul_eq_mul, smul_eq_mul, mul_one]

theorem ept_eigenvalue_mem_fov {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (v : Fin n → ℂ)
    (hv : v ≠ 0) (h : A *ᵥ v = μ • v) : μ ∈ eptFieldOfValues A := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ∑ i, ‖v i‖ ^ 2 := ⟨_, rfl⟩
  have hs : star v ⬝ᵥ v = (r : ℂ) := by
    simp only [hr, dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' (v i)
  have hr0 : r ≠ 0 := by
    intro h0
    apply hv
    apply dotProduct_star_self_eq_zero.mp
    rw [hs, h0, Complex.ofReal_zero]
  have hrpos : 0 < r := lt_of_le_of_ne (by rw [hr]; positivity) (Ne.symm hr0)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (Real.sqrt r)⁻¹ := ⟨_, rfl⟩
  have htr : t * (t * r) = 1 := by
    rw [ht, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hrpos.le, inv_mul_cancel₀ hr0]
  have hc : (t : ℂ) * (t * r) = 1 := by exact_mod_cast htr
  have hst : star (t : ℂ) = t := Complex.conj_ofReal t
  refine ⟨(t : ℂ) • v, ?_, ?_⟩
  · simp only [star_smul, hst, smul_dotProduct, dotProduct_smul, hs, smul_eq_mul]
    exact hc
  · simp only [mulVec_smul, h, star_smul, hst, smul_dotProduct, dotProduct_smul, hs,
      smul_eq_mul]
    linear_combination (-μ) * hc

/-- **Basic properties.** Let $A$ be an $n \times n$ matrix.
1. Every eigenvalue of $A$ lies in $W(A)$.
2. $W(A)$ is compact, $W(U^{*} A U) = W(A)$ for unitary $U$, and
$W(\alpha A + \beta I) = \alpha W(A) + \beta$ for complex $\alpha$ and $\beta$.
3. If $A$ is normal, $W(A)$ is the convex hull of the eigenvalues. If $A$ is Hermitian,
$W(A) = [\lambda_n, \lambda_1]$.

In Lean: the first part, and the invariance and the affine rule of the second part.

Partial: The compactness of the field of values and the third part are left out. -/
@[book "prop:ept-spectrum-in-field"]
theorem ept_spectrum_in_field {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → A *ᵥ v = μ • v → μ ∈ eptFieldOfValues A) ∧
      (∀ U ∈ unitaryGroup (Fin n) ℂ, eptFieldOfValues (Uᴴ * A * U) = eptFieldOfValues A) ∧
      (∀ α β : ℂ, eptFieldOfValues (α • A + β • (1 : Matrix (Fin n) (Fin n) ℂ)) =
        {w | ∃ z ∈ eptFieldOfValues A, w = α * z + β}) := by
  refine ⟨fun μ v hv h => ept_eigenvalue_mem_fov A μ v hv h, fun U hU => ?_, fun α β => ?_⟩
  · have h1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
    have h2 : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
    refine Set.Subset.antisymm (ept_fov_unitary_subset A U h1) ?_
    have h2' : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact h2
    have e : Uᴴᴴ * (Uᴴ * A * U) * Uᴴ = A := by
      rw [conjTranspose_conjTranspose,
        show U * (Uᴴ * A * U) * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) by simp only [Matrix.mul_assoc],
        h2, Matrix.one_mul, Matrix.mul_one]
    have := ept_fov_unitary_subset (Uᴴ * A * U) Uᴴ h2'
    rwa [e] at this
  · ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, ept_fov_affine_value A α β x hx⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (ept_fov_affine_value A α β x hx).symm⟩

end Math3.C3
