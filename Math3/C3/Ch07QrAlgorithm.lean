/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 7: The QR Algorithm

This file states the chapter on the QR algorithm for eigenvalues. It covers:

* unreduced Hessenberg matrices,
* the stall of the Rayleigh shift on a matrix of order 2,
* the first column of the double shift matrix and the algebra of two shifted steps,
* the real Schur form,
* the secular equation and the eigenvalues of a rank-one change of a diagonal matrix.

Not stated here: the Hessenberg reduction and the costs of the steps, the implicit Q theorem, the
quadratic convergence of the Rayleigh shift, the global convergence of the Wilkinson shift, the
Francis double shift step, deflation, the existence of the real Schur form and the cost of divide
and conquer. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Finset Matrix

namespace Math3.C3

/-- An upper Hessenberg matrix: `h i j = 0` whenever `i > j + 1`. -/
def QraUpperHessenberg {R : Type*} [Zero R] {n : ℕ} (H : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, (j : ℕ) + 1 < i → H i j = 0

/-- **Unreduced Hessenberg matrix.** An upper Hessenberg matrix $H$ is an unreduced Hessenberg
matrix if $h_{j + 1, j} \ne 0$ for $j = 1, \dots, n - 1$.

In Lean: `QraUnreduced H`, with the indices counted from 0. -/
@[book "def:qra-unreduced"]
def QraUnreduced {R : Type*} [Zero R] {n : ℕ} (H : Matrix (Fin n) (Fin n) R) : Prop :=
  QraUpperHessenberg H ∧ ∀ i j : Fin n, (i : ℕ) = j + 1 → H i j ≠ 0

/-- **The Rayleigh shift can stall.** Let $H$ have rows $(0, 1)$ and $(1, 0)$. With the Rayleigh
shift $s = h_{22} = 0$, the QR step gives $H' = H$, up to signs ($H' = D H D$ with
$D = \operatorname{diag}(\pm 1)$).

In Lean: since the shift is 0, the step factors `H = Q R` with `Q` orthogonal and `R` upper
triangular and forms `H' = R Q`. For every such factorization, `R Q = D H D` with
`D = diag(c, b)` and `c, b = ±1`. -/
@[book "prop:qra-rayleigh-fails"]
theorem qra_rayleigh_fails (Q R : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : Q ∈ orthogonalGroup (Fin 2) ℝ) (hR : R 1 0 = 0) (hQR : Q * R = !![0, 1; 1, 0]) :
    ∃ c b : ℝ, (c = 1 ∨ c = -1) ∧ (b = 1 ∨ b = -1) ∧
      R * Q = !![c, 0; 0, b] * !![0, 1; 1, 0] * !![c, 0; 0, b] := by
  have h1 := (mem_orthogonalGroup_iff (Fin 2) ℝ).mp hQ
  have h2 := (mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hQ
  have e00 : Q 0 0 * R 0 0 + Q 0 1 * R 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQR 0) 0
  have e01 : Q 0 0 * R 0 1 + Q 0 1 * R 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQR 0) 1
  have e10 : Q 1 0 * R 0 0 + Q 1 1 * R 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQR 1) 0
  have e11 : Q 1 0 * R 0 1 + Q 1 1 * R 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQR 1) 1
  have f00 : Q 0 0 * Q 0 0 + Q 0 1 * Q 0 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h1 0) 0
  have f01 : Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h1 0) 1
  have g00 : Q 0 0 * Q 0 0 + Q 1 0 * Q 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h2 0) 0
  rw [hR] at e00 e10
  have ha : Q 0 0 = 0 := by linear_combination (Q 1 0) * e00 - (Q 0 0) * e10
  have hb2 : Q 0 1 * Q 0 1 = 1 := by linear_combination f00 - (Q 0 0) * ha
  have hc2 : Q 1 0 * Q 1 0 = 1 := by linear_combination g00 - (Q 0 0) * ha
  have hd : Q 1 1 = 0 := by
    linear_combination (Q 0 1) * f01 - (Q 1 1) * hb2 - (Q 0 1 * Q 1 0) * ha
  have hr01 : R 0 1 = 0 := by
    linear_combination (Q 1 0) * e11 - (R 0 1) * hc2 - (Q 1 0 * R 1 1) * hd
  have hr00 : R 0 0 = Q 1 0 := by linear_combination (Q 1 0) * e10 - (R 0 0) * hc2
  have hr11 : R 1 1 = Q 0 1 := by
    linear_combination (Q 0 1) * e01 - (R 1 1) * hb2 - (Q 0 1 * R 0 1) * ha
  refine ⟨Q 1 0, Q 0 1, mul_self_eq_one_iff.mp hc2, mul_self_eq_one_iff.mp hb2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hd, hR, hr00, hr01, hr11, mul_comm]
  ring

/-- The double shift matrix `M = H² - s H + t I`. -/
def qraDoubleShift {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  H * H - s • H + t • 1

theorem qra_sq_col0 {n : ℕ} (H : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)
    (hH : QraUpperHessenberg H) (i : Fin (n + 3)) :
    (H * H) i 0 = H i 0 * H 0 0 + H i 1 * H 1 0 := by
  have hz : ∑ k : Fin (n + 1), H i k.succ.succ * H k.succ.succ 0 = 0 :=
    Finset.sum_eq_zero fun k _ => by
      rw [hH _ 0 (by simp only [Fin.val_zero, Fin.val_succ]; omega), mul_zero]
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, hz, add_zero,
    Fin.succ_zero_eq_one']

/-- Two QR steps with the shifts `σ₁` and `σ₂`: `H - σ₁ I = Q₁ R₁`, `H₁ = R₁ Q₁ + σ₁ I`,
`H₁ - σ₂ I = Q₂ R₂` and `H₂ = R₂ Q₂ + σ₂ I`, with unitary `Q₁` and `Q₂`. Then
`(Q₁ Q₂)(R₂ R₁) = (H - σ₁ I)(H - σ₂ I)` and `H₂ = (Q₁ Q₂)ᴴ H (Q₁ Q₂)`. -/
theorem qra_two_steps {n : ℕ} (H Q₁ R₁ Q₂ R₂ H₁ H₂ : Matrix (Fin n) (Fin n) ℂ) (σ₁ σ₂ : ℂ)
    (hQ₁ : Q₁ᴴ * Q₁ = 1) (hQ₂ : Q₂ᴴ * Q₂ = 1) (h₁ : H - σ₁ • 1 = Q₁ * R₁)
    (h₁' : H₁ = R₁ * Q₁ + σ₁ • 1) (h₂ : H₁ - σ₂ • 1 = Q₂ * R₂) (h₂' : H₂ = R₂ * Q₂ + σ₂ • 1) :
    (Q₁ * Q₂) * (R₂ * R₁) = H * H - (σ₁ + σ₂) • H + (σ₁ * σ₂) • 1 ∧
      H₂ = (Q₁ * Q₂)ᴴ * H * (Q₁ * Q₂) := by
  have hH : H = Q₁ * R₁ + σ₁ • 1 := by rw [← h₁, sub_add_cancel]
  have hH₁ : H₁ = Q₂ * R₂ + σ₂ • 1 := by rw [← h₂, sub_add_cancel]
  have hQR₂ : Q₂ * R₂ = R₁ * Q₁ + (σ₁ - σ₂) • 1 := by
    rw [← h₂, h₁', sub_smul]
    abel
  have e₁ : H₁ = Q₁ᴴ * H * Q₁ := by
    rw [h₁', hH]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, hQ₁, Matrix.one_mul]
  have e₂ : H₂ = Q₂ᴴ * H₁ * Q₂ := by
    rw [h₂', hH₁]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, hQ₂, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · calc (Q₁ * Q₂) * (R₂ * R₁) = Q₁ * (Q₂ * R₂) * R₁ := by simp only [Matrix.mul_assoc]
      _ = Q₁ * (R₁ * Q₁ + (σ₁ - σ₂) • 1) * R₁ := by rw [hQR₂]
      _ = (Q₁ * R₁) * (Q₁ * R₁) + (σ₁ - σ₂) • (Q₁ * R₁) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.mul_assoc]
      _ = H * H - (σ₁ + σ₂) • H + (σ₁ * σ₂) • 1 := by
        rw [hH]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul]
        module
  · rw [e₂, e₁, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- **Two shifts in real arithmetic.** Let $H$ be real upper Hessenberg, and let $s$ and $t$ be
real. The matrix $M = H^{2} - s H + t I = (H - \sigma_1 I)(H - \sigma_2 I)$ is real, and its first
column is
$$ M e_1 = \bigl( h_{11}^{2} + h_{12} h_{21} - s h_{11} + t , \; h_{21} (h_{11} + h_{22} - s) ,
\; h_{21} h_{32} , \; 0 , \dots , 0 \bigr)^{\mathsf T} . $$
If neither shift is an eigenvalue of $H$, two QR steps with the shifts $\sigma_1$ and $\sigma_2$
give $Q^{\mathsf T} H Q$, where $M = Q R$ is a real QR factorization.

In Lean: for a real Hessenberg matrix of order at least 3, `M = qraDoubleShift H s t` is a real
matrix by its type and has the first column above, with the indices counted from 0. For the two
steps, `qra_two_steps` shows that two QR steps with the shifts `σ₁` and `σ₂` give
`(Q₁ Q₂)ᴴ H (Q₁ Q₂)`, where `(Q₁ Q₂)(R₂ R₁) = (H - σ₁ I)(H - σ₂ I)` is a QR factorization of `M`
when `s = σ₁ + σ₂` and `t = σ₁ σ₂`.

Partial: The statement that the unitary factor `Q₁ Q₂` may be taken real, which follows from the
uniqueness of the QR factorization when neither shift is an eigenvalue, is left out. -/
@[book "prop:qra-double-shift-real"]
theorem qra_double_shift_real {n : ℕ} (H : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)
    (hH : QraUpperHessenberg H) (s t : ℝ) :
    qraDoubleShift H s t 0 0 = H 0 0 ^ 2 + H 0 1 * H 1 0 - s * H 0 0 + t ∧
      qraDoubleShift H s t 1 0 = H 1 0 * (H 0 0 + H 1 1 - s) ∧
      qraDoubleShift H s t 2 0 = H 1 0 * H 2 1 ∧
      ∀ i : Fin (n + 3), 3 ≤ (i : ℕ) → qraDoubleShift H s t i 0 = 0 := by
  have hcol : ∀ i, qraDoubleShift H s t i 0 = H i 0 * H 0 0 + H i 1 * H 1 0 - s * H i 0 +
      t * (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) i 0 := fun i => by
    rw [qraDoubleShift, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
      qra_sq_col0 H hH i, smul_eq_mul, smul_eq_mul]
  have h10 : (1 : Fin (n + 3)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have h2v : ((2 : Fin (n + 3)) : ℕ) = 2 := Nat.mod_eq_of_lt (show 2 < n + 3 by omega)
  have h20 : (2 : Fin (n + 3)) ≠ 0 := Fin.ne_of_val_ne (by rw [h2v]; simp)
  refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
  · rw [hcol, one_apply_eq]
    ring
  · rw [hcol, one_apply_ne h10]
    ring
  · rw [hcol, one_apply_ne h20, hH 2 0 (by rw [h2v]; simp)]
    ring
  · have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
    have hv1 : ((1 : Fin (n + 3)) : ℕ) = 1 := by simp
    rw [hcol, one_apply_ne hi0, hH i 0 (by simp only [Fin.val_zero]; omega),
      hH i 1 (by omega)]
    ring

/-- **Real Schur form.** A real Schur form of a real $n \times n$ matrix $A$ is a factorization
$A = Z T Z^{\mathsf T}$ with $Z$ real orthogonal and $T$ real block upper triangular. Each
diagonal block of $T$ is of order 1, or of order 2 with a pair of complex conjugate eigenvalues.

In Lean: `QraRealSchur A Z T`. The matrix `T` is quasi-triangular: it is upper Hessenberg, no two
neighbouring subdiagonal entries are both nonzero, and a nonzero subdiagonal entry `t (j+1) j`
marks a block of order 2 whose eigenvalues are not real, that is, whose discriminant
`(t j j - t (j+1) (j+1))² + 4 t j (j+1) t (j+1) j` is negative. -/
@[book "def:qra-real-schur"]
def QraRealSchur {n : ℕ} (A Z T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Z ∈ orthogonalGroup (Fin n) ℝ ∧ A = Z * T * Zᵀ ∧ QraUpperHessenberg T ∧
    (∀ j k l : Fin n, (k : ℕ) = j + 1 → (l : ℕ) = k + 1 → T k j = 0 ∨ T l k = 0) ∧
    ∀ j k : Fin n, (k : ℕ) = j + 1 → T k j ≠ 0 →
      (T j j - T k k) ^ 2 + 4 * T j k * T k j < 0

/-- **Secular equation.** Let $D = \operatorname{diag}(d_1, \dots, d_n)$, $z \in \mathbb{R}^n$ and
$\rho \ne 0$. The secular function of $D + \rho z z^{\mathsf T}$ is
$$ f(\lambda) = 1 + \rho \sum_{i = 1}^{n} \frac{z_i^{2}}{d_i - \lambda} , $$
and $f(\lambda) = 0$ is the secular equation.

In Lean: `qraSecular d z ρ lam` is `f(lam)`. -/
@[book "def:qra-secular"]
noncomputable def qraSecular {n : ℕ} (d z : Fin n → ℝ) (ρ lam : ℝ) : ℝ :=
  1 + ρ * ∑ i, z i ^ 2 / (d i - lam)

theorem qra_rank_one_apply {n : ℕ} (d z v : Fin n → ℝ) (ρ : ℝ) (i : Fin n) :
    ((diagonal d + ρ • vecMulVec z z) *ᵥ v) i = d i * v i + ρ * (z i * (z ⬝ᵥ v)) := by
  rw [add_mulVec, Pi.add_apply, mulVec_diagonal, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  congr 2
  simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc]

/-- **Eigenvalues of a rank-one change.** Let $n \ge 2$, let $d_1 < d_2 < \dots < d_n$, let every
$z_i \ne 0$, and let $\rho > 0$. The eigenvalues of $D + \rho z z^{\mathsf T}$ are the $n$ roots
$\lambda_1 < \dots < \lambda_n$ of the secular equation, and they interlace with the $d_i$:
$$ d_1 < \lambda_1 < d_2 < \lambda_2 < \dots < d_n < \lambda_n < d_n + \rho \lVert z \rVert^{2} . $$
An eigenvector for $\lambda_i$ is $(D - \lambda_i I)^{-1} z$.

In Lean: no eigenvalue of `D + ρ z zᵀ` is one of the `d i`; a number `lam` other than the `d i`
is an eigenvalue exactly when it is a root of the secular equation; and then
`(D - lam I)⁻¹ z` is an eigenvector.

Partial: The count of the roots and the interlacing are left out. -/
@[book "thm:qra-secular"]
theorem qra_secular {n : ℕ} (d z : Fin n → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hd : StrictMono d)
    (hz : ∀ i, z i ≠ 0) :
    (∀ (lam : ℝ) (v : Fin n → ℝ), v ≠ 0 →
        (diagonal d + ρ • vecMulVec z z) *ᵥ v = lam • v → ∀ i, lam ≠ d i) ∧
      (∀ lam : ℝ, (∀ i, lam ≠ d i) →
        ((∃ v : Fin n → ℝ, v ≠ 0 ∧ (diagonal d + ρ • vecMulVec z z) *ᵥ v = lam • v) ↔
          qraSecular d z ρ lam = 0)) ∧
      (∀ lam : ℝ, (∀ i, lam ≠ d i) → qraSecular d z ρ lam = 0 →
        (diagonal d + ρ • vecMulVec z z) *ᵥ (fun i => z i / (d i - lam)) =
          lam • fun i => z i / (d i - lam)) := by
  have eqn : ∀ (lam : ℝ) (v : Fin n → ℝ), (diagonal d + ρ • vecMulVec z z) *ᵥ v = lam • v →
      ∀ i, (d i - lam) * v i + ρ * (z i * (z ⬝ᵥ v)) = 0 := fun lam v h i => by
    have := congrFun h i
    rw [qra_rank_one_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination this
  have vec : ∀ lam : ℝ, (∀ i, lam ≠ d i) → qraSecular d z ρ lam = 0 →
      (diagonal d + ρ • vecMulVec z z) *ᵥ (fun i => z i / (d i - lam)) =
        lam • fun i => z i / (d i - lam) := by
    intro lam hne hf
    have hS : z ⬝ᵥ (fun i => z i / (d i - lam)) = ∑ i, z i ^ 2 / (d i - lam) :=
      Finset.sum_congr rfl fun i _ => by ring
    have hρS : ρ * ∑ i, z i ^ 2 / (d i - lam) = -1 := by
      unfold qraSecular at hf
      linarith
    funext i
    have hD : d i - lam ≠ 0 := sub_ne_zero.mpr (hne i).symm
    have key : z i / (d i - lam) * (d i - lam) = z i := div_mul_cancel₀ (z i) hD
    rw [qra_rank_one_apply, Pi.smul_apply, smul_eq_mul, hS,
      show ρ * (z i * ∑ i, z i ^ 2 / (d i - lam)) = z i * (ρ * ∑ i, z i ^ 2 / (d i - lam)) by
        ring, hρS]
    linear_combination key
  refine ⟨fun lam v hv h k hk => ?_, fun lam hne => ⟨fun hex => ?_, fun hf => ?_⟩, vec⟩
  · have e := eqn lam v h
    have hs : z ⬝ᵥ v = 0 := by
      have := e k
      rw [hk, sub_self, zero_mul, zero_add] at this
      exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hρ.ne')).resolve_left (hz k)
    have hvi : ∀ i, i ≠ k → v i = 0 := fun i hi => by
      have := e i
      rw [hs, mul_zero, mul_zero, add_zero] at this
      refine (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ?_)
      rw [hk]
      exact hd.injective.ne hi
    have hvk : v k = 0 := by
      rw [dotProduct, Finset.sum_eq_single k (fun i _ hi => by rw [hvi i hi, mul_zero])
        (fun h => absurd (Finset.mem_univ k) h)] at hs
      exact (mul_eq_zero.mp hs).resolve_left (hz k)
    apply hv
    funext i
    by_cases hi : i = k
    · rw [hi]
      exact hvk
    · exact hvi i hi
  · obtain ⟨v, hv, h⟩ := hex
    have e := eqn lam v h
    have hdi : ∀ i, d i - lam ≠ 0 := fun i => sub_ne_zero.mpr (hne i).symm
    obtain ⟨s, hs⟩ : ∃ s, s = z ⬝ᵥ v := ⟨_, rfl⟩
    have hv' : ∀ i, v i = -(ρ * (z i * s)) / (d i - lam) := fun i => by
      rw [eq_div_iff (hdi i), hs]
      linear_combination e i
    have hs0 : s ≠ 0 := by
      intro h0
      apply hv
      funext i
      rw [hv' i, h0]
      simp
    have hsum : s = -(ρ * s) * ∑ i, z i ^ 2 / (d i - lam) :=
      calc s = ∑ i, z i * v i := hs
        _ = ∑ i, -(ρ * s) * (z i ^ 2 / (d i - lam)) :=
          Finset.sum_congr rfl fun i _ => by rw [hv' i]; ring
        _ = -(ρ * s) * ∑ i, z i ^ 2 / (d i - lam) := by rw [Finset.mul_sum]
    have hprod : s * qraSecular d z ρ lam = 0 := by
      unfold qraSecular
      linear_combination hsum
    exact (mul_eq_zero.mp hprod).resolve_left hs0
  · refine ⟨fun i => z i / (d i - lam), fun h0 => ?_, vec lam hne hf⟩
    have hz0 : ∀ i, z i = 0 := fun i =>
      (div_eq_zero_iff.mp (congrFun h0 i)).resolve_right (sub_ne_zero.mpr (hne i).symm)
    unfold qraSecular at hf
    simp [hz0] at hf

end Math3.C3
