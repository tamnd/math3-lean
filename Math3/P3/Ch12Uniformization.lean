/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Math3.Core

/-!
# P3 Chapter 12: uniformization of a rate matrix on a finite set

This module proves `exp(tQ) = e^{-θt} ∑ (θt)^n / n! K^n` with `K = I + Q / θ`, for a rate matrix
`Q` on a finite set. `Math3.P3.Ch12ContinuousTime` uses it for the matrix `e^{tQ}`. The statement
belongs to Chapter 6 of P4, which has it as `Math3.P4.uniformization_book`. The proof is here
because P4 requires P3, so P3 cannot import a module of P4.
-/

namespace Math3.P3

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Proposition (uniformization).** Let `0 < θ < ∞` and `q(x) ≤ θ` for all `x`. Then
`K = I + Q / θ` is a stochastic matrix, and `P_t = ∑_{n=0}^∞ e^{-θt} (θt)^n / n! K^n`.

In Lean: The set `S` is finite, `Q` is a rate matrix (entries `≥ 0` off the diagonal and rows of sum
`0`) with `q(x) = -Q(x, x) ≤ θ`, and `P_t` is taken as the matrix exponential `exp(tQ)`. The matrix
`K` has entries `≥ 0` and rows of sum `1`, and `exp(tQ) = e^{-tθ} ∑_n ((tθ)^n / n!) K^n`.

Partial: Infinite sets `S` are left out. That `exp(tQ)` is the transition matrix of the minimal
chain is left out too. -/
theorem uniformization (Q : Matrix S S ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hQ0 : ∀ x y, x ≠ y → 0 ≤ Q x y) (hQ1 : ∀ x, ∑ y, Q x y = 0) (hq : ∀ x, -Q x x ≤ θ)
    (t : ℝ) :
    (∀ x y, 0 ≤ (1 + θ⁻¹ • Q) x y) ∧ (∀ x, ∑ y, (1 + θ⁻¹ • Q) x y = 1) ∧
      NormedSpace.exp (t • Q) = Real.exp (-(t * θ)) •
        ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * (t * θ) ^ n) • (1 + θ⁻¹ • Q) ^ n := by
  have hθ' := hθ.ne'
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs with h
    · subst h
      have h1 := mul_le_mul_of_nonneg_left (hq x) (inv_nonneg.2 hθ.le)
      rw [inv_mul_cancel₀ hθ', mul_neg] at h1
      linarith
    · simpa using mul_nonneg (inv_nonneg.2 hθ.le) (hQ0 x y h)
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hQ1, mul_zero, add_zero]
    simp [Matrix.one_apply]
  · have hK : t • Q = (t * θ) • (1 + θ⁻¹ • Q) + (-(t * θ)) • (1 : Matrix S S ℝ) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ'
      linear_combination (-(t * Q i j)) * h1
    have hB : NormedSpace.exp ((-(t * θ)) • (1 : Matrix S S ℝ)) = Real.exp (-(t * θ)) • 1 := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal,
        Pi.exp_def, Real.exp_eq_exp_ℝ]
    rw [hK, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), hB,
      Matrix.mul_smul, mul_one, congr_fun (NormedSpace.exp_eq_tsum ℝ) _]
    simp_rw [smul_pow, smul_smul]

end Math3.P3
