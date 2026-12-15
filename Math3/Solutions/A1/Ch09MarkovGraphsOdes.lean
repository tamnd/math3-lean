/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A1.Ch09MarkovGraphsOdes

/-!
# A1 Linear Algebra, Chapter 9: solutions

The solutions of the Lean exercises of Chapter 9 of A1 Linear Algebra. Each proof here is
complete.
-/

open Matrix Finset

namespace Math3.Solutions.A1

open Math3.A1

/-- Solution of the exercise `exr:mk-stochastic-proof`. Entry `j` of `Pᵀ 1` is the sum of column
`j` of `P`. For `Pᵀ w = λ w`, entry `i` with `|w_i|` largest gives
`|λ| |w_i| ≤ ∑_j p_ji |w_j| ≤ |w_i|`. The matrices `λ I - Pᵀ` and `λ I - P` are transposes of each
other, so they have the same determinant. -/
@[book "exr:mk-stochastic-proof"]
theorem mkStochasticProof : Math3.Exercises.A1.MkStochasticProof := by
  intro n P hP
  refine ⟨?_, fun c w hw hcw => ?_, fun c => ?_⟩
  · funext j
    simp [mulVec, dotProduct, hP.2 j]
  · obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    have : Nonempty (Fin n) := ⟨j₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => ‖w j‖
    have hwi : 0 < ‖w i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hj₀) (hi j₀)
    have h1 : ‖c‖ * ‖w i‖ ≤ 1 * ‖w i‖ :=
      calc ‖c‖ * ‖w i‖ = ‖(Pᵀ.map ((↑) : ℝ → ℂ) *ᵥ w) i‖ := by
            rw [hcw, Pi.smul_apply, smul_eq_mul, norm_mul]
        _ = ‖∑ j, (P j i : ℂ) * w j‖ := rfl
        _ ≤ ∑ j, ‖(P j i : ℂ) * w j‖ := norm_sum_le _ _
        _ ≤ ∑ j, P j i * ‖w i‖ := sum_le_sum fun j _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.1 j i)]
            exact mul_le_mul_of_nonneg_left (hi j) (hP.1 j i)
        _ = 1 * ‖w i‖ := by rw [← sum_mul, hP.2 i]
    exact le_of_mul_le_mul_right h1 hwi
  · have h : c • (1 : Matrix (Fin n) (Fin n) ℂ) - Pᵀ.map ((↑) : ℝ → ℂ) =
        (c • 1 - P.map ((↑) : ℝ → ℂ))ᵀ := by
      rw [transpose_sub, transpose_smul, transpose_one, transpose_map]
    rw [isEigenvalue_iff_eval_charPoly, isEigenvalue_iff_eval_charPoly, charPoly_eval,
      charPoly_eval, h, det_transpose]

/-- A matrix with `A² = 0` has the exponential `I + A`. -/
theorem matrixExp_of_mul_self_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A * A = 0) :
    matrixExp A = 1 + A := by
  rw [matrixExp, tsum_eq_sum (s := range 2)]
  · simp [sum_range_succ]
  · intro k hk
    have h2 : 2 ≤ k := by simp only [mem_range, not_lt] at hk; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [pow_add, sq, h, zero_mul, smul_zero]

/-- Solution of the exercise `exr:dyn-exp-sum`. Here `e^A = I + A` and `e^B = I + B`, so
`e^A e^B = [2, 1; 1, 1]`. The matrix `C = A + B` commutes with `e^C`, but not with
`[2, 1; 1, 1]`, so `e^C ≠ e^A e^B`. For commuting `A` and `B`, the matrices `tA` and `tB`
commute, and Mathlib's `Matrix.exp_add_of_commute` applies. -/
@[book "exr:dyn-exp-sum"]
theorem dynExpSum : Math3.Exercises.A1.DynExpSum := by
  refine ⟨fun h => ?_, fun n A B hAB t => ?_⟩
  · have hA : matrixExp !![(0 : ℝ), 1; 0, 0] = 1 + !![0, 1; 0, 0] :=
      matrixExp_of_mul_self_eq_zero (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    have hB : matrixExp !![(0 : ℝ), 0; 1, 0] = 1 + !![0, 0; 1, 0] :=
      matrixExp_of_mul_self_eq_zero (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    have hcomm : (!![0, 1; 0, 0] + !![0, 0; 1, 0]) *
          matrixExp (!![(0 : ℝ), 1; 0, 0] + !![0, 0; 1, 0]) =
        matrixExp (!![(0 : ℝ), 1; 0, 0] + !![0, 0; 1, 0]) * (!![0, 1; 0, 0] + !![0, 0; 1, 0]) := by
      rw [matrixExp_eq_exp]
      exact (Commute.refl _).exp_right.eq
    rw [h, hA, hB] at hcomm
    have h01 := congr_fun (congr_fun hcomm 0) 1
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01
  · have h : Commute (t • A) (t • B) := ((show Commute A B from hAB).smul_left t).smul_right t
    rw [matrixExp_eq_exp, matrixExp_eq_exp, matrixExp_eq_exp, smul_add]
    exact Matrix.exp_add_of_commute _ _ h

end Math3.Solutions.A1
