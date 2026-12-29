/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Math3.N23.Ch02Stirling

/-!
# N23 Chapter 2: the size of the gamma function

Two consequences of Stirling's formula in the slit plane, from Chapter 2 of N23 Special Functions,
Asymptotics and Approximation: the modulus of `Γ(σ + i t)` for `|t| → ∞`, and the quotient
`Γ(z + a) / Γ(z + b)` for `z → ∞` in a sector around the positive half-line.
-/

namespace Math3.N23

open Set Filter Topology
open scoped Real ComplexConjugate

/-! ## Elementary bounds -/

theorem abs_exp_sub_one_le_mul_exp (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have h0 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp h))]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos x]
  · rw [abs_of_neg h, abs_of_nonpos (sub_nonpos.2 (Real.exp_le_one_iff.2 h.le))]
    rw [abs_of_neg h] at h0
    have h1 := Real.add_one_le_exp x
    nlinarith

theorem norm_log_one_add_sub_taylor_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖ ≤ ‖w‖ ^ 3 := by
  have h1 := Complex.norm_log_sub_logTaylor_le 2 (z := w) (by linarith)
  have h2 : Complex.logTaylor (2 + 1) w = w - w ^ 2 / 2 := by
    simp only [Complex.logTaylor, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have h4 : 0 ≤ ‖w‖ ^ 3 := by positivity
  rw [Nat.cast_ofNat, div_le_iff₀ (by norm_num)]
  change ‖w‖ ^ 3 * (1 - ‖w‖)⁻¹ ≤ ‖w‖ ^ 3 * (2 + 1)
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

theorem norm_log_one_add_sub_le_of_re {w : ℂ} (hw : w.re = 0) :
    ‖Complex.log (1 + w) - w‖ ≤ 12 * ‖w‖ ^ 2 := by
  rcases le_or_gt ‖w‖ (1 / 2) with h | h
  · refine (Complex.norm_log_one_add_sub_self_le (by linarith)).trans ?_
    have h3 : (1 - ‖w‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖w‖), sq_nonneg ‖w‖]
  · have h1 : 1 ≤ ‖1 + w‖ := by
      have h2 := Complex.abs_re_le_norm (1 + w)
      rwa [Complex.add_re, Complex.one_re, hw, add_zero, abs_one] at h2
    have h2 : ‖1 + w‖ ≤ 1 + ‖w‖ := (norm_add_le _ _).trans_eq (by rw [norm_one])
    have h3 : |Real.log ‖1 + w‖| ≤ ‖w‖ := by
      rw [abs_of_nonneg (Real.log_nonneg h1)]
      linarith [Real.log_le_sub_one_of_pos (one_pos.trans_le h1)]
    have h4 : |(1 + w).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by
      rw [Complex.add_re, Complex.one_re, hw, add_zero]
      exact one_pos))
    have h5 : ‖Complex.log (1 + w)‖ ≤ ‖w‖ + 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.log_re, Complex.log_im]
      linarith [Real.pi_le_four]
    refine (norm_sub_le _ _).trans ?_
    nlinarith

/-! ## The modulus on vertical lines -/

/-- `Log (σ + i t) = log t + i π / 2 + Log (1 - i σ / t)` for `t > 0`. -/
theorem log_vertical (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    Complex.log (σ + t * Complex.I) = (Real.log t : ℂ) + π / 2 * Complex.I +
      Complex.log (1 + -(((σ / t : ℝ) : ℂ) * Complex.I)) := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hre : (1 + -(((σ / t : ℝ) : ℂ) * Complex.I)).re = 1 := by simp
  have h1 : 1 + -(((σ / t : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    exact zero_ne_one hre
  have h2 : (σ + t * Complex.I : ℂ) =
      (t : ℂ) * (Complex.I * (1 + -(((σ / t : ℝ) : ℂ) * Complex.I))) := by
    have h3 : (t : ℂ) * ((σ / t : ℝ) : ℂ) = σ := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ ht.ne']
    linear_combination (-1 : ℂ) * h3 + (t : ℂ) * ((σ / t : ℝ) : ℂ) * Complex.I_sq
  have h4 : |(1 + -(((σ / t : ℝ) : ℂ) * Complex.I)).arg| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hre]; exact one_pos))
  obtain ⟨h5, h6⟩ := abs_lt.1 h4
  rw [h2, Complex.log_ofReal_mul ht (mul_ne_zero Complex.I_ne_zero h1),
    Complex.log_mul Complex.I_ne_zero h1 (by
      rw [Complex.arg_I]
      exact ⟨by linarith [Real.pi_pos], by linarith⟩), Complex.log_I, add_assoc]

/-- The real part of the leading terms on a vertical line. -/
theorem stirling_leading_vertical (σ : ℝ) {t : ℝ} (ht : 0 < t) (Λ R : ℂ) :
    ((σ + t * Complex.I - 1 / 2) * ((Real.log t : ℂ) + π / 2 * Complex.I + Λ) -
      (σ + t * Complex.I) + 1 / 2 * (Real.log (2 * π) : ℂ) + R).re =
    (σ - 1 / 2) * Real.log t - π * t / 2 + 1 / 2 * Real.log (2 * π) +
      ((σ + t * Complex.I - 1 / 2) * (Λ - -(((σ / t : ℝ) : ℂ) * Complex.I)) +
        (σ - 1 / 2) * -(((σ / t : ℝ) : ℂ) * Complex.I) + R).re := by
  have h3 : (t : ℂ) * ((σ / t : ℝ) : ℂ) = σ := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ ht.ne']
  have h1 : (σ + t * Complex.I - 1 / 2) * ((Real.log t : ℂ) + π / 2 * Complex.I + Λ) -
      (σ + t * Complex.I) + 1 / 2 * (Real.log (2 * π) : ℂ) + R =
      (((σ - 1 / 2) * Real.log t - π * t / 2 + 1 / 2 * Real.log (2 * π) : ℝ) : ℂ) +
      ((t * Real.log t + (σ - 1 / 2) * (π / 2) - t : ℝ) : ℂ) * Complex.I +
      ((σ + t * Complex.I - 1 / 2) * (Λ - -(((σ / t : ℝ) : ℂ) * Complex.I)) +
        (σ - 1 / 2) * -(((σ / t : ℝ) : ℂ) * Complex.I) + R) := by
    generalize ((σ / t : ℝ) : ℂ) = q at h3 ⊢
    push_cast
    linear_combination h3 + ((t : ℂ) * π / 2 - t * q) * Complex.I_sq
  rw [h1, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re,
    mul_zero, add_zero]

theorem norm_vertical_remainder_le {M σ t : ℝ} (hσ : |σ| ≤ M) (ht : 1 ≤ t) :
    ‖stirlingRemainder 1 (σ + t * Complex.I)‖ ≤
      |(bernoulli 2 : ℝ)| / 2 * (2 * (1 + M)) ^ 2 / t := by
  have ht0 : 0 < t := one_pos.trans_le ht
  have hM : 0 ≤ M := (abs_nonneg σ).trans hσ
  set z : ℂ := σ + t * Complex.I with hz
  have him : z.im = t := by simp [hz]
  have hs : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (by
    rw [him]
    exact ht0.ne'))
  have hn1 : t ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    rwa [him, abs_of_pos ht0] at h
  have hn2 : ‖z‖ ≤ (1 + M) * t := by
    have h : ‖z‖ ≤ |σ| + t := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg ht0.le]
    nlinarith
  have hn0 : 0 < ‖z‖ := ht0.trans_le hn1
  have hc := cos_half_arg_pos hs
  have h1 : 1 / Real.cos (z.arg / 2) ≤ 2 * (1 + M) := by
    have h2 := Complex.sin_arg z
    rw [him, show z.arg = 2 * (z.arg / 2) by ring, Real.sin_two_mul, eq_div_iff hn0.ne'] at h2
    rw [div_le_iff₀ hc]
    have h3 : t ≤ 2 * Real.cos (z.arg / 2) * ((1 + M) * t) := by
      calc t = 2 * Real.sin (z.arg / 2) * Real.cos (z.arg / 2) * ‖z‖ := h2.symm
        _ ≤ 2 * Real.cos (z.arg / 2) * ‖z‖ := by
            refine mul_le_mul_of_nonneg_right ?_ hn0.le
            nlinarith [Real.sin_le_one (z.arg / 2)]
        _ ≤ 2 * Real.cos (z.arg / 2) * ((1 + M) * t) :=
            mul_le_mul_of_nonneg_left hn2 (by positivity)
    have h4 : 1 * t ≤ 2 * (1 + M) * Real.cos (z.arg / 2) * t := by linarith
    exact le_of_mul_le_mul_right h4 ht0
  have h5 := (((eums_stirling (m := 1) le_rfl).1 z hs).2.2)
  rw [Nat.cast_one, mul_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, mul_one,
    show 2 - 1 = 1 from rfl, pow_one] at h5
  refine h5.trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 2) ht0 hn1

theorem norm_vertical_error_le {M σ t : ℝ} (hσ : |σ| ≤ M) (ht : 1 ≤ t) :
    ‖(σ + t * Complex.I - 1 / 2) * (Complex.log (1 + -(((σ / t : ℝ) : ℂ) * Complex.I)) -
        -(((σ / t : ℝ) : ℂ) * Complex.I)) +
      (σ - 1 / 2) * -(((σ / t : ℝ) : ℂ) * Complex.I) +
      stirlingRemainder 1 (σ + t * Complex.I)‖ ≤
    ((M + 3 / 2) * (12 * M ^ 2) + (M + 1 / 2) * M +
      |(bernoulli 2 : ℝ)| / 2 * (2 * (1 + M)) ^ 2) / t := by
  have ht0 : 0 < t := one_pos.trans_le ht
  have hM : 0 ≤ M := (abs_nonneg σ).trans hσ
  have hR := norm_vertical_remainder_le hσ ht
  have hw : ‖-(((σ / t : ℝ) : ℂ) * Complex.I)‖ ≤ M / t := by
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos ht0]
    exact div_le_div_of_nonneg_right hσ ht0.le
  have hre : (-(((σ / t : ℝ) : ℂ) * Complex.I)).re = 0 := by simp
  generalize -(((σ / t : ℝ) : ℂ) * Complex.I) = w at hw hre ⊢
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
  have hσn : ‖(σ : ℂ) - 1 / 2‖ ≤ M + 1 / 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hhalf, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hz : ‖(σ + t * Complex.I - 1 / 2 : ℂ)‖ ≤ (M + 3 / 2) * t := by
    have h : (σ + t * Complex.I - 1 / 2 : ℂ) = (σ - 1 / 2) + t * Complex.I := by ring
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    nlinarith
  have hL : ‖Complex.log (1 + w) - w‖ ≤ 12 * (M / t) ^ 2 :=
    (norm_log_one_add_sub_le_of_re hre).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by norm_num))
  have h1 : ‖(σ + t * Complex.I - 1 / 2) * (Complex.log (1 + w) - w)‖ ≤
      (M + 3 / 2) * (12 * M ^ 2) / t := by
    rw [norm_mul]
    refine (mul_le_mul hz hL (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have h2 : ‖((σ : ℂ) - 1 / 2) * w‖ ≤ (M + 1 / 2) * M / t := by
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul hσn hw (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [add_div, add_div]
  exact add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) hR

theorem exists_norm_gamma_vertical_pos (M : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ σ t : ℝ, |σ| ≤ M → 1 ≤ t →
    ∃ ρ : ℝ, |ρ| ≤ K / t ∧ ‖Complex.Gamma (σ + t * Complex.I)‖ =
      √(2 * π) * t ^ (σ - 1 / 2) * Real.exp (-(π * t / 2)) * (1 + ρ) := by
  rcases lt_or_ge M 0 with hM | hM
  · exact ⟨0, le_rfl, fun σ t hσ _ => absurd (abs_nonneg σ) (not_le.2 (hσ.trans_lt hM))⟩
  set K : ℝ := (M + 3 / 2) * (12 * M ^ 2) + (M + 1 / 2) * M +
    |(bernoulli 2 : ℝ)| / 2 * (2 * (1 + M)) ^ 2 with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  refine ⟨K * Real.exp K, by positivity, fun σ t hσ ht => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have hE := norm_vertical_error_le hσ ht
  rw [← hK] at hE
  have hs : (σ + t * Complex.I : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using ht0.ne'))
  have h1 := logGamma_eq_stirling hs 0
  rw [Finset.Icc_eq_empty (show ¬(1 : ℕ) ≤ 0 by norm_num), Finset.sum_empty, add_zero,
    log_vertical σ ht0] at h1
  have h2 := congrArg Complex.re h1
  rw [stirling_leading_vertical σ ht0] at h2
  have hX := (Complex.abs_re_le_norm _).trans hE
  set X : ℝ := ((σ + t * Complex.I - 1 / 2) *
      (Complex.log (1 + -(((σ / t : ℝ) : ℂ) * Complex.I)) - -(((σ / t : ℝ) : ℂ) * Complex.I)) +
    (σ - 1 / 2) * -(((σ / t : ℝ) : ℂ) * Complex.I) +
    stirlingRemainder 1 (σ + t * Complex.I)).re with hXdef
  have h3 : ‖Complex.Gamma (σ + t * Complex.I)‖ = Real.exp ((σ - 1 / 2) * Real.log t -
      π * t / 2 + 1 / 2 * Real.log (2 * π) + X) := by
    rw [← exp_logGamma (mem_digammaDomain_of_slitPlane hs), Complex.norm_exp]
    exact congrArg Real.exp h2
  have hXK : |X| ≤ K := hX.trans (div_le_self hK0 ht)
  refine ⟨Real.exp X - 1, ?_, ?_⟩
  · refine (abs_exp_sub_one_le_mul_exp X).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul hX (Real.exp_le_exp.2 hXK) (Real.exp_pos _).le (div_nonneg hK0 ht0.le)
  · have h4 : √(2 * π) = Real.exp (1 / 2 * Real.log (2 * π)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
      congr 1
      ring
    rw [h3, h4, Real.rpow_def_of_pos ht0, add_sub_cancel, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    congr 1
    ring

/-- *The size on vertical lines.* Let `σ₁ ≤ σ₂`. There is a constant `K`, which depends only on
`σ₁` and `σ₂`, such that for `σ₁ ≤ σ ≤ σ₂` and `|t| ≥ 1`
`|Γ(σ + i t)| = √(2 π) |t| ^ (σ - 1 / 2) e ^ (-π |t| / 2) (1 + ρ)` with `|ρ| ≤ K / |t|`. -/
@[book "cor:eums-vertical"]
theorem eums_vertical (σ₁ σ₂ : ℝ) : ∃ K : ℝ, ∀ σ t : ℝ, σ₁ ≤ σ → σ ≤ σ₂ → 1 ≤ |t| →
    ∃ ρ : ℝ, |ρ| ≤ K / |t| ∧ ‖Complex.Gamma (σ + t * Complex.I)‖ =
      √(2 * π) * |t| ^ (σ - 1 / 2) * Real.exp (-(π * |t| / 2)) * (1 + ρ) := by
  obtain ⟨K, -, hK⟩ := exists_norm_gamma_vertical_pos (max |σ₁| |σ₂|)
  refine ⟨K, fun σ t h1 h2 ht => ?_⟩
  obtain ⟨ρ, hρ, h3⟩ := hK σ |t| (abs_le_max_abs_abs h1 h2) ht
  refine ⟨ρ, hρ, ?_⟩
  rw [← h3]
  rcases abs_choice t with h | h
  · rw [h]
  · have h4 : (σ + ((|t| : ℝ) : ℂ) * Complex.I : ℂ) = conj (σ + t * Complex.I : ℂ) := by
      rw [h, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_neg, neg_mul, mul_neg]
    rw [h4, Complex.Gamma_conj, Complex.norm_conj]

/-! ## Quotients -/

/-- The remainder `R_2` far from the negative half-line. -/
theorem norm_stirlingRemainder_two_le {η : ℝ} (hη : 0 < η) (hηπ : η < π) {u : ℂ} (hu : u ≠ 0)
    (harg : |u.arg| ≤ π - η) :
    ‖stirlingRemainder 2 u‖ ≤
      |(bernoulli 4 : ℝ)| / 12 * (1 / Real.sin (η / 2)) ^ 4 / ‖u‖ ^ 3 := by
  have hs : u ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.2 ⟨fun h => by
    rw [h, abs_of_pos Real.pi_pos] at harg
    linarith, hu⟩
  have h1 : Real.sin (η / 2) ≤ Real.cos (u.arg / 2) := by
    rw [← Real.cos_abs (u.arg / 2), ← Real.cos_pi_div_two_sub]
    have h2 : |u.arg / 2| = |u.arg| / 2 := by rw [abs_div, abs_two]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [h2]
    linarith
  have h3 : 0 < Real.sin (η / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h4 := (((eums_stirling (m := 2) one_le_two).1 u hs).2.2)
  rw [show 2 * 2 = 4 from rfl, show 4 - 1 = 3 from rfl, Nat.cast_ofNat,
    show (2 : ℝ) * 2 * (2 * 2 - 1) = 12 by norm_num] at h4
  refine h4.trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ 4) (by positivity)
  · exact div_nonneg zero_le_one (h3.le.trans h1)
  · exact one_div_le_one_div_of_le h3 h1

/-- The geometry of `z + a` for large `z` in a sector. -/
theorem exists_shift_geometry (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ z : ℂ, r ≤ ‖z‖ → |z.arg| ≤ π - δ →
      ‖a / z‖ ≤ 1 / 2 ∧ z + a ≠ 0 ∧ |(z + a).arg| ≤ π - δ / 2 ∧ ‖z‖ / 2 ≤ ‖z + a‖ ∧
      Complex.log (z + a) = Complex.log z + Complex.log (1 + a / z) := by
  have h1 : ContinuousAt (fun w : ℂ => (1 + w).arg) 0 := by
    have h2 : ContinuousAt Complex.arg (1 + 0) := by
      rw [add_zero]
      exact Complex.continuousAt_arg Complex.one_mem_slitPlane
    exact ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => 1 + w) h2
      (continuous_const.add continuous_id).continuousAt
  obtain ⟨η, hη, h3⟩ := Metric.continuousAt_iff.1 h1 (δ / 2) (by linarith)
  refine ⟨max 1 (max (2 * ‖a‖) (2 * ‖a‖ / η)), le_max_left _ _, fun z hz harg => ?_⟩
  have hr1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hr2 : 2 * ‖a‖ ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hz
  have hr3 : 2 * ‖a‖ / η ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hz
  have hz0 : 0 < ‖z‖ := one_pos.trans_le hr1
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  have hw : ‖a / z‖ ≤ 1 / 2 := by
    rw [norm_div, div_le_iff₀ hz0]
    linarith
  have hwη : ‖a / z‖ < η := by
    rw [norm_div, div_lt_iff₀ hz0]
    rw [div_le_iff₀ hη] at hr3
    nlinarith [norm_nonneg a, mul_pos hη hz0]
  have h4 : |(1 + a / z).arg| < δ / 2 := by
    have h5 : dist (1 + a / z).arg (1 + (0 : ℂ)).arg < δ / 2 := h3 (by rwa [dist_zero_right])
    rwa [add_zero, Complex.arg_one, dist_zero_right, Real.norm_eq_abs] at h5
  have h6 : 1 + a / z ≠ 0 := by
    intro h
    have h7 : a / z = -1 := by linear_combination h
    rw [h7, norm_neg, norm_one] at hw
    linarith
  have h8 : z + a = z * (1 + a / z) := by rw [mul_add, mul_one, mul_div_cancel₀ _ hzne]
  have h9 := abs_lt.1 h4
  have h10 := abs_le.1 harg
  have h11 : z.arg + (1 + a / z).arg ∈ Ioc (-π) π := ⟨by linarith, by linarith⟩
  refine ⟨hw, ?_, ?_, ?_, ?_⟩
  · rw [h8]
    exact mul_ne_zero hzne h6
  · rw [h8, Complex.arg_mul hzne h6 h11, abs_le]
    exact ⟨by linarith, by linarith⟩
  · have h12 := norm_sub_norm_le z (-a)
    rw [norm_neg, sub_neg_eq_add] at h12
    linarith
  · rw [h8, Complex.log_mul hzne h6 h11]

/-- The leading terms of `Log Γ(z + a)` for `z → ∞`. -/
noncomputable def shiftedStirling (a z : ℂ) : ℂ :=
  (z + a - 1 / 2) * Complex.log z - z + 1 / 2 * (Real.log (2 * π) : ℂ) +
    (a ^ 2 - a + (bernoulli 2 : ℂ)) / (2 * z)

theorem shiftedStirling_error {a z u Λ L c R B : ℂ} (hz : z ≠ 0) (hu : u ≠ 0) (hzu : z + a = u) :
    (u - 1 / 2) * (L + Λ) - u + c + B / (2 * u) + R -
      ((z + a - 1 / 2) * L - z + c + (a ^ 2 - a + B) / (2 * z)) =
    -((a - 1 / 2) * (a / z) ^ 2 / 2) + (z + a - 1 / 2) * (Λ - (a / z - (a / z) ^ 2 / 2)) +
      -(B * (a / z) / (2 * u)) + R := by
  subst hzu
  field_simp
  ring

/-- Stirling's formula for `z + a`, with an error `O(|z| ^ (-2))` in a sector. -/
theorem exists_logGamma_add (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ r K : ℝ, 1 ≤ r ∧ 0 ≤ K ∧ ∀ z : ℂ, r ≤ ‖z‖ → |z.arg| ≤ π - δ →
      z + a ∈ Complex.slitPlane ∧ ‖logGamma (z + a) - shiftedStirling a z‖ ≤ K / ‖z‖ ^ 2 := by
  obtain ⟨r, hr, h⟩ := exists_shift_geometry a hδ
  set A : ℝ := ‖a‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg a
  set C : ℝ := |(bernoulli 4 : ℝ)| / 12 * (1 / Real.sin (δ / 2 / 2)) ^ 4 with hC
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  refine ⟨r, (A + 1 / 2) * A ^ 2 / 2 + (A + 3 / 2) * A ^ 3 + ‖(bernoulli 2 : ℂ)‖ * A + 8 * C, hr,
    by positivity, fun z hz harg => ?_⟩
  obtain ⟨hw, hu, hua, hun, hlog⟩ := h z hz harg
  have hz1 : 1 ≤ ‖z‖ := hr.trans hz
  have hz0 : 0 < ‖z‖ := one_pos.trans_le hz1
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  have hs : z + a ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.2 ⟨fun h1 => by
    rw [h1, abs_of_pos Real.pi_pos] at hua
    linarith, hu⟩
  refine ⟨hs, ?_⟩
  have h1 := logGamma_eq_stirling hs 1
  rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one, mul_one,
    show (2 : ℂ) - 1 = 1 by norm_num, mul_one, show 2 - 1 = 1 from rfl, pow_one, hlog,
    one_add_one_eq_two] at h1
  rw [h1, shiftedStirling, shiftedStirling_error hzne hu rfl]
  have hR := norm_stirlingRemainder_two_le (η := δ / 2) (by linarith) (by linarith) hu hua
  rw [← hC] at hR
  have hΛ := norm_log_one_add_sub_taylor_le hw
  have hwn : ‖a / z‖ = A / ‖z‖ := norm_div a z
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by rw [norm_div, norm_one, Complex.norm_ofNat]
  have hu0 : 0 < ‖z + a‖ := norm_pos_iff.2 hu
  have t1 : ‖-((a - 1 / 2) * (a / z) ^ 2 / 2)‖ ≤ (A + 1 / 2) * A ^ 2 / 2 / ‖z‖ ^ 2 := by
    have h2 : ‖a - 1 / 2‖ ≤ A + 1 / 2 := (norm_sub_le _ _).trans_eq (by rw [hhalf])
    rw [norm_neg, norm_div, norm_mul, norm_pow, hwn, Complex.norm_ofNat, div_pow]
    calc ‖a - 1 / 2‖ * (A ^ 2 / ‖z‖ ^ 2) / 2 ≤ (A + 1 / 2) * (A ^ 2 / ‖z‖ ^ 2) / 2 := by
          gcongr
      _ = (A + 1 / 2) * A ^ 2 / 2 / ‖z‖ ^ 2 := by ring
  have t2 : ‖(z + a - 1 / 2) * (Complex.log (1 + a / z) - (a / z - (a / z) ^ 2 / 2))‖ ≤
      (A + 3 / 2) * A ^ 3 / ‖z‖ ^ 2 := by
    have h2 : ‖z + a - 1 / 2‖ ≤ (A + 3 / 2) * ‖z‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [hhalf]
      have h3 := norm_add_le z a
      nlinarith
    rw [norm_mul]
    rw [hwn, div_pow A] at hΛ
    refine (mul_le_mul h2 hΛ (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have t3 : ‖-((bernoulli 2 : ℂ) * (a / z) / (2 * (z + a)))‖ ≤
      ‖(bernoulli 2 : ℂ)‖ * A / ‖z‖ ^ 2 := by
    rw [norm_neg, norm_div, norm_mul, norm_mul, hwn, Complex.norm_ofNat,
      div_le_iff₀ (by positivity)]
    have h2 : ‖(bernoulli 2 : ℂ)‖ * A / ‖z‖ ^ 2 * ‖z‖ ≤
        ‖(bernoulli 2 : ℂ)‖ * A / ‖z‖ ^ 2 * (2 * ‖z + a‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine le_trans (le_of_eq ?_) h2
    field_simp
  have t4 : ‖stirlingRemainder 2 (z + a)‖ ≤ 8 * C / ‖z‖ ^ 2 := by
    refine hR.trans ?_
    have h2 : ‖z‖ ^ 2 ≤ 8 * ‖z + a‖ ^ 3 := by
      calc ‖z‖ ^ 2 ≤ ‖z‖ ^ 3 := pow_le_pow_right₀ hz1 (by norm_num)
        _ ≤ (2 * ‖z + a‖) ^ 3 := pow_le_pow_left₀ hz0.le (by linarith) 3
        _ = 8 * ‖z + a‖ ^ 3 := by ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hC0]
  rw [add_div, add_div, add_div]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)

theorem shiftedStirling_sub {a b z : ℂ} (hz : z ≠ 0) :
    shiftedStirling a z - shiftedStirling b z =
      Complex.log z * (a - b) + (a - b) * (a + b - 1) / (2 * z) := by
  rw [shiftedStirling, shiftedStirling]
  field_simp
  ring

/-- *Quotients of gamma functions.* Let `a, b ∈ ℂ` and `0 < δ < π`. There are numbers `r₀` and `K`,
which depend only on `a`, `b` and `δ`, such that for `|z| ≥ r₀` and `|Arg z| ≤ π - δ`
`Γ(z + a) / Γ(z + b) = z ^ (a - b) (1 + (a - b)(a + b - 1) / (2 z) + ρ(z))` with
`|ρ(z)| ≤ K / |z| ^ 2`. The theorem adds that `r₀ > 0` and that `Γ` has neither a zero nor a pole
at `z + a` and `z + b`: in Lean, the value of `Γ` at a pole is `0`. -/
@[book "cor:eums-ratio"]
theorem eums_ratio (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ r₀ K : ℝ, 0 < r₀ ∧ ∀ z : ℂ, r₀ ≤ ‖z‖ → |z.arg| ≤ π - δ →
      Complex.Gamma (z + a) ≠ 0 ∧ Complex.Gamma (z + b) ≠ 0 ∧
      ∃ ρ : ℂ, ‖ρ‖ ≤ K / ‖z‖ ^ 2 ∧ Complex.Gamma (z + a) / Complex.Gamma (z + b) =
        z ^ (a - b) * (1 + (a - b) * (a + b - 1) / (2 * z) + ρ) := by
  obtain ⟨r₁, K₁, hr₁, hK₁, h₁⟩ := exists_logGamma_add a hδ hδπ
  obtain ⟨r₂, K₂, -, hK₂, h₂⟩ := exists_logGamma_add b hδ hδπ
  set c : ℂ := (a - b) * (a + b - 1) / 2 with hc
  set M : ℝ := ‖c‖ + (K₁ + K₂) with hM
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  refine ⟨max r₁ (max r₂ M), M ^ 2 + (K₁ + K₂), (one_pos.trans_le hr₁).trans_le (le_max_left _ _),
    fun z hz harg => ?_⟩
  have hz1 : r₁ ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hz2 : r₂ ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hz
  have hz3 : M ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hz
  have hone : 1 ≤ ‖z‖ := hr₁.trans hz1
  have hz0 : 0 < ‖z‖ := one_pos.trans_le hone
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  obtain ⟨hsa, ha⟩ := h₁ z hz1 harg
  obtain ⟨hsb, hb⟩ := h₂ z hz2 harg
  have hGa := exp_logGamma (mem_digammaDomain_of_slitPlane hsa)
  have hGb := exp_logGamma (mem_digammaDomain_of_slitPlane hsb)
  refine ⟨by rw [← hGa]; exact Complex.exp_ne_zero _, by rw [← hGb]; exact Complex.exp_ne_zero _,
    ?_⟩
  have hE : ‖(logGamma (z + a) - shiftedStirling a z) -
      (logGamma (z + b) - shiftedStirling b z)‖ ≤ (K₁ + K₂) / ‖z‖ ^ 2 := by
    rw [add_div]
    exact (norm_sub_le _ _).trans (add_le_add ha hb)
  set E : ℂ := (logGamma (z + a) - shiftedStirling a z) -
    (logGamma (z + b) - shiftedStirling b z) with hEdef
  have hcz : (a - b) * (a + b - 1) / (2 * z) = c / z := by rw [hc, div_div]
  have h3 : logGamma (z + a) - logGamma (z + b) = Complex.log z * (a - b) + (c / z + E) := by
    have h4 := shiftedStirling_sub (a := a) (b := b) hzne
    rw [hcz] at h4
    rw [hEdef]
    linear_combination h4
  have hXn : ‖c / z + E‖ ≤ M / ‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, hM, add_div]
    refine add_le_add le_rfl (hE.trans ?_)
    refine div_le_div_of_nonneg_left (add_nonneg hK₁ hK₂) hz0 ?_
    nlinarith
  have hX1 : ‖c / z + E‖ ≤ 1 := hXn.trans ((div_le_one hz0).2 hz3)
  have h5 := Complex.norm_exp_sub_one_sub_id_le hX1
  refine ⟨Complex.exp (c / z + E) - 1 - (c / z + E) + E, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [add_div, ← div_pow]
    exact add_le_add (h5.trans (pow_le_pow_left₀ (norm_nonneg _) hXn 2)) hE
  · rw [← hGa, ← hGb, ← Complex.exp_sub, h3, Complex.exp_add (Complex.log z * (a - b)),
      Complex.cpow_def_of_ne_zero hzne, hcz]
    ring

end Math3.N23
