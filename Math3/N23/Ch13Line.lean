/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.NumberTheory.ZetaValues
import Math3.Core

/-!
# N23 Chapter 13: Bernstein's inequality on the line

A function with a spectrum in `[-R, R]` has a derivative that is an absolutely convergent sum of
values of the function. The factors have the sum `2πR`, and this gives Bernstein's inequality.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory

/-- The Fourier series of a triangle wave: the sum over the odd numbers. -/
theorem hasSum_cos_odd {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ Real.pi) :
    HasSum (fun k : ℕ => Real.cos ((2 * k + 1) * y) / (2 * k + 1) ^ 2)
      (Real.pi ^ 2 / 8 - Real.pi * y / 4) := by
  have hpi := Real.pi_pos
  have hB (x : ℝ) : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x =
      x ^ 2 - x + 1 / 6 := by
    simp [Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_two]
    ring
  set x := y / (2 * Real.pi) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : 2 * x ≤ 1 := by
    rw [hx, ← mul_div_assoc, div_le_one (by positivity)]
    linarith
  have h2 := hasSum_one_div_nat_pow_mul_cos one_ne_zero (x := x) ⟨hx0, by linarith⟩
  have h3 := hasSum_one_div_nat_pow_mul_cos one_ne_zero (x := 2 * x) ⟨by linarith, hx1⟩
  rw [hB] at h2 h3
  set f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ (2 * 1) * Real.cos (2 * Real.pi * n * x) with hf
  have he := (h3.mul_left (1 / 4)).congr_fun (g := fun k : ℕ => f (2 * k)) fun k => by
    simp only [hf]
    have e : 2 * Real.pi * (2 * k : ℕ) * x = 2 * Real.pi * k * (2 * x) := by
      push_cast
      ring
    rw [e]
    push_cast
    rcases eq_or_ne (k : ℝ) 0 with hk | hk
    · rw [hk]
      simp
    · first | (field_simp; done) | (field_simp; ring)
  have hinj : Function.Injective fun k : ℕ => 2 * k + 1 := fun a b h => by
    simp only at h
    lia
  have ho := (h2.summable.comp_injective hinj).hasSum
  have h4 := (he.even_add_odd ho).unique h2
  have h5 : HasSum (f ∘ fun k : ℕ => 2 * k + 1) (Real.pi ^ 2 / 8 - Real.pi * y / 4) := by
    convert ho using 1
    rw [← eq_sub_iff_add_eq'] at h4
    rw [h4, hx]
    norm_num
    field_simp
    ring
  refine h5.congr_fun fun k => ?_
  simp only [hf, Function.comp_apply]
  have e : 2 * Real.pi * (2 * k + 1 : ℕ) * x = (2 * k + 1) * y := by
    rw [hx]
    push_cast
    field_simp
  rw [e, mul_one, one_div_mul_eq_div]
  push_cast
  rfl

theorem hasSum_sin_odd {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) :
    HasSum (fun k : ℕ => (-1) ^ k * Real.sin ((2 * k + 1) * φ) / (2 * k + 1) ^ 2)
      (Real.pi * φ / 4) := by
  have h := abs_le.1 hφ
  have h1 := hasSum_cos_odd (y := Real.pi / 2 - φ) (by linarith) (by linarith)
  have e : Real.pi ^ 2 / 8 - Real.pi * (Real.pi / 2 - φ) / 4 = Real.pi * φ / 4 := by ring
  rw [e] at h1
  refine h1.congr_fun fun k => ?_
  have e2 : (2 * (k : ℝ) + 1) * (Real.pi / 2 - φ) =
      Real.pi / 2 - (2 * k + 1) * φ + k * Real.pi := by ring
  rw [e2, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two_sub]

/-- The factor `(-1) ^ k / (2k + 1) ^ 2`. -/
noncomputable def lineWeight (k : ℤ) : ℝ := (-1) ^ k / (2 * k + 1) ^ 2

theorem abs_lineWeight (k : ℤ) : |lineWeight k| = 1 / (2 * (k : ℝ) + 1) ^ 2 := by
  rw [lineWeight, abs_div, abs_neg_one_zpow, abs_of_nonneg (sq_nonneg _)]

theorem hasSum_abs_lineWeight : HasSum (fun k : ℤ => |lineWeight k|) (Real.pi ^ 2 / 4) := by
  have h1 := hasSum_cos_odd le_rfl Real.pi_pos.le
  simp only [mul_zero, Real.cos_zero, zero_div, sub_zero] at h1
  have e : Real.pi ^ 2 / 4 = Real.pi ^ 2 / 8 + Real.pi ^ 2 / 8 := by ring
  rw [e]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · refine h1.congr_fun fun k => ?_
    rw [abs_lineWeight, Int.cast_natCast]
  · refine h1.congr_fun fun k => ?_
    rw [abs_lineWeight]
    push_cast
    congr 1
    ring

/-- The triangle wave of the book, written with exponentials. -/
theorem hasSum_lineWeight_mul_exp {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) :
    HasSum (fun k : ℤ => (lineWeight k : ℂ) * Complex.exp ((2 * k + 1) * φ * Complex.I))
      (Complex.I * (Real.pi * φ / 2)) := by
  set f : ℤ → ℂ := fun k => (lineWeight k : ℂ) * Complex.exp ((2 * k + 1) * φ * Complex.I) with hf
  have hs : Summable f := by
    refine Summable.of_norm_bounded hasSum_abs_lineWeight.summable fun k => ?_
    have e : (2 * (k : ℂ) + 1) * φ * Complex.I = ((((2 * k + 1) * φ : ℝ)) : ℂ) * Complex.I := by
      push_cast
      rfl
    rw [hf, norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have h1 := hs.hasSum.nat_add_neg_add_one
  have h2 := (Complex.hasSum_ofReal.2 (hasSum_sin_odd hφ)).mul_left (2 * Complex.I)
  have h3 : HasSum (fun k : ℕ => f k + f (-(k + 1))) (2 * Complex.I * (Real.pi * φ / 4 : ℝ)) := by
    refine h2.congr_fun fun k => ?_
    have h4 : lineWeight (-((k : ℤ) + 1)) = -lineWeight k := by
      rw [lineWeight, lineWeight, zpow_neg, ← inv_zpow, inv_neg_one, zpow_add₀ (by norm_num),
        zpow_one]
      push_cast
      ring
    have h5 : lineWeight (k : ℤ) = (-1) ^ k / (2 * (k : ℝ) + 1) ^ 2 := by
      rw [lineWeight, zpow_natCast, Int.cast_natCast]
    have h6 : (2 * ((-((k : ℤ) + 1) : ℤ) : ℂ) + 1) * φ * Complex.I =
        -((((2 * k + 1) * φ : ℝ)) : ℂ) * Complex.I := by
      push_cast
      ring
    have h7 : (2 * ((k : ℤ) : ℂ) + 1) * φ * Complex.I =
        (((2 * k + 1) * φ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    simp only [hf]
    rw [h4, h6, h7, h5]
    have h8 := Complex.two_sin (((2 * k + 1) * φ : ℝ) : ℂ)
    have h9 : Complex.exp ((((2 * k + 1) * φ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((2 * k + 1) * φ : ℝ) : ℂ) * Complex.I) =
          2 * Complex.I * Complex.sin (((2 * k + 1) * φ : ℝ) : ℂ) := by
      linear_combination (-Complex.I) * h8 + (Complex.exp ((((2 * k + 1) * φ : ℝ) : ℂ) *
        Complex.I) - Complex.exp (-(((2 * k + 1) * φ : ℝ) : ℂ) * Complex.I)) * Complex.I_sq
    push_cast at h9 ⊢
    linear_combination ((-1 : ℂ) ^ k / (2 * k + 1) ^ 2) * h9
  have h4 := h1.unique h3
  have h5 := hs.hasSum
  rw [h4] at h5
  convert h5 using 1
  push_cast
  ring

/-- **Bernstein's inequality on the line.** Let `R > 0` and `σ = 2πR`, let `g ∈ L¹([-R, R])`, and
let `f(x) = ∫_{-R}^R g(ξ) e ^ (2πixξ) dξ`. Then `f` has the derivative
`f'(x) = 4σ/π² ∑_{k ∈ ℤ} (-1) ^ k / (2k + 1) ^ 2 f(x + (2k + 1) π / (2σ))`, the series converges
absolutely, and `‖f'‖ ≤ 2πR ‖f‖` in the maximum norm. -/
@[book "prop:jkbn-line"]
theorem bernstein_line {R : ℝ} (hR : 0 < R) {g : ℝ → ℂ} (hg : IntervalIntegrable g volume (-R) R)
    {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, f x = ∫ ξ in (-R)..R, g ξ * Complex.exp (2 * Real.pi * Complex.I * x * ξ)) :
    (∀ x : ℝ, HasDerivAt f (4 * (2 * Real.pi * R) / Real.pi ^ 2 * ∑' k : ℤ,
        (-1) ^ k / (2 * k + 1) ^ 2 * f (x + (2 * k + 1) * Real.pi / (2 * (2 * Real.pi * R)))) x ∧
      Summable fun k : ℤ =>
        (-1) ^ k / (2 * k + 1) ^ 2 * f (x + (2 * k + 1) * Real.pi / (2 * (2 * Real.pi * R)))) ∧
      ∀ M : ℝ, (∀ x, ‖f x‖ ≤ M) → ∀ x, ‖deriv f x‖ ≤ 2 * Real.pi * R * M := by
  have hpi := Real.pi_pos
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hle : -R ≤ R := by linarith
  have hnorm (x ξ : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * x * ξ)‖ = 1 := by
    have e : 2 * (Real.pi : ℂ) * Complex.I * x * ξ = ((2 * Real.pi * x * ξ : ℝ) : ℂ) *
        Complex.I := by
      push_cast
      ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  have hcont (x : ℝ) : Continuous fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * x * ξ) := by
    fun_prop
  have hint (x : ℝ) : IntervalIntegrable
      (fun ξ : ℝ => g ξ * Complex.exp (2 * Real.pi * Complex.I * x * ξ)) volume (-R) R :=
    hg.mul_continuousOn (hcont x).continuousOn
  have hint' (x : ℝ) : IntervalIntegrable (fun ξ : ℝ => g ξ *
      (2 * Real.pi * Complex.I * ξ * Complex.exp (2 * Real.pi * Complex.I * x * ξ)))
      volume (-R) R :=
    hg.mul_continuousOn (by fun_prop)
  have hmeas {h : ℝ → ℂ} (hh : IntervalIntegrable h volume (-R) R) :
      AEStronglyMeasurable h (volume.restrict (uIoc (-R) R)) :=
    (intervalIntegrable_iff.1 hh).aestronglyMeasurable
  -- The derivative under the integral.
  have hder (x : ℝ) : HasDerivAt f (∫ ξ in (-R)..R, g ξ *
      (2 * Real.pi * Complex.I * ξ * Complex.exp (2 * Real.pi * Complex.I * x * ξ))) x := by
    rw [funext hf]
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (x ξ : ℝ) => g ξ * Complex.exp (2 * Real.pi * Complex.I * x * ξ))
      (F' := fun (x ξ : ℝ) => g ξ *
        (2 * Real.pi * Complex.I * ξ * Complex.exp (2 * Real.pi * Complex.I * x * ξ)))
      (bound := fun ξ => ‖g ξ‖ * (2 * Real.pi * R)) (s := univ) univ_mem
      (Eventually.of_forall fun y => hmeas (hint y)) (hint x)
      (hmeas (hint' x))
      (Eventually.of_forall fun ξ hξ y _ => ?_) (hg.norm.mul_const _)
      (Eventually.of_forall fun ξ _ y _ => ?_)).2
    · rw [uIoc_of_le hle] at hξ
      have h1 : |ξ| ≤ R := abs_le.2 ⟨hξ.1.le, hξ.2⟩
      rw [norm_mul, norm_mul, hnorm, mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_I,
        Complex.norm_real, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg hpi.le,
        Real.norm_eq_abs, mul_one]
      gcongr
    · have h1 : HasDerivAt (fun y : ℝ => 2 * Real.pi * Complex.I * (y : ℂ) * ξ)
          (2 * Real.pi * Complex.I * 1 * ξ) y :=
        ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul _).mul_const _
      refine (h1.cexp.const_mul (g ξ)).congr_deriv ?_
      ring
  -- The series for the integrand.
  set c : ℂ := 4 * (2 * Real.pi * R) / Real.pi ^ 2 with hc
  set s : ℤ → ℝ := fun k => (2 * k + 1) * Real.pi / (2 * (2 * Real.pi * R)) with hsd
  have hw (k : ℤ) : ((-1 : ℂ) ^ k / (2 * k + 1) ^ 2) = (lineWeight k : ℂ) := by
    rw [lineWeight]
    push_cast
    rfl
  have hser (x : ℝ) : HasSum (fun k : ℤ => (lineWeight k : ℂ) * f (x + s k))
      (c⁻¹ * ∫ ξ in (-R)..R, g ξ *
        (2 * Real.pi * Complex.I * ξ * Complex.exp (2 * Real.pi * Complex.I * x * ξ))) := by
    simp_rw [hf, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k ξ => |lineWeight k| * ‖g ξ‖)
      (fun k => hmeas ((hint _).const_mul _))
      (fun k => Eventually.of_forall fun ξ _ => ?_)
      (Eventually.of_forall fun ξ _ => hasSum_abs_lineWeight.summable.mul_right _) ?_
      (Eventually.of_forall fun ξ hξ => ?_)
    · rw [norm_mul, norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    · simp_rw [tsum_mul_right]
      exact hg.norm.const_mul _
    · rw [uIoc_of_le hle] at hξ
      have h1 : |Real.pi * ξ / (2 * R)| ≤ Real.pi / 2 := by
        rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by linarith : 0 < 2 * R),
          div_le_div_iff₀ (by linarith) two_pos]
        have h2 : |ξ| ≤ R := abs_le.2 ⟨hξ.1.le, hξ.2⟩
        nlinarith
      have h2 := (hasSum_lineWeight_mul_exp h1).mul_left
        (g ξ * Complex.exp (2 * Real.pi * Complex.I * x * ξ))
      have h3 : c⁻¹ * (g ξ * (2 * Real.pi * Complex.I * ξ *
          Complex.exp (2 * Real.pi * Complex.I * x * ξ))) =
            g ξ * Complex.exp (2 * Real.pi * Complex.I * x * ξ) *
              (Complex.I * (Real.pi * (Real.pi * ξ / (2 * R) : ℝ) / 2)) := by
        rw [hc]
        push_cast
        field_simp
        ring
      rw [h3]
      refine h2.congr_fun fun k => ?_
      have h4 : 2 * (Real.pi : ℂ) * Complex.I * (x + s k : ℝ) * ξ =
          2 * Real.pi * Complex.I * x * ξ +
            (2 * k + 1) * (Real.pi * ξ / (2 * R) : ℝ) * Complex.I := by
        simp only [hsd]
        push_cast
        field_simp
      rw [h4, Complex.exp_add]
      ring
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero two_ne_zero hpiC) hRC))
      (pow_ne_zero 2 hpiC)
  have hmain (x : ℝ) : HasDerivAt f (c * ∑' k : ℤ, (lineWeight k : ℂ) * f (x + s k)) x := by
    rw [(hser x).tsum_eq, mul_inv_cancel_left₀ hc0]
    exact hder x
  refine ⟨fun x => ?_, fun M hM x => ?_⟩
  · simp_rw [hw]
    exact ⟨hmain x, (hser x).summable⟩
  · rw [(hmain x).deriv, norm_mul]
    have h1 : ‖∑' k : ℤ, (lineWeight k : ℂ) * f (x + s k)‖ ≤ Real.pi ^ 2 / 4 * M := by
      refine tsum_of_norm_bounded (hasSum_abs_lineWeight.mul_right M) fun k => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
    have h2 : ‖c‖ = 4 * (2 * Real.pi * R) / Real.pi ^ 2 := by
      have : c = ((4 * (2 * Real.pi * R) / Real.pi ^ 2 : ℝ) : ℂ) := by
        rw [hc]
        push_cast
        rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    field_simp

end Math3.N23
