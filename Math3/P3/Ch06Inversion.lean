/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Math3.P3.Ch06CharacteristicFunctions

/-!
# P3 Chapter 6: The inversion formula, densities and atoms

This module states and proves results of Chapter 6 of the volume P3.

* The sine integral `S(T) = ∫₀ᵀ sin x / x dx`, its bound and its limit `π / 2`.
* The inversion formula for the characteristic function of a law.
* A law with an integrable characteristic function has a bounded continuous density.
* The atoms of a law from its characteristic function.

The module `Math3.P3.Ch06CommonLaws` has the characteristic functions of common laws.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate

section SineIntegral

/-- The sine integral `S(T) = ∫₀ᵀ sin x / x dx`. -/
noncomputable def chfSineIntegral (T : ℝ) : ℝ := ∫ x in (0 : ℝ)..T, Real.sin x / x

/-- Almost every real number is not `0`. -/
theorem chf_ae_ne_zero : ∀ᵐ x : ℝ, x ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)

/-- For `t ≠ 0`, the quotient `sin(θt) / t` is `θ sinc(θt)`. -/
theorem chf_sin_div {t : ℝ} (ht : t ≠ 0) (θ : ℝ) :
    Real.sin (θ * t) / t = θ * Real.sinc (θ * t) := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hθ ht)]
    field_simp

/-- The integral of `sin(θx) / x` as an integral of the function `sinc`. -/
theorem chf_sine_scaled (θ T : ℝ) :
    ∫ x in (0 : ℝ)..T, Real.sin (θ * x) / x = ∫ x in (0 : ℝ)..θ * T, Real.sinc x := by
  have h1 : ∫ x in (0 : ℝ)..T, Real.sin (θ * x) / x =
      ∫ x in (0 : ℝ)..T, θ * Real.sinc (θ * x) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [chf_ae_ne_zero] with x hx _
    exact chf_sin_div hx θ
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left,
    mul_zero]

/-- The sine integral is the integral of the function `sinc`. -/
theorem chfSineIntegral_eq_sinc (T : ℝ) :
    chfSineIntegral T = ∫ x in (0 : ℝ)..T, Real.sinc x := by
  have h := chf_sine_scaled 1 T
  simpa only [chfSineIntegral, one_mul] using h

/-- The sine integral is an odd function. -/
theorem chfSineIntegral_neg (T : ℝ) : chfSineIntegral (-T) = -chfSineIntegral T := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := T) Real.sinc
  simp only [Real.sinc_neg, neg_zero] at h
  rw [chfSineIntegral_eq_sinc, chfSineIntegral_eq_sinc, h,
    intervalIntegral.integral_symm (-T) 0]

/-- The sine integral is `0` at `0`. -/
theorem chfSineIntegral_zero : chfSineIntegral 0 = 0 := intervalIntegral.integral_same

/-- The sine integral is continuous. -/
theorem chfSineIntegral_continuous : Continuous chfSineIntegral := by
  have h : chfSineIntegral = fun T => ∫ x in (0 : ℝ)..T, Real.sinc x :=
    funext chfSineIntegral_eq_sinc
  rw [h]
  exact intervalIntegral.continuous_primitive
    (fun a b => Real.continuous_sinc.intervalIntegrable a b) 0

/-- The sine integral differs from `π / 2` by at most `2 / T`. -/
theorem chf_sine_remainder {T : ℝ} (hT : 0 < T) :
    |chfSineIntegral T - Real.pi / 2| ≤ 2 / T := by
  have hI : ∀ x : ℝ, 0 < x → ∫ y in Ioi (0 : ℝ), Real.exp (-x * y) = x⁻¹ := fun x hx => by
    rw [integral_exp_mul_Ioi (neg_lt_zero.2 hx), mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  have hIi : ∀ x : ℝ, 0 < x → IntegrableOn (fun y : ℝ => Real.exp (-x * y)) (Ioi 0) :=
    fun x hx => integrableOn_exp_mul_Ioi (neg_lt_zero.2 hx) 0
  have hint : Integrable (fun p : ℝ × ℝ => Real.exp (-p.1 * p.2) * Real.sin p.1)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff (Continuous.aestronglyMeasurable (by fun_prop))).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (hIi x hx.1).mul_const _
    · have h : IntegrableOn (fun x => |Real.sinc x|) (Ioc 0 T) :=
        Real.continuous_sinc.abs.integrableOn_Ioc
      refine Integrable.congr h ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
      rw [integral_mul_const, hI x hx.1, Real.sinc_of_ne_zero hx.1.ne', abs_div,
        abs_of_pos hx.1, div_eq_inv_mul]
  have h1 : chfSineIntegral T =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ioc 0 T, Real.exp (-x * y) * Real.sin x := by
    refine Eq.trans ?_ (integral_integral_swap
      (f := fun x y : ℝ => Real.exp (-x * y) * Real.sin x) hint)
    rw [chfSineIntegral, intervalIntegral.integral_of_le hT.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only [integral_mul_const]
    rw [hI x hx.1, div_eq_inv_mul]
  have h2 : ∀ y ∈ Ioi (0 : ℝ), ∫ x in Ioc 0 T, Real.exp (-x * y) * Real.sin x =
      (1 + y ^ 2)⁻¹ - Real.exp (-T * y) * (Real.cos T + y * Real.sin T) * (1 + y ^ 2)⁻¹ := by
    intro y _
    have hy : 1 + y ^ 2 ≠ 0 := by positivity
    have hd : ∀ x : ℝ, HasDerivAt
        (fun x : ℝ => -(Real.exp (-x * y) * (Real.cos x + y * Real.sin x)) * (1 + y ^ 2)⁻¹)
        (Real.exp (-x * y) * Real.sin x) x := fun x => by
      have e0 : HasDerivAt (fun x : ℝ => -x * y) (-1 * y) x := (hasDerivAt_neg x).mul_const y
      have e2 : HasDerivAt (fun x : ℝ => Real.cos x + y * Real.sin x)
          (-Real.sin x + y * Real.cos x) x :=
        (Real.hasDerivAt_cos x).add ((Real.hasDerivAt_sin x).const_mul y)
      have e3 := (e0.exp.mul e2).neg.mul_const (1 + y ^ 2)⁻¹
      refine e3.congr_deriv ?_
      rw [← div_eq_mul_inv, div_eq_iff hy]
      ring
    rw [← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [neg_zero, zero_mul, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_zero,
      add_zero, one_mul]
    ring
  have hA : IntegrableOn (fun y : ℝ => (1 + y ^ 2)⁻¹) (Ioi 0) :=
    integrable_inv_one_add_sq.integrableOn
  have hbd : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖Real.exp (-T * y) * (Real.cos T + y * Real.sin T) * (1 + y ^ 2)⁻¹‖ ≤
        2 * Real.exp (-T * y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    have hy2 : 0 < 1 + y ^ 2 := by positivity
    have hc : |Real.cos T + y * Real.sin T| ≤ 1 + y := by
      refine (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one T) ?_)
      rw [abs_mul, abs_of_pos hy0]
      exact mul_le_of_le_one_right hy0.le (Real.abs_sin_le_one T)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hy2), ← div_eq_mul_inv, div_le_iff₀ hy2]
    calc Real.exp (-T * y) * |Real.cos T + y * Real.sin T|
        ≤ Real.exp (-T * y) * (2 * (1 + y ^ 2)) :=
          mul_le_mul_of_nonneg_left (hc.trans (by nlinarith [sq_nonneg (y - 1)]))
            (Real.exp_pos _).le
      _ = 2 * Real.exp (-T * y) * (1 + y ^ 2) := by ring
  have hG : IntegrableOn (fun y : ℝ => 2 * Real.exp (-T * y)) (Ioi 0) :=
    Integrable.const_mul (hIi T hT) 2
  have hB : IntegrableOn (fun y : ℝ =>
      Real.exp (-T * y) * (Real.cos T + y * Real.sin T) * (1 + y ^ 2)⁻¹) (Ioi 0) :=
    Integrable.mono' hG (Measurable.aestronglyMeasurable (by fun_prop)) hbd
  have h3 := norm_integral_le_of_norm_le hG hbd
  rw [integral_const_mul, hI T hT, Real.norm_eq_abs, ← div_eq_mul_inv] at h3
  rw [h1, setIntegral_congr_fun measurableSet_Ioi h2, integral_sub hA hB,
    integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, sub_sub_cancel_left, abs_neg]
  exact h3

/-- The sine integral is at most `4` in absolute value, for each real `T`. -/
theorem chf_sine_bound (T : ℝ) : |chfSineIntegral T| ≤ 4 := by
  have h : ∀ T : ℝ, 0 ≤ T → |chfSineIntegral T| ≤ 4 := by
    intro T hT
    rcases le_total T 1 with h1 | h1
    · have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := 1)
        (f := Real.sinc) fun x _ => Real.abs_sinc_le_one x
      rw [Real.norm_eq_abs, ← chfSineIntegral_eq_sinc, sub_zero, abs_of_nonneg hT] at h2
      linarith
    · have h0 : 0 < T := by linarith
      have h2 := chf_sine_remainder h0
      have h3 : 2 / T ≤ 2 := by
        rw [div_le_iff₀ h0]
        linarith
      have h4 := Real.pi_le_four
      have h5 := Real.pi_pos
      rw [abs_le] at h2 ⊢
      constructor <;> linarith [h2.1, h2.2]
  rcases le_total 0 T with hT | hT
  · exact h T hT
  · have h1 := h (-T) (neg_nonneg.2 hT)
    rwa [chfSineIntegral_neg, abs_neg] at h1

/-- The sine integral tends to `π / 2`. -/
theorem chf_sine_tendsto : Tendsto chfSineIntegral atTop (𝓝 (Real.pi / 2)) := by
  have h : Tendsto (fun T : ℝ => 2 / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact chf_sine_remainder hT

/-- **Lemma (the sine integral).** Let `S(T) = ∫₀ᵀ sin x / x dx` for `T ≥ 0`. Then `|S(T)| ≤ 4` for
all `T`, and `S(T) → π / 2` as `T → ∞`. For real `θ` and `T ≥ 0`, the integral of `sin(θx) / x`
over `(0, T)` is `sgn(θ) S(|θ|T)`, where `sgn(θ)` is `1`, `0` or `-1` as `θ` is positive, zero or
negative.

In Lean: `S` is `chfSineIntegral`. -/
@[book "lem:chf-sine-integral"]
theorem chf_sine_integral :
    (∀ T : ℝ, 0 ≤ T → |chfSineIntegral T| ≤ 4) ∧
      Tendsto chfSineIntegral atTop (𝓝 (Real.pi / 2)) ∧
      ∀ θ T : ℝ, 0 ≤ T → ∫ x in (0 : ℝ)..T, Real.sin (θ * x) / x =
        Real.sign θ * chfSineIntegral (|θ| * T) := by
  refine ⟨fun T _ => chf_sine_bound T, chf_sine_tendsto, fun θ T _ => ?_⟩
  rw [chf_sine_scaled, ← chfSineIntegral_eq_sinc]
  rcases lt_trichotomy θ 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h, neg_one_mul, neg_mul, chfSineIntegral_neg, neg_neg]
  · rw [Real.sign_zero, zero_mul, zero_mul, chfSineIntegral_zero]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

/-- For each real `θ`, `S(θT)` tends to `sgn(θ) π / 2` as `T → ∞`. -/
theorem chf_sine_tendsto_mul (θ : ℝ) :
    Tendsto (fun T => chfSineIntegral (θ * T)) atTop (𝓝 (Real.sign θ * (Real.pi / 2))) := by
  rcases lt_trichotomy θ 0 with h | rfl | h
  · have h1 : Tendsto (fun T : ℝ => -θ * T) atTop atTop :=
      tendsto_id.const_mul_atTop (neg_pos.2 h)
    have h2 := (chf_sine_tendsto.comp h1).neg
    rw [Real.sign_of_neg h, neg_one_mul]
    refine h2.congr fun T => ?_
    rw [Function.comp_apply, neg_mul, chfSineIntegral_neg, neg_neg]
  · simp only [zero_mul, chfSineIntegral_zero, Real.sign_zero]
    exact tendsto_const_nhds
  · rw [Real.sign_of_pos h, one_mul]
    exact chf_sine_tendsto.comp (tendsto_id.const_mul_atTop h)

end SineIntegral

section Inversion

/-- The fraction `(e^{-ita} - e^{-itb}) / (it)` of the inversion formula. At `t = 0` it has the
value `b - a`, its limit. -/
noncomputable def chfKernel (a b t : ℝ) : ℂ :=
  if t = 0 then ((b - a : ℝ) : ℂ) else
    (Complex.exp (-(Complex.I * t * a)) - Complex.exp (-(Complex.I * t * b))) / (Complex.I * t)

/-- The number `e^{-itx}` has the modulus `1`. -/
theorem chf_norm_exp_neg (t x : ℝ) : ‖Complex.exp (-(Complex.I * t * x))‖ = 1 := by
  rw [show -(Complex.I * t * x) = ((-(t * x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The fraction of the inversion formula is the integral of `e^{-itx}` over `(a, b)`. -/
theorem chfKernel_eq_integral (a b t : ℝ) :
    chfKernel a b t = ∫ x in a..b, Complex.exp (-(Complex.I * t * x)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [chfKernel]
  · have h0 : Complex.I * (t : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 ht)
    have h1 : ∫ x in a..b, Complex.exp (-(Complex.I * t * x)) =
        ∫ x in a..b, Complex.exp (-(Complex.I * t) * x) := by
      simp only [neg_mul]
    rw [h1, integral_exp_mul_complex (neg_ne_zero.2 h0), chfKernel, ite_eq_right ht, neg_mul,
      neg_mul, div_neg, ← neg_div, neg_sub]

/-- The fraction of the inversion formula is continuous. -/
theorem chfKernel_continuous (a b : ℝ) : Continuous (chfKernel a b) := by
  have h : chfKernel a b = fun t : ℝ => ∫ x in a..b, Complex.exp (-(Complex.I * t * x)) :=
    funext (chfKernel_eq_integral a b)
  rw [h]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop) a b

/-- The fraction of the inversion formula is at most `|b - a|` in modulus. -/
theorem chfKernel_norm_le (a b t : ℝ) : ‖chfKernel a b t‖ ≤ |b - a| := by
  rw [chfKernel_eq_integral, ← one_mul |b - a|]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => (chf_norm_exp_neg t x).le

/-- An integral over `(-T, T)` folded to `(0, T)`. -/
theorem chf_integral_fold {g : ℝ → ℂ} (hg : Continuous g) (T : ℝ) :
    ∫ t in -T..T, g t = ∫ t in (0 : ℝ)..T, (g t + g (-t)) := by
  have hg' : Continuous fun t => g (-t) := hg.comp continuous_neg
  rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hg'.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg, neg_zero, add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)).symm

/-- The two values of the integrand of the inversion formula at `t` and `-t` add up to a real
number. -/
theorem chf_kernel_fold (a b x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    chfKernel a b t * Complex.exp (Complex.I * t * x) +
        chfKernel a b (-t) * Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * x) =
      ((2 * ((x - a) * Real.sinc ((x - a) * t) - (x - b) * Real.sinc ((x - b) * t)) : ℝ) : ℂ) := by
  have e : ∀ s c : ℝ, Complex.exp (-(Complex.I * s * c)) * Complex.exp (Complex.I * s * x) =
      (Real.cos ((x - c) * s) : ℂ) + (Real.sin ((x - c) * s) : ℂ) * Complex.I := fun s c => by
    rw [← Complex.exp_add, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    congr 1
    push_cast
    ring
  have hk : ∀ s : ℝ, s ≠ 0 → chfKernel a b s * Complex.exp (Complex.I * s * x) =
      ((Real.cos ((x - a) * s) : ℂ) + (Real.sin ((x - a) * s) : ℂ) * Complex.I -
        ((Real.cos ((x - b) * s) : ℂ) + (Real.sin ((x - b) * s) : ℂ) * Complex.I)) /
          (Complex.I * s) := fun s hs => by
    rw [chfKernel, ite_eq_right hs, div_mul_eq_mul_div, sub_mul, e, e]
  rw [hk t ht, hk (-t) (neg_ne_zero.2 ht), ← chf_sin_div ht, ← chf_sin_div ht]
  simp only [mul_neg, Real.cos_neg, Real.sin_neg]
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  generalize Real.sin ((x - a) * t) = s₁
  generalize Real.sin ((x - b) * t) = s₂
  generalize Real.cos ((x - a) * t) = c₁
  generalize Real.cos ((x - b) * t) = c₂
  push_cast
  field_simp
  ring

/-- The integral of the kernel against `e^{itx}` is a difference of two sine integrals. -/
theorem chf_kernel_integral (a b x T : ℝ) :
    ∫ t in -T..T, chfKernel a b t * Complex.exp (Complex.I * t * x) =
      ((2 * (chfSineIntegral ((x - a) * T) - chfSineIntegral ((x - b) * T)) : ℝ) : ℂ) := by
  have hg : Continuous fun t : ℝ => chfKernel a b t * Complex.exp (Complex.I * t * x) :=
    (chfKernel_continuous a b).mul (by fun_prop)
  have hs : ∀ c : ℝ, Continuous fun t : ℝ => (x - c) * Real.sinc ((x - c) * t) := fun c =>
    continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
  have hc : ∀ c : ℝ, ∫ t in (0 : ℝ)..T, (x - c) * Real.sinc ((x - c) * t) =
      chfSineIntegral ((x - c) * T) := fun c => by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left, mul_zero,
      chfSineIntegral_eq_sinc]
  rw [chf_integral_fold hg]
  have h1 : ∫ t in (0 : ℝ)..T, (chfKernel a b t * Complex.exp (Complex.I * t * x) +
        chfKernel a b (-t) * Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * x)) =
      ∫ t in (0 : ℝ)..T, ((2 * ((x - a) * Real.sinc ((x - a) * t) -
        (x - b) * Real.sinc ((x - b) * t)) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [chf_ae_ne_zero] with t ht _
    exact chf_kernel_fold a b x ht
  rw [h1, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hs a).intervalIntegrable _ _) ((hs b).intervalIntegrable _ _),
    hc, hc]

/-- The integral of the inversion formula, as an integral over the law. -/
theorem chf_inversion_fubini (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ) {T : ℝ}
    (hT : 0 ≤ T) :
    ∫ t in -T..T, chfKernel a b t * chfLaw μ t =
      ((∫ x, 2 * (chfSineIntegral ((x - a) * T) - chfSineIntegral ((x - b) * T)) ∂μ : ℝ) : ℂ) := by
  have hTT : -T ≤ T := by linarith
  have hint : Integrable
      (fun p : ℝ × ℝ => chfKernel a b p.1 * Complex.exp (Complex.I * p.1 * p.2))
      ((volume.restrict (Ioc (-T) T)).prod μ) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable
      (((chfKernel_continuous a b).comp continuous_fst).mul (by fun_prop))) |b - a|
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, chf_norm_exp, mul_one]
    exact chfKernel_norm_le a b p.1
  rw [intervalIntegral.integral_of_le hTT, ← integral_complex_ofReal]
  have h1 : ∀ t, chfKernel a b t * chfLaw μ t =
      ∫ x, chfKernel a b t * Complex.exp (Complex.I * t * x) ∂μ := fun t =>
    (integral_const_mul _ _).symm
  simp only [h1]
  refine (integral_integral_swap
    (f := fun t x : ℝ => chfKernel a b t * Complex.exp (Complex.I * t * x)) hint).trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← intervalIntegral.integral_of_le hTT, chf_kernel_integral]

/-- The limit of the difference of the sine integrals. -/
theorem chf_sign_eq_indicator {a b : ℝ} (hab : a < b) (x : ℝ) :
    (Real.sign (x - a) - Real.sign (x - b)) / 2 =
      (Ioo a b).indicator (fun _ => (1 : ℝ)) x + ({a} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) x +
        ({b} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) x := by
  rcases lt_trichotomy x a with h | rfl | h
  · have h' := h.trans hab
    rw [Real.sign_of_neg (sub_neg.2 h), Real.sign_of_neg (sub_neg.2 h'),
      indicator_of_notMem (fun hx => (hx.1.trans h).false),
      indicator_of_notMem (fun hx => h.ne hx), indicator_of_notMem (fun hx => h'.ne hx)]
    norm_num
  · rw [sub_self, Real.sign_zero, Real.sign_of_neg (sub_neg.2 hab),
      indicator_of_notMem (fun hx : _ ∈ Ioo _ _ => hx.1.false), indicator_of_mem (mem_singleton x),
      indicator_of_notMem (fun hx => hab.ne hx)]
    norm_num
  · rw [Real.sign_of_pos (sub_pos.2 h)]
    rcases lt_trichotomy x b with h' | rfl | h'
    · rw [Real.sign_of_neg (sub_neg.2 h'), indicator_of_mem (show x ∈ Ioo a b from ⟨h, h'⟩),
        indicator_of_notMem (fun hx => h.ne' hx), indicator_of_notMem (fun hx => h'.ne hx)]
      norm_num
    · rw [sub_self, Real.sign_zero, indicator_of_notMem (fun hx : _ ∈ Ioo _ _ => hx.2.false),
        indicator_of_notMem (fun hx => h.ne' hx), indicator_of_mem (mem_singleton x)]
      norm_num
    · rw [Real.sign_of_pos (sub_pos.2 h'), indicator_of_notMem (fun hx => (hx.2.trans h').false),
        indicator_of_notMem (fun hx => h.ne' hx), indicator_of_notMem (fun hx => h'.ne' hx)]
      norm_num

/-- The integral of the limit in the inversion formula. -/
theorem chf_sign_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (hab : a < b) :
    ∫ x, (Real.sign (x - a) - Real.sign (x - b)) / 2 ∂μ =
      μ.real (Ioo a b) + μ.real {a} / 2 + μ.real {b} / 2 := by
  have hi : ∀ (s : Set ℝ) (c : ℝ), MeasurableSet s → Integrable (s.indicator fun _ => c) μ :=
    fun s c hs => (integrable_const c).indicator hs
  simp only [chf_sign_eq_indicator hab]
  have i1 := hi (Ioo a b) 1 measurableSet_Ioo
  have i2 := hi {a} (1 / 2) (measurableSet_singleton a)
  have i3 := hi {b} (1 / 2) (measurableSet_singleton b)
  have e1 : ∫ x, ((Ioo a b).indicator (fun _ => (1 : ℝ)) x +
      ({a} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) x +
      ({b} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) x) ∂μ =
      ∫ x, ((Ioo a b).indicator (fun _ => (1 : ℝ)) x +
        ({a} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) x) ∂μ +
      ∫ x, ({b} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) x ∂μ := integral_add (i1.add i2) i3
  have e2 : ∫ x, ((Ioo a b).indicator (fun _ => (1 : ℝ)) x +
      ({a} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) x) ∂μ =
      ∫ x, (Ioo a b).indicator (fun _ => (1 : ℝ)) x ∂μ +
      ∫ x, ({a} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) x ∂μ := integral_add i1 i2
  rw [e1, e2, integral_indicator_const _ measurableSet_Ioo,
    integral_indicator_const _ (measurableSet_singleton a),
    integral_indicator_const _ (measurableSet_singleton b)]
  simp only [smul_eq_mul]
  ring

/-- **Theorem (the inversion formula).** Let `μ` be a probability on `ℝ` with the characteristic
function `φ`. For real `a < b`, the numbers
`(1 / 2π) ∫_{-T}^{T} (e^{-ita} - e^{-itb}) / (it) φ(t) dt` tend to
`μ((a, b)) + μ({a}) / 2 + μ({b}) / 2` as `T → ∞`. At `t = 0` the fraction has the value `b - a`,
its limit.

In Lean: the fraction is `chfKernel a b t`. -/
@[book "thm:chf-inversion"]
theorem chf_inversion (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (hab : a < b) :
    Tendsto (fun T : ℝ => 1 / (2 * (Real.pi : ℂ)) * ∫ t in -T..T, chfKernel a b t * chfLaw μ t)
      atTop (𝓝 ((μ.real (Ioo a b) + μ.real {a} / 2 + μ.real {b} / 2 : ℝ) : ℂ)) := by
  have hpi := Real.pi_pos
  have h1 : Tendsto (fun T : ℝ => ∫ x, 1 / (2 * Real.pi) *
      (2 * (chfSineIntegral ((x - a) * T) - chfSineIntegral ((x - b) * T))) ∂μ) atTop
      (𝓝 (∫ x, (Real.sign (x - a) - Real.sign (x - b)) / 2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1 / (2 * Real.pi) * 16)
      (Eventually.of_forall fun T => ?_) (Eventually.of_forall fun T => ae_of_all _ fun x => ?_)
      (integrable_const _) (ae_of_all _ fun x => ?_)
    · have h := chfSineIntegral_continuous
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 := abs_le.1 (chf_sine_bound ((x - a) * T))
      have h3 := abs_le.1 (chf_sine_bound ((x - b) * T))
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    · have h2 := (((chf_sine_tendsto_mul (x - a)).sub (chf_sine_tendsto_mul (x - b))).const_mul
        2).const_mul (1 / (2 * Real.pi))
      have h3 : 1 / (2 * Real.pi) * (2 * (Real.sign (x - a) * (Real.pi / 2) -
          Real.sign (x - b) * (Real.pi / 2))) = (Real.sign (x - a) - Real.sign (x - b)) / 2 := by
        field_simp
      rwa [h3] at h2
  rw [chf_sign_integral μ hab] at h1
  refine ((Complex.continuous_ofReal.tendsto _).comp h1).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [Function.comp_apply, chf_inversion_fubini μ a b hT, integral_const_mul]
  push_cast
  rfl

end Inversion

section Density

/-- The function `x ↦ ∫ e^{-itx} f(t) dt` for an integrable function `f`. -/
noncomputable def chfTransform (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-(Complex.I * t * x)) * f t

/-- The integrand of the transform is integrable. -/
theorem chfTransform_integrable {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    Integrable fun t : ℝ => Complex.exp (-(Complex.I * t * x)) * f t :=
  hf.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun t => (chf_norm_exp_neg t x).le)

/-- The transform of an integrable function is continuous. -/
theorem chfTransform_continuous {f : ℝ → ℂ} (hf : Integrable f) : Continuous (chfTransform f) := by
  refine continuous_of_dominated (fun x => (chfTransform_integrable hf x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun t => ?_) hf.norm (ae_of_all _ fun t => by fun_prop)
  rw [norm_mul, chf_norm_exp_neg, one_mul]

/-- The transform of an integrable function is bounded by the integral of its modulus. -/
theorem chfTransform_norm_le (f : ℝ → ℂ) (x : ℝ) : ‖chfTransform f x‖ ≤ ∫ t, ‖f t‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [norm_mul, chf_norm_exp_neg, one_mul]

/-- The characteristic function at `-t` is the conjugate of its value at `t`. -/
theorem chfLaw_neg (μ : Measure ℝ) (t : ℝ) : chfLaw μ (-t) = conj (chfLaw μ t) := by
  rw [chfLaw_eq_charFun, charFun_neg]

/-- The transform of a function with `f(-t) = conj f(t)` is real. -/
theorem chfTransform_real {f : ℝ → ℂ} (h : ∀ t, f (-t) = conj (f t)) (x : ℝ) :
    ((chfTransform f x).re : ℂ) = chfTransform f x := by
  refine Complex.conj_eq_iff_re.1 ?_
  have h1 : conj (chfTransform f x) =
      ∫ t : ℝ, conj (Complex.exp (-(Complex.I * t * x)) * f t) := integral_conj.symm
  rw [h1, chfTransform,
    ← integral_neg_eq_self (fun t : ℝ => Complex.exp (-(Complex.I * t * x)) * f t)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [map_mul, h, ← Complex.exp_conj]
  congr 2
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The integral of the transform over `(a, b)`. -/
theorem chfTransform_integral {f : ℝ → ℂ} (hf : Integrable f) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, chfTransform f x = ∫ t, chfKernel a b t * f t := by
  have hint : Integrable (fun p : ℝ × ℝ => Complex.exp (-(Complex.I * p.2 * p.1)) * f p.2)
      ((volume.restrict (Ioc a b)).prod volume) := by
    refine (hf.comp_snd (volume.restrict (Ioc a b))).bdd_mul (c := 1)
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun p => (chf_norm_exp_neg p.2 p.1).le)
  rw [intervalIntegral.integral_of_le hab]
  refine (integral_integral_swap
    (f := fun x t : ℝ => Complex.exp (-(Complex.I * t * x)) * f t) hint).trans ?_
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [integral_mul_const]
  rw [← intervalIntegral.integral_of_le hab, chfKernel_eq_integral]

/-- **Proposition (a density from an integrable characteristic function).** If `∫ |φ(t)| dt < ∞`,
then `μ` has a bounded continuous density `f(x) = (1 / 2π) ∫ e^{-itx} φ(t) dt`. -/
@[book "prop:chf-density"]
theorem chf_density (μ : Measure ℝ) [IsProbabilityMeasure μ] (hφ : Integrable (chfLaw μ)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x : ℝ, (f x : ℂ) = 1 / (2 * (Real.pi : ℂ)) *
        ∫ t : ℝ, Complex.exp (-(Complex.I * t * x)) * chfLaw μ t) ∧
      μ = volume.withDensity fun x => ENNReal.ofReal (f x) := by
  have hpi := Real.pi_pos
  let f : ℝ → ℝ := fun x => 1 / (2 * Real.pi) * (chfTransform (chfLaw μ) x).re
  have hfc : Continuous f :=
    continuous_const.mul (Complex.continuous_re.comp (chfTransform_continuous hφ))
  have hfg : ∀ x : ℝ, (f x : ℂ) = 1 / (2 * (Real.pi : ℂ)) * chfTransform (chfLaw μ) x :=
    fun x => by
      rw [← chfTransform_real (chfLaw_neg μ) x]
      simp only [f]
      push_cast
      rfl
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |f x| ≤ C := by
    refine ⟨1 / (2 * Real.pi) * ∫ t, ‖chfLaw μ t‖, fun x => ?_⟩
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi))]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (chfTransform_norm_le _ x)) (by positivity)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hint : ∀ {a b : ℝ}, a < b →
      ∫ x in a..b, f x = μ.real (Ioo a b) + μ.real {a} / 2 + μ.real {b} / 2 := by
    intro a b hab
    have h1 : Tendsto (fun T : ℝ => 1 / (2 * (Real.pi : ℂ)) *
        ∫ t in -T..T, chfKernel a b t * chfLaw μ t) atTop
        (𝓝 (1 / (2 * (Real.pi : ℂ)) * ∫ t, chfKernel a b t * chfLaw μ t)) := by
      refine Tendsto.const_mul _ (intervalIntegral_tendsto_integral ?_ tendsto_neg_atTop_atBot
        tendsto_id)
      exact hφ.bdd_mul (c := |b - a|) (chfKernel_continuous a b).aestronglyMeasurable
        (ae_of_all _ fun t => chfKernel_norm_le a b t)
    have h2 := tendsto_nhds_unique h1 (chf_inversion μ hab)
    rw [← chfTransform_integral hφ hab.le, ← intervalIntegral.integral_const_mul] at h2
    simp only [← hfg] at h2
    rw [intervalIntegral.integral_ofReal] at h2
    exact Complex.ofReal_injective h2
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x
    by_contra hx
    rw [not_le] at hx
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 ((hfc.tendsto x).eventually_lt_const hx)
    have h1 : x - δ < x + δ := by linarith
    have h2 : 0 < ∫ y in (x - δ)..(x + δ), -f y := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (hfc.neg.intervalIntegrable _ _) (fun y hy => ?_) h1
      refine neg_pos.2 (h ?_)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    rw [intervalIntegral.integral_neg, hint h1] at h2
    have h3 : 0 ≤ μ.real (Ioo (x - δ) (x + δ)) := measureReal_nonneg
    have h4 : 0 ≤ μ.real {x - δ} := measureReal_nonneg
    have h5 : 0 ≤ μ.real {x + δ} := measureReal_nonneg
    linarith
  have hat : ∀ a, μ.real {a} = 0 := by
    intro a
    by_contra h0
    have hm : 0 < μ.real {a} := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have hd : 0 < μ.real {a} / (4 * (C + 1)) := by positivity
    have h1 := hint (a := a) (b := a + μ.real {a} / (4 * (C + 1))) (by linarith)
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a)
      (b := a + μ.real {a} / (4 * (C + 1))) (f := f) (C := C) fun x _ => hC x
    rw [add_sub_cancel_left, abs_of_pos hd, Real.norm_eq_abs] at h2
    have h3 : C * (μ.real {a} / (4 * (C + 1))) ≤ μ.real {a} / 4 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h4 := le_abs_self (∫ x in a..(a + μ.real {a} / (4 * (C + 1))), f x)
    have h5 : 0 ≤ μ.real (Ioo a (a + μ.real {a} / (4 * (C + 1)))) := measureReal_nonneg
    have h6 : 0 ≤ μ.real {a + μ.real {a} / (4 * (C + 1))} := measureReal_nonneg
    linarith
  refine ⟨f, hfc, ⟨C, hC⟩, hf0, hfg, Real.measure_ext_Ioo_rat fun a b => ?_⟩
  rcases le_or_gt (b : ℝ) a with h | h
  · rw [Ioo_eq_empty (not_lt.2 h), measure_empty, measure_empty]
  · have h1 := hint h
    rw [hat, hat, zero_div, add_zero, add_zero, intervalIntegral.integral_of_le h.le,
      integral_Ioc_eq_integral_Ioo] at h1
    have hfi : IntegrableOn f (Ioo (a : ℝ) b) :=
      (hfc.integrableOn_Icc (a := (a : ℝ)) (b := b)).mono_set Ioo_subset_Icc_self
    rw [withDensity_apply _ measurableSet_Ioo,
      ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0), h1,
      ofReal_measureReal (measure_ne_top _ _)]

end Density

section Atoms

/-- **Proposition (the atoms from the characteristic function).** For each real `a`, the mass
`μ({a})` is the limit of `(1 / 2T) ∫_{-T}^{T} e^{-ita} φ(t) dt` as `T → ∞`. -/
@[book "prop:chf-atoms"]
theorem chf_atoms (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    Tendsto (fun T : ℝ => 1 / (2 * (T : ℂ)) *
      ∫ t in -T..T, Complex.exp (-(Complex.I * t * a)) * chfLaw μ t) atTop
      (𝓝 (μ.real {a} : ℂ)) := by
  have hm : Measurable fun x : ℝ => x - a := measurable_id.sub_const a
  have hν : IsProbabilityMeasure (μ.map fun x => x - a) := inferInstance
  have h1 : ∀ t : ℝ, Complex.exp (-(Complex.I * t * a)) * chfLaw μ t =
      charFun (μ.map fun x => x - a) t := fun t => by
    rw [← chfLaw_eq_charFun, chfLaw, chfLaw, ← integral_const_mul,
      integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : Tendsto (fun T : ℝ => ∫ x, Real.sinc (T * (x - a)) ∂μ) atTop
      (𝓝 (∫ x, ({a} : Set ℝ).indicator (fun _ => (1 : ℝ)) x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun T => ?_) (Eventually.of_forall fun T => ae_of_all _ fun x =>
        Real.abs_sinc_le_one _) (integrable_const _) (ae_of_all _ fun x => ?_)
    · exact (Real.continuous_sinc.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).aestronglyMeasurable
    · rcases eq_or_ne x a with rfl | hx
      · simp only [sub_self, mul_zero, Real.sinc_zero, indicator_of_mem (mem_singleton x)]
        exact tendsto_const_nhds
      · rw [indicator_of_notMem (fun h => hx h)]
        have hx' : x - a ≠ 0 := sub_ne_zero.2 hx
        have h3 : Tendsto (fun T : ℝ => |x - a|⁻¹ / T) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        refine squeeze_zero_norm' ?_ h3
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        rw [Real.sinc_of_ne_zero (mul_ne_zero hT.ne' hx'), norm_div, norm_mul,
          Real.norm_of_nonneg hT.le, Real.norm_eq_abs, Real.norm_eq_abs, inv_eq_one_div,
          div_div, mul_comm |x - a| T]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
          (mul_nonneg hT.le (abs_nonneg _))
  rw [integral_indicator_const _ (measurableSet_singleton a), smul_eq_mul, mul_one] at h2
  refine ((Complex.continuous_ofReal.tendsto _).comp h2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  simp only [h1, Function.comp_apply]
  rw [integral_charFun_Icc hT, integral_map hm.aemeasurable (f := fun y => Real.sinc (T * y))
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable]
  field_simp

end Atoms

end Math3.P3
