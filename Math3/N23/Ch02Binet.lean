/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Math3.N23.Ch02Stirling

/-!
# N23 Chapter 2: Binet's first formula

The remainder `μ(z)` of Stirling's formula as a Laplace integral, from Chapter 2 of N23 Special
Functions, Asymptotics and Approximation.

The proof starts from `μ(z) = 1 / 2 ∫_0^∞ (B_2 - B̃_2(x)) (z + x) ^ (-2) dx`, writes
`(z + x) ^ (-2)` as the integral of `t e ^ (-(z + x) t)` over `t > 0`, and changes the order of
integration. The inner integral is a Laplace transform of a function with period `1`, which has a
closed form.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory
open scoped Real

/-! ## The periodic weight -/

/-- The weight `B_2 - B̃_2(x)`. -/
noncomputable def binetWeight (x : ℝ) : ℝ := (bernoulli 2 : ℝ) - periodicBernoulli 2 x

theorem binetWeight_eq (x : ℝ) : binetWeight x = Int.fract x - Int.fract x ^ 2 := by
  rw [binetWeight, periodicBernoulli, bernoulliFun_two, bernoulli_two]
  push_cast
  ring

theorem binetWeight_nonneg (x : ℝ) : 0 ≤ binetWeight x := by
  rw [binetWeight_eq]
  nlinarith [Int.fract_nonneg x, Int.fract_lt_one x]

theorem binetWeight_le_one (x : ℝ) : binetWeight x ≤ 1 := by
  rw [binetWeight_eq]
  nlinarith [Int.fract_nonneg x, Int.fract_lt_one x]

theorem norm_binetWeight_le (x : ℝ) : ‖binetWeight x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (binetWeight_nonneg x)]
  exact binetWeight_le_one x

theorem binetWeight_add_one (x : ℝ) : binetWeight (x + 1) = binetWeight x := by
  rw [binetWeight_eq, binetWeight_eq, Int.fract_add_one]

theorem measurable_binetWeight : Measurable binetWeight :=
  measurable_const.sub (measurable_periodicBernoulli 2)

/-! ## The integral of `t e ^ (-w t)` -/

theorem integral_mul_exp_neg {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-(r * t))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t * Real.exp (-(r * t)) = (r ^ 2)⁻¹ := by
  have h1 : ∫ t in Ioi (0 : ℝ), t * Real.exp (-(r * t)) = (r ^ 2)⁻¹ := by
    have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := r) two_pos hr
    have h3 : Real.Gamma 2 = 1 := by
      have h4 := Real.Gamma_nat_eq_factorial 1
      rwa [Nat.cast_one, one_add_one_eq_two, Nat.factorial_one, Nat.cast_one] at h4
    have h5 (t : ℝ) : t ^ ((2 : ℝ) - 1) = t := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    simp only [h5] at h2
    rw [h2, h3, mul_one, Real.rpow_two, one_div, inv_pow]
  exact ⟨Integrable.of_integral_ne_zero (h1.trans_ne (by positivity)), h1⟩

theorem norm_mul_cexp_neg (w : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) * Complex.exp (-(w * t))‖ = t * Real.exp (-(w.re * t)) := by
  have h1 : (-(w * (t : ℂ))).re = -(w.re * t) := by
    rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp, h1]

theorem integrableOn_mul_cexp_neg {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) * Complex.exp (-(w * t))) (Ioi 0) := by
  have hc : Continuous fun t : ℝ => (t : ℂ) * Complex.exp (-(w * t)) := by fun_prop
  refine (integral_mul_exp_neg hw).1.mono' hc.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  exact (norm_mul_cexp_neg w (le_of_lt ht)).le

theorem tendsto_mul_cexp_neg {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun t : ℝ => (t : ℂ) * Complex.exp (-(w * t))) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => Complex.exp (-(w * t))) atTop (𝓝 0) := by
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 w.re hw).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [norm_mul_cexp_neg w ht, Real.rpow_one, neg_mul]
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 w.re hw).congr' ?_
    filter_upwards with t
    have h1 : (-(w * (t : ℂ))).re = -w.re * t := by
      rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        neg_mul]
    rw [Real.rpow_zero, one_mul, Complex.norm_exp, h1]

theorem hasDerivAt_mul_cexp_primitive {w : ℂ} (hw : w ≠ 0) (t : ℝ) :
    HasDerivAt (fun y : ℝ => -(((y : ℂ) / w + 1 / w ^ 2) * Complex.exp (-(w * y))))
      ((t : ℂ) * Complex.exp (-(w * t))) t := by
  have h0 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := by
    have h := (hasDerivAt_id' t).ofReal_comp
    rwa [Complex.ofReal_one] at h
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) / w + 1 / w ^ 2) (1 / w) t :=
    (h0.div_const w).add_const (1 / w ^ 2)
  have h2 : HasDerivAt (fun y : ℝ => Complex.exp (-(w * (y : ℂ))))
      (Complex.exp (-(w * t)) * -(w * 1)) t := ((h0.const_mul w).fun_neg).cexp
  refine ((h1.fun_mul h2).fun_neg).congr_deriv ?_
  generalize Complex.exp (-(w * t)) = E
  have h3 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  linear_combination ((t : ℂ) * E + w⁻¹ * E) * h3

theorem integral_mul_cexp_neg {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-(w * t)) = (w ^ 2)⁻¹ := by
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw; exact lt_irrefl _ hw
  obtain ⟨h1, h2⟩ := tendsto_mul_cexp_neg hw
  have h3 : Tendsto (fun y : ℝ => -(((y : ℂ) / w + 1 / w ^ 2) * Complex.exp (-(w * y)))) atTop
      (𝓝 0) := by
    have h4 := ((h1.const_mul (1 / w)).add (h2.const_mul (1 / w ^ 2))).neg
    rw [mul_zero, mul_zero, add_zero, neg_zero] at h4
    refine h4.congr fun y => ?_
    ring
  have h5 := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    (hasDerivAt_mul_cexp_primitive hw0 0).continuousAt.continuousWithinAt
    (fun t _ => hasDerivAt_mul_cexp_primitive hw0 t) (integrableOn_mul_cexp_neg hw) h3
  rw [h5, Complex.ofReal_zero, zero_div, mul_zero, neg_zero, Complex.exp_zero, zero_add, mul_one,
    zero_sub, neg_neg, one_div]

/-! ## The Laplace transform of the weight -/

/-- The Laplace transform of `B_2 - B̃_2(x)`. -/
noncomputable def binetLaplace (t : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), binetWeight x * Real.exp (-(x * t))

theorem integrableOn_binetWeight_mul_exp {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => binetWeight x * Real.exp (-(x * t))) (Ioi 0) := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-(x * t))) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 ht) 0).congr_fun (fun x _ => ?_)
      measurableSet_Ioi
    have h2 : -t * x = -(x * t) := by ring
    exact congrArg Real.exp h2
  exact Integrable.bdd_mul (c := 1) (f := binetWeight) h1
    measurable_binetWeight.aestronglyMeasurable (Eventually.of_forall norm_binetWeight_le)

theorem integral_unit_binetWeight {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..1, binetWeight x * Real.exp (-(x * t)) =
      (t * (1 + Real.exp (-t)) - 2 * (1 - Real.exp (-t))) / t ^ 3 := by
  have h1 : ∫ x in (0 : ℝ)..1, binetWeight x * Real.exp (-(x * t)) =
      ∫ x in (0 : ℝ)..1, (x - x ^ 2) * Real.exp (-(x * t)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have h2 : binetWeight x = x - x ^ 2 := by
      rw [binetWeight_eq]
      rcases hx.2.lt_or_eq with h | h
      · rw [Int.fract_eq_self.2 ⟨hx.1, h⟩]
      · rw [h, Int.fract_one]
        norm_num
    exact congrArg (· * Real.exp (-(x * t))) h2
  have ht0 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have h3 (x : ℝ) : HasDerivAt (fun y : ℝ => ((y ^ 2 - y) * t⁻¹ + (2 * y - 1) * t⁻¹ ^ 2 +
      2 * t⁻¹ ^ 3) * Real.exp (-(y * t))) ((x - x ^ 2) * Real.exp (-(x * t))) x := by
    have h4 : HasDerivAt (fun y : ℝ => y ^ 2 - y) (2 * x - 1) x := by
      have h := (hasDerivAt_pow 2 x).fun_sub (hasDerivAt_id' x)
      refine h.congr_deriv ?_
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
    have h5 : HasDerivAt (fun y : ℝ => 2 * y - 1) 2 x := by
      have h := ((hasDerivAt_id' x).const_mul (2 : ℝ)).sub_const 1
      rwa [mul_one] at h
    have h6 : HasDerivAt (fun y : ℝ => Real.exp (-(y * t))) (Real.exp (-(x * t)) * -(1 * t)) x :=
      (((hasDerivAt_id' x).mul_const t).fun_neg).exp
    have h7 := (((h4.mul_const t⁻¹).fun_add (h5.mul_const (t⁻¹ ^ 2))).add_const
      (2 * t⁻¹ ^ 3)).fun_mul h6
    refine h7.congr_deriv ?_
    generalize Real.exp (-(x * t)) = E
    linear_combination (-(E * ((x ^ 2 - x) + (2 * x - 1) * t⁻¹ + 2 * t⁻¹ ^ 2))) * ht0
  have h8 : ∫ x in (0 : ℝ)..1, (x - x ^ 2) * Real.exp (-(x * t)) =
      (((1 : ℝ) ^ 2 - 1) * t⁻¹ + (2 * 1 - 1) * t⁻¹ ^ 2 + 2 * t⁻¹ ^ 3) * Real.exp (-(1 * t)) -
      (((0 : ℝ) ^ 2 - 0) * t⁻¹ + (2 * 0 - 1) * t⁻¹ ^ 2 + 2 * t⁻¹ ^ 3) * Real.exp (-(0 * t)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun x _ => h3 x)
      ((by fun_prop : Continuous fun x : ℝ =>
        (x - x ^ 2) * Real.exp (-(x * t))).intervalIntegrable 0 1)
  rw [h1, h8, zero_mul, neg_zero, Real.exp_zero, one_mul, eq_div_iff (pow_pos ht 3).ne']
  generalize Real.exp (-t) = E
  have h9 : t⁻¹ ^ 2 * t ^ 3 = t := by
    rw [show t⁻¹ ^ 2 * t ^ 3 = (t * t⁻¹) ^ 2 * t by ring, ht0, one_pow, one_mul]
  have h10 : t⁻¹ ^ 3 * t ^ 3 = 1 := by
    rw [← mul_pow, mul_comm, ht0, one_pow]
  linear_combination (E + 1) * h9 + (2 * E - 2) * h10

theorem binetLaplace_mul {t : ℝ} (ht : 0 < t) :
    binetLaplace t * (1 - Real.exp (-t)) =
      (t * (1 + Real.exp (-t)) - 2 * (1 - Real.exp (-t))) / t ^ 3 := by
  have hi := integrableOn_binetWeight_mul_exp ht
  have h1 := intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi (zero_le_one (α := ℝ))))
  have h2 := (measurePreserving_add_right volume (1 : ℝ)).setIntegral_preimage_emb
    (measurableEmbedding_addRight 1) (fun x : ℝ => binetWeight x * Real.exp (-(x * t))) (Ioi 1)
  rw [preimage_add_const_Ioi, sub_self] at h2
  have h3 (x : ℝ) : binetWeight (x + 1) * Real.exp (-((x + 1) * t)) =
      Real.exp (-t) * (binetWeight x * Real.exp (-(x * t))) := by
    rw [binetWeight_add_one, show -((x + 1) * t) = -t + -(x * t) by ring, Real.exp_add]
    ring
  simp only [h3] at h2
  rw [MeasureTheory.integral_const_mul] at h2
  rw [integral_unit_binetWeight ht, ← h2] at h1
  have h4 : binetLaplace t = ∫ x in Ioi (0 : ℝ), binetWeight x * Real.exp (-(x * t)) := rfl
  rw [← h4] at h1
  linear_combination -h1

theorem binet_closed_form {t G E e : ℝ} (ht : t ≠ 0) (he : e - 1 ≠ 0) (h2 : e * E = 1)
    (h1 : G * (1 - E) * t ^ 3 = t * (1 + E) - 2 * (1 - E)) :
    1 / 2 * (t * G) = (1 / (e - 1) - 1 / t + 1 / 2) / t := by
  have h3 : G * ((e - 1) * t ^ 3) = t * (e + 1) - 2 * (e - 1) := by
    linear_combination e * h1 + (G * t ^ 3 + t + 2) * h2
  rw [← eq_div_iff (mul_ne_zero he (pow_ne_zero 3 ht))] at h3
  rw [h3]
  field_simp
  ring

theorem mul_binetLaplace_div_two {t : ℝ} (ht : 0 < t) :
    1 / 2 * (t * binetLaplace t) = (1 / (Real.exp t - 1) - 1 / t + 1 / 2) / t := by
  have h1 := binetLaplace_mul ht
  rw [eq_div_iff (pow_pos ht 3).ne'] at h1
  have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact binet_closed_form ht.ne' (sub_pos.2 (Real.one_lt_exp_iff.2 ht)).ne' h2 h1

/-! ## The change of the order of integration -/

/-- The integrand of the double integral. -/
noncomputable def binetKernel (z : ℂ) (x t : ℝ) : ℂ :=
  (binetWeight x : ℂ) * ((t : ℂ) * Complex.exp (-((z + x) * t)))

theorem re_add_ofReal_pos {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : 0 < x) : 0 < (z + x).re := by
  rw [Complex.add_re, Complex.ofReal_re]
  exact add_pos hz hx

theorem integrable_binetKernel {z : ℂ} (hz : 0 < z.re) :
    Integrable (Function.uncurry (binetKernel z))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hc : Continuous fun p : ℝ × ℝ => (p.2 : ℂ) * Complex.exp (-((z + p.1) * p.2)) := by
    fun_prop
  have hm : Measurable (Function.uncurry (binetKernel z)) :=
    (Complex.measurable_ofReal.comp (measurable_binetWeight.comp measurable_fst)).mul hc.measurable
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
    exact (integrableOn_mul_cexp_neg (re_add_ofReal_pos hz hx)).const_mul (binetWeight x : ℂ)
  · have h1 : IntegrableOn (fun x : ℝ => binetWeight x * ((z.re + x) ^ 2)⁻¹) (Ioi 0) :=
      Integrable.bdd_mul (c := 1) (f := binetWeight) (integrableOn_inv_add_pow hz 0)
        measurable_binetWeight.aestronglyMeasurable (Eventually.of_forall norm_binetWeight_le)
    refine h1.congr ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
    have h2 := re_add_ofReal_pos hz hx
    have h3 : ∫ t in Ioi (0 : ℝ), ‖binetKernel z x t‖ =
        ∫ t in Ioi (0 : ℝ), binetWeight x * (t * Real.exp (-((z + x).re * t))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have h4 : ‖binetKernel z x t‖ = binetWeight x * (t * Real.exp (-((z + x).re * t))) := by
        rw [binetKernel, norm_mul, norm_mul_cexp_neg _ (le_of_lt ht), Complex.norm_real,
          Real.norm_of_nonneg (binetWeight_nonneg x)]
      exact h4
    have h5 : ∫ t in Ioi (0 : ℝ), ‖binetKernel z x t‖ = binetWeight x * ((z.re + x) ^ 2)⁻¹ := by
      rw [h3, MeasureTheory.integral_const_mul, (integral_mul_exp_neg h2).2, Complex.add_re,
        Complex.ofReal_re]
    exact h5.symm

theorem integral_binetKernel_right {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), binetKernel z x t = stirlingKernel 0 z x := by
  simp only [binetKernel]
  rw [MeasureTheory.integral_const_mul, integral_mul_cexp_neg (re_add_ofReal_pos hz hx)]
  rfl

theorem integral_binetKernel_left (z : ℂ) {t : ℝ} (ht : 0 < t) :
    1 / 2 * ∫ x in Ioi (0 : ℝ), binetKernel z x t =
      ((1 / (Real.exp t - 1) - 1 / t + 1 / 2 : ℝ) : ℂ) * (Complex.exp (-(z * t)) / t) := by
  have h1 (x : ℝ) : binetKernel z x t = ((t : ℂ) * Complex.exp (-(z * t))) *
      ((binetWeight x * Real.exp (-(x * t)) : ℝ) : ℂ) := by
    rw [binetKernel, show -((z + x) * (t : ℂ)) = -(z * t) + -(x * t) by ring, Complex.exp_add,
      Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  have h2 : ∫ x in Ioi (0 : ℝ), ((binetWeight x * Real.exp (-(x * t)) : ℝ) : ℂ) =
      (binetLaplace t : ℂ) := integral_complex_ofReal
  simp only [h1]
  rw [MeasureTheory.integral_const_mul, h2]
  have h3 := congrArg (fun r : ℝ => (r : ℂ)) (mul_binetLaplace_div_two ht)
  simp only [Complex.ofReal_mul, Complex.ofReal_div _ t] at h3
  have h4 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [h4] at h3
  linear_combination Complex.exp (-(z * t)) * h3

/-- *Binet's first formula.* For `Re z > 0` let `μ(z)` be the remainder of Stirling's formula, that
is `Log Γ(z) = (z - 1 / 2) Log z - z + 1 / 2 log (2 π) + μ(z)`. Then
`μ(z) = ∫_0^∞ (1 / (e ^ t - 1) - 1 / t + 1 / 2) e ^ (-z t) / t dt`, and the integral converges
absolutely. -/
@[book "prop:eums-binet"]
theorem eums_binet {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => ((1 / (Real.exp t - 1) - 1 / t + 1 / 2 : ℝ) : ℂ) *
      (Complex.exp (-(z * t)) / t)) (Ioi 0) ∧
    logGamma z - ((z - 1 / 2) * Complex.log z - z + 1 / 2 * (Real.log (2 * π) : ℂ)) =
      ∫ t in Ioi (0 : ℝ), ((1 / (Real.exp t - 1) - 1 / t + 1 / 2 : ℝ) : ℂ) *
        (Complex.exp (-(z * t)) / t) := by
  have hi := integrable_binetKernel hz
  constructor
  · have h1 : IntegrableOn (fun t : ℝ => 1 / 2 * ∫ x in Ioi (0 : ℝ), binetKernel z x t) (Ioi 0) :=
      hi.integral_prod_right.const_mul (1 / 2)
    exact h1.congr_fun (fun t ht => integral_binetKernel_left z ht) measurableSet_Ioi
  · have hs : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl hz)
    have h1 := logGamma_eq_stirling hs 0
    rw [Finset.Icc_eq_empty (show ¬(1 : ℕ) ≤ 0 by norm_num), Finset.sum_empty, add_zero,
      stirlingRemainder_succ] at h1
    have h2 : ∫ x in Ioi (0 : ℝ), stirlingKernel 0 z x =
        ∫ x in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), binetKernel z x t :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => (integral_binetKernel_right hz hx).symm
    have h3 := integral_integral_swap hi
    have h4 : ∫ t in Ioi (0 : ℝ), ((1 / (Real.exp t - 1) - 1 / t + 1 / 2 : ℝ) : ℂ) *
        (Complex.exp (-(z * t)) / t) =
          ∫ t in Ioi (0 : ℝ), 1 / 2 * ∫ x in Ioi (0 : ℝ), binetKernel z x t :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => (integral_binetKernel_left z ht).symm
    rw [h4, MeasureTheory.integral_const_mul, ← h3, ← h2, h1, Nat.cast_zero, mul_zero, zero_add]
    ring

end Math3.N23
