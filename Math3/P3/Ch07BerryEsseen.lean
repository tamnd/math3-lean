/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Math3.P1.Ch06ContinuousDistributions
import Math3.P3.Ch06CommonLaws

/-!
# P3 Chapter 7: The smoothing inequality and the Berry-Esseen theorem

This module states and proves results of Chapter 7 of the volume P3.

* The smoothing kernel: a symmetric law with a characteristic function that vanishes outside
  `[-T, T]`, and the bound of its tails.
* The smoothing inequality: a bound of characteristic functions gives a bound of distribution
  functions.
* The Berry-Esseen theorem with the constant `3`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

section Kernel

/-- The characteristic function of the law of `-X`. -/
theorem lind_chfLaw_map_neg (μ : Measure ℝ) (t : ℝ) :
    chfLaw (μ.map fun y => -y) t = chfLaw μ (-t) := by
  rw [chfLaw, integral_map measurable_neg.aemeasurable (Measurable.aestronglyMeasurable
    (by fun_prop)), chfLaw]
  refine integral_congr_ae (ae_of_all _ fun x => congrArg Complex.exp ?_)
  push_cast
  ring

/-- The characteristic function of the law of `X / T`. -/
theorem lind_chfLaw_map_div (μ : Measure ℝ) (T t : ℝ) :
    chfLaw (μ.map fun y => y / T) t = chfLaw μ (t / T) := by
  have hm : Measurable fun y : ℝ => y / T := measurable_id.div_const T
  rw [chfLaw, integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)), chfLaw]
  refine integral_congr_ae (ae_of_all _ fun x => congrArg Complex.exp ?_)
  push_cast
  ring

/-- The tail of the law with the density `(1 - cos x) / (π x²)`. -/
theorem lind_triangle_tail {R : ℝ} (hR : 0 < R) :
    (volume.withDensity fun x : ℝ =>
      ENNReal.ofReal ((1 - Real.cos x) / (Real.pi * x ^ 2))).real (Ioi R) ≤
        2 / (Real.pi * R) := by
  have hpi := Real.pi_pos
  rw [Measure.real, withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal chf_triangleDensity_integrable.integrableOn
      (ae_of_all _ chf_triangleDensity_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg chf_triangleDensity_nonneg)]
  have h1 : IntegrableOn (fun x : ℝ => 2 / Real.pi * x ^ (-2 : ℝ)) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hR).const_mul _
  refine (setIntegral_mono_on chf_triangleDensity_integrable.integrableOn h1 measurableSet_Ioi
    fun x hx => ?_).trans (le_of_eq ?_)
  · have hx0 : 0 < x := hR.trans hx
    have e : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
      rw [Real.rpow_neg hx0.le]
      norm_num
    rw [e, ← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos x]) (by positivity)
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hR]
    have e : R ^ ((-2 : ℝ) + 1) = R⁻¹ := by
      rw [← Real.rpow_neg_one]
      norm_num
    rw [e]
    field_simp
    norm_num

/-- The smoothing kernel: a symmetric law with the characteristic function `(1 - |t| / T)₊` and
with the bound `4 / (π T h)` for the probability outside `[-h, h]`. -/
theorem lind_smoothing_kernel {T : ℝ} (hT : 0 < T) :
    ∃ κ : Measure ℝ, IsProbabilityMeasure κ ∧ κ.map (fun y => -y) = κ ∧
      (∀ t : ℝ, chfLaw κ t = ((chfTriangle (t / T) : ℝ) : ℂ)) ∧
      ∀ h : ℝ, 0 < h → κ.real (Icc (-h) h)ᶜ ≤ 4 / (Real.pi * T * h) := by
  obtain ⟨⟨hp, he⟩, -, -⟩ := chf_polya
  have ht := fun R hR => lind_triangle_tail (R := R) hR
  generalize (volume.withDensity fun x : ℝ =>
    ENNReal.ofReal ((1 - Real.cos x) / (Real.pi * x ^ 2))) = τ at hp he ht
  have hm : Measurable fun y : ℝ => y / T := measurable_id.div_const T
  have hc : ∀ t : ℝ, chfLaw (τ.map fun y => y / T) t = ((chfTriangle (t / T) : ℝ) : ℂ) :=
    fun t => by rw [lind_chfLaw_map_div, he, chfTriangle]
  have hκ : IsProbabilityMeasure (τ.map fun y => y / T) := inferInstance
  have hs : (τ.map fun y => y / T).map (fun y => -y) = τ.map fun y => y / T := by
    refine chf_uniqueness.{0, 0}.1 _ _ inferInstance inferInstance (funext fun t => ?_)
    rw [lind_chfLaw_map_neg, hc, hc, neg_div]
    simp only [chfTriangle, abs_neg]
  refine ⟨τ.map fun y => y / T, hκ, hs, hc, fun h hh => ?_⟩
  have h1 : (τ.map fun y => y / T).real (Ioi h) ≤ 2 / (Real.pi * (T * h)) := by
    rw [map_measureReal_apply hm measurableSet_Ioi]
    have e : (fun y : ℝ => y / T) ⁻¹' Ioi h = Ioi (T * h) := by
      ext y
      simp only [mem_preimage, mem_Ioi]
      rw [lt_div_iff₀ hT, mul_comm]
    rw [e]
    exact ht _ (mul_pos hT hh)
  have h2 : (τ.map fun y => y / T).real (Iio (-h)) = (τ.map fun y => y / T).real (Ioi h) := by
    conv_rhs => rw [← hs]
    rw [map_measureReal_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext y
    simp only [mem_preimage, mem_Ioi, mem_Iio]
    constructor <;> intro hy <;> linarith
  have h3 : (Icc (-h) h)ᶜ ⊆ Iio (-h) ∪ Ioi h := by
    intro y hy
    by_contra hy'
    rw [mem_union, not_or] at hy'
    exact hy ⟨not_lt.1 hy'.1, not_lt.1 hy'.2⟩
  calc (τ.map fun y => y / T).real (Icc (-h) h)ᶜ
      ≤ (τ.map fun y => y / T).real (Iio (-h) ∪ Ioi h) := measureReal_mono h3
    _ ≤ (τ.map fun y => y / T).real (Iio (-h)) + (τ.map fun y => y / T).real (Ioi h) :=
        measureReal_union_le _ _
    _ ≤ 2 / (Real.pi * (T * h)) + 2 / (Real.pi * (T * h)) := by
        rw [h2]
        exact add_le_add h1 h1
    _ = 4 / (Real.pi * T * h) := by
        rw [← add_div, mul_assoc]
        norm_num

/-- The mean of `y` over `[-h, h]` is `0` for a symmetric law. -/
theorem lind_symmetric_mean {κ : Measure ℝ} (hs : κ.map (fun y => -y) = κ) (h : ℝ) :
    ∫ y, (Icc (-h) h).indicator id y ∂κ = 0 := by
  have h1 : ∫ y, (Icc (-h) h).indicator id y ∂κ = ∫ y, (Icc (-h) h).indicator id (-y) ∂κ := by
    conv_lhs => rw [← hs]
    exact integral_map measurable_neg.aemeasurable
      (measurable_id.indicator measurableSet_Icc).aestronglyMeasurable
  have h2 : ∀ y : ℝ, (Icc (-h) h).indicator id (-y) = -(Icc (-h) h).indicator id y := by
    intro y
    by_cases hy : y ∈ Icc (-h) h
    · have hy' : -y ∈ Icc (-h) h := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [indicator_of_mem hy' id, indicator_of_mem hy id]
      rfl
    · have hy' : -y ∉ Icc (-h) h := fun h' => hy ⟨by linarith [h'.2], by linarith [h'.1]⟩
      rw [indicator_of_notMem hy' id, indicator_of_notMem hy id, neg_zero]
  simp only [h2, integral_neg] at h1
  linarith

/-- Step 2 of the smoothing inequality. Let `|D| ≤ η`, and let `D` fall with the slope `m` at
most. If the average of `D(x - y)` over a symmetric law of `y` is at most `E`, then `D` is at most
`η / 2 + E`, up to the tail of the law. -/
theorem lind_smoothing_step {κ : Measure ℝ} [IsProbabilityMeasure κ]
    (hs : κ.map (fun y => -y) = κ) {D : ℝ → ℝ} (hD : Measurable D) {η m h E q : ℝ}
    (hη0 : 0 ≤ η) (hη : ∀ x, |D x| ≤ η) (hh : m * h = η / 2) (hh0 : 0 ≤ h)
    (hinc : ∀ x s, 0 ≤ s → D x - m * s ≤ D (x + s)) (hE : ∀ x, ∫ y, D (x - y) ∂κ ≤ E)
    (hq : κ.real (Icc (-h) h)ᶜ ≤ q) (x : ℝ) : D x ≤ η / 2 + E + 3 * η / 2 * q := by
  have hA : MeasurableSet (Icc (-h) h) := measurableSet_Icc
  have h1 : Integrable (fun y => (Icc (-h) h).indicator (1 : ℝ → ℝ) y) κ :=
    (integrable_const (1 : ℝ)).indicator hA
  have h2 : Integrable (fun y => (Icc (-h) h).indicator id y) κ := by
    refine Integrable.of_bound (measurable_id.indicator hA).aestronglyMeasurable h
      (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ Icc (-h) h
    · rw [indicator_of_mem hy id]
      exact abs_le.2 hy
    · rw [indicator_of_notMem hy id, norm_zero]
      exact hh0
  have h3 : Integrable (fun y => D (x + h - y)) κ :=
    Integrable.of_bound (hD.comp (measurable_const.sub measurable_id)).aestronglyMeasurable η
      (ae_of_all _ fun y => hη _)
  have h4 : ∫ y, ((D x + η / 2) * (Icc (-h) h).indicator (1 : ℝ → ℝ) y +
      m * (Icc (-h) h).indicator id y - η) ∂κ ≤ ∫ y, D (x + h - y) ∂κ := by
    refine integral_mono (((h1.const_mul _).add (h2.const_mul _)).sub (integrable_const _)) h3
      fun y => ?_
    change (D x + η / 2) * (Icc (-h) h).indicator (1 : ℝ → ℝ) y +
      m * (Icc (-h) h).indicator id y - η ≤ D (x + h - y)
    by_cases hy : y ∈ Icc (-h) h
    · rw [indicator_of_mem hy id, indicator_of_mem hy (1 : ℝ → ℝ), Pi.one_apply, id_eq]
      have h5 := hinc x (h - y) (by linarith [hy.2])
      rw [← add_sub_assoc] at h5
      rw [mul_sub] at h5
      linarith
    · rw [indicator_of_notMem hy id, indicator_of_notMem hy (1 : ℝ → ℝ)]
      linarith [(abs_le.1 (hη (x + h - y))).1]
  have h5 : ∫ y, ((D x + η / 2) * (Icc (-h) h).indicator (1 : ℝ → ℝ) y +
      m * (Icc (-h) h).indicator id y - η) ∂κ = (D x + η / 2) * κ.real (Icc (-h) h) - η := by
    have e1 : Integrable (fun y => (D x + η / 2) * (Icc (-h) h).indicator (1 : ℝ → ℝ) y) κ :=
      h1.const_mul _
    have e2 : Integrable (fun y => m * (Icc (-h) h).indicator id y) κ := h2.const_mul _
    have e3 : Integrable (fun y => (D x + η / 2) * (Icc (-h) h).indicator (1 : ℝ → ℝ) y +
        m * (Icc (-h) h).indicator id y) κ := e1.add e2
    rw [integral_sub e3 (integrable_const _), integral_add e1 e2, integral_const_mul,
      integral_const_mul, lind_symmetric_mean hs, integral_indicator_one hA, integral_const,
      probReal_univ]
    simp
  rw [h5] at h4
  have h6 := h4.trans (hE _)
  rw [probReal_compl_eq_one_sub hA] at hq
  have h7 : κ.real (Icc (-h) h) ≤ 1 := measureReal_le_one
  have h8 : D x ≤ η := (abs_le.1 (hη x)).2
  nlinarith [mul_nonneg (sub_nonneg.2 h7) (sub_nonneg.2 h8), mul_nonneg hη0 (sub_nonneg.2 hq)]

end Kernel

section Smoothing

/-- The Riemann-Lebesgue lemma for the transform `x ↦ ∫ e^{-itx} f(t) dt`. -/
theorem lind_riemann_lebesgue (f : ℝ → ℂ) : Tendsto (chfTransform f) atBot (𝓝 0) := by
  have h1 : Tendsto (fun a : ℝ => a / (2 * Real.pi)) atBot (cocompact ℝ) :=
    (tendsto_id.atBot_div_const (by positivity)).mono_right atBot_le_cocompact
  refine ((Real.tendsto_integral_exp_smul_cocompact f).comp h1).congr fun a => ?_
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change (Real.fourierChar (-(t * (a / (2 * Real.pi))))) • f t =
    Complex.exp (-(Complex.I * t * a)) * f t
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- The distribution function of a law with an integrable characteristic function, between two
points. -/
theorem lind_cdf_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] (hφ : Integrable (chfLaw μ))
    {a b : ℝ} (hab : a ≤ b) :
    ((cdf μ b - cdf μ a : ℝ) : ℂ) =
      1 / (2 * (Real.pi : ℂ)) * ∫ t, chfKernel a b t * chfLaw μ t := by
  obtain ⟨f, hfc, -, hf0, hf, hμ⟩ := chf_density μ hφ
  have h1 : cdf μ b - cdf μ a = ∫ x in a..b, f x := by
    have h2 : μ.real (Iic b) = μ.real (Iic a) + μ.real (Ioc a b) := by
      rw [← Iic_union_Ioc_eq_Iic hab]
      exact measureReal_union (disjoint_left.2 fun x hx hx' => not_lt.2 hx hx'.1)
        measurableSet_Ioc
    rw [cdf_eq_real, cdf_eq_real, h2, add_sub_cancel_left, intervalIntegral.integral_of_le hab]
    conv_lhs => rw [hμ]
    rw [Measure.real, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal
        ((hfc.integrableOn_Icc (a := a) (b := b)).mono_set Ioc_subset_Icc_self)
        (ae_of_all _ hf0), ENNReal.toReal_ofReal (integral_nonneg hf0)]
  rw [h1, ← chfTransform_integral hφ hab, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_ofReal]
  exact intervalIntegral.integral_congr fun x _ => hf x

/-- Step 1 of the smoothing inequality: two laws with integrable characteristic functions whose
difference is `i t u(t)`, with `u` integrable. -/
theorem lind_cdf_gap (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (chfLaw μ)) (hν : Integrable (chfLaw ν)) {u : ℝ → ℂ} (hu : Integrable u)
    (h : ∀ t : ℝ, t ≠ 0 → chfLaw μ t - chfLaw ν t = Complex.I * t * u t) (b : ℝ) :
    |cdf μ b - cdf ν b| ≤ 1 / (2 * Real.pi) * ∫ t, ‖u t‖ := by
  have hpi := Real.pi_pos
  have hk : ∀ {φ : ℝ → ℂ}, Integrable φ → ∀ a : ℝ, Integrable fun t => chfKernel a b t * φ t :=
    fun hφ a => hφ.bdd_mul (c := |b - a|) (chfKernel_continuous a b).aestronglyMeasurable
      (ae_of_all _ fun t => chfKernel_norm_le a b t)
  have h1 : ∀ a ≤ b, (((cdf μ b - cdf ν b) - (cdf μ a - cdf ν a) : ℝ) : ℂ) =
      1 / (2 * (Real.pi : ℂ)) * (chfTransform u a - chfTransform u b) := by
    intro a hab
    have h2 : (((cdf μ b - cdf ν b) - (cdf μ a - cdf ν a) : ℝ) : ℂ) =
        ((cdf μ b - cdf μ a : ℝ) : ℂ) - ((cdf ν b - cdf ν a : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h2, lind_cdf_sub μ hμ hab, lind_cdf_sub ν hν hab, ← mul_sub,
      ← integral_sub (hk hμ a) (hk hν a), chfTransform, chfTransform,
      ← integral_sub (chfTransform_integrable hu a) (chfTransform_integrable hu b)]
    congr 1
    refine integral_congr_ae (chf_ae_ne_zero.mono fun t ht => ?_)
    have h0 : Complex.I * (t : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 ht)
    change chfKernel a b t * chfLaw μ t - chfKernel a b t * chfLaw ν t =
      Complex.exp (-(Complex.I * t * a)) * u t - Complex.exp (-(Complex.I * t * b)) * u t
    rw [← mul_sub, h t ht, chfKernel, ite_eq_right ht, ← mul_assoc, div_mul_cancel₀ _ h0, sub_mul]
  have h3 : Tendsto (fun a : ℝ => (((cdf μ b - cdf ν b) - (cdf μ a - cdf ν a) : ℝ) : ℂ)) atBot
      (𝓝 (((cdf μ b - cdf ν b) - (0 - 0) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      (((tendsto_cdf_atBot μ).sub (tendsto_cdf_atBot ν)).const_sub _)
  have h4 : Tendsto (fun a : ℝ => 1 / (2 * (Real.pi : ℂ)) *
      (chfTransform u a - chfTransform u b)) atBot
      (𝓝 (1 / (2 * (Real.pi : ℂ)) * (0 - chfTransform u b))) :=
    ((lind_riemann_lebesgue u).sub_const _).const_mul _
  have h5 := tendsto_nhds_unique (h3.congr' ((eventually_le_atBot b).mono h1)) h4
  rw [sub_zero, sub_zero, zero_sub] at h5
  have h6 : |cdf μ b - cdf ν b| = ‖(((cdf μ b - cdf ν b : ℝ)) : ℂ)‖ :=
    (Complex.norm_real _).symm
  have h7 : ‖1 / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [show 1 / (2 * (Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h6, h5, norm_mul, h7, norm_neg]
  exact mul_le_mul_of_nonneg_left (chfTransform_norm_le u b) (by positivity)

/-- The distribution function of the sum of two independent variables. -/
theorem lind_cdf_conv (κ μ : Measure ℝ) [IsProbabilityMeasure κ] [IsProbabilityMeasure μ]
    (x : ℝ) : cdf (κ.conv μ) x = ∫ y, cdf μ (x - y) ∂κ := by
  have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
  have hs : MeasurableSet ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Iic x) := hadd measurableSet_Iic
  rw [cdf_eq_real, Measure.real, Measure.conv, Measure.map_apply hadd measurableSet_Iic,
    Measure.prod_apply hs, ← integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
      (ae_of_all _ fun y => measure_lt_top _ _)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (μ (Prod.mk y ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Iic x))).toReal = cdf μ (x - y)
  rw [cdf_eq_real, Measure.real]
  congr 2
  ext z
  simp only [mem_preimage, mem_Iic]
  constructor <;> intro hz <;> linarith

/-- The characteristic function of the sum of two independent variables. -/
theorem lind_chfLaw_conv (κ μ : Measure ℝ) [IsProbabilityMeasure κ] [IsProbabilityMeasure μ]
    (t : ℝ) : chfLaw (κ.conv μ) t = chfLaw μ t * chfLaw κ t := by
  rw [chfLaw_eq_charFun, chfLaw_eq_charFun, chfLaw_eq_charFun, charFun_conv, mul_comm]

/-- The bound `|φ(t) - 1| ≤ |t| E|X|`. -/
theorem lind_chfLaw_sub_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ => x) μ) (t : ℝ) :
    ‖chfLaw μ t - 1‖ ≤ |t| * ∫ x, |x| ∂μ := by
  have hi : Integrable (fun x : ℝ => Complex.exp (Complex.I * t * x)) μ :=
    chf_integrable measurable_id t
  have h1 : chfLaw μ t - 1 = ∫ x : ℝ, (Complex.exp (Complex.I * t * x) - 1) ∂μ := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, chfLaw]
  rw [h1, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hμ.abs.const_mul _) (ae_of_all _ fun x => ?_)
  have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * x)
  rw [Real.norm_eq_abs, abs_mul] at h2
  refine le_trans (le_of_eq ?_) h2
  push_cast
  rw [mul_assoc]

/-- **Proposition (the smoothing inequality).** Let `F` and `G` be distribution functions with the
characteristic functions `φ` and `γ` and finite first absolute moments. Suppose that `G` has a
density bounded by `m`. Then for each `T > 0`,
`sup_x |F(x) - G(x)| ≤ (1 / π) ∫_{-T}^{T} |φ(t) - γ(t)| / |t| dt + 24 m / (π T)`.

In Lean: `F` and `G` are the distribution functions `cdf μ` and `cdf ν` of the laws `μ` and `ν`. -/
@[book "prop:lind-smoothing"]
theorem lind_smoothing (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) {g : ℝ → ℝ} {m : ℝ}
    (hgm : ∀ x, g x ≤ m) (hg : ν = volume.withDensity fun x => ENNReal.ofReal (g x)) {T : ℝ}
    (hT : 0 < T) (x : ℝ) :
    |cdf μ x - cdf ν x| ≤
      1 / Real.pi * (∫ t in -T..T, ‖chfLaw μ t - chfLaw ν t‖ / |t|) + 24 * m / (Real.pi * T) := by
  have hpi := Real.pi_pos
  have hm : 0 < m := by
    by_contra hm
    have h1 : ν = 0 := by
      rw [hg]
      have e : (fun x => ENNReal.ofReal (g x)) = 0 :=
        funext fun x => ENNReal.ofReal_of_nonpos ((hgm x).trans (not_lt.1 hm))
      rw [e, withDensity_zero]
    exact IsProbabilityMeasure.ne_zero ν h1
  obtain ⟨κ, hκ, hs, hc, hq⟩ := lind_smoothing_kernel hT
  -- the two characteristic functions near `0`
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ t : ℝ, ‖chfLaw μ t - chfLaw ν t‖ / |t| ≤ C := by
    refine ⟨∫ x, |x| ∂μ + ∫ x, |x| ∂ν, fun t => ?_⟩
    have h0 : 0 ≤ ∫ x, |x| ∂μ + ∫ x, |x| ∂ν :=
      add_nonneg (integral_nonneg fun x => abs_nonneg x) (integral_nonneg fun x => abs_nonneg x)
    refine div_le_of_le_mul₀ (abs_nonneg t) h0 ?_
    have h1 : chfLaw μ t - chfLaw ν t = (chfLaw μ t - 1) - (chfLaw ν t - 1) := by ring
    rw [h1]
    refine (norm_sub_le _ _).trans ((add_le_add (lind_chfLaw_sub_one μ hμ t)
      (lind_chfLaw_sub_one ν hν t)).trans (le_of_eq ?_))
    ring
  have hωi : Integrable fun t : ℝ => ((chfTriangle (t / T) : ℝ) : ℂ) :=
    (chfTriangle_integrable.comp_div hT.ne').ofReal
  have hω0 : ∀ t : ℝ, 0 ≤ chfTriangle (t / T) := fun t => le_max_right _ _
  have hω1 : ∀ t : ℝ, chfTriangle (t / T) ≤ 1 := fun t =>
    max_le (by linarith [abs_nonneg (t / T)]) zero_le_one
  have hω2 : ∀ t : ℝ, t ∉ Ioc (-T) T → chfTriangle (t / T) = 0 := by
    intro t ht
    refine max_eq_right ?_
    rw [abs_div, abs_of_pos hT, sub_nonpos, one_le_div hT]
    by_contra h'
    rw [not_le, abs_lt] at h'
    exact ht ⟨h'.1, h'.2.le⟩
  have hφi : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → Integrable (chfLaw (κ.conv ρ)) := by
    intro ρ hρ
    have e : chfLaw (κ.conv ρ) = fun t => chfLaw ρ t * ((chfTriangle (t / T) : ℝ) : ℂ) :=
      funext fun t => by rw [lind_chfLaw_conv, hc]
    rw [e]
    exact hωi.bdd_mul (c := 1) (chfLaw_continuous ρ).aestronglyMeasurable
      (ae_of_all _ fun t => chfLaw_norm_le ρ t)
  -- the function `u` with `φ_T - γ_T = i t u(t)`
  have hum : Measurable fun t : ℝ => (chfLaw μ t - chfLaw ν t) / (Complex.I * t) :=
    ((chfLaw_continuous μ).sub (chfLaw_continuous ν)).measurable.div (by fun_prop)
  have hun : ∀ t : ℝ, ‖(chfLaw μ t - chfLaw ν t) / (Complex.I * t)‖ =
      ‖chfLaw μ t - chfLaw ν t‖ / |t| := fun t => by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hui : Integrable fun t : ℝ => (chfLaw μ t - chfLaw ν t) / (Complex.I * t) *
      ((chfTriangle (t / T) : ℝ) : ℂ) :=
    hωi.bdd_mul (c := C) hum.aestronglyMeasurable (ae_of_all _ fun t => (hun t).le.trans (hC t))
  have hgi : IntegrableOn (fun t : ℝ => ‖chfLaw μ t - chfLaw ν t‖ / |t|) (Ioc (-T) T) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ C (ae_of_all _ fun t => ?_)
    · have e : (fun t : ℝ => ‖chfLaw μ t - chfLaw ν t‖ / |t|) =
          fun t : ℝ => ‖(chfLaw μ t - chfLaw ν t) / (Complex.I * t)‖ :=
        funext fun t => (hun t).symm
      rw [e]
      exact hum.norm.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact hC t
  set E : ℝ := 1 / (2 * Real.pi) * ∫ t in -T..T, ‖chfLaw μ t - chfLaw ν t‖ / |t| with hEdef
  have hstep : ∀ z : ℝ, |cdf (κ.conv μ) z - cdf (κ.conv ν) z| ≤ E := by
    intro z
    refine (lind_cdf_gap (κ.conv μ) (κ.conv ν) (hφi μ inferInstance) (hφi ν inferInstance) hui
      (fun t ht => ?_) z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · have h0 : Complex.I * (t : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 ht)
      rw [lind_chfLaw_conv, lind_chfLaw_conv, hc, ← sub_mul, ← mul_assoc, mul_div_cancel₀ _ h0]
    · rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
      refine integral_mono hui.norm (hgi.integrable_indicator measurableSet_Ioc) fun t => ?_
      change ‖(chfLaw μ t - chfLaw ν t) / (Complex.I * t) * ((chfTriangle (t / T) : ℝ) : ℂ)‖ ≤
        (Ioc (-T) T).indicator (fun t : ℝ => ‖chfLaw μ t - chfLaw ν t‖ / |t|) t
      rw [norm_mul, hun, Complex.norm_real, Real.norm_of_nonneg (hω0 t)]
      by_cases ht : t ∈ Ioc (-T) T
      · rw [indicator_of_mem ht (fun t : ℝ => ‖chfLaw μ t - chfLaw ν t‖ / |t|)]
        exact mul_le_of_le_one_right (by positivity) (hω1 t)
      · rw [indicator_of_notMem ht (fun t : ℝ => ‖chfLaw μ t - chfLaw ν t‖ / |t|), hω2 t ht,
          mul_zero]
  -- the gap `Δ = F - G`
  have hcm : ∀ ρ : Measure ℝ, Measurable (cdf ρ) := fun ρ => (monotone_cdf ρ).measurable
  have hD : Measurable fun z => cdf μ z - cdf ν z := (hcm μ).sub (hcm ν)
  have hD1 : ∀ z, |cdf μ z - cdf ν z| ≤ 1 := by
    intro z
    rw [abs_le]
    constructor <;> linarith [cdf_nonneg μ z, cdf_nonneg ν z, cdf_le_one μ z, cdf_le_one ν z]
  have hνs : ∀ z s : ℝ, 0 ≤ s → cdf ν (z + s) ≤ cdf ν z + m * s := by
    intro z s hs0
    have h2 : ν.real (Iic (z + s)) = ν.real (Iic z) + ν.real (Ioc z (z + s)) := by
      rw [← Iic_union_Ioc_eq_Iic (by linarith : z ≤ z + s)]
      exact measureReal_union (disjoint_left.2 fun x hx hx' => not_lt.2 hx hx'.1)
        measurableSet_Ioc
    have h3 : ν (Ioc z (z + s)) ≤ ENNReal.ofReal (m * s) := by
      conv_lhs => rw [hg]
      rw [withDensity_apply _ measurableSet_Ioc]
      refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hgm y)).trans (le_of_eq ?_)
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, add_sub_cancel_left,
        ENNReal.ofReal_mul hm.le]
    rw [cdf_eq_real, cdf_eq_real, h2]
    exact add_le_add le_rfl (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hm.le hs0) h3)
  have hinc : ∀ z s : ℝ, 0 ≤ s →
      (cdf μ z - cdf ν z) - m * s ≤ cdf μ (z + s) - cdf ν (z + s) := by
    intro z s hs0
    linarith [hνs z s hs0, monotone_cdf μ (by linarith : z ≤ z + s)]
  have hconv : ∀ z : ℝ, ∫ y, (cdf μ (z - y) - cdf ν (z - y)) ∂κ =
      cdf (κ.conv μ) z - cdf (κ.conv ν) z := by
    intro z
    have hi : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → Integrable (fun y => cdf ρ (z - y)) κ := by
      intro ρ hρ
      refine Integrable.of_bound ((hcm ρ).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (cdf_nonneg ρ _)]
      exact cdf_le_one ρ _
    rw [integral_sub (hi μ inferInstance) (hi ν inferInstance), lind_cdf_conv, lind_cdf_conv]
  -- the supremum of `|Δ|`
  have hbdd : BddAbove (range fun z => |cdf μ z - cdf ν z|) :=
    ⟨1, by rintro _ ⟨z, rfl⟩; exact hD1 z⟩
  set η : ℝ := ⨆ z, |cdf μ z - cdf ν z| with hηdef
  have hη : ∀ z, |cdf μ z - cdf ν z| ≤ η := fun z => le_ciSup hbdd z
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη 0)
  have hEn : 0 ≤ E := (abs_nonneg _).trans (hstep 0)
  have hEe : 1 / Real.pi * (∫ t in -T..T, ‖chfLaw μ t - chfLaw ν t‖ / |t|) = 2 * E := by
    rw [hEdef]
    field_simp
  rw [hEe]
  rcases hη0.eq_or_lt with h0 | hηp
  · have h1 := hη x
    have h2 : 0 ≤ 24 * m / (Real.pi * T) := by positivity
    linarith
  have hh : 0 < η / (2 * m) := by positivity
  have hmh : m * (η / (2 * m)) = η / 2 := by field_simp
  have hb : ∀ z, |cdf μ z - cdf ν z| ≤
      η / 2 + E + 3 * η / 2 * (4 / (Real.pi * T * (η / (2 * m)))) := by
    intro z
    refine abs_le'.2 ⟨?_, ?_⟩
    · exact lind_smoothing_step hs hD hη0 hη hmh hh.le hinc
        (fun w => by rw [hconv]; exact (abs_le.1 (hstep w)).2) (hq _ hh) z
    · have h1 := lind_smoothing_step (D := fun w => -(cdf μ (-w) - cdf ν (-w))) (E := E) hs
        (hD.comp measurable_neg).neg hη0 (fun w => by rw [abs_neg]; exact hη _) hmh hh.le
        (fun w s hs0 => ?_) (fun w => ?_) (hq _ hh) (-z)
      · simpa only [neg_neg] using h1
      · have h2 := hinc (-(w + s)) s hs0
        rw [show -(w + s) + s = -w by ring] at h2
        linarith
      · have h2 : ∫ y, (cdf μ (-w - y) - cdf ν (-w - y)) ∂κ =
            ∫ y, (cdf μ (-(w - y)) - cdf ν (-(w - y))) ∂κ := by
          conv_lhs => rw [← hs]
          have hDw : Measurable fun y : ℝ => cdf μ (-w - y) - cdf ν (-w - y) :=
            hD.comp (measurable_const.sub measurable_id)
          rw [integral_map measurable_neg.aemeasurable hDw.aestronglyMeasurable]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          change cdf μ (-w - -y) - cdf ν (-w - -y) = cdf μ (-(w - y)) - cdf ν (-(w - y))
          rw [show -w - -y = -(w - y) by ring]
        rw [integral_neg, ← h2, hconv]
        linarith [(abs_le.1 (hstep (-w))).1]
  have h1 : η ≤ η / 2 + E + 3 * η / 2 * (4 / (Real.pi * T * (η / (2 * m)))) := ciSup_le hb
  have h2 : 3 * η / 2 * (4 / (Real.pi * T * (η / (2 * m)))) = 12 * m / (Real.pi * T) := by
    field_simp
    norm_num
  have h3 : 24 * m / (Real.pi * T) = 2 * (12 * m / (Real.pi * T)) := by ring
  rw [h2] at h1
  rw [h3]
  linarith [hη x]

end Smoothing

section BerryEsseen

/-- The bound `|e^{-x} - 1 + x| ≤ x² / 2` for `x ≥ 0`. -/
theorem lind_exp_neg_gap {x : ℝ} (hx : 0 ≤ x) : |Real.exp (-x) - 1 + x| ≤ x ^ 2 / 2 := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 := Real.quadratic_le_exp_of_nonneg hx
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h4 := Real.exp_pos (-x)
  have h5 : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    have h6 : Real.exp (-x) * (1 + x + x ^ 2 / 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h2 h4.le).trans h3.le
    have h7 : 1 ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by nlinarith [sq_nonneg (x ^ 2)]
    have h8 : 0 < 1 + x + x ^ 2 / 2 := by positivity
    exact le_of_mul_le_mul_right (h6.trans h7) h8
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg x]
  · linarith

/-- The gap between `φ(t / √n)^n` and `e^{-t² / 2}` in the proof of the Berry-Esseen theorem. -/
theorem lind_berry_pointwise {φ : ℝ → ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hφ : ∀ s : ℝ, ‖φ s - 1 + (s : ℂ) ^ 2 / 2‖ ≤ R * |s| ^ 3 / 6) {n : ℕ} (hn : 10 ≤ n) {t : ℝ}
    (ht : |t| ≤ 4 * √n / (3 * R)) :
    ‖φ (t / √n) ^ n - ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ)‖ ≤
      Real.exp (-(1 / 4) * t ^ 2) * (R * |t| ^ 3 / (6 * √n) + t ^ 4 / (8 * n)) := by
  have hn0 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnp
  have hr2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hnp.le
  have hR0 : 0 < R := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = t / √(n : ℝ) := ⟨_, rfl⟩
  rw [← hs]
  have hts : t = s * √(n : ℝ) := by rw [hs, div_mul_cancel₀ _ hr.ne']
  have hsa : R * |s| ≤ 4 / 3 := by
    rw [hs, abs_div, abs_of_pos hr]
    rw [le_div_iff₀ (by positivity)] at ht
    rw [← mul_div_assoc, div_le_iff₀ hr]
    linarith
  have hs1 : |s| ≤ 4 / 3 :=
    (le_mul_of_one_le_left (abs_nonneg s) hR).trans hsa
  have hs2 : s ^ 2 ≤ 16 / 9 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg s]
  have hφ1 := hφ s
  have hφ2 : R * |s| ^ 3 / 6 ≤ 2 * s ^ 2 / 9 := by
    have h1 : R * |s| ^ 3 = R * |s| * s ^ 2 := by rw [← sq_abs s]; ring
    rw [h1]
    nlinarith [sq_nonneg s]
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(5 * s ^ 2 / 18)) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ Real.exp_pos _
  have ha : ‖φ s‖ ≤ c := by
    have h1 : φ s = (φ s - 1 + (s : ℂ) ^ 2 / 2) + ((1 - s ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    have h2 : ‖((1 - s ^ 2 / 2 : ℝ) : ℂ)‖ = 1 - s ^ 2 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h3 := Real.add_one_le_exp (-(5 * s ^ 2 / 18))
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [h2, hc]
    linarith
  have hb : Real.exp (-(s ^ 2 / 2)) ≤ c := by
    rw [hc]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg s])
  have hgap : ‖φ s - ((Real.exp (-(s ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ R * |s| ^ 3 / 6 + s ^ 4 / 8 := by
    have h1 : φ s - ((Real.exp (-(s ^ 2 / 2)) : ℝ) : ℂ) =
        (φ s - 1 + (s : ℂ) ^ 2 / 2) -
          ((Real.exp (-(s ^ 2 / 2)) - 1 + s ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add hφ1 ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (lind_exp_neg_gap (by positivity)).trans (le_of_eq ?_)
    ring
  have hpow : ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) = ((Real.exp (-(s ^ 2 / 2)) : ℝ) : ℂ) ^ n := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, hts, mul_pow, hr2]
    congr 2
    ring
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc0.ne'
  have hcn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc0.le]
  have h1 : φ s ^ n - ((Real.exp (-(s ^ 2 / 2)) : ℝ) : ℂ) ^ n =
      (c : ℂ) ^ n * ((φ s / c) ^ n - (((Real.exp (-(s ^ 2 / 2)) : ℝ) : ℂ) / c) ^ n) := by
    rw [mul_sub, ← mul_pow, ← mul_pow, mul_div_cancel₀ _ hcC, mul_div_cancel₀ _ hcC]
  have h2 : ‖(φ s / c) ^ n - (((Real.exp (-(s ^ 2 / 2)) : ℝ) : ℂ) / c) ^ n‖ ≤
      n * ‖φ s / c - ((Real.exp (-(s ^ 2 / 2)) : ℝ) : ℂ) / c‖ := by
    refine (chf_power_gap n).2 _ _ ?_ ?_
    · rw [norm_div, hcn]
      exact (div_le_one hc0).2 ha
    · rw [norm_div, hcn, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (div_le_one hc0).2 hb
  have h3 : c ^ n / c ≤ Real.exp (-(1 / 4) * t ^ 2) := by
    rw [hc, ← Real.exp_nat_mul, ← Real.exp_sub, hts, mul_pow, hr2]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 hn0)]
  have h4 : (n : ℝ) * (R * |s| ^ 3 / 6 + s ^ 4 / 8) =
      R * |t| ^ 3 / (6 * √n) + t ^ 4 / (8 * n) := by
    have e1 : |t| ^ 3 = |s| ^ 3 * (n * √(n : ℝ)) := by
      rw [hts, abs_mul, abs_of_pos hr, mul_pow, ← hr2, Real.sqrt_sq hr.le]
      ring
    have e2 : t ^ 4 = s ^ 4 * (n : ℝ) ^ 2 := by
      rw [hts, mul_pow, ← hr2, Real.sqrt_sq hr.le]
      ring
    rw [e1, e2]
    field_simp
  rw [hpow, h1, norm_mul, norm_pow, hcn]
  calc c ^ n * ‖(φ s / c) ^ n - (((Real.exp (-(s ^ 2 / 2)) : ℝ) : ℂ) / c) ^ n‖
      ≤ c ^ n * (n * ‖φ s / c - ((Real.exp (-(s ^ 2 / 2)) : ℝ) : ℂ) / c‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = c ^ n / c * (n * ‖φ s - ((Real.exp (-(s ^ 2 / 2)) : ℝ) : ℂ)‖) := by
        rw [← sub_div, norm_div, hcn]
        ring
    _ ≤ Real.exp (-(1 / 4) * t ^ 2) * (n * (R * |s| ^ 3 / 6 + s ^ 4 / 8)) := by
        refine mul_le_mul h3 (mul_le_mul_of_nonneg_left hgap hnp.le) (by positivity)
          (Real.exp_pos _).le
    _ = _ := by rw [h4]

/-- The integrals `∫ t² e^{-t²/4} dt = 4 √π` and `∫ |t|³ e^{-t²/4} dt = 16`. -/
theorem lind_berry_integrals :
    (Integrable (fun t : ℝ => |t| ^ 2 * Real.exp (-(1 / 4) * |t| ^ 2)) ∧
      ∫ t : ℝ, |t| ^ 2 * Real.exp (-(1 / 4) * |t| ^ 2) = 4 * √Real.pi) ∧
    Integrable (fun t : ℝ => |t| ^ 3 * Real.exp (-(1 / 4) * |t| ^ 2)) ∧
      ∫ t : ℝ, |t| ^ 3 * Real.exp (-(1 / 4) * |t| ^ 2) = 16 := by
  have hi : ∀ k : ℕ, Integrable (fun t : ℝ => |t| ^ k * Real.exp (-(1 / 4) * |t| ^ 2)) := by
    intro k
    have h1 := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num) (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).abs
    refine h1.congr (ae_of_all _ fun t => ?_)
    change |t ^ (k : ℝ) * Real.exp (-(1 / 4) * t ^ 2)| = |t| ^ k * Real.exp (-(1 / 4) * |t| ^ 2)
    rw [Real.rpow_natCast, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), sq_abs]
  have hv : ∀ k : ℕ, ∫ t : ℝ, |t| ^ k * Real.exp (-(1 / 4) * |t| ^ 2) =
      2 * ((1 / 4 : ℝ) ^ (-((k : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2)) := by
    intro k
    rw [integral_comp_abs (f := fun u : ℝ => u ^ k * Real.exp (-(1 / 4) * u ^ 2)),
      ← integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (k : ℝ)) (b := 1 / 4) (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [Real.rpow_natCast, Real.rpow_two]
  have h4 : ∀ a : ℝ, (1 / 4 : ℝ) ^ (-a / 2) = 2 ^ a := by
    intro a
    rw [show (1 / 4 : ℝ) = 2 ^ (-2 : ℝ) by
      rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  refine ⟨⟨hi 2, ?_⟩, hi 3, ?_⟩
  · rw [hv 2, h4, show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num,
      show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  · rw [hv 3, h4, show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num,
      show (4 : ℝ) / 2 = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num

/-- The three constants in the proof of the Berry-Esseen theorem add up to less than `3`. -/
theorem lind_berry_constants {R r : ℝ} (hR : 1 ≤ R) (hr : 0 < r) (hr2 : 10 ≤ r ^ 2) :
    1 / Real.pi * (R / (6 * r) * (4 * √Real.pi) + 1 / (8 * r ^ 2) * 16) +
        24 * (√(2 * Real.pi))⁻¹ / (Real.pi * (4 * r / (3 * R))) ≤ 3 * R / r := by
  have hpi := Real.pi_pos
  have hpi1 := Real.pi_gt_d2
  have hR0 : 0 < R := by linarith
  have hp : 0 < √Real.pi := Real.sqrt_pos.2 hpi
  have hp2 : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have hp1 : 1.77 ≤ √Real.pi := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hq1 : 2.5 ≤ √(2 * Real.pi) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hr1 : 3.16 ≤ r := by nlinarith
  have hx : 0 < R / r := by positivity
  have h1 : 1 / Real.pi * (R / (6 * r) * (4 * √Real.pi)) ≤ 0.38 * (R / r) := by
    have e : 1 / Real.pi * (R / (6 * r) * (4 * √Real.pi)) = 2 / (3 * √Real.pi) * (R / r) := by
      conv_lhs => rw [← hp2]
      rw [Real.sqrt_sq hp.le]
      field_simp
      norm_num
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hx.le
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : 1 / Real.pi * (1 / (8 * r ^ 2) * 16) ≤ 0.21 * (R / r) := by
    have e : 1 / Real.pi * (1 / (8 * r ^ 2) * 16) = 2 / (Real.pi * r) * (1 / r) := by
      field_simp
      norm_num
    rw [e]
    refine mul_le_mul ?_ (div_le_div_of_nonneg_right hR hr.le) (by positivity) (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : 24 * (√(2 * Real.pi))⁻¹ / (Real.pi * (4 * r / (3 * R))) ≤ 2.3 * (R / r) := by
    have e : 24 * (√(2 * Real.pi))⁻¹ / (Real.pi * (4 * r / (3 * R))) =
        18 / (Real.pi * √(2 * Real.pi)) * (R / r) := by
      have hq : 0 < √(2 * Real.pi) := by linarith
      field_simp
      norm_num
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hx.le
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : 3 * R / r = 3 * (R / r) := by ring
  rw [mul_add, h4]
  linarith

/-- The Berry-Esseen bound for a law with the characteristic function `φ(t / √n)ⁿ`. -/
theorem lind_berry_core {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμi : Integrable (fun y : ℝ => y) μ) {φ : ℝ → ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hφ3 : ∀ s : ℝ, ‖φ s - 1 + (s : ℂ) ^ 2 / 2‖ ≤ R * |s| ^ 3 / 6) {n : ℕ} (hn : 1 ≤ n)
    (hφ : ∀ t : ℝ, chfLaw μ t = φ (t / √n) ^ n) (x : ℝ) :
    |cdf μ x - cdf (gaussianReal 0 1) x| ≤ 3 * R / √n := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnp
  have hr2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hnp.le
  rcases Nat.lt_or_ge n 10 with hn9 | hn10
  · -- a distance of two distribution functions is at most `1`
    have h5 : √(n : ℝ) ≤ 3 := by
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      have h6 : (n : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.1 hn9
      linarith
    have h7 : 1 ≤ 3 * R / √n := by
      rw [le_div_iff₀ hr]
      linarith
    refine le_trans ?_ h7
    have a1 := cdf_nonneg μ x
    have a2 := cdf_le_one μ x
    have a3 := cdf_nonneg (gaussianReal 0 1) x
    have a4 := cdf_le_one (gaussianReal 0 1) x
    rw [abs_le]
    constructor <;> linarith
  -- the smoothing inequality with `m = 1 / √(2π)` and `T = 4 √n / (3 ρ)`
  have hR0 : 0 < R := by linarith
  have hT : 0 < 4 * √(n : ℝ) / (3 * R) := by positivity
  have hνi : Integrable (fun y : ℝ => y) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
  have hgm : ∀ y : ℝ, gaussianPDFReal 0 1 y ≤ (√(2 * Real.pi))⁻¹ := by
    intro y
    rw [gaussianPDFReal, NNReal.coe_one, mul_one]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    rw [neg_div]
    exact neg_nonpos.2 (by positivity)
  have hmain := lind_smoothing μ (gaussianReal 0 1) hμi hνi hgm
    (gaussianReal_of_var_ne_zero 0 one_ne_zero) hT x
  refine hmain.trans ?_
  have hc := lind_berry_constants hR hr (by rw [hr2]; exact_mod_cast hn10)
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _) hc
  -- the bound of the integral
  obtain ⟨⟨i2, v2⟩, i3, v3⟩ := lind_berry_integrals
  have hHi : Integrable fun t : ℝ =>
      R / (6 * √n) * (|t| ^ 2 * Real.exp (-(1 / 4) * |t| ^ 2)) +
        1 / (8 * √n ^ 2) * (|t| ^ 3 * Real.exp (-(1 / 4) * |t| ^ 2)) :=
    (i2.const_mul _).add (i3.const_mul _)
  have hHv : ∫ t : ℝ, (R / (6 * √n) * (|t| ^ 2 * Real.exp (-(1 / 4) * |t| ^ 2)) +
      1 / (8 * √n ^ 2) * (|t| ^ 3 * Real.exp (-(1 / 4) * |t| ^ 2))) =
        R / (6 * √n) * (4 * √Real.pi) + 1 / (8 * √n ^ 2) * 16 := by
    rw [integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul,
      v2, v3]
  rw [← hHv, intervalIntegral.integral_of_le (by linarith)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) hHi.integrableOn
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)).trans
    (setIntegral_le_integral hHi (ae_of_all _ fun t => by positivity))
  have htT : |t| ≤ 4 * √(n : ℝ) / (3 * R) := abs_le.2 ⟨ht.1.le, ht.2⟩
  have hb := lind_berry_pointwise hR hφ3 hn10 htT
  change ‖chfLaw μ t - chfLaw (gaussianReal 0 1) t‖ / |t| ≤
    R / (6 * √n) * (|t| ^ 2 * Real.exp (-(1 / 4) * |t| ^ 2)) +
      1 / (8 * √n ^ 2) * (|t| ^ 3 * Real.exp (-(1 / 4) * |t| ^ 2))
  rw [hφ, chf_normal]
  refine div_le_of_le_mul₀ (abs_nonneg t) (by positivity) (hb.trans (le_of_eq ?_))
  have e4 : t ^ 4 = |t| ^ 4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [e4, sq_abs, hr2, ← sq_abs]
  field_simp

/-- The third moment is at least `1` when the variance is `1`, and it bounds the remainder of the
characteristic function. -/
theorem lind_berry_third {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (h3 : Integrable (fun ω => |Y ω| ^ 3) P)
    (hm : ∫ ω, Y ω ∂P = 0) (hv : ∫ ω, Y ω ^ 2 ∂P = 1) :
    1 ≤ ∫ ω, |Y ω| ^ 3 ∂P ∧ ∀ s : ℝ,
      ‖chf P Y s - 1 + (s : ℂ) ^ 2 / 2‖ ≤ (∫ ω, |Y ω| ^ 3 ∂P) * |s| ^ 3 / 6 := by
  have h2 : Integrable (fun ω => Y ω ^ 2) P := chf_integrable_pow hY h3 (by norm_num)
  constructor
  · have h4 : ∫ ω, (3 / 2 * Y ω ^ 2 - 1 / 2) ∂P ≤ ∫ ω, |Y ω| ^ 3 ∂P := by
      refine integral_mono ((h2.const_mul _).sub (integrable_const _)) h3 fun ω => ?_
      change 3 / 2 * Y ω ^ 2 - 1 / 2 ≤ |Y ω| ^ 3
      rw [← sq_abs]
      nlinarith [mul_nonneg (sq_nonneg (|Y ω| - 1))
        (by linarith [abs_nonneg (Y ω)] : 0 ≤ 2 * |Y ω| + 1)]
    rw [integral_sub (h2.const_mul _) (integrable_const _), integral_const_mul, hv, integral_const,
      probReal_univ] at h4
    norm_num at h4
    exact h4
  · intro s
    have h4 := (chf_second_order hY (σ := 1) h2 hm (by rw [hv, one_pow])).2 s
    rw [Complex.ofReal_one, one_pow, one_mul] at h4
    refine h4.trans ?_
    have h5 : ∫ ω, min (|s| * |Y ω| ^ 3 / 6) (Y ω ^ 2) ∂P ≤ ∫ ω, |s| / 6 * |Y ω| ^ 3 ∂P := by
      refine integral_mono_of_nonneg (ae_of_all _ fun ω => le_min (by positivity) (sq_nonneg _))
        (h3.const_mul _) (ae_of_all _ fun ω => ?_)
      refine (min_le_left _ _).trans (le_of_eq ?_)
      ring
    rw [integral_const_mul] at h5
    refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg s)).trans (le_of_eq ?_)
    rw [← sq_abs]
    ring

/-- The characteristic function of the scaled sum of independent variables with the same law. -/
theorem lind_berry_chf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (hindep : iIndepFun Y P)
    (hlaw : ∀ k, P.map (Y k) = P.map (Y 0)) (n : ℕ) {S : Ω → ℝ}
    (hSdef : S = fun ω => ∑ k : Fin n, Y k ω) (hS : Measurable S) (t : ℝ) :
    chf P (fun ω => (√n)⁻¹ * S ω + 0) t = chf P (Y 0) (t / √n) ^ n := by
  have e : ∀ k : Fin n, chf P (Y k) ((√(n : ℝ))⁻¹ * t) = chf P (Y 0) (t / √n) := fun k => by
    rw [chf_eq_law (hY k), chf_eq_law (hY 0), hlaw, inv_mul_eq_div]
  have h1 := chf_sum.2 n (fun k : Fin n => Y k) (fun k => hY k) (hindep.precomp Fin.val_injective)
  rw [← hSdef] at h1
  have h2 := (chf_basic (P := P) hS).2.2.2 (√(n : ℝ))⁻¹ 0 t
  rw [h2, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, h1,
    Finset.prod_congr rfl fun k _ => e k, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The Berry-Esseen theorem for terms with the mean `0` and the variance `1`. -/
theorem lind_berry_standard {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (hindep : iIndepFun Y P)
    (hlaw : ∀ k, P.map (Y k) = P.map (Y 0)) (h3 : Integrable (fun ω => |Y 0 ω| ^ 3) P)
    (hm : ∫ ω, Y 0 ω ∂P = 0) (hv : ∫ ω, Y 0 ω ^ 2 ∂P = 1) {n : ℕ} (hn : 1 ≤ n) {S : Ω → ℝ}
    (hSdef : S = fun ω => ∑ k : Fin n, Y k ω) (x : ℝ) :
    |cdf (P.map fun ω => (√n)⁻¹ * S ω + 0) x - cdf (gaussianReal 0 1) x| ≤
      3 * (∫ ω, |Y 0 ω| ^ 3 ∂P) / √n := by
  obtain ⟨hR, hφ3⟩ := lind_berry_third (hY 0) h3 hm hv
  have h1 : Integrable (fun ω => Y 0 ω) P := by
    simpa only [pow_one] using chf_integrable_pow (hY 0) h3 (k := 1) (by norm_num)
  have hS : Measurable S := by
    rw [hSdef]
    exact Finset.measurable_fun_sum _ fun k _ => hY k
  have hSi : Integrable S P := by
    rw [hSdef]
    refine integrable_finsetSum _ fun k _ => ?_
    have h4 : IdentDistrib (Y k) (Y 0) P P :=
      ⟨(hY k).aemeasurable, (hY 0).aemeasurable, hlaw k⟩
    exact h4.integrable_iff.2 h1
  have hSn : Measurable fun ω => (√(n : ℝ))⁻¹ * S ω + 0 := (hS.const_mul _).add_const _
  have hSni : Integrable (fun ω => (√(n : ℝ))⁻¹ * S ω + 0) P :=
    (hSi.const_mul _).add (integrable_const _)
  refine lind_berry_core ?_ hR hφ3 hn (fun t => ?_) x
  · exact (integrable_map_measure (g := fun y : ℝ => y) aestronglyMeasurable_id
      hSn.aemeasurable).2 hSni
  · rw [← chf_eq_law hSn]
    exact lind_berry_chf hY hindep hlaw n hSdef hS t

/-- **Theorem (the Berry-Esseen theorem).** Let `X₁, X₂, …` be independent with the same law, the
mean `μ`, the variance `σ² > 0`, and `ρ = E|X₁ - μ|³ < ∞`. Let `F_n` be the distribution function
of `(X₁ + ⋯ + X_n - nμ) / (σ √n)`. Then for each `n ≥ 1`,
`sup_x |F_n(x) - Φ(x)| ≤ 3 ρ / (σ³ √n)`.

In Lean: the variables are `X 0, X 1, …`, the mean is `m`, and `Φ` is `P1.clPhi`. -/
@[book "thm:lind-berry-esseen"]
theorem lind_berry_esseen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hlaw : ∀ k, P.map (X k) = P.map (X 0)) {m σ : ℝ} (hσ : 0 < σ)
    (h3 : Integrable (fun ω => |X 0 ω - m| ^ 3) P) (hm : ∫ ω, X 0 ω ∂P = m)
    (hv : Var[X 0; P] = σ ^ 2) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |P.real {ω | (∑ k ∈ Finset.range n, X k ω - n * m) / (σ * √n) ≤ x} - P1.clPhi x| ≤
      3 * (∫ ω, |X 0 ω - m| ^ 3 ∂P) / (σ ^ 3 * √n) := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnp
  have hr2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hnp.le
  have hf : Measurable fun y : ℝ => (y - m) / σ := (measurable_id.sub_const m).div_const σ
  have hY : ∀ k, Measurable fun ω => (X k ω - m) / σ := fun k => hf.comp (hX k)
  have hXm : Integrable (fun ω => X 0 ω - m) P := by
    simpa only [pow_one] using
      chf_integrable_pow ((hX 0).sub_const m) h3 (k := 1) (by norm_num)
  have hXi : Integrable (X 0) P := by
    refine (hXm.add (integrable_const m)).congr (ae_of_all _ fun ω => ?_)
    exact sub_add_cancel (X 0 ω) m
  have e3 : (fun ω => |(X 0 ω - m) / σ| ^ 3) = fun ω => |X 0 ω - m| ^ 3 / σ ^ 3 :=
    funext fun ω => by rw [abs_div, abs_of_pos hσ, div_pow]
  have key := lind_berry_standard (P := P) (Y := fun k ω => (X k ω - m) / σ) hY
    (hindep.comp (fun _ y => (y - m) / σ) fun _ => hf)
    (fun k => by
      have e : ∀ j, P.map (fun ω => (X j ω - m) / σ) = (P.map (X j)).map fun y => (y - m) / σ :=
        fun j => (Measure.map_map hf (hX j)).symm
      rw [e, e, hlaw k])
    (by rw [e3]; exact h3.div_const _)
    (by
      rw [integral_div, integral_sub hXi (integrable_const m), hm, integral_const, probReal_univ,
        one_smul, sub_self, zero_div])
    (by
      have h4 : ∫ ω, (X 0 ω - m) ^ 2 ∂P = σ ^ 2 := by
        rw [← hv, variance_eq_integral (hX 0).aemeasurable, hm]
      have h5 : ∫ ω, ((X 0 ω - m) / σ) ^ 2 ∂P = (∫ ω, (X 0 ω - m) ^ 2 ∂P) / σ ^ 2 := by
        rw [← integral_div]
        exact integral_congr_ae (ae_of_all _ fun ω => div_pow _ _ _)
      rw [h5, h4, div_self (by positivity)]) hn rfl x
  have hS0 : Measurable fun ω => ∑ k : Fin n, (X k ω - m) / σ :=
    Finset.measurable_fun_sum _ fun k _ => hY k
  have hS : Measurable fun ω => (√(n : ℝ))⁻¹ * ∑ k : Fin n, (X k ω - m) / σ + 0 :=
    (hS0.const_mul _).add_const _
  have hset : (fun ω => (√(n : ℝ))⁻¹ * ∑ k : Fin n, (X k ω - m) / σ + 0) ⁻¹' Iic x =
      {ω | (∑ k ∈ Finset.range n, X k ω - n * m) / (σ * √n) ≤ x} := by
    ext ω
    have h6 : (√(n : ℝ))⁻¹ * ∑ k : Fin n, (X k ω - m) / σ + 0 =
        (∑ k ∈ Finset.range n, X k ω - n * m) / (σ * √n) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (X k ω - m) / σ) n, ← Finset.sum_div,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_zero]
      field_simp
    change (√(n : ℝ))⁻¹ * ∑ k : Fin n, (X k ω - m) / σ + 0 ≤ x ↔
      (∑ k ∈ Finset.range n, X k ω - n * m) / (σ * √n) ≤ x
    rw [h6]
  rw [cdf_eq_real, map_measureReal_apply hS measurableSet_Iic, hset, ← P1.clPhi_eq_cdf] at key
  refine key.trans (le_of_eq ?_)
  have h7 : ∫ ω, |(X 0 ω - m) / σ| ^ 3 ∂P = (∫ ω, |X 0 ω - m| ^ 3 ∂P) / σ ^ 3 := by
    rw [e3, integral_div]
  rw [h7]
  field_simp

end BerryEsseen

end Math3.P3
