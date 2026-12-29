/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.Core
import Math3.N23.Ch01Gamma

/-!
# A saddle point near an end point

The uniform formula with the complementary error function, from Chapter 6 of N23 Special Functions,
Asymptotics and Approximation.
-/

open Filter MeasureTheory Set Topology

namespace Math3.N23

/-! ## Gaussian integrals over a half-line -/

theorem integrable_exp_neg_mul_sq' {x : ℝ} (hx : 0 < x) :
    Integrable fun t : ℝ => Real.exp (-(x * t ^ 2)) := by
  simpa only [neg_mul] using integrable_exp_neg_mul_sq hx

theorem integral_Ioi_exp_neg_mul_sq {x : ℝ} (hx : 0 < x) (a : ℝ) :
    ∫ t in Ioi a, Real.exp (-(x * t ^ 2)) = 1 / 2 * √(Real.pi / x) * erfc (a * √x) := by
  have hs : 0 < √x := Real.sqrt_pos.2 hx
  have hp : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h1 := integral_comp_mul_right_Ioi (fun s : ℝ => Real.exp (-s ^ 2)) a hs
  have h2 (t : ℝ) : Real.exp (-(t * √x) ^ 2) = Real.exp (-(x * t ^ 2)) := by
    rw [mul_pow, Real.sq_sqrt hx.le, mul_comm]
  simp only [h2, smul_eq_mul] at h1
  rw [h1, erfc_eq_integral, Real.sqrt_div Real.pi_pos.le]
  field_simp

theorem integral_Ioi_exp_neg_mul_sq_le {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) :
    ∫ t in Ioi a, Real.exp (-(x * t ^ 2)) ≤ Real.exp (-(x * a ^ 2)) * (√(Real.pi / x) / 2) := by
  have h1 := (measurePreserving_add_right volume a).setIntegral_preimage_emb
    (measurableEmbedding_addRight a) (fun t : ℝ => Real.exp (-(x * t ^ 2))) (Ioi a)
  rw [preimage_add_const_Ioi, sub_self] at h1
  have h2 := integral_gaussian_Ioi x
  simp only [neg_mul] at h2
  rw [← h1, ← h2, ← MeasureTheory.integral_const_mul]
  refine setIntegral_mono_on ?_ ((integrable_exp_neg_mul_sq' hx).integrableOn.const_mul _)
    measurableSet_Ioi fun t ht => ?_
  · exact ((integrable_exp_neg_mul_sq' hx).comp_add_right a).integrableOn
  · rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : 0 ≤ x * (a * t) := mul_nonneg hx.le (mul_nonneg ha (le_of_lt ht))
    nlinarith

theorem one_add_sq_mul_exp_le {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (1 + t ^ 2) * Real.exp (-(x * t ^ 2)) ≤ (1 + 2 / x) * Real.exp (-(x / 2 * t ^ 2)) := by
  have h1 : x / 2 * t ^ 2 + 1 ≤ Real.exp (x / 2 * t ^ 2) := Real.add_one_le_exp _
  have h2 : 1 ≤ Real.exp (x / 2 * t ^ 2) := Real.one_le_exp (by positivity)
  have h3 : t ^ 2 ≤ 2 / x * Real.exp (x / 2 * t ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hx]
    linarith
  have h4 : Real.exp (-(x * t ^ 2)) =
      Real.exp (-(x / 2 * t ^ 2)) * Real.exp (-(x / 2 * t ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h5 : Real.exp (x / 2 * t ^ 2) * Real.exp (-(x / 2 * t ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h4, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc (1 + t ^ 2) * Real.exp (-(x / 2 * t ^ 2))
      ≤ ((1 + 2 / x) * Real.exp (x / 2 * t ^ 2)) * Real.exp (-(x / 2 * t ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 1 + 2 / x := by rw [mul_assoc, h5, mul_one]

theorem tendsto_one_add_sq_mul_exp {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ => (1 + t ^ 2) * Real.exp (-(x * t ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => (1 + 2 / x) * Real.exp (-(x / 2 * t ^ 2))) atTop
      (𝓝 ((1 + 2 / x) * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (half_pos hx))).const_mul _
  rw [mul_zero] at h1
  exact squeeze_zero (fun t => by positivity) (one_add_sq_mul_exp_le hx) h1

theorem integrable_one_add_sq_mul_exp {x : ℝ} (hx : 0 < x) :
    Integrable fun t : ℝ => (1 + t ^ 2) * Real.exp (-(x * t ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq' (half_pos hx)).const_mul (1 + 2 / x)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_add_sq_mul_exp_le hx t

/-! ## The theorem -/

section Uniform

variable {g : ℝ → ℂ} {M : ℝ}

theorem norm_derivWithin_sub_le (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hM : ∀ t ∈ Ici (0 : ℝ), ‖iteratedDerivWithin 2 g (Ici 0) t‖ ≤ M) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : ‖derivWithin g (Ici 0) t - derivWithin g (Ici 0) s‖ ≤ M * |t - s| := by
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have h1 : ContDiffOn ℝ 1 (derivWithin g (Ici 0)) (Ici 0) := hg.derivWithin hu (by norm_num)
  refine Convex.norm_image_sub_le_of_norm_derivWithin_le (h1.differentiableOn one_ne_zero)
    (fun r hr => ?_) (convex_Ici 0) hs ht
  have h2 := hM r hr
  rwa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one] at h2

theorem hasDerivAt_of_contDiffOn_Ici (hg : ContDiffOn ℝ 2 g (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt g (derivWithin g (Ici 0) t) t :=
  ((hg.differentiableOn two_ne_zero t ht.le).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds ht)

theorem continuousOn_derivWithin_Ici (hg : ContDiffOn ℝ 2 g (Ici 0)) :
    ContinuousOn (derivWithin g (Ici 0)) (Ici 0) :=
  hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)

theorem norm_sub_sub_le (hg : ContDiffOn ℝ 2 g (Ici 0)) {t : ℝ} (ht : 0 ≤ t) (c : ℂ) {B : ℝ → ℝ}
    (hB : Continuous B) (hc : ∀ s ∈ Icc 0 t, ‖derivWithin g (Ici 0) s - c‖ ≤ B s) :
    ‖g t - g 0 - t * c‖ ≤ ∫ s in (0 : ℝ)..t, B s := by
  have hsub : Icc 0 t ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun s : ℝ => g s - (s : ℂ) * c) (f' := fun s => derivWithin g (Ici 0) s - c) ht
    ((hg.continuousOn.mono hsub).sub
      (Complex.continuous_ofReal.mul continuous_const).continuousOn)
    (fun s hs => by
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * c) (1 * c) s :=
        (HasDerivAt.ofReal_comp (hasDerivAt_id' s)).mul_const c
      rw [one_mul] at h2
      exact (hasDerivAt_of_contDiffOn_Ici hg hs.1).sub h2)
    ((((continuousOn_derivWithin_Ici hg).mono hsub).sub
      continuousOn_const).intervalIntegrable_of_Icc ht)
  have h3 : g t - g 0 - t * c = ∫ s in (0 : ℝ)..t, (derivWithin g (Ici 0) s - c) := by
    rw [h1, Complex.ofReal_zero, zero_mul]
    ring
  rw [h3]
  exact intervalIntegral.norm_integral_le_of_norm_le ht
    (ae_of_all _ fun s hs => hc s ⟨hs.1.le, hs.2⟩) (hB.intervalIntegrable _ _)

/-- The function `h` with `g t = g 0 + t h t` and `h 0 = g' 0`. -/
noncomputable def endSlope (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t = 0 then derivWithin g (Ici 0) 0 else (g t - g 0) / t

theorem mul_endSlope (g : ℝ → ℂ) (t : ℝ) : (t : ℂ) * endSlope g t = g t - g 0 := by
  rcases eq_or_ne t 0 with h | h
  · rw [h, Complex.ofReal_zero, zero_mul, sub_self]
  · rw [endSlope, ite_eq_right h, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h)]

theorem norm_endSlope_sub_le (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hM : ∀ t ∈ Ici (0 : ℝ), ‖iteratedDerivWithin 2 g (Ici 0) t‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖endSlope g t - endSlope g 0‖ ≤ M * t := by
  have h0 : endSlope g 0 = derivWithin g (Ici 0) 0 := ite_eq_left rfl
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 self_mem_Ici)
  rcases ht.eq_or_lt with h | h
  · rw [← h, sub_self, norm_zero, mul_zero]
  · have h1 := norm_sub_sub_le hg ht (derivWithin g (Ici 0) 0) (B := fun _ => M * t)
      continuous_const fun s hs => by
        refine (norm_derivWithin_sub_le hg hM le_rfl hs.1).trans ?_
        rw [sub_zero, abs_of_nonneg hs.1]
        exact mul_le_mul_of_nonneg_left hs.2 hM0
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_endSlope, ← mul_sub, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ht] at h1
    rw [h0]
    exact le_of_mul_le_mul_left h1 h

/-- The derivative of `endSlope`. -/
noncomputable def endSlope' (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  (t * derivWithin g (Ici 0) t - (g t - g 0)) / (t : ℂ) ^ 2

theorem hasDerivAt_endSlope (hg : ContDiffOn ℝ 2 g (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (endSlope g) (endSlope' g t) t := by
  have h1 : HasDerivAt (fun s : ℝ => (g s - g 0) / (s : ℂ))
      ((derivWithin g (Ici 0) t * t - (g t - g 0) * 1) / (t : ℂ) ^ 2) t :=
    ((hasDerivAt_of_contDiffOn_Ici hg ht).sub_const (g 0)).fun_div
      (HasDerivAt.ofReal_comp (hasDerivAt_id' t)) (Complex.ofReal_ne_zero.2 ht.ne')
  have h2 : endSlope g =ᶠ[𝓝 t] fun s : ℝ => (g s - g 0) / (s : ℂ) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact ite_eq_right hs.ne'
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  rw [endSlope', mul_one, mul_comm]

theorem norm_endSlope'_le (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hM : ∀ t ∈ Ici (0 : ℝ), ‖iteratedDerivWithin 2 g (Ici 0) t‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    ‖endSlope' g t‖ ≤ M / 2 := by
  have h1 := norm_sub_sub_le hg ht.le (derivWithin g (Ici 0) t) (B := fun s => M * (t - s))
    (by fun_prop) fun s hs => by
      refine (norm_derivWithin_sub_le hg hM ht.le hs.1).trans_eq ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)]
  have h2 : ∫ s in (0 : ℝ)..t, M * (t - s) = M / 2 * t ^ 2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (f := fun _ : ℝ => t) (g := fun s : ℝ => s)
      (continuous_const.intervalIntegrable _ _) (continuous_id'.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [h2] at h1
  rw [endSlope', norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
    div_le_iff₀ (pow_pos ht 2), norm_sub_rev]
  exact h1

theorem continuousWithinAt_endSlope (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hM : ∀ t ∈ Ici (0 : ℝ), ‖iteratedDerivWithin 2 g (Ici 0) t‖ ≤ M) {a : ℝ} (ha : 0 ≤ a) :
    ContinuousWithinAt (endSlope g) (Ici a) a := by
  rcases ha.eq_or_lt with h | h
  · subst h
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h1 : Tendsto (fun t : ℝ => M * t) (𝓝[Ici 0] 0) (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => M * t) (𝓝 0) (𝓝 (M * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact norm_endSlope_sub_le hg hM ht
  · exact (hasDerivAt_endSlope hg h).continuousAt.continuousWithinAt

theorem continuousOn_endSlope' (hg : ContDiffOn ℝ 2 g (Ici 0)) :
    ContinuousOn (endSlope' g) (Ioi 0) := by
  have h1 : ContinuousOn (fun t : ℝ => (t : ℂ)) (Ioi 0) := Complex.continuous_ofReal.continuousOn
  have h2 := (continuousOn_derivWithin_Ici hg).mono Ioi_subset_Ici_self
  have h3 := hg.continuousOn.mono Ioi_subset_Ici_self
  exact ((h1.mul h2).sub (h3.sub continuousOn_const)).div (h1.pow 2) fun t ht =>
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (ne_of_gt ht))

theorem hasDerivAt_exp_neg_mul_sq (x t : ℝ) :
    HasDerivAt (fun t : ℝ => ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ))
      (((-(2 * x * t) * Real.exp (-(x * t ^ 2)) : ℝ)) : ℂ) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(x * t ^ 2)) (-(x * (((2 : ℕ) : ℝ) * t ^ (2 - 1)))) t :=
    ((hasDerivAt_pow 2 t).const_mul x).fun_neg
  refine (h1.exp.congr_deriv ?_).ofReal_comp
  push_cast
  ring

theorem integrableOn_endSlope'_mul (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hM : ∀ t ∈ Ici (0 : ℝ), ‖iteratedDerivWithin 2 g (Ici 0) t‖ ≤ M) {x a : ℝ} (hx : 0 < x)
    (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => endSlope' g t * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ)) (Ioi a) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq' hx).integrableOn.const_mul (M / 2))
    ((((continuousOn_endSlope' hg).mono (Ioi_subset_Ioi ha)).mul (Complex.continuous_ofReal.comp
      (by fun_prop)).continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (norm_endSlope'_le hg hM (ha.trans_lt ht)) (Real.exp_pos _).le

theorem norm_endSlope_le (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hM : ∀ t ∈ Ici (0 : ℝ), ‖iteratedDerivWithin 2 g (Ici 0) t‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖endSlope g t‖ ≤ (‖endSlope g 0‖ + M) * (1 + t ^ 2) ∧
      ‖(t : ℂ) * endSlope g t‖ ≤ (‖endSlope g 0‖ + M) * (1 + t ^ 2) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 self_mem_Ici)
  have h1 := norm_endSlope_sub_le hg hM ht
  have h2 := norm_sub_norm_le (endSlope g t) (endSlope g 0)
  have h3 : ‖endSlope g t‖ ≤ ‖endSlope g 0‖ + M * t := by linarith
  have h4 := norm_nonneg (endSlope g 0)
  have h5 : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  constructor
  · refine h3.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h5 hM0, mul_nonneg h4 (sq_nonneg t)]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    refine (mul_le_mul_of_nonneg_left h3 ht).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h5 h4, mul_nonneg hM0 (sq_nonneg t)]

theorem integrableOn_mul_exp (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hM : ∀ t ∈ Ici (0 : ℝ), ‖iteratedDerivWithin 2 g (Ici 0) t‖ ≤ M) {x a : ℝ} (hx : 0 < x)
    (ha : 0 ≤ a) : IntegrableOn
      (fun t : ℝ => (g t - g 0) * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ)) (Ioi a) := by
  refine Integrable.mono' ((integrable_one_add_sq_mul_exp hx).integrableOn.const_mul
    (‖endSlope g 0‖ + M)) ((((hg.continuousOn.mono ((Ioi_subset_Ioi ha).trans
      Ioi_subset_Ici_self)).sub continuousOn_const).mul (Complex.continuous_ofReal.comp
        (by fun_prop)).continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_endSlope,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_endSlope_le hg hM (ha.trans (le_of_lt ht))).2
    (Real.exp_pos _).le

/-- Integration by parts. -/
theorem integral_sub_mul_exp (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hM : ∀ t ∈ Ici (0 : ℝ), ‖iteratedDerivWithin 2 g (Ici 0) t‖ ≤ M) {x a : ℝ} (hx : 0 < x)
    (ha : 0 ≤ a) :
    ∫ t in Ioi a, (g t - g 0) * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ) =
      endSlope g a / (2 * x) * ((Real.exp (-(x * a ^ 2)) : ℝ) : ℂ) +
        1 / (2 * x) * ∫ t in Ioi a, endSlope' g t * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ) := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have i1 := integrableOn_mul_exp hg hM hx ha
  have i2 := (integrableOn_endSlope'_mul hg hM hx ha).const_mul (1 / (2 * (x : ℂ)))
  have hc : ContinuousWithinAt
      (fun t : ℝ => -(1 / (2 * (x : ℂ))) * (endSlope g t * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ)))
      (Ici a) a :=
    continuousWithinAt_const.mul ((continuousWithinAt_endSlope hg hM ha).mul
      (hasDerivAt_exp_neg_mul_sq x a).continuousAt.continuousWithinAt)
  have hd (t : ℝ) (ht : t ∈ Ioi a) : HasDerivAt
      (fun t : ℝ => -(1 / (2 * (x : ℂ))) * (endSlope g t * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ)))
      ((g t - g 0) * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ) -
        1 / (2 * (x : ℂ)) * (endSlope' g t * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ))) t := by
    refine (((hasDerivAt_endSlope hg (ha.trans_lt ht)).fun_mul
      (hasDerivAt_exp_neg_mul_sq x t)).const_mul _).congr_deriv ?_
    rw [← mul_endSlope, Complex.ofReal_mul]
    generalize ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ) = e
    push_cast
    field_simp
    ring
  have hl : Tendsto
      (fun t : ℝ => -(1 / (2 * (x : ℂ))) * (endSlope g t * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => endSlope g t * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ)) atTop
        (𝓝 0) := by
      have h2 := (tendsto_one_add_sq_mul_exp hx).const_mul (‖endSlope g 0‖ + M)
      rw [mul_zero] at h2
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_endSlope_le hg hM ht).1 (Real.exp_pos _).le
    have h3 := h1.const_mul (-(1 / (2 * (x : ℂ))))
    rwa [mul_zero] at h3
  have h4 := integral_Ioi_of_hasDerivAt_of_tendsto hc hd (i1.sub i2) hl
  rw [integral_sub i1 i2, MeasureTheory.integral_const_mul] at h4
  rw [sub_eq_iff_eq_add.1 h4]
  ring

/-- *A saddle point near an end point.* Let `g` on `[0, ∞)` be twice continuously differentiable
with `|g''| ≤ M`. Then for all `x > 0` and all `a ≥ 0` the integral of `g(t) e^{-xt^2}` over
`(a, ∞)` is `g(0)/2 √(π/x) erfc(a √x) + (g(a) - g(0))/(2ax) e^{-xa^2}` with an error `E` such that
`|E| ≤ √π M/8 x^{-3/2} e^{-xa^2}`. For `a = 0` the quotient `(g(a) - g(0))/a` is `g'(0)`. The
integral converges absolutely. -/
@[book "thm:sdpt-uniform-erfc"]
theorem sdpt_uniform_erfc (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hM : ∀ t ∈ Ici (0 : ℝ), ‖iteratedDerivWithin 2 g (Ici 0) t‖ ≤ M) {x a : ℝ} (hx : 0 < x)
    (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => g t * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ)) (Ioi a) ∧
    ‖(∫ t in Ioi a, g t * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ)) -
        (g 0 / 2 * ((√(Real.pi / x) : ℝ) : ℂ) * ((erfc (a * √x) : ℝ) : ℂ) +
          (if a = 0 then derivWithin g (Ici 0) 0 else (g a - g 0) / a) / (2 * x) *
            ((Real.exp (-(x * a ^ 2)) : ℝ) : ℂ))‖ ≤
      √Real.pi * M / 8 * x ^ (-(3 / 2) : ℝ) * Real.exp (-(x * a ^ 2)) := by
  have i1 := integrableOn_mul_exp hg hM hx ha
  have i0 : IntegrableOn (fun t : ℝ => g 0 * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ)) (Ioi a) :=
    ((integrable_exp_neg_mul_sq' hx).ofReal (𝕜 := ℂ)).integrableOn.const_mul (g 0)
  have he (t : ℝ) : g t * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ) =
      (g t - g 0) * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ) +
        g 0 * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ) := by ring
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 self_mem_Ici)
  simp only [he]
  refine ⟨i1.add i0, ?_⟩
  have h1 : ∫ t in Ioi a, g 0 * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ) =
      g 0 / 2 * ((√(Real.pi / x) : ℝ) : ℂ) * ((erfc (a * √x) : ℝ) : ℂ) := by
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal, integral_Ioi_exp_neg_mul_sq hx]
    push_cast
    ring
  rw [integral_add i1 i0, h1, integral_sub_mul_exp hg hM hx ha]
  change ‖endSlope g a / (2 * x) * _ + _ + _ - (_ + endSlope g a / (2 * x) * _)‖ ≤ _
  rw [show ∀ A B C : ℂ, A + B + C - (C + A) = B from fun A B C => by ring, norm_mul]
  have h2 : ‖∫ t in Ioi a, endSlope' g t * ((Real.exp (-(x * t ^ 2)) : ℝ) : ℂ)‖ ≤
      M / 2 * (Real.exp (-(x * a ^ 2)) * (√(Real.pi / x) / 2)) := by
    refine (norm_integral_le_of_norm_le
      ((integrable_exp_neg_mul_sq' hx).integrableOn.const_mul (M / 2)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (norm_endSlope'_le hg hM (ha.trans_lt ht))
        (Real.exp_pos _).le
    · rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_Ioi_exp_neg_mul_sq_le hx ha) (by linarith)
  have h3 : ‖1 / (2 * (x : ℂ))‖ = 1 / (2 * x) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le,
      Complex.norm_ofNat]
  have hs : 0 < √x := Real.sqrt_pos.2 hx
  have h4 : x ^ (-(3 / 2) : ℝ) = (x * √x)⁻¹ := by
    rw [Real.rpow_neg hx.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [h3, h4]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  rw [Real.sqrt_div Real.pi_pos.le]
  field_simp
  ring

end Uniform

end Math3.N23
