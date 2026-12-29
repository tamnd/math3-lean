/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.MellinInversion
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Math3.N23.Ch11Mellin

/-!
# N23 Chapter 11: Parseval's formula for the Mellin transform

The substitution `x = e^{-u}` turns the Mellin transform on a vertical line into the Fourier
transform, and Parseval's formula becomes the theorem of Plancherel. The Fourier transform on
`L²(ℝ)` is that of Mathlib; here we also show that it is the integral when the function is
integrable too.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory
open scoped Real ENNReal ContDiff FourierTransform

/-! ## The Fourier transform on `L²` -/

/-- For a function in `L¹` and in `L²` the transform on `L²` is the integral. -/
theorem fourier_toLp_ae_eq {g : ℝ → ℂ} (h1 : Integrable g) (h2 : MemLp g 2) :
    ((𝓕 (h2.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 g := by
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h1
  refine ae_eq_of_integral_contDiff_smul_eq
    (MemLp.locallyIntegrable (Lp.memLp _) one_le_two) hc.locallyIntegrable fun φ hφ hφc => ?_
  have hψ : ContDiff ℝ ∞ fun x => (φ x : ℂ) := Complex.ofRealCLM.contDiff.comp hφ
  have hψc : HasCompactSupport fun x => (φ x : ℂ) := hφc.comp_left Complex.ofReal_zero
  have key := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq (h2.toLp g))
    (hψc.toSchwartzMap hψ)
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at key
  have h3 : ∫ x, (𝓕 fun x => (φ x : ℂ)) x • g x = ∫ x, (φ x : ℂ) • (𝓕 g) x := by
    have hi : Integrable fun x => (φ x : ℂ) :=
      hψ.continuous.integrable_of_hasCompactSupport hψc
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hi h1
  have h4 : ∫ x, (𝓕 (hψc.toSchwartzMap hψ)) x • (h2.toLp g) x =
      ∫ x, (𝓕 fun x => (φ x : ℂ)) x • g x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
    rfl
  have h5 := key.symm.trans (h4.trans h3)
  exact h5

/-- The norm of a function in `L²` as an integral. -/
theorem eLpNorm_two_eq_sqrt {g : ℝ → ℂ} (hg : MemLp g 2) :
    eLpNorm g 2 volume = ENNReal.ofReal √(∫ t, ‖g t‖ ^ 2) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    Real.sqrt_eq_rpow, one_div]
  simp only [Real.rpow_two]

theorem integral_norm_sq_eq_norm_sq (G : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ t, ‖G t‖ ^ 2 = ‖G‖ ^ 2 := by
  rw [Lp.norm_def, eLpNorm_two_eq_sqrt (Lp.memLp G), ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun t => sq_nonneg _)]

theorem tendsto_eLpNorm_indicator_sub {h : ℝ → ℂ} (hh : MemLp h 2) {S : ℕ → Set ℝ}
    (hS : ∀ n, MeasurableSet (S n)) (hlim : ∀ u, ∀ᶠ n in atTop, u ∈ S n) :
    Tendsto (fun n => eLpNorm ((S n).indicator h - h) 2 volume) atTop (𝓝 0) := by
  have h1 (n : ℕ) : MemLp ((S n).indicator h - h) 2 :=
    (hh.indicator (hS n).nullMeasurableSet).sub hh
  have h2 : Tendsto (fun n => ∫ t, ‖((S n).indicator h - h) t‖ ^ 2) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖h t‖ ^ 2)
      (fun n => ((h1 n).aestronglyMeasurable.norm.pow 2))
      ((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh)
      (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), Pi.sub_apply]
      by_cases ht : t ∈ S n
      · rw [indicator_of_mem ht, sub_self, norm_zero, zero_pow two_ne_zero]
        positivity
      · rw [indicator_of_notMem ht, zero_sub, norm_neg]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim t] with n hn
      rw [Pi.sub_apply, indicator_of_mem hn, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [integral_zero] at h2
  have h3 := (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp h2)
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at h3
  exact h3.congr fun n => (eLpNorm_two_eq_sqrt (h1 n)).symm

/-! ## The scale of the variable -/

theorem map_mul_two_pi_inv : Measure.map (fun t : ℝ => t * (2 * π)⁻¹) volume =
    ENNReal.ofReal |((2 * π)⁻¹)⁻¹| • volume :=
  Real.map_volume_mul_right (inv_ne_zero Real.two_pi_pos.ne')

theorem measurableEmbedding_mul_two_pi_inv :
    MeasurableEmbedding fun t : ℝ => t * (2 * π)⁻¹ :=
  measurableEmbedding_mulRight₀ (inv_ne_zero Real.two_pi_pos.ne')

theorem eLpNorm_comp_scale {G : ℝ → ℂ} (hG : AEStronglyMeasurable G volume) :
    eLpNorm (fun t : ℝ => G (t * (2 * π)⁻¹)) 2 volume =
      ENNReal.ofReal |((2 * π)⁻¹)⁻¹| ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm G 2 volume := by
  have h1 := measurableEmbedding_mul_two_pi_inv.eLpNorm_map_measure (μ := volume) (g := G)
    (p := 2)
  rw [map_mul_two_pi_inv, eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top _ _ hG,
    smul_eq_mul] at h1
  exact h1.symm

theorem memLp_comp_scale {G : ℝ → ℂ} (hG : MemLp G 2) :
    MemLp (fun t : ℝ => G (t * (2 * π)⁻¹)) 2 := by
  have h1 := measurableEmbedding_mul_two_pi_inv.memLp_map_measure_iff (μ := volume) (g := G)
    (p := 2)
  rw [map_mul_two_pi_inv] at h1
  exact h1.1 (hG.smul_measure ENNReal.ofReal_ne_top)

theorem ae_eq_comp_scale {G₁ G₂ : ℝ → ℂ} (h : G₁ =ᵐ[volume] G₂) :
    (fun t : ℝ => G₁ (t * (2 * π)⁻¹)) =ᵐ[volume] fun t : ℝ => G₂ (t * (2 * π)⁻¹) := by
  have hq : QuasiMeasurePreserving (fun t : ℝ => t * (2 * π)⁻¹) volume volume := by
    refine ⟨measurableEmbedding_mul_two_pi_inv.measurable.aemeasurable, ?_⟩
    rw [map_mul_two_pi_inv]
    exact Measure.smul_absolutelyContinuous
  exact hq.ae h

/-! ## The substitution `x = e^{-u}` -/

theorem image_exp_neg : (fun u : ℝ => Real.exp (-u)) '' univ = Ioi 0 := by
  ext x
  simp only [image_univ, mem_range, mem_Ioi]
  exact ⟨fun ⟨u, hu⟩ => hu ▸ Real.exp_pos _,
    fun hx => ⟨-Real.log x, by rw [neg_neg, Real.exp_log hx]⟩⟩

theorem hasDerivWithinAt_exp_neg (u : ℝ) :
    HasDerivWithinAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) univ u := by
  have h1 := (hasDerivAt_neg u).exp
  rw [mul_neg, mul_one] at h1
  exact h1.hasDerivWithinAt

theorem injOn_exp_neg : InjOn (fun u : ℝ => Real.exp (-u)) univ := fun _ _ _ _ h =>
  neg_injective (Real.exp_injective h)

theorem integrableOn_Ioi_iff_exp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : IntegrableOn g (Ioi 0) ↔
      Integrable fun u : ℝ => Real.exp (-u) • g (Real.exp (-u)) := by
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun u _ => hasDerivWithinAt_exp_neg u) injOn_exp_neg g
  simp only [image_exp_neg, abs_neg, Real.abs_exp, integrableOn_univ] at h1
  exact h1

theorem integral_Ioi_eq_exp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : ∫ x in Ioi (0 : ℝ), g x = ∫ u : ℝ, Real.exp (-u) • g (Real.exp (-u)) := by
  have h1 := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => hasDerivWithinAt_exp_neg u) injOn_exp_neg g
  simp only [image_exp_neg, abs_neg, Real.abs_exp, setIntegral_univ] at h1
  exact h1

theorem quasiMeasurePreserving_exp_neg :
    QuasiMeasurePreserving (fun u : ℝ => Real.exp (-u)) volume
      (volume.restrict (Ioi 0)) := by
  have hm : Measurable fun u : ℝ => Real.exp (-u) := by fun_prop
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.restrict_apply hs] at h0
  rw [Measure.map_apply hm hs]
  have hd : DifferentiableOn ℝ (fun x : ℝ => -Real.log x) (s ∩ Ioi 0) := fun x hx =>
    (Real.differentiableAt_log (ne_of_gt hx.2)).fun_neg.differentiableWithinAt
  refine measure_mono_null (fun u hu => ?_)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd h0)
  exact ⟨Real.exp (-u), ⟨hu, Real.exp_pos _⟩, by
    change -Real.log (Real.exp (-u)) = u
    rw [Real.log_exp, neg_neg]⟩

/-- The function `h(u) = f(e^{-u}) e^{-c u}`. -/
noncomputable def mellinLift (f : ℝ → ℂ) (c : ℝ) (u : ℝ) : ℂ :=
  Real.exp (-c * u) • f (Real.exp (-u))

theorem mellin_eq_fourier_mellinLift (f : ℝ → ℂ) (c t : ℝ) :
    mellin f ((c : ℂ) + t * Complex.I) = (𝓕 (mellinLift f c)) (t * (2 * π)⁻¹) := by
  rw [mellin_eq_fourier]
  have h1 : ((c : ℂ) + t * Complex.I).re = c := by simp
  have h2 : ((c : ℂ) + t * Complex.I).im = t := by simp
  rw [h1, h2, div_eq_mul_inv]
  rfl

theorem exp_neg_smul_norm_sq (f : ℝ → ℂ) (c u : ℝ) :
    Real.exp (-u) • (‖f (Real.exp (-u))‖ ^ 2 * Real.exp (-u) ^ (2 * c - 1)) =
      ‖mellinLift f c u‖ ^ 2 := by
  have h1 : Real.exp (-u) * Real.exp (-u) ^ (2 * c - 1) = Real.exp (-c * u) ^ 2 := by
    rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [mellinLift, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← h1, smul_eq_mul]
  ring

theorem memLp_mellinLift {f : ℝ → ℂ} {c : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h2 : IntegrableOn (fun x : ℝ => ‖f x‖ ^ 2 * x ^ (2 * c - 1)) (Ioi 0)) :
    MemLp (mellinLift f c) 2 := by
  have hm : AEStronglyMeasurable (mellinLift f c) volume :=
    AEStronglyMeasurable.smul
      (Continuous.aestronglyMeasurable (f := fun u : ℝ => Real.exp (-c * u)) (by fun_prop))
      (hf.comp_quasiMeasurePreserving quasiMeasurePreserving_exp_neg)
  rw [memLp_two_iff_integrable_sq_norm hm]
  rw [integrableOn_Ioi_iff_exp_neg] at h2
  exact h2.congr (ae_of_all _ fun u => exp_neg_smul_norm_sq f c u)

theorem integrable_mellinLift {f : ℝ → ℂ} {c : ℝ} (h : MellinConvergent f c) :
    Integrable (mellinLift f c) := by
  have h1 := (integrableOn_Ioi_iff_exp_neg _).1 h
  refine h1.congr (ae_of_all _ fun u => ?_)
  have h2 : ((Real.exp (-u) : ℝ) : ℂ) ^ ((c : ℂ) - 1) =
      ((Real.exp (-u) ^ (c - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Real.exp_pos _).le, Complex.ofReal_sub, Complex.ofReal_one]
  have h3 : Real.exp (-u) * Real.exp (-u) ^ (c - 1) = Real.exp (-c * u) := by
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  change Real.exp (-u) • (((Real.exp (-u) : ℝ) : ℂ) ^ ((c : ℂ) - 1) • f (Real.exp (-u))) =
    Real.exp (-c * u) • f (Real.exp (-u))
  rw [h2, Complex.coe_smul, smul_smul, h3]

/-- The interval of `u` that belongs to `1 / N ≤ x ≤ N`. -/
def expWindow (N : ℕ) : Set ℝ := {u | Real.exp (-u) ∈ Icc (1 / (N : ℝ)) N}

theorem measurableSet_expWindow (N : ℕ) : MeasurableSet (expWindow N) :=
  (Real.measurable_exp.comp measurable_neg) measurableSet_Icc

theorem eventually_mem_expWindow (u : ℝ) : ∀ᶠ N : ℕ in atTop, u ∈ expWindow N := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp (-u)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp u)] with N h1 h2
  refine ⟨?_, h1⟩
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos u) h2

theorem volume_expWindow_lt_top {N : ℕ} (hN : 1 ≤ N) : volume (expWindow N) < ⊤ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine (measure_mono fun u hu => ?_).trans_lt
    (measure_Icc_lt_top (a := -Real.log N) (b := Real.log N))
  have h1 := Real.log_le_log (Real.exp_pos _) hu.2
  have h2 := Real.log_le_log (by positivity) hu.1
  rw [Real.log_exp] at h1 h2
  rw [one_div, Real.log_inv] at h2
  exact ⟨by linarith, by linarith⟩

theorem mellinLift_indicator (f : ℝ → ℂ) (c : ℝ) (N : ℕ) :
    mellinLift ((Icc (1 / (N : ℝ)) N).indicator f) c =
      (expWindow N).indicator (mellinLift f c) := by
  ext u
  by_cases hu : Real.exp (-u) ∈ Icc (1 / (N : ℝ)) N
  · rw [indicator_of_mem (show u ∈ expWindow N from hu), mellinLift, indicator_of_mem hu]
    rfl
  · rw [indicator_of_notMem (show u ∉ expWindow N from hu), mellinLift, indicator_of_notMem hu,
      smul_zero]

theorem integral_Icc_eq_fourier (f : ℝ → ℂ) (c t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in Icc (1 / (N : ℝ)) N, f x * (x : ℂ) ^ ((c : ℂ) + t * Complex.I - 1) =
      (𝓕 ((expWindow N).indicator (mellinLift f c))) (t * (2 * π)⁻¹) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : Icc (1 / (N : ℝ)) N ⊆ Ioi 0 := fun x hx =>
    lt_of_lt_of_le (by positivity) hx.1
  rw [← mellinLift_indicator, ← mellin_eq_fourier_mellinLift, mellin]
  have h1 : (fun x : ℝ => (x : ℂ) ^ ((c : ℂ) + t * Complex.I - 1) •
      (Icc (1 / (N : ℝ)) N).indicator f x) = (Icc (1 / (N : ℝ)) N).indicator
        fun x : ℝ => f x * (x : ℂ) ^ ((c : ℂ) + t * Complex.I - 1) := by
    ext x
    by_cases hx : x ∈ Icc (1 / (N : ℝ)) N
    · rw [indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, mul_comm]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
  rw [h1, setIntegral_indicator measurableSet_Icc, inter_eq_right.2 hsub]

/-- *Parseval's formula.* Let `c` be real, and let `f` be measurable on `(0, ∞)` with
`∫_0^∞ |f(x)|² x^{2c-1} dx < ∞`. Then the functions
`t ↦ ∫_{1/N}^N f(x) x^{c + it - 1} dx`, `N = 1, 2, 3, …`, converge in `L²(ℝ)` to a function `F`,
which the book calls `f^*(c + it)`, and
`∫_0^∞ |f(x)|² x^{2c-1} dx = (1/2π) ∫_{-∞}^∞ |f^*(c + it)|² dt`. If `f(x) x^{c-1}` is also
integrable on `(0, ∞)`, then `f^*(c + it)` is almost everywhere the value of the integral of the
Mellin transform. -/
@[book "thm:melh-parseval"]
theorem melh_parseval {f : ℝ → ℂ} {c : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h2 : IntegrableOn (fun x : ℝ => ‖f x‖ ^ 2 * x ^ (2 * c - 1)) (Ioi 0)) :
    ∃ F : ℝ → ℂ, MemLp F 2 ∧
      (∀ N : ℕ, 1 ≤ N → MemLp (fun t : ℝ => ∫ x in Icc (1 / (N : ℝ)) N,
        f x * (x : ℂ) ^ ((c : ℂ) + t * Complex.I - 1)) 2) ∧
      Tendsto (fun N : ℕ => eLpNorm (fun t : ℝ => (∫ x in Icc (1 / (N : ℝ)) N,
        f x * (x : ℂ) ^ ((c : ℂ) + t * Complex.I - 1)) - F t) 2 volume) atTop (𝓝 0) ∧
      ∫ x in Ioi (0 : ℝ), ‖f x‖ ^ 2 * x ^ (2 * c - 1) = 1 / (2 * π) * ∫ t, ‖F t‖ ^ 2 ∧
      (MellinConvergent f c → ∀ᵐ t : ℝ, F t = mellinTransform f ((c : ℂ) + t * Complex.I)) := by
  have hh := memLp_mellinLift hf h2
  have hS := measurableSet_expWindow
  have hhN (N : ℕ) : MemLp ((expWindow N).indicator (mellinLift f c)) 2 :=
    hh.indicator (hS N).nullMeasurableSet
  have hhN1 {N : ℕ} (hN : 1 ≤ N) : Integrable ((expWindow N).indicator (mellinLift f c)) := by
    rw [integrable_indicator_iff (hS N)]
    have : IsFiniteMeasure (volume.restrict (expWindow N)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_expWindow_lt_top hN⟩
    exact (hh.restrict _).integrable one_le_two
  set G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hh.toLp _) with hG
  set GN : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun N => 𝓕 ((hhN N).toLp _) with hGN
  have hT {N : ℕ} (hN : 1 ≤ N) : (fun t : ℝ => ∫ x in Icc (1 / (N : ℝ)) N,
      f x * (x : ℂ) ^ ((c : ℂ) + t * Complex.I - 1)) =ᵐ[volume]
      fun t : ℝ => GN N (t * (2 * π)⁻¹) := by
    refine EventuallyEq.trans (ae_of_all _ fun t => integral_Icc_eq_fourier f c t hN) ?_
    exact ae_eq_comp_scale (fourier_toLp_ae_eq (hhN1 hN) (hhN N)).symm
  have hlim : Tendsto GN atTop (𝓝 G) := by
    refine ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.tendsto _).comp ?_
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hhN _ hh).2
      (tendsto_eLpNorm_indicator_sub hh hS eventually_mem_expWindow)
  refine ⟨fun t => G (t * (2 * π)⁻¹), memLp_comp_scale (Lp.memLp G),
    fun N hN => (memLp_comp_scale (Lp.memLp (GN N))).ae_eq (hT hN).symm, ?_, ?_, fun hc => ?_⟩
  · have h3 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' GN G).1 hlim
    have h4 := ENNReal.Tendsto.const_mul h3 (Or.inr (ENNReal.rpow_ne_top_of_nonneg
      ENNReal.toReal_nonneg (ENNReal.ofReal_ne_top (r := |((2 * π)⁻¹)⁻¹|))) :
        (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal |((2 * π)⁻¹)⁻¹| ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ⊤)
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [← eLpNorm_comp_scale ((Lp.aestronglyMeasurable (GN N)).sub (Lp.aestronglyMeasurable G))]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hT hN] with t ht
    rw [ht]
    rfl
  · have h3 : ∫ x in Ioi (0 : ℝ), ‖f x‖ ^ 2 * x ^ (2 * c - 1) = ∫ u, ‖mellinLift f c u‖ ^ 2 := by
      rw [integral_Ioi_eq_exp_neg]
      exact integral_congr_ae (ae_of_all _ fun u => exp_neg_smul_norm_sq f c u)
    have h4 : ∫ u, ‖mellinLift f c u‖ ^ 2 = ∫ u, ‖(hh.toLp _) u‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with u hu
      rw [hu]
    have h5 : ∫ t : ℝ, ‖G (t * (2 * π)⁻¹)‖ ^ 2 = 2 * π * ∫ t, ‖G t‖ ^ 2 := by
      have := Measure.integral_comp_mul_right (fun t : ℝ => ‖G t‖ ^ 2) (2 * π)⁻¹
      rwa [inv_inv, abs_of_pos Real.two_pi_pos, smul_eq_mul] at this
    rw [h3, h4, h5, integral_norm_sq_eq_norm_sq, integral_norm_sq_eq_norm_sq, hG,
      Lp.norm_fourier_eq, ← mul_assoc, one_div_mul_cancel Real.two_pi_pos.ne', one_mul]
  · have h3 := ae_eq_comp_scale (fourier_toLp_ae_eq (integrable_mellinLift hc) hh)
    filter_upwards [h3] with t ht
    rw [mellinTransform, mellin_eq_fourier_mellinLift]
    exact ht

end Math3.N23
