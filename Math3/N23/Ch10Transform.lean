/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Weierstrass
import Math3.Core

/-!
# N23 Chapter 10: The Laplace transform of a locally integrable function

The transform as a limit of integrals over `[0, T]`, the half-plane of convergence, the theorem of
Lerch and the limits at the two ends, from Chapter 10 of N23 Special Functions, Asymptotics and
Approximation.

The proofs use one formula of integration by parts for an integrable function and its primitive. It
follows from the theorem of Fubini on a triangle.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory

/-! ## Integration by parts with a primitive -/

theorem integral_deriv_mul_primitive {k k' h : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hk : ∀ t, HasDerivAt k (k' t) t) (hk' : Continuous k')
    (hh : IntervalIntegrable h volume a b) :
    ∫ t in a..b, k' t * ∫ u in a..t, h u = ∫ u in a..b, (k b - k u) * h u := by
  have h1 : IntegrableOn k' (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hk'.intervalIntegrable a b)
  have h2 : IntegrableOn h (Ioc a b) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hh
  set D : Set (ℝ × ℝ) := {p | p.2 ≤ p.1} with hD
  have hDm : MeasurableSet D := measurableSet_le measurable_snd measurable_fst
  have h3 : Integrable (Function.uncurry fun t u => D.indicator (fun p => k' p.1 * h p.2) (t, u))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
    (Integrable.mul_prod h1 h2).indicator hDm
  have h4 := integral_integral_swap h3
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine Eq.trans ?_ (h4.trans ?_)
  · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have h5 : (fun u => D.indicator (fun p => k' p.1 * h p.2) (t, u)) =
        (Iic t).indicator fun u => k' t * h u := by
      funext u
      by_cases hu : u ≤ t
      · rw [indicator_of_mem (show (t, u) ∈ D from hu), indicator_of_mem (show u ∈ Iic t from hu)]
      · rw [indicator_of_notMem (show (t, u) ∉ D from hu),
          indicator_of_notMem (show u ∉ Iic t from hu)]
    change k' t * (∫ u in a..t, h u) = _
    rw [h5, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioc_inter_Iic, min_eq_right ht.2, intervalIntegral.integral_of_le ht.1.le,
      MeasureTheory.integral_const_mul]
  · refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have h5 : (fun t => D.indicator (fun p => k' p.1 * h p.2) (t, u)) =
        (Ici u).indicator fun t => k' t * h u := by
      funext t
      by_cases ht : u ≤ t
      · rw [indicator_of_mem (show (t, u) ∈ D from ht), indicator_of_mem (show t ∈ Ici u from ht)]
      · rw [indicator_of_notMem (show (t, u) ∉ D from ht),
          indicator_of_notMem (show t ∉ Ici u from ht)]
    have h6 : Ici u ∩ Ioc a b = Icc u b := by
      ext t
      simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hu.1.trans_le h.1, h.2⟩⟩
    change _ = (k b - k u) * h u
    rw [h5, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, h6,
      MeasureTheory.integral_mul_const, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hu.2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hk t)
        (hk'.intervalIntegrable u b)]

theorem hasDerivAt_cexp_neg_mul (w : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (-(w * t))) (-w * Complex.exp (-(w * t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(w * (t : ℂ))) (-(w * 1)) t :=
    ((HasDerivAt.ofReal_comp (hasDerivAt_id t)).const_mul w).neg
  have h2 := h1.cexp
  convert h2 using 1
  ring

theorem continuous_cexp_neg_mul (w : ℂ) : Continuous fun t : ℝ => Complex.exp (-(w * t)) := by
  fun_prop

theorem norm_cexp_neg_mul_ofReal (w : ℂ) (t : ℝ) :
    ‖Complex.exp (-(w * t))‖ = Real.exp (-(w.re * t)) := by
  rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]

/-- Integration by parts, with a primitive in place of the function. -/
theorem integral_cexp_mul_eq {h : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hh : IntervalIntegrable h volume a b) (w : ℂ) :
    ∫ t in a..b, Complex.exp (-(w * t)) * h t = Complex.exp (-(w * b)) * (∫ t in a..b, h t) +
      w * ∫ t in a..b, Complex.exp (-(w * t)) * ∫ u in a..t, h u := by
  have h1 := integral_deriv_mul_primitive hab (hasDerivAt_cexp_neg_mul w)
    (continuous_const.mul (continuous_cexp_neg_mul w)) hh
  have h2 : ∫ u in a..b, (Complex.exp (-(w * b)) - Complex.exp (-(w * u))) * h u =
      Complex.exp (-(w * b)) * (∫ t in a..b, h t) -
        ∫ t in a..b, Complex.exp (-(w * t)) * h t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hh.continuousOn_mul continuousOn_const)
      (hh.continuousOn_mul (continuous_cexp_neg_mul w).continuousOn)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    change _ = Complex.exp (-(w * b)) * h u - Complex.exp (-(w * u)) * h u
    ring
  have h3 : ∫ t in a..b, -w * Complex.exp (-(w * t)) * ∫ u in a..t, h u =
      -w * ∫ t in a..b, Complex.exp (-(w * t)) * ∫ u in a..t, h u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    exact mul_assoc _ _ _
  rw [h2, h3] at h1
  linear_combination h1

/-! ## The transform -/

/-- The integral over `[0, T]` in the definition of the transform. -/
noncomputable def partialLaplace (f : ℝ → ℂ) (s : ℂ) (T : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..T, Complex.exp (-(s * t)) * f t

/-- *Transform of a locally integrable function.* Let `f` be locally integrable on `[0, ∞)`. The
transform of `f` converges at `s` with the value `F` if `∫_0^T e^{-st} f(t) dt` tends to `F` as
`T → ∞`. In the theorems `f` is a function on `ℝ` with `LocallyIntegrableOn f (Ici 0)`.

Partial: This is the convergence at `s`. Two parts are left out here: the value `F(s)` as a function
of `s` is `laplaceTransform`, and absolute convergence is `ConvergesAbsolutely`. -/
@[book "def:lopc-transform"]
def HasLaplaceTransform (f : ℝ → ℂ) (s F : ℂ) : Prop :=
  Tendsto (partialLaplace f s) atTop (𝓝 F)

/-- The *transform* `F(s)` of `f` is the limit of `∫_0^T e^{-st} f(t) dt` as `T → ∞`. It has a
meaning at each `s` at which the transform converges.

Partial: This is the value `F(s)`. Two parts are left out here: convergence at `s` is
`HasLaplaceTransform`, and absolute convergence is `ConvergesAbsolutely`. -/
@[book "def:lopc-transform"]
noncomputable def laplaceTransform (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  limUnder atTop (partialLaplace f s)

/-- The transform of `f` *converges absolutely* at `s` if `∫_0^∞ e^{-t Re s} |f(t)| dt` is finite.
For a locally integrable `f` this says that `e^{-st} f(t)` is integrable on `(0, ∞)`.

Partial: This is absolute convergence. Two parts are left out here: convergence at `s` is
`HasLaplaceTransform`, and the value `F(s)` is `laplaceTransform`. -/
@[book "def:lopc-transform"]
def ConvergesAbsolutely (f : ℝ → ℂ) (s : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ => Complex.exp (-(s * t)) * f t) (Ioi 0)

theorem HasLaplaceTransform.eq {f : ℝ → ℂ} {s F : ℂ} (h : HasLaplaceTransform f s F) :
    laplaceTransform f s = F :=
  h.limUnder_eq

theorem ConvergesAbsolutely.hasLaplaceTransform {f : ℝ → ℂ} {s : ℂ}
    (h : ConvergesAbsolutely f s) :
    HasLaplaceTransform f s (∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) * f t) :=
  intervalIntegral_tendsto_integral_Ioi 0 h tendsto_id

theorem intervalIntegrable_of_locallyIntegrableOn {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff']
  refine hf.integrableOn_compact_subset (fun x hx => ?_) isCompact_uIcc
  exact (le_min ha hb).trans hx.1

theorem LocallyIntegrableOn.cexp_mul {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0)) (s : ℂ) :
    LocallyIntegrableOn (fun t : ℝ => Complex.exp (-(s * t)) * f t) (Ici 0) :=
  hf.continuousOn_mul (continuous_cexp_neg_mul s).continuousOn isClosed_Ici.isLocallyClosed

theorem LocallyIntegrableOn.neg_pow_mul {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0)) (n : ℕ) :
    LocallyIntegrableOn (fun t : ℝ => (-(t : ℂ)) ^ n * f t) (Ici 0) :=
  hf.continuousOn_mul (Continuous.continuousOn (by fun_prop)) isClosed_Ici.isLocallyClosed

/-- The integral over `[T, T']`, if the integrals of `e^{-s₀ t} f(t)` over `[T, t]` are small. -/
theorem norm_integral_cexp_mul_le_exp {h : ℝ → ℂ} {T T' ε C : ℝ} (hTT' : T ≤ T')
    (hh : IntervalIntegrable h volume T T') (hε : 0 ≤ ε)
    (hb : ∀ t ∈ Icc T T', ‖∫ u in T..t, h u‖ ≤ ε) {w : ℂ} (hC : 0 ≤ C) (hr : 0 ≤ w.re)
    (hw : ‖w‖ ≤ C * w.re) : ‖∫ t in T..T', Complex.exp (-(w * t)) * h t‖ ≤
      (1 + C) * (Real.exp (-(w.re * T)) * ε) := by
  set E := Real.exp (-(w.re * T)) with hE
  have hexp (t : ℝ) (ht : T ≤ t) : Real.exp (-(w.re * t)) ≤ E :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ht hr))
  have h1 : w.re * ∫ t in T..T', Real.exp (-(w.re * t)) = E - Real.exp (-(w.re * T')) := by
    have h2 (t : ℝ) : HasDerivAt (fun t : ℝ => -Real.exp (-(w.re * t)))
        (w.re * Real.exp (-(w.re * t))) t := by
      have h3 := ((hasDerivAt_id' t).const_mul w.re).fun_neg.exp.fun_neg
      convert h3 using 1
      ring
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h2 t)
        ((by fun_prop : Continuous fun t : ℝ => w.re * Real.exp (-(w.re * t))).intervalIntegrable
          _ _)]
    ring
  have h4 : ‖∫ t in T..T', Complex.exp (-(w * t)) * ∫ u in T..t, h u‖ ≤
      ∫ t in T..T', Real.exp (-(w.re * t)) * ε := by
    refine intervalIntegral.norm_integral_le_of_norm_le hTT' (ae_of_all _ fun t ht => ?_)
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(w.re * t)) * ε).intervalIntegrable _ _)
    rw [norm_mul, norm_cexp_neg_mul_ofReal]
    exact mul_le_mul_of_nonneg_left (hb t ⟨ht.1.le, ht.2⟩) (Real.exp_pos _).le
  have h5 : 0 ≤ ∫ t in T..T', Real.exp (-(w.re * t)) :=
    intervalIntegral.integral_nonneg hTT' fun t _ => (Real.exp_pos _).le
  have h6 : ‖w‖ * ∫ t in T..T', Real.exp (-(w.re * t)) ≤ C * E := by
    refine (mul_le_mul_of_nonneg_right hw h5).trans ?_
    rw [mul_assoc, h1]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) hC
  rw [integral_cexp_mul_eq hTT' hh w]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_cexp_neg_mul_ofReal]
  have h7 : Real.exp (-(w.re * T')) * ‖∫ t in T..T', h t‖ ≤ E * ε :=
    mul_le_mul (hexp T' hTT') (hb T' ⟨hTT', le_rfl⟩) (norm_nonneg _) (Real.exp_pos _).le
  have h8 : ‖w‖ * ‖∫ t in T..T', Complex.exp (-(w * t)) * ∫ u in T..t, h u‖ ≤ C * E * ε := by
    refine (mul_le_mul_of_nonneg_left h4 (norm_nonneg w)).trans ?_
    rw [intervalIntegral.integral_mul_const, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h6 hε
  linarith

theorem norm_integral_cexp_mul_le {h : ℝ → ℂ} {T T' ε C : ℝ} (hT : 0 ≤ T) (hTT' : T ≤ T')
    (hh : IntervalIntegrable h volume T T') (hε : 0 ≤ ε)
    (hb : ∀ t ∈ Icc T T', ‖∫ u in T..t, h u‖ ≤ ε) {w : ℂ} (hC : 0 ≤ C) (hw : ‖w‖ ≤ C * w.re) :
    ‖∫ t in T..T', Complex.exp (-(w * t)) * h t‖ ≤ (1 + C) * ε := by
  have hr : 0 ≤ w.re := by
    by_contra h0
    have h1 : C * w.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC (not_le.1 h0).le
    have h2 : w = 0 := norm_le_zero_iff.1 (hw.trans h1)
    rw [h2] at h0
    exact h0 le_rfl
  refine (norm_integral_cexp_mul_le_exp hTT' hh hε hb hC hr hw).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hε ?_) (by linarith)
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr hT))

section Abscissa

variable {f : ℝ → ℂ} {s₀ F₀ : ℂ}

theorem partialLaplace_sub (hf : LocallyIntegrableOn f (Ici 0)) (s : ℂ) {T T' : ℝ} (hT : 0 ≤ T)
    (hT' : 0 ≤ T') : partialLaplace f s T' - partialLaplace f s T =
      ∫ t in T..T', Complex.exp (-(s * t)) * f t :=
  intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_of_locallyIntegrableOn (LocallyIntegrableOn.cexp_mul hf s) le_rfl hT')
    (intervalIntegrable_of_locallyIntegrableOn (LocallyIntegrableOn.cexp_mul hf s) le_rfl hT)

/-- The criterion of Cauchy, uniform in a set of points `s`. -/
theorem partialLaplace_cauchy (hf : LocallyIntegrableOn f (Ici 0))
    (h₀ : HasLaplaceTransform f s₀ F₀) {C : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ T T', T₀ ≤ T → T ≤ T' → ∀ s : ℂ, ‖s - s₀‖ ≤ C * (s - s₀).re →
      ‖partialLaplace f s T' - partialLaplace f s T‖ ≤ ε := by
  have hδ : 0 < ε / (1 + C) := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h₀.cauchySeq _ hδ
  refine ⟨max N 0, le_max_right _ _, fun T T' hT hTT' s hs => ?_⟩
  have hT0 : 0 ≤ T := (le_max_right _ _).trans hT
  have hTN : N ≤ T := (le_max_left _ _).trans hT
  have h1 : ∫ t in T..T', Complex.exp (-(s * t)) * f t =
      ∫ t in T..T', Complex.exp (-((s - s₀) * t)) * (Complex.exp (-(s₀ * t)) * f t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [partialLaplace_sub hf s hT0 (hT0.trans hTT'), h1]
  refine (norm_integral_cexp_mul_le hT0 hTT' (intervalIntegrable_of_locallyIntegrableOn
    (LocallyIntegrableOn.cexp_mul hf s₀) hT0 (hT0.trans hTT')) hδ.le (fun t ht => ?_) hC
      hs).trans_eq ?_
  · rw [← partialLaplace_sub hf s₀ hT0 (hT0.trans ht.1), ← dist_eq_norm]
    exact (hN t (hTN.trans ht.1) T hTN).le
  · field_simp

theorem hasLaplaceTransform_of_re_lt (hf : LocallyIntegrableOn f (Ici 0))
    (h₀ : HasLaplaceTransform f s₀ F₀) {s : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hs : ‖s - s₀‖ ≤ C * (s - s₀).re) : HasLaplaceTransform f s (laplaceTransform f s) := by
  have h1 : CauchySeq (partialLaplace f s) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨T₀, -, hT₀⟩ := partialLaplace_cauchy hf h₀ hC (half_pos hε)
    refine ⟨T₀, fun T hT => ?_⟩
    rw [dist_eq_norm]
    exact (hT₀ T₀ T le_rfl hT s hs).trans_lt (half_lt_self hε)
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete h1
  rw [HasLaplaceTransform.eq hF]
  exact hF

theorem tendstoUniformlyOn_partialLaplace (hf : LocallyIntegrableOn f (Ici 0))
    (h₀ : HasLaplaceTransform f s₀ F₀) {C : ℝ} (hC : 0 ≤ C) {S : Set ℂ}
    (hS : ∀ s ∈ S, ‖s - s₀‖ ≤ C * (s - s₀).re) :
    TendstoUniformlyOn (fun T s => partialLaplace f s T) (laplaceTransform f) atTop S := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨T₀, -, hT₀⟩ := partialLaplace_cauchy hf h₀ hC (half_pos hε)
  filter_upwards [eventually_ge_atTop T₀] with T hT s hs
  have h1 : Tendsto (fun T' => ‖partialLaplace f s T' - partialLaplace f s T‖) atTop
      (𝓝 ‖laplaceTransform f s - partialLaplace f s T‖) :=
    (Tendsto.sub_const (hasLaplaceTransform_of_re_lt hf h₀ hC (hS s hs)) _).norm
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (le_of_tendsto h1 ?_) (half_lt_self hε)
  filter_upwards [eventually_ge_atTop T] with T' hT'
  exact hT₀ T T' hT hT' s (hS s hs)

theorem hasDerivAt_partialLaplace (hf : LocallyIntegrableOn f (Ici 0)) {T : ℝ} (hT : 0 ≤ T)
    (s : ℂ) : HasDerivAt (fun s => partialLaplace f s T)
      (partialLaplace (fun t => -(t : ℂ) * f t) s T) s := by
  have hi := intervalIntegrable_of_locallyIntegrableOn hf le_rfl hT
  have hm := hi.def'.aestronglyMeasurable
  have h1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := T) (F := fun (s : ℂ) (t : ℝ) => Complex.exp (-(s * t)) * f t)
    (F' := fun (s : ℂ) (t : ℝ) => Complex.exp (-(s * t)) * (-(t : ℂ) * f t)) (x₀ := s)
    (s := Metric.ball s 1) (bound := fun t => Real.exp ((‖s‖ + 1) * T) * T * ‖f t‖)
    (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun z => (continuous_cexp_neg_mul z).aestronglyMeasurable.mul hm)
    (hi.continuousOn_mul (continuous_cexp_neg_mul s).continuousOn)
    ((continuous_cexp_neg_mul s).aestronglyMeasurable.mul
      ((by fun_prop : Continuous fun t : ℝ => -(t : ℂ)).aestronglyMeasurable.mul hm))
    (ae_of_all _ fun t ht z hz => ?_) (hi.norm.const_mul _)
    (ae_of_all _ fun t _ z _ => ?_)).2
  · exact h1
  · rw [uIoc_of_le hT] at ht
    have h2 : ‖z‖ ≤ ‖s‖ + 1 := by
      have h3 := norm_sub_norm_le z s
      have h4 : ‖z - s‖ < 1 := mem_ball_iff_norm.1 hz
      linarith
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
      norm_cexp_neg_mul_ofReal, ← mul_assoc]
    have h5 : -(z.re * t) ≤ (‖s‖ + 1) * T := by
      rw [← neg_mul]
      refine mul_le_mul ((neg_le_abs _).trans ((Complex.abs_re_le_norm z).trans h2)) ht.2 ht.1.le
        (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul (Real.exp_le_exp.2 h5) ht.2 ht.1.le
      (Real.exp_pos _).le) (norm_nonneg _)
  · have h2 : HasDerivAt (fun z : ℂ => -(z * (t : ℂ))) (-(1 * (t : ℂ))) z :=
      ((hasDerivAt_id z).mul_const (t : ℂ)).neg
    have h3 := h2.cexp.mul_const (f t)
    convert h3 using 1
    ring

theorem isOpen_re_gt (a : ℝ) : IsOpen {s : ℂ | a < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem tendstoLocallyUniformlyOn_partialLaplace (hf : LocallyIntegrableOn f (Ici 0))
    (h₀ : HasLaplaceTransform f s₀ F₀) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun T s => partialLaplace (fun t => (-(t : ℂ)) ^ n * f t) s T)
      (iteratedDeriv n (laplaceTransform f)) atTop {s : ℂ | s₀.re < s.re} := by
  have hU := isOpen_re_gt s₀.re
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, iteratedDeriv_zero]
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 fun K hK hKc => ?_
    have hpos (s : ℂ) (hs : s ∈ K) : 0 < (s - s₀).re := by
      rw [Complex.sub_re]
      exact sub_pos.2 (hK hs)
    have h1 : ContinuousOn (fun s : ℂ => ‖s - s₀‖ / (s - s₀).re) K :=
      ContinuousOn.div (Continuous.continuousOn (by fun_prop))
        (Complex.continuous_re.comp (continuous_id.sub continuous_const)).continuousOn
        fun s hs => (hpos s hs).ne'
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn h1
    refine tendstoUniformlyOn_partialLaplace hf h₀ (le_max_right C 0) fun s hs => ?_
    rw [← div_le_iff₀ (hpos s hs)]
    exact (le_abs_self _).trans ((hC s hs).trans (le_max_left _ _))
  | succ n ih =>
    have hd (T : ℝ) (hT : 0 ≤ T) (s : ℂ) :
        HasDerivAt (fun s => partialLaplace (fun t => (-(t : ℂ)) ^ n * f t) s T)
          (partialLaplace (fun t => (-(t : ℂ)) ^ (n + 1) * f t) s T) s := by
      have h1 := hasDerivAt_partialLaplace (LocallyIntegrableOn.neg_pow_mul hf n) hT s
      have h2 : (fun t : ℝ => -(t : ℂ) * ((-(t : ℂ)) ^ n * f t)) =
          fun t : ℝ => (-(t : ℂ)) ^ (n + 1) * f t := by
        funext t
        ring
      rwa [h2] at h1
    have h3 := ih.deriv (by
      filter_upwards [eventually_ge_atTop 0] with T hT s _
      exact (hd T hT s).differentiableAt.differentiableWithinAt) hU
    rw [← iteratedDeriv_succ] at h3
    refine TendstoLocallyUniformlyOn.congr_inseparable h3 ?_
    filter_upwards [eventually_ge_atTop 0] with T hT s _
    exact Inseparable.of_eq (hd T hT s).deriv

/-- *The half-plane of convergence.* Let `f` be locally integrable on `[0, ∞)`, and let its
transform converge at `s₀`.

1. The transform converges at each `s` with `Re s > Re s₀`. For each `δ` in `(0, π/2)` the
convergence is uniform in the sector of the points `s` with `s = s₀` or
`|Arg (s - s₀)| ≤ π/2 - δ`, and `F` is continuous on it. In Lean `Arg 0 = 0`, so the sector contains
`s₀`.
2. `F` is holomorphic in the half-plane `Re s > Re s₀`, and there `F^{(n)}(s)` is the limit of
`∫_0^T (-t)^n e^{-st} f(t) dt` for each `n`. -/
@[book "thm:lopc-abscissa"]
theorem lopc_abscissa (hf : LocallyIntegrableOn f (Ici 0)) (h₀ : HasLaplaceTransform f s₀ F₀) :
    ((∀ s : ℂ, s₀.re < s.re → HasLaplaceTransform f s (laplaceTransform f s)) ∧
      ∀ δ ∈ Ioo 0 (Real.pi / 2),
        TendstoUniformlyOn (fun T s => partialLaplace f s T) (laplaceTransform f) atTop
          {s : ℂ | |(s - s₀).arg| ≤ Real.pi / 2 - δ} ∧
        ContinuousOn (laplaceTransform f) {s : ℂ | |(s - s₀).arg| ≤ Real.pi / 2 - δ}) ∧
    DifferentiableOn ℂ (laplaceTransform f) {s : ℂ | s₀.re < s.re} ∧
      ∀ (n : ℕ) (s : ℂ), s₀.re < s.re →
        Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (-(t : ℂ)) ^ n * Complex.exp (-(s * t)) * f t)
          atTop (𝓝 (iteratedDeriv n (laplaceTransform f) s)) := by
  refine ⟨⟨fun s hs => ?_, fun δ hδ => ?_⟩, ?_, fun n s hs => ?_⟩
  · have h1 : 0 < (s - s₀).re := by
      rw [Complex.sub_re]
      exact sub_pos.2 hs
    refine hasLaplaceTransform_of_re_lt hf h₀ (C := ‖s - s₀‖ / (s - s₀).re)
      (div_nonneg (norm_nonneg _) h1.le) ?_
    rw [div_mul_cancel₀ _ h1.ne']
  · have hsin : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδ.1 (by linarith [hδ.2, Real.pi_pos])
    have h1 : TendstoUniformlyOn (fun T s => partialLaplace f s T) (laplaceTransform f) atTop
        {s : ℂ | |(s - s₀).arg| ≤ Real.pi / 2 - δ} := by
      refine tendstoUniformlyOn_partialLaplace hf h₀ (inv_nonneg.2 hsin.le) fun s hs => ?_
      have h2 : Real.sin δ ≤ Real.cos (s - s₀).arg := by
        rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (s - s₀).arg]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
          (by linarith [hδ.1, Real.pi_pos]) hs
      rw [← Complex.norm_mul_cos_arg (s - s₀), inv_mul_eq_div, le_div_iff₀ hsin]
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    refine ⟨h1, h1.continuousOn (Eventually.frequently ?_)⟩
    filter_upwards [eventually_ge_atTop 0] with T hT s _
    exact (hasDerivAt_partialLaplace hf hT s).continuousAt.continuousWithinAt
  · have h1 := tendstoLocallyUniformlyOn_partialLaplace hf h₀ 0
    simp only [pow_zero, one_mul, iteratedDeriv_zero] at h1
    refine h1.differentiableOn ?_ (isOpen_re_gt s₀.re)
    filter_upwards [eventually_ge_atTop 0] with T hT s _
    exact (hasDerivAt_partialLaplace hf hT s).differentiableAt.differentiableWithinAt
  · refine ((tendstoLocallyUniformlyOn_partialLaplace hf h₀ n).tendsto_at hs).congr fun T => ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    change Complex.exp (-(s * t)) * ((-(t : ℂ)) ^ n * f t) = _
    ring

end Abscissa

/-! ## The theorem of Lerch -/

/-- A continuous function with a limit at infinity is zero on `[0, ∞)` if its integrals with the
functions `e^{-n l t}`, `n ≥ 1`, are zero. -/
theorem eq_zero_of_integral_exp {η : ℝ → ℝ} (hη : Continuous η) {L l : ℝ} (hl : 0 < l)
    (hL : Tendsto η atTop (𝓝 L))
    (h0 : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), Real.exp (-(l * t)) ^ (n + 1) * η t = 0) {t : ℝ}
    (ht : 0 ≤ t) : η t = 0 := by
  -- a bound of `η`
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 < M ∧ ∀ t, 0 ≤ t → |η t| ≤ M := by
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((hL.abs).eventually (gt_mem_nhds (lt_add_one |L|)))
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
      hη.continuousOn
    refine ⟨max M (|L| + 1), lt_max_of_lt_right (by positivity), fun t ht => ?_⟩
    rcases le_total t T with h | h
    · exact (hM t ⟨ht, h⟩).trans (le_max_left _ _)
    · exact (hT t h).le.trans (le_max_right _ _)
  -- the function on `[0, 1]`
  set G : ℝ → ℝ := fun x => if x ≤ 0 then L else η (-Real.log x / l) with hG
  have hGc : ContinuousOn G (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst h
      have h1 : ContinuousWithinAt G (Ioi 0) 0 := by
        have h2 : Tendsto (fun x : ℝ => η (-Real.log x / l)) (𝓝[>] 0) (𝓝 L) :=
          hL.comp ((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const hl)
        have h3 : G 0 = L := ite_eq_left le_rfl
        rw [ContinuousWithinAt, h3]
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (ite_eq_right (not_le.2 hx)).symm
      refine (continuousWithinAt_insert_self.2 h1).mono fun y hy => ?_
      rcases hy.1.eq_or_lt with h4 | h4
      · exact Or.inl h4.symm
      · exact Or.inr h4
    · have h1 : ContinuousAt (fun x : ℝ => η (-Real.log x / l)) x :=
        hη.continuousAt.comp ((Real.continuousAt_log h.ne').neg.div_const l)
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [lt_mem_nhds h] with y hy
      exact (ite_eq_right (not_le.2 hy)).symm
  have hexp01 (t : ℝ) (ht : 0 ≤ t) : Real.exp (-(l * t)) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hl.le ht))⟩
  have hGe (t : ℝ) : G (Real.exp (-(l * t))) = η t := by
    change (if Real.exp (-(l * t)) ≤ 0 then L else _) = _
    rw [ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp, neg_neg,
      mul_div_cancel_left₀ _ hl.ne']
  -- integrals against the weight
  have hi1 : IntegrableOn (fun t : ℝ => Real.exp (-(l * t))) (Ioi 0) := by
    have h1 := exp_neg_integrableOn_Ioi 0 hl
    simpa only [neg_mul] using h1
  have hib {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ t, 0 ≤ t → |g t| ≤ B) :
      IntegrableOn (fun t : ℝ => Real.exp (-(l * t)) * g t) (Ioi 0) := by
    refine Integrable.mono' (hi1.mul_const B)
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hB t (le_of_lt ht)) (Real.exp_pos _).le
  have hpoly (p : Polynomial ℝ) :
      ∫ t in Ioi (0 : ℝ), Real.exp (-(l * t)) * (p.eval (Real.exp (-(l * t))) * η t) = 0 := by
    have h1 (t : ℝ) : Real.exp (-(l * t)) * (p.eval (Real.exp (-(l * t))) * η t) =
        ∑ i ∈ Finset.range (p.natDegree + 1),
          p.coeff i * (Real.exp (-(l * t)) ^ (i + 1) * η t) := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only [h1]
    rw [integral_finsetSum _ fun i _ => ?_]
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [MeasureTheory.integral_const_mul, h0, mul_zero]
    · refine Integrable.const_mul ?_ _
      have h2 := hib (g := fun t => Real.exp (-(l * t)) ^ i * η t) (by fun_prop) (B := M) ?_
      · refine h2.congr (ae_of_all _ fun t => ?_)
        change Real.exp (-(l * t)) * (Real.exp (-(l * t)) ^ i * η t) = _
        ring
      · intro t ht
        rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.exp_pos _).le i)]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (pow_le_one₀ (Real.exp_pos _).le (hexp01 t ht).2)).trans (hM t ht)
  -- the square has the integral zero
  have hsqi := hib (g := fun t => η t * η t) (by fun_prop) (B := M * M) fun t ht => by
    rw [abs_mul]
    exact mul_le_mul (hM t ht) (hM t ht) (abs_nonneg _) hM0.le
  have hI : ∫ t in Ioi (0 : ℝ), Real.exp (-(l * t)) * (η t * η t) = 0 := by
    have hJ : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(l * t)) :=
      integral_nonneg fun t => (Real.exp_pos _).le
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (integral_nonneg fun t => mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _))
    set J := ∫ t in Ioi (0 : ℝ), Real.exp (-(l * t)) with hJdef
    have hδ : 0 < ε / (M * (J + 1)) := by positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 G hGc _ hδ
    have hnear (t : ℝ) (ht : 0 ≤ t) : |p.eval (Real.exp (-(l * t))) - η t| ≤ ε / (M * (J + 1)) := by
      have h1 := hp _ (hexp01 t ht)
      rw [hGe] at h1
      exact h1.le
    have h1 := hib (g := fun t => (η t - p.eval (Real.exp (-(l * t)))) * η t)
      ((hη.sub (p.continuous.comp (by fun_prop))).mul hη) (B := ε / (M * (J + 1)) * M)
      fun t ht => by
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul (hnear t ht) (hM t ht) (abs_nonneg _) hδ.le
    have h2 : ∫ t in Ioi (0 : ℝ), Real.exp (-(l * t)) * (η t * η t) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(l * t)) *
          ((η t - p.eval (Real.exp (-(l * t)))) * η t) := by
      rw [← sub_eq_zero, ← integral_sub hsqi h1]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) (hpoly p)
      change Real.exp (-(l * t)) * (η t * η t) - Real.exp (-(l * t)) *
        ((η t - p.eval (Real.exp (-(l * t)))) * η t) = _
      ring
    rw [h2, zero_add]
    refine (setIntegral_mono_on h1 (hi1.mul_const (ε / (M * (J + 1)) * M)) measurableSet_Ioi
      fun t ht => ?_).trans ?_
    · refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (Real.exp_pos _).le
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (hnear t (le_of_lt ht)) (hM t (le_of_lt ht)) (abs_nonneg _) hδ.le
    · rw [MeasureTheory.integral_mul_const, ← hJdef,
        show J * (ε / (M * (J + 1)) * M) = ε * (J / (J + 1)) by field_simp]
      exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).2 (by linarith))
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)) hsqi).1 hI
  -- so the function is zero
  have hcl : Ioi (0 : ℝ) ⊆ {t | η t = 0} := by
    have h1 : (fun t => η t) =ᵐ[volume.restrict (Ioi 0)] fun _ => 0 := by
      filter_upwards [hae] with t ht
      exact mul_self_eq_zero.1 ((mul_eq_zero.1 ht).resolve_left (Real.exp_pos _).ne')
    exact Measure.eqOn_open_of_ae_eq h1 isOpen_Ioi hη.continuousOn continuousOn_const
  have h2 : closure (Ioi (0 : ℝ)) ⊆ {t | η t = 0} :=
    closure_minimal hcl (isClosed_eq hη continuous_const)
  rw [closure_Ioi] at h2
  exact h2 ht

section Lerch

variable {f : ℝ → ℂ} {s₀ F₀ : ℂ}

theorem locallyIntegrable_indicator_Ici {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0)) :
    LocallyIntegrable ((Ici (0 : ℝ)).indicator f) := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  rw [integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet]
  exact hf.integrableOn_compact_subset inter_subset_left (hK.inter_left isClosed_Ici)

theorem continuousOn_partialLaplace (hf : LocallyIntegrableOn f (Ici 0)) (s : ℂ) :
    ContinuousOn (partialLaplace f s) (Ici 0) := by
  have h1 : Continuous fun T : ℝ => ∫ t in (0 : ℝ)..T,
      (Ici (0 : ℝ)).indicator (fun t : ℝ => Complex.exp (-(s * t)) * f t) t :=
    intervalIntegral.continuous_primitive (fun a b =>
      (intervalIntegrable_iff' (by simp)).2 ((locallyIntegrable_indicator_Ici
        (LocallyIntegrableOn.cexp_mul hf s)).integrableOn_isCompact isCompact_uIcc)) 0
  refine h1.continuousOn.congr fun T hT => ?_
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hT] at ht
  exact (indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht.1)
    fun t : ℝ => Complex.exp (-(s * t)) * f t).symm

theorem exists_norm_partialLaplace_le (hf : LocallyIntegrableOn f (Ici 0))
    (h₀ : HasLaplaceTransform f s₀ F₀) :
    ∃ M, 0 ≤ M ∧ ∀ t, 0 ≤ t → ‖partialLaplace f s₀ t‖ ≤ M := by
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((Tendsto.norm h₀).eventually (gt_mem_nhds (lt_add_one ‖F₀‖)))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    ((continuousOn_partialLaplace hf s₀).mono Icc_subset_Ici_self)
  refine ⟨max M (‖F₀‖ + 1), le_max_of_le_right (by positivity), fun t ht => ?_⟩
  rcases le_total t T with h | h
  · exact (hM t ⟨ht, h⟩).trans (le_max_left _ _)
  · exact (hT t h).le.trans (le_max_right _ _)

/-- The transform with a primitive of `e^{-s₀ t} f(t)`. -/
theorem hasLaplaceTransform_by_parts (hf : LocallyIntegrableOn f (Ici 0))
    (h₀ : HasLaplaceTransform f s₀ F₀) {s : ℂ} (hs : s₀.re < s.re) :
    laplaceTransform f s = (s - s₀) * ∫ t in Ioi (0 : ℝ),
      Complex.exp (-((s - s₀) * t)) * partialLaplace f s₀ t ∧
    IntegrableOn (fun t : ℝ => Complex.exp (-((s - s₀) * t)) * partialLaplace f s₀ t)
      (Ioi 0) := by
  set w := s - s₀ with hw
  have hr : 0 < w.re := by
    rw [hw, Complex.sub_re]
    exact sub_pos.2 hs
  have hg := LocallyIntegrableOn.cexp_mul hf s₀
  have hint (t : ℝ) (ht : 0 ≤ t) := intervalIntegrable_of_locallyIntegrableOn hg le_rfl ht
  have hcont := continuousOn_partialLaplace hf s₀
  obtain ⟨M, -, hM⟩ := exists_norm_partialLaplace_le hf h₀
  have hi : IntegrableOn (fun t : ℝ => Complex.exp (-(w * t)) * partialLaplace f s₀ t)
      (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(w.re * t)) * M) (Ioi 0) := by
      have h2 := exp_neg_integrableOn_Ioi 0 hr
      simp only [neg_mul] at h2
      exact h2.mul_const M
    refine Integrable.mono' h1 (((continuous_cexp_neg_mul w).continuousOn.mul
      (hcont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_cexp_neg_mul_ofReal]
    exact mul_le_mul_of_nonneg_left (hM t (le_of_lt ht)) (Real.exp_pos _).le
  refine ⟨?_, hi⟩
  have h1 : Tendsto (fun T : ℝ => Complex.exp (-(w * T)) * partialLaplace f s₀ T) atTop
      (𝓝 (0 * F₀)) := by
    refine Tendsto.mul ?_ h₀
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [norm_cexp_neg_mul_ofReal]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
  have h2 : Tendsto (partialLaplace f s) atTop (𝓝 (0 * F₀ + w * ∫ t in Ioi (0 : ℝ),
      Complex.exp (-(w * t)) * partialLaplace f s₀ t)) := by
    refine (h1.add ((intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).const_mul w)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    have h3 := integral_cexp_mul_eq hT (hint T hT) w
    refine Eq.trans h3.symm ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [hw]
    ring
  rw [zero_mul, zero_add] at h2
  exact HasLaplaceTransform.eq h2

/-- *Lerch.* Let `f` be locally integrable on `[0, ∞)`, let its transform `F` converge at `s₀`, and
let `l > 0`. If `F(s₀ + n l) = 0` for `n = 1, 2, 3, …`, then `f(t) = 0` for almost every `t ≥ 0`. -/
@[book "thm:lopc-lerch"]
theorem lopc_lerch (hf : LocallyIntegrableOn f (Ici 0)) (h₀ : HasLaplaceTransform f s₀ F₀)
    {l : ℝ} (hl : 0 < l) (h : ∀ n : ℕ, 1 ≤ n → laplaceTransform f (s₀ + n * l) = 0) :
    ∀ᵐ t : ℝ, 0 ≤ t → f t = 0 := by
  set g : ℝ → ℂ := (Ici (0 : ℝ)).indicator fun t : ℝ => Complex.exp (-(s₀ * t)) * f t with hg
  have hgl : LocallyIntegrable g :=
    locallyIntegrable_indicator_Ici (LocallyIntegrableOn.cexp_mul hf s₀)
  set Φ : ℝ → ℂ := fun T => ∫ t in (0 : ℝ)..T, g t with hΦ
  have hΦc : Continuous Φ := intervalIntegral.continuous_primitive (fun a b =>
    (intervalIntegrable_iff' (by simp)).2 (hgl.integrableOn_isCompact isCompact_uIcc)) 0
  have hΦe (T : ℝ) (hT : 0 ≤ T) : Φ T = partialLaplace f s₀ T := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT] at ht
    exact indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht.1) _
  have hΦL : Tendsto Φ atTop (𝓝 F₀) := by
    refine Tendsto.congr' ?_ h₀
    filter_upwards [eventually_ge_atTop 0] with T hT
    exact (hΦe T hT).symm
  have hmom (n : ℕ) : ∫ t in Ioi (0 : ℝ), ((Real.exp (-(l * t)) ^ (n + 1) : ℝ) : ℂ) * Φ t = 0 ∧
      IntegrableOn (fun t : ℝ => ((Real.exp (-(l * t)) ^ (n + 1) : ℝ) : ℂ) * Φ t) (Ioi 0) := by
    have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * l := mul_pos (by positivity) hl
    have h1 := hasLaplaceTransform_by_parts hf h₀ (s := s₀ + ((n + 1 : ℕ) : ℂ) * l) (by
      rw [Complex.add_re, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      linarith)
    rw [h (n + 1) (by lia), add_sub_cancel_left] at h1
    have h2 (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        Complex.exp (-(((n + 1 : ℕ) : ℂ) * l * t)) * partialLaplace f s₀ t =
          ((Real.exp (-(l * t)) ^ (n + 1) : ℝ) : ℂ) * Φ t := by
      rw [hΦe t (le_of_lt ht), ← Real.exp_nat_mul, Complex.ofReal_exp]
      congr 2
      push_cast
      ring
    have h3 : ((n + 1 : ℕ) : ℂ) * (l : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      exact Complex.ofReal_ne_zero.2 hp.ne'
    refine ⟨?_, h1.2.congr_fun h2 measurableSet_Ioi⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi h2]
    exact (mul_eq_zero.1 h1.1.symm).resolve_left h3
  have hre (t : ℝ) (ht : 0 ≤ t) : (Φ t).re = 0 := by
    refine eq_zero_of_integral_exp (η := fun t => (Φ t).re) (Complex.continuous_re.comp hΦc) hl
      ((Complex.continuous_re.tendsto F₀).comp hΦL) (fun n => ?_) ht
    have h1 := (integral_re (hmom n).2).symm
    rw [(hmom n).1] at h1
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) (h1.symm.trans Complex.zero_re)
    exact (Complex.re_ofReal_mul _ _).symm
  have him (t : ℝ) (ht : 0 ≤ t) : (Φ t).im = 0 := by
    refine eq_zero_of_integral_exp (η := fun t => (Φ t).im) (Complex.continuous_im.comp hΦc) hl
      ((Complex.continuous_im.tendsto F₀).comp hΦL) (fun n => ?_) ht
    have h1 := (integral_im (hmom n).2).symm
    rw [(hmom n).1] at h1
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) (h1.symm.trans Complex.zero_im)
    exact (Complex.im_ofReal_mul _ _).symm
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hgl, h0] with t ht ht0 htp
  have htpos : 0 < t := lt_of_le_of_ne htp (Ne.symm ht0)
  have h1 : HasDerivAt Φ 0 t := by
    refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds htpos] with u hu
    exact Complex.ext (hre u hu.le) (him u hu.le)
  have h2 : g t = 0 := (ht 0).unique h1
  rw [hg, indicator_of_mem (show t ∈ Ici (0 : ℝ) from htp)] at h2
  exact (mul_eq_zero.1 h2).resolve_left (Complex.exp_ne_zero _)

end Lerch

theorem HasLaplaceTransform.sub {f g : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    (hg : LocallyIntegrableOn g (Ici 0)) {s F G : ℂ} (h1 : HasLaplaceTransform f s F)
    (h2 : HasLaplaceTransform g s G) : HasLaplaceTransform (fun t => f t - g t) s (F - G) := by
  refine (Tendsto.sub h1 h2).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  refine (intervalIntegral.integral_sub
    (intervalIntegrable_of_locallyIntegrableOn (LocallyIntegrableOn.cexp_mul hf s) le_rfl hT)
    (intervalIntegrable_of_locallyIntegrableOn (LocallyIntegrableOn.cexp_mul hg s) le_rfl
      hT)).symm.trans ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact (mul_sub _ _ _).symm

/-- *A transform determines its function.* Let `f` and `g` be locally integrable on `[0, ∞)`.
Suppose that there is a real `a` such that both transforms converge for real `s > a` and are equal
there. Then `f = g` almost everywhere. If `f` and `g` are also continuous from the right at each
point of `[0, ∞)`, then `f(t) = g(t)` for every `t ≥ 0`. -/
@[book "cor:lopc-unique"]
theorem lopc_unique {f g : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    (hg : LocallyIntegrableOn g (Ici 0)) {a : ℝ}
    (h : ∀ s : ℝ, a < s → ∃ F : ℂ, HasLaplaceTransform f s F ∧ HasLaplaceTransform g s F) :
    (∀ᵐ t : ℝ, 0 ≤ t → f t = g t) ∧
      ((∀ t : ℝ, 0 ≤ t → ContinuousWithinAt f (Ioi t) t ∧ ContinuousWithinAt g (Ioi t) t) →
        ∀ t : ℝ, 0 ≤ t → f t = g t) := by
  have hd (s : ℝ) (hs : a < s) : HasLaplaceTransform (fun t => f t - g t) s 0 := by
    obtain ⟨F, h1, h2⟩ := h s hs
    have h3 := HasLaplaceTransform.sub hf hg h1 h2
    rwa [sub_self] at h3
  have hae : ∀ᵐ t : ℝ, 0 ≤ t → f t = g t := by
    have h1 := lopc_lerch (hf.sub hg) (hd (a + 1) (lt_add_one a)) one_pos fun n _ => by
      have h2 := (hd (a + 1 + n) (by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith)).eq
      push_cast at h2 ⊢
      rw [mul_one]
      exact h2
    filter_upwards [h1] with t ht h0
    exact sub_eq_zero.1 (ht h0)
  refine ⟨hae, fun hc t ht => ?_⟩
  have h1 : ∃ᶠ u in 𝓝[>] t, f u = g u := by
    intro h2
    obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
    have h3 : volume (Ioo t b) = 0 := by
      refine measure_mono_null (fun u hu => ?_) (ae_iff.1 hae)
      exact fun h4 => hb' hu (h4 (ht.trans hu.1.le))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
    exact absurd (sub_pos.2 hb) (not_lt.2 h3)
  have h2 : ∃ᶠ u in 𝓝[>] t, f u - g u ∈ ({0} : Set ℂ) :=
    h1.mono fun u hu => sub_eq_zero.2 hu
  have h3 := isClosed_singleton.mem_of_frequently_of_tendsto h2
    ((hc t ht).1.tendsto.sub (hc t ht).2.tendsto)
  exact sub_eq_zero.1 h3

/-! ## The limits at the two ends -/

theorem integrableOn_cexp_neg_mul_ofReal {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-(s * t))) (Ioi 0) := by
  have h1 := exp_neg_integrableOn_Ioi 0 hs
  simpa only [neg_mul] using h1

theorem integral_exp_neg_mul_Ioi_zero {s : ℝ} (hs : 0 < s) :
    s * ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) = 1 := by
  have h1 := integral_exp_mul_Ioi (a := -s) (neg_neg_of_pos hs) 0
  simp only [neg_mul] at h1
  rw [h1]
  field_simp
  simp

/-- *Limits at the two ends.* Let `f` be locally integrable on `[0, ∞)`, and let `s` be real.

1. If `f(t) → L` as `t → ∞`, then the transform converges absolutely for `s > 0`, and
`s F(s) → L` as `s → 0+`.
2. If the transform converges at some point and `f(t) → A` as `t → 0+`, then `s F(s) → A` as
`s → +∞`. -/
@[book "prop:lopc-limits"]
theorem lopc_limits {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0)) :
    (∀ L : ℂ, Tendsto f atTop (𝓝 L) → (∀ s : ℝ, 0 < s → ConvergesAbsolutely f s) ∧
      Tendsto (fun s : ℝ => (s : ℂ) * laplaceTransform f s) (𝓝[>] 0) (𝓝 L)) ∧
    ∀ s₀ F₀ A : ℂ, HasLaplaceTransform f s₀ F₀ → Tendsto f (𝓝[>] 0) (𝓝 A) →
      Tendsto (fun s : ℝ => (s : ℂ) * laplaceTransform f s) atTop (𝓝 A) := by
  have hconst (L : ℂ) (s : ℝ) (hs : 0 < s) :
      (s : ℂ) * ∫ t in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * t)) * L = L := by
    have h1 := integral_exp_neg_mul_Ioi_zero hs
    have h2 : ∫ t in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * t)) =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      push_cast
      rfl
    rw [MeasureTheory.integral_mul_const, h2, ← mul_assoc, ← Complex.ofReal_mul, h1,
      Complex.ofReal_one, one_mul]
  have hconsti (L : ℂ) (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun t : ℝ => Complex.exp (-((s : ℂ) * t)) * L) (Ioi 0) := by
    have h1 := (integrableOn_cexp_neg_mul_ofReal hs).ofReal (𝕜 := ℂ)
    refine (Integrable.mul_const h1 L).congr (ae_of_all _ fun t => ?_)
    change ((Real.exp (-(s * t)) : ℝ) : ℂ) * L = _
    push_cast
    rfl
  constructor
  · intro L hL
    have hg : LocallyIntegrableOn (fun t => f t - L) (Ici 0) :=
      hf.sub (locallyIntegrableOn_const L)
    have habs (s : ℝ) (hs : 0 < s) :
        IntegrableOn (fun t : ℝ => Complex.exp (-((s : ℂ) * t)) * (f t - L)) (Ioi 0) := by
      obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hL 1 one_pos)
      rw [← Ioc_union_Ioi_eq_Ioi (le_max_right T 0)]
      refine IntegrableOn.union ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        (le_max_right T 0)).1 (intervalIntegrable_of_locallyIntegrableOn
          (LocallyIntegrableOn.cexp_mul hg s) le_rfl (le_max_right T 0))) ?_
      refine Integrable.mono' ((integrableOn_cexp_neg_mul_ofReal hs).mono_set
        (Ioi_subset_Ioi (le_max_right T 0))) ?_ ?_
      · refine AEStronglyMeasurable.mono_set (fun t ht => ?_)
          (LocallyIntegrableOn.cexp_mul hg s).aestronglyMeasurable
        exact (le_max_right T 0).trans (le_of_lt ht)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have h1 := hT t ((le_max_left T 0).trans (le_of_lt ht))
        rw [dist_eq_norm] at h1
        rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.ofReal_re]
        exact mul_le_of_le_one_right (Real.exp_pos _).le h1.le
    have habsf (s : ℝ) (hs : 0 < s) : ConvergesAbsolutely f s := by
      refine ((habs s hs).add (hconsti L s hs)).congr (ae_of_all _ fun t => ?_)
      change Complex.exp (-((s : ℂ) * t)) * (f t - L) + Complex.exp (-((s : ℂ) * t)) * L = _
      ring
    refine ⟨habsf, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hL (ε / 2) hε2)
    set T := max T₁ 0 with hTdef
    have hT0 : 0 ≤ T := le_max_right _ _
    set I := ∫ t in (0 : ℝ)..T, ‖f t - L‖ with hI
    have hgi := intervalIntegrable_of_locallyIntegrableOn hg le_rfl hT0
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hT0 fun t _ => norm_nonneg _
    have hbound (s : ℝ) (hs : 0 < s) : ‖(s : ℂ) * laplaceTransform f s - L‖ ≤ s * I + ε / 2 := by
      have h1 : (s : ℂ) * laplaceTransform f s - L =
          s * ∫ t in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * t)) * (f t - L) := by
        have h2 : ∫ t in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * t)) * (f t - L) =
            (∫ t in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * t)) * f t) -
              ∫ t in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * t)) * L := by
          rw [← integral_sub (habsf s hs) (hconsti L s hs)]
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          exact mul_sub _ _ _
        rw [(habsf s hs).hasLaplaceTransform.eq, h2, mul_sub, hconst L s hs]
      have h3 : ‖∫ t in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * t)) * (f t - L)‖ ≤
          I + (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t))) * (ε / 2) := by
        have h4 := habs s hs
        rw [← Ioc_union_Ioi_eq_Ioi hT0] at h4
        have h5 : ∫ t in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * t)) * (f t - L) =
            (∫ t in Ioc 0 T, Complex.exp (-((s : ℂ) * t)) * (f t - L)) +
              ∫ t in Ioi T, Complex.exp (-((s : ℂ) * t)) * (f t - L) := by
          rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h4.left_of_union
            h4.right_of_union, Ioc_union_Ioi_eq_Ioi hT0]
        rw [h5]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [hI, intervalIntegral.integral_of_le hT0]
          refine norm_integral_le_of_norm_le
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT0).1 hgi).norm ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.ofReal_re]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs.le ht.1.le)))
        · rw [← MeasureTheory.integral_mul_const]
          have h6 : IntegrableOn (fun t : ℝ => Real.exp (-(s * t)) * (ε / 2)) (Ioi 0) :=
            (integrableOn_cexp_neg_mul_ofReal hs).mul_const (ε / 2)
          refine (norm_integral_le_of_norm_le (h6.mono_set (Ioi_subset_Ioi hT0)) ?_).trans
            (setIntegral_mono_set h6 (ae_of_all _ fun t => by positivity)
              (Ioi_subset_Ioi hT0).eventuallySubset)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have h7 := hT₁ t ((le_max_left T₁ 0).trans (le_of_lt ht))
          rw [dist_eq_norm] at h7
          rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.ofReal_re]
          exact mul_le_mul_of_nonneg_left h7.le (Real.exp_pos _).le
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      refine (mul_le_mul_of_nonneg_left h3 hs.le).trans_eq ?_
      rw [mul_add, ← mul_assoc, integral_exp_neg_mul_Ioi_zero hs, one_mul]
    have hδ : 0 < ε / 2 / (I + 1) := div_pos hε2 (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    rw [dist_eq_norm]
    refine (hbound s hs.1).trans_lt ?_
    have h1 : s * (I + 1) < ε / 2 := (lt_div_iff₀ (by linarith)).1 hs.2
    nlinarith [hs.1]
  · intro s₀ F₀ A h₀ hA
    set σ : ℝ := |s₀.re| + 1 with hσ
    have hσ0 : 0 < σ := by positivity
    have hreal (s : ℝ) (hs : σ ≤ s) : HasLaplaceTransform f s (laplaceTransform f s) := by
      refine (lopc_abscissa hf h₀).1.1 s ?_
      rw [Complex.ofReal_re]
      exact ((le_abs_self _).trans_lt (lt_add_one _)).trans_le hs
    set g : ℝ → ℂ := fun t => f t - A with hgdef
    have hg : LocallyIntegrableOn g (Ici 0) := hf.sub (locallyIntegrableOn_const A)
    have hgs (s : ℝ) (hs : σ ≤ s) : HasLaplaceTransform g s (laplaceTransform f s -
        ∫ t in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * t)) * A) :=
      HasLaplaceTransform.sub hf (locallyIntegrableOn_const A) (hreal s hs)
        (ConvergesAbsolutely.hasLaplaceTransform (f := fun _ => A)
          (hconsti A s (hσ0.trans_le hs)))
    obtain ⟨M, hM0, hM⟩ := exists_norm_partialLaplace_le hg (hgs σ le_rfl)
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨δ, hδ, hδA⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (Metric.tendsto_nhds.1 hA _ hε2)
    have hδ0 : 0 < δ := hδ
    have hbound (s : ℝ) (hs : σ ≤ s) : ‖(s : ℂ) * laplaceTransform f s - A‖ ≤
        ε / 2 + s * ((1 + 1) * (Real.exp (-((s - σ) * δ)) * (M + M))) := by
      have hs0 : 0 < s := hσ0.trans_le hs
      have h1 : (s : ℂ) * laplaceTransform f s - A = s * (laplaceTransform f s -
          ∫ t in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * t)) * A) := by
        rw [mul_sub, hconst A s hs0]
      have h2 : ‖partialLaplace g s δ‖ ≤
          (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t))) * (ε / 2) := by
        rw [← MeasureTheory.integral_mul_const, partialLaplace,
          intervalIntegral.integral_of_le hδ0.le]
        have h6 : IntegrableOn (fun t : ℝ => Real.exp (-(s * t)) * (ε / 2)) (Ioi 0) :=
          (integrableOn_cexp_neg_mul_ofReal hs0).mul_const (ε / 2)
        refine (norm_integral_le_of_norm_le (h6.mono_set Ioc_subset_Ioi_self) ?_).trans
          (setIntegral_mono_set h6 (ae_of_all _ fun t => by positivity)
            Ioc_subset_Ioi_self.eventuallySubset)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have h7 : dist (f t) A < ε / 2 := hδA ht
        rw [dist_eq_norm] at h7
        rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.ofReal_re]
        exact mul_le_mul_of_nonneg_left h7.le (Real.exp_pos _).le
      have h3 (T : ℝ) (hT : δ ≤ T) : ‖partialLaplace g s T - partialLaplace g s δ‖ ≤
          (1 + 1) * (Real.exp (-((s - σ) * δ)) * (M + M)) := by
        have h4 : partialLaplace g s T - partialLaplace g s δ =
            ∫ t in δ..T, Complex.exp (-(((s - σ : ℝ) : ℂ) * t)) *
              (Complex.exp (-((σ : ℂ) * t)) * g t) := by
          rw [partialLaplace_sub hg s hδ0.le (hδ0.le.trans hT)]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [← mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        rw [h4]
        have hre : ((s - σ : ℝ) : ℂ).re = s - σ := Complex.ofReal_re _
        have h5 := norm_integral_cexp_mul_le_exp (w := ((s - σ : ℝ) : ℂ)) (C := 1) hT
          (intervalIntegrable_of_locallyIntegrableOn (LocallyIntegrableOn.cexp_mul hg σ) hδ0.le
            (hδ0.le.trans hT)) (add_nonneg hM0 hM0) (fun t ht => ?_) zero_le_one
          (by rw [hre]; exact sub_nonneg.2 hs)
          (by rw [hre, one_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hs)])
        · rwa [hre] at h5
        · rw [← partialLaplace_sub hg σ hδ0.le (hδ0.le.trans ht.1)]
          exact (norm_sub_le _ _).trans
            (add_le_add (hM t (hδ0.le.trans ht.1)) (hM δ hδ0.le))
      have h8 : ‖laplaceTransform f s - ∫ t in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * t)) * A‖ ≤
          (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t))) * (ε / 2) +
            (1 + 1) * (Real.exp (-((s - σ) * δ)) * (M + M)) := by
        refine le_of_tendsto (Tendsto.norm (hgs s hs)) ?_
        filter_upwards [eventually_ge_atTop δ] with T hT
        have h9 := norm_add_le (partialLaplace g s δ) (partialLaplace g s T - partialLaplace g s δ)
        rw [add_sub_cancel] at h9
        exact h9.trans (add_le_add h2 (h3 T hT))
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      refine (mul_le_mul_of_nonneg_left h8 hs0.le).trans_eq ?_
      rw [mul_add, ← mul_assoc, integral_exp_neg_mul_Ioi_zero hs0, one_mul]
    have hlim : Tendsto (fun s : ℝ => s * ((1 + 1) * (Real.exp (-((s - σ) * δ)) * (M + M)))) atTop
        (𝓝 0) := by
      have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        ((tendsto_id (α := ℝ)).atTop_mul_const hδ0)).const_mul
          (2 * Real.exp (σ * δ) * (M + M) / δ)
      rw [mul_zero] at h1
      refine h1.congr fun s => ?_
      change 2 * Real.exp (σ * δ) * (M + M) / δ * ((s * δ) ^ 1 * Real.exp (-(s * δ))) = _
      have h2 : Real.exp (-((s - σ) * δ)) = Real.exp (σ * δ) * Real.exp (-(s * δ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h2]
      field_simp
      ring
    filter_upwards [hlim.eventually (gt_mem_nhds hε2), eventually_ge_atTop σ] with s h1 h2
    rw [dist_eq_norm]
    exact (hbound s h2).trans_lt (by linarith)

end Math3.N23
