/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch01Digamma
import Math3.N23.Ch07Sums
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.Convex

/-!
# N23 Chapter 7: Euler's integral and the continuation of the hypergeometric function

Euler's integral, the continuation of `F(a, b; c; z)` to the plane without the half-line `[1, ∞)`,
its holomorphy in the parameters, and the contiguous relations.

The continuation `hygfCut` is given by an explicit formula: two relations between neighboring
parameters reduce every case to Euler's integral.
-/

namespace Math3.N23

open Finset Filter Topology MeasureTheory
open scoped Nat Interval

/-- The rising factorial `(x)_n` as a complex number. -/
local notation "⟪" x "⟫_" n:max => Polynomial.eval x (ascPochhammer ℂ n)

/-! ## The plane without the half-line -/

/-- The set `ℂ ∖ [1, ∞)`. -/
def cutPlane : Set ℂ := {z | ∀ x : ℝ, 1 ≤ x → z ≠ x}

theorem mem_cutPlane_iff {z : ℂ} : z ∈ cutPlane ↔ 1 - z ∈ Complex.slitPlane := by
  rw [← not_iff_not, Complex.mem_slitPlane_iff_not_le_zero, not_not]
  constructor
  · intro h
    simp only [cutPlane, Set.mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨x, hx, rfl⟩ := h
    rw [Complex.le_def]
    simp
    linarith
  · intro h hz
    rw [Complex.le_def] at h
    have h1 : z.im = 0 := by simpa using h.2
    have h2 : 1 ≤ z.re := by simpa using h.1
    exact hz z.re h2 (Complex.ext (by simp) (by simpa using h1))

theorem isOpen_cutPlane : IsOpen cutPlane := by
  rw [show cutPlane = (fun z : ℂ => 1 - z) ⁻¹' Complex.slitPlane from
    Set.ext fun z => mem_cutPlane_iff]
  exact Complex.isOpen_slitPlane.preimage (by fun_prop)

theorem mem_cutPlane_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : z ∈ cutPlane := by
  rintro x hx rfl
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hz
  linarith

theorem zero_mem_cutPlane : (0 : ℂ) ∈ cutPlane := mem_cutPlane_of_norm_lt_one (by simp)

theorem one_sub_mul_mem_slitPlane {z : ℂ} (hz : z ∈ cutPlane) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    1 - z * t ∈ Complex.slitPlane := by
  have h2 := Complex.starConvex_one_slitPlane (mem_cutPlane_iff.1 hz) (by linarith : 0 ≤ 1 - t) h0
    (by ring)
  convert h2 using 1
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  ring

theorem isPreconnected_cutPlane : IsPreconnected cutPlane := by
  have h : StarConvex ℝ 0 cutPlane := by
    intro z hz s t _ ht hst
    rw [mem_cutPlane_iff, smul_zero, zero_add, Complex.real_smul, mul_comm]
    exact one_sub_mul_mem_slitPlane hz ht (by linarith)
  exact (h.isPathConnected zero_mem_cutPlane).isConnected.isPreconnected

/-- Two holomorphic functions on `ℂ ∖ [1, ∞)` that agree for `|z| < 1` are equal. -/
theorem eqOn_cutPlane {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f cutPlane)
    (hg : DifferentiableOn ℂ g cutPlane) (h : ∀ z : ℂ, ‖z‖ < 1 → f z = g z) :
    Set.EqOn f g cutPlane := by
  refine (hf.analyticOnNhd isOpen_cutPlane).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd isOpen_cutPlane) isPreconnected_cutPlane zero_mem_cutPlane ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  exact h z (by simpa using hz)

/-! ## Euler's integral -/

/-- The function `E(z)` of Euler's integral. -/
noncomputable def eulerIntegral (a b c z : ℂ) : ℂ :=
  Complex.Gamma c / (Complex.Gamma b * Complex.Gamma (c - b)) *
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - b - 1) * (1 - z * t) ^ (-a)

theorem integrableOn_beta {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ => t ^ (p - 1) * (1 - t) ^ (q - 1)) (Set.Ioo 0 1) := by
  have h := (Complex.betaIntegral_convergent (u := p) (v := q) (by simpa using hp)
    (by simpa using hq)).norm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioo
  have h1 : ‖(1 - t : ℂ) ^ ((q : ℂ) - 1)‖ = (1 - t) ^ (q - 1) := by
    have h2 := Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.2 ht.2) ((q : ℂ) - 1)
    rwa [Complex.ofReal_sub, Complex.ofReal_one, Complex.sub_re, Complex.ofReal_re,
      Complex.one_re] at h2
  change ‖(t : ℂ) ^ ((p : ℂ) - 1) * (1 - t : ℂ) ^ ((q : ℂ) - 1)‖ = _
  rw [norm_mul, h1, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.ofReal_re,
    Complex.one_re]

/-- The integrand of Euler's integral, extended by `0` to `t ≥ 1`. -/
noncomputable def eulerFun (a b c z : ℂ) : ℝ → ℂ :=
  (Set.Iio (1 : ℝ)).indicator fun t =>
    (t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - b - 1) * (1 - z * t) ^ (-a)

theorem integral_eulerFun (a b c z : ℂ) :
    ∫ t in Set.Ioi (0 : ℝ), eulerFun a b c z t =
      ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - b - 1) * (1 - z * t) ^ (-a) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← Set.Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
  rfl

theorem one_sub_ofReal_mem_slitPlane {t : ℝ} (ht : t < 1) : (1 - t : ℂ) ∈ Complex.slitPlane := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
  exact Complex.ofReal_mem_slitPlane.2 (sub_pos.2 ht)

/-- Euler's integral is holomorphic in all parameters and in `z` together. -/
theorem differentiableOn_eulerIntegral {W : Set ℂ} (hW : IsOpen W) {a b c z : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a W) (hb : DifferentiableOn ℂ b W) (hc : DifferentiableOn ℂ c W)
    (hz : DifferentiableOn ℂ z W) (hb0 : ∀ s ∈ W, 0 < (b s).re)
    (hcb : ∀ s ∈ W, 0 < (c s - b s).re) (hz1 : ∀ s ∈ W, z s ∈ cutPlane) :
    DifferentiableOn ℂ (fun s => eulerIntegral (a s) (b s) (c s) (z s)) W := by
  have hG {u : ℂ} (hu : 0 < u.re) : ∀ m : ℕ, u ≠ -m := by
    rintro m rfl
    rw [Complex.neg_re, Complex.natCast_re] at hu
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have hc0 (s : ℂ) (hs : s ∈ W) : 0 < (c s).re := by
    have h1 := hb0 s hs
    have h2 := hcb s hs
    rw [Complex.sub_re] at h2
    linarith
  refine DifferentiableOn.mul (fun s hs => ?_) ?_
  · have h1 := (Complex.differentiableAt_Gamma _ (hG (hc0 s hs))).comp_differentiableWithinAt s
      (hc s hs)
    have h2 := (Complex.differentiableAt_Gamma _ (hG (hb0 s hs))).comp_differentiableWithinAt s
      (hb s hs)
    have h3 := (Complex.differentiableAt_Gamma _ (hG (hcb s hs))).comp_differentiableWithinAt s
      ((hc s hs).sub (hb s hs))
    exact h1.div (h2.mul h3) (mul_ne_zero (Complex.Gamma_ne_zero (hG (hb0 s hs)))
      (Complex.Gamma_ne_zero (hG (hcb s hs))))
  · have hslit (s : ℂ) (hs : s ∈ W) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
        1 - z s * t ∈ Complex.slitPlane := one_sub_mul_mem_slitPlane (hz1 s hs) h0 h1
    have h := (gmfn_parameter hW (f := fun t s => eulerFun (a s) (b s) (c s) (z s) t)
      ?_ ?_ ?_).1
    · refine h.congr fun s _ => ?_
      exact (integral_eulerFun _ _ _ _).symm
    · intro s hs
      refine (aestronglyMeasurable_indicator_iff measurableSet_Iio).2 ?_
      rw [Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]
      refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioo
      refine ContinuousAt.continuousWithinAt (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_)
      · exact ContinuousAt.cpow (by fun_prop) continuousAt_const
          (Complex.ofReal_mem_slitPlane.2 ht.1)
      · exact ContinuousAt.cpow (by fun_prop) continuousAt_const (one_sub_ofReal_mem_slitPlane ht.2)
      · exact ContinuousAt.cpow (by fun_prop) continuousAt_const (hslit s hs t ht.1.le ht.2.le)
    · intro t ht
      have ht0 : (0 : ℝ) < t := ht
      by_cases h1 : t < 1
      · have h2 : (fun s => eulerFun (a s) (b s) (c s) (z s) t) = fun s =>
            (t : ℂ) ^ (b s - 1) * (1 - t : ℂ) ^ (c s - b s - 1) * (1 - z s * t) ^ (-a s) :=
          funext fun s => Set.indicator_of_mem (Set.mem_Iio.2 h1) _
        rw [h2]
        refine DifferentiableOn.mul (DifferentiableOn.mul ?_ ?_) ?_
        · exact (hb.sub_const 1).const_cpow (Or.inl (by exact_mod_cast ht0.ne'))
        · refine ((hc.sub hb).sub_const 1).const_cpow (Or.inl ?_)
          exact Complex.slitPlane_ne_zero (one_sub_ofReal_mem_slitPlane h1)
        · exact ((hz.mul_const (t : ℂ)).const_sub 1).cpow ha.neg fun s hs =>
            hslit s hs t ht0.le h1.le
      · have h2 : (fun s => eulerFun (a s) (b s) (c s) (z s) t) = fun _ => 0 :=
          funext fun s => Set.indicator_of_notMem (by simpa using h1) _
        rw [h2]
        exact differentiableOn_const 0
    · intro K hKW hK
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ => 0, integrableOn_zero, fun t _ s hs => (Set.notMem_empty s hs).elim⟩
      have hbc : ContinuousOn (fun s => (b s).re) K :=
        Complex.continuous_re.comp_continuousOn (hb.continuousOn.mono hKW)
      have hcc : ContinuousOn (fun s => (c s - b s).re) K :=
        Complex.continuous_re.comp_continuousOn ((hc.continuousOn.sub hb.continuousOn).mono hKW)
      obtain ⟨s1, hs1, hm1⟩ := hK.exists_isMinOn hne hbc
      obtain ⟨s2, hs2, hm2⟩ := hK.exists_isMinOn hne hcc
      have hcont : ContinuousOn (fun x : ℂ × ℝ => (1 - z x.1 * (x.2 : ℂ)) ^ (-a x.1))
          (K ×ˢ Set.Icc (0 : ℝ) 1) := by
        refine ContinuousOn.cpow ?_ ?_ ?_
        · refine continuousOn_const.sub (ContinuousOn.mul ?_ (by fun_prop))
          exact (hz.continuousOn.mono hKW).comp continuousOn_fst fun x hx => hx.1
        · have h1 : ContinuousOn (fun x : ℂ × ℝ => a x.1) (K ×ˢ Set.Icc (0 : ℝ) 1) :=
            (ha.continuousOn.mono hKW).comp continuousOn_fst fun x hx => hx.1
          exact h1.neg
        · exact fun x hx => hslit x.1 (hKW hx.1) x.2 hx.2.1 hx.2.2
      obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hcont
      refine ⟨(Set.Iio (1 : ℝ)).indicator fun t =>
        t ^ ((b s1).re - 1) * (1 - t) ^ ((c s2 - b s2).re - 1) * C, ?_, ?_⟩
      · have h1 := (integrableOn_beta (hb0 s1 (hKW hs1)) (hcb s2 (hKW hs2))).mul_const C
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
          Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]
        exact h1
      · intro t ht s hs
        have ht0 : (0 : ℝ) < t := ht
        by_cases h1 : t < 1
        · rw [eulerFun, Set.indicator_of_mem (Set.mem_Iio.2 h1),
            Set.indicator_of_mem (Set.mem_Iio.2 h1), norm_mul, norm_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_one, ← Complex.ofReal_sub,
            Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.2 h1), Complex.ofReal_one]
          have h3 : 0 < 1 - t := sub_pos.2 h1
          refine mul_le_mul (mul_le_mul ?_ ?_ (Real.rpow_nonneg h3.le _)
            (Real.rpow_nonneg ht0.le _)) (hC (s, t) ⟨hs, ht0.le, h1.le⟩) (norm_nonneg _)
            (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg h3.le _))
          · refine Real.rpow_le_rpow_of_exponent_ge ht0 h1.le ?_
            rw [Complex.sub_re, Complex.one_re]
            exact sub_le_sub_right (hm1 hs) 1
          · refine Real.rpow_le_rpow_of_exponent_ge h3 (by linarith) ?_
            rw [Complex.sub_re (c s - b s), Complex.one_re]
            exact sub_le_sub_right (hm2 hs) 1
        · rw [eulerFun, Set.indicator_of_notMem (by simpa using h1),
            Set.indicator_of_notMem (by simpa using h1), norm_zero]

/-- The binomial series `(1 - x)^(-a) = ∑ (a)_n / n! x^n` for `|x| < 1`. -/
theorem hasSum_one_sub_cpow_neg (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => ⟪a⟫_n / n ! * x ^ n) ((1 - x) ^ (-a)) := by
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a).hasSum (y := x)
    (by simpa [← ofReal_norm] using hx)
  rw [zero_add, one_div, ← Complex.cpow_neg] at h
  refine h.congr_fun fun n => ?_
  have h1 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul, Ring.multichoose_eq] at h2
  rw [← h2, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  field_simp

theorem hasSum_hygfCoeff (a b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => hygfCoeff a b c n * z ^ n) (hypergeometric a b c z) :=
  hasSum_hypergeometric hc hz

theorem eulerIntegral_eq_hypergeometric (a : ℂ) {b c z : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hz : ‖z‖ < 1) : eulerIntegral a b c z = hypergeometric a b c z := by
  have hG {u : ℂ} (hu : 0 < u.re) : ∀ m : ℕ, u ≠ -m := by
    rintro m rfl
    rw [Complex.neg_re, Complex.natCast_re] at hu
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have hc0 : 0 < c.re := by
    rw [Complex.sub_re] at hcb
    linarith
  set h : ℝ → ℂ := fun t => (t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - b - 1) with hh
  have hint : IntervalIntegrable h volume 0 1 := Complex.betaIntegral_convergent hb hcb
  have hae : AEStronglyMeasurable h (volume.restrict (Ι (0 : ℝ) 1)) :=
    (intervalIntegrable_iff.1 hint).aestronglyMeasurable
  have hsum : Summable fun n : ℕ => ‖⟪a⟫_n / n ! * z ^ n‖ :=
    (hasSum_one_sub_cpow_neg a hz).summable.norm
  have h1 : HasSum (fun n : ℕ => ∫ t in (0 : ℝ)..1, h t * (⟪a⟫_n / n ! * (z * t) ^ n))
      (∫ t in (0 : ℝ)..1, h t * (1 - z * t) ^ (-a)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n t => ‖h t‖ * ‖⟪a⟫_n / n ! * z ^ n‖) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
    · exact hae.mul (by fun_prop : Continuous fun t : ℝ =>
        ⟪a⟫_n / n ! * (z * t) ^ n).aestronglyMeasurable
    · refine Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul, norm_mul (⟪a⟫_n / (n ! : ℂ)), norm_mul (⟪a⟫_n / (n ! : ℂ)), mul_pow,
        norm_mul (z ^ n)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        (norm_nonneg _)
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact pow_le_one₀ ht.1.le ht.2
    · exact Eventually.of_forall fun t _ => hsum.mul_left _
    · simp only [tsum_mul_left]
      exact hint.norm.mul_const _
    · refine Eventually.of_forall fun t ht => HasSum.mul_left _ ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      refine hasSum_one_sub_cpow_neg a ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) ht.2).trans_lt hz
  have h2 (n : ℕ) : ∫ t in (0 : ℝ)..1, h t * (⟪a⟫_n / n ! * (z * t) ^ n) =
      ⟪a⟫_n / n ! * z ^ n * Complex.betaIntegral (b + n) (c - b) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    rw [hh, show b + n - 1 = b - 1 + n by ring, Complex.cpow_add _ _ ht0, Complex.cpow_natCast,
      mul_pow]
    ring
  have h3 := h1.mul_left (Complex.Gamma c / (Complex.Gamma b * Complex.Gamma (c - b)))
  refine h3.unique ((hasSum_hygfCoeff a b (hG hc0) hz).congr_fun fun n => ?_)
  have hbn : 0 < (b + n).re := by
    rw [Complex.add_re, Complex.natCast_re]
    positivity
  have hcn : 0 < (c + n).re := by
    rw [Complex.add_re, Complex.natCast_re]
    positivity
  have h4 := Complex.Gamma_mul_Gamma_eq_betaIntegral hbn hcb
  rw [show b + n + (c - b) = c + n by ring] at h4
  have h5 := Complex.Gamma_ne_zero (hG hb)
  have h6 := Complex.Gamma_ne_zero (hG hcb)
  have h7 := Complex.Gamma_ne_zero (hG hc0)
  have h8 := Complex.Gamma_ne_zero (hG hcn)
  have h9 : Complex.betaIntegral (b + n) (c - b) =
      Complex.Gamma (b + n) * Complex.Gamma (c - b) / Complex.Gamma (c + n) := by
    rw [h4]
    field_simp
  have h10 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [h2, h9, hygfCoeff, ← Complex.Gamma_add_nat_div_Gamma_eq b (hG hb),
    ← Complex.Gamma_add_nat_div_Gamma_eq c (hG hc0)]
  field_simp

/-- *Euler's integral.* Let `Re c > Re b > 0` and `a ∈ ℂ`. The function
`E(z) = Γ(c) / (Γ(b) Γ(c - b)) ∫_0^1 t^(b-1) (1 - t)^(c-b-1) (1 - z t)^(-a) dt`
is holomorphic on `ℂ ∖ [1, ∞)`, and `E(z) = F(a, b; c; z)` for `|z| < 1`. -/
@[book "thm:hygf-euler-integral"]
theorem hygf_euler_integral (a : ℂ) {b c : ℂ} (hb : 0 < b.re) (hcb : b.re < c.re) :
    DifferentiableOn ℂ (fun z => Complex.Gamma c / (Complex.Gamma b * Complex.Gamma (c - b)) *
      ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - b - 1) * (1 - z * t) ^ (-a))
      {z | ∀ x : ℝ, 1 ≤ x → z ≠ x} ∧
    ∀ z : ℂ, ‖z‖ < 1 → Complex.Gamma c / (Complex.Gamma b * Complex.Gamma (c - b)) *
      ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - b - 1) * (1 - z * t) ^ (-a) =
        hypergeometric a b c z := by
  have h : 0 < (c - b).re := by
    rw [Complex.sub_re]
    linarith
  exact ⟨differentiableOn_eulerIntegral isOpen_cutPlane (differentiableOn_const a)
    (differentiableOn_const b) (differentiableOn_const c) differentiableOn_id (fun _ _ => hb)
    (fun _ _ => h) fun _ hz => hz, fun z hz => eulerIntegral_eq_hypergeometric a hb h hz⟩

/-! ## Relations between neighboring parameters -/

/-- The coefficients of `z f(z)`. -/
def shiftCoeff (d : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => d n

theorem hasSum_shiftCoeff {d : ℕ → ℂ} {z S : ℂ} (h : HasSum (fun n => d n * z ^ n) S) :
    HasSum (fun n => shiftCoeff d n * z ^ n) (z * S) := by
  have h1 : HasSum (fun n => (fun n => shiftCoeff d n * z ^ n) (n + 1)) (z * S) := by
    refine (h.mul_left z).congr_fun fun n => ?_
    simp only [shiftCoeff]
    ring
  simpa [shiftCoeff] using (hasSum_nat_add_iff (f := fun n => shiftCoeff d n * z ^ n) 1).1 h1

theorem add_one_ne_neg {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) : ∀ k : ℕ, c + 1 ≠ -k := fun k hk =>
  hc (k + 1) (by
    push_cast
    linear_combination hk)

theorem add_two_ne_neg {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) : ∀ k : ℕ, c + 2 ≠ -k := fun k hk =>
  hc (k + 2) (by
    push_cast
    linear_combination hk)

/-- The facts on `c` that the coefficient identities need. -/
theorem poch_two_step {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    ⟪c⟫_(n + 1) * (c + 1 + n) = c * (c + 1) * ⟪c + 2⟫_n ∧
      ⟪c + 1⟫_(n + 1) = (c + 1) * ⟪c + 2⟫_n ∧ ⟪c + 2⟫_n ≠ 0 := by
  have h1 : ⟪c + 1⟫_(n + 1) = (c + 1) * ⟪c + 2⟫_n := by
    rw [poch_succ_left, show c + 1 + 1 = c + 2 by ring]
  refine ⟨?_, h1, poch_ne_zero' (add_two_ne_neg hc) n⟩
  rw [poch_succ_left, mul_assoc, ← poch_succ, h1]
  ring

theorem hygf_raise_c (a b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (hz : ‖z‖ < 1) :
    hypergeometric a b c z = hypergeometric a b (c + 1) z +
      a * b / (c * (c + 1)) * z * hypergeometric (a + 1) (b + 1) (c + 2) z := by
  have h1 := hasSum_hygfCoeff a b hc hz
  have h2 := hasSum_hygfCoeff a b (add_one_ne_neg hc) hz
  have h3 := (hasSum_shiftCoeff (hasSum_hygfCoeff (a + 1) (b + 1) (add_two_ne_neg hc) hz)).mul_left
    (a * b / (c * (c + 1)))
  rw [mul_assoc]
  refine h1.unique ((h2.add h3).congr_fun fun n => ?_)
  rcases n with _ | n
  · simp [shiftCoeff, hygfCoeff_zero]
  · obtain ⟨g1, g2, g3⟩ := poch_two_step hc n
    have g4 : c ≠ 0 := by simpa using hc 0
    have g5 : c + 1 ≠ 0 := by simpa using add_one_ne_neg hc 0
    have g6 : c + 1 + n ≠ 0 := add_natCast_ne_zero_of_forall (add_one_ne_neg hc) n
    have g7 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have g8 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have g9 : ⟪c⟫_(n + 1) = c * (c + 1) * ⟪c + 2⟫_n / (c + 1 + n) := by
      rw [eq_div_iff g6, g1]
    simp only [shiftCoeff, hygfCoeff]
    rw [g9, g2, poch_succ_left n a, poch_succ_left n b, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem hygf_raise_b (a b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (hz : ‖z‖ < 1) :
    hypergeometric a b c z = hypergeometric a (b + 1) (c + 1) z -
      a * (c - b) / (c * (c + 1)) * z * hypergeometric (a + 1) (b + 1) (c + 2) z := by
  have h1 := hasSum_hygfCoeff a b hc hz
  have h2 := hasSum_hygfCoeff a (b + 1) (add_one_ne_neg hc) hz
  have h3 := (hasSum_shiftCoeff (hasSum_hygfCoeff (a + 1) (b + 1) (add_two_ne_neg hc) hz)).mul_left
    (a * (c - b) / (c * (c + 1)))
  rw [mul_assoc]
  refine h1.unique ((h2.sub h3).congr_fun fun n => ?_)
  rcases n with _ | n
  · simp [shiftCoeff, hygfCoeff_zero]
  · obtain ⟨g1, g2, g3⟩ := poch_two_step hc n
    have g4 : c ≠ 0 := by simpa using hc 0
    have g5 : c + 1 ≠ 0 := by simpa using add_one_ne_neg hc 0
    have g6 : c + 1 + n ≠ 0 := add_natCast_ne_zero_of_forall (add_one_ne_neg hc) n
    have g7 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have g8 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have g9 : ⟪c⟫_(n + 1) = c * (c + 1) * ⟪c + 2⟫_n / (c + 1 + n) := by
      rw [eq_div_iff g6, g1]
    simp only [shiftCoeff, hygfCoeff]
    rw [g9, g2, poch_succ_left n a, poch_succ_left n b, poch_succ n (b + 1), Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-! ## The continuation -/

/-- The first step: `n` applications of the relation that raises `c`. -/
noncomputable def raiseC : ℕ → ℂ → ℂ → ℂ → ℂ → ℂ
  | 0, a, b, c, z => eulerIntegral a b c z
  | n + 1, a, b, c, z => raiseC n a b (c + 1) z +
      a * b / (c * (c + 1)) * z * raiseC n (a + 1) (b + 1) (c + 2) z

/-- The second step: `m` applications of the relation that raises `b`. -/
noncomputable def raiseB (n : ℕ) : ℕ → ℂ → ℂ → ℂ → ℂ → ℂ
  | 0, a, b, c, z => raiseC n a b c z
  | m + 1, a, b, c, z => raiseB n m a (b + 1) (c + 1) z -
      a * (c - b) / (c * (c + 1)) * z * raiseB n m (a + 1) (b + 1) (c + 2) z

theorem raiseC_eq (n : ℕ) : ∀ {a b c z : ℂ}, (∀ k : ℕ, c ≠ -k) → 0 < b.re → -(n : ℝ) < (c - b).re →
    ‖z‖ < 1 → raiseC n a b c z = hypergeometric a b c z := by
  induction n with
  | zero =>
    intro a b c z _ hb hcb hz
    exact eulerIntegral_eq_hypergeometric a hb (by simpa using hcb) hz
  | succ n ih =>
    intro a b c z hc hb hcb hz
    push_cast at hcb
    rw [Complex.sub_re] at hcb
    rw [raiseC, hygf_raise_c a b hc hz, ih (add_one_ne_neg hc) hb _ hz,
      ih (add_two_ne_neg hc) _ _ hz]
    · rw [Complex.add_re, Complex.one_re]
      linarith
    · rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.one_re, Complex.re_ofNat]
      linarith
    · rw [Complex.sub_re, Complex.add_re, Complex.one_re]
      linarith

theorem raiseB_eq (n m : ℕ) : ∀ {a b c z : ℂ}, (∀ k : ℕ, c ≠ -k) → -(m : ℝ) < b.re →
    -(n : ℝ) < (c - b).re → ‖z‖ < 1 → raiseB n m a b c z = hypergeometric a b c z := by
  induction m with
  | zero =>
    intro a b c z hc hb hcb hz
    exact raiseC_eq n hc (by simpa using hb) hcb hz
  | succ m ih =>
    intro a b c z hc hb hcb hz
    push_cast at hb
    have hb' : -(m : ℝ) < (b + 1).re := by
      rw [Complex.add_re, Complex.one_re]
      linarith
    rw [Complex.sub_re] at hcb
    rw [raiseB, hygf_raise_b a b hc hz, ih (add_one_ne_neg hc) hb' _ hz,
      ih (add_two_ne_neg hc) hb' _ hz]
    · rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.one_re, Complex.re_ofNat]
      linarith
    · rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.one_re]
      linarith

section Holomorphy

variable {W : Set ℂ}

theorem differentiableOn_raiseC (hW : IsOpen W) (n : ℕ) : ∀ {a b c z : ℂ → ℂ},
    DifferentiableOn ℂ a W → DifferentiableOn ℂ b W → DifferentiableOn ℂ c W →
    DifferentiableOn ℂ z W → (∀ s ∈ W, ∀ k : ℕ, c s ≠ -k) → (∀ s ∈ W, 0 < (b s).re) →
    (∀ s ∈ W, -(n : ℝ) < (c s - b s).re) → (∀ s ∈ W, z s ∈ cutPlane) →
    DifferentiableOn ℂ (fun s => raiseC n (a s) (b s) (c s) (z s)) W := by
  induction n with
  | zero =>
    intro a b c z ha hb hc hz _ hb0 hcb hz1
    exact differentiableOn_eulerIntegral hW ha hb hc hz hb0 (fun s hs => by simpa using hcb s hs)
      hz1
  | succ n ih =>
    intro a b c z ha hb hc hz hc0 hb0 hcb hz1
    have h1 (s : ℂ) (hs : s ∈ W) : -((n : ℝ) + 1) < (c s).re - (b s).re := by
      have := hcb s hs
      rw [Complex.sub_re] at this
      push_cast at this
      exact this
    have h2 := ih ha hb (hc.add_const 1) hz (fun s hs => add_one_ne_neg (hc0 s hs)) hb0
      (fun s hs => by
        have := h1 s hs
        rw [Complex.sub_re, Complex.add_re, Complex.one_re]
        linarith) hz1
    have h3 := ih (ha.add_const 1) (hb.add_const 1) (hc.add_const 2) hz
      (fun s hs => add_two_ne_neg (hc0 s hs))
      (fun s hs => by
        have := hb0 s hs
        rw [Complex.add_re, Complex.one_re]
        linarith)
      (fun s hs => by
        have := h1 s hs
        rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.one_re, Complex.re_ofNat]
        linarith) hz1
    refine h2.add ((((ha.mul hb).div (hc.mul (hc.add_const 1)) fun s hs => ?_).mul hz).mul h3)
    exact mul_ne_zero (by simpa using hc0 s hs 0) (by simpa using add_one_ne_neg (hc0 s hs) 0)

theorem differentiableOn_raiseB (hW : IsOpen W) (n m : ℕ) : ∀ {a b c z : ℂ → ℂ},
    DifferentiableOn ℂ a W → DifferentiableOn ℂ b W → DifferentiableOn ℂ c W →
    DifferentiableOn ℂ z W → (∀ s ∈ W, ∀ k : ℕ, c s ≠ -k) → (∀ s ∈ W, -(m : ℝ) < (b s).re) →
    (∀ s ∈ W, -(n : ℝ) < (c s - b s).re) → (∀ s ∈ W, z s ∈ cutPlane) →
    DifferentiableOn ℂ (fun s => raiseB n m (a s) (b s) (c s) (z s)) W := by
  induction m with
  | zero =>
    intro a b c z ha hb hc hz hc0 hb0 hcb hz1
    exact differentiableOn_raiseC hW n ha hb hc hz hc0 (fun s hs => by simpa using hb0 s hs)
      hcb hz1
  | succ m ih =>
    intro a b c z ha hb hc hz hc0 hb0 hcb hz1
    have hb1 (s : ℂ) (hs : s ∈ W) : -(m : ℝ) < (b s + 1).re := by
      have := hb0 s hs
      push_cast at this
      rw [Complex.add_re, Complex.one_re]
      linarith
    have h1 (s : ℂ) (hs : s ∈ W) : -(n : ℝ) < (c s).re - (b s).re := by
      have := hcb s hs
      rwa [Complex.sub_re] at this
    have h2 := ih ha (hb.add_const 1) (hc.add_const 1) hz (fun s hs => add_one_ne_neg (hc0 s hs))
      hb1 (fun s hs => by
        have := h1 s hs
        rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.one_re]
        linarith) hz1
    have h3 := ih (ha.add_const 1) (hb.add_const 1) (hc.add_const 2) hz
      (fun s hs => add_two_ne_neg (hc0 s hs)) hb1
      (fun s hs => by
        have := h1 s hs
        rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.one_re, Complex.re_ofNat]
        linarith) hz1
    refine h2.sub ((((ha.mul (hc.sub hb)).div (hc.mul (hc.add_const 1)) fun s hs => ?_).mul
      hz).mul h3)
    exact mul_ne_zero (by simpa using hc0 s hs 0) (by simpa using add_one_ne_neg (hc0 s hs) 0)

end Holomorphy

/-- The continuation of `F(a, b; c; z)` to `ℂ ∖ [1, ∞)`. -/
noncomputable def hygfCut (a b c z : ℂ) : ℂ :=
  raiseB (⌊-(c - b).re⌋₊ + 1) (⌊-b.re⌋₊ + 1) a b c z

theorem neg_floor_lt (x : ℝ) : -((⌊-x⌋₊ + 1 : ℕ) : ℝ) < x := by
  have h := Nat.lt_floor_add_one (-x)
  push_cast
  linarith

theorem hygfCut_eq {a b c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (hz : ‖z‖ < 1) :
    hygfCut a b c z = hypergeometric a b c z :=
  raiseB_eq _ _ hc (neg_floor_lt _) (neg_floor_lt _) hz

theorem differentiableOn_hygfCut (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) :
    DifferentiableOn ℂ (hygfCut a b c) cutPlane :=
  differentiableOn_raiseB isOpen_cutPlane _ _ (differentiableOn_const a) (differentiableOn_const b)
    (differentiableOn_const c) differentiableOn_id (fun _ _ => hc) (fun _ _ => neg_floor_lt _)
    (fun _ _ => neg_floor_lt _) fun _ hz => hz

theorem raiseB_eq_hygfCut (a : ℂ) {b c z : ℂ} {n m : ℕ} (hc : ∀ k : ℕ, c ≠ -k)
    (hb : -(m : ℝ) < b.re) (hcb : -(n : ℝ) < (c - b).re) (hz : z ∈ cutPlane) :
    raiseB n m a b c z = hygfCut a b c z := by
  refine eqOn_cutPlane (f := raiseB n m a b c) ?_ (differentiableOn_hygfCut a b hc)
    (fun w hw => ?_) hz
  · exact differentiableOn_raiseB isOpen_cutPlane _ _ (differentiableOn_const a)
      (differentiableOn_const b) (differentiableOn_const c) differentiableOn_id (fun _ _ => hc)
      (fun _ _ => hb) (fun _ _ => hcb) fun _ hz => hz
  · rw [raiseB_eq n m hc hb hcb hw, hygfCut_eq hc hw]

/-- The continuation is holomorphic in the parameters and in `z` together. -/
theorem differentiableOn_hygfCut_comp {W : Set ℂ} (hW : IsOpen W) {a b c z : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a W) (hb : DifferentiableOn ℂ b W) (hc : DifferentiableOn ℂ c W)
    (hz : DifferentiableOn ℂ z W) (hc0 : ∀ s ∈ W, ∀ k : ℕ, c s ≠ -k)
    (hz1 : ∀ s ∈ W, z s ∈ cutPlane) :
    DifferentiableOn ℂ (fun s => hygfCut (a s) (b s) (c s) (z s)) W := by
  intro s0 hs0
  set m := ⌊-(b s0).re⌋₊ + 1 with hm
  set n := ⌊-(c s0 - b s0).re⌋₊ + 1 with hn
  have h1 : ∀ᶠ s in 𝓝 s0, -(m : ℝ) < (b s).re :=
    (Complex.continuous_re.continuousAt.comp (hb.continuousOn.continuousAt
      (hW.mem_nhds hs0))).eventually_const_lt (neg_floor_lt _)
  have h2 : ∀ᶠ s in 𝓝 s0, -(n : ℝ) < (c s - b s).re :=
    (Complex.continuous_re.continuousAt.comp ((hc.continuousOn.sub hb.continuousOn).continuousAt
      (hW.mem_nhds hs0))).eventually_const_lt (neg_floor_lt _)
  obtain ⟨V, hV, hVo, hsV⟩ := eventually_nhds_iff.1 ((h1.and h2).and (hW.mem_nhds hs0))
  have hVW : V ⊆ W := fun s hs => (hV s hs).2
  have h3 := differentiableOn_raiseB hVo n m (ha.mono hVW) (hb.mono hVW) (hc.mono hVW)
    (hz.mono hVW) (fun s hs => hc0 s (hVW hs)) (fun s hs => (hV s hs).1.1)
    (fun s hs => (hV s hs).1.2) fun s hs => hz1 s (hVW hs)
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (h3.differentiableAt (hVo.mem_nhds hsV)).congr_of_eventuallyEq ?_
  filter_upwards [hVo.mem_nhds hsV] with s hs
  exact (raiseB_eq_hygfCut (a s) (hc0 s (hVW hs)) (hV s hs).1.1 (hV s hs).1.2
    (hz1 s (hVW hs))).symm

/-- *Continuation to the plane with a cut.* Let `a, b, c ∈ ℂ` with `c ∉ {0, -1, -2, …}`.
1. The function `F(a, b; c; z)` has exactly one holomorphic continuation from the disc `|z| < 1` to
`ℂ ∖ [1, ∞)`. This continuation is `hygfCut a b c`.
2. Fix `z ∈ ℂ ∖ [1, ∞)`, and let the parameters be holomorphic functions `a(s)`, `b(s)`, `c(s)` of
`s` in an open set, with `c(s) ∉ {0, -1, -2, …}`. Then `F(a(s), b(s); c(s); z)` is a holomorphic
function of `s`. -/
@[book "thm:hygf-continuation"]
theorem hygf_continuation :
    (∀ a b c : ℂ, (∀ k : ℕ, c ≠ -k) →
      DifferentiableOn ℂ (hygfCut a b c) {z | ∀ x : ℝ, 1 ≤ x → z ≠ x} ∧
      (∀ z : ℂ, ‖z‖ < 1 → hygfCut a b c z = hypergeometric a b c z) ∧
      ∀ G : ℂ → ℂ, DifferentiableOn ℂ G {z | ∀ x : ℝ, 1 ≤ x → z ≠ x} →
        (∀ z : ℂ, ‖z‖ < 1 → G z = hypergeometric a b c z) →
        ∀ z : ℂ, (∀ x : ℝ, 1 ≤ x → z ≠ x) → G z = hygfCut a b c z) ∧
    ∀ z : ℂ, (∀ x : ℝ, 1 ≤ x → z ≠ x) → ∀ (W : Set ℂ) (a b c : ℂ → ℂ), IsOpen W →
      DifferentiableOn ℂ a W → DifferentiableOn ℂ b W → DifferentiableOn ℂ c W →
      (∀ s ∈ W, ∀ k : ℕ, c s ≠ -k) →
      DifferentiableOn ℂ (fun s => hygfCut (a s) (b s) (c s) z) W := by
  refine ⟨fun a b c hc => ⟨differentiableOn_hygfCut a b hc, fun z hz => hygfCut_eq hc hz,
    fun G hG h z hz => ?_⟩, fun z hz W a b c hW ha hb hc hc0 => ?_⟩
  · exact eqOn_cutPlane hG (differentiableOn_hygfCut a b hc)
      (fun w hw => (h w hw).trans (hygfCut_eq hc hw).symm) hz
  · exact differentiableOn_hygfCut_comp hW ha hb hc (differentiableOn_const z) hc0 fun _ _ => hz

/-- The integral of Euler gives the continuation on `ℂ ∖ [1, ∞)`. -/
theorem eulerIntegral_eq_hygfCut (a : ℂ) {b c z : ℂ} (hb : 0 < b.re) (hcb : b.re < c.re)
    (hz : z ∈ cutPlane) : eulerIntegral a b c z = hygfCut a b c z := by
  have h : 0 < (c - b).re := by
    rw [Complex.sub_re]
    linarith
  exact raiseB_eq_hygfCut (n := 0) (m := 0) a (fun k hk => by
    have h1 := congrArg Complex.re hk
    rw [Complex.neg_re, Complex.natCast_re] at h1
    have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith) (by simpa using hb) (by simpa using h) hz

theorem hygfCut_symm (a b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (hz : z ∈ cutPlane) :
    hygfCut a b c z = hygfCut b a c z := by
  refine eqOn_cutPlane (differentiableOn_hygfCut a b hc) (differentiableOn_hygfCut b a hc)
    (fun w hw => ?_) hz
  rw [hygfCut_eq hc hw, hygfCut_eq hc hw, hypergeometric_eq_tsum, hypergeometric_eq_tsum]
  exact tsum_congr fun n => by rw [mul_comm (⟪a⟫_n)]

/-! ## Contiguous relations -/

theorem hygfCoeff_succ (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    hygfCoeff a b c (n + 1) = (a + n) * (b + n) / ((c + n) * (n + 1)) * hygfCoeff a b c n := by
  have h1 := succ_mul_hygfCoeff_succ a b hc n
  have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h3 := add_natCast_ne_zero_of_forall hc n
  rw [← mul_right_inj' h2, h1]
  field_simp

theorem mul_poch_succ_arg (a : ℂ) (n : ℕ) : a * ⟪a + 1⟫_n = (a + n) * ⟪a⟫_n := by
  rw [← poch_succ_left, poch_succ, mul_comm]

theorem mul_hygfCoeff_add_one_left (a b c : ℂ) (n : ℕ) :
    a * hygfCoeff (a + 1) b c n = (a + n) * hygfCoeff a b c n := by
  rw [hygfCoeff, hygfCoeff, ← mul_div_assoc, ← mul_assoc, mul_poch_succ_arg]
  ring

theorem mul_hygfCoeff_add_one_right (a b c : ℂ) (n : ℕ) :
    b * hygfCoeff a (b + 1) c n = (b + n) * hygfCoeff a b c n := by
  rw [hygfCoeff, hygfCoeff, ← mul_div_assoc, mul_left_comm, mul_poch_succ_arg]
  ring

theorem hygfCoeff_sub_one_left (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    hygfCoeff (a - 1) b c (n + 1) =
      (a - 1) * (b + n) / ((c + n) * (n + 1)) * hygfCoeff a b c n := by
  have h1 := poch_ne_zero' hc n
  have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h3 := add_natCast_ne_zero_of_forall hc n
  have h4 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [hygfCoeff, hygfCoeff, poch_succ_left n (a - 1), sub_add_cancel, poch_succ, poch_succ,
    Nat.factorial_succ]
  push_cast
  field_simp

theorem hygfCoeff_add_one_c (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    hygfCoeff a b (c + 1) n = c / (c + n) * hygfCoeff a b c n := by
  have h1 := poch_ne_zero' hc n
  have h3 := add_natCast_ne_zero_of_forall hc n
  have h4 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h5 : c ≠ 0 := by simpa using hc 0
  have h6 : ⟪c + 1⟫_n = (c + n) * ⟪c⟫_n / c := by
    rw [eq_div_iff h5, ← mul_poch_succ_arg, mul_comm]
  rw [hygfCoeff, hygfCoeff, h6]
  field_simp

/-- *Three contiguous relations.* Let `c ∉ {0, -1, -2, …}` and `z ∈ ℂ ∖ [1, ∞)`. With `F` for
`F(a, b; c; z)` and the changed parameter in brackets,
`(c - a) F(a - 1) + (2 a - c + (b - a) z) F + a (z - 1) F(a + 1) = 0`,
`(b - a) F + a F(a + 1) - b F(b + 1) = 0`, and if also `c ≠ 1`,
`c (c - 1) (z - 1) F(c - 1) + c (c - 1 - (2 c - a - b - 1) z) F + (c - a) (c - b) z F(c + 1) = 0`.
Here `F` is the continuation `hygfCut` of `hygf_continuation`. -/
@[book "prop:hygf-contiguous"]
theorem hygf_contiguous (a b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hz : ∀ x : ℝ, 1 ≤ x → z ≠ x) :
    (c - a) * hygfCut (a - 1) b c z + (2 * a - c + (b - a) * z) * hygfCut a b c z +
      a * (z - 1) * hygfCut (a + 1) b c z = 0 ∧
    (b - a) * hygfCut a b c z + a * hygfCut (a + 1) b c z - b * hygfCut a (b + 1) c z = 0 ∧
    (c ≠ 1 → c * (c - 1) * (z - 1) * hygfCut a b (c - 1) z +
      c * (c - 1 - (2 * c - a - b - 1) * z) * hygfCut a b c z +
      (c - a) * (c - b) * z * hygfCut a b (c + 1) z = 0) := by
  have hz : z ∈ cutPlane := hz
  have hd (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) := differentiableOn_hygfCut a b hc
  refine ⟨?_, ?_, fun hc1 => ?_⟩
  · refine eqOn_cutPlane (f := fun z => (c - a) * hygfCut (a - 1) b c z +
      (2 * a - c + (b - a) * z) * hygfCut a b c z + a * (z - 1) * hygfCut (a + 1) b c z)
      (g := fun _ => 0) ?_ (differentiableOn_const 0) (fun w hw => ?_) hz
    · exact (((hd (a - 1) b hc).const_mul _).add ((by fun_prop : DifferentiableOn ℂ (fun z =>
        2 * a - c + (b - a) * z) cutPlane).mul (hd a b hc))).add ((by fun_prop :
        DifferentiableOn ℂ (fun z => a * (z - 1)) cutPlane).mul (hd (a + 1) b hc))
    · rw [hygfCut_eq hc hw, hygfCut_eq hc hw, hygfCut_eq hc hw]
      have h1 := hasSum_hygfCoeff (a - 1) b hc hw
      have h2 := hasSum_hygfCoeff a b hc hw
      have h3 := hasSum_hygfCoeff (a + 1) b hc hw
      have h4 := ((((h1.mul_left (c - a)).add (h2.mul_left (2 * a - c))).add
        ((hasSum_shiftCoeff h2).mul_left (b - a))).add ((hasSum_shiftCoeff h3).mul_left a)).sub
        (h3.mul_left a)
      have h5 := h4.unique (hasSum_zero.congr_fun fun n => ?_)
      · linear_combination h5
      · rcases n with _ | n
        · simp only [shiftCoeff, hygfCoeff_zero]
          ring
        · have g1 := add_natCast_ne_zero_of_forall hc n
          have g2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
          have g3 := mul_hygfCoeff_add_one_left a b c n
          have g4 := mul_hygfCoeff_add_one_left a b c (n + 1)
          have g5 : (c - a) * hygfCoeff (a - 1) b c (n + 1) +
              (2 * a - c) * hygfCoeff a b c (n + 1) + (b - a) * hygfCoeff a b c n +
              (a + n) * hygfCoeff a b c n - (a + (n + 1 : ℕ)) * hygfCoeff a b c (n + 1) = 0 := by
            rw [hygfCoeff_sub_one_left a b hc, hygfCoeff_succ a b hc]
            push_cast
            field_simp
            ring
          simp only [shiftCoeff]
          linear_combination w ^ (n + 1) * g5 + w ^ (n + 1) * g3 - w ^ (n + 1) * g4
  · refine eqOn_cutPlane (f := fun z => (b - a) * hygfCut a b c z + a * hygfCut (a + 1) b c z -
      b * hygfCut a (b + 1) c z) (g := fun _ => 0) ?_ (differentiableOn_const 0)
      (fun w hw => ?_) hz
    · exact (((hd a b hc).const_mul _).add ((hd (a + 1) b hc).const_mul _)).sub
        ((hd a (b + 1) hc).const_mul _)
    · rw [hygfCut_eq hc hw, hygfCut_eq hc hw, hygfCut_eq hc hw]
      have h4 := (((hasSum_hygfCoeff a b hc hw).mul_left (b - a)).add
        ((hasSum_hygfCoeff (a + 1) b hc hw).mul_left a)).sub
        ((hasSum_hygfCoeff a (b + 1) hc hw).mul_left b)
      refine h4.unique (hasSum_zero.congr_fun fun n => ?_)
      linear_combination w ^ n * mul_hygfCoeff_add_one_left a b c n -
        w ^ n * mul_hygfCoeff_add_one_right a b c n
  · have hc2 : ∀ k : ℕ, c - 1 ≠ -k := fun k hk => by
      rcases k with _ | k
      · exact hc1 (by linear_combination hk)
      · refine hc k ?_
        push_cast at hk
        linear_combination hk
    have hc3 := add_one_ne_neg hc
    refine eqOn_cutPlane (f := fun z => c * (c - 1) * (z - 1) * hygfCut a b (c - 1) z +
      c * (c - 1 - (2 * c - a - b - 1) * z) * hygfCut a b c z +
      (c - a) * (c - b) * z * hygfCut a b (c + 1) z) (g := fun _ => 0) ?_
      (differentiableOn_const 0) (fun w hw => ?_) hz
    · exact (((by fun_prop : DifferentiableOn ℂ (fun z => c * (c - 1) * (z - 1)) cutPlane).mul
        (hd a b hc2)).add ((by fun_prop : DifferentiableOn ℂ (fun z =>
        c * (c - 1 - (2 * c - a - b - 1) * z)) cutPlane).mul (hd a b hc))).add ((by fun_prop :
        DifferentiableOn ℂ (fun z => (c - a) * (c - b) * z) cutPlane).mul (hd a b hc3))
    · rw [hygfCut_eq hc2 hw, hygfCut_eq hc hw, hygfCut_eq hc3 hw]
      have h1 := hasSum_hygfCoeff a b hc2 hw
      have h2 := hasSum_hygfCoeff a b hc hw
      have h3 := hasSum_hygfCoeff a b hc3 hw
      have h4 := ((((hasSum_shiftCoeff h1).mul_left (c * (c - 1))).sub
        (h1.mul_left (c * (c - 1)))).add (h2.mul_left (c * (c - 1)))).add
        (((hasSum_shiftCoeff h3).mul_left ((c - a) * (c - b))).sub
        ((hasSum_shiftCoeff h2).mul_left (c * (2 * c - a - b - 1))))
      have h5 := h4.unique (hasSum_zero.congr_fun fun n => ?_)
      · linear_combination h5
      · have g0 (n : ℕ) : (c - 1) * hygfCoeff a b (c - 1) n = (c - 1 + n) * hygfCoeff a b c n := by
          have e1 := hygfCoeff_add_one_c a b hc2 n
          have e2 := add_natCast_ne_zero_of_forall hc2 n
          rw [sub_add_cancel] at e1
          rw [e1]
          field_simp
        rcases n with _ | n
        · simp only [shiftCoeff, hygfCoeff_zero]
          ring
        · have g1 := add_natCast_ne_zero_of_forall hc n
          have g2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
          have g3 := g0 n
          have g4 := g0 (n + 1)
          have g5 : c * ((c - 1 + n) * hygfCoeff a b c n) -
              c * ((c - 1 + (n + 1 : ℕ)) * hygfCoeff a b c (n + 1)) +
              c * (c - 1) * hygfCoeff a b c (n + 1) +
              ((c - a) * (c - b) * hygfCoeff a b (c + 1) n -
              c * (2 * c - a - b - 1) * hygfCoeff a b c n) = 0 := by
            rw [hygfCoeff_add_one_c a b hc, hygfCoeff_succ a b hc]
            push_cast
            field_simp
            ring
          simp only [shiftCoeff]
          linear_combination w ^ (n + 1) * g5 + c * w ^ (n + 1) * g3 - c * w ^ (n + 1) * g4

end Math3.N23
