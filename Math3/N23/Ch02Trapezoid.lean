/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Core
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.MeasureTheory.Integral.Prod

/-!
# N23, chapter 2: the trapezoidal rule for holomorphic functions

The two theorems on the trapezoidal rule in a strip: for a periodic function, and for a function on
the whole line. The handbook integrates over a rectangle around the nodes. Here the error is the sum
of the Fourier coefficients (or of the values of the Fourier transform) that the rule cannot tell
from the mean value, and Cauchy's theorem for a rectangle without poles bounds each of them.
-/

open MeasureTheory Filter Set TopologicalSpace
open scoped Real Topology Interval FourierTransform

namespace Math3.N23

/-! ### The common part -/

/-- If `c` is a doubly infinite sequence with `|c_j| ≤ M q^|j|` and the sum `s`, then
`|s - c_0| ≤ 2 M q / (1 - q)`. -/
theorem norm_sub_zero_le_of_hasSum {c : ℤ → ℂ} {M q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hc : ∀ j, ‖c j‖ ≤ M * q ^ j.natAbs) {s : ℂ} (hs : HasSum c s) :
    ‖s - c 0‖ ≤ 2 * M * q * (1 - q)⁻¹ := by
  have h1 := (hasSum_nat_add_iff' 1).2 hs.nat_add_neg
  have h2 : s + c 0 - ∑ i ∈ Finset.range 1, (c ((i : ℕ) : ℤ) + c (-((i : ℕ) : ℤ))) = s - c 0 := by
    rw [Finset.sum_range_one, Nat.cast_zero, neg_zero]
    ring
  rw [h2] at h1
  refine h1.norm_le_of_bounded ((hasSum_geometric_of_lt_one hq0 hq1).mul_left (2 * M * q))
    fun n => ?_
  have h3 := hc ((n + 1 : ℕ) : ℤ)
  have h4 := hc (-((n + 1 : ℕ) : ℤ))
  rw [Int.natAbs_neg] at h4
  rw [Int.natAbs_natCast] at h3 h4
  refine (norm_add_le _ _).trans ((add_le_add h3 h4).trans_eq ?_)
  rw [pow_succ]
  ring

/-- If `x ≤ M exp(2 π m t)` for all `|t| < a`, then `x ≤ M exp(-2 π a |m|)`. -/
theorem le_exp_neg_of_forall_lt {a M m x : ℝ} (ha : 0 < a)
    (h : ∀ t : ℝ, |t| < a → x ≤ M * Real.exp (2 * π * m * t)) :
    x ≤ M * Real.exp (-(2 * π * a * |m|)) := by
  have key : ∀ t0 ∈ Icc (-a) a, x ≤ M * Real.exp (2 * π * m * t0) := by
    intro t0 ht0
    rw [← closure_Ioo (neg_lt_self ha).ne, mem_closure_iff_nhdsWithin_neBot] at ht0
    have hcont : Continuous fun t : ℝ => M * Real.exp (2 * π * m * t) := by fun_prop
    exact ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun t (ht : t ∈ Ioo (-a) a) => h t (abs_lt.2 ht))
  rcases le_total 0 m with hm | hm
  · refine (key (-a) ⟨le_rfl, (neg_lt_self ha).le⟩).trans_eq ?_
    rw [abs_of_nonneg hm]
    ring_nf
  · refine (key a ⟨(neg_lt_self ha).le, le_rfl⟩).trans_eq ?_
    rw [abs_of_nonpos hm]
    ring_nf

/-- A horizontal strip around the real axis is open. -/
theorem isOpen_strip (a : ℝ) : IsOpen {z : ℂ | |z.im| < a} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

/-- A line in the strip: `x ↦ f(x + ib)` is continuous. -/
theorem continuous_line {a : ℝ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | |z.im| < a})
    {b : ℝ} (hb : |b| < a) : Continuous fun x : ℝ => f (x + b * Complex.I) := by
  refine hf.continuousOn.comp_continuous (by fun_prop) fun x => ?_
  simpa using hb

/-- Cauchy's theorem for the rectangle with the corners `u` and `v + ib` in the strip. -/
theorem rect_strip {a : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z : ℂ | |z.im| < a})
    {b : ℝ} (hb : |b| < a) (u v : ℝ) :
    (∫ x in u..v, g x) - (∫ x in u..v, g (x + b * Complex.I)) +
      Complex.I * (∫ y in (0 : ℝ)..b, g (v + y * Complex.I)) -
      Complex.I * (∫ y in (0 : ℝ)..b, g (u + y * Complex.I)) = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (u : ℂ)
    (v + b * Complex.I) (hg.mono fun z hz => ?_)
  · simpa using h
  · have hz2 : z.im ∈ [[(0 : ℝ), b]] := by simpa using hz.2
    have h3 : |z.im - 0| ≤ |b - 0| := abs_sub_left_of_mem_uIcc hz2
    rw [sub_zero, sub_zero] at h3
    exact h3.trans_lt hb

/-! ### The periodic case -/

/-- The mean value of a periodic holomorphic function is the same on each line of the strip. -/
theorem integral_line_eq_of_periodic {a : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | |z.im| < a})
    (hper : ∀ z : ℂ, |z.im| < a → g (z + 1) = g z) {b : ℝ} (hb : |b| < a) :
    ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1, g (x + b * Complex.I) := by
  have h := rect_strip hg hb 0 1
  have h1 : ∫ y in (0 : ℝ)..b, g ((1 : ℝ) + y * Complex.I) =
      ∫ y in (0 : ℝ)..b, g ((0 : ℝ) + y * Complex.I) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have h3 : |y - 0| ≤ |b - 0| := abs_sub_left_of_mem_uIcc hy
    rw [sub_zero, sub_zero] at h3
    have h4 := hper ((0 : ℝ) + y * Complex.I) (by simpa using h3.trans_lt hb)
    change g ((1 : ℝ) + y * Complex.I) = g ((0 : ℝ) + y * Complex.I)
    rw [← h4]
    congr 1
    push_cast
    ring
  rw [h1] at h
  linear_combination h

/-- Let `a > 0` and `M ≥ 0`. Let `f` be holomorphic in the strip `|Im z| < a`, with
`f(z + 1) = f(z)` and `|f(z)| ≤ M` there. Then for each integer `n ≥ 1`
`|(1/n) ∑_{k<n} f(k/n) - ∫_0^1 f(x) dx| ≤ 2M / (e^{2πan} - 1)`. -/
@[book "thm:eums-trapezoid-periodic"]
theorem eums_trapezoid_periodic {a M : ℝ} (ha : 0 < a) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | |z.im| < a})
    (hper : ∀ z : ℂ, |z.im| < a → f (z + 1) = f z) (hM : ∀ z : ℂ, |z.im| < a → ‖f z‖ ≤ M)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖(1 / n : ℂ) * ∑ k ∈ Finset.range n, f (k / n) - ∫ x in (0 : ℝ)..1, f x‖ ≤
      2 * M / (Real.exp (2 * π * a * n) - 1) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (by lia)
  have hreal (x : ℝ) : |((x : ℂ)).im| < a := by simpa using ha
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0 : ℝ) (hreal 0))
  have hperR : Function.Periodic (fun x : ℝ => f x) 1 := fun x => by
    have := hper x (hreal x)
    simpa using this
  have hcontR : Continuous fun x : ℝ => f x :=
    hf.continuousOn.comp_continuous Complex.continuous_ofReal hreal
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨hperR.lift, continuous_coinduced_dom.mpr hcontR⟩
  have hF (x : ℝ) : F (x : AddCircle (1 : ℝ)) = f x := rfl
  -- the Fourier coefficients
  have hcoef (m : ℤ) : fourierCoeff F m =
      ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * m * Complex.I) * (x : ℂ)) * f x := by
    rw [fourierCoeff_eq_intervalIntegral _ m 0, div_one, one_smul, zero_add]
    refine intervalIntegral.integral_congr fun x _ => ?_
    change fourier (-m) (x : AddCircle (1 : ℝ)) • f x = _
    rw [fourier_coe_apply, smul_eq_mul]
    congr 2
    push_cast
    ring
  have hbound (m : ℤ) : ‖fourierCoeff F m‖ ≤ M * Real.exp (-(2 * π * a * |(m : ℝ)|)) := by
    refine le_exp_neg_of_forall_lt ha fun t ht => ?_
    have hg : DifferentiableOn ℂ
        (fun z : ℂ => Complex.exp (-(2 * π * m * Complex.I) * z) * f z) {z : ℂ | |z.im| < a} :=
      (Differentiable.differentiableOn (by fun_prop)).mul hf
    rw [hcoef m, integral_line_eq_of_periodic hg (fun z hz => ?_) ht]
    · refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := M * Real.exp (2 * π * m * t)) fun x _ => ?_).trans_eq (by simp)
      rw [norm_mul, Complex.norm_exp, mul_comm M]
      have hre : (-(2 * π * m * Complex.I) * ((x : ℂ) + t * Complex.I)).re = 2 * π * m * t := by
        simp
      rw [hre]
      exact mul_le_mul_of_nonneg_left (hM _ (by simpa using ht)) (Real.exp_pos _).le
    · rw [hper z hz, mul_add, Complex.exp_add]
      have h1 : Complex.exp (-(2 * π * m * Complex.I) * 1) = 1 :=
        Complex.exp_eq_one_iff.2 ⟨-m, by push_cast; ring⟩
      rw [h1, mul_one]
  have hpow (r : ℝ) (j : ℤ) : Real.exp (-(r * |(j : ℝ)|)) = Real.exp (-r) ^ j.natAbs := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [Nat.cast_natAbs, Int.cast_abs]
    ring
  -- the Fourier series converges at each point
  have hsumm : Summable (fourierCoeff F) := by
    have hq0 : 0 ≤ Real.exp (-(2 * π * a)) := (Real.exp_pos _).le
    have hq1 : Real.exp (-(2 * π * a)) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
    have hnat : Summable fun k : ℕ => M * Real.exp (-(2 * π * a)) ^ k :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left M
    refine Summable.of_nat_of_neg (Summable.of_norm_bounded hnat fun k => ?_)
      (Summable.of_norm_bounded hnat fun k => ?_)
    · have := hbound (k : ℤ)
      rwa [hpow, Int.natAbs_natCast] at this
    · have := hbound (-(k : ℤ))
      rwa [hpow, Int.natAbs_neg, Int.natAbs_natCast] at this
  have hpt (k : ℕ) : HasSum (fun m : ℤ => fourierCoeff F m *
      Complex.exp (2 * π * Complex.I * (m / n)) ^ k) (f (k / n)) := by
    have h := has_pointwise_sum_fourier_series_of_summable hsumm ((k / n : ℝ) : AddCircle (1 : ℝ))
    rw [hF] at h
    push_cast at h
    refine h.congr_fun fun m => Eq.symm ?_
    rw [smul_eq_mul]
    congr 1
    rw [← Complex.exp_nat_mul]
    refine (fourier_coe_apply (T := (1 : ℝ))).trans (congrArg Complex.exp ?_)
    push_cast
    ring
  -- the rule sees only the coefficients with `n ∣ m`
  have hrule : HasSum (fun m : ℤ => fourierCoeff F m *
      ((1 / n : ℂ) * ∑ k ∈ Finset.range n, Complex.exp (2 * π * Complex.I * (m / n)) ^ k))
      ((1 / n : ℂ) * ∑ k ∈ Finset.range n, f (k / n)) := by
    refine ((hasSum_sum fun k (_ : k ∈ Finset.range n) => hpt k).mul_left
      (1 / n : ℂ)).congr_fun fun m => Eq.symm ?_
    rw [← Finset.mul_sum]
    ring
  have hinj : Function.Injective fun j : ℤ => (n : ℤ) * j :=
    mul_right_injective₀ (by lia)
  have hzero : ∀ m ∉ Set.range (fun j : ℤ => (n : ℤ) * j), fourierCoeff F m *
      ((1 / n : ℂ) * ∑ k ∈ Finset.range n, Complex.exp (2 * π * Complex.I * (m / n)) ^ k) = 0 := by
    intro m hm
    have hne : Complex.exp (2 * π * Complex.I * (m / n)) ≠ 1 := by
      intro h
      obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h
      refine hm ⟨j, ?_⟩
      have h2 : (m / n : ℂ) = j := by
        refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
        rw [hj]
        ring
      rw [div_eq_iff hn0] at h2
      have h3 : (m : ℂ) = ((n * j : ℤ) : ℂ) := by
        rw [h2]
        push_cast
        ring
      exact (Int.cast_injective h3).symm
    have hpow1 : Complex.exp (2 * π * Complex.I * (m / n)) ^ n = 1 := by
      rw [← Complex.exp_nat_mul]
      refine Complex.exp_eq_one_iff.2 ⟨m, ?_⟩
      field_simp
    rw [geom_sum_eq hne, hpow1, sub_self, zero_div, mul_zero, mul_zero]
  have hsub := (hinj.hasSum_iff hzero).2 hrule
  have hone (j : ℤ) : fourierCoeff F ((n : ℤ) * j) * ((1 / n : ℂ) * ∑ k ∈ Finset.range n,
      Complex.exp (2 * π * Complex.I * (((n : ℤ) * j : ℤ) / n)) ^ k) =
      fourierCoeff F ((n : ℤ) * j) := by
    have h1 : Complex.exp (2 * π * Complex.I * (((n : ℤ) * j : ℤ) / n)) = 1 := by
      refine Complex.exp_eq_one_iff.2 ⟨j, ?_⟩
      push_cast
      field_simp
    rw [h1]
    simp [hn0]
  have hs : HasSum (fun j : ℤ => fourierCoeff F ((n : ℤ) * j))
      ((1 / n : ℂ) * ∑ k ∈ Finset.range n, f (k / n)) := hsub.congr_fun fun j => (hone j).symm
  have hq0 : 0 ≤ Real.exp (-(2 * π * a * n)) := (Real.exp_pos _).le
  have hq1 : Real.exp (-(2 * π * a * n)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
  have hmain := norm_sub_zero_le_of_hasSum (M := M) hq0 hq1 (fun j => ?_) hs
  · rw [mul_zero, hcoef 0] at hmain
    have h0 : ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * (0 : ℤ) * Complex.I) * (x : ℂ)) * f x =
        ∫ x in (0 : ℝ)..1, f x := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp
    rw [h0] at hmain
    refine hmain.trans_eq ?_
    have hE := Real.exp_pos (2 * π * a * n)
    have hE1 : Real.exp (2 * π * a * n) - 1 ≠ 0 :=
      (sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity))).ne'
    rw [Real.exp_neg]
    field_simp
  · refine (hbound _).trans_eq ?_
    rw [← hpow]
    congr 2
    push_cast
    rw [abs_mul, abs_of_pos hnR]
    ring

/-! ### The whole line -/

/-- If `f` is holomorphic in the strip and integrable on each line of it, with integrals that are
at most `M`, then `f'` is integrable on the real axis. -/
theorem integrable_deriv_line {a M : ℝ} (ha : 0 < a) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | |z.im| < a})
    (hi : ∀ b : ℝ, |b| < a → Integrable fun x : ℝ => f (x + b * Complex.I))
    (hM : ∀ b : ℝ, |b| < a → ∫ x : ℝ, ‖f (x + b * Complex.I)‖ ≤ M) :
    Integrable fun x : ℝ => deriv f x := by
  set r : ℝ := a / 2 with hr
  have hr0 : 0 < r := half_pos ha
  have hra : r < a := half_lt_self ha
  have him (θ : ℝ) : |r * Real.sin θ| < a := by
    rw [abs_mul, abs_of_pos hr0]
    exact (mul_le_of_le_one_right hr0.le (Real.abs_sin_le_one θ)).trans_lt hra
  have hcirc (x θ : ℝ) : circleMap (x : ℂ) r θ =
      ((x + r * Real.cos θ : ℝ) : ℂ) + (r * Real.sin θ : ℝ) * Complex.I := by
    rw [circleMap, Complex.exp_mul_I]
    push_cast
    ring
  have hcirc_mem (x θ : ℝ) : circleMap (x : ℂ) r θ ∈ {z : ℂ | |z.im| < a} := by
    rw [hcirc]
    change |(((x + r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I).im| < a
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    exact him θ
  have hFc : Continuous fun p : ℝ × ℝ => f (circleMap (p.1 : ℂ) r p.2) := by
    refine hf.continuousOn.comp_continuous ?_ fun p => hcirc_mem p.1 p.2
    simp only [circleMap]
    fun_prop
  have hslice (θ : ℝ) : Integrable fun x : ℝ => f (circleMap (x : ℂ) r θ) := by
    simp only [hcirc]
    exact (hi _ (him θ)).comp_add_right (r * Real.cos θ)
  have hslice_le (θ : ℝ) : ∫ x : ℝ, ‖f (circleMap (x : ℂ) r θ)‖ ≤ M := by
    simp only [hcirc]
    rw [integral_add_right_eq_self (μ := volume)
      (fun x : ℝ => ‖f (x + (r * Real.sin θ : ℝ) * Complex.I)‖) (r * Real.cos θ)]
    exact hM _ (him θ)
  have hprod : Integrable (fun p : ℝ × ℝ => ‖f (circleMap (p.1 : ℂ) r p.2)‖)
      ((volume : Measure ℝ).prod (volume.restrict (Ioc 0 (2 * π)))) := by
    refine Integrable.norm ?_
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => f (circleMap (p.1 : ℂ) r p.2))
        ((volume : Measure ℝ).prod (volume.restrict (Ioc 0 (2 * π)))) := hFc.aestronglyMeasurable
    refine (integrable_prod_iff' hmeas).2 ⟨ae_of_all _ hslice, ?_⟩
    refine Integrable.mono' (g := fun _ => M) (integrable_const M)
      hmeas.norm.prod_swap.integral_prod_right' (ae_of_all _ fun θ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hslice_le θ
  have hbd := (hprod.integral_prod_left).const_mul ((2 * π)⁻¹ * r⁻¹)
  have hdc : Continuous fun x : ℝ => deriv f x :=
    (hf.deriv (isOpen_strip a)).continuousOn.comp_continuous Complex.continuous_ofReal
      fun x => by simpa using ha
  refine hbd.mono' hdc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hball : Metric.closedBall (x : ℂ) r ⊆ {z : ℂ | |z.im| < a} := by
    intro z hz
    have h1 := Complex.abs_im_le_norm (z - x)
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h2 : (z - x).im = z.im := by simp
    rw [h2] at h1
    exact (h1.trans hz).trans_lt hra
  have hC := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    (isOpen_strip a) hball hf (Metric.mem_ball_self hr0)
  rw [← hC, norm_smul, circleIntegral]
  have hn1 : ‖(2 * π * Complex.I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    simp
  rw [hn1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq ?_
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  change ‖deriv (circleMap (x : ℂ) r) θ • ((circleMap (x : ℂ) r θ - x) ^ 2)⁻¹ •
    f (circleMap (x : ℂ) r θ)‖ = r⁻¹ * ‖f (circleMap (x : ℂ) r θ)‖
  rw [norm_smul, norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
    circleMap_sub_center, norm_inv, norm_pow, norm_circleMap_zero, abs_of_pos hr0]
  field_simp

/-- Under the same conditions the sum of the suprema of `|f|` over the translates of a compact set
converges. -/
theorem summable_norm_restrict {F F' : ℝ → ℂ} (hF : ∀ x, HasDerivAt F (F' x) x)
    (hF'c : Continuous F') (hFi : Integrable F) (hF'i : Integrable F') (G : C(ℝ, ℂ))
    (hG : ∀ x, G x = F x) (K : Compacts ℝ) :
    Summable fun n : ℤ => ‖(G.comp (ContinuousMap.addRight (n : ℝ))).restrict K‖ := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  set φ : ℝ → ℝ := fun x => ‖F x‖ + ‖F' x‖ with hφ
  have hφc : Continuous φ := hFc.norm.add hF'c.norm
  have hφ0 (x : ℝ) : 0 ≤ φ x := by positivity
  have hφi : Integrable φ := hFi.norm.add hF'i.norm
  have hii (u v : ℝ) : IntervalIntegrable φ volume u v := hφc.intervalIntegrable u v
  -- the value at a point is bounded by an integral over an interval of length 1
  have hpt (y : ℝ) : ‖F y‖ ≤ ∫ t in y..y + 1, φ t := by
    have h1 : ∀ t ∈ Icc y (y + 1), ‖F y‖ ≤ ‖F t‖ + ∫ s in y..y + 1, ‖F' s‖ := by
      intro t ht
      have h2 : ∫ s in y..t, F' s = F t - F y :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
          (hF'c.intervalIntegrable _ _)
      have h3 : ‖F t - F y‖ ≤ ∫ s in y..y + 1, ‖F' s‖ := by
        rw [← h2]
        refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
        exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (ae_of_all _ fun s => norm_nonneg _) (hF'c.norm.intervalIntegrable _ _)
      have h4 : ‖F y‖ ≤ ‖F t‖ + ‖F t - F y‖ := by
        rw [norm_sub_rev]
        simpa using norm_add_le (F t) (F y - F t)
      linarith
    have h5 : ∫ _ in y..y + 1, ‖F y‖ ≤
        ∫ t in y..y + 1, (‖F t‖ + ∫ s in y..y + 1, ‖F' s‖) :=
      intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
        ((hFc.norm.add continuous_const).intervalIntegrable _ _) h1
    rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul,
      intervalIntegral.integral_add (hFc.norm.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
      add_sub_cancel_left, one_smul] at h5
    rw [hφ, intervalIntegral.integral_add (hFc.norm.intervalIntegrable _ _)
      (hF'c.norm.intervalIntegrable _ _)]
    exact h5
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_ge R
  -- the integrals over the longer intervals are summable
  have hsum : Summable fun n : ℤ => ∑ i ∈ Finset.range (2 * N + 1),
      ∫ t in (-(N : ℝ) + i) + n..(-(N : ℝ) + i) + n + 1, φ t :=
    summable_sum fun i _ => (hφi.hasSum_intervalIntegral (-(N : ℝ) + i)).summable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
  have hadj : ∑ i ∈ Finset.range (2 * N + 1),
      ∫ t in (-(N : ℝ) + i) + n..(-(N : ℝ) + i) + n + 1, φ t =
      ∫ t in -(N : ℝ) + n..(N : ℝ) + n + 1, φ t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := φ)
      (a := fun i : ℕ => -(N : ℝ) + i + n) (n := 2 * N + 1) fun i _ => hii _ _
    have e1 : -(N : ℝ) + ((0 : ℕ) : ℝ) + n = -(N : ℝ) + n := by
      push_cast
      ring
    have e2 : -(N : ℝ) + ((2 * N + 1 : ℕ) : ℝ) + n = (N : ℝ) + n + 1 := by
      push_cast
      ring
    rw [e1, e2] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    push_cast
    ring
  rw [hadj]
  refine (ContinuousMap.norm_le _ (intervalIntegral.integral_nonneg
    (by have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith) fun t _ => hφ0 t)).2 fun x => ?_
  have hx := hR x.2
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
  have hx' := abs_le.1 (hx.trans hN)
  change ‖G ((x : ℝ) + n)‖ ≤ _
  rw [hG]
  refine (hpt _).trans ?_
  exact intervalIntegral.integral_mono_interval (by linarith [hx'.1]) (by linarith)
    (by linarith [hx'.2]) (ae_of_all _ hφ0) (hii _ _)

/-- The integral of `f(x) e^{-2πiξx}` over the real axis is the same on each line of the strip. -/
theorem integral_line_eq_of_decay {a : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | |z.im| < a})
    (h0 : ∀ b : ℝ, 0 < b → b < a → ∀ ε : ℝ, 0 < ε →
      ∃ R : ℝ, ∀ z : ℂ, |z.im| ≤ b → R ≤ |z.re| → ‖f z‖ ≤ ε)
    (hi : ∀ b : ℝ, |b| < a → Integrable fun x : ℝ => f (x + b * Complex.I)) (ξ : ℝ) {b : ℝ}
    (hb : |b| < a) :
    ∫ x : ℝ, Complex.exp (-(2 * π * ξ * Complex.I) * x) * f x =
      ∫ x : ℝ, Complex.exp (-(2 * π * ξ * Complex.I) * (x + b * Complex.I)) *
        f (x + b * Complex.I) := by
  set g : ℂ → ℂ := fun z => Complex.exp (-(2 * π * ξ * Complex.I) * z) * f z with hg
  have ha : 0 < a := (abs_nonneg b).trans_lt hb
  have hgd : DifferentiableOn ℂ g {z : ℂ | |z.im| < a} :=
    (Differentiable.differentiableOn (by fun_prop)).mul hf
  have hnorm (x y : ℝ) : ‖g (x + y * Complex.I)‖ =
      Real.exp (2 * π * ξ * y) * ‖f (x + y * Complex.I)‖ := by
    rw [hg]
    change ‖Complex.exp (-(2 * π * ξ * Complex.I) * (x + y * Complex.I)) *
      f (x + y * Complex.I)‖ = _
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp
  have hgi {y : ℝ} (hy : |y| < a) : Integrable fun x : ℝ => g (x + y * Complex.I) := by
    refine ((hi y hy).norm.const_mul (Real.exp (2 * π * ξ * y))).mono'
      (continuous_line hgd hy).aestronglyMeasurable (ae_of_all _ fun x => (hnorm x y).le)
  have hgi0 : Integrable fun x : ℝ => g x := by
    have := hgi (y := 0) (by simpa using ha)
    simpa using this
  -- the integrals over the vertical sides tend to 0
  set E : ℝ := Real.exp (2 * π * |ξ| * |b|) with hE
  have hvert (s : ℝ → ℝ) (hs : ∀ T, 0 ≤ T → |s T| = T) :
      Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..b, g (s T + y * Complex.I)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hb1 : 0 < |b| + 1 := by positivity
    set β : ℝ := (|b| + a) / 2 with hβ
    have hβ1 : |b| < β := by rw [hβ]; linarith
    have hβ2 : β < a := by rw [hβ]; linarith
    have hE0 : 0 < E := Real.exp_pos _
    obtain ⟨R, hR⟩ := h0 β ((abs_nonneg b).trans_lt hβ1) hβ2 (ε / (E * (|b| + 1))) (by positivity)
    refine ⟨max R 0, fun T hT => ?_⟩
    have hT0 : 0 ≤ T := (le_max_right _ _).trans hT
    rw [dist_zero_right]
    have hle : ∀ y ∈ Ι (0 : ℝ) b, ‖g (s T + y * Complex.I)‖ ≤ E * (ε / (E * (|b| + 1))) := by
      intro y hy
      have h3 : |y - 0| ≤ |b - 0| := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hy)
      rw [sub_zero, sub_zero] at h3
      rw [hnorm]
      refine mul_le_mul ?_ (hR _ ?_ ?_) (norm_nonneg _) hE0.le
      · refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      · simpa using h3.trans hβ1.le
      · simpa [hs T hT0] using (le_max_left R 0).trans hT
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hle).trans_lt ?_
    rw [sub_zero]
    have h5 : E * (ε / (E * (|b| + 1))) * |b| = ε * (|b| / (|b| + 1)) := by
      field_simp
    rw [h5]
    exact mul_lt_of_lt_one_right hε ((div_lt_one hb1).2 (lt_add_one _))
  have hv1 := hvert (fun T => T) fun T hT => abs_of_nonneg hT
  have hv2 := hvert (fun T => -T) fun T hT => by rw [abs_neg, abs_of_nonneg hT]
  have hl1 : Tendsto (fun T : ℝ => ∫ x in -T..T, g x) atTop (𝓝 (∫ x : ℝ, g x)) :=
    intervalIntegral_tendsto_integral hgi0 tendsto_neg_atTop_atBot tendsto_id
  have hl2 : Tendsto (fun T : ℝ => ∫ x in -T..T, g (x + b * Complex.I)) atTop
      (𝓝 (∫ x : ℝ, g (x + b * Complex.I))) :=
    intervalIntegral_tendsto_integral (hgi hb) tendsto_neg_atTop_atBot tendsto_id
  have hall := ((hl1.sub hl2).add (hv1.const_mul Complex.I)).sub (hv2.const_mul Complex.I)
  have hzero : (fun T : ℝ => (∫ x in -T..T, g x) - (∫ x in -T..T, g (x + b * Complex.I)) +
      Complex.I * (∫ y in (0 : ℝ)..b, g ((T : ℝ) + y * Complex.I)) -
      Complex.I * (∫ y in (0 : ℝ)..b, g ((-T : ℝ) + y * Complex.I))) = fun _ => 0 :=
    funext fun T => rect_strip hgd hb (-T) T
  rw [hzero] at hall
  have h := tendsto_nhds_unique hall tendsto_const_nhds
  rw [mul_zero, add_zero, sub_zero] at h
  exact sub_eq_zero.1 h

/-- The rule on the line with the step 1. -/
theorem trapezoid_line_one {a M : ℝ} (ha : 0 < a) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | |z.im| < a})
    (h0 : ∀ b : ℝ, 0 < b → b < a → ∀ ε : ℝ, 0 < ε →
      ∃ R : ℝ, ∀ z : ℂ, |z.im| ≤ b → R ≤ |z.re| → ‖f z‖ ≤ ε)
    (hi : ∀ b : ℝ, |b| < a → Integrable fun x : ℝ => f (x + b * Complex.I))
    (hM : ∀ b : ℝ, |b| < a → ∫ x : ℝ, ‖f (x + b * Complex.I)‖ ≤ M) :
    ∃ S : ℂ, HasSum (fun k : ℤ => f k) S ∧
      ‖S - ∫ x : ℝ, f x‖ ≤ 2 * M / (Real.exp (2 * π * a) - 1) := by
  have hreal (x : ℝ) : |((x : ℂ)).im| < a := by simpa using ha
  have hcontR : Continuous fun x : ℝ => f x :=
    hf.continuousOn.comp_continuous Complex.continuous_ofReal hreal
  have hdcont : Continuous fun x : ℝ => deriv f x :=
    (hf.deriv (isOpen_strip a)).continuousOn.comp_continuous Complex.continuous_ofReal hreal
  have hiR : Integrable fun x : ℝ => f x := by
    have := hi 0 (by simpa using ha)
    simpa using this
  have hder (x : ℝ) : HasDerivAt (fun x : ℝ => f x) (deriv f x) x :=
    ((hf.differentiableAt ((isOpen_strip a).mem_nhds (hreal x))).hasDerivAt).comp_ofReal
  let G : C(ℝ, ℂ) := ⟨fun x : ℝ => f x, hcontR⟩
  have hnorm := summable_norm_restrict hder hdcont hiR (integrable_deriv_line ha hf hi hM) G
    fun _ => rfl
  -- the Fourier transform
  have hFT (ξ : ℝ) : 𝓕 (G : ℝ → ℂ) ξ =
      ∫ x : ℝ, Complex.exp (-(2 * π * ξ * Complex.I) * x) * f x := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change Complex.exp _ • f x = Complex.exp _ * f x
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  have hbound (ξ : ℝ) : ‖𝓕 (G : ℝ → ℂ) ξ‖ ≤ M * Real.exp (-(2 * π * a * |ξ|)) := by
    refine le_exp_neg_of_forall_lt ha fun t ht => ?_
    rw [hFT, integral_line_eq_of_decay hf h0 hi ξ ht]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h1 (x : ℝ) : ‖Complex.exp (-(2 * π * ξ * Complex.I) * (x + t * Complex.I)) *
        f (x + t * Complex.I)‖ = Real.exp (2 * π * ξ * t) * ‖f (x + t * Complex.I)‖ := by
      rw [norm_mul, Complex.norm_exp]
      congr 2
      simp
    simp only [h1]
    rw [integral_const_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM t ht) (Real.exp_pos _).le
  have hq0 : 0 ≤ Real.exp (-(2 * π * a)) := (Real.exp_pos _).le
  have hq1 : Real.exp (-(2 * π * a)) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
  have hbound' (j : ℤ) : ‖𝓕 (G : ℝ → ℂ) j‖ ≤ M * Real.exp (-(2 * π * a)) ^ j.natAbs := by
    refine (hbound j).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 2
    rw [Nat.cast_natAbs, Int.cast_abs]
    ring
  have hsumm : Summable fun j : ℤ => 𝓕 (G : ℝ → ℂ) j := by
    have hnat : Summable fun k : ℕ => M * Real.exp (-(2 * π * a)) ^ k :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left M
    refine Summable.of_nat_of_neg (Summable.of_norm_bounded hnat fun k => ?_)
      (Summable.of_norm_bounded hnat fun k => ?_)
    · have := hbound' (k : ℤ)
      rwa [Int.natAbs_natCast] at this
    · have := hbound' (-(k : ℤ))
      rwa [Int.natAbs_neg, Int.natAbs_natCast] at this
  have hP := Real.tsum_eq_tsum_fourier hnorm hsumm 0
  have hsumG : Summable fun k : ℤ => f k := by
    have h1 := hnorm ⟨{0}, isCompact_singleton⟩
    refine Summable.of_norm_bounded h1 fun k => ?_
    have h2 := ContinuousMap.norm_coe_le_norm ((G.comp (ContinuousMap.addRight (k : ℝ))).restrict
      ((⟨{0}, isCompact_singleton⟩ : Compacts ℝ) : Set ℝ)) ⟨0, rfl⟩
    refine (le_of_eq ?_).trans h2
    change ‖f k‖ = ‖f ((0 + (k : ℝ) : ℝ) : ℂ)‖
    rw [zero_add, Complex.ofReal_intCast]
  refine ⟨∑' k : ℤ, f k, hsumG.hasSum, ?_⟩
  have hs : HasSum (fun j : ℤ => 𝓕 (G : ℝ → ℂ) j) (∑' k : ℤ, f k) := by
    have h1 : ∑' k : ℤ, f k = ∑' j : ℤ, 𝓕 (G : ℝ → ℂ) j := by
      refine Eq.trans (tsum_congr fun k => ?_) (hP.trans (tsum_congr fun j => ?_))
      · change f k = f ((0 + (k : ℝ) : ℝ) : ℂ)
        rw [zero_add, Complex.ofReal_intCast]
      · rw [QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one]
    rw [h1]
    exact hsumm.hasSum
  have hmain := norm_sub_zero_le_of_hasSum hq0 hq1 hbound' hs
  have hzero : 𝓕 (G : ℝ → ℂ) ((0 : ℤ) : ℝ) = ∫ x : ℝ, f x := by
    rw [hFT]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp
  rw [hzero] at hmain
  refine hmain.trans_eq ?_
  have hE := Real.exp_pos (2 * π * a)
  have hE1 : Real.exp (2 * π * a) - 1 ≠ 0 :=
    (sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity))).ne'
  rw [Real.exp_neg]
  field_simp

/-- Let `a > 0` and `M ≥ 0`, and let `f` be holomorphic in the strip `|Im z| < a`. For each `b` in
`(0, a)` let `f(x + iy) → 0` as `|x| → ∞`, uniformly for `|y| ≤ b`. For each real `b` with `|b| < a`
let `∫ |f(x + ib)| dx ≤ M`. Then for each `h > 0` the sums `∑_{k=-K}^{L} f(kh)` have a limit as
`K, L → ∞`, and `|h ∑_k f(kh) - ∫ f(x) dx| ≤ 2M / (e^{2πa/h} - 1)`. -/
@[book "thm:eums-trapezoid-line"]
theorem eums_trapezoid_line {a M : ℝ} (ha : 0 < a) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | |z.im| < a})
    (h0 : ∀ b : ℝ, 0 < b → b < a → ∀ ε : ℝ, 0 < ε →
      ∃ R : ℝ, ∀ z : ℂ, |z.im| ≤ b → R ≤ |z.re| → ‖f z‖ ≤ ε)
    (hi : ∀ b : ℝ, |b| < a → Integrable fun x : ℝ => f (x + b * Complex.I))
    (hM : ∀ b : ℝ, |b| < a → ∫ x : ℝ, ‖f (x + b * Complex.I)‖ ≤ M) {h : ℝ} (hh : 0 < h) :
    ∃ S : ℂ, Tendsto (fun p : ℕ × ℕ => ∑ k ∈ Finset.Icc (-(p.1 : ℤ)) p.2, f (k * h)) atTop (𝓝 S) ∧
      ‖h * S - ∫ x : ℝ, f x‖ ≤ 2 * M / (Real.exp (2 * π * a / h) - 1) := by
  have hstrip {b : ℝ} (hb : |b| < a / h) : |h * b| < a := by
    rw [abs_mul, abs_of_pos hh, mul_comm]
    exact (lt_div_iff₀ hh).1 hb
  have hrw (x b : ℝ) : (h : ℂ) * (x + b * Complex.I) =
      ((h * x : ℝ) : ℂ) + ((h * b : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have s1 : DifferentiableOn ℂ (fun z : ℂ => f (h * z)) {z : ℂ | |z.im| < a / h} := by
    refine hf.comp (by fun_prop) fun z hz => ?_
    have : ((h : ℂ) * z).im = h * z.im := by simp
    change |((h : ℂ) * z).im| < a
    rw [this]
    exact hstrip hz
  have s2 : ∀ b : ℝ, 0 < b → b < a / h → ∀ ε : ℝ, 0 < ε →
      ∃ R : ℝ, ∀ z : ℂ, |z.im| ≤ b → R ≤ |z.re| → ‖f (h * z)‖ ≤ ε := by
    intro b hb0 hb ε hε
    obtain ⟨R, hR⟩ := h0 (h * b) (mul_pos hh hb0) (by
      rw [mul_comm]
      exact (lt_div_iff₀ hh).1 hb) ε hε
    refine ⟨R / h, fun z hz1 hz2 => hR _ ?_ ?_⟩
    · have : ((h : ℂ) * z).im = h * z.im := by simp
      rw [this, abs_mul, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left hz1 hh.le
    · have : ((h : ℂ) * z).re = h * z.re := by simp
      rw [this, abs_mul, abs_of_pos hh, mul_comm]
      exact (div_le_iff₀ hh).1 hz2
  have s3 : ∀ b : ℝ, |b| < a / h → Integrable fun x : ℝ => f (h * (x + b * Complex.I)) := by
    intro b hb
    simp only [hrw]
    exact (hi _ (hstrip hb)).comp_mul_left' hh.ne'
  have s4 : ∀ b : ℝ, |b| < a / h → ∫ x : ℝ, ‖f (h * (x + b * Complex.I))‖ ≤ h⁻¹ * M := by
    intro b hb
    simp only [hrw]
    have h1 := Measure.integral_comp_mul_left
      (fun x : ℝ => ‖f (x + ((h * b : ℝ) : ℂ) * Complex.I)‖) h
    rw [abs_of_pos (inv_pos.2 hh), smul_eq_mul] at h1
    refine h1.trans_le ?_
    exact mul_le_mul_of_nonneg_left (hM _ (hstrip hb)) (inv_pos.2 hh).le
  obtain ⟨S, hS, hle⟩ := trapezoid_line_one (a := a / h) (M := h⁻¹ * M) (f := fun z => f (h * z))
    (div_pos ha hh) s1 s2 s3 s4
  refine ⟨S, ?_, ?_⟩
  · have h1 : Tendsto (fun s : Finset ℤ => ∑ k ∈ s, f (h * k)) atTop (𝓝 S) := by
      simpa only [HasSum, SummationFilter.unconditional_filter] using hS
    have h2 : Tendsto (fun p : ℕ × ℕ => Finset.Icc (-(p.1 : ℤ)) p.2) atTop atTop := by
      refine tendsto_atTop_finset_of_monotone (fun p q hpq => ?_) fun k => ?_
      · have e1 := hpq.1
        have e2 := hpq.2
        exact Finset.Icc_subset_Icc (by lia) (by lia)
      · exact ⟨(k.natAbs, k.natAbs), Finset.mem_Icc.2 ⟨by lia, by lia⟩⟩
    refine (h1.comp h2).congr fun p => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  · have h1 : ∫ x : ℝ, f (h * x) = (h : ℂ)⁻¹ * ∫ x : ℝ, f x := by
      have := Measure.integral_comp_mul_left (fun x : ℝ => f x) h
      rw [abs_of_pos (inv_pos.2 hh)] at this
      simp only [Complex.ofReal_mul] at this
      rw [this, Complex.real_smul, Complex.ofReal_inv]
    rw [h1] at hle
    have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
    have h2 : (h : ℂ) * S - ∫ x : ℝ, f x = h * (S - (h : ℂ)⁻¹ * ∫ x : ℝ, f x) := by
      rw [mul_sub, mul_inv_cancel_left₀ hh0]
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    refine (mul_le_mul_of_nonneg_left hle hh.le).trans_eq ?_
    rw [← mul_div_assoc (2 * π) a h]
    field_simp

end Math3.N23
