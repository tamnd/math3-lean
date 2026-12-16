/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.MGFAnalytic
import Math3.P1.Ch03RandomVariables
import Math3.P1.Ch04Expectation

/-!
# P1 Chapter 9: Generating functions and transforms

This module states and proves the results of Chapter 9 of the volume P1. A probability space is a
measurable space `Ω` with a measure `P` and `[IsProbabilityMeasure P]`, and a count is a
measurable function `X : Ω → ℕ`.

* `gfSeries c s = ∑ c_k s^k` is a power series, `gfProb P X k = P(X = k)`, and `gfPgf P X` is the
  probability generating function of a count. `GfPgfConverges` says that its series converges
  absolutely. The pgf is a power series with coefficients in `[0, 1]`, so it is smooth on
  `(-1, 1)`, and its properties, its limit at 1 and its derivatives at 1 give the law and the
  factorial moments.
* The pgf of a sum of independent counts is the product of the pgfs, and the pgf of a random sum
  is a composition of pgfs.
* The branching process: `GfBranching` and `gfGeneration` give the generations, `gfExtinction` the
  extinction probability. The pgf of generation `n` is the `n`-th iterate of the offspring pgf,
  and the extinction probability is the smallest fixed point of the offspring pgf in `[0, 1]`.
  `gfBranchingFreq` is the simulation of the extinction frequency.
* `gfMgf P X` is the moment generating function, equal to Mathlib's `mgf X P`. The normal mgf,
  the moments as the coefficients of the mgf, the mgf of a sum of independent variables, and the
  uniqueness of the law with a given mgf.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Math3.P1

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Probability generating functions -/

/-- The power series `∑ c_k s^k` with coefficients `c`, summed with `tsum`. -/
noncomputable def gfSeries (c : ℕ → ℝ) (s : ℝ) : ℝ := ∑' k, c k * s ^ k

/-- The probability `P(X = k)` of a random variable `X` with values in `ℕ`. -/
noncomputable def gfProb (P : Measure Ω) (X : Ω → ℕ) (k : ℕ) : ℝ := P.real (X ⁻¹' {k})

/-- Definition (probability generating function). Let `X` take values in `{0, 1, 2, ...}` with
`p_k = P(X = k)`. Its probability generating function is
`G_X(s) = E[s^X] = ∑_{k ≥ 0} p_k s^k` for every real `s` where the series converges absolutely.

In Lean: `gfPgf P X s` is the sum `∑' k, p_k * s ^ k`, and `GfPgfConverges P X s` says that the
series converges absolutely at `s`. The theorem `gfPgf_eq_integral` gives `E[s^X]` for `|s| ≤ 1`. -/
@[book "def:pgf"]
noncomputable def gfPgf (P : Measure Ω) (X : Ω → ℕ) : ℝ → ℝ := gfSeries (gfProb P X)

/-- Definition (probability generating function). The series `∑_{k ≥ 0} p_k s^k` converges
absolutely at `s`. -/
@[book "def:pgf"]
def GfPgfConverges (P : Measure Ω) (X : Ω → ℕ) (s : ℝ) : Prop :=
  Summable fun k => ‖gfProb P X k * s ^ k‖

theorem gfProb_nonneg (P : Measure Ω) (X : Ω → ℕ) (k : ℕ) : 0 ≤ gfProb P X k :=
  measureReal_nonneg

theorem gfProb_le_one (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℕ) (k : ℕ) :
    gfProb P X k ≤ 1 :=
  measureReal_le_one

theorem hasSum_gfProb (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) :
    HasSum (gfProb P X) 1 := by
  have h1 : ∑' k, P (X ⁻¹' {k}) = 1 := by
    rw [← measure_iUnion (fun i j hij => Disjoint.preimage _ (by simpa using hij))
      (fun k => hX (measurableSet_singleton k))]
    have : (⋃ k, X ⁻¹' {k}) = univ := by ext ω; simp
    rw [this, measure_univ]
  have hs := ENNReal.summable_toReal (f := fun k => P (X ⁻¹' {k}))
    (by rw [h1]; exact ENNReal.one_ne_top)
  have := hs.hasSum
  rwa [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), h1, ENNReal.toReal_one] at this

theorem summable_gfProb (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hX : Measurable X) : Summable (gfProb P X) :=
  (hasSum_gfProb P hX).summable

theorem gfPgfConverges_of_abs_le_one (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hX : Measurable X) {s : ℝ} (hs : |s| ≤ 1) : GfPgfConverges P X s := by
  refine (summable_gfProb P hX).of_nonneg_of_le (fun k => norm_nonneg _) fun k => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gfProb_nonneg P X k)]
  exact mul_le_of_le_one_right (gfProb_nonneg P X k) (pow_le_one₀ (abs_nonneg s) hs)

theorem gfPgf_eq_integral (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hX : Measurable X) {s : ℝ} (hs : |s| ≤ 1) : gfPgf P X s = ∫ ω, s ^ X ω ∂P := by
  have hint : Integrable (fun k : ℕ => s ^ k) (P.map X) := by
    refine Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (Eventually.of_forall fun k => ?_)
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg s) hs
  rw [← integral_map hX.aemeasurable (Measurable.of_discrete).aestronglyMeasurable,
    integral_countable hint, gfPgf, gfSeries]
  congr 1; ext k
  rw [map_measureReal_apply hX (measurableSet_singleton k), smul_eq_mul]; rfl

/-- Lemma (limit of a power series at one). Let `a_k ≥ 0` and suppose `f(s) = ∑_{k ≥ 0} a_k s^k`
converges for `0 ≤ s < 1`. Then `f(s) → ∑_{k ≥ 0} a_k` as `s ↑ 1`, where the limit may be `+∞`.

In Lean: the values are taken in `[0, ∞]` through `ENNReal.ofReal`, so that the sum
`∑ a_k` may be `∞`. -/
@[book "lem:gf-limit-at-one"]
theorem gf_limit_at_one {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hf : ∀ s ∈ Ico (0 : ℝ) 1, Summable fun k => a k * s ^ k) :
    Tendsto (fun s => ENNReal.ofReal (gfSeries a s)) (𝓝[<] 1)
      (𝓝 (∑' k, ENNReal.ofReal (a k))) := by
  set F : ℝ → ℝ≥0∞ := fun s => ∑' k, ENNReal.ofReal (a k) * ENNReal.ofReal s ^ k with hF
  have hFm : Monotone F := fun s t hst => tsum_le_tsum fun k => by
    gcongr
  have hlim := hFm.tendsto_nhdsLT (1 : ℝ)
  have hsup : sSup (F '' Iio 1) = ∑' k, ENNReal.ofReal (a k) := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨s, hs, rfl⟩
      refine tsum_le_tsum fun k => ?_
      calc ENNReal.ofReal (a k) * ENNReal.ofReal s ^ k ≤ ENNReal.ofReal (a k) * 1 := by
            gcongr
            exact pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 (le_of_lt hs))
        _ = _ := mul_one _
    · rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun n => ?_
      have hg : Continuous fun s : ℝ =>
          ∑ k ∈ Finset.range n, ENNReal.ofReal (a k) * ENNReal.ofReal s ^ k :=
        continuous_finsetSum _ fun k _ =>
          (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
            ((ENNReal.continuous_pow k).comp ENNReal.continuous_ofReal)
      have h1 := (hg.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simp only [ENNReal.ofReal_one, one_pow, mul_one] at h1
      refine le_of_tendsto h1 (eventually_nhdsWithin_of_forall fun s hs => ?_)
      exact (sum_le_tsum _).trans (le_sSup (mem_image_of_mem F hs))
  rw [hsup] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  simp only [hF, gfSeries]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (ha k) (pow_nonneg hs.1.le k))
    (hf s ⟨hs.1.le, hs.2⟩)]
  congr 1; ext k
  rw [ENNReal.ofReal_mul (ha k), ENNReal.ofReal_pow hs.1.le]

/-! ### Power series with bounded coefficients -/

/-- The coefficients `(k + 1) c_{k+1}` of the derivative of the series `∑ c_k s^k`. -/
def gfShift (c : ℕ → ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) * c (k + 1)

theorem gfShift_nonneg {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) (k : ℕ) : 0 ≤ gfShift c k :=
  mul_nonneg (by positivity) (hc (k + 1))

theorem gfSeries_zero (c : ℕ → ℝ) : gfSeries c 0 = c 0 := by
  rw [gfSeries, tsum_eq_single 0 fun k hk => by simp [hk]]
  simp

theorem gf_summable_poly_geom {r : ℝ} (hr0 : 0 < r) (hr : r < 1) (m : ℕ) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ m * r ^ n := by
  have h := (summable_nat_add_iff 1).2
    (summable_pow_mul_geometric_of_norm_lt_one m
      (by rwa [Real.norm_eq_abs, abs_of_pos hr0]) : Summable fun n : ℕ => (n : ℝ) ^ m * r ^ n)
  refine (h.div_const r).congr fun n => ?_
  rw [Nat.cast_add, Nat.cast_one, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr0.ne']

theorem gf_summable_series {c : ℕ → ℝ} {C : ℝ} {d : ℕ}
    (hc : ∀ k, |c k| ≤ C * ((k : ℝ) + 1) ^ d) {s : ℝ} (hs : |s| < 1) :
    Summable fun k => c k * s ^ k := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg (c 0)).trans (hc 0)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (|s| + 1) / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  have hsr : |s| < r := by rw [hr]; linarith
  refine ((gf_summable_poly_geom hr0 hr1 d).mul_left C).of_norm_bounded fun n => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul (hc n) (pow_le_pow_left₀ (abs_nonneg s) hsr.le n) (by positivity)
    (mul_nonneg hC (by positivity))

theorem gf_shift_bound {c : ℕ → ℝ} {C : ℝ} {d : ℕ} (hc : ∀ k, |c k| ≤ C * ((k : ℝ) + 1) ^ d)
    (k : ℕ) : |gfShift c k| ≤ (C * 2 ^ d) * ((k : ℝ) + 1) ^ (d + 1) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg (c 0)).trans (hc 0)
  have h1 := hc (k + 1)
  push_cast at h1
  have h2 : ((k : ℝ) + 1 + 1) ^ d ≤ (2 * ((k : ℝ) + 1)) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith) d
  rw [gfShift, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < k + 1), pow_succ]
  calc ((k : ℝ) + 1) * |c (k + 1)| ≤ ((k : ℝ) + 1) * (C * (2 * ((k : ℝ) + 1)) ^ d) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hC)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem gf_hasDerivAt_series {c : ℕ → ℝ} {C : ℝ} {d : ℕ}
    (hc : ∀ k, |c k| ≤ C * ((k : ℝ) + 1) ^ d) {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (gfSeries c) (gfSeries (gfShift c) s) s := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg (c 0)).trans (hc 0)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (|s| + 1) / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  have hsr : |s| < r := by rw [hr]; linarith
  have hsI : s ∈ Ioo (-r) r := abs_lt.1 hsr
  have hus : Summable fun n : ℕ => C / r * (((n : ℝ) + 1) ^ (d + 1) * r ^ n) :=
    (gf_summable_poly_geom hr0 hr1 (d + 1)).mul_left (C / r)
  have hbound : ∀ (n : ℕ), ∀ y ∈ Ioo (-r) r,
      ‖c n * ((n : ℝ) * y ^ (n - 1))‖ ≤ C / r * (((n : ℝ) + 1) ^ (d + 1) * r ^ n) := by
    intro n y hy
    have hy' : |y| ≤ r := (abs_lt.2 hy).le
    rcases n with _ | k
    · simp only [Nat.cast_zero, zero_mul, mul_zero, norm_zero]
      exact mul_nonneg (div_nonneg hC hr0.le) (by positivity)
    · rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        Nat.abs_cast, Nat.add_sub_cancel]
      have h1 : |c (k + 1)| ≤ C * (((k + 1 : ℕ) : ℝ) + 1) ^ d := hc (k + 1)
      have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by linarith
      have h3 : |y| ^ k ≤ r ^ k := pow_le_pow_left₀ (abs_nonneg y) hy' k
      have hrhs : C / r * ((((k + 1 : ℕ) : ℝ) + 1) ^ (d + 1) * r ^ (k + 1)) =
          C * (((k + 1 : ℕ) : ℝ) + 1) ^ d * ((((k + 1 : ℕ) : ℝ) + 1) * r ^ k) := by
        rw [div_mul_eq_mul_div, div_eq_iff hr0.ne']; ring
      rw [hrhs]
      exact mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity)) (by positivity)
        (mul_nonneg hC (by positivity))
  have hg : ∀ (n : ℕ), ∀ y ∈ Ioo (-r) r,
      HasDerivAt (fun z => c n * z ^ n) (c n * ((n : ℝ) * y ^ (n - 1))) y :=
    fun n y _ => (hasDerivAt_pow n y).const_mul (c n)
  have hD := hasDerivAt_tsum_of_isPreconnected hus isOpen_Ioo isPreconnected_Ioo hg hbound hsI
    (gf_summable_series hc hs) hsI
  have hds : Summable fun n : ℕ => c n * ((n : ℝ) * s ^ (n - 1)) :=
    hus.of_norm_bounded fun n => hbound n s hsI
  have h0 : ∑' n : ℕ, c n * ((n : ℝ) * s ^ (n - 1)) = gfSeries (gfShift c) s := by
    rw [tsum_eq_zero_add' (f := fun n : ℕ => c n * ((n : ℝ) * s ^ (n - 1)))
      ((summable_nat_add_iff 1).2 hds)]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel]
    exact tsum_congr fun k => by rw [gfShift]; ring
  rw [h0] at hD
  exact hD

theorem gf_hasFPowerSeriesOnBall {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1) :
    HasFPowerSeriesOnBall (gfSeries c) (FormalMultilinearSeries.ofScalars ℝ c) 0 1 := by
  have hr : ((1 : ℝ≥0) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius :=
    (FormalMultilinearSeries.ofScalars ℝ c).le_radius_of_bound 1 fun n => by
      rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one,
        Real.norm_eq_abs]
      exact hc n
  rw [ENNReal.coe_one] at hr
  have h := ((FormalMultilinearSeries.ofScalars ℝ c).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one hr)).mono zero_lt_one hr
  have he : (FormalMultilinearSeries.ofScalars ℝ c).sum = gfSeries c := by
    ext s
    have := congrFun (FormalMultilinearSeries.ofScalarsSum_eq_tsum (E := ℝ) c) s
    rw [FormalMultilinearSeries.ofScalarsSum] at this
    simp only [this, gfSeries, smul_eq_mul]
  rwa [he] at h

theorem gf_analyticOnNhd {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1) :
    AnalyticOnNhd ℝ (gfSeries c) (Ioo (-1) 1) := fun y hy =>
  (gf_hasFPowerSeriesOnBall hc).analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, ENNReal.ofReal_lt_one]
    exact abs_lt.2 hy)

theorem gf_coeff {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1) (k : ℕ) :
    c k = iteratedDeriv k (gfSeries c) 0 / k.factorial := by
  have h := (gf_hasFPowerSeriesOnBall hc).factorial_smul 1 k
  rw [FormalMultilinearSeries.ofScalars_apply_eq, ← iteratedDeriv_eq_iteratedFDeriv] at h
  rw [← h, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))]

theorem gf_abs_gfProb_le (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℕ) (k : ℕ) :
    |gfProb P X k| ≤ 1 := by
  rw [abs_of_nonneg (gfProb_nonneg P X k)]; exact gfProb_le_one P X k

theorem gf_lintegral_nat (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hX : Measurable X) (f : ℕ → ℝ≥0∞) :
    ∫⁻ ω, f (X ω) ∂P = ∑' k, f k * ENNReal.ofReal (gfProb P X k) := by
  rw [← lintegral_map (Measurable.of_discrete) hX, lintegral_countable']
  refine tsum_congr fun k => ?_
  rw [Measure.map_apply hX (measurableSet_singleton k), gfProb, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem gf_tendsto_real {f : ℝ → ℝ} {a : ℝ} (hf : ∀ᶠ s in 𝓝[<] 1, 0 ≤ f s) (ha : 0 ≤ a)
    (h : Tendsto (fun s => ENNReal.ofReal (f s)) (𝓝[<] 1) (𝓝 (ENNReal.ofReal a))) :
    Tendsto f (𝓝[<] 1) (𝓝 a) := by
  have := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  rw [ENNReal.toReal_ofReal ha] at this
  refine this.congr' ?_
  filter_upwards [hf] with s hs
  simp [ENNReal.toReal_ofReal hs]

/-- Proposition (properties of the pgf). Let `X` take values in `{0, 1, 2, ...}`.
1. `G_X(0) = p_0` and `G_X(1) = 1`; on `[0, 1]` the function `G_X` is increasing, convex and
   continuous, with values in `[p_0, 1]`.
2. `G_X` has derivatives of all orders on `(-1, 1)`, and `p_k = G_X^{(k)}(0) / k!` for every `k`.
3. If `G_X(s) = G_Y(s)` for all `s` in some interval `[0, ε)` with `ε > 0`, then `X` and `Y` have
   the same distribution.

In Lean: the third part takes `Y` on a probability space `(Ω', P')` and concludes that the laws
`P.map X` and `P'.map Y` on `ℕ` are equal. -/
@[book "prop:gf-pgf-properties"]
theorem gf_pgf_properties {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hX : Measurable X) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] :
    (gfPgf P X 0 = gfProb P X 0 ∧ gfPgf P X 1 = 1 ∧ MonotoneOn (gfPgf P X) (Icc 0 1) ∧
      ConvexOn ℝ (Icc 0 1) (gfPgf P X) ∧ ContinuousOn (gfPgf P X) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, gfPgf P X s ∈ Icc (gfProb P X 0) 1) ∧
    (ContDiffOn ℝ (⊤ : ℕ∞) (gfPgf P X) (Ioo (-1) 1) ∧
      ∀ k, gfProb P X k = iteratedDeriv k (gfPgf P X) 0 / k.factorial) ∧
    ∀ {Y : Ω' → ℕ}, Measurable Y → ∀ ε > 0, (∀ s ∈ Ico 0 ε, gfPgf P X s = gfPgf P' Y s) →
      P.map X = P'.map Y := by
  have hp0 := gfProb_nonneg P X
  have hsum : ∀ s ∈ Icc (0 : ℝ) 1, Summable fun k => gfProb P X k * s ^ k := fun s hs =>
    (gfPgfConverges_of_abs_le_one P hX (by rw [abs_of_nonneg hs.1]; exact hs.2)).of_norm
  have hG0 : gfPgf P X 0 = gfProb P X 0 := gfSeries_zero _
  have hG1 : gfPgf P X 1 = 1 := by
    change ∑' k, gfProb P X k * 1 ^ k = 1
    simp only [one_pow, mul_one]
    exact (hasSum_gfProb P hX).tsum_eq
  have hmono : MonotoneOn (gfPgf P X) (Icc 0 1) := fun s hs t ht hst =>
    Summable.tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hst k) (hp0 k))
      (hsum s hs) (hsum t ht)
  have hconv : ConvexOn ℝ (Icc 0 1) (gfPgf P X) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy : a * x + b * y ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1) hx hy ha hb hab
    simp only [smul_eq_mul]
    change ∑' k, gfProb P X k * (a * x + b * y) ^ k ≤
      a * ∑' k, gfProb P X k * x ^ k + b * ∑' k, gfProb P X k * y ^ k
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add ((hsum x hx).mul_left a) ((hsum y hy).mul_left b)]
    refine Summable.tsum_le_tsum (fun k => ?_) (hsum _ hxy)
      (((hsum x hx).mul_left a).add ((hsum y hy).mul_left b))
    have := (convexOn_pow k).2 (mem_Ici.2 hx.1) (mem_Ici.2 hy.1) ha hb hab
    simp only [smul_eq_mul] at this
    calc gfProb P X k * (a * x + b * y) ^ k ≤ gfProb P X k * (a * x ^ k + b * y ^ k) :=
          mul_le_mul_of_nonneg_left this (hp0 k)
      _ = _ := by ring
  have hcont : ContinuousOn (gfPgf P X) (Icc 0 1) := by
    change ContinuousOn (fun s => ∑' k, gfProb P X k * s ^ k) (Icc 0 1)
    refine continuousOn_tsum (fun k => (continuous_const.mul (continuous_pow k)).continuousOn)
      (summable_gfProb P hX) fun k s hs => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp0 k),
      abs_of_nonneg hs.1]
    exact mul_le_of_le_one_right (hp0 k) (pow_le_one₀ hs.1 hs.2)
  have hcoef : ∀ k, gfProb P X k = iteratedDeriv k (gfPgf P X) 0 / k.factorial :=
    gf_coeff (gf_abs_gfProb_le P X)
  refine ⟨⟨hG0, hG1, hmono, hconv, hcont, fun s hs => ⟨?_, ?_⟩⟩,
    ⟨(gf_analyticOnNhd (gf_abs_gfProb_le P X)).contDiffOn (uniqueDiffOn_Ioo _ _), hcoef⟩, ?_⟩
  · rw [← hG0]; exact hmono (left_mem_Icc.2 zero_le_one) hs hs.1
  · rw [← hG1]; exact hmono hs (right_mem_Icc.2 zero_le_one) hs.2
  intro Y hY ε hε heq
  have hAX := gf_analyticOnNhd (gf_abs_gfProb_le P X)
  have hAY := gf_analyticOnNhd (gf_abs_gfProb_le P' Y)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℝ), gfPgf P X z = gfPgf P' Y z := by
    rw [Filter.frequently_iff_seq_forall]
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min ε 1 := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; exact lt_min hε zero_lt_one
    have hδε : δ ≤ ε := by rw [hδ]; exact min_le_left _ _
    refine ⟨fun n => δ / ((n : ℝ) + 2), ?_, fun n => ?_⟩
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · exact tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      · simp only [mem_compl_iff, mem_singleton_iff]
        positivity
    · have h2 : (1 : ℝ) < n + 2 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      exact heq _ ⟨by positivity, (div_lt_self hδ0 h2).trans_le hδε⟩
  have hEq := hAX.eqOn_of_preconnected_of_frequently_eq hAY isPreconnected_Ioo
    ⟨by norm_num, by norm_num⟩ hfreq
  have hev : gfPgf P X =ᶠ[𝓝 0] gfPgf P' Y :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) hEq
  have hc : ∀ k, gfProb P X k = gfProb P' Y k := fun k => by
    rw [hcoef k, gf_coeff (gf_abs_gfProb_le P' Y) k, hev.iteratedDeriv_eq k]; rfl
  refine Measure.ext_iff_singleton.2 fun k => ?_
  rw [Measure.map_apply hX (measurableSet_singleton k),
    Measure.map_apply hY (measurableSet_singleton k)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 (hc k)

/-- Proposition (moments from the pgf). As `s ↑ 1`, `G_X'(s) → E[X]` and
`G_X''(s) → E[X(X - 1)]`, where the limits may be `+∞`. If `E[X²] < ∞`, then
`Var(X) = G_X''(1) + G_X'(1) - G_X'(1)²`, with `G_X'(1)` and `G_X''(1)` the limits from the left.

In Lean: the first two limits are taken in `[0, ∞]` through `ENNReal.ofReal`. Under `E[X²] < ∞`
the third part gives the limits `E[X]` and `E[X(X - 1)]` in `ℝ` and the formula for the
variance. -/
@[book "prop:gf-pgf-moments"]
theorem gf_pgf_moments {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) :
    Tendsto (fun s => ENNReal.ofReal (deriv (gfPgf P X) s)) (𝓝[<] 1)
      (𝓝 (∫⁻ ω, (X ω : ℝ≥0∞) ∂P)) ∧
    Tendsto (fun s => ENNReal.ofReal (deriv (deriv (gfPgf P X)) s)) (𝓝[<] 1)
      (𝓝 (∫⁻ ω, ((X ω * (X ω - 1) : ℕ) : ℝ≥0∞) ∂P)) ∧
    (MemLp (fun ω => (X ω : ℝ)) 2 P →
      Tendsto (deriv (gfPgf P X)) (𝓝[<] 1) (𝓝 (P[fun ω => (X ω : ℝ)])) ∧
      Tendsto (deriv (deriv (gfPgf P X))) (𝓝[<] 1)
        (𝓝 (P[fun ω => ((X ω * (X ω - 1) : ℕ) : ℝ)])) ∧
      variance (fun ω => (X ω : ℝ)) P =
        P[fun ω => ((X ω * (X ω - 1) : ℕ) : ℝ)] + P[fun ω => (X ω : ℝ)] -
          P[fun ω => (X ω : ℝ)] ^ 2) := by
  have hp0 := gfProb_nonneg P X
  have hpb : ∀ k, |gfProb P X k| ≤ 1 * ((k : ℝ) + 1) ^ 0 := fun k => by
    rw [pow_zero, mul_one]; exact gf_abs_gfProb_le P X k
  have hb1 := gf_shift_bound hpb
  have hb2 := gf_shift_bound hb1
  have hq0 := gfShift_nonneg hp0
  have hr0 := gfShift_nonneg hq0
  have hD1 : ∀ s ∈ Ioo (-1 : ℝ) 1, deriv (gfPgf P X) s = gfSeries (gfShift (gfProb P X)) s :=
    fun s hs => (gf_hasDerivAt_series hpb (abs_lt.2 hs)).deriv
  have hD2 : ∀ s ∈ Ioo (-1 : ℝ) 1,
      deriv (deriv (gfPgf P X)) s = gfSeries (gfShift (gfShift (gfProb P X))) s := by
    intro s hs
    rw [Filter.EventuallyEq.deriv_eq (f := gfSeries (gfShift (gfProb P X)))
      (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) hD1)]
    exact (gf_hasDerivAt_series hb1 (abs_lt.2 hs)).deriv
  have hE1 : ∫⁻ ω, (X ω : ℝ≥0∞) ∂P = ∑' k, ENNReal.ofReal (gfShift (gfProb P X) k) := by
    have := gf_lintegral_nat P hX (fun k => (k : ℝ≥0∞))
    rw [this, tsum_eq_zero_add' CompleteLattice.summable]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine tsum_congr fun k => ?_
    rw [gfShift, ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← ENNReal.ofReal_natCast]
    congr 1
    norm_cast
  have hE2 : ∫⁻ ω, ((X ω * (X ω - 1) : ℕ) : ℝ≥0∞) ∂P =
      ∑' k, ENNReal.ofReal (gfShift (gfShift (gfProb P X)) k) := by
    have := gf_lintegral_nat P hX (fun k => ((k * (k - 1) : ℕ) : ℝ≥0∞))
    rw [this, tsum_eq_zero_add' CompleteLattice.summable,
      tsum_eq_zero_add' CompleteLattice.summable]
    simp only [zero_mul, Nat.cast_zero, zero_add, Nat.sub_self, mul_zero]
    refine tsum_congr fun k => ?_
    rw [gfShift, gfShift, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← ENNReal.ofReal_natCast]
    congr 1
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hT1 : Tendsto (fun s => ENNReal.ofReal (deriv (gfPgf P X) s)) (𝓝[<] 1)
      (𝓝 (∫⁻ ω, (X ω : ℝ≥0∞) ∂P)) := by
    rw [hE1]
    refine (gf_limit_at_one hq0 (fun s hs => gf_summable_series hb1
      (by rw [abs_of_nonneg hs.1]; exact hs.2))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with s hs
    rw [hD1 s hs]
  have hT2 : Tendsto (fun s => ENNReal.ofReal (deriv (deriv (gfPgf P X)) s)) (𝓝[<] 1)
      (𝓝 (∫⁻ ω, ((X ω * (X ω - 1) : ℕ) : ℝ≥0∞) ∂P)) := by
    rw [hE2]
    refine (gf_limit_at_one hr0 (fun s hs => gf_summable_series hb2
      (by rw [abs_of_nonneg hs.1]; exact hs.2))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with s hs
    rw [hD2 s hs]
  refine ⟨hT1, hT2, fun hX2 => ?_⟩
  have hint1 : Integrable (fun ω => (X ω : ℝ)) P := hX2.integrable one_le_two
  have hint2 : Integrable (fun ω => (X ω : ℝ) ^ 2) P := hX2.integrable_sq
  have hcast : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) ^ 2 - n := by
    intro n
    rcases n with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring
  have hint3 : Integrable (fun ω => ((X ω * (X ω - 1) : ℕ) : ℝ)) P :=
    (hint2.sub hint1).congr (Eventually.of_forall fun ω => (hcast (X ω)).symm)
  have hm1 : ∫⁻ ω, (X ω : ℝ≥0∞) ∂P = ENNReal.ofReal (P[fun ω => (X ω : ℝ)]) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint1
      (Eventually.of_forall fun ω => Nat.cast_nonneg (X ω))]
    simp only [ENNReal.ofReal_natCast]
  have hm2 : ∫⁻ ω, ((X ω * (X ω - 1) : ℕ) : ℝ≥0∞) ∂P =
      ENNReal.ofReal (P[fun ω => ((X ω * (X ω - 1) : ℕ) : ℝ)]) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint3
      (Eventually.of_forall fun ω => Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  have hpos : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)
  refine ⟨gf_tendsto_real ?_ (integral_nonneg fun ω => Nat.cast_nonneg _) (hm1 ▸ hT1),
    gf_tendsto_real ?_ (integral_nonneg fun ω => Nat.cast_nonneg _) (hm2 ▸ hT2), ?_⟩
  · filter_upwards [hpos] with s hs
    rw [hD1 s ⟨by linarith [hs.1], hs.2⟩]
    exact tsum_nonneg fun k => mul_nonneg (hq0 k) (pow_nonneg hs.1.le k)
  · filter_upwards [hpos] with s hs
    rw [hD2 s ⟨by linarith [hs.1], hs.2⟩]
    exact tsum_nonneg fun k => mul_nonneg (hr0 k) (pow_nonneg hs.1.le k)
  · have hE : P[fun ω => ((X ω * (X ω - 1) : ℕ) : ℝ)] =
        P[fun ω => (X ω : ℝ) ^ 2] - P[fun ω => (X ω : ℝ)] := by
      simp_rw [hcast]; exact integral_sub hint2 hint1
    rw [variance_eq_sub hX2, hE, sub_add_cancel]
    rfl

/-! ### Sums of independent variables -/

theorem gfPgf_zero (P : Measure Ω) [IsProbabilityMeasure P] (s : ℝ) :
    gfPgf P (0 : Ω → ℕ) s = 1 := by
  change ∑' k, gfProb P 0 k * s ^ k = 1
  rw [tsum_eq_single 0 fun k hk => ?_]
  · have h0 : (0 : Ω → ℕ) ⁻¹' {0} = univ := by ext ω; simp
    simp [gfProb, h0]
  · have hk' : (0 : Ω → ℕ) ⁻¹' {k} = ∅ := by ext ω; simp [Ne.symm hk]
    simp [gfProb, hk']

theorem gf_measurable_finset_sum {ι : Type*} {X : ι → Ω → ℕ} (hX : ∀ i, Measurable (X i))
    (S : Finset ι) : Measurable (∑ i ∈ S, X i) := by
  have h : (∑ i ∈ S, X i) = fun ω => ∑ i ∈ S, X i ω := by ext ω; simp [Finset.sum_apply]
  rw [h]; exact Finset.measurable_sum S fun i _ => hX i

theorem gfProb_add (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℕ} (hX : Measurable X)
    (hY : Measurable Y) (hXY : IndepFun X Y P) (n : ℕ) :
    gfProb P (X + Y) n = ∑ kl ∈ Finset.antidiagonal n, gfProb P X kl.1 * gfProb P Y kl.2 := by
  have hset : (X + Y) ⁻¹' {n} =
      ⋃ kl ∈ Finset.antidiagonal n, (X ⁻¹' {kl.1} ∩ Y ⁻¹' {kl.2}) := by
    ext ω
    simp only [mem_preimage, Pi.add_apply, mem_singleton_iff, mem_iUnion, mem_inter_iff,
      Finset.mem_antidiagonal, exists_prop]
    constructor
    · intro h; exact ⟨(X ω, Y ω), h, rfl, rfl⟩
    · rintro ⟨kl, hkl, h1, h2⟩; rw [h1, h2]; exact hkl
  have hdisj : (Finset.antidiagonal n : Set (ℕ × ℕ)).PairwiseDisjoint
      fun kl => X ⁻¹' {kl.1} ∩ Y ⁻¹' {kl.2} := by
    intro kl _ kl' _ hne
    refine Set.disjoint_left.2 fun ω h1 h2 => hne (Prod.ext ?_ ?_)
    · exact (show X ω = kl.1 from h1.1).symm.trans (show X ω = kl'.1 from h2.1)
    · exact (show Y ω = kl.2 from h1.2).symm.trans (show Y ω = kl'.2 from h2.2)
  rw [gfProb, hset, measureReal_def, measure_biUnion_finset hdisj fun kl _ =>
    (hX (measurableSet_singleton _)).inter (hY (measurableSet_singleton _)),
    ENNReal.toReal_sum fun kl _ => measure_ne_top _ _]
  refine Finset.sum_congr rfl fun kl _ => ?_
  rw [hXY.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
    (measurableSet_singleton _), ENNReal.toReal_mul]
  rfl

/-- Theorem (pgf of a sum of independent variables). If `X` and `Y` are independent with values
in `{0, 1, 2, ...}`, then `G_{X+Y}(s) = G_X(s) G_Y(s)` wherever both series converge absolutely,
in particular for `|s| ≤ 1`.

In Lean: the first part also gives the absolute convergence of the series of `X + Y`. -/
@[book "thm:pgf-sum-independent"]
theorem gf_pgf_sum_independent {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℕ}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P) :
    (∀ s, GfPgfConverges P X s → GfPgfConverges P Y s →
      GfPgfConverges P (X + Y) s ∧ gfPgf P (X + Y) s = gfPgf P X s * gfPgf P Y s) ∧
    ∀ s, |s| ≤ 1 → gfPgf P (X + Y) s = gfPgf P X s * gfPgf P Y s := by
  have key : ∀ s, GfPgfConverges P X s → GfPgfConverges P Y s →
      GfPgfConverges P (X + Y) s ∧ gfPgf P (X + Y) s = gfPgf P X s * gfPgf P Y s := by
    intro s hsX hsY
    have hsX' : Summable fun k => ‖gfProb P X k * s ^ k‖ := hsX
    have hsY' : Summable fun k => ‖gfProb P Y k * s ^ k‖ := hsY
    have hterm : ∀ n, gfProb P (X + Y) n * s ^ n = ∑ kl ∈ Finset.antidiagonal n,
        (gfProb P X kl.1 * s ^ kl.1) * (gfProb P Y kl.2 * s ^ kl.2) := by
      intro n
      rw [gfProb_add P hX hY hXY n, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      rw [← Finset.mem_antidiagonal.1 hkl, pow_add]; ring
    refine ⟨?_, ?_⟩
    · change Summable fun n => ‖gfProb P (X + Y) n * s ^ n‖
      simp_rw [hterm]
      exact summable_norm_sum_mul_antidiagonal_of_summable_norm
        (f := fun k => gfProb P X k * s ^ k) (g := fun k => gfProb P Y k * s ^ k) hsX' hsY'
    · change ∑' n, gfProb P (X + Y) n * s ^ n =
        (∑' n, gfProb P X n * s ^ n) * ∑' n, gfProb P Y n * s ^ n
      rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (f := fun k => gfProb P X k * s ^ k) (g := fun k => gfProb P Y k * s ^ k) hsX' hsY']
      exact tsum_congr hterm
  exact ⟨key, fun s hs => (key s (gfPgfConverges_of_abs_le_one P hX hs)
    (gfPgfConverges_of_abs_le_one P hY hs)).2⟩

theorem gf_pgf_finset_sum {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*}
    {X : ι → Ω → ℕ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) {s : ℝ} (hs : |s| ≤ 1)
    (S : Finset ι) : gfPgf P (∑ i ∈ S, X i) s = ∏ i ∈ S, gfPgf P (X i) s := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [gfPgf_zero]
  · intro a S ha ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
    exact (gf_pgf_sum_independent (hX a) (gf_measurable_finset_sum hX S)
      (hind.indepFun_finsetSum_of_notMem hX ha).symm).2 s hs

/-- Corollary (pgf of a sum of many independent variables). If `X_1, ..., X_n` are independent
with values in `{0, 1, 2, ...}`, then `G_{X_1 + ... + X_n}(s) = ∏_{i=1}^n G_{X_i}(s)` for
`|s| ≤ 1`. If they all have the same pgf `G`, then `G_{X_1 + ... + X_n}(s) = G(s)^n`.

In Lean: the variables are indexed by `Fin n`. -/
@[book "cor:gf-pgf-sum-many"]
theorem gf_pgf_sum_many {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℕ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) {s : ℝ} (hs : |s| ≤ 1) :
    gfPgf P (∑ i, X i) s = ∏ i, gfPgf P (X i) s ∧
    ∀ G : ℝ → ℝ, (∀ i, gfPgf P (X i) = G) → gfPgf P (∑ i, X i) s = G s ^ n := by
  have h := gf_pgf_finset_sum hX hind hs Finset.univ
  refine ⟨h, fun G hG => ?_⟩
  rw [h]
  simp [hG]

theorem gf_random_sum_prob {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ}
    {X : ℕ → Ω → ℕ} (hN : Measurable N) (hX : ∀ i, Measurable (X i))
    (hindN : ∀ n, IndepFun N (∑ i ∈ Finset.range n, X i) P) (k : ℕ) :
    gfProb P (fun ω => ∑ i ∈ Finset.range (N ω), X i ω) k =
      ∑' n, gfProb P N n * gfProb P (∑ i ∈ Finset.range n, X i) k := by
  have hSm : ∀ n, Measurable (∑ i ∈ Finset.range n, X i) :=
    fun n => gf_measurable_finset_sum hX _
  have hset : (fun ω => ∑ i ∈ Finset.range (N ω), X i ω) ⁻¹' {k} =
      ⋃ n, (N ⁻¹' {n} ∩ (∑ i ∈ Finset.range n, X i) ⁻¹' {k}) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff]
    constructor
    · intro h; exact ⟨N ω, rfl, by rw [Finset.sum_apply]; exact h⟩
    · rintro ⟨n, hn, h⟩; rw [Finset.sum_apply] at h; rw [hn]; exact h
  have hdisj : Pairwise (Function.onFun Disjoint
      fun n => N ⁻¹' {n} ∩ (∑ i ∈ Finset.range n, X i) ⁻¹' {k}) := fun n m hnm =>
    Set.disjoint_left.2 fun ω h1 h2 =>
      hnm ((show N ω = n from h1.1).symm.trans (show N ω = m from h2.1))
  rw [gfProb, hset, measureReal_def, measure_iUnion hdisj fun n =>
    (hN (measurableSet_singleton n)).inter (hSm n (measurableSet_singleton k)),
    ENNReal.tsum_toReal_eq fun _ => measure_ne_top _ _]
  refine tsum_congr fun n => ?_
  rw [(hindN n).measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
    (measurableSet_singleton _), ENNReal.toReal_mul]
  rfl

theorem gf_random_sum_core {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ}
    {X : ℕ → Ω → ℕ} (hN : Measurable N) (hX : ∀ i, Measurable (X i))
    (hindN : ∀ n, IndepFun N (∑ i ∈ Finset.range n, X i) P) {s g : ℝ} (hs : |s| ≤ 1)
    (hSpgf : ∀ n, gfPgf P (∑ i ∈ Finset.range n, X i) s = g ^ n) :
    gfPgf P (fun ω => ∑ i ∈ Finset.range (N ω), X i ω) s = gfPgf P N g := by
  have hSm : ∀ n, Measurable (∑ i ∈ Finset.range n, X i) :=
    fun n => gf_measurable_finset_sum hX _
  have hprob := gf_random_sum_prob hN hX hindN
  have habs : ∀ n, GfPgfConverges P (∑ i ∈ Finset.range n, X i) s :=
    fun n => gfPgfConverges_of_abs_le_one P (hSm n) hs
  have hF : Summable (Function.uncurry fun (n k : ℕ) =>
      gfProb P N n * (gfProb P (∑ i ∈ Finset.range n, X i) k * s ^ k)) := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => ((habs n).mul_left ‖gfProb P N n‖).congr fun k => by
      simp only [Function.uncurry_apply_pair, norm_mul], ?_⟩
    refine (summable_gfProb P hN).of_nonneg_of_le
      (fun n => tsum_nonneg fun _ => norm_nonneg _) fun n => ?_
    simp only [Function.uncurry_apply_pair, norm_mul]
    rw [tsum_mul_left, Real.norm_eq_abs, abs_of_nonneg (gfProb_nonneg _ _ _)]
    refine mul_le_of_le_one_right (gfProb_nonneg _ _ _) ?_
    calc ∑' k, ‖gfProb P (∑ i ∈ Finset.range n, X i) k‖ * ‖s ^ k‖
        ≤ ∑' k, gfProb P (∑ i ∈ Finset.range n, X i) k := by
          refine Summable.tsum_le_tsum (fun k => ?_) ((habs n).congr fun k => norm_mul _ _)
            (summable_gfProb P (hSm n))
          rw [Real.norm_eq_abs, abs_of_nonneg (gfProb_nonneg _ _ _), norm_pow, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (gfProb_nonneg _ _ _) (pow_le_one₀ (abs_nonneg s) hs)
      _ = 1 := (hasSum_gfProb P (hSm n)).tsum_eq
  change ∑' k, gfProb P (fun ω => ∑ i ∈ Finset.range (N ω), X i ω) k * s ^ k =
    ∑' n, gfProb P N n * g ^ n
  calc ∑' k, gfProb P (fun ω => ∑ i ∈ Finset.range (N ω), X i ω) k * s ^ k
      = ∑' k, ∑' n, gfProb P N n * (gfProb P (∑ i ∈ Finset.range n, X i) k * s ^ k) :=
        tsum_congr fun k => by
          rw [hprob k, ← tsum_mul_right]; exact tsum_congr fun n => by ring
    _ = ∑' n, ∑' k, gfProb P N n * (gfProb P (∑ i ∈ Finset.range n, X i) k * s ^ k) :=
        hF.tsum_comm
    _ = ∑' n, gfProb P N n * g ^ n :=
        tsum_congr fun n => by rw [tsum_mul_left, ← hSpgf n]; rfl

/-- Proposition (random sums). Let `X_1, X_2, ...` have common pgf `G_X`, let `N` take values in
`{0, 1, 2, ...}` with pgf `G_N`, and suppose that `N, X_1, X_2, ...` are independent. Let
`S = X_1 + ... + X_N`, with `S = 0` when `N = 0`. Then `G_S(s) = G_N(G_X(s))` for `|s| ≤ 1`.

In Lean: the variables are `X 0, X 1, ...`, the family `Option.elim i N X` indexed by
`Option ℕ` collects `N` and the `X i` for the independence, and `S ω = ∑_{i < N ω} X i ω`. -/
@[book "prop:gf-random-sum"]
theorem gf_random_sum {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ} {X : ℕ → Ω → ℕ}
    (hN : Measurable N) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun (fun i : Option ℕ => i.elim N X) P)
    (hG : ∀ i, gfPgf P (X i) = gfPgf P (X 0)) {s : ℝ} (hs : |s| ≤ 1) :
    gfPgf P (fun ω => ∑ i ∈ Finset.range (N ω), X i ω) s = gfPgf P N (gfPgf P (X 0) s) := by
  have hmeas : ∀ i : Option ℕ, Measurable (i.elim N X) := fun i => by
    cases i with
    | none => exact hN
    | some i => exact hX i
  have hindX : iIndepFun X P := hind.precomp (g := some) (Option.some_injective ℕ)
  have hSpgf : ∀ n, gfPgf P (∑ i ∈ Finset.range n, X i) s = gfPgf P (X 0) s ^ n := by
    intro n
    rw [gf_pgf_finset_sum hX hindX hs]
    simp only [hG, Finset.prod_const, Finset.card_range]
  have hindN : ∀ n, IndepFun N (∑ i ∈ Finset.range n, X i) P := by
    intro n
    have h := hind.indepFun_finsetSum_of_notMem hmeas (i := none)
      (s := (Finset.range n).map ⟨some, Option.some_injective ℕ⟩) (by simp)
    rw [Finset.sum_map] at h
    exact h.symm
  exact gf_random_sum_core hN hX hindN hs hSpgf

/-! ### Branching processes -/

theorem gfPgf_const (P : Measure Ω) [IsProbabilityMeasure P] (c : ℕ) (s : ℝ) :
    gfPgf P (fun _ => c) s = s ^ c := by
  change ∑' k, gfProb P (fun _ => c) k * s ^ k = s ^ c
  rw [tsum_eq_single c fun k hk => ?_]
  · have h0 : (fun _ : Ω => c) ⁻¹' {c} = univ := by ext ω; simp
    simp [gfProb, h0]
  · have hk' : (fun _ : Ω => c) ⁻¹' {k} = ∅ := by ext ω; simp [Ne.symm hk]
    simp [gfProb, hk']

theorem gfPgf_abs_le_one (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hX : Measurable X) {s : ℝ} (hs : |s| ≤ 1) : |gfPgf P X s| ≤ 1 := by
  have hc := gfPgfConverges_of_abs_le_one P hX hs
  calc |gfPgf P X s| = ‖∑' k, gfProb P X k * s ^ k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖gfProb P X k * s ^ k‖ := norm_tsum_le_tsum_norm hc
    _ ≤ ∑' k, gfProb P X k := by
      refine Summable.tsum_le_tsum (fun k => ?_) hc (summable_gfProb P hX)
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (gfProb_nonneg P X k)]
      exact mul_le_of_le_one_right (gfProb_nonneg P X k) (pow_le_one₀ (abs_nonneg s) hs)
    _ = 1 := (hasSum_gfProb P hX).tsum_eq

theorem gf_lintegral_nat_id (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hX : Measurable X) :
    ∫⁻ ω, (X ω : ℝ≥0∞) ∂P = ∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (gfProb P X k) :=
  gf_lintegral_nat P hX fun k => (k : ℝ≥0∞)

theorem gf_measurable_random_sum {α : Type*} {m : MeasurableSpace α} {N : α → ℕ}
    {X : ℕ → α → ℕ} (hN : Measurable N) (hX : ∀ i, Measurable (X i)) :
    Measurable fun ω => ∑ i ∈ Finset.range (N ω), X i ω := by
  refine measurable_to_countable' fun k => ?_
  have h : (fun ω => ∑ i ∈ Finset.range (N ω), X i ω) ⁻¹' {k} =
      ⋃ n, (N ⁻¹' {n} ∩ (fun ω => ∑ i ∈ Finset.range n, X i ω) ⁻¹' {k}) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff]
    constructor
    · intro h; exact ⟨N ω, rfl, h⟩
    · rintro ⟨n, hn, h⟩; rw [hn]; exact h
  rw [h]
  exact MeasurableSet.iUnion fun n => (hN (measurableSet_singleton n)).inter
    ((Finset.measurable_sum _ fun i _ => hX i) (measurableSet_singleton k))

/-- The mean of a random sum, in `[0, ∞]`: `E[X_1 + ... + X_N] = E[N] μ` when `N` is
independent of the partial sums and each `X_i` has the mean `μ`. -/
theorem gf_random_sum_lintegral {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ}
    {X : ℕ → Ω → ℕ} (hN : Measurable N) (hX : ∀ i, Measurable (X i))
    (hindN : ∀ n, IndepFun N (∑ i ∈ Finset.range n, X i) P) (μ : ℝ≥0∞)
    (hμ : ∀ i, ∫⁻ ω, (X i ω : ℝ≥0∞) ∂P = μ) :
    ∫⁻ ω, ((∑ i ∈ Finset.range (N ω), X i ω : ℕ) : ℝ≥0∞) ∂P =
      (∫⁻ ω, (N ω : ℝ≥0∞) ∂P) * μ := by
  have hSm : ∀ n, Measurable (∑ i ∈ Finset.range n, X i) :=
    fun n => gf_measurable_finset_sum hX _
  have hS : Measurable fun ω => ∑ i ∈ Finset.range (N ω), X i ω :=
    gf_measurable_random_sum hN hX
  have hmeanS : ∀ n : ℕ, ∑' k : ℕ, (k : ℝ≥0∞) *
      ENNReal.ofReal (gfProb P (∑ i ∈ Finset.range n, X i) k) = n * μ := by
    intro n
    rw [← gf_lintegral_nat_id P (hSm n)]
    have h : ∀ ω, (((∑ i ∈ Finset.range n, X i) ω : ℕ) : ℝ≥0∞) =
        ∑ i ∈ Finset.range n, (X i ω : ℝ≥0∞) := fun ω => by
      rw [Finset.sum_apply, Nat.cast_sum]
    simp_rw [h]
    rw [lintegral_finsetSum (f := fun i ω => (X i ω : ℝ≥0∞)) _ fun i _ =>
      (Measurable.of_discrete (f := fun k : ℕ => (k : ℝ≥0∞))).comp (hX i)]
    simp only [hμ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hterm : ∀ k : ℕ, (k : ℝ≥0∞) *
      ENNReal.ofReal (gfProb P (fun ω => ∑ i ∈ Finset.range (N ω), X i ω) k) =
      ∑' n, (k : ℝ≥0∞) * (ENNReal.ofReal (gfProb P N n) *
        ENNReal.ofReal (gfProb P (∑ i ∈ Finset.range n, X i) k)) := by
    intro k
    have hsum : Summable fun n => gfProb P N n * gfProb P (∑ i ∈ Finset.range n, X i) k :=
      (summable_gfProb P hN).of_nonneg_of_le
        (fun n => mul_nonneg (gfProb_nonneg _ _ _) (gfProb_nonneg _ _ _))
        fun n => mul_le_of_le_one_right (gfProb_nonneg _ _ _) (gfProb_le_one _ _ _)
    rw [gf_random_sum_prob hN hX hindN k, ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (gfProb_nonneg _ _ _) (gfProb_nonneg _ _ _)) hsum,
      ← ENNReal.tsum_mul_left]
    exact tsum_congr fun n => by rw [ENNReal.ofReal_mul (gfProb_nonneg _ _ _)]
  rw [gf_lintegral_nat_id P hS, gf_lintegral_nat_id P hN, ← ENNReal.tsum_mul_right,
    tsum_congr hterm, tsum_comm]
  refine tsum_congr fun n => ?_
  calc ∑' k : ℕ, (k : ℝ≥0∞) * (ENNReal.ofReal (gfProb P N n) *
        ENNReal.ofReal (gfProb P (∑ i ∈ Finset.range n, X i) k))
      = ENNReal.ofReal (gfProb P N n) * ∑' k : ℕ, (k : ℝ≥0∞) *
          ENNReal.ofReal (gfProb P (∑ i ∈ Finset.range n, X i) k) := by
        rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun k => by ring
    _ = n * ENNReal.ofReal (gfProb P N n) * μ := by rw [hmeanS n]; ring

/-- The sizes of the generations of a branching process: `Z 0 = 1` and
`Z (n + 1) = ξ n 0 + ... + ξ n (Z n - 1)`, the sum over the members of generation `n`. -/
@[book "def:branching-process"]
def gfGeneration (ξ : ℕ → ℕ → Ω → ℕ) : ℕ → Ω → ℕ
  | 0 => fun _ => 1
  | n + 1 => fun ω => ∑ i ∈ Finset.range (gfGeneration ξ n ω), ξ n i ω

/-- Definition (branching process). Let `(p_k)_{k ≥ 0}` be a probability mass function on
`{0, 1, 2, ...}`, the offspring law, with the pgf `G`. Let `ξ_{n,i}` for `n ≥ 0` and `i ≥ 1` be
independent random variables with this law. Put `Z_0 = 1` and
`Z_{n+1} = ξ_{n,1} + ξ_{n,2} + ... + ξ_{n,Z_n}` for `n ≥ 0`, with `Z_{n+1} = 0` when `Z_n = 0`.
The sequence `Z_0, Z_1, Z_2, ...` is a branching process, also called a Galton-Watson process.
The extinction probability is `q = P(Z_n = 0 for some n)`.

In Lean: `GfBranching P p ξ` says that the `ξ n i` are measurable, independent and have the law
`p`, so that `p` is a probability mass function. The members of a generation are counted from
`i = 0`, the sizes are `gfGeneration ξ n`, the pgf is `gfSeries p` and the extinction
probability is `gfExtinction P ξ`. -/
@[book "def:branching-process"]
structure GfBranching (P : Measure Ω) (p : ℕ → ℝ) (ξ : ℕ → ℕ → Ω → ℕ) : Prop where
  measurable : ∀ n i, Measurable (ξ n i)
  indep : iIndepFun (fun ni : ℕ × ℕ => ξ ni.1 ni.2) P
  law : ∀ n i k, gfProb P (ξ n i) k = p k

/-- The extinction probability `q = P(Z_n = 0 for some n)` of a branching process. -/
@[book "def:branching-process"]
noncomputable def gfExtinction (P : Measure Ω) (ξ : ℕ → ℕ → Ω → ℕ) : ℝ :=
  P.real {ω | ∃ n, gfGeneration ξ n ω = 0}

/-- The σ-algebra generated by the variables `ξ n i` with `(n, i) ∈ S`. -/
abbrev gfSigma (ξ : ℕ → ℕ → Ω → ℕ) (S : Set (ℕ × ℕ)) : MeasurableSpace Ω :=
  ⨆ ki ∈ S, MeasurableSpace.comap (ξ ki.1 ki.2) inferInstance

omit [MeasurableSpace Ω] in
theorem gf_measurable_sigma (ξ : ℕ → ℕ → Ω → ℕ) {S : Set (ℕ × ℕ)} {n i : ℕ} (h : (n, i) ∈ S) :
    Measurable[gfSigma ξ S] (ξ n i) :=
  Measurable.of_comap_le
    (le_biSup (fun ki : ℕ × ℕ => MeasurableSpace.comap (ξ ki.1 ki.2) inferInstance) h)

omit [MeasurableSpace Ω] in
theorem gfSigma_mono (ξ : ℕ → ℕ → Ω → ℕ) {S T : Set (ℕ × ℕ)} (h : S ⊆ T) :
    gfSigma ξ S ≤ gfSigma ξ T :=
  biSup_mono fun _ hk => h hk

theorem gfSigma_le {ξ : ℕ → ℕ → Ω → ℕ} (hξ : ∀ n i, Measurable (ξ n i)) (S : Set (ℕ × ℕ)) :
    gfSigma ξ S ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun ki _ => (hξ ki.1 ki.2).comap_le

omit [MeasurableSpace Ω] in
/-- The size of generation `n` depends only on the generations before `n`. -/
theorem gf_generation_measurable (ξ : ℕ → ℕ → Ω → ℕ) (n : ℕ) :
    Measurable[gfSigma ξ {ki | ki.1 < n}] (gfGeneration ξ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact gf_measurable_random_sum
      (ih.mono (gfSigma_mono ξ fun ki (h : ki.1 < n) => Nat.lt_succ_of_lt h) le_rfl)
      fun i => gf_measurable_sigma ξ (show (n, i) ∈ {ki : ℕ × ℕ | ki.1 < n + 1} from
        Nat.lt_succ_self n)

theorem gf_measurable_generation {P : Measure Ω} {p : ℕ → ℝ} {ξ : ℕ → ℕ → Ω → ℕ}
    (hB : GfBranching P p ξ) (n : ℕ) : Measurable (gfGeneration ξ n) :=
  (gf_generation_measurable ξ n).mono (gfSigma_le hB.measurable _) le_rfl

/-- The size of generation `n` is independent of the numbers of children in generation `n`. -/
theorem gf_generation_indep {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ → ℝ}
    {ξ : ℕ → ℕ → Ω → ℕ} (hB : GfBranching P p ξ) (n m : ℕ) :
    IndepFun (gfGeneration ξ n) (∑ i ∈ Finset.range m, ξ n i) P := by
  have hind : iIndep (fun ki : ℕ × ℕ => MeasurableSpace.comap (ξ ki.1 ki.2) inferInstance) P :=
    (iIndepFun_iff_iIndep _ _ _).1 hB.indep
  have hdisj : Disjoint {ki : ℕ × ℕ | ki.1 < n} {ki | ki.1 = n} :=
    Set.disjoint_left.2 fun ki (h1 : ki.1 < n) (h2 : ki.1 = n) => (ne_of_lt h1) h2
  have h := indep_iSup_of_disjoint (fun ki => (hB.measurable ki.1 ki.2).comap_le) hind hdisj
  have hS : Measurable[gfSigma ξ {ki | ki.1 = n}] (∑ i ∈ Finset.range m, ξ n i) := by
    have he : (∑ i ∈ Finset.range m, ξ n i) = fun ω => ∑ i ∈ Finset.range m, ξ n i ω := by
      ext ω; simp [Finset.sum_apply]
    rw [he]
    exact Finset.measurable_sum _ fun i _ =>
      gf_measurable_sigma ξ (show (n, i) ∈ {ki : ℕ × ℕ | ki.1 = n} from rfl)
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right
    (indep_of_indep_of_le_left h (gf_generation_measurable ξ n).comap_le) hS.comap_le

theorem gf_branching_pgf {P : Measure Ω} {p : ℕ → ℝ} {ξ : ℕ → ℕ → Ω → ℕ}
    (hB : GfBranching P p ξ) (n i : ℕ) : gfPgf P (ξ n i) = gfSeries p :=
  congrArg gfSeries (funext (hB.law n i))

/-- Proposition (the pgf of a generation). Let `G_n` be the `n`-th iterate of `G`:
`G_0(s) = s` and `G_{n+1}(s) = G_n(G(s))`. Then `G_{Z_n} = G_n` for each `n`, and
`G_{n+1} = G(G_n)` as well. If `μ < ∞`, then `E[Z_n] = μ^n`.

In Lean: the pgfs agree on `[-1, 1]`, the iterate is `(gfSeries p)^[n]`, and the mean is taken in
`[0, ∞]` with `μ = ∑ k p_k`, so that the last formula holds also for `μ = ∞`. -/
@[book "prop:gf-generation-pgf"]
theorem gf_generation_pgf {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ → ℝ}
    {ξ : ℕ → ℕ → Ω → ℕ} (hB : GfBranching P p ξ) (n : ℕ) :
    (∀ s, |s| ≤ 1 → gfPgf P (gfGeneration ξ n) s = (gfSeries p)^[n] s) ∧
    (gfSeries p)^[n + 1] = gfSeries p ∘ (gfSeries p)^[n] ∧
    ∫⁻ ω, (gfGeneration ξ n ω : ℝ≥0∞) ∂P = (∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (p k)) ^ n := by
  refine ⟨?_, Function.iterate_succ' _ _, ?_⟩
  · induction n with
    | zero =>
      intro s _
      exact (gfPgf_const P 1 s).trans (pow_one s)
    | succ n ih =>
      intro s hs
      have hGs : |gfSeries p s| ≤ 1 := by
        have := gfPgf_abs_le_one P (hB.measurable 0 0) hs
        rwa [gf_branching_pgf hB] at this
      have hindn : iIndepFun (ξ n) P :=
        hB.indep.precomp (g := fun i : ℕ => (n, i)) fun a b h => congrArg Prod.snd h
      have hSpgf : ∀ m, gfPgf P (∑ i ∈ Finset.range m, ξ n i) s = gfSeries p s ^ m := by
        intro m
        rw [gf_pgf_finset_sum (hB.measurable n) hindn hs]
        simp only [gf_branching_pgf hB, Finset.prod_const, Finset.card_range]
      rw [Function.iterate_succ_apply, ← ih _ hGs]
      exact gf_random_sum_core (gf_measurable_generation hB n) (hB.measurable n)
        (gf_generation_indep hB n) hs hSpgf
  · have hmean : ∀ n i, ∫⁻ ω, (ξ n i ω : ℝ≥0∞) ∂P =
        ∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (p k) := fun n i => by
      rw [gf_lintegral_nat_id P (hB.measurable n i)]
      exact tsum_congr fun k => by rw [hB.law]
    induction n with
    | zero =>
      change ∫⁻ ω, ((1 : ℕ) : ℝ≥0∞) ∂P = _
      simp
    | succ n ih =>
      rw [pow_succ, ← ih]
      exact gf_random_sum_lintegral (gf_measurable_generation hB n) (hB.measurable n)
        (gf_generation_indep hB n) _ (hmean n)

theorem gf_one_sub_pow_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) :
    1 - s ^ k ≤ k * (1 - s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : s ^ k ≤ 1 := pow_le_one₀ hs0 hs1
    have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hs1)
    rw [pow_succ]
    push_cast
    nlinarith

theorem gf_one_sub_pow_lt {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    1 - s ^ (k + 2) < ((k : ℝ) + 2) * (1 - s) := by
  have h1 := gf_one_sub_pow_le hs0 hs1.le (k + 1)
  have h2 : s ^ (k + 1) < 1 := pow_lt_one₀ hs0 hs1 (Nat.succ_ne_zero k)
  have h3 : s ^ (k + 1) * (1 - s) < 1 * (1 - s) := mul_lt_mul_of_pos_right h2 (sub_pos.2 hs1)
  rw [pow_succ]
  push_cast at h1
  nlinarith

/-- If `p_1 < 1` and `μ ≤ 1`, then `G(s) > s` for `0 ≤ s < 1`. -/
theorem gf_lt_gfSeries {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hpsum : HasSum p 1) (hp1 : p 1 < 1)
    (hμ : ∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (p k) ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    s < gfSeries p s := by
  have hGdef : gfSeries p s = ∑' j, p j * s ^ j := rfl
  have hps : Summable fun k => p k * s ^ k :=
    hpsum.summable.of_nonneg_of_le (fun k => mul_nonneg (hp0 k) (pow_nonneg hs0 k))
      fun k => mul_le_of_le_one_right (hp0 k) (pow_le_one₀ hs0 hs1.le)
  by_cases hA : ∃ k, 0 < p (k + 2)
  · obtain ⟨k, hk⟩ := hA
    have he : ∀ k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (p k) = ENNReal.ofReal (k * p k) :=
      fun k => by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hne : ∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (p k) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hμ
    have hsumm : Summable fun k : ℕ => (k : ℝ) * p k :=
      (ENNReal.summable_toReal hne).congr fun k => by
        rw [he, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (hp0 k))]
    have hle : ∑' k : ℕ, (k : ℝ) * p k ≤ 1 := by
      rw [← ENNReal.ofReal_le_one, ENNReal.ofReal_tsum_of_nonneg
        (fun k => mul_nonneg (Nat.cast_nonneg _) (hp0 k)) hsumm]
      exact (tsum_congr he).symm.trans_le hμ
    have hf : Summable fun j => p j * (1 - s ^ j) :=
      (hpsum.summable.sub hps).congr fun j => by ring
    have hlt : ∑' j, p j * (1 - s ^ j) < ∑' j : ℕ, (j : ℝ) * p j * (1 - s) := by
      refine Summable.tsum_lt_tsum (i := k + 2) (fun j => ?_) ?_ hf (hsumm.mul_right _)
      · have := mul_le_mul_of_nonneg_left (gf_one_sub_pow_le hs0 hs1.le j) (hp0 j)
        nlinarith
      · have := mul_lt_mul_of_pos_left (gf_one_sub_pow_lt hs0 hs1 k) hk
        push_cast
        nlinarith
    have hL : ∑' j, p j * (1 - s ^ j) = 1 - ∑' j, p j * s ^ j := by
      rw [show (fun j => p j * (1 - s ^ j)) = fun j => p j - p j * s ^ j from
        funext fun j => by ring, hpsum.summable.tsum_sub hps, hpsum.tsum_eq]
    have hR : ∑' j : ℕ, (j : ℝ) * p j * (1 - s) ≤ 1 - s := by
      rw [tsum_mul_right]
      nlinarith [mul_le_mul_of_nonneg_right hle (sub_pos.2 hs1).le]
    rw [hGdef]
    linarith
  · simp only [not_exists, not_lt] at hA
    have hz : ∀ b ∉ Finset.range 2, p b = 0 := fun b hb => by
      obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by simp at hb; omega⟩
      exact le_antisymm (hA k) (hp0 _)
    have h1 : p 0 + p 1 = 1 := by
      rw [← hpsum.tsum_eq, (hasSum_sum_of_ne_finset_zero hz).tsum_eq]
      simp [Finset.sum_range_succ]
    have hG : gfSeries p s = p 0 + p 1 * s := by
      have hz' : ∀ b ∉ Finset.range 2, p b * s ^ b = 0 := fun b hb => by
        rw [hz b hb, zero_mul]
      rw [hGdef, (hasSum_sum_of_ne_finset_zero hz').tsum_eq]
      simp [Finset.sum_range_succ]
    rw [hG]
    nlinarith [mul_pos (sub_pos.2 hp1) (sub_pos.2 hs1)]

/-- Theorem (extinction probability). Let `Z_0, Z_1, ...` be a branching process with the
offspring pgf `G` and the mean `μ ∈ [0, ∞]`, and let `p_1 < 1`.
1. The extinction probability `q` is the smallest solution of `G(s) = s` in `[0, 1]`.
2. `q = 1` if `μ ≤ 1`, and `q < 1` if `μ > 1`.

In Lean: the mean is `μ = ∑ k p_k` in `[0, ∞]`. -/
@[book "thm:extinction-probability"]
theorem gf_extinction_probability {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ → ℝ}
    {ξ : ℕ → ℕ → Ω → ℕ} (hB : GfBranching P p ξ) (hp1 : p 1 < 1) :
    (gfExtinction P ξ ∈ Icc (0 : ℝ) 1 ∧ gfSeries p (gfExtinction P ξ) = gfExtinction P ξ ∧
      ∀ r ∈ Icc (0 : ℝ) 1, gfSeries p r = r → gfExtinction P ξ ≤ r) ∧
    (∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (p k) ≤ 1 → gfExtinction P ξ = 1) ∧
    (1 < ∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (p k) → gfExtinction P ξ < 1) := by
  have hpgf : gfPgf P (ξ 0 0) = gfSeries p := gf_branching_pgf hB 0 0
  have hp : gfProb P (ξ 0 0) = p := funext (hB.law 0 0)
  obtain ⟨⟨hG0, hG1, hmono, -, hcont, -⟩, ⟨hsmooth, -⟩, -⟩ :=
    gf_pgf_properties (hB.measurable 0 0) (P := P) (Ω' := Ω) (P' := P)
  rw [hpgf] at hG0 hG1 hmono hcont hsmooth
  rw [hp] at hG0
  have hp0 : ∀ k, 0 ≤ p k := fun k => by rw [← hp]; exact gfProb_nonneg P (ξ 0 0) k
  have hpsum : HasSum p 1 := by rw [← hp]; exact hasSum_gfProb P (hB.measurable 0 0)
  have hqn : ∀ n, P.real (gfGeneration ξ n ⁻¹' {0}) = (gfSeries p)^[n] 0 := fun n => by
    have h1 := (gf_pgf_properties (gf_measurable_generation hB n) (P := P) (Ω' := Ω) (P' := P)).1.1
    have h2 := (gf_generation_pgf hB n).1 0 (by simp)
    rw [h1] at h2
    exact h2
  have hqmem : ∀ n, (gfSeries p)^[n] 0 ∈ Icc (0 : ℝ) 1 := fun n => by
    rw [← hqn n]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hmonoA : Monotone fun n => gfGeneration ξ n ⁻¹' {0} := by
    refine monotone_nat_of_le_succ fun n ω hω => ?_
    have h0 : gfGeneration ξ n ω = 0 := hω
    change ∑ i ∈ Finset.range (gfGeneration ξ n ω), ξ n i ω = 0
    simp [h0]
  have hlimE := tendsto_measure_iUnion_atTop (μ := P) hmonoA
  have hU : (⋃ n, gfGeneration ξ n ⁻¹' {0}) = {ω | ∃ n, gfGeneration ξ n ω = 0} := by
    ext ω; simp
  rw [hU] at hlimE
  have hlim : Tendsto (fun n => (gfSeries p)^[n] 0) atTop (𝓝 (gfExtinction P ξ)) :=
    ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp hlimE).congr fun n => hqn n
  have hq : gfExtinction P ξ ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hfix : gfSeries p (gfExtinction P ξ) = gfExtinction P ξ := by
    have h1 : Tendsto (fun n => (gfSeries p)^[n + 1] 0) atTop (𝓝 (gfExtinction P ξ)) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => (gfSeries p)^[n + 1] 0) atTop
        (𝓝 (gfSeries p (gfExtinction P ξ))) := by
      have hc := (hcont _ hq).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hqmem⟩)
      exact hc.congr fun n => (Function.iterate_succ_apply' _ _ _).symm
    exact tendsto_nhds_unique h2 h1
  have hmin : ∀ r ∈ Icc (0 : ℝ) 1, gfSeries p r = r → gfExtinction P ξ ≤ r := by
    intro r hr hGr
    have hle : ∀ n, (gfSeries p)^[n] 0 ≤ r := by
      intro n
      induction n with
      | zero => exact hr.1
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← hGr]
        exact hmono (hqmem n) hr ih
    exact le_of_tendsto' hlim hle
  refine ⟨⟨hq, hfix, hmin⟩, fun hμ => ?_, fun hμ => ?_⟩
  · by_contra hne
    have hlt : gfExtinction P ξ < 1 := lt_of_le_of_ne hq.2 hne
    have := gf_lt_gfSeries hp0 hpsum hp1 hμ hq.1 hlt
    rw [hfix] at this
    exact lt_irrefl _ this
  · have hint : ∫⁻ ω, (ξ 0 0 ω : ℝ≥0∞) ∂P = ∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (p k) := by
      rw [gf_lintegral_nat_id P (hB.measurable 0 0), hp]
    have hder := (gf_pgf_moments (P := P) (hB.measurable 0 0)).1
    rw [hpgf, hint] at hder
    have hev : ∀ᶠ c in 𝓝[<] (1 : ℝ), 1 < ENNReal.ofReal (deriv (gfSeries p) c) :=
      hder.eventually (lt_mem_nhds hμ)
    obtain ⟨s0, hs0, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    have hs0' : s0 < 1 := hs0
    obtain ⟨t, ht0, hts, ht1⟩ : ∃ t : ℝ, 0 < t ∧ s0 < t ∧ t < 1 := by
      refine ⟨(max s0 0 + 1) / 2, ?_, ?_, ?_⟩
      · have := le_max_right s0 0; linarith
      · have := le_max_left s0 0; linarith
      · have := max_lt hs0' one_pos; linarith
    have hdiff : DifferentiableOn ℝ (gfSeries p) (Ioo t 1) :=
      (hsmooth.differentiableOn (by simp)).mono
        (Ioo_subset_Ioo (by linarith) le_rfl)
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (gfSeries p) ht1
      (hcont.mono (Icc_subset_Icc ht0.le le_rfl)) hdiff
    have hc1 : 1 < deriv (gfSeries p) c :=
      ENNReal.one_lt_ofReal.1 (hsub ⟨hts.trans hc.1, hc.2⟩)
    rw [hcd, hG1, lt_div_iff₀ (sub_pos.2 ht1)] at hc1
    have hGt : gfSeries p t < t := by linarith
    have hhc : ContinuousOn (fun x => gfSeries p x - x) (Icc 0 t) :=
      (hcont.mono (Icc_subset_Icc le_rfl ht1.le)).sub continuousOn_id
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' ht0.le hhc
      (show (0 : ℝ) ∈ Icc (gfSeries p t - t) (gfSeries p 0 - 0) from
        ⟨by linarith, by rw [hG0]; linarith [hp0 0]⟩)
    have hGr : gfSeries p r = r := by
      have := hr0
      simp only [sub_eq_zero] at this
      exact this
    calc gfExtinction P ξ ≤ r := hmin r ⟨hr.1, hr.2.trans ht1.le⟩ hGr
      _ ≤ t := hr.2
      _ < 1 := ht1

/-- One draw from the law `p_0, ..., p_m` by inversion: the least `k` with
`u < p_0 + ... + p_k`, and `m` if there is no such `k`. -/
def gfDraw : List ℚ → ℚ → ℕ
  | [], _ => 0
  | [_], _ => 0
  | a :: b :: rest, u => if u < a then 0 else gfDraw (b :: rest) (u - a) + 1

/-- One generation of a run: the `z` members draw their numbers of children with the uniform
numbers `u j, u (j + 1), ..., u (j + z - 1)`. The result is the new size and the next position
in the stream `u`. -/
def gfStep (p : List ℚ) (u : ℕ → ℚ) (z j : ℕ) : ℕ × ℕ :=
  (((List.range z).map fun i => gfDraw p (u (j + i))).sum, j + z)

/-- At most `g` more generations of one run, from the size `z` and the position `j` in the
stream, while `0 < z < M`. The result is the last size and the next position. -/
def gfRun (p : List ℚ) (u : ℕ → ℚ) (M : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, z, j => (z, j)
  | g + 1, z, j =>
    if 0 < z ∧ z < M then gfRun p u M g (gfStep p u z j).1 (gfStep p u z j).2 else (z, j)

/-- Algorithm (extinction frequency of a branching process).
1. given the offspring law `p_0, ..., p_m`, a number `n` of generations, a cap `M` and a number
   `N` of runs
2. set `e = 0`
3. repeat `N` times
4. | set `z = 1`
5. | for `g = 1, ..., n`, while `0 < z < M`
6. | | draw `z` values from the offspring law, and set `z` to their sum
7. | if `z = 0` then add 1 to `e`
8. return `e / N`, the fraction of runs that died out

In Lean: the uniform numbers in `[0, 1)` come from the stream `u : ℕ → ℚ`, read in order, and
each value is drawn by inversion with `gfDraw`. -/
@[book "alg:branching"]
def gfBranchingFreq (p : List ℚ) (n M N : ℕ) (u : ℕ → ℚ) : ℚ :=
  let r := (List.range N).foldl (fun (ej : ℕ × ℕ) _ =>
    let zj := gfRun p u M n 1 ej.2
    (if zj.1 = 0 then ej.1 + 1 else ej.1, zj.2)) (0, 0)
  (r.1 : ℚ) / N

/-! ### Moment generating functions -/

/-- Definition (moment generating function). The moment generating function of a random variable
`X` is `M_X(t) = E[e^{tX}]` for every real `t` where this expectation is finite.

In Lean: `gfMgf P X t` is the integral `∫ ω, exp (t * X ω) ∂P`, which is `0` when the integrand is
not integrable, and `GfMgfFinite P X t` says that the expectation is finite. -/
@[book "def:mgf"]
noncomputable def gfMgf (P : Measure Ω) (X : Ω → ℝ) (t : ℝ) : ℝ := ∫ ω, Real.exp (t * X ω) ∂P

/-- Definition (moment generating function). The expectation `E[e^{tX}]` is finite. -/
@[book "def:mgf"]
def GfMgfFinite (P : Measure Ω) (X : Ω → ℝ) (t : ℝ) : Prop :=
  Integrable (fun ω => Real.exp (t * X ω)) P

theorem gfMgf_eq_mgf (P : Measure Ω) (X : Ω → ℝ) : gfMgf P X = mgf X P := rfl

theorem gfMgfFinite_iff (P : Measure Ω) (X : Ω → ℝ) (t : ℝ) :
    GfMgfFinite P X t ↔ t ∈ integrableExpSet X P := Iff.rfl

/-- Proposition (mgf of the normal law). If `X ~ N(μ, σ²)`, then `M_X(t) = exp(μt + σ²t²/2)` for
every real `t`.

In Lean: the variance `σ²` is `v : ℝ≥0`, and `HasLaw X (gaussianReal μ v) P` says `X ~ N(μ, v)`. -/
@[book "prop:mgf-normal"]
theorem gf_mgf_normal {P : Measure Ω} {X : Ω → ℝ} (μ : ℝ) (v : ℝ≥0)
    (hX : HasLaw X (gaussianReal μ v) P) (t : ℝ) :
    gfMgf P X t = Real.exp (μ * t + v * t ^ 2 / 2) :=
  mgf_gaussianReal hX t

/-- Lemma (expectation of a series). If `Y_0, Y_1, ...` are nonnegative random variables, then
`E[∑_{k ≥ 0} Y_k] = ∑_{k ≥ 0} E[Y_k]` in `[0, ∞]`.

In Lean: the nonnegative variables take values in `ℝ≥0∞`. -/
@[book "lem:gf-series-expectation"]
theorem gf_series_expectation {P : Measure Ω} {Y : ℕ → Ω → ℝ≥0∞} (hY : ∀ k, Measurable (Y k)) :
    ∫⁻ ω, ∑' k, Y k ω ∂P = ∑' k, ∫⁻ ω, Y k ω ∂P :=
  lintegral_tsum fun k => (hY k).aemeasurable

/-- Theorem (moments from the mgf). Let `h > 0` and suppose `M_X(t)` is finite for `|t| < h`.
Then all moments of `X` are finite, `M_X(t) = ∑_{n ≥ 0} E[X^n] t^n / n!` for `|t| < h`, `M_X` has
derivatives of all orders on `(-h, h)`, and `M_X^{(n)}(0) = E[X^n]` for every `n`. -/
@[book "thm:mgf-moments"]
theorem gf_mgf_moments {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {h : ℝ} (hh : 0 < h)
    (hfin : ∀ t ∈ Ioo (-h) h, GfMgfFinite P X t) :
    (∀ n : ℕ, Integrable (fun ω => X ω ^ n) P) ∧
    (∀ t ∈ Ioo (-h) h,
      HasSum (fun n : ℕ => P[fun ω => X ω ^ n] * t ^ n / n.factorial) (gfMgf P X t)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (gfMgf P X) (Ioo (-h) h) ∧
    ∀ n : ℕ, iteratedDeriv n (gfMgf P X) 0 = P[fun ω => X ω ^ n] := by
  have hsub : Ioo (-h) h ⊆ interior (integrableExpSet X P) := by
    rw [← isOpen_Ioo.interior_eq]; exact interior_mono fun t ht => hfin t ht
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet X P) := hsub ⟨by linarith, hh⟩
  have hpow := integrable_pow_of_mem_interior_integrableExpSet h0
  have hXm : AEStronglyMeasurable X P := by simpa using (hpow 1).aestronglyMeasurable
  refine ⟨hpow, fun t ht => ?_, ?_, fun n => iteratedDeriv_mgf_zero h0 n⟩
  · have hneg : -t ∈ Ioo (-h) h := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hb : Integrable (fun ω => Real.exp (|t * X ω|)) P := by
      refine ((hfin t ht).add (hfin (-t) hneg)).mono' ?_ (Eventually.of_forall fun ω => ?_)
      · exact (Real.continuous_exp.comp continuous_abs).comp_aestronglyMeasurable
          (hXm.const_mul t)
      · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
        rcases abs_choice (t * X ω) with h' | h' <;> rw [h']
        · linarith [Real.exp_pos (-t * X ω)]
        · rw [neg_mul_eq_neg_mul]; linarith [Real.exp_pos (t * X ω)]
    have key := hasSum_integral_of_dominated_convergence
      (F := fun (n : ℕ) ω => (t * X ω) ^ n / n.factorial) (f := fun ω => Real.exp (t * X ω))
      (μ := P) (fun n ω => |t * X ω| ^ n / n.factorial)
      (fun n => ((continuous_pow n).div_const _).comp_aestronglyMeasurable (hXm.const_mul t))
      (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast])
      (Eventually.of_forall fun ω => (Real.summable_pow_div_factorial _))
      (by
        refine hb.congr (Eventually.of_forall fun ω => ?_)
        rw [Real.exp_eq_exp_ℝ]
        exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq.symm)
      (Eventually.of_forall fun ω => by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _)
    have hM : gfMgf P X t = ∫ ω, Real.exp (t * X ω) ∂P := rfl
    rw [hM]
    convert key using 1
    ext n
    simp_rw [mul_pow, div_eq_mul_inv]
    rw [integral_mul_const, integral_const_mul]; ring
  · exact (analyticOnNhd_mgf.mono hsub).contDiffOn (uniqueDiffOn_Ioo _ _)

/-- Theorem (mgf of a sum of independent variables). If `X` and `Y` are independent, then
`M_{X+Y}(t) = M_X(t) M_Y(t)` for every `t` where both are finite. More generally, for independent
`X_1, ..., X_n`, `M_{X_1 + ... + X_n}(t) = ∏ M_{X_i}(t)`.

In Lean: the equalities hold for every `t`, since a non integrable integrand has integral `0`. -/
@[book "thm:mgf-sum-independent"]
theorem gf_mgf_sum_independent {P : Measure Ω} [IsProbabilityMeasure P] :
    (∀ {X Y : Ω → ℝ}, Measurable X → Measurable Y → IndepFun X Y P →
      ∀ t, gfMgf P (X + Y) t = gfMgf P X t * gfMgf P Y t) ∧
    ∀ {n : ℕ} {X : Fin n → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
      ∀ t, gfMgf P (∑ i, X i) t = ∏ i, gfMgf P (X i) t := by
  refine ⟨fun hX hY hXY t => ?_, fun hX hind t => hind.mgf_sum hX Finset.univ⟩
  rw [gfMgf_eq_mgf, hXY.mgf_add' hX.aestronglyMeasurable hY.aestronglyMeasurable]; rfl

/-- Theorem (uniqueness from the mgf). Let `h > 0` and suppose `M_X(t) = M_Y(t) < ∞` for all
`|t| < h`. Then `X` and `Y` have the same distribution: `F_X = F_Y`.

In Lean: `X` and `Y` may live on different probability spaces; the conclusion gives the equality
of the laws and of the distribution functions. -/
@[book "thm:mgf-uniqueness"]
theorem gf_mgf_uniqueness {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : Measurable X) (hY : Measurable Y) {h : ℝ} (hh : 0 < h)
    (hfX : ∀ t ∈ Ioo (-h) h, GfMgfFinite P X t) (hfY : ∀ t ∈ Ioo (-h) h, GfMgfFinite P' Y t)
    (heq : ∀ t ∈ Ioo (-h) h, gfMgf P X t = gfMgf P' Y t) :
    rvDistribution P X = rvDistribution P' Y ∧ rvCdf P X = rvCdf P' Y := by
  have hsubX : Ioo (-h) h ⊆ interior (integrableExpSet X P) := by
    rw [← isOpen_Ioo.interior_eq]; exact interior_mono fun t ht => hfX t ht
  have hsubY : Ioo (-h) h ⊆ interior (integrableExpSet Y P') := by
    rw [← isOpen_Ioo.interior_eq]; exact interior_mono fun t ht => hfY t ht
  set U : Set ℂ := {z | z.re ∈ Ioo (-h) h} with hU
  have hAX : AnalyticOnNhd ℂ (complexMGF X P) U :=
    analyticOnNhd_complexMGF.mono fun z hz => hsubX hz
  have hAY : AnalyticOnNhd ℂ (complexMGF Y P') U :=
    analyticOnNhd_complexMGF.mono fun z hz => hsubY hz
  have hUc : IsPreconnected U :=
    ((convex_Ioo (-h) h).linear_preimage Complex.reLm).isPreconnected
  have h0U : (0 : ℂ) ∈ U := by
    change (0 : ℂ).re ∈ Ioo (-h) h
    rw [Complex.zero_re]; exact ⟨by linarith, hh⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), complexMGF X P z = complexMGF Y P' z := by
    rw [Filter.frequently_iff_seq_forall]
    refine ⟨fun n => ((h / (n + 2) : ℝ) : ℂ), ?_, fun n => ?_⟩
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have : Tendsto (fun n : ℕ => h / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        have h' := (Complex.continuous_ofReal.tendsto 0).comp this
        rw [Complex.ofReal_zero] at h'
        exact h'
      · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    · have hn : h / (n + 2) ∈ Ioo (-h) h := by
        have h2 : (1 : ℝ) < n + 2 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
        constructor
        · have : 0 < h / (n + 2) := by positivity
          linarith
        · exact div_lt_self hh h2
      simp only
      rw [complexMGF_ofReal, complexMGF_ofReal, ← gfMgf_eq_mgf, ← gfMgf_eq_mgf, heq _ hn]
  have hEq := hAX.eqOn_of_preconnected_of_frequently_eq hAY hUc h0U hfreq
  have hlaw : P.map X = P'.map Y := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I, complexMGF_id_map hX.aemeasurable,
      complexMGF_id_map hY.aemeasurable]
    refine hEq (show (t * Complex.I).re ∈ Ioo (-h) h from ?_)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self]
    exact ⟨by linarith, hh⟩
  refine ⟨hlaw, ?_⟩
  rw [rvCdf_eq_cdf P hX, rvCdf_eq_cdf P' hY]
  rw [show rvDistribution P X = rvDistribution P' Y from hlaw]

end Math3.P1
