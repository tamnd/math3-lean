/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Data.Rat.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.N1.Ch04Series
import Math3.N1.Ch05Continuity

/-!
# N1 Chapter 15: Power series

This module states and proves the results of Chapter 15 of the volume N1.

* A power series is given by its coefficients `c : ℕ → ℝ` and its centre `a`. Its terms at `x`
  are `psTerm c a x n = c n * (x - a) ^ n`, and its convergence and its sum are those of
  Chapter 4 (`SeriesConverges`, `SeriesHasSum`). The theorems take the centre 0 and write the
  terms as `c n * x ^ n`.
* The radius of convergence `psRadius c` lies in `ℝ≥0∞`, so that `R = ∞` is a value. It equals
  the radius of Mathlib's `FormalMultilinearSeries.ofScalars ℝ c`. The interval `(-R, R)` is the
  set of the `x` with `ENNReal.ofReal |x| < R`.
* Inside the radius the series converges absolutely, so its sum there is Mathlib's `tsum`
  `∑' n, c n * x ^ n`. The theorems use this form of the sum.
* The ratio formula and the Cauchy-Hadamard formula, uniform convergence on `[-r, r]`, term by
  term differentiation and integration, smoothness and the uniqueness of the coefficients.
* Taylor series and analytic functions (the analytic functions of the book are Mathlib's
  `AnalyticAt`), and the convergence of a Taylor series under a bound `M K ^ n` on the
  derivatives.
* The binomial series, Abel's theorem, the algorithm for the digits of `π` by Machin's formula
  with a proof that its digits are correct, and products of power series.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Filter Finset Topology
open scoped ENNReal NNReal Nat

/-! ### Power series and the radius of convergence -/

/-- Let `c₀, c₁, c₂, …` be real numbers and let `a ∈ ℝ`. The power series with the coefficients
`cₙ` and the centre `a` is the series `∑_{n=0}^∞ cₙ (x - a)ⁿ = c₀ + c₁ (x - a) + c₂ (x - a)² + ⋯`,
for `x ∈ ℝ`, with `(x - a)⁰ = 1` also at `x = a`. Its sum `f(x)` is defined at each `x` where
the series converges.

In Lean: `psTerm c a x` is the sequence of the terms of the series at `x`, in the sense of
Chapter 4. Lean's `0 ^ 0 = 1` gives `(x - a)⁰ = 1` at `x = a`. -/
@[book "def:power-series"]
def psTerm (c : ℕ → ℝ) (a x : ℝ) (n : ℕ) : ℝ :=
  c n * (x - a) ^ n

/-- The sum `f(x)` of the power series at a point `x` where it converges.

In Lean: the limit of the partial sums; it is the sum wherever the series converges
(`psSum_eq_of_seriesHasSum`). -/
@[book "def:power-series"]
noncomputable def psSum (c : ℕ → ℝ) (a x : ℝ) : ℝ :=
  limUnder atTop (seriesPartialSum (psTerm c a x))

theorem psSum_eq_of_seriesHasSum {c : ℕ → ℝ} {a x L : ℝ} (h : SeriesHasSum (psTerm c a x) L) :
    psSum c a x = L :=
  h.limUnder_eq

/-- At the centre `0` the terms are `c n * x ^ n`. -/
theorem psTerm_zero (c : ℕ → ℝ) (x : ℝ) : psTerm c 0 x = fun n => c n * x ^ n := by
  funext n
  simp [psTerm]

/-- The series `∑ c n * 0 ^ n` has the sum `c 0`. -/
theorem ps_hasSum_at_zero (c : ℕ → ℝ) : HasSum (fun n => c n * (0 : ℝ) ^ n) (c 0) := by
  convert hasSum_single (f := fun n => c n * (0 : ℝ) ^ n) 0 fun n hn => by simp [hn] using 1
  simp

/-- A power series converges at its centre, with the sum `c₀`. -/
theorem ps_seriesHasSum_center (c : ℕ → ℝ) (a : ℝ) : SeriesHasSum (psTerm c a a) (c 0) := by
  have e : psTerm c a a = fun n => c n * (0 : ℝ) ^ n := by
    funext n
    simp [psTerm]
  rw [e]
  exact seriesHasSum_of_hasSum (ps_hasSum_at_zero c)

/-- If `∑ cₙ x₀ⁿ` converges, then `∑ cₙ xⁿ` converges absolutely for every `x` with
`|x| < |x₀|`. -/
@[book "lem:ps-domination"]
theorem ps_domination {c : ℕ → ℝ} {x₀ x : ℝ} (h : SeriesConverges fun n => c n * x₀ ^ n)
    (hx : |x| < |x₀|) : SeriesConvergesAbsolutely fun n => c n * x ^ n := by
  have h0 := (series_tendsto_zero_of_converges h).abs
  rw [abs_zero] at h0
  obtain ⟨B, hB⟩ := h0.bddAbove_range
  have hx₀ : 0 < |x₀| := (abs_nonneg x).trans_lt hx
  set q := |x| / |x₀| with hq
  have hq0 : 0 ≤ q := div_nonneg (abs_nonneg x) hx₀.le
  have hq1 : q < 1 := (div_lt_one hx₀).mpr hx
  have hle : ∀ n, |c n * x ^ n| ≤ B * q ^ n := by
    intro n
    have e : |c n * x ^ n| = |c n * x₀ ^ n| * q ^ n := by
      rw [hq, div_pow, abs_mul, abs_mul, abs_pow, abs_pow]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (hB ⟨n, rfl⟩) (pow_nonneg hq0 n)
  have hs : Summable fun n => |c n * x ^ n| :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) hle
      ((summable_geometric_of_lt_one hq0 hq1).mul_left B)
  exact seriesConverges_of_summable hs

/-- The radius of convergence of `∑ cₙ xⁿ` is `R = sup {|x| : ∑ cₙ xⁿ converges}`, with `R = ∞`
when this set is not bounded above. The set is never empty, since it contains 0, so
`0 ≤ R ≤ ∞`.

In Lean: the supremum is taken in `ℝ≥0∞`, which gives the value `∞` to a set that is not bounded
above. -/
@[book "def:radius-of-convergence"]
noncomputable def psRadius (c : ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (_ : SeriesConverges fun n => c n * x ^ n), ENNReal.ofReal |x|

theorem ofReal_le_psRadius {c : ℕ → ℝ} {x : ℝ} (h : SeriesConverges fun n => c n * x ^ n) :
    ENNReal.ofReal |x| ≤ psRadius c :=
  le_iSup₂ (f := fun (x : ℝ) (_ : SeriesConverges fun n => c n * x ^ n) => ENNReal.ofReal |x|)
    x h

theorem exists_of_lt_psRadius {c : ℕ → ℝ} {x : ℝ} (h : ENNReal.ofReal |x| < psRadius c) :
    ∃ x₀, (SeriesConverges fun n => c n * x₀ ^ n) ∧ |x| < |x₀| := by
  obtain ⟨x₀, h₁⟩ := lt_iSup_iff.mp h
  obtain ⟨hc, h₂⟩ := lt_iSup_iff.mp h₁
  exact ⟨x₀, hc, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg x)).mp h₂⟩

/-- Inside the radius the series of the absolute values is `Summable`. -/
theorem ps_summable_abs {c : ℕ → ℝ} {x : ℝ} (h : ENNReal.ofReal |x| < psRadius c) :
    Summable fun n => |c n * x ^ n| := by
  obtain ⟨x₀, hc, hx⟩ := exists_of_lt_psRadius h
  have := ps_domination hc hx
  rw [seriesConvergesAbsolutely_iff_summable] at this
  exact this.abs

theorem ps_summable {c : ℕ → ℝ} {x : ℝ} (h : ENNReal.ofReal |x| < psRadius c) :
    Summable fun n => c n * x ^ n :=
  (ps_summable_abs h).of_abs

theorem ps_hasSum {c : ℕ → ℝ} {x : ℝ} (h : ENNReal.ofReal |x| < psRadius c) :
    HasSum (fun n => c n * x ^ n) (∑' n, c n * x ^ n) :=
  (ps_summable h).hasSum

/-- Inside the radius the sum of the book is Mathlib's `tsum`. -/
theorem psSum_zero_eq_tsum {c : ℕ → ℝ} {x : ℝ} (h : ENNReal.ofReal |x| < psRadius c) :
    psSum c 0 x = ∑' n, c n * x ^ n := by
  apply psSum_eq_of_seriesHasSum
  rw [psTerm_zero]
  exact seriesHasSum_of_hasSum (ps_hasSum h)

/-- Let `R` be the radius of convergence of `∑ cₙ xⁿ`. The series converges absolutely for
`|x| < R`, and it diverges for `|x| > R`. -/
@[book "prop:ps-radius"]
theorem ps_radius (c : ℕ → ℝ) (x : ℝ) :
    (ENNReal.ofReal |x| < psRadius c → SeriesConvergesAbsolutely fun n => c n * x ^ n) ∧
      (psRadius c < ENNReal.ofReal |x| → ¬SeriesConverges fun n => c n * x ^ n) := by
  refine ⟨fun h => ?_, fun h hc => ?_⟩
  · obtain ⟨x₀, hc, hx⟩ := exists_of_lt_psRadius h
    exact ps_domination hc hx
  · exact absurd (ofReal_le_psRadius hc) (not_le.mpr h)

/-- The radius of the book is the radius of Mathlib's formal power series
`FormalMultilinearSeries.ofScalars ℝ c`. -/
theorem psRadius_eq_radius (c : ℕ → ℝ) :
    psRadius c = (FormalMultilinearSeries.ofScalars ℝ c).radius := by
  apply le_antisymm
  · refine iSup₂_le fun x hx => ?_
    have h0 := (series_tendsto_zero_of_converges hx).abs
    rw [abs_zero] at h0
    rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg x)]
    apply FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0)
    refine h0.congr fun n => ?_
    simp [abs_mul, abs_pow]
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    have hs := FormalMultilinearSeries.summable_norm_mul_pow _ hr
    simp only [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] at hs
    have hs' : Summable fun n => c n * (r : ℝ) ^ n := by
      refine Summable.of_abs (hs.congr fun n => ?_)
      rw [abs_mul, abs_pow, NNReal.abs_eq]
    have := ofReal_le_psRadius (seriesConverges_of_summable hs')
    rwa [NNReal.abs_eq, ENNReal.ofReal_coe_nnreal] at this

/-- A bound `|cₙ| rⁿ ≤ C` for all `n` gives `r ≤ R`. -/
theorem ofReal_le_psRadius_of_bound {c : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (C : ℝ)
    (h : ∀ n, |c n| * r ^ n ≤ C) : ENNReal.ofReal r ≤ psRadius c := by
  rw [psRadius_eq_radius, ENNReal.ofReal_eq_coe_nnreal hr]
  apply FormalMultilinearSeries.le_radius_of_bound _ C
  intro n
  simpa using h n

/-- For `0 ≤ r < R` the numbers `|cₙ| rⁿ` are bounded. -/
theorem bound_of_lt_psRadius {c : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ENNReal.ofReal r < psRadius c) : ∃ C, ∀ n, |c n| * r ^ n ≤ C := by
  have h' : ENNReal.ofReal |r| < psRadius c := by rwa [abs_of_nonneg hr]
  have hs := ps_summable_abs h'
  refine ⟨∑' n, |c n * r ^ n|, fun n => ?_⟩
  have := hs.le_tsum n fun _ _ => abs_nonneg _
  rw [abs_mul, abs_pow, abs_of_nonneg hr] at this
  exact this

/-- To compare two radii it is enough to compare the real numbers below them. -/
theorem psRadius_le_of_forall {c d : ℕ → ℝ}
    (h : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r < psRadius c → ENNReal.ofReal r ≤ psRadius d) :
    psRadius c ≤ psRadius d := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  have := h r r.2 (by rwa [ENNReal.ofReal_coe_nnreal])
  rwa [ENNReal.ofReal_coe_nnreal] at this

/-- If the series converges at every `x` with `|x| < δ`, then `δ ≤ R`. -/
theorem ofReal_le_psRadius_of_forall {c : ℕ → ℝ} {δ : ℝ}
    (h : ∀ x, |x| < δ → SeriesConverges fun n => c n * x ^ n) :
    ENNReal.ofReal δ ≤ psRadius c := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  rw [← ENNReal.ofReal_coe_nnreal] at hr
  have hrδ : (r : ℝ) < δ := (ENNReal.ofReal_lt_ofReal_iff'.mp hr).1
  have := ofReal_le_psRadius (h r (by rwa [NNReal.abs_eq]))
  rwa [NNReal.abs_eq, ENNReal.ofReal_coe_nnreal] at this

/-- The ratio formula. Let `cₙ ≠ 0` for all `n`, and let `|cₙ₊₁|/|cₙ| → L`, where `L` is a number
`≥ 0` or `∞`. Then `R = 1/L`, with `1/0 = ∞` and `1/∞ = 0`.

In Lean: the two cases are a real limit `L` and the limit `∞` (`Tendsto … atTop atTop`); the
inverse is taken in `ℝ≥0∞`, where `0⁻¹ = ∞`. -/
@[book "prop:ps-ratio-radius"]
theorem ps_ratio_radius {c : ℕ → ℝ} (hc : ∀ n, c n ≠ 0) :
    (∀ L : ℝ, Tendsto (fun n => |c (n + 1)| / |c n|) atTop (𝓝 L) →
        psRadius c = (ENNReal.ofReal L)⁻¹) ∧
      (Tendsto (fun n => |c (n + 1)| / |c n|) atTop atTop → psRadius c = 0) := by
  refine ⟨fun L hL => ?_, fun h => ?_⟩
  · rw [psRadius_eq_radius]
    apply FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto_ENNReal
    refine (ENNReal.tendsto_ofReal hL).congr fun n => ?_
    simp only [Real.norm_eq_abs, Nat.succ_eq_add_one]
    exact ENNReal.ofReal_div_of_pos (abs_pos.mpr (hc n))
  · rw [psRadius_eq_radius]
    apply FormalMultilinearSeries.ofScalars_radius_eq_zero_of_tendsto
    simpa only [Real.norm_eq_abs] using h

/-- Cauchy-Hadamard formula. Let `ρ = limsup_{n → ∞} ⁿ√|cₙ|`, a number `≥ 0` or `∞`. The radius
of convergence of `∑ cₙ xⁿ` is `R = 1/ρ`, with `1/0 = ∞` and `1/∞ = 0`.

In Lean: the limit superior is Mathlib's `limsup` in `ℝ≥0∞`, which is `∞` when the roots are not
bounded above, and the inverse is taken in `ℝ≥0∞`. -/
@[book "thm:cauchy-hadamard"]
theorem ps_cauchy_hadamard (c : ℕ → ℝ) :
    psRadius c = (limsup (fun n : ℕ => ENNReal.ofReal (|c n| ^ (1 / (n : ℝ)))) atTop)⁻¹ := by
  rw [psRadius_eq_radius, FormalMultilinearSeries.radius_eq_liminf, ENNReal.inv_limsup]
  congr 1
  funext n
  rw [one_div]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow, coe_nnNorm,
    FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]

/-! ### Uniform convergence on smaller intervals -/

/-- Uniform convergence inside the radius. Let `∑ cₙ xⁿ` have the radius of convergence `R > 0`
and the sum `f` on `(-R, R)`, and let `0 < r < R`.

1. The partial sums `sₙ(x) = ∑_{k=0}^n c_k x^k` converge to `f` uniformly on `[-r, r]`, and
   `|f(x) - sₙ(x)| ≤ ∑_{k=n+1}^∞ |c_k| r^k` for `|x| ≤ r`.
2. The function `f` is continuous on `(-R, R)`.

In Lean: the sum is `∑' n, c n * x ^ n`, the tail `∑_{k=n+1}^∞` is written `∑' k, … (k + n + 1)`,
and continuity on `(-R, R)` is continuity at each point `x` with `|x| < R`. -/
@[book "thm:ps-uniform"]
theorem ps_uniform {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hrR : ENNReal.ofReal r < psRadius c) :
    (TendstoUniformlyOn (fun n x => ∑ k ∈ range (n + 1), c k * x ^ k)
        (fun x => ∑' k, c k * x ^ k) atTop (Set.Icc (-r) r) ∧
      ∀ n, ∀ x ∈ Set.Icc (-r) r, |(∑' k, c k * x ^ k) - ∑ k ∈ range (n + 1), c k * x ^ k| ≤
        ∑' k, |c (k + n + 1)| * r ^ (k + n + 1)) ∧
    ∀ x, ENNReal.ofReal |x| < psRadius c → ContinuousAt (fun x => ∑' k, c k * x ^ k) x := by
  have hsum : ∀ {ρ : ℝ}, 0 ≤ ρ → ENNReal.ofReal ρ < psRadius c →
      Summable fun k => |c k| * ρ ^ k := by
    intro ρ hρ h
    rw [← abs_of_nonneg hρ] at h
    refine (ps_summable_abs h).congr fun k => ?_
    rw [abs_mul, abs_pow]
    simp [abs_of_nonneg hρ]
  have hbound : ∀ {ρ : ℝ}, ∀ k, ∀ x ∈ Set.Icc (-ρ) ρ, ‖c k * x ^ k‖ ≤ |c k| * ρ ^ k := by
    intro ρ k x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) k)
      (abs_nonneg _)
  refine ⟨⟨?_, fun n x hx => ?_⟩, fun x hx => ?_⟩
  · have hu := tendstoUniformlyOn_tsum_nat (hsum hr.le hrR) (hbound (ρ := r))
    intro u hu'
    exact (tendsto_add_atTop_nat 1).eventually (hu u hu')
  · have hs : Summable fun k => c k * x ^ k :=
      Summable.of_norm_bounded (hsum hr.le hrR) fun k => hbound k x hx
    rw [← hs.sum_add_tsum_nat_add (n + 1), add_sub_cancel_left]
    have hs' : Summable fun k => |c (k + (n + 1))| * r ^ (k + (n + 1)) :=
      (summable_nat_add_iff (n + 1)).mpr (hsum hr.le hrR)
    have hs2 : Summable fun k => ‖c (k + (n + 1)) * x ^ (k + (n + 1))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hbound (k + (n + 1)) x hx) hs'
    have e : ∀ k, k + (n + 1) = k + n + 1 := fun k => (add_assoc k n 1).symm
    calc |∑' k, c (k + (n + 1)) * x ^ (k + (n + 1))|
        = ‖∑' k, c (k + (n + 1)) * x ^ (k + (n + 1))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k, ‖c (k + (n + 1)) * x ^ (k + (n + 1))‖ := norm_tsum_le_tsum_norm hs2
      _ ≤ ∑' k, |c (k + (n + 1))| * r ^ (k + (n + 1)) :=
          Summable.tsum_le_tsum (fun k => hbound (k + (n + 1)) x hx) hs2 hs'
      _ = ∑' k, |c (k + n + 1)| * r ^ (k + n + 1) := by simp only [e]
  · obtain ⟨ρ, hρ0, hxρ, hρR⟩ := ENNReal.lt_iff_exists_real_btwn.mp hx
    have hxρ' : |x| < ρ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg x)).mp hxρ
    have hcont : ContinuousOn (fun y => ∑' k, c k * y ^ k) (Set.Icc (-ρ) ρ) :=
      continuousOn_tsum (fun k => (continuous_const.mul (continuous_pow k)).continuousOn)
        (hsum hρ0 hρR) (hbound (ρ := ρ))
    refine hcont.continuousAt (Icc_mem_nhds ?_ ?_)
    · linarith [neg_abs_le x]
    · linarith [le_abs_self x]

/-! ### Term by term differentiation and integration -/

/-- The coefficients of the derived series: `∑_{n=1}^∞ n cₙ x^{n-1} = ∑_{n=0}^∞ (n+1) cₙ₊₁ xⁿ`. -/
def psDeriv (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n + 1) * c (n + 1)

/-- The coefficients of the integrated series: `∑_{n=0}^∞ cₙ x^{n+1}/(n+1)` has the coefficient
0 at `x⁰` and `cₙ/(n+1)` at `x^{n+1}`. -/
noncomputable def psInteg (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => c n / (n + 1)

theorem psDeriv_psInteg (c : ℕ → ℝ) : psDeriv (psInteg c) = c := by
  funext n
  simp only [psDeriv, psInteg]
  field_simp

/-- The same radius. A power series, its derived series and its integrated series have the
same radius of convergence.

In Lean: the derived series is the power series `∑ (n + 1) cₙ₊₁ xⁿ` (`psDeriv`), and the
integrated series is the power series with the coefficients `0` and `cₙ/(n + 1)` (`psInteg`). -/
@[book "lem:ps-derived-radius"]
theorem ps_derived_radius (c : ℕ → ℝ) :
    psRadius (psDeriv c) = psRadius c ∧ psRadius (psInteg c) = psRadius c := by
  have key : ∀ c : ℕ → ℝ, psRadius (psDeriv c) = psRadius c := by
    intro c
    apply le_antisymm
    · refine psRadius_le_of_forall fun r hr h => ?_
      obtain ⟨C, hC⟩ := bound_of_lt_psRadius hr h
      refine ofReal_le_psRadius_of_bound hr (max |c 0| (r * C)) fun n => ?_
      rcases n with _ | n
      · simp
      · refine le_max_of_le_right ?_
        have h1 := hC n
        simp only [psDeriv, abs_mul] at h1
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)] at h1
        have h2 : |c (n + 1)| * r ^ n ≤ (↑n + 1) * |c (n + 1)| * r ^ n := by
          have : 0 ≤ |c (n + 1)| * r ^ n := by positivity
          nlinarith [(by positivity : (0 : ℝ) ≤ n)]
        rw [pow_succ]
        nlinarith
    · refine psRadius_le_of_forall fun r hr h => ?_
      obtain ⟨r', hr'0, hrr', hr'R⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
      have hrr : r < r' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mp hrr'
      have hr'pos : 0 < r' := hr.trans_lt hrr
      obtain ⟨C, hC⟩ := bound_of_lt_psRadius hr'0 hr'R
      have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ |c 0| * r' ^ 0).trans (hC 0)
      set q := r / r' with hq
      have hq0 : 0 ≤ q := div_nonneg hr hr'0
      have hq1 : q < 1 := (div_lt_one hr'pos).mpr hrr
      have ht : Tendsto (fun n : ℕ => (n : ℝ) * q ^ n + q ^ n) atTop (𝓝 (0 + 0)) :=
        (tendsto_self_mul_const_pow_of_lt_one hq0 hq1).add
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
      obtain ⟨K, hK⟩ := ht.bddAbove_range
      refine ofReal_le_psRadius_of_bound hr (C / r' * K) fun n => ?_
      have hKn : (n : ℝ) * q ^ n + q ^ n ≤ K := hK ⟨n, rfl⟩
      have e : |psDeriv c n| * r ^ n =
          |c (n + 1)| * r' ^ (n + 1) / r' * ((n : ℝ) * q ^ n + q ^ n) := by
        simp only [psDeriv, abs_mul, hq, div_pow]
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
        field_simp
        ring
      rw [e]
      have h1 : |c (n + 1)| * r' ^ (n + 1) / r' ≤ C / r' :=
        div_le_div_of_nonneg_right (hC (n + 1)) hr'0
      have h2 : 0 ≤ (n : ℝ) * q ^ n + q ^ n := by positivity
      calc |c (n + 1)| * r' ^ (n + 1) / r' * ((n : ℝ) * q ^ n + q ^ n)
          ≤ C / r' * ((n : ℝ) * q ^ n + q ^ n) := mul_le_mul_of_nonneg_right h1 h2
        _ ≤ C / r' * K := mul_le_mul_of_nonneg_left hKn (div_nonneg hC0 hr'0)
  refine ⟨key c, ?_⟩
  rw [← key (psInteg c), psDeriv_psInteg]

/-- Term by term differentiation. Let `f(x) = ∑_{n=0}^∞ cₙ xⁿ` have the radius of convergence
`R > 0`. Then `f` is differentiable on `(-R, R)`, and `f'(x) = ∑_{n=1}^∞ n cₙ x^{n-1}` for
`|x| < R`, where the derived series has the same radius `R`.

In Lean: the derived series is written `∑' n, psDeriv c n * x ^ n`; a point `x` with `|x| < R`
exists only when `R > 0`. -/
@[book "thm:power-series-differentiable"]
theorem power_series_differentiable {c : ℕ → ℝ} {x : ℝ} (hx : ENNReal.ofReal |x| < psRadius c) :
    HasDerivAt (fun y => ∑' n, c n * y ^ n) (∑' n, psDeriv c n * x ^ n) x ∧
      psRadius (psDeriv c) = psRadius c := by
  have hR := (ps_derived_radius c).1
  refine ⟨?_, hR⟩
  obtain ⟨r, hr0, hxr, hrR⟩ := ENNReal.lt_iff_exists_real_btwn.mp hx
  have hxr' : |x| < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg x)).mp hxr
  have hdsum : Summable fun n => |psDeriv c n| * r ^ n := by
    have h := ps_summable_abs (c := psDeriv c) (x := r) (by rwa [hR, abs_of_nonneg hr0])
    refine h.congr fun n => ?_
    rw [abs_mul, abs_pow, abs_of_nonneg hr0]
  set u : ℕ → ℝ := fun n => |c n| * n * r ^ (n - 1) with hu
  have hus : Summable u := by
    rw [← summable_nat_add_iff 1]
    refine hdsum.congr fun n => ?_
    simp only [hu, psDeriv, abs_mul, Nat.add_sub_cancel]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    push_cast
    ring
  have hderiv : ∀ n y, y ∈ Set.Ioo (-r) r →
      HasDerivAt (fun z => c n * z ^ n) (c n * (n * y ^ (n - 1))) y :=
    fun n y _ => (hasDerivAt_pow n y).const_mul (c n)
  have hbd : ∀ n y, y ∈ Set.Ioo (-r) r → ‖c n * (n * y ^ (n - 1))‖ ≤ u n := by
    intro n y hy
    have hy' : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    change |c n| * (n * |y| ^ (n - 1)) ≤ |c n| * n * r ^ (n - 1)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy' _) (Nat.cast_nonneg n))
      (abs_nonneg _)
  have hxI : x ∈ Set.Ioo (-r) r := ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have h0I : (0 : ℝ) ∈ Set.Ioo (-r) r :=
    ⟨by linarith [hr0, abs_nonneg x], by linarith [abs_nonneg x]⟩
  have hD := hasDerivAt_tsum_of_isPreconnected hus isOpen_Ioo isPreconnected_Ioo hderiv hbd h0I
    (ps_hasSum_at_zero c).summable hxI
  convert hD using 1
  have hsx : Summable fun n => c n * (n * x ^ (n - 1)) :=
    Summable.of_norm_bounded hus fun n => hbd n x hxI
  rw [hsx.tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add, psDeriv, Nat.add_sub_cancel]
  refine tsum_congr fun n => ?_
  push_cast
  ring

/-- The coefficients of the derived series, taken `k` times, are `(n + k)(n + k - 1) ⋯ (n + 1)
c_{n+k}`. -/
theorem psDeriv_iterate (c : ℕ → ℝ) (k n : ℕ) :
    psDeriv^[k] c n = ((n + k).descFactorial k : ℝ) * c (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', psDeriv, ih, show n + (k + 1) = n + 1 + k by ring,
      Nat.descFactorial_succ, show n + 1 + k - k = n + 1 by omega]
    push_cast
    ring

theorem psRadius_psDeriv_iterate (c : ℕ → ℝ) (k : ℕ) : psRadius (psDeriv^[k] c) = psRadius c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', (ps_derived_radius _).1, ih]

theorem isOpen_psInterval (R : ℝ≥0∞) : IsOpen {x : ℝ | ENNReal.ofReal |x| < R} :=
  isOpen_lt (ENNReal.continuous_ofReal.comp continuous_abs) continuous_const

/-- The `k`-th derivative of the sum is the sum of the derived series taken `k` times. -/
theorem iteratedDeriv_ps (c : ℕ → ℝ) (k : ℕ) {x : ℝ} (hx : ENNReal.ofReal |x| < psRadius c) :
    iteratedDeriv k (fun y => ∑' n, c n * y ^ n) x = ∑' n, psDeriv^[k] c n * x ^ n := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun y => ∑' n, c n * y ^ n) =ᶠ[𝓝 x]
        fun y => ∑' n, psDeriv^[k] c n * y ^ n :=
      Filter.eventually_of_mem ((isOpen_psInterval _).mem_nhds hx) fun y hy => ih hy
    rw [hev.deriv_eq]
    have hx' : ENNReal.ofReal |x| < psRadius (psDeriv^[k] c) := by
      rwa [psRadius_psDeriv_iterate]
    rw [(power_series_differentiable hx').1.deriv, Function.iterate_succ_apply']

/-- Power series are smooth. Let `f(x) = ∑ cₙ xⁿ` have the radius `R > 0`. Then `f` has
derivatives of all orders on `(-R, R)`, so it is of the class `C^k` for every `k`, and
`f^{(k)}(x) = ∑_{n=k}^∞ n(n - 1) ⋯ (n - k + 1) cₙ x^{n-k}`. In particular `f^{(k)}(0) = k! c_k`,
that is `c_k = f^{(k)}(0)/k!` for `k = 0, 1, 2, …`.

In Lean: the sum runs over all `n`; the factor `n.descFactorial k = n(n - 1) ⋯ (n - k + 1)` is
zero for `n < k`. -/
@[book "cor:ps-smooth"]
theorem ps_smooth (c : ℕ → ℝ) :
    (∀ k : ℕ, ContDiffOn ℝ k (fun y => ∑' n, c n * y ^ n) {x | ENNReal.ofReal |x| < psRadius c}) ∧
    (∀ k : ℕ, ∀ x, ENNReal.ofReal |x| < psRadius c →
      iteratedDeriv k (fun y => ∑' n, c n * y ^ n) x =
        ∑' n, (n.descFactorial k : ℝ) * c n * x ^ (n - k)) ∧
    (0 < psRadius c → ∀ k : ℕ, c k = iteratedDeriv k (fun y => ∑' n, c n * y ^ n) 0 / k !) := by
  refine ⟨fun k => ?_, fun k x hx => ?_, fun hR k => ?_⟩
  · rcases eq_or_ne (psRadius c) 0 with h0 | h0
    · intro x hx
      simp [h0] at hx
    have hp := (FormalMultilinearSeries.ofScalars ℝ c).hasFPowerSeriesOnBall
      (by rw [← psRadius_eq_radius]; exact pos_iff_ne_zero.mpr h0)
    have hsum : (FormalMultilinearSeries.ofScalars ℝ c).sum = fun y => ∑' n, c n * y ^ n := by
      funext y
      change ∑' n, (FormalMultilinearSeries.ofScalars ℝ c n) (fun _ => y) = _
      exact tsum_congr fun n => by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have hset : Metric.eball (0 : ℝ) (FormalMultilinearSeries.ofScalars ℝ c).radius =
        {x | ENNReal.ofReal |x| < psRadius c} := by
      ext y
      simp [Metric.mem_eball, edist_dist, psRadius_eq_radius]
    have hu : UniqueDiffOn ℝ
        (Metric.eball (0 : ℝ) (FormalMultilinearSeries.ofScalars ℝ c).radius) := by
      rw [hset]
      exact (isOpen_psInterval _).uniqueDiffOn
    rw [← hsum, ← hset]
    exact hp.analyticOnNhd.contDiffOn hu
  · rw [iteratedDeriv_ps c k hx]
    have hs : Summable fun n => psDeriv^[k] c n * x ^ n :=
      ps_summable (by rwa [psRadius_psDeriv_iterate])
    have hs' : Summable fun n => (n.descFactorial k : ℝ) * c n * x ^ (n - k) := by
      rw [← summable_nat_add_iff k]
      refine hs.congr fun n => ?_
      rw [psDeriv_iterate, Nat.add_sub_cancel]
    rw [← hs'.sum_add_tsum_nat_add k, Finset.sum_eq_zero, zero_add]
    · refine tsum_congr fun n => ?_
      rw [psDeriv_iterate, Nat.add_sub_cancel]
    · intro n hn
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hn)]
      simp
  · have hx : ENNReal.ofReal |(0 : ℝ)| < psRadius c := by simpa using hR
    rw [iteratedDeriv_ps c k hx, (ps_hasSum_at_zero _).tsum_eq, psDeriv_iterate, zero_add,
      Nat.descFactorial_self]
    field_simp

/-- Derivatives at a point depend only on the values near the point. -/
theorem ps_iteratedDeriv_eventuallyEq {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) (k : ℕ) :
    iteratedDeriv k f =ᶠ[𝓝 x] iteratedDeriv k g := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact ih.deriv

/-- Uniqueness of coefficients. If `∑ aₙ xⁿ` and `∑ bₙ xⁿ` converge and have the same sum on an
interval `(-δ, δ)` with `δ > 0`, then `aₙ = bₙ` for all `n`. -/
@[book "cor:ps-uniqueness"]
theorem ps_uniqueness {a b : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x, |x| < δ → ∃ L, SeriesHasSum (fun n => a n * x ^ n) L ∧
      SeriesHasSum (fun n => b n * x ^ n) L) :
    a = b := by
  have hRa : ENNReal.ofReal δ ≤ psRadius a :=
    ofReal_le_psRadius_of_forall fun x hx => let ⟨L, hL, _⟩ := h x hx; ⟨L, hL⟩
  have hRb : ENNReal.ofReal δ ≤ psRadius b :=
    ofReal_le_psRadius_of_forall fun x hx => let ⟨L, _, hL⟩ := h x hx; ⟨L, hL⟩
  have hin : ∀ {c : ℕ → ℝ}, ENNReal.ofReal δ ≤ psRadius c → ∀ x, |x| < δ →
      ENNReal.ofReal |x| < psRadius c := fun hc x hx =>
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hx) hc
  have heq : (fun y => ∑' n, a n * y ^ n) =ᶠ[𝓝 0] fun y => ∑' n, b n * y ^ n := by
    have hmem : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hδ
    refine Filter.eventually_of_mem hmem fun x hx => ?_
    have hx' : |x| < δ := abs_lt.mpr hx
    obtain ⟨L, hLa, hLb⟩ := h x hx'
    have ea := seriesHasSum_unique (seriesHasSum_of_hasSum (ps_hasSum (hin hRa x hx'))) hLa
    have eb := seriesHasSum_unique (seriesHasSum_of_hasSum (ps_hasSum (hin hRb x hx'))) hLb
    exact ea.trans eb.symm
  funext k
  have h0a : 0 < psRadius a := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) hRa
  have h0b : 0 < psRadius b := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) hRb
  rw [(ps_smooth a).2.2 h0a k, (ps_smooth b).2.2 h0b k,
    (ps_iteratedDeriv_eventuallyEq heq k).eq_of_nhds]

/-- Term by term integration. Let `f(x) = ∑ cₙ xⁿ` have the radius `R > 0`. For `|x| < R`,
`∫_0^x f(t) dt = ∑_{n=0}^∞ cₙ x^{n+1}/(n + 1)`. -/
@[book "prop:ps-integrate"]
theorem ps_integrate {c : ℕ → ℝ} {x : ℝ} (hx : ENNReal.ofReal |x| < psRadius c) :
    ∫ t in (0 : ℝ)..x, (∑' n, c n * t ^ n) = ∑' n, c n / (n + 1) * x ^ (n + 1) := by
  have hRI := (ps_derived_radius c).2
  have hin : ∀ y ∈ Set.uIcc 0 x, ENNReal.ofReal |y| < psRadius c := by
    intro y hy
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hx
    rcases Set.mem_uIcc.mp hy with h | h
    · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]
      exact h.2
    · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]
      linarith [h.1]
  have hderiv : ∀ y ∈ Set.uIcc 0 x,
      HasDerivAt (fun z => ∑' n, psInteg c n * z ^ n) (∑' n, c n * y ^ n) y := by
    intro y hy
    have hy' : ENNReal.ofReal |y| < psRadius (psInteg c) := by rw [hRI]; exact hin y hy
    have := (power_series_differentiable hy').1
    rwa [psDeriv_psInteg] at this
  have hcont : ContinuousOn (fun t => ∑' n, c n * t ^ n) (Set.uIcc 0 x) := fun y hy =>
    (power_series_differentiable (hin y hy)).1.continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable),
    (ps_hasSum_at_zero _).tsum_eq, psInteg, sub_zero]
  have hxI : ENNReal.ofReal |x| < psRadius (psInteg c) := by rw [hRI]; exact hx
  rw [(ps_summable hxI).tsum_eq_zero_add]
  simp only [psInteg, zero_mul, zero_add]

/-! ### Taylor series and analytic functions -/

/-- Let `f` have derivatives of all orders on an open interval that contains `a`. The Taylor series
of `f` at `a` is the power series `∑_{n=0}^∞ f^{(n)}(a)/n! (x - a)^n`. Its partial sum of degree
`n` is the Taylor polynomial `T_n(x)` of `f` at `a`.

In Lean: the coefficient `f^{(n)}(a)/n!`, with Mathlib's `iteratedDeriv`. -/
@[book "def:taylor-series"]
noncomputable def psTaylorCoeff (f : ℝ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n f a / n !

/-- The terms of the Taylor series of `f` at `a`, at the point `x`.

In Lean: the power series with the coefficients `psTaylorCoeff f a` and the centre `a`. -/
@[book "def:taylor-series"]
noncomputable def psTaylorSeries (f : ℝ → ℝ) (a x : ℝ) : ℕ → ℝ :=
  psTerm (psTaylorCoeff f a) a x

/-- The partial sum of degree `n` of the Taylor series is Mathlib's Taylor polynomial
`taylorWithinEval` on a set where the derivatives within the set are the derivatives. -/
theorem psTaylorSeries_partialSum_within (f : ℝ → ℝ) (a x : ℝ) {s : Set ℝ} (n : ℕ)
    (hd : ∀ k ≤ n, iteratedDerivWithin k f s a = iteratedDeriv k f a) :
    seriesPartialSum (psTaylorSeries f a x) (n + 1) = taylorWithinEval f n s a x := by
  rw [taylor_within_apply, seriesPartialSum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hd k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), smul_eq_mul, psTaylorSeries, psTerm,
    psTaylorCoeff, div_eq_mul_inv]
  ring

/-- The partial sum of degree `n` of the Taylor series is the Taylor polynomial `T_n(x)`. -/
theorem psTaylorSeries_partialSum (f : ℝ → ℝ) (a x : ℝ) (n : ℕ) :
    seriesPartialSum (psTaylorSeries f a x) (n + 1) = taylorWithinEval f n Set.univ a x :=
  psTaylorSeries_partialSum_within f a x n fun k _ => by rw [iteratedDerivWithin_univ]

/-- A function `f` is analytic at `a` when there are a `δ > 0` and coefficients `cₙ` with
`f(x) = ∑_{n=0}^∞ cₙ (x - a)ⁿ` for all `x` with `|x - a| < δ`. -/
@[book "def:analytic-at"]
def PsAnalyticAt (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ δ > 0, ∃ c : ℕ → ℝ, ∀ x, |x - a| < δ → SeriesHasSum (psTerm c a x) (f x)

/-- A function is analytic on an open interval `I` when it is analytic at each point of `I`. -/
@[book "def:analytic-at"]
def PsAnalyticOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ a ∈ I, PsAnalyticAt f a

/-- The analytic functions of the book are Mathlib's `AnalyticAt`. -/
theorem psAnalyticAt_iff (f : ℝ → ℝ) (a : ℝ) : PsAnalyticAt f a ↔ AnalyticAt ℝ f a := by
  constructor
  · rintro ⟨δ, hδ, c, h⟩
    have hR : ENNReal.ofReal δ ≤ psRadius c := ofReal_le_psRadius_of_forall fun y hy =>
      ⟨f (y + a), by
        have h' := h (y + a) (by simpa using hy)
        rwa [show psTerm c a (y + a) = fun n => c n * y ^ n by funext n; simp [psTerm]] at h'⟩
    refine ⟨FormalMultilinearSeries.ofScalars ℝ c, ?_⟩
    rw [hasFPowerSeriesAt_iff']
    have hmem : Set.Ioo (a - δ) (a + δ) ∈ 𝓝 a := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with z hz
    have hz' : |z - a| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hlt : ENNReal.ofReal |z - a| < psRadius c :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hz') hR
    have e := seriesHasSum_unique (seriesHasSum_of_hasSum (ps_hasSum hlt)) (h z hz')
    rw [← e]
    convert ps_hasSum hlt using 1
    funext n
    rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
  · rintro ⟨p, hp⟩
    rw [hasFPowerSeriesAt_iff'] at hp
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hp
    refine ⟨δ, hδ, fun n => p.coeff n, fun x hx => ?_⟩
    have hs := hball (by rwa [Real.dist_eq] : dist x a < δ)
    have e : psTerm (fun n => p.coeff n) a x = fun n => (x - a) ^ n • p.coeff n := by
      funext n
      rw [psTerm, smul_eq_mul, mul_comm]
    rw [e]
    exact seriesHasSum_of_hasSum hs

/-- Convergence of a Taylor series. Let `f` have derivatives of all orders on
`I = (a - r, a + r)`, and suppose that there are constants `M` and `K` with
`|f^{(n)}(x)| ≤ M Kⁿ` for all `n ≥ 0` and all `x ∈ I`. Then the Taylor series of `f` at `a`
converges to `f(x)` for every `x ∈ I`.

In Lean: derivatives of all orders on `I` means that `f` is of the class `C^n` on `I` for every
`n`. -/
@[book "thm:taylor-series-converges"]
theorem ps_taylor_series_converges {f : ℝ → ℝ} {a r M K : ℝ}
    (hf : ∀ n : ℕ, ContDiffOn ℝ n f (Set.Ioo (a - r) (a + r)))
    (hb : ∀ n : ℕ, ∀ x ∈ Set.Ioo (a - r) (a + r), |iteratedDeriv n f x| ≤ M * K ^ n)
    {x : ℝ} (hx : x ∈ Set.Ioo (a - r) (a + r)) :
    SeriesHasSum (psTaylorSeries f a x) (f x) := by
  have ha : a ∈ Set.Ioo (a - r) (a + r) := ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  rcases eq_or_ne x a with hxa | hxa
  · rw [hxa]
    have h0 := ps_seriesHasSum_center (psTaylorCoeff f a) a
    rw [psTaylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
    exact h0
  have hsub : Set.uIcc a x ⊆ Set.Ioo (a - r) (a + r) := Set.ordConnected_Ioo.uIcc_subset ha hx
  have hcda : ∀ k : ℕ, ContDiffAt ℝ k f a := fun k => (hf k).contDiffAt (Ioo_mem_nhds ha.1 ha.2)
  have hT : ∀ n, seriesPartialSum (psTaylorSeries f a x) (n + 1) =
      taylorWithinEval f n (Set.uIcc a x) a x := fun n =>
    psTaylorSeries_partialSum_within f a x n fun k _ =>
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxa.symm) (hcda k) Set.left_mem_uIcc
  have hrem : ∀ n : ℕ, |f x - seriesPartialSum (psTaylorSeries f a x) (n + 1)| ≤
      |M| * (|K| * |x - a|) ^ (n + 1) / (n + 1)! := by
    intro n
    have hcd : ContDiffOn ℝ (n + 1) f (Set.uIcc a x) := by
      have := (hf (n + 1)).mono hsub
      exact_mod_cast this
    obtain ⟨y, hy, hy'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxa.symm hcd
    have hyI : y ∈ Set.Ioo (a - r) (a + r) := hsub (Set.uIoo_subset_uIcc_self hy)
    rw [hT, hy', abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1)!),
      div_le_div_iff_of_pos_right (by positivity)]
    calc |iteratedDeriv (n + 1) f y| * |(x - a) ^ (n + 1)|
        ≤ (M * K ^ (n + 1)) * |x - a| ^ (n + 1) := by
          rw [abs_pow]
          exact mul_le_mul_of_nonneg_right (hb (n + 1) y hyI) (by positivity)
      _ ≤ (|M| * |K| ^ (n + 1)) * |x - a| ^ (n + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc M * K ^ (n + 1) ≤ |M * K ^ (n + 1)| := le_abs_self _
            _ = |M| * |K| ^ (n + 1) := by rw [abs_mul, abs_pow]
      _ = |M| * (|K| * |x - a|) ^ (n + 1) := by ring
  have hlim : Tendsto (fun n : ℕ => |M| * (|K| * |x - a|) ^ (n + 1) / (n + 1)!) atTop (𝓝 0) := by
    have h := ((FloorSemiring.tendsto_pow_div_factorial_atTop (|K| * |x - a|)).comp
      (tendsto_add_atTop_nat 1)).const_mul |M|
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, mul_div_assoc]
  have hconv : Tendsto (fun n => seriesPartialSum (psTaylorSeries f a x) (n + 1)) atTop
      (𝓝 (f x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hrem n
  exact (tendsto_add_atTop_iff_nat 1).mp hconv

/-! ### The binomial series -/

/-- For a real number `α` and an integer `n ≥ 0`, the binomial coefficient is
`(α choose n) = α(α - 1) ⋯ (α - n + 1)/n!`, with `(α choose 0) = 1`. -/
@[book "def:ps-binomial-series"]
noncomputable def psBinomCoeff (α : ℝ) (n : ℕ) : ℝ :=
  (∏ k ∈ range n, (α - k)) / n !

/-- The binomial series with the exponent `α` is the power series `∑_{n=0}^∞ (α choose n) xⁿ`.

In Lean: the function gives the terms of the series at the point `x`. -/
@[book "def:ps-binomial-series"]
noncomputable def psBinomialSeries (α x : ℝ) : ℕ → ℝ :=
  fun n => psBinomCoeff α n * x ^ n

theorem psBinomCoeff_zero (α : ℝ) : psBinomCoeff α 0 = 1 := by
  simp [psBinomCoeff]

theorem ps_descPochhammer_smeval (α : ℝ) (n : ℕ) :
    (descPochhammer ℤ n).smeval α = ∏ k ∈ range n, (α - k) := by
  induction n with
  | zero => rw [descPochhammer_zero, Polynomial.smeval_one, npow_zero, one_smul, prod_range_zero]
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, npow_one, npow_zero, nsmul_one,
      prod_range_succ]

/-- The binomial coefficient of the book is Mathlib's `Ring.choose`. -/
theorem psBinomCoeff_eq_choose (α : ℝ) (n : ℕ) : psBinomCoeff α n = Ring.choose α n := by
  rw [Ring.choose_eq_smul, ps_descPochhammer_smeval, smul_eq_mul, psBinomCoeff, div_eq_inv_mul]

theorem ofScalars_psBinomCoeff (α : ℝ) :
    FormalMultilinearSeries.ofScalars ℝ (psBinomCoeff α) = binomialSeries ℝ α := by
  rw [binomialSeries]
  congr 1
  funext n
  exact psBinomCoeff_eq_choose α n

/-- The radius of the binomial series. If `α` is not a natural number, the binomial series has
the radius 1. -/
@[book "lem:ps-binomial-radius"]
theorem ps_binomial_radius {α : ℝ} (hα : ∀ m : ℕ, α ≠ m) : psRadius (psBinomCoeff α) = 1 := by
  rw [psRadius_eq_radius, ofScalars_psBinomCoeff, binomialSeries_radius_eq_one hα]

/-- Binomial series. Let `α = p/q` be rational, with integers `p` and `q ≥ 1`. Then
`(1 + x)^α = ∑_{n=0}^∞ (α choose n) xⁿ` for `|x| < 1`.

In Lean: `(1 + x)^α` is the real power `Real.rpow`. The proof holds for every real exponent `α`,
so the statement is made for all `α`, which contains the rational case. -/
@[book "thm:binomial-series"]
theorem ps_binomial_series (α : ℝ) {x : ℝ} (hx : |x| < 1) :
    SeriesHasSum (psBinomialSeries α x) ((1 + x) ^ α) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_lt_one.mpr hx
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum hmem
  rw [zero_add] at h
  refine seriesHasSum_of_hasSum ?_
  convert h using 1
  funext n
  rw [psBinomialSeries, binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    psBinomCoeff_eq_choose]

/-! ### Abel's theorem and the digits of π -/

/-- Abel's theorem. Let `∑_{n=0}^∞ cₙ` converge with the sum `s`. Then `∑ cₙ xⁿ` converges for
`|x| < 1`, and its sum `f` satisfies `lim_{x → 1^-} f(x) = s`.

In Lean: the left limit is `ContLeftLimit` of Chapter 5 on the interval `(-1, 1)`. -/
@[book "thm:abel"]
theorem ps_abel {c : ℕ → ℝ} {s : ℝ} (h : SeriesHasSum c s) :
    (∀ x, |x| < 1 → SeriesConverges fun n => c n * x ^ n) ∧
      ContLeftLimit (Set.Ioo (-1) 1) (fun x => ∑' n, c n * x ^ n) 1 s := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have e : (fun n => c n * (1 : ℝ) ^ n) = c := by
      funext n
      simp
    have h1 : SeriesConverges fun n => c n * (1 : ℝ) ^ n := ⟨s, by rw [e]; exact h⟩
    have hd := ps_domination (x := x) h1 (by rwa [abs_one])
    exact seriesConverges_of_summable ((seriesConvergesAbsolutely_iff_summable _).mp hd)
  · rw [contLeftLimit_iff]
    exact (Real.tendsto_tsum_powerSeries_nhdsWithin_lt h).mono_left
      (nhdsWithin_mono _ Set.inter_subset_right)

/-- Steps 3 to 7 of the algorithm for the digits of π: the loop for one value of `m`. From the
state `t`, `k`, `a` it adds `(-1)^k ⌊t/(2k + 1)⌋` to `a` and sets `t = ⌊t/m²⌋` and `k = k + 1`,
while `t > 0`. It returns `a_m` and `K_m`.

In Lean: the loop also stops for `m < 2`, which the algorithm never uses. -/
@[book "alg:machin"]
def psMachinLoop (m t k : ℕ) (a : ℤ) : ℤ × ℕ :=
  if h : t = 0 ∨ m < 2 then (a, k)
  else psMachinLoop m (t / (m * m)) (k + 1) (a + (-1) ^ k * ((t / (2 * k + 1) : ℕ) : ℤ))
termination_by t
decreasing_by
  rw [not_or, not_lt] at h
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h.1) (by nlinarith [h.2])

/-- The algorithm for the digits of π by Machin's formula, with `n` digits and `g` guard digits.
It sets `S = 10^{n+g}`, runs the loop for `m = 5` and `m = 239` from `t = ⌊S/m⌋`, `a_m = 0`,
`k = 0`, puts `P = 16 a₅ - 4 a₂₃₉` and `E = 16(K₅ + 1) + 4(K₂₃₉ + 1)`, and returns
`⌊(P - E)/10^g⌋` when it equals `⌊(P + E)/10^g⌋`.

In Lean: the answer `none` means that the algorithm has to run again with a larger `g`. -/
@[book "alg:machin"]
def psMachin (n g : ℕ) : Option ℤ :=
  let S := 10 ^ (n + g)
  let r5 := psMachinLoop 5 (S / 5) 0 0
  let r239 := psMachinLoop 239 (S / 239) 0 0
  let P : ℤ := 16 * r5.1 - 4 * r239.1
  let E : ℤ := 16 * (r5.2 + 1) + 4 * (r239.2 + 1)
  if (P - E) / 10 ^ g = (P + E) / 10 ^ g then some ((P - E) / 10 ^ g) else none

/-- The loop keeps `t = ⌊S/m^{2k+1}⌋` and adds the terms `⌊S/((2k + 1) m^{2k+1})⌋`, and it
stops with `⌊S/m^{2K+1}⌋ = 0`. -/
theorem psMachinLoop_spec (m S : ℕ) (hm : 2 ≤ m) (t : ℕ) : ∀ k a, t = S / m ^ (2 * k + 1) →
    (psMachinLoop m t k a).1 = a + ∑ i ∈ Finset.Ico k (psMachinLoop m t k a).2,
      (-1) ^ i * ((S / ((2 * i + 1) * m ^ (2 * i + 1)) : ℕ) : ℤ) ∧
    S / m ^ (2 * (psMachinLoop m t k a).2 + 1) = 0 ∧ k ≤ (psMachinLoop m t k a).2 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro k a ht
  rw [psMachinLoop]
  split_ifs with h
  · have ht0 : t = 0 := by omega
    rw [ht0] at ht
    exact ⟨by simp, ht.symm, le_rfl⟩
  · rw [not_or, not_lt] at h
    have hlt : t / (m * m) < t := Nat.div_lt_self (Nat.pos_of_ne_zero h.1) (by nlinarith)
    have ht' : t / (m * m) = S / m ^ (2 * (k + 1) + 1) := by
      rw [ht, Nat.div_div_eq_div_mul]
      congr 1
      ring
    obtain ⟨h1, h2, h3⟩ := ih _ hlt (k + 1) (a + (-1) ^ k * ((t / (2 * k + 1) : ℕ) : ℤ)) ht'
    refine ⟨?_, h2, by omega⟩
    have hterm : t / (2 * k + 1) = S / ((2 * k + 1) * m ^ (2 * k + 1)) := by
      rw [ht, Nat.div_div_eq_div_mul, Nat.mul_comm (m ^ (2 * k + 1))]
    have hkK : k < (psMachinLoop m (t / (m * m)) (k + 1)
        (a + (-1) ^ k * ((t / (2 * k + 1) : ℕ) : ℤ))).2 := by omega
    rw [h1, Finset.sum_eq_sum_Ico_succ_bot hkK, hterm]
    ring

theorem ps_natDiv_bounds (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b < (a / b : ℕ) + 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have e : (a : ℝ) = b * (a / b : ℕ) + (a % b : ℕ) := by exact_mod_cast (Nat.div_add_mod a b).symm
  have h2 : ((a % b : ℕ) : ℝ) < b := by exact_mod_cast Nat.mod_lt a hb
  have h3 : (0 : ℝ) ≤ (a % b : ℕ) := Nat.cast_nonneg _
  constructor
  · rw [le_div_iff₀ hb', e]
    nlinarith
  · rw [div_lt_iff₀ hb', e]
    nlinarith

/-- The loop for `m` gives `a_m` with `|a_m - S arctan(1/m)| < K_m + 1`. -/
theorem psMachin_arctan_bound (m S : ℕ) (hm : 2 ≤ m) :
    |((psMachinLoop m (S / m) 0 0).1 : ℝ) - S * Real.arctan (m : ℝ)⁻¹| <
      (psMachinLoop m (S / m) 0 0).2 + 1 := by
  obtain ⟨h1, h2, -⟩ := psMachinLoop_spec m S hm (S / m) 0 0 (by simp)
  set K := (psMachinLoop m (S / m) 0 0).2 with hK
  set T : ℕ → ℝ := fun i => (S : ℝ) / ((2 * i + 1) * (m : ℝ) ^ (2 * i + 1)) with hT
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hden : ∀ i : ℕ, (0 : ℝ) < (2 * i + 1) * (m : ℝ) ^ (2 * i + 1) := fun i =>
    mul_pos (by positivity) (pow_pos hmpos _)
  have hsum : HasSum (fun i => (-1) ^ i * T i) (S * Real.arctan (m : ℝ)⁻¹) := by
    have hx : ‖(m : ℝ)⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos hmpos]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    convert (Real.hasSum_arctan hx).mul_left (S : ℝ) using 1
    funext i
    simp only [hT]
    push_cast
    rw [inv_pow]
    field_simp
  have hT0 : ∀ i, 0 ≤ T i := fun i => div_nonneg (Nat.cast_nonneg _) (hden i).le
  have hanti : Antitone T := by
    refine antitone_nat_of_succ_le fun i => ?_
    simp only [hT]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hden i)
    push_cast
    have h1m : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have e : (m : ℝ) ^ (2 * (i + 1) + 1) = (m : ℝ) ^ (2 * i + 1) * (m : ℝ) ^ 2 := by ring
    rw [e]
    have hp : (0 : ℝ) ≤ (m : ℝ) ^ (2 * i + 1) := (pow_pos hmpos _).le
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith [mul_le_mul_of_nonneg_left h1m hp]
  have hlim : Tendsto T atTop (𝓝 0) := by
    have heq : (fun i => |(-1) ^ i * T i|) = T := by
      funext i
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hT0 i)]
    have := hsum.summable.tendsto_atTop_zero.abs
    rwa [abs_zero, heq] at this
  obtain ⟨L, hL, -, hbound⟩ := series_alternating_test hanti hlim
  have hLeq : L = S * Real.arctan (m : ℝ)⁻¹ := seriesHasSum_unique hL (seriesHasSum_of_hasSum hsum)
  have htail := hbound K
  have hTK : T K < 1 := by
    have hlt : S < m ^ (2 * K + 1) := by
      by_contra hc
      have := Nat.div_pos (not_lt.mp hc) (pow_pos (by omega) _)
      omega
    simp only [hT]
    rw [div_lt_one (hden K)]
    have h' : (S : ℝ) < (m : ℝ) ^ (2 * K + 1) := by exact_mod_cast hlt
    have hp : (0 : ℝ) ≤ (m : ℝ) ^ (2 * K + 1) := (pow_pos hmpos _).le
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith
  have hfloor : |((psMachinLoop m (S / m) 0 0).1 : ℝ) -
      seriesPartialSum (fun n => (-1) ^ n * T n) K| ≤ K := by
    rw [h1]
    simp only [Int.cast_add, Int.cast_zero, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast]
    rw [zero_add, ← Finset.range_eq_Ico, seriesPartialSum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum1 : ∑ i ∈ Finset.range K, (1 : ℝ) = K := by simp
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans hsum1.le
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    obtain ⟨hlo, hhi⟩ := ps_natDiv_bounds S ((2 * i + 1) * m ^ (2 * i + 1))
      (Nat.mul_pos (by omega) (pow_pos (by omega) _))
    push_cast at hlo hhi
    rw [abs_le]
    simp only [hT]
    constructor <;> linarith
  rw [← hLeq]
  calc |((psMachinLoop m (S / m) 0 0).1 : ℝ) - L|
      ≤ |((psMachinLoop m (S / m) 0 0).1 : ℝ) - seriesPartialSum (fun n => (-1) ^ n * T n) K| +
        |seriesPartialSum (fun n => (-1) ^ n * T n) K - L| := abs_sub_le _ _ _
    _ < K + 1 := by
      rw [abs_sub_comm (seriesPartialSum _ K) L]
      linarith

theorem ps_floor_of_ediv_eq {P E : ℤ} {g : ℕ} {y : ℝ} (hlo : ((P - E : ℤ) : ℝ) < y * 10 ^ g)
    (hhi : y * 10 ^ g < ((P + E : ℤ) : ℝ)) (hq : (P - E) / 10 ^ g = (P + E) / 10 ^ g) :
    (P - E) / 10 ^ g = ⌊y⌋ := by
  have hg : (0 : ℝ) < 10 ^ g := by positivity
  have h1 := Int.ediv_mul_le (P - E) (by positivity : (10 : ℤ) ^ g ≠ 0)
  have h2 := Int.lt_ediv_add_one_mul_self (P + E) (by positivity : (0 : ℤ) < 10 ^ g)
  rw [← hq] at h2
  have h1' : (((P - E) / 10 ^ g : ℤ) : ℝ) * 10 ^ g ≤ ((P - E : ℤ) : ℝ) := by exact_mod_cast h1
  have h2' : ((P + E : ℤ) : ℝ) < ((((P - E) / 10 ^ g : ℤ) : ℝ) + 1) * 10 ^ g := by
    exact_mod_cast h2
  rw [eq_comm, Int.floor_eq_iff]
  constructor
  · by_contra hc
    nlinarith [mul_lt_mul_of_pos_right (not_le.mp hc) hg]
  · by_contra hc
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.mp hc) hg.le]

/-- The digits are correct. If the algorithm for the digits of π returns an integer `D`, then
`D = ⌊10ⁿ π⌋`, so `D` is 3 followed by the first `n` decimal digits of π.

In Lean: the algorithm is `psMachin n g`, which returns `some D`. The proof uses Mathlib's
series for `arctan` and Machin's formula `π/4 = 4 arctan(1/5) - arctan(1/239)`. -/
@[book "prop:ps-machin-correct"]
theorem ps_machin_correct {n g : ℕ} {D : ℤ} (h : psMachin n g = some D) :
    D = ⌊(10 : ℝ) ^ n * Real.pi⌋ := by
  have b5 := psMachin_arctan_bound 5 (10 ^ (n + g)) (by norm_num)
  have b239 := psMachin_arctan_bound 239 (10 ^ (n + g)) (by norm_num)
  rcases h5 : psMachinLoop 5 (10 ^ (n + g) / 5) 0 0 with ⟨a5, K5⟩
  rcases h239 : psMachinLoop 239 (10 ^ (n + g) / 239) 0 0 with ⟨a239, K239⟩
  rw [h5] at b5
  rw [h239] at b239
  simp only [psMachin, h5, h239] at h
  split_ifs at h with hq
  rw [← Option.some.inj h]
  push_cast at b5 b239
  obtain ⟨l5, u5⟩ := abs_lt.mp b5
  obtain ⟨l239, u239⟩ := abs_lt.mp b239
  have hπ : Real.pi = 16 * Real.arctan 5⁻¹ - 4 * Real.arctan 239⁻¹ := by
    linarith [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]
  have key : (10 : ℝ) ^ n * Real.pi * 10 ^ g = 16 * ((10 : ℝ) ^ (n + g) * Real.arctan 5⁻¹) -
      4 * ((10 : ℝ) ^ (n + g) * Real.arctan 239⁻¹) := by
    rw [hπ, pow_add]
    ring
  refine ps_floor_of_ediv_eq ?_ ?_ hq <;> push_cast <;> rw [key] <;> linarith

/-! ### Products -/

theorem seriesCauchyProduct_mul_pow (a b : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    seriesCauchyProduct (fun n => a n * x ^ n) (fun n => b n * x ^ n) n =
      seriesCauchyProduct a b n * x ^ n := by
  rw [seriesCauchyProduct, seriesCauchyProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have e : x ^ n = x ^ k * x ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [e]
  ring

/-- Product of power series. Let `f(x) = ∑ aₙ xⁿ` have the radius `R₁` and `g(x) = ∑ bₙ xⁿ` the
radius `R₂`, and put `dₙ = ∑_{k=0}^n a_k b_{n-k}`. Then `∑ dₙ xⁿ` converges for
`|x| < min(R₁, R₂)`, with the sum `f(x) g(x)`. Its radius is at least `min(R₁, R₂)`.

In Lean: `dₙ` is the Cauchy product `seriesCauchyProduct a b n` of Chapter 4. -/
@[book "prop:ps-product"]
theorem ps_product (a b : ℕ → ℝ) :
    (∀ x : ℝ, ENNReal.ofReal |x| < min (psRadius a) (psRadius b) →
      SeriesHasSum (fun n => seriesCauchyProduct a b n * x ^ n)
        ((∑' n, a n * x ^ n) * ∑' n, b n * x ^ n)) ∧
    min (psRadius a) (psRadius b) ≤ psRadius (seriesCauchyProduct a b) := by
  have h1 : ∀ x : ℝ, ENNReal.ofReal |x| < min (psRadius a) (psRadius b) →
      SeriesHasSum (fun n => seriesCauchyProduct a b n * x ^ n)
        ((∑' n, a n * x ^ n) * ∑' n, b n * x ^ n) := by
    intro x hx
    have ha := lt_of_lt_of_le hx (min_le_left _ _)
    have hb := lt_of_lt_of_le hx (min_le_right _ _)
    have h := (series_cauchy_product ((seriesConvergesAbsolutely_iff_summable _).mpr
      (ps_summable ha)) (seriesHasSum_of_hasSum (ps_hasSum ha))
      ((seriesConvergesAbsolutely_iff_summable _).mpr (ps_summable hb))
      (seriesHasSum_of_hasSum (ps_hasSum hb))).2
    have e : seriesCauchyProduct (fun n => a n * x ^ n) (fun n => b n * x ^ n) =
        fun n => seriesCauchyProduct a b n * x ^ n := funext (seriesCauchyProduct_mul_pow a b x)
    rwa [e] at h
  refine ⟨h1, ENNReal.le_of_forall_nnreal_lt fun r hr => ?_⟩
  have hr' : ENNReal.ofReal |(r : ℝ)| < min (psRadius a) (psRadius b) := by
    rwa [NNReal.abs_eq, ENNReal.ofReal_coe_nnreal]
  have := ofReal_le_psRadius ⟨_, h1 r hr'⟩
  rwa [NNReal.abs_eq, ENNReal.ofReal_coe_nnreal] at this

end Math3.N1
