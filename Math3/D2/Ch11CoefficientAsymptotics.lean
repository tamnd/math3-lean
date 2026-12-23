/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Combinatorics.Derangements.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Math3.Core

/-!
# D2 Chapter 11: Coefficient Asymptotics

The statements of Chapter 11 of D2 Combinatorics. A sequence is a function `ℕ → ℝ` or `ℕ → ℂ`,
and the generating function `A(z) = ∑ a_n z^n` is the sum `∑' n, a n * z ^ n`. Stirling's formula
comes from Mathlib's `Stirling.tendsto_stirlingSeq_sqrt_pi`, and the derangements from
`numDerangements_tendsto_inv_e`.

These statements are not stated here: the rational functions `prop:acf-rational-growth` and
`thm:acf-rational-asymptotics`, the theorem of Vivanti and Pringsheim `thm:acf-pringsheim`, one
simple pole `thm:acf-meromorphic`, the ordered set partitions `prop:acf-surjections`, the error term
and the nearest integer in `prop:acf-derangements`, the bounds `prop:acf-bell-bound`,
`prop:acf-partition-bound` and `prop:acf-partition-lower`, Hayman's theorem
`thm:acf-saddle-point`, the transfer theorem `thm:acf-transfer`, and the partition asymptotics
`thm:acf-partition-log` and `thm:acf-hardy-ramanujan`.
-/

namespace Math3.D2

open Filter Topology
open scoped Nat

/-! ### Growth rates and singularities -/

/-- A sequence `(a_n)` has the exponential growth rate `K ≥ 0` when for each `ε > 0`:
`|a_n| ≤ (K + ε)^n` for all large `n`, and `|a_n| ≥ (K - ε)^n` for infinitely many `n`.

In Lean: a sequence of real numbers and a finite growth rate `K`.

Partial: The growth rate `∞` and sequences of complex numbers are left out. -/
@[book "def:acf-growth-rate"]
def HasGrowthRateBook (a : ℕ → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ ε > 0, (∀ᶠ n in atTop, |a n| ≤ (K + ε) ^ n) ∧ ∃ᶠ n in atTop, (K - ε) ^ n ≤ |a n|

/-- Let `A(z) = ∑ a_n z^n` have the radius of convergence `R` with `0 < R < ∞`. A dominant
singularity of `A` is a point `ζ` with `|ζ| = R` such that `A` cannot be extended to an analytic
function on any disc around `ζ`.

In Lean: no function `F` that is analytic on a disc around `ζ` agrees with `∑' n, a n * z ^ n` on
the part of the disc inside `|z| < R`. -/
@[book "def:acf-dominant-singularity"]
def IsDominantSingularityBook (a : ℕ → ℂ) (R : ℝ) (ζ : ℂ) : Prop :=
  ‖ζ‖ = R ∧ ¬∃ r > 0, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball ζ r) ∧
    ∀ z ∈ Metric.ball ζ r ∩ Metric.ball 0 R, F z = ∑' n, a n * z ^ n

/-! ### Derangements -/

/-- The numbers `D_n` of derangements of `[n]` satisfy `D_n / n! = e^{-1} + O(r^{-n})` for each
`r > 1`, and `D_n` is the nearest integer to `n!/e` for `n ≥ 1`.

In Lean: the limit `D_n / n! → e^{-1}`.

Partial: The error term `O(r^{-n})` for each `r > 1`, and the claim that `D_n` is the nearest
integer to `n!/e`, are left out. -/
theorem derangements_limit_book :
    Tendsto (fun n => (numDerangements n : ℝ) / n !) atTop (𝓝 (Real.exp (-1))) :=
  numDerangements_tendsto_inv_e

/-! ### Saddle points -/

/-- The saddle point bound: let `a_n ≥ 0` for all `n`, and let `A(r) = ∑ a_k r^k` converge for
`0 < r < R`. Then `a_n ≤ A(r) / r^n` for each `n` and each such `r`.

In Lean: the bound for each `r > 0` at which the series converges. -/
@[book "thm:acf-saddle-bound"]
theorem saddle_bound_book (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (r : ℝ) (hr : 0 < r)
    (hs : Summable fun k => a k * r ^ k) (n : ℕ) :
    a n ≤ (∑' k, a k * r ^ k) / r ^ n := by
  rw [le_div_iff₀ (pow_pos hr n)]
  exact hs.le_tsum n fun j _ => mul_nonneg (ha j) (pow_nonneg hr.le j)

/-- Stirling's formula: `n! ∼ √(2πn) (n/e)^n`.

In Lean: the ratio `n! / (√(2πn) (n/e)^n)` tends to 1. -/
@[book "cor:acf-stirling"]
theorem stirling_book :
    Tendsto (fun n : ℕ => (n ! : ℝ) / (√(2 * Real.pi * n) * (n / Real.exp 1) ^ n)) atTop (𝓝 1) := by
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi.div_const √Real.pi
  rw [div_self hπ] at h
  refine h.congr fun n => ?_
  unfold Stirling.stirlingSeq
  rw [show (2 * Real.pi * n : ℝ) = 2 * n * Real.pi by ring,
    Real.sqrt_mul (x := 2 * n) (by positivity) Real.pi]
  ring

/-! ### Growth rates from ratios and the radius -/

/-- `(C d^n)^{1/n} → d` for `C > 0` and `d ≥ 0`. -/
theorem tendsto_mul_pow_rpow_one_div (C d : ℝ) (hC : 0 < C) (hd : 0 ≤ d) :
    Tendsto (fun n : ℕ => (C * d ^ n) ^ (1 / (n : ℝ))) atTop (𝓝 d) := by
  have h1 : Tendsto (fun n : ℕ => C ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have := (Real.continuousAt_const_rpow (a := C) (b := 0) hC.ne').tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat
    simpa [Function.comp_def] using this
  have h2 := h1.mul_const d
  rw [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [Real.mul_rpow hC.le (pow_nonneg hd n), one_div, Real.pow_rpow_inv_natCast hd hn]

/-- The ratio test for growth: let `a_n > 0`, and suppose that `a_{n+1} / a_n → K`. Then
`a_n^{1/n} → K`. -/
@[book "lem:acf-ratio"]
theorem ratio_book (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (K : ℝ)
    (h : Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 K)) :
    Tendsto (fun n : ℕ => a n ^ (1 / (n : ℝ))) atTop (𝓝 K) := by
  have hK : 0 ≤ K := ge_of_tendsto' h fun n => (div_pos (ha (n + 1)) (ha n)).le
  rw [tendsto_order]
  constructor
  · intro c hc
    rcases le_or_gt c 0 with hc0 | hc0
    · exact Eventually.of_forall fun n => hc0.trans_lt (Real.rpow_pos_of_pos (ha n) _)
    obtain ⟨d, hcd, hdK⟩ := exists_between hc
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h).1 d hdK)
    have hd : 0 < d := hc0.trans hcd
    have hb : ∀ n ≥ N, a N / d ^ N * d ^ n ≤ a n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact (div_mul_cancel₀ _ (pow_pos hd N).ne').le
      | succ n hn ih =>
        have h1 := hN n hn
        rw [lt_div_iff₀ (ha n)] at h1
        rw [pow_succ, ← mul_assoc]
        nlinarith [mul_le_mul_of_nonneg_right ih hd.le]
    have hC : 0 < a N / d ^ N := div_pos (ha N) (pow_pos hd N)
    filter_upwards [(tendsto_order.1 (tendsto_mul_pow_rpow_one_div _ d hC hd.le)).1 c hcd,
      eventually_ge_atTop N] with n h1 h2
    exact h1.trans_le (Real.rpow_le_rpow (by positivity) (hb n h2) (by positivity))
  · intro c hc
    obtain ⟨d, hKd, hdc⟩ := exists_between hc
    have hd : 0 < d := hK.trans_lt hKd
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h).2 d hKd)
    have hb : ∀ n ≥ N, a n ≤ a N / d ^ N * d ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact (div_mul_cancel₀ _ (pow_pos hd N).ne').ge
      | succ n hn ih =>
        have h1 := hN n hn
        rw [div_lt_iff₀ (ha n)] at h1
        rw [pow_succ, ← mul_assoc]
        nlinarith [mul_le_mul_of_nonneg_right ih hd.le]
    have hC : 0 < a N / d ^ N := div_pos (ha N) (pow_pos hd N)
    filter_upwards [(tendsto_order.1 (tendsto_mul_pow_rpow_one_div _ d hC hd.le)).2 c hdc,
      eventually_ge_atTop N] with n h1 h2
    exact (Real.rpow_le_rpow (ha n).le (hb n h2) (by positivity)).trans_lt h1

/-- Growth rate and radius: let `(a_n)` have the exponential growth rate `K`. Then `∑ a_n z^n`
converges absolutely for `|z| < 1/K` and diverges for `|z| > 1/K`, with `1/0 = ∞`. So its radius
of convergence is `R = 1/K`.

In Lean: a finite growth rate `K`, with `|z| < 1/K` written as `|z| K < 1` and `|z| > 1/K` as
`|z| K > 1`, which also covers `K = 0`.

Partial: The growth rate `∞`, sequences of complex numbers, and the radius of convergence as a
number are left out. -/
@[book "thm:acf-growth-radius"]
theorem growth_radius_book (a : ℕ → ℝ) (K : ℝ) (h : HasGrowthRateBook a K) (z : ℂ) :
    (‖z‖ * K < 1 → Summable fun n => ‖(a n : ℂ) * z ^ n‖) ∧
      (1 < ‖z‖ * K → ¬Summable fun n => (a n : ℂ) * z ^ n) := by
  obtain ⟨hK, h⟩ := h
  have hz := norm_nonneg z
  constructor
  · intro hlt
    obtain ⟨ε, hε0, hr⟩ : ∃ ε > 0, ‖z‖ * (K + ε) < 1 := by
      refine ⟨(1 - ‖z‖ * K) / (‖z‖ + 1), div_pos (by linarith) (by linarith), ?_⟩
      have h1 : ‖z‖ * ((1 - ‖z‖ * K) / (‖z‖ + 1)) < 1 - ‖z‖ * K := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (mul_nonneg hz (by linarith)) hr) ?_
    filter_upwards [(h ε hε0).1] with n hn
    rw [norm_norm, norm_mul, Complex.norm_real, norm_pow, Real.norm_eq_abs, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hn (pow_nonneg hz n)]
  · intro hgt hs
    have hzpos : 0 < ‖z‖ := by
      rcases hz.lt_or_eq with h' | h'
      · exact h'
      · rw [← h', zero_mul] at hgt
        linarith
    obtain ⟨ε, hε0, hr⟩ : ∃ ε > 0, 1 ≤ ‖z‖ * (K - ε) :=
      ⟨(‖z‖ * K - 1) / (‖z‖ * 2), div_pos (by linarith) (by linarith), by
        rw [mul_sub, mul_div_assoc', mul_div_mul_left _ _ hzpos.ne']
        linarith⟩
    have ht := hs.tendsto_atTop_zero.norm
    rw [norm_zero] at ht
    obtain ⟨n, hn1, hn2⟩ := ((h ε hε0).2.and_eventually ((tendsto_order.1 ht).2 1 one_pos)).exists
    have h1 : 1 ≤ ‖(a n : ℂ) * z ^ n‖ := by
      rw [norm_mul, Complex.norm_real, norm_pow, Real.norm_eq_abs]
      calc (1 : ℝ) ≤ (‖z‖ * (K - ε)) ^ n := one_le_pow₀ hr
        _ = ‖z‖ ^ n * (K - ε) ^ n := mul_pow _ _ _
        _ ≤ ‖z‖ ^ n * |a n| := mul_le_mul_of_nonneg_left hn1 (pow_nonneg hz n)
        _ = |a n| * ‖z‖ ^ n := mul_comm _ _
    linarith

/-! ### The saddle point -/

/-- Let `a_n ≥ 0`, and let `A` have at least two nonzero coefficients. The saddle point of
`A(r)/r^n` is the solution `r = r_n` in `(0, R)` of `a(r) = n`, where `a(r) = r A'(r)/A(r)`.

In Lean: `r > 0`, the series converges at some `r' > r`, so that `r < R`, and
`r A'(r) = n A(r)`, which is `a(r) = n` when `A(r) ≠ 0`. The conditions on `a` are not part of
the definition. -/
@[book "def:acf-saddle-point"]
def IsSaddlePointBook (a : ℕ → ℝ) (n : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ (∃ r' > r, Summable fun k => a k * r' ^ k) ∧
    r * deriv (fun x => ∑' k, a k * x ^ k) r = n * ∑' k, a k * r ^ k

/-! ### The standard scale -/

/-- The coefficient `α (α + 1) ⋯ (α + n - 1) / n!` of `z^n` in the binomial series of
`(1 - z)^{-α}`. -/
noncomputable def standardScaleCoeffBook (α : ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range n, (α + j)) / n !

/-- The standard scale: let `α` be a real number other than `0, -1, -2, …`. Then
`[z^n] (1 - z)^{-α} ∼ n^{α-1}/Γ(α)`. For `α = 0, -1, -2, …` the function is a polynomial, and
its coefficients are 0 for `n > -α`.

In Lean: the coefficient is `standardScaleCoeffBook α n`, the coefficient of the binomial series,
and `∼` is the ratio tending to 1.

Partial: The claim that these numbers are the coefficients of the function `(1 - z)^{-α}` is left
out. -/
@[book "thm:acf-standard-scale"]
theorem standard_scale_book (α : ℝ) :
    ((∀ m : ℕ, α ≠ -m) → Tendsto (fun n : ℕ => standardScaleCoeffBook α n /
      ((n : ℝ) ^ (α - 1) / Real.Gamma α)) atTop (𝓝 1)) ∧
      ∀ m : ℕ, α = -m → ∀ n > m, standardScaleCoeffBook α n = 0 := by
  constructor
  · intro hα
    have hj : ∀ j : ℕ, α + j ≠ 0 := fun j h => hα j (by linarith)
    have hΓ : Real.Gamma α ≠ 0 := Real.Gamma_ne_zero hα
    have h1 := ((tendsto_natCast_div_add_atTop α).mul_const (Real.Gamma α)).div
      (Real.GammaSeq_tendsto_Gamma α) hΓ
    rw [one_mul, div_self hΓ] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hP : ∏ j ∈ Finset.range n, (α + j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hj j
    have h3 : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn' α).ne'
    have h4 : (n : ℝ) + α ≠ 0 := by
      rw [add_comm]
      exact hj n
    have h5 := hj n
    have h6 : (n ! : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply, standardScaleCoeffBook, Real.GammaSeq]
    rw [Finset.prod_range_succ, Real.rpow_sub_one hn'.ne']
    field_simp
    ring
  · intro m hm n hn
    unfold standardScaleCoeffBook
    rw [Finset.prod_eq_zero (Finset.mem_range.2 hn) (by rw [hm]; ring), zero_div]

theorem centralBinom_div_four_pow (n : ℕ) :
    (n.centralBinom : ℝ) / 4 ^ n = standardScaleCoeffBook (1 / 2) n := by
  induction n with
  | zero => simp [standardScaleCoeffBook]
  | succ n ih =>
    have h' : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) = 2 * (2 * n + 1) * n.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hcb : ((n + 1).centralBinom : ℝ) = 2 * (2 * n + 1) * n.centralBinom / (n + 1) := by
      rw [eq_div_iff hn1]
      linarith
    unfold standardScaleCoeffBook at ih ⊢
    rw [div_eq_iff (by positivity)] at ih
    rw [Finset.prod_range_succ, Nat.factorial_succ, hcb, ih]
    push_cast
    field_simp
    ring

/-- The Catalan numbers: `C_n ∼ 4^n / (√π n^{3/2})`.

In Lean: `∼` is the ratio tending to 1. -/
@[book "prop:acf-catalan"]
theorem catalan_book :
    Tendsto (fun n : ℕ => (catalan n : ℝ) / (4 ^ n / (√Real.pi * (n : ℝ) ^ ((3 : ℝ) / 2))))
      atTop (𝓝 1) := by
  have hΓ : ∀ m : ℕ, (1 / 2 : ℝ) ≠ -m := fun m h => by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have h := ((standard_scale_book (1 / 2)).1 hΓ).mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hc : (catalan n : ℝ) = n.centralBinom / (n + 1) := by
    rw [eq_div_iff (by positivity), mul_comm]
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have h32 : (n : ℝ) ^ ((3 : ℝ) / 2) = n ^ ((1 : ℝ) / 2) * n := by
    rw [← Real.rpow_add_one hn'.ne']
    norm_num
  have hm : (n : ℝ) ^ ((1 : ℝ) / 2 - 1) = n ^ ((1 : ℝ) / 2) / n := Real.rpow_sub_one hn'.ne' _
  rw [hc, ← centralBinom_div_four_pow, Real.Gamma_one_half_eq, h32, hm]
  have h1 : (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
  have h2 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hsq : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    norm_num
  field_simp
  rw [hsq]

end Math3.D2
