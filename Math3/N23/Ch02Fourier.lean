/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch02EulerMaclaurin
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# N23 Chapter 2: the logarithm on the unit circle and the function `B̃_1`

The series `∑ z ^ n / n` on the unit circle, with a bound for its remainder, and from it the
Fourier series of the first periodic Bernoulli function, which converges only conditionally.
-/

namespace Math3.N23

open Set Filter Topology
open scoped Real

/-- Partial summation on the unit circle:
`|(1 - z) ∑_{N ≤ k < M} z ^ (k + 1) / (k + 1)| ≤ 2 / (N + 1)`. -/
theorem norm_one_sub_mul_sum_le {z : ℂ} (hz : ‖z‖ = 1) (N M : ℕ) (h : N ≤ M) :
    ‖(1 - z) * ∑ k ∈ Finset.Ico N M, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)‖ ≤ 2 / ((N + 1 : ℕ) : ℝ) := by
  have key : ‖(1 - z) * ∑ k ∈ Finset.Ico N M, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ) +
      z ^ (M + 1) / ((M + 1 : ℕ) : ℂ)‖ ≤ 2 / ((N + 1 : ℕ) : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
    induction M, h using Nat.le_induction with
    | base =>
      rw [Finset.Ico_self, Finset.sum_empty, mul_zero, zero_add, norm_div, norm_pow, hz, one_pow,
        Complex.norm_natCast]
      exact le_of_eq (by ring)
    | succ M hM ih =>
      have hc : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) - 1 / ((M + 1 + 1 : ℕ) : ℝ) := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      have e : (1 - z) * ∑ k ∈ Finset.Ico N (M + 1), z ^ (k + 1) / ((k + 1 : ℕ) : ℂ) +
          z ^ (M + 1 + 1) / ((M + 1 + 1 : ℕ) : ℂ) =
          ((1 - z) * ∑ k ∈ Finset.Ico N M, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ) +
            z ^ (M + 1) / ((M + 1 : ℕ) : ℂ)) -
          ((1 / ((M + 1 : ℕ) : ℝ) - 1 / ((M + 1 + 1 : ℕ) : ℝ) : ℝ) : ℂ) * z ^ (M + 2) := by
        rw [Finset.sum_Ico_succ_top hM]
        push_cast
        ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_of_nonneg hc]
      linarith
  have h1 : ‖z ^ (M + 1) / ((M + 1 : ℕ) : ℂ)‖ = 1 / ((M + 1 : ℕ) : ℝ) := by
    rw [norm_div, norm_pow, hz, one_pow, Complex.norm_natCast]
  have h2 := norm_sub_le ((1 - z) * ∑ k ∈ Finset.Ico N M, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ) +
      z ^ (M + 1) / ((M + 1 : ℕ) : ℂ)) (z ^ (M + 1) / ((M + 1 : ℕ) : ℂ))
  rw [add_sub_cancel_right] at h2
  linarith

/-- On the unit circle without the point `1`, `∑_{n ≥ 1} z ^ n / n = -log (1 - z)`. -/
theorem tendsto_sum_pow_div {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) atTop
      (𝓝 (-Complex.log (1 - z))) := by
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1.symm)
  have hb (N M : ℕ) (h : N ≤ M) : dist (∑ k ∈ Finset.range N, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ))
      (∑ k ∈ Finset.range M, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) ≤
        2 / ‖1 - z‖ * (1 / ((N : ℝ) + 1)) := by
    rw [dist_comm, dist_eq_norm, ← Finset.sum_Ico_eq_sub _ h]
    have h1 := norm_one_sub_mul_sum_le hz N M h
    rw [norm_mul] at h1
    push_cast at h1
    calc _ ≤ 2 / ((N : ℝ) + 1) / ‖1 - z‖ := (le_div_iff₀' hpos).2 (by push_cast; exact h1)
      _ = _ := by ring
  have hc : CauchySeq fun N : ℕ => ∑ k ∈ Finset.range N, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := by
    refine cauchySeq_of_le_tendsto_0' (fun N : ℕ => 2 / ‖1 - z‖ * (1 / ((N : ℝ) + 1))) hb ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 / ‖1 - z‖)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  have hL' : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, z ^ k / (k : ℂ)) atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hL.congr fun N => ?_
    rw [Finset.sum_range_succ', Nat.cast_zero, div_zero, add_zero]
  have hA := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hL'
  rw [tendsto_map'_iff] at hA
  have hre : 0 < (1 - z).re := by
    have h1 : z.re ≤ 1 := (Complex.re_le_norm z).trans hz.le
    rcases h1.lt_or_eq with h2 | h2
    · rw [Complex.sub_re, Complex.one_re]
      linarith
    · refine absurd (Complex.ext h2 ?_) hz1
      have h3 := Complex.sq_norm z
      rw [hz, Complex.normSq_apply, h2] at h3
      have h4 : z.im * z.im = 0 := by linarith
      simpa using h4
  have hlim : Tendsto (fun r : ℝ => -Complex.log (1 - z * r)) (𝓝[<] 1)
      (𝓝 (-Complex.log (1 - z))) := by
    have hcont : ContinuousAt (fun r : ℝ => -Complex.log (1 - z * r)) 1 := by
      refine ContinuousAt.neg (ContinuousAt.clog (by fun_prop) ?_)
      rw [Complex.ofReal_one, mul_one]
      exact Or.inl hre
    have := hcont.tendsto
    rw [Complex.ofReal_one, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have heq : (fun r : ℝ => -Complex.log (1 - z * r)) =ᶠ[𝓝[<] 1]
      (fun w : ℂ => ∑' n : ℕ, z ^ n / (n : ℂ) * w ^ n) ∘ Complex.ofReal := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have h1 : ‖z * (r : ℂ)‖ < 1 := by
      rw [norm_mul, hz, one_mul, Complex.norm_of_nonneg hr.1.le]
      exact hr.2
    rw [Function.comp_apply, ← (Complex.hasSum_taylorSeries_neg_log h1).tsum_eq]
    exact tsum_congr fun n => by rw [mul_pow]; ring
  rw [tendsto_nhds_unique (hlim.congr' heq) hA]
  exact hL

/-- The remainder of the series: `|-log (1 - z) - ∑_{n ≤ N} z ^ n / n| ≤ 2 / (|1 - z| (N + 1))`. -/
theorem norm_log_one_sub_sub_sum_le {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (N : ℕ) :
    ‖-Complex.log (1 - z) - ∑ k ∈ Finset.range N, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)‖ ≤
      2 / (‖1 - z‖ * ((N : ℝ) + 1)) := by
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1.symm)
  refine le_of_tendsto ((tendsto_sum_pow_div hz hz1).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  rw [← Finset.sum_Ico_eq_sub _ hM]
  have h1 := norm_one_sub_mul_sum_le hz N M hM
  rw [norm_mul] at h1
  push_cast at h1
  calc _ ≤ 2 / ((N : ℝ) + 1) / ‖1 - z‖ := (le_div_iff₀' hpos).2 (by push_cast; exact h1)
    _ = _ := by rw [div_div, mul_comm]

/-- `1 - e ^ (2 π i x) = 2 sin (π x) e ^ (i (π x - π / 2))`. -/
theorem one_sub_exp_two_pi (x : ℝ) : 1 - Complex.exp (2 * π * Complex.I * x) =
    ((2 * Real.sin (π * x) : ℝ) : ℂ) * Complex.exp (((π * x - π / 2 : ℝ) : ℂ) * Complex.I) := by
  have h1 : Complex.exp (2 * π * Complex.I * x) = Complex.exp ((π * x : ℝ) * Complex.I) *
      Complex.exp ((π * x : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (((π * x - π / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((π * x : ℝ) * Complex.I) * -Complex.I := by
    rw [show ((π * x - π / 2 : ℝ) : ℂ) * Complex.I =
      (π * x : ℝ) * Complex.I + -(π / 2 * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [h1, h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h3 : ((Real.sin (π * x) : ℝ) : ℂ) ^ 2 + ((Real.cos (π * x) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (π * x)
  have h4 := Complex.I_sq
  push_cast at h3 ⊢
  linear_combination (-1 : ℂ) * h3 + (Complex.sin (π * x) ^ 2) * h4

/-- `|1 - e ^ (2 π i x)| = 2 sin (π x)` for `0 < x < 1`. -/
theorem norm_one_sub_exp_two_pi {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ‖1 - Complex.exp (2 * π * Complex.I * x)‖ = 2 * Real.sin (π * x) := by
  have hs : 0 < Real.sin (π * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [one_sub_exp_two_pi, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_of_nonneg (by positivity)]

/-- `log (1 - e ^ (2 π i x)) = log (2 sin (π x)) + i π (x - 1 / 2)` for `0 < x < 1`. -/
theorem log_one_sub_exp_two_pi {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    Complex.log (1 - Complex.exp (2 * π * Complex.I * x)) =
      (Real.log (2 * Real.sin (π * x)) : ℂ) + (π * (x - 1 / 2) : ℝ) * Complex.I := by
  have hs : 0 < Real.sin (π * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hp := Real.pi_pos
  rw [one_sub_exp_two_pi, Complex.log_ofReal_mul (by positivity) (Complex.exp_ne_zero _),
    Complex.log_exp]
  · congr 2
    push_cast
    ring
  · rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; nlinarith
  · rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; nlinarith

/-- The sum over `0 < |k| ≤ K` as a sum over the pairs `k + 1`, `-(k + 1)`. -/
theorem sum_Icc_erase_zero (f : ℤ → ℂ) (K : ℕ) :
    ∑ k ∈ (Finset.Icc (-K : ℤ) K).erase 0, f k =
      ∑ k ∈ Finset.range K, (f ((k + 1 : ℕ) : ℤ) + f (-((k + 1 : ℕ) : ℤ))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h : (Finset.Icc (-(K + 1 : ℕ) : ℤ) (K + 1 : ℕ)).erase 0 =
        insert ((K + 1 : ℕ) : ℤ) (insert (-((K + 1 : ℕ) : ℤ))
          ((Finset.Icc (-K : ℤ) K).erase 0)) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]
      push_cast
      lia
    rw [h, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ]
    · ring
    · simp only [Finset.mem_erase, Finset.mem_Icc]
      push_cast
      lia
    · simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]
      push_cast
      lia

/-- The partial sum `-1 / (2 π i) ∑_{0 < |k| ≤ K} e ^ (2 π i k x) / k` of the Fourier series of
`B̃_1`. -/
noncomputable def bernoulliOneSum (K : ℕ) (x : ℝ) : ℂ :=
  -(1 / (2 * π * Complex.I)) * ∑ k ∈ (Finset.Icc (-K : ℤ) K).erase 0,
    Complex.exp (2 * π * Complex.I * k * x) / k

/-- The partial sum is `(s_K - conj s_K) (-1 / (2 π i))` with
`s_K = ∑_{1 ≤ k ≤ K} e ^ (2 π i k x) / k`. -/
theorem bernoulliOneSum_eq (K : ℕ) (x : ℝ) : bernoulliOneSum K x = -(1 / (2 * π * Complex.I)) *
    ((∑ k ∈ Finset.range K, Complex.exp (2 * π * Complex.I * x) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) -
      (starRingEnd ℂ) (∑ k ∈ Finset.range K,
        Complex.exp (2 * π * Complex.I * x) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))) := by
  rw [bernoulliOneSum, sum_Icc_erase_zero, map_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_div₀, map_pow, ← Complex.exp_conj, Complex.conj_natCast, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  rw [show 2 * (π : ℂ) * Complex.I * (-(k + 1)) * x = (k + 1) * (2 * π * -Complex.I * x) by ring,
    show 2 * (π : ℂ) * Complex.I * (k + 1) * x = (k + 1) * (2 * π * Complex.I * x) by ring, div_neg,
    sub_eq_add_neg]

/-- A bound for the remainder of the series of `B̃_1` on `(0, 1)`. -/
theorem norm_sub_bernoulliOneSum_le {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (K : ℕ) :
    ‖((x - 1 / 2 : ℝ) : ℂ) - bernoulliOneSum K x‖ ≤ 1 / (Real.sin (π * x) * ((K : ℝ) + 1)) := by
  have hs : 0 < Real.sin (π * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  set z := Complex.exp (2 * π * Complex.I * x) with hz
  have hn := norm_one_sub_exp_two_pi h0 h1
  rw [← hz] at hn
  have hz1 : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hn
    linarith
  have hzn : ‖z‖ = 1 := by
    rw [hz, show 2 * (π : ℂ) * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hb := norm_log_one_sub_sub_sum_le hzn hz1 K
  set s := ∑ k ∈ Finset.range K, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ) with hs'
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : ((x - 1 / 2 : ℝ) : ℂ) - bernoulliOneSum K x = -(1 / (2 * π * Complex.I)) *
      ((-Complex.log (1 - z) - s) - (starRingEnd ℂ) (-Complex.log (1 - z) - s)) := by
    rw [bernoulliOneSum_eq, ← hz, ← hs', map_sub, map_neg, hz, log_one_sub_exp_two_pi h0 h1,
      map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    have hI := Complex.I_ne_zero
    push_cast
    field_simp
    ring
  rw [e, norm_mul, norm_neg, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  have h3 := norm_sub_le (-Complex.log (1 - z) - s) ((starRingEnd ℂ) (-Complex.log (1 - z) - s))
  rw [Complex.norm_conj] at h3
  rw [hn] at hb
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hp := Real.pi_gt_three
  calc _ ≤ 1 / (2 * π) * (2 * (2 / (2 * Real.sin (π * x) * ((K : ℝ) + 1)))) := by
        gcongr
        linarith
    _ = 1 / π * (1 / (Real.sin (π * x) * ((K : ℝ) + 1))) := by field_simp
    _ ≤ 1 * (1 / (Real.sin (π * x) * ((K : ℝ) + 1))) := by
        gcongr
        rw [div_le_one Real.pi_pos]
        linarith
    _ = _ := one_mul _

theorem bernoulliOneSum_fract (K : ℕ) (x : ℝ) :
    bernoulliOneSum K x = bernoulliOneSum K (Int.fract x) := by
  rw [bernoulliOneSum, bernoulliOneSum]
  refine congrArg (fun s : ℂ => -(1 / (2 * π * Complex.I)) * s)
    (Finset.sum_congr rfl fun k _ => congrArg (fun s : ℂ => s / (k : ℂ)) ?_)
  have h2 : (x : ℂ) = (Int.fract x : ℝ) + (⌊x⌋ : ℂ) := by
    exact_mod_cast (Int.fract_add_floor x).symm
  have h3 : 2 * (π : ℂ) * Complex.I * k * x = 2 * π * Complex.I * k * (Int.fract x : ℝ) +
      (k * ⌊x⌋ : ℤ) * (2 * π * Complex.I) := by
    push_cast
    linear_combination (2 * (π : ℂ) * Complex.I * k) * h2
  rw [h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- *Fourier series of the periodic Bernoulli functions, the case `n = 1`.* For each real `x` that
is not an integer, `B̃_1(x) = -1 / (2 π i) ∑_{k ≠ 0} e ^ (2 π i k x) / k`, where the sum is the
limit of the sums over `0 < |k| ≤ K`. These sums converge uniformly on `[δ, 1 - δ]` for each
`0 < δ < 1 / 2`. For an integer `x` each of them is `0`.

Partial: This is the case `n = 1`. The case `n ≥ 2` is left out here, it is `eums_fourier`. -/
@[book "prop:eums-fourier"]
theorem eums_fourier_one :
    (∀ x : ℝ, (∀ m : ℤ, x ≠ m) → Tendsto (fun K : ℕ => -(1 / (2 * π * Complex.I)) *
      ∑ k ∈ (Finset.Icc (-K : ℤ) K).erase 0, Complex.exp (2 * π * Complex.I * k * x) / k) atTop
        (𝓝 (periodicBernoulli 1 x))) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 / 2 → TendstoUniformlyOn
      (fun (K : ℕ) (x : ℝ) => -(1 / (2 * π * Complex.I)) *
        ∑ k ∈ (Finset.Icc (-K : ℤ) K).erase 0, Complex.exp (2 * π * Complex.I * k * x) / k)
      (fun x => (periodicBernoulli 1 x : ℂ)) atTop (Icc δ (1 - δ))) ∧
    ∀ (m : ℤ) (K : ℕ), ∑ k ∈ (Finset.Icc (-K : ℤ) K).erase 0,
      Complex.exp (2 * π * Complex.I * k * (m : ℝ)) / k = 0 := by
  refine ⟨fun x hx => ?_, fun δ hδ hδ1 => ?_, fun m K => ?_⟩
  · have h0 : 0 < Int.fract x := by
      refine lt_of_le_of_ne (Int.fract_nonneg x) fun h => hx ⌊x⌋ ?_
      have := Int.fract_add_floor x
      rw [← h, zero_add] at this
      exact this.symm
    have h1 := Int.fract_lt_one x
    change Tendsto (fun K : ℕ => bernoulliOneSum K x) atTop _
    simp only [bernoulliOneSum_fract _ x]
    rw [periodicBernoulli, bernoulliFun_one, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_)
      (g := fun K : ℕ => 1 / Real.sin (π * Int.fract x) * (1 / ((K : ℝ) + 1))) ?_
    · rw [norm_sub_rev]
      refine (norm_sub_bernoulliOneSum_le h0 h1 K).trans_eq ?_
      rw [one_div_mul_one_div]
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
        (1 / Real.sin (π * Int.fract x))
  · have hp := Real.pi_pos
    have hsδ : 0 < Real.sin (π * δ) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht : Tendsto (fun K : ℕ => 1 / Real.sin (π * δ) * (1 / ((K : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / Real.sin (π * δ))
    filter_upwards [ht.eventually_lt_const hε] with K hK x hx
    have h0 : 0 < x := hδ.trans_le hx.1
    have h1 : x < 1 := by linarith [hx.2]
    have hsx : Real.sin (π * δ) ≤ Real.sin (π * x) := by
      rcases le_total x (1 / 2) with h | h
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith)
          (by nlinarith [hx.1])
      · rw [← Real.sin_pi_sub (π * x)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith)
          (by nlinarith [hx.2])
    have hf : Int.fract x = x := Int.fract_eq_self.2 ⟨h0.le, h1⟩
    rw [periodicBernoulli, hf, bernoulliFun_one, dist_eq_norm]
    refine (norm_sub_bernoulliOneSum_le h0 h1 K).trans_lt (lt_of_le_of_lt ?_ hK)
    rw [one_div_mul_one_div]
    gcongr
  · rw [sum_Icc_erase_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h (n : ℤ) : Complex.exp (2 * π * Complex.I * n * (m : ℝ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I (n * m)]
      congr 1
      push_cast
      ring
    rw [h, h]
    have hw (w : ℂ) : 1 / w + 1 / -w = 0 := by rw [div_neg, add_neg_cancel]
    push_cast
    exact hw _

end Math3.N23
