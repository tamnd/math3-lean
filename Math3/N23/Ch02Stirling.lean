/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Stirling
import Math3.N23.Ch01LogGamma
import Math3.N23.Ch02Remainder

/-!
# N23 Chapter 2: Stirling's formula in the slit plane

The formula for `Log Γ(z)` with the terms of the Stirling series and an exact remainder, from
Chapter 2 of N23 Special Functions, Asymptotics and Approximation.

The proof applies the summation formula to `x ↦ Log(z + x)` on `[0, n]` and lets `n → ∞`. For real
`z > 0` the sign of the remainder gives the bound by the first omitted term. For complex `z` the
inequality `|z + x| ≥ (|z| + x) cos(θ / 2)` compares the remainder at `z` with the one at `|z|`.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory
open scoped Real Nat

/-! ## The slit plane -/

theorem mem_digammaDomain_of_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ∈ digammaDomain := by
  intro m h
  rw [h, Complex.mem_slitPlane_iff] at hz
  rcases hz with h1 | h1
  · rw [Complex.neg_re, Complex.natCast_re] at h1
    linarith [m.cast_nonneg (α := ℝ)]
  · exact h1 (by rw [Complex.neg_im, Complex.natCast_im, neg_zero])

theorem add_ofReal_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) {x : ℝ} (hx : 0 ≤ x) :
    z + x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rw [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
  exact hz.imp (fun h => by linarith) id

theorem cos_half_arg_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < Real.cos (z.arg / 2) := by
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := (Complex.arg_le_pi z).lt_of_ne (Complex.mem_slitPlane_iff_arg.1 hz).1
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- `|z + x| ≥ (|z| + x) cos(θ / 2)` for `x ≥ 0` and `θ = Arg z`. -/
theorem norm_add_mul_cos_half_arg_le (z : ℂ) {x : ℝ} :
    (‖z‖ + x) * Real.cos (z.arg / 2) ≤ ‖z + x‖ := by
  have h1 : Real.cos z.arg = 2 * Real.cos (z.arg / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  have h2 : z.re = ‖z‖ * (2 * Real.cos (z.arg / 2) ^ 2 - 1) := by
    rw [← h1, Complex.norm_mul_cos_arg]
  have h3 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have h4 : ‖z + x‖ ^ 2 = ‖z‖ ^ 2 + 2 * x * z.re + x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, h3]
    ring
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [h4, h2]
  have h5 := mul_nonneg (sq_nonneg (‖z‖ - x))
    (sub_nonneg.2 (Real.cos_sq_le_one (z.arg / 2)))
  linarith [show ‖z‖ ^ 2 + 2 * x * (‖z‖ * (2 * Real.cos (z.arg / 2) ^ 2 - 1)) + x ^ 2 -
    ((‖z‖ + x) * Real.cos (z.arg / 2)) ^ 2 =
      (‖z‖ - x) ^ 2 * (1 - Real.cos (z.arg / 2) ^ 2) by ring]

/-! ## `Log Γ` as a limit -/

theorem log_add_natCast {z : ℂ} (hz : z ∈ Complex.slitPlane) {n : ℕ} (hn : n ≠ 0) :
    Complex.log (z + n) = (Real.log n : ℂ) + Complex.log (1 + z / n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hn1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h1 : z + n = ((n : ℝ) : ℂ) * (1 + z / n) := by
    rw [Complex.ofReal_natCast, mul_add, mul_one, mul_div_cancel₀ _ hn1, add_comm]
  have h2 : 1 + z / n ≠ 0 := by
    intro h
    rw [h, mul_zero] at h1
    exact add_natCast_ne_zero (mem_digammaDomain_of_slitPlane hz) n h1
  rw [h1, Complex.log_ofReal_mul hn0 h2]

theorem harmonic_add_log_factorial_sub {z : ℂ} (hz : z ∈ Complex.slitPlane) (n : ℕ) :
    z * ((harmonic n : ℚ) : ℂ) + (Real.log (n ! : ℝ) : ℂ) -
        ∑ k ∈ Finset.range (n + 1), Complex.log (z + k) =
      -Complex.log z + ∑ k ∈ Finset.range n, logGammaTerm k z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := log_add_natCast hz (n := n + 1) (Nat.succ_ne_zero n)
    have h2 : Real.log ((n + 1)! : ℝ) = Real.log ((n + 1 : ℕ) : ℝ) + Real.log (n ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 n.succ_ne_zero)
        (Nat.cast_ne_zero.2 n.factorial_ne_zero)]
    rw [Finset.sum_range_succ, h1, h2, Finset.sum_range_succ (fun k => logGammaTerm k z),
      logGammaTerm, harmonic_succ]
    push_cast at ih ⊢
    linear_combination ih

theorem tendsto_logGamma {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Tendsto (fun n : ℕ => z * (Real.log n : ℂ) + (Real.log (n ! : ℝ) : ℂ) -
      ∑ k ∈ Finset.range (n + 1), Complex.log (z + k)) atTop (𝓝 (logGamma z)) := by
  have h3 : Tendsto (fun n : ℕ => ((Real.eulerMascheroniSeq' n : ℝ) : ℂ)) atTop
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_eulerMascheroniSeq'
  have h1 := ((summable_logGammaTerm z).hasSum.tendsto_sum_nat.const_add (-Complex.log z)).sub
    (h3.const_mul z)
  rw [show -Complex.log z + ∑' k : ℕ, logGammaTerm k z -
    z * (Real.eulerMascheroniConstant : ℂ) = logGamma z by rw [logGamma]; ring] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have h7 : ((Real.eulerMascheroniSeq' n : ℝ) : ℂ) =
      ((harmonic n : ℚ) : ℂ) - (Real.log n : ℂ) := by
    rw [Real.eulerMascheroniSeq', ite_eq_right hn, Complex.ofReal_sub, Complex.ofReal_ratCast]
  rw [← harmonic_add_log_factorial_sub hz n, h7]
  ring

/-! ## The derivatives of the logarithm -/

/-- The chain `Log(z + x)`, `1 / (z + x)`, `-1 / (z + x)^2`, … of derivatives in `x`. -/
noncomputable def logChain (z : ℂ) : ℕ → ℝ → ℂ
  | 0, x => Complex.log (z + x)
  | j + 1, x => (-1) ^ j * (j ! : ℂ) * ((z + x) ^ (j + 1))⁻¹

theorem logChain_succ (z : ℂ) (j : ℕ) (x : ℝ) :
    logChain z (j + 1) x = (-1) ^ j * (j ! : ℂ) * ((z + x) ^ (j + 1))⁻¹ := rfl

theorem hasDerivAt_add_ofReal (z : ℂ) (x : ℝ) : HasDerivAt (fun y : ℝ => z + (y : ℂ)) 1 x := by
  have h := (hasDerivAt_id' x).ofReal_comp.const_add z
  rwa [Complex.ofReal_one] at h

theorem hasDerivAt_logChain {z : ℂ} {x : ℝ} (h : z + x ∈ Complex.slitPlane) (j : ℕ) :
    HasDerivAt (logChain z j) (logChain z (j + 1) x) x := by
  have hw : z + x ≠ 0 := Complex.slitPlane_ne_zero h
  have h0 := hasDerivAt_add_ofReal z x
  cases j with
  | zero =>
    have h2 : HasDerivAt (logChain z 0) (1 / (z + x)) x := h0.clog_real h
    refine h2.congr_deriv ?_
    rw [logChain_succ, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul, zero_add,
      pow_one, one_div]
  | succ j =>
    have h3 := ((h0.fun_pow (j + 1)).fun_inv (pow_ne_zero _ hw)).const_mul
      ((-1) ^ j * (j ! : ℂ))
    have h4 : HasDerivAt (logChain z (j + 1)) _ x := h3
    refine h4.congr_deriv ?_
    have e : (((z + x) ^ (j + 1)) ^ 2)⁻¹ * (z + x) ^ j = ((z + x) ^ (j + 2))⁻¹ := by
      rw [← pow_mul, show (j + 1) * 2 = j + (j + 2) by ring, pow_add, mul_inv, mul_right_comm,
        inv_mul_cancel₀ (pow_ne_zero j hw), one_mul]
    rw [logChain_succ, Nat.factorial_succ, Nat.add_sub_cancel, div_eq_mul_inv]
    push_cast
    linear_combination (-(-1) ^ j * (j ! : ℂ) * ((j : ℂ) + 1)) * e

theorem continuousOn_logChain {z : ℂ} (hz : z ∈ Complex.slitPlane) (j : ℕ) (b : ℝ) :
    ContinuousOn (logChain z j) (Icc 0 b) := fun _ hx =>
  (hasDerivAt_logChain (add_ofReal_mem_slitPlane hz hx.1) j).continuousAt.continuousWithinAt

theorem integral_log_add {z : ℂ} (hz : z ∈ Complex.slitPlane) {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in (0 : ℝ)..b, logChain z 0 x =
      (z + b) * Complex.log (z + b) - z * Complex.log z - b := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b)
    (f := fun x : ℝ => (z + x) * Complex.log (z + x) - (z + x)) (f' := logChain z 0)
    (fun x hx => by
      rw [uIcc_of_le hb] at hx
      have h1 := add_ofReal_mem_slitPlane hz hx.1
      have h0 := hasDerivAt_add_ofReal z x
      refine ((h0.fun_mul (h0.clog_real h1)).fun_sub h0).congr_deriv ?_
      rw [mul_one_div_cancel (Complex.slitPlane_ne_zero h1), one_mul, add_sub_cancel_right]
      rfl)
    (by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hb]
      exact continuousOn_logChain hz 0 b)
  rw [h]
  simp only [Complex.ofReal_zero, add_zero]
  ring

theorem sum_Icc_int_eq_sum_range (g : ℤ → ℂ) (n : ℕ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) n, g k = ∑ k ∈ Finset.range (n + 1), g k := by
  symm
  refine Finset.sum_nbij (fun k : ℕ => (k : ℤ)) (fun a ha => ?_) Nat.cast_injective.injOn
    (fun k hk => ?_) fun _ _ => rfl
  · rw [Finset.mem_range] at ha
    simp only [Finset.mem_Icc]
    lia
  · rw [Finset.mem_coe, Finset.mem_Icc] at hk
    refine ⟨k.toNat, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_range]
      lia
    · exact Int.toNat_of_nonneg hk.1

/-! ## The remainder -/

/-- The remainder `R_m(z) = 1 / (2 m) ∫_0^∞ (B_{2 m} - B̃_{2 m}(x)) / (z + x) ^ (2 m) dx`. -/
noncomputable def stirlingRemainder (m : ℕ) (z : ℂ) : ℂ :=
  1 / (2 * m) * ∫ x in Ioi (0 : ℝ),
    ((bernoulli (2 * m) - periodicBernoulli (2 * m) x : ℝ) : ℂ) / (z + x) ^ (2 * m)

/-- The integrand of `R_{m + 1}`. -/
noncomputable def stirlingKernel (m : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  ((bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x : ℝ) : ℂ) *
    ((z + x) ^ (2 * m + 2))⁻¹

/-- The positive real integrand that bounds the integrand of `R_{m + 1}`. -/
noncomputable def stirlingRealKernel (m : ℕ) (r x : ℝ) : ℝ :=
  (-1) ^ m * (bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x) *
    ((r + x) ^ (2 * m + 2))⁻¹

theorem stirlingRemainder_succ (m : ℕ) (z : ℂ) :
    stirlingRemainder (m + 1) z =
      1 / (2 * m + 2) * ∫ x in Ioi (0 : ℝ), stirlingKernel m z x := by
  have h (x : ℝ) : ((bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x : ℝ) : ℂ) /
      (z + x) ^ (2 * m + 2) = stirlingKernel m z x := div_eq_mul_inv _ _
  rw [stirlingRemainder, show 2 * (m + 1) = 2 * m + 2 by ring]
  simp only [h]
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]

theorem abs_bernoulli_sub_periodic (m : ℕ) (x : ℝ) :
    |(bernoulli (2 * m + 2) : ℝ) - periodicBernoulli (2 * m + 2) x| =
      (-1) ^ m * (bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x) := by
  rw [← abs_of_nonneg (bernoulli_sub_periodic_bounds m x).1, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]

theorem stirlingRealKernel_nonneg (m : ℕ) {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    0 ≤ stirlingRealKernel m r x :=
  mul_nonneg (bernoulli_sub_periodic_bounds m x).1 (by positivity)

theorem integrableOn_inv_add_pow {r : ℝ} (hr : 0 < r) (n : ℕ) :
    IntegrableOn (fun x : ℝ => ((r + x) ^ (n + 2))⁻¹) (Ioi 0) := by
  have h := integrableOn_add_rpow_Ioi_of_lt (a := -((n + 2 : ℕ) : ℝ)) (c := 0) (m := r)
    (by push_cast; linarith [n.cast_nonneg (α := ℝ)]) (by linarith)
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx0 : (0 : ℝ) < x := hx
  have h1 : (x + r) ^ (-((n + 2 : ℕ) : ℝ)) = ((r + x) ^ (n + 2))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, add_comm]
  exact h1

theorem integrableOn_stirlingRealKernel (m : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (stirlingRealKernel m r) (Ioi 0) := by
  refine Integrable.bdd_mul (c := 2 * ((-1 : ℝ) ^ m * bernoulli (2 * m + 2)))
    (f := fun x => (-1) ^ m * (bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x))
    (integrableOn_inv_add_pow hr (2 * m)) ?_ (Eventually.of_forall fun x => ?_)
  · exact (measurable_const.mul
      (measurable_const.sub (measurable_periodicBernoulli _))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (bernoulli_sub_periodic_bounds m x).1]
    exact (bernoulli_sub_periodic_bounds m x).2

theorem norm_stirlingKernel_le (m : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) {x : ℝ}
    (hx : 0 ≤ x) : ‖stirlingKernel m z x‖ ≤
      (Real.cos (z.arg / 2) ^ (2 * m + 2))⁻¹ * stirlingRealKernel m ‖z‖ x := by
  have hc := cos_half_arg_pos hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 (Complex.slitPlane_ne_zero hz)
  rw [stirlingKernel, stirlingRealKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_bernoulli_sub_periodic, norm_inv, norm_pow, mul_left_comm, ← mul_inv, ← mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (bernoulli_sub_periodic_bounds m x).1
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [mul_comm]
  exact norm_add_mul_cos_half_arg_le z

theorem measurable_stirlingKernel (m : ℕ) (z : ℂ) : Measurable (stirlingKernel m z) := by
  refine (Complex.measurable_ofReal.comp
    (measurable_const.sub (measurable_periodicBernoulli _))).mul ?_
  exact ((measurable_const.add Complex.measurable_ofReal).pow_const _).inv

theorem integrableOn_stirlingKernel (m : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    IntegrableOn (stirlingKernel m z) (Ioi 0) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 (Complex.slitPlane_ne_zero hz)
  have h1 := (integrableOn_stirlingRealKernel m hr).const_mul
    (Real.cos (z.arg / 2) ^ (2 * m + 2))⁻¹
  have h2 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), ‖stirlingKernel m z x‖ ≤
      (Real.cos (z.arg / 2) ^ (2 * m + 2))⁻¹ * stirlingRealKernel m ‖z‖ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_stirlingKernel_le m hz (le_of_lt hx)
  exact Integrable.mono' h1 (measurable_stirlingKernel m z).aestronglyMeasurable h2

theorem norm_integral_stirlingKernel_le (m : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖∫ x in Ioi (0 : ℝ), stirlingKernel m z x‖ ≤
      (Real.cos (z.arg / 2) ^ (2 * m + 2))⁻¹ *
        ∫ x in Ioi (0 : ℝ), stirlingRealKernel m ‖z‖ x := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 (Complex.slitPlane_ne_zero hz)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrableOn_stirlingRealKernel m hr).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_stirlingKernel_le m hz (le_of_lt hx)

theorem stirlingRemainder_ofReal (m : ℕ) (r : ℝ) :
    stirlingRemainder (m + 1) (r : ℂ) =
      ((1 / (2 * m + 2) * ((-1) ^ m * ∫ x in Ioi (0 : ℝ), stirlingRealKernel m r x) : ℝ) : ℂ) := by
  have h1 (x : ℝ) : stirlingKernel m r x =
      (((-1) ^ m * stirlingRealKernel m r x : ℝ) : ℂ) := by
    have h2 : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [stirlingKernel, stirlingRealKernel, ← mul_assoc, ← mul_assoc, h2, one_mul,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_add]
  rw [stirlingRemainder_succ]
  simp only [h1]
  rw [integral_complex_ofReal, integral_const_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_natCast]

/-! ## The limit of the summation formula -/

theorem tendsto_log_factorial_sub :
    Tendsto (fun n : ℕ => Real.log (n ! : ℝ) - ((n : ℝ) + 1 / 2) * Real.log n + n) atTop
      (𝓝 (1 / 2 * Real.log (2 * π))) := by
  have h1 := ((Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi).add_const (1 / 2 * Real.log 2)
  rw [show Real.log √π + 1 / 2 * Real.log 2 = 1 / 2 * Real.log (2 * π) by
    rw [Real.log_sqrt Real.pi_pos.le, Real.log_mul two_ne_zero Real.pi_ne_zero]; ring] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [Function.comp_apply, Stirling.log_stirlingSeq_formula, Real.log_mul two_ne_zero hn0,
    Real.log_div hn0 (Real.exp_ne_zero 1), Real.log_exp]
  ring

theorem tendsto_mul_log_one_add_div (z : ℂ) :
    Tendsto (fun n : ℕ => (z + n + 1 / 2) * Complex.log (1 + z / n)) atTop (𝓝 z) := by
  have h0 : Tendsto (fun n : ℕ => z / (n : ℂ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul z
  have h1 : Tendsto (fun n : ℕ => (n : ℂ) * (z / n)) atTop (𝓝 z) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]
  have h2 := Complex.tendsto_nat_mul_log_one_add_of_tendsto h1
  have h3 : Tendsto (fun n : ℕ => Complex.log (1 + z / n)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ => 1 + z / (n : ℂ)) atTop (𝓝 1) := by
      simpa only [add_zero] using h0.const_add (1 : ℂ)
    have h5 := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp h4
    rwa [Complex.log_one] at h5
  have h6 := h2.add (h3.const_mul (z + 1 / 2))
  rw [mul_zero, add_zero] at h6
  refine h6.congr fun n => ?_
  ring

theorem tendsto_inv_add_natCast (z : ℂ) :
    Tendsto (fun n : ℕ => (z + n)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ‖z + n‖) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_add_const_right _ (-‖z‖) tendsto_natCast_atTop_atTop)
    have h2 := norm_sub_norm_le (n : ℂ) (-z)
    rw [norm_neg, Complex.norm_natCast, sub_neg_eq_add, add_comm (n : ℂ)] at h2
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inv]
  exact tendsto_inv_atTop_zero.comp h1

theorem tendsto_emChainTerm_logChain (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun n : ℕ => emChainTerm (logChain z) 0 n j) atTop
      (𝓝 (-((bernoulli (2 * j) : ℂ) / (2 * j * (2 * j - 1) * z ^ (2 * j - 1))))) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by lia⟩
  have hi : 2 * (i + 1) - 1 = 2 * i + 1 := by lia
  have h1 : (-1 : ℂ) ^ (2 * i) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  have h2 := ((tendsto_inv_add_natCast z).pow (2 * i + 1)).const_mul ((2 * i)! : ℂ)
  rw [zero_pow (Nat.succ_ne_zero _), mul_zero] at h2
  have h3 := (h2.sub_const (((2 * i)! : ℂ) * (z ^ (2 * i + 1))⁻¹)).const_mul
    ((bernoulli (2 * (i + 1)) : ℂ) / (2 * (i + 1))!)
  have h4 : ((bernoulli (2 * (i + 1)) : ℂ) / (2 * (i + 1))!) *
      (0 - ((2 * i)! : ℂ) * (z ^ (2 * i + 1))⁻¹) = -((bernoulli (2 * (i + 1)) : ℂ) /
        (2 * (i + 1 : ℕ) * (2 * (i + 1 : ℕ) - 1) * z ^ (2 * (i + 1) - 1))) := by
    have h5 : ((2 * i)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h6 : (2 * (i : ℂ) + 1) ≠ 0 := by exact_mod_cast (2 * i).succ_ne_zero
    have h7 : (2 * (i : ℂ) + 2) ≠ 0 := by exact_mod_cast (2 * i + 1).succ_ne_zero
    have h8 : ((2 * (i + 1))! : ℂ) = (2 * (i : ℂ) + 2) * ((2 * (i : ℂ) + 1) * ((2 * i)! : ℂ)) := by
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have h9 : ((2 * (i + 1))! : ℂ)⁻¹ * ((2 * i)! : ℂ) =
        ((2 * (i : ℂ) + 2) * (2 * (i : ℂ) + 1))⁻¹ := by
      rw [h8, ← mul_assoc, mul_inv, inv_mul_cancel_right₀ h5]
    have h10 : (2 * ((i + 1 : ℕ) : ℂ) * (2 * ((i + 1 : ℕ) : ℂ) - 1) * z ^ (2 * i + 1))⁻¹ =
        ((2 * (i : ℂ) + 2) * (2 * (i : ℂ) + 1))⁻¹ * (z ^ (2 * i + 1))⁻¹ := by
      rw [← mul_inv]
      congr 1
      push_cast
      ring
    rw [hi, div_eq_mul_inv, div_eq_mul_inv, h10, ← h9]
    ring
  rw [h4] at h3
  refine h3.congr fun n => ?_
  rw [emChainTerm, hi, logChain_succ, logChain_succ, h1, Complex.real_smul]
  push_cast
  rw [add_zero, inv_pow]
  ring

theorem emChainError_logChain {z : ℂ} (hz : z ∈ Complex.slitPlane) (m n : ℕ) :
    emChainError (logChain z) 0 n m =
      -(1 / (2 * m + 2) * ∫ x in (0 : ℝ)..n, stirlingKernel m z x) := by
  have h := emChainError_eq (logChain z) (a := 0) (b := n) (by lia) m
    (fun j _ => by
      rw [Int.cast_zero, Int.cast_natCast]
      exact continuousOn_logChain hz j n)
    (fun j _ x hx => by
      rw [Int.cast_zero, Int.cast_natCast] at hx
      exact hasDerivAt_logChain (add_ofReal_mem_slitPlane hz hx.1.le) j)
  rw [h, Int.cast_zero, Int.cast_natCast]
  have h1 (x : ℝ) : ((bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x : ℝ) : ℂ) *
      logChain z (2 * m + 2) x = -((2 * m + 1)! : ℂ) * stirlingKernel m z x := by
    have hs : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [stirlingKernel, show 2 * m + 2 = 2 * m + 1 + 1 by ring, logChain_succ, hs]
    ring
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, show 2 * m + 2 = 2 * m + 1 + 1 by ring,
    Nat.factorial_succ (2 * m + 1)]
  have h2 : ((2 * m + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h4 : (((2 * m + 1 + 1) * (2 * m + 1)! : ℕ) : ℂ) =
      (2 * (m : ℂ) + 2) * ((2 * m + 1)! : ℂ) := by
    push_cast
    ring
  rw [h4, one_div, mul_inv]
  linear_combination (-(2 * (m : ℂ) + 2)⁻¹ * ∫ x in (0 : ℝ)..n, stirlingKernel m z x) *
    inv_mul_cancel₀ h2

theorem sum_log_add_natCast {z : ℂ} (hz : z ∈ Complex.slitPlane) (m n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Complex.log (z + k) =
      (z + n) * Complex.log (z + n) - z * Complex.log z - n +
        1 / 2 * (Complex.log z + Complex.log (z + n)) +
        ∑ j ∈ Finset.Icc 1 m, emChainTerm (logChain z) 0 n j -
        1 / (2 * m + 2) * ∫ x in (0 : ℝ)..n, stirlingKernel m z x := by
  have h1 := emChainError_logChain hz m n
  have h2 := integral_log_add hz (b := n) n.cast_nonneg
  have h3 := sum_Icc_int_eq_sum_range (fun k => logChain z 0 k) n
  have h4 (k : ℕ) : logChain z 0 (((k : ℕ) : ℤ) : ℝ) = Complex.log (z + k) := by
    change Complex.log (z + ((((k : ℕ) : ℤ) : ℝ) : ℂ)) = _
    rw [Int.cast_natCast, Complex.ofReal_natCast]
  have h5 : logChain z 0 ((0 : ℤ) : ℝ) = Complex.log z := by
    change Complex.log (z + (((0 : ℤ) : ℝ) : ℂ)) = _
    rw [Int.cast_zero, Complex.ofReal_zero, add_zero]
  simp only [h4] at h3
  rw [emChainError, h3, h5, h4, Int.cast_zero, Int.cast_natCast, h2, Complex.real_smul,
    Complex.ofReal_natCast] at h1
  push_cast at h1
  linear_combination h1

/-- *The formula with the exact remainder.* -/
theorem logGamma_eq_stirling {z : ℂ} (hz : z ∈ Complex.slitPlane) (m : ℕ) :
    logGamma z = (z - 1 / 2) * Complex.log z - z + 1 / 2 * (Real.log (2 * π) : ℂ) +
      ∑ j ∈ Finset.Icc 1 m, (bernoulli (2 * j) : ℂ) / (2 * j * (2 * j - 1) * z ^ (2 * j - 1)) +
      stirlingRemainder (m + 1) z := by
  have h1 : Tendsto (fun n : ℕ => ((Real.log (n ! : ℝ) - ((n : ℝ) + 1 / 2) * Real.log n + n : ℝ) :
      ℂ)) atTop (𝓝 ((1 / 2 * Real.log (2 * π) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp tendsto_log_factorial_sub
  have h2 := tendsto_mul_log_one_add_div z
  have h3 := tendsto_finsetSum (Finset.Icc 1 m) fun j hj =>
    tendsto_emChainTerm_logChain z (Finset.mem_Icc.1 hj).1
  have h4 := (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_stirlingKernel m hz)
    tendsto_natCast_atTop_atTop).const_mul (1 / (2 * (m : ℂ) + 2))
  have h5 := (((h1.sub h2).add_const ((z - 1 / 2) * Complex.log z)).sub h3).add h4
  refine (tendsto_nhds_unique (tendsto_logGamma hz) (h5.congr' ?_)).trans ?_
  · filter_upwards [eventually_ne_atTop 0] with n hn
    rw [sum_log_add_natCast hz m n, log_add_natCast hz hn]
    push_cast
    ring
  · rw [stirlingRemainder_succ, Finset.sum_neg_distrib]
    push_cast
    ring

/-! ## The theorem -/

/-- The first omitted term `B_{2 m} / (2 m (2 m - 1) r ^ (2 m - 1))` for `m + 1`. -/
theorem stirling_real_bounds (m : ℕ) {r : ℝ} (hr : 0 < r) :
    0 ≤ 1 / (2 * (m : ℝ) + 2) * ∫ x in Ioi (0 : ℝ), stirlingRealKernel m r x ∧
    1 / (2 * (m : ℝ) + 2) * ∫ x in Ioi (0 : ℝ), stirlingRealKernel m r x ≤
      (-1) ^ m * ((bernoulli (2 * (m + 1)) : ℝ) /
        (2 * (m + 1 : ℕ) * (2 * (m + 1 : ℕ) - 1) * r ^ (2 * (m + 1) - 1))) := by
  have hpos (k : ℕ) : 0 ≤ 1 / (2 * (k : ℝ) + 2) * ∫ x in Ioi (0 : ℝ), stirlingRealKernel k r x :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun x hx =>
      stirlingRealKernel_nonneg k hr (le_of_lt hx))
  refine ⟨hpos m, ?_⟩
  have hz : (r : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 hr
  have h1 := logGamma_eq_stirling hz m
  have h2 := logGamma_eq_stirling hz (m + 1)
  rw [Finset.sum_Icc_succ_top (by lia)] at h2
  have h3 : stirlingRemainder (m + 1) (r : ℂ) = (bernoulli (2 * (m + 1)) : ℂ) /
      (2 * (m + 1 : ℕ) * (2 * (m + 1 : ℕ) - 1) * (r : ℂ) ^ (2 * (m + 1) - 1)) +
        stirlingRemainder (m + 1 + 1) (r : ℂ) := by
    linear_combination h2 - h1
  rw [stirlingRemainder_ofReal, stirlingRemainder_ofReal] at h3
  have h4 : 1 / (2 * (m : ℝ) + 2) * ((-1) ^ m * ∫ x in Ioi (0 : ℝ), stirlingRealKernel m r x) =
      (bernoulli (2 * (m + 1)) : ℝ) /
        (2 * (m + 1 : ℕ) * (2 * (m + 1 : ℕ) - 1) * r ^ (2 * (m + 1) - 1)) +
      1 / (2 * ((m + 1 : ℕ) : ℝ) + 2) *
        ((-1) ^ (m + 1) * ∫ x in Ioi (0 : ℝ), stirlingRealKernel (m + 1) r x) := by
    apply Complex.ofReal_injective
    rw [h3]
    push_cast
    ring
  have h5 : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h6 := hpos (m + 1)
  rw [pow_succ] at h4
  have h7 : 1 / (2 * (m : ℝ) + 2) * ∫ x in Ioi (0 : ℝ), stirlingRealKernel m r x =
      (-1) ^ m * ((bernoulli (2 * (m + 1)) : ℝ) /
        (2 * (m + 1 : ℕ) * (2 * (m + 1 : ℕ) - 1) * r ^ (2 * (m + 1) - 1))) -
      1 / (2 * ((m + 1 : ℕ) : ℝ) + 2) *
        ∫ x in Ioi (0 : ℝ), stirlingRealKernel (m + 1) r x := by
    linear_combination (-1 : ℝ) ^ m * h4 -
      (1 / (2 * (m : ℝ) + 2) * (∫ x in Ioi (0 : ℝ), stirlingRealKernel m r x) +
        1 / (2 * ((m + 1 : ℕ) : ℝ) + 2) *
          ∫ x in Ioi (0 : ℝ), stirlingRealKernel (m + 1) r x) * h5
  linarith

/-- *Stirling's formula in the slit plane.* Let `z ∈ ℂ ∖ (-∞, 0]`, let `θ = Arg z ∈ (-π, π)`, and
let `m ≥ 1`. Then `Log Γ(z) = (z - 1 / 2) Log z - z + 1 / 2 ln(2 π) +
∑_{j = 1}^{m - 1} B_{2 j} / (2 j (2 j - 1) z ^ (2 j - 1)) + R_m(z)`, where
`R_m(z) = 1 / (2 m) ∫_0^∞ (B_{2 m} - B̃_{2 m}(x)) / (z + x) ^ (2 m) dx`. The integral converges
absolutely, and `|R_m(z)| ≤ |B_{2 m}| / (2 m (2 m - 1)) sec ^ (2 m)(θ / 2) / |z| ^ (2 m - 1)`. For
real `z > 0`, `R_m(z)` lies between `0` and the first omitted term
`B_{2 m} / (2 m (2 m - 1) z ^ (2 m - 1))`: it is this term times a number in `[0, 1]`. -/
@[book "thm:eums-stirling"]
theorem eums_stirling {m : ℕ} (hm : 1 ≤ m) :
    (∀ z : ℂ, z ∈ Complex.slitPlane →
      logGamma z = (z - 1 / 2) * Complex.log z - z + 1 / 2 * (Real.log (2 * π) : ℂ) +
        ∑ j ∈ Finset.Icc 1 (m - 1),
          (bernoulli (2 * j) : ℂ) / (2 * j * (2 * j - 1) * z ^ (2 * j - 1)) +
        stirlingRemainder m z ∧
      IntegrableOn (fun x : ℝ => ((bernoulli (2 * m) - periodicBernoulli (2 * m) x : ℝ) : ℂ) /
        (z + x) ^ (2 * m)) (Ioi 0) ∧
      ‖stirlingRemainder m z‖ ≤ |(bernoulli (2 * m) : ℝ)| / (2 * m * (2 * m - 1)) *
        ((1 / Real.cos (z.arg / 2)) ^ (2 * m) / ‖z‖ ^ (2 * m - 1))) ∧
    ∀ r : ℝ, 0 < r → ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ stirlingRemainder m (r : ℂ) =
      ((θ * ((bernoulli (2 * m) : ℝ) / (2 * m * (2 * m - 1) * r ^ (2 * m - 1))) : ℝ) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by lia⟩
  have hsign : 0 < (-1 : ℝ) ^ m * bernoulli (2 * (m + 1)) := by
    have h := (eums_sign (m := m + 1) (by lia)).2.2.2.2
    rwa [show (-1 : ℝ) ^ (m + 1 + 1) = (-1) ^ m by rw [pow_succ, pow_succ]; ring] at h
  have habs : |(bernoulli (2 * (m + 1)) : ℝ)| = (-1) ^ m * bernoulli (2 * (m + 1)) := by
    rw [← abs_of_pos hsign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hq : (0 : ℝ) < 2 * (m + 1 : ℕ) * (2 * (m + 1 : ℕ) - 1) := by
    push_cast
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    exact mul_pos (by linarith) (by linarith)
  refine ⟨fun z hz => ⟨logGamma_eq_stirling hz m, ?_, ?_⟩, fun r hr => ?_⟩
  · exact (integrableOn_stirlingKernel m hz).congr_fun
      (fun x _ => (div_eq_mul_inv _ _).symm) measurableSet_Ioi
  · have hr : 0 < ‖z‖ := norm_pos_iff.2 (Complex.slitPlane_ne_zero hz)
    have hc := cos_half_arg_pos hz
    have h1 := (stirling_real_bounds m hr).2
    have h2 : (0 : ℝ) < 2 * m + 2 := by positivity
    have h3 : ‖1 / (2 * (m : ℂ) + 2)‖ = 1 / (2 * (m : ℝ) + 2) := by
      rw [show 1 / (2 * (m : ℂ) + 2) = ((1 / (2 * (m : ℝ) + 2) : ℝ) : ℂ) by
          simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
            Complex.ofReal_ofNat, Complex.ofReal_natCast],
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [stirlingRemainder_succ, norm_mul, h3]
    calc 1 / (2 * (m : ℝ) + 2) * ‖∫ x in Ioi (0 : ℝ), stirlingKernel m z x‖
        ≤ 1 / (2 * (m : ℝ) + 2) * ((Real.cos (z.arg / 2) ^ (2 * m + 2))⁻¹ *
            ∫ x in Ioi (0 : ℝ), stirlingRealKernel m ‖z‖ x) :=
          mul_le_mul_of_nonneg_left (norm_integral_stirlingKernel_le m hz) (by positivity)
      _ = (Real.cos (z.arg / 2) ^ (2 * m + 2))⁻¹ * (1 / (2 * (m : ℝ) + 2) *
            ∫ x in Ioi (0 : ℝ), stirlingRealKernel m ‖z‖ x) := by ring
      _ ≤ (Real.cos (z.arg / 2) ^ (2 * m + 2))⁻¹ * ((-1) ^ m *
            ((bernoulli (2 * (m + 1)) : ℝ) /
              (2 * (m + 1 : ℕ) * (2 * (m + 1 : ℕ) - 1) * ‖z‖ ^ (2 * (m + 1) - 1)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = |(bernoulli (2 * (m + 1)) : ℝ)| / (2 * (m + 1 : ℕ) * (2 * (m + 1 : ℕ) - 1)) *
            ((1 / Real.cos (z.arg / 2)) ^ (2 * (m + 1)) / ‖z‖ ^ (2 * (m + 1) - 1)) := by
          rw [habs, one_div, inv_pow, show 2 * (m + 1) = 2 * m + 2 by ring,
            div_mul_eq_div_div (bernoulli (2 * m + 2) : ℝ)
              (2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) - 1))]
          ring
  · obtain ⟨h1, h2⟩ := stirling_real_bounds m hr
    set T : ℝ := (bernoulli (2 * (m + 1)) : ℝ) /
      (2 * (m + 1 : ℕ) * (2 * (m + 1 : ℕ) - 1) * r ^ (2 * (m + 1) - 1)) with hT
    set A : ℝ := 1 / (2 * (m : ℝ) + 2) * ∫ x in Ioi (0 : ℝ), stirlingRealKernel m r x with hA
    have h3 : 0 < (-1 : ℝ) ^ m * T := by
      rw [hT, mul_div_assoc']
      exact div_pos hsign (mul_pos hq (pow_pos hr _))
    refine ⟨A / ((-1) ^ m * T), div_nonneg h1 h3.le, (div_le_one h3).2 h2, ?_⟩
    rw [stirlingRemainder_ofReal]
    congr 1
    have h5 : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have h6 : A / ((-1) ^ m * T) * T = (-1) ^ m * A := by
      rw [div_mul_eq_mul_div, div_eq_iff h3.ne']
      linear_combination (-(A * T)) * h5
    rw [h6, hA]
    ring

end Math3.N23
