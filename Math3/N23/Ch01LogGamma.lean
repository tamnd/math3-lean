/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Math3.N23.Ch01Digamma

/-!
# N23 Chapter 1: the logarithm of the gamma function

The function `Log Γ` of the book is defined by its series on the slit plane. Its exponential is the
gamma function, and its power series at the point 1 has the values of the zeta function as
coefficients.
-/

namespace Math3.N23

open Set Filter Topology
open scoped Real Nat

/-- The term number `k + 1` of the series of `Log Γ(z)`. -/
noncomputable def logGammaTerm (k : ℕ) (z : ℂ) : ℂ :=
  z / ((k : ℂ) + 1) - Complex.log (1 + z / ((k : ℂ) + 1))

/-- The logarithm of the gamma function in the plane without the half-line `(-∞, 0]`,
`Log Γ(z) = -γ z - Log z + ∑_{k ≥ 1} (z / k - Log (1 + z / k))`. -/
noncomputable def logGamma (z : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) * z - Complex.log z + ∑' k : ℕ, logGammaTerm k z

theorem summable_logGammaTerm (z : ℂ) : Summable fun k => logGammaTerm k z := by
  have h1 : Summable fun k : ℕ => ‖z‖ ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa only [Nat.cast_add, Nat.cast_one] using this
  refine h1.of_norm_bounded_eventually_nat ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * ‖z‖)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : ‖z / ((k : ℂ) + 1)‖ = ‖z‖ / ((k : ℝ) + 1) := by
    rw [norm_div]
    congr 1
    exact_mod_cast Complex.norm_of_nonneg hk1.le
  have h3 : ‖z / ((k : ℂ) + 1)‖ ≤ 1 / 2 := by
    rw [h2, div_le_iff₀ hk1]
    linarith
  have h4 : (1 - ‖z / ((k : ℂ) + 1)‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  rw [logGammaTerm, norm_sub_rev]
  refine (Complex.norm_log_one_add_sub_self_le (by linarith)).trans ?_
  calc ‖z / ((k : ℂ) + 1)‖ ^ 2 * (1 - ‖z / ((k : ℂ) + 1)‖)⁻¹ / 2
      ≤ ‖z / ((k : ℂ) + 1)‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖z‖ ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
      rw [h2, div_pow]
      ring

/-! ## The exponential -/

theorem one_add_div_ne_zero {z : ℂ} (hz : z ∈ digammaDomain) (k : ℕ) :
    1 + z / ((k : ℂ) + 1) ≠ 0 := by
  have hk : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have h1 := add_natCast_ne_zero hz (k + 1)
  rw [Nat.cast_add, Nat.cast_one] at h1
  intro h
  refine h1 ?_
  have h2 : z + ((k : ℂ) + 1) = (1 + z / ((k : ℂ) + 1)) * ((k : ℂ) + 1) := by
    rw [add_mul, div_mul_cancel₀ _ hk]
    ring
  rw [h2, h, zero_mul]

theorem exp_sum_logGammaTerm_mul {z : ℂ} (hz : z ∈ digammaDomain) (n : ℕ) :
    Complex.exp (∑ k ∈ Finset.range n, logGammaTerm k z) *
        ∏ j ∈ Finset.range (n + 1), (z + j) =
      Complex.exp (z * ((harmonic n : ℚ) : ℂ)) * (z * (n ! : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h0 := one_add_div_ne_zero hz n
    have h1 : Complex.exp (logGammaTerm n z) * (z + ((n + 1 : ℕ) : ℂ)) =
        Complex.exp (z / ((n : ℂ) + 1)) * ((n : ℂ) + 1) := by
      have h2 : z + ((n + 1 : ℕ) : ℂ) = (1 + z / ((n : ℂ) + 1)) * ((n : ℂ) + 1) := by
        rw [add_mul, div_mul_cancel₀ _ hk, Nat.cast_add, Nat.cast_one]
        ring
      rw [logGammaTerm, Complex.exp_sub, Complex.exp_log h0, h2, div_mul_eq_mul_div,
        mul_left_comm, mul_div_cancel_left₀ _ h0]
    have h3 : z * ((harmonic (n + 1) : ℚ) : ℂ) =
        z * ((harmonic n : ℚ) : ℂ) + z / ((n : ℂ) + 1) := by
      rw [harmonic_succ, div_eq_mul_inv]
      push_cast
      ring
    rw [Finset.sum_range_succ, Finset.prod_range_succ, h3, Complex.exp_add, Complex.exp_add,
      Nat.factorial_succ]
    calc _ = (Complex.exp (∑ k ∈ Finset.range n, logGammaTerm k z) *
          ∏ j ∈ Finset.range (n + 1), (z + j)) *
          (Complex.exp (logGammaTerm n z) * (z + ((n + 1 : ℕ) : ℂ))) := by ring
      _ = _ := by
        rw [ih, h1]
        push_cast
        ring

/-- The exponential of `Log Γ(z)` is `Γ(z)`. -/
theorem exp_logGamma {z : ℂ} (hz : z ∈ digammaDomain) :
    Complex.exp (logGamma z) = Complex.Gamma z := by
  have hz0 : z ≠ 0 := by simpa using add_natCast_ne_zero hz 0
  have h1 : Tendsto (fun n : ℕ => Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z -
      Complex.log z + ∑ k ∈ Finset.range n, logGammaTerm k z)) atTop
      (𝓝 (Complex.exp (logGamma z))) :=
    (Complex.continuous_exp.tendsto _).comp
      ((summable_logGammaTerm z).hasSum.tendsto_sum_nat.const_add _)
  have h2 : Tendsto (fun n : ℕ => Complex.exp (z *
      (((Real.eulerMascheroniSeq' n : ℝ) : ℂ) - (Real.eulerMascheroniConstant : ℂ))) *
        Complex.GammaSeq z n) atTop (𝓝 (Complex.Gamma z)) := by
    have h3 : Tendsto (fun n : ℕ => ((Real.eulerMascheroniSeq' n : ℝ) : ℂ)) atTop
        (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_eulerMascheroniSeq'
    have h4 := (Complex.continuous_exp.tendsto _).comp
      ((h3.sub_const (Real.eulerMascheroniConstant : ℂ)).const_mul z)
    rw [sub_self, mul_zero, Complex.exp_zero] at h4
    have h5 := h4.mul (Complex.GammaSeq_tendsto_Gamma z)
    rwa [one_mul] at h5
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hP : ∏ j ∈ Finset.range (n + 1), (z + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => add_natCast_ne_zero hz j
  have h6 := exp_sum_logGammaTerm_mul hz n
  have h7 : ((Real.eulerMascheroniSeq' n : ℝ) : ℂ) =
      ((harmonic n : ℚ) : ℂ) - Complex.log n := by
    rw [Real.eulerMascheroniSeq', ite_eq_right hn, Complex.ofReal_sub, Complex.natCast_log,
      Complex.ofReal_ratCast]
  have h8 : Complex.exp (z * (((Real.eulerMascheroniSeq' n : ℝ) : ℂ) -
      (Real.eulerMascheroniConstant : ℂ))) * Complex.exp (Complex.log n * z) =
      Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) *
        Complex.exp (z * ((harmonic n : ℚ) : ℂ)) := by
    rw [h7, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [Complex.GammaSeq, Complex.cpow_def_of_ne_zero hn', mul_div_assoc', eq_div_iff hP,
    ← mul_assoc, h8, Complex.exp_add, Complex.exp_sub, Complex.exp_log hz0, mul_assoc, h6]
  field_simp

/-! ## The power series at the point 1 -/

theorem sum_logGammaTerm_one_add {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, logGammaTerm k (1 + z) =
      ∑ k ∈ Finset.range (n + 1), logGammaTerm k z - z + Complex.log (1 + z) +
        z * (1 - 1 / ((n : ℂ) + 1)) + ((Real.eulerMascheroniSeq n : ℝ) : ℂ) := by
  have hre : -1 < z.re := by
    have := (abs_le.1 (Complex.abs_re_le_norm z)).1
    linarith
  induction n with
  | zero =>
    simp [logGammaTerm, Real.eulerMascheroniSeq_zero]
  | succ n ih =>
    have hk : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have hk2 : (n : ℂ) + 1 + 1 ≠ 0 := by
      have h := Nat.cast_add_one_ne_zero (R := ℂ) (n + 1)
      rwa [Nat.cast_add_one] at h
    have hr1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hr2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have h0 : 1 + z / ((n : ℂ) + 1 + 1) ≠ 0 := by
      intro h
      have h1 : z = -((n : ℂ) + 1 + 1) := by
        field_simp at h
        linear_combination h
      have h2 := congrArg Complex.re h1
      simp at h2
      linarith
    have h1 : 1 + (1 + z) / ((n : ℂ) + 1) =
        ((((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) : ℝ) : ℂ) * (1 + z / ((n : ℂ) + 1 + 1)) := by
      push_cast
      field_simp
      ring
    have h2 : Complex.log (1 + (1 + z) / ((n : ℂ) + 1)) =
        ((Real.log ((n : ℝ) + 1 + 1) : ℝ) : ℂ) - ((Real.log ((n : ℝ) + 1) : ℝ) : ℂ) +
          Complex.log (1 + z / ((n : ℂ) + 1 + 1)) := by
      rw [h1, Complex.log_ofReal_mul (div_pos hr2 hr1) h0, Real.log_div hr2.ne' hr1.ne',
        Complex.ofReal_sub]
    have h3 : ((Real.eulerMascheroniSeq (n + 1) : ℝ) : ℂ) =
        ((Real.eulerMascheroniSeq n : ℝ) : ℂ) + 1 / ((n : ℂ) + 1) -
          (((Real.log ((n : ℝ) + 1 + 1) : ℝ) : ℂ) - ((Real.log ((n : ℝ) + 1) : ℝ) : ℂ)) := by
      rw [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq, harmonic_succ]
      push_cast
      ring
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1), h3, logGammaTerm, h2,
      logGammaTerm]
    push_cast
    field_simp
    ring

theorem logGamma_one_add {z : ℂ} (hz : ‖z‖ < 1) :
    logGamma (1 + z) = -(Real.eulerMascheroniConstant : ℂ) * z + ∑' k : ℕ, logGammaTerm k z := by
  have h1 := (summable_logGammaTerm (1 + z)).hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n : ℕ => (Real.eulerMascheroniSeq n : ℂ)) atTop
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_eulerMascheroniSeq
  have h3 : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h4 := (summable_logGammaTerm z).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h5 := (((h4.sub_const z).add_const (Complex.log (1 + z))).add
    ((h3.const_sub 1).const_mul z)).add h2
  have h6 := tendsto_nhds_unique (h1.congr (sum_logGammaTerm_one_add hz)) h5
  rw [logGamma, h6]
  ring

/-- The term number `(k, m)` of the double series. -/
noncomputable def logGammaDouble (z : ℂ) (k m : ℕ) : ℂ :=
  (-1) ^ (m + 2) * (z / ((k : ℂ) + 1)) ^ (m + 2) / ((m : ℂ) + 2)

theorem hasSum_logGammaDouble {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    HasSum (logGammaDouble z k) (logGammaTerm k z) := by
  have hk : (1 : ℝ) ≤ ‖(k : ℂ) + 1‖ := by
    have : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      exact_mod_cast Complex.norm_natCast (k + 1)
    rw [this]
    linarith [k.cast_nonneg (α := ℝ)]
  have hw : ‖z / ((k : ℂ) + 1)‖ < 1 := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg z) hk).trans_lt hz
  have h1 := ((hasSum_nat_add_iff' 2).2 (Complex.hasSum_taylorSeries_log hw)).neg
  have h2 : -(Complex.log (1 + z / ((k : ℂ) + 1)) - ∑ i ∈ Finset.range 2,
      (-1 : ℂ) ^ (i + 1) * (z / ((k : ℂ) + 1)) ^ i / (i : ℂ)) = logGammaTerm k z := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, logGammaTerm]
    simp
  rw [h2] at h1
  refine h1.congr_fun fun m => ?_
  rw [logGammaDouble]
  push_cast
  ring

theorem summable_logGammaDouble {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (Function.uncurry (logGammaDouble z)) := by
  have h1 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa only [Nat.cast_add, Nat.cast_one] using this
  have h2 : Summable fun m : ℕ => ‖z‖ ^ m := summable_geometric_of_lt_one (norm_nonneg z) hz
  refine (h1.mul_of_nonneg h2 (fun k => by positivity)
    fun m => pow_nonneg (norm_nonneg z) m).of_norm_bounded ?_
  rintro ⟨k, m⟩
  have hk : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (k + 1)
  have hm : ‖(m : ℂ) + 2‖ = (m : ℝ) + 2 := by exact_mod_cast Complex.norm_natCast (m + 2)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [m.cast_nonneg (α := ℝ)]
  have h3 : ‖z‖ / ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by gcongr
  have h4 : ‖z‖ / ((k : ℝ) + 1) ≤ ‖z‖ := div_le_self (norm_nonneg z) hk1
  change ‖logGammaDouble z k m‖ ≤ 1 / ((k : ℝ) + 1) ^ 2 * ‖z‖ ^ m
  rw [logGammaDouble, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_div, hk, hm]
  calc (‖z‖ / ((k : ℝ) + 1)) ^ (m + 2) / ((m : ℝ) + 2)
      ≤ (‖z‖ / ((k : ℝ) + 1)) ^ (m + 2) := div_le_self (by positivity) hm1
    _ = (‖z‖ / ((k : ℝ) + 1)) ^ 2 * (‖z‖ / ((k : ℝ) + 1)) ^ m := by
        rw [pow_add, mul_comm]
    _ ≤ (1 / ((k : ℝ) + 1)) ^ 2 * ‖z‖ ^ m := by gcongr
    _ = 1 / ((k : ℝ) + 1) ^ 2 * ‖z‖ ^ m := by rw [div_pow, one_pow]

/-- *The power series at 1.* For `|z| < 1`, with the zeta function `ζ(k) = ∑_{n ≥ 1} n^{-k}`,
`Log Γ(1 + z) = -γ z + ∑_{k ≥ 2} (-1)^k ζ(k) / k z^k`. The index `k` of the book is `k + 2` here.
The function `Log Γ` is `logGamma`, which is defined by its series; `exp_logGamma` says that its
exponential is `Γ`. -/
@[book "prop:gmfn-taylor"]
theorem gmfn_taylor {z : ℂ} (hz : ‖z‖ < 1) :
    (Summable fun k : ℕ => (-1) ^ (k + 2) * riemannZeta ((k + 2 : ℕ) : ℂ) /
      ((k + 2 : ℕ) : ℂ) * z ^ (k + 2)) ∧
    logGamma (1 + z) = -(Real.eulerMascheroniConstant : ℂ) * z +
      ∑' k : ℕ, (-1) ^ (k + 2) * riemannZeta ((k + 2 : ℕ) : ℂ) / ((k + 2 : ℕ) : ℂ) *
        z ^ (k + 2) := by
  have hs := summable_logGammaDouble hz
  have h1 (m : ℕ) : HasSum (fun k : ℕ => logGammaDouble z k m)
      ((-1) ^ (m + 2) * riemannZeta ((m + 2 : ℕ) : ℂ) / ((m + 2 : ℕ) : ℂ) * z ^ (m + 2)) := by
    have hm : 1 < m + 2 := by lia
    have h2 : Summable fun n : ℕ => 1 / (n : ℂ) ^ (m + 2) := by
      have := Complex.summable_one_div_nat_cpow (p := ((m + 2 : ℕ) : ℂ))
      rw [Complex.natCast_re] at this
      simpa only [Complex.cpow_natCast] using this.2 (by exact_mod_cast hm)
    have h3 := h2.hasSum
    rw [← zeta_nat_eq_tsum_of_gt_one hm] at h3
    have h4 := (hasSum_nat_add_iff' 1).2 h3
    rw [Finset.sum_range_one, Nat.cast_zero, zero_pow (by lia), div_zero, sub_zero] at h4
    have h5 := h4.mul_left ((-1) ^ (m + 2) / ((m + 2 : ℕ) : ℂ) * z ^ (m + 2))
    have h6 : (-1 : ℂ) ^ (m + 2) / ((m + 2 : ℕ) : ℂ) * z ^ (m + 2) *
        riemannZeta ((m + 2 : ℕ) : ℂ) =
        (-1) ^ (m + 2) * riemannZeta ((m + 2 : ℕ) : ℂ) / ((m + 2 : ℕ) : ℂ) * z ^ (m + 2) := by
      ring
    rw [h6] at h5
    refine h5.congr_fun fun k => ?_
    rw [logGammaDouble, div_pow]
    push_cast
    ring
  have h2 := hs.prod_symm.prod
  have h3 : (fun m : ℕ => ∑' k : ℕ, Function.uncurry (logGammaDouble z) (Prod.swap (m, k))) =
      fun m : ℕ => (-1) ^ (m + 2) * riemannZeta ((m + 2 : ℕ) : ℂ) / ((m + 2 : ℕ) : ℂ) *
        z ^ (m + 2) := funext fun m => (h1 m).tsum_eq
  refine ⟨h3 ▸ h2, ?_⟩
  rw [logGamma_one_add hz]
  refine congrArg _ ?_
  calc ∑' k : ℕ, logGammaTerm k z = ∑' k : ℕ, ∑' m : ℕ, logGammaDouble z k m :=
        tsum_congr fun k => (hasSum_logGammaDouble hz k).tsum_eq.symm
    _ = ∑' m : ℕ, ∑' k : ℕ, logGammaDouble z k m := hs.tsum_comm.symm
    _ = _ := tsum_congr fun m => (h1 m).tsum_eq

end Math3.N23
