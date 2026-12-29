/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.RingTheory.PowerSeries.Basic
import Math3.N23.Ch03Summability
import Math3.N23.Ch04Tauberian

/-!
# N23 Chapter 3: comparison of the Cesàro and Nörlund methods

The inclusion of the Cesàro orders, their relation to Abel's method, the size of the terms of a
Cesàro summable series, and the consistency of the regular Nörlund methods.

The sums `∑_{j = 0}^n A_{n - j}^k a_j` are the coefficients of a product of formal power series,
and the proofs use the products of these series.
-/

namespace Math3.N23

open Filter Topology PowerSeries
open scoped Nat

/-! ## The numbers of Cesàro -/

theorem cesaroNumber_zero_right (k : ℝ) : cesaroNumber k 0 = 1 := by
  simp [cesaroNumber]

theorem cesaroNumber_succ (k : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * cesaroNumber k (n + 1) = (k + 1 + n) * cesaroNumber k n := by
  have h1 : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [cesaroNumber, cesaroNumber, Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem cesaroNumber_zero_left (n : ℕ) : cesaroNumber 0 n = 1 := by
  induction n with
  | zero => exact cesaroNumber_zero_right 0
  | succ n ih =>
    have h1 := cesaroNumber_succ 0 n
    have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [ih, mul_one, zero_add, add_comm (1 : ℝ)] at h1
    exact mul_left_cancel₀ h2 (h1.trans (mul_one _).symm)

theorem cesaroNumber_pos {k : ℝ} (hk : -1 < k) (n : ℕ) : 0 < cesaroNumber k n := by
  refine div_pos (Finset.prod_pos fun i _ => ?_) (by exact_mod_cast n.factorial_pos)
  linarith [i.cast_nonneg (α := ℝ)]

/-- `A_n^{-m} = 0` for `n ≥ m`, for an integer `m ≥ 1`. -/
theorem cesaroNumber_neg_eq_zero {m n : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) :
    cesaroNumber (-(m : ℝ)) n = 0 := by
  have h : ∏ i ∈ Finset.range n, (-(m : ℝ) + ((i : ℝ) + 1)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.2 (by lia : m - 1 < n)) ?_
    rw [Nat.cast_sub hm, Nat.cast_one]
    ring
  rw [cesaroNumber, h, zero_div]

/-- The formula of Vandermonde for the numbers of Cesàro. -/
theorem sum_antidiagonal_cesaroNumber (m k : ℝ) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, cesaroNumber m p.1 * cesaroNumber k p.2 =
      cesaroNumber (m + k + 1) n := by
  induction n with
  | zero => simp [cesaroNumber_zero_right]
  | succ n ih =>
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    refine mul_left_cancel₀ hn ?_
    rw [cesaroNumber_succ, ← ih]
    have h1 : ((n : ℝ) + 1) * ∑ p ∈ Finset.antidiagonal (n + 1),
        cesaroNumber m p.1 * cesaroNumber k p.2 =
        ∑ p ∈ Finset.antidiagonal (n + 1),
          ((p.1 : ℝ) * cesaroNumber m p.1) * cesaroNumber k p.2 +
        ∑ p ∈ Finset.antidiagonal (n + 1),
          cesaroNumber m p.1 * ((p.2 : ℝ) * cesaroNumber k p.2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have h2 : (p.1 : ℝ) + p.2 = (n : ℝ) + 1 := by
        exact_mod_cast Finset.mem_antidiagonal.1 hp
      rw [← h2]
      ring
    rw [h1, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_add, Nat.cast_one,
      cesaroNumber_succ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h2 : (p.1 : ℝ) + p.2 = n := by exact_mod_cast Finset.mem_antidiagonal.1 hp
    rw [← h2]
    ring

/-- `A_n^k / n ^ k → 1 / Γ(k + 1)`, for `k > -1`. -/
theorem tendsto_cesaroNumber_div_rpow {k : ℝ} (hk : -1 < k) :
    Tendsto (fun n : ℕ => cesaroNumber k n / (n : ℝ) ^ k) atTop
      (𝓝 (Real.Gamma (k + 1))⁻¹) := by
  have hG : Real.Gamma (k + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h1 := (Real.GammaSeq_tendsto_Gamma (k + 1)).inv₀ hG
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) / (n + (k + 1))) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (k + 1)
  have h3 := h2.mul h1
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : ∏ j ∈ Finset.range n, (k + 1 + (j : ℝ)) = ∏ i ∈ Finset.range n, (k + ((i : ℝ) + 1)) :=
    Finset.prod_congr rfl fun i _ => by ring
  have hf : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hk' : (n : ℝ) + (k + 1) ≠ 0 := by
    have : (0 : ℝ) < n + (k + 1) := by linarith
    exact this.ne'
  have hr : (n : ℝ) ^ k ≠ 0 := (Real.rpow_pos_of_pos hn' k).ne'
  rw [Real.GammaSeq, Finset.prod_range_succ, hp, Real.rpow_add_one hn'.ne', cesaroNumber,
    show k + 1 + (n : ℝ) = n + (k + 1) by ring]
  field_simp

/-- `A_{n - j}^m / A_n^l → 0` as `n → ∞`, for `-1 < m < l`. -/
theorem tendsto_cesaroNumber_div {m l : ℝ} (hm : -1 < m) (hml : m < l) (j : ℕ) :
    Tendsto (fun n : ℕ => cesaroNumber m (n - j) / cesaroNumber l n) atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat j).1 ?_
  simp only [Nat.add_sub_cancel]
  have hl : -1 < l := hm.trans hml
  have hG : (Real.Gamma (l + 1))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h1 := tendsto_cesaroNumber_div_rpow hm
  have h2 := ((tendsto_add_atTop_iff_nat j).2 (tendsto_cesaroNumber_div_rpow hl)).inv₀ hG
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) / (n + (j : ℝ))) ^ l) atTop (𝓝 (1 ^ l)) :=
    (tendsto_natCast_div_add_atTop (j : ℝ)).rpow_const (Or.inl one_ne_zero)
  have h4 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(l - m))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.2 hml)).comp tendsto_natCast_atTop_atTop
  have h5 := ((h1.mul h2).mul h3).mul h4
  rw [mul_zero] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnj : (0 : ℝ) < (n : ℝ) + j := by positivity
  have hA := (cesaroNumber_pos hl (n + j)).ne'
  have e1 : (n : ℝ) ^ (-(l - m)) = (n : ℝ) ^ m / (n : ℝ) ^ l := by
    rw [neg_sub, Real.rpow_sub hn']
  have r1 := (Real.rpow_pos_of_pos hn' m).ne'
  have r2 := (Real.rpow_pos_of_pos hn' l).ne'
  have r3 := (Real.rpow_pos_of_pos hnj l).ne'
  rw [e1, Real.div_rpow hn'.le hnj.le]
  push_cast
  field_simp

/-! ## The formal power series -/

/-- The formal power series with the coefficients `A_n^k`. -/
noncomputable def cesaroSeries (k : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (cesaroNumber k n : ℂ)

theorem cesaroSeries_mul (m k : ℝ) :
    cesaroSeries m * cesaroSeries k = cesaroSeries (m + k + 1) := by
  ext n
  rw [coeff_mul, cesaroSeries, cesaroSeries, cesaroSeries, coeff_mk,
    ← sum_antidiagonal_cesaroNumber]
  push_cast
  exact Finset.sum_congr rfl fun p _ => by rw [coeff_mk, coeff_mk]

theorem cesaroSeries_neg_one : cesaroSeries (-1) = 1 := by
  ext n
  rw [cesaroSeries, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cesaroNumber_zero_right, ite_eq_left rfl, Complex.ofReal_one]
  · have := cesaroNumber_neg_eq_zero (m := 1) le_rfl hn
    rw [Nat.cast_one] at this
    rw [this, ite_eq_right hn.ne', Complex.ofReal_zero]

/-- The numerator of the mean of order `k`. -/
theorem cesaroNumber_mul_cesaroMean {k : ℝ} (hk : -1 < k) (a : ℕ → ℂ) (n : ℕ) :
    (cesaroNumber k n : ℂ) * cesaroMean k a n = coeff n (cesaroSeries k * PowerSeries.mk a) := by
  have h : (cesaroNumber k n : ℂ) ≠ 0 := by exact_mod_cast (cesaroNumber_pos hk n).ne'
  rw [cesaroMean, one_div, mul_inv_cancel_left₀ h, mul_comm (cesaroSeries k), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      fun i j => coeff i (PowerSeries.mk a) * coeff j (cesaroSeries k)]
  exact Finset.sum_congr rfl fun j _ => by rw [cesaroSeries, coeff_mk, coeff_mk, mul_comm]

/-! ## Means with a product of weights -/

/-- Let `P, q ≥ 0`, let `R_n = ∑_{i + j = n} P_i q_j > 0`, and let `q_{n - j} / R_n → 0` for each
`j`. If `t_n → l`, then `1 / R_n ∑_{i + j = n} P_i t_i q_j → l`. -/
theorem tendsto_mean_mul {P q R : ℕ → ℝ} (hP : ∀ n, 0 ≤ P n) (hq : ∀ n, 0 ≤ q n)
    (hR : ∀ n, 0 < R n) (hRe : ∀ n, ∑ p ∈ Finset.antidiagonal n, P p.1 * q p.2 = R n)
    (hc : ∀ j, Tendsto (fun n => q (n - j) / R n) atTop (𝓝 0)) {t : ℕ → ℂ} {l : ℂ}
    (ht : Tendsto t atTop (𝓝 l)) :
    Tendsto (fun n => (∑ p ∈ Finset.antidiagonal n, (P p.1 : ℂ) * t p.1 * (q p.2 : ℂ)) / R n)
      atTop (𝓝 l) := by
  classical
  set w : ℕ → ℕ → ℝ := fun n k => if k ∈ Finset.range (n + 1) then P k * q (n - k) / R n else 0
    with hw
  have hw0 (n k : ℕ) (hk : k ∉ Finset.range (n + 1)) : w n k = 0 := ite_eq_right hk
  have hw1 (n k : ℕ) (hk : k ∈ Finset.range (n + 1)) : w n k = P k * q (n - k) / R n :=
    ite_eq_left hk
  have hnn (n k : ℕ) : 0 ≤ w n k := by
    by_cases hk : k ∈ Finset.range (n + 1)
    · rw [hw1 n k hk]
      exact div_nonneg (mul_nonneg (hP _) (hq _)) (hR n).le
    · rw [hw0 n k hk]
  have hsum (n : ℕ) : ∑' k, w n k = 1 := by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk => hw0 n k hk,
      Finset.sum_congr rfl (hw1 n), ← Finset.sum_div, div_eq_one_iff_eq (hR n).ne', ← hRe n,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => P i * q j]
  have hsm (n : ℕ) : Summable (w n) :=
    summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk => hw0 n k hk
  have hnorm (n k : ℕ) : ‖(w n k : ℂ)‖ = w n k := Complex.norm_of_nonneg (hnn n k)
  have h2 (k : ℕ) : Tendsto (fun n => (w n k : ℂ)) atTop (𝓝 0) := by
    have h3 := (hc k).const_mul (P k)
    rw [mul_zero] at h3
    have h4 : Tendsto (fun n => w n k) atTop (𝓝 0) := by
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [hw1 n k (Finset.mem_range.2 (Nat.lt_succ_of_le hn)), mul_div_assoc]
    exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp h4
  have h3 (n : ℕ) : ∑' k, (w n k : ℂ) = 1 := by
    rw [← Complex.ofReal_tsum, hsum, Complex.ofReal_one]
  have key := tendsto_tsum_mul_of_rows (L := atTop) (a := fun n k => (w n k : ℂ)) (C := 1)
    (fun n => by simpa only [hnorm] using hsm n) (fun n => by simp only [hnorm, hsum, le_refl]) h2
    (tendsto_const_nhds.congr fun n => (h3 n).symm) ht
  refine key.congr fun n => ?_
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk => by
      rw [hw0 n k hk, Complex.ofReal_zero, zero_mul],
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => (P i : ℂ) * t i * (q j : ℂ),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hw1 n k hk]
  push_cast
  ring

/-- *Inclusion of the orders.* Let `-1 < k < l`. If a series is summable `(C, k)` to `s`, then it is
summable `(C, l)` to `s`. -/
@[book "thm:smby-cesaro-inclusion"]
theorem smby_cesaro_inclusion {k l : ℝ} (hk : -1 < k) (hkl : k < l) {a : ℕ → ℂ} {s : ℂ}
    (h : IsCesaroSummable k a s) : IsCesaroSummable l a s := by
  have hl : -1 < l := hk.trans hkl
  have hm : -1 < l - k - 1 := by linarith
  have hml : l - k - 1 < l := by linarith
  have h1 := tendsto_mean_mul (P := cesaroNumber k) (q := cesaroNumber (l - k - 1))
    (R := cesaroNumber l) (fun n => (cesaroNumber_pos hk n).le)
    (fun n => (cesaroNumber_pos hm n).le) (cesaroNumber_pos hl)
    (fun n => by rw [sum_antidiagonal_cesaroNumber]; congr 1; ring)
    (fun j => tendsto_cesaroNumber_div hm hml j) h
  refine h1.congr fun n => ?_
  have hA : (cesaroNumber l n : ℂ) ≠ 0 := by exact_mod_cast (cesaroNumber_pos hl n).ne'
  rw [div_eq_iff hA, mul_comm (cesaroMean l a n), cesaroNumber_mul_cesaroMean hl]
  have h2 : cesaroSeries l * PowerSeries.mk a =
      cesaroSeries k * PowerSeries.mk a * cesaroSeries (l - k - 1) := by
    rw [mul_right_comm, cesaroSeries_mul]
    congr 2
    ring
  rw [h2, coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [cesaroNumber_mul_cesaroMean hk, cesaroSeries, cesaroSeries, coeff_mk]

/-! ## The size of the terms -/

/-- *The size of the terms.* Let `k ≥ 0` be an integer. If `∑ a_n` is summable `(C, k)`, then
`a_n = o(n ^ k)` as `n → ∞`. -/
@[book "prop:smby-cesaro-growth"]
theorem smby_cesaro_growth (k : ℕ) {a : ℕ → ℂ} {s : ℂ} (h : IsCesaroSummable k a s) :
    a =o[atTop] fun n : ℕ => (n : ℝ) ^ k := by
  have hk : -1 < (k : ℝ) := by linarith [k.cast_nonneg (α := ℝ)]
  set S : ℕ → ℂ := fun n => coeff n (cesaroSeries k * PowerSeries.mk a) with hS
  set c : ℂ := ((Real.Gamma (k + 1))⁻¹ : ℝ) * s with hc
  have h1 : Tendsto (fun n : ℕ => S n / (n : ℂ) ^ k) atTop (𝓝 c) := by
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_cesaroNumber_div_rpow hk)).mul h
    refine h2.congr fun n => ?_
    simp only [hS]
    rw [← cesaroNumber_mul_cesaroMean hk, Function.comp_apply, Real.rpow_natCast]
    push_cast
    ring
  have h2 (i : ℕ) : Tendsto (fun n : ℕ => S (n - i) / (n : ℂ) ^ k) atTop (𝓝 c) := by
    refine (tendsto_add_atTop_iff_nat i).1 ?_
    simp only [Nat.add_sub_cancel]
    have h3 : Tendsto (fun n : ℕ => ((n : ℂ) / (n + (i : ℂ))) ^ k) atTop (𝓝 (1 ^ k)) :=
      (tendsto_natCast_div_add_atTop (i : ℂ)).pow k
    have h4 := h1.mul h3
    rw [one_pow, mul_one] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ hn')]
    push_cast
    rfl
  set e : ℝ := -((k + 2 : ℕ) : ℝ) with he
  have h3 : PowerSeries.mk a = cesaroSeries e * (cesaroSeries k * PowerSeries.mk a) := by
    rw [← mul_assoc, cesaroSeries_mul,
      show e + (k : ℝ) + 1 = -1 by rw [he]; push_cast; ring, cesaroSeries_neg_one, one_mul]
  have h4 (n : ℕ) (hn : k + 2 ≤ n + 1) :
      a n = ∑ i ∈ Finset.range (k + 2), (cesaroNumber e i : ℂ) * S (n - i) := by
    have h5 : a n = coeff n (PowerSeries.mk a) := (coeff_mk n a).symm
    rw [h5, h3, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      fun i j => coeff i (cesaroSeries e) * coeff j (cesaroSeries k * PowerSeries.mk a)]
    refine (Finset.sum_subset (Finset.range_subset_range.2 hn) fun i _ hi => ?_).symm.trans ?_
    · rw [cesaroSeries, coeff_mk, cesaroNumber_neg_eq_zero (by lia)
        (not_lt.1 fun h => hi (Finset.mem_range.2 h)), Complex.ofReal_zero, zero_mul]
    · exact Finset.sum_congr rfl fun i _ => by rw [cesaroSeries, coeff_mk]
  have h5 : ∑ i ∈ Finset.range (k + 2), (cesaroNumber e i : ℂ) = 0 := by
    have h6 := sum_antidiagonal_cesaroNumber e 0 (k + 1)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      fun i j => cesaroNumber e i * cesaroNumber 0 j] at h6
    simp only [cesaroNumber_zero_left, mul_one] at h6
    rw [show e + 0 + 1 = -((k + 1 : ℕ) : ℝ) by rw [he]; push_cast; ring,
      cesaroNumber_neg_eq_zero (by lia) le_rfl] at h6
    exact_mod_cast h6
  have h6 : Tendsto (fun n : ℕ => a n / (n : ℂ) ^ k) atTop (𝓝 0) := by
    have h7 := tendsto_finsetSum (Finset.range (k + 2))
      fun i _ => (h2 i).const_mul (cesaroNumber e i : ℂ)
    rw [← Finset.sum_mul, h5, zero_mul] at h7
    refine h7.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 2)] with n hn
    rw [h4 n (by lia), Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  have h7 : a =o[atTop] fun n : ℕ => (n : ℂ) ^ k := by
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 h6
    filter_upwards [eventually_gt_atTop 0] with n hn h
    exact absurd h (pow_ne_zero _ (by exact_mod_cast hn.ne'))
  refine (Asymptotics.isLittleO_norm_right.2 h7).congr_right fun n => ?_
  rw [norm_pow, Complex.norm_natCast]

/-! ## Cesàro summability implies Abel summability -/

theorem abs_cesaroNumber_le (k : ℝ) (n : ℕ) : |cesaroNumber k n| ≤ cesaroNumber |k| n := by
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  rw [cesaroNumber, cesaroNumber, abs_div, abs_of_pos hf, Finset.abs_prod]
  refine div_le_div_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_)
    hf.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)]

theorem summable_cesaroNumber_mul_pow (k : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun n => |cesaroNumber k n| * r ^ n := by
  obtain ⟨ρ, h1, h2⟩ := exists_between hr
  have hρ : 0 < ρ := hr0.trans_lt h1
  have hk : -1 < |k| := by linarith [abs_nonneg k]
  have h3 : Summable fun n => cesaroNumber |k| n * ρ ^ n := by
    refine summable_of_ratio_test_tendsto_lt_one h2
      (Eventually.of_forall fun n => (mul_pos (cesaroNumber_pos hk n) (pow_pos hρ n)).ne') ?_
    have h4 : Tendsto (fun n : ℕ => ((n : ℝ) / (n + 1) + (|k| + 1) * (1 / ((n : ℝ) + 1))) * ρ)
        atTop (𝓝 ((1 + (|k| + 1) * 0) * ρ)) :=
      ((tendsto_natCast_div_add_atTop (1 : ℝ)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _)).mul_const _
    rw [mul_zero, add_zero, one_mul] at h4
    refine h4.congr fun n => ?_
    have p1 := cesaroNumber_pos hk n
    have p2 := cesaroNumber_pos hk (n + 1)
    have p3 : 0 < ρ ^ n := pow_pos hρ n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Real.norm_of_nonneg (mul_pos p2 (pow_pos hρ _)).le, Real.norm_of_nonneg (mul_pos p1 p3).le,
      pow_succ, eq_div_iff (mul_pos p1 p3).ne']
    have h5 := cesaroNumber_succ |k| n
    have h6 : cesaroNumber |k| (n + 1) = (|k| + 1 + n) * cesaroNumber |k| n / ((n : ℝ) + 1) := by
      rw [← h5, mul_div_cancel_left₀ _ hn]
    rw [h6]
    field_simp
    ring
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h3
  exact mul_le_mul (abs_cesaroNumber_le k n) (pow_le_pow_left₀ hr0 h1.le n) (by positivity)
    (cesaroNumber_pos hk n).le

/-- The value of a product of two formal power series. -/
theorem hasSum_coeff_mul {f g : PowerSeries ℂ} {x : ℂ}
    (hf : Summable fun n => ‖coeff n f * x ^ n‖) (hg : Summable fun n => ‖coeff n g * x ^ n‖) :
    (Summable fun n => ‖coeff n (f * g) * x ^ n‖) ∧
      ∑' n, coeff n (f * g) * x ^ n = (∑' n, coeff n f * x ^ n) * ∑' n, coeff n g * x ^ n := by
  have h (n : ℕ) : ∑ p ∈ Finset.antidiagonal n, coeff p.1 f * x ^ p.1 * (coeff p.2 g * x ^ p.2) =
      coeff n (f * g) * x ^ n := by
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.mem_antidiagonal.1 hp, pow_add]
    ring
  have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  have h2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  simp only [h] at h1 h2
  exact ⟨h1, h2.symm⟩

theorem summable_norm_cesaroSeries (k : ℝ) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable fun n => ‖coeff n (cesaroSeries k) * x ^ n‖ := by
  refine (summable_cesaroNumber_mul_pow k (norm_nonneg x) hx).congr fun n => ?_
  rw [cesaroSeries, coeff_mk, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]

/-- `∑ A_n^k x ^ n → ∞` as `x → 1-`, for `k > -1`. -/
theorem tendsto_tsum_cesaroNumber {k : ℝ} (hk : -1 < k) :
    Tendsto (fun x : ℝ => ∑' n, cesaroNumber k n * x ^ n) (𝓝[<] 1) atTop := by
  have hk1 : -1 < k + 1 := by linarith
  have hsum (N : ℕ) : ∑ n ∈ Finset.range (N + 1), cesaroNumber k n = cesaroNumber (k + 1) N := by
    induction N with
    | zero => simp [cesaroNumber_zero_right]
    | succ N ih =>
      have hN : (N : ℝ) + 1 ≠ 0 := by positivity
      rw [Finset.sum_range_succ, ih]
      refine mul_left_cancel₀ hN ?_
      rw [cesaroNumber_succ, mul_add, cesaroNumber_succ]
      have h1 : (k + 1) * cesaroNumber (k + 1) N = (k + 1 + N) * cesaroNumber k N := by
        rw [cesaroNumber, cesaroNumber, ← mul_div_assoc, ← mul_div_assoc]
        congr 1
        have h2 := Finset.prod_range_succ (fun i : ℕ => k + ((i : ℝ) + 1)) N
        have h3 := Finset.prod_range_succ' (fun i : ℕ => k + ((i : ℝ) + 1)) N
        rw [h2] at h3
        have h4 : ∏ i ∈ Finset.range N, (k + (((i + 1 : ℕ) : ℝ) + 1)) =
            ∏ i ∈ Finset.range N, (k + 1 + ((i : ℝ) + 1)) :=
          Finset.prod_congr rfl fun i _ => by push_cast; ring
        rw [h4, Nat.cast_zero, zero_add] at h3
        linear_combination -h3
      linear_combination -h1
  have hinf : Tendsto (fun N : ℕ => cesaroNumber (k + 1) N) atTop atTop := by
    have hG : 0 < (Real.Gamma (k + 1 + 1))⁻¹ := inv_pos.2 (Real.Gamma_pos_of_pos (by linarith))
    have h1 := (tendsto_cesaroNumber_div_rpow hk1).pos_mul_atTop hG
      ((tendsto_rpow_atTop (by linarith : 0 < k + 1)).comp tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨N, hN⟩ := (hinf.eventually (eventually_gt_atTop M)).exists
  rw [← hsum N] at hN
  have h1 : Tendsto (fun x : ℝ => ∑ n ∈ Finset.range (N + 1), cesaroNumber k n * x ^ n) (𝓝[<] 1)
      (𝓝 (∑ n ∈ Finset.range (N + 1), cesaroNumber k n * 1 ^ n)) :=
    (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  simp only [one_pow, mul_one] at h1
  filter_upwards [h1.eventually (eventually_gt_nhds hN),
    Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx hx1
  refine hx.le.trans (Summable.sum_le_tsum _
    (fun n _ => mul_nonneg (cesaroNumber_pos hk n).le (pow_nonneg hx1.1.le n)) ?_)
  refine (summable_cesaroNumber_mul_pow k hx1.1.le hx1.2).congr fun n => ?_
  rw [abs_of_pos (cesaroNumber_pos hk n)]

/-- *Cesàro of any order implies Abel.* Let `k > -1`, and let `∑ a_n` be summable `(C, k)` to `s`.
Then `∑ a_n x ^ n` converges absolutely for `|x| < 1`, and its sum tends to `s` as `x → 1-`. -/
@[book "thm:smby-cesaro-abel"]
theorem smby_cesaro_abel {k : ℝ} (hk : -1 < k) {a : ℕ → ℂ} {s : ℂ} (h : IsCesaroSummable k a s) :
    (∀ x : ℂ, ‖x‖ < 1 → Summable fun n => ‖a n * x ^ n‖) ∧
      Tendsto (fun x : ℝ => ∑' n, a n * (x : ℂ) ^ n) (𝓝[<] 1) (𝓝 s) := by
  set S : PowerSeries ℂ := cesaroSeries k * PowerSeries.mk a with hS
  obtain ⟨B, hB⟩ := h.norm.bddAbove_range
  have hSn (n : ℕ) : coeff n S = (cesaroNumber k n : ℂ) * cesaroMean k a n :=
    (cesaroNumber_mul_cesaroMean hk a n).symm
  have hSs (x : ℂ) (hx : ‖x‖ < 1) : Summable fun n => ‖coeff n S * x ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_cesaroNumber_mul_pow k (norm_nonneg x) hx).mul_right B)
    rw [hSn, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      mul_right_comm]
    exact mul_le_mul_of_nonneg_left (hB ⟨n, rfl⟩) (by positivity)
  have ha : PowerSeries.mk a = cesaroSeries (-k - 2) * S := by
    rw [hS, ← mul_assoc, cesaroSeries_mul, show -k - 2 + k + 1 = -1 by ring, cesaroSeries_neg_one,
      one_mul]
  have hmul (x : ℂ) (hx : ‖x‖ < 1) := hasSum_coeff_mul (summable_norm_cesaroSeries (-k - 2) hx)
    (hSs x hx)
  have h1 (x : ℂ) (hx : ‖x‖ < 1) : (∑' n, coeff n (cesaroSeries (-k - 2)) * x ^ n) *
      ∑' n, coeff n (cesaroSeries k) * x ^ n = 1 := by
    rw [← (hasSum_coeff_mul (summable_norm_cesaroSeries (-k - 2) hx)
      (summable_norm_cesaroSeries k hx)).2, cesaroSeries_mul,
      show -k - 2 + k + 1 = -1 by ring, cesaroSeries_neg_one, tsum_eq_single 0 fun n hn => by
        rw [coeff_one, ite_eq_right hn, zero_mul]]
    simp
  simp only [← ha, coeff_mk] at hmul
  refine ⟨fun x hx => (hmul x hx).1, ?_⟩
  -- the weights `A_n^k x ^ n / ∑ A_j^k x ^ j`, with `x` cut off to `[0, 1)`
  set D : ℝ → ℝ := fun x => ∑' n, cesaroNumber k n * x ^ n with hD
  have hsm (x : ℝ) (hx0 : 0 ≤ x) (hx : x < 1) : Summable fun n => cesaroNumber k n * x ^ n := by
    refine (summable_cesaroNumber_mul_pow k hx0 hx).congr fun n => ?_
    rw [abs_of_pos (cesaroNumber_pos hk n)]
  have hDpos (x : ℝ) (hx0 : 0 ≤ x) (hx : x < 1) : 0 < D x :=
    (hsm x hx0 hx).tsum_pos (fun n => mul_nonneg (cesaroNumber_pos hk n).le (pow_nonneg hx0 n)) 0
      (by simp [cesaroNumber_zero_right])
  set w : Set.Ico (0 : ℝ) 1 → ℕ → ℝ := fun x n => cesaroNumber k n * (x : ℝ) ^ n / D x with hw
  have hw0 (x : Set.Ico (0 : ℝ) 1) (n : ℕ) : 0 ≤ w x n :=
    div_nonneg (mul_nonneg (cesaroNumber_pos hk n).le (pow_nonneg x.2.1 n))
      (hDpos x x.2.1 x.2.2).le
  have hnorm (x : Set.Ico (0 : ℝ) 1) (n : ℕ) : ‖(w x n : ℂ)‖ = w x n :=
    Complex.norm_of_nonneg (hw0 x n)
  have hws (x : Set.Ico (0 : ℝ) 1) : Summable (w x) := (hsm x x.2.1 x.2.2).div_const _
  have hw1 (x : Set.Ico (0 : ℝ) 1) : ∑' n, w x n = 1 := by
    rw [tsum_div_const]
    exact div_self (hDpos x x.2.1 x.2.2).ne'
  have hw1' (x : Set.Ico (0 : ℝ) 1) : ∑' n, (w x n : ℂ) = 1 := by
    rw [← Complex.ofReal_tsum, hw1, Complex.ofReal_one]
  set L : Filter (Set.Ico (0 : ℝ) 1) := comap Subtype.val (𝓝[<] 1) with hL
  have hLt : Tendsto (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) L (𝓝[<] 1) := tendsto_comap
  have h2 (n : ℕ) : Tendsto (fun x => (w x n : ℂ)) L (𝓝 0) := by
    have h3 : Tendsto (fun x : ℝ => cesaroNumber k n * x ^ n) (𝓝[<] 1)
        (𝓝 (cesaroNumber k n * 1 ^ n)) :=
      (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
    have h4 := (h3.div_atTop (tendsto_tsum_cesaroNumber hk)).comp hLt
    exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp h4
  have key := tendsto_tsum_mul_of_rows (L := L) (a := fun x n => (w x n : ℂ)) (C := 1)
    (fun x => by simpa only [hnorm] using hws x) (fun x => by simp only [hnorm, hw1, le_refl]) h2
    (tendsto_const_nhds.congr fun x => (hw1' x).symm) h
  have hrange : Set.range (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) ∈ 𝓝[<] (1 : ℝ) := by
    rw [Subtype.range_coe]
    exact Ico_mem_nhdsLT zero_lt_one
  have key' : Tendsto (fun x : Set.Ico (0 : ℝ) 1 => ∑' n, a n * ((x : ℝ) : ℂ) ^ n) L (𝓝 s) := by
    refine key.congr fun x => ?_
    have hx : ‖((x : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_of_nonneg x.2.1]
      exact x.2.2
    have h3 : ∑' n, coeff n (cesaroSeries k) * ((x : ℝ) : ℂ) ^ n = (D x : ℂ) := by
      rw [hD, Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      rw [cesaroSeries, coeff_mk]
      push_cast
      rfl
    have hD0 : (D x : ℂ) ≠ 0 := by exact_mod_cast (hDpos x x.2.1 x.2.2).ne'
    have h4 := h1 _ hx
    rw [h3] at h4
    rw [(hmul _ hx).2, eq_div_of_mul_eq hD0 h4, one_div_mul_eq_div, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    rw [hSn]
    simp only [hw]
    push_cast
    ring
  have h5 : Tendsto (fun x : ℝ => ∑' n, a n * (x : ℂ) ^ n) (map Subtype.val L) (𝓝 s) :=
    tendsto_map'_iff.2 key'
  rwa [hL, map_comap_of_mem hrange] at h5

/-- A series that is summable `(C, k)` has the same Abel sum. -/
theorem IsCesaroSummable.hasAbelSum {k : ℝ} (hk : -1 < k) {a : ℕ → ℂ} {s : ℂ}
    (h : IsCesaroSummable k a s) : HasAbelSum a s := by
  obtain ⟨h1, h2⟩ := smby_cesaro_abel hk h
  refine ⟨fun x hx0 hx1 => (h1 x ?_).of_norm, h2⟩
  rwa [Complex.norm_of_nonneg hx0]

/-! ## Regular Nörlund methods -/

/-- The means with the weights `p` converge to the same limit as the means with the weights of the
product of `p` and `q`. -/
theorem tendsto_norlund_mul {p q : ℕ → ℝ} (hp : IsNorlundWeight p) (hq : IsNorlundWeight q)
    (hq' : Tendsto (fun n => q n / weightSum q n) atTop (𝓝 0)) {s : ℕ → ℂ} {l : ℂ}
    (h : Tendsto (norlundMean p s) atTop (𝓝 l)) :
    Tendsto (fun n => coeff n (PowerSeries.mk (fun n => (p n : ℂ)) * PowerSeries.mk s *
        PowerSeries.mk fun n => (q n : ℂ)) /
      ((∑ i ∈ Finset.antidiagonal n, weightSum p i.1 * q i.2 : ℝ) : ℂ)) atTop (𝓝 l) := by
  have hmono {m n : ℕ} (hmn : m ≤ n) : weightSum q m ≤ weightSum q n :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (Nat.succ_le_succ hmn)) fun _ _ _ => hq.nonneg _
  have hP0 (n : ℕ) : p 0 ≤ weightSum p n :=
    Finset.single_le_sum (f := p) (fun _ _ => hp.nonneg _) (Finset.mem_range.2 n.succ_pos)
  have hR (n : ℕ) : p 0 * weightSum q n ≤
      ∑ i ∈ Finset.antidiagonal n, weightSum p i.1 * q i.2 := by
    have h1 : weightSum q n = ∑ i ∈ Finset.antidiagonal n, q i.2 := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun _ j => q j, weightSum]
      have := Finset.sum_range_reflect q (n + 1)
      simpa using this.symm
    rw [h1, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hP0 _) (hq.nonneg _)
  have hRpos (n : ℕ) : 0 < ∑ i ∈ Finset.antidiagonal n, weightSum p i.1 * q i.2 :=
    (mul_pos hp.pos (hq.weightSum_pos n)).trans_le (hR n)
  have h1 := tendsto_mean_mul (P := weightSum p) (q := q)
    (R := fun n => ∑ i ∈ Finset.antidiagonal n, weightSum p i.1 * q i.2)
    (fun n => (hp.weightSum_pos n).le) hq.nonneg hRpos (fun _ => rfl) (fun j => ?_) h
  · refine h1.congr fun n => ?_
    congr 1
    rw [coeff_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (weightSum p i.1 : ℂ) ≠ 0 := by exact_mod_cast (hp.weightSum_pos i.1).ne'
    rw [coeff_mk, norlundMean, one_div, mul_inv_cancel_left₀ h2,
      mul_comm (PowerSeries.mk fun n => (p n : ℂ)), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        fun i j => coeff i (PowerSeries.mk s) * coeff j (PowerSeries.mk fun n => (p n : ℂ))]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [coeff_mk, coeff_mk, mul_comm]
  · have h2 := (hq'.comp (tendsto_sub_atTop_nat j)).const_mul (p 0)⁻¹
    rw [mul_zero] at h2
    refine squeeze_zero (fun n => div_nonneg (hq.nonneg _) (hRpos n).le) (fun n => ?_) h2
    rw [Function.comp_apply, inv_mul_eq_div, div_div, mul_comm (weightSum q (n - j))]
    refine div_le_div_of_nonneg_left (hq.nonneg _) (mul_pos hp.pos (hq.weightSum_pos _)) ?_
    exact (mul_le_mul_of_nonneg_left (hmono (Nat.sub_le n j)) hp.pos.le).trans (hR n)

/-- *Regular Nörlund methods agree.* Let the Nörlund methods with the weights `p` and `q` be
regular. If they sum a sequence `(s_n)` to `s` and to `s'`, then `s = s'`. -/
@[book "thm:smby-norlund-consistent"]
theorem smby_norlund_consistent {p q : ℕ → ℝ} (hp : IsNorlundWeight p) (hq : IsNorlundWeight q)
    (hpr : (norlundMethod p).IsRegular) (hqr : (norlundMethod q).IsRegular) {x : ℕ → ℂ} {s s' : ℂ}
    (h : (norlundMethod p).Sums x s) (h' : (norlundMethod q).Sums x s') : s = s' := by
  have h1 := tendsto_norlund_mul hp hq ((smby_norlund_regular hq).1 hqr) h
  have h2 := tendsto_norlund_mul hq hp ((smby_norlund_regular hp).1 hpr) h'
  have hW (p : ℕ → ℝ) : PowerSeries.mk (weightSum p) =
      PowerSeries.mk p * PowerSeries.mk fun _ => (1 : ℝ) := by
    ext n
    rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      fun i j => coeff i (PowerSeries.mk p) * coeff j (PowerSeries.mk fun _ => (1 : ℝ)), weightSum]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_mk, coeff_mk, mul_one]
  have hR (p q : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.antidiagonal n, weightSum p i.1 * q i.2 =
      coeff n (PowerSeries.mk (weightSum p) * PowerSeries.mk q) := by
    rw [coeff_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_mk, coeff_mk]
  have e (n : ℕ) : ∑ i ∈ Finset.antidiagonal n, weightSum p i.1 * q i.2 =
      ∑ i ∈ Finset.antidiagonal n, weightSum q i.1 * p i.2 := by
    rw [hR p q, hR q p, hW p, hW q]
    congr 1
    ring
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  rw [e n]
  congr 2
  ring

end Math3.N23
