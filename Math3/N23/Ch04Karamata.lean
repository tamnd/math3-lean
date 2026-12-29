/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import Math3.N23.Ch04Tauberian

/-!
# N23 Chapter 4: the theorems of Karamata, Hardy and Littlewood

Karamata's theorem for power series with nonnegative terms, the Tauberian theorem of Hardy and
Littlewood for power series, and Littlewood's theorem. The proofs use the method of Karamata: a
function with one jump on `[0, 1]` lies between two polynomials whose integrals are close to each
other.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory Polynomial
open scoped Real

/-! ## A function with one jump between two polynomials -/

/-- Let `k` and `l` be continuous, and let `h(t) = k(t) + l(t)` for `t ≥ c` and `h(t) = l(t)` for
`t < c`. For each `ε > 0` there are polynomials `p ≤ h ≤ q` on `[0, 1]` with `∫ (q - p) ≤ ε`. -/
theorem exists_polynomial_sandwich {k l : ℝ → ℝ} (hk : Continuous k) (hl : Continuous l) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ p q : ℝ[X],
      (∀ t ∈ Icc (0 : ℝ) 1, p.eval t ≤ (if c ≤ t then k t else 0) + l t ∧
        (if c ≤ t then k t else 0) + l t ≤ q.eval t) ∧
      ∫ t in (0 : ℝ)..1, (q.eval t - p.eval t) ≤ ε := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hk.continuousOn
  set M := |M₀| + 1 with hM
  have hM0 : 0 < M := by positivity
  have hkM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |k t| ≤ M := by
    have := hM₀ t ht
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self M₀]
  set δ := ε / (4 * M) with hδ
  have hδ0 : 0 < δ := by positivity
  set η := ε / 8 with hη
  have hη0 : 0 < η := by positivity
  -- The two trapezoids.
  set u : ℝ → ℝ := fun t => max 0 (min 1 ((t - c) / δ)) with hu
  set v : ℝ → ℝ := fun t => max 0 (min 1 ((t - c) / δ + 1)) with hv
  have hucont : Continuous u := by fun_prop
  have hvcont : Continuous v := by fun_prop
  have hu0 (t : ℝ) : 0 ≤ u t := le_max_left _ _
  have hu1 (t : ℝ) : u t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hv0 (t : ℝ) : 0 ≤ v t := le_max_left _ _
  have hv1 (t : ℝ) : v t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have huc (t : ℝ) (ht : t < c) : u t = 0 := by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
  have hvc (t : ℝ) (ht : c ≤ t) : v t = 1 := by
    have : 0 ≤ (t - c) / δ := div_nonneg (by linarith) hδ0.le
    rw [hv]
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hw (t : ℝ) : v t - u t ≤ (Icc (c - δ) (c + δ)).indicator (fun _ => (1 : ℝ)) t := by
    by_cases ht : t ∈ Icc (c - δ) (c + δ)
    · rw [indicator_of_mem ht]
      linarith [hu0 t, hv1 t]
    · rw [indicator_of_notMem ht]
      rcases lt_or_ge t c with h | h
      · have h1 : t < c - δ := by
          by_contra h2
          exact ht ⟨not_lt.1 h2, by linarith⟩
        have h2 : (t - c) / δ + 1 ≤ 0 := by
          have : (t - c) / δ ≤ -1 := by
            rw [div_le_iff₀ hδ0]
            linarith
          linarith
        have h3 : v t = 0 := max_eq_left ((min_le_right _ _).trans h2)
        rw [h3, huc t h, sub_zero]
      · have h1 : c + δ < t := by
          by_contra h2
          exact ht ⟨by linarith, not_lt.1 h2⟩
        have h2 : 1 ≤ (t - c) / δ := by
          rw [le_div_iff₀ hδ0]
          linarith
        have h3 : u t = 1 := by
          rw [hu]
          simp only
          rw [min_eq_left h2, max_eq_right zero_le_one]
        rw [h3, hvc t h, sub_self]
  set kp : ℝ → ℝ := fun t => max (k t) 0 with hkp
  set km : ℝ → ℝ := fun t => max (-k t) 0 with hkm
  have hkp0 (t : ℝ) : 0 ≤ kp t := le_max_right _ _
  have hkm0 (t : ℝ) : 0 ≤ km t := le_max_right _ _
  have hkk (t : ℝ) : kp t - km t = k t := max_zero_sub_max_neg_zero_eq_self (k t)
  have hka (t : ℝ) : kp t + km t = |k t| := max_zero_add_max_neg_zero_eq_abs_self (k t)
  have hkpc : Continuous kp := by fun_prop
  have hkmc : Continuous km := by fun_prop
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun t => v t * kp t - u t * km t + l t + η) (by fun_prop) η hη0
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun t => u t * kp t - v t * km t + l t - η) (by fun_prop) η hη0
  refine ⟨p, q, fun t ht => ?_, ?_⟩
  · have h1 := abs_lt.1 (hq t ht)
    have h2 := abs_lt.1 (hp t ht)
    have h3 := mul_nonneg (sub_nonneg.2 (hv1 t)) (hkm0 t)
    have h4 := mul_nonneg (sub_nonneg.2 (hu1 t)) (hkp0 t)
    have h5 := mul_nonneg (hv0 t) (hkp0 t)
    have h6 := mul_nonneg (hv0 t) (hkm0 t)
    have h7 := mul_nonneg (sub_nonneg.2 (hu1 t)) (hkm0 t)
    have h8 := hkk t
    split_ifs with h
    · rw [hvc t h] at h1 h2
      constructor <;> linarith
    · rw [huc t (not_le.1 h)] at h1 h2
      constructor <;> linarith
  · have hle : ∀ t ∈ Icc (0 : ℝ) 1, q.eval t - p.eval t ≤
        4 * η + M * (Icc (c - δ) (c + δ)).indicator (fun _ => (1 : ℝ)) t := by
      intro t ht
      have h1 := abs_lt.1 (hq t ht)
      have h2 := abs_lt.1 (hp t ht)
      have h3 : (v t - u t) * |k t| ≤
          M * (Icc (c - δ) (c + δ)).indicator (fun _ => (1 : ℝ)) t := by
        have h4 : 0 ≤ (Icc (c - δ) (c + δ)).indicator (fun _ => (1 : ℝ)) t :=
          indicator_nonneg (fun _ _ => zero_le_one) t
        calc (v t - u t) * |k t| ≤
              (Icc (c - δ) (c + δ)).indicator (fun _ => (1 : ℝ)) t * |k t| :=
              mul_le_mul_of_nonneg_right (hw t) (abs_nonneg _)
          _ ≤ (Icc (c - δ) (c + δ)).indicator (fun _ => (1 : ℝ)) t * M :=
              mul_le_mul_of_nonneg_left (hkM t ht) h4
          _ = _ := mul_comm _ _
      rw [← hka] at h3
      linarith
    have hI : IntervalIntegrable ((Icc (c - δ) (c + δ)).indicator fun _ => (1 : ℝ)) volume 0 1 := by
      rw [intervalIntegrable_iff]
      exact (integrableOn_const (by
        rw [uIoc_of_le zero_le_one, Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top)).indicator measurableSet_Icc
    have hI1 : ∫ t in (0 : ℝ)..1, (Icc (c - δ) (c + δ)).indicator (fun _ => (1 : ℝ)) t ≤
        2 * δ := by
      rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Icc,
        setIntegral_const, smul_eq_mul, mul_one]
      refine (measureReal_mono inter_subset_right (by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_ne_top)).trans ?_
      rw [Real.volume_real_Icc_of_le (by linarith)]
      linarith
    calc ∫ t in (0 : ℝ)..1, (q.eval t - p.eval t) ≤ ∫ t in (0 : ℝ)..1,
          (4 * η + M * (Icc (c - δ) (c + δ)).indicator (fun _ => (1 : ℝ)) t) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((q.continuous.sub p.continuous).intervalIntegrable _ _)
            (intervalIntegrable_const.add (hI.const_mul M)) hle
      _ = 4 * η + M * ∫ t in (0 : ℝ)..1,
          (Icc (c - δ) (c + δ)).indicator (fun _ => (1 : ℝ)) t := by
          rw [intervalIntegral.integral_add intervalIntegrable_const (hI.const_mul M),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
            one_smul]
      _ ≤ 4 * η + M * (2 * δ) := by gcongr
      _ = ε := by
          rw [hη, hδ]
          field_simp
          ring

/-! ## Power series and polynomials -/

/-- `∑ a_n x ^ n P(x ^ n) = ∑_j c_j F(x ^ (j + 1))`, for the sum `F` of the power series and the
coefficients `c_j` of `P`. -/
theorem hasSum_mul_eval {a : ℕ → ℝ}
    (hs : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable fun n => a n * x ^ n) (P : ℝ[X]) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun n => a n * (x ^ n * P.eval (x ^ n)))
      (∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * ∑' n, a n * (x ^ (j + 1)) ^ n) := by
  have h2 : HasSum (fun n => ∑ j ∈ Finset.range (P.natDegree + 1),
      P.coeff j * (a n * (x ^ (j + 1)) ^ n))
      (∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * ∑' n, a n * (x ^ (j + 1)) ^ n) :=
    hasSum_sum fun j _ => (hs _ (pow_nonneg h0 _)
      (pow_lt_one₀ h0 h1 j.succ_ne_zero)).hasSum.mul_left _
  convert h2 using 2 with n
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, ← pow_mul, add_mul, one_mul, pow_add, mul_comm j n]
  ring

theorem tendsto_pow_succ_nhdsLT_one (j : ℕ) :
    Tendsto (fun x : ℝ => x ^ (j + 1)) (𝓝[<] 1) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun x : ℝ => x ^ (j + 1)) (𝓝 1) (𝓝 (1 ^ (j + 1))) :=
      (continuous_pow (j + 1)).tendsto 1
    rw [one_pow] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
    exact pow_lt_one₀ hx.1.le hx.2 j.succ_ne_zero

/-- If `F(x) → s`, then `∑ a_n x ^ n P(x ^ n) → s P(1)`. -/
theorem tendsto_tsum_mul_eval {a : ℕ → ℝ} {s : ℝ}
    (hs : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable fun n => a n * x ^ n)
    (hf : Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[<] 1) (𝓝 s)) (P : ℝ[X]) :
    Tendsto (fun x : ℝ => ∑' n, a n * (x ^ n * P.eval (x ^ n))) (𝓝[<] 1) (𝓝 (s * P.eval 1)) := by
  have h1 : Tendsto (fun x : ℝ => ∑ j ∈ Finset.range (P.natDegree + 1),
      P.coeff j * ∑' n, a n * (x ^ (j + 1)) ^ n) (𝓝[<] 1)
      (𝓝 (∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * s)) :=
    tendsto_finsetSum _ fun j _ => (hf.comp (tendsto_pow_succ_nhdsLT_one j)).const_mul _
  rw [Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one]
  rw [mul_comm, Finset.sum_mul]
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  exact (hasSum_mul_eval hs P hx.1.le hx.2).tsum_eq.symm

/-- If `(1 - x) D(x) → A`, then `(1 - x) ∑ d_n x ^ n P(x ^ n) → A ∫_0^1 P`. -/
theorem tendsto_one_sub_mul_tsum_mul_eval {d : ℕ → ℝ} {A : ℝ}
    (hs : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable fun n => d n * x ^ n)
    (hf : Tendsto (fun x : ℝ => (1 - x) * ∑' n, d n * x ^ n) (𝓝[<] 1) (𝓝 A)) (P : ℝ[X]) :
    Tendsto (fun x : ℝ => (1 - x) * ∑' n, d n * (x ^ n * P.eval (x ^ n))) (𝓝[<] 1)
      (𝓝 (A * ∫ t in (0 : ℝ)..1, P.eval t)) := by
  have hint : ∫ t in (0 : ℝ)..1, P.eval t =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (1 / ((j : ℝ) + 1)) := by
    simp only [Polynomial.eval_eq_sum_range]
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      ((continuous_pow j).const_mul _).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow j.succ_ne_zero,
      sub_zero]
  have hj (j : ℕ) : Tendsto (fun x : ℝ => (∑ i ∈ Finset.range (j + 1), x ^ i)⁻¹) (𝓝[<] 1)
      (𝓝 (1 / ((j : ℝ) + 1))) := by
    have h1 : Continuous fun x : ℝ => ∑ i ∈ Finset.range (j + 1), x ^ i :=
      continuous_finsetSum _ fun i _ => continuous_pow i
    have h2 := (h1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
    push_cast at h2
    rw [one_div]
    exact h2.inv₀ (by positivity)
  have h1 : Tendsto (fun x : ℝ => ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j *
      ((∑ i ∈ Finset.range (j + 1), x ^ i)⁻¹ *
        ((1 - x ^ (j + 1)) * ∑' n, d n * (x ^ (j + 1)) ^ n))) (𝓝[<] 1)
      (𝓝 (∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (1 / ((j : ℝ) + 1) * A))) :=
    tendsto_finsetSum _ fun j _ =>
      ((hj j).mul (hf.comp (tendsto_pow_succ_nhdsLT_one j))).const_mul _
  rw [hint, Finset.mul_sum]
  simp only [show ∀ j : ℕ, A * (P.coeff j * (1 / ((j : ℝ) + 1))) =
    P.coeff j * (1 / ((j : ℝ) + 1) * A) from fun j => by ring]
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  rw [(hasSum_mul_eval hs P hx.1.le hx.2).tsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : 0 < ∑ i ∈ Finset.range (j + 1), x ^ i :=
    Finset.sum_pos (fun i _ => pow_pos hx.1 i) ⟨0, by simp⟩
  rw [← mul_neg_geom_sum x (j + 1)]
  field_simp

/-! ## The points `e ^ (-λ / N)` -/

/-- The point `x_N = e ^ (-λ / N)`. Here `x_N ^ n ≥ e ^ (-λ)` exactly for `n ≤ N`. -/
noncomputable def expPoint (lam : ℝ) (N : ℕ) : ℝ := Real.exp (-(lam / N))

theorem exp_le_expPoint_pow {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    Real.exp (-lam) ≤ expPoint lam N ^ n ↔ n ≤ N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [expPoint, ← Real.exp_nat_mul, Real.exp_le_exp,
    show (n : ℝ) * -(lam / N) = -(lam * (n / N)) by ring, neg_le_neg_iff,
    mul_le_iff_le_one_right hlam, div_le_one hN']
  exact Nat.cast_le

theorem expPoint_pos (lam : ℝ) (N : ℕ) : 0 < expPoint lam N := Real.exp_pos _

theorem expPoint_lt_one {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) : expPoint lam N < 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [expPoint, Real.exp_lt_one_iff, neg_lt_zero]
  positivity

theorem tendsto_expPoint {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (expPoint lam) atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Tendsto (fun N : ℕ => -(lam / (N : ℝ))) atTop (𝓝 (-0)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).neg
    have h2 := (Real.continuous_exp.tendsto (-0)).comp h1
    rwa [neg_zero, Real.exp_zero] at h2
  · filter_upwards [eventually_ge_atTop 1] with N hN using expPoint_lt_one hlam hN

/-- `N (1 - e ^ (-1 / N)) → 1`. -/
theorem tendsto_mul_one_sub_expPoint :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - expPoint 1 N)) atTop (𝓝 1) := by
  have h1 := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  rw [Real.exp_zero] at h1
  have h2 : Tendsto (fun N : ℕ => -(1 / (N : ℝ))) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have : (0 : ℝ) < N := by exact_mod_cast hN
      have h3 : -(1 / (N : ℝ)) ≠ 0 := by
        rw [neg_ne_zero]
        positivity
      exact h3
  refine (h1.comp h2).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp_apply, zero_add, smul_eq_mul, expPoint]
  field_simp
  ring

/-! ## Karamata's theorem -/

theorem ite_mul_eval_le {c t y : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hy : y ≤ (if c ≤ t then (max t c)⁻¹ else 0) + 0) : t * y ≤ if c ≤ t then 1 else 0 := by
  refine (mul_le_mul_of_nonneg_left hy ht).trans (le_of_eq ?_)
  split_ifs with h
  · rw [max_eq_left h, add_zero, mul_inv_cancel₀ (hc.trans_le h).ne']
  · rw [add_zero, mul_zero]

theorem le_ite_mul_eval {c t y : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hy : (if c ≤ t then (max t c)⁻¹ else 0) + 0 ≤ y) : (if c ≤ t then 1 else 0) ≤ t * y := by
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hy ht)
  split_ifs with h
  · rw [max_eq_left h, add_zero, mul_inv_cancel₀ (hc.trans_le h).ne']
  · rw [add_zero, mul_zero]

/-- The partial sum of a series with nonnegative terms lies between the values for two
polynomials. -/
theorem karamata_sandwich {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n)
    (hs : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable fun n => d n * x ^ n) {p q : ℝ[X]}
    (hpq : ∀ t ∈ Icc (0 : ℝ) 1,
      p.eval t ≤ (if Real.exp (-1) ≤ t then (max t (Real.exp (-1)))⁻¹ else 0) + 0 ∧
        (if Real.exp (-1) ≤ t then (max t (Real.exp (-1)))⁻¹ else 0) + 0 ≤ q.eval t)
    {N : ℕ} (hN : 1 ≤ N) :
    (1 - expPoint 1 N) * ∑' n, d n * (expPoint 1 N ^ n * p.eval (expPoint 1 N ^ n)) ≤
        (1 - expPoint 1 N) * ∑ n ∈ Finset.range (N + 1), d n ∧
      (1 - expPoint 1 N) * ∑ n ∈ Finset.range (N + 1), d n ≤
        (1 - expPoint 1 N) * ∑' n, d n * (expPoint 1 N ^ n * q.eval (expPoint 1 N ^ n)) := by
  set x := expPoint 1 N with hx
  have hx0 : 0 < x := expPoint_pos 1 N
  have hx1 : x < 1 := expPoint_lt_one one_pos hN
  have hS : HasSum (fun n => d n * if Real.exp (-1) ≤ x ^ n then 1 else 0)
      (∑ n ∈ Finset.range (N + 1), d n) := by
    have h1 : HasSum (fun n => d n * if Real.exp (-1) ≤ x ^ n then (1 : ℝ) else 0)
        (∑ n ∈ Finset.range (N + 1), d n * if Real.exp (-1) ≤ x ^ n then (1 : ℝ) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by
        rw [Finset.mem_range, not_lt] at hn
        rw [ite_eq_right (fun h => by
          have := (exp_le_expPoint_pow one_pos hN n).1 h
          lia), mul_zero])
    have h2 : ∀ n ∈ Finset.range (N + 1),
        d n * (if Real.exp (-1) ≤ x ^ n then (1 : ℝ) else 0) = d n := by
      intro n hn
      rw [Finset.mem_range] at hn
      rw [ite_eq_left ((exp_le_expPoint_pow one_pos hN n).2 (by lia)), mul_one]
    rwa [Finset.sum_congr rfl h2] at h1
  have ht (n : ℕ) : x ^ n ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hx0.le n, pow_le_one₀ hx0.le hx1.le⟩
  have h1x : 0 ≤ 1 - x := by linarith
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ h1x
    refine hasSum_le (fun n => ?_) (hasSum_mul_eval hs p hx0.le hx1).summable.hasSum hS
    exact mul_le_mul_of_nonneg_left
      (ite_mul_eval_le (Real.exp_pos _) (ht n).1 (hpq _ (ht n)).1) (hd n)
  · refine mul_le_mul_of_nonneg_left ?_ h1x
    refine hasSum_le (fun n => ?_) hS (hasSum_mul_eval hs q hx0.le hx1).summable.hasSum
    exact mul_le_mul_of_nonneg_left
      (le_ite_mul_eval (Real.exp_pos _) (ht n).1 (hpq _ (ht n)).2) (hd n)

theorem summable_one_mul_pow (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable fun n : ℕ => (1 : ℝ) * x ^ n := by
  simpa using summable_geometric_of_lt_one h0 h1

theorem tendsto_one_sub_mul_tsum_one :
    Tendsto (fun x : ℝ => (1 - x) * ∑' n : ℕ, (1 : ℝ) * x ^ n) (𝓝[<] 1) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  simp only [one_mul]
  rw [tsum_geometric_of_lt_one hx.1.le hx.2, mul_inv_cancel₀ (by linarith [hx.2])]

/-- *Karamata's theorem for power series.* Let `d_n ≥ 0`, let `D(x) = ∑ d_n x ^ n` converge for
`0 ≤ x < 1`, and let `(1 - x) D(x) → A` as `x → 1-`. Then `1 / N ∑_{n = 0}^N d_n → A` as
`N → ∞`. -/
@[book "thm:taub-karamata"]
theorem taub_karamata {d : ℕ → ℝ} {A : ℝ} (hd : ∀ n, 0 ≤ d n)
    (hs : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable fun n => d n * x ^ n)
    (hf : Tendsto (fun x : ℝ => (1 - x) * ∑' n, d n * x ^ n) (𝓝[<] 1) (𝓝 A)) :
    Tendsto (fun N : ℕ => 1 / (N : ℝ) * ∑ n ∈ Finset.range (N + 1), d n) atTop (𝓝 A) := by
  have hA : 0 ≤ A := by
    refine ge_of_tendsto hf ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
    exact mul_nonneg (by linarith [hx.2])
      (tsum_nonneg fun n => mul_nonneg (hd n) (pow_nonneg hx.1.le n))
  have hex : Tendsto (expPoint 1) atTop (𝓝[<] 1) := tendsto_expPoint one_pos
  suffices h : Tendsto (fun N : ℕ => (1 - expPoint 1 N) * ∑ n ∈ Finset.range (N + 1), d n) atTop
      (𝓝 A) by
    have h1 := h.div tendsto_mul_one_sub_expPoint one_ne_zero
    rw [div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h2 : (0 : ℝ) < N := by exact_mod_cast hN
    have h3 : 0 < 1 - expPoint 1 N := by linarith [expPoint_lt_one one_pos hN]
    simp only [Pi.div_apply]
    field_simp
  have hk : Continuous fun t : ℝ => (max t (Real.exp (-1)))⁻¹ :=
    (continuous_id.max continuous_const).inv₀ fun t =>
      ((Real.exp_pos _).trans_le (le_max_right _ _)).ne'
  rw [Metric.tendsto_atTop']
  intro ε hε
  set e := ε / (2 * (A + 1)) with he
  have he0 : 0 < e := by positivity
  obtain ⟨p, q, hpq, hI⟩ := exists_polynomial_sandwich hk continuous_const (Real.exp (-1))
    (l := fun _ => 0) he0
  rw [intervalIntegral.integral_sub (q.continuous.intervalIntegrable _ _)
    (p.continuous.intervalIntegrable _ _)] at hI
  -- The case `d_n = 1` gives `∫ p ≤ 1 ≤ ∫ q`.
  have hone : Tendsto (fun N : ℕ => (1 - expPoint 1 N) * ∑ n ∈ Finset.range (N + 1), (1 : ℝ))
      atTop (𝓝 1) := by
    have h1 := tendsto_mul_one_sub_expPoint.add
      ((tendsto_nhds_of_tendsto_nhdsWithin hex).const_sub 1)
    rw [sub_self, add_zero] at h1
    refine h1.congr fun N => ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hp1 : ∫ t in (0 : ℝ)..1, p.eval t ≤ 1 := by
    have h1 := (tendsto_one_sub_mul_tsum_mul_eval summable_one_mul_pow
      tendsto_one_sub_mul_tsum_one p).comp hex
    rw [one_mul] at h1
    refine le_of_tendsto_of_tendsto h1 hone ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (karamata_sandwich (fun _ => zero_le_one) summable_one_mul_pow hpq hN).1
  have hq1 : 1 ≤ ∫ t in (0 : ℝ)..1, q.eval t := by
    have h1 := (tendsto_one_sub_mul_tsum_mul_eval summable_one_mul_pow
      tendsto_one_sub_mul_tsum_one q).comp hex
    rw [one_mul] at h1
    refine le_of_tendsto_of_tendsto hone h1 ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (karamata_sandwich (fun _ => zero_le_one) summable_one_mul_pow hpq hN).2
  have hAe : A * e < ε / 2 := by
    rw [he, show A * (ε / (2 * (A + 1))) = ε / 2 * (A / (A + 1)) by field_simp]
    have : A / (A + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact mul_lt_of_lt_one_right (by positivity) this
  have hP := (tendsto_one_sub_mul_tsum_mul_eval hs hf p).comp hex
  have hQ := (tendsto_one_sub_mul_tsum_mul_eval hs hf q).comp hex
  have hP1 : A - ε < A * ∫ t in (0 : ℝ)..1, p.eval t := by
    have := mul_le_mul_of_nonneg_left
      (show 1 - e ≤ ∫ t in (0 : ℝ)..1, p.eval t by linarith) hA
    linarith
  have hQ1 : A * ∫ t in (0 : ℝ)..1, q.eval t < A + ε := by
    have := mul_le_mul_of_nonneg_left
      (show ∫ t in (0 : ℝ)..1, q.eval t ≤ 1 + e by linarith) hA
    linarith
  have hev := (hP.eventually_const_lt hP1).and
    ((hQ.eventually_lt_const hQ1).and (eventually_ge_atTop 1))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN₀ N hN.le
  have h4 := karamata_sandwich hd hs hpq h3
  rw [Real.dist_eq, abs_lt]
  simp only [Function.comp_apply] at h1 h2
  constructor <;> linarith [h4.1, h4.2]

/-! ## The theorems of Hardy, Littlewood and Karamata for series -/

/-- The function `(1_{t ≥ 1 / 2} - t) / (t (1 - t))` has one jump. -/
theorem hardyLittlewood_jump (t : ℝ) :
    t * (1 - t) * ((if 1 / 2 ≤ t then (max t (1 / 2))⁻¹ + (1 - min t (1 / 2))⁻¹ else 0) +
      -(1 - min t (1 / 2))⁻¹) = (if 1 / 2 ≤ t then 1 else 0) - t := by
  split_ifs with h
  · have h0 : t ≠ 0 := by linarith
    rw [max_eq_left h, add_neg_cancel_right]
    field_simp
  · have h1 : 1 - t ≠ 0 := by linarith
    rw [min_eq_left (not_le.1 h).le, zero_add]
    field_simp
    ring

/-- One side of the comparison in the proof of the theorem of Hardy and Littlewood. -/
theorem hardyLittlewood_term {C : ℝ} (hC : 0 ≤ C) {a x h r : ℝ} {n : ℕ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) (ha : 1 ≤ n → -C ≤ n * a) (h0 : 0 ≤ h) (hr : h ≤ r) :
    -(C * ((1 - x) * (1 * (x ^ n * r)))) ≤ a * (x ^ n * (1 - x ^ n) * h) := by
  have hp0 : 0 ≤ x ^ n := pow_nonneg hx0 n
  have hr0 : 0 ≤ r := h0.trans hr
  have h1x : 0 ≤ 1 - x := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, sub_self, mul_zero, zero_mul, mul_zero, neg_nonpos]
    positivity
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : 1 - x ^ n ≤ n * (1 - x) := by
      have := one_add_mul_sub_le_pow (a := x) (by linarith) n
      linarith
    have h2 : 0 ≤ 1 - x ^ n := by linarith [pow_le_one₀ hx0 hx1.le (n := n)]
    have h3 : -C / n ≤ a := by
      rw [div_le_iff₀ hn', mul_comm]
      exact ha hn
    have h4 : x ^ n * (1 - x ^ n) * h ≤ x ^ n * (n * (1 - x)) * r := by gcongr
    calc -(C * ((1 - x) * (1 * (x ^ n * r)))) = -C / n * (x ^ n * (n * (1 - x)) * r) := by
          field_simp
      _ ≤ -C / n * (x ^ n * (1 - x ^ n) * h) :=
          mul_le_mul_of_nonpos_left h4 (div_nonpos_of_nonpos_of_nonneg (by linarith) hn'.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

/-- *Hardy-Littlewood Tauberian theorem.* Let `a_0, a_1, …` be real numbers such that
`f(x) = ∑ a_n x ^ n` converges for `0 ≤ x < 1` and `f(x) → s` as `x → 1-`. Let `C` be a constant
with `n a_n ≥ -C` for all `n ≥ 1`. Then `∑ a_n` converges and its sum is `s`. -/
@[book "thm:taub-hardy-littlewood"]
theorem taub_hardy_littlewood {a : ℕ → ℝ} {s C : ℝ}
    (hs : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable fun n => a n * x ^ n)
    (hf : Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[<] 1) (𝓝 s))
    (ha : ∀ n : ℕ, 1 ≤ n → -C ≤ n * a n) :
    Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), a n) atTop (𝓝 s) := by
  have ha' (n : ℕ) (hn : 1 ≤ n) : -|C| ≤ n * a n :=
    (neg_le_neg (le_abs_self C)).trans (ha n hn)
  have hlam : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have hex : Tendsto (expPoint (Real.log 2)) atTop (𝓝[<] 1) := tendsto_expPoint hlam
  have hl : Continuous fun t : ℝ => (1 - min t (1 / 2))⁻¹ :=
    (continuous_const.sub (continuous_id.min continuous_const)).inv₀ fun t => by
      have : min t (1 / 2) ≤ 1 / 2 := min_le_right _ _
      exact (by linarith : (0 : ℝ) < 1 - min t (1 / 2)).ne'
  have hk : Continuous fun t : ℝ => (max t (1 / 2))⁻¹ + (1 - min t (1 / 2))⁻¹ := by
    refine Continuous.add ((continuous_id.max continuous_const).inv₀ fun t => ?_) hl
    have : 1 / 2 ≤ max t (1 / 2) := le_max_right _ _
    exact (by linarith : (0 : ℝ) < max t (1 / 2)).ne'
  rw [Metric.tendsto_atTop']
  intro ε hε
  set e := ε / (|C| + 1) with he
  have he0 : 0 < e := by positivity
  obtain ⟨p, q, hpq, hI⟩ := exists_polynomial_sandwich hk hl.neg (1 / 2) he0
  have hCe : |C| * ∫ t in (0 : ℝ)..1, (q - p).eval t < ε := by
    simp only [Polynomial.eval_sub]
    refine (mul_le_mul_of_nonneg_left hI (abs_nonneg C)).trans_lt ?_
    rw [he, mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  -- The limits.
  have hR := ((tendsto_one_sub_mul_tsum_mul_eval summable_one_mul_pow
    tendsto_one_sub_mul_tsum_one (q - p)).comp hex).const_mul |C|
  rw [one_mul] at hR
  have hP (r : ℝ[X]) := (tendsto_tsum_mul_eval hs hf (1 + (1 - X) * r)).comp hex
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, sub_self, zero_mul, add_zero, mul_one] at hP
  have h1 := (hP p).sub hR
  have h2 := (hP q).add hR
  have hev := (h1.eventually_const_lt (show s - ε < _ by linarith)).and
    ((h2.eventually_lt_const (show _ < s + ε by linarith)).and (eventually_ge_atTop 1))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h3, h4, h5⟩ := hN₀ N hN.le
  simp only [Function.comp_apply, Polynomial.eval_sub] at h3 h4
  set x := expPoint (Real.log 2) N with hx
  have hx0 : 0 < x := expPoint_pos _ N
  have hx1 : x < 1 := expPoint_lt_one hlam h5
  have ht (n : ℕ) : x ^ n ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hx0.le n, pow_le_one₀ hx0.le hx1.le⟩
  have hiff (n : ℕ) : 1 / 2 ≤ x ^ n ↔ n ≤ N := by
    rw [← hexp]
    exact exp_le_expPoint_pow hlam h5 n
  have hS : HasSum (fun n => a n * if 1 / 2 ≤ x ^ n then 1 else 0)
      (∑ n ∈ Finset.range (N + 1), a n) := by
    have h1 : HasSum (fun n => a n * if 1 / 2 ≤ x ^ n then (1 : ℝ) else 0)
        (∑ n ∈ Finset.range (N + 1), a n * if 1 / 2 ≤ x ^ n then (1 : ℝ) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by
        rw [Finset.mem_range, not_lt] at hn
        rw [ite_eq_right (fun h => by
          have := (hiff n).1 h
          lia), mul_zero])
    have h2 : ∀ n ∈ Finset.range (N + 1),
        a n * (if 1 / 2 ≤ x ^ n then (1 : ℝ) else 0) = a n := by
      intro n hn
      rw [Finset.mem_range] at hn
      rw [ite_eq_left ((hiff n).2 (by lia)), mul_one]
    rwa [Finset.sum_congr rfl h2] at h1
  have hsum (r : ℝ[X]) : HasSum (fun n => a n * (x ^ n * (1 + (1 - x ^ n) * r.eval (x ^ n))))
      (∑' n, a n * (x ^ n * (1 + (1 - x ^ n) * r.eval (x ^ n)))) := by
    have := (hasSum_mul_eval hs (1 + (1 - X) * r) hx0.le hx1).summable.hasSum
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X] using this
  have hRsum : HasSum
      (fun n => |C| * ((1 - x) * (1 * (x ^ n * (q.eval (x ^ n) - p.eval (x ^ n))))))
      (|C| * ((1 - x) * ∑' n, 1 * (x ^ n * (q.eval (x ^ n) - p.eval (x ^ n))))) := by
    have := (hasSum_mul_eval summable_one_mul_pow (q - p) hx0.le hx1).summable.hasSum
    simp only [Polynomial.eval_sub] at this
    exact (this.mul_left _).mul_left _
  have hpq' (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) :
      p.eval t ≤ (if 1 / 2 ≤ t then (max t (1 / 2))⁻¹ + (1 - min t (1 / 2))⁻¹ else 0) +
        -(1 - min t (1 / 2))⁻¹ ∧
      (if 1 / 2 ≤ t then (max t (1 / 2))⁻¹ + (1 - min t (1 / 2))⁻¹ else 0) +
        -(1 - min t (1 / 2))⁻¹ ≤ q.eval t := hpq t h
  have hlow := hasSum_le (fun n => by
    have h6 := hpq' _ (ht n)
    have h7 := hardyLittlewood_term (abs_nonneg C) hx0.le hx1 (ha' n)
      (sub_nonneg.2 h6.1) (sub_le_sub_right h6.2 _)
    rw [mul_sub (x ^ n * (1 - x ^ n)), hardyLittlewood_jump] at h7
    linarith : ∀ n, a n * (x ^ n * (1 + (1 - x ^ n) * p.eval (x ^ n))) -
      |C| * ((1 - x) * (1 * (x ^ n * (q.eval (x ^ n) - p.eval (x ^ n))))) ≤
        a n * if 1 / 2 ≤ x ^ n then 1 else 0) ((hsum p).sub hRsum) hS
  have hup := hasSum_le (fun n => by
    have h6 := hpq' _ (ht n)
    have h7 := hardyLittlewood_term (abs_nonneg C) hx0.le hx1 (ha' n)
      (sub_nonneg.2 h6.2) (sub_le_sub_left h6.1 _)
    rw [mul_sub (x ^ n * (1 - x ^ n)), hardyLittlewood_jump] at h7
    linarith : ∀ n, (a n * if 1 / 2 ≤ x ^ n then 1 else 0) ≤
      a n * (x ^ n * (1 + (1 - x ^ n) * q.eval (x ^ n))) +
        |C| * ((1 - x) * (1 * (x ^ n * (q.eval (x ^ n) - p.eval (x ^ n)))))) hS
    ((hsum q).add hRsum)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- *Littlewood's theorem.* Let `a_0, a_1, …` be complex numbers such that `f(x) = ∑ a_n x ^ n`
converges for `0 ≤ x < 1` and `f(x) → s` as `x → 1-`. Let `C` be a constant with `n |a_n| ≤ C` for
all `n ≥ 1`. Then `∑ a_n` converges and its sum is `s`. -/
@[book "cor:taub-littlewood"]
theorem taub_littlewood {a : ℕ → ℂ} {s : ℂ} {C : ℝ} (h : HasAbelSum a s)
    (ha : ∀ n : ℕ, 1 ≤ n → n * ‖a n‖ ≤ C) : Tendsto (partialSum a) atTop (𝓝 s) := by
  have hre (n : ℕ) (x : ℝ) : (a n * (x : ℂ) ^ n).re = (a n).re * x ^ n := by
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  have him (n : ℕ) (x : ℝ) : (a n * (x : ℂ) ^ n).im = (a n).im * x ^ n := by
    rw [← Complex.ofReal_pow, Complex.im_mul_ofReal]
  have h1 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), (a n).re) atTop (𝓝 s.re) := by
    refine taub_hardy_littlewood (C := C) (fun x h0 h1 => ?_) ?_ fun n hn => ?_
    · simpa only [hre] using (Complex.hasSum_re (h.1 x h0 h1).hasSum).summable
    · refine ((Complex.continuous_re.tendsto s).comp h.2).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      have h2 := Complex.hasSum_re (h.1 x hx.1.le hx.2).hasSum
      simp only [hre] at h2
      exact h2.tsum_eq.symm
    · have h2 := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (a n)) n.cast_nonneg (α := ℝ)
      have h3 := mul_le_mul_of_nonneg_left (neg_abs_le (a n).re) n.cast_nonneg (α := ℝ)
      linarith [ha n hn]
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), (a n).im) atTop (𝓝 s.im) := by
    refine taub_hardy_littlewood (C := C) (fun x h0 h1 => ?_) ?_ fun n hn => ?_
    · simpa only [him] using (Complex.hasSum_im (h.1 x h0 h1).hasSum).summable
    · refine ((Complex.continuous_im.tendsto s).comp h.2).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      have h2 := Complex.hasSum_im (h.1 x hx.1.le hx.2).hasSum
      simp only [him] at h2
      exact h2.tsum_eq.symm
    · have h2 := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (a n)) n.cast_nonneg (α := ℝ)
      have h3 := mul_le_mul_of_nonneg_left (neg_abs_le (a n).im) n.cast_nonneg (α := ℝ)
      linarith [ha n hn]
  have h3 := ((Complex.continuous_ofReal.tendsto _).comp h1).add
    (((Complex.continuous_ofReal.tendsto _).comp h2).mul_const Complex.I)
  rw [Complex.re_add_im] at h3
  refine h3.congr fun N => ?_
  apply Complex.ext <;> simp [partialSum]

end Math3.N23
