/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.NumberTheory.ZetaValues
import Math3.Core

/-!
# N23 Chapter 2: Euler-Maclaurin summation

The statements of Chapter 2 of N23 Special Functions, Asymptotics and Approximation that have a
Lean form: the Bernoulli polynomials with their rules, their signs and their Fourier series, and
the summation formula of Euler and Maclaurin with the remainder of order `m`.

The Bernoulli numbers are `bernoulli n` of Mathlib, with `B_1 = -1 / 2` as in the book. On real
numbers the Bernoulli polynomial is `bernoulliFun n` of Mathlib. The periodic function
`B̃_n(x) = B_n(x - ⌊x⌋)` is `periodicBernoulli n`.

The other statements of the chapter with a Lean form are in the modules `Ch02Remainder`,
`Ch02Constant`, `Ch02Divergence`, `Ch02Fourier`, `Ch02Zeta`, `Ch02Trapezoid`, `Ch02Stirling`,
`Ch02Binet` and `Ch02GammaSize` of this folder.

Not stated here: the formula of Abel and Plana, and the algorithm for the zeta function. The
handbook gives the reasons.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory
open scoped Real Nat

/-! ## Bernoulli polynomials -/

/-- The *Bernoulli polynomial* `B_n(x)`, `x ∈ ℂ`. It is `Polynomial.bernoulli n` of Mathlib, a
polynomial with rational coefficients, at the point `x`. The numbers `B_n(x) / n!` are the
coefficients of the power series `t e ^ (x t) / (e ^ t - 1)`: this is
`bernoulliPoly_generating`, and `bernoulliPoly_unique` shows that it fixes the numbers. -/
@[book "def:eums-bernoulli-polynomial"]
noncomputable def bernoulliPoly (n : ℕ) (x : ℂ) : ℂ :=
  Polynomial.aeval x (Polynomial.bernoulli n)

/-- The generating function, as an identity of power series in `t`:
`(∑ B_n(x) / n! t ^ n) (e ^ t - 1) = t e ^ (x t)`. -/
theorem bernoulliPoly_generating (x : ℂ) :
    (PowerSeries.mk fun n => bernoulliPoly n x / n !) * (PowerSeries.exp ℂ - 1) =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
  rw [← Polynomial.bernoulli_generating_function x]
  congr 2
  ext n
  change bernoulliPoly n x / n ! = Polynomial.aeval x ((1 / n ! : ℚ) • Polynomial.bernoulli n)
  rw [bernoulliPoly, map_smul, Algebra.smul_def, eq_ratCast]
  push_cast
  ring

/-- The generating function fixes the numbers `B_n(x)`. -/
theorem bernoulliPoly_unique (x : ℂ) (b : ℕ → ℂ)
    (hb : (PowerSeries.mk fun n => b n / n !) * (PowerSeries.exp ℂ - 1) =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℂ)) (n : ℕ) :
    b n = bernoulliPoly n x := by
  have h0 : PowerSeries.exp ℂ - 1 ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.coeff 1) h
    simp [PowerSeries.coeff_one, PowerSeries.coeff_exp] at this
  have h1 := mul_right_cancel₀ h0 (hb.trans (bernoulliPoly_generating x).symm)
  have h2 := congrArg (PowerSeries.coeff n) h1
  simp only [PowerSeries.coeff_mk] at h2
  have h3 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  exact (div_left_inj₀ h3).1 h2

/-- On real numbers the Bernoulli polynomial is `bernoulliFun` of Mathlib. -/
theorem bernoulliPoly_ofReal (n : ℕ) (x : ℝ) : bernoulliPoly n x = bernoulliFun n x := by
  rw [bernoulliPoly, bernoulliFun, Polynomial.eval_map_algebraMap, ← Complex.coe_algebraMap,
    Polynomial.aeval_algebraMap_apply]

/-- *Rules for the Bernoulli polynomials.* For all `x ∈ ℂ`:
1. `B_n' = n B_{n - 1}` for `n ≥ 1`;
2. `B_n(x + 1) - B_n(x) = n x ^ (n - 1)` for `n ≥ 1`;
3. `B_n(1 - x) = (-1) ^ n B_n(x)` for `n ≥ 0`;
4. `∫_0^1 B_n(u) du = 0` for `n ≥ 1`;
5. `B_n(1) = B_n` for `n ≠ 1`, and `B_1(1) = 1 / 2 = -B_1`. -/
@[book "prop:eums-bernoulli-rules"]
theorem eums_bernoulli_rules :
    (∀ n : ℕ, 1 ≤ n → ∀ x : ℂ,
      HasDerivAt (bernoulliPoly n) (n * bernoulliPoly (n - 1) x) x) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x : ℂ,
      bernoulliPoly n (x + 1) - bernoulliPoly n x = n * x ^ (n - 1)) ∧
    (∀ (n : ℕ) (x : ℂ), bernoulliPoly n (1 - x) = (-1) ^ n * bernoulliPoly n x) ∧
    (∀ n : ℕ, 1 ≤ n → ∫ u in (0 : ℝ)..1, bernoulliPoly n u = 0) ∧
    (∀ n : ℕ, n ≠ 1 → bernoulliPoly n 1 = bernoulli n) ∧
    bernoulliPoly 1 1 = 1 / 2 ∧ (1 / 2 : ℂ) = -bernoulli 1 := by
  refine ⟨fun n _ x => ?_, fun n _ x => ?_, fun n x => ?_, fun n hn => ?_, fun n hn => ?_, ?_, ?_⟩
  · have h := (Polynomial.bernoulli n).hasDerivAt_aeval x
    rw [Polynomial.derivative_bernoulli] at h
    exact h.congr_deriv (by simp [bernoulliPoly])
  · have h := congrArg (Polynomial.aeval x) (Polynomial.bernoulli_comp_one_add_X n)
    simp only [Polynomial.aeval_comp, map_add, map_one, Polynomial.aeval_X, map_nsmul,
      map_pow] at h
    rw [bernoulliPoly, bernoulliPoly, add_comm x, h, nsmul_eq_mul]
    ring
  · have h := congrArg (Polynomial.aeval x) (Polynomial.bernoulli_comp_one_sub_X n)
    simpa [Polynomial.aeval_comp, bernoulliPoly] using h
  · simp only [bernoulliPoly_ofReal]
    rw [intervalIntegral.integral_ofReal, integral_bernoulliFun_eq_zero (by lia),
      Complex.ofReal_zero]
  · have h := bernoulliPoly_ofReal n 1
    rw [bernoulliFun_endpoints_eq_of_ne_one hn, bernoulliFun_eval_zero] at h
    simpa using h
  · have h := bernoulliPoly_ofReal 1 1
    rw [bernoulliFun_one] at h
    norm_num at h ⊢
    exact h
  · rw [bernoulli_one]
    norm_num

/-! ## The signs -/

/-- One step of the proof of `eums_sign`: the sign of `B_{2 m - 1}` on `(0, 1 / 2)` gives the sign
of `B_{2 m} - B_{2 m}(0)` on `(0, 1)`. -/
theorem bernoulli_even_sign {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ x : ℝ, 0 < x → x < 1 / 2 → 0 < (-1) ^ m * bernoulliFun (2 * m - 1) x)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 < (-1) ^ m * (bernoulliFun (2 * m) x - bernoulli (2 * m)) := by
  have hmono : StrictMonoOn (fun y => (-1 : ℝ) ^ m * bernoulliFun (2 * m) y) (Icc 0 (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuous_bernoulliFun (2 * m)).const_mul _).continuousOn fun y hy => ?_
    rw [interior_Icc] at hy
    rw [((hasDerivAt_bernoulliFun (2 * m) y).const_mul _).deriv]
    have h1 := h y hy.1 hy.2
    have h2 : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast (by lia : 0 < 2 * m)
    calc (0 : ℝ) < (2 * m : ℕ) * ((-1) ^ m * bernoulliFun (2 * m - 1) y) := mul_pos h2 h1
      _ = _ := by ring
  have half {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1 / 2) :
      0 < (-1) ^ m * (bernoulliFun (2 * m) y - bernoulli (2 * m)) := by
    have h1 := hmono (left_mem_Icc.2 (by norm_num)) ⟨hy.le, hy1⟩ hy
    simp only [bernoulliFun_eval_zero] at h1
    linarith
  rcases le_total x (1 / 2) with hxh | hxh
  · exact half hx hxh
  · have h1 := half (y := 1 - x) (by linarith) (by linarith)
    rwa [bernoulliFun_eval_one_sub, Even.neg_one_pow (even_two_mul m), one_mul] at h1

/-- The sign of `B_{2 m - 1}` on `(0, 1 / 2)`, by induction on `m`. -/
theorem bernoulli_odd_sign {m : ℕ} (hm : 1 ≤ m) :
    ∀ x : ℝ, 0 < x → x < 1 / 2 → 0 < (-1) ^ m * bernoulliFun (2 * m - 1) x := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro x _ hx1
    simp only [pow_one, mul_one, Nat.add_one_sub_one, bernoulliFun_one]
    linarith
  | succ m hm ih =>
    intro x hx hx1
    have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by lia
    rw [e1]
    set g : ℝ → ℝ := fun y => (-1) ^ (m + 1) * bernoulliFun (2 * m + 1) y with hg
    have d1 (y : ℝ) : HasDerivAt g
        ((-1) ^ (m + 1) * ((2 * m + 1 : ℕ) * bernoulliFun (2 * m) y)) y :=
      (hasDerivAt_bernoulliFun (2 * m + 1) y).const_mul _
    have d2 (y : ℝ) : HasDerivAt (deriv g)
        ((-1) ^ (m + 1) * ((2 * m + 1 : ℕ) * ((2 * m : ℕ) * bernoulliFun (2 * m - 1) y))) y := by
      have : deriv g = fun y => (-1) ^ (m + 1) * ((2 * m + 1 : ℕ) * bernoulliFun (2 * m) y) :=
        funext fun y => (d1 y).deriv
      rw [this]
      exact ((hasDerivAt_bernoulliFun (2 * m) y).const_mul _).const_mul _
    have hconc : StrictConcaveOn ℝ (Icc 0 (1 / 2)) g := by
      refine strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
        ((continuous_bernoulliFun (2 * m + 1)).const_mul _).continuousOn fun y hy => ?_
      rw [interior_Icc] at hy
      have h3 : deriv^[2] g y = deriv (deriv g) y := rfl
      rw [h3, (d2 y).deriv]
      have h1 := ih y hy.1 hy.2
      have h2 : (0 : ℝ) < (2 * m + 1 : ℕ) * (2 * m : ℕ) := by
        exact_mod_cast (by positivity : 0 < (2 * m + 1) * (2 * m))
      calc _ = -((2 * m + 1 : ℕ) * (2 * m : ℕ) * ((-1) ^ m * bernoulliFun (2 * m - 1) y)) := by
            rw [pow_succ]
            ring
        _ < 0 := neg_neg_of_pos (mul_pos h2 h1)
    have g0 : g 0 = 0 := by
      have h1 : bernoulli (2 * m + 1) = 0 :=
        bernoulli_eq_zero_of_odd (odd_two_mul_add_one m) (by lia)
      simp only [hg, bernoulliFun_eval_zero, h1, Rat.cast_zero, mul_zero]
    have g1 : g (1 / 2) = 0 := by
      simp only [hg, one_div, bernoulliFun_eval_half_eq_zero, mul_zero]
    have hmem : x ∈ openSegment ℝ (0 : ℝ) (1 / 2) := by
      rw [openSegment_eq_Ioo (by norm_num)]
      exact ⟨hx, hx1⟩
    have h4 := hconc.lt_on_openSegment (left_mem_Icc.2 (by norm_num))
      (right_mem_Icc.2 (by norm_num)) (by norm_num) hmem
    rwa [g0, g1, min_self] at h4

/-- *The sign of a Bernoulli polynomial.* For each integer `m ≥ 1`:
1. `(-1) ^ m B_{2 m - 1}(x) > 0` for `0 < x < 1 / 2`;
2. `(-1) ^ m (B_{2 m}(x) - B_{2 m}) > 0` for `0 < x < 1`, and the difference is `0` for `x = 0` and
   `x = 1`;
3. `(-1) ^ (m + 1) B_{2 m} > 0`. -/
@[book "lem:eums-sign"]
theorem eums_sign {m : ℕ} (hm : 1 ≤ m) :
    (∀ x : ℝ, 0 < x → x < 1 / 2 → 0 < (-1) ^ m * bernoulliFun (2 * m - 1) x) ∧
    (∀ x : ℝ, 0 < x → x < 1 → 0 < (-1) ^ m * (bernoulliFun (2 * m) x - bernoulli (2 * m))) ∧
    bernoulliFun (2 * m) 0 - bernoulli (2 * m) = 0 ∧
    bernoulliFun (2 * m) 1 - bernoulli (2 * m) = 0 ∧
    0 < (-1 : ℝ) ^ (m + 1) * bernoulli (2 * m) := by
  have h2 := fun x hx hx1 => bernoulli_even_sign hm (bernoulli_odd_sign hm) (x := x) hx hx1
  refine ⟨bernoulli_odd_sign hm, h2, ?_, ?_, ?_⟩
  · rw [bernoulliFun_eval_zero, sub_self]
  · rw [bernoulliFun_endpoints_eq_of_ne_one (by lia), bernoulliFun_eval_zero, sub_self]
  · have hc : Continuous fun x : ℝ =>
        (-1 : ℝ) ^ m * (bernoulliFun (2 * m) x - bernoulli (2 * m)) :=
      ((continuous_bernoulliFun (2 * m)).sub continuous_const).const_mul _
    have h3 : 0 < ∫ x in (0 : ℝ)..1,
        (-1 : ℝ) ^ m * (bernoulliFun (2 * m) x - bernoulli (2 * m)) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
        (fun x hx => h2 x hx.1 hx.2) one_pos
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (intervalIntegrable_bernoulliFun _ _ _) intervalIntegrable_const,
      integral_bernoulliFun_eq_zero (by lia), intervalIntegral.integral_const] at h3
    rw [pow_succ]
    simpa using h3

/-! ## The Fourier series -/

/-- The periodic Bernoulli function `B̃_n(x) = B_n(x - ⌊x⌋)`, `x ∈ ℝ`. -/
noncomputable def periodicBernoulli (n : ℕ) (x : ℝ) : ℝ := bernoulliFun n (Int.fract x)

/-- *Fourier series of the periodic Bernoulli functions.* For `n ≥ 2` and all `x ∈ ℝ`,
`B̃_n(x) = -n! / (2 π i) ^ n ∑_{k ≠ 0} e ^ (2 π i k x) / k ^ n`. The term for `k = 0` in the sum
over `ℤ` is `0` in Lean, as `1 / 0 = 0`. The absolute values of the terms do not depend on `x` and
have a finite sum, so the convergence is absolute and uniform on `ℝ`.

Partial: This is the case `n ≥ 2`. The case `n = 1`, with the symmetric partial sums, is left out
here, it is `eums_fourier_one`. -/
@[book "prop:eums-fourier"]
theorem eums_fourier {n : ℕ} (hn : 2 ≤ n) :
    (Summable fun k : ℤ => ‖(1 : ℂ) / (k : ℂ) ^ n‖) ∧
    (∀ (k : ℤ) (x : ℝ), ‖(1 : ℂ) / (k : ℂ) ^ n * Complex.exp (2 * π * Complex.I * k * x)‖ =
      ‖(1 : ℂ) / (k : ℂ) ^ n‖) ∧
    ∀ x : ℝ, HasSum (fun k : ℤ => -(n ! : ℂ) / (2 * π * Complex.I) ^ n *
      (1 / (k : ℂ) ^ n * Complex.exp (2 * π * Complex.I * k * x))) (periodicBernoulli n x) := by
  refine ⟨?_, fun k x => ?_, fun x => ?_⟩
  · have h := (Real.summable_one_div_int_pow (p := n)).2 (by lia)
    refine h.abs.congr fun k => ?_
    rw [norm_div, norm_pow, Complex.norm_intCast, norm_one, abs_div, abs_pow, abs_one]
  · have h : 2 * π * Complex.I * k * x = ((2 * π * k * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, h, Complex.norm_exp_ofReal_mul_I, mul_one]
  · have h := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun hn
      (x := Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hpi : (2 * π * Complex.I : ℂ) ^ n ≠ 0 := pow_ne_zero _ Complex.two_pi_I_ne_zero
    have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    convert h.mul_left (-(n ! : ℂ) / (2 * π * Complex.I) ^ n) using 1
    · ext k
      congr 2
      rw [fourier_coe_apply, Complex.ofReal_one, div_one]
      have h1 : 2 * π * Complex.I * k * x =
          2 * π * Complex.I * k * (Int.fract x : ℝ) + (k * ⌊x⌋ : ℤ) * (2 * π * Complex.I) := by
        have h2 : (x : ℂ) = (Int.fract x : ℝ) + (⌊x⌋ : ℂ) := by
          exact_mod_cast (Int.fract_add_floor x).symm
        conv_lhs => rw [h2]
        push_cast
        ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rw [periodicBernoulli]
      field_simp

/-! ## The formula of Euler and Maclaurin -/

/-- The periodic Bernoulli function on the interval `[k, k + 1)`. -/
theorem periodicBernoulli_of_mem_Ico (n : ℕ) (k : ℤ) {x : ℝ} (hx : x ∈ Ico (k : ℝ) (k + 1)) :
    periodicBernoulli n x = bernoulliFun n (x - k) := by
  have h : ⌊x⌋ = k := Int.floor_eq_iff.2 hx
  rw [periodicBernoulli, ← Int.self_sub_floor, h]

/-- On the interval `[k, k + 1]` the periodic function can be replaced by the polynomial under the
integral. -/
theorem integral_periodicBernoulli_mul (n : ℕ) (k : ℤ) (g : ℝ → ℂ) :
    ∫ x in (k : ℝ)..(k + 1 : ℤ), (periodicBernoulli n x : ℂ) * g x =
      ∫ x in (k : ℝ)..(k + 1 : ℤ), (bernoulliFun n (x - k) : ℂ) * g x := by
  have hk : (k : ℝ) ≤ (k + 1 : ℤ) := by push_cast; linarith
  rw [intervalIntegral.integral_of_le hk, intervalIntegral.integral_of_le hk,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [periodicBernoulli_of_mem_Ico n k ⟨hx.1.le, by simpa using hx.2⟩]

/-- The product of the periodic function and a continuous function is integrable on
`[k, k + 1]`. -/
theorem intervalIntegrable_periodicBernoulli_mul (n : ℕ) (k : ℤ) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc (k : ℝ) (k + 1 : ℤ))) :
    IntervalIntegrable (fun x => (periodicBernoulli n x : ℂ) * g x) volume k (k + 1 : ℤ) := by
  have hk : (k : ℝ) ≤ (k + 1 : ℤ) := by push_cast; linarith
  have h1 : IntervalIntegrable (fun x => (bernoulliFun n (x - k) : ℂ) * g x) volume
      k (k + 1 : ℤ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hk]
    refine ContinuousOn.mul (Continuous.continuousOn ?_) hg
    exact Complex.continuous_ofReal.comp
      ((continuous_bernoulliFun n).comp (continuous_id.sub continuous_const))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hk] at h1 ⊢
  refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioo
  simp only
  rw [periodicBernoulli_of_mem_Ico n k ⟨hx.1.le, by simpa using hx.2⟩]

/-- The formula on one interval `[k, k + 1]`, for a chain `F 0, F 1, …, F m` of functions where
each is the derivative of the one before. -/
theorem euler_maclaurin_unit (F : ℕ → ℝ → ℂ) (k : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (hc : ∀ j ≤ m, ContinuousOn (F j) (Icc (k : ℝ) (k + 1 : ℤ)))
    (hd : ∀ j < m, ∀ x ∈ Ioo (k : ℝ) (k + 1 : ℤ), HasDerivAt (F j) (F (j + 1) x) x) :
    F 0 (k + 1 : ℤ) = (∫ x in (k : ℝ)..(k + 1 : ℤ), F 0 x) +
      ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * (bernoulli j : ℂ) / j ! *
        (F (j - 1) (k + 1 : ℤ) - F (j - 1) k) +
      (-1) ^ (m + 1) / m ! *
        ∫ x in (k : ℝ)..(k + 1 : ℤ), (bernoulliFun m (x - k) : ℂ) * F m x := by
  have hk : (k : ℝ) ≤ (k + 1 : ℤ) := by push_cast; linarith
  have hB (n : ℕ) (x : ℝ) : HasDerivAt (fun y : ℝ => (bernoulliFun n (y - k) : ℂ))
      ((n * bernoulliFun (n - 1) (x - k) : ℝ) : ℂ) x := by
    have h1 := (hasDerivAt_bernoulliFun n (x - k)).comp x ((hasDerivAt_id x).sub_const (k : ℝ))
    rw [mul_one] at h1
    exact h1.ofReal_comp
  have hBc (n : ℕ) : Continuous fun y : ℝ => (bernoulliFun n (y - k) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((continuous_bernoulliFun n).comp (continuous_id.sub continuous_const))
  have hI (j : ℕ) (hj : j ≤ m) : IntervalIntegrable (F j) volume k (k + 1 : ℤ) :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hk]; exact hc j hj)
  -- Integration by parts, one step.
  have step (n : ℕ) (hn : n < m) :
      ∫ x in (k : ℝ)..(k + 1 : ℤ), (bernoulliFun (n + 1) (x - k) : ℂ) * F (n + 1) x =
        bernoulliFun (n + 1) 1 * F n (k + 1 : ℤ) - bernoulliFun (n + 1) 0 * F n k -
          (n + 1 : ℕ) * ∫ x in (k : ℝ)..(k + 1 : ℤ), (bernoulliFun n (x - k) : ℂ) * F n x := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (k : ℝ)) (b := (k + 1 : ℤ))
      (u := fun y : ℝ => (bernoulliFun (n + 1) (y - k) : ℂ))
      (u' := fun y : ℝ => (((n + 1 : ℕ) * bernoulliFun n (y - k) : ℝ) : ℂ))
      (v := F n) (v' := F (n + 1)) (hBc (n + 1)).continuousOn
      (by rw [uIcc_of_le hk]; exact hc n hn.le)
      (fun x _ => hB (n + 1) x)
      (fun x hx => hd n hn x (by rwa [min_eq_left hk, max_eq_right hk] at hx))
      ((by
        have := (hBc n).const_mul ((n + 1 : ℕ) : ℂ)
        refine Continuous.intervalIntegrable ?_ _ _
        simpa using this))
      (hI (n + 1) hn)
    rw [h1]
    have e1 : ((k + 1 : ℤ) : ℝ) - k = 1 := by push_cast; ring
    simp only [e1, sub_self]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    push_cast
    ring
  induction m, hm using Nat.le_induction with
  | base =>
    rw [step 0 one_pos]
    have b1 : bernoulliFun 1 1 = 1 / 2 := by rw [bernoulliFun_one]; norm_num
    have b0 : bernoulliFun 1 0 = -(1 / 2) := by rw [bernoulliFun_one]; norm_num
    have hb : (bernoulli 1 : ℂ) = -(1 / 2) := by rw [bernoulli_one]; norm_num
    simp only [zero_add, b1, b0, bernoulliFun_zero, Finset.Icc_self, Finset.sum_singleton, hb,
      Nat.factorial_one, Nat.sub_self]
    push_cast
    simp only [one_mul]
    ring
  | succ m hm ih =>
    have h0 := ih (fun j hj => hc j (by lia)) (fun j hj => hd j (by lia))
      (fun j hj => hI j (by lia)) (fun n hn => step n (by lia))
    have hs := step m (Nat.lt_succ_self m)
    rw [bernoulliFun_endpoints_eq_of_ne_one (by lia : m + 1 ≠ 1), bernoulliFun_eval_zero] at hs
    have hf : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hf' : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    rw [Finset.sum_Icc_succ_top (by lia), hs, Nat.factorial_succ]
    refine h0.trans ?_
    push_cast at hf ⊢
    field_simp
    ring

/-- The formula on `[a, b]` for a chain of functions. -/
theorem euler_maclaurin_chain (F : ℕ → ℝ → ℂ) {a b : ℤ} (hab : a ≤ b) {m : ℕ} (hm : 1 ≤ m)
    (hc : ∀ j ≤ m, ContinuousOn (F j) (Icc (a : ℝ) b))
    (hd : ∀ j < m, ∀ x ∈ Ioo (a : ℝ) b, HasDerivAt (F j) (F (j + 1) x) x) :
    ∑ k ∈ Finset.Ioc a b, F 0 k = (∫ x in (a : ℝ)..b, F 0 x) +
      ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * (bernoulli j : ℂ) / j ! *
        (F (j - 1) b - F (j - 1) a) +
      (-1) ^ (m + 1) / m ! * ∫ x in (a : ℝ)..b, (periodicBernoulli m x : ℂ) * F m x := by
  suffices h : ∀ c : ℤ, a ≤ c → c ≤ b →
      IntervalIntegrable (fun x => (periodicBernoulli m x : ℂ) * F m x) volume a c ∧
      ∑ k ∈ Finset.Ioc a c, F 0 k = (∫ x in (a : ℝ)..c, F 0 x) +
        ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * (bernoulli j : ℂ) / j ! *
          (F (j - 1) c - F (j - 1) a) +
        (-1) ^ (m + 1) / m ! * ∫ x in (a : ℝ)..c, (periodicBernoulli m x : ℂ) * F m x from
    (h b hab le_rfl).2
  intro c hac
  induction c, hac using Int.leInduction with
  | base => simp
  | succ c hac ih =>
    intro hcb
    obtain ⟨hi, hs⟩ := ih (by lia)
    have ha' : (a : ℝ) ≤ c := by exact_mod_cast hac
    have hb' : ((c + 1 : ℤ) : ℝ) ≤ b := by exact_mod_cast hcb
    have hcc : (c : ℝ) ≤ (c + 1 : ℤ) := by push_cast; linarith
    have hc' (j : ℕ) (hj : j ≤ m) : ContinuousOn (F j) (Icc (c : ℝ) (c + 1 : ℤ)) :=
      (hc j hj).mono (Icc_subset_Icc ha' hb')
    have hu := euler_maclaurin_unit F c hm hc'
      (fun j hj x hx => hd j hj x (Ioo_subset_Ioo ha' hb' hx))
    have hi' := intervalIntegrable_periodicBernoulli_mul m c (hc' m le_rfl)
    refine ⟨hi.trans hi', ?_⟩
    have e1 : Finset.Ioc a (c + 1) = insert (c + 1) (Finset.Ioc a c) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      lia
    have hF1 : IntervalIntegrable (F 0) volume a c := ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ha']
      exact (hc 0 (by lia)).mono (Icc_subset_Icc le_rfl (hcc.trans hb')))
    have hF2 : IntervalIntegrable (F 0) volume c (c + 1 : ℤ) :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hcc]; exact hc' 0 (by lia))
    rw [e1, Finset.sum_insert (by simp), hs, hu,
      ← intervalIntegral.integral_add_adjacent_intervals hi hi',
      ← intervalIntegral.integral_add_adjacent_intervals hF1 hF2, integral_periodicBernoulli_mul]
    have e2 : ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * (bernoulli j : ℂ) / j ! *
          (F (j - 1) (c + 1 : ℤ) - F (j - 1) a) =
        ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * (bernoulli j : ℂ) / j ! *
          (F (j - 1) (c + 1 : ℤ) - F (j - 1) c) +
        ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * (bernoulli j : ℂ) / j ! *
          (F (j - 1) c - F (j - 1) a) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2]
    ring

/-- *Euler-Maclaurin summation.* Let `a < b` be integers, let `m ≥ 1`, and let `f : [a, b] → ℂ`
have `m` continuous derivatives. Then
`∑_{k = a + 1}^b f(k) = ∫_a^b f + ∑_{j = 1}^m (-1) ^ j B_j / j! (f^{(j - 1)}(b) - f^{(j - 1)}(a)) +
(-1) ^ (m + 1) / m! ∫_a^b B̃_m(x) f^{(m)}(x) dx`.
The derivatives on `[a, b]` are one-sided at the ends, as `iteratedDerivWithin`. -/
@[book "thm:eums-euler-maclaurin"]
theorem eums_euler_maclaurin {a b : ℤ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ m f (Icc (a : ℝ) b)) :
    ∑ k ∈ Finset.Ioc a b, f k = (∫ x in (a : ℝ)..b, f x) +
      ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * (bernoulli j : ℂ) / j ! *
        (iteratedDerivWithin (j - 1) f (Icc (a : ℝ) b) b -
          iteratedDerivWithin (j - 1) f (Icc (a : ℝ) b) a) +
      (-1) ^ (m + 1) / m ! * ∫ x in (a : ℝ)..b,
        (periodicBernoulli m x : ℂ) * iteratedDerivWithin m f (Icc (a : ℝ) b) x := by
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hu := uniqueDiffOn_Icc hab'
  have h := euler_maclaurin_chain (fun j => iteratedDerivWithin j f (Icc (a : ℝ) b)) hab.le hm
    (fun j hj => hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) hu)
    (fun j hj x hx => by
      have h1 := hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) hu x
        (Ioo_subset_Icc_self hx)
      have h2 := h1.hasDerivWithinAt
      rw [← iteratedDerivWithin_succ] at h2
      exact h2.hasDerivAt (Icc_mem_nhds hx.1 hx.2))
  simpa only [iteratedDerivWithin_zero] using h

end Math3.N23
