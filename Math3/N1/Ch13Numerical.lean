/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.EMetricSpace.Lipschitz
import Math3.N1.Ch03Completeness
import Math3.N1.Ch06Intervals

/-!
# N1 Chapter 13: Numerical methods

This module states and proves the results of Chapter 13 of the volume N1.

* Floating point numbers of `float64` as a set of reals, and the relative bound on the error of
  rounding to a nearest one.
* Bisection, its rate, and its result when the signs come from a computed function. The order
  of convergence of a sequence.
* Contractions, the contraction mapping theorem on a closed set of reals with its a priori and
  a posteriori bounds, the bound from the derivative, and attracting fixed points.
* Newton's method, its quadratic convergence, its convergence for a convex increasing function,
  and the stopping rule from the last step.
* The trapezoidal rule and Simpson's rule with their error bounds, the exact error on one
  panel, and the leading term of the trapezoidal error.
* The algorithms of the chapter as Lean functions: fixed point iteration, Newton's method with
  a tolerance, the trapezoidal rule and Simpson's rule as loops, and Romberg's table.

A derivative is given as a function with Mathlib's `HasDerivWithinAt` on the closed interval
(one-sided at the end points), or as Mathlib's `deriv` on an open set. An integral is Mathlib's
interval integral `∫ x in a..b, f x`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Set Filter Topology

/-! ### Floating point numbers -/

/-- Floating point number: a floating point number of `float64` is `0` or a number
`x = ± m · 2^e` with integers `m` and `e`, where `2^52 ≤ m < 2^53` and `-1074 ≤ e ≤ 971`. The
integer `m` has 53 binary digits; they are the significant digits of `x`. -/
@[book "def:num-float"]
def NumIsFloat (x : ℝ) : Prop :=
  x = 0 ∨ ∃ m e : ℤ, 2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971 ∧
    (x = m * (2 : ℝ) ^ e ∨ x = -(m * (2 : ℝ) ^ e))

theorem numIsFloat_neg {x : ℝ} (hx : NumIsFloat x) : NumIsFloat (-x) := by
  rcases hx with rfl | ⟨m, e, h1, h2, h3, h4, h | h⟩
  · exact Or.inl neg_zero
  · exact Or.inr ⟨m, e, h1, h2, h3, h4, Or.inr (by rw [h])⟩
  · exact Or.inr ⟨m, e, h1, h2, h3, h4, Or.inl (by rw [h, neg_neg])⟩

/-- A positive real in the range of `float64` has a floating point number within `2⁻⁵³ x`. -/
theorem num_exists_float_near_of_pos {x : ℝ} (hx0 : 0 < x) (hx1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ x)
    (hx2 : x ≤ (2 ^ 53 - 1) * (2 : ℝ) ^ (971 : ℤ)) :
    ∃ z, NumIsFloat z ∧ |z - x| ≤ (2 : ℝ) ^ (-53 : ℤ) * x := by
  set E : ℤ := Int.log 2 x with hE
  have hlo : (2 : ℝ) ^ E ≤ x := by
    have := Int.zpow_log_le_self (b := 2) (by norm_num) hx0
    simpa using this
  have hhi : x < (2 : ℝ) ^ (E + 1) := by
    have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) x
    simpa using this
  have hE1 : -1022 ≤ E := by
    by_contra h
    push Not at h
    have : (2 : ℝ) ^ (E + 1) ≤ (2 : ℝ) ^ (-1022 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hE2 : E ≤ 1023 := by
    generalize hN : (971 : ℤ) = N at hx2
    have h3 : (0 : ℝ) < (2 : ℝ) ^ N := zpow_pos two_pos _
    have h2 : (2 : ℝ) ^ E < (2 : ℝ) ^ (((53 : ℕ) : ℤ) + N) := by
      rw [zpow_add₀ two_ne_zero, zpow_natCast]
      linarith
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
    omega
  set s : ℝ := (2 : ℝ) ^ (E - 52) with hs
  have hs0 : 0 < s := zpow_pos two_pos _
  have hsE : (2 : ℝ) ^ E = s * 2 ^ 52 := by
    rw [hs, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    norm_num
  have hsE1 : (2 : ℝ) ^ (E + 1) = s * 2 ^ 53 := by
    rw [hs, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 1
    push_cast
    ring
  have hhalf : s / 2 ≤ (2 : ℝ) ^ (-53 : ℤ) * x := by
    have : s / 2 = (2 : ℝ) ^ (-53 : ℤ) * 2 ^ E := by
      rw [hs, ← zpow_add₀ two_ne_zero, show (-53 : ℤ) + E = E - 52 + -1 by ring,
        zpow_add₀ two_ne_zero, zpow_neg_one, div_eq_mul_inv]
    rw [this]
    exact mul_le_mul_of_nonneg_left hlo (zpow_nonneg (by norm_num) _)
  set k : ℤ := ⌊x / s⌋ with hk
  have hk1 : k * s ≤ x := by
    have := Int.floor_le (x / s)
    rw [← hk] at this
    rwa [le_div_iff₀ hs0] at this
  have hk2 : x < (k + 1) * s := by
    have := Int.lt_floor_add_one (x / s)
    rw [← hk] at this
    rwa [div_lt_iff₀ hs0] at this
  have hk3 : (2 : ℤ) ^ 52 ≤ k := by
    rw [hk, Int.le_floor, le_div_iff₀ hs0]
    push_cast
    linarith
  have hk4 : k < (2 : ℤ) ^ 53 := by
    rw [hk, Int.floor_lt, div_lt_iff₀ hs0]
    push_cast
    linarith
  have hfl : ∀ m : ℤ, 2 ^ 52 ≤ m → m < 2 ^ 53 → NumIsFloat (m * s) := fun m h1 h2 =>
    Or.inr ⟨m, E - 52, h1, h2, by omega, by omega, Or.inl rfl⟩
  by_cases hcase : x - k * s ≤ s / 2
  · refine ⟨k * s, hfl k hk3 hk4, ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hcase.trans hhalf
  · push Not at hcase
    have hdist : |(k + 1) * s - x| ≤ (2 : ℝ) ^ (-53 : ℤ) * x := by
      rw [abs_of_nonneg (by linarith)]
      exact le_trans (by linarith) hhalf
    by_cases hk5 : k + 1 < (2 : ℤ) ^ 53
    · refine ⟨(k + 1) * s, ?_, hdist⟩
      have := hfl (k + 1) (by omega) hk5
      push_cast at this
      exact this
    · have hk6 : k + 1 = 2 ^ 53 := by omega
      have hE3 : E ≤ 1022 := by
        by_contra h
        have hE4 : E = 1023 := by omega
        have hs1 : s = (2 : ℝ) ^ (971 : ℤ) := by rw [hs, hE4]; norm_num
        have hk7 : (k : ℝ) = 2 ^ 53 - 1 := by
          have : (k : ℝ) + 1 = 2 ^ 53 := by exact_mod_cast hk6
          linarith
        rw [hk7] at hcase
        rw [← hs1] at hx2
        linarith
      refine ⟨(k + 1) * s, Or.inr ⟨2 ^ 52, E - 51, le_rfl, by norm_num, by omega, by omega,
        Or.inl ?_⟩, hdist⟩
      have hk7 : (k : ℝ) + 1 = 2 ^ 53 := by exact_mod_cast hk6
      rw [hk7, hs, show E - 51 = (E - 52) + 1 by ring, zpow_add₀ two_ne_zero]
      push_cast
      ring

/-- The rounding error is relative: let `u = 2⁻⁵³`. For each real `x` with
`2⁻¹⁰²² ≤ |x| ≤ (2⁵³ - 1) · 2⁹⁷¹` there is a `δ` with `|δ| ≤ u` and `fl(x) = x (1 + δ)`.

In Lean: `fl(x)` is any floating point number `y` nearest to `x`; the rule for ties plays no
role in the bound. -/
@[book "prop:num-rounding"]
theorem num_rounding {x y : ℝ} (hx1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|)
    (hx2 : |x| ≤ (2 ^ 53 - 1) * (2 : ℝ) ^ (971 : ℤ)) (_hy : NumIsFloat y)
    (hnear : ∀ z, NumIsFloat z → |y - x| ≤ |z - x|) :
    ∃ δ, |δ| ≤ (2 : ℝ) ^ (-53 : ℤ) ∧ y = x * (1 + δ) := by
  have hx0 : 0 < |x| := lt_of_lt_of_le (zpow_pos two_pos _) hx1
  have hx : x ≠ 0 := abs_pos.mp hx0
  have hz : ∃ z, NumIsFloat z ∧ |z - x| ≤ (2 : ℝ) ^ (-53 : ℤ) * |x| := by
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [abs_of_neg hneg] at hx1 hx2 ⊢
      obtain ⟨z, hz, hzx⟩ := num_exists_float_near_of_pos (by linarith) hx1 hx2
      refine ⟨-z, numIsFloat_neg hz, ?_⟩
      rwa [show -z - x = -(z - -x) by ring, abs_neg]
    · rw [abs_of_pos hpos] at hx1 hx2 ⊢
      exact num_exists_float_near_of_pos hpos hx1 hx2
  obtain ⟨z, hz, hzx⟩ := hz
  have hyx := (hnear z hz).trans hzx
  refine ⟨(y - x) / x, ?_, by field_simp; ring⟩
  rw [abs_div, div_le_iff₀ hx0]
  exact hyx


/-! ### Bisection and the order of convergence -/

/-- The intervals of bisection (Chapter 6): start from `[a, b]`; from `[aₙ, bₙ]` with midpoint
`m`, take `[m, bₙ]` if `F(m) < 0` and `[aₙ, m]` otherwise. The signs come from `F`. -/
noncomputable def numBisect (F : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 =>
    if F (((numBisect F a b n).1 + (numBisect F a b n).2) / 2) < 0 then
      (((numBisect F a b n).1 + (numBisect F a b n).2) / 2, (numBisect F a b n).2)
    else ((numBisect F a b n).1, ((numBisect F a b n).1 + (numBisect F a b n).2) / 2)

/-- The midpoint of the interval of bisection after `n` halvings. -/
noncomputable def numBisectMid (F : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ((numBisect F a b n).1 + (numBisect F a b n).2) / 2

theorem numBisect_succ (F : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    numBisect F a b (n + 1) = if F (numBisectMid F a b n) < 0 then
      (numBisectMid F a b n, (numBisect F a b n).2)
    else ((numBisect F a b n).1, numBisectMid F a b n) :=
  rfl

/-- One step of bisection keeps the new interval inside the old one. -/
theorem numBisect_step_le (F : ℝ → ℝ) (a b : ℝ) (n : ℕ)
    (h : (numBisect F a b n).1 ≤ (numBisect F a b n).2) :
    (numBisect F a b n).1 ≤ (numBisect F a b (n + 1)).1 ∧
      (numBisect F a b (n + 1)).2 ≤ (numBisect F a b n).2 := by
  rw [numBisect_succ F a b n, numBisectMid]
  split_ifs
  · dsimp only
    constructor <;> linarith
  · dsimp only
    constructor <;> linarith

/-- The loop of bisection keeps `F(aₙ) < 0 ≤ F(bₙ)`, and the length halves in each step. -/
theorem numBisect_spec {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : F a < 0) (hb : 0 ≤ F b)
    (n : ℕ) :
    a ≤ (numBisect F a b n).1 ∧ (numBisect F a b n).2 ≤ b ∧
      (numBisect F a b n).2 - (numBisect F a b n).1 = (b - a) / 2 ^ n ∧
      F (numBisect F a b n).1 < 0 ∧ 0 ≤ F (numBisect F a b n).2 ∧
      (numBisect F a b n).1 ≤ (numBisect F a b (n + 1)).1 ∧
      (numBisect F a b (n + 1)).2 ≤ (numBisect F a b n).2 := by
  induction n with
  | zero =>
    exact ⟨le_rfl, le_rfl, by simp [numBisect], ha, hb, numBisect_step_le F a b 0 hab⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := ih
    have hlen : 0 ≤ (b - a) / 2 ^ n := div_nonneg (by linarith) (by positivity)
    have hn2 : (b - a) / 2 ^ (n + 1) = (b - a) / 2 ^ n / 2 := by rw [pow_succ]; ring
    have key : a ≤ (numBisect F a b (n + 1)).1 ∧ (numBisect F a b (n + 1)).2 ≤ b ∧
        (numBisect F a b (n + 1)).2 - (numBisect F a b (n + 1)).1 = (b - a) / 2 ^ (n + 1) ∧
        F (numBisect F a b (n + 1)).1 < 0 ∧ 0 ≤ F (numBisect F a b (n + 1)).2 := by
      rw [numBisect_succ F a b n, numBisectMid]
      split_ifs with hm
      · dsimp only
        exact ⟨by linarith, h2, by rw [hn2]; linarith, hm, h5⟩
      · dsimp only
        exact ⟨h1, by linarith, by rw [hn2]; linarith, h4, not_lt.mp hm⟩
    obtain ⟨k1, k2, k3, k4, k5⟩ := key
    have hlen' : 0 ≤ (b - a) / 2 ^ (n + 1) := div_nonneg (by linarith) (by positivity)
    exact ⟨k1, k2, k3, k4, k5, numBisect_step_le F a b (n + 1) (by linarith)⟩

/-- Bisection has a common point of its intervals: under the hypotheses of `numBisect_spec`
there is a `p` in every interval `[aₙ, bₙ]`, and `aₙ → p`, `bₙ → p`. -/
theorem numBisect_limit {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : F a < 0) (hb : 0 ≤ F b) :
    ∃ p, (∀ n, (numBisect F a b n).1 ≤ p ∧ p ≤ (numBisect F a b n).2) ∧
      Tendsto (fun n => (numBisect F a b n).1) atTop (𝓝 p) ∧
      Tendsto (fun n => (numBisect F a b n).2) atTop (𝓝 p) := by
  have hs := numBisect_spec hab ha hb
  set A := fun n => (numBisect F a b n).1 with hA
  set B := fun n => (numBisect F a b n).2 with hB
  have hAm : Monotone A := monotone_nat_of_le_succ fun n => (hs n).2.2.2.2.2.1
  have hBm : Antitone B := antitone_nat_of_succ_le fun n => (hs n).2.2.2.2.2.2
  have hAB : ∀ n m, A n ≤ B m := fun n m => by
    have h := (hs (max n m)).2.2.1
    have : 0 ≤ (b - a) / 2 ^ (max n m) := div_nonneg (by linarith) (by positivity)
    calc A n ≤ A (max n m) := hAm (le_max_left _ _)
      _ ≤ B (max n m) := by linarith
      _ ≤ B m := hBm (le_max_right _ _)
  have hbdd : BddAbove (range A) := ⟨B 0, by rintro _ ⟨n, rfl⟩; exact hAB n 0⟩
  set p := ⨆ n, A n
  have hAp : Tendsto A atTop (𝓝 p) := tendsto_atTop_ciSup hAm hbdd
  have hmem : ∀ n, A n ≤ p ∧ p ≤ B n := fun n =>
    ⟨le_ciSup hbdd n, ciSup_le fun k => hAB k n⟩
  refine ⟨p, hmem, hAp, ?_⟩
  have hlen : Tendsto (fun n : ℕ => (b - a) / 2 ^ n) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv, ← inv_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).const_mul (b - a)
  have := hAp.add hlen
  rw [add_zero] at this
  refine this.congr fun n => ?_
  have := (hs n).2.2.1
  simp only [hA, hB] at this ⊢
  linarith

/-- The rate of bisection: let `f` be continuous on `[a, b]` with `f(a) < 0 < f(b)`, and let
`mₙ` be the midpoint of the interval `[aₙ, bₙ]` that bisection has after `n` halvings, with
`[a₀, b₀] = [a, b]`. Then there is a root `p` of `f` in `[a, b]` with
`|mₙ - p| ≤ (b - a) / 2ⁿ⁺¹` for all `n ≥ 0`.

In Lean: `a ≤ b`, and the intervals are `numBisect f a b n`. -/
@[book "prop:bisection-rate"]
theorem num_bisection_rate {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a < 0) (hb : 0 < f b) :
    ∃ p ∈ Icc a b, f p = 0 ∧ ∀ n, |numBisectMid f a b n - p| ≤ (b - a) / 2 ^ (n + 1) := by
  have hs := numBisect_spec hab ha hb.le
  obtain ⟨p, hmem, hA, hB⟩ := numBisect_limit hab ha hb.le
  have hp : p ∈ Icc a b := ⟨(hs 0).1.trans (hmem 0).1, (hmem 0).2.trans (hs 0).2.1⟩
  have hin : ∀ n, (numBisect f a b n).1 ∈ Icc a b ∧ (numBisect f a b n).2 ∈ Icc a b := fun n =>
    ⟨⟨(hs n).1, (hmem n).1.trans ((hmem n).2.trans (hs n).2.1)⟩,
      ⟨(hs n).1.trans ((hmem n).1.trans (hmem n).2), (hs n).2.1⟩⟩
  have hc := (hf p hp).tendsto
  have hfA : Tendsto (fun n => f (numBisect f a b n).1) atTop (𝓝 (f p)) :=
    hc.comp (tendsto_nhdsWithin_iff.mpr ⟨hA, Eventually.of_forall fun n => (hin n).1⟩)
  have hfB : Tendsto (fun n => f (numBisect f a b n).2) atTop (𝓝 (f p)) :=
    hc.comp (tendsto_nhdsWithin_iff.mpr ⟨hB, Eventually.of_forall fun n => (hin n).2⟩)
  have h1 : f p ≤ 0 := le_of_tendsto hfA (Eventually.of_forall fun n => (hs n).2.2.2.1.le)
  have h2 : 0 ≤ f p := ge_of_tendsto hfB (Eventually.of_forall fun n => (hs n).2.2.2.2.1)
  refine ⟨p, hp, le_antisymm h1 h2, fun n => ?_⟩
  have := (hs n).2.2.1
  have := hmem n
  rw [numBisectMid, abs_le, pow_succ, show (b - a) / (2 ^ n * 2) = (b - a) / 2 ^ n / 2 by ring]
  constructor <;> linarith

/-- Order of convergence: let `xₙ → p` and `eₙ = xₙ - p`. The sequence has the order of
convergence `q ≥ 1` if there are a constant `C > 0` and an index `N` with
`|eₙ₊₁| ≤ C |eₙ|^q` for all `n ≥ N`, where for `q = 1` we ask `C < 1`.

In Lean: the power `|eₙ|^q` is the real power `Real.rpow`. -/
@[book "def:order-of-convergence"]
def NumHasOrder (x : ℕ → ℝ) (p q : ℝ) : Prop :=
  Tendsto x atTop (𝓝 p) ∧ 1 ≤ q ∧
    ∃ C > 0, (q = 1 → C < 1) ∧ ∃ N, ∀ n ≥ N, |x (n + 1) - p| ≤ C * |x n - p| ^ q

/-- Order 1 is linear convergence. -/
@[book "def:order-of-convergence"]
def NumConvergesLinearly (x : ℕ → ℝ) (p : ℝ) : Prop :=
  NumHasOrder x p 1

/-- Order 2 is quadratic convergence. -/
@[book "def:order-of-convergence"]
def NumConvergesQuadratically (x : ℕ → ℝ) (p : ℝ) : Prop :=
  NumHasOrder x p 2

/-- Bisection with a computed function: let `f` be continuous on `[a, b]`, and let `F` be a
function on `[a, b]` with `|F(x) - f(x)| ≤ η` for all `x`. Run bisection with the signs of `F`
in place of the signs of `f`, from `F(a) < 0 < F(b)`, and let `[aₙ, bₙ]` be its interval after
`n` steps.
(1) There is a point `c ∈ [aₙ, bₙ]` with `|f(c)| ≤ η`.
(2) If also `f(a) < 0 < f(b)`, and `f` is differentiable on `(a, b)` with `|f'(x)| ≥ μ > 0` for
all `x`, then `f` has exactly one root `p` in `[a, b]`, and the midpoint `mₙ` of `[aₙ, bₙ]`
satisfies `|mₙ - p| ≤ (b - a) / 2ⁿ⁺¹ + η / μ`.

In Lean: `a ≤ b`, and the derivative is Mathlib's `deriv f`. -/
@[book "prop:num-bisection-rounding"]
theorem num_bisection_rounding {f F : ℝ → ℝ} {a b η : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hF : ∀ x ∈ Icc a b, |F x - f x| ≤ η) (ha : F a < 0)
    (hb : 0 < F b) :
    (∀ n, ∃ c ∈ Icc (numBisect F a b n).1 (numBisect F a b n).2, |f c| ≤ η) ∧
    (∀ μ > 0, f a < 0 → 0 < f b → DifferentiableOn ℝ f (Ioo a b) →
      (∀ x ∈ Ioo a b, μ ≤ |deriv f x|) →
      (∃! p, p ∈ Icc a b ∧ f p = 0) ∧
      ∀ p ∈ Icc a b, f p = 0 → ∀ n, |numBisectMid F a b n - p| ≤ (b - a) / 2 ^ (n + 1) + η / μ)
    := by
  have hs := numBisect_spec hab ha hb.le
  have part1 : ∀ n, ∃ c ∈ Icc (numBisect F a b n).1 (numBisect F a b n).2, |f c| ≤ η := by
    intro n
    obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := hs n
    set A := (numBisect F a b n).1
    set B := (numBisect F a b n).2
    have hAB : A ≤ B := by
      have : 0 ≤ (b - a) / 2 ^ n := div_nonneg (by linarith) (by positivity)
      linarith
    have hAm : A ∈ Icc a b := ⟨h1, hAB.trans h2⟩
    have hBm : B ∈ Icc a b := ⟨h1.trans hAB, h2⟩
    have hfA := abs_le.mp (hF A hAm)
    have hfB := abs_le.mp (hF B hBm)
    by_cases hA : |f A| ≤ η
    · exact ⟨A, ⟨le_rfl, hAB⟩, hA⟩
    by_cases hB : |f B| ≤ η
    · exact ⟨B, ⟨hAB, le_rfl⟩, hB⟩
    push Not at hA hB
    have hA' : f A < 0 := by
      rcases lt_abs.mp hA with h | h <;> linarith
    have hB' : 0 < f B := by
      rcases lt_abs.mp hB with h | h <;> linarith
    obtain ⟨c, hc, hfc⟩ := ivl_intermediate_value hAB (hf.mono (Icc_subset_Icc h1 h2))
      (show (0 : ℝ) ∈ uIcc (f A) (f B) from mem_uIcc.mpr (Or.inl ⟨hA'.le, hB'.le⟩))
    refine ⟨c, hc, ?_⟩
    rw [hfc, abs_zero]
    exact (abs_nonneg _).trans (hF A hAm)
  refine ⟨part1, fun μ hμ hfa hfb hd hμd => ?_⟩
  have hinj : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, μ * |x - y| ≤ |f x - f y| := by
    have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → μ * |x - y| ≤ |f x - f y| := by
      intro x hx y hy hxy
      obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope f hxy (hf.mono (Icc_subset_Icc hx.1 hy.2))
        (hd.mono (Ioo_subset_Ioo hx.1 hy.2))
      have hc' : c ∈ Ioo a b := ⟨hx.1.trans_lt hc.1, hc.2.trans_le hy.2⟩
      have hpos : 0 < y - x := by linarith
      have := hμd c hc'
      rw [hdc, abs_div, abs_of_pos hpos, le_div_iff₀ hpos] at this
      rw [abs_sub_comm x y, abs_of_pos hpos, abs_sub_comm]
      exact this
    intro x hx y hy
    rcases lt_trichotomy x y with h | rfl | h
    · exact key x hx y hy h
    · simp
    · rw [abs_sub_comm x y, abs_sub_comm (f x) (f y)]
      exact key y hy x hx h
  obtain ⟨p, hp, hfp, -⟩ := num_bisection_rate hab hf hfa hfb
  have huniq : ∀ q ∈ Icc a b, f q = 0 → q = p := by
    intro q hq hfq
    have := hinj q hq p hp
    rw [hfq, hfp, sub_self, abs_zero] at this
    have : |q - p| = 0 := le_antisymm (by nlinarith [abs_nonneg (q - p)]) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp this)
  refine ⟨⟨p, ⟨hp, hfp⟩, fun q hq => huniq q hq.1 hq.2⟩, fun q hq hfq n => ?_⟩
  obtain ⟨c, hc, hfc⟩ := part1 n
  obtain ⟨h1, h2, h3, -, -, -, -⟩ := hs n
  have hcm : c ∈ Icc a b := ⟨h1.trans hc.1, hc.2.trans h2⟩
  have hcq : |c - q| ≤ η / μ := by
    have := hinj c hcm q hq
    rw [hfq, sub_zero] at this
    rw [le_div_iff₀ hμ, mul_comm]
    exact this.trans hfc
  have hmc : |numBisectMid F a b n - c| ≤ (b - a) / 2 ^ (n + 1) := by
    rw [numBisectMid, abs_le, pow_succ, show (b - a) / (2 ^ n * 2) = (b - a) / 2 ^ n / 2 by ring]
    constructor <;> linarith [hc.1, hc.2]
  calc |numBisectMid F a b n - q| = |(numBisectMid F a b n - c) + (c - q)| := by ring_nf
    _ ≤ |numBisectMid F a b n - c| + |c - q| := abs_add_le _ _
    _ ≤ _ := add_le_add hmc hcq


/-! ### Fixed point iteration -/

/-- Contraction: let `I` be an interval. A function `g : I → I` is a contraction if there is a
constant `L` with `0 ≤ L < 1` and `|g(x) - g(y)| ≤ L |x - y|` for all `x, y ∈ I`. The number `L`
is a contraction constant of `g`.

In Lean: `g` is a function on `ℝ` that maps `I` into itself, and `I` is any set of reals; the
theorems below say which sets they need. -/
@[book "def:contraction"]
def NumIsContraction (g : ℝ → ℝ) (I : Set ℝ) (L : ℝ) : Prop :=
  MapsTo g I I ∧ 0 ≤ L ∧ L < 1 ∧ ∀ x ∈ I, ∀ y ∈ I, |g x - g y| ≤ L * |x - y|

/-- A contraction is a map of `I` into itself that is Lipschitz on `I` (Mathlib's
`LipschitzOnWith`) with a constant `L < 1`. -/
theorem numIsContraction_iff (g : ℝ → ℝ) (I : Set ℝ) (L : ℝ) :
    NumIsContraction g I L ↔
      MapsTo g I I ∧ 0 ≤ L ∧ L < 1 ∧ LipschitzOnWith (Real.toNNReal L) g I := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_⟩
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ h2]
    exact h4 x hx y hy
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun x hx y hy => ?_⟩
    have := lipschitzOnWith_iff_dist_le_mul.mp h4 x hx y hy
    rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ h2] at this

/-- The iteration of a contraction from a point of `I` converges to a fixed point in `I`, with
the a priori bound. -/
theorem num_contraction_iterate {g : ℝ → ℝ} {I : Set ℝ} {L : ℝ} (hI : IsClosed I)
    (hg : NumIsContraction g I L) {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    ∃ p ∈ I, g p = p ∧ Tendsto (fun n => g^[n] x₀) atTop (𝓝 p) ∧
      ∀ n, |g^[n] x₀ - p| ≤ L ^ n / (1 - L) * |g x₀ - x₀| := by
  obtain ⟨hmaps, hL0, hL1, hlip⟩ := hg
  have hmem : ∀ n, g^[n] x₀ ∈ I := fun n => hmaps.iterate n hx₀
  have hstep : ∀ n, |g^[n + 1] x₀ - g^[n] x₀| ≤ |g x₀ - x₀| * L ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e1 : g^[n + 1 + 1] x₀ = g (g^[n + 1] x₀) := Function.iterate_succ_apply' g (n + 1) x₀
      have e2 : g^[n + 1] x₀ = g (g^[n] x₀) := Function.iterate_succ_apply' g n x₀
      calc |g^[n + 1 + 1] x₀ - g^[n + 1] x₀| = |g (g^[n + 1] x₀) - g (g^[n] x₀)| := by
            rw [e1, e2]
        _ ≤ L * |g^[n + 1] x₀ - g^[n] x₀| := hlip _ (hmem _) _ (hmem _)
        _ ≤ L * (|g x₀ - x₀| * L ^ n) := mul_le_mul_of_nonneg_left ih hL0
        _ = |g x₀ - x₀| * L ^ (n + 1) := by ring
  obtain ⟨-, p, hlim, hbound⟩ := cpl_geometric_steps (abs_nonneg _) hL0 hL1 hstep
  have hp : p ∈ I := hI.mem_of_tendsto hlim (Eventually.of_forall hmem)
  have hgp : g p = p := by
    have h1 : Tendsto (fun n => g^[n + 1] x₀) atTop (𝓝 p) := hlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => g^[n + 1] x₀) atTop (𝓝 (g p)) := by
      have hd : Tendsto (fun n => |g^[n] x₀ - p|) atTop (𝓝 0) := by
        simpa using (hlim.sub_const p).abs
      have hz : Tendsto (fun n => L * |g^[n] x₀ - p|) atTop (𝓝 0) := by
        simpa using hd.const_mul L
      have : Tendsto (fun n => g^[n + 1] x₀ - g p) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n => ?_) hz
        rw [Real.norm_eq_abs, Function.iterate_succ_apply']
        exact hlip _ (hmem n) _ hp
      simpa using this.add_const (g p)
    exact tendsto_nhds_unique h2 h1
  refine ⟨p, hp, hgp, hlim, fun n => ?_⟩
  rw [div_mul_eq_mul_div, mul_comm (L ^ n)]
  exact hbound n

/-- Contraction mapping theorem on an interval: let `I` be a closed interval and `g : I → I` a
contraction with the constant `L`. Then:
(1) `g` has exactly one fixed point `p` in `I`;
(2) for each `x₀ ∈ I` the sequence `xₙ₊₁ = g(xₙ)` converges to `p`;
(3) the a priori bound `|xₙ - p| ≤ Lⁿ / (1 - L) · |x₁ - x₀|` holds for all `n`;
(4) the a posteriori bound `|xₙ - p| ≤ L / (1 - L) · |xₙ - xₙ₋₁|` holds for all `n ≥ 1`.

In Lean: `I` is any nonempty closed set of reals, which covers the closed intervals. The
sequence is `xₙ = gⁿ(x₀)`, and part 4 is written for `n + 1` with `n ≥ 0`. -/
@[book "thm:contraction-fixed-point"]
theorem num_contraction_fixed_point {g : ℝ → ℝ} {I : Set ℝ} {L : ℝ} (hI : IsClosed I)
    (hne : I.Nonempty) (hg : NumIsContraction g I L) :
    ∃ p ∈ I, g p = p ∧ (∀ q ∈ I, g q = q → q = p) ∧ ∀ x₀ ∈ I,
      Tendsto (fun n => g^[n] x₀) atTop (𝓝 p) ∧
      (∀ n, |g^[n] x₀ - p| ≤ L ^ n / (1 - L) * |g x₀ - x₀|) ∧
      ∀ n, |g^[n + 1] x₀ - p| ≤ L / (1 - L) * |g^[n + 1] x₀ - g^[n] x₀| := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨p, hp, hgp, -, -⟩ := num_contraction_iterate hI hg hy
  have hL1 : 0 < 1 - L := by linarith [hg.2.2.1]
  have huniq : ∀ q ∈ I, g q = q → q = p := by
    intro q hq hgq
    have h := hg.2.2.2 q hq p hp
    rw [hgq, hgp] at h
    have : |q - p| = 0 := le_antisymm (by nlinarith [abs_nonneg (q - p)]) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp this)
  refine ⟨p, hp, hgp, huniq, fun x₀ hx₀ => ?_⟩
  obtain ⟨p', hp', hgp', hlim, hbound⟩ := num_contraction_iterate hI hg hx₀
  obtain rfl := huniq p' hp' hgp'
  refine ⟨hlim, hbound, fun n => ?_⟩
  have hmem : g^[n] x₀ ∈ I := hg.1.iterate n hx₀
  have h1 : |g^[n + 1] x₀ - p'| ≤ L * |g^[n] x₀ - p'| := by
    rw [Function.iterate_succ_apply']
    conv_lhs => rw [← hgp']
    exact hg.2.2.2 _ hmem _ hp'
  have h2 : |g^[n] x₀ - p'| ≤ |g^[n + 1] x₀ - g^[n] x₀| + |g^[n + 1] x₀ - p'| := by
    calc |g^[n] x₀ - p'| = |-(g^[n + 1] x₀ - g^[n] x₀) + (g^[n + 1] x₀ - p')| := by ring_nf
      _ ≤ |-(g^[n + 1] x₀ - g^[n] x₀)| + |g^[n + 1] x₀ - p'| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  rw [div_mul_eq_mul_div, le_div_iff₀ hL1]
  nlinarith [hg.2.1]

/-- A derivative bound gives a contraction: let `g` be continuous on an interval `I` and
differentiable at the interior points of `I`, with `|g'(x)| ≤ L` there. Then
`|g(x) - g(y)| ≤ L |x - y|` for all `x, y ∈ I`. If also `L < 1` and `g(I) ⊆ I`, then `g` is a
contraction on `I`.

In Lean: an interval is a set with `Set.OrdConnected`, and the derivative is Mathlib's
`deriv g`. The second part also asks `0 ≤ L`, which holds as soon as `I` has two points. -/
@[book "prop:num-derivative-contraction"]
theorem num_derivative_contraction {g : ℝ → ℝ} {I : Set ℝ} {L : ℝ} (hI : I.OrdConnected)
    (hg : ContinuousOn g I) (hd : ∀ x ∈ interior I, DifferentiableAt ℝ g x)
    (hL : ∀ x ∈ interior I, |deriv g x| ≤ L) :
    (∀ x ∈ I, ∀ y ∈ I, |g x - g y| ≤ L * |x - y|) ∧
      (0 ≤ L → L < 1 → MapsTo g I I → NumIsContraction g I L) := by
  have key : ∀ x ∈ I, ∀ y ∈ I, x < y → |g x - g y| ≤ L * |x - y| := by
    intro x hx y hy hxy
    have hsub : Ioo x y ⊆ interior I :=
      isOpen_Ioo.subset_interior_iff.mpr (Ioo_subset_Icc_self.trans (hI.out hx hy))
    obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope g hxy (hg.mono (hI.out hx hy))
      (fun t ht => (hd t (hsub ht)).differentiableWithinAt)
    have hpos : 0 < y - x := by linarith
    have := hL c (hsub hc)
    rw [hdc, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at this
    rw [abs_sub_comm, abs_sub_comm x y, abs_of_pos hpos]
    exact this
  have part1 : ∀ x ∈ I, ∀ y ∈ I, |g x - g y| ≤ L * |x - y| := by
    intro x hx y hy
    rcases lt_trichotomy x y with h | rfl | h
    · exact key x hx y hy h
    · simp
    · rw [abs_sub_comm x y, abs_sub_comm (g x) (g y)]
      exact key y hy x hx h
  exact ⟨part1, fun h0 h1 hmaps => ⟨hmaps, h0, h1, part1⟩⟩

/-- The mean value theorem in the form used for attracting fixed points: if `g` is
differentiable on `(p - s, p + s)` and `x ≠ p` lies in this interval, then
`g(x) - g(p) = g'(ξ) (x - p)` for some `ξ` with `|ξ - p| ≤ |x - p|`. -/
theorem num_mvt_near {g : ℝ → ℝ} {p s x : ℝ}
    (hd : ∀ y ∈ Ioo (p - s) (p + s), DifferentiableAt ℝ g y) (hx : x ∈ Ioo (p - s) (p + s))
    (hxp : x ≠ p) :
    ∃ ξ, |ξ - p| ≤ |x - p| ∧ g x - g p = deriv g ξ * (x - p) := by
  have hps : p ∈ Ioo (p - s) (p + s) := ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  have hsub : ∀ {u v}, u ∈ Ioo (p - s) (p + s) → v ∈ Ioo (p - s) (p + s) →
      Icc u v ⊆ Ioo (p - s) (p + s) := fun hu hv =>
    Icc_subset_Ioo hu.1 hv.2
  rcases lt_or_gt_of_ne hxp with h | h
  · obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope g h
      (fun t ht => (hd t (hsub hx hps ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (hsub hx hps (Ioo_subset_Icc_self ht))).differentiableWithinAt)
    refine ⟨c, ?_, ?_⟩
    · rw [abs_of_neg (by linarith [hc.2] : c - p < 0), abs_of_neg (by linarith : x - p < 0)]
      linarith [hc.1]
    · rw [hdc]
      field_simp [sub_ne_zero.mpr hxp, sub_ne_zero.mpr hxp.symm]
      ring
  · obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope g h
      (fun t ht => (hd t (hsub hps hx ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (hsub hps hx (Ioo_subset_Icc_self ht))).differentiableWithinAt)
    refine ⟨c, ?_, ?_⟩
    · rw [abs_of_pos (by linarith [hc.1] : 0 < c - p), abs_of_pos (by linarith : 0 < x - p)]
      linarith [hc.2]
    · rw [hdc]
      field_simp [sub_ne_zero.mpr hxp]

/-- Attracting fixed points: let `g` be differentiable on an open interval around a fixed point
`p`, with `g'` continuous at `p` and `|g'(p)| < 1`. Then there is an `r > 0` such that for every
`x₀ ∈ [p - r, p + r]` the iteration `xₙ₊₁ = g(xₙ)` stays in this interval and converges to `p`.
If `g'(p) ≠ 0`, the convergence is linear and `(xₙ₊₁ - p) / (xₙ - p) → g'(p)` whenever
`xₙ ≠ p` for all `n`.

In Lean: the open interval is `(p - s, p + s)` with `s > 0`, the derivative is Mathlib's
`deriv g`, and `xₙ = gⁿ(x₀)`. -/
@[book "cor:num-local-fixed-point"]
theorem num_local_fixed_point {g : ℝ → ℝ} {p s : ℝ} (hs : 0 < s)
    (hd : ∀ x ∈ Ioo (p - s) (p + s), DifferentiableAt ℝ g x) (hc : ContinuousAt (deriv g) p)
    (hp : g p = p) (h1 : |deriv g p| < 1) :
    ∃ r > 0, ∀ x₀ ∈ Icc (p - r) (p + r),
      (∀ n, g^[n] x₀ ∈ Icc (p - r) (p + r)) ∧ Tendsto (fun n => g^[n] x₀) atTop (𝓝 p) ∧
      (deriv g p ≠ 0 → (∀ n, g^[n] x₀ ≠ p) →
        NumConvergesLinearly (fun n => g^[n] x₀) p ∧
        Tendsto (fun n => (g^[n + 1] x₀ - p) / (g^[n] x₀ - p)) atTop (𝓝 (deriv g p))) := by
  set L := (1 + |deriv g p|) / 2 with hLdef
  have hL0 : 0 < L := by positivity
  have hL1 : L < 1 := by rw [hLdef]; linarith
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp hc ((1 - |deriv g p|) / 2) (by linarith)
  set r := min (δ / 2) (s / 2) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hrs : r < s := (min_le_right _ _).trans_lt (by linarith)
  set I := Icc (p - r) (p + r)
  have hIs : ∀ x ∈ I, x ∈ Ioo (p - s) (p + s) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpI : p ∈ I := ⟨by linarith, by linarith⟩
  have hgI : ContinuousOn g I := fun x hx => (hd x (hIs x hx)).continuousAt.continuousWithinAt
  have hint : interior I = Ioo (p - r) (p + r) := interior_Icc
  have hbd : ∀ x ∈ interior I, |deriv g x| ≤ L := by
    intro x hx
    rw [hint] at hx
    have hxδ : dist x p < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have := hδc hxδ
    rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub (deriv g x) (deriv g p)
    rw [hLdef]
    linarith
  obtain ⟨hlip, hcon⟩ := num_derivative_contraction ordConnected_Icc hgI
    (fun x hx => hd x (hIs x (interior_subset hx))) hbd
  have hmaps : MapsTo g I I := by
    intro x hx
    have := hlip x hx p hpI
    rw [hp] at this
    have hxp : |x - p| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have : |g x - p| ≤ r := this.trans (by nlinarith [abs_nonneg (x - p)])
    exact ⟨by linarith [(abs_le.mp this).1], by linarith [(abs_le.mp this).2]⟩
  have hcontr := hcon hL0.le hL1 hmaps
  refine ⟨r, hr0, fun x₀ hx₀ => ?_⟩
  obtain ⟨q, -, -, huniq, hall⟩ := num_contraction_fixed_point isClosed_Icc ⟨p, hpI⟩ hcontr
  obtain ⟨hlim, -, -⟩ := hall x₀ hx₀
  rw [← huniq p hpI hp] at hlim
  have hmem : ∀ n, g^[n] x₀ ∈ I := fun n => hmaps.iterate n hx₀
  refine ⟨hmem, hlim, fun _ hne => ⟨⟨hlim, le_rfl, L, hL0, fun _ => hL1, 0, fun n _ => ?_⟩, ?_⟩⟩
  · simp only [Real.rpow_one]
    rw [Function.iterate_succ_apply']
    conv_lhs => rw [← hp]
    exact hlip _ (hmem n) _ hpI
  · have hξ : ∀ n, ∃ ξ, |ξ - p| ≤ |g^[n] x₀ - p| ∧
        g (g^[n] x₀) - g p = deriv g ξ * (g^[n] x₀ - p) := fun n =>
      num_mvt_near hd (hIs _ (hmem n)) (hne n)
    choose ξ hξ1 hξ2 using hξ
    have hξlim : Tendsto ξ atTop (𝓝 p) := by
      have hd0 : Tendsto (fun n => |g^[n] x₀ - p|) atTop (𝓝 0) := by
        simpa using (hlim.sub_const p).abs
      have : Tendsto (fun n => ξ n - p) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hξ1 n) hd0
      simpa using this.add_const p
    refine (hc.tendsto.comp hξlim).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [Function.iterate_succ_apply', ← hp, hξ2 n, hp]
    field_simp [sub_ne_zero.mpr (hne n)]


/-- Fixed point iteration:
1. given `g`, a contraction constant `L` of `g` on a closed interval `I`, a start `x ∈ I`, a
   tolerance `τ > 0` and a step limit `N`
2. for `n = 1, 2, ..., N`
3. set `y = g(x)` and `B = L |y - x| / (1 - L)`
4. set `x = y`
5. if `B ≤ τ` then return `x` and `B`
6. report that the limit `N` was reached

In Lean: `numFixedPoint g L τ N x` runs at most `N` steps from the start `x`. It gives
`Except.ok (x, B)` in line 5 and `Except.error` in line 6. As in the Go version, the hypotheses
on `g` and `L` are not checked. -/
@[book "alg:fixed-point"]
noncomputable def numFixedPoint (g : ℝ → ℝ) (L τ : ℝ) : ℕ → ℝ → Except String (ℝ × ℝ)
  | 0, _ => .error "the limit N was reached"
  | N + 1, x =>
    if L * |g x - x| / (1 - L) ≤ τ then .ok (g x, L * |g x - x| / (1 - L))
    else numFixedPoint g L τ N (g x)

/-! ### Newton's method -/

/-- A one-sided Taylor bound of order 1: if `f'' ≤ M` on an interval `S` that contains `x` and
`y`, then `f(y) - f(x) - f'(x) (y - x) ≤ M (y - x)² / 2`. -/
theorem num_taylor_le {f f' f'' : ℝ → ℝ} {S : Set ℝ} {M x y : ℝ} (hS : S.OrdConnected)
    (hf : ∀ t ∈ S, HasDerivWithinAt f (f' t) S t)
    (hf' : ∀ t ∈ S, HasDerivWithinAt f' (f'' t) S t) (hM : ∀ t ∈ S, f'' t ≤ M) (hx : x ∈ S)
    (hy : y ∈ S) :
    f y - f x - f' x * (y - x) ≤ M / 2 * (y - x) ^ 2 := by
  set D := uIcc x y
  have hDS : D ⊆ S := hS.uIcc_subset hx hy
  have hD : Convex ℝ D := convex_uIcc x y
  have hiS : interior D ⊆ S := interior_subset.trans hDS
  have hxD : x ∈ D := left_mem_uIcc
  have hyD : y ∈ D := right_mem_uIcc
  have hcf : ContinuousOn f D := fun t ht => ((hf t (hDS ht)).continuousWithinAt).mono hDS
  have hcf' : ContinuousOn f' D := fun t ht => ((hf' t (hDS ht)).continuousWithinAt).mono hDS
  -- `χ(t) = M t - f'(t)` is monotone on `D`
  have hχ : MonotoneOn (fun t => M * t - f' t) D := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => M - f'' t) hD
      ((continuousOn_const.mul continuousOn_id).sub hcf') (fun t ht => ?_) (fun t ht => ?_)
    · exact (((hasDerivAt_id' t).const_mul M).hasDerivWithinAt.sub
        ((hf' t (hiS ht)).mono hiS)).congr_deriv (by ring)
    · show 0 ≤ M - f'' t
      linarith [hM t (hiS ht)]
  have hψc : ContinuousOn (fun t => M / 2 * (t - x) ^ 2 - (f t - f x - f' x * (t - x))) D :=
    (by fun_prop : Continuous fun t : ℝ => M / 2 * (t - x) ^ 2).continuousOn.sub
      ((hcf.sub continuousOn_const).sub
        (by fun_prop : Continuous fun t : ℝ => f' x * (t - x)).continuousOn)
  have hψd : ∀ t ∈ interior D, HasDerivWithinAt
      (fun t => M / 2 * (t - x) ^ 2 - (f t - f x - f' x * (t - x)))
      ((M * t - f' t) - (M * x - f' x)) (interior D) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => M / 2 * (t - x) ^ 2) (M * (t - x)) t :=
      ((((hasDerivAt_id' t).sub_const x).pow 2).const_mul (M / 2)).congr_deriv
        (by norm_num; ring)
    have h2 : HasDerivAt (fun t => f' x * (t - x)) (f' x) t :=
      (((hasDerivAt_id' t).sub_const x).const_mul (f' x)).congr_deriv (by ring)
    exact (h1.hasDerivWithinAt.sub ((((hf t (hiS ht)).mono hiS).sub_const (f x)).sub
      h2.hasDerivWithinAt)).congr_deriv (by ring)
  have hψx : M / 2 * (x - x) ^ 2 - (f x - f x - f' x * (x - x)) = 0 := by ring
  rcases le_total x y with hxy | hxy
  · have hDI : D = Icc x y := uIcc_of_le hxy
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg hD hψc hψd
      (fun t ht => by
        have htD := interior_subset ht
        rw [hDI] at htD
        have h' : M * x - f' x ≤ M * t - f' t := hχ hxD (interior_subset ht) htD.1
        linarith)
    have h' : M / 2 * (x - x) ^ 2 - (f x - f x - f' x * (x - x)) ≤
        M / 2 * (y - x) ^ 2 - (f y - f x - f' x * (y - x)) := hmono hxD hyD hxy
    linarith
  · have hDI : D = Icc y x := uIcc_of_ge hxy
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos hD hψc hψd
      (fun t ht => by
        have htD := interior_subset ht
        rw [hDI] at htD
        have h' : M * t - f' t ≤ M * x - f' x := hχ (interior_subset ht) hxD htD.2
        linarith)
    have h' : M / 2 * (x - x) ^ 2 - (f x - f x - f' x * (x - x)) ≤
        M / 2 * (y - x) ^ 2 - (f y - f x - f' x * (y - x)) := hanti hyD hxD hxy
    linarith

/-- Taylor's bound of order 1: if `|f''| ≤ M` on an interval `S` that contains `x` and `y`,
then `|f(y) - f(x) - f'(x) (y - x)| ≤ M (y - x)² / 2`. -/
theorem num_taylor_abs {f f' f'' : ℝ → ℝ} {S : Set ℝ} {M x y : ℝ} (hS : S.OrdConnected)
    (hf : ∀ t ∈ S, HasDerivWithinAt f (f' t) S t)
    (hf' : ∀ t ∈ S, HasDerivWithinAt f' (f'' t) S t) (hM : ∀ t ∈ S, |f'' t| ≤ M) (hx : x ∈ S)
    (hy : y ∈ S) :
    |f y - f x - f' x * (y - x)| ≤ M / 2 * (y - x) ^ 2 := by
  have h1 := num_taylor_le hS hf hf' (fun t ht => (abs_le.mp (hM t ht)).2) hx hy
  have h2 := num_taylor_le (f := fun t => -f t) (f' := fun t => -f' t) (f'' := fun t => -f'' t)
    hS (fun t ht => (hf t ht).neg) (fun t ht => (hf' t ht).neg)
    (fun t ht => by linarith [(abs_le.mp (hM t ht)).1]) hx hy
  rw [abs_le]
  constructor <;> linarith

/-- The tangent lies below a convex function: if `f'' ≥ 0` on an interval `S` that contains `x`
and `y`, then `f(y) ≥ f(x) + f'(x) (y - x)`. -/
theorem num_taylor_convex {f f' f'' : ℝ → ℝ} {S : Set ℝ} {x y : ℝ} (hS : S.OrdConnected)
    (hf : ∀ t ∈ S, HasDerivWithinAt f (f' t) S t)
    (hf' : ∀ t ∈ S, HasDerivWithinAt f' (f'' t) S t) (h0 : ∀ t ∈ S, 0 ≤ f'' t) (hx : x ∈ S)
    (hy : y ∈ S) :
    f x + f' x * (y - x) ≤ f y := by
  have := num_taylor_le (f := fun t => -f t) (f' := fun t => -f' t) (f'' := fun t => -f'' t)
    (M := 0) hS (fun t ht => (hf t ht).neg) (fun t ht => (hf' t ht).neg)
    (fun t ht => by linarith [h0 t ht]) hx hy
  simp only [zero_div, zero_mul] at this
  linarith

/-- Newton's method: let `f` be differentiable on an interval. Newton's method for `f(x) = 0`
starts from a point `x₀` and sets `xₙ₊₁ = xₙ - f(xₙ) / f'(xₙ)` for `n = 0, 1, 2, ...` as long as
`f'(xₙ) ≠ 0`. It is the fixed point iteration of `N(x) = x - f(x) / f'(x)`.

In Lean: `numNewtonStep f f'` is the map `N`, with the derivative given as a function `f'`; with
`f' = deriv f` it is Mathlib's derivative. Division by `0` gives `0` in Lean, so the step is
defined everywhere, and the theorems ask `f'(xₙ) ≠ 0` where the book does. -/
@[book "def:newton-iteration"]
noncomputable def numNewtonStep (f f' : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - f x / f' x

/-- The Newton iterates `xₙ = Nⁿ(x₀)`. -/
@[book "def:newton-iteration"]
noncomputable def numNewton (f f' : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) : ℝ :=
  (numNewtonStep f f')^[n] x₀

theorem numNewton_succ (f f' : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    numNewton f f' x₀ (n + 1) = numNewton f f' x₀ n - f (numNewton f f' x₀ n) /
      f' (numNewton f f' x₀ n) := by
  rw [numNewton, Function.iterate_succ_apply']
  rfl

/-- Newton's method:
1. given `f` and `f'`, a start `x`, a tolerance `τ > 0` and a step limit `N`
2. for `n = 1, 2, ..., N`
3. if `f'(x) = 0` then report a flat tangent and stop
4. set `y = x - f(x)/f'(x)` and `s = |y - x|`
5. set `x = y`
6. if `s ≤ τ` then return `x`
7. report that the limit `N` was reached

In Lean: `numNewtonMethod f f' τ N x` runs at most `N` steps from the start `x`, with the step
`y = numNewtonStep f f' x`. It gives `Except.ok x` in line 6 and `Except.error` in lines 3
and 7. -/
@[book "alg:newton"]
noncomputable def numNewtonMethod (f f' : ℝ → ℝ) (τ : ℝ) : ℕ → ℝ → Except String ℝ
  | 0, _ => .error "the limit N was reached"
  | N + 1, x =>
    if f' x = 0 then .error "flat tangent"
    else if |numNewtonStep f f' x - x| ≤ τ then .ok (numNewtonStep f f' x)
    else numNewtonMethod f f' τ N (numNewtonStep f f' x)

/-- One Newton step squares the error: under the hypotheses of `num_newton_quadratic`,
`|N(x) - p| ≤ K (x - p)²` for `x ∈ I`. -/
theorem num_newton_step_error {f f' f'' : ℝ → ℝ} {p r m M₂ x : ℝ}
    (hf : ∀ x ∈ Icc (p - r) (p + r), HasDerivWithinAt f (f' x) (Icc (p - r) (p + r)) x)
    (hf' : ∀ x ∈ Icc (p - r) (p + r), HasDerivWithinAt f' (f'' x) (Icc (p - r) (p + r)) x)
    (hp : f p = 0) (hm : 0 < m) (hm' : ∀ x ∈ Icc (p - r) (p + r), m ≤ |f' x|)
    (hM : ∀ x ∈ Icc (p - r) (p + r), |f'' x| ≤ M₂) (hx : x ∈ Icc (p - r) (p + r)) :
    |numNewtonStep f f' x - p| ≤ M₂ / (2 * m) * (x - p) ^ 2 := by
  have hr : 0 ≤ r := by linarith [hx.1, hx.2]
  have hpI : p ∈ Icc (p - r) (p + r) := ⟨by linarith, by linarith⟩
  have ht := num_taylor_abs ordConnected_Icc hf hf' hM hx hpI
  have hfx : 0 < |f' x| := hm.trans_le (hm' x hx)
  have hne : f' x ≠ 0 := abs_pos.mp hfx
  have heq : numNewtonStep f f' x - p = (f p - f x - f' x * (p - x)) / f' x := by
    rw [numNewtonStep, hp]
    field_simp
    ring
  rw [heq, abs_div, div_le_iff₀ hfx]
  calc |f p - f x - f' x * (p - x)| ≤ M₂ / 2 * (p - x) ^ 2 := ht
    _ = M₂ / (2 * m) * (x - p) ^ 2 * m := by field_simp; ring
    _ ≤ M₂ / (2 * m) * (x - p) ^ 2 * |f' x| := by
      have hM0 : 0 ≤ M₂ := (abs_nonneg _).trans (hM p hpI)
      exact mul_le_mul_of_nonneg_left (hm' x hx) (by positivity)

/-- Quadratic convergence of Newton's method: let `f` be twice differentiable on
`I = [p - r, p + r]` with `f(p) = 0`, and let `m > 0` and `M₂` be constants with `|f'(x)| ≥ m`
and `|f''(x)| ≤ M₂` for all `x ∈ I`. Put `K = M₂ / (2m)`. If `x₀ ∈ I` and `K |x₀ - p| < 1`, then
all Newton iterates lie in `I`, they converge to `p`, and their errors `eₙ = xₙ - p` satisfy
`|eₙ₊₁| ≤ K eₙ²` and `K |eₙ| ≤ (K |e₀|)^(2ⁿ)`.

In Lean: the derivatives are functions `f'` and `f''` with `HasDerivWithinAt` on `I`
(one-sided at the end points). -/
@[book "thm:newton-quadratic"]
theorem num_newton_quadratic {f f' f'' : ℝ → ℝ} {p r m M₂ x₀ : ℝ}
    (hf : ∀ x ∈ Icc (p - r) (p + r), HasDerivWithinAt f (f' x) (Icc (p - r) (p + r)) x)
    (hf' : ∀ x ∈ Icc (p - r) (p + r), HasDerivWithinAt f' (f'' x) (Icc (p - r) (p + r)) x)
    (hp : f p = 0) (hm : 0 < m) (hm' : ∀ x ∈ Icc (p - r) (p + r), m ≤ |f' x|)
    (hM : ∀ x ∈ Icc (p - r) (p + r), |f'' x| ≤ M₂) (hx₀ : x₀ ∈ Icc (p - r) (p + r))
    (hK : M₂ / (2 * m) * |x₀ - p| < 1) :
    (∀ n, numNewton f f' x₀ n ∈ Icc (p - r) (p + r)) ∧
      Tendsto (numNewton f f' x₀) atTop (𝓝 p) ∧
      ∀ n, |numNewton f f' x₀ (n + 1) - p| ≤ M₂ / (2 * m) * (numNewton f f' x₀ n - p) ^ 2 ∧
        M₂ / (2 * m) * |numNewton f f' x₀ n - p| ≤ (M₂ / (2 * m) * |x₀ - p|) ^ 2 ^ n := by
  set K := M₂ / (2 * m) with hKdef
  set x := numNewton f f' x₀ with hxdef
  have hr : 0 ≤ r := by linarith [hx₀.1, hx₀.2]
  have hpI : p ∈ Icc (p - r) (p + r) := ⟨by linarith, by linarith⟩
  have hK0 : 0 ≤ K := div_nonneg ((abs_nonneg _).trans (hM p hpI)) (by linarith)
  set q := K * |x₀ - p| with hq
  have hq0 : 0 ≤ q := mul_nonneg hK0 (abs_nonneg _)
  have hstep : ∀ n, x n ∈ Icc (p - r) (p + r) → |x (n + 1) - p| ≤ K * (x n - p) ^ 2 := by
    intro n hn
    have := num_newton_step_error hf hf' hp hm hm' hM hn
    rwa [hxdef, numNewton, Function.iterate_succ_apply']
  have hmain : ∀ n, x n ∈ Icc (p - r) (p + r) ∧ |x n - p| ≤ q ^ n * |x₀ - p| := by
    intro n
    induction n with
    | zero => simp [hxdef, numNewton, hx₀]
    | succ n ih =>
      obtain ⟨hn, hb⟩ := ih
      have hqn : q ^ n ≤ 1 := pow_le_one₀ hq0 hK.le
      have hb1 : |x n - p| ≤ |x₀ - p| := hb.trans (by nlinarith [abs_nonneg (x₀ - p)])
      have h1 : |x (n + 1) - p| ≤ q * |x n - p| := by
        calc |x (n + 1) - p| ≤ K * (x n - p) ^ 2 := hstep n hn
          _ = K * |x n - p| * |x n - p| := by rw [← sq_abs]; ring
          _ ≤ K * |x₀ - p| * |x n - p| := by
            gcongr
          _ = q * |x n - p| := by rw [hq]
      have h2 : |x (n + 1) - p| ≤ q ^ (n + 1) * |x₀ - p| := by
        calc |x (n + 1) - p| ≤ q * |x n - p| := h1
          _ ≤ q * (q ^ n * |x₀ - p|) := mul_le_mul_of_nonneg_left hb hq0
          _ = _ := by ring
      refine ⟨?_, h2⟩
      have h3 : |x (n + 1) - p| ≤ r := by
        have hxr : |x₀ - p| ≤ r := abs_le.mpr ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
        have : q ^ (n + 1) ≤ 1 := pow_le_one₀ hq0 hK.le
        nlinarith [abs_nonneg (x₀ - p)]
      exact ⟨by linarith [(abs_le.mp h3).1], by linarith [(abs_le.mp h3).2]⟩
  refine ⟨fun n => (hmain n).1, ?_, fun n => ⟨hstep n (hmain n).1, ?_⟩⟩
  · have h0 : Tendsto (fun n => q ^ n * |x₀ - p|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hK).mul_const |x₀ - p|
    have : Tendsto (fun n => x n - p) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact (hmain n).2) h0
    simpa using this.add_const p
  · induction n with
    | zero => simp [hxdef, numNewton, hq]
    | succ n ih =>
      calc K * |x (n + 1) - p| ≤ K * (K * (x n - p) ^ 2) :=
            mul_le_mul_of_nonneg_left (hstep n (hmain n).1) hK0
        _ = (K * |x n - p|) ^ 2 := by rw [← sq_abs (x n - p)]; ring
        _ ≤ (q ^ 2 ^ n) ^ 2 := pow_le_pow_left₀ (mul_nonneg hK0 (abs_nonneg _)) ih 2
        _ = q ^ 2 ^ (n + 1) := by rw [← pow_mul, pow_succ]

/-- Newton's method for a convex increasing function: let `f` be twice differentiable on
`[a, b]` with `f' > 0` and `f'' ≥ 0` there, and let `p ∈ [a, b]` with `f(p) = 0`. Then for every
`x₀ ∈ [p, b]` the Newton iterates decrease and converge to `p`.

In Lean: the derivatives are functions `f'` and `f''` with `HasDerivWithinAt` on `[a, b]`. -/
@[book "prop:num-newton-convex"]
theorem num_newton_convex {f f' f'' : ℝ → ℝ} {a b p x₀ : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x)
    (hpos : ∀ x ∈ Icc a b, 0 < f' x) (hconv : ∀ x ∈ Icc a b, 0 ≤ f'' x) (hp : p ∈ Icc a b)
    (hfp : f p = 0) (hx₀ : x₀ ∈ Icc p b) :
    Antitone (numNewton f f' x₀) ∧ Tendsto (numNewton f f' x₀) atTop (𝓝 p) := by
  have hsub : Icc p b ⊆ Icc a b := Icc_subset_Icc_left hp.1
  have hN : ∀ y ∈ Icc p b, numNewtonStep f f' y ∈ Icc p b ∧ numNewtonStep f f' y ≤ y := by
    intro y hy
    have hyab := hsub hy
    have hd := hpos y hyab
    have h1 := num_taylor_convex ordConnected_Icc hf hf' hconv hp hyab
    have h2 := num_taylor_convex ordConnected_Icc hf hf' hconv hyab hp
    have hfy : 0 ≤ f y := by nlinarith [hpos p hp, hy.1]
    have hq : f y / f' y ≤ y - p := by
      rw [div_le_iff₀ hd]
      nlinarith
    have hq0 : 0 ≤ f y / f' y := div_nonneg hfy hd.le
    simp only [numNewtonStep]
    exact ⟨⟨by linarith, by linarith [hy.2]⟩, by linarith⟩
  set x := numNewton f f' x₀ with hxdef
  have hmem : ∀ n, x n ∈ Icc p b := by
    intro n
    induction n with
    | zero => simpa [hxdef, numNewton] using hx₀
    | succ n ih =>
      rw [hxdef, numNewton, Function.iterate_succ_apply']
      exact (hN _ ih).1
  have hanti : Antitone x := antitone_nat_of_succ_le fun n => by
    rw [hxdef, numNewton, Function.iterate_succ_apply']
    exact (hN _ (hmem n)).2
  refine ⟨hanti, ?_⟩
  have hbdd : BddBelow (range x) := ⟨p, by rintro _ ⟨n, rfl⟩; exact (hmem n).1⟩
  set q := ⨅ n, x n
  have hlim : Tendsto x atTop (𝓝 q) := tendsto_atTop_ciInf hanti hbdd
  have hq : q ∈ Icc p b := ⟨le_ciInf fun n => (hmem n).1, (ciInf_le hbdd 0).trans (hmem 0).2⟩
  have hqab := hsub hq
  have hcN : ContinuousWithinAt (numNewtonStep f f') (Icc a b) q := by
    have hcf := (hf q hqab).continuousWithinAt
    have hcf' := (hf' q hqab).continuousWithinAt
    exact continuousWithinAt_id.sub (hcf.div hcf' (hpos q hqab).ne')
  have h1 : Tendsto (fun n => numNewtonStep f f' (x n)) atTop (𝓝 (numNewtonStep f f' q)) :=
    hcN.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlim, Eventually.of_forall fun n => hsub (hmem n)⟩)
  have h2 : Tendsto (fun n => numNewtonStep f f' (x n)) atTop (𝓝 q) := by
    refine (hlim.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    simp only [Function.comp_apply, hxdef, numNewton, Function.iterate_succ_apply']
  have hfix : numNewtonStep f f' q = q := tendsto_nhds_unique h1 h2
  have hfq : f q = 0 := by
    simp only [numNewtonStep, sub_eq_self, div_eq_zero_iff] at hfix
    exact hfix.resolve_right (hpos q hqab).ne'
  rcases eq_or_lt_of_le hq.1 with h | h
  · rw [h]
    exact hlim
  · exfalso
    have := num_taylor_convex ordConnected_Icc hf hf' hconv hp hqab
    nlinarith [hpos p hp]

/-- The last step bounds the error: under the hypotheses of the quadratic convergence theorem, if
`K |eₙ| ≤ 1/2` then `|xₙ - p| ≤ 2 |xₙ₊₁ - xₙ|` and `|xₙ₊₁ - p| ≤ 4K |xₙ₊₁ - xₙ|²`.

In Lean: the hypotheses are those of `num_newton_quadratic`, without `K |x₀ - p| < 1`, and with
`xₙ ∈ I` in its place. -/
@[book "prop:num-newton-stop"]
theorem num_newton_stop {f f' f'' : ℝ → ℝ} {p r m M₂ x₀ : ℝ} {n : ℕ}
    (hf : ∀ x ∈ Icc (p - r) (p + r), HasDerivWithinAt f (f' x) (Icc (p - r) (p + r)) x)
    (hf' : ∀ x ∈ Icc (p - r) (p + r), HasDerivWithinAt f' (f'' x) (Icc (p - r) (p + r)) x)
    (hp : f p = 0) (hm : 0 < m) (hm' : ∀ x ∈ Icc (p - r) (p + r), m ≤ |f' x|)
    (hM : ∀ x ∈ Icc (p - r) (p + r), |f'' x| ≤ M₂)
    (hxn : numNewton f f' x₀ n ∈ Icc (p - r) (p + r))
    (hK : M₂ / (2 * m) * |numNewton f f' x₀ n - p| ≤ 1 / 2) :
    |numNewton f f' x₀ n - p| ≤ 2 * |numNewton f f' x₀ (n + 1) - numNewton f f' x₀ n| ∧
      |numNewton f f' x₀ (n + 1) - p| ≤
        4 * (M₂ / (2 * m)) * |numNewton f f' x₀ (n + 1) - numNewton f f' x₀ n| ^ 2 := by
  set K := M₂ / (2 * m)
  set e := numNewton f f' x₀ n - p with he
  set d := |numNewton f f' x₀ (n + 1) - numNewton f f' x₀ n|
  have hr : 0 ≤ r := by linarith [hxn.1, hxn.2]
  have hpI : p ∈ Icc (p - r) (p + r) := ⟨by linarith, by linarith⟩
  have hK0 : 0 ≤ K := div_nonneg ((abs_nonneg _).trans (hM p hpI)) (by linarith)
  have hs : |numNewton f f' x₀ (n + 1) - p| ≤ K * e ^ 2 := by
    have := num_newton_step_error hf hf' hp hm hm' hM hxn
    rwa [numNewton, Function.iterate_succ_apply']
  have hs' : |numNewton f f' x₀ (n + 1) - p| ≤ |e| / 2 := by
    calc _ ≤ K * e ^ 2 := hs
      _ = (K * |e|) * |e| := by rw [← sq_abs]; ring
      _ ≤ 1 / 2 * |e| := mul_le_mul_of_nonneg_right hK (abs_nonneg _)
      _ = |e| / 2 := by ring
  have htri : |e| ≤ d + |numNewton f f' x₀ (n + 1) - p| := by
    calc |e| = |-(numNewton f f' x₀ (n + 1) - numNewton f f' x₀ n) +
          (numNewton f f' x₀ (n + 1) - p)| := by rw [he]; congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_neg])
  have h1 : |e| ≤ 2 * d := by linarith
  refine ⟨h1, ?_⟩
  calc _ ≤ K * e ^ 2 := hs
    _ = K * |e| ^ 2 := by rw [sq_abs]
    _ ≤ K * (2 * d) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) h1 2) hK0
    _ = 4 * K * d ^ 2 := by ring


/-! ### The trapezoidal rule and Simpson's rule -/

/-- Trapezoidal rule: with `n` panels of width `h = (b - a) / n`, nodes `xₖ = a + k h` and values
`fₖ = f(xₖ)`, the trapezoidal rule is `Tₙ(f) = h (f₀/2 + f₁ + f₂ + ⋯ + fₙ₋₁ + fₙ/2)`.

In Lean: the last value is written `f b`, which is `fₙ` for `n ≥ 1`. -/
@[book "def:trapezoidal-rule"]
noncomputable def numTrapezoid (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / n * (f a / 2 + ∑ k ∈ Finset.Ico 1 n, f (a + k * ((b - a) / n)) + f b / 2)

/-- Simpson's rule: for an even number `n` of panels,
`Sₙ(f) = h/3 (f₀ + 4f₁ + 2f₂ + 4f₃ + ⋯ + 2fₙ₋₂ + 4fₙ₋₁ + fₙ)`, with the weight 4 at the odd
nodes and the weight 2 at the even nodes inside `(a, b)`.

In Lean: the last value is written `f b`, which is `fₙ` for `n ≥ 1`. -/
@[book "def:simpson-rule"]
noncomputable def numSimpson (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / n / 3 *
    (f a + ∑ k ∈ Finset.Ico 1 n, (if Even k then 2 else 4) * f (a + k * ((b - a) / n)) + f b)

/-- A loop that starts with `s` and adds `u(k)` for `k = 1, ..., m`. -/
noncomputable def numLoopSum (u : ℕ → ℝ) (s : ℝ) : ℕ → ℝ
  | 0 => s
  | m + 1 => numLoopSum u s m + u (m + 1)

theorem numLoopSum_eq (u : ℕ → ℝ) (s : ℝ) (m : ℕ) :
    numLoopSum u s m = s + ∑ k ∈ Finset.Ico 1 (m + 1), u k := by
  induction m with
  | zero => simp [numLoopSum]
  | succ m ih =>
    rw [numLoopSum, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
    ring

/-- Trapezoidal rule:
1. given `f`, an interval `[a, b]` and a number `n ≥ 1` of panels
2. set `h = (b - a)/n` and `s = (f(a) + f(b))/2`
3. for `k = 1, ..., n - 1`
4. add `f(a + kh)` to `s`
5. return `h s`

In Lean: the loop of lines 3 and 4 is `numLoopSum`; `numTrapezoidAlg_eq` shows that the result
is `Tₙ(f)`. -/
@[book "alg:trapezoid"]
noncomputable def numTrapezoidAlg (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / n * numLoopSum (fun k => f (a + k * ((b - a) / n))) ((f a + f b) / 2) (n - 1)

/-- The trapezoidal rule as an algorithm gives `Tₙ(f)`. -/
theorem numTrapezoidAlg_eq (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    numTrapezoidAlg f a b n = numTrapezoid f a b n := by
  rw [numTrapezoidAlg, numLoopSum_eq, Nat.sub_add_cancel hn, numTrapezoid]
  ring

/-- Simpson's rule:
1. given `f`, an interval `[a, b]` and an even number `n ≥ 2` of panels
2. set `h = (b - a)/n` and `s = f(a) + f(b)`
3. for `k = 1, ..., n - 1`
4. add `4 f(a + kh)` to `s` if `k` is odd, and `2 f(a + kh)` if `k` is even
5. return `h s/3`

In Lean: the loop of lines 3 and 4 is `numLoopSum`; `numSimpsonAlg_eq` shows that the result is
`Sₙ(f)`. -/
@[book "alg:simpson"]
noncomputable def numSimpsonAlg (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / n *
    numLoopSum (fun k => (if Even k then 2 else 4) * f (a + k * ((b - a) / n))) (f a + f b)
      (n - 1) / 3

/-- Simpson's rule as an algorithm gives `Sₙ(f)`. -/
theorem numSimpsonAlg_eq (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    numSimpsonAlg f a b n = numSimpson f a b n := by
  rw [numSimpsonAlg, numLoopSum_eq, Nat.sub_add_cancel hn, numSimpson]
  ring

/-- The weights of the trapezoidal rule, panel by panel. -/
theorem num_trapezoid_weights (y : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    y 0 / 2 + ∑ k ∈ Finset.Ico 1 n, y k + y n / 2 =
      ∑ k ∈ Finset.range n, (y k + y (k + 1)) / 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
    ring
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, Finset.sum_range_succ, ← ih]
    ring

/-- The weights of Simpson's rule, double panel by double panel. -/
theorem num_simpson_weights (y : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    y 0 + ∑ k ∈ Finset.Ico 1 (2 * m), (if Even k then 2 else 4) * y k + y (2 * m) =
      ∑ j ∈ Finset.range m, (y (2 * j) + 4 * y (2 * j + 1) + y (2 * j + 2)) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : 1 ≤ 2 * m := by omega
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top h1, Finset.sum_range_succ, ← ih]
    have he : Even (2 * m) := even_two_mul m
    have ho : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)
    simp only [he, ho, ite_true, ite_false]
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring]
    ring

/-- The error on one panel: let `f''` be continuous on `[c, d]`, put `h = d - c` and
`w(t) = (t - c)(t - d)/2`. Then `∫_c^d f(t) dt - h/2 (f(c) + f(d)) = ∫_c^d w(t) f''(t) dt` and
`∫_c^d w(t) dt = -h³/12`.

In Lean: `c ≤ d`, and the derivatives are functions `f'` and `f''` with `HasDerivWithinAt` on
`[c, d]`. -/
@[book "lem:num-trapezoid-panel"]
theorem num_trapezoid_panel {f f' f'' : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hf : ∀ x ∈ Icc c d, HasDerivWithinAt f (f' x) (Icc c d) x)
    (hf' : ∀ x ∈ Icc c d, HasDerivWithinAt f' (f'' x) (Icc c d) x)
    (hc : ContinuousOn f'' (Icc c d)) :
    (∫ t in c..d, f t) - (d - c) / 2 * (f c + f d) =
        ∫ t in c..d, (t - c) * (t - d) / 2 * f'' t ∧
      ∫ t in c..d, (t - c) * (t - d) / 2 = -(d - c) ^ 3 / 12 := by
  have hcf : ContinuousOn f (Icc c d) := fun t ht => (hf t ht).continuousWithinAt
  have hcf' : ContinuousOn f' (Icc c d) := fun t ht => (hf' t ht).continuousWithinAt
  have hint : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc c d) →
      IntervalIntegrable g MeasureTheory.volume c d :=
    fun hg => (uIcc_of_le hcd ▸ hg).intervalIntegrable
  have hw : ContinuousOn (fun t => (t - c) * (t - d) / 2 * f'' t) (Icc c d) :=
    (by fun_prop : Continuous fun t : ℝ => (t - c) * (t - d) / 2).continuousOn.mul hc
  set Φ := fun t => (t - c) * (t - d) / 2 * f' t - (t - (c + d) / 2) * f t
  have hΦc : ContinuousOn Φ (Icc c d) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (by fun_prop : Continuous fun t : ℝ => (t - c) * (t - d) / 2).continuousOn.mul hcf'
    · exact (by fun_prop : Continuous fun t : ℝ => t - (c + d) / 2).continuousOn.mul hcf
  have hΦd : ∀ t ∈ Ioo c d, HasDerivWithinAt Φ ((t - c) * (t - d) / 2 * f'' t - f t) (Ioi t) t := by
    intro t ht
    have hn : Icc c d ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have h1 := (hf t (Ioo_subset_Icc_self ht)).hasDerivAt hn
    have h2 := (hf' t (Ioo_subset_Icc_self ht)).hasDerivAt hn
    have hw : HasDerivAt (fun t => (t - c) * (t - d) / 2) (t - (c + d) / 2) t :=
      ((((hasDerivAt_id' t).sub_const c).mul ((hasDerivAt_id' t).sub_const d)).div_const
        2).congr_deriv (by ring)
    have hv : HasDerivAt (fun t => t - (c + d) / 2) 1 t := (hasDerivAt_id' t).sub_const _
    exact ((hw.mul h2).sub (hv.mul h1)).hasDerivWithinAt.congr_deriv (by ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hcd hΦc hΦd
    (hint (hw.sub hcf))
  rw [intervalIntegral.integral_sub (hint hw) (hint hcf)] at hFTC
  refine ⟨?_, ?_⟩
  · simp only [Φ] at hFTC
    linarith
  · have hW : ∀ x ∈ uIcc c d, HasDerivAt (fun t => (t - c) ^ 3 / 6 - (d - c) * (t - c) ^ 2 / 4)
        ((x - c) * (x - d) / 2) x := by
      intro x _
      exact (((((hasDerivAt_id' x).sub_const c).pow 3).div_const 6).sub
        ((((hasDerivAt_id' x).sub_const c).pow 2).const_mul (d - c) |>.div_const 4)).congr_deriv
        (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hW
      ((by fun_prop : Continuous fun t : ℝ => (t - c) * (t - d) / 2).intervalIntegrable c d)]
    ring

/-- The nodes `a + k h` with `h = (b - a)/n` lie in `[a, b]` for `k ≤ n`. -/
theorem num_node_mem {a b : ℝ} {n k : ℕ} (hab : a ≤ b) (hn : 0 < n) (hk : k ≤ n) :
    a + k * ((b - a) / n) ∈ Icc a b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 ≤ (b - a) / n := div_nonneg (by linarith) hn'.le
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  refine ⟨by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], ?_⟩
  have : (k : ℝ) * ((b - a) / n) ≤ n * ((b - a) / n) := mul_le_mul_of_nonneg_right hk' hh
  rw [mul_div_cancel₀ _ hn'.ne'] at this
  linarith

/-- The last node is `b`. -/
theorem num_node_last {a b : ℝ} {n : ℕ} (hn : 0 < n) : a + n * ((b - a) / n) = b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

/-- The error of the trapezoidal rule is the sum of the errors of its panels. -/
theorem num_trapezoid_sub_integral {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hab : a ≤ b) (hn : 0 < n)
    (hf : ContinuousOn f (Icc a b)) :
    numTrapezoid f a b n - ∫ x in a..b, f x =
      ∑ k ∈ Finset.range n, ((b - a) / n / 2 * (f (a + k * ((b - a) / n)) +
        f (a + (k + 1 : ℕ) * ((b - a) / n))) -
        ∫ x in (a + k * ((b - a) / n))..(a + (k + 1 : ℕ) * ((b - a) / n)), f x) := by
  have hlast := num_node_last (a := a) (b := b) hn
  have hmem : ∀ k ≤ n, a + (k : ℝ) * ((b - a) / n) ∈ Icc a b :=
    fun k hk => num_node_mem hab hn hk
  rw [numTrapezoid]
  set h := (b - a) / n
  have hw := num_trapezoid_weights (fun k => f (a + k * h)) (n := n) hn
  simp only [Nat.cast_zero, zero_mul, add_zero, hlast] at hw
  have hI := intervalIntegral.sum_integral_adjacent_intervals (f := f)
    (μ := MeasureTheory.volume) (a := fun k : ℕ => a + k * h) (n := n) fun k hk =>
      (hf.mono (uIcc_subset_Icc (hmem k hk.le) (hmem (k + 1) hk))).intervalIntegrable
  simp only [Nat.cast_zero, zero_mul, add_zero, hlast] at hI
  rw [hw, ← hI, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Error of the trapezoidal rule: let `f''` be continuous on `[a, b]` with `|f''(x)| ≤ M₂` for
all `x`. Then `|Tₙ(f) - ∫_a^b f| ≤ (b - a) h² M₂ / 12`. If `f'' ≥ 0` on `[a, b]`, then
`Tₙ(f) ≥ ∫_a^b f`.

In Lean: `a ≤ b`, `n ≥ 1`, `h = (b - a) / n`, and the derivatives are functions `f'` and `f''`
with `HasDerivWithinAt` on `[a, b]`. -/
@[book "thm:trapezoidal-error"]
theorem num_trapezoidal_error {f f' f'' : ℝ → ℝ} {a b M₂ : ℝ} {n : ℕ} (hab : a ≤ b)
    (hn : 0 < n) (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x)
    (hc : ContinuousOn f'' (Icc a b)) (hM : ∀ x ∈ Icc a b, |f'' x| ≤ M₂) :
    |numTrapezoid f a b n - ∫ x in a..b, f x| ≤ (b - a) * ((b - a) / n) ^ 2 / 12 * M₂ ∧
      ((∀ x ∈ Icc a b, 0 ≤ f'' x) → ∫ x in a..b, f x ≤ numTrapezoid f a b n) := by
  have hcf : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousWithinAt
  have hE := num_trapezoid_sub_integral hab hn hcf
  set h := (b - a) / n with hh
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh0 : 0 ≤ h := div_nonneg (by linarith) hn'.le
  rw [hE]
  -- the error of panel `k`
  have hpanel : ∀ k ∈ Finset.range n,
      |h / 2 * (f (a + k * h) + f (a + (k + 1 : ℕ) * h)) -
          ∫ x in (a + k * h)..(a + (k + 1 : ℕ) * h), f x| ≤ h ^ 3 / 12 * M₂ ∧
        ((∀ x ∈ Icc a b, 0 ≤ f'' x) →
          0 ≤ h / 2 * (f (a + k * h) + f (a + (k + 1 : ℕ) * h)) -
            ∫ x in (a + k * h)..(a + (k + 1 : ℕ) * h), f x) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    set c := a + k * h
    set d := a + (k + 1 : ℕ) * h
    have hdc : d - c = h := by simp only [c, d]; push_cast; ring
    have hcd : c ≤ d := by linarith
    have hsub : Icc c d ⊆ Icc a b :=
      Icc_subset_Icc (num_node_mem hab hn hk'.le).1 (num_node_mem hab hn hk').2
    obtain ⟨h1, h2⟩ := num_trapezoid_panel hcd
      (fun x hx => (hf x (hsub hx)).mono hsub) (fun x hx => (hf' x (hsub hx)).mono hsub)
      (hc.mono hsub)
    rw [hdc] at h1 h2
    have hint : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc c d) →
        IntervalIntegrable g MeasureTheory.volume c d :=
      fun hg => (uIcc_of_le hcd ▸ hg).intervalIntegrable
    have hwc : Continuous fun t : ℝ => (t - c) * (t - d) / 2 := by fun_prop
    have hwle : ∀ t ∈ Icc c d, (t - c) * (t - d) / 2 ≤ 0 := fun t ht => by
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (sub_nonpos.mpr ht.2)
      linarith
    have heq : h / 2 * (f c + f d) - ∫ x in c..d, f x =
        -∫ t in c..d, (t - c) * (t - d) / 2 * f'' t := by linarith
    rw [heq, abs_neg]
    refine ⟨?_, fun h0 => ?_⟩
    · calc |∫ t in c..d, (t - c) * (t - d) / 2 * f'' t|
          ≤ ∫ t in c..d, |(t - c) * (t - d) / 2 * f'' t| :=
            intervalIntegral.abs_integral_le_integral_abs hcd
        _ ≤ ∫ t in c..d, -((t - c) * (t - d) / 2) * M₂ := by
          refine intervalIntegral.integral_mono_on hcd ?_ ?_ fun t ht => ?_
          · exact hint ((hwc.continuousOn.mul (hc.mono hsub)).abs)
          · exact hint (by fun_prop)
          · rw [abs_mul, abs_of_nonpos (hwle t ht)]
            exact mul_le_mul_of_nonneg_left (hM t (hsub ht)) (by linarith [hwle t ht])
        _ = h ^ 3 / 12 * M₂ := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, h2]
          ring
    · rw [neg_nonneg]
      have := intervalIntegral.integral_nonneg hcd (μ := MeasureTheory.volume) (f := fun t =>
        -((t - c) * (t - d) / 2 * f'' t)) fun t ht => by
          have := mul_nonpos_of_nonpos_of_nonneg (hwle t ht) (h0 t (hsub ht))
          linarith
      rw [intervalIntegral.integral_neg] at this
      linarith
  refine ⟨?_, fun h0 => ?_⟩
  · calc _ ≤ ∑ k ∈ Finset.range n, |h / 2 * (f (a + k * h) + f (a + (k + 1 : ℕ) * h)) -
          ∫ x in (a + k * h)..(a + (k + 1 : ℕ) * h), f x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, h ^ 3 / 12 * M₂ := Finset.sum_le_sum fun k hk => (hpanel k hk).1
      _ = (b - a) * h ^ 2 / 12 * M₂ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have : (n : ℝ) * h = b - a := by rw [hh, mul_div_cancel₀ _ hn'.ne']
        rw [← this]
        ring
  · have := Finset.sum_nonneg fun k hk => (hpanel k hk).2 h0
    linarith


/-! ### Error bounds through derivatives in `t` -/

/-- A primitive of a continuous function on `[a, b]`: `F(x) = ∫_a^x f`. -/
theorem num_primitive {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc a b) ∧ (∀ x ∈ Ioo a b, HasDerivAt F (f x) x) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∫ t in x..y, f t = F y - F x := by
  have hint : ∀ x ∈ Icc a b, IntervalIntegrable f MeasureTheory.volume a x := fun x hx =>
    (hf.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  refine ⟨fun x => ∫ t in a..x, f t, ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · have := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
      (a := a) (b := b) (f := f) (by rw [uIcc_of_le hab]; exact hf.integrableOn_Icc)
    rwa [uIcc_of_le hab] at this
  · exact intervalIntegral.integral_hasDerivAt_right (hint x (Ioo_subset_Icc_self hx))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) x hx)
      ((hf x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2))
  · exact (intervalIntegral.integral_interval_sub_left (hint y hy) (hint x hx)).symm

/-- The derivatives of `t ↦ g(c + t)` and `t ↦ g(c - t)` when `c ± t` lie in `(a, b)`. -/
theorem num_hasDerivAt_add_sub {g g' : ℝ → ℝ} {a b c t : ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (hp : c + t ∈ Ioo a b) (hm : c - t ∈ Ioo a b) :
    HasDerivAt (fun t => g (c + t)) (g' (c + t)) t ∧
      HasDerivAt (fun t => g (c - t)) (-g' (c - t)) t :=
  ⟨HasDerivAt.comp_const_add c t
      ((hg _ (Ioo_subset_Icc_self hp)).hasDerivAt (Icc_mem_nhds hp.1 hp.2)),
    HasDerivAt.comp_const_sub c t
      ((hg _ (Ioo_subset_Icc_self hm)).hasDerivAt (Icc_mem_nhds hm.1 hm.2))⟩

/-- The functions `t ↦ g(c + t)` and `t ↦ g(c - t)` are continuous on `[0, h]`. -/
theorem num_continuousOn_add_sub {g : ℝ → ℝ} {a b c h : ℝ} (hg : ContinuousOn g (Icc a b))
    (hac : a ≤ c - h) (hcb : c + h ≤ b) :
    ContinuousOn (fun t => g (c + t)) (Icc 0 h) ∧ ContinuousOn (fun t => g (c - t)) (Icc 0 h) :=
  ⟨hg.comp (by fun_prop : Continuous fun t : ℝ => c + t).continuousOn fun t ht =>
      show c + t ∈ Icc a b from ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩,
    hg.comp (by fun_prop : Continuous fun t : ℝ => c - t).continuousOn fun t ht =>
      show c - t ∈ Icc a b from ⟨by linarith [ht.2], by linarith [ht.1, ht.2]⟩⟩

/-- If `g(0) = 0` and `|g'(t)| ≤ (n + 1) C tⁿ` on `[0, h)`, then `|g(t)| ≤ C tⁿ⁺¹` on `[0, h]`. -/
theorem num_bound_step {g g' : ℝ → ℝ} {h C : ℝ} (n : ℕ) (hc : ContinuousOn g (Icc 0 h))
    (hd : ∀ t ∈ Ico 0 h, HasDerivAt g (g' t) t) (h0 : g 0 = 0)
    (hb : ∀ t ∈ Ico 0 h, |g' t| ≤ (n + 1) * C * t ^ n) :
    ∀ t ∈ Icc 0 h, |g t| ≤ C * t ^ (n + 1) := by
  have hB : ∀ t, HasDerivAt (fun t => C * t ^ (n + 1)) ((n + 1) * C * t ^ n) t := fun t => by
    have := (hasDerivAt_pow (n + 1) t).const_mul C
    rw [Nat.add_sub_cancel] at this
    convert this using 1
    push_cast
    ring
  intro t ht
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g) (f' := g')
    (B := fun t => C * t ^ (n + 1)) (B' := fun t => (n + 1) * C * t ^ n) hc
    (fun t ht => (hd t ht).hasDerivWithinAt) (by simp [h0]) hB
    (fun t ht => by simpa [Real.norm_eq_abs] using hb t ht) ht
  simpa [Real.norm_eq_abs] using this

/-- Simpson's rule on one double panel: if `|f⁽⁴⁾| ≤ M₄` on `[a, b]` and
`[c - h, c + h] ⊆ [a, b]`, then the error of `h/3 (f(c - h) + 4f(c) + f(c + h))` is at most
`h⁵ M₄ / 90`. -/
theorem num_simpson_panel {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {a b c h M₄ : ℝ} (hh : 0 ≤ h)
    (hac : a ≤ c - h) (hcb : c + h ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f₁ x) (Icc a b) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivWithinAt f₁ (f₂ x) (Icc a b) x)
    (hf₂ : ∀ x ∈ Icc a b, HasDerivWithinAt f₂ (f₃ x) (Icc a b) x)
    (hf₃ : ∀ x ∈ Icc a b, HasDerivWithinAt f₃ (f₄ x) (Icc a b) x)
    (hM : ∀ x ∈ Icc a b, |f₄ x| ≤ M₄) :
    |h / 3 * (f (c - h) + 4 * f c + f (c + h)) - ∫ x in (c - h)..(c + h), f x| ≤
      h ^ 5 / 90 * M₄ := by
  rcases hh.eq_or_lt with rfl | hh
  · simp
  have hab : a ≤ b := by linarith
  have hcont : ∀ {g g' : ℝ → ℝ}, (∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x) →
      ContinuousOn g (Icc a b) := fun hg x hx => (hg x hx).continuousWithinAt
  have hcf := hcont hf
  have hcf₁ := hcont hf₁
  have hcf₂ := hcont hf₂
  obtain ⟨F, hFc, hFd, hFi⟩ := num_primitive hab hcf
  have hp : ∀ t ∈ Icc 0 h, c + t ∈ Icc a b ∧ c - t ∈ Icc a b := fun t ht =>
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have hpi : ∀ t ∈ Ico 0 h, c + t ∈ Ioo a b ∧ c - t ∈ Ioo a b := fun t ht =>
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have hd : ∀ {g g' : ℝ → ℝ}, (∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x) →
      ∀ t ∈ Ico 0 h, HasDerivAt (fun t => g (c + t)) (g' (c + t)) t ∧
        HasDerivAt (fun t => g (c - t)) (-g' (c - t)) t :=
    fun hg t ht => num_hasDerivAt_add_sub hg (hpi t ht).1 (hpi t ht).2
  have hcc : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc a b) →
      ContinuousOn (fun t => g (c + t)) (Icc 0 h) ∧ ContinuousOn (fun t => g (c - t)) (Icc 0 h) :=
    fun hg => num_continuousOn_add_sub hg hac hcb
  have hid : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t / 3) (1 / 3) t :=
    fun t => (hasDerivAt_id' t).div_const 3
  have hL : ∀ t ∈ Icc 0 h, |f₃ (c + t) - f₃ (c - t)| ≤ M₄ * (2 * t) := fun t ht => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf₃
      (fun z hz => by rw [Real.norm_eq_abs]; exact hM z hz) (convex_Icc a b) (hp t ht).2
      (hp t ht).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show c + t - (c - t) = 2 * t by ring,
      abs_of_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ 2 * t)] at this
    exact this
  -- `G''(t)` with `G'''(t) = -(t/3) (f'''(c + t) - f'''(c - t))`
  have h2 := num_bound_step (C := 2 / 9 * M₄) 2
    (g := fun t => 1 / 3 * (f₁ (c + t) - f₁ (c - t)) - t / 3 * (f₂ (c + t) + f₂ (c - t)))
    (g' := fun t => -(t / 3) * (f₃ (c + t) - f₃ (c - t)))
    ((continuousOn_const.mul ((hcc hcf₁).1.sub (hcc hcf₁).2)).sub
      ((continuousOn_id.div_const 3).mul ((hcc hcf₂).1.add (hcc hcf₂).2)))
    (fun t ht => by
      obtain ⟨e1, e2⟩ := hd hf₁ t ht
      obtain ⟨e3, e4⟩ := hd hf₂ t ht
      exact (((e1.fun_sub e2).const_mul (1 / 3)).fun_sub
        ((hid t).fun_mul (e3.fun_add e4))).congr_deriv (by ring))
    (by simp only [add_zero, sub_zero, zero_div, zero_mul]; ring)
    (fun t ht => by
      have k := mul_le_mul_of_nonneg_left (hL t (Ico_subset_Icc_self ht))
        (by linarith [ht.1] : (0 : ℝ) ≤ t / 3)
      rw [abs_mul, abs_neg, abs_of_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ t / 3)]
      push_cast
      nlinarith [k])
  -- `G'(t)`
  have h1 := num_bound_step (C := 1 / 18 * M₄) 3
    (g := fun t => f (c + t) + f (c - t) - 1 / 3 * (f (c - t) + 4 * f c + f (c + t)) -
      t / 3 * (f₁ (c + t) - f₁ (c - t)))
    (g' := fun t => 1 / 3 * (f₁ (c + t) - f₁ (c - t)) - t / 3 * (f₂ (c + t) + f₂ (c - t)))
    ((((hcc hcf).1.add (hcc hcf).2).sub (continuousOn_const.mul
      (((hcc hcf).2.add continuousOn_const).add (hcc hcf).1))).sub
      ((continuousOn_id.div_const 3).mul ((hcc hcf₁).1.sub (hcc hcf₁).2)))
    (fun t ht => by
      obtain ⟨d1, d2⟩ := hd hf t ht
      obtain ⟨e1, e2⟩ := hd hf₁ t ht
      exact (((d1.fun_add d2).fun_sub (((d2.add_const (4 * f c)).fun_add d1).const_mul (1 / 3))).sub
        ((hid t).fun_mul (e1.fun_sub e2))).congr_deriv (by ring))
    (by simp only [add_zero, sub_zero, zero_div, zero_mul]; ring)
    (fun t ht => by
      exact (h2 t (Ico_subset_Icc_self ht)).trans (le_of_eq (by push_cast; ring)))
  -- `G(t)`
  have h0 := num_bound_step (C := 1 / 90 * M₄) 4
    (g := fun t => F (c + t) - F (c - t) - t / 3 * (f (c - t) + 4 * f c + f (c + t)))
    (g' := fun t => f (c + t) + f (c - t) - 1 / 3 * (f (c - t) + 4 * f c + f (c + t)) -
      t / 3 * (f₁ (c + t) - f₁ (c - t)))
    (((hcc hFc).1.sub (hcc hFc).2).sub ((continuousOn_id.div_const 3).mul
      (((hcc hcf).2.add continuousOn_const).add (hcc hcf).1)))
    (fun t ht => by
      obtain ⟨d1, d2⟩ := hd hf t ht
      have F1 := HasDerivAt.comp_const_add c t (hFd _ (hpi t ht).1)
      have F2 := HasDerivAt.comp_const_sub c t (hFd _ (hpi t ht).2)
      exact ((F1.fun_sub F2).fun_sub
        ((hid t).fun_mul ((d2.add_const (4 * f c)).fun_add d1))).congr_deriv (by ring))
    (by simp only [add_zero, sub_zero, zero_div, zero_mul]; ring)
    (fun t ht => by
      exact (h1 t (Ico_subset_Icc_self ht)).trans (le_of_eq (by push_cast; ring)))
  have hx : c - h ∈ Icc a b := (hp h ⟨hh.le, le_rfl⟩).2
  have hy : c + h ∈ Icc a b := (hp h ⟨hh.le, le_rfl⟩).1
  rw [hFi _ hx _ hy]
  calc _ = |F (c + h) - F (c - h) - h / 3 * (f (c - h) + 4 * f c + f (c + h))| :=
        abs_sub_comm _ _
    _ ≤ _ := h0 h ⟨hh.le, le_rfl⟩
    _ = _ := by ring

/-- Error of Simpson's rule: let `f` have four derivatives on `[a, b]`, with `|f⁽⁴⁾(x)| ≤ M₄`
for all `x`, and let `n` be even. Then `|Sₙ(f) - ∫_a^b f| ≤ (b - a) h⁴ M₄ / 180`.

In Lean: `a ≤ b`, `n ≥ 1`, `h = (b - a) / n`, and the derivatives are functions `f₁`, `f₂`,
`f₃`, `f₄` with `HasDerivWithinAt` on `[a, b]`; the integral is Mathlib's interval integral. -/
@[book "thm:simpson-error"]
theorem num_simpson_error {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {a b M₄ : ℝ} {n : ℕ} (hab : a ≤ b)
    (hn : 0 < n) (hev : Even n)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f₁ x) (Icc a b) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivWithinAt f₁ (f₂ x) (Icc a b) x)
    (hf₂ : ∀ x ∈ Icc a b, HasDerivWithinAt f₂ (f₃ x) (Icc a b) x)
    (hf₃ : ∀ x ∈ Icc a b, HasDerivWithinAt f₃ (f₄ x) (Icc a b) x)
    (hM : ∀ x ∈ Icc a b, |f₄ x| ≤ M₄) :
    |numSimpson f a b n - ∫ x in a..b, f x| ≤ (b - a) * ((b - a) / n) ^ 4 / 180 * M₄ := by
  have hcf : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousWithinAt
  obtain ⟨m, rfl⟩ := hev
  rw [show m + m = 2 * m by ring] at hn ⊢
  have hm : 1 ≤ m := by omega
  have hlast := num_node_last (a := a) (b := b) hn
  have hmem : ∀ k ≤ 2 * m, a + (k : ℝ) * ((b - a) / (2 * m : ℕ)) ∈ Icc a b :=
    fun k hk => num_node_mem hab hn hk
  rw [numSimpson]
  set h := (b - a) / ((2 * m : ℕ) : ℝ) with hh
  have hh0 : 0 ≤ h := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hS := num_simpson_weights (fun k => f (a + k * h)) hm
  simp only [Nat.cast_zero, zero_mul, add_zero, hlast] at hS
  have hI := intervalIntegral.sum_integral_adjacent_intervals (f := f)
    (μ := MeasureTheory.volume) (a := fun j : ℕ => a + ((2 * j : ℕ) : ℝ) * h) (n := m)
    fun k hk => (hcf.mono (uIcc_subset_Icc (hmem (2 * k) (by omega))
      (hmem (2 * (k + 1)) (by omega)))).intervalIntegrable
  simp only [mul_zero, Nat.cast_zero, zero_mul, add_zero, hlast, mul_add, mul_one] at hI
  rw [hS, ← hI, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ j ∈ Finset.range m, |h / 3 * (f (a + ((2 * j : ℕ) : ℝ) * h) +
          4 * f (a + ((2 * j + 1 : ℕ) : ℝ) * h) + f (a + ((2 * j + 2 : ℕ) : ℝ) * h)) -
          ∫ x in (a + ((2 * j : ℕ) : ℝ) * h)..(a + ((2 * j + 2 : ℕ) : ℝ) * h), f x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range m, h ^ 5 / 90 * M₄ := Finset.sum_le_sum fun j hj => by
        have hj' := Finset.mem_range.mp hj
        have e1 : a + ((2 * j + 1 : ℕ) : ℝ) * h - h = a + ((2 * j : ℕ) : ℝ) * h := by
          push_cast; ring
        have e2 : a + ((2 * j + 1 : ℕ) : ℝ) * h + h = a + ((2 * j + 2 : ℕ) : ℝ) * h := by
          push_cast; ring
        have P := num_simpson_panel (c := a + ((2 * j + 1 : ℕ) : ℝ) * h) hh0
          (by rw [e1]; exact (hmem (2 * j) (by omega)).1)
          (by rw [e2]; exact (hmem (2 * j + 2) (by omega)).2) hf hf₁ hf₂ hf₃ hM
        rw [e1, e2] at P
        exact P
    _ = (b - a) * h ^ 4 / 180 * M₄ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have : b - a = 2 * m * h := by rw [← hlast]; push_cast; ring
        rw [this]
        ring

/-- The third step for one panel of the trapezoidal rule: a bound on a combination of `f'`,
`f''` and `f'''` at `m ± t`. -/
theorem num_expansion_third {f₁ f₂ f₃ f₄ : ℝ → ℝ} {a b m s M₄ : ℝ} (hac : a ≤ m - s)
    (hdb : m + s ≤ b)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivWithinAt f₁ (f₂ x) (Icc a b) x)
    (hf₂ : ∀ x ∈ Icc a b, HasDerivWithinAt f₂ (f₃ x) (Icc a b) x)
    (hf₃ : ∀ x ∈ Icc a b, HasDerivWithinAt f₃ (f₄ x) (Icc a b) x)
    (hM : ∀ x ∈ Icc a b, |f₄ x| ≤ M₄) :
    ∀ t ∈ Icc 0 s, |1 / 3 * (f₁ (m + t) - f₁ (m - t)) - t / 3 * (f₂ (m + t) + f₂ (m - t)) -
      t ^ 2 / 3 * (f₃ (m + t) - f₃ (m - t))| ≤ 8 / 9 * M₄ * t ^ (2 + 1) := by
  have hcont : ∀ {g g' : ℝ → ℝ}, (∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x) →
      ContinuousOn g (Icc a b) := fun hg x hx => (hg x hx).continuousWithinAt
  have hp : ∀ t ∈ Icc 0 s, m + t ∈ Icc a b ∧ m - t ∈ Icc a b := fun t ht =>
    ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩,
      ⟨by linarith [ht.2], by linarith [ht.1, ht.2]⟩⟩
  have hpi : ∀ t ∈ Ico 0 s, m + t ∈ Ioo a b ∧ m - t ∈ Ioo a b := fun t ht =>
    ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩,
      ⟨by linarith [ht.2], by linarith [ht.1, ht.2]⟩⟩
  have hd : ∀ {g g' : ℝ → ℝ}, (∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x) →
      ∀ t ∈ Ico 0 s, HasDerivAt (fun t => g (m + t)) (g' (m + t)) t ∧
        HasDerivAt (fun t => g (m - t)) (-g' (m - t)) t :=
    fun hg t ht => num_hasDerivAt_add_sub hg (hpi t ht).1 (hpi t ht).2
  have hcc : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc a b) →
      ContinuousOn (fun t => g (m + t)) (Icc 0 s) ∧ ContinuousOn (fun t => g (m - t)) (Icc 0 s) :=
    fun hg => num_continuousOn_add_sub hg hac hdb
  have hid : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t / 3) (1 / 3) t :=
    fun t => (hasDerivAt_id' t).div_const 3
  have hsq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 / 3) (2 * t / 3) t := fun t => by
    exact ((hasDerivAt_pow 2 t).div_const 3).congr_deriv (by norm_num)
  have hL : ∀ t ∈ Icc 0 s, |f₃ (m + t) - f₃ (m - t)| ≤ M₄ * (2 * t) := fun t ht => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf₃
      (fun z hz => by rw [Real.norm_eq_abs]; exact hM z hz) (convex_Icc a b) (hp t ht).2
      (hp t ht).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show m + t - (m - t) = 2 * t by ring,
      abs_of_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ 2 * t)] at this
    exact this
  have hM' : ∀ t ∈ Icc 0 s, |f₄ (m + t) + f₄ (m - t)| ≤ 2 * M₄ := fun t ht =>
    (abs_add_le _ _).trans (by linarith [hM _ (hp t ht).1, hM _ (hp t ht).2])
  have hc1 := hcc (hcont hf₁)
  have hc2 := hcc (hcont hf₂)
  have hc3 := hcc (hcont hf₃)
  exact num_bound_step (C := 8 / 9 * M₄) 2
    (g := fun t => 1 / 3 * (f₁ (m + t) - f₁ (m - t)) - t / 3 * (f₂ (m + t) + f₂ (m - t)) -
      t ^ 2 / 3 * (f₃ (m + t) - f₃ (m - t)))
    (g' := fun t => -t * (f₃ (m + t) - f₃ (m - t)) - t ^ 2 / 3 * (f₄ (m + t) + f₄ (m - t)))
    (((continuousOn_const.mul (hc1.1.sub hc1.2)).sub
      ((continuousOn_id.div_const 3).mul (hc2.1.add hc2.2))).sub
      (((continuousOn_id.pow 2).div_const 3).mul (hc3.1.sub hc3.2)))
    (fun t ht => by
      obtain ⟨e1, e2⟩ := hd hf₁ t ht
      obtain ⟨e3, e4⟩ := hd hf₂ t ht
      obtain ⟨e5, e6⟩ := hd hf₃ t ht
      exact ((((e1.fun_sub e2).const_mul (1 / 3)).fun_sub ((hid t).fun_mul (e3.fun_add e4))).sub
        ((hsq t).fun_mul (e5.fun_sub e6))).congr_deriv (by ring))
    (by simp only [add_zero, sub_zero, zero_div, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]; ring)
    (fun t ht => by
      have ht0 : (0 : ℝ) ≤ t := ht.1
      have k3 := abs_add_le (-t * (f₃ (m + t) - f₃ (m - t)))
        (-(t ^ 2 / 3 * (f₄ (m + t) + f₄ (m - t))))
      rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_mul, abs_neg, abs_of_nonneg ht0,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 / 3)] at k3
      have k4 := mul_le_mul_of_nonneg_left (hL t (Ico_subset_Icc_self ht)) ht0
      have k5 := mul_le_mul_of_nonneg_left (hM' t (Ico_subset_Icc_self ht))
        (by positivity : (0 : ℝ) ≤ t ^ 2 / 3)
      push_cast
      nlinarith [k3, k4, k5])

/-- The second step for one panel of the trapezoidal rule: a bound on a combination of `f'`
and `f''` at `m ± t`. -/
theorem num_expansion_second {f₁ f₂ f₃ : ℝ → ℝ} {a b m s M₄ : ℝ} (hac : a ≤ m - s)
    (hdb : m + s ≤ b)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivWithinAt f₁ (f₂ x) (Icc a b) x)
    (hf₂ : ∀ x ∈ Icc a b, HasDerivWithinAt f₂ (f₃ x) (Icc a b) x)
    (h3 : ∀ t ∈ Icc 0 s, |1 / 3 * (f₁ (m + t) - f₁ (m - t)) - t / 3 * (f₂ (m + t) + f₂ (m - t)) -
      t ^ 2 / 3 * (f₃ (m + t) - f₃ (m - t))| ≤ 8 / 9 * M₄ * t ^ (2 + 1)) :
    ∀ t ∈ Icc 0 s, |t / 3 * (f₁ (m + t) - f₁ (m - t)) - t ^ 2 / 3 * (f₂ (m + t) + f₂ (m - t))| ≤
      2 / 9 * M₄ * t ^ (3 + 1) := by
  have hcont : ∀ {g g' : ℝ → ℝ}, (∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x) →
      ContinuousOn g (Icc a b) := fun hg x hx => (hg x hx).continuousWithinAt
  have hpi : ∀ t ∈ Ico 0 s, m + t ∈ Ioo a b ∧ m - t ∈ Ioo a b := fun t ht =>
    ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩,
      ⟨by linarith [ht.2], by linarith [ht.1, ht.2]⟩⟩
  have hd : ∀ {g g' : ℝ → ℝ}, (∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x) →
      ∀ t ∈ Ico 0 s, HasDerivAt (fun t => g (m + t)) (g' (m + t)) t ∧
        HasDerivAt (fun t => g (m - t)) (-g' (m - t)) t :=
    fun hg t ht => num_hasDerivAt_add_sub hg (hpi t ht).1 (hpi t ht).2
  have hc1 := num_continuousOn_add_sub (hcont hf₁) hac hdb
  have hc2 := num_continuousOn_add_sub (hcont hf₂) hac hdb
  have hid : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t / 3) (1 / 3) t :=
    fun t => (hasDerivAt_id' t).div_const 3
  have hsq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 / 3) (2 * t / 3) t := fun t => by
    exact ((hasDerivAt_pow 2 t).div_const 3).congr_deriv (by norm_num)
  exact num_bound_step (C := 2 / 9 * M₄) 3
    (g := fun t => t / 3 * (f₁ (m + t) - f₁ (m - t)) - t ^ 2 / 3 * (f₂ (m + t) + f₂ (m - t)))
    (g' := fun t => 1 / 3 * (f₁ (m + t) - f₁ (m - t)) - t / 3 * (f₂ (m + t) + f₂ (m - t)) -
      t ^ 2 / 3 * (f₃ (m + t) - f₃ (m - t)))
    (((continuousOn_id.div_const 3).mul (hc1.1.sub hc1.2)).sub
      (((continuousOn_id.pow 2).div_const 3).mul (hc2.1.add hc2.2)))
    (fun t ht => by
      obtain ⟨e1, e2⟩ := hd hf₁ t ht
      obtain ⟨e3, e4⟩ := hd hf₂ t ht
      exact (((hid t).fun_mul (e1.fun_sub e2)).fun_sub
        ((hsq t).fun_mul (e3.fun_add e4))).congr_deriv (by ring))
    (by simp only [add_zero, sub_zero, zero_div, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow])
    (fun t ht => by
      exact (h3 t (Ico_subset_Icc_self ht)).trans (le_of_eq (by push_cast; ring)))

/-- The first step for one panel of the trapezoidal rule: a bound on a combination of a
primitive `F` of `f`, of `f` and of `f'` at `m ± t`. -/
theorem num_expansion_first {f F f₁ f₂ : ℝ → ℝ} {a b m s M₄ : ℝ} (hac : a ≤ m - s)
    (hdb : m + s ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f₁ x) (Icc a b) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivWithinAt f₁ (f₂ x) (Icc a b) x)
    (hFc : ContinuousOn F (Icc a b)) (hFd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (h2 : ∀ t ∈ Icc 0 s,
      |t / 3 * (f₁ (m + t) - f₁ (m - t)) - t ^ 2 / 3 * (f₂ (m + t) + f₂ (m - t))| ≤
        2 / 9 * M₄ * t ^ (3 + 1)) :
    ∀ t ∈ Icc 0 s, |t * (f (m + t) + f (m - t)) - (F (m + t) - F (m - t)) -
      t ^ 2 / 3 * (f₁ (m + t) - f₁ (m - t))| ≤ 2 / 45 * M₄ * t ^ (4 + 1) := by
  have hcont : ∀ {g g' : ℝ → ℝ}, (∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x) →
      ContinuousOn g (Icc a b) := fun hg x hx => (hg x hx).continuousWithinAt
  have hpi : ∀ t ∈ Ico 0 s, m + t ∈ Ioo a b ∧ m - t ∈ Ioo a b := fun t ht =>
    ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩,
      ⟨by linarith [ht.2], by linarith [ht.1, ht.2]⟩⟩
  have hd : ∀ {g g' : ℝ → ℝ}, (∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x) →
      ∀ t ∈ Ico 0 s, HasDerivAt (fun t => g (m + t)) (g' (m + t)) t ∧
        HasDerivAt (fun t => g (m - t)) (-g' (m - t)) t :=
    fun hg t ht => num_hasDerivAt_add_sub hg (hpi t ht).1 (hpi t ht).2
  have hc0 := num_continuousOn_add_sub (hcont hf) hac hdb
  have hc1 := num_continuousOn_add_sub (hcont hf₁) hac hdb
  have hcF := num_continuousOn_add_sub hFc hac hdb
  have hsq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 / 3) (2 * t / 3) t := fun t => by
    exact ((hasDerivAt_pow 2 t).div_const 3).congr_deriv (by norm_num)
  exact num_bound_step (C := 2 / 45 * M₄) 4
    (g := fun t => t * (f (m + t) + f (m - t)) - (F (m + t) - F (m - t)) -
      t ^ 2 / 3 * (f₁ (m + t) - f₁ (m - t)))
    (g' := fun t => t / 3 * (f₁ (m + t) - f₁ (m - t)) - t ^ 2 / 3 * (f₂ (m + t) + f₂ (m - t)))
    (((continuousOn_id.mul (hc0.1.add hc0.2)).sub (hcF.1.sub hcF.2)).sub
      (((continuousOn_id.pow 2).div_const 3).mul (hc1.1.sub hc1.2)))
    (fun t ht => by
      obtain ⟨d1, d2⟩ := hd hf t ht
      obtain ⟨e1, e2⟩ := hd hf₁ t ht
      have F1 := HasDerivAt.comp_const_add m t (hFd _ (hpi t ht).1)
      have F2 := HasDerivAt.comp_const_sub m t (hFd _ (hpi t ht).2)
      exact ((((hasDerivAt_id' t).fun_mul (d1.fun_add d2)).fun_sub (F1.fun_sub F2)).sub
        ((hsq t).fun_mul (e1.fun_sub e2))).congr_deriv (by ring))
    (by simp only [add_zero, sub_zero, zero_div, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]; ring)
    (fun t ht => by
      exact (h2 t (Ico_subset_Icc_self ht)).trans (le_of_eq (by push_cast; ring)))

/-- One panel of the trapezoidal rule, with the leading term of its error. -/
theorem num_trapezoid_expansion_panel {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {a b c d M₄ : ℝ} (hcd : c ≤ d)
    (hac : a ≤ c) (hdb : d ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f₁ x) (Icc a b) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivWithinAt f₁ (f₂ x) (Icc a b) x)
    (hf₂ : ∀ x ∈ Icc a b, HasDerivWithinAt f₂ (f₃ x) (Icc a b) x)
    (hf₃ : ∀ x ∈ Icc a b, HasDerivWithinAt f₃ (f₄ x) (Icc a b) x)
    (hM : ∀ x ∈ Icc a b, |f₄ x| ≤ M₄) :
    |(d - c) / 2 * (f c + f d) - (∫ x in c..d, f x) - (d - c) ^ 2 / 12 * (f₁ d - f₁ c)| ≤
      (d - c) ^ 5 / 720 * M₄ := by
  obtain ⟨m, s, rfl, rfl⟩ : ∃ m s, c = m - s ∧ d = m + s :=
    ⟨(c + d) / 2, (d - c) / 2, by ring, by ring⟩
  rw [show m + s - (m - s) = 2 * s by ring]
  have hs : 0 ≤ s := by linarith
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have hab : a ≤ b := by linarith
  obtain ⟨F, hFc, hFd, hFi⟩ := num_primitive hab fun x hx => (hf x hx).continuousWithinAt
  have hp : ∀ t ∈ Icc 0 s, m + t ∈ Icc a b ∧ m - t ∈ Icc a b := fun t ht =>
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have h1 := num_expansion_first hac hdb hf hf₁ hFc hFd
    (num_expansion_second hac hdb hf₁ hf₂ (num_expansion_third hac hdb hf₁ hf₂ hf₃ hM))
  have hx : m - s ∈ Icc a b := (hp s ⟨hs.le, le_rfl⟩).2
  have hy : m + s ∈ Icc a b := (hp s ⟨hs.le, le_rfl⟩).1
  rw [hFi _ hx _ hy]
  calc _ = |s * (f (m + s) + f (m - s)) - (F (m + s) - F (m - s)) -
          s ^ 2 / 3 * (f₁ (m + s) - f₁ (m - s))| := by congr 1; ring
    _ ≤ _ := h1 s ⟨hs.le, le_rfl⟩
    _ = _ := by ring

/-- The leading term of the trapezoidal error: let `f` have four derivatives on `[a, b]`, with
`|f⁽⁴⁾(x)| ≤ M₄` for all `x`. Then
`|Tₙ(f) - ∫_a^b f - h²/12 (f'(b) - f'(a))| ≤ (b - a) h⁴ M₄ / 288`.

In Lean: `a ≤ b`, `n ≥ 1`, `h = (b - a) / n`, and the derivatives are functions `f₁`, `f₂`,
`f₃`, `f₄` with `HasDerivWithinAt` on `[a, b]`; the integral is Mathlib's interval integral. -/
@[book "prop:num-trapezoid-expansion"]
theorem num_trapezoid_expansion {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {a b M₄ : ℝ} {n : ℕ} (hab : a ≤ b)
    (hn : 0 < n)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f₁ x) (Icc a b) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivWithinAt f₁ (f₂ x) (Icc a b) x)
    (hf₂ : ∀ x ∈ Icc a b, HasDerivWithinAt f₂ (f₃ x) (Icc a b) x)
    (hf₃ : ∀ x ∈ Icc a b, HasDerivWithinAt f₃ (f₄ x) (Icc a b) x)
    (hM : ∀ x ∈ Icc a b, |f₄ x| ≤ M₄) :
    |numTrapezoid f a b n - (∫ x in a..b, f x) - ((b - a) / n) ^ 2 / 12 * (f₁ b - f₁ a)| ≤
      (b - a) * ((b - a) / n) ^ 4 / 288 * M₄ := by
  have hcf : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousWithinAt
  have hE := num_trapezoid_sub_integral hab hn hcf
  have hlast := num_node_last (a := a) (b := b) hn
  have hmem : ∀ k ≤ n, a + (k : ℝ) * ((b - a) / n) ∈ Icc a b :=
    fun k hk => num_node_mem hab hn hk
  have hM0 : 0 ≤ M₄ := (abs_nonneg _).trans (hM a (left_mem_Icc.2 hab))
  set h := (b - a) / n with hh
  have hh0 : 0 ≤ h := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have htel := Finset.sum_range_sub (fun k : ℕ => f₁ (a + k * h)) n
  simp only [Nat.cast_zero, zero_mul, add_zero, hlast] at htel
  rw [hE, ← htel, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k ∈ Finset.range n, |h / 2 * (f (a + k * h) + f (a + (k + 1 : ℕ) * h)) -
          (∫ x in (a + k * h)..(a + (k + 1 : ℕ) * h), f x) -
          h ^ 2 / 12 * (f₁ (a + (k + 1 : ℕ) * h) - f₁ (a + k * h))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, h ^ 5 / 288 * M₄ := Finset.sum_le_sum fun k hk => by
        have hk' := Finset.mem_range.mp hk
        have hdc : a + ((k + 1 : ℕ) : ℝ) * h - (a + (k : ℝ) * h) = h := by push_cast; ring
        have P := num_trapezoid_expansion_panel (c := a + (k : ℝ) * h)
          (d := a + ((k + 1 : ℕ) : ℝ) * h) (by rw [← sub_nonneg, hdc]; exact hh0)
          (hmem k hk'.le).1 (hmem (k + 1) hk').2 hf hf₁ hf₂ hf₃ hM
        rw [hdc] at P
        refine P.trans ?_
        have := mul_nonneg (pow_nonneg hh0 5) hM0
        linarith
    _ = (b - a) * h ^ 4 / 288 * M₄ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have : b - a = n * h := by rw [← hlast]; ring
        rw [this]
        ring


/-! ### Romberg's method -/

/-- The first column `R(k, 0)` of Romberg's table: `R(0, 0) = h (f(a) + f(b))/2` with
`h = b - a`, and `R(k, 0) = R(k-1, 0)/2 + h ∑ f(a + ih)` over odd `i` with `0 < i < 2^k`, with
`h = (b - a)/2^k`. The odd `i` are written `2i + 1` with `i < 2^(k-1)`. -/
noncomputable def numRombergFirst (f : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ
  | 0 => (b - a) * (f a + f b) / 2
  | k + 1 => numRombergFirst f a b k / 2 +
      (b - a) / 2 ^ (k + 1) *
        ∑ i ∈ Finset.range (2 ^ k), f (a + (2 * i + 1) * ((b - a) / 2 ^ (k + 1)))

/-- Romberg's method:
1. given `f`, an interval `[a, b]` and a number `m` of rows
2. set `h = b - a` and `R(0, 0) = h (f(a) + f(b))/2`
3. for `k = 1, ..., m`
4. set `h = h/2` and `R(k, 0) = R(k-1, 0)/2 + h ∑ f(a + ih)` over odd `i` with `0 < i < 2^k`
5. for `j = 1, ..., k`
6. set `R(k, j) = R(k, j-1) + (R(k, j-1) - R(k-1, j-1))/(4^j - 1)`
7. return the table `R`

In Lean: the table is the function `numRomberg f a b` of `k` and `j`, defined for all `k` and
`j`; the rows `k ≤ m` with `j ≤ k` are the table of the book. The first column is
`numRombergFirst`. Entries with `j > k` are not part of the table and are set to `0`. -/
@[book "alg:romberg"]
noncomputable def numRomberg (f : ℝ → ℝ) (a b : ℝ) : ℕ → ℕ → ℝ
  | k, 0 => numRombergFirst f a b k
  | 0, _ + 1 => 0
  | k + 1, j + 1 => numRomberg f a b (k + 1) j +
      (numRomberg f a b (k + 1) j - numRomberg f a b k j) / (4 ^ (j + 1) - 1)

end Math3.N1
