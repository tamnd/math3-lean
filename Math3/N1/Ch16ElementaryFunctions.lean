/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.Order.Floor
import Math3.N1.Ch03Completeness
import Math3.N1.Ch04Series

/-!
# N1 Chapter 16: The elementary functions

This module states and proves the results of Chapter 16 of the volume N1.

* The book defines `exp`, `sin`, `cos`, `sinh` and `cosh` by their series, `ln` as the inverse of
  `exp`, and `π` as twice the first zero of `cos`. Each of these definitions is a `def` here, with
  a theorem that it equals the Mathlib function (`Real.exp`, `Real.log`, `Real.sin`, `Real.cos`,
  `Real.sinh`, `Real.cosh`, `Real.pi`). The results are then stated for the Mathlib functions.
* The derivative is Mathlib's `deriv` and the integral is the interval integral `∫ t in a..b`.
* The exponential function: the addition rule, sign and order, `exp 1 = e`, the derivative and
  the image. The logarithm, its rules, its derivative and the integral `ln x = ∫₁ˣ dt/t`.
* Real powers `a ^ x = exp (x ln a)` and their rules, and the growth of `exp` and `ln`.
* Sine and cosine: derivatives, Pythagoras, the addition formulas, the number `π`, the periods
  and zeros, and the unit circle. The tangent, the arctangent and the series of Leibniz.
* The algorithms for `exp` and `sin` by range reduction and the series, with the identities
  that make them correct.
* The hyperbolic functions, and the irrationality of `e` and of `π`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Filter Topology Real
open scoped Nat

/-! ### The exponential function -/

/-- The exponential function `exp : ℝ → ℝ` is
`exp x = ∑_{n=0}^∞ xⁿ / n! = 1 + x + x²/2 + x³/6 + x⁴/24 + ⋯`.

In Lean: the sum is Mathlib's `tsum`. `elfExp_hasSum` shows that the series converges to
Mathlib's `Real.exp x`, and `elfExp_eq_exp` that `elfExp` is `Real.exp`. -/
@[book "def:exp"]
noncomputable def elfExp (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ n / (n ! : ℝ)

theorem elfExp_hasSum (x : ℝ) : HasSum (fun n : ℕ => x ^ n / (n ! : ℝ)) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem elfExp_eq_exp : elfExp = exp := by
  funext x
  exact (elfExp_hasSum x).tsum_eq

/-- The partial sums of the series of `exp x` tend to `exp x`, in the sense of Chapter 4. -/
theorem elfExp_seriesHasSum (x : ℝ) : SeriesHasSum (fun n : ℕ => x ^ n / (n ! : ℝ)) (exp x) :=
  (elfExp_hasSum x).tendsto_sum_nat

/-- Addition rule: for all real `x` and `y`, `exp(x + y) = exp x · exp y`. -/
@[book "thm:exp-add"]
theorem elf_exp_add (x y : ℝ) : exp (x + y) = exp x * exp y :=
  Real.exp_add x y

/-- `exp (n x) = (exp x)ⁿ` for every integer `n`. -/
theorem elf_exp_int_mul (n : ℤ) (x : ℝ) : exp (n * x) = exp x ^ n := by
  rw [mul_comm, Real.exp_mul, Real.rpow_intCast]

/-- Sign and order.
1. `exp x · exp(-x) = 1`, so `exp x ≠ 0` and `exp(-x) = 1 / exp x`.
2. `exp x > 0` for all `x`, and `exp x ≥ 1 + x` for all `x`.
3. `exp` is strictly increasing on `ℝ`.
4. `exp(n x) = (exp x)ⁿ` for all integers `n`. -/
@[book "prop:elem-exp-positive"]
theorem elf_exp_sign_order :
    (∀ x : ℝ, exp x * exp (-x) = 1 ∧ exp x ≠ 0 ∧ exp (-x) = 1 / exp x) ∧
    ((∀ x : ℝ, 0 < exp x) ∧ ∀ x : ℝ, 1 + x ≤ exp x) ∧
    StrictMono exp ∧
    ∀ (n : ℤ) (x : ℝ), exp (n * x) = exp x ^ n := by
  refine ⟨fun x => ⟨?_, (Real.exp_pos x).ne', ?_⟩, ⟨Real.exp_pos, fun x => ?_⟩,
    Real.exp_strictMono, elf_exp_int_mul⟩
  · rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · rw [Real.exp_neg, one_div]
  · linarith [Real.add_one_le_exp x]

/-- `exp 1 = ∑_{k=0}^∞ 1/k! = e`.

In Lean: `e` is Euler's number `eulerNumber` of Chapter 3, the limit of `(1 + 1/n)ⁿ`. -/
@[book "prop:elem-exp-one"]
theorem elf_exp_one :
    exp 1 = ∑' k : ℕ, 1 / (k ! : ℝ) ∧ ∑' k : ℕ, 1 / (k ! : ℝ) = eulerNumber := by
  have h : ∑' k : ℕ, 1 / (k ! : ℝ) = exp 1 := by
    simpa using (elfExp_hasSum 1).tsum_eq
  exact ⟨h.symm, h.trans eulerNumber_eq_exp_one.symm⟩

/-- The derivative of `exp`: `exp` is differentiable on `ℝ`, and `exp' = exp`. -/
@[book "thm:exp-derivative"]
theorem elf_exp_deriv : Differentiable ℝ exp ∧ deriv exp = exp :=
  ⟨Real.differentiable_exp, Real.deriv_exp⟩

/-- The image of `exp`: `exp x → ∞` as `x → ∞`, and `exp x → 0` as `x → -∞`. The image of `exp`
is `(0, ∞)`. -/
@[book "prop:elem-exp-image"]
theorem elf_exp_image :
    Tendsto exp atTop atTop ∧ Tendsto exp atBot (𝓝 0) ∧ Set.range exp = Set.Ioi 0 :=
  ⟨Real.tendsto_exp_atTop, Real.tendsto_exp_atBot, Real.range_exp⟩

/-! ### The natural logarithm -/

/-- The natural logarithm `ln : (0, ∞) → ℝ` is the inverse of `exp`: for `y > 0`, `ln y` is the
unique real `x` with `exp x = y`. So `exp(ln y) = y` for `y > 0`, and `ln(exp x) = x` for all
real `x`.

In Lean: `elfLog y` is `Function.invFun exp y`, a value `x` with `exp x = y` when there is one.
Its value for `y ≤ 0` has no meaning. `elfLog_eq_log` shows that it is Mathlib's `Real.log` on
`(0, ∞)`, and `elfLog_inverse` gives the two identities. -/
@[book "def:log"]
noncomputable def elfLog (y : ℝ) : ℝ :=
  Function.invFun exp y

theorem elfLog_exp_eq {y : ℝ} (hy : 0 < y) : exp (elfLog y) = y :=
  Function.invFun_eq ⟨log y, Real.exp_log hy⟩

theorem elfLog_eq_log {y : ℝ} (hy : 0 < y) : elfLog y = log y := by
  calc elfLog y = log (exp (elfLog y)) := (Real.log_exp _).symm
    _ = log y := by rw [elfLog_exp_eq hy]

theorem elfLog_inverse :
    (∀ y : ℝ, 0 < y → exp (elfLog y) = y) ∧ ∀ x : ℝ, elfLog (exp x) = x :=
  ⟨fun _ hy => elfLog_exp_eq hy, fun x => by rw [elfLog_eq_log (Real.exp_pos x), Real.log_exp]⟩

/-- Rules of the logarithm: for `x, y > 0` and every integer `n`,
1. `ln(x y) = ln x + ln y`;
2. `ln(1/x) = -ln x` and `ln(x/y) = ln x - ln y`;
3. `ln(xⁿ) = n ln x`;
4. `ln x ≤ x - 1`, with equality only at `x = 1`. -/
@[book "prop:log-rules"]
theorem elf_log_rules {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (n : ℤ) :
    log (x * y) = log x + log y ∧
    (log (1 / x) = -log x ∧ log (x / y) = log x - log y) ∧
    log (x ^ n) = n * log x ∧
    (log x ≤ x - 1 ∧ (log x = x - 1 ↔ x = 1)) := by
  refine ⟨Real.log_mul hx.ne' hy.ne', ⟨by rw [one_div, Real.log_inv], Real.log_div hx.ne' hy.ne'⟩,
    Real.log_zpow x n, Real.log_le_sub_one_of_pos hx, ⟨fun h => ?_, ?_⟩⟩
  · by_contra hne
    have h0 : log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hne
    have h1 := Real.add_one_lt_exp h0
    rw [Real.exp_log hx] at h1
    linarith
  · rintro rfl
    simp

/-- The derivative of `ln`: `ln` is differentiable on `(0, ∞)`, and `ln' x = 1/x`. -/
@[book "thm:elem-log-derivative"]
theorem elf_log_deriv :
    DifferentiableOn ℝ log (Set.Ioi 0) ∧ ∀ x : ℝ, 0 < x → deriv log x = 1 / x :=
  ⟨Real.differentiableOn_log.mono fun _ (hx : 0 < _) => hx.ne',
    fun x _ => by rw [Real.deriv_log, one_div]⟩

/-- The logarithm as an integral: for every `x > 0`, `ln x = ∫₁ˣ dt/t`. -/
@[book "prop:elem-log-integral"]
theorem elf_log_integral {x : ℝ} (hx : 0 < x) : log x = ∫ t in (1 : ℝ)..x, 1 / t := by
  rw [integral_one_div_of_pos one_pos hx, div_one]

/-! ### Real powers -/

/-- Real powers: let `a > 0` and `x ∈ ℝ`. The real power `a^x` is `a^x = exp(x ln a)`.

In Lean: `elfRpow_eq_rpow` shows that this is Mathlib's real power `a ^ x` for `a > 0`. -/
@[book "def:real-power"]
noncomputable def elfRpow (a x : ℝ) : ℝ :=
  exp (x * log a)

theorem elfRpow_eq_rpow {a : ℝ} (ha : 0 < a) (x : ℝ) : elfRpow a x = a ^ x := by
  rw [elfRpow, Real.rpow_def_of_pos ha, mul_comm]

/-- Rules of exponents: let `a, b > 0` and `x, y ∈ ℝ`. Then
1. `a^(x+y) = a^x a^y` and `a^(-x) = 1/a^x`;
2. `ln(a^x) = x ln a`;
3. `(a^x)^y = a^(x y)`;
4. `(a b)^x = a^x b^x`.

In Lean: `a ^ x` is Mathlib's real power, which is `elfRpow a x` by `elfRpow_eq_rpow`. -/
@[book "prop:power-rules"]
theorem elf_power_rules {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    (a ^ (x + y) = a ^ x * a ^ y ∧ a ^ (-x) = 1 / a ^ x) ∧
    log (a ^ x) = x * log a ∧ (a ^ x) ^ y = a ^ (x * y) ∧ (a * b) ^ x = a ^ x * b ^ x :=
  ⟨⟨Real.rpow_add ha x y, by rw [Real.rpow_neg ha.le, one_div]⟩, Real.log_rpow ha x,
    (Real.rpow_mul ha.le x y).symm, Real.mul_rpow ha.le hb.le⟩

/-- The terms `t₀ = 1` and `tₙ = tₙ₋₁ · r / n` of the series of `exp r`. -/
noncomputable def elfExpTerm (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => elfExpTerm r n * r / (n + 1)

theorem elfExpTerm_eq (r : ℝ) (n : ℕ) : elfExpTerm r n = r ^ n / (n ! : ℝ) := by
  induction n with
  | zero => simp [elfExpTerm]
  | succ n ih =>
    rw [elfExpTerm, ih, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_succ,
      div_mul_eq_mul_div, div_div, mul_comm ((n ! : ℕ) : ℝ)]

/-- For each `ε > 0` some term of the series of `exp r` has absolute value below `ε`. With
`ε = 2⁻⁶⁰` this says that the loop of the algorithm stops. -/
theorem elfExpTerm_eventually_small (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, |elfExpTerm r n| < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (FloorSemiring.tendsto_pow_div_factorial_atTop r) ε hε
  refine ⟨N, ?_⟩
  have h := hN N (le_refl N)
  rw [Real.dist_eq, sub_zero, ← elfExpTerm_eq] at h
  exact h

open Classical in
/-- `exp` by range reduction and the series.
1. input: a real `x`
2. set `k` = the integer nearest to `x / ln 2`, and `r = x - k ln 2`, so `|r| ≤ ½ ln 2`
3. compute the terms `t₀ = 1`, `tₙ = tₙ₋₁ · r/n` until `|tₙ| < 2⁻⁶⁰`
4. add the terms from the last to the first, and call the sum `s`
5. return `2ᵏ s`

In Lean: the computation runs in exact real arithmetic, so the order of the additions in step 4
does not change `s`. The nearest integer is Mathlib's `round`. `elf_exp_range_reduction` gives the
identity `exp x = 2ᵏ exp r` and the bound on `r` that make the algorithm correct. -/
@[book "alg:exp-series"]
noncomputable def elfExpAlg (x : ℝ) : ℝ :=
  let k : ℤ := round (x / log 2)
  let r : ℝ := x - k * log 2
  let N : ℕ := Nat.find (elfExpTerm_eventually_small r (by positivity : (0 : ℝ) < 1 / 2 ^ 60))
  let s : ℝ := ∑ n ∈ Finset.range (N + 1), elfExpTerm r n
  (2 : ℝ) ^ k * s

/-- The range reduction of the algorithm for `exp`: with `k` the integer nearest to `x / ln 2`
and `r = x - k ln 2`, `|r| ≤ ½ ln 2` and `exp x = 2ᵏ exp r`. -/
@[book "alg:exp-series"]
theorem elf_exp_range_reduction (x : ℝ) :
    |x - (round (x / log 2) : ℝ) * log 2| ≤ log 2 / 2 ∧
    exp x = (2 : ℝ) ^ round (x / log 2) * exp (x - (round (x / log 2) : ℝ) * log 2) := by
  have hl : 0 < log 2 := Real.log_pos one_lt_two
  constructor
  · have h := abs_sub_round (x / log 2)
    have e : x - (round (x / log 2) : ℝ) * log 2 = (x / log 2 - round (x / log 2)) * log 2 := by
      rw [sub_mul, div_mul_cancel₀ x hl.ne']
    rw [e, abs_mul, abs_of_pos hl]
    nlinarith [abs_nonneg (x / log 2 - round (x / log 2))]
  · have h2 : (2 : ℝ) ^ round (x / log 2) = exp ((round (x / log 2) : ℝ) * log 2) := by
      rw [elf_exp_int_mul, Real.exp_log two_pos]
    rw [h2, ← Real.exp_add]
    congr 1
    ring

/-! ### Growth -/

/-- `exp` beats every power: for every integer `n ≥ 0`, `xⁿ / eˣ → 0` as `x → ∞`. -/
@[book "prop:exp-dominates-polynomials"]
theorem elf_exp_dominates_pow (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ n / exp x) atTop (𝓝 0) := by
  refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).congr fun x => ?_
  rw [Real.exp_neg, div_eq_mul_inv]

/-- `ln` loses to every power: for every real `a > 0`, `ln x / xᵃ → 0` as `x → ∞`, and
`xᵃ ln x → 0` as `x → 0⁺`. -/
@[book "prop:elem-log-slow"]
theorem elf_log_slow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => log x / x ^ a) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => x ^ a * log x) (𝓝[>] 0) (𝓝 0) :=
  ⟨(isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero,
    (tendsto_log_mul_rpow_nhdsGT_zero ha).congr fun _ => mul_comm _ _⟩

/-- `exp` as a limit: for every real `x`, `(1 + x/n)ⁿ → eˣ` as `n → ∞`. -/
@[book "prop:elem-exp-limit"]
theorem elf_exp_limit (x : ℝ) : Tendsto (fun n : ℕ => (1 + x / n) ^ n) atTop (𝓝 (exp x)) :=
  Real.tendsto_one_add_div_pow_exp x

/-! ### Sine and cosine -/

/-- The sine is the function `sin : ℝ → ℝ` with
`sin x = ∑_{k=0}^∞ (-1)ᵏ x^(2k+1) / (2k+1)! = x - x³/6 + x⁵/120 - ⋯`.

In Lean: the sum is Mathlib's `tsum`, and `elfSin_eq_sin` shows that `elfSin` is `Real.sin`. -/
@[book "def:sin"]
noncomputable def elfSin (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k * x ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)

theorem elfSin_eq_sin : elfSin = sin :=
  funext fun x => (Real.hasSum_sin x).tsum_eq

/-- The cosine is the function `cos : ℝ → ℝ` with
`cos x = ∑_{k=0}^∞ (-1)ᵏ x^(2k) / (2k)! = 1 - x²/2 + x⁴/24 - ⋯`.

In Lean: the sum is Mathlib's `tsum`, and `elfCos_eq_cos` shows that `elfCos` is `Real.cos`. -/
@[book "def:cos"]
noncomputable def elfCos (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k * x ^ (2 * k) / ((2 * k)! : ℝ)

theorem elfCos_eq_cos : elfCos = cos :=
  funext fun x => (Real.hasSum_cos x).tsum_eq

/-- Derivatives of sine and cosine: `sin` and `cos` are differentiable on `ℝ`, with
`sin' = cos` and `cos' = -sin`. -/
@[book "thm:sin-cos-derivatives"]
theorem elf_sin_cos_deriv :
    Differentiable ℝ sin ∧ Differentiable ℝ cos ∧ deriv sin = cos ∧
      deriv cos = fun x => -sin x :=
  ⟨Real.differentiable_sin, Real.differentiable_cos, Real.deriv_sin, Real.deriv_cos'⟩

/-- Pythagoras for sine and cosine: for every real `x`, `sin² x + cos² x = 1`. In particular
`|sin x| ≤ 1` and `|cos x| ≤ 1`. -/
@[book "prop:sin-sq-add-cos-sq"]
theorem elf_sin_sq_add_cos_sq (x : ℝ) :
    sin x ^ 2 + cos x ^ 2 = 1 ∧ |sin x| ≤ 1 ∧ |cos x| ≤ 1 :=
  ⟨Real.sin_sq_add_cos_sq x, Real.abs_sin_le_one x, Real.abs_cos_le_one x⟩

/-- Addition formulas: for all real `x` and `y`, `sin(x + y) = sin x cos y + cos x sin y` and
`cos(x + y) = cos x cos y - sin x sin y`. -/
@[book "prop:elem-addition"]
theorem elf_addition (x y : ℝ) :
    sin (x + y) = sin x * cos y + cos x * sin y ∧
    cos (x + y) = cos x * cos y - sin x * sin y :=
  ⟨Real.sin_add x y, Real.cos_add x y⟩

/-! ### The number π -/

/-- The first zero of `cos`: the cosine has exactly one zero `z` in the interval `[0, 2]`, and
`cos x > 0` for `0 ≤ x < z`. Moreover `√2 < z < 1.5925`. -/
@[book "thm:pi-well-defined"]
theorem elf_cos_first_zero :
    ∃ z ∈ Set.Icc (0 : ℝ) 2, cos z = 0 ∧ (∀ w ∈ Set.Icc (0 : ℝ) 2, cos w = 0 → w = z) ∧
      (∀ x : ℝ, 0 ≤ x → x < z → 0 < cos x) ∧ √2 < z ∧ z < 1.5925 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  refine ⟨π / 2, ⟨by linarith, by linarith⟩, Real.cos_pi_div_two, fun w hw hcw => ?_,
    fun x hx hxz => ?_, ?_, by linarith⟩
  · refine Real.injOn_cos ⟨hw.1, by linarith [hw.2]⟩ ⟨by linarith, by linarith⟩ ?_
    rw [hcw, Real.cos_pi_div_two]
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hxz⟩
  · have hs : √2 < 1.415 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith

/-- The number pi is `π = 2z`, where `z` is the zero of the cosine in `[0, 2]` from
`thm:pi-well-defined`. So `cos(π/2) = 0`, and `2.828 < π < 3.185`.

In Lean: `elfPi_eq_pi` shows that this is Mathlib's `Real.pi`, and `elfPi_bounds` gives the two
facts. -/
@[book "def:pi"]
noncomputable def elfPi : ℝ :=
  2 * Classical.choose elf_cos_first_zero

theorem elfPi_eq_pi : elfPi = π := by
  obtain ⟨_, _, huniq, _⟩ := Classical.choose_spec elf_cos_first_zero
  have h : π / 2 = Classical.choose elf_cos_first_zero :=
    huniq (π / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_lt_d2]⟩ Real.cos_pi_div_two
  rw [elfPi, ← h]
  ring

theorem elfPi_bounds : cos (elfPi / 2) = 0 ∧ 2.828 < elfPi ∧ elfPi < 3.185 := by
  rw [elfPi_eq_pi]
  exact ⟨Real.cos_pi_div_two, by linarith [Real.pi_gt_d2], by linarith [Real.pi_lt_d2]⟩

/-- Periods and zeros.
1. `sin` and `cos` have the period `2π`, and no smaller positive period.
2. `sin x = 0` exactly when `x = kπ` for an integer `k`, and `cos x = 0` exactly when
   `x = π/2 + kπ`.
3. `sin π = 0`, `cos π = -1`, `sin(3π/2) = -1` and `cos(3π/2) = 0`. -/
@[book "prop:elem-periodic"]
theorem elf_periodic :
    (Function.Periodic sin (2 * π) ∧ Function.Periodic cos (2 * π) ∧
      ∀ p : ℝ, 0 < p → p < 2 * π → ¬Function.Periodic sin p ∧ ¬Function.Periodic cos p) ∧
    (∀ x : ℝ, (sin x = 0 ↔ ∃ k : ℤ, x = k * π) ∧ (cos x = 0 ↔ ∃ k : ℤ, x = π / 2 + k * π)) ∧
    (sin π = 0 ∧ cos π = -1 ∧ sin (3 * π / 2) = -1 ∧ cos (3 * π / 2) = 0) := by
  refine ⟨⟨Real.sin_periodic, Real.cos_periodic, fun p hp hp2 => ?_⟩, fun x => ⟨?_, ?_⟩, ?_⟩
  · have hcos : cos p ≠ 1 := by
      intro h
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hp2).1 h
      linarith
    refine ⟨fun h => hcos ?_, fun h => hcos ?_⟩
    · have h' := h (π / 2)
      rwa [Real.sin_pi_div_two, add_comm, Real.sin_add_pi_div_two] at h'
    · have h' := h 0
      rwa [zero_add, Real.cos_zero] at h'
  · rw [Real.sin_eq_zero_iff]
    constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, hk.symm⟩
  · rw [Real.cos_eq_zero_iff]
    constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by rw [hk]; ring⟩
  · have h3 : 3 * π / 2 = π / 2 + π := by ring
    rw [h3, Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
    exact ⟨Real.sin_pi, Real.cos_pi, rfl, neg_zero⟩

/-- The unit circle: for each point `(a, b)` with `a² + b² = 1` there is exactly one
`t ∈ [0, 2π)` with `(cos t, sin t) = (a, b)`. -/
@[book "prop:elem-circle"]
theorem elf_unit_circle {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃! t : ℝ, t ∈ Set.Ico 0 (2 * π) ∧ cos t = a ∧ sin t = b := by
  have hab := abs_le.1 ((sq_le_one_iff_abs_le_one a).1 (by nlinarith [sq_nonneg b]))
  have hsq : √(1 - a ^ 2) = |b| := by
    rw [show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  refine existsUnique_of_exists_of_unique ?_ ?_
  · rcases le_or_gt 0 b with hb | hb
    · refine ⟨arccos a, ⟨Real.arccos_nonneg a, by linarith [Real.arccos_le_pi a, Real.pi_pos]⟩,
        Real.cos_arccos hab.1 hab.2, ?_⟩
      rw [Real.sin_arccos, hsq, abs_of_nonneg hb]
    · have hlt : a < 1 := by
        by_contra hge
        have ha1 : a = 1 := le_antisymm hab.2 (not_lt.1 hge)
        subst ha1
        nlinarith
      refine ⟨2 * π - arccos a,
        ⟨by linarith [Real.arccos_le_pi a, Real.pi_pos], by linarith [Real.arccos_pos.2 hlt]⟩,
        ?_, ?_⟩
      · rw [Real.cos_two_pi_sub, Real.cos_arccos hab.1 hab.2]
      · rw [Real.sin_two_pi_sub, Real.sin_arccos, hsq, abs_of_neg hb, neg_neg]
  · rintro s t ⟨hs, hcs, hss⟩ ⟨ht, hct, hst⟩
    have hc : cos (s - t) = 1 := by
      rw [Real.cos_sub, hcs, hss, hct, hst]
      linear_combination h
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hs.1, ht.2])
      (by linarith [hs.2, ht.1])).1 hc
    linarith

/-- The value that the algorithm for `sin` returns, chosen by the remainder of `k` on division
by 4: `s`, `c`, `-s` or `-c`. -/
noncomputable def elfQuarterTurn (k : ℤ) (s c : ℝ) : ℝ :=
  if k % 4 = 0 then s else if k % 4 = 1 then c else if k % 4 = 2 then -s else -c

/-- The first 12 terms of the series of `sin r`. -/
noncomputable def elfSinPoly (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 12, (-1) ^ j * r ^ (2 * j + 1) / ((2 * j + 1)! : ℝ)

/-- The first 12 terms of the series of `cos r`. -/
noncomputable def elfCosPoly (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 12, (-1) ^ j * r ^ (2 * j) / ((2 * j)! : ℝ)

/-- `sin` by range reduction and the series.
1. input: a real `x`
2. set `k` = the integer nearest to `x/(π/2)`, and `r = x - kπ/2`, so `|r| ≤ π/4`
3. compute `sin r` and `cos r` from 12 terms of their series, added from the smallest to the
   largest
4. by the remainder of `k` on division by 4, return `sin r`, `cos r`, `-sin r` or `-cos r`

In Lean: the computation runs in exact real arithmetic, so the order of the additions does not
change the sums. The nearest integer is Mathlib's `round`. `elf_sin_range_reduction` gives the
identity for `sin x` and the bound on `r` that make the algorithm correct. -/
@[book "alg:sin-series"]
noncomputable def elfSinAlg (x : ℝ) : ℝ :=
  let k : ℤ := round (x / (π / 2))
  let r : ℝ := x - k * (π / 2)
  elfQuarterTurn k (elfSinPoly r) (elfCosPoly r)

/-- The range reduction of the algorithm for `sin`: with `k` the integer nearest to `x/(π/2)`
and `r = x - kπ/2`, `|r| ≤ π/4`, and `sin x` is `sin r`, `cos r`, `-sin r` or `-cos r` by the
remainder of `k` on division by 4. -/
@[book "alg:sin-series"]
theorem elf_sin_range_reduction (x : ℝ) :
    |x - (round (x / (π / 2)) : ℝ) * (π / 2)| ≤ π / 4 ∧
    sin x = elfQuarterTurn (round (x / (π / 2))) (sin (x - (round (x / (π / 2)) : ℝ) * (π / 2)))
      (cos (x - (round (x / (π / 2)) : ℝ) * (π / 2))) := by
  have hp : 0 < π / 2 := by positivity
  constructor
  · have h := abs_sub_round (x / (π / 2))
    have e : x - (round (x / (π / 2)) : ℝ) * (π / 2) =
        (x / (π / 2) - round (x / (π / 2))) * (π / 2) := by
      rw [sub_mul, div_mul_cancel₀ x hp.ne']
    rw [e, abs_mul, abs_of_pos hp]
    nlinarith [abs_nonneg (x / (π / 2) - round (x / (π / 2)))]
  · generalize round (x / (π / 2)) = k
    generalize hr : x - (k : ℝ) * (π / 2) = r
    have hk4 : k = 4 * (k / 4) + k % 4 := by omega
    have hkR : (k : ℝ) = 4 * ((k / 4 : ℤ) : ℝ) + ((k % 4 : ℤ) : ℝ) := by
      exact_mod_cast hk4
    have hx : x = (r + ((k % 4 : ℤ) : ℝ) * (π / 2)) + ((k / 4 : ℤ) : ℝ) * (2 * π) := by
      linear_combination hr + (π / 2) * hkR
    rw [hx, Real.sin_add_int_mul_two_pi]
    unfold elfQuarterTurn
    have h0 : 0 ≤ k % 4 := by omega
    have h4 : k % 4 < 4 := by omega
    generalize k % 4 = m at h0 h4 ⊢
    interval_cases m
    · simp
    · have e : r + ((1 : ℤ) : ℝ) * (π / 2) = r + π / 2 := by push_cast; ring
      rw [e, Real.sin_add_pi_div_two]
      simp
    · have e : r + ((2 : ℤ) : ℝ) * (π / 2) = r + π := by push_cast; ring
      rw [e, Real.sin_add_pi]
      simp
    · have e : r + ((3 : ℤ) : ℝ) * (π / 2) = r + π / 2 + π := by push_cast; ring
      rw [e, Real.sin_add_pi, Real.sin_add_pi_div_two]
      simp

/-! ### Tangent and arctangent -/

/-- The tangent is the function `tan x = sin x / cos x`, for all real `x` with `cos x ≠ 0`, that
is `x ≠ π/2 + kπ`.

In Lean: `elfTan` is defined on all of `ℝ`; where `cos x = 0` it gives `sin x / 0 = 0`, a value
with no meaning. `elfTan_eq_tan` shows that it is Mathlib's `Real.tan`. -/
@[book "def:tan"]
noncomputable def elfTan (x : ℝ) : ℝ :=
  sin x / cos x

theorem elfTan_eq_tan : elfTan = tan := by
  funext x
  rw [elfTan, Real.tan_eq_sin_div_cos]

/-- Each real `y` is `tan x` for some `x ∈ (-π/2, π/2)`. -/
theorem elf_tan_surj (y : ℝ) : ∃ x ∈ Set.Ioo (-(π / 2)) (π / 2), tan x = y :=
  ⟨arctan y, Real.arctan_mem_Ioo y, Real.tan_arctan y⟩

/-- The arctangent `arctan : ℝ → (-π/2, π/2)` is the inverse of the tangent on `(-π/2, π/2)`:
`arctan y` is the unique `x ∈ (-π/2, π/2)` with `tan x = y`.

In Lean: `elfArctan y` is a value chosen by `elf_tan_surj`, and `elfArctan_eq_arctan` shows that
it is Mathlib's `Real.arctan y`. -/
@[book "def:arctan"]
noncomputable def elfArctan (y : ℝ) : ℝ :=
  Classical.choose (elf_tan_surj y)

theorem elfArctan_eq_arctan : elfArctan = arctan := by
  funext y
  obtain ⟨hx, hty⟩ := Classical.choose_spec (elf_tan_surj y)
  exact (Real.arctan_tan hx.1 hx.2).symm.trans (congrArg arctan hty)

/-- The series of Leibniz: `π/4 = 1 - 1/3 + 1/5 - 1/7 + ⋯ = ∑_{k=0}^∞ (-1)ᵏ/(2k + 1)`. More
precisely, the partial sum `Sₙ = ∑_{k=0}^{n-1} (-1)ᵏ/(2k + 1)` satisfies
`|π/4 - Sₙ| ≤ 1/(2n + 1)`.

In Lean: the sum is in the sense of Chapter 4 (`SeriesHasSum`), the limit of the partial sums;
`seriesPartialSum a n` is the sum of the first `n` terms, which is `Sₙ`. -/
@[book "prop:leibniz-pi"]
theorem elf_leibniz_pi :
    SeriesHasSum (fun k : ℕ => (-1 : ℝ) ^ k / (2 * k + 1)) (π / 4) ∧
    ∀ n : ℕ, |π / 4 - seriesPartialSum (fun k : ℕ => (-1 : ℝ) ^ k / (2 * k + 1)) n| ≤
      1 / (2 * n + 1) := by
  have hL : SeriesHasSum (fun k : ℕ => (-1 : ℝ) ^ k / (2 * k + 1)) (π / 4) :=
    Real.tendsto_sum_pi_div_four
  refine ⟨hL, fun n => ?_⟩
  have hmono : Antitone fun k : ℕ => (2 * (k : ℝ) + 1)⁻¹ := fun i j hij => by
    dsimp only
    gcongr
  have h0 : Tendsto (fun k : ℕ => (2 * (k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    apply Tendsto.inv_tendsto_atTop
    apply tendsto_atTop_add_const_right
    exact tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
  obtain ⟨L, hL', -, hbound⟩ := series_alternating_test hmono h0
  have hfun : (fun k : ℕ => (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1)⁻¹) =
      fun k : ℕ => (-1 : ℝ) ^ k / (2 * k + 1) := by
    funext k
    rw [div_eq_mul_inv]
  rw [hfun] at hL' hbound
  have hLeq : L = π / 4 := tendsto_nhds_unique hL' hL
  rw [← hLeq, one_div]
  exact hbound n

/-! ### The hyperbolic functions -/

/-- The hyperbolic sine is the function `sinh : ℝ → ℝ` with
`sinh x = (eˣ - e⁻ˣ)/2 = ∑_{k=0}^∞ x^(2k+1)/(2k+1)! = x + x³/6 + x⁵/120 + ⋯`.

In Lean: `elfSinh_eq_sinh` shows that this is Mathlib's `Real.sinh`, and `elfSinh_hasSum` gives
the series. -/
@[book "def:sinh"]
noncomputable def elfSinh (x : ℝ) : ℝ :=
  (exp x - exp (-x)) / 2

theorem elfSinh_eq_sinh : elfSinh = sinh :=
  funext fun x => (Real.sinh_eq x).symm

theorem elfSinh_hasSum (x : ℝ) :
    HasSum (fun k : ℕ => x ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) (elfSinh x) := by
  rw [elfSinh_eq_sinh]
  exact Real.hasSum_sinh x

/-- The hyperbolic cosine is the function `cosh : ℝ → ℝ` with
`cosh x = (eˣ + e⁻ˣ)/2 = ∑_{k=0}^∞ x^(2k)/(2k)! = 1 + x²/2 + x⁴/24 + ⋯`.

In Lean: `elfCosh_eq_cosh` shows that this is Mathlib's `Real.cosh`, and `elfCosh_hasSum` gives
the series. -/
@[book "def:cosh"]
noncomputable def elfCosh (x : ℝ) : ℝ :=
  (exp x + exp (-x)) / 2

theorem elfCosh_eq_cosh : elfCosh = cosh :=
  funext fun x => (Real.cosh_eq x).symm

theorem elfCosh_hasSum (x : ℝ) :
    HasSum (fun k : ℕ => x ^ (2 * k) / ((2 * k)! : ℝ)) (elfCosh x) := by
  rw [elfCosh_eq_cosh]
  exact Real.hasSum_cosh x

/-- For all real `x` and `y`:
1. `sinh' = cosh` and `cosh' = sinh`.
2. `cosh² x - sinh² x = 1`.
3. `sinh(x + y) = sinh x cosh y + cosh x sinh y` and `cosh(x + y) = cosh x cosh y + sinh x sinh y`.
4. `cosh x ≥ 1`, and `sinh` is a strictly increasing bijection of `ℝ` onto `ℝ`.

In Lean: part 1 also records that `sinh` and `cosh` are differentiable. -/
@[book "prop:elem-hyperbolic"]
theorem elf_hyperbolic :
    (Differentiable ℝ sinh ∧ Differentiable ℝ cosh ∧ deriv sinh = cosh ∧ deriv cosh = sinh) ∧
    (∀ x : ℝ, cosh x ^ 2 - sinh x ^ 2 = 1) ∧
    (∀ x y : ℝ, sinh (x + y) = sinh x * cosh y + cosh x * sinh y ∧
      cosh (x + y) = cosh x * cosh y + sinh x * sinh y) ∧
    ((∀ x : ℝ, 1 ≤ cosh x) ∧ StrictMono sinh ∧ Function.Bijective sinh) :=
  ⟨⟨Real.differentiable_sinh, Real.differentiable_cosh, Real.deriv_sinh, Real.deriv_cosh⟩,
    fun x => Real.cosh_sq_sub_sinh_sq x,
    fun x y => ⟨by rw [Real.sinh_add], by rw [Real.cosh_add]⟩,
    ⟨Real.one_le_cosh, Real.sinh_strictMono, Real.sinh_bijective⟩⟩

/-! ### Irrationality -/

/-- `e` is irrational.

In Lean: `e` is `exp 1`, which is `eulerNumber` by `elf_exp_one`. -/
@[book "prop:e-irrational"]
theorem elf_e_irrational : Irrational (exp 1) := by
  rintro ⟨r, hr⟩
  have hr' : (r : ℝ) = exp 1 := hr
  obtain ⟨p, hp⟩ : ∃ p : ℕ, r.den = p + 1 := ⟨r.den - 1, by have := r.den_pos; omega⟩
  have he : exp 1 = r.num / ((p : ℝ) + 1) := by
    rw [← hr', Rat.cast_def, hp, Nat.cast_add, Nat.cast_one]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ m ∈ Finset.range (p + 2), (1 : ℝ) ^ m / (m ! : ℝ) :=
    ⟨_, rfl⟩
  have hbound := Real.exp_bound (x := 1) (by norm_num) (n := p + 2) (by omega)
  have hsum := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one (p + 2 + 1)
  rw [Finset.sum_range_succ, ← hS] at hsum
  rw [← hS] at hbound
  have hF : (0 : ℝ) < ((p + 1)! : ℝ) := by positivity
  have hF1 : ((p + 1)! : ℝ) = ((p : ℝ) + 1) * (p ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hF2 : ((p + 2)! : ℝ) = ((p : ℝ) + 2) * ((p + 1)! : ℝ) := by
    rw [show p + 2 = p + 1 + 1 from rfl, Nat.factorial_succ]
    push_cast
    ring
  -- `(p + 1)! (e - S)` is an integer.
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ∑ i ∈ Finset.range (p + 2), (p + 1)! / i ! := ⟨_, rfl⟩
  have hint : ((p + 1)! : ℝ) * (exp 1 - S) = ((p ! * r.num - c : ℤ) : ℝ) := by
    rw [mul_sub, he, hS, Finset.mul_sum]
    push_cast
    rw [hc, Nat.cast_sum]
    congr 1
    · have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      rw [hF1]
      field_simp
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ p + 1 := by
        have := Finset.mem_range.1 hi
        omega
      rw [Nat.cast_div (Nat.factorial_dvd_factorial hi')
        (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i))]
      ring
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ((p + 1)! : ℝ) * (exp 1 - S) = m := ⟨_, hint⟩
  -- It lies strictly between 0 and 1.
  have hpos : 0 < ((p + 1)! : ℝ) * (exp 1 - S) := by
    have h1 : 0 < (1 : ℝ) ^ (p + 2) / ((p + 2)! : ℝ) := by positivity
    exact mul_pos hF (by linarith)
  have hB : exp 1 - S ≤ ((p + 2).succ : ℝ) / (((p + 2).factorial : ℝ) * ((p + 2 : ℕ) : ℝ)) := by
    have h := (le_abs_self _).trans hbound
    rwa [abs_one, one_pow, one_mul] at h
  have hkey : ((p + 1)! : ℝ) * (((p + 2).succ : ℝ) /
      (((p + 2).factorial : ℝ) * ((p + 2 : ℕ) : ℝ))) < 1 := by
    rw [hF2]
    push_cast
    rw [mul_div_assoc', div_lt_one (by positivity)]
    nlinarith [mul_pos hF (show (0 : ℝ) < (p : ℝ) ^ 2 + 3 * p + 1 by positivity)]
  have hlt : ((p + 1)! : ℝ) * (exp 1 - S) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hB hF.le) hkey
  rw [hm] at hpos hlt
  have h1 : (0 : ℤ) < m := by exact_mod_cast hpos
  have h2 : m < 1 := by exact_mod_cast hlt
  omega

/-- For `0 < x < π/2`, `sin x < x < tan x`. -/
@[book "prop:elem-sin-x-tan"]
theorem elf_sin_lt_lt_tan {x : ℝ} (h0 : 0 < x) (h1 : x < π / 2) : sin x < x ∧ x < tan x :=
  ⟨Real.sin_lt h0, Real.lt_tan h0 h1⟩

/-- `π` is irrational. -/
@[book "thm:pi-irrational"]
theorem elf_pi_irrational : Irrational π :=
  irrational_pi

end Math3.N1
