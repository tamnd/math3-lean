/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Math3.Core

/-!
# P4 Chapter 11: Path properties of Brownian motion

This module states the results of Chapter 11 of the handbook volume P4 that Lean and Mathlib
can state and prove now:

* The program `Largest` for the largest increments of a path.
* The right limit `F_{t+}` of the filtration, and the Markov property at a fixed time.
* The two bounds of the Gaussian tail.
* The step of the program `LogPath`.
* Points of increase, and the program `PointsOfIncrease`.
* The zero set: it is closed and has the Lebesgue measure `0`.
* The program `SignChanges`.

Not stated here: the zero-one law of Blumenthal and the zeros near time `0`, the modulus of
continuity of Lévy and the maximal inequality of Lévy, the law of the iterated logarithm and its
form at time `0`, the facts that no interval is an interval of monotonicity, that the local
maxima are dense, that there are no points of increase and that there is one point of increase
on average, and the growth of the variation sums.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P4

open Finset MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ENNReal NNReal

section Modulus

/-- The program `Largest`: the largest `|b_k - b_{k-w}|` over `w ≤ k < L`, and `0` if there is
no such `k`. Here `b_0, …, b_{L-1}` is the path on the grid. -/
noncomputable def largestBook (b : ℕ → ℝ) (w : ℕ) : ℕ → ℝ
  | 0 => 0
  | L + 1 => if w ≤ L then max (largestBook b w L) |b L - b (L - w)| else largestBook b w L

/-- The program `LargestIncrements` for a path at the times `k/2^n`: the largest increments for
`h = 2^{-j}` with `j = 0, …, n`. -/
noncomputable def largestIncrementsBook (b : ℕ → ℝ) (n : ℕ) : List ℝ :=
  (List.range (n + 1)).map fun j ↦ largestBook b (2 ^ (n - j)) (2 ^ n + 1)

/-- The function `Levy`: `√(2 h log(1/h))`. -/
noncomputable def levyModBook (h : ℝ) : ℝ :=
  √(2 * h * log (1 / h))

/-- **Algorithm (the largest increments of a path).** The program `Largest` takes a path on a
grid and returns the largest `|B(t+h) - B(t)|` over the grid times `t`, where `h` is `w` steps of
the grid. `LargestIncrements` returns these values for `h = 2^{-j}`, and `Levy` returns
`√(2 h log(1/h))`.

In Lean: `largestBook b w L` is `Largest` for the path `b_0, …, b_{L-1}`. It is at least `0`
and at least each increment `|b_k - b_{k-w}|` with `w ≤ k < L`, and it is `0` or one of these
increments. So it is the largest increment. -/
@[book "alg:bpth-modulus"]
theorem largestBook_spec (b : ℕ → ℝ) (w L : ℕ) :
    0 ≤ largestBook b w L ∧ (∀ k, w ≤ k → k < L → |b k - b (k - w)| ≤ largestBook b w L) ∧
      (largestBook b w L = 0 ∨ ∃ k, w ≤ k ∧ k < L ∧ largestBook b w L = |b k - b (k - w)|) := by
  induction L with
  | zero => exact ⟨le_rfl, fun k _ hk ↦ absurd hk (Nat.not_lt_zero k), Or.inl rfl⟩
  | succ L ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    simp only [largestBook]
    split_ifs with hw
    · refine ⟨le_max_of_le_left h0, fun k hk hkL ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hkL with h | rfl
        · exact le_max_of_le_left (h1 k hk h)
        · exact le_max_right _ _
      · rcases le_total (largestBook b w L) |b L - b (L - w)| with h | h
        · exact Or.inr ⟨L, hw, Nat.lt_succ_self L, max_eq_right h⟩
        · rw [max_eq_left h]
          rcases h2 with h2 | ⟨k, hk, hkL, e⟩
          · exact Or.inl h2
          · exact Or.inr ⟨k, hk, Nat.lt_succ_of_lt hkL, e⟩
    · refine ⟨h0, fun k hk hkL ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hkL with h | rfl
        · exact h1 k hk h
        · exact absurd hk hw
      · rcases h2 with h2 | ⟨k, hk, hkL, e⟩
        · exact Or.inl h2
        · exact Or.inr ⟨k, hk, Nat.lt_succ_of_lt hkL, e⟩

end Modulus

section Markov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The filtration `F_t = σ(B_u : u ≤ t)` of a process `B`. -/
@[instance_reducible]
def naturalBook (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ u ≤ t, MeasurableSpace.comap (B u) inferInstance

/-- **Definition (the right limit of the filtration).** For a Brownian motion `B` let
`F_t = σ(B_u : u ≤ t)` and `F_{t+} = ⋂_{s > t} F_s` for `t ≥ 0`.

In Lean: `F_t` is `naturalBook B t`, and the intersection of the σ-algebras is their infimum. -/
@[book "def:bpth-right-filtration", instance_reducible]
def rightLimitBook (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨅ s > t, naturalBook B s

/-- **Proposition (Markov property with the right limit).** Let `B` be a Brownian motion and
`s ≥ 0`. Then `W_t = B_{s+t} - B_s`, `t ≥ 0`, is a Brownian motion, and it is independent of
`F_{s+}`.

In Lean: `W` is a Brownian motion, and the path of `W` is independent of the family
`(B_u)_{u ≤ s}`, which generates `F_s`. This is partial: the independence of `F_{s+}` is not
proved. -/
@[book "prop:bpth-markov"]
theorem bpth_markov_book {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (s : ℝ≥0) :
    IsBrownianReal (fun t ω ↦ B (s + t) ω - B s ω) P ∧
      IndepFun (fun ω t ↦ B (s + t) ω - B s ω) (fun ω (u : Set.Iic s) ↦ B u ω) P :=
  ⟨hB.shift s, hB.toIsPreBrownianReal.indepFun_shift s⟩

end Markov

section Tails

/-- The density `φ(x) = e^{-x^2/2} / √(2π)` of `N(0, 1)`. -/
noncomputable def stdPDFBook (x : ℝ) : ℝ :=
  (√(2 * π))⁻¹ * exp (-x ^ 2 / 2)

theorem gaussianPDFReal_zero_one_book : gaussianPDFReal 0 1 = stdPDFBook := by
  funext u
  simp only [gaussianPDFReal_def, stdPDFBook, NNReal.coe_one, mul_one, sub_zero]

theorem stdPDFBook_nonneg (x : ℝ) : 0 ≤ stdPDFBook x := by
  unfold stdPDFBook
  positivity

theorem hasDerivAt_stdPDFBook (u : ℝ) : HasDerivAt stdPDFBook (-u * stdPDFBook u) u := by
  have h := ((hasDerivAt_pow 2 u).neg.div_const 2).exp.const_mul (√(2 * π))⁻¹
  rw [show stdPDFBook = fun x ↦ (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) from rfl]
  convert h using 1
  simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem tendsto_stdPDFBook : Tendsto stdPDFBook atTop (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ ↦ -u ^ 2 / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)).atBot_div_const two_pos
  have h := (tendsto_exp_atBot.comp ht).const_mul (√(2 * π))⁻¹
  rw [mul_zero] at h
  exact h

theorem integrable_stdPDFBook : Integrable stdPDFBook := by
  rw [← gaussianPDFReal_zero_one_book]
  exact integrable_gaussianPDFReal 0 1

theorem integrable_mul_stdPDFBook : Integrable fun u ↦ u * stdPDFBook u := by
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (√(2 * π))⁻¹
  refine h.congr (ae_of_all _ fun u ↦ ?_)
  simp only [stdPDFBook]
  rw [show -u ^ 2 / 2 = -(1 / 2) * u ^ 2 by ring]
  ring

/-- **Lemma (Gaussian tails from both sides).** Let `Z ∼ N(0, 1)` with the density `φ`. For
`x > 0`, `x/(1 + x^2) φ(x) ≤ P(Z ≥ x) ≤ φ(x)/x`. In particular, for `x ≥ 1` we have
`P(Z ≥ x) ≥ φ(x)/(2x)` and `2 P(Z ≥ x) ≤ e^{-x^2/2}`.

In Lean: `P(Z ≥ x)` is the measure of `[x, ∞)` under the law `gaussianReal 0 1` of `Z`, and `φ`
is `stdPDFBook`, which is `gaussianPDFReal 0 1`. -/
@[book "lem:bpth-tails"]
theorem bpth_tails_book {x : ℝ} (hx : 0 < x) :
    (x / (1 + x ^ 2) * stdPDFBook x ≤ (gaussianReal 0 1).real (Set.Ici x) ∧
      (gaussianReal 0 1).real (Set.Ici x) ≤ stdPDFBook x / x) ∧
    (1 ≤ x → stdPDFBook x / (2 * x) ≤ (gaussianReal 0 1).real (Set.Ici x) ∧
      2 * (gaussianReal 0 1).real (Set.Ici x) ≤ exp (-x ^ 2 / 2)) := by
  have hG : (gaussianReal 0 1).real (Set.Ici x) = ∫ u in Set.Ioi x, stdPDFBook u := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici
        fun u _ ↦ gaussianPDFReal_nonneg _ _ u), integral_Ici_eq_integral_Ioi,
      gaussianPDFReal_zero_one_book]
  -- the upper bound
  have hd : ∀ u ∈ Set.Ici x, HasDerivAt (fun u ↦ -stdPDFBook u) (u * stdPDFBook u) u :=
    fun u _ ↦ by
      convert (hasDerivAt_stdPDFBook u).neg using 1
      ring
  have hlim : Tendsto (fun u ↦ -stdPDFBook u) atTop (𝓝 0) := by
    simpa using tendsto_stdPDFBook.neg
  have hI : ∫ u in Set.Ioi x, u * stdPDFBook u = stdPDFBook x := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd integrable_mul_stdPDFBook.integrableOn hlim]
    ring
  have hup : ∫ u in Set.Ioi x, stdPDFBook u ≤ stdPDFBook x / x := by
    calc ∫ u in Set.Ioi x, stdPDFBook u ≤ ∫ u in Set.Ioi x, x⁻¹ * (u * stdPDFBook u) := by
          refine setIntegral_mono_on integrable_stdPDFBook.integrableOn
            (integrable_mul_stdPDFBook.const_mul x⁻¹).integrableOn measurableSet_Ioi
            fun u hu ↦ ?_
          rw [← mul_assoc]
          refine le_mul_of_one_le_left (stdPDFBook_nonneg u) ?_
          rw [inv_mul_eq_div, one_le_div hx]
          exact (Set.mem_Ioi.1 hu).le
      _ = stdPDFBook x / x := by rw [integral_const_mul, hI, inv_mul_eq_div]
  -- the lower bound
  have hd2 : ∀ u ∈ Set.Ici x, HasDerivAt (fun u ↦ -(u / (1 + u ^ 2) * stdPDFBook u))
      (stdPDFBook u * (1 - 2 / (1 + u ^ 2) ^ 2)) u := fun u _ ↦ by
    have hne : (1 + u ^ 2) ≠ 0 := by positivity
    convert (((hasDerivAt_id' (x := u)).div ((hasDerivAt_pow 2 u).const_add 1) hne).mul
      (hasDerivAt_stdPDFBook u)).neg using 1
    simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have hb : ∀ u : ℝ, ‖stdPDFBook u * (1 - 2 / (1 + u ^ 2) ^ 2)‖ ≤ stdPDFBook u := fun u ↦ by
    have h1 : 1 ≤ (1 + u ^ 2) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg u))
    have h2 : 2 / (1 + u ^ 2) ^ 2 ≤ 2 := div_le_self (by norm_num) h1
    have h3 : 0 ≤ 2 / (1 + u ^ 2) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdPDFBook_nonneg u)]
    exact mul_le_of_le_one_right (stdPDFBook_nonneg u) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hI2 : Integrable fun u ↦ stdPDFBook u * (1 - 2 / (1 + u ^ 2) ^ 2) := by
    refine integrable_stdPDFBook.mono' ?_ (ae_of_all _ hb)
    refine Measurable.aestronglyMeasurable ?_
    unfold stdPDFBook
    fun_prop
  have hlim2 : Tendsto (fun u ↦ -(u / (1 + u ^ 2) * stdPDFBook u)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun u ↦ ?_) tendsto_stdPDFBook
    have hp : 0 < 1 + u ^ 2 := by positivity
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdPDFBook_nonneg u), abs_div,
      abs_of_pos hp]
    refine mul_le_of_le_one_left (stdPDFBook_nonneg u) ((div_le_one hp).2 ?_)
    nlinarith [sq_nonneg (|u| - 1), sq_abs u, abs_nonneg u]
  have hlow : x / (1 + x ^ 2) * stdPDFBook x ≤ ∫ u in Set.Ioi x, stdPDFBook u := by
    calc x / (1 + x ^ 2) * stdPDFBook x
        = ∫ u in Set.Ioi x, stdPDFBook u * (1 - 2 / (1 + u ^ 2) ^ 2) := by
          rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd2 hI2.integrableOn hlim2]
          ring
      _ ≤ ∫ u in Set.Ioi x, stdPDFBook u := by
          refine setIntegral_mono_on hI2.integrableOn integrable_stdPDFBook.integrableOn
            measurableSet_Ioi fun u _ ↦ ?_
          have h3 : 0 ≤ 2 / (1 + u ^ 2) ^ 2 := by positivity
          exact mul_le_of_le_one_right (stdPDFBook_nonneg u) (by linarith)
  rw [hG]
  refine ⟨⟨hlow, hup⟩, fun h1 ↦ ⟨?_, ?_⟩⟩
  · refine le_trans ?_ hlow
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (stdPDFBook_nonneg x)
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have hs : 2 ≤ √(2 * π) := by
      have h4 := Real.sqrt_le_sqrt (show (2 : ℝ) ^ 2 ≤ 2 * π by nlinarith [Real.two_le_pi])
      rwa [Real.sqrt_sq (by norm_num)] at h4
    have hs0 : 0 < √(2 * π) := by positivity
    calc 2 * ∫ u in Set.Ioi x, stdPDFBook u ≤ 2 * (stdPDFBook x / x) := by linarith
      _ = exp (-x ^ 2 / 2) * (2 / (x * √(2 * π))) := by unfold stdPDFBook; ring
      _ ≤ exp (-x ^ 2 / 2) * 1 := by
          refine mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 ?_) (exp_pos _).le
          nlinarith
      _ = exp (-x ^ 2 / 2) := mul_one _

end Tails

section LogClock

/-- **Algorithm (the quotient of the law on a logarithmic clock).** The program `LogPath`
returns `B(t)/√t` at the times `t = e^{kd}`. From `t` to `t'` the value is multiplied by
`√(t/t')`, and the increment `B(t') - B(t)` adds a normal variable with the variance `1 - t/t'`.
The program `Peaks` returns the largest `B(t)/√(2 t log log t)` over the blocks
`2^j ≤ log t < 2^{j+1}`.

In Lean: for `t' = t e^d` the factor `keep = e^{-d/2}` is `√(t/t')`, and `keep^2 + sd^2 = 1`
for `sd = √(1 - e^{-d})`. So each step keeps the variance `1`. This is partial: only this
identity is proved, and not the law of the path or the program `Peaks`. -/
@[book "alg:bpth-lil"]
theorem bpth_lil_book {d : ℝ} (hd : 0 ≤ d) :
    exp (-d / 2) ^ 2 + √(1 - exp (-d)) ^ 2 = 1 ∧
      ∀ t : ℝ, 0 < t → exp (-d / 2) = √(t / (t * exp d)) := by
  have he : exp (-d) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 hd)
  have hsq : exp (-d / 2) ^ 2 = exp (-d) := by
    rw [sq, ← exp_add]
    congr 1
    ring
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [hsq, Real.sq_sqrt (by linarith)]
    ring
  · rw [div_mul_cancel_left₀ ht.ne', ← exp_neg, ← hsq, Real.sqrt_sq (exp_pos _).le]

end LogClock

section Increase

/-- **Definition (point of increase).** A time `t > 0` is a point of increase of a function
`f : [0, ∞) → ℝ` if there is an `ε ∈ (0, t]` with `f(u) ≤ f(t)` for `u ∈ [t - ε, t]` and
`f(t) ≤ f(v)` for `v ∈ [t, t + ε]`.

In Lean: the domain `[0, ∞)` is `ℝ≥0`. -/
@[book "def:bpth-point-of-increase"]
def IsPointOfIncreaseBook (f : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop :=
  0 < t ∧ ∃ ε, 0 < ε ∧ ε ≤ t ∧ (∀ u ∈ Set.Icc (t - ε) t, f u ≤ f t) ∧
    ∀ v ∈ Set.Icc t (t + ε), f t ≤ f v

/-- One step of `PointsOfIncrease` at the time `k`: drop the kept times with a value above
`b_k`, and keep `k` if `b_k` is at least the running maximum `top`. The stack has the last time
first. -/
noncomputable def increaseStepBook (b : ℕ → ℝ) (st : List ℕ × ℝ) (k : ℕ) : List ℕ × ℝ :=
  if st.2 ≤ b k then (k :: st.1.dropWhile fun i ↦ decide (b k < b i), b k)
  else (st.1.dropWhile fun i ↦ decide (b k < b i), st.2)

/-- The program `PointsOfIncrease` for the walk `b_0, …, b_{n-1}`. The start `top = b_0` acts as
`top = -∞`, since the time `0` is kept in both cases. -/
noncomputable def pointsOfIncreaseBook (b : ℕ → ℝ) (n : ℕ) : List ℕ :=
  ((List.range n).foldl (increaseStepBook b) ([], b 0)).1.reverse

theorem mem_of_mem_dropWhile_book {p : ℕ → Bool} {l : List ℕ} {k : ℕ}
    (h : k ∈ l.dropWhile p) : k ∈ l :=
  (List.dropWhile_suffix p).subset h

theorem increaseStepBook_inv (b : ℕ → ℝ) (m : ℕ) :
    (∀ i < m, b i ≤ ((List.range m).foldl (increaseStepBook b) ([], b 0)).2) ∧
      ∀ k ∈ ((List.range m).foldl (increaseStepBook b) ([], b 0)).1,
        k < m ∧ ∀ i ≤ k, b i ≤ b k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show List.range (m + 1) = List.range m ++ [m] from List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    generalize (List.range m).foldl (increaseStepBook b) ([], b 0) = st at ih ⊢
    obtain ⟨h1, h2⟩ := ih
    unfold increaseStepBook
    split_ifs with h
    · refine ⟨fun i hi ↦ ?_, fun k hk ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · exact (h1 i hi).trans h
        · rw [hi]
      · rcases List.mem_cons.1 hk with hk | hk
        · rw [hk]
          refine ⟨Nat.lt_succ_self m, fun i hi ↦ ?_⟩
          rcases Nat.lt_or_eq_of_le hi with hi | hi
          · exact (h1 i hi).trans h
          · rw [hi]
        · obtain ⟨hk1, hk2⟩ := h2 k (mem_of_mem_dropWhile_book hk)
          exact ⟨Nat.lt_succ_of_lt hk1, hk2⟩
    · refine ⟨fun i hi ↦ ?_, fun k hk ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · exact h1 i hi
        · rw [hi]
          exact (not_le.1 h).le
      · obtain ⟨hk1, hk2⟩ := h2 k (mem_of_mem_dropWhile_book hk)
        exact ⟨Nat.lt_succ_of_lt hk1, hk2⟩

/-- **Algorithm (the points of increase of a walk).** The program `PointsOfIncrease` returns
the times `k` with `b_i ≤ b_k` for `i ≤ k` and `b_k ≤ b_j` for `j ≥ k`.

In Lean: each time `k` of the output is a time of the walk with `b_i ≤ b_k` for all `i ≤ k`.
This is partial: the condition `b_k ≤ b_j` for `j ≥ k`, and that each such time is in the
output, are not proved. -/
@[book "alg:bpth-increase"]
theorem bpth_increase_book (b : ℕ → ℝ) (n : ℕ) :
    ∀ k ∈ pointsOfIncreaseBook b n, k < n ∧ ∀ i ≤ k, b i ≤ b k := fun k hk ↦
  (increaseStepBook_inv b n).2 k (List.mem_reverse.1 hk)

end Increase

section Zeros

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Definition (zero set).** The zero set of Brownian motion is the random set
`Z = {t ≥ 0 : B_t = 0}`.

In Lean: the set for the outcome `ω`, as a set of times in `ℝ≥0`. -/
@[book "def:bpth-zero-set"]
def zeroSetBook (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : Set ℝ≥0 :=
  {t | B t ω = 0}

theorem measure_eval_eq_zero_book {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {t : ℝ≥0}
    (ht : t ≠ 0) : P {ω | B t ω = 0} = 0 := by
  have h := hB.hasLaw_eval t
  have e : P {ω | B t ω = 0} = P.map (B t) {0} := by
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable (measurableSet_singleton 0)]
    rfl
  rw [e, h.map_eq, gaussianReal_apply 0 ht]
  exact setLIntegral_measure_zero _ _ Real.volume_singleton

/-- **Proposition (the zero set is closed, unbounded and null).** Almost surely `Z` is closed
and unbounded, and its Lebesgue measure is `0`.

In Lean: for a Brownian motion `B` whose map `(t, ω) ↦ B_t(ω)` is measurable, almost surely
`Z` is closed and its image in `ℝ` has the Lebesgue measure `0`. This is partial: the
unboundedness is not stated, and the joint measurability is a hypothesis. -/
@[book "prop:bpth-zero-set"]
theorem bpth_zero_set_book [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hmeas : Measurable fun p : ℝ≥0 × Ω ↦ B p.1 p.2) :
    ∀ᵐ ω ∂P, IsClosed (zeroSetBook B ω) ∧
      volume (((↑) : ℝ≥0 → ℝ) '' zeroSetBook B ω) = 0 := by
  set E : Set (Ω × ℝ) := {p | 0 ≤ p.2 ∧ B p.2.toNNReal p.1 = 0} with hE
  have hEm : MeasurableSet E := by
    rw [hE, Set.ofPred_and]
    refine (measurableSet_le (f := fun _ : Ω × ℝ ↦ (0 : ℝ)) (g := Prod.snd) measurable_const
      measurable_snd).inter ?_
    exact (hmeas.comp (measurable_snd.real_toNNReal.prodMk measurable_fst))
      (measurableSet_singleton (0 : ℝ))
  have hslice : ∀ ω, ((↑) : ℝ≥0 → ℝ) '' zeroSetBook B ω = Prod.mk ω ⁻¹' E := fun ω ↦ by
    ext t
    rw [Set.mem_preimage, hE, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.2, by simpa [zeroSetBook] using hs⟩
    · rintro ⟨h0, h⟩
      exact ⟨t.toNNReal, h, Real.coe_toNNReal t h0⟩
  have hP : P.prod volume E = 0 := by
    rw [Measure.prod_apply_symm hEm]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    refine (ae_iff.2 (measure_mono_null (fun t ht ↦ ?_) (Real.volume_singleton (a := 0))))
    by_contra h0
    apply ht
    rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.1 h0) with hlt | hlt
    · have : (fun ω ↦ (ω, t)) ⁻¹' E = ∅ := by
        ext ω
        simp only [hE, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ absurd h.1 (not_le.2 hlt)
      change P ((fun ω ↦ (ω, t)) ⁻¹' E) = 0
      rw [this, measure_empty]
    · have : (fun ω ↦ (ω, t)) ⁻¹' E = {ω | B t.toNNReal ω = 0} := by
        ext ω
        simp only [hE, Set.mem_preimage, Set.mem_ofPred_eq, and_iff_right_iff_imp]
        exact fun _ ↦ hlt.le
      change P ((fun ω ↦ (ω, t)) ⁻¹' E) = 0
      rw [this, measure_eval_eq_zero_book hB.toIsPreBrownianReal
        (Real.toNNReal_pos.2 hlt).ne']
  filter_upwards [hB.cont, (Measure.measure_prod_null hEm).1 hP] with ω hc hz
  refine ⟨isClosed_eq hc continuous_const, ?_⟩
  rw [hslice]
  exact hz

/-- **Algorithm (sign changes on dyadic grids).** The program `SignChanges` takes a path at the
times `k/2^n` and returns, for each `j = 0, …, n`, the number of intervals `[kh, (k+1)h]` with
`h = 2^{-j}` and `k ≥ 1` whose two end values have different signs.

In Lean: `b_i` is the value at the time `i/2^n`, the step is `w = 2^{n-j}`, and an interval
changes sign if exactly one of its end values is positive. -/
@[book "alg:bpth-zeros"]
noncomputable def signChangesBook (b : ℕ → ℝ) (n : ℕ) : List ℕ :=
  (List.range (n + 1)).map fun j ↦
    #{k ∈ Ico 1 (2 ^ j) | (0 < b (k * 2 ^ (n - j)) ↔ ¬ 0 < b ((k + 1) * 2 ^ (n - j)))}

end Zeros

end Math3.P4
