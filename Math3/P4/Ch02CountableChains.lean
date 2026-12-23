/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Math3.Core

/-!
# P4 Chapter 2: Chains on countable sets

This module states and proves results of Chapter 2 of the volume P4.

* The simulation of a chain from a step rule and a sequence of random inputs.
* Hitting times, return times, the times of the visits and the excursions, as functions of a
  path `ω : ℕ → S`.
* Invariant measures, and the two invariant measures of the walk on `ℤ` with a drift.
* Null recurrent states.
* The bounds on `binom(2n, n) 4^{-n}` that show that the walk on `ℤ` has an infinite mean return
  time.
* The invariant measure of a birth and death chain, and the bound on the tail that the truncated
  stationary law uses.

Not stated here: the strong Markov property and all of the recurrence theory (closed classes,
the excursions as i.i.d. blocks, the invariant measure from the excursions, positive recurrence,
the ergodic theorem, the product chain, the convergence theorem and the cyclic classes);
Mathlib has no recurrence theory for chains. The transience of the walk with a drift, the law of
the return time of the simple walk, and the positive recurrence part of the birth and death
chains are not stated either.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P4

open MeasureTheory Finset
open scoped ENNReal

section Paths

variable {S U : Type*}

/-- **Algorithm (simulate a chain).** `Simulate` runs the chain with the step rule `step` from
`x0` for `n` steps, and returns `X_0, …, X_n`, with `X_{k+1} = step(rng, X_k)`.

In Lean: the random inputs are a sequence `u : ℕ → U`, one for each step, and the result is the
whole path `k ↦ X_k`. `simulateBook_zero` and `simulateBook_succ` are its spec, and
`simulateListBook` returns the list `X_0, …, X_n` of the program. -/
@[book "alg:cmc-simulate"]
def simulateBook (step : S → U → S) (x0 : S) (u : ℕ → U) : ℕ → S
  | 0 => x0
  | k + 1 => step (simulateBook step x0 u k) (u k)

theorem simulateBook_zero (step : S → U → S) (x0 : S) (u : ℕ → U) :
    simulateBook step x0 u 0 = x0 :=
  rfl

theorem simulateBook_succ (step : S → U → S) (x0 : S) (u : ℕ → U) (k : ℕ) :
    simulateBook step x0 u (k + 1) = step (simulateBook step x0 u k) (u k) :=
  rfl

/-- The list `X_0, …, X_n` that the program `Simulate` returns. -/
def simulateListBook (step : S → U → S) (x0 : S) (u : ℕ → U) (n : ℕ) : List S :=
  (List.range (n + 1)).map (simulateBook step x0 u)

theorem length_simulateListBook (step : S → U → S) (x0 : S) (u : ℕ → U) (n : ℕ) :
    (simulateListBook step x0 u n).length = n + 1 := by
  simp [simulateListBook]

/-- **Definition (hitting time).** Let `A ⊆ S`. The hitting time of `A` is
`τ_A = inf {n ≥ 0 : X_n ∈ A}`, with `inf ∅ = ∞`.

In Lean: a function of the path `ω`, with values in `ℕ∞`. -/
@[book "def:cmc-hitting-time"]
noncomputable def hittingTimeBook (A : Set S) (ω : ℕ → S) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ω n ∈ A), (n : ℕ∞)

theorem hittingTimeBook_le {A : Set S} {ω : ℕ → S} {n : ℕ} (h : ω n ∈ A) :
    hittingTimeBook A ω ≤ n :=
  iInf₂_le n h

theorem hittingTimeBook_eq_top_iff (A : Set S) (ω : ℕ → S) :
    hittingTimeBook A ω = ⊤ ↔ ∀ n, ω n ∉ A := by
  simp [hittingTimeBook, iInf_eq_top]

/-- The time of the `k`-th visit to `x` after the time `0`: `τ_x^{(0)} = 0` and
`τ_x^{(k)} = inf {n > τ_x^{(k-1)} : X_n = x}`. -/
noncomputable def visitTimeBook [DecidableEq S] (x : S) (ω : ℕ → S) : ℕ → ℕ∞
  | 0 => 0
  | k + 1 => ⨅ (n : ℕ) (_ : visitTimeBook x ω k < n ∧ ω n = x), (n : ℕ∞)

/-- **Definition (return times).** The first return time to `x` is
`τ_x^+ = inf {n ≥ 1 : X_n = x}`, and `m_x = E_x[τ_x^+]` is the mean return time to `x`. Let
`τ_x^{(0)} = 0` and `τ_x^{(k)} = inf {n > τ_x^{(k-1)} : X_n = x}` for `k ≥ 1`.

In Lean: `returnTimeBook x ω` is `τ_x^+` on the path `ω`, `visitTimeBook x ω k` is
`τ_x^{(k)}`, and `meanReturnTimeBook μ x` is `m_x` for the path law `μ`, which is to be the law
of the chain from `x`. The first visit after `0` is the first return (`visitTimeBook_one`). -/
@[book "def:cmc-return-time"]
noncomputable def returnTimeBook (x : S) (ω : ℕ → S) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ ω n = x), (n : ℕ∞)

/-- The mean return time `m_x = E_x[τ_x^+]` for the path law `μ`. -/
noncomputable def meanReturnTimeBook [MeasurableSpace S] (μ : Measure (ℕ → S)) (x : S) : ℝ≥0∞ :=
  ∫⁻ ω, (returnTimeBook x ω : ℝ≥0∞) ∂μ

theorem visitTimeBook_one [DecidableEq S] (x : S) (ω : ℕ → S) :
    visitTimeBook x ω 1 = returnTimeBook x ω := by
  simp only [visitTimeBook, returnTimeBook]
  refine iInf_congr fun n ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
  rw [Nat.cast_pos, pos_iff_ne_zero, Nat.one_le_iff_ne_zero]

/-- **Definition (excursion of a chain).** For `k ≥ 1` the `k`-th excursion from `x` is the
finite sequence `E_k = (X_{τ_x^{(k-1)}}, …, X_{τ_x^{(k)} - 1})`, and
`L_k = τ_x^{(k)} - τ_x^{(k-1)}` is its length.

In Lean: `excursionBook x ω k` is `E_{k+1}`, the list of the states from the time
`τ_x^{(k)}` up to the time before `τ_x^{(k+1)}`; its length is `L_{k+1}`
(`length_excursionBook`). The times are taken in `ℕ`, which is right when `x` is recurrent and
the visit times are finite. -/
@[book "def:cmc-excursion"]
noncomputable def excursionBook [DecidableEq S] (x : S) (ω : ℕ → S) (k : ℕ) : List S :=
  (List.range' (visitTimeBook x ω k).toNat
    ((visitTimeBook x ω (k + 1)).toNat - (visitTimeBook x ω k).toNat)).map ω

theorem length_excursionBook [DecidableEq S] (x : S) (ω : ℕ → S) (k : ℕ) :
    (excursionBook x ω k).length =
      (visitTimeBook x ω (k + 1)).toNat - (visitTimeBook x ω k).toNat := by
  simp [excursionBook]

end Paths

section Invariant

variable {S : Type*}

/-- **Definition (invariant measure of a chain).** Let `P` be a transition matrix on a countable
set `S`. An invariant measure is a function `λ : S → [0, ∞)`, not identically `0`, with
`∑_x λ(x) P(x, y) = λ(y)` for each `y ∈ S`.

In Lean: `P` and `λ` take values in `[0, ∞]`, and `λ` is asked to have finite values. -/
@[book "def:cmc-invariant-measure"]
def IsInvariantBook (P : S → S → ℝ≥0∞) (lam : S → ℝ≥0∞) : Prop :=
  (∀ x, lam x ≠ ⊤) ∧ lam ≠ 0 ∧ ∀ y, ∑' x, lam x * P x y = lam y

/-- The walk on `ℤ` with `P(x, x + 1) = p` and `P(x, x - 1) = 1 - p`. -/
noncomputable def walkBook (p : ℝ) (x y : ℤ) : ℝ≥0∞ :=
  if y = x + 1 then ENNReal.ofReal p else if y = x - 1 then ENNReal.ofReal (1 - p) else 0

theorem tsum_walkBook (p : ℝ) (f : ℤ → ℝ≥0∞) (y : ℤ) :
    ∑' x, f x * walkBook p x y =
      f (y - 1) * ENNReal.ofReal p + f (y + 1) * ENNReal.ofReal (1 - p) := by
  rw [tsum_eq_sum (s := {y - 1, y + 1})]
  · rw [sum_pair (show y - 1 ≠ y + 1 by omega), walkBook, walkBook,
      ite_eq_left (show y = y - 1 + 1 by omega), ite_eq_right (show ¬ (y = y + 1 + 1) by omega),
      ite_eq_left (show y = y + 1 - 1 by omega)]
  · intro x hx
    simp only [mem_insert, mem_singleton, not_or] at hx
    rw [walkBook, ite_eq_right (show ¬ (y = x + 1) by omega),
      ite_eq_right (show ¬ (y = x - 1) by omega), mul_zero]

theorem walk_zpow_aux {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (y : ℤ) :
    (p / (1 - p)) ^ (y - 1) * p + (p / (1 - p)) ^ (y + 1) * (1 - p) = (p / (1 - p)) ^ y := by
  have hp : p ≠ 0 := hp0.ne'
  have hq : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hr : p / (1 - p) ≠ 0 := div_ne_zero hp hq
  have h1 : (p / (1 - p))⁻¹ * p = 1 - p := by
    rw [inv_div]
    field_simp
  have h2 : p / (1 - p) * (1 - p) = p := by
    field_simp
  rw [zpow_sub_one₀ hr, zpow_add_one₀ hr, mul_assoc, h1, mul_assoc, h2]
  ring

/-- **Proposition (invariant measures of a transient walk).** Let `0 < p < 1` with `p ≠ 1/2`,
and `q = 1 - p`. The walk on `ℤ` with `P(x, x + 1) = p` and `P(x, x - 1) = q` is transient. Both
`λ_1(x) = 1` and `λ_2(x) = (p/q)^x` are invariant measures, and neither is a multiple of the
other.

In Lean: partial. The two measures are invariant, and neither is a multiple of the other. The
transience of the walk is not stated. -/
@[book "prop:cmc-transient-invariant"]
theorem transient_invariant_book {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp2 : p ≠ 1 / 2) :
    IsInvariantBook (walkBook p) (fun _ ↦ 1) ∧
      IsInvariantBook (walkBook p) (fun x ↦ ENNReal.ofReal ((p / (1 - p)) ^ x)) ∧
      ∀ c : ℝ≥0∞,
        ¬ (∀ x : ℤ, ENNReal.ofReal ((p / (1 - p)) ^ x) = c * 1) ∧
          ¬ (∀ x : ℤ, (1 : ℝ≥0∞) = c * ENNReal.ofReal ((p / (1 - p)) ^ x)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hr : 0 < p / (1 - p) := div_pos hp0 hq
  have hne : ENNReal.ofReal (p / (1 - p)) ≠ 1 := by
    intro h
    rw [ENNReal.ofReal_eq_one, div_eq_one_iff_eq hq.ne'] at h
    exact hp2 (by linarith)
  refine ⟨⟨fun _ ↦ ENNReal.one_ne_top, fun h ↦ one_ne_zero (congrFun h 0), fun y ↦ ?_⟩,
    ⟨fun _ ↦ ENNReal.ofReal_ne_top, fun h ↦ ?_, fun y ↦ ?_⟩, fun c ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [tsum_walkBook]
    beta_reduce
    rw [one_mul, one_mul, ← ENNReal.ofReal_add hp0.le hq.le,
      show p + (1 - p) = 1 by ring, ENNReal.ofReal_one]
  · have := congrFun h 0
    simp at this
  · rw [tsum_walkBook]
    beta_reduce
    rw [← ENNReal.ofReal_mul (zpow_nonneg hr.le _),
      ← ENNReal.ofReal_mul (zpow_nonneg hr.le _),
      ← ENNReal.ofReal_add (mul_nonneg (zpow_nonneg hr.le _) hp0.le)
        (mul_nonneg (zpow_nonneg hr.le _) hq.le),
      walk_zpow_aux hp0 hp1]
  · have h0 := h 0
    have h1 := h 1
    simp only [zpow_zero, ENNReal.ofReal_one, mul_one, zpow_one] at h0 h1
    exact hne (h1.trans h0.symm)
  · have h0 := h 0
    have h1 := h 1
    simp only [zpow_zero, ENNReal.ofReal_one, mul_one, zpow_one] at h0 h1
    rw [← h0, one_mul] at h1
    exact hne h1.symm

/-- **Definition (null recurrent state).** A recurrent state `x` is null recurrent if
`m_x = E_x[τ_x^+] = ∞`.

In Lean: for the path law `μ` of the chain from `x`, the state is recurrent when
`μ(τ_x^+ < ∞) = 1`, and null recurrent when it is recurrent and `m_x = ∞`. -/
@[book "def:cmc-null-recurrent"]
def IsNullRecurrentBook [MeasurableSpace S] (μ : Measure (ℕ → S)) (x : S) : Prop :=
  μ {ω | returnTimeBook x ω < ⊤} = 1 ∧ meanReturnTimeBook μ x = ⊤

end Invariant

section SimpleWalk

/-- The number `binom(2n, n) 4^{-n}`. -/
noncomputable def centralRatioBook (n : ℕ) : ℝ :=
  (n.centralBinom : ℝ) / 4 ^ n

theorem centralRatioBook_zero : centralRatioBook 0 = 1 := by
  simp [centralRatioBook]

theorem centralRatioBook_nonneg (n : ℕ) : 0 ≤ centralRatioBook n := by
  unfold centralRatioBook
  positivity

theorem centralRatioBook_succ (n : ℕ) :
    ((n : ℝ) + 1) * 2 * centralRatioBook (n + 1) = (2 * n + 1) * centralRatioBook n := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ n)
  push_cast at h
  unfold centralRatioBook
  linear_combination (1 / (2 * (4 : ℝ) ^ n)) * h

theorem centralRatioBook_sq_upper (n : ℕ) : centralRatioBook n ^ 2 * (2 * n + 1) ≤ 1 := by
  induction n with
  | zero => simp [centralRatioBook_zero]
  | succ n ih =>
    have hrec := centralRatioBook_succ n
    set a := centralRatioBook n
    set b := centralRatioBook (n + 1)
    push_cast
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have key : (2 * (n : ℝ) + 2) ^ 2 * (b ^ 2 * (2 * (n + 1) + 1)) ≤ (2 * (n : ℝ) + 2) ^ 2 * 1 := by
      rw [show (2 * (n : ℝ) + 2) ^ 2 * (b ^ 2 * (2 * (n + 1) + 1)) =
        (((n : ℝ) + 1) * 2 * b) ^ 2 * (2 * n + 3) by ring, hrec]
      have := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ (2 * n + 1) * (2 * n + 3))
      nlinarith [this]
    exact le_of_mul_le_mul_left key (by positivity)

theorem centralRatioBook_sq_lower {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ centralRatioBook n ^ 2 * (4 * n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := centralRatioBook_succ 0
    rw [centralRatioBook_zero] at h
    norm_num at h
    norm_num [show centralRatioBook 1 = 1 / 2 by linarith]
  | succ n hn ih =>
    have hrec := centralRatioBook_succ n
    set a := centralRatioBook n
    set b := centralRatioBook (n + 1)
    push_cast
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : ((n : ℝ) + 1) ≤ ((2 * n + 1) * a) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ (2 * n + 1) ^ 2)
      have h3 : 4 * (n : ℝ) * (n + 1) ≤ 4 * n * ((2 * n + 1) * a) ^ 2 := by nlinarith [h2]
      exact le_of_mul_le_mul_left h3 (by positivity)
    have key : (2 * (n : ℝ) + 2) ^ 2 * 1 ≤ (2 * (n : ℝ) + 2) ^ 2 * (b ^ 2 * (4 * (n + 1))) := by
      rw [show (2 * (n : ℝ) + 2) ^ 2 * (b ^ 2 * (4 * (n + 1))) =
        (((n : ℝ) + 1) * 2 * b) ^ 2 * (4 * (n + 1)) by ring, hrec]
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * (n + 1))]
    exact le_of_mul_le_mul_left key (by positivity)

/-- **Proposition (the return time of the walk on `ℤ`).** For the simple random walk on `ℤ`
and each `n ≥ 1`, `P_0(τ_0^+ > 2n) = binom(2n, n) 4^{-n}`, and
`1/(2√n) ≤ binom(2n, n) 4^{-n} ≤ 1/√(2n + 1)`. In particular `m_0 = ∞`, and `0` is null
recurrent.

In Lean: partial. The two bounds on `binom(2n, n) 4^{-n}`, by induction on `n`. The law of the
return time and the null recurrence of `0` are not stated. -/
@[book "prop:cmc-srw-null"]
theorem srw_null_book {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * √(n : ℝ)) ≤ (n.centralBinom : ℝ) / 4 ^ n ∧
      (n.centralBinom : ℝ) / 4 ^ n ≤ 1 / √(2 * n + 1) := by
  have ha := centralRatioBook_nonneg n
  have hlo := centralRatioBook_sq_lower hn
  have hup := centralRatioBook_sq_upper n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < √(2 * (n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  have e1 := Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith)
  have e2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * n + 1 by linarith)
  change 1 / (2 * √(n : ℝ)) ≤ centralRatioBook n ∧ centralRatioBook n ≤ 1 / √(2 * n + 1)
  set a := centralRatioBook n
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have ht : 1 ≤ (a * (2 * √(n : ℝ))) ^ 2 := by
      rw [show (a * (2 * √(n : ℝ))) ^ 2 = a ^ 2 * (4 * √(n : ℝ) ^ 2) by ring, e1]
      exact hlo
    nlinarith [mul_nonneg ha (by positivity : (0 : ℝ) ≤ 2 * √(n : ℝ))]
  · rw [le_div_iff₀ hs2]
    have ht : (a * √(2 * (n : ℝ) + 1)) ^ 2 ≤ 1 := by
      rw [mul_pow, e2]
      exact hup
    nlinarith [mul_nonneg ha hs2.le, sq_nonneg (a * √(2 * (n : ℝ) + 1) - 1)]

end SimpleWalk

section BirthDeath

/-- The birth and death chain on `ℕ` with `P(k, k + 1) = p_k`, `P(k, k - 1) = q_k` and
`P(k, k) = 1 - p_k - q_k`. -/
noncomputable def birthDeathBook (p q : ℕ → ℝ) (x y : ℕ) : ℝ≥0∞ :=
  if y = x + 1 then ENNReal.ofReal (p x)
  else if x = y + 1 then ENNReal.ofReal (q x)
  else if x = y then ENNReal.ofReal (1 - p x - q x) else 0

/-- The weights `w_0 = 1` and `w_k = ∏_{j=1}^{k} p_{j-1} / q_j`. -/
noncomputable def birthDeathWeightBook (p q : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ range k, p j / q (j + 1)

theorem birthDeathWeightBook_succ (p q : ℕ → ℝ) (k : ℕ) :
    birthDeathWeightBook p q (k + 1) = birthDeathWeightBook p q k * (p k / q (k + 1)) :=
  prod_range_succ _ _

theorem birthDeathWeightBook_nonneg {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hq : ∀ k, 0 < q (k + 1)) (k : ℕ) : 0 ≤ birthDeathWeightBook p q k :=
  prod_nonneg fun j _ ↦ (div_pos (hp j) (hq j)).le

theorem birthDeathWeightBook_balance {p q : ℕ → ℝ} (hq : ∀ k, 0 < q (k + 1)) (k : ℕ) :
    birthDeathWeightBook p q (k + 1) * q (k + 1) = birthDeathWeightBook p q k * p k := by
  rw [birthDeathWeightBook_succ]
  have := (hq k).ne'
  field_simp

/-- **Proposition (positive recurrence of birth and death chains).** Let `w_0 = 1` and
`w_k = ∏_{j=1}^{k} p_{j-1} / q_j` for `k ≥ 1`. Then `w` is an invariant measure of the chain.
The chain is positive recurrent if and only if `∑_k w_k < ∞`, and then
`π(k) = w_k / ∑_j w_j`.

In Lean: partial. Only the first part: under the conditions of the book, `q_0 = 0`, `p_k > 0`,
`q_k > 0` for `k ≥ 1` and `p_k + q_k ≤ 1`, the weights are an invariant measure. The positive
recurrence part is not stated. -/
@[book "prop:cmc-birth-death"]
theorem birth_death_book {p q : ℕ → ℝ} (hq0 : q 0 = 0) (hp : ∀ k, 0 < p k)
    (hq : ∀ k, 0 < q (k + 1)) (hpq : ∀ k, p k + q k ≤ 1) :
    IsInvariantBook (birthDeathBook p q) fun k ↦ ENNReal.ofReal (birthDeathWeightBook p q k) := by
  have hw := birthDeathWeightBook_nonneg hp hq
  have hr : ∀ k, 0 ≤ 1 - p k - q k := fun k ↦ by linarith [hpq k]
  have up : ∀ k, birthDeathBook p q k (k + 1) = ENNReal.ofReal (p k) := fun k ↦ by
    rw [birthDeathBook, ite_eq_left rfl]
  have down : ∀ k, birthDeathBook p q (k + 1) k = ENNReal.ofReal (q (k + 1)) := fun k ↦ by
    rw [birthDeathBook, ite_eq_right (show ¬ (k = k + 1 + 1) by omega), ite_eq_left rfl]
  have stay : ∀ k, birthDeathBook p q k k = ENNReal.ofReal (1 - p k - q k) := fun k ↦ by
    rw [birthDeathBook, ite_eq_right (show ¬ (k = k + 1) by omega),
      ite_eq_right (show ¬ (k = k + 1) by omega), ite_eq_left rfl]
  have far : ∀ x y, y ≠ x + 1 → x ≠ y + 1 → x ≠ y → birthDeathBook p q x y = 0 :=
    fun x y h1 h2 h3 ↦ by rw [birthDeathBook, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  refine ⟨fun _ ↦ ENNReal.ofReal_ne_top, fun h ↦ ?_, fun y ↦ ?_⟩
  · have := congrFun h 0
    simp [birthDeathWeightBook] at this
  · rcases y with _ | m
    · rw [tsum_eq_sum (s := {0, 0 + 1})]
      · rw [sum_pair (by omega)]
        beta_reduce
        rw [stay, down 0, ← ENNReal.ofReal_mul (hw 0),
          ← ENNReal.ofReal_mul (hw (0 + 1)), ← ENNReal.ofReal_add (mul_nonneg (hw 0) (hr 0))
            (mul_nonneg (hw (0 + 1)) (hq 0).le)]
        congr 1
        have hb := birthDeathWeightBook_balance (p := p) hq 0
        have hw0 : birthDeathWeightBook p q 0 = 1 := by simp [birthDeathWeightBook]
        rw [hw0] at hb
        rw [hw0, hq0]
        linarith
      · intro x hx
        simp only [mem_insert, mem_singleton, not_or] at hx
        rw [far x 0 (by omega) (by omega) (by omega), mul_zero]
    · rw [tsum_eq_sum (s := {m, m + 1, m + 1 + 1})]
      · rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega), sum_pair (by omega)]
        beta_reduce
        rw [up, stay, down,
          ← ENNReal.ofReal_mul (hw _), ← ENNReal.ofReal_mul (hw _), ← ENNReal.ofReal_mul (hw _),
          ← ENNReal.ofReal_add (mul_nonneg (hw _) (hr _)) (mul_nonneg (hw _) (hq _).le),
          ← ENNReal.ofReal_add (mul_nonneg (hw _) (hp _).le)
            (add_nonneg (mul_nonneg (hw _) (hr _)) (mul_nonneg (hw _) (hq _).le))]
        congr 1
        have h1 := birthDeathWeightBook_balance (p := p) hq m
        have h2 := birthDeathWeightBook_balance (p := p) hq (m + 1)
        linear_combination h2 - h1
      · intro x hx
        simp only [mem_insert, mem_singleton, not_or] at hx
        rw [far x (m + 1) (by omega) (by omega) (by omega), mul_zero]

/-- **Algorithm (the stationary law of a birth and death chain, truncated).**
`StationaryTruncated` computes the weights `w_0, …, w_K`, their sum `W` and the law
`w_k / W` on `{0, …, K}`. For `r < 1` with `p(k) / q(k + 1) ≤ r` for each `k ≥ K`, the tail of
the weights beyond `K` is at most `T = w_K r / (1 - r)`, and the program returns `T / (W + T)`
as a bound on the distance to the true law.

In Lean: partial. `stationaryTruncatedBook` returns the law on `{0, …, K}` and the bound. It is
a law (`sum_stationaryTruncatedBook`), and the tail of the weights is at most `T`
(`tail_birthDeathWeightBook_le`). That `T / (W + T)` bounds the total variation distance is not
stated. -/
@[book "alg:cmc-stationary-truncated"]
noncomputable def stationaryTruncatedBook (p q : ℕ → ℝ) (K : ℕ) (r : ℝ) : (ℕ → ℝ) × ℝ :=
  let W := ∑ k ∈ range (K + 1), birthDeathWeightBook p q k
  let T := birthDeathWeightBook p q K * r / (1 - r)
  (fun k ↦ birthDeathWeightBook p q k / W, T / (W + T))

theorem sum_stationaryTruncatedBook {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hq : ∀ k, 0 < q (k + 1)) (K : ℕ) (r : ℝ) :
    ∑ k ∈ range (K + 1), (stationaryTruncatedBook p q K r).1 k = 1 := by
  have hW : 0 < ∑ k ∈ range (K + 1), birthDeathWeightBook p q k := by
    rw [sum_range_succ']
    have : birthDeathWeightBook p q 0 = 1 := by simp [birthDeathWeightBook]
    rw [this]
    have := sum_nonneg fun k (_ : k ∈ range K) ↦ birthDeathWeightBook_nonneg hp hq (k + 1)
    linarith
  simp only [stationaryTruncatedBook]
  rw [← sum_div, div_self hW.ne']

theorem birthDeathWeightBook_le_pow {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hq : ∀ k, 0 < q (k + 1)) {K : ℕ} {r : ℝ} (hr : ∀ k, K ≤ k → p k / q (k + 1) ≤ r) (j : ℕ) :
    birthDeathWeightBook p q (K + j) ≤ birthDeathWeightBook p q K * r ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, birthDeathWeightBook_succ, pow_succ, ← mul_assoc]
    exact mul_le_mul ih (hr _ (by omega)) (div_pos (hp _) (hq _)).le
      (le_trans (birthDeathWeightBook_nonneg hp hq _) ih)

theorem tail_birthDeathWeightBook_le {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hq : ∀ k, 0 < q (k + 1)) {K : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hr : ∀ k, K ≤ k → p k / q (k + 1) ≤ r) (N : ℕ) :
    ∑ j ∈ range N, birthDeathWeightBook p q (K + (j + 1)) ≤
      birthDeathWeightBook p q K * r / (1 - r) := by
  have hwK := birthDeathWeightBook_nonneg hp hq K
  have hg : (∑ j ∈ range N, r ^ j) * (1 - r) ≤ 1 := by
    have h := geom_sum_mul r N
    have : 0 ≤ r ^ N := pow_nonneg hr0 N
    linarith
  calc ∑ j ∈ range N, birthDeathWeightBook p q (K + (j + 1))
      ≤ ∑ j ∈ range N, birthDeathWeightBook p q K * r * r ^ j :=
        sum_le_sum fun j _ ↦ by
          rw [mul_assoc, ← pow_succ']
          exact birthDeathWeightBook_le_pow hp hq hr (j + 1)
    _ = birthDeathWeightBook p q K * r * ∑ j ∈ range N, r ^ j := by rw [mul_sum]
    _ ≤ birthDeathWeightBook p q K * r / (1 - r) := by
        rw [le_div_iff₀ (sub_pos.mpr hr1), mul_assoc (birthDeathWeightBook p q K * r)]
        exact mul_le_of_le_one_right (mul_nonneg hwK hr0) hg

end BirthDeath

end Math3.P4
