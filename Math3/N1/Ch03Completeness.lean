/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Math3.N1.Ch01RealNumbers

/-!
# N1 Chapter 3: Completeness at work

This module states and proves the results of Chapter 3 of the volume N1.

* Monotone sequences, and the monotone convergence theorem: an increasing sequence that is
  bounded above tends to its supremum. An increasing sequence that is not bounded above tends
  to infinity.
* Heron's iteration for `√c` converges, and its error is squared at each step.
* The sequences `(1 + 1/n)ⁿ` and `(1 + 1/n)ⁿ⁺¹` are strictly monotone and have a common limit,
  Euler's number `e`, which is Mathlib's `Real.exp 1`.
* Subsequences, peaks, the Bolzano-Weierstrass theorem and monotone subsequences.
* Cauchy sequences and the Cauchy criterion, and the test with geometric steps.
* The limit superior and the limit inferior of a bounded sequence, their test with epsilon, and
  their relation to the limits of subsequences and to convergence.

A sequence is a function `ℕ → ℝ`, numbered from 0, and a limit is Mathlib's
`Filter.Tendsto a Filter.atTop (nhds L)`. A bounded sequence is one with `|aₙ| ≤ M` for all `n`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Filter Topology

/-! ### Monotone sequences -/

/-- A sequence `(aₙ)` is increasing if `aₙ ≤ aₙ₊₁` for all `n`. -/
@[book "def:monotone-sequence"]
def CplIncreasing (a : ℕ → ℝ) : Prop :=
  ∀ n, a n ≤ a (n + 1)

/-- A sequence `(aₙ)` is decreasing if `aₙ ≥ aₙ₊₁` for all `n`. -/
@[book "def:monotone-sequence"]
def CplDecreasing (a : ℕ → ℝ) : Prop :=
  ∀ n, a (n + 1) ≤ a n

/-- A sequence is monotone if it is increasing or decreasing. -/
@[book "def:monotone-sequence"]
def CplMonotone (a : ℕ → ℝ) : Prop :=
  CplIncreasing a ∨ CplDecreasing a

/-- A sequence `(aₙ)` is strictly increasing if `aₙ < aₙ₊₁` for all `n`. -/
@[book "def:monotone-sequence"]
def CplStrictlyIncreasing (a : ℕ → ℝ) : Prop :=
  ∀ n, a n < a (n + 1)

/-- A sequence `(aₙ)` is strictly decreasing if `aₙ > aₙ₊₁` for all `n`. -/
@[book "def:monotone-sequence"]
def CplStrictlyDecreasing (a : ℕ → ℝ) : Prop :=
  ∀ n, a (n + 1) < a n

theorem cplIncreasing_iff (a : ℕ → ℝ) : CplIncreasing a ↔ Monotone a :=
  ⟨monotone_nat_of_le_succ, fun h n => h (Nat.le_add_right n 1)⟩

theorem cplDecreasing_iff (a : ℕ → ℝ) : CplDecreasing a ↔ Antitone a :=
  ⟨antitone_nat_of_succ_le, fun h n => h (Nat.le_add_right n 1)⟩

theorem cplStrictlyIncreasing_iff (a : ℕ → ℝ) : CplStrictlyIncreasing a ↔ StrictMono a :=
  ⟨strictMono_nat_of_lt_succ, fun h n => h (Nat.lt_add_one n)⟩

theorem cplStrictlyDecreasing_iff (a : ℕ → ℝ) : CplStrictlyDecreasing a ↔ StrictAnti a :=
  ⟨strictAnti_nat_of_succ_lt, fun h n => h (Nat.lt_add_one n)⟩

/-- A sequence has `|aₙ| ≤ M` for some `M` exactly when its set of values is bounded above and
bounded below. -/
theorem cpl_bounded_iff (a : ℕ → ℝ) :
    (∃ M, ∀ n, |a n| ≤ M) ↔ BddAbove (Set.range a) ∧ BddBelow (Set.range a) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨⟨M, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hM n)).2⟩,
      ⟨-M, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hM n)).1⟩⟩
  · rintro ⟨⟨B, hB⟩, ⟨b, hb⟩⟩
    refine ⟨max B (-b), fun n => abs_le.mpr ⟨?_, ?_⟩⟩
    · have := hb (Set.mem_range_self n)
      linarith [le_max_right B (-b)]
    · exact (hB (Set.mem_range_self n)).trans (le_max_left _ _)

/-- Monotone convergence theorem.

1. An increasing sequence that is bounded above converges, and its limit is
   `sup {aₙ : n ≥ 1}`.
2. A decreasing sequence that is bounded below converges, and its limit is `inf {aₙ : n ≥ 1}`.

In Lean: the sequence is numbered from 0, so the set of its values is `Set.range a`. -/
@[book "thm:monotone-convergence"]
theorem monotone_convergence (a : ℕ → ℝ) :
    (CplIncreasing a → BddAbove (Set.range a) → Tendsto a atTop (𝓝 (sSup (Set.range a)))) ∧
    (CplDecreasing a → BddBelow (Set.range a) → Tendsto a atTop (𝓝 (sInf (Set.range a)))) :=
  ⟨fun h hb => tendsto_atTop_ciSup ((cplIncreasing_iff a).mp h) hb,
    fun h hb => tendsto_atTop_ciInf ((cplDecreasing_iff a).mp h) hb⟩

/-- Unbounded monotone sequences: an increasing sequence that is not bounded above tends to
`∞`. So a monotone sequence converges exactly when it is bounded.

In Lean: `aₙ → ∞` is `Tendsto a atTop atTop`. -/
@[book "cor:cpl-monotone-infinity"]
theorem cpl_monotone_infinity (a : ℕ → ℝ) :
    (CplIncreasing a → ¬BddAbove (Set.range a) → Tendsto a atTop atTop) ∧
    (CplMonotone a → ((∃ L, Tendsto a atTop (𝓝 L)) ↔ ∃ M, ∀ n, |a n| ≤ M)) := by
  refine ⟨fun h hb => ?_, fun h => ⟨?_, ?_⟩⟩
  · refine tendsto_atTop_atTop_of_monotone ((cplIncreasing_iff a).mp h) fun M => ?_
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.mp hb M
    exact ⟨n, hn.le⟩
  · rintro ⟨L, hL⟩
    exact (cpl_bounded_iff a).mpr ⟨hL.bddAbove_range, hL.bddBelow_range⟩
  · intro hM
    obtain ⟨hA, hB⟩ := (cpl_bounded_iff a).mp hM
    rcases h with h | h
    · exact ⟨_, ((monotone_convergence a).1 h hA)⟩
    · exact ⟨_, ((monotone_convergence a).2 h hB)⟩

/-! ### Heron's iteration -/

/-- Heron's iteration `xₙ₊₁ = (xₙ + c / xₙ) / 2` for `√c` from the start `x₁`.

In Lean: the sequence is numbered from 0, so `heronSeq c x₁ 0` is the start. -/
noncomputable def heronSeq (c x₁ : ℝ) : ℕ → ℝ
  | 0 => x₁
  | n + 1 => (heronSeq c x₁ n + c / heronSeq c x₁ n) / 2

theorem heronSeq_succ (c x₁ : ℝ) (n : ℕ) :
    heronSeq c x₁ (n + 1) = (heronSeq c x₁ n + c / heronSeq c x₁ n) / 2 :=
  rfl

/-- Heron's iteration converges: let `c > 0`, `x₁ > 0`, and `xₙ₊₁ = (xₙ + c / xₙ) / 2`. Then
`xₙ ≥ √c` for `n ≥ 2`, the sequence decreases from `n = 2` on, and `xₙ → √c`. Moreover
`xₙ₊₁ - √c = (xₙ - √c)² / (2 xₙ)`.

In Lean: the sequence is numbered from 0, so `n ≥ 2` of the book is `n ≥ 1`. -/
@[book "prop:cpl-heron"]
theorem cpl_heron {c x₁ : ℝ} (hc : 0 < c) (hx : 0 < x₁) :
    (∀ n, 1 ≤ n → √c ≤ heronSeq c x₁ n) ∧
    (∀ n, 1 ≤ n → heronSeq c x₁ (n + 1) ≤ heronSeq c x₁ n) ∧
    Tendsto (heronSeq c x₁) atTop (𝓝 √c) ∧
    ∀ n, heronSeq c x₁ (n + 1) - √c = (heronSeq c x₁ n - √c) ^ 2 / (2 * heronSeq c x₁ n) := by
  have hs : √c * √c = c := Real.mul_self_sqrt hc.le
  have hpos : ∀ n, 0 < heronSeq c x₁ n := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [heronSeq_succ]
      exact div_pos (add_pos ih (div_pos hc ih)) two_pos
  have herr : ∀ n, heronSeq c x₁ (n + 1) - √c =
      (heronSeq c x₁ n - √c) ^ 2 / (2 * heronSeq c x₁ n) := by
    intro n
    have h0 := (hpos n).ne'
    rw [heronSeq_succ]
    generalize heronSeq c x₁ n = u at h0 ⊢
    rw [eq_div_iff (mul_ne_zero two_ne_zero h0)]
    field_simp
    linear_combination (-1 : ℝ) * hs
  have hge : ∀ n, 1 ≤ n → √c ≤ heronSeq c x₁ n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := herr m
    have h2 : 0 ≤ (heronSeq c x₁ m - √c) ^ 2 / (2 * heronSeq c x₁ m) :=
      div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (hpos m).le)
    linarith
  have hdec : ∀ n, 1 ≤ n → heronSeq c x₁ (n + 1) ≤ heronSeq c x₁ n := by
    intro n hn
    have hsq : c ≤ heronSeq c x₁ n * heronSeq c x₁ n := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg c) (hge n hn)
      rwa [hs] at this
    have hdiv : c / heronSeq c x₁ n ≤ heronSeq c x₁ n := (div_le_iff₀ (hpos n)).mpr hsq
    rw [heronSeq_succ]
    linarith
  refine ⟨hge, hdec, ?_, herr⟩
  -- The tail from the second term on decreases and is bounded below by `√c`.
  have hyanti : Antitone fun n => heronSeq c x₁ (n + 1) :=
    antitone_nat_of_succ_le fun n => hdec (n + 1) (by omega)
  have hybdd : BddBelow (Set.range fun n => heronSeq c x₁ (n + 1)) :=
    ⟨√c, by rintro _ ⟨n, rfl⟩; exact hge (n + 1) (by omega)⟩
  have hy := tendsto_atTop_ciInf hyanti hybdd
  set L := ⨅ n, heronSeq c x₁ (n + 1)
  have hL : √c ≤ L := le_ciInf fun n => hge (n + 1) (by omega)
  have hxL : Tendsto (heronSeq c x₁) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).mp hy
  -- The limit equation `2 L² = L² + c`.
  have hfun : (fun n => 2 * heronSeq c x₁ n * heronSeq c x₁ (n + 1)) =
      fun n => heronSeq c x₁ n ^ 2 + c := by
    funext n
    have h0 := (hpos n).ne'
    rw [heronSeq_succ]
    generalize heronSeq c x₁ n = u at h0 ⊢
    field_simp
  have h1 : Tendsto (fun n => 2 * heronSeq c x₁ n * heronSeq c x₁ (n + 1)) atTop
      (𝓝 (2 * L * L)) :=
    (hxL.const_mul 2).mul hy
  have h2 : Tendsto (fun n => heronSeq c x₁ n ^ 2 + c) atTop (𝓝 (L ^ 2 + c)) :=
    (hxL.pow 2).add_const c
  rw [hfun] at h1
  have hLeq : 2 * L * L = L ^ 2 + c := tendsto_nhds_unique h1 h2
  have hL0 : 0 ≤ L := (Real.sqrt_nonneg c).trans hL
  have hsqrt : √c = L := by
    rw [show c = L ^ 2 by linear_combination -hLeq, Real.sqrt_sq hL0]
  rw [hsqrt]
  exact hxL

/-! ### The number e -/

/-- The sequence `eₙ = (1 + 1/n)ⁿ`. -/
noncomputable def eulerSeq (n : ℕ) : ℝ :=
  (1 + 1 / (n : ℝ)) ^ n

/-- The sequence `fₙ = (1 + 1/n)ⁿ⁺¹ = eₙ (1 + 1/n)`. -/
noncomputable def eulerSeqUpper (n : ℕ) : ℝ :=
  (1 + 1 / (n : ℝ)) ^ (n + 1)

/-- Bernoulli's inequality in the strict form that the proof for `e` uses: for `0 < x < 1` and
`n ≥ 1`, `(1 - x)ⁿ⁺¹ > 1 - (n + 1) x`. -/
theorem cpl_bernoulli_strict {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {n : ℕ} (hn : 1 ≤ n) :
    1 - ((n : ℝ) + 1) * x < (1 - x) ^ (n + 1) := by
  have h : 1 + (n : ℝ) * (-x) ≤ (1 + -x) ^ n := one_add_mul_le_pow (by linarith) n
  rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 - n * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
    mul_le_mul_of_nonneg_right h (by linarith)
  have h3 : 0 < (n : ℝ) * x * x := by positivity
  rw [pow_succ]
  nlinarith

/-- The limit `e` exists: the sequence `eₙ = (1 + 1/n)ⁿ` is strictly increasing, the sequence
`fₙ = (1 + 1/n)ⁿ⁺¹` is strictly decreasing, and `eₙ < fₙ` for all `n`. Both sequences converge,
and they have the same limit.

In Lean: the terms are numbered from 1 as in the book; the terms at `n = 0` play no role. -/
@[book "prop:e-limit-exists"]
theorem e_limit_exists :
    (∀ n : ℕ, 1 ≤ n → eulerSeq n < eulerSeq (n + 1)) ∧
    (∀ n : ℕ, 1 ≤ n → eulerSeqUpper (n + 1) < eulerSeqUpper n) ∧
    (∀ n : ℕ, 1 ≤ n → eulerSeq n < eulerSeqUpper n) ∧
    ∃ L, Tendsto eulerSeq atTop (𝓝 L) ∧ Tendsto eulerSeqUpper atTop (𝓝 L) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, ?_⟩
  · -- Write `1 + 1/(n+1) = (1 + 1/n) (1 - 1/(n+1)²)` and use Bernoulli's inequality.
    have ht : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set t : ℝ := (n : ℝ) with htdef
    unfold eulerSeq
    push_cast
    rw [← htdef]
    have hA : 1 + 1 / (t + 1) = (1 + 1 / t) * (1 - 1 / (t + 1) ^ 2) := by
      field_simp
      ring
    have hx0 : 0 < 1 / (t + 1) ^ 2 := by positivity
    have hx1 : 1 / (t + 1) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    have hb := cpl_bernoulli_strict hx0 hx1 hn
    rw [← htdef] at hb
    have hkey : (1 + 1 / t) ^ (n + 1) * (1 - (t + 1) * (1 / (t + 1) ^ 2)) = (1 + 1 / t) ^ n := by
      rw [pow_succ]
      have : t ≠ 0 := by positivity
      field_simp
      ring
    rw [hA, mul_pow, ← hkey]
    exact mul_lt_mul_of_pos_left hb (by positivity)
  · -- Write `1 + 1/n = (1 + 1/(n+1)) (1 + 1/(n(n+2)))` and use Bernoulli's inequality.
    have ht : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set t : ℝ := (n : ℝ) with htdef
    unfold eulerSeqUpper
    push_cast
    rw [← htdef]
    have hP : 1 + 1 / t = (1 + 1 / (t + 1)) * (1 + 1 / (t * (t + 2))) := by
      field_simp
      ring
    have hb : 1 + ((n + 1 : ℕ) : ℝ) * (1 / (t * (t + 2))) ≤ (1 + 1 / (t * (t + 2))) ^ (n + 1) :=
      one_add_mul_le_pow (by have : 0 < 1 / (t * (t + 2)) := by positivity
                             linarith) _
    push_cast at hb
    rw [← htdef] at hb
    have hlt : 1 + 1 / (t + 1) < 1 + (t + 1) * (1 / (t * (t + 2))) := by
      rw [mul_one_div, add_lt_add_iff_left, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hA : 0 < (1 + 1 / (t + 1)) ^ (n + 1) := by positivity
    calc (1 + 1 / (t + 1)) ^ (n + 1 + 1)
        = (1 + 1 / (t + 1)) ^ (n + 1) * (1 + 1 / (t + 1)) := pow_succ _ _
      _ < (1 + 1 / (t + 1)) ^ (n + 1) * (1 + (t + 1) * (1 / (t * (t + 2)))) :=
          mul_lt_mul_of_pos_left hlt hA
      _ ≤ (1 + 1 / (t + 1)) ^ (n + 1) * (1 + 1 / (t * (t + 2))) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hb hA.le
      _ = (1 + 1 / t) ^ (n + 1) := by rw [← mul_pow, ← hP]
  · have ht : (0 : ℝ) < n := by exact_mod_cast hn
    unfold eulerSeq eulerSeqUpper
    rw [pow_succ]
    have h1 : 0 < (1 + 1 / (n : ℝ)) ^ n := by positivity
    have h2 : 1 < 1 + 1 / (n : ℝ) := by
      have : 0 < 1 / (n : ℝ) := by positivity
      linarith
    exact lt_mul_of_one_lt_right h1 h2
  · refine ⟨Real.exp 1, Real.tendsto_one_add_div_pow_exp 1, ?_⟩
    have h : Tendsto (fun n : ℕ => eulerSeq n * (1 + 1 / (n : ℝ))) atTop
        (𝓝 (Real.exp 1 * (1 + 0))) :=
      (Real.tendsto_one_add_div_pow_exp 1).mul
        (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat)
    rw [add_zero, mul_one] at h
    refine h.congr fun n => ?_
    unfold eulerSeq eulerSeqUpper
    rw [pow_succ]

theorem eulerSeq_tendsto : Tendsto eulerSeq atTop (𝓝 (Real.exp 1)) :=
  Real.tendsto_one_add_div_pow_exp 1

/-- Euler's number is the limit `e = lim (1 + 1/n)ⁿ` as `n → ∞`.

In Lean: `limUnder` of Mathlib takes the limit; `eulerNumber_eq_exp_one` shows that it is
Mathlib's `Real.exp 1`. -/
@[book "def:euler-number"]
noncomputable def eulerNumber : ℝ :=
  limUnder atTop eulerSeq

theorem eulerNumber_eq_exp_one : eulerNumber = Real.exp 1 :=
  eulerSeq_tendsto.limUnder_eq

theorem eulerSeq_tendsto_eulerNumber : Tendsto eulerSeq atTop (𝓝 eulerNumber) :=
  eulerNumber_eq_exp_one ▸ eulerSeq_tendsto

theorem eulerSeqUpper_tendsto_eulerNumber : Tendsto eulerSeqUpper atTop (𝓝 eulerNumber) := by
  obtain ⟨-, -, -, L, h1, h2⟩ := e_limit_exists
  rwa [tendsto_nhds_unique eulerSeq_tendsto_eulerNumber h1]

/-- The bounds `eₙ < e < fₙ` for every `n ≥ 1`. -/
theorem eulerNumber_bounds (n : ℕ) (hn : 1 ≤ n) :
    eulerSeq n < eulerNumber ∧ eulerNumber < eulerSeqUpper n := by
  obtain ⟨hinc, hdec, -, -⟩ := e_limit_exists
  have hmono : Monotone fun k => eulerSeq (k + 1) :=
    monotone_nat_of_le_succ fun k => (hinc (k + 1) (by omega)).le
  have hanti : Antitone fun k => eulerSeqUpper (k + 1) :=
    antitone_nat_of_succ_le fun k => (hdec (k + 1) (by omega)).le
  have h1 := hmono.ge_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr eulerSeq_tendsto_eulerNumber)
  have h2 := hanti.le_of_tendsto
    ((tendsto_add_atTop_iff_nat 1).mpr eulerSeqUpper_tendsto_eulerNumber)
  exact ⟨(hinc n hn).trans_le (h1 n), (h2 n).trans_lt (hdec n hn)⟩

/-! ### Subsequences -/

/-- Let `(aₙ)` be a sequence and let `n₁ < n₂ < n₃ < ⋯` be a strictly increasing sequence of
positive integers. The sequence `(bₖ)` with `bₖ = a_{nₖ}` is a subsequence of `(aₙ)`.

In Lean: the indices are numbered from 0, and `nₖ` is a strictly increasing `φ : ℕ → ℕ`. -/
@[book "def:subsequence"]
def CplSubseq (b a : ℕ → ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, b k = a (φ k)

/-- The indices of a subsequence have `nₖ ≥ k`. -/
theorem cpl_nk_ge_k {φ : ℕ → ℕ} (hφ : StrictMono φ) (k : ℕ) : k ≤ φ k :=
  hφ.id_le k

/-- Subsequences keep the limit: if `aₙ → L`, then every subsequence of `(aₙ)` also tends
to `L`. -/
@[book "prop:cpl-subsequence-limit"]
theorem cpl_subsequence_limit {a b : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L))
    (hb : CplSubseq b a) : Tendsto b atTop (𝓝 L) := by
  obtain ⟨φ, hφ, hb⟩ := hb
  rw [show b = a ∘ φ from funext hb]
  exact ha.comp hφ.tendsto_atTop

/-- Bolzano-Weierstrass theorem: every bounded sequence of real numbers has a convergent
subsequence. -/
@[book "thm:bolzano-weierstrass"]
theorem bolzano_weierstrass {a : ℕ → ℝ} (ha : ∃ M, ∀ n, |a n| ≤ M) :
    ∃ b, CplSubseq b a ∧ ∃ x, Tendsto b atTop (𝓝 x) := by
  obtain ⟨M, hM⟩ := ha
  obtain ⟨x, -, φ, hφ, h⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_Icc (-M) M) (x := a) fun n => abs_le.mp (hM n)
  exact ⟨a ∘ φ, ⟨φ, hφ, fun _ => rfl⟩, x, h⟩

/-- A term `aₘ` is a peak of `(aₙ)` if `aₘ ≥ aₙ` for every `n > m`. -/
@[book "def:cpl-peak"]
def CplPeak (a : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ n, m < n → a n ≤ a m

/-- The terms of a sequence that are peaks form a decreasing sequence. -/
theorem cplPeak_le {a : ℕ → ℝ} {m n : ℕ} (hm : CplPeak a m) (hmn : m < n) : a n ≤ a m :=
  hm n hmn

/-- Every sequence of real numbers has a monotone subsequence. -/
@[book "prop:cpl-monotone-subsequence"]
theorem cpl_monotone_subsequence (a : ℕ → ℝ) : ∃ b, CplSubseq b a ∧ CplMonotone b := by
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) a
  refine ⟨a ∘ g, ⟨g, g.strictMono, fun _ => rfl⟩, ?_⟩
  rcases hg with h | h
  · exact Or.inl fun n => (h n (n + 1) (Nat.lt_add_one n)).le
  · exact Or.inr fun n => not_lt.mp (h n (n + 1) (Nat.lt_add_one n))

/-! ### Cauchy sequences -/

/-- A sequence `(aₙ)` is a Cauchy sequence if for every `ε > 0` there is an `N` such that
`|aₘ - aₙ| < ε` for all `m, n ≥ N`. -/
@[book "def:cauchy-sequence"]
def CplCauchySeq (a : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |a m - a n| < ε

theorem cplCauchySeq_iff (a : ℕ → ℝ) : CplCauchySeq a ↔ CauchySeq a := by
  simp only [Metric.cauchySeq_iff, Real.dist_eq, CplCauchySeq]

/-- Convergent sequences are Cauchy: every convergent sequence is a Cauchy sequence. -/
@[book "prop:cpl-convergent-cauchy"]
theorem cpl_convergent_cauchy {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a atTop (𝓝 L)) :
    CplCauchySeq a :=
  (cplCauchySeq_iff a).mpr h.cauchySeq

/-- Cauchy sequences are bounded: every Cauchy sequence is bounded. -/
@[book "prop:cpl-cauchy-bounded"]
theorem cpl_cauchy_bounded {a : ℕ → ℝ} (h : CplCauchySeq a) : ∃ M, ∀ n, |a n| ≤ M := by
  obtain ⟨R, -, hR⟩ := cauchySeq_bdd ((cplCauchySeq_iff a).mp h)
  refine ⟨|a 0| + R, fun n => ?_⟩
  have h1 := hR n 0
  rw [Real.dist_eq] at h1
  have h2 := abs_sub_abs_le_abs_sub (a n) (a 0)
  linarith

/-- Cauchy criterion: a sequence of real numbers converges if and only if it is a Cauchy
sequence. -/
@[book "thm:cauchy-criterion"]
theorem cpl_cauchy_criterion (a : ℕ → ℝ) :
    (∃ L, Tendsto a atTop (𝓝 L)) ↔ CplCauchySeq a := by
  rw [cplCauchySeq_iff]
  exact ⟨fun ⟨_, h⟩ => h.cauchySeq, cauchySeq_tendsto_of_complete⟩

/-- Geometric steps give a Cauchy sequence: if `C ≥ 0` and `0 ≤ r < 1`, and
`|aₙ₊₁ - aₙ| ≤ C rⁿ` for all `n`, then `(aₙ)` is a Cauchy sequence. Its limit `L` has
`|aₙ - L| ≤ C rⁿ / (1 - r)`.

In Lean: the proof does not use the hypotheses `C ≥ 0` and `r ≥ 0`. -/
@[book "prop:cpl-geometric-steps"]
theorem cpl_geometric_steps {a : ℕ → ℝ} {C r : ℝ} (_hC : 0 ≤ C) (_hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ n, |a (n + 1) - a n| ≤ C * r ^ n) :
    CplCauchySeq a ∧ ∃ L, Tendsto a atTop (𝓝 L) ∧ ∀ n, |a n - L| ≤ C * r ^ n / (1 - r) := by
  have h' : ∀ n, dist (a n) (a (n + 1)) ≤ C * r ^ n := fun n => by
    rw [Real.dist_eq, abs_sub_comm]
    exact h n
  have hc : CauchySeq a := cauchySeq_of_le_geometric r C hr1 h'
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨(cplCauchySeq_iff a).mpr hc, L, hL, fun n => ?_⟩
  have := dist_le_of_le_geometric_of_tendsto r C hr1 h' hL n
  rwa [Real.dist_eq] at this

/-! ### Limit superior and limit inferior -/

/-- The supremum `Sₙ = sup {aₖ : k ≥ n}` of the tail from `n`. -/
noncomputable def cplTailSup (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ⨆ k, a (n + k)

/-- The infimum `Iₙ = inf {aₖ : k ≥ n}` of the tail from `n`. -/
noncomputable def cplTailInf (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ⨅ k, a (n + k)

/-- The limit superior of a bounded sequence `(aₙ)` is
`limsup aₙ = lim sup {aₖ : k ≥ n} = inf over n ≥ 1 of sup {aₖ : k ≥ n}`.

In Lean: the definition is the second form. `cplLimsup_tendsto` gives the first one, and
`cplLimsup_eq_limsup` shows that it is Mathlib's `Filter.limsup a atTop`. -/
@[book "def:limsup"]
noncomputable def cplLimsup (a : ℕ → ℝ) : ℝ :=
  ⨅ n, cplTailSup a n

/-- The limit inferior of a bounded sequence `(aₙ)` is
`liminf aₙ = lim inf {aₖ : k ≥ n} = sup over n ≥ 1 of inf {aₖ : k ≥ n}`.

In Lean: the definition is the second form. `cplLiminf_tendsto` gives the first one, and
`cplLiminf_eq_liminf` shows that it is Mathlib's `Filter.liminf a atTop`. -/
@[book "def:liminf"]
noncomputable def cplLiminf (a : ℕ → ℝ) : ℝ :=
  ⨆ n, cplTailInf a n

theorem cpl_iInf_eq_neg_iSup (f : ℕ → ℝ) : ⨅ k, f k = -⨆ k, -f k := by
  rw [iInf, iSup, Real.sInf_def]
  congr 2
  ext x
  simp [neg_eq_iff_eq_neg]

theorem cplTailInf_eq_neg (a : ℕ → ℝ) (n : ℕ) :
    cplTailInf a n = -cplTailSup (fun k => -a k) n :=
  cpl_iInf_eq_neg_iSup _

theorem cplLiminf_eq_neg (a : ℕ → ℝ) : cplLiminf a = -cplLimsup (fun k => -a k) := by
  have h := cpl_iInf_eq_neg_iSup (fun n => cplTailSup (fun k => -a k) n)
  unfold cplLiminf cplLimsup
  rw [h, neg_neg]
  simp only [cplTailInf_eq_neg]

theorem cpl_bounded_neg {a : ℕ → ℝ} (hb : ∃ M, ∀ n, |a n| ≤ M) :
    ∃ M, ∀ n, |(fun k => -a k) n| ≤ M := by
  obtain ⟨M, hM⟩ := hb
  exact ⟨M, fun n => by simpa using hM n⟩

section TailSup

variable {a : ℕ → ℝ} {M : ℝ}

theorem cpl_bddAbove_tail (hM : ∀ n, |a n| ≤ M) (n : ℕ) :
    BddAbove (Set.range fun k => a (n + k)) :=
  ⟨M, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hM _)).2⟩

theorem cpl_le_tailSup (hM : ∀ n, |a n| ≤ M) {n k : ℕ} (h : n ≤ k) : a k ≤ cplTailSup a n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  exact le_ciSup (cpl_bddAbove_tail hM n) j

theorem cpl_tailSup_le {n : ℕ} {c : ℝ} (h : ∀ k, n ≤ k → a k ≤ c) : cplTailSup a n ≤ c :=
  ciSup_le fun j => h _ (Nat.le_add_right n j)

theorem cpl_tailSup_antitone (hM : ∀ n, |a n| ≤ M) : Antitone (cplTailSup a) :=
  antitone_nat_of_succ_le fun n => cpl_tailSup_le fun _ hk => cpl_le_tailSup hM (by omega)

theorem cpl_bddBelow_tailSup (hM : ∀ n, |a n| ≤ M) : BddBelow (Set.range (cplTailSup a)) :=
  ⟨-M, by
    rintro _ ⟨n, rfl⟩
    exact (abs_le.mp (hM n)).1.trans (cpl_le_tailSup hM le_rfl)⟩

end TailSup

/-- For a bounded sequence, `sup {aₖ : k ≥ n}` tends to `limsup aₙ`. -/
theorem cplLimsup_tendsto {a : ℕ → ℝ} (hb : ∃ M, ∀ n, |a n| ≤ M) :
    Tendsto (cplTailSup a) atTop (𝓝 (cplLimsup a)) := by
  obtain ⟨M, hM⟩ := hb
  exact tendsto_atTop_ciInf (cpl_tailSup_antitone hM) (cpl_bddBelow_tailSup hM)

/-- For a bounded sequence, `inf {aₖ : k ≥ n}` tends to `liminf aₙ`. -/
theorem cplLiminf_tendsto {a : ℕ → ℝ} (hb : ∃ M, ∀ n, |a n| ≤ M) :
    Tendsto (cplTailInf a) atTop (𝓝 (cplLiminf a)) := by
  have h := (cplLimsup_tendsto (cpl_bounded_neg hb)).neg
  rw [cplLiminf_eq_neg]
  refine h.congr fun n => ?_
  rw [cplTailInf_eq_neg]

/-- Limit superior with epsilon: let `(aₙ)` be bounded and `L ∈ ℝ`. Then `L = limsup aₙ` if and
only if, for every `ε > 0`:

1. `aₙ < L + ε` for all `n` from some index `N` on, and
2. `aₙ > L - ε` for infinitely many `n`. -/
@[book "prop:limsup-characterization"]
theorem limsup_characterization {a : ℕ → ℝ} (hb : ∃ M, ∀ n, |a n| ≤ M) (L : ℝ) :
    L = cplLimsup a ↔
      ∀ ε > 0, (∃ N, ∀ n ≥ N, a n < L + ε) ∧ {n | L - ε < a n}.Infinite := by
  obtain ⟨M, hM⟩ := hb
  have hbdd := cpl_bddBelow_tailSup hM
  constructor
  · rintro rfl ε hε
    refine ⟨?_, Set.infinite_of_forall_exists_gt fun N => ?_⟩
    · obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (cplLimsup a) hε)
      exact ⟨N, fun n hn => (cpl_le_tailSup hM hn).trans_lt hN⟩
    · have h1 : cplLimsup a ≤ cplTailSup a (N + 1) := ciInf_le hbdd (N + 1)
      obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup (b := cplLimsup a - ε)
        (f := fun k => a (N + 1 + k)) (by unfold cplTailSup at h1; linarith)
      exact ⟨N + 1 + k, hk, by omega⟩
  · intro h
    apply le_antisymm
    · refine le_ciInf fun n => ?_
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk, hnk⟩ := (h (L - cplTailSup a n) (by linarith)).2.exists_gt n
      have h1 : cplTailSup a n < a k := by
        have hk' : L - (L - cplTailSup a n) < a k := hk
        linarith
      have h2 := cpl_le_tailSup hM hnk.le
      linarith
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨N, hN⟩ := (h ε hε).1
      exact (ciInf_le hbdd N).trans (cpl_tailSup_le fun k hk => (hN k hk).le)

/-- Limit inferior with epsilon: let `(aₙ)` be bounded and `L ∈ ℝ`. Then `L = liminf aₙ` if and
only if, for every `ε > 0`, `aₙ > L - ε` for all `n` from some index on, and `aₙ < L + ε` for
infinitely many `n`. -/
theorem liminf_characterization {a : ℕ → ℝ} (hb : ∃ M, ∀ n, |a n| ≤ M) (L : ℝ) :
    L = cplLiminf a ↔
      ∀ ε > 0, (∃ N, ∀ n ≥ N, L - ε < a n) ∧ {n | a n < L + ε}.Infinite := by
  have h := limsup_characterization (cpl_bounded_neg hb) (-L)
  rw [cplLiminf_eq_neg, ← neg_eq_iff_eq_neg, h]
  refine forall₂_congr fun ε _ => and_congr ?_ ?_
  · refine exists_congr fun N => forall₂_congr fun n _ => ?_
    constructor <;> intro <;> linarith
  · have : {n | -L - ε < -a n} = {n | a n < L + ε} := by
      ext n
      change -L - ε < -a n ↔ a n < L + ε
      constructor <;> intro <;> linarith
    rw [this]

theorem cplLimsup_eq_limsup {a : ℕ → ℝ} (hb : ∃ M, ∀ n, |a n| ≤ M) :
    cplLimsup a = Filter.limsup a atTop := by
  obtain ⟨M, hM⟩ := hb
  have hchar := (limsup_characterization ⟨M, hM⟩ (cplLimsup a)).mp rfl
  have hco : atTop.IsCoboundedUnder (· ≤ ·) a :=
    isCoboundedUnder_le_of_le atTop fun n => (abs_le.mp (hM n)).1
  have hbo : atTop.IsBoundedUnder (· ≤ ·) a :=
    isBoundedUnder_of ⟨M, fun n => (abs_le.mp (hM n)).2⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hfr : ∃ᶠ n in atTop, cplLimsup a - ε ≤ a n :=
      (Nat.frequently_atTop_iff_infinite.mpr (hchar ε hε).2).mono fun _ hn => hn.le
    linarith [le_limsup_of_frequently_le hfr hbo]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := (hchar ε hε).1
    exact limsup_le_of_le hco (eventually_atTop.mpr ⟨N, fun n hn => (hN n hn).le⟩)

theorem cplLiminf_eq_liminf {a : ℕ → ℝ} (hb : ∃ M, ∀ n, |a n| ≤ M) :
    cplLiminf a = Filter.liminf a atTop := by
  obtain ⟨M, hM⟩ := hb
  have hchar := (liminf_characterization ⟨M, hM⟩ (cplLiminf a)).mp rfl
  have hco : atTop.IsCoboundedUnder (· ≥ ·) a :=
    isCoboundedUnder_ge_of_le atTop fun n => (abs_le.mp (hM n)).2
  have hbo : atTop.IsBoundedUnder (· ≥ ·) a :=
    isBoundedUnder_of ⟨-M, fun n => (abs_le.mp (hM n)).1⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := (hchar ε hε).1
    have := le_liminf_of_le hco (eventually_atTop.mpr ⟨N, fun n hn => (hN n hn).le⟩)
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hfr : ∃ᶠ n in atTop, a n ≤ cplLiminf a + ε :=
      (Nat.frequently_atTop_iff_infinite.mpr (hchar ε hε).2).mono fun _ hn => hn.le
    exact liminf_le_of_frequently_le hfr hbo

/-- A bounded sequence has a subsequence that tends to its limit superior. -/
theorem cpl_exists_subseq_limsup {a : ℕ → ℝ} (hb : ∃ M, ∀ n, |a n| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 (cplLimsup a)) := by
  set L := cplLimsup a
  have hchar := (limsup_characterization hb L).mp rfl
  have hfr : ∀ k : ℕ, ∃ᶠ m in atTop, |a m - L| < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨⟨N, hN⟩, hinf⟩ := hchar (1 / ((k : ℝ) + 1)) (by positivity)
    refine ((Nat.frequently_atTop_iff_infinite.mpr hinf).and_eventually
      (eventually_atTop.mpr ⟨N, hN⟩)).mono fun m hm => ?_
    rw [abs_sub_lt_iff]
    constructor <;> linarith [hm.1, hm.2]
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently hfr
  refine ⟨φ, hφ, ?_⟩
  have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlo : Tendsto (fun k : ℕ => L - 1 / ((k : ℝ) + 1)) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.sub h0
  have hhi : Tendsto (fun k : ℕ => L + 1 / ((k : ℝ) + 1)) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun k => ?_) (fun k => ?_)
  · have := (abs_sub_lt_iff.mp (hP k)).2
    simp only [Function.comp_apply]
    linarith
  · have := (abs_sub_lt_iff.mp (hP k)).1
    simp only [Function.comp_apply]
    linarith

/-- If a subsequence of a bounded sequence tends to `x`, then `x ≤ limsup aₙ`. -/
theorem cpl_le_limsup_of_subseq {a : ℕ → ℝ} (hb : ∃ M, ∀ n, |a n| ≤ M) {φ : ℕ → ℕ} {x : ℝ}
    (hφ : StrictMono φ) (h : Tendsto (a ∘ φ) atTop (𝓝 x)) : x ≤ cplLimsup a := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨⟨N, hN⟩, -⟩ := (limsup_characterization hb _).mp rfl ε hε
  have hev : ∀ᶠ k in atTop, (a ∘ φ) k ≤ cplLimsup a + ε :=
    (hφ.tendsto_atTop.eventually (eventually_ge_atTop N)).mono fun k hk => (hN _ hk).le
  exact le_of_tendsto h hev

/-- The largest and the smallest limit of subsequences: let `(aₙ)` be bounded. Then some
subsequence tends to `limsup aₙ`, and some subsequence tends to `liminf aₙ`. If a subsequence
tends to `x`, then `liminf aₙ ≤ x ≤ limsup aₙ`. -/
@[book "prop:cpl-limsup-subsequence"]
theorem cpl_limsup_subsequence {a : ℕ → ℝ} (hb : ∃ M, ∀ n, |a n| ≤ M) :
    (∃ b, CplSubseq b a ∧ Tendsto b atTop (𝓝 (cplLimsup a))) ∧
    (∃ b, CplSubseq b a ∧ Tendsto b atTop (𝓝 (cplLiminf a))) ∧
    ∀ b x, CplSubseq b a → Tendsto b atTop (𝓝 x) → cplLiminf a ≤ x ∧ x ≤ cplLimsup a := by
  have hb' := cpl_bounded_neg hb
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨φ, hφ, h⟩ := cpl_exists_subseq_limsup hb
    exact ⟨a ∘ φ, ⟨φ, hφ, fun _ => rfl⟩, h⟩
  · obtain ⟨φ, hφ, h⟩ := cpl_exists_subseq_limsup hb'
    refine ⟨a ∘ φ, ⟨φ, hφ, fun _ => rfl⟩, ?_⟩
    rw [cplLiminf_eq_neg]
    simpa [Function.comp_def] using h.neg
  · rintro b x ⟨φ, hφ, hbφ⟩ h
    rw [show b = a ∘ φ from funext hbφ] at h
    refine ⟨?_, cpl_le_limsup_of_subseq hb hφ h⟩
    have h' : Tendsto ((fun k => -a k) ∘ φ) atTop (𝓝 (-x)) := by
      simpa [Function.comp_def] using h.neg
    have := cpl_le_limsup_of_subseq hb' hφ h'
    rw [cplLiminf_eq_neg]
    linarith

/-- Convergence through limsup and liminf: a bounded sequence `(aₙ)` converges if and only if
`limsup aₙ = liminf aₙ`. The common value is then the limit. -/
@[book "prop:cpl-converges-iff-equal"]
theorem cpl_converges_iff_equal {a : ℕ → ℝ} (hb : ∃ M, ∀ n, |a n| ≤ M) :
    ((∃ L, Tendsto a atTop (𝓝 L)) ↔ cplLimsup a = cplLiminf a) ∧
    ∀ L, Tendsto a atTop (𝓝 L) → cplLimsup a = L ∧ cplLiminf a = L := by
  have hval : ∀ L, Tendsto a atTop (𝓝 L) → cplLimsup a = L ∧ cplLiminf a = L := by
    intro L hL
    obtain ⟨⟨b₁, hb₁, h₁⟩, ⟨b₂, hb₂, h₂⟩, -⟩ := cpl_limsup_subsequence hb
    exact ⟨tendsto_nhds_unique h₁ (cpl_subsequence_limit hL hb₁),
      tendsto_nhds_unique h₂ (cpl_subsequence_limit hL hb₂)⟩
  refine ⟨⟨fun ⟨L, hL⟩ => ?_, fun heq => ?_⟩, hval⟩
  · obtain ⟨h1, h2⟩ := hval L hL
    rw [h1, h2]
  · refine ⟨cplLimsup a, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨⟨N₁, hN₁⟩, -⟩ := (limsup_characterization hb _).mp rfl ε hε
    obtain ⟨⟨N₂, hN₂⟩, -⟩ := (liminf_characterization hb _).mp heq ε hε
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    have h1 := hN₁ n (le_of_max_le_left hn)
    have h2 := hN₂ n (le_of_max_le_right hn)
    constructor <;> linarith

end Math3.N1
