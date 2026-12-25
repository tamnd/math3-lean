/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Probability.ConditionalProbability
import Math3.Core

/-!
# P1 Chapter 12: Markov chains

This module states and proves the results of Chapter 12 of the volume P1. The book writes `P`
for the transition matrix and `ℙ` for the probability; here the probability is a measure `P` on
a measurable space `Ω` and the transition matrix is `T : S → S → ℝ≥0∞` on a countable state space
`S` with the discrete σ-algebra. Probabilities take values in `ℝ≥0∞`.

* `McTransition T` says that each row of `T` adds up to 1, and `mcPow T n` is the `n`-step
  matrix `P^n`, defined by the recursion of the book.
* `McChain P X μ T` is a Markov chain with the initial law `μ` and the transition matrix `T`,
  defined by the Markov property with conditional probabilities `P[A | B]`. The path formula,
  the restart at a fixed time and the Chapman-Kolmogorov equations follow.
* The quantities of the chain started at `i` (hitting probabilities, mean hitting times, the
  return probability `f_i`) are defined by the first step recursions of the transition matrix.
  Bridge theorems show that they are the probabilities of the chain.
* Classes, periods, recurrence, the stationary law, total variation and the convergence theorem
  are proved for the transition matrix.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace Math3.P1

/-! ## Transition matrices and steps of length `n` -/

section Matrix

variable {S : Type*}

/-- **Definition (Transition matrix).** A transition matrix on `S` is a family of numbers
`P(i, j)`, one for each pair of states, with `P(i, j) ≥ 0` and `∑_{j ∈ S} P(i, j) = 1` for each
`i ∈ S`. Each row is a law on `S`.

In Lean: the entries are in `ℝ≥0∞`, so they are nonnegative by their type. -/
@[book "def:transition-matrix"]
def McTransition (T : S → S → ℝ≥0∞) : Prop :=
  ∀ i, ∑' j, T i j = 1

/-- On a finite set of states, a transition matrix with finite entries is a row stochastic
matrix of Mathlib. -/
theorem mcTransition_iff_rowStochastic [Fintype S] [DecidableEq S] (T : S → S → ℝ≥0∞)
    (hT : ∀ i j, T i j ≠ ∞) :
    McTransition T ↔ Matrix.of (fun i j => (T i j).toReal) ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  simp only [Matrix.of_apply, ENNReal.toReal_nonneg, implies_true, true_and, McTransition,
    tsum_fintype]
  refine forall_congr' fun i => ?_
  rw [← ENNReal.toReal_sum (fun j _ => hT i j)]
  constructor
  · intro h
    rw [h, ENNReal.toReal_one]
  · intro h
    exact (ENNReal.toReal_eq_one_iff _).1 h

theorem McTransition.le_one {T : S → S → ℝ≥0∞} (hT : McTransition T) (i j : S) : T i j ≤ 1 :=
  (hT i) ▸ le_tsum (fun j => T i j) j

variable [DecidableEq S]

/-- The `n`-step transition probabilities `P^n(i, j)`, defined by `P^0(i, j) = 1` if `i = j`
and `0` otherwise, and `P^{n+1}(i, j) = ∑_k P^n(i, k) P(k, j)`. -/
noncomputable def mcPow (T : S → S → ℝ≥0∞) : ℕ → S → S → ℝ≥0∞
  | 0, i, j => if i = j then 1 else 0
  | n + 1, i, j => ∑' k, mcPow T n i k * T k j

theorem mcPow_zero (T : S → S → ℝ≥0∞) (i j : S) : mcPow T 0 i j = if i = j then 1 else 0 :=
  rfl

theorem mcPow_succ (T : S → S → ℝ≥0∞) (n : ℕ) (i j : S) :
    mcPow T (n + 1) i j = ∑' k, mcPow T n i k * T k j :=
  rfl

theorem mcPow_one (T : S → S → ℝ≥0∞) (i j : S) : mcPow T 1 i j = T i j := by
  rw [mcPow_succ]
  simp only [mcPow_zero, ite_mul, one_mul, zero_mul]
  exact tsum_ite_eq' i (fun k => T k j)

/-- Part 3 of the Chapman-Kolmogorov equations: `P^{m+n}(i, j) = ∑_k P^m(i, k) P^n(k, j)`. -/
theorem mcPow_add (T : S → S → ℝ≥0∞) (m n : ℕ) (i j : S) :
    mcPow T (m + n) i j = ∑' k, mcPow T m i k * mcPow T n k j := by
  induction n generalizing j with
  | zero =>
    simp only [Nat.add_zero, mcPow_zero, mul_ite, mul_one, mul_zero]
    exact (tsum_ite_eq j (fun k => mcPow T m i k)).symm
  | succ n ih =>
    rw [← Nat.add_assoc, mcPow_succ]
    simp_rw [ih, mcPow_succ, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
    exact tsum_comm

/-- The recursion of `P^n` from the left: `P^{n+1}(i, j) = ∑_k P(i, k) P^n(k, j)`. -/
theorem mcPow_succ' (T : S → S → ℝ≥0∞) (n : ℕ) (i j : S) :
    mcPow T (n + 1) i j = ∑' k, T i k * mcPow T n k j := by
  rw [Nat.add_comm, mcPow_add]
  simp_rw [mcPow_one]

theorem mul_le_mcPow_add (T : S → S → ℝ≥0∞) (m n : ℕ) (i k j : S) :
    mcPow T m i k * mcPow T n k j ≤ mcPow T (m + n) i j := by
  rw [mcPow_add]
  exact le_tsum (fun k => mcPow T m i k * mcPow T n k j) k

/-- Each row of `P^n` adds up to 1. -/
theorem McTransition.mcPow {T : S → S → ℝ≥0∞} (hT : McTransition T) (n : ℕ) :
    McTransition (mcPow T n) := by
  induction n with
  | zero =>
    intro i
    simp only [mcPow_zero]
    exact tsum_ite_eq' i (fun _ => (1 : ℝ≥0∞))
  | succ n ih =>
    intro i
    have hT' : ∀ k, ∑' j, T k j = 1 := hT
    simp_rw [mcPow_succ]
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, hT', mul_one]
    exact ih i

/-- The point mass at the state `i`, the initial law of the chain started at `i`. -/
noncomputable def mcDelta (i : S) : S → ℝ≥0∞ := fun j => if j = i then 1 else 0

theorem tsum_mcDelta_mul (i : S) (f : S → ℝ≥0∞) : ∑' j, mcDelta i j * f j = f i := by
  simp only [mcDelta, ite_mul, one_mul, zero_mul]
  exact tsum_ite_eq i f

end Matrix

/-! ## Markov chains -/

section Chain

variable {Ω S : Type*}

/-- The path `(X 0 ω, ..., X n ω)` up to the time `n`. -/
def mcPath (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) : Fin (n + 1) → S := fun k => X k ω

/-- The weight `μ(i_0) P(i_0, i_1) ⋯ P(i_{n-1}, i_n)` of a path `y = (i_0, ..., i_n)`. -/
noncomputable def mcWeight (μ : S → ℝ≥0∞) (T : S → S → ℝ≥0∞) (n : ℕ) (y : Fin (n + 1) → S) : ℝ≥0∞ :=
  μ (y 0) * ∏ k : Fin n, T (y k.castSucc) (y k.succ)

theorem mcWeight_zero (μ : S → ℝ≥0∞) (T : S → S → ℝ≥0∞) (y : Fin 1 → S) :
    mcWeight μ T 0 y = μ (y 0) := by
  simp [mcWeight]

theorem mcWeight_succ (μ : S → ℝ≥0∞) (T : S → S → ℝ≥0∞) (n : ℕ) (y : Fin (n + 2) → S) :
    mcWeight μ T (n + 1) y =
      mcWeight μ T n (Fin.init y) * T (y (Fin.last n).castSucc) (y (Fin.last (n + 1))) := by
  simp only [mcWeight, Fin.prod_univ_castSucc, Fin.init, Fin.castSucc_zero, mul_assoc,
    Fin.succ_last]
  rfl

/-- An event that depends only on `X 0, ..., X m`: the preimage of a set of paths up to `m`. -/
def McPast (X : ℕ → Ω → S) (m : ℕ) (A : Set Ω) : Prop :=
  ∃ B : Set (Fin (m + 1) → S), A = mcPath X m ⁻¹' B

theorem mcPath_succ (X : ℕ → Ω → S) (n : ℕ) (y : Fin (n + 2) → S) :
    mcPath X (n + 1) ⁻¹' {y} =
      mcPath X n ⁻¹' {Fin.init y} ∩ {ω | X (n + 1) ω = y (Fin.last (n + 1))} := by
  ext ω
  simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, funext_iff,
    mcPath, Fin.init]
  rw [Fin.forall_fin_succ']
  simp

theorem mcPast_eq (X : ℕ → Ω → S) {m k : ℕ} (hk : k ≤ m) (j : S) :
    McPast X m {ω | X k ω = j} :=
  ⟨{z | z ⟨k, by omega⟩ = j}, by ext ω; simp [mcPath]⟩

theorem McPast.mono {X : ℕ → Ω → S} {m m' : ℕ} {A : Set Ω} (hA : McPast X m A)
    (hm : m ≤ m') : McPast X m' A := by
  obtain ⟨B, rfl⟩ := hA
  refine ⟨{z | (fun k : Fin (m + 1) => z (Fin.castLE (by omega) k)) ∈ B}, ?_⟩
  ext ω
  exact Iff.rfl

theorem McPast.inter {X : ℕ → Ω → S} {m : ℕ} {A A' : Set Ω} (hA : McPast X m A)
    (hA' : McPast X m A') : McPast X m (A ∩ A') := by
  obtain ⟨B, rfl⟩ := hA
  obtain ⟨B', rfl⟩ := hA'
  exact ⟨B ∩ B', rfl⟩

theorem mcPast_path (X : ℕ → Ω → S) (n : ℕ) (y : Fin (n + 1) → S) :
    McPast X n (mcPath X n ⁻¹' {y}) :=
  ⟨{y}, rfl⟩

variable [MeasurableSpace Ω] [MeasurableSpace S]

/-- **Definition (Markov chain).** Let `P` be a transition matrix on `S` and `μ` a law on `S`.
A sequence `X_0, X_1, ...` with values in `S` is a Markov chain with the initial law `μ` and the
transition matrix `P` if `ℙ(X_0 = i) = μ(i)` for each `i`, and
`ℙ(X_{n+1} = j | X_0 = i_0, ..., X_{n-1} = i_{n-1}, X_n = i) = P(i, j)` for each `n ≥ 0` and all
states `i_0, ..., i_{n-1}, i, j` with `ℙ(X_0 = i_0, ..., X_n = i) > 0`.

In Lean: the matrix is `T`, the probability is `P`, the variables are measurable, and the past
`(i_0, ..., i_n)` is a tuple `y : Fin (n + 1) → S`. -/
@[book "def:markov-chain"]
structure McChain (P : Measure Ω) (X : ℕ → Ω → S) (μ : S → ℝ≥0∞) (T : S → S → ℝ≥0∞) :
    Prop where
  measurable : ∀ n, Measurable (X n)
  init : ∀ i, P {ω | X 0 ω = i} = μ i
  markov : ∀ (n : ℕ) (y : Fin (n + 1) → S) (j : S), P (mcPath X n ⁻¹' {y}) ≠ 0 →
    P[{ω | X (n + 1) ω = j} | mcPath X n ⁻¹' {y}] = T (y (Fin.last n)) j

variable [MeasurableSingletonClass S]

theorem measurableSet_eq {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n)) (n : ℕ) (i : S) :
    MeasurableSet {ω | X n ω = i} :=
  hX n (measurableSet_singleton i)

theorem measurableSet_mcPath {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n)) (n : ℕ)
    (y : Fin (n + 1) → S) : MeasurableSet (mcPath X n ⁻¹' {y}) := by
  have : mcPath X n ⁻¹' {y} = ⋂ k : Fin (n + 1), {ω | X k ω = y k} := by
    ext ω
    simp [mcPath, funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun k => measurableSet_eq hX k (y k)

variable [Countable S]

theorem McPast.measurableSet {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n)) {m : ℕ}
    {A : Set Ω} (hA : McPast X m A) : MeasurableSet A := by
  obtain ⟨B, rfl⟩ := hA
  rw [← Set.biUnion_preimage_singleton]
  exact MeasurableSet.biUnion B.to_countable fun y _ => measurableSet_mcPath hX m y

/-- Splitting an event by the value of a measurable map to `S`. -/
theorem measure_eq_tsum_inter (P : Measure Ω) {f : Ω → S} (hf : Measurable f) (E : Set Ω) :
    P E = ∑' i, P (f ⁻¹' {i} ∩ E) := by
  have h := tsum_measure_preimage_singleton (μ := P.restrict E) (s := univ)
    Set.countable_univ (f := f) (fun y _ => hf (measurableSet_singleton y))
  rw [preimage_univ, Measure.restrict_apply_univ] at h
  rw [← h]
  exact ((Equiv.Set.univ S).tsum_eq (fun i => P.restrict E (f ⁻¹' {i}))).trans
    (tsum_congr fun i => Measure.restrict_apply (hf (measurableSet_singleton i)))

variable {P : Measure Ω} {X : ℕ → Ω → S} {μ : S → ℝ≥0∞} {T : S → S → ℝ≥0∞}

/-- One step of the chain after a past event: if `A` depends on `X 0, ..., X m` and lies in
`{X m = i}`, then `ℙ(A ∩ {X (m+1) = j}) = ℙ(A) P(i, j)`. -/
theorem McChain.measure_inter_step [IsFiniteMeasure P] (h : McChain P X μ T) {m : ℕ} {i : S}
    {A : Set Ω} (hA : McPast X m A) (hAi : A ⊆ {ω | X m ω = i}) (j : S) :
    P (A ∩ {ω | X (m + 1) ω = j}) = P A * T i j := by
  obtain ⟨B, rfl⟩ := hA
  have hE := measurableSet_eq h.measurable (m + 1) j
  have key : ∀ ν : Measure Ω, ν (mcPath X m ⁻¹' B) = ∑' y : B, ν (mcPath X m ⁻¹' {y.1}) :=
    fun ν => (tsum_measure_preimage_singleton B.to_countable
      (fun y _ => measurableSet_mcPath h.measurable m y)).symm
  have hAm : MeasurableSet (mcPath X m ⁻¹' B) := McPast.measurableSet h.measurable ⟨B, rfl⟩
  rw [← Measure.restrict_apply' hE, key, key P, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [Measure.restrict_apply' hE]
  by_cases hy : P (mcPath X m ⁻¹' {y.1}) = 0
  · rw [hy, zero_mul]
    exact measure_mono_null inter_subset_left hy
  · obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hy
    have hlast : y.1 (Fin.last m) = i := by
      have hωA : ω ∈ mcPath X m ⁻¹' B := by
        simp only [mem_preimage, mem_singleton_iff] at hω
        simp only [mem_preimage, hω]
        exact y.2
      have := hAi hωA
      simp only [mem_ofPred_eq] at this
      rw [← this]
      simp only [mem_preimage, mem_singleton_iff] at hω
      rw [← hω]
      simp [mcPath]
    rw [← cond_mul_eq_inter (measurableSet_mcPath h.measurable m y.1), h.markov m y.1 j hy,
      hlast, mul_comm]

/-- **Proposition (Probability of a path).** Let `(X_n)` be a Markov chain with the initial
law `μ` and the transition matrix `P`. For each `n ≥ 0` and all states `i_0, ..., i_n`,
`ℙ(X_0 = i_0, X_1 = i_1, ..., X_n = i_n) = μ(i_0) P(i_0, i_1) P(i_1, i_2) ⋯ P(i_{n-1}, i_n)`.
Conversely, a sequence that satisfies this formula for all `n` and all states is a Markov
chain with the initial law `μ` and the transition matrix `P`.

In Lean: the variables of the converse are measurable, and `mcWeight μ T n y` is the product. -/
@[book "prop:markov-path"]
theorem mc_path_formula [IsFiniteMeasure P] :
    McChain P X μ T ↔ (∀ n, Measurable (X n)) ∧
      ∀ n (y : Fin (n + 1) → S), P (mcPath X n ⁻¹' {y}) = mcWeight μ T n y := by
  constructor
  · intro h
    refine ⟨h.measurable, fun n => ?_⟩
    induction n with
    | zero =>
      intro y
      have : mcPath X 0 ⁻¹' {y} = {ω | X 0 ω = y 0} := by
        ext ω
        simp [mcPath, funext_iff]
      rw [this, h.init, mcWeight_zero]
    | succ n ih =>
      intro y
      rw [mcPath_succ, mcWeight_succ, ← ih]
      refine h.measure_inter_step (mcPast_path X n _) ?_ _
      intro ω hω
      exact congrFun hω (Fin.last n)
  · rintro ⟨hX, hP⟩
    refine ⟨hX, fun i => ?_, fun n y j hy => ?_⟩
    · have : {ω | X 0 ω = i} = mcPath X 0 ⁻¹' {fun _ => i} := by
        ext ω
        simp [mcPath, funext_iff]
      rw [this, hP, mcWeight_zero]
    · have hC := measurableSet_mcPath hX n y
      rw [cond_apply hC]
      have hsnoc := mcPath_succ X n (Fin.snoc y j)
      simp only [Fin.init_snoc, Fin.snoc_last] at hsnoc
      rw [← hsnoc, hP n, hP (n + 1), mcWeight_succ, Fin.init_snoc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hP n] at hy
      exact ENNReal.inv_mul_cancel_left hy (hP n y ▸ measure_ne_top P _)

/-- The chain after one step: `(X (n+1))` is a Markov chain with the initial law `μ P`. -/
theorem McChain.shift [IsFiniteMeasure P] (h : McChain P X μ T) :
    McChain P (fun n => X (n + 1)) (fun j => ∑' i, μ i * T i j) T := by
  have hw := (mc_path_formula.1 h).2
  refine mc_path_formula.2 ⟨fun n => h.measurable (n + 1), fun n y => ?_⟩
  rw [measure_eq_tsum_inter P (h.measurable 0)]
  have : ∀ i, X 0 ⁻¹' {i} ∩ mcPath (fun n => X (n + 1)) n ⁻¹' {y} =
      mcPath X (n + 1) ⁻¹' {Fin.cons i y} := by
    intro i
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, funext_iff, mcPath]
    constructor
    · rintro ⟨h0, hs⟩ k
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa using h0
      · simpa using hs k
    · intro hk
      exact ⟨by simpa using hk 0, fun k => by simpa using hk k.succ⟩
  simp_rw [this, hw, mcWeight, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_one,
    ← Fin.succ_castSucc, Fin.cons_succ]
  rw [← ENNReal.tsum_mul_right]
  simp_rw [mul_assoc]

/-- **Proposition (The chain starts again).** Let `(X_n)` be a Markov chain with the transition
matrix `P`, let `m ≥ 0`, and let `i` be a state with `ℙ(X_m = i) > 0`. Let `A` be an event that
depends only on `X_0, ..., X_m`, with `A ⊆ {X_m = i}` and `ℙ(A) > 0`. Then for each `n ≥ 0`
and all states `j_1, ..., j_n`,
`ℙ(X_{m+1} = j_1, ..., X_{m+n} = j_n | A) = ℙ_i(X_1 = j_1, ..., X_n = j_n)`.
In words: given `A`, the sequence `X_m, X_{m+1}, ...` is a Markov chain with the transition
matrix `P` started at `i`.

In Lean: the path `(j_0, j_1, ..., j_n)` starts with `j_0 = i`, and `ℙ_i(X_1 = j_1, ...)` is the
product `P(i, j_1) ⋯ P(j_{n-1}, j_n)` of the path formula. The hypothesis `ℙ(X_m = i) > 0`
follows from `ℙ(A) > 0`. -/
@[book "prop:markov-restart"]
theorem mc_restart [IsFiniteMeasure P] [DecidableEq S] (h : McChain P X μ T) {m : ℕ} {i : S}
    {A : Set Ω} (hA : McPast X m A) (hAi : A ⊆ {ω | X m ω = i}) (hA0 : P A ≠ 0) :
    (∀ n (y : Fin (n + 1) → S), y 0 = i →
      P[mcPath (fun k => X (m + k)) n ⁻¹' {y} | A] = ∏ k : Fin n, T (y k.castSucc) (y k.succ)) ∧
    McChain P[|A] (fun k => X (m + k)) (mcDelta i) T := by
  have key : ∀ n (y : Fin (n + 1) → S),
      McPast X (m + n) (A ∩ mcPath (fun k => X (m + k)) n ⁻¹' {y}) ∧
      P (A ∩ mcPath (fun k => X (m + k)) n ⁻¹' {y}) = P A * mcWeight (mcDelta i) T n y := by
    intro n
    induction n with
    | zero =>
      intro y
      have e : mcPath (fun k => X (m + k)) 0 ⁻¹' {y} = {ω | X m ω = y 0} := by
        ext ω
        simp [mcPath, funext_iff]
      rw [e]
      refine ⟨hA.inter (mcPast_eq X le_rfl _), ?_⟩
      rw [mcWeight_zero, mcDelta]
      split_ifs with hy
      · rw [mul_one, inter_eq_left.2]
        intro ω hω
        have h2 : X m ω = i := hAi hω
        exact h2.trans hy.symm
      · rw [mul_zero]
        apply measure_mono_null _ measure_empty
        intro ω hω
        have h1 : X m ω = y 0 := hω.2
        have h2 : X m ω = i := hAi hω.1
        exact hy (h1.symm.trans h2)
    | succ n ih =>
      intro y
      have e := mcPath_succ (fun k => X (m + k)) n y
      obtain ⟨hpast, hmeas⟩ := ih (Fin.init y)
      have hsub : A ∩ mcPath (fun k => X (m + k)) n ⁻¹' {Fin.init y} ⊆
          {ω | X (m + n) ω = y (Fin.last n).castSucc} :=
        fun ω hω => congrFun hω.2 (Fin.last n)
      have hstep := h.measure_inter_step hpast hsub (y (Fin.last (n + 1)))
      rw [hmeas] at hstep
      rw [e, ← inter_assoc]
      refine ⟨(hpast.mono (by omega)).inter (mcPast_eq X le_rfl _), ?_⟩
      rw [mcWeight_succ, ← mul_assoc, ← hstep]
      rfl
  have hAm : MeasurableSet A := hA.measurableSet h.measurable
  refine ⟨fun n y hy0 => ?_, ?_⟩
  · rw [cond_apply hAm, (key n y).2, mcWeight, mcDelta]
    simp only [hy0, ↓reduceIte, one_mul]
    rw [← mul_assoc, ENNReal.inv_mul_cancel hA0 (measure_ne_top P A), one_mul]
  · have := cond_isProbabilityMeasure (μ := P) hA0
    refine mc_path_formula.2 ⟨fun n => h.measurable (m + n), fun n y => ?_⟩
    rw [cond_apply hAm, (key n y).2, ← mul_assoc,
      ENNReal.inv_mul_cancel hA0 (measure_ne_top P A), one_mul]

/-- Part 2 of the Chapman-Kolmogorov equations: the law of `X n` is `μ P^n`. -/
theorem McChain.law [IsFiniteMeasure P] [DecidableEq S] (h : McChain P X μ T) (n : ℕ) (j : S) :
    P {ω | X n ω = j} = ∑' i, μ i * mcPow T n i j := by
  induction n generalizing j with
  | zero =>
    rw [h.init]
    simp only [mcPow_zero, mul_ite, mul_one, mul_zero]
    exact (tsum_ite_eq j μ).symm
  | succ n ih =>
    rw [measure_eq_tsum_inter P (h.measurable n)]
    have e : ∀ k, P (X n ⁻¹' {k} ∩ {ω | X (n + 1) ω = j}) = P {ω | X n ω = k} * T k j :=
      fun k => h.measure_inter_step (mcPast_eq X le_rfl k) subset_rfl j
    simp_rw [e, ih, mcPow_succ, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
    exact tsum_comm

/-- **Theorem (Chapman-Kolmogorov equations).** Let `(X_n)` be a Markov chain with the initial
law `μ` and the transition matrix `P`.
1. For all `m, n ≥ 0` and states `i, j` with `ℙ(X_m = i) > 0`,
   `ℙ(X_{m+n} = j | X_m = i) = P^n(i, j)`.
2. The law of `X_n` is `μ P^n`: `ℙ(X_n = j) = ∑_i μ(i) P^n(i, j)`.
3. For all `m, n ≥ 0` and states `i, j`, `P^{m+n}(i, j) = ∑_{k ∈ S} P^m(i, k) P^n(k, j)`. -/
@[book "thm:chapman-kolmogorov"]
theorem mc_chapman_kolmogorov [IsFiniteMeasure P] [DecidableEq S] (h : McChain P X μ T) :
    (∀ m n i j, P {ω | X m ω = i} ≠ 0 →
      P[{ω | X (m + n) ω = j} | {ω | X m ω = i}] = mcPow T n i j) ∧
    (∀ n j, P {ω | X n ω = j} = ∑' i, μ i * mcPow T n i j) ∧
    (∀ m n i j, mcPow T (m + n) i j = ∑' k, mcPow T m i k * mcPow T n k j) := by
  refine ⟨fun m n i j hi => ?_, h.law, mcPow_add T⟩
  obtain ⟨-, hc⟩ := mc_restart h (mcPast_eq X le_rfl i) subset_rfl hi
  have := cond_isProbabilityMeasure (μ := P) hi
  have := hc.law n j
  rw [tsum_mcDelta_mul] at this
  exact this

/-- Given `X 0 = i`, the chain after one step is a Markov chain with the initial law `P(i, ·)`. -/
theorem McChain.cond_first [IsFiniteMeasure P] (h : McChain P X μ T) (i : S)
    (hi : P {ω | X 0 ω = i} ≠ 0) :
    McChain P[|{ω | X 0 ω = i}] (fun n => X (n + 1)) (T i) T := by
  classical
  obtain ⟨-, hc⟩ := mc_restart h (mcPast_eq X (le_refl 0) i) subset_rfl hi
  have := cond_isProbabilityMeasure (μ := P) hi
  have := hc.shift
  have e : (fun j => ∑' l, mcDelta i l * T l j) = T i :=
    funext fun j => tsum_mcDelta_mul i (fun l => T l j)
  rw [e] at this
  simpa only [zero_add] using this

end Chain

/-! ## Classes and periods -/

section Classes

variable {S : Type*} [DecidableEq S] {T : S → S → ℝ≥0∞}

/-- **Definition (Accessible and communicating states).** Let `P` be a transition matrix on
`S`. A state `j` is accessible from a state `i`, written `i → j`, if `P^n(i, j) > 0` for some
`n ≥ 0`. The states `i` and `j` communicate, written `i ↔ j`, if `i → j` and `j → i`. -/
@[book "def:markov-accessible"]
def McAccessible (T : S → S → ℝ≥0∞) (i j : S) : Prop :=
  ∃ n, 0 < mcPow T n i j

/-- The states `i` and `j` communicate: `i → j` and `j → i`. -/
@[book "def:markov-accessible"]
def McCommunicate (T : S → S → ℝ≥0∞) (i j : S) : Prop :=
  McAccessible T i j ∧ McAccessible T j i

theorem McAccessible.refl (T : S → S → ℝ≥0∞) (i : S) : McAccessible T i i :=
  ⟨0, by simp [mcPow_zero]⟩

theorem McAccessible.trans {i j k : S} (h1 : McAccessible T i j) (h2 : McAccessible T j k) :
    McAccessible T i k := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  exact ⟨m + n, lt_of_lt_of_le (ENNReal.mul_pos hm.ne' hn.ne') (mul_le_mcPow_add T m n i j k)⟩

/-- **Proposition (Communication is an equivalence).** The relation `↔` is an equivalence
relation on `S`. -/
@[book "prop:markov-communicate-equivalence"]
theorem mc_communicate_equivalence (T : S → S → ℝ≥0∞) : Equivalence (McCommunicate T) :=
  ⟨fun i => ⟨McAccessible.refl T i, McAccessible.refl T i⟩, fun h => ⟨h.2, h.1⟩,
    fun h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩⟩

/-- **Definition (Communicating class).** The equivalence classes of `↔` are the communicating
classes of the chain. -/
@[book "def:communicating-class"]
def mcClass (T : S → S → ℝ≥0∞) (i : S) : Set S :=
  {j | McCommunicate T i j}

/-- A set `C` of states is a closed class if it is a communicating class and `P(i, j) = 0` for
all `i ∈ C` and `j ∉ C`. -/
@[book "def:communicating-class"]
def McClosedClass (T : S → S → ℝ≥0∞) (C : Set S) : Prop :=
  (∃ i, C = mcClass T i) ∧ ∀ i ∈ C, ∀ j ∉ C, T i j = 0

/-- A state `i` with `P(i, i) = 1` is an absorbing state. -/
@[book "def:communicating-class"]
def McAbsorbing (T : S → S → ℝ≥0∞) (i : S) : Prop :=
  T i i = 1

/-- The communicating class of `i` is the equivalence class of `i` for the setoid of `↔`. -/
theorem mcClass_eq_setOf_rel (T : S → S → ℝ≥0∞) (i : S) :
    mcClass T i = {j | (⟨McCommunicate T, mc_communicate_equivalence T⟩ : Setoid S) i j} :=
  rfl

/-- **Definition (Irreducible chain).** A chain is irreducible if all its states communicate,
so that `S` is one communicating class. -/
@[book "def:irreducible-chain"]
def McIrreducible (T : S → S → ℝ≥0∞) : Prop :=
  ∀ i j, McCommunicate T i j

/-- The set `R(i) = {n ≥ 1 : P^n(i, i) > 0}` of the possible return times. -/
def mcReturnTimes (T : S → S → ℝ≥0∞) (i : S) : Set ℕ :=
  {n | 1 ≤ n ∧ 0 < mcPow T n i i}

/-- **Definition (Period).** Let `i` be a state with `P^n(i, i) > 0` for some `n ≥ 1`, and let
`R(i) = {n ≥ 1 : P^n(i, i) > 0}` be the set of the possible return times. The period `d(i)` of
`i` is the greatest common divisor of `R(i)`. The state `i` is aperiodic if `d(i) = 1`.

In Lean: the greatest common divisor is `Nat.setGcd`; it is `0` when `R(i)` is empty. -/
@[book "def:period"]
noncomputable def mcPeriod (T : S → S → ℝ≥0∞) (i : S) : ℕ :=
  Nat.setGcd (mcReturnTimes T i)

/-- A chain is aperiodic if all its states are aperiodic. -/
@[book "def:period"]
def McAperiodic (T : S → S → ℝ≥0∞) : Prop :=
  ∀ i, mcPeriod T i = 1

theorem add_mem_mcReturnTimes {i : S} {a b : ℕ} (ha : a ∈ mcReturnTimes T i)
    (hb : b ∈ mcReturnTimes T i) : a + b ∈ mcReturnTimes T i :=
  ⟨by have := ha.1; omega,
    lt_of_lt_of_le (ENNReal.mul_pos ha.2.ne' hb.2.ne') (mul_le_mcPow_add T a b i i i)⟩

theorem mcPeriod_dvd {i j : S} (h : McCommunicate T i j) : mcPeriod T i ∣ mcPeriod T j := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  rw [mcPeriod, mcPeriod, Nat.dvd_setGcd_iff]
  intro n hn
  have hab : Nat.setGcd (mcReturnTimes T i) ∣ a + b := by
    rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
    · rw [h0]
      exact dvd_zero _
    · exact Nat.setGcd_dvd_of_mem
        ⟨h0, lt_of_lt_of_le (ENNReal.mul_pos ha.ne' hb.ne') (mul_le_mcPow_add T a b i j i)⟩
  have habn : Nat.setGcd (mcReturnTimes T i) ∣ a + b + n := by
    apply Nat.setGcd_dvd_of_mem
    refine ⟨by have := hn.1; omega, ?_⟩
    calc 0 < mcPow T a i j * mcPow T n j j * mcPow T b j i :=
          ENNReal.mul_pos (ENNReal.mul_pos ha.ne' hn.2.ne').ne' hb.ne'
      _ ≤ mcPow T (a + n) i j * mcPow T b j i := by
          gcongr
          exact mul_le_mcPow_add T a n i j j
      _ ≤ mcPow T (a + n + b) i i := mul_le_mcPow_add T (a + n) b i j i
      _ = mcPow T (a + b + n) i i := by rw [Nat.add_right_comm]
  exact (Nat.dvd_add_right hab).1 habn

/-- **Proposition (The period is a class property).** Two states that communicate have the same
period. In particular, all the states of an irreducible chain have one period. -/
@[book "prop:markov-period-class"]
theorem mc_period_class (T : S → S → ℝ≥0∞) :
    (∀ i j, McCommunicate T i j → mcPeriod T i = mcPeriod T j) ∧
    (McIrreducible T → ∀ i j, mcPeriod T i = mcPeriod T j) :=
  ⟨fun _ _ h => Nat.dvd_antisymm (mcPeriod_dvd h) (mcPeriod_dvd ⟨h.2, h.1⟩),
    fun hirr i j => Nat.dvd_antisymm (mcPeriod_dvd (hirr i j)) (mcPeriod_dvd (hirr j i))⟩

/-- **Lemma (Large return times).** Let `A` be a set of positive integers that is closed under
addition and has the greatest common divisor 1. Then there is an `N` with `n ∈ A` for each
`n ≥ N`. -/
@[book "lem:markov-aperiodic-power"]
theorem mc_aperiodic_power (A : Set ℕ) (hpos : ∀ a ∈ A, 1 ≤ a)
    (hadd : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A) (hgcd : Nat.setGcd A = 1) :
    ∃ N, ∀ n ≥ N, n ∈ A := by
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge (s := A)
  have key : ∀ x ∈ AddSubmonoid.closure A, x = 0 ∨ (1 ≤ x ∧ x ∈ A) := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx => exact Or.inr ⟨hpos x hx, hx⟩
    | zero => exact Or.inl rfl
    | add x y _ _ hx hy =>
      rcases hx with rfl | hx
      · simpa using hy
      rcases hy with rfl | hy
      · simpa using Or.inr hx
      exact Or.inr ⟨by omega, hadd x hx.2 y hy.2⟩
  refine ⟨N + 1, fun n hn => ?_⟩
  rcases key n (hN n (by omega) (by rw [hgcd]; exact one_dvd n)) with h0 | h
  · omega
  · exact h.2

/-- **Proposition (Positive powers).** Let `P` be the transition matrix of an irreducible
aperiodic chain on a finite set `S`. Then there is an `n_0` with `P^n(i, j) > 0` for all states
`i, j` and all `n ≥ n_0`. -/
@[book "prop:markov-positive-power"]
theorem mc_positive_power [Finite S] (hirr : McIrreducible T) (hap : McAperiodic T) :
    ∃ n₀, ∀ n ≥ n₀, ∀ i j, 0 < mcPow T n i j := by
  have := Fintype.ofFinite S
  have hN : ∀ i, ∃ N, ∀ n ≥ N, n ∈ mcReturnTimes T i := fun i =>
    mc_aperiodic_power _ (fun a ha => ha.1) (fun a ha b hb => add_mem_mcReturnTimes ha hb)
      (hap i)
  choose N hN using hN
  choose a ha using fun i j => (hirr i j).1
  refine ⟨∑ i, N i + ∑ i, ∑ j, a i j, fun n hn i j => ?_⟩
  have h1 : N i ≤ ∑ i, N i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : a i j ≤ ∑ j, a i j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h3 : ∑ j, a i j ≤ ∑ i, ∑ j, a i j :=
    Finset.single_le_sum (f := fun i => ∑ j, a i j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hmem := hN i (n - a i j) (by omega)
  calc 0 < mcPow T (n - a i j) i i * mcPow T (a i j) i j :=
        ENNReal.mul_pos hmem.2.ne' (ha i j).ne'
    _ ≤ mcPow T (n - a i j + a i j) i j := mul_le_mcPow_add T _ _ i i j
    _ = mcPow T n i j := by rw [Nat.sub_add_cancel (by omega)]

end Classes

/-! ## Hitting probabilities and first step analysis -/

section Hitting

variable {S : Type*} {T : S → S → ℝ≥0∞}

/-- Monotone convergence for sums of nonnegative terms. -/
theorem mc_tsum_iSup {ι : Type*} {f : ℕ → ι → ℝ≥0∞} (hf : ∀ i, Monotone fun n => f n i) :
    ∑' i, ⨆ n, f n i = ⨆ n, ∑' i, f n i := by
  rw [tsum_eq_iSup_sum]
  simp_rw [ENNReal.finsetSum_iSup_of_monotone hf, tsum_eq_iSup_sum]
  exact iSup_comm

open scoped Classical in
/-- The probability `ℙ_i(H_A ≤ n)` of the chain started at `i`, by the first step recursion. -/
noncomputable def mcHitLe (T : S → S → ℝ≥0∞) (A : Set S) : ℕ → S → ℝ≥0∞
  | 0, i => if i ∈ A then 1 else 0
  | n + 1, i => if i ∈ A then 1 else ∑' j, T i j * mcHitLe T A n j

open scoped Classical in
/-- The probability `ℙ_i(H_A > n)` of the chain started at `i`, by the first step recursion. -/
noncomputable def mcAvoid (T : S → S → ℝ≥0∞) (A : Set S) : ℕ → S → ℝ≥0∞
  | 0, i => if i ∈ A then 0 else 1
  | n + 1, i => if i ∈ A then 0 else ∑' j, T i j * mcAvoid T A n j

/-- **Definition (Hitting time and hitting probability).** For each state `i`, the hitting
probability of `A` from `i` is `h_i = ℙ_i(H_A < ∞)`.

In Lean: `h_i` is the limit of `ℙ_i(H_A ≤ n)`, and `ℙ_i(H_A ≤ n)` is computed by the first step
recursion `mcHitLe` from the transition matrix. -/
@[book "def:hitting-probability"]
noncomputable def mcHitProb (T : S → S → ℝ≥0∞) (A : Set S) (i : S) : ℝ≥0∞ :=
  ⨆ n, mcHitLe T A n i

/-- The mean hitting time `k_i = 𝔼_i[H_A]`, a number in `[0, ∞]`.

In Lean: `k_i = ∑_n ℙ_i(H_A > n)` by the tail formula, and `ℙ_i(H_A > n)` is computed by the
first step recursion `mcAvoid` from the transition matrix. -/
@[book "def:hitting-probability"]
noncomputable def mcHitMean (T : S → S → ℝ≥0∞) (A : Set S) (i : S) : ℝ≥0∞ :=
  ∑' n, mcAvoid T A n i

theorem mcHitLe_of_mem {A : Set S} {i : S} (hi : i ∈ A) (n : ℕ) : mcHitLe T A n i = 1 := by
  cases n <;> simp [mcHitLe, hi]

theorem mcHitLe_zero_of_notMem {A : Set S} {i : S} (hi : i ∉ A) : mcHitLe T A 0 i = 0 := by
  simp [mcHitLe, hi]

theorem mcHitLe_succ_of_notMem {A : Set S} {i : S} (hi : i ∉ A) (n : ℕ) :
    mcHitLe T A (n + 1) i = ∑' j, T i j * mcHitLe T A n j := by
  simp [mcHitLe, hi]

theorem mcAvoid_of_mem {A : Set S} {i : S} (hi : i ∈ A) (n : ℕ) : mcAvoid T A n i = 0 := by
  cases n <;> simp [mcAvoid, hi]

theorem mcAvoid_zero_of_notMem {A : Set S} {i : S} (hi : i ∉ A) : mcAvoid T A 0 i = 1 := by
  simp [mcAvoid, hi]

theorem mcAvoid_succ_of_notMem {A : Set S} {i : S} (hi : i ∉ A) (n : ℕ) :
    mcAvoid T A (n + 1) i = ∑' j, T i j * mcAvoid T A n j := by
  simp [mcAvoid, hi]

theorem mcHitLe_monotone (A : Set S) (i : S) : Monotone fun n => mcHitLe T A n i := by
  have key : ∀ n i, mcHitLe T A n i ≤ mcHitLe T A (n + 1) i := by
    intro n
    induction n with
    | zero =>
      intro i
      by_cases hi : i ∈ A
      · rw [mcHitLe_of_mem hi, mcHitLe_of_mem hi]
      · rw [mcHitLe_zero_of_notMem hi]
        exact zero_le
    | succ n ih =>
      intro i
      by_cases hi : i ∈ A
      · rw [mcHitLe_of_mem hi, mcHitLe_of_mem hi]
      · rw [mcHitLe_succ_of_notMem hi, mcHitLe_succ_of_notMem hi]
        exact tsum_le_tsum fun j => by gcongr; exact ih j
  exact monotone_nat_of_le_succ fun n => key n i

theorem mcHitLe_add_mcAvoid (hT : McTransition T) (A : Set S) (n : ℕ) (i : S) :
    mcHitLe T A n i + mcAvoid T A n i = 1 := by
  induction n generalizing i with
  | zero =>
    by_cases hi : i ∈ A
    · simp [mcHitLe_of_mem hi, mcAvoid_of_mem hi]
    · simp [mcHitLe_zero_of_notMem hi, mcAvoid_zero_of_notMem hi]
  | succ n ih =>
    by_cases hi : i ∈ A
    · simp [mcHitLe_of_mem hi, mcAvoid_of_mem hi]
    · rw [mcHitLe_succ_of_notMem hi, mcAvoid_succ_of_notMem hi, ← tsum_add]
      simp_rw [← mul_add, ih, mul_one]
      exact hT i

theorem mcHitLe_le_one (hT : McTransition T) (A : Set S) (n : ℕ) (i : S) :
    mcHitLe T A n i ≤ 1 :=
  (mcHitLe_add_mcAvoid hT A n i) ▸ le_self_add

theorem mcAvoid_le_one (hT : McTransition T) (A : Set S) (n : ℕ) (i : S) :
    mcAvoid T A n i ≤ 1 :=
  (mcHitLe_add_mcAvoid hT A n i) ▸ le_add_self

theorem mcHitProb_le_one (hT : McTransition T) (A : Set S) (i : S) : mcHitProb T A i ≤ 1 :=
  iSup_le fun n => mcHitLe_le_one hT A n i

theorem mcAvoid_antitone (hT : McTransition T) (A : Set S) (i : S) :
    Antitone fun n => mcAvoid T A n i := by
  have key : ∀ n i, mcAvoid T A (n + 1) i ≤ mcAvoid T A n i := by
    intro n
    induction n with
    | zero =>
      intro i
      by_cases hi : i ∈ A
      · rw [mcAvoid_of_mem hi, mcAvoid_of_mem hi]
      · rw [mcAvoid_zero_of_notMem hi]
        exact mcAvoid_le_one hT A 1 i
    | succ n ih =>
      intro i
      by_cases hi : i ∈ A
      · rw [mcAvoid_of_mem hi, mcAvoid_of_mem hi]
      · rw [mcAvoid_succ_of_notMem hi, mcAvoid_succ_of_notMem hi]
        exact tsum_le_tsum fun j => by gcongr; exact ih j
  exact antitone_nat_of_succ_le fun n => key n i

/-- **Theorem (First step analysis).** Let `A` be a set of states.
1. The hitting probabilities satisfy `h_i = 1` for `i ∈ A` and `h_i = ∑_j P(i, j) h_j` for
   `i ∉ A`. Moreover, `(h_i)` is the minimal nonnegative solution of these equations.
2. The mean hitting times satisfy `k_i = 0` for `i ∈ A` and `k_i = 1 + ∑_{j ∉ A} P(i, j) k_j` for
   `i ∉ A`, and `(k_i)` is the minimal solution with values in `[0, ∞]`.

In Lean: the solutions `x` of part 1 may take values in `[0, ∞]`. -/
@[book "thm:first-step-analysis"]
theorem mc_first_step_analysis (A : Set S) :
    ((∀ i ∈ A, mcHitProb T A i = 1) ∧
      (∀ i ∉ A, mcHitProb T A i = ∑' j, T i j * mcHitProb T A j) ∧
      ∀ x : S → ℝ≥0∞, (∀ i ∈ A, x i = 1) → (∀ i ∉ A, x i = ∑' j, T i j * x j) →
        ∀ i, mcHitProb T A i ≤ x i) ∧
    ((∀ i ∈ A, mcHitMean T A i = 0) ∧
      (∀ i ∉ A, mcHitMean T A i = 1 + ∑' j : ↥Aᶜ, T i j * mcHitMean T A j) ∧
      ∀ y : S → ℝ≥0∞, (∀ i ∈ A, y i = 0) → (∀ i ∉ A, y i = 1 + ∑' j : ↥Aᶜ, T i j * y j) →
        ∀ i, mcHitMean T A i ≤ y i) := by
  -- the sum over `j ∉ A` is the full sum when the terms vanish on `A`
  have hsub : ∀ (i : S) (z : S → ℝ≥0∞), (∀ j ∈ A, z j = 0) →
      ∑' j : ↥Aᶜ, T i j * z j = ∑' j, T i j * z j := by
    intro i z hz
    rw [tsum_subtype Aᶜ (fun j => T i j * z j)]
    refine tsum_congr fun j => ?_
    by_cases hj : j ∈ A
    · simp [hj, hz j hj]
    · simp [hj]
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_, fun x hx1 hx2 => ?_⟩,
    ⟨fun i hi => ?_, fun i hi => ?_, fun y hy1 hy2 => ?_⟩⟩
  · simp [mcHitProb, mcHitLe_of_mem hi]
  · rw [mcHitProb, ← (mcHitLe_monotone A i).iSup_nat_add 1]
    simp_rw [mcHitLe_succ_of_notMem hi, mcHitProb, ENNReal.mul_iSup]
    exact (mc_tsum_iSup fun j n m hnm => by
      dsimp only; gcongr; exact mcHitLe_monotone A j hnm).symm
  · have key : ∀ n i, mcHitLe T A n i ≤ x i := by
      intro n
      induction n with
      | zero =>
        intro i
        by_cases hi : i ∈ A
        · rw [mcHitLe_of_mem hi, hx1 i hi]
        · rw [mcHitLe_zero_of_notMem hi]
          exact zero_le
      | succ n ih =>
        intro i
        by_cases hi : i ∈ A
        · rw [mcHitLe_of_mem hi, hx1 i hi]
        · rw [mcHitLe_succ_of_notMem hi, hx2 i hi]
          exact tsum_le_tsum fun j => by gcongr; exact ih j
    exact fun i => iSup_le fun n => key n i
  · simp [mcHitMean, mcAvoid_of_mem hi]
  · rw [hsub i _ fun j hj => by simp [mcHitMean, mcAvoid_of_mem hj], mcHitMean,
      tsum_eq_zero_add' CompleteLattice.summable, mcAvoid_zero_of_notMem hi]
    simp_rw [mcAvoid_succ_of_notMem hi, mcHitMean, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
  · have key : ∀ N i, ∑ n ∈ Finset.range N, mcAvoid T A n i ≤ y i := by
      intro N
      induction N with
      | zero => intro i; simp
      | succ N ih =>
        intro i
        by_cases hi : i ∈ A
        · simp [mcAvoid_of_mem hi]
        · rw [Finset.sum_range_succ', mcAvoid_zero_of_notMem hi, hy2 i hi, add_comm,
            hsub i y fun j hj => hy1 j hj]
          gcongr
          simp_rw [mcAvoid_succ_of_notMem hi]
          rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
          refine tsum_le_tsum fun j => ?_
          rw [← Finset.mul_sum]
          gcongr
          exact ih j
    intro i
    rw [mcHitMean, ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun N => key N i

end Hitting

/-! ## Recurrence and transience -/

section Recurrence

variable {S : Type*} [DecidableEq S] {T : S → S → ℝ≥0∞}

/-- The probability `ℙ_j(H_i = m)` that the chain started at `j` first hits `i` at time `m`. -/
noncomputable def mcFirstHit (T : S → S → ℝ≥0∞) (i : S) : ℕ → S → ℝ≥0∞
  | 0, j => if j = i then 1 else 0
  | m + 1, j => if j = i then 0 else ∑' k, T j k * mcFirstHit T i m k

/-- The return probability `f_i = ℙ_i(T_i < ∞)`, where `T_i = min {n ≥ 1 : X_n = i}`. By the
first step, `f_i = ∑_j P(i, j) h_j` with `h_j` the hitting probability of `{i}` from `j`. -/
noncomputable def mcReturnProb (T : S → S → ℝ≥0∞) (i : S) : ℝ≥0∞ :=
  ∑' j, T i j * mcHitProb T {i} j

/-- **Definition (Recurrent and transient states).** A state `i` is recurrent if `f_i = 1`, so
that the chain started at `i` comes back to `i` with probability 1. -/
@[book "def:recurrent-state"]
def McRecurrent (T : S → S → ℝ≥0∞) (i : S) : Prop :=
  mcReturnProb T i = 1

/-- A state `i` is transient if `f_i < 1`. -/
@[book "def:recurrent-state"]
def McTransient (T : S → S → ℝ≥0∞) (i : S) : Prop :=
  mcReturnProb T i < 1

theorem mcFirstHit_self_succ (i : S) (m : ℕ) : mcFirstHit T i (m + 1) i = 0 := by
  simp [mcFirstHit]

theorem mcFirstHit_succ_of_ne {i j : S} (h : j ≠ i) (m : ℕ) :
    mcFirstHit T i (m + 1) j = ∑' k, T j k * mcFirstHit T i m k := by
  simp [mcFirstHit, h]

theorem mcHitLe_singleton_eq_sum (i : S) (n : ℕ) (j : S) :
    mcHitLe T {i} n j = ∑ m ∈ Finset.range (n + 1), mcFirstHit T i m j := by
  induction n generalizing j with
  | zero => simp [mcHitLe, mcFirstHit]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    by_cases hj : j = i
    · subst hj
      simp [mcHitLe_of_mem (mem_singleton j), mcFirstHit]
    · rw [mcHitLe_succ_of_notMem (by simpa using hj)]
      simp_rw [ih, mcFirstHit_succ_of_ne hj, Finset.mul_sum]
      rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
      simp [mcFirstHit, hj]

theorem mcHitProb_singleton_eq_tsum (i j : S) :
    mcHitProb T {i} j = ∑' m, mcFirstHit T i m j := by
  rw [mcHitProb, ENNReal.tsum_eq_iSup_nat]
  simp_rw [mcHitLe_singleton_eq_sum]
  exact (Monotone.iSup_nat_add (f := fun n => ∑ m ∈ Finset.range n, mcFirstHit T i m j)
    (fun a b hab => Finset.sum_le_sum_of_subset (Finset.range_mono hab)) 1)

theorem mcFirstHit_le_mcPow (i : S) (m : ℕ) (j : S) : mcFirstHit T i m j ≤ mcPow T m j i := by
  induction m generalizing j with
  | zero => simp [mcFirstHit, mcPow_zero]
  | succ m ih =>
    by_cases hj : j = i
    · subst hj
      simp [mcFirstHit_self_succ]
    · rw [mcFirstHit_succ_of_ne hj, mcPow_succ']
      exact tsum_le_tsum fun k => by gcongr; exact ih k

/-- The renewal equation: `P^n(k, i) = ∑_{m ≤ n} ℙ_k(H_i = m) P^{n-m}(i, i)`. -/
theorem mcPow_eq_sum_firstHit (i : S) (n : ℕ) (k : S) :
    mcPow T n k i = ∑ m ∈ Finset.range (n + 1), mcFirstHit T i m k * mcPow T (n - m) i i := by
  induction n generalizing k with
  | zero => simp [mcFirstHit, mcPow_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    by_cases hk : k = i
    · subst hk
      simp [mcFirstHit]
    · rw [mcPow_succ']
      simp_rw [ih, Finset.mul_sum]
      rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
      simp only [mcFirstHit, hk, ↓reduceIte, zero_mul, add_zero, Nat.add_sub_add_right]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← ENNReal.tsum_mul_right]
      simp_rw [mul_assoc]

/-- A Cauchy product of two series of nonnegative terms. -/
theorem mc_tsum_sum_range_mul (a b : ℕ → ℝ≥0∞) :
    ∑' n, ∑ m ∈ Finset.range (n + 1), a m * b (n - m) = (∑' m, a m) * ∑' k, b k := by
  have h1 : ∀ n, ∑ m ∈ Finset.range (n + 1), a m * b (n - m) =
      ∑' m, if m ≤ n then a m * b (n - m) else 0 := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun m hm => by
      simp only [Finset.mem_range, not_lt] at hm
      simp [show ¬ m ≤ n by omega]]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_range] at hm
    simp [show m ≤ n by omega]
  simp_rw [h1]
  rw [tsum_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun m => ?_
  rw [← Summable.sum_add_tsum_nat_add' (f := fun n => if m ≤ n then a m * b (n - m) else 0)
    (k := m) CompleteLattice.summable, Finset.sum_eq_zero fun n hn => ?_, zero_add]
  · simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel,
      ENNReal.tsum_mul_left]
  · simp only [Finset.mem_range] at hn
    simp [show ¬ m ≤ n by omega]

/-- The probability `ℙ_i(T_i = m + 1)` of a first return at the time `m + 1`. -/
noncomputable def mcFirstReturn (T : S → S → ℝ≥0∞) (i : S) (m : ℕ) : ℝ≥0∞ :=
  ∑' j, T i j * mcFirstHit T i m j

theorem mcReturnProb_eq_tsum (i : S) : mcReturnProb T i = ∑' m, mcFirstReturn T i m := by
  simp_rw [mcReturnProb, mcFirstReturn, mcHitProb_singleton_eq_tsum, ← ENNReal.tsum_mul_left]
  exact tsum_comm

theorem mcPow_succ_self_eq_sum (i : S) (n : ℕ) :
    mcPow T (n + 1) i i =
      ∑ m ∈ Finset.range (n + 1), mcFirstReturn T i m * mcPow T (n - m) i i := by
  rw [mcPow_succ']
  simp_rw [mcPow_eq_sum_firstHit i n, Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mcFirstReturn, ← ENNReal.tsum_mul_right]
  simp_rw [mul_assoc]

omit [DecidableEq S] in
theorem mcReturnProb_le_one (hT : McTransition T) (i : S) : mcReturnProb T i ≤ 1 := by
  calc mcReturnProb T i ≤ ∑' j, T i j * 1 :=
        tsum_le_tsum fun j => by gcongr; exact mcHitProb_le_one hT _ j
    _ = 1 := by simp_rw [mul_one]; exact hT i

/-- The sum `∑_{n ≥ 1} P^n(i, i)` is `f_i ∑_n P^n(i, i)`. -/
theorem tsum_mcPow_succ_self (i : S) :
    ∑' n, mcPow T (n + 1) i i = mcReturnProb T i * ∑' n, mcPow T n i i := by
  rw [mcReturnProb_eq_tsum, ← mc_tsum_sum_range_mul (mcFirstReturn T i) (fun n => mcPow T n i i)]
  exact tsum_congr fun n => mcPow_succ_self_eq_sum i n

theorem tsum_mcPow_self (i : S) :
    ∑' n, mcPow T n i i = 1 + mcReturnProb T i * ∑' n, mcPow T n i i := by
  conv_lhs => rw [tsum_eq_zero_add' CompleteLattice.summable, tsum_mcPow_succ_self]
  simp [mcPow_zero]

/-- If `f_i < 1`, the partial sums of `∑_n P^n(i, i)` are at most `1 / (1 - f_i)`. -/
theorem tsum_mcPow_self_le (hT : McTransition T) (i : S) (hf : mcReturnProb T i < 1) :
    ∑' n, mcPow T n i i ≤ (1 - mcReturnProb T i)⁻¹ := by
  set F := mcReturnProb T i
  have hpow1 : ∀ n, mcPow T n i i ≤ 1 := fun n => (hT.mcPow n).le_one i i
  -- the truncated sequence
  have key : ∀ N, ∑ n ∈ Finset.range (N + 1), mcPow T n i i ≤
      1 + F * ∑ n ∈ Finset.range (N + 1), mcPow T n i i := by
    intro N
    set b : ℕ → ℝ≥0∞ := fun k => if k < N then mcPow T k i i else 0
    have hb : ∑' k, b k = ∑ n ∈ Finset.range N, mcPow T n i i := by
      rw [tsum_eq_sum (s := Finset.range N) fun k hk => by
        simp only [Finset.mem_range] at hk
        simp [b, hk]]
      exact Finset.sum_congr rfl fun k hk => by
        simp only [Finset.mem_range] at hk
        simp [b, hk]
    have h1 : ∑ n ∈ Finset.range N, mcPow T (n + 1) i i ≤
        ∑' n, ∑ m ∈ Finset.range (n + 1), mcFirstReturn T i m * b (n - m) := by
      calc ∑ n ∈ Finset.range N, mcPow T (n + 1) i i
          = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1),
              mcFirstReturn T i m * b (n - m) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [mcPow_succ_self_eq_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            simp only [Finset.mem_range] at hn hm
            simp [b, show n - m < N by omega]
        _ ≤ _ := sum_le_tsum _
    rw [mc_tsum_sum_range_mul, ← mcReturnProb_eq_tsum, hb] at h1
    conv_lhs => rw [Finset.sum_range_succ', mcPow_zero]
    simp only [↓reduceIte]
    rw [add_comm]
    gcongr
    calc ∑ n ∈ Finset.range N, mcPow T (n + 1) i i ≤ F * ∑ n ∈ Finset.range N, mcPow T n i i := h1
      _ ≤ F * ∑ n ∈ Finset.range (N + 1), mcPow T n i i := by
        gcongr
        omega
  have hfin : ∀ N, ∑ n ∈ Finset.range N, mcPow T n i i ≠ ∞ := fun N =>
    ENNReal.sum_ne_top.2 fun n _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hpow1 n)
  have hF : F ≠ ∞ := ne_top_of_lt hf
  have bound : ∀ N, ∑ n ∈ Finset.range N, mcPow T n i i ≤ (1 - F)⁻¹ := by
    intro N
    rcases N with _ | N
    · simp
    set x := ∑ n ∈ Finset.range (N + 1), mcPow T n i i
    have hx := key N
    have hxf : x ≠ ∞ := hfin (N + 1)
    rw [ENNReal.le_inv_iff_mul_le, ENNReal.mul_sub (fun _ _ => hxf), mul_one]
    rw [mul_comm]
    exact tsub_le_iff_left.2 (by rw [add_comm]; exact hx)
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le bound

/-- **Theorem (Recurrence criterion).** A state `i` is recurrent if and only if
`∑_{n=0}^∞ P^n(i, i) = ∞`. If `i` is transient, the sum is `1 / (1 - f_i)`. -/
@[book "thm:recurrence-criterion"]
theorem mc_recurrence_criterion (hT : McTransition T) (i : S) :
    (McRecurrent T i ↔ ∑' n, mcPow T n i i = ∞) ∧
    (McTransient T i → ∑' n, mcPow T n i i = (1 - mcReturnProb T i)⁻¹) := by
  have hU := tsum_mcPow_self (T := T) i
  set U := ∑' n, mcPow T n i i
  set F := mcReturnProb T i
  have hF1 : F ≤ 1 := mcReturnProb_le_one hT i
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · rw [McRecurrent] at h
    by_contra hne
    rw [show F = 1 from h, one_mul] at hU
    exact (ENNReal.lt_add_right hne one_ne_zero).ne' (hU.trans (add_comm _ _)).symm
  · by_contra hne
    have hlt : F < 1 := lt_of_le_of_ne hF1 hne
    exact (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hlt).ne') (top_le_iff.1 (h ▸
      tsum_mcPow_self_le hT i hlt))
  · have hle := tsum_mcPow_self_le hT i h
    have hUfin : U ≠ ∞ := ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt h).ne') hle
    have hFU : F * U ≠ ∞ := ENNReal.mul_ne_top (ne_top_of_lt h) hUfin
    have h1 : U - F * U = 1 := by
      have := ENNReal.add_sub_cancel_right (a := 1) hFU
      rwa [← hU] at this
    have h2 : U * (1 - F) = 1 := by
      rw [ENNReal.mul_sub (fun _ _ => hUfin), mul_one, mul_comm]
      exact h1
    exact (ENNReal.eq_inv_of_mul_eq_one_left h2)

end Recurrence

/-! ## The number of returns and recurrence classes -/

section RecurrenceClass

variable {S : Type*} [DecidableEq S] {T : S → S → ℝ≥0∞}

/-- **Proposition (The number of returns).** Let `R_i` be the number of times `n ≥ 1` with
`X_n = i`. Then `ℙ_i(R_i ≥ k) = f_i^k` for each `k ≥ 0`. So if `i` is recurrent, `R_i = ∞` with
probability 1. If `i` is transient, `R_i` is finite with probability 1, and the number of returns
is geometric with the mean `f_i / (1 - f_i)`.

In Lean: the mean number of returns `𝔼_i[R_i] = ∑_{n ≥ 1} P^n(i, i)` (see
`McChain.lintegral_returns`) is `∞` for a recurrent state and `f_i / (1 - f_i)` for a transient
state. The geometric law needs the strong Markov property at the return times.

Partial: The law `P_i(R_i ≥ k) = f_i^k`, and that `R_i` is infinite or finite with probability `1`,
are left out. -/
theorem mc_returns_geometric (hT : McTransition T) (i : S) :
    (McRecurrent T i → ∑' n, mcPow T (n + 1) i i = ∞) ∧
    (McTransient T i →
      ∑' n, mcPow T (n + 1) i i = mcReturnProb T i * (1 - mcReturnProb T i)⁻¹) := by
  rw [tsum_mcPow_succ_self]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [(mc_recurrence_criterion hT i).1.1 h, show mcReturnProb T i = 1 from h, one_mul]
  · rw [(mc_recurrence_criterion hT i).2 h]

theorem McCommunicate.recurrent (hT : McTransition T) {i j : S} (hij : McCommunicate T i j)
    (hi : McRecurrent T i) : McRecurrent T j := by
  have hij' : McAccessible T i j ∧ McAccessible T j i := hij
  obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := hij'
  rw [(mc_recurrence_criterion hT j).1]
  have hU := (mc_recurrence_criterion hT i).1.1 hi
  have key : ∀ n, mcPow T a j i * mcPow T b i j * mcPow T n i i ≤
      mcPow T (n + (a + b)) j j := by
    intro n
    calc mcPow T a j i * mcPow T b i j * mcPow T n i i
        = mcPow T a j i * mcPow T n i i * mcPow T b i j := by ring
      _ ≤ mcPow T (a + n) j i * mcPow T b i j := by
        gcongr; exact mul_le_mcPow_add T a n j i i
      _ ≤ mcPow T (a + n + b) j j := mul_le_mcPow_add T (a + n) b j i j
      _ = mcPow T (n + (a + b)) j j := by rw [show a + n + b = n + (a + b) by omega]
  have hc : mcPow T a j i * mcPow T b i j ≠ 0 := mul_ne_zero ha.ne' hb.ne'
  refine top_unique ?_
  calc ∞ = mcPow T a j i * mcPow T b i j * ∑' n, mcPow T n i i := by
        rw [hU, ENNReal.mul_top hc]
    _ = ∑' n, mcPow T a j i * mcPow T b i j * mcPow T n i i := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' n, mcPow T (n + (a + b)) j j := tsum_le_tsum key
    _ ≤ ∑' n, mcPow T n j j :=
        tsum_comp_le_tsum_of_injective (add_left_injective (a + b)) (fun n => mcPow T n j j)

theorem mcHitProb_eq_zero_of_not_accessible {i j : S} (h : ¬ McAccessible T j i) :
    mcHitProb T {i} j = 0 := by
  rw [mcHitProb_singleton_eq_tsum]
  refine tsum_eq_zero_iff.2 fun m => ?_
  refine le_antisymm ((mcFirstHit_le_mcPow i m j).trans ?_) zero_le
  exact not_lt.1 fun hm => h ⟨m, hm⟩

/-- A state with a step to a state that does not lead back is transient. -/
theorem mcTransient_of_escape (hT : McTransition T) {i j : S} (hij : T i j ≠ 0)
    (hji : ¬ McAccessible T j i) : McTransient T i := by
  set R := ∑' k, if k = j then 0 else T i k
  have hsplit : 1 = T i j + R := by
    rw [← hT i, tsum_eq_add_tsum_ite (f := fun k => T i k) j]
    congr 1
    exact tsum_congr fun k => by by_cases hk : k = j <;> simp [hk]
  have hle : mcReturnProb T i ≤ R := by
    refine tsum_le_tsum fun k => ?_
    by_cases hk : k = j
    · subst hk
      simp [mcHitProb_eq_zero_of_not_accessible hji]
    · calc T i k * mcHitProb T {i} k ≤ T i k * 1 := by
            gcongr; exact mcHitProb_le_one hT _ k
        _ = if k = j then 0 else T i k := by simp [hk]
  have hRfin : R ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [hsplit]; exact le_add_self)
  calc mcReturnProb T i ≤ R := hle
    _ < R + T i j := ENNReal.lt_add_right hRfin hij
    _ = 1 := by rw [add_comm]; exact hsplit.symm

theorem mcPow_eq_zero_of_closed {C : Set S} (hC : ∀ i ∈ C, ∀ j ∉ C, T i j = 0) (n : ℕ)
    {i j : S} (hi : i ∈ C) (hj : j ∉ C) : mcPow T n i j = 0 := by
  induction n generalizing j with
  | zero =>
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [mcPow_zero, hij]
  | succ n ih =>
    rw [mcPow_succ]
    refine tsum_eq_zero_iff.2 fun k => ?_
    by_cases hk : k ∈ C
    · rw [hC k hk j hj, mul_zero]
    · rw [ih hk, zero_mul]

theorem mc_closed_class_recurrent (hT : McTransition T) {C : Set S} (hC : McClosedClass T C)
    (hfin : C.Finite) {i : S} (hi : i ∈ C) : McRecurrent T i := by
  obtain ⟨⟨i₀, rfl⟩, hcl⟩ := hC
  have heq := mc_communicate_equivalence T
  have hsum : ∀ n, ∑ l ∈ hfin.toFinset, mcPow T n i l = 1 := by
    intro n
    rw [← (hT.mcPow n) i]
    exact (tsum_eq_sum (s := hfin.toFinset) fun l hl =>
      mcPow_eq_zero_of_closed hcl n hi (by simpa using hl)).symm
  have htop : ∑ l ∈ hfin.toFinset, ∑' n, mcPow T n i l = ∞ := by
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    simp_rw [hsum]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  obtain ⟨l, hl, hl'⟩ := ENNReal.sum_eq_top.1 htop
  have hl'' : l ∈ mcClass T i₀ := by simpa using hl
  have hil : McCommunicate T i l := heq.trans (heq.symm hi) hl''
  obtain ⟨a, ha⟩ := hil.2
  have hlrec : McRecurrent T l := by
    rw [(mc_recurrence_criterion hT l).1]
    refine top_unique ?_
    calc ∞ = mcPow T a l i * ∑' n, mcPow T n i l := by rw [hl', ENNReal.mul_top ha.ne']
      _ = ∑' n, mcPow T a l i * mcPow T n i l := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' n, mcPow T (a + n) l l := tsum_le_tsum fun n => mul_le_mcPow_add T a n l i l
      _ ≤ ∑' m, mcPow T m l l :=
          tsum_comp_le_tsum_of_injective (add_right_injective a) (fun m => mcPow T m l l)
  exact McCommunicate.recurrent hT (heq.symm hil) hlrec

/-- **Proposition (Recurrence is a class property).** If `i ↔ j` and `i` is recurrent, then `j`
is recurrent. A class that is not closed is transient. A finite closed class is recurrent. In
particular, each state of a finite irreducible chain is recurrent. -/
@[book "prop:markov-recurrence-class"]
theorem mc_recurrence_class (hT : McTransition T) :
    (∀ i j, McCommunicate T i j → McRecurrent T i → McRecurrent T j) ∧
    (∀ i, (∃ k ∈ mcClass T i, ∃ l ∉ mcClass T i, T k l ≠ 0) →
      ∀ j ∈ mcClass T i, McTransient T j) ∧
    (∀ C, McClosedClass T C → C.Finite → ∀ j ∈ C, McRecurrent T j) ∧
    (Finite S → McIrreducible T → ∀ j, McRecurrent T j) := by
  have heq := mc_communicate_equivalence T
  refine ⟨fun i j hij hi => McCommunicate.recurrent hT hij hi,
    fun i ⟨k, hk, l, hl, hkl⟩ j hj => ?_,
    fun C hC hfin j hj => mc_closed_class_recurrent hT hC hfin hj, fun _ hirr j => ?_⟩
  · have hlk : ¬ McAccessible T l k := by
      intro hlk
      refine hl (heq.trans hk ⟨?_, hlk⟩)
      exact ⟨1, by rw [mcPow_one]; exact pos_iff_ne_zero.2 hkl⟩
    have hk_tr := mcTransient_of_escape hT hkl hlk
    have hjk : McCommunicate T j k := heq.trans (heq.symm hj) hk
    rcases lt_or_eq_of_le (mcReturnProb_le_one hT j) with h | h
    · exact h
    · exact absurd (McCommunicate.recurrent hT hjk h) (ne_of_lt hk_tr)
  · refine mc_closed_class_recurrent hT (C := Set.univ)
      ⟨⟨j, ?_⟩, fun _ _ l hl => absurd (mem_univ l) hl⟩ Set.finite_univ (mem_univ j)
    ext l
    simp only [mem_univ, true_iff]
    exact hirr j l

end RecurrenceClass

section Returns

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Countable S] [DecidableEq S] {P : Measure Ω} {X : ℕ → Ω → S} {T : S → S → ℝ≥0∞}

/-- The mean number of returns: for a chain started at `i`, `𝔼[R_i] = ∑_{n ≥ 1} P^n(i, i)`. -/
theorem McChain.lintegral_returns [IsFiniteMeasure P] {i : S}
    (h : McChain P X (mcDelta i) T) :
    ∫⁻ ω, ∑' n, {ω | X (n + 1) ω = i}.indicator 1 ω ∂P = ∑' n, mcPow T (n + 1) i i := by
  rw [lintegral_tsum fun n => (measurable_one.indicator
    (measurableSet_eq h.measurable (n + 1) i)).aemeasurable]
  refine tsum_congr fun n => ?_
  rw [lintegral_indicator_one (measurableSet_eq h.measurable (n + 1) i), h.law,
    tsum_mcDelta_mul]

end Returns

/-! ## Pólya's theorem -/

section Polya

/-- The square of the central binomial coefficient, from below. -/
theorem mc_centralBinom_sq_lower {n : ℕ} (hn : 1 ≤ n) :
    16 ^ n ≤ 4 * n * n.centralBinom ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    refine Nat.le_of_mul_le_mul_left (c := n + 1) ?_ (by omega)
    have hq : 4 * n * (n + 1) ≤ (2 * n + 1) ^ 2 := by nlinarith
    calc (n + 1) * 16 ^ (n + 1) = 16 * (n + 1) * 16 ^ n := by ring
      _ ≤ 16 * (n + 1) * (4 * n * n.centralBinom ^ 2) := by gcongr
      _ = 16 * n.centralBinom ^ 2 * (4 * n * (n + 1)) := by ring
      _ ≤ 16 * n.centralBinom ^ 2 * (2 * n + 1) ^ 2 := by gcongr
      _ = 4 * (2 * (2 * n + 1) * n.centralBinom) ^ 2 := by ring
      _ = 4 * ((n + 1) * (n + 1).centralBinom) ^ 2 := by rw [h]
      _ = (n + 1) * (4 * (n + 1) * (n + 1).centralBinom ^ 2) := by ring

/-- The square of the central binomial coefficient, from above. -/
theorem mc_centralBinom_sq_upper (n : ℕ) : (2 * n + 1) * n.centralBinom ^ 2 ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    refine Nat.le_of_mul_le_mul_left (c := (n + 1) ^ 2) ?_ (by positivity)
    have hq : (2 * (n + 1) + 1) * (2 * n + 1) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    calc (n + 1) ^ 2 * ((2 * (n + 1) + 1) * (n + 1).centralBinom ^ 2)
        = (2 * (n + 1) + 1) * ((n + 1) * (n + 1).centralBinom) ^ 2 := by ring
      _ = (2 * (n + 1) + 1) * (2 * (2 * n + 1) * n.centralBinom) ^ 2 := by rw [h]
      _ = 4 * ((2 * (n + 1) + 1) * (2 * n + 1)) * ((2 * n + 1) * n.centralBinom ^ 2) := by
        ring
      _ ≤ 4 * (4 * (n + 1) ^ 2) * 16 ^ n := by gcongr
      _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring

/-- **Lemma (The central binomial term).** For `n ≥ 1`, let `a_n = C(2n, n) 4^(-n)`. Then
`1 / (2 √n) ≤ a_n ≤ 1 / √(2n + 1)`.

In Lean: `C(2n, n)` is `n.centralBinom`. -/
@[book "lem:markov-central-binomial"]
theorem mc_central_binomial {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * √(n : ℝ)) ≤ (n.centralBinom : ℝ) / 4 ^ n ∧
      (n.centralBinom : ℝ) / 4 ^ n ≤ 1 / √(2 * n + 1) := by
  have hc : ((16 ^ n : ℕ) : ℝ) ≤ ((4 * n * n.centralBinom ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast mc_centralBinom_sq_lower hn
  have hc' : (((2 * n + 1) * n.centralBinom ^ 2 : ℕ) : ℝ) ≤ ((16 ^ n : ℕ) : ℝ) := by
    exact_mod_cast mc_centralBinom_sq_upper n
  push_cast at hc hc'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h16 : ((4 : ℝ) ^ n) ^ 2 = 16 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have ha : 0 ≤ (n.centralBinom : ℝ) / 4 ^ n := by positivity
  constructor
  · rw [← pow_le_pow_iff_left₀ (by positivity) ha two_ne_zero, div_pow, div_pow, mul_pow,
      Real.sq_sqrt hn'.le, h16, one_pow, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul]
    nlinarith
  · rw [← pow_le_pow_iff_left₀ ha (by positivity) two_ne_zero, div_pow, div_pow,
      Real.sq_sqrt (by positivity), h16, one_pow, div_le_div_iff₀ (by positivity)
      (by positivity), one_mul]
    nlinarith

/-- The simple random walk on `ℤ`: a step `+1` or `-1`, each with probability `1/2`. -/
noncomputable def mcWalkZ (a b : ℤ) : ℝ≥0∞ :=
  if b = a + 1 ∨ b = a - 1 then 2⁻¹ else 0

/-- The simple random walk on `ℤ²`: a step to one of the 4 neighbours, each with probability
`1/4`. -/
noncomputable def mcWalkZ2 (a b : ℤ × ℤ) : ℝ≥0∞ :=
  if (b.1 = a.1 + 1 ∨ b.1 = a.1 - 1) ∧ b.2 = a.2 ∨ b.1 = a.1 ∧ (b.2 = a.2 + 1 ∨ b.2 = a.2 - 1)
  then 4⁻¹ else 0

theorem mcWalkZ_of {a b : ℤ} (h : b = a + 1 ∨ b = a - 1) : mcWalkZ a b = 2⁻¹ := by
  rw [mcWalkZ]; simp only [h, ↓reduceIte]

theorem mcWalkZ_of_not {a b : ℤ} (h : ¬ (b = a + 1 ∨ b = a - 1)) : mcWalkZ a b = 0 := by
  rw [mcWalkZ]; simp only [h, ↓reduceIte]

theorem mcWalkZ2_of {a b : ℤ × ℤ}
    (h : (b.1 = a.1 + 1 ∨ b.1 = a.1 - 1) ∧ b.2 = a.2 ∨
      b.1 = a.1 ∧ (b.2 = a.2 + 1 ∨ b.2 = a.2 - 1)) :
    mcWalkZ2 a b = 4⁻¹ := by
  rw [mcWalkZ2]; simp only [h, ↓reduceIte]

theorem mcWalkZ2_of_not {a b : ℤ × ℤ}
    (h : ¬ ((b.1 = a.1 + 1 ∨ b.1 = a.1 - 1) ∧ b.2 = a.2 ∨
      b.1 = a.1 ∧ (b.2 = a.2 + 1 ∨ b.2 = a.2 - 1))) :
    mcWalkZ2 a b = 0 := by
  rw [mcWalkZ2]; simp only [h, ↓reduceIte]

theorem mcWalkZ2_right (a b : ℤ) : mcWalkZ2 (a, b) (a + 1, b) = 4⁻¹ :=
  mcWalkZ2_of (by dsimp only; omega)

theorem mcWalkZ2_left (a b : ℤ) : mcWalkZ2 (a, b) (a - 1, b) = 4⁻¹ :=
  mcWalkZ2_of (by dsimp only; omega)

theorem mcWalkZ2_up (a b : ℤ) : mcWalkZ2 (a, b) (a, b + 1) = 4⁻¹ :=
  mcWalkZ2_of (by dsimp only; omega)

theorem mcWalkZ2_down (a b : ℤ) : mcWalkZ2 (a, b) (a, b - 1) = 4⁻¹ :=
  mcWalkZ2_of (by dsimp only; omega)

theorem mcWalkZ2_from_left (a b : ℤ) : mcWalkZ2 (a - 1, b) (a, b) = 4⁻¹ :=
  mcWalkZ2_of (by dsimp only; omega)

theorem mcWalkZ2_from_right (a b : ℤ) : mcWalkZ2 (a + 1, b) (a, b) = 4⁻¹ :=
  mcWalkZ2_of (by dsimp only; omega)

theorem mcWalkZ2_from_down (a b : ℤ) : mcWalkZ2 (a, b - 1) (a, b) = 4⁻¹ :=
  mcWalkZ2_of (by dsimp only; omega)

theorem mcWalkZ2_from_up (a b : ℤ) : mcWalkZ2 (a, b + 1) (a, b) = 4⁻¹ :=
  mcWalkZ2_of (by dsimp only; omega)

theorem mcWalkZ_transition : McTransition mcWalkZ := by
  intro a
  rw [tsum_eq_sum (s := {a + 1, a - 1}) fun b hb => mcWalkZ_of_not (by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb; omega),
    Finset.sum_pair (by omega), mcWalkZ_of (by omega), mcWalkZ_of (by omega)]
  exact ENNReal.inv_two_add_inv_two

theorem mcWalkZ2_transition : McTransition mcWalkZ2 := by
  rintro ⟨a, b⟩
  rw [tsum_eq_sum (s := {(a + 1, b), (a - 1, b), (a, b + 1), (a, b - 1)}) (by
    rintro ⟨x, y⟩ hr
    apply mcWalkZ2_of_not
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hr
    dsimp only
    omega)]
  have n1 : (a + 1, b) ∉ ({(a - 1, b), (a, b + 1), (a, b - 1)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have n2 : (a - 1, b) ∉ ({(a, b + 1), (a, b - 1)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have n3 : (a, b + 1) ≠ (a, b - 1) := by
    simp only [ne_eq, Prod.mk.injEq]
    omega
  rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_pair n3, mcWalkZ2_right,
    mcWalkZ2_left, mcWalkZ2_up, mcWalkZ2_down,
    show (4⁻¹ + (4⁻¹ + (4⁻¹ + 4⁻¹)) : ℝ≥0∞) = 4 * 4⁻¹ by ring]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem tsum_mul_mcWalkZ (f : ℤ → ℝ≥0∞) (u : ℤ) :
    ∑' v, f v * mcWalkZ v u = 2⁻¹ * (f (u - 1) + f (u + 1)) := by
  rw [tsum_eq_sum (s := {u - 1, u + 1}) fun v hv => by
    rw [mcWalkZ_of_not (by simp only [Finset.mem_insert, Finset.mem_singleton] at hv; omega),
      mul_zero],
    Finset.sum_pair (by omega), mcWalkZ_of (by omega), mcWalkZ_of (by omega)]
  ring

theorem tsum_mul_mcWalkZ2 (f : ℤ × ℤ → ℝ≥0∞) (a b : ℤ) :
    ∑' r, f r * mcWalkZ2 r (a, b) =
      4⁻¹ * (f (a - 1, b) + f (a + 1, b) + f (a, b - 1) + f (a, b + 1)) := by
  rw [tsum_eq_sum (s := {(a - 1, b), (a + 1, b), (a, b - 1), (a, b + 1)}) (by
    rintro ⟨x, y⟩ hr
    rw [mcWalkZ2_of_not, mul_zero]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hr
    dsimp only
    omega)]
  have n1 : (a - 1, b) ∉ ({(a + 1, b), (a, b - 1), (a, b + 1)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have n2 : (a + 1, b) ∉ ({(a, b - 1), (a, b + 1)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have n3 : (a, b - 1) ≠ (a, b + 1) := by
    simp only [ne_eq, Prod.mk.injEq]
    omega
  rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_pair n3, mcWalkZ2_from_left,
    mcWalkZ2_from_right, mcWalkZ2_from_down, mcWalkZ2_from_up]
  ring

/-- The number of paths of the walk on `ℤ` with `n` steps from `0` to `u`. -/
def mcWalkCount (n : ℕ) (u : ℤ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), if 2 * (k : ℤ) - n = u then n.choose k else 0

theorem mcWalkCount_eq_range {n M : ℕ} (hM : n + 1 ≤ M) (u : ℤ) :
    mcWalkCount n u = ∑ k ∈ Finset.range M, if 2 * (k : ℤ) - n = u then n.choose k else 0 := by
  refine Finset.sum_subset (Finset.range_mono hM) fun k _ hk' => ?_
  simp only [Finset.mem_range, not_lt] at hk'
  simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]

theorem mcWalkCount_succ (n : ℕ) (u : ℤ) :
    mcWalkCount (n + 1) u = mcWalkCount n (u - 1) + mcWalkCount n (u + 1) := by
  have h1 : mcWalkCount (n + 1) u = ∑ k ∈ Finset.range (n + 1),
      ((if 2 * (k : ℤ) - n = u - 1 then n.choose k else 0) +
        (if 2 * ((k + 1 : ℕ) : ℤ) - n = u + 1 then n.choose (k + 1) else 0)) +
      (if 2 * ((0 : ℕ) : ℤ) - n = u + 1 then n.choose 0 else 0) := by
    rw [mcWalkCount, Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ']
      split_ifs <;> push_cast at * <;> omega
    · simp only [Nat.choose_zero_right]
      split_ifs <;> push_cast at * <;> omega
  have h2 : mcWalkCount n (u + 1) = ∑ k ∈ Finset.range (n + 1),
        (if 2 * ((k + 1 : ℕ) : ℤ) - n = u + 1 then n.choose (k + 1) else 0) +
      (if 2 * ((0 : ℕ) : ℤ) - n = u + 1 then n.choose 0 else 0) := by
    rw [mcWalkCount_eq_range (M := n + 2) (by omega), Finset.sum_range_succ']
  rw [h1, Finset.sum_add_distrib, add_assoc, ← h2]
  rfl

theorem mcPow_mcWalkZ (n : ℕ) (u : ℤ) : mcPow mcWalkZ n 0 u = mcWalkCount n u / 2 ^ n := by
  induction n generalizing u with
  | zero =>
    by_cases hu : (0 : ℤ) = u
    · subst hu; simp [mcPow_zero, mcWalkCount]
    · simp [mcPow_zero, mcWalkCount, hu]
  | succ n ih =>
    rw [mcPow_succ, tsum_mul_mcWalkZ, ih, ih, mcWalkCount_succ]
    push_cast
    rw [ENNReal.div_add_div_same, div_eq_mul_inv, div_eq_mul_inv, pow_succ,
      ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num))]
    ring

theorem mcWalkCount_two_mul (n : ℕ) : mcWalkCount (2 * n) 0 = n.centralBinom := by
  rw [mcWalkCount, Finset.sum_eq_single n]
  · push_cast
    simp [Nat.centralBinom]
  · intro k _ hk
    simp only [ite_eq_right_iff]
    intro h
    push_cast at h
    omega
  · intro h
    simp only [Finset.mem_range] at h
    omega

theorem mcPow_mcWalkZ_return (n : ℕ) :
    mcPow mcWalkZ (2 * n) 0 0 = n.centralBinom / 4 ^ n := by
  rw [mcPow_mcWalkZ, mcWalkCount_two_mul, pow_mul]
  norm_num

theorem mcPow_mcWalkZ2 (n : ℕ) (a b : ℤ) :
    mcPow mcWalkZ2 n (0, 0) (a, b) = mcPow mcWalkZ n 0 (a + b) * mcPow mcWalkZ n 0 (a - b) := by
  induction n generalizing a b with
  | zero =>
    simp only [mcPow_zero]
    by_cases h : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · have h1 : ((0 : ℤ), (0 : ℤ)) ≠ (a, b) := fun e => h
        ⟨(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
      by_cases h3 : (0 : ℤ) = a + b
      · have h4 : (0 : ℤ) ≠ a - b := fun h4 => h (by omega)
        simp [h1, h4]
      · simp [h1, h3]
  | succ n ih =>
    simp only [mcPow_succ, tsum_mul_mcWalkZ, tsum_mul_mcWalkZ2, ih]
    simp only [show a - 1 + b = a + b - 1 by ring, show a - 1 - b = a - b - 1 by ring,
      show a + 1 + b = a + b + 1 by ring, show a + 1 - b = a - b + 1 by ring,
      show a + (b - 1) = a + b - 1 by ring, show a - (b - 1) = a - b + 1 by ring,
      show a + (b + 1) = a + b + 1 by ring, show a - (b + 1) = a - b - 1 by ring]
    have h4 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      norm_num
    rw [h4]
    ring

theorem mc_inv_le_sq_return {n : ℕ} (hn : 1 ≤ n) :
    (4 * (n : ℝ≥0∞))⁻¹ ≤ mcPow mcWalkZ (2 * n) 0 0 ^ 2 := by
  rw [mcPow_mcWalkZ_return, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← pow_mul,
    show (4 : ℝ≥0∞) ^ (n * 2) = 16 ^ n by rw [mul_comm, pow_mul]; norm_num, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ (by norm_num)))
      (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
  have h : ((16 ^ n : ℕ) : ℝ≥0∞) ≤ ((4 * n * n.centralBinom ^ 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast mc_centralBinom_sq_lower hn
  push_cast at h
  have h0 : (4 * (n : ℝ≥0∞)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast (by omega))
  have ht : (4 * (n : ℝ≥0∞)) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top n)
  calc (4 * (n : ℝ≥0∞))⁻¹ * 16 ^ n ≤ (4 * (n : ℝ≥0∞))⁻¹ * (4 * n * n.centralBinom ^ 2) := by
        gcongr
    _ = (n.centralBinom : ℝ≥0∞) ^ 2 := by rw [ENNReal.inv_mul_cancel_left h0 ht]

theorem mc_tsum_inv_four_mul_eq_top : ∑' n : ℕ, (4 * ((n + 1 : ℕ) : ℝ≥0∞))⁻¹ = ∞ := by
  by_contra h
  have hs := ENNReal.summable_toReal h
  have e : (fun n : ℕ => ((4 * ((n + 1 : ℕ) : ℝ≥0∞))⁻¹).toReal) =
      fun n => 4⁻¹ * ((n + 1 : ℕ) : ℝ)⁻¹ := by
    ext n
    rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      mul_inv]
  rw [e] at hs
  have h2 := (summable_mul_left_iff (by norm_num : (4⁻¹ : ℝ) ≠ 0)).1 hs
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ))⁻¹) 1).1 h2)

theorem mc_tsum_eq_top_of_le (p : ℕ → ℝ≥0∞)
    (hp : ∀ n : ℕ, 1 ≤ n → (4 * (n : ℝ≥0∞))⁻¹ ≤ p (2 * n)) : ∑' m, p m = ∞ := by
  refine top_unique ?_
  calc ∞ = ∑' n : ℕ, (4 * ((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := mc_tsum_inv_four_mul_eq_top.symm
    _ ≤ ∑' n : ℕ, p (2 * (n + 1)) := tsum_le_tsum fun n => hp (n + 1) (by omega)
    _ ≤ ∑' m, p m := tsum_comp_le_tsum_of_injective (f := fun n => 2 * (n + 1))
        (fun a b (h : 2 * (a + 1) = 2 * (b + 1)) => by omega) p

/-- **Theorem (Pólya's theorem).** The simple random walk on `ℤ^d` is recurrent for `d = 1` and
`d = 2`, and transient for `d = 3`.

In Lean: the cases `d = 1` and `d = 2`, for the start `0`; the walk is irreducible, so each state is
recurrent by `mc_recurrence_class`.

Partial: That the walk is transient for `d = 3` is left out. -/
theorem mc_polya_recurrence : McRecurrent mcWalkZ 0 ∧ McRecurrent mcWalkZ2 (0, 0) := by
  have h1 : ∀ n : ℕ, 1 ≤ n → (4 * (n : ℝ≥0∞))⁻¹ ≤ mcPow mcWalkZ (2 * n) 0 0 := by
    intro n hn
    refine (mc_inv_le_sq_return hn).trans ?_
    rw [sq]
    calc mcPow mcWalkZ (2 * n) 0 0 * mcPow mcWalkZ (2 * n) 0 0
        ≤ mcPow mcWalkZ (2 * n) 0 0 * 1 := by
          gcongr; exact (mcWalkZ_transition.mcPow _).le_one 0 0
      _ = mcPow mcWalkZ (2 * n) 0 0 := mul_one _
  refine ⟨(mc_recurrence_criterion mcWalkZ_transition 0).1.2 (mc_tsum_eq_top_of_le _ h1),
    (mc_recurrence_criterion mcWalkZ2_transition (0, 0)).1.2
      (mc_tsum_eq_top_of_le _ fun n hn => ?_)⟩
  rw [mcPow_mcWalkZ2, add_zero, sub_zero, ← sq]
  exact mc_inv_le_sq_return hn

end Polya

/-! ## Stationary distributions -/

section Stationary

variable {S : Type*} {T : S → S → ℝ≥0∞}

/-- The mean return time `𝔼_i[T_i]`. By first step analysis it is `1 + ∑_j P(i, j) 𝔼_j[H_i]`,
where `𝔼_j[H_i]` is the mean hitting time of `{i}`. -/
noncomputable def mcMeanReturn (T : S → S → ℝ≥0∞) (i : S) : ℝ≥0∞ :=
  1 + ∑' j, T i j * mcHitMean T {i} j

/-- **Definition (Stationary distribution).** A law `π` on `S` is a stationary distribution, or
stationary law, of the transition matrix `P` if `∑_{i ∈ S} π(i) P(i, j) = π(j)` for each
`j ∈ S`. In the row form this is `π P = π`. -/
@[book "def:stationary-distribution"]
def McStationary (T : S → S → ℝ≥0∞) (π : S → ℝ≥0∞) : Prop :=
  (∑' i, π i = 1) ∧ ∀ j, ∑' i, π i * T i j = π j

variable [DecidableEq S]

/-- **Definition (Positive and null recurrence).** A recurrent state `i` is positive recurrent
if `𝔼_i[T_i] < ∞`, and null recurrent if `𝔼_i[T_i] = ∞`. -/
@[book "def:positive-recurrent"]
def McPositiveRecurrent (T : S → S → ℝ≥0∞) (i : S) : Prop :=
  McRecurrent T i ∧ mcMeanReturn T i < ∞

/-- A recurrent state `i` is null recurrent if `𝔼_i[T_i] = ∞`. -/
@[book "def:positive-recurrent"]
def McNullRecurrent (T : S → S → ℝ≥0∞) (i : S) : Prop :=
  McRecurrent T i ∧ mcMeanReturn T i = ∞

theorem mcPow_le_mcHitLe (hT : McTransition T) (k : S) (n : ℕ) (i : S) :
    mcPow T n i k ≤ mcHitLe T {k} n i := by
  induction n generalizing i with
  | zero =>
    by_cases hi : i = k
    · rw [hi, mcHitLe_of_mem (mem_singleton k)]
      exact (hT.mcPow 0).le_one k k
    · rw [mcPow_zero, mcHitLe_zero_of_notMem (by simpa using hi)]
      simp [hi]
  | succ n ih =>
    by_cases hi : i = k
    · rw [hi, mcHitLe_of_mem (mem_singleton k)]
      exact (hT.mcPow (n + 1)).le_one k k
    · rw [mcPow_succ', mcHitLe_succ_of_notMem (by simpa using hi)]
      exact tsum_le_tsum fun j => by gcongr; exact ih j

theorem mcAvoid_le_one_sub_mcPow (hT : McTransition T) (k : S) (n : ℕ) (i : S) :
    mcAvoid T {k} n i ≤ 1 - mcPow T n i k := by
  have h := mcHitLe_add_mcAvoid hT {k} n i
  have hfin : mcHitLe T {k} n i ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mcHitLe_le_one hT _ n i)
  have h' : mcAvoid T {k} n i = 1 - mcHitLe T {k} n i :=
    ENNReal.eq_sub_of_add_eq hfin (by rw [add_comm]; exact h)
  rw [h']
  exact tsub_le_tsub_left (mcPow_le_mcHitLe hT k n i) 1

omit [DecidableEq S] in
theorem mcAvoid_add_le (A : Set S) {b : ℕ} {c : ℝ≥0∞} (hc : ∀ j, mcAvoid T A b j ≤ c) (a : ℕ)
    (i : S) : mcAvoid T A (a + b) i ≤ mcAvoid T A a i * c := by
  induction a generalizing i with
  | zero =>
    by_cases hi : i ∈ A
    · rw [mcAvoid_of_mem hi]; exact zero_le
    · rw [zero_add, mcAvoid_zero_of_notMem hi, one_mul]; exact hc i
  | succ a ih =>
    by_cases hi : i ∈ A
    · rw [mcAvoid_of_mem hi]; exact zero_le
    · rw [show a + 1 + b = (a + b) + 1 by omega, mcAvoid_succ_of_notMem hi,
        mcAvoid_succ_of_notMem hi, ← ENNReal.tsum_mul_right]
      exact tsum_le_tsum fun j => by rw [mul_assoc]; gcongr; exact ih j

/-- **Lemma (Hitting times have geometric tails).** Let the chain be irreducible on a finite set
`S`, and let `k` be a state. There are an integer `m ≥ 1` and a number `ε > 0` with
`ℙ_i(H_k > tm) ≤ (1 - ε)^t` for each state `i` and each `t ≥ 0`. In particular,
`𝔼_i[H_k] ≤ m / ε` and `𝔼_k[T_k] < ∞`. -/
@[book "lem:markov-geometric-tail"]
theorem mc_geometric_tail [Finite S] (hT : McTransition T) (hirr : McIrreducible T) (k : S) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ ε : ℝ≥0∞, 0 < ε ∧ ε ≤ 1 ∧
      (∀ i t, mcAvoid T {k} (t * m) i ≤ (1 - ε) ^ t) ∧
      (∀ i, mcHitMean T {k} i ≤ m / ε) ∧ mcMeanReturn T k < ∞ := by
  have := Fintype.ofFinite S
  choose f hf using fun i => (hirr i k).1
  have hne : (Finset.univ : Finset S).Nonempty := ⟨k, Finset.mem_univ k⟩
  set m := max 1 (Finset.univ.sup f) with hm
  set ε := Finset.univ.inf' hne fun i => mcPow T (f i) i k with hε
  have hε0 : 0 < ε := (Finset.lt_inf'_iff hne).2 fun i _ => hf i
  have hεle : ∀ i, ε ≤ mcPow T (f i) i k := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hε1 : ε ≤ 1 := (hεle k).trans ((hT.mcPow _).le_one k k)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hfm : ∀ i, f i ≤ m := fun i =>
    (Finset.le_sup (f := f) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hstep : ∀ j, mcAvoid T {k} m j ≤ 1 - ε := fun j =>
    (mcAvoid_antitone hT {k} j (hfm j)).trans ((mcAvoid_le_one_sub_mcPow hT k (f j) j).trans
      (tsub_le_tsub_left (hεle j) 1))
  have htail : ∀ i t, mcAvoid T {k} (t * m) i ≤ (1 - ε) ^ t := by
    intro i t
    induction t generalizing i with
    | zero => rw [zero_mul, pow_zero]; exact mcAvoid_le_one hT _ 0 i
    | succ t ih =>
      rw [add_mul, one_mul, pow_succ]
      exact (mcAvoid_add_le {k} hstep (t * m) i).trans (by gcongr; exact ih i)
  have hmean : ∀ i, mcHitMean T {k} i ≤ m / ε := by
    intro i
    have hanti := mcAvoid_antitone hT {k} i
    have hblock : ∀ N, ∑ n ∈ Finset.range (N * m), mcAvoid T {k} n i ≤
        ∑ t ∈ Finset.range N, (m : ℝ≥0∞) * (1 - ε) ^ t := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [add_mul, one_mul, Finset.sum_range_add, Finset.sum_range_succ]
        refine add_le_add ih ?_
        calc ∑ r ∈ Finset.range m, mcAvoid T {k} (N * m + r) i
            ≤ ∑ r ∈ Finset.range m, (1 - ε) ^ N :=
              Finset.sum_le_sum fun r _ => (hanti (Nat.le_add_right _ _)).trans (htail i N)
          _ = m * (1 - ε) ^ N := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mcHitMean, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    calc ∑ n ∈ Finset.range N, mcAvoid T {k} n i
        ≤ ∑ n ∈ Finset.range (N * m), mcAvoid T {k} n i :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_mul_of_pos_right N (by omega)))
      _ ≤ ∑ t ∈ Finset.range N, (m : ℝ≥0∞) * (1 - ε) ^ t := hblock N
      _ ≤ ∑' t, (m : ℝ≥0∞) * (1 - ε) ^ t := sum_le_tsum _
      _ = m / ε := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ENNReal.sub_sub_cancel ENNReal.one_ne_top hε1, div_eq_mul_inv]
  refine ⟨m, hm1, ε, hε0, hε1, htail, hmean, ?_⟩
  calc mcMeanReturn T k = 1 + ∑' j, T k j * mcHitMean T {k} j := rfl
    _ ≤ 1 + ∑' j, T k j * (m / ε) := by
        gcongr 1 + ?_
        exact tsum_le_tsum fun j => by gcongr; exact hmean j
    _ = 1 + m / ε := by rw [ENNReal.tsum_mul_right, hT k, one_mul]
    _ < ∞ := ENNReal.add_lt_top.2
        ⟨ENNReal.one_lt_top, ENNReal.div_lt_top (ENNReal.natCast_ne_top m) hε0.ne'⟩

/-- The taboo matrix: the steps of `P` that do not enter the state `k`. -/
def mcTaboo (T : S → S → ℝ≥0∞) (k : S) (i j : S) : ℝ≥0∞ :=
  if j = k then 0 else T i j

theorem mc_tsum_split (k : S) (f : S → ℝ≥0∞) :
    ∑' i, f i = f k + ∑' i, if i = k then 0 else f i := by
  rw [tsum_eq_add_tsum_ite k]
  congr 1
  exact tsum_congr fun i => by by_cases hi : i = k <;> simp [hi]

theorem tsum_mcPow_zero_mul (T : S → S → ℝ≥0∞) (i : S) (f : S → ℝ≥0∞) :
    ∑' l, mcPow T 0 i l * f l = f i := by
  rw [tsum_eq_single i fun l hl => by simp [mcPow_zero, Ne.symm hl]]
  simp [mcPow_zero]

/-- `ℙ_j(H_k > n)` is the row sum of the `n`-th power of the taboo matrix. -/
theorem mcAvoid_eq_taboo (k : S) (n : ℕ) (j : S) :
    mcAvoid T {k} n j = if j = k then 0 else ∑' l, mcPow (mcTaboo T k) n j l := by
  induction n generalizing j with
  | zero =>
    split_ifs with hj
    · rw [hj]; exact mcAvoid_of_mem (mem_singleton k) 0
    · rw [mcAvoid_zero_of_notMem (by simpa using hj)]
      have := tsum_mcPow_zero_mul (mcTaboo T k) j (fun _ => 1)
      simp only [mul_one] at this
      exact this.symm
  | succ n ih =>
    split_ifs with hj
    · rw [hj]; exact mcAvoid_of_mem (mem_singleton k) _
    · rw [mcAvoid_succ_of_notMem (by simpa using hj)]
      simp_rw [mcPow_succ' (mcTaboo T k) n j]
      rw [tsum_comm]
      refine tsum_congr fun l => ?_
      rw [ENNReal.tsum_mul_left, ih l, mcTaboo]
      split_ifs <;> simp

theorem mcPow_taboo_succ_self (k : S) (n : ℕ) (i : S) : mcPow (mcTaboo T k) (n + 1) i k = 0 := by
  rw [mcPow_succ]
  exact tsum_eq_zero_iff.2 fun l => by simp [mcTaboo]

omit [DecidableEq S] in
/-- The mean return time is the sum of the tails `ℙ_k(T_k > n + 1)`. -/
theorem mcMeanReturn_eq_tsum (k : S) :
    mcMeanReturn T k = 1 + ∑' n, ∑' l, T k l * mcAvoid T {k} n l := by
  rw [mcMeanReturn, tsum_comm]
  congr 1
  exact tsum_congr fun l => by rw [mcHitMean, ENNReal.tsum_mul_left]

/-- The stationary law of the existence part: the mean number of visits in one excursion. -/
theorem mc_stationary_of_excursion [Finite S] (hT : McTransition T) (hirr : McIrreducible T)
    (k : S) : McStationary T fun j => (∑' n, mcPow (mcTaboo T k) n k j) * (mcMeanReturn T k)⁻¹ := by
  set Q := mcTaboo T k
  set ν : S → ℝ≥0∞ := fun j => ∑' n, mcPow Q n k j with hν
  obtain ⟨-, -, -, -, -, -, -, hM⟩ := mc_geometric_tail hT hirr k
  have hM1 : 1 ≤ mcMeanReturn T k := le_self_add
  have hstep : ∀ j, j ≠ k → ∑' l, ν l * T l j = ν j := by
    intro j hj
    simp only [hν]
    rw [tsum_eq_zero_add' (f := fun n => mcPow Q n k j) CompleteLattice.summable]
    simp only [mcPow_zero, Ne.symm hj, ↓reduceIte, zero_add, mcPow_succ]
    calc ∑' l, (∑' n, mcPow Q n k l) * T l j = ∑' l, ∑' n, mcPow Q n k l * Q l j :=
          tsum_congr fun l => by rw [← ENNReal.tsum_mul_right]; simp [Q, mcTaboo, hj]
      _ = ∑' n, ∑' l, mcPow Q n k l * Q l j := tsum_comm
  have hmass : ∑' j, ν j = mcMeanReturn T k := by
    simp only [hν]
    rw [tsum_comm, tsum_eq_zero_add' CompleteLattice.summable, mcMeanReturn_eq_tsum]
    congr 1
    · have := tsum_mcPow_zero_mul Q k (fun _ => 1)
      simpa using this
    · refine tsum_congr fun n => ?_
      simp_rw [mcPow_succ' Q n k]
      rw [tsum_comm]
      refine tsum_congr fun l => ?_
      rw [ENNReal.tsum_mul_left, mcAvoid_eq_taboo k n l]
      by_cases hl : l = k <;> simp [Q, mcTaboo, hl]
  have hle : ∑' j, (if j = k then 0 else ν j) ≤ ∑' j, ν j :=
    tsum_le_tsum fun j => by split_ifs <;> simp
  have hR : ∑' j, (if j = k then 0 else ν j) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [hmass]; exact hM.ne) hle
  have hk : ∑' l, ν l * T l k = ν k := by
    have hF : ∑' i, ∑' l, ν l * T l i = ∑' i, ν i := by
      rw [tsum_comm]
      exact tsum_congr fun l => by rw [ENNReal.tsum_mul_left, hT l, mul_one]
    rw [mc_tsum_split k, mc_tsum_split k ν] at hF
    have he : (∑' i, if i = k then 0 else ∑' l, ν l * T l i) =
        ∑' i, if i = k then 0 else ν i := by
      refine tsum_congr fun i => ?_
      by_cases hi : i = k
      · simp [hi]
      · simp [hi, hstep i hi]
    rw [he, add_comm, add_comm (ν k)] at hF
    exact (ENNReal.add_right_inj hR).1 hF
  have hstat : ∀ j, ∑' l, ν l * T l j = ν j := by
    intro j
    by_cases hj : j = k
    · rw [hj]; exact hk
    · exact hstep j hj
  constructor
  · rw [ENNReal.tsum_mul_right, hmass]
    exact ENNReal.mul_inv_cancel (one_pos.trans_le hM1).ne' hM.ne
  · intro j
    change ∑' i, ν i * (mcMeanReturn T k)⁻¹ * T i j = ν j * (mcMeanReturn T k)⁻¹
    rw [← hstat j, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun i => by ring

/-- Kac's formula: a stationary law `π` of a finite irreducible chain has
`π(k) 𝔼_k[T_k] = 1`. -/
theorem McStationary.mul_mcMeanReturn [Finite S] (hT : McTransition T)
    (hirr : McIrreducible T) {π : S → ℝ≥0∞} (hπ : McStationary T π) (k : S) :
    π k * mcMeanReturn T k = 1 := by
  set r : ℕ → ℝ≥0∞ := fun n => ∑' l, T k l * mcAvoid T {k} n l with hr
  set b : ℕ → ℝ≥0∞ := fun n => ∑' j, π j * mcAvoid T {k} n j with hb
  have hU1 : ∀ n, b n = π k * r n + b (n + 1) := by
    intro n
    have e1 : b n = ∑' j, π j * ∑' l, T j l * mcAvoid T {k} n l := by
      calc b n = ∑' l, (∑' j, π j * T j l) * mcAvoid T {k} n l :=
            tsum_congr fun l => by rw [hπ.2 l]
        _ = ∑' l, ∑' j, π j * (T j l * mcAvoid T {k} n l) := tsum_congr fun l => by
            rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun j => mul_assoc _ _ _
        _ = ∑' j, ∑' l, π j * (T j l * mcAvoid T {k} n l) := tsum_comm
        _ = ∑' j, π j * ∑' l, T j l * mcAvoid T {k} n l :=
            tsum_congr fun j => ENNReal.tsum_mul_left
    rw [e1, tsum_eq_add_tsum_ite k]
    congr 1
    refine tsum_congr fun j => ?_
    by_cases hj : j = k
    · simp [hj, mcAvoid_of_mem (mem_singleton k)]
    · simp [hj, mcAvoid_succ_of_notMem (show j ∉ ({k} : Set S) by simpa using hj)]
  have hU2 : 1 = π k + b 0 := by
    rw [← hπ.1, tsum_eq_add_tsum_ite k]
    congr 1
    refine tsum_congr fun j => ?_
    by_cases hj : j = k
    · simp [hj, mcAvoid_of_mem (mem_singleton k)]
    · simp [hj, mcAvoid_zero_of_notMem (show j ∉ ({k} : Set S) by simpa using hj)]
  have hU3 : ∀ N, 1 = π k * (1 + ∑ n ∈ Finset.range N, r n) + b N := by
    intro N
    induction N with
    | zero => simpa using hU2
    | succ N ih =>
      calc 1 = π k * (1 + ∑ n ∈ Finset.range N, r n) + b N := ih
        _ = π k * (1 + ∑ n ∈ Finset.range (N + 1), r n) + b (N + 1) := by
          rw [hU1 N, Finset.sum_range_succ]; ring
  have hM : mcMeanReturn T k = 1 + ∑' n, r n := mcMeanReturn_eq_tsum k
  apply le_antisymm
  · rw [hM, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup, ENNReal.mul_iSup]
    exact iSup_le fun N => (le_self_add).trans (hU3 N).symm.le
  · obtain ⟨m, -, ε, hε0, hε1, htail, -, -⟩ := mc_geometric_tail hT hirr k
    have hbt : ∀ t, b (t * m) ≤ (1 - ε) ^ t := fun t => by
      calc b (t * m) ≤ ∑' j, π j * (1 - ε) ^ t := tsum_le_tsum fun j => by
            gcongr; exact htail j t
        _ = (1 - ε) ^ t := by rw [ENNReal.tsum_mul_right, hπ.1, one_mul]
    have hle : ∀ t, 1 ≤ π k * mcMeanReturn T k + (1 - ε) ^ t := by
      intro t
      calc 1 = π k * (1 + ∑ n ∈ Finset.range (t * m), r n) + b (t * m) := hU3 (t * m)
        _ ≤ π k * mcMeanReturn T k + (1 - ε) ^ t := by
          refine add_le_add ?_ (hbt t)
          gcongr
          rw [hM]
          gcongr 1 + ?_
          exact sum_le_tsum _
    have hlim : Tendsto (fun t : ℕ => π k * mcMeanReturn T k + (1 - ε) ^ t) atTop
        (𝓝 (π k * mcMeanReturn T k + 0)) :=
      tendsto_const_nhds.add (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε0.ne'))
    rw [← add_zero (π k * mcMeanReturn T k)]
    exact ge_of_tendsto' hlim hle

/-- **Theorem (Existence and uniqueness of the stationary law).** An irreducible chain on a
finite set `S` has exactly one stationary distribution `π`. It has `π(k) > 0` for each `k`, and
`π(k) = 1 / 𝔼_k[T_k]`.

In Lean: the set `S` is nonempty. -/
@[book "thm:stationary-exists-unique"]
theorem mc_stationary_exists_unique [Finite S] [Nonempty S] (hT : McTransition T)
    (hirr : McIrreducible T) :
    (∃! π, McStationary T π) ∧
    ∀ π, McStationary T π → ∀ k, 0 < π k ∧ π k = (mcMeanReturn T k)⁻¹ := by
  have hkac : ∀ π, McStationary T π → ∀ k, π k = (mcMeanReturn T k)⁻¹ := fun π hπ k =>
    ENNReal.eq_inv_of_mul_eq_one_left (hπ.mul_mcMeanReturn hT hirr k)
  refine ⟨⟨_, mc_stationary_of_excursion hT hirr (Classical.arbitrary S), fun π hπ => ?_⟩,
    fun π hπ k => ⟨?_, hkac π hπ k⟩⟩
  · funext k
    rw [hkac π hπ k, hkac _ (mc_stationary_of_excursion hT hirr (Classical.arbitrary S)) k]
  · obtain ⟨-, -, -, -, -, -, -, hM⟩ := mc_geometric_tail hT hirr k
    rw [hkac π hπ k]
    exact ENNReal.inv_pos.2 hM.ne

end Stationary

section TotalVariation

variable {S : Type*}

/-- **Definition (Total variation distance).** The total variation distance between two laws
`μ` and `ν` on `S` is `d_TV(μ, ν) = max_{B ⊆ S} |μ(B) - ν(B)|`. For `S` infinite the maximum is a
supremum, but the next proposition shows that it is attained.

In Lean: the laws are real functions on the states, the mass `μ(B)` is the sum
`∑' i, B.indicator μ i`, and the maximum is the supremum over all sets `B` of states. The formula
`mc_tv_formula` shows that the supremum is attained for laws with the total mass 1. -/
@[book "def:total-variation"]
noncomputable def mcTV (μ ν : S → ℝ) : ℝ :=
  ⨆ B : Set S, |∑' i, B.indicator μ i - ∑' i, B.indicator ν i|

/-- The sum over `B` of a summable `d` is at most the sum over the states where `d` is
positive. -/
theorem mc_tsum_indicator_le {d : S → ℝ} (hd : Summable d) (B : Set S) :
    ∑' i, B.indicator d i ≤ ∑' i, {i | 0 < d i}.indicator d i := by
  refine hasSum_le (fun i => ?_) (hd.indicator B).hasSum (hd.indicator _).hasSum
  by_cases hB : i ∈ B <;> by_cases hP : i ∈ {i | 0 < d i} <;>
    simp only [Set.indicator_of_mem, Set.indicator_of_notMem, hB, hP, le_refl,
      not_false_eq_true]
  · exact not_lt.1 hP
  · exact le_of_lt hP

/-- For a summable `d` with sum `0`, the sum over `B` is minus the sum over `Bᶜ`. -/
theorem mc_tsum_indicator_compl {d : S → ℝ} (hd : Summable d) (h0 : ∑' i, d i = 0)
    (B : Set S) : ∑' i, B.indicator d i = - ∑' i, Bᶜ.indicator d i := by
  have h := ((hd.indicator B).hasSum.add (hd.indicator Bᶜ).hasSum)
  simp only [Set.indicator_self_add_compl_apply] at h
  have := h.unique hd.hasSum
  linarith

/-- **Proposition (A formula for the distance).** Let `B* = {i : μ(i) > ν(i)}`. Then
`d_TV(μ, ν) = μ(B*) - ν(B*) = (1/2) ∑_{i ∈ S} |μ(i) - ν(i)|`.

In Lean: `μ` and `ν` are summable real functions on the states with the total mass 1, and the
masses are sums over the indicators. -/
@[book "prop:markov-tv-formula"]
theorem mc_tv_formula (μ ν : S → ℝ) (hμs : Summable μ) (hνs : Summable ν)
    (hμ : ∑' i, μ i = 1) (hν : ∑' i, ν i = 1) :
    mcTV μ ν = ∑' i, {i | ν i < μ i}.indicator μ i - ∑' i, {i | ν i < μ i}.indicator ν i ∧
      mcTV μ ν = 1 / 2 * ∑' i, |μ i - ν i| := by
  set d : S → ℝ := fun i => μ i - ν i with hd_def
  have hds : Summable d := hμs.sub hνs
  have hsub : ∀ B : Set S,
      ∑' i, B.indicator μ i - ∑' i, B.indicator ν i = ∑' i, B.indicator d i := fun B => by
    rw [← (hμs.indicator B).tsum_sub (hνs.indicator B)]
    exact tsum_congr fun i => congrFun (Set.indicator_sub B μ ν).symm i
  have hB : {i | ν i < μ i} = {i | 0 < d i} := by
    ext i
    simp [hd_def, sub_pos]
  have h0 : ∑' i, d i = 0 := by rw [hμs.tsum_sub hνs, hμ, hν, sub_self]
  have hbound : ∀ B : Set S,
      |∑' i, B.indicator μ i - ∑' i, B.indicator ν i| ≤ ∑' i, {i | 0 < d i}.indicator d i :=
    fun B => by
      rw [hsub, abs_le]
      refine ⟨?_, mc_tsum_indicator_le hds B⟩
      rw [mc_tsum_indicator_compl hds h0 B]
      linarith [mc_tsum_indicator_le hds Bᶜ]
  have hmain : mcTV μ ν = ∑' i, {i | 0 < d i}.indicator d i := by
    refine le_antisymm (ciSup_le hbound) ?_
    refine le_trans ?_ (le_ciSup ⟨_, Set.forall_mem_range.2 hbound⟩ {i | 0 < d i})
    rw [hsub]
    exact le_abs_self _
  refine ⟨by rw [hmain, hB, hsub], ?_⟩
  have habs : HasSum (fun i => |d i|)
      (∑' i, {i | 0 < d i}.indicator d i - ∑' i, {i | 0 < d i}ᶜ.indicator d i) := by
    convert (hds.indicator {i | 0 < d i}).hasSum.sub
      (hds.indicator {i | 0 < d i}ᶜ).hasSum using 1
    funext i
    by_cases hP : i ∈ {i | 0 < d i}
    · rw [Set.indicator_of_mem hP, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hP),
        sub_zero]
      exact abs_of_pos hP
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_mem (Set.mem_compl hP), zero_sub]
      exact abs_of_nonpos (not_lt.1 hP)
  rw [habs.tsum_eq, hmain, mc_tsum_indicator_compl hds h0 {i | 0 < d i}]
  ring

/-- The formula on a finite set of states, with finite sums. -/
theorem mc_tv_formula_fintype [Fintype S] (μ ν : S → ℝ) (hμ : ∑ i, μ i = 1)
    (hν : ∑ i, ν i = 1) : mcTV μ ν = 1 / 2 * ∑ i, |μ i - ν i| := by
  rw [(mc_tv_formula μ ν (.of_finite) (.of_finite) (by rwa [tsum_fintype])
    (by rwa [tsum_fintype])).2, tsum_fintype]

variable [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]

/-- **Definition (Coupling).** A coupling of two laws `μ` and `ν` on `S` is a pair `(X, Y)` of
random variables on one probability space, with `X ∼ μ` and `Y ∼ ν`.

In Lean: `P` is a probability measure on `Ω`, and the laws are real functions on a countable set
of states. -/
@[book "def:coupling"]
structure McCoupling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → S)
    (μ ν : S → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  measurable_fst : Measurable X
  measurable_snd : Measurable Y
  law_fst : ∀ i, P.real (X ⁻¹' {i}) = μ i
  law_snd : ∀ i, P.real (Y ⁻¹' {i}) = ν i

/-- The mass of a set `B` under the law of a random variable `X`. -/
theorem mc_tsum_indicator_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → S} (hX : Measurable X) {μ : S → ℝ}
    (hlaw : ∀ i, P.real (X ⁻¹' {i}) = μ i) (B : Set S) :
    ∑' i, B.indicator μ i = P.real (X ⁻¹' B) := by
  rw [← tsum_subtype, measureReal_def, ← tsum_measure_preimage_singleton B.to_countable
    (fun y _ => hX (measurableSet_singleton y)),
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  exact tsum_congr fun i => (hlaw i).symm

/-- One half of the coupling inequality: `μ(B) - ν(B) ≤ P(X ≠ Y)`. -/
theorem McCoupling.tsum_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → S}
    {μ ν : S → ℝ} (h : McCoupling P X Y μ ν) (B : Set S) :
    ∑' i, B.indicator μ i - ∑' i, B.indicator ν i ≤ P.real {ω | X ω ≠ Y ω} := by
  have := h.prob
  rw [mc_tsum_indicator_law h.measurable_fst h.law_fst,
    mc_tsum_indicator_law h.measurable_snd h.law_snd]
  have hsub : X ⁻¹' B ⊆ {ω | X ω ≠ Y ω} ∪ Y ⁻¹' B := by
    intro ω hω
    by_cases hxy : X ω = Y ω
    · right
      change Y ω ∈ B
      rw [← hxy]
      exact hω
    · left
      exact hxy
  have := (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  linarith

/-- **Lemma (Coupling inequality).** If `(X, Y)` is a coupling of `μ` and `ν`, then
`d_TV(μ, ν) ≤ ℙ(X ≠ Y)`. -/
@[book "lem:coupling-inequality"]
theorem mc_coupling_inequality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → S}
    {μ ν : S → ℝ} (h : McCoupling P X Y μ ν) : mcTV μ ν ≤ P.real {ω | X ω ≠ Y ω} := by
  refine ciSup_le fun B => ?_
  rw [abs_le]
  have h' : McCoupling P Y X ν μ :=
    ⟨h.prob, h.measurable_snd, h.measurable_fst, h.law_snd, h.law_fst⟩
  have h1 := h.tsum_sub_le B
  have h2 := h'.tsum_sub_le B
  have hc : {ω | Y ω ≠ X ω} = {ω | X ω ≠ Y ω} := by
    ext ω
    exact ne_comm
  rw [hc] at h2
  constructor <;> linarith

end TotalVariation

/-! ### Reversible chains -/

section Reversible

variable {S : Type*} {T : S → S → ℝ≥0∞}

/-- The equations of detailed balance `π(i) P(i, j) = π(j) P(j, i)` for all states `i, j`. -/
def McDetailedBalance (T : S → S → ℝ≥0∞) (π : S → ℝ≥0∞) : Prop :=
  ∀ i j, π i * T i j = π j * T j i

/-- **Definition (Reversible chain).** A law `π` satisfies the equations of detailed balance for
`P` if `π(i) P(i, j) = π(j) P(j, i)` for all states `i, j`. A chain is reversible if it has a law
`π` that satisfies the equations of detailed balance.

In Lean: the equations are `McDetailedBalance T π`. -/
@[book "def:reversible-chain"]
def McReversible (T : S → S → ℝ≥0∞) : Prop :=
  ∃ π : S → ℝ≥0∞, (∑' i, π i = 1) ∧ McDetailedBalance T π

/-- Detailed balance moves the weight of a path to the reversed path. -/
theorem McDetailedBalance.weight {π : S → ℝ≥0∞} (hdb : McDetailedBalance T π) :
    ∀ (n : ℕ) (y : Fin (n + 1) → S), π (y 0) * ∏ k : Fin n, T (y k.castSucc) (y k.succ) =
      π (y (Fin.last n)) * ∏ k : Fin n, T (y k.succ) (y k.castSucc) := by
  intro n
  induction n with
  | zero => intro y; simp
  | succ n ih =>
    intro y
    have h := ih (Fin.init y)
    simp only [Fin.init, Fin.castSucc_zero] at h
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.succ_castSucc]
    have key := hdb (y (Fin.last n).castSucc) (y (Fin.last n).succ)
    rw [Fin.succ_last] at key
    calc π (y 0) * ((∏ k : Fin n, T (y k.castSucc.castSucc) (y k.succ.castSucc)) *
          T (y (Fin.last n).castSucc) (y (Fin.last n).succ))
        = (π (y 0) * ∏ k : Fin n, T (y k.castSucc.castSucc) (y k.succ.castSucc)) *
          T (y (Fin.last n).castSucc) (y (Fin.last n).succ) := by ring
      _ = (∏ k : Fin n, T (y k.succ.castSucc) (y k.castSucc.castSucc)) *
          (π (y (Fin.last n).castSucc) * T (y (Fin.last n).castSucc) (y (Fin.last (n + 1)))) := by
        rw [h, Fin.succ_last]; ring
      _ = π (y (Fin.last (n + 1))) * ((∏ k : Fin n, T (y k.succ.castSucc) (y k.castSucc.castSucc)) *
          T (y (Fin.last n).succ) (y (Fin.last n).castSucc)) := by
        rw [key, Fin.succ_last]; ring

/-- The weight of the reversed path, for a law with detailed balance. -/
theorem McDetailedBalance.mcWeight_rev {π : S → ℝ≥0∞} (hdb : McDetailedBalance T π) (n : ℕ)
    (y : Fin (n + 1) → S) : mcWeight π T n (y ∘ Fin.rev) = mcWeight π T n y := by
  rw [mcWeight, mcWeight, hdb.weight n y]
  simp only [Function.comp_apply, Fin.rev_zero, Fin.rev_castSucc, Fin.rev_succ]
  congr 1
  exact Equiv.prod_comp Fin.revPerm (fun k => T (y k.succ) (y k.castSucc))

/-- **Proposition (Detailed balance gives a stationary law).** If `π` satisfies detailed balance
for `P`, then `π` is stationary. Moreover, the chain started from `π` looks the same forward and
backward in time: for each `n`, the path `(X_n, X_{n-1}, ..., X_0)` has the same law as
`(X_0, X_1, ..., X_n)`.

In Lean: the second part says that the reversed path `(X_n, ..., X_0)` is a given path `y` with
the same probability as `(X_0, ..., X_n)`, for a chain `X` with the initial law `π`. -/
@[book "prop:detailed-balance-stationary"]
theorem mc_detailed_balance_stationary {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Countable S] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → S} {π : S → ℝ≥0∞} (hT : McTransition T) (hπ : ∑' i, π i = 1)
    (hdb : McDetailedBalance T π) (hX : McChain P X π T) :
    McStationary T π ∧ ∀ (n : ℕ) (y : Fin (n + 1) → S),
      P {ω | mcPath X n ω ∘ Fin.rev = y} = P {ω | mcPath X n ω = y} := by
  refine ⟨⟨hπ, fun j => ?_⟩, fun n y => ?_⟩
  · calc ∑' i, π i * T i j = ∑' i, π j * T j i := tsum_congr fun i => hdb i j
      _ = π j := by rw [ENNReal.tsum_mul_left, hT j, mul_one]
  · have hset : {ω | mcPath X n ω ∘ Fin.rev = y} = mcPath X n ⁻¹' {y ∘ Fin.rev} := by
      ext ω
      change mcPath X n ω ∘ Fin.rev = y ↔ mcPath X n ω = y ∘ Fin.rev
      constructor
      · rintro rfl
        ext k
        simp
      · intro h
        rw [h]
        ext k
        simp
    have hpath := (mc_path_formula.1 hX).2 n
    rw [hset]
    change P (mcPath X n ⁻¹' {y ∘ Fin.rev}) = P (mcPath X n ⁻¹' {y})
    rw [hpath, hpath, hdb.mcWeight_rev]

end Reversible

/-! ### The gambler's ruin -/

section GamblersRuin

/-- The ruin probability of the gambler's ruin from `i` with the target `N`:
`(ρ^i - ρ^N) / (1 - ρ^N)` with `ρ = q / p` for `p ≠ 1/2`, and `1 - i / N` for `p = 1/2`. -/
noncomputable def mcRuin (p q : ℝ) (N i : ℕ) : ℝ :=
  if p = 1 / 2 then 1 - (i : ℝ) / N else ((q / p) ^ i - (q / p) ^ N) / (1 - (q / p) ^ N)

/-- The mean length of the gambler's ruin from `i` with the target `N`:
`i / (q - p) - N / (q - p) · (1 - ρ^i) / (1 - ρ^N)` for `p ≠ 1/2`, and `i (N - i)` for
`p = 1/2`. -/
noncomputable def mcRuinTime (p q : ℝ) (N i : ℕ) : ℝ :=
  if p = 1 / 2 then (i : ℝ) * (N - i)
  else (i : ℝ) / (q - p) - N / (q - p) * ((1 - (q / p) ^ i) / (1 - (q / p) ^ N))

/-- The formulas of the gambler's ruin satisfy the first step equations: `r_0 = 1`, `r_N = 0`,
`r_i = p r_{i+1} + q r_{i-1}`, and `k_0 = k_N = 0`, `k_i = 1 + p k_{i+1} + q k_{i-1}` for
`0 < i < N`, with `r_i` given by `mcRuin` and `k_i` by `mcRuinTime`.

This is not the statement of `prop:gamblers-ruin`: the chain of the game is not built here, so
the theorem does not show that the formulas are the ruin probability and the mean length of the
game. -/
theorem mc_gamblers_ruin {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) {N : ℕ}
    (hN : 1 ≤ N) :
    (mcRuin p q N 0 = 1 ∧ mcRuin p q N N = 0 ∧ ∀ i, i + 2 ≤ N →
      mcRuin p q N (i + 1) = p * mcRuin p q N (i + 2) + q * mcRuin p q N i) ∧
    (mcRuinTime p q N 0 = 0 ∧ mcRuinTime p q N N = 0 ∧ ∀ i, i + 2 ≤ N →
      mcRuinTime p q N (i + 1) = 1 + p * mcRuinTime p q N (i + 2) + q * mcRuinTime p q N i) := by
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  by_cases h : p = 1 / 2
  · have hq2 : q = 1 / 2 := by linarith
    simp only [mcRuin, mcRuinTime, h, hq2, ↓reduceIte]
    refine ⟨⟨by simp, by rw [div_self hN0, sub_self], fun i _ => ?_⟩,
      ⟨by simp, by simp, fun i _ => ?_⟩⟩
    · push_cast
      ring
    · push_cast
      ring
  · simp only [mcRuin, mcRuinTime, h, ↓reduceIte]
    have hqp : q - p ≠ 0 := fun h' => h (by linarith)
    have hρ0 : 0 ≤ q / p := div_nonneg hq.le hp.le
    have hρ1 : q / p ≠ 1 := fun h' => hqp (by rw [div_eq_one_iff_eq hp.ne'] at h'; linarith)
    have hD : 1 - (q / p) ^ N ≠ 0 := fun h' =>
      hρ1 ((pow_eq_one_iff_of_nonneg (n := N) hρ0 (by omega)).1 (by linarith))
    have hρ : q = q / p * p := (div_mul_cancel₀ q hp.ne').symm
    have hc : 1 / (q - p) * (q - p) = 1 := one_div_mul_cancel hqp
    refine ⟨⟨by rw [pow_zero, div_self hD], by simp, fun i _ => ?_⟩,
      ⟨by simp, by rw [div_self hD, mul_one, sub_self], fun i _ => ?_⟩⟩
    · linear_combination (((q / p) ^ N - (q / p) ^ (i + 1)) * hpq +
        ((q / p) ^ (i + 1) - (q / p) ^ i) * hρ) / (1 - (q / p) ^ N)
    · push_cast
      linear_combination hc + (N / (q - p) / (1 - (q / p) ^ N) - 1 / (q - p) -
        1 / (q - p) * i - N / (q - p) / (1 - (q / p) ^ N) * (q / p) ^ (i + 1)) * hpq +
        (N / (q - p) / (1 - (q / p) ^ N) * (q / p) ^ (i + 1) -
        N / (q - p) / (1 - (q / p) ^ N) * (q / p) ^ i) * hρ

end GamblersRuin

/-! ### Algorithms -/

section Algorithms

/-- Step 3 of the simulation: the first state `j` with `u < P(i, 0) + P(i, 1) + ... + P(i, j)`.
If there is none, the state stays at `i`. -/
def mcSimStep {m : ℕ} (P : Fin m → Fin m → ℚ) (i : Fin m) (u : ℚ) : Fin m :=
  ((List.finRange m).find? fun j => decide (u < ∑ l ∈ Finset.univ.filter (· ≤ j), P i l)).getD i

/-- **Algorithm (Simulate a Markov chain).** Input: a transition matrix `P` on the states
`0, 1, ..., m - 1`, a start state `x_0`, the count `n` of steps. Output: a path
`x_0, x_1, ..., x_n`. For `t = 1, ..., n`, let `i = x_{t-1}`, draw `U` uniform on `[0, 1)`, and
let `x_t` be the first state `j` with `U < P(i, 0) + P(i, 1) + ... + P(i, j)`.

In Lean: the matrix has rational entries, and the uniform draws are given as the sequence `U`,
with `U t` used at the step `t`. -/
@[book "alg:markov-simulate"]
def mcSimulate {m : ℕ} (P : Fin m → Fin m → ℚ) (x₀ : Fin m) (U : ℕ → ℚ) (n : ℕ) :
    List (Fin m) :=
  (List.range n).scanl (fun x t => mcSimStep P x (U (t + 1))) x₀

theorem mcSimulate_length {m : ℕ} (P : Fin m → Fin m → ℚ) (x₀ : Fin m) (U : ℕ → ℚ) (n : ℕ) :
    (mcSimulate P x₀ U n).length = n + 1 := by
  simp [mcSimulate]

/-- One step `μ' = μ P` of the power iteration. -/
def mcPowerStep {m : ℕ} (P : Fin m → Fin m → ℚ) (μ : Fin m → ℚ) : Fin m → ℚ :=
  fun j => ∑ i, μ i * P i j

/-- The loop of the power iteration, with at most `fuel` steps. -/
def mcPowerLoop {m : ℕ} (P : Fin m → Fin m → ℚ) (δ : ℚ) : ℕ → (Fin m → ℚ) → Fin m → ℚ
  | 0, μ => μ
  | fuel + 1, μ =>
    if 1 / 2 * ∑ j, |mcPowerStep P μ j - μ j| < δ then mcPowerStep P μ
    else mcPowerLoop P δ fuel (mcPowerStep P μ)

/-- **Algorithm (Power iteration).** Input: a transition matrix `P` on the states
`0, ..., m - 1`, a tolerance `δ > 0`, a largest number of steps. Output: an approximation of the
stationary law. Start from the uniform law `μ(i) = 1/m`, compute `μ' = μ P`, return `μ'` if
`(1/2) ∑_j |μ'(j) - μ(j)| < δ`, and else repeat with `μ = μ'`.

In Lean: the matrix has rational entries, and `N` is the largest number of steps. -/
@[book "alg:power-iteration"]
def mcPowerIteration {m : ℕ} (P : Fin m → Fin m → ℚ) (δ : ℚ) (N : ℕ) : Fin m → ℚ :=
  mcPowerLoop P δ N fun _ => 1 / m

/-- A stationary law is a fixed point of the power iteration. -/
theorem mcPowerLoop_stationary {m : ℕ} (P : Fin m → Fin m → ℚ) (δ : ℚ) (μ : Fin m → ℚ)
    (hμ : mcPowerStep P μ = μ) (N : ℕ) : mcPowerLoop P δ N μ = μ := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [mcPowerLoop, hμ, ih, ite_self]

end Algorithms

/-! ### The convergence theorem -/

section Convergence

variable {S : Type*} [DecidableEq S] {T : S → S → ℝ≥0∞}

/-- A stationary law stays the same after `n` steps: `π P^n = π`. -/
theorem McStationary.tsum_mcPow {π : S → ℝ≥0∞} (hπ : McStationary T π) (n : ℕ) (j : S) :
    ∑' i, π i * mcPow T n i j = π j := by
  induction n generalizing j with
  | zero =>
    simp only [mcPow_zero, mul_ite, mul_one, mul_zero]
    exact tsum_ite_eq j π
  | succ n ih =>
    simp only [mcPow_succ, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    simp only [← mul_assoc, ENNReal.tsum_mul_right, ih]
    exact hπ.2 j

theorem mcPow_ne_top (hT : McTransition T) (n : ℕ) (i j : S) : mcPow T n i j ≠ ∞ :=
  ((hT.mcPow n).le_one i j).trans_lt ENNReal.one_lt_top |>.ne

/-- The real contraction of a step of the chain: for a vector `d` with the total sum 0 and a
matrix `K` with rows of sum 1 and all entries at least `δ`,
`∑_j |∑_i d(i) K(i, j)| ≤ (1 - |S| δ) ∑_i |d(i)|`. -/
theorem mc_contraction {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (δ : ℝ) (hK : ∀ i j, δ ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j = 1) (d : ι → ℝ) (hd : ∑ i, d i = 0) :
    ∑ j, |∑ i, d i * K i j| ≤ (1 - Fintype.card ι * δ) * ∑ i, |d i| := by
  have h1 : ∀ j, ∑ i, d i * K i j = ∑ i, d i * (K i j - δ) := fun j => by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hd, zero_mul, sub_zero]
  calc ∑ j, |∑ i, d i * K i j| = ∑ j, |∑ i, d i * (K i j - δ)| :=
        Finset.sum_congr rfl fun j _ => by rw [h1 j]
    _ ≤ ∑ j, ∑ i, |d i| * (K i j - δ) := Finset.sum_le_sum fun j _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hK i j))]))
    _ = ∑ i, |d i| * ∑ j, (K i j - δ) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = ∑ i, |d i| * (1 - Fintype.card ι * δ) := by
        simp only [Finset.sum_sub_distrib, hrow, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ = (1 - Fintype.card ι * δ) * ∑ i, |d i| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable [Fintype S]

theorem mc_row_toReal (hT : McTransition T) (n : ℕ) (i : S) :
    ∑ j, (mcPow T n i j).toReal = 1 := by
  have h := hT.mcPow n i
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun j _ => mcPow_ne_top hT n i j), h, ENNReal.toReal_one]

theorem mc_toReal_mcPow_add (hT : McTransition T) (m n : ℕ) (i j : S) :
    (mcPow T (m + n) i j).toReal =
      ∑ k, (mcPow T m i k).toReal * (mcPow T n k j).toReal := by
  rw [mcPow_add, tsum_fintype, ENNReal.toReal_sum (fun k _ =>
    ENNReal.mul_ne_top (mcPow_ne_top hT m i k) (mcPow_ne_top hT n k j))]
  simp only [ENNReal.toReal_mul]

/-- The law `μ P^n` of a finite chain, as real numbers. -/
theorem mc_law_toReal (hT : McTransition T) {μ : S → ℝ≥0∞} (hμ : ∀ i, μ i ≠ ∞) (n : ℕ)
    (j : S) : (∑' i, μ i * mcPow T n i j).toReal =
      ∑ i, (μ i).toReal * (mcPow T n i j).toReal := by
  rw [tsum_fintype, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (hμ i)
    (mcPow_ne_top hT n i j))]
  simp only [ENNReal.toReal_mul]

theorem mc_law_sum (hT : McTransition T) {μ : S → ℝ≥0∞} (hμ : ∑' i, μ i = 1) (n : ℕ) :
    ∑ j, (∑' i, μ i * mcPow T n i j).toReal = 1 := by
  have hμfin : ∀ i, μ i ≠ ∞ := fun i =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum μ i).trans_eq hμ)
  rw [← ENNReal.toReal_sum (fun j _ => by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (hμfin i) (mcPow_ne_top hT n i j))]
  have h : ∑' j, ∑' i, μ i * mcPow T n i j = 1 := by
    rw [tsum_comm]
    simp only [ENNReal.tsum_mul_left, hT.mcPow n _, mul_one, hμ]
  rw [tsum_fintype] at h
  rw [h, ENNReal.toReal_one]

/-- The `ℓ¹` form of the convergence theorem: `∑_j |μ P^n(j) - π(j)| ≤ C α^n`. -/
theorem mc_convergence_l1 (hT : McTransition T) (hirr : McIrreducible T) (hap : McAperiodic T)
    {π : S → ℝ≥0∞} (hπ : McStationary T π) :
    ∃ C α : ℝ, 0 ≤ α ∧ α < 1 ∧ ∀ μ : S → ℝ≥0∞, ∑' i, μ i = 1 → ∀ n,
      ∑ j, |(∑' i, μ i * mcPow T n i j).toReal - (π j).toReal| ≤ C * α ^ n := by
  have hne : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hπ.1
    simp at this
  obtain ⟨n₁, hn₁⟩ := mc_positive_power hirr hap
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = n₁ + 1 := ⟨_, rfl⟩
  have hpos : ∀ i j, 0 < (mcPow T n₀ i j).toReal := fun i j =>
    ENNReal.toReal_pos (hn₁ n₀ (by omega) i j).ne' (mcPow_ne_top hT n₀ i j)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (Finset.univ : Finset (S × S)).inf' Finset.univ_nonempty
      (fun p => (mcPow T n₀ p.1 p.2).toReal) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]
    exact (Finset.lt_inf'_iff _).2 fun p _ => hpos p.1 p.2
  have hδle : ∀ i j, δ ≤ (mcPow T n₀ i j).toReal := fun i j => by
    rw [hδ]
    exact Finset.inf'_le (fun p : S × S => (mcPow T n₀ p.1 p.2).toReal) (Finset.mem_univ (i, j))
  have hcard : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = max (1 - Fintype.card S * δ) (1 / 2) := ⟨_, rfl⟩
  have hβpos : 0 < β := by
    rw [hβ]
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hβ1 : β < 1 := by
    rw [hβ]
    exact max_lt (by linarith [mul_pos hcard hδpos]) (by norm_num)
  have hβle : 1 - Fintype.card S * δ ≤ β := hβ ▸ le_max_left _ _
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = β ^ ((n₀ : ℝ)⁻¹) := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := hα ▸ Real.rpow_nonneg hβpos.le _
  have hαβ : α ^ n₀ = β := by
    rw [hα]
    exact Real.rpow_inv_natCast_pow hβpos.le (by omega)
  have hα1 : α < 1 := by
    rw [hα]
    exact Real.rpow_lt_one hβpos.le hβ1 (inv_pos.2 (by exact_mod_cast (by omega : 0 < n₀)))
  refine ⟨2 * β⁻¹, α, hα0, hα1, fun μ hμ n => ?_⟩
  have hμfin : ∀ i, μ i ≠ ∞ := fun i =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum μ i).trans_eq hμ)
  have hπfin : ∀ i, π i ≠ ∞ := fun i =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum π i).trans_eq hπ.1)
  have hsum1 : ∀ ν : S → ℝ≥0∞, (∀ i, ν i ≠ ∞) → ∑' i, ν i = 1 → ∑ i, (ν i).toReal = 1 :=
    fun ν hν h1 => by
      rw [tsum_fintype] at h1
      rw [← ENNReal.toReal_sum (fun i _ => hν i), h1, ENNReal.toReal_one]
  obtain ⟨e, he⟩ : ∃ e : S → ℝ, ∀ i, e i = (μ i).toReal - (π i).toReal := ⟨_, fun i => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → S → ℝ, ∀ n j, d n j = ∑ i, e i * (mcPow T n i j).toReal :=
    ⟨_, fun n j => rfl⟩
  have hdist : ∀ n j, (∑' i, μ i * mcPow T n i j).toReal - (π j).toReal = d n j := by
    intro n j
    rw [← hπ.tsum_mcPow n j, mc_law_toReal hT hμfin, mc_law_toReal hT hπfin, hd,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [he, sub_mul]
  have hsum_e : ∑ i, e i = 0 := by
    simp only [he, Finset.sum_sub_distrib, hsum1 μ hμfin hμ, hsum1 π hπfin hπ.1, sub_self]
  have hsum_d : ∀ n, ∑ j, d n j = 0 := by
    intro n
    simp only [hd]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, mc_row_toReal hT, mul_one]
    exact hsum_e
  have hstep : ∀ n m j, d (n + m) j = ∑ k, d n k * (mcPow T m k j).toReal := by
    intro n m j
    simp only [hd, mc_toReal_mcPow_add hT, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hE1 : ∀ n, ∑ j, |d (n + 1) j| ≤ ∑ j, |d n j| := by
    intro n
    have := mc_contraction (fun k j => (mcPow T 1 k j).toReal) 0
      (fun _ _ => ENNReal.toReal_nonneg) (mc_row_toReal hT 1) (d n) (hsum_d n)
    simp only [mul_zero, sub_zero, one_mul] at this
    calc ∑ j, |d (n + 1) j| = ∑ j, |∑ k, d n k * (mcPow T 1 k j).toReal| :=
          Finset.sum_congr rfl fun j _ => by rw [hstep]
      _ ≤ ∑ j, |d n j| := this
  have hEn₀ : ∀ n, ∑ j, |d (n + n₀) j| ≤ β * ∑ j, |d n j| := by
    intro n
    have := mc_contraction (fun k j => (mcPow T n₀ k j).toReal) δ hδle
      (mc_row_toReal hT n₀) (d n) (hsum_d n)
    calc ∑ j, |d (n + n₀) j| = ∑ j, |∑ k, d n k * (mcPow T n₀ k j).toReal| :=
          Finset.sum_congr rfl fun j _ => by rw [hstep]
      _ ≤ (1 - Fintype.card S * δ) * ∑ j, |d n j| := this
      _ ≤ β * ∑ j, |d n j| :=
          mul_le_mul_of_nonneg_right hβle (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hEanti : ∀ r, ∑ j, |d r j| ≤ ∑ j, |d 0 j| := by
    intro r
    induction r with
    | zero => exact le_rfl
    | succ r ih => exact (hE1 r).trans ih
  have hEt : ∀ t r, ∑ j, |d (n₀ * t + r) j| ≤ β ^ t * ∑ j, |d 0 j| := by
    intro t r
    induction t with
    | zero => simpa using hEanti r
    | succ t ih =>
      have h' : n₀ * (t + 1) + r = (n₀ * t + r) + n₀ := by ring
      rw [h', pow_succ]
      calc ∑ j, |d (n₀ * t + r + n₀) j| ≤ β * ∑ j, |d (n₀ * t + r) j| := hEn₀ _
        _ ≤ β * (β ^ t * ∑ j, |d 0 j|) := mul_le_mul_of_nonneg_left ih hβpos.le
        _ = β ^ t * β * ∑ j, |d 0 j| := by ring
  have hK0 : ∀ i j, (mcPow T 0 i j).toReal = if i = j then 1 else 0 := fun i j => by
    rw [mcPow_zero]
    split_ifs <;> simp
  have hE0 : ∑ j, |d 0 j| ≤ 2 := by
    have hd0 : ∀ j, d 0 j = e j := fun j => by
      simp [hd, hK0]
    calc ∑ j, |d 0 j| ≤ ∑ j, ((μ j).toReal + (π j).toReal) :=
          Finset.sum_le_sum fun j _ => by
            rw [hd0, he]
            exact abs_sub_le_iff.2 ⟨by linarith [ENNReal.toReal_nonneg (a := π j)],
              by linarith [ENNReal.toReal_nonneg (a := μ j)]⟩
      _ = 2 := by
        rw [Finset.sum_add_distrib, hsum1 μ hμfin hμ, hsum1 π hπfin hπ.1]
        norm_num
  have hn₀pos : 0 < n₀ := by omega
  have hbound := hEt (n / n₀) (n % n₀)
  rw [Nat.div_add_mod] at hbound
  have hle : n ≤ n₀ * (n / n₀ + 1) := (Nat.lt_mul_div_succ n hn₀pos).le
  have h2 : β ^ (n / n₀) ≤ β⁻¹ * α ^ n := by
    calc β ^ (n / n₀) = β⁻¹ * β ^ (n / n₀ + 1) := by
          rw [pow_succ, mul_comm (β ^ (n / n₀)) β, ← mul_assoc, inv_mul_cancel₀ hβpos.ne',
            one_mul]
      _ ≤ β⁻¹ * α ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hβpos.le)
          rw [← hαβ, ← pow_mul]
          exact pow_le_pow_of_le_one hα0 hα1.le hle
  calc ∑ j, |(∑' i, μ i * mcPow T n i j).toReal - (π j).toReal| = ∑ j, |d n j| :=
        Finset.sum_congr rfl fun j _ => by rw [hdist]
    _ ≤ β ^ (n / n₀) * ∑ j, |d 0 j| := hbound
    _ ≤ β ^ (n / n₀) * 2 := mul_le_mul_of_nonneg_left hE0 (pow_nonneg hβpos.le _)
    _ ≤ β⁻¹ * α ^ n * 2 := mul_le_mul_of_nonneg_right h2 (by norm_num)
    _ = 2 * β⁻¹ * α ^ n := by ring

omit [Fintype S] in
/-- The law `μ P^n` of a finite irreducible aperiodic chain tends to the stationary law. -/
theorem mc_law_tendsto [Finite S] (hT : McTransition T) (hirr : McIrreducible T)
    (hap : McAperiodic T) {π : S → ℝ≥0∞} (hπ : McStationary T π) {μ : S → ℝ≥0∞}
    (hμ : ∑' i, μ i = 1) (j : S) :
    Tendsto (fun n => (∑' i, μ i * mcPow T n i j).toReal) atTop (𝓝 (π j).toReal) := by
  have := Fintype.ofFinite S
  obtain ⟨C, α, hα0, hα1, hb⟩ := mc_convergence_l1 hT hirr hap hπ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n => C * α ^ n) (fun n => norm_nonneg _) (fun n => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum
      (f := fun j => |(∑' i, μ i * mcPow T n i j).toReal - (π j).toReal|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ j)).trans (hb μ hμ n)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).const_mul C

omit [Fintype S] in
/-- **Theorem (Convergence theorem).** Let `P` be the transition matrix of an irreducible
aperiodic chain on a finite set `S`, with the stationary law `π`. There are constants `C` and
`α < 1` with `d_TV(μ P^n, π) ≤ C α^n` for each initial law `μ` and each `n ≥ 0`. In particular,
`P^n(i, j) → π(j)` for all states `i` and `j`.

In Lean: the laws `μ P^n` and `π` are compared as real functions on `S`. The proof contracts
the differences by the positive power `P^{n₀}` of `prop:markov-positive-power` instead of a
coupling. -/
@[book "thm:markov-convergence"]
theorem mc_convergence [Finite S] (hT : McTransition T) (hirr : McIrreducible T)
    (hap : McAperiodic T) {π : S → ℝ≥0∞} (hπ : McStationary T π) :
    (∃ C α : ℝ, 0 ≤ α ∧ α < 1 ∧ ∀ μ : S → ℝ≥0∞, ∑' i, μ i = 1 → ∀ n,
      mcTV (fun j => (∑' i, μ i * mcPow T n i j).toReal) (fun j => (π j).toReal) ≤
        C * α ^ n) ∧
    ∀ i j, Tendsto (fun n => mcPow T n i j) atTop (𝓝 (π j)) := by
  have := Fintype.ofFinite S
  have hπfin : ∀ i, π i ≠ ∞ := fun i =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum π i).trans_eq hπ.1)
  refine ⟨?_, fun i j => ?_⟩
  · obtain ⟨C, α, hα0, hα1, hb⟩ := mc_convergence_l1 hT hirr hap hπ
    refine ⟨C / 2, α, hα0, hα1, fun μ hμ n => ?_⟩
    have hπ1 : ∑ i, (π i).toReal = 1 := by
      have h := hπ.1
      rw [tsum_fintype] at h
      rw [← ENNReal.toReal_sum (fun i _ => hπfin i), h, ENNReal.toReal_one]
    rw [mc_tv_formula_fintype _ _ (mc_law_sum hT hμ n) hπ1]
    have := hb μ hμ n
    linarith
  · rw [← ENNReal.tendsto_toReal_iff (fun n => mcPow_ne_top hT n i j) (hπfin j)]
    have h1 : ∑' k, mcDelta i k = 1 := by
      simpa using tsum_mcDelta_mul i (fun _ => (1 : ℝ≥0∞))
    have := mc_law_tendsto hT hirr hap hπ h1 j
    simpa only [tsum_mcDelta_mul] using this

/-- **Theorem (Ergodic theorem for Markov chains).** Let `(X_n)` be an irreducible chain on a
finite set `S` with the stationary law `π`, and any initial law. For each function
`f : S → ℝ`, with probability 1, `(1/n) ∑_{t=0}^{n-1} f(X_t) → ∑_{i ∈ S} π(i) f(i)`. In
particular, the fraction of the times `t < n` with `X_t = i` tends to `π(i) = 1 / E_i[T_i]`.

In Lean: a weaker form for an aperiodic chain. The means `∑_i ℙ(X_t = i) f(i)` of `f(X_t)` have
Cesàro averages that tend to `∑_i π(i) f(i)`, and the mean fraction of the times `t < n` with
`X_t = i` tends to `π(i)`. The equation `π(i) = 1 / E_i[T_i]` is `thm:stationary-exists-unique`.

Partial: The convergence with probability `1` of the averages along the path, and the chains with a
period, are left out. -/
theorem mc_ergodic {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    {μ : S → ℝ≥0∞} (hT : McTransition T) (hirr : McIrreducible T) (hap : McAperiodic T)
    {π : S → ℝ≥0∞} (hπ : McStationary T π) (hX : McChain P X μ T) (f : S → ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ∑ i, P.real {ω | X t ω = i} * f i)
      atTop (𝓝 (∑ i, (π i).toReal * f i)) ∧
    ∀ i, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, P.real {ω | X t ω = i})
      atTop (𝓝 (π i).toReal) := by
  have hμ : ∑' i, μ i = 1 := by
    rw [tsum_fintype]
    simp only [← hX.init]
    change ∑ i, P (X 0 ⁻¹' {i}) = 1
    rw [sum_measure_preimage_singleton Finset.univ
      (fun y _ => hX.measurable 0 (measurableSet_singleton y)), Finset.coe_univ,
      Set.preimage_univ, measure_univ]
  have hconv : ∀ i, Tendsto (fun t => P.real {ω | X t ω = i}) atTop (𝓝 (π i).toReal) := by
    intro i
    have h := mc_law_tendsto hT hirr hap hπ hμ i
    refine h.congr fun t => ?_
    rw [measureReal_def, hX.law t i]
  refine ⟨?_, fun i => (hconv i).cesaro⟩
  have : Tendsto (fun t => ∑ i, P.real {ω | X t ω = i} * f i) atTop
      (𝓝 (∑ i, (π i).toReal * f i)) :=
    tendsto_finsetSum _ fun i _ => (hconv i).mul_const (f i)
  exact this.cesaro

end Convergence

end Math3.P1
