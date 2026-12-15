/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProductMeasure
import Math3.Core

/-!
# P1 Chapter 2: Conditional probability and independence

This module states and proves the results of Chapter 2 of the volume P1. A probability space is
a measurable space `Ω` with a measure `P` such that `IsProbabilityMeasure P`, and probabilities
take values in `ℝ≥0∞`.

* `cpCondProb P A B` is the conditional probability `P(A ∩ B) / P(B)`. It equals the value
  `P[A | B]` of Mathlib's conditioned measure `ProbabilityTheory.cond`, which is a probability
  measure when `P(B) > 0`.
* The multiplication rule, the law of total probability and Bayes's rule are proved with
  `P[|B]`. They need no hypothesis `P(B) > 0`, since Mathlib's conditioned measure is `0` when
  `P(B) = 0`.
* `CpIndependent`, `CpMutuallyIndependent` and `CpPairwiseIndependent` are the independence of
  the book. For measurable events they are Mathlib's `IndepSet` and `iIndepSet`. Two fair coins
  give three events that are pairwise but not mutually independent, and a mutually independent
  family stays so when some events are replaced by their complements.
* `cpCylinder a` is the set of coin sequences `ℕ → Bool` that start with the word `a`. The
  product measure `cpCoinMeasure p` of Bernoulli laws is the only probability measure with the
  cylinder law of the book, and the tosses in it are mutually independent.
* `cpLimsup A` is the limit superior of a sequence of events, the event "`A n` infinitely
  often". It is Mathlib's `Filter.limsup A atTop`, and the two lemmas of Borel and Cantelli
  follow from `measure_limsup_atTop_eq_zero` and `ProbabilityTheory.measure_limsup_eq_one`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open MeasureTheory ProbabilityTheory Filter Set Function unitInterval
open scoped ENNReal NNReal

namespace Math3.P1

section Conditioning

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Conditional probability -/

/-- Let `(Ω, 𝓕, P)` be a probability space and let `B` be an event with `P(B) > 0`. For each
event `A`, the conditional probability of `A` given `B` is `P(A | B) = P(A ∩ B) / P(B)`.

In Lean: the value lies in `ℝ≥0∞`, and the definition makes sense for every `B` (it is `0`
when `P(B) = 0`). -/
@[book "def:conditional-probability"]
noncomputable def cpCondProb (P : Measure Ω) (A B : Set Ω) : ℝ≥0∞ :=
  P (A ∩ B) / P B

/-- For a measurable event `B`, the conditional probability of the book is the value `P[A | B]`
of Mathlib's conditioned measure `ProbabilityTheory.cond P B`. -/
theorem cpCondProb_eq_cond (P : Measure Ω) (A : Set Ω) {B : Set Ω} (hB : MeasurableSet B) :
    cpCondProb P A B = P[A | B] := by
  rw [cpCondProb, cond_apply hB, ENNReal.div_eq_inv_mul, Set.inter_comm]

/-- Let `B` be an event with `P(B) > 0`. The function `Q` on `𝓕` given by `Q(A) = P(A | B)` is a
probability measure on `(Ω, 𝓕)`, and `Q(B) = 1`.

In Lean: `Q` is Mathlib's conditioned measure `P[|B]`, and its value at `A` is `cpCondProb P A B`
for every set `A`. -/
@[book "thm:conditional-is-probability"]
theorem cp_conditional_isProbability (P : Measure Ω) [IsProbabilityMeasure P] {B : Set Ω}
    (hB : MeasurableSet B) (hPB : 0 < P B) :
    IsProbabilityMeasure P[|B] ∧ (∀ A, P[|B] A = cpCondProb P A B) ∧ P[|B] B = 1 :=
  ⟨cond_isProbabilityMeasure hPB.ne', fun A => (cpCondProb_eq_cond P A hB).symm,
    cond_apply_self hPB.ne' (measure_ne_top P B)⟩

/-! ### The multiplication rule, total probability and Bayes's rule -/

/-- Let `A₁, …, Aₙ` be events with `P(A₁ ∩ ⋯ ∩ Aₙ₋₁) > 0`. Then
`P(A₁ ∩ ⋯ ∩ Aₙ) = P(A₁) P(A₂ | A₁) P(A₃ | A₁ ∩ A₂) ⋯ P(Aₙ | A₁ ∩ ⋯ ∩ Aₙ₋₁)`.

In Lean: the events are `A 0, …, A n`, and the factor for `A (k + 1)` is the conditional
probability given `A 0 ∩ ⋯ ∩ A k`. The hypothesis of positive probability is not needed, since
`P[|B]` is the zero measure when `P(B) = 0`. -/
@[book "prop:cp-multiplication-rule"]
theorem cp_multiplication_rule (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    P (⋂ i ∈ Finset.range (n + 1), A i) =
      P (A 0) * ∏ k ∈ Finset.range n, P[A (k + 1) | ⋂ i ∈ Finset.range (k + 1), A i] := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hS : MeasurableSet (⋂ i ∈ Finset.range (n + 1), A i) :=
      Finset.measurableSet_biInter _ fun i _ => hA i
    rw [Finset.range_add_one (n := n + 1), Finset.set_biInter_insert, Set.inter_comm,
      ← cond_mul_eq_inter hS (A (n + 1)) P, ih, Finset.prod_range_succ]
    ring

/-- Let `B₁, B₂, …` be a finite or countable partition of `Ω` into events with `P(Bᵢ) > 0` for
each `i`. Then for every event `A`, `P(A) = ∑ᵢ P(A | Bᵢ) P(Bᵢ)`.

In Lean: the partition is a family `B : ι → Set Ω` over a countable type, of pairwise disjoint
measurable sets with union `Ω`. The hypothesis `P(Bᵢ) > 0` is not needed. -/
@[book "thm:total-probability"]
theorem cp_total_probability (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*} [Countable ι]
    {B : ι → Set Ω} (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Disjoint on B))
    (hcover : ⋃ i, B i = univ) {A : Set Ω} (hA : MeasurableSet A) :
    P A = ∑' i, P[A | B i] * P (B i) := by
  simp_rw [cond_mul_eq_inter (hB _) A P]
  rw [← measure_iUnion (fun i j hij => (hdisj hij).mono inter_subset_left inter_subset_left)
    fun i => (hB i).inter hA, ← Set.iUnion_inter, hcover, Set.univ_inter]

/-- Let `B₁, B₂, …` be a finite or countable partition of `Ω` into events of positive
probability, and let `A` be an event with `P(A) > 0`. Then for each `j`,
`P(Bⱼ | A) = P(A | Bⱼ) P(Bⱼ) / ∑ᵢ P(A | Bᵢ) P(Bᵢ)`.

In Lean: the partition is as in `cp_total_probability`. The hypotheses of positive probability
are not needed: when `P(A) = 0`, both sides are `0`. -/
@[book "thm:bayes"]
theorem cp_bayes (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*} [Countable ι]
    {B : ι → Set Ω} (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Disjoint on B))
    (hcover : ⋃ i, B i = univ) {A : Set Ω} (hA : MeasurableSet A) (j : ι) :
    P[B j | A] = P[A | B j] * P (B j) / ∑' i, P[A | B i] * P (B i) := by
  rw [← cp_total_probability P hB hdisj hcover hA, cond_mul_eq_inter (hB j), cond_apply hA,
    ENNReal.div_eq_inv_mul, Set.inter_comm]

/-! ### Independent events -/

/-- Two events `A` and `B` of a probability space are independent when
`P(A ∩ B) = P(A) P(B)`. -/
@[book "def:independent-events-general"]
def CpIndependent (P : Measure Ω) (A B : Set Ω) : Prop :=
  P (A ∩ B) = P A * P B

/-- For measurable events, independence is Mathlib's `ProbabilityTheory.IndepSet`. -/
theorem cpIndependent_iff_indepSet (P : Measure Ω) [IsProbabilityMeasure P] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : CpIndependent P A B ↔ IndepSet A B P :=
  (indepSet_iff_measure_inter_eq_mul hA hB P).symm

/-- A family `(Aᵢ)_{i ∈ I}` of events is mutually independent when for every finite nonempty set
`J ⊆ I` of indices, `P(⋂_{j ∈ J} Aⱼ) = ∏_{j ∈ J} P(Aⱼ)`. -/
@[book "def:mutually-independent"]
def CpMutuallyIndependent {ι : Type*} (P : Measure Ω) (A : ι → Set Ω) : Prop :=
  ∀ J : Finset ι, J.Nonempty → P (⋂ j ∈ J, A j) = ∏ j ∈ J, P (A j)

/-- The family `(Aᵢ)_{i ∈ I}` is pairwise independent when `Aᵢ` and `Aⱼ` are independent for all
`i ≠ j` in `I`. -/
@[book "def:mutually-independent"]
def CpPairwiseIndependent {ι : Type*} (P : Measure Ω) (A : ι → Set Ω) : Prop :=
  Pairwise fun i j => CpIndependent P (A i) (A j)

/-- For measurable events, mutual independence is Mathlib's `ProbabilityTheory.iIndepSet`. -/
theorem cpMutuallyIndependent_iff_iIndepSet {ι : Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    CpMutuallyIndependent P A ↔ iIndepSet A P := by
  rw [iIndepSet_iff_meas_biInter hA]
  constructor
  · intro h J
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · simp
    · exact h J hJ
  · intro h J _
    exact h J

end Conditioning

section TwoCoins

/-! ### Pairwise is not enough -/

/-- Two fair coins: the four outcomes `(x, y) : Bool × Bool` have probability `1/4` each. -/
noncomputable def cpTwoCoins : Measure (Bool × Bool) :=
  Measure.uniformOfFinset Finset.univ

theorem cpTwoCoins_apply (S : Set (Bool × Bool)) :
    cpTwoCoins S = ∑ ω, S.indicator (fun _ => (4 : ℝ≥0∞)⁻¹) ω := by
  rw [← Measure.tsum_indicator_apply_singleton _ S (Set.toFinite S).measurableSet, tsum_fintype]
  congr 1
  ext ω
  simp only [Set.indicator, cpTwoCoins, Measure.uniformOfFinset_apply_singleton_of_mem
    (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
  norm_num

theorem cp_inv_two_mul_inv_two : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
  norm_num

theorem cp_two_mul_inv_four : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
  rw [← cp_inv_two_mul_inv_two, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

instance : IsProbabilityMeasure cpTwoCoins := by
  constructor
  rw [cpTwoCoins_apply]
  simp only [mem_univ, indicator_of_mem, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Nat.reduceMul, nsmul_eq_mul, Nat.cast_ofNat]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- The events "the first coin shows a head", "the second coin shows a head" and "the two coins
agree". -/
def cpTwoCoinEvents : Fin 3 → Set (Bool × Bool) :=
  ![{ω | ω.1 = true}, {ω | ω.2 = true}, {ω | ω.1 = ω.2}]

/-- There are three events that are pairwise independent but not mutually independent.

In Lean: the space is `Bool × Bool` with the uniform measure `cpTwoCoins`, and the events are
`cpTwoCoinEvents`. -/
@[book "prop:pairwise-not-mutual"]
theorem cp_pairwise_not_mutual :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (A : Fin 3 → Set Ω),
      IsProbabilityMeasure P ∧ (∀ i, MeasurableSet (A i)) ∧ CpPairwiseIndependent P A ∧
        ¬ CpMutuallyIndependent P A := by
  refine ⟨Bool × Bool, inferInstance, cpTwoCoins, cpTwoCoinEvents, inferInstance,
    fun _ => (Set.toFinite _).measurableSet, ?_, ?_⟩
  · intro i j hij
    unfold CpIndependent
    simp only [cpTwoCoins_apply, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [cpTwoCoinEvents, Set.indicator, ← two_mul, cp_two_mul_inv_four,
        cp_inv_two_mul_inv_two]
  · intro h
    have h3 := h Finset.univ Finset.univ_nonempty
    simp only [cpTwoCoins_apply, Fintype.sum_prod_type, Fin.prod_univ_three] at h3
    simp only [Fintype.univ_bool, indicator, Finset.mem_univ, cpTwoCoinEvents, iInter_true,
      mem_iInter, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero, mem_ofPred_eq,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, forall_const, Finset.mem_singleton,
      Bool.true_eq_false, not_false_eq_true, Finset.sum_insert, true_and, and_self,
      Finset.sum_singleton, Bool.false_eq_true, false_and, and_false, ↓reduceIte, add_zero,
      Finset.sum_ite_eq', Finset.mem_insert, or_false, ← two_mul, cp_two_mul_inv_four, mul_zero,
      Matrix.cons_val_one, Finset.sum_const, Finset.card_insert_of_notMem, Finset.card_singleton,
      mul_one, nsmul_eq_mul, Nat.cast_ofNat, cp_inv_two_mul_inv_two, Matrix.cons_val,
      zero_add] at h3
    have := congrArg ENNReal.toReal h3
    simp at this

end TwoCoins

section Complements

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Let `(Aᵢ)_{i ∈ I}` be a mutually independent family. For each `i`, let `Eᵢ` be `Aᵢ` or `Aᵢᶜ`.
Then `(Eᵢ)_{i ∈ I}` is mutually independent. -/
@[book "prop:cp-independent-complements"]
theorem cp_independent_complements (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*}
    {A E : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (h : CpMutuallyIndependent P A)
    (hE : ∀ i, E i = A i ∨ E i = (A i)ᶜ) : CpMutuallyIndependent P E := by
  have hEm : ∀ i, MeasurableSet (E i) := fun i => by
    rcases hE i with h | h <;> rw [h]
    exacts [hA i, (hA i).compl]
  rw [cpMutuallyIndependent_iff_iIndepSet P hA, iIndepSet_iff_iIndep] at h
  rw [cpMutuallyIndependent_iff_iIndepSet P hEm, iIndepSet_iff_iIndep]
  refine iIndep_of_iIndep_of_le h fun i => MeasurableSpace.generateFrom_le ?_
  intro s hs
  rw [Set.mem_singleton_iff] at hs
  subst hs
  rcases hE i with h | h <;> rw [h]
  · exact MeasurableSpace.measurableSet_generateFrom rfl
  · exact (MeasurableSpace.measurableSet_generateFrom rfl).compl

end Complements

section CoinTossing

/-! ### Infinite coin tossing -/

/-- The cylinder `[a₀ … aₙ₋₁]`: the coin sequences `ω : ℕ → Bool` that start with the word
`a`, that is `ω i = a i` for each `i < n`. -/
def cpCylinder {n : ℕ} (a : Fin n → Bool) : Set (ℕ → Bool) :=
  {ω | ∀ i : Fin n, ω i = a i}

/-- The number of heads (letters `true`) in the word `a`. -/
def cpHeads {n : ℕ} (a : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => a i = true).card

/-- The cylinder law of the book: each word `a` of length `n` with `k` heads has
`P([a]) = p ^ k (1 - p) ^ (n - k)`. -/
def CpCylinderLaw (p : I) (P : Measure (ℕ → Bool)) : Prop :=
  ∀ (n : ℕ) (a : Fin n → Bool),
    P (cpCylinder a) = ENNReal.ofReal p ^ cpHeads a * ENNReal.ofReal (1 - p) ^ (n - cpHeads a)

/-- The model of infinite coin tossing: the product of copies of the Bernoulli law
`bernoulliMeasure true false p` on `Bool`, which gives mass `p` to `true` (a head). -/
noncomputable def cpCoinMeasure (p : I) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ => bernoulliMeasure true false p

instance (p : I) : IsProbabilityMeasure (cpCoinMeasure p) := by
  unfold cpCoinMeasure
  infer_instance

theorem cp_bernoulli_true (p : I) :
    bernoulliMeasure true false p {true} = ENNReal.ofReal p := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl (by simp)]
  exact (ENNReal.ofReal_eq_coe_nnreal p.2.1).symm

theorem cp_bernoulli_false (p : I) :
    bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - p) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp) rfl,
    ← coe_symm_eq]
  exact (ENNReal.ofReal_eq_coe_nnreal (σ p).2.1).symm

theorem cpCylinder_eq_pi {n : ℕ} (a : Fin n → Bool) :
    cpCylinder a = Set.pi (Finset.range n : Set ℕ)
      (fun i => {if h : i < n then a ⟨i, h⟩ else false}) := by
  ext ω
  simp only [cpCylinder, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio,
    Set.mem_singleton_iff]
  constructor
  · intro h i hi
    rw [dite_eq_left hi]
    exact h ⟨i, hi⟩
  · intro h i
    have := h i i.2
    rwa [dite_eq_left i.2] at this

theorem cp_measurableSet_cylinder {n : ℕ} (a : Fin n → Bool) : MeasurableSet (cpCylinder a) := by
  have : cpCylinder a = ⋂ i : Fin n, (fun ω : ℕ → Bool => ω i) ⁻¹' {a i} := by
    ext ω
    simp [cpCylinder]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)

/-- The cylinders form a π-system. -/
theorem cp_isPiSystem_cylinders :
    IsPiSystem {S : Set (ℕ → Bool) | ∃ (n : ℕ) (a : Fin n → Bool), S = cpCylinder a} := by
  rintro S ⟨n, a, rfl⟩ T ⟨m, b, rfl⟩ ⟨x, hxa, hxb⟩
  refine ⟨max n m, fun i => x i, ?_⟩
  ext ω
  simp only [cpCylinder, Set.mem_inter_iff, Set.mem_ofPred_eq] at hxa hxb ⊢
  constructor
  · rintro ⟨ha, hb⟩ i
    rcases lt_max_iff.1 i.2 with hi | hi
    · exact (ha ⟨i, hi⟩).trans (hxa ⟨i, hi⟩).symm
    · exact (hb ⟨i, hi⟩).trans (hxb ⟨i, hi⟩).symm
  · intro h
    exact ⟨fun i => (h ⟨i, lt_max_of_lt_left i.2⟩).trans (hxa i),
      fun i => (h ⟨i, lt_max_of_lt_right i.2⟩).trans (hxb i)⟩

/-- The product σ-algebra on `ℕ → Bool` is the smallest σ-algebra that contains the
cylinders. -/
theorem cp_pi_eq_generateFrom_cylinders :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) =
      MeasurableSpace.generateFrom
        {S : Set (ℕ → Bool) | ∃ (n : ℕ) (a : Fin n → Bool), S = cpCylinder a} := by
  apply le_antisymm
  · refine iSup_le fun i => Measurable.comap_le ?_
    refine @measurable_to_countable' Bool (ℕ → Bool) _ _ (MeasurableSpace.generateFrom _)
      (fun ω => ω i) fun b => ?_
    have : (fun ω : ℕ → Bool => ω i) ⁻¹' {b} =
        ⋃ (v : Fin (i + 1) → Bool) (_ : v (Fin.last i) = b), cpCylinder v := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, cpCylinder,
        Set.mem_ofPred_eq, exists_prop]
      constructor
      · rintro rfl
        exact ⟨fun j => ω j, rfl, fun j => rfl⟩
      · rintro ⟨v, rfl, hv⟩
        exact hv (Fin.last i)
    rw [this]
    exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨i + 1, v, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro S ⟨n, a, rfl⟩
    exact cp_measurableSet_cylinder a

theorem cp_prod_cond {n : ℕ} (a : Fin n → Bool) (x y : ℝ≥0∞) :
    ∏ i, cond (a i) x y = x ^ cpHeads a * y ^ (n - cpHeads a) := by
  simp only [Bool.cond_eq_ite]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => a i = true)
  rw [Finset.card_univ, Fintype.card_fin] at this
  unfold cpHeads
  omega

/-- The product measure has the cylinder law of the book. -/
theorem cpCoinMeasure_cylinderLaw (p : I) : CpCylinderLaw p (cpCoinMeasure p) := by
  intro n a
  rw [cpCylinder_eq_pi, cpCoinMeasure,
    Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _), Finset.prod_range,
    ← cp_prod_cond]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [dite_eq_left i.2]
  cases a i
  · exact cp_bernoulli_false p
  · exact cp_bernoulli_true p

/-- A probability measure with the cylinder law is the product measure. -/
theorem cp_eq_cpCoinMeasure (p : I) (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    (h : CpCylinderLaw p P) : P = cpCoinMeasure p :=
  ext_of_generate_finite _ cp_pi_eq_generateFrom_cylinders cp_isPiSystem_cylinders
    (by
      rintro S ⟨n, a, rfl⟩
      rw [h, cpCoinMeasure_cylinderLaw])
    (by rw [measure_univ, measure_univ])

/-- Let `𝓕` be the smallest σ-algebra on `Ω = {0, 1}^ℕ≥1` that contains all the sets
`[a₁ … aₙ]`. There is exactly one probability measure `P` on `(Ω, 𝓕)` with
`P([a₁ … aₙ]) = p ^ k (1 - p) ^ (n - k)` for every finite word, where `k` is the number of
heads. In this space the events `Hₙ = {ω : ωₙ = 1}`, for `n = 1, 2, …`, are mutually
independent, and `P(Hₙ) = p`.

In Lean: `Ω = ℕ → Bool`, the tosses are numbered from `0`, and a head is `true`. The σ-algebra
is Mathlib's product σ-algebra, which is the one of the book by
`cp_pi_eq_generateFrom_cylinders`. The parameter `p` lies in the unit interval `I = [0, 1]`
(the book takes `0 < p < 1`), and the measure is `cpCoinMeasure p`. -/
@[book "thm:cp-coin-tossing"]
theorem cp_coin_tossing (p : I) :
    (∃! P : Measure (ℕ → Bool), IsProbabilityMeasure P ∧ CpCylinderLaw p P) ∧
      ∀ P : Measure (ℕ → Bool), IsProbabilityMeasure P → CpCylinderLaw p P →
        CpMutuallyIndependent P (fun n => {ω | ω n = true}) ∧
          ∀ n, P {ω | ω n = true} = ENNReal.ofReal p := by
  refine ⟨⟨cpCoinMeasure p, ⟨inferInstance, cpCoinMeasure_cylinderLaw p⟩,
    fun P hP => @cp_eq_cpCoinMeasure p P hP.1 hP.2⟩, ?_⟩
  intro P hP h
  obtain rfl := @cp_eq_cpCoinMeasure p P hP h
  have hH : ∀ n, cpCoinMeasure p {ω | ω n = true} = ENNReal.ofReal p := by
    intro n
    have : {ω : ℕ → Bool | ω n = true} = Set.pi (({n} : Finset ℕ) : Set ℕ) fun _ => {true} := by
      ext ω
      simp
    rw [this, cpCoinMeasure, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
      Finset.prod_singleton, cp_bernoulli_true]
  refine ⟨fun J _ => ?_, hH⟩
  rw [Finset.prod_congr rfl fun j _ => hH j]
  have : ⋂ j ∈ J, {ω : ℕ → Bool | ω j = true} = Set.pi (J : Set ℕ) fun _ => {true} := by
    ext ω
    simp [Set.mem_pi]
  rw [this, cpCoinMeasure, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  exact Finset.prod_congr rfl fun _ _ => cp_bernoulli_true p

end CoinTossing

section BorelCantelli

/-! ### The lemmas of Borel and Cantelli -/

/-- Let `A₁, A₂, …` be events. The limit superior of the events `Aₙ` is
`limsup Aₙ = ⋂_{m ≥ 1} ⋃_{n ≥ m} Aₙ`.

In Lean: the events are numbered from `0`. -/
@[book "def:limsup-events"]
def cpLimsup {Ω : Type*} (A : ℕ → Set Ω) : Set Ω :=
  ⋂ m, ⋃ n ≥ m, A n

/-- The limit superior of the book is Mathlib's `Filter.limsup A atTop`. -/
theorem cpLimsup_eq_limsup {Ω : Type*} (A : ℕ → Set Ω) : cpLimsup A = limsup A atTop := by
  rw [limsup_eq_iInf_iSup_of_nat]
  rfl

/-- An outcome `ω` lies in `limsup Aₙ` exactly when `ω ∈ Aₙ` for infinitely many `n`. So we read
`limsup Aₙ` as "`Aₙ` infinitely often". -/
@[book "prop:cp-limsup-infinitely-often"]
theorem cp_mem_limsup_iff {Ω : Type*} (A : ℕ → Set Ω) (ω : Ω) :
    ω ∈ cpLimsup A ↔ {n | ω ∈ A n}.Infinite := by
  rw [cpLimsup_eq_limsup, mem_limsup_iff_frequently_mem, Nat.frequently_atTop_iff_infinite]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Let `A₁, A₂, …` be events with `∑ P(Aₙ) < ∞`. Then `P(limsup Aₙ) = 0`: with probability 1,
only finitely many of the events `Aₙ` happen. -/
@[book "thm:borel-cantelli-first"]
theorem cp_borel_cantelli_first (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω)
    (hA : ∑' n, P (A n) < ∞) :
    P (cpLimsup A) = 0 ∧ ∀ᵐ ω ∂P, {n | ω ∈ A n}.Finite := by
  have h0 : P (cpLimsup A) = 0 := by
    rw [cpLimsup_eq_limsup]
    exact measure_limsup_atTop_eq_zero hA.ne
  refine ⟨h0, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
  rwa [cp_mem_limsup_iff, Set.not_infinite] at hω

/-- Let `A₁, A₂, …` be mutually independent events with `∑ P(Aₙ) = ∞`. Then `P(limsup Aₙ) = 1`:
with probability 1, infinitely many of the events `Aₙ` happen. -/
@[book "thm:borel-cantelli-second"]
theorem cp_borel_cantelli_second (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω)
    (hA : ∀ n, MeasurableSet (A n)) (hind : CpMutuallyIndependent P A)
    (hsum : ∑' n, P (A n) = ∞) :
    P (cpLimsup A) = 1 ∧ ∀ᵐ ω ∂P, {n | ω ∈ A n}.Infinite := by
  have h1 : P (cpLimsup A) = 1 := by
    rw [cpLimsup_eq_limsup]
    exact measure_limsup_eq_one hA ((cpMutuallyIndependent_iff_iIndepSet P hA).1 hind) hsum
  refine ⟨h1, ?_⟩
  have hm : MeasurableSet (cpLimsup A) :=
    MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hA n
  have hae : ∀ᵐ ω ∂P, ω ∈ cpLimsup A := by
    rw [ae_mem_iff_measure_eq hm.nullMeasurableSet, h1, measure_univ]
  filter_upwards [hae] with ω hω
  exact (cp_mem_limsup_iff A ω).1 hω

end BorelCantelli

end Math3.P1
