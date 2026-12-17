/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.Harmonic.Defs
import Math3.Core

/-!
# D1 Chapter 15: Discrete probability

This module states and proves the results of Chapter 15 of the volume D1.

* A finite probability space is a finite type `Ω` with weights `p : Ω → ℝ` that are at least 0
  and add up to 1. An event is a `Finset Ω`, and its probability is the sum of its weights.
* The rules for events and the union bound, conditional probability, the law of total
  probability and Bayes's rule.
* Independent events, the product of finite spaces, and the independence of the coordinates.
* Random variables, indicators and the expectation, the expectation by values, linearity, and
  the mean of a product of independent variables. The estimate of a probability by simulation as
  a program, with the proof that its mean is the probability.
* The variance and its rules, Markov's and Chebyshev's inequalities.
* The binomial distribution, means from tails, the birthday problem and the coupon collector.
* The probabilistic method: the first moment principle, large cuts, and graphs with no large
  clique and no large independent set.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

noncomputable section

namespace Math3.D1

open Finset

/-! ### Finite probability spaces -/

/-- A finite probability space is a finite nonempty set `Ω` together with a function
`p : Ω → ℝ` such that `p(ω) ≥ 0` for each `ω ∈ Ω` and `∑_{ω ∈ Ω} p(ω) = 1`.

In Lean: `Ω` is a type with `[Fintype Ω]`. It is nonempty because the weights add up to 1, see
`DpSpace.nonempty`. -/
@[book "def:finite-probability-space"]
structure DpSpace (Ω : Type*) [Fintype Ω] where
  /-- The weight `p(ω)` of each outcome. -/
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_eq_one : ∑ ω, p ω = 1

variable {Ω : Type*} [Fintype Ω]

namespace DpSpace

theorem nonempty (P : DpSpace Ω) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := P.sum_eq_one
  simp at this

/-- An event is a subset `A ⊆ Ω`. Its probability is the sum of the weights of its outcomes,
`ℙ(A) = ∑_{ω ∈ A} p(ω)`.

In Lean: an event is a `Finset Ω`. -/
@[book "def:event"]
def prob (P : DpSpace Ω) (A : Finset Ω) : ℝ :=
  ∑ ω ∈ A, P.p ω

theorem prob_nonneg (P : DpSpace Ω) (A : Finset Ω) : 0 ≤ P.prob A :=
  sum_nonneg fun ω _ => P.nonneg ω

theorem prob_mono (P : DpSpace Ω) {A B : Finset Ω} (h : A ⊆ B) : P.prob A ≤ P.prob B :=
  sum_le_sum_of_subset_of_nonneg h fun ω _ _ => P.nonneg ω

theorem prob_univ (P : DpSpace Ω) : P.prob univ = 1 :=
  P.sum_eq_one

theorem prob_le_one (P : DpSpace Ω) (A : Finset Ω) : P.prob A ≤ 1 :=
  P.prob_univ ▸ P.prob_mono (subset_univ A)

theorem prob_union_disjoint [DecidableEq Ω] (P : DpSpace Ω) {A B : Finset Ω}
    (h : Disjoint A B) : P.prob (A ∪ B) = P.prob A + P.prob B :=
  sum_union h

theorem prob_compl [DecidableEq Ω] (P : DpSpace Ω) (A : Finset Ω) :
    P.prob Aᶜ = 1 - P.prob A := by
  have := P.prob_union_disjoint (disjoint_compl_right (a := A))
  rw [union_compl, prob_univ] at this
  linarith

theorem prob_union [DecidableEq Ω] (P : DpSpace Ω) (A B : Finset Ω) :
    P.prob (A ∪ B) = P.prob A + P.prob B - P.prob (A ∩ B) := by
  have := sum_union_inter (s₁ := A) (s₂ := B) (f := P.p)
  simp only [prob]
  linarith

theorem prob_biUnion_le [DecidableEq Ω] {ι : Type*} (P : DpSpace Ω) (s : Finset ι)
    (A : ι → Finset Ω) : P.prob (s.biUnion A) ≤ ∑ i ∈ s, P.prob (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prob]
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi, prob_union]
    linarith [P.prob_nonneg (A i ∩ s.biUnion A)]

theorem prob_biUnion [DecidableEq Ω] {ι : Type*} (P : DpSpace Ω) (s : Finset ι)
    (A : ι → Finset Ω) (h : (s : Set ι).PairwiseDisjoint A) :
    P.prob (s.biUnion A) = ∑ i ∈ s, P.prob (A i) :=
  sum_biUnion h

end DpSpace

/-- Let `A` and `B` be events in a finite probability space.

1. `ℙ(∅) = 0`, `ℙ(Ω) = 1` and `0 ≤ ℙ(A) ≤ 1`.
2. If `A` and `B` are disjoint, then `ℙ(A ∪ B) = ℙ(A) + ℙ(B)`.
3. `ℙ(Aᶜ) = 1 - ℙ(A)`.
4. If `A ⊆ B`, then `ℙ(A) ≤ ℙ(B)`.
5. `ℙ(A ∪ B) = ℙ(A) + ℙ(B) - ℙ(A ∩ B)`.
6. The union bound: `ℙ(A_1 ∪ ⋯ ∪ A_k) ≤ ℙ(A_1) + ⋯ + ℙ(A_k)`. -/
@[book "prop:dp-rules"]
theorem dp_rules [DecidableEq Ω] (P : DpSpace Ω) (A B : Finset Ω) :
    (P.prob ∅ = 0 ∧ P.prob univ = 1 ∧ 0 ≤ P.prob A ∧ P.prob A ≤ 1) ∧
    (Disjoint A B → P.prob (A ∪ B) = P.prob A + P.prob B) ∧
    P.prob Aᶜ = 1 - P.prob A ∧
    (A ⊆ B → P.prob A ≤ P.prob B) ∧
    P.prob (A ∪ B) = P.prob A + P.prob B - P.prob (A ∩ B) ∧
    ∀ (k : ℕ) (C : Fin k → Finset Ω), P.prob (univ.biUnion C) ≤ ∑ i, P.prob (C i) :=
  ⟨⟨by simp [DpSpace.prob], P.prob_univ, P.prob_nonneg A, P.prob_le_one A⟩,
    P.prob_union_disjoint, P.prob_compl A, P.prob_mono, P.prob_union A B,
    fun _ C => P.prob_biUnion_le univ C⟩

/-! ### Conditional probability -/

namespace DpSpace

/-- Let `B` be an event with `ℙ(B) > 0`. The conditional probability of an event `A` given `B`
is `ℙ(A | B) = ℙ(A ∩ B) / ℙ(B)`.

In Lean: the quotient is defined for all `B`; it is `0` when `ℙ(B) = 0`. -/
@[book "def:conditional-probability-finite"]
noncomputable def cond [DecidableEq Ω] (P : DpSpace Ω) (A B : Finset Ω) : ℝ :=
  P.prob (A ∩ B) / P.prob B

theorem cond_mul [DecidableEq Ω] (P : DpSpace Ω) (A B : Finset Ω) (hB : 0 < P.prob B) :
    P.cond A B * P.prob B = P.prob (A ∩ B) := by
  rw [cond, div_mul_cancel₀ _ hB.ne']

end DpSpace

/-- Let `B_1, …, B_k` be events that are pairwise disjoint, with union `Ω` and `ℙ(B_i) > 0` for
each `i`. Then for each event `A`, `ℙ(A) = ∑_{i=1}^k ℙ(A | B_i) ℙ(B_i)`.

In Lean: the events are `B i` for `i` in a finite set `s` of indices. -/
@[book "thm:total-probability-finite"]
theorem dp_total_probability [DecidableEq Ω] {ι : Type*} (P : DpSpace Ω) (s : Finset ι)
    (B : ι → Finset Ω) (hdisj : (s : Set ι).PairwiseDisjoint B) (hcover : s.biUnion B = univ)
    (hpos : ∀ i ∈ s, 0 < P.prob (B i)) (A : Finset Ω) :
    P.prob A = ∑ i ∈ s, P.cond A (B i) * P.prob (B i) := by
  rw [sum_congr rfl fun i hi => P.cond_mul A (B i) (hpos i hi)]
  have hA : A = s.biUnion fun i => A ∩ B i := by
    rw [← inter_biUnion, hcover, inter_univ]
  conv_lhs => rw [hA]
  rw [DpSpace.prob, sum_biUnion]
  · rfl
  · intro i hi j hj hij
    exact (hdisj hi hj hij).mono inter_subset_right inter_subset_right

/-- Let `B_1, …, B_k` be as in the law of total probability, and let `A` be an event with
`ℙ(A) > 0`. Then for each `j`,
`ℙ(B_j | A) = ℙ(A | B_j) ℙ(B_j) / ∑_{i=1}^k ℙ(A | B_i) ℙ(B_i)`. -/
@[book "thm:bayes-finite"]
theorem dp_bayes [DecidableEq Ω] {ι : Type*} (P : DpSpace Ω) (s : Finset ι)
    (B : ι → Finset Ω) (hdisj : (s : Set ι).PairwiseDisjoint B) (hcover : s.biUnion B = univ)
    (hpos : ∀ i ∈ s, 0 < P.prob (B i)) (A : Finset Ω) {j : ι} (hj : j ∈ s) :
    P.cond (B j) A =
      P.cond A (B j) * P.prob (B j) / ∑ i ∈ s, P.cond A (B i) * P.prob (B i) := by
  rw [← dp_total_probability P s B hdisj hcover hpos A, P.cond_mul A (B j) (hpos j hj),
    DpSpace.cond, inter_comm]

/-! ### Independence -/

/-- Two events `A` and `B` are independent when `ℙ(A ∩ B) = ℙ(A) ℙ(B)`. -/
@[book "def:independent-events"]
def DpIndep [DecidableEq Ω] (P : DpSpace Ω) (A B : Finset Ω) : Prop :=
  P.prob (A ∩ B) = P.prob A * P.prob B

/-- Events `A_1, …, A_k` are independent when
`ℙ(A_{i_1} ∩ ⋯ ∩ A_{i_m}) = ℙ(A_{i_1}) ⋯ ℙ(A_{i_m})` for every choice of indices
`i_1 < ⋯ < i_m` with `m ≥ 2`.

In Lean: a choice of indices is a finite set `t` of indices with at least 2 elements, and the
intersection is the set of the outcomes that lie in each `A i` with `i ∈ t`. -/
@[book "def:independent-events"]
def DpIndepFamily [DecidableEq Ω] {ι : Type*} (P : DpSpace Ω) (A : ι → Finset Ω) : Prop :=
  ∀ t : Finset ι, 2 ≤ #t →
    P.prob (univ.filter fun ω => ∀ i ∈ t, ω ∈ A i) = ∏ i ∈ t, P.prob (A i)

/-- The events are pairwise independent when the product rule holds for `m = 2`. -/
@[book "def:independent-events"]
def DpPairwiseIndep [DecidableEq Ω] {ι : Type*} (P : DpSpace Ω) (A : ι → Finset Ω) : Prop :=
  ∀ i j, i ≠ j → DpIndep P (A i) (A j)

/-- Independent events are pairwise independent. -/
theorem DpIndepFamily.pairwise [DecidableEq Ω] {ι : Type*} [DecidableEq ι] {P : DpSpace Ω}
    {A : ι → Finset Ω} (h : DpIndepFamily P A) : DpPairwiseIndep P A := by
  intro i j hij
  have := h {i, j} (by rw [card_pair hij])
  rw [prod_pair hij] at this
  rw [DpIndep, ← this]
  congr 1
  ext ω
  simp

theorem DpSpace.prob_sdiff_inter [DecidableEq Ω] (P : DpSpace Ω) (A B : Finset Ω) :
    P.prob (A ∩ Bᶜ) = P.prob A - P.prob (A ∩ B) := by
  have h : A = (A ∩ B) ∪ (A ∩ Bᶜ) := by
    rw [← inter_union_distrib_left, union_compl, inter_univ]
  have hd : Disjoint (A ∩ B) (A ∩ Bᶜ) :=
    (disjoint_compl_right (a := B)).mono inter_subset_right inter_subset_right
  have := P.prob_union_disjoint hd
  rw [← h] at this
  linarith

/-- If `A` and `B` are independent, then so are `A` and `Bᶜ`, `Aᶜ` and `B`, and `Aᶜ` and
`Bᶜ`. -/
@[book "prop:dp-independent-complement"]
theorem dp_independent_complement [DecidableEq Ω] (P : DpSpace Ω) {A B : Finset Ω}
    (h : DpIndep P A B) :
    DpIndep P A Bᶜ ∧ DpIndep P Aᶜ B ∧ DpIndep P Aᶜ Bᶜ := by
  have h1 : ∀ {A B : Finset Ω}, DpIndep P A B → DpIndep P A Bᶜ := by
    intro A B h
    rw [DpIndep, P.prob_sdiff_inter, h, P.prob_compl]
    ring
  have h2 : ∀ {A B : Finset Ω}, DpIndep P A B → DpIndep P Aᶜ B := by
    intro A B h
    have := h1 (A := B) (B := A) (by rw [DpIndep, inter_comm, h, mul_comm])
    rw [DpIndep, inter_comm, this, mul_comm]
  exact ⟨h1 h, h2 h, h1 (h2 h)⟩

/-! ### Product spaces -/

/-- Let `(Ω_1, p_1), …, (Ω_n, p_n)` be finite probability spaces. Their product is the space
`Ω = Ω_1 × ⋯ × Ω_n` with the weights `p(ω_1, …, ω_n) = p_1(ω_1) p_2(ω_2) ⋯ p_n(ω_n)`.

In Lean: the factors are indexed by a finite type `ι`, and an outcome of the product is a
function `ω` with `ω i ∈ Ω i`. -/
@[book "def:dp-product-space"]
def dpProduct {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (P : ∀ i, DpSpace (Ω i)) : DpSpace (∀ i, Ω i) where
  p ω := ∏ i, (P i).p (ω i)
  nonneg ω := prod_nonneg fun i _ => (P i).nonneg (ω i)
  sum_eq_one := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum]
    simp [(P _).sum_eq_one]

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, DecidableEq (Ω i)]

omit [∀ i, DecidableEq (Ω i)] in
/-- The probability of a box `E_1 × ⋯ × E_n` in the product space is the product of the
probabilities of its sides. -/
theorem dpProduct_prob_piFinset (P : ∀ i, DpSpace (Ω i)) (E : ∀ i, Finset (Ω i)) :
    (dpProduct P).prob (Fintype.piFinset E) = ∏ i, (P i).prob (E i) := by
  simp only [DpSpace.prob, dpProduct, prod_univ_sum]

/-- The event that the coordinates `i ∈ t` lie in `E i` has the probability
`∏_{i ∈ t} ℙ_i(E_i)`. -/
theorem dpProduct_prob_coords (P : ∀ i, DpSpace (Ω i)) (E : ∀ i, Finset (Ω i))
    (t : Finset ι) :
    (dpProduct P).prob (univ.filter fun ω => ∀ i ∈ t, ω i ∈ E i) = ∏ i ∈ t, (P i).prob (E i) := by
  have h : (univ.filter fun ω : (∀ i, Ω i) => ∀ i ∈ t, ω i ∈ E i) =
      Fintype.piFinset fun i => if i ∈ t then E i else univ := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun h i => ?_, fun h i hi => ?_⟩
    · split_ifs with hi
      · exact h i hi
      · exact mem_univ _
    · simpa [hi] using h i
  rw [h, dpProduct_prob_piFinset, ← prod_filter_mul_prod_filter_not univ (· ∈ t)]
  have h1 : ∏ i ∈ univ.filter (· ∈ t), (P i).prob (if i ∈ t then E i else univ) =
      ∏ i ∈ t, (P i).prob (E i) := by
    rw [filter_mem_eq_inter, univ_inter]
    exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]
  have h2 : ∏ i ∈ univ.filter (· ∉ t), (P i).prob (if i ∈ t then E i else univ) = 1 :=
    prod_eq_one fun i hi => by
      rw [mem_filter] at hi
      rw [ite_eq_right hi.2, (P i).prob_univ]
  rw [h1, h2, mul_one]

/-- In the product space, let `A_i = {ω : ω_i ∈ E_i}` for a subset `E_i ⊆ Ω_i`. Then the events
`A_1, …, A_n` are independent, and `ℙ(A_i) = ℙ_i(E_i)`. -/
@[book "prop:dp-product-independent"]
theorem dp_product_independent (P : ∀ i, DpSpace (Ω i)) (E : ∀ i, Finset (Ω i)) :
    DpIndepFamily (dpProduct P) (fun i => univ.filter fun ω => ω i ∈ E i) ∧
      ∀ i, (dpProduct P).prob (univ.filter fun ω => ω i ∈ E i) = (P i).prob (E i) := by
  have hone : ∀ i, (dpProduct P).prob (univ.filter fun ω => ω i ∈ E i) = (P i).prob (E i) := by
    intro i
    have := dpProduct_prob_coords P E {i}
    simpa using this
  refine ⟨fun t _ => ?_, hone⟩
  rw [prod_congr rfl fun i _ => hone i, ← dpProduct_prob_coords P E t]
  congr 1
  ext ω
  simp

end Product

/-! ### Random variables and expectation -/

/-- A random variable on a finite probability space `Ω` is a function `X : Ω → ℝ`. -/
@[book "def:random-variable-finite"]
abbrev DpRV (Ω : Type*) : Type _ :=
  Ω → ℝ

/-- The indicator variable of an event `A` is the random variable `χ_A` with `χ_A(ω) = 1` for
`ω ∈ A` and `χ_A(ω) = 0` for `ω ∉ A`. -/
@[book "def:indicator-variable"]
def dpIndicator [DecidableEq Ω] (A : Finset Ω) : DpRV Ω :=
  fun ω => if ω ∈ A then 1 else 0

namespace DpSpace

/-- The expectation, or mean, of a random variable `X` on a finite probability space is
`𝔼[X] = ∑_{ω ∈ Ω} p(ω) X(ω)`. -/
@[book "def:expectation-finite"]
def expect (P : DpSpace Ω) (X : DpRV Ω) : ℝ :=
  ∑ ω, P.p ω * X ω

/-- The event `{X = x}`. -/
def eqEvent (X : DpRV Ω) (x : ℝ) : Finset Ω :=
  univ.filter fun ω => X ω = x

theorem expect_indicator [DecidableEq Ω] (P : DpSpace Ω) (A : Finset Ω) :
    P.expect (dpIndicator A) = P.prob A := by
  simp only [expect, dpIndicator, prob, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

/-- The expectation of `f(X)` as a sum over the values of `X`. -/
theorem expect_comp (P : DpSpace Ω) (X : DpRV Ω) (f : ℝ → ℝ) :
    ∑ ω, P.p ω * f (X ω) = ∑ x ∈ univ.image X, f x * P.prob (eqEvent X x) := by
  rw [← sum_fiberwise_of_maps_to (g := X) (t := univ.image X) (fun ω _ => mem_image_of_mem X
    (mem_univ ω))]
  refine sum_congr rfl fun x _ => ?_
  rw [prob, eqEvent, mul_sum]
  refine sum_congr rfl fun ω hω => ?_
  rw [(mem_filter.1 hω).2, mul_comm]

end DpSpace

/-- `𝔼[X] = ∑_x x ℙ(X = x)`, where `x` runs through the values of `X`. -/
@[book "prop:dp-expectation-values"]
theorem dp_expectation_values (P : DpSpace Ω) (X : DpRV Ω) :
    P.expect X = ∑ x ∈ univ.image X, x * P.prob (DpSpace.eqEvent X x) :=
  P.expect_comp X id

/-- For random variables `X` and `Y` on the same finite space and real numbers `a` and `b`,
`𝔼[aX + bY] = a 𝔼[X] + b 𝔼[Y]`. In particular `𝔼[X_1 + ⋯ + X_n] = 𝔼[X_1] + ⋯ + 𝔼[X_n]`. -/
@[book "thm:linearity-expectation-finite"]
theorem dp_linearity_expectation (P : DpSpace Ω) (X Y : DpRV Ω) (a b : ℝ) :
    P.expect (fun ω => a * X ω + b * Y ω) = a * P.expect X + b * P.expect Y ∧
      ∀ (n : ℕ) (Z : Fin n → DpRV Ω), P.expect (fun ω => ∑ i, Z i ω) = ∑ i, P.expect (Z i) := by
  refine ⟨?_, fun n Z => ?_⟩
  · simp only [DpSpace.expect, mul_add, sum_add_distrib, mul_sum]
    congr 1 <;> exact sum_congr rfl fun ω _ => by ring
  · simp only [DpSpace.expect, mul_sum]
    exact sum_comm

namespace DpSpace

theorem expect_add (P : DpSpace Ω) (X Y : DpRV Ω) :
    P.expect (fun ω => X ω + Y ω) = P.expect X + P.expect Y := by
  simpa using (dp_linearity_expectation P X Y 1 1).1

theorem expect_const_mul (P : DpSpace Ω) (X : DpRV Ω) (a : ℝ) :
    P.expect (fun ω => a * X ω) = a * P.expect X := by
  simpa using (dp_linearity_expectation P X 0 a 0).1

theorem expect_const (P : DpSpace Ω) (c : ℝ) : P.expect (fun _ => c) = c := by
  rw [expect, ← sum_mul, P.sum_eq_one, one_mul]

theorem expect_sum {ι : Type*} (P : DpSpace Ω) (s : Finset ι) (Z : ι → DpRV Ω) :
    P.expect (fun ω => ∑ i ∈ s, Z i ω) = ∑ i ∈ s, P.expect (Z i) := by
  simp only [expect, mul_sum]
  exact sum_comm

theorem expect_mono (P : DpSpace Ω) {X Y : DpRV Ω} (h : ∀ ω, X ω ≤ Y ω) :
    P.expect X ≤ P.expect Y :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nonneg ω)

end DpSpace

/-- Random variables `X` and `Y` on the same space are independent when
`ℙ(X = x, Y = y) = ℙ(X = x) ℙ(Y = y)` for all values `x` of `X` and `y` of `Y`. -/
@[book "def:dp-independent-variables"]
def DpIndepRV (P : DpSpace Ω) (X Y : DpRV Ω) : Prop :=
  ∀ x y, P.prob (univ.filter fun ω => X ω = x ∧ Y ω = y) =
    P.prob (DpSpace.eqEvent X x) * P.prob (DpSpace.eqEvent Y y)

/-- The expectation of `f(X, Y)` as a double sum over the values of `X` and of `Y`. -/
theorem DpSpace.expect_comp₂ (P : DpSpace Ω) (X Y : DpRV Ω) (f : ℝ → ℝ → ℝ) :
    ∑ ω, P.p ω * f (X ω) (Y ω) = ∑ x ∈ univ.image X, ∑ y ∈ univ.image Y,
      f x y * P.prob (univ.filter fun ω => X ω = x ∧ Y ω = y) := by
  rw [← sum_fiberwise_of_maps_to (g := X) (t := univ.image X) (fun ω _ => mem_image_of_mem X
    (mem_univ ω))]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_fiberwise_of_maps_to (g := Y) (t := univ.image Y) (fun ω _ => mem_image_of_mem Y
    (mem_univ ω))]
  refine sum_congr rfl fun y _ => ?_
  rw [prob, mul_sum, filter_filter]
  refine sum_congr rfl fun ω hω => ?_
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hω
  rw [h1, h2, mul_comm]

/-- If `X` and `Y` are independent, then `𝔼[XY] = 𝔼[X] 𝔼[Y]`. -/
@[book "prop:dp-product-mean"]
theorem dp_product_mean (P : DpSpace Ω) {X Y : DpRV Ω} (h : DpIndepRV P X Y) :
    P.expect (fun ω => X ω * Y ω) = P.expect X * P.expect Y := by
  rw [DpSpace.expect, P.expect_comp₂ X Y (· * ·), dp_expectation_values, dp_expectation_values,
    sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [h]
  ring

/-! ### Simulation -/

/-- Estimate a probability by simulation. Input: an experiment that reports whether an event `A`
happens, and a number `T` of runs. Run the experiment `T` times with fresh random numbers, count
the runs in which `A` happens, and return the count divided by `T`.

In Lean: run `t` of the experiment is `run t : Bool`, the report of the experiment on its own
random numbers. The program counts the runs that report `true`. `dp_simulate_mean` proves that
the mean of the estimate is `ℙ(A)` when the runs are independent. -/
@[book "alg:simulate-finite"]
def dpSimulate (run : ℕ → Bool) (T : ℕ) : ℚ :=
  ((List.range T).countP run : ℚ) / T

/-- The estimate on the product space of `T` independent runs of the same space: the share of the
runs whose outcome lies in `A`. -/
noncomputable def dpSimulateRV [DecidableEq Ω] (A : Finset Ω) (T : ℕ) : DpRV (Fin T → Ω) :=
  fun ω => (#(univ.filter fun t => ω t ∈ A) : ℝ) / T

/-- On `T ≥ 1` independent runs, the mean of the estimate of the simulation is `ℙ(A)`. -/
theorem dp_simulate_mean [DecidableEq Ω] (P : DpSpace Ω) (A : Finset Ω) {T : ℕ} (hT : 0 < T) :
    (dpProduct fun _ : Fin T => P).expect (dpSimulateRV A T) = P.prob A := by
  have hsum : dpSimulateRV A T = fun ω => (1 / T : ℝ) *
      ∑ t, dpIndicator (univ.filter fun ω : Fin T → Ω => ω t ∈ A) ω := by
    funext ω
    simp only [dpSimulateRV, dpIndicator, mem_filter, mem_univ, true_and]
    rw [sum_boole]
    ring
  rw [hsum, DpSpace.expect_const_mul, DpSpace.expect_sum]
  have h1 : ∀ t : Fin T, (dpProduct fun _ : Fin T => P).expect
      (dpIndicator (univ.filter fun ω : Fin T → Ω => ω t ∈ A)) = P.prob A := fun t => by
    rw [DpSpace.expect_indicator]
    exact (dp_product_independent (fun _ : Fin T => P) (fun _ => A)).2 t
  rw [sum_congr rfl fun t _ => h1 t, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  field_simp

/-! ### Variance and the inequalities -/

namespace DpSpace

/-- Let `X` be a random variable on a finite space, with `μ = 𝔼[X]`. The variance of `X` is
`Var(X) = 𝔼[(X - μ)^2] = ∑_{ω ∈ Ω} p(ω) (X(ω) - μ)^2`. Its square root is the standard deviation
of `X`. -/
@[book "def:variance-finite"]
def var (P : DpSpace Ω) (X : DpRV Ω) : ℝ :=
  ∑ ω, P.p ω * (X ω - P.expect X) ^ 2

/-- The standard deviation `√Var(X)`. -/
@[book "def:variance-finite"]
noncomputable def stdDev (P : DpSpace Ω) (X : DpRV Ω) : ℝ :=
  Real.sqrt (P.var X)

theorem var_eq (P : DpSpace Ω) (X : DpRV Ω) :
    P.var X = P.expect (fun ω => X ω ^ 2) - P.expect X ^ 2 := by
  have h : ∀ ω, P.p ω * (X ω - P.expect X) ^ 2 =
      P.p ω * X ω ^ 2 - 2 * P.expect X * (P.p ω * X ω) + P.expect X ^ 2 * P.p ω := fun ω => by
    ring
  rw [var, sum_congr rfl fun ω _ => h ω, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    P.sum_eq_one]
  change P.expect (fun ω => X ω ^ 2) - 2 * P.expect X * P.expect X + P.expect X ^ 2 * 1 = _
  ring

/-- The variance of a sum of variables that are pairwise uncorrelated is the sum of the
variances. -/
theorem var_sum {ι : Type*} (P : DpSpace Ω) (s : Finset ι) (Z : ι → DpRV Ω)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      P.expect (fun ω => Z i ω * Z j ω) = P.expect (Z i) * P.expect (Z j)) :
    P.var (fun ω => ∑ i ∈ s, Z i ω) = ∑ i ∈ s, P.var (Z i) := by
  classical
  have hc : ∀ i j, ∑ ω, P.p ω * ((Z i ω - P.expect (Z i)) * (Z j ω - P.expect (Z j))) =
      P.expect (fun ω => Z i ω * Z j ω) - P.expect (Z i) * P.expect (Z j) := by
    intro i j
    have h : ∀ ω, P.p ω * ((Z i ω - P.expect (Z i)) * (Z j ω - P.expect (Z j))) =
        P.p ω * (Z i ω * Z j ω) - P.expect (Z j) * (P.p ω * Z i ω) -
          P.expect (Z i) * (P.p ω * Z j ω) + P.expect (Z i) * P.expect (Z j) * P.p ω :=
      fun ω => by ring
    rw [sum_congr rfl fun ω _ => h ω, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, P.sum_eq_one]
    change P.expect (fun ω => Z i ω * Z j ω) - P.expect (Z j) * P.expect (Z i) -
      P.expect (Z i) * P.expect (Z j) + P.expect (Z i) * P.expect (Z j) * 1 = _
    ring
  have hsq : ∀ ω, P.p ω * (∑ i ∈ s, Z i ω - P.expect (fun ω => ∑ i ∈ s, Z i ω)) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, P.p ω * ((Z i ω - P.expect (Z i)) * (Z j ω - P.expect (Z j))) := by
    intro ω
    rw [P.expect_sum, ← sum_sub_distrib, sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  rw [var, sum_congr rfl fun ω _ => hsq ω, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, sum_eq_single i]
  · exact sum_congr rfl fun ω _ => by ring
  · intro j hj hji
    rw [hc, h i hi j hj (Ne.symm hji), sub_self]
  · intro hi'
    exact absurd hi hi'

theorem expect_indicator_mul [DecidableEq Ω] (P : DpSpace Ω) (A B : Finset Ω) :
    P.expect (fun ω => dpIndicator A ω * dpIndicator B ω) = P.prob (A ∩ B) := by
  rw [← P.expect_indicator]
  congr 1
  funext ω
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [dpIndicator, hA, hB]

theorem var_indicator [DecidableEq Ω] (P : DpSpace Ω) (A : Finset Ω) :
    P.var (dpIndicator A) = P.prob A * (1 - P.prob A) := by
  rw [P.var_eq, P.expect_indicator]
  have : (fun ω => dpIndicator A ω ^ 2) = dpIndicator A := by
    funext ω
    by_cases hA : ω ∈ A <;> simp [dpIndicator, hA]
  rw [this, P.expect_indicator]
  ring

end DpSpace

/-- Let `X` and `Y` be random variables on a finite space, and let `a` and `b` be real numbers.

1. `Var(X) = 𝔼[X^2] - 𝔼[X]^2`.
2. `Var(aX + b) = a^2 Var(X)`.
3. If `X` and `Y` are independent, then `Var(X + Y) = Var(X) + Var(Y)`. -/
@[book "prop:dp-variance-rules"]
theorem dp_variance_rules (P : DpSpace Ω) (X Y : DpRV Ω) (a b : ℝ) :
    P.var X = P.expect (fun ω => X ω ^ 2) - P.expect X ^ 2 ∧
    P.var (fun ω => a * X ω + b) = a ^ 2 * P.var X ∧
    (DpIndepRV P X Y → P.var (fun ω => X ω + Y ω) = P.var X + P.var Y) := by
  refine ⟨P.var_eq X, ?_, fun h => ?_⟩
  · have hE : P.expect (fun ω => a * X ω + b) = a * P.expect X + b := by
      have := (dp_linearity_expectation P X (fun _ => 1) a b).1
      simpa [P.expect_const] using this
    simp only [DpSpace.var, hE, mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  · have hXY := dp_product_mean P h
    rw [P.var_eq, P.var_eq, P.var_eq, P.expect_add]
    have : P.expect (fun ω => (X ω + Y ω) ^ 2) =
        P.expect (fun ω => X ω ^ 2) + 2 * P.expect (fun ω => X ω * Y ω) +
          P.expect (fun ω => Y ω ^ 2) := by
      simp only [DpSpace.expect, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun ω _ => by ring
    rw [this, hXY]
    ring

/-- Let `X` be a random variable with `X(ω) ≥ 0` for all `ω`, and let `a > 0`. Then
`ℙ(X ≥ a) ≤ 𝔼[X] / a`. -/
@[book "prop:dp-markov"]
theorem dp_markov (P : DpSpace Ω) (X : DpRV Ω) (hX : ∀ ω, 0 ≤ X ω) {a : ℝ} (ha : 0 < a) :
    P.prob (univ.filter fun ω => a ≤ X ω) ≤ P.expect X / a := by
  rw [le_div_iff₀ ha, DpSpace.prob, sum_mul, DpSpace.expect]
  calc ∑ ω ∈ univ.filter (fun ω => a ≤ X ω), P.p ω * a
      ≤ ∑ ω ∈ univ.filter (fun ω => a ≤ X ω), P.p ω * X ω :=
        sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (mem_filter.1 hω).2 (P.nonneg ω)
    _ ≤ ∑ ω, P.p ω * X ω :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ =>
          mul_nonneg (P.nonneg ω) (hX ω)

/-- Let `X` be a random variable on a finite space with the mean `μ`, and let `t > 0`. Then
`ℙ(|X - μ| ≥ t) ≤ Var(X) / t^2`. -/
@[book "thm:chebyshev-finite"]
theorem dp_chebyshev (P : DpSpace Ω) (X : DpRV Ω) {t : ℝ} (ht : 0 < t) :
    P.prob (univ.filter fun ω => t ≤ |X ω - P.expect X|) ≤ P.var X / t ^ 2 := by
  have hev : (univ.filter fun ω => t ≤ |X ω - P.expect X|) =
      univ.filter fun ω => t ^ 2 ≤ (X ω - P.expect X) ^ 2 := by
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    rw [← sq_abs (X ω - _), pow_le_pow_iff_left₀ ht.le (abs_nonneg _) two_ne_zero]
  rw [hev]
  exact dp_markov P (fun ω => (X ω - P.expect X) ^ 2) (fun ω => sq_nonneg _) (by positivity)

/-! ### Trials, birthdays and coupons -/

/-- The space of one trial with the success probability `q`: `true` with the weight `q` and
`false` with the weight `1 - q`. -/
def dpBernoulli (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : DpSpace Bool where
  p b := if b then q else 1 - q
  nonneg b := by cases b <;> simp [hq0, hq1]
  sum_eq_one := by simp

/-- The space of `n` independent trials with the success probability `q`, the product of `n`
copies of `dpBernoulli`. -/
def dpTrials (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : DpSpace (Fin n → Bool) :=
  dpProduct fun _ => dpBernoulli q hq0 hq1

/-- The number of successes in `n` trials. -/
def dpSuccesses {n : ℕ} (ω : Fin n → Bool) : ℕ :=
  #(univ.filter fun i => ω i = true)

theorem dpTrials_p {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ω : Fin n → Bool) :
    (dpTrials n q hq0 hq1).p ω = q ^ dpSuccesses ω * (1 - q) ^ (n - dpSuccesses ω) := by
  simp only [dpTrials, dpProduct, dpBernoulli, dpSuccesses]
  rw [prod_ite, prod_const, prod_const]
  congr 2
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => ω i = true)
  simp only [card_univ, Fintype.card_fin] at this
  omega

theorem dp_card_successes (n k : ℕ) :
    #(univ.filter fun ω : Fin n → Bool => dpSuccesses ω = k) = n.choose k := by
  rw [← card_fin n, ← card_powersetCard k (univ : Finset (Fin n)), card_fin]
  refine card_nbij' (fun ω => univ.filter fun i => ω i = true) (fun S i => decide (i ∈ S))
    ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [coe_filter, mem_univ, true_and] at hω
    simpa [mem_powersetCard, dpSuccesses] using hω
  · intro S hS
    have hS' : #S = k := by simpa using hS
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [dpSuccesses, ← hS']
    congr 1
    ext i
    simp
  · intro ω _
    funext i
    simp
  · intro S _
    ext i
    simp

theorem dpTrials_success (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : Fin n) :
    (dpTrials n q hq0 hq1).prob (univ.filter fun ω => ω i = true) = q := by
  have := (dp_product_independent (fun _ : Fin n => dpBernoulli q hq0 hq1)
    (fun _ => {true})).2 i
  simpa [dpTrials, DpSpace.prob, dpBernoulli] using this

/-- Take `n` independent trials, each with the success probability `q`, in the product space,
and let `X` be the number of successes. For `k = 0, 1, …, n`,
`ℙ(X = k) = (n choose k) q^k (1 - q)^(n - k)`. The mean of `X` is `nq` and its variance is
`nq(1 - q)`.

In Lean: the formula for `ℙ(X = k)` holds for every `k`; for `k > n` both sides are `0`. -/
@[book "prop:dp-binomial"]
theorem dp_binomial (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    (dpTrials n q hq0 hq1).prob (univ.filter fun ω => dpSuccesses ω = k) =
      n.choose k * q ^ k * (1 - q) ^ (n - k) ∧
    (dpTrials n q hq0 hq1).expect (fun ω => (dpSuccesses ω : ℝ)) = n * q ∧
    (dpTrials n q hq0 hq1).var (fun ω => (dpSuccesses ω : ℝ)) = n * q * (1 - q) := by
  set P := dpTrials n q hq0 hq1
  have hX : (fun ω : Fin n → Bool => (dpSuccesses ω : ℝ)) =
      fun ω => ∑ i, dpIndicator (univ.filter fun ω : Fin n → Bool => ω i = true) ω := by
    funext ω
    simp only [dpSuccesses, dpIndicator, mem_filter, mem_univ, true_and]
    rw [sum_boole]
  have hmean : P.expect (fun ω => (dpSuccesses ω : ℝ)) = n * q := by
    rw [hX, P.expect_sum]
    simp [DpSpace.expect_indicator, P, dpTrials_success]
  refine ⟨?_, hmean, ?_⟩
  · rw [DpSpace.prob, sum_congr rfl fun ω hω => by
      rw [dpTrials_p hq0 hq1, (mem_filter.1 hω).2], sum_const, dp_card_successes, nsmul_eq_mul]
    ring
  · rw [hX, P.var_sum]
    · simp only [P.var_indicator, P, dpTrials_success, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    · intro i _ j _ hij
      rw [P.expect_indicator_mul, P.expect_indicator, P.expect_indicator]
      have hB : ∀ i : Fin n, (univ.filter fun ω : Fin n → Bool => ω i ∈ ({true} : Finset Bool)) =
          univ.filter fun ω => ω i = true := fun i => by simp
      have := (dp_product_independent (fun _ : Fin n => dpBernoulli q hq0 hq1)
        (fun _ => {true})).1.pairwise i j hij
      simpa [DpIndep, P, dpTrials] using this

/-- A random variable `Y` with values in `{0, 1, …, m}` has `𝔼[Y] = ∑_{k=0}^{m-1} ℙ(Y > k)`. -/
@[book "prop:dp-tail-sum"]
theorem dp_tail_sum (P : DpSpace Ω) (Y : Ω → ℕ) {m : ℕ} (hY : ∀ ω, Y ω ≤ m) :
    P.expect (fun ω => (Y ω : ℝ)) = ∑ k ∈ range m, P.prob (univ.filter fun ω => k < Y ω) := by
  classical
  have h : (fun ω => (Y ω : ℝ)) =
      fun ω => ∑ k ∈ range m, dpIndicator (univ.filter fun ω => k < Y ω) ω := by
    funext ω
    have hr : (range m).filter (fun k => k < Y ω) = range (Y ω) := by
      ext k
      simp only [mem_filter, mem_range]
      have := hY ω
      omega
    simp only [dpIndicator, mem_filter, mem_univ, true_and]
    rw [sum_boole, hr, card_range]
  rw [h, P.expect_sum]
  simp only [DpSpace.expect_indicator]

/-- The index of the first success in `n` trials, or `n` when all trials fail. -/
def dpFirstSuccess {n : ℕ} (ω : Fin n → Bool) : ℕ :=
  Nat.find (p := fun k => k = n ∨ ∃ i : Fin n, (i : ℕ) = k ∧ ω i = true) ⟨n, Or.inl rfl⟩

/-- The waiting time `W_n = min(W, n + 1)` for the first success in `n` trials: the number of the
trial with the first success, or `n + 1` when all `n` trials fail. -/
def dpWait {n : ℕ} (ω : Fin n → Bool) : ℕ :=
  dpFirstSuccess ω + 1

theorem dpWait_le {n : ℕ} (ω : Fin n → Bool) : dpWait ω ≤ n + 1 := by
  unfold dpWait dpFirstSuccess
  have := Nat.find_le (h := ⟨n, Or.inl rfl⟩)
    (p := fun k => k = n ∨ ∃ i : Fin n, (i : ℕ) = k ∧ ω i = true) (n := n) (Or.inl rfl)
  omega

theorem lt_dpWait_iff {n : ℕ} (ω : Fin n → Bool) {k : ℕ} (hk : k ≤ n) :
    k < dpWait ω ↔ ∀ i : Fin n, (i : ℕ) < k → ω i = false := by
  unfold dpWait dpFirstSuccess
  rw [Nat.lt_succ_iff, Nat.le_find_iff]
  constructor
  · intro h i hi
    have := h i hi
    simp only [not_or, not_exists, not_and] at this
    simpa using this.2 i rfl
  · intro h l hl
    simp only [not_or, not_exists, not_and]
    refine ⟨by omega, fun i hi => ?_⟩
    simp [h i (hi ▸ hl)]

/-- In a space of `n` trials with the success probability `q > 0`, the waiting time
`W_n = min(W, n + 1)` for the first success has `𝔼[W_n] = ∑_{k=0}^n (1 - q)^k =
(1 - (1 - q)^(n+1)) / q`. -/
@[book "prop:dp-tail-sum"]
theorem dp_wait_mean (n : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (dpTrials n q hq0.le hq1).expect (fun ω => (dpWait ω : ℝ)) = ∑ k ∈ range (n + 1), (1 - q) ^ k ∧
      ∑ k ∈ range (n + 1), (1 - q) ^ k = (1 - (1 - q) ^ (n + 1)) / q := by
  constructor
  · rw [dp_tail_sum _ _ dpWait_le]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hev : (univ.filter fun ω : Fin n → Bool => k < dpWait ω) =
        univ.filter fun ω => ∀ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
          ω i ∈ ({false} : Finset Bool) := by
      ext ω
      simp [lt_dpWait_iff ω hk']
    rw [hev]
    convert dpProduct_prob_coords (fun _ : Fin n => dpBernoulli q hq0.le hq1)
      (fun _ => ({false} : Finset Bool)) (univ.filter fun i : Fin n => (i : ℕ) < k) using 3
    · rfl
    · simp [DpSpace.prob, dpBernoulli, Fin.card_filter_val_lt, min_eq_right hk']
  · rw [geom_sum_eq (by linarith), show (1 - q) - 1 = -q by ring, div_neg, ← neg_div, neg_sub]

/-- The uniform space on a nonempty finite type: each outcome has the weight `1 / |Ω|`. -/
noncomputable def dpUniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : DpSpace Ω where
  p _ := 1 / Fintype.card Ω
  nonneg _ := by positivity
  sum_eq_one := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- The space of the birthdays of `n` people with `N` equally likely birthdays: each word of
length `n` over `N` letters has the weight `N^(-n)`. -/
noncomputable def dpBirthdays (n N : ℕ) [NeZero N] : DpSpace (Fin n → Fin N) :=
  dpProduct fun _ => dpUniform (Fin N)

/-- The probability that `n` people have `n` different birthdays is
`q_n = N (N - 1) ⋯ (N - n + 1) / N^n = ∏_{i=0}^{n-1} (1 - i / N) ≤ exp(-n(n - 1) / (2N))`.
The expected number of pairs of people with the same birthday is `(n choose 2) / N`.

In Lean: a pair of people is a 2-element set of `Fin n`. -/
@[book "prop:birthday"]
theorem dp_birthday (n N : ℕ) [NeZero N] :
    (dpBirthdays n N).prob (univ.filter fun ω => Function.Injective ω) =
      N.descFactorial n / (N : ℝ) ^ n ∧
    (N.descFactorial n : ℝ) / (N : ℝ) ^ n = ∏ i ∈ range n, (1 - (i : ℝ) / N) ∧
    ∏ i ∈ range n, (1 - (i : ℝ) / N) ≤ Real.exp (-(n * (n - 1) / (2 * N))) ∧
    (dpBirthdays n N).expect (fun ω => (#((powersetCard 2 (univ : Finset (Fin n))).filter
      fun S => ∀ i ∈ S, ∀ j ∈ S, ω i = ω j) : ℝ)) = n.choose 2 / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hp : ∀ ω : Fin n → Fin N, (dpBirthdays n N).p ω = 1 / (N : ℝ) ^ n := by
    intro ω
    simp [dpBirthdays, dpProduct, dpUniform]
  have hprod : (N.descFactorial n : ℝ) / (N : ℝ) ^ n = ∏ i ∈ range n, (1 - (i : ℝ) / N) := by
    rcases le_or_gt n N with h | h
    · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, ← card_range n, ← prod_const,
        card_range, ← prod_div_distrib]
      refine prod_congr rfl fun i hi => ?_
      rw [Nat.cast_sub (by have := mem_range.1 hi; omega)]
      field_simp
    · rw [(Nat.descFactorial_eq_zero_iff_lt).2 h, Nat.cast_zero, zero_div, eq_comm]
      exact prod_eq_zero (mem_range.2 h) (by field_simp; ring)
  refine ⟨?_, hprod, ?_, ?_⟩
  · simp only [DpSpace.prob, hp, sum_const, nsmul_eq_mul]
    rw [mul_one_div]
    congr 1
    have : #(univ.filter fun ω : Fin n → Fin N => Function.Injective ω) =
        Fintype.card (Fin n ↪ Fin N) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)
    rw [this, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  · rcases le_or_gt n N with h | h
    · calc ∏ i ∈ range n, (1 - (i : ℝ) / N)
          ≤ ∏ i ∈ range n, Real.exp (-((i : ℝ) / N)) := by
            refine prod_le_prod₀ (fun i hi => ?_) fun i _ => ?_
            · have : (i : ℝ) ≤ N := by exact_mod_cast (mem_range.1 hi).le.trans h
              rw [sub_nonneg, div_le_one hN]
              exact this
            · linarith [Real.add_one_le_exp (-((i : ℝ) / N))]
        _ = Real.exp (-(n * (n - 1) / (2 * N))) := by
            rw [← Real.exp_sum, sum_neg_distrib, ← sum_div]
            congr 2
            have := sum_range_id_mul_two n
            have h2 : ((∑ i ∈ range n, i : ℕ) : ℝ) * 2 = n * (n - 1 : ℝ) := by
              rcases Nat.eq_zero_or_pos n with h0 | h0
              · subst h0
                simp
              · rw [← Nat.cast_ofNat, ← Nat.cast_mul, this, Nat.cast_mul, Nat.cast_sub h0,
                  Nat.cast_one]
            rw [Nat.cast_sum] at h2
            field_simp
            linarith
    · rw [← hprod, (Nat.descFactorial_eq_zero_iff_lt).2 h, Nat.cast_zero, zero_div]
      exact (Real.exp_pos _).le
  · -- the pairs: each pair `{i, j}` has the same birthday with the probability `1 / N`
    have hpair : ∀ S ∈ powersetCard 2 (univ : Finset (Fin n)),
        (dpBirthdays n N).prob (univ.filter fun ω : Fin n → Fin N => ∀ i ∈ S, ∀ j ∈ S,
          ω i = ω j) = 1 / N := by
      intro S hS
      obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hS).2
      have hsplit : (univ.filter fun ω : Fin n → Fin N => ∀ a ∈ ({i, j} : Finset (Fin n)),
          ∀ b ∈ ({i, j} : Finset (Fin n)), ω a = ω b) =
          univ.biUnion fun c : Fin N => univ.filter fun ω : Fin n → Fin N =>
            ∀ l ∈ ({i, j} : Finset (Fin n)), ω l ∈ ({c} : Finset (Fin N)) := by
        ext ω
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_insert, mem_singleton]
        constructor
        · intro h
          refine ⟨ω i, fun l hl => ?_⟩
          rcases hl with rfl | rfl
          · rfl
          · exact h _ (Or.inr rfl) _ (Or.inl rfl)
        · rintro ⟨c, hc⟩ a ha b hb
          rw [hc a ha, hc b hb]
      rw [hsplit, DpSpace.prob_biUnion]
      · have hc : ∀ c : Fin N, (dpBirthdays n N).prob (univ.filter fun ω : Fin n → Fin N =>
            ∀ l ∈ ({i, j} : Finset (Fin n)), ω l ∈ ({c} : Finset (Fin N))) = 1 / N * (1 / N) := by
          intro c
          convert dpProduct_prob_coords (fun _ : Fin n => dpUniform (Fin N))
            (fun _ => ({c} : Finset (Fin N))) {i, j} using 3
          · rfl
          · rw [prod_pair hij]
            simp [DpSpace.prob, dpUniform]
        rw [sum_congr rfl fun c _ => hc c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      · intro c _ d _ hcd
        simp only [Function.onFun]
        rw [disjoint_filter]
        intro ω _ h1 h2
        have := h2 i (mem_insert_self _ _)
        rw [mem_singleton.1 (h1 i (mem_insert_self _ _))] at this
        exact hcd (mem_singleton.1 this)
    have hX : (fun ω : Fin n → Fin N => (#((powersetCard 2 (univ : Finset (Fin n))).filter
        fun S => ∀ i ∈ S, ∀ j ∈ S, ω i = ω j) : ℝ)) = fun ω =>
        ∑ S ∈ powersetCard 2 (univ : Finset (Fin n)), dpIndicator
          (univ.filter fun ω : Fin n → Fin N => ∀ i ∈ S, ∀ j ∈ S, ω i = ω j) ω := by
      funext ω
      simp only [dpIndicator, mem_filter, mem_univ, true_and]
      rw [sum_boole]
    rw [hX, DpSpace.expect_sum, sum_congr rfl fun S hS => by
      rw [DpSpace.expect_indicator, hpair S hS], sum_const, card_powersetCard, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one_div]

/-- The mean `∑_{k ≥ 0} (k + 1) (1 - p)^k p` of the waiting time for a success with the
probability `p ∈ (0, 1]` is `1 / p`. -/
theorem dp_geometric_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' k : ℕ, ((k : ℝ) + 1) * ((1 - p) ^ k * p) = 1 / p := by
  have hr : ‖1 - p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left p
  have h2 := (hasSum_geometric_of_norm_lt_one hr).mul_left p
  have h := h1.add h2
  have : (fun k : ℕ => ((k : ℝ) + 1) * ((1 - p) ^ k * p)) =
      fun k : ℕ => p * ((k : ℝ) * (1 - p) ^ k) + p * (1 - p) ^ k := by
    funext k
    ring
  rw [this, h.tsum_eq, sub_sub_cancel]
  have hp : p ≠ 0 := hp0.ne'
  field_simp
  ring

/-- Each box of a cereal holds one of `n` kinds of coupons, each kind with the probability
`1 / n`, independently. The expected number `𝔼[T]` of boxes to collect all `n` kinds is
`n H_n`, where `H_n = 1 + 1/2 + ⋯ + 1/n`.

In Lean: stage `i`, for `i = 0, …, n - 1`, is a waiting time for a success with the
probability `(n - i) / n`, with the mean `∑_{k ≥ 0} (k + 1) (1 - p)^k p` (`dp_geometric_mean`).
The theorem says that the means of the `n` stages add up to `n H_n`, with Mathlib's
`harmonic n`. The space of all infinite runs of boxes is not built here. -/
@[book "prop:coupon-collector"]
theorem dp_coupon_collector (n : ℕ) :
    ∑ i ∈ range n, ∑' k : ℕ, ((k : ℝ) + 1) *
        ((1 - ((n : ℝ) - i) / n) ^ k * (((n : ℝ) - i) / n)) = n * (harmonic n : ℝ) := by
  have hstage : ∀ i ∈ range n, ∑' k : ℕ, ((k : ℝ) + 1) *
      ((1 - ((n : ℝ) - i) / n) ^ k * (((n : ℝ) - i) / n)) = n / ((n : ℝ) - i) := by
    intro i hi
    have hin := mem_range.1 hi
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le i).trans_lt hin
    have hni : (0 : ℝ) < (n : ℝ) - i := by
      rw [sub_pos]
      exact_mod_cast hin
    rw [dp_geometric_mean (div_pos hni hn)
      ((div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) i])), one_div_div]
  rw [sum_congr rfl hstage, harmonic, Rat.cast_sum, mul_sum,
    ← sum_range_reflect (fun i : ℕ => (n : ℝ) / ((n : ℝ) - i)) n]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [Nat.cast_sub (show j ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega)]
  push_cast
  rw [show (n : ℝ) - (n - 1 - j) = j + 1 by ring, div_eq_mul_inv]

/-! ### The probabilistic method -/

/-- Let `X` be a random variable on a finite space.

1. Some outcome `ω` has `X(ω) ≥ 𝔼[X]`, and some outcome has `X(ω) ≤ 𝔼[X]`.
2. If `X` takes values in `{0, 1, 2, …}` and `𝔼[X] < 1`, then `ℙ(X = 0) > 0`, so some outcome has
   `X(ω) = 0`. -/
@[book "prop:dp-first-moment"]
theorem dp_first_moment (P : DpSpace Ω) (X : DpRV Ω) :
    ((∃ ω, P.expect X ≤ X ω) ∧ ∃ ω, X ω ≤ P.expect X) ∧
    ∀ Y : Ω → ℕ, P.expect (fun ω => (Y ω : ℝ)) < 1 →
      0 < P.prob (univ.filter fun ω => Y ω = 0) ∧ ∃ ω, Y ω = 0 := by
  have hpos : ∃ ω, 0 < P.p ω := by
    by_contra h
    push Not at h
    have : ∑ ω, P.p ω ≤ 0 := sum_nonpos fun ω _ => h ω
    linarith [P.sum_eq_one]
  obtain ⟨ω₀, hω₀⟩ := hpos
  have hEc : P.expect (fun _ => P.expect X) = P.expect X := P.expect_const _
  refine ⟨⟨?_, ?_⟩, fun Y hY => ?_⟩
  · by_contra h
    push Not at h
    have : P.expect X < P.expect (fun _ => P.expect X) :=
      sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω).le (P.nonneg ω))
        ⟨ω₀, mem_univ _, mul_lt_mul_of_pos_left (h ω₀) hω₀⟩
    linarith
  · by_contra h
    push Not at h
    have : P.expect (fun _ => P.expect X) < P.expect X :=
      sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω).le (P.nonneg ω))
        ⟨ω₀, mem_univ _, mul_lt_mul_of_pos_left (h ω₀) hω₀⟩
    linarith
  · classical
    have hM := dp_markov P (fun ω => (Y ω : ℝ)) (fun ω => (Y ω).cast_nonneg) one_pos
    have hc : (univ.filter fun ω => Y ω = 0) = (univ.filter fun ω => (1 : ℝ) ≤ Y ω)ᶜ := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, mem_compl, not_le]
      constructor
      · intro h
        simp [h]
      · intro h
        exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast h)
    have hprob : 0 < P.prob (univ.filter fun ω => Y ω = 0) := by
      rw [hc, P.prob_compl]
      rw [div_one] at hM
      linarith
    refine ⟨hprob, ?_⟩
    by_contra h
    push Not at h
    have : (univ.filter fun ω => Y ω = 0) = ∅ := by
      ext ω
      simp [h ω]
    rw [this] at hprob
    simp [DpSpace.prob] at hprob

/-- Let `G` be a graph with the vertex set `V`. For a subset `S ⊆ V`, the cut `(S, V \ S)` is
the set of the edges with one end in `S` and one end in `V \ S`. Its size is the number of
these edges. -/
@[book "def:dp-cut"]
def dpCut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)

theorem mem_dpCut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {a b : V} (h : G.Adj a b) :
    s(a, b) ∈ dpCut G S ↔ (a ∈ S ↔ b ∉ S) := by
  simp only [dpCut, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, h,
    true_and]
  constructor
  · rintro ⟨u, hu, v, hv, he⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => hv, fun _ => hu⟩
    · exact ⟨fun h' => absurd h' hv, fun h' => absurd hu h'⟩
  · intro h'
    by_cases ha : a ∈ S
    · exact ⟨a, ha, b, h'.1 ha, rfl⟩
    · have hb : b ∈ S := by
        by_contra hb
        exact ha (h'.2 hb)
      exact ⟨b, hb, a, ha, Sym2.eq_swap⟩

/-- Every graph with `m` edges has a cut with at least `m / 2` edges.

In Lean: the proof is the one of the book. Put each vertex into `S` by a fair coin, in the product
space of the coins; each edge is in the cut with the probability `1 / 2`, so the mean size of the
cut is `m / 2`, and some outcome reaches the mean. -/
@[book "prop:large-cut"]
theorem dp_large_cut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∃ S : Finset V, (#G.edgeFinset : ℝ) / 2 ≤ #(dpCut G S) := by
  set P := dpProduct fun _ : V => dpBernoulli (1 / 2) (by norm_num) (by norm_num)
  let S : (V → Bool) → Finset V := fun ω => univ.filter fun v => ω v = true
  let X : DpRV (V → Bool) := fun ω => #(dpCut G (S ω))
  have hX : X = fun ω => ∑ e ∈ G.edgeFinset,
      dpIndicator (univ.filter fun ω : V → Bool => e ∈ dpCut G (S ω)) ω := by
    funext ω
    simp only [X, dpIndicator, mem_filter, mem_univ, true_and]
    rw [sum_boole]
    congr 2
    ext e
    rw [mem_filter]
    exact ⟨fun h => ⟨(mem_filter.1 h).1, h⟩, fun h => h.2⟩
  have hedge : ∀ e ∈ G.edgeFinset,
      P.prob (univ.filter fun ω : V → Bool => e ∈ dpCut G (S ω)) = 1 / 2 := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
    have hab : G.Adj a b := by simpa using he
    have hne : a ≠ b := hab.ne
    have hsplit : (univ.filter fun ω : V → Bool => s(a, b) ∈ dpCut G (S ω)) =
        (univ.filter fun ω => ∀ l ∈ ({a, b} : Finset V),
          ω l ∈ (fun l => if l = a then ({true} : Finset Bool) else {false}) l) ∪
        (univ.filter fun ω => ∀ l ∈ ({a, b} : Finset V),
          ω l ∈ (fun l => if l = a then ({false} : Finset Bool) else {true}) l) := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_insert, mem_singleton,
        forall_eq_or_imp, forall_eq, hne.symm, ↓reduceIte, mem_dpCut G _ hab, S]
      cases ω a <;> cases ω b <;> simp
    have hdisj : Disjoint (univ.filter fun ω : V → Bool => ∀ l ∈ ({a, b} : Finset V),
          ω l ∈ (fun l => if l = a then ({true} : Finset Bool) else {false}) l)
        (univ.filter fun ω => ∀ l ∈ ({a, b} : Finset V),
          ω l ∈ (fun l => if l = a then ({false} : Finset Bool) else {true}) l) := by
      rw [disjoint_filter]
      intro ω _ h1 h2
      have h1a := h1 a (mem_insert_self _ _)
      have h2a := h2 a (mem_insert_self _ _)
      simp at h1a h2a
      simp [h1a] at h2a
    rw [hsplit, P.prob_union_disjoint hdisj, dpProduct_prob_coords, dpProduct_prob_coords,
      prod_pair hne, prod_pair hne]
    norm_num [DpSpace.prob, dpBernoulli, hne.symm]
  have hmean : P.expect X = #G.edgeFinset / 2 := by
    rw [hX, P.expect_sum, sum_congr rfl fun e he => by rw [P.expect_indicator, hedge e he],
      sum_const, nsmul_eq_mul]
    ring
  obtain ⟨⟨ω, hω⟩, -⟩ := (dp_first_moment P X).1
  exact ⟨S ω, hmean ▸ hω⟩

/-- The pairs `(i, j)` with `i < j` in a set `s` of numbers: there are `(|s| choose 2)` of them. -/
theorem dp_card_pairs_lt {n : ℕ} (s : Finset (Fin n)) :
    #((s ×ˢ s).filter fun p => p.1 < p.2) = (#s).choose 2 := by
  have hsplit : s.offDiag = ((s ×ˢ s).filter fun p => p.1 < p.2) ∪
      ((s ×ˢ s).filter fun p => p.2 < p.1) := by
    ext ⟨a, b⟩
    simp only [mem_offDiag, mem_union, mem_filter, mem_product]
    constructor
    · rintro ⟨ha, hb, hab⟩
      rcases lt_or_gt_of_ne hab with h | h
      · exact Or.inl ⟨⟨ha, hb⟩, h⟩
      · exact Or.inr ⟨⟨ha, hb⟩, h⟩
    · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩)
      · exact ⟨ha, hb, h.ne⟩
      · exact ⟨ha, hb, h.ne'⟩
  have hdisj : Disjoint ((s ×ˢ s).filter fun p => p.1 < p.2)
      ((s ×ˢ s).filter fun p => p.2 < p.1) := by
    rw [disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hswap : #((s ×ˢ s).filter fun p => p.2 < p.1) = #((s ×ˢ s).filter fun p => p.1 < p.2) := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ <;> intro p <;>
      simp +contextual [mem_product]
  have h := congrArg card hsplit
  rw [card_union_of_disjoint hdisj, hswap, offDiag_card] at h
  rw [Nat.choose_two_right]
  have : #s * #s - #s = #s * (#s - 1) := by
    rw [Nat.mul_sub, mul_one]
  omega

theorem dp_four_pow_lt_factorial_sq {k : ℕ} (hk : 3 ≤ k) : 4 * 2 ^ k < (k.factorial) ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ, mul_pow, pow_succ]
    have : 2 ≤ (k + 1) ^ 2 := by nlinarith
    nlinarith

/-- The pairs of the vertices of `Fin n`, the possible edges of a graph. -/
abbrev DpPair (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

/-- The graph on `Fin n` whose edge `ij` with `i < j` is present when the coin of the pair
`(i, j)` shows `true`. -/
def dpGraphOf {n : ℕ} (ω : DpPair n → Bool) : SimpleGraph (Fin n) where
  Adj i j := (∃ h : i < j, ω ⟨(i, j), h⟩ = true) ∨ ∃ h : j < i, ω ⟨(j, i), h⟩ = true
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact lt_irrefl _ h⟩

/-- The event that all the pairs inside the set `t` show the side `b`. -/
def dpMono {n : ℕ} (t : Finset (Fin n)) (b : Bool) : Finset (DpPair n → Bool) :=
  univ.filter fun ω => ∀ e : DpPair n, e.1.1 ∈ t → e.1.2 ∈ t → ω e = b

theorem dp_prob_mono {n : ℕ} (t : Finset (Fin n)) (b : Bool) :
    (dpProduct fun _ : DpPair n => dpBernoulli (1 / 2) (by norm_num) (by norm_num)).prob
      (dpMono t b) = (1 / 2) ^ (#t).choose 2 := by
  classical
  have hev : dpMono t b = univ.filter fun ω : DpPair n → Bool =>
      ∀ e ∈ univ.filter (fun e : DpPair n => e.1.1 ∈ t ∧ e.1.2 ∈ t), ω e ∈ ({b} : Finset Bool) := by
    ext ω
    simp [dpMono]
  have hcard : #(univ.filter fun e : DpPair n => e.1.1 ∈ t ∧ e.1.2 ∈ t) = (#t).choose 2 := by
    rw [← dp_card_pairs_lt t]
    refine card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he
      simp [mem_product, he.1, he.2, e.2]
    · intro e₁ _ e₂ _ h
      exact Subtype.ext h
    · intro p hp
      simp only [mem_filter, mem_product] at hp
      exact ⟨⟨p, hp.2⟩, by simp [hp.1.1, hp.1.2], rfl⟩
  rw [hev, dpProduct_prob_coords]
  have : ∀ e : DpPair n, (dpBernoulli (1 / 2) (by norm_num) (by norm_num)).prob
      ({b} : Finset Bool) = 1 / 2 := by
    intro e
    cases b <;> norm_num [DpSpace.prob, dpBernoulli]
  rw [prod_congr rfl fun e _ => this e, prod_const, hcard]

/-- Let `k ≥ 3` and `n ≤ 2^(k/2)`. Then there is a graph on `n` vertices with no clique of size
`k` and no independent set of size `k`.

In Lean: a graph with no clique of size `k` is `G.CliqueFree k`, and an independent set of `G`
is a clique of the complement `Gᶜ`. The proof is the one of the book: each pair of vertices is an
edge by a fair coin, and the union bound shows that the bad events have a total probability
below 1. -/
@[book "prop:dp-random-graph"]
theorem dp_random_graph {k n : ℕ} (hk : 3 ≤ k) (hn : (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2)) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  classical
  set P := dpProduct fun _ : DpPair n => dpBernoulli (1 / 2) (by norm_num) (by norm_num)
  set bad := (powersetCard k (univ : Finset (Fin n))).biUnion fun t =>
    (univ : Finset Bool).biUnion fun b => dpMono t b
  -- the union bound: `ℙ(bad) ≤ 2 (n choose k) 2^(-(k choose 2)) < 1`
  have hn2 : n ^ 2 ≤ 2 ^ k := by
    have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have : (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ h0 hn 2
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)] at this
    rw [show (k : ℝ) / 2 * ((2 : ℕ) : ℝ) = k by push_cast; ring, Real.rpow_natCast] at this
    exact_mod_cast this
  have hcount : 2 * n.choose k < 2 ^ k.choose 2 := by
    have hfac := dp_four_pow_lt_factorial_sq hk
    have hc : k.factorial * n.choose k ≤ n ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    have hK : 2 * k.choose 2 + k = k * k := by
      rw [Nat.choose_two_right]
      have := Nat.even_mul_pred_self k
      have h2 := Nat.div_two_mul_two_of_even this
      rcases k with _ | k
      · omega
      · simp only [Nat.add_sub_cancel] at h2 ⊢
        nlinarith
    have hpow : (n ^ k) ^ 2 ≤ 2 ^ (k * k) := by
      rw [← pow_mul, mul_comm k 2, pow_mul]
      calc (n ^ 2) ^ k ≤ (2 ^ k) ^ k := Nat.pow_le_pow_left hn2 k
        _ = 2 ^ (k * k) := by rw [← pow_mul]
    have hsq : (2 * n.choose k) ^ 2 < (2 ^ k.choose 2) ^ 2 := by
      have hf : 0 < k.factorial ^ 2 := by positivity
      have h1 : (2 * n.choose k) ^ 2 * k.factorial ^ 2 ≤ 4 * 2 ^ (k * k) := by
        calc (2 * n.choose k) ^ 2 * k.factorial ^ 2 = 4 * (k.factorial * n.choose k) ^ 2 := by
              ring
          _ ≤ 4 * (n ^ k) ^ 2 := by gcongr
          _ ≤ 4 * 2 ^ (k * k) := by gcongr
      have h2 : 4 * 2 ^ (k * k) < (2 ^ k.choose 2) ^ 2 * k.factorial ^ 2 := by
        rw [← hK, pow_add, ← pow_mul, mul_comm (k.choose 2) 2]
        calc 4 * (2 ^ (2 * k.choose 2) * 2 ^ k) = 2 ^ (2 * k.choose 2) * (4 * 2 ^ k) := by ring
          _ < 2 ^ (2 * k.choose 2) * k.factorial ^ 2 := by gcongr
      exact lt_of_mul_lt_mul_right (h1.trans_lt h2) (Nat.zero_le _)
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
  have hbad : P.prob bad < 1 := by
    calc P.prob bad ≤ ∑ t ∈ powersetCard k (univ : Finset (Fin n)),
          P.prob ((univ : Finset Bool).biUnion fun b => dpMono t b) := P.prob_biUnion_le _ _
      _ ≤ ∑ t ∈ powersetCard k (univ : Finset (Fin n)), ∑ b : Bool, P.prob (dpMono t b) :=
          sum_le_sum fun t _ => P.prob_biUnion_le _ _
      _ = 2 * n.choose k * (1 / 2) ^ k.choose 2 := by
          rw [sum_congr rfl fun t ht => by
            rw [Fintype.sum_bool, dp_prob_mono, dp_prob_mono, (mem_powersetCard.1 ht).2],
            sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ < 1 := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
          exact_mod_cast hcount
  -- an outcome outside the bad events gives the graph
  have hex : ∃ ω, ω ∉ bad := by
    by_contra h
    push Not at h
    have : bad = univ := eq_univ_of_forall h
    rw [this, P.prob_univ] at hbad
    exact lt_irrefl _ hbad
  obtain ⟨ω, hω⟩ := hex
  have hmono : ∀ t : Finset (Fin n), #t = k → ∀ b, ω ∉ dpMono t b := by
    intro t ht b hb
    exact hω (mem_biUnion.2 ⟨t, mem_powersetCard.2 ⟨subset_univ _, ht⟩,
      mem_biUnion.2 ⟨b, mem_univ _, hb⟩⟩)
  refine ⟨dpGraphOf ω, fun t ht => ?_, fun t ht => ?_⟩
  · apply hmono t ht.2 true
    simp only [dpMono, mem_filter, mem_univ, true_and]
    intro e h1 h2
    have := ht.1 h1 h2 e.2.ne
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (lt_asymm e.2)
  · apply hmono t ht.2 false
    simp only [dpMono, mem_filter, mem_univ, true_and]
    intro e h1 h2
    have := (ht.1 h1 h2 e.2.ne).2
    simp only [dpGraphOf, not_or, not_exists] at this
    simpa using this.1 e.2

end Math3.D1

end
