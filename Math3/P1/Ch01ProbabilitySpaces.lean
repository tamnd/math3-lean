/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Math3.Core

/-!
# P1 Chapter 1: Probability spaces

This module states and proves the results of Chapter 1 of the volume P1.

* A sample space is a type `Ω`, and an outcome is a term `ω : Ω`.
* A σ-algebra is defined as in the book, as a family of sets with three rules. It is the same
  thing as a Mathlib `MeasurableSpace`, and an event is a measurable set. The σ-algebra generated
  by a family is the intersection of all σ-algebras that contain it, and it agrees with Mathlib's
  `MeasurableSpace.generateFrom`.
* A probability measure is defined as in the book, by the axioms of Kolmogorov, for a function
  with real values. Each Mathlib measure `P` with `IsProbabilityMeasure P` gives one, through its
  real values `P.real A`, and each one comes from such a measure. From here on the volume works
  with Mathlib's `Measure` and `IsProbabilityMeasure`.
* The empty set and finite additivity, the rules of probability, the union bound and the
  continuity of probability.
* Finite and discrete probability spaces given by weights, with the sum over a set as the
  supremum of the finite sums.
* The uniform probability on `[0, 1]`: it exists and is unique, and it gives each countable set
  the probability 0. Buffon's needle by simulation, as a function of the random draws.
* Vitali sets, and the theorem that no fair probability is defined on all subsets of `[0, 1)`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P1

open MeasureTheory Set Filter Topology Function
open scoped ENNReal

variable {Ω : Type*}

/-! ### Outcomes and the sample space -/

/-- The sample space of a random experiment is the set `Ω` of all its possible results. An
element `ω` of `Ω` is an outcome.

In Lean: the outcomes form a type `Ω`, and an outcome is a term `ω : Ω`. The sample space is the
set of all terms of this type, `Set.univ`. -/
@[book "def:ps-sample-space"]
def sampleSpace (Ω : Type*) : Set Ω :=
  Set.univ

/-- Each outcome lies in the sample space. -/
theorem mem_sampleSpace (ω : Ω) : ω ∈ sampleSpace Ω :=
  Set.mem_univ ω

/-- The sample space of two dice, `{1, ..., 6} × {1, ..., 6}`. -/
def probTwoDice : Finset (ℕ × ℕ) :=
  Finset.Icc 1 6 ×ˢ Finset.Icc 1 6

/-- Two dice have 36 outcomes. -/
theorem probTwoDice_card : probTwoDice.card = 36 := by
  rw [probTwoDice, Finset.card_product, Nat.card_Icc]

/-! ### σ-algebras -/

/-- Let `Ω` be a set. A family `F` of subsets of `Ω` is a σ-algebra on `Ω` if (1) `Ω ∈ F`;
(2) if `A ∈ F`, then `Aᶜ ∈ F`; (3) if `A₁, A₂, A₃, ... ∈ F`, then `⋃ₙ Aₙ ∈ F`. The pair
`(Ω, F)` is then a measurable space.

In Lean: Mathlib's class `MeasurableSpace Ω` is a σ-algebra on `Ω`; see
`isSigmaAlgebra_iff`. -/
@[book "def:sigma-algebra"]
def IsSigmaAlgebra (F : Set (Set Ω)) : Prop :=
  Set.univ ∈ F ∧ (∀ A ∈ F, Aᶜ ∈ F) ∧ ∀ A : ℕ → Set Ω, (∀ n, A n ∈ F) → (⋃ n, A n) ∈ F

/-- The measurable sets of a Mathlib `MeasurableSpace` form a σ-algebra. -/
theorem isSigmaAlgebra_measurableSet (m : MeasurableSpace Ω) :
    IsSigmaAlgebra {A : Set Ω | MeasurableSet[m] A} :=
  ⟨@MeasurableSet.univ Ω m, fun _ hA => hA.compl, fun _ hA => MeasurableSet.iUnion hA⟩

/-- A σ-algebra as a Mathlib `MeasurableSpace`: its measurable sets are the members of `F`. -/
abbrev IsSigmaAlgebra.toMeasurableSpace {F : Set (Set Ω)} (hF : IsSigmaAlgebra F) :
    MeasurableSpace Ω where
  MeasurableSet' A := A ∈ F
  measurableSet_empty := by simpa using hF.2.1 _ hF.1
  measurableSet_compl A hA := hF.2.1 A hA
  measurableSet_iUnion A hA := hF.2.2 A hA

/-- A family is a σ-algebra exactly when it is the family of measurable sets of a Mathlib
`MeasurableSpace`. -/
theorem isSigmaAlgebra_iff (F : Set (Set Ω)) :
    IsSigmaAlgebra F ↔ ∃ m : MeasurableSpace Ω, ∀ A, MeasurableSet[m] A ↔ A ∈ F := by
  constructor
  · intro hF
    exact ⟨hF.toMeasurableSpace, fun _ => Iff.rfl⟩
  · rintro ⟨m, hm⟩
    have hF : F = {A : Set Ω | MeasurableSet[m] A} := by
      ext A
      exact (hm A).symm
    rw [hF]
    exact isSigmaAlgebra_measurableSet m

/-- Let `F` be a σ-algebra on `Ω`, and let `A, B, A₁, A₂, ... ∈ F`. Then (1) `∅ ∈ F`;
(2) `A ∪ B ∈ F`, and `A₁ ∪ ... ∪ Aₙ ∈ F` for each `n`; (3) `⋂ₙ Aₙ ∈ F`, and `A ∩ B ∈ F`;
(4) `A \ B ∈ F`.

In Lean: the finite family `A₁, ..., Aₙ` is a map `Fin n → Set Ω`. -/
@[book "prop:ps-sigma-closed"]
theorem IsSigmaAlgebra.closed {F : Set (Set Ω)} (hF : IsSigmaAlgebra F) :
    ∅ ∈ F ∧
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧
    (∀ (n : ℕ) (A : Fin n → Set Ω), (∀ k, A k ∈ F) → (⋃ k, A k) ∈ F) ∧
    (∀ A : ℕ → Set Ω, (∀ n, A n ∈ F) → (⋂ n, A n) ∈ F) ∧
    (∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) ∧
    ∀ A ∈ F, ∀ B ∈ F, A \ B ∈ F := by
  -- The members of `F` are the measurable sets of a `MeasurableSpace`.
  let m : MeasurableSpace Ω := hF.toMeasurableSpace
  have h : ∀ A, MeasurableSet A ↔ A ∈ F := fun _ => Iff.rfl
  refine ⟨(h _).1 MeasurableSet.empty, fun A hA B hB => ?_, fun n A hA => ?_,
    fun A hA => ?_, fun A hA B hB => ?_, fun A hA B hB => ?_⟩
  · exact (h _).1 (((h A).2 hA).union ((h B).2 hB))
  · exact (h _).1 (MeasurableSet.iUnion fun k => (h (A k)).2 (hA k))
  · exact (h _).1 (MeasurableSet.iInter fun k => (h (A k)).2 (hA k))
  · exact (h _).1 (((h A).2 hA).inter ((h B).2 hB))
  · exact (h _).1 (((h A).2 hA).diff ((h B).2 hB))

/-- The σ-algebra generated by a family `C`: the intersection of all σ-algebras that
contain `C`. -/
def sigmaGenerated (C : Set (Set Ω)) : Set (Set Ω) :=
  ⋂₀ {F | IsSigmaAlgebra F ∧ C ⊆ F}

/-- Let `C` be a family of subsets of `Ω`. The intersection of all σ-algebras on `Ω` that contain
`C` is a σ-algebra. We write it `σ(C)` and call it the σ-algebra generated by `C`. It contains
`C`, and it lies inside each σ-algebra that contains `C`. -/
@[book "prop:ps-generated"]
theorem isSigmaAlgebra_sigmaGenerated (C : Set (Set Ω)) :
    IsSigmaAlgebra (sigmaGenerated C) ∧ C ⊆ sigmaGenerated C ∧
      ∀ F, IsSigmaAlgebra F → C ⊆ F → sigmaGenerated C ⊆ F := by
  refine ⟨⟨?_, fun A hA => ?_, fun A hA => ?_⟩, fun A hA => ?_, fun F hF hC A hA => ?_⟩
  · exact mem_sInter.2 fun F hF => hF.1.1
  · exact mem_sInter.2 fun F hF => hF.1.2.1 A (mem_sInter.1 hA F hF)
  · exact mem_sInter.2 fun F hF => hF.1.2.2 A fun n => mem_sInter.1 (hA n) F hF
  · exact mem_sInter.2 fun F hF => hF.2 hA
  · exact mem_sInter.1 hA F ⟨hF, hC⟩

/-- The generated σ-algebra is the family of measurable sets of Mathlib's
`MeasurableSpace.generateFrom C`. -/
theorem sigmaGenerated_eq_generateFrom (C : Set (Set Ω)) :
    sigmaGenerated C = {A | MeasurableSet[MeasurableSpace.generateFrom C] A} := by
  obtain ⟨hG, hCG, hle⟩ := isSigmaAlgebra_sigmaGenerated C
  apply Subset.antisymm
  · exact hle _ (isSigmaAlgebra_measurableSet _)
      fun A hA => MeasurableSpace.measurableSet_generateFrom hA
  · intro A hA
    exact MeasurableSpace.generateFrom_le (m := hG.toMeasurableSpace) (fun t ht => hCG ht) A hA

/-- Let `(Ω, F)` be a measurable space. An event is a member of `F`.

In Lean: the σ-algebra is an instance `MeasurableSpace Ω`, and an event is a set `A : Set Ω`
with `MeasurableSet A`. -/
@[book "def:event-general"]
def IsEvent [MeasurableSpace Ω] (A : Set Ω) : Prop :=
  MeasurableSet A

theorem isEvent_iff [MeasurableSpace Ω] (A : Set Ω) : IsEvent A ↔ MeasurableSet A :=
  Iff.rfl

/-! ### The axioms of probability -/

/-- Let `(Ω, F)` be a measurable space. A probability measure on `(Ω, F)` is a function
`P : F → [0, 1]` such that (1) `P(Ω) = 1`; (2) (countable additivity) if `A₁, A₂, A₃, ... ∈ F`
are pairwise disjoint, then `P(⋃ₙ Aₙ) = ∑ₙ P(Aₙ)`. The triple `(Ω, F, P)` is then a probability
space.

In Lean: `P` is a function on all sets with real values, and the axioms speak only of its values
on events. The series has the sum `P(⋃ₙ Aₙ)` in the sense of `HasSum`. Mathlib's form of a
probability space is a measure `P : Measure Ω` with `IsProbabilityMeasure P`; see
`isProbabilityFunction_measureReal` and `exists_measure_of_isProbabilityFunction`. -/
@[book "def:probability-space"]
def IsProbabilityFunction [MeasurableSpace Ω] (P : Set Ω → ℝ) : Prop :=
  (∀ A, MeasurableSet A → 0 ≤ P A ∧ P A ≤ 1) ∧ P Set.univ = 1 ∧
    ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Pairwise (Disjoint on A) →
      HasSum (fun n => P (A n)) (P (⋃ n, A n))

/-- Countable additivity of a finite measure, for its real values. -/
theorem prob_hasSum_measureReal_iUnion [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A)) :
    HasSum (fun n => μ.real (A n)) (μ.real (⋃ n, A n)) := by
  have h := measure_iUnion (μ := μ) hd hA
  have hne : ∑' n, μ (A n) ≠ ∞ := by
    rw [← h]
    exact measure_ne_top μ _
  simp only [measureReal_def]
  rw [h, ENNReal.tsum_toReal_eq fun n => measure_ne_top μ _]
  exact ENNReal.hasSum_toReal hne

/-- The real values `P.real A` of a Mathlib probability measure satisfy the axioms. -/
theorem isProbabilityFunction_measureReal [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : IsProbabilityFunction μ.real :=
  ⟨fun _ _ => ⟨measureReal_nonneg, measureReal_le_one⟩, probReal_univ,
    fun _ hA hd => prob_hasSum_measureReal_iUnion μ hA hd⟩

/-- A function that satisfies the axioms gives the empty set the probability 0. -/
theorem IsProbabilityFunction.empty [MeasurableSpace Ω] {P : Set Ω → ℝ}
    (hP : IsProbabilityFunction P) : P ∅ = 0 := by
  have h := hP.2.2 (fun _ => ∅) (fun _ => MeasurableSet.empty)
    (fun _ _ _ => Set.empty_disjoint _)
  simp only [iUnion_empty] at h
  exact (summable_const_iff (P ∅)).1 h.summable

/-- Each function that satisfies the axioms is the real part of a Mathlib probability measure
on the events. -/
theorem exists_measure_of_isProbabilityFunction [MeasurableSpace Ω] {P : Set Ω → ℝ}
    (hP : IsProbabilityFunction P) :
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ ∀ A, MeasurableSet A → μ.real A = P A := by
  have h0 := hP.empty
  let μ : Measure Ω := Measure.ofMeasurable (fun A _ => ENNReal.ofReal (P A)) (by simp [h0])
    (fun A hA hd => by
      rw [← (hP.2.2 A hA hd).tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun n => (hP.1 _ (hA n)).1) (hP.2.2 A hA hd).summable)
  have hμ : ∀ A, MeasurableSet A → μ A = ENNReal.ofReal (P A) := fun A hA =>
    Measure.ofMeasurable_apply A hA
  refine ⟨μ, ⟨by rw [hμ _ MeasurableSet.univ, hP.2.1, ENNReal.ofReal_one]⟩, fun A hA => ?_⟩
  rw [measureReal_def, hμ A hA, ENNReal.toReal_ofReal (hP.1 A hA).1]

/-- Let `(Ω, F, P)` be a probability space. Then `P(∅) = 0`. If `A₁, ..., Aₙ ∈ F` are pairwise
disjoint, then `P(A₁ ∪ ... ∪ Aₙ) = P(A₁) + ... + P(Aₙ)`.

In Lean: the finite family `A₁, ..., Aₙ` is a map `Fin n → Set Ω`. -/
@[book "prop:ps-finite-additivity"]
theorem IsProbabilityFunction.finite_additivity [MeasurableSpace Ω] {P : Set Ω → ℝ}
    (hP : IsProbabilityFunction P) :
    P ∅ = 0 ∧ ∀ (n : ℕ) (A : Fin n → Set Ω), (∀ k, MeasurableSet (A k)) →
      Pairwise (Disjoint on A) → P (⋃ k, A k) = ∑ k, P (A k) := by
  refine ⟨hP.empty, fun n A hA hd => ?_⟩
  obtain ⟨μ, _, hμ⟩ := exists_measure_of_isProbabilityFunction hP
  rw [← hμ _ (MeasurableSet.iUnion hA), measureReal_iUnion_fintype hd hA]
  exact Finset.sum_congr rfl fun k _ => hμ _ (hA k)

/-! ### Finite and discrete probability spaces -/

open Classical in
/-- The probability of a set `A` in a finite space with the weights `p`: the sum of the weights
of the outcomes in `A`. -/
noncomputable def finiteProb [Fintype Ω] (p : Ω → ℝ) (A : Set Ω) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (· ∈ A), p ω

/-- The finite sum over `A` is the sum of the series over `A`. -/
theorem finiteProb_eq_tsum [Fintype Ω] (p : Ω → ℝ) (A : Set Ω) :
    finiteProb p A = ∑' ω : A, p ω := by
  classical
  rw [finiteProb, tsum_subtype, tsum_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ A <;> simp [h]

/-- Let `Ω` be a countable set, and let `p : Ω → [0, ∞)` be weights with `∑_{ω ∈ Ω} p(ω) = 1`.
For each `A ⊆ Ω` put `P(A) = ∑_{ω ∈ A} p(ω)`. The triple `(Ω, 𝒫(Ω), P)` is a discrete
probability space, and `p` is its weight function.

In Lean: the structure holds the weights; `DiscreteWeights.prob` is `P`. The condition that the
weights sum to 1 is `HasSum p 1`. -/
@[book "def:discrete-probability-space"]
structure DiscreteWeights (Ω : Type*) [Countable Ω] where
  /-- The weight of each outcome. -/
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  hasSum_one : HasSum p 1

namespace DiscreteWeights

variable [Countable Ω] (w : DiscreteWeights Ω)

/-- The probability `P(A) = ∑_{ω ∈ A} p(ω)` of a discrete probability space.

In Lean: the sum over `A` is the sum `∑'` of the series over the subtype `A`. By
`isLUB_prob` it is the supremum of the sums over the finite subsets of `A`, as in the book. -/
@[book "def:discrete-probability-space"]
noncomputable def prob (A : Set Ω) : ℝ :=
  ∑' ω : A, w.p ω

theorem summable_subtype (A : Set Ω) : Summable fun ω : A => w.p ω :=
  w.hasSum_one.summable.subtype (· ∈ A)

/-- The sum over `A` is the least upper bound of the sums over the finite subsets of `A`. -/
theorem isLUB_prob (A : Set Ω) :
    IsLUB (Set.range fun E : Finset A => ∑ ω ∈ E, w.p ω) (w.prob A) :=
  isLUB_hasSum (fun ω : A => w.nonneg ω) (w.summable_subtype A).hasSum

theorem prob_nonneg (A : Set Ω) : 0 ≤ w.prob A :=
  tsum_nonneg fun ω => w.nonneg ω

theorem prob_univ : w.prob Set.univ = 1 := by
  rw [prob, tsum_univ]
  exact w.hasSum_one.tsum_eq

/-- The Mathlib measure of the weights: the sum of the point masses `p(ω) δ_ω`. -/
noncomputable def measure [MeasurableSpace Ω] : Measure Ω :=
  Measure.sum fun ω => ENNReal.ofReal (w.p ω) • Measure.dirac ω

theorem measure_apply [MeasurableSpace Ω] {A : Set Ω} (hA : MeasurableSet A) :
    w.measure A = ENNReal.ofReal (w.prob A) := by
  rw [measure, Measure.sum_apply _ hA, prob,
    ENNReal.ofReal_tsum_of_nonneg (fun ω : A => w.nonneg ω) (w.summable_subtype A),
    tsum_subtype A fun ω => ENNReal.ofReal (w.p ω)]
  refine tsum_congr fun ω => ?_
  by_cases h : ω ∈ A <;> simp [h, Measure.dirac_apply' _ hA]

theorem measureReal_eq [MeasurableSpace Ω] {A : Set Ω} (hA : MeasurableSet A) :
    w.measure.real A = w.prob A := by
  rw [measureReal_def, w.measure_apply hA, ENNReal.toReal_ofReal (w.prob_nonneg A)]

instance [MeasurableSpace Ω] : IsProbabilityMeasure w.measure :=
  ⟨by rw [w.measure_apply MeasurableSet.univ, w.prob_univ, ENNReal.ofReal_one]⟩

/-- The triple of a discrete probability space is a probability space, and `P({ω}) = p(ω)` for
each `ω ∈ Ω`.

In Lean: the σ-algebra `𝒫(Ω)` of all subsets is an instance `DiscreteMeasurableSpace Ω`. -/
@[book "prop:ps-discrete-is-space"]
theorem isProbabilityFunction_prob [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] :
    IsProbabilityFunction w.prob ∧ ∀ ω, w.prob {ω} = w.p ω := by
  refine ⟨?_, fun ω => tsum_singleton ω w.p⟩
  have h : w.measure.real = w.prob := funext fun A => w.measureReal_eq MeasurableSet.of_discrete
  rw [← h]
  exact isProbabilityFunction_measureReal _

end DiscreteWeights

/-- Let `Ω` be a finite set and let `p : Ω → [0, ∞)` be weights with `∑_{ω ∈ Ω} p(ω) = 1`. For
`A ⊆ Ω` put `P(A) = ∑_{ω ∈ A} p(ω)`. Then `(Ω, 𝒫(Ω), P)` is a probability space.

In Lean: `Ω` is a `Fintype`, and the σ-algebra `𝒫(Ω)` is an instance
`DiscreteMeasurableSpace Ω`. -/
@[book "prop:finite-space-is-probability-space"]
theorem isProbabilityFunction_finiteProb [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) :
    IsProbabilityFunction (finiteProb p) := by
  let w : DiscreteWeights Ω := ⟨p, hp, by rw [← h1]; exact hasSum_fintype p⟩
  have h : finiteProb p = w.prob := funext fun A => finiteProb_eq_tsum p A
  rw [h]
  exact w.isProbabilityFunction_prob.1

/-! ### The rules of probability -/

/-- Let `(Ω, F, P)` be a probability space and let `A, B ∈ F`. (1) (Complement)
`P(Aᶜ) = 1 - P(A)`. (2) (Difference) If `A ⊆ B`, then `P(B \ A) = P(B) - P(A)`.
(3) (Monotonicity) If `A ⊆ B`, then `P(A) ≤ P(B)`. (4) (Inclusion-exclusion)
`P(A ∪ B) = P(A) + P(B) - P(A ∩ B)`.

In Lean: `P` is a Mathlib measure with `IsProbabilityMeasure P`, and `P.real A` is the
probability of `A` as a real number. -/
@[book "thm:probability-properties"]
theorem prob_rules [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.real Aᶜ = 1 - P.real A ∧
    (A ⊆ B → P.real (B \ A) = P.real B - P.real A) ∧
    (A ⊆ B → P.real A ≤ P.real B) ∧
    P.real (A ∪ B) = P.real A + P.real B - P.real (A ∩ B) :=
  ⟨probReal_compl_eq_one_sub hA, fun h => measureReal_sdiff h hA, fun h => measureReal_mono h,
    by linarith [measureReal_union_add_inter (μ := P) (s := A) hB]⟩

/-- Let `(Ω, F, P)` be a probability space and let `A₁, A₂, A₃, ... ∈ F`. Then
`P(⋃ₙ Aₙ) ≤ ∑ₙ P(Aₙ)`. The same holds for finitely many events:
`P(A₁ ∪ ... ∪ Aₙ) ≤ P(A₁) + ... + P(Aₙ)`.

In Lean: the countable form uses the values `P A` in `[0, ∞]`, where each series has a sum.
Neither form needs the sets to be events. -/
@[book "thm:union-bound"]
theorem prob_union_bound [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) :
    P (⋃ n, A n) ≤ ∑' n, P (A n) ∧
      ∀ n, P.real (⋃ k ∈ Finset.range n, A k) ≤ ∑ k ∈ Finset.range n, P.real (A k) :=
  ⟨measure_iUnion_le A, fun _ => measureReal_biUnion_finset_le _ _⟩

/-- Let `(Ω, F, P)` be a probability space. (1) (From below) If `A₁ ⊆ A₂ ⊆ ...` are events and
`A = ⋃ₙ Aₙ`, then `P(Aₙ) → P(A)` as `n → ∞`. (2) (From above) If `A₁ ⊇ A₂ ⊇ ...` are events and
`A = ⋂ₙ Aₙ`, then `P(Aₙ) → P(A)` as `n → ∞`. -/
@[book "thm:continuity-of-probability"]
theorem prob_continuity [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    (∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Monotone A →
      Tendsto (fun n => P.real (A n)) atTop (𝓝 (P.real (⋃ n, A n)))) ∧
    (∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Antitone A →
      Tendsto (fun n => P.real (A n)) atTop (𝓝 (P.real (⋂ n, A n)))) := by
  refine ⟨fun A _ hA => ?_, fun A hm hA => ?_⟩
  · exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iUnion_atTop hA)
  · exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iInter_atTop (fun n => (hm n).nullMeasurableSet) hA ⟨0, measure_ne_top P _⟩)

/-! ### The uniform probability on an interval -/

/-- The uniform probability on `[0, 1]` is a probability measure `P` on `([0, 1], ℬ([0, 1]))`
such that `P([c, d]) = d - c` for all `0 ≤ c ≤ d ≤ 1`.

In Lean: `[0, 1]` is the subtype `unitInterval` of `ℝ`, with the Borel sets of `ℝ` that lie
in it as its events. The interval `[c, d]` of `[0, 1]` is the preimage of `Icc c d` under the
inclusion. -/
@[book "def:uniform-interval"]
def IsUniformOnUnit (P : Measure unitInterval) : Prop :=
  IsProbabilityMeasure P ∧
    ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ 1 → P.real (Subtype.val ⁻¹' Icc c d) = d - c

/-- The inclusion of `[0, 1]` in `ℝ` is a measurable embedding. -/
theorem prob_measurableEmbedding_unit :
    MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

/-- Lebesgue measure on `[0, 1]` is a uniform probability. -/
theorem isUniformOnUnit_volume : IsUniformOnUnit (volume : Measure unitInterval) := by
  refine ⟨inferInstance, fun c d hc hcd hd => ?_⟩
  have hsub : Icc c d ⊆ unitInterval := Icc_subset_Icc hc hd
  rw [measureReal_def, unitInterval.volume_def, prob_measurableEmbedding_unit.comap_apply,
    Subtype.image_preimage_coe, inter_eq_right.2 hsub, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.2 hcd)]

/-- Two uniform probabilities on `[0, 1]` are equal. -/
theorem IsUniformOnUnit.eq {P Q : Measure unitInterval} (hP : IsUniformOnUnit P)
    (hQ : IsUniformOnUnit Q) : P = Q := by
  have := hP.1
  have := hQ.1
  have he := prob_measurableEmbedding_unit
  -- The two measures agree on the trace of each closed interval of `ℝ`.
  have key : ∀ a b : ℝ, P (Subtype.val ⁻¹' Icc a b) = Q (Subtype.val ⁻¹' Icc a b) := by
    intro a b
    have hpre : (Subtype.val ⁻¹' Icc a b : Set unitInterval) =
        Subtype.val ⁻¹' Icc (max a 0) (min b 1) := by
      ext x
      have hx0 := unitInterval.nonneg x
      have hx1 := unitInterval.le_one x
      simp only [mem_preimage, mem_Icc, max_le_iff, le_min_iff]
      tauto
    rw [hpre]
    by_cases h : max a 0 ≤ min b 1
    · have h1 := hP.2 _ _ (le_max_right a 0) h (min_le_right b 1)
      have h2 := hQ.2 _ _ (le_max_right a 0) h (min_le_right b 1)
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top Q _)).1
        (h1.trans h2.symm)
    · rw [Icc_eq_empty h, preimage_empty, measure_empty, measure_empty]
  -- So their images in `ℝ` agree on all closed intervals, and they are equal.
  have hmap : P.map Subtype.val = Q.map Subtype.val := by
    refine Measure.ext_of_Icc _ _ fun a b _ => ?_
    rw [he.map_apply, he.map_apply]
    exact key a b
  ext s _
  have h1 := congrArg (fun μ : Measure ℝ => μ (Subtype.val '' s)) hmap
  simp only [he.map_apply, preimage_image_eq _ Subtype.val_injective] at h1
  exact h1

/-- There is exactly one probability measure `P` on `([0, 1], ℬ([0, 1]))` with
`P([c, d]) = d - c` for all `0 ≤ c ≤ d ≤ 1`.

In Lean: the measure is Mathlib's `volume` on `unitInterval`, the restriction of Lebesgue
measure. The book uses the theorem without proof; here it rests on Mathlib's construction of
Lebesgue measure. -/
@[book "thm:uniform-interval-exists"]
theorem existsUnique_isUniformOnUnit : ∃! P : Measure unitInterval, IsUniformOnUnit P :=
  ⟨volume, isUniformOnUnit_volume, fun _ hP => hP.eq isUniformOnUnit_volume⟩

/-- A point of an interval `[c, d]` other than `c` and `d` lies in `(c, d)`. -/
theorem prob_mem_Ioo_of_mem_Icc {c d x : ℝ} (hx : x ∈ Icc c d) (hc : x ≠ c) (hd : x ≠ d) :
    x ∈ Ioo c d :=
  ⟨lt_of_le_of_ne hx.1 hc.symm, lt_of_le_of_ne hx.2 hd⟩

/-- Let `P` be the uniform probability on `[0, 1]`. (1) `P({x}) = 0` for each `x ∈ [0, 1]`.
(2) For `0 ≤ c ≤ d ≤ 1`, the intervals `(c, d)`, `[c, d)`, `(c, d]` and `[c, d]` all have the
probability `d - c`. (3) Each countable set `C ⊆ [0, 1]` has `P(C) = 0`. In particular,
`P(ℚ ∩ [0, 1]) = 0`. (4) The probability of a union of finitely or countably many pairwise
disjoint intervals is the sum of their lengths.

In Lean: in part 4 the intervals are a sequence of sets `Sₙ` with `(cₙ, dₙ) ⊆ Sₙ ⊆ [cₙ, dₙ]`,
which covers the four kinds of interval. A finite family is a sequence whose other sets are
empty, as `∅ = (0, 0)`. The sum is a `HasSum`. -/
@[book "prop:ps-uniform-consequences"]
theorem IsUniformOnUnit.consequences {P : Measure unitInterval} (hP : IsUniformOnUnit P) :
    (∀ x : unitInterval, P.real {x} = 0) ∧
    (∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ 1 →
      P.real (Subtype.val ⁻¹' Ioo c d) = d - c ∧ P.real (Subtype.val ⁻¹' Ico c d) = d - c ∧
      P.real (Subtype.val ⁻¹' Ioc c d) = d - c ∧ P.real (Subtype.val ⁻¹' Icc c d) = d - c) ∧
    (∀ C : Set unitInterval, C.Countable → P.real C = 0) ∧
    P.real (Subtype.val ⁻¹' range ((↑) : ℚ → ℝ)) = 0 ∧
    ∀ (c d : ℕ → ℝ) (S : ℕ → Set ℝ), (∀ n, 0 ≤ c n ∧ c n ≤ d n ∧ d n ≤ 1) →
      (∀ n, Ioo (c n) (d n) ⊆ S n ∧ S n ⊆ Icc (c n) (d n)) → Pairwise (Disjoint on S) →
      HasSum (fun n => d n - c n) (P.real (Subtype.val ⁻¹' ⋃ n, S n)) := by
  have := hP.1
  -- Part 1.
  have h1 : ∀ x : unitInterval, P.real {x} = 0 := by
    intro x
    have hx : ({x} : Set unitInterval) = Subtype.val ⁻¹' Icc (x : ℝ) x := by
      ext y
      simp [Subtype.ext_iff]
    rw [hx, hP.2 _ _ (unitInterval.nonneg x) le_rfl (unitInterval.le_one x), sub_self]
  have : NullSingletonClass P := ⟨fun x => by
    have h := h1 x
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h
    exact h.resolve_right (measure_ne_top P _)⟩
  -- Part 3.
  have h3 : ∀ C : Set unitInterval, C.Countable → P.real C = 0 := fun C hC => by
    rw [measureReal_def, hC.measure_zero P, ENNReal.toReal_zero]
  -- Part 2, for each set between `(c, d)` and `[c, d]`.
  have h2 : ∀ (c d : ℝ) (S : Set ℝ), 0 ≤ c → c ≤ d → d ≤ 1 → Ioo c d ⊆ S → S ⊆ Icc c d →
      P.real (Subtype.val ⁻¹' S) = d - c := by
    intro c d S hc hcd hd hS1 hS2
    have hIcc := hP.2 c d hc hcd hd
    have hends : P.real (Subtype.val ⁻¹' ({c, d} : Set ℝ)) = 0 :=
      h3 _ ((Set.toFinite _).countable.preimage Subtype.val_injective)
    have hcov : Icc c d ⊆ S ∪ {c, d} := by
      intro x hx
      by_cases hxc : x = c
      · exact Or.inr (Or.inl hxc)
      by_cases hxd : x = d
      · exact Or.inr (Or.inr hxd)
      exact Or.inl (hS1 (prob_mem_Ioo_of_mem_Icc hx hxc hxd))
    apply le_antisymm
    · rw [← hIcc]
      exact measureReal_mono (preimage_mono hS2)
    · calc d - c = P.real (Subtype.val ⁻¹' Icc c d) := hIcc.symm
        _ ≤ P.real (Subtype.val ⁻¹' S ∪ Subtype.val ⁻¹' ({c, d} : Set ℝ)) := by
          rw [← preimage_union]
          exact measureReal_mono (preimage_mono hcov)
        _ ≤ P.real (Subtype.val ⁻¹' S) + P.real (Subtype.val ⁻¹' ({c, d} : Set ℝ)) :=
          measureReal_union_le _ _
        _ = P.real (Subtype.val ⁻¹' S) := by rw [hends, add_zero]
  refine ⟨h1, fun c d hc hcd hd => ⟨?_, ?_, ?_, hP.2 c d hc hcd hd⟩, h3,
    h3 _ ((countable_range _).preimage Subtype.val_injective), ?_⟩
  · exact h2 c d _ hc hcd hd subset_rfl Ioo_subset_Icc_self
  · exact h2 c d _ hc hcd hd Ioo_subset_Ico_self Ico_subset_Icc_self
  · exact h2 c d _ hc hcd hd Ioo_subset_Ioc_self Ioc_subset_Icc_self
  -- Part 4.
  intro c d S hcd hsub hdisj
  have hSm : ∀ n, MeasurableSet (S n) := fun n => by
    have hfin : (S n \ Ioo (c n) (d n)).Finite := by
      refine (Set.toFinite ({c n, d n} : Set ℝ)).subset fun x hx => ?_
      by_contra hne
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      exact hx.2 (prob_mem_Ioo_of_mem_Icc ((hsub n).2 hx.1) hne.1 hne.2)
    rw [← union_sdiff_cancel (hsub n).1]
    exact measurableSet_Ioo.union hfin.measurableSet
  have hm : ∀ n, MeasurableSet (Subtype.val ⁻¹' S n : Set unitInterval) := fun n =>
    measurable_subtype_coe (hSm n)
  have hd' : Pairwise (Disjoint on fun n => (Subtype.val ⁻¹' S n : Set unitInterval)) :=
    fun i j hij => (hdisj hij).preimage _
  have hsum := (isProbabilityFunction_measureReal P).2.2 _ hm hd'
  have heq : (fun n => d n - c n) = fun n => P.real (Subtype.val ⁻¹' S n) := funext fun n =>
    (h2 _ _ _ (hcd n).1 (hcd n).2.1 (hcd n).2.2 (hsub n).1 (hsub n).2).symm
  rw [heq, preimage_iUnion]
  exact hsum

/-! ### Buffon's needle -/

/-- The number of crossings among the needles `(x, θ)` of a list: a needle crosses a line when
`x ≤ (ℓ / 2) sin θ`. As in the loop of the algorithm, the count starts at `h = 0` and adds 1 for
each needle that crosses. -/
noncomputable def buffonHits (l : ℝ) (draws : List (ℝ × ℝ)) : ℕ :=
  draws.foldl (fun h xθ => if xθ.1 ≤ l / 2 * Real.sin xθ.2 then h + 1 else h) 0

/-- Buffon's needle by simulation: given a count `n`, a length `ℓ` and a distance `d ≥ ℓ`, set
`h = 0`; repeat `n` times: draw `x` uniform in `[0, d/2]` and an angle `θ` uniform in
`[0, π/2]`, and if `x ≤ (ℓ / 2) sin θ`, set `h = h + 1`; return the estimate `2 ℓ n / (d h)`
of `π`.

In Lean: the random draws are an input, a list of `n` pairs `(x, θ)`, and `n` is its length.
When no needle crosses, `h = 0` and the division gives 0. -/
@[book "alg:buffon"]
noncomputable def buffonEstimate (l d : ℝ) (draws : List (ℝ × ℝ)) : ℝ :=
  2 * l * draws.length / (d * buffonHits l draws)

/-- The area of the region of the crossings: `∫₀^{π/2} (ℓ / 2) sin θ dθ = ℓ / 2`. -/
theorem buffon_area (l : ℝ) : ∫ θ in (0 : ℝ)..(Real.pi / 2), l / 2 * Real.sin θ = l / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi_div_two]
  ring

/-! ### Vitali sets -/

/-- A Vitali set is a set `V ⊆ [0, 1)` that contains exactly one point of each class: for each
`x ∈ [0, 1)` there is exactly one `v ∈ V` with `x - v ∈ ℚ`. -/
@[book "def:ps-vitali-set"]
def IsVitaliSet (V : Set ℝ) : Prop :=
  V ⊆ Ico 0 1 ∧ ∀ x ∈ Ico (0 : ℝ) 1, ∃! v, v ∈ V ∧ ∃ q : ℚ, x - v = q

/-- The relation `x - y ∈ ℚ` on `ℝ`. -/
def probRatSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ, x - y = q
  iseqv := ⟨fun _ => ⟨0, by simp⟩, fun ⟨q, h⟩ => ⟨-q, by push_cast; linarith⟩,
    fun ⟨q, h⟩ ⟨q', h'⟩ => ⟨q + q', by push_cast; linarith⟩⟩

/-- A Vitali set exists, by the axiom of choice: take the fractional part of a chosen point of
each class. -/
theorem exists_isVitaliSet : ∃ V, IsVitaliSet V := by
  let rep : ℝ → ℝ := fun x => Int.fract (Quotient.out (Quotient.mk probRatSetoid x))
  have hrep : ∀ x, ∃ q : ℚ, x - rep x = q := by
    intro x
    obtain ⟨q, hq⟩ := Quotient.mk_out (s := probRatSetoid) x
    refine ⟨-q + ⌊Quotient.out (Quotient.mk probRatSetoid x)⌋, ?_⟩
    simp only [rep]
    unfold Int.fract
    push_cast
    linarith
  have hrep_eq : ∀ x y : ℝ, (∃ q : ℚ, x - y = q) → rep x = rep y := by
    intro x y h
    simp only [rep]
    rw [Quotient.sound (s := probRatSetoid) h]
  refine ⟨range rep, ?_, fun x _ => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · obtain ⟨q, hq⟩ := hrep x
    refine ⟨rep x, ⟨mem_range_self x, q, hq⟩, ?_⟩
    rintro _ ⟨⟨y, rfl⟩, q', hq'⟩
    obtain ⟨q'', hq''⟩ := hrep y
    exact (hrep_eq x y ⟨q' - q'', by push_cast; linarith⟩).symm

/-- To turn the circle `[0, 1)` by `r`: the point `x` goes to the fractional part of `x + r`. -/
noncomputable def circleTurn (r : ℝ) (A : Set ℝ) : Set ℝ :=
  (fun x => Int.fract (x + r)) '' A

/-- For `x, r ∈ [0, 1)` the turned point is `x + r` when `x + r < 1`, and `x + r - 1`
otherwise, as in the book. -/
theorem fract_add_eq_ite {x r : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1) :
    Int.fract (x + r) = if x + r < 1 then x + r else x + r - 1 := by
  split_ifs with h
  · exact Int.fract_eq_self.2 ⟨by linarith [hx.1, hr.1], h⟩
  · rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith [hx.2, hr.2], 1, by push_cast; ring⟩

theorem circleTurn_subset (r : ℝ) (A : Set ℝ) : circleTurn r A ⊆ Ico 0 1 := by
  rintro _ ⟨x, _, rfl⟩
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- There is no function `P` from the family of all subsets of `[0, 1)` to `[0, 1]` with the
following three properties. (1) `P([0, 1)) = 1`. (2) `P` is countably additive.
(3) `P(A_r) = P(A)` for each `A ⊆ [0, 1)` and each `r ∈ [0, 1)`.

In Lean: `P` is a function on the subsets of `ℝ`, and the conditions speak only of the subsets
of `[0, 1)`. The turned set `A_r` is `circleTurn r A`. -/
@[book "thm:no-uniform-all-subsets"]
theorem no_fair_prob_all_subsets :
    ¬∃ P : Set ℝ → ℝ,
      (∀ A ⊆ Ico (0 : ℝ) 1, 0 ≤ P A ∧ P A ≤ 1) ∧
      P (Ico 0 1) = 1 ∧
      (∀ A : ℕ → Set ℝ, (∀ n, A n ⊆ Ico 0 1) → Pairwise (Disjoint on A) →
        HasSum (fun n => P (A n)) (P (⋃ n, A n))) ∧
      ∀ A ⊆ Ico (0 : ℝ) 1, ∀ r ∈ Ico (0 : ℝ) 1, P (circleTurn r A) = P A := by
  classical
  rintro ⟨P, hbd, huniv, hadd, hturn⟩
  obtain ⟨V, hVsub, hVuniq⟩ := exists_isVitaliSet
  -- The empty set has the probability 0.
  have hempty : P ∅ = 0 := by
    have h := hadd (fun _ => ∅) (fun _ => empty_subset _) (fun _ _ _ => Set.empty_disjoint _)
    simp only [iUnion_empty] at h
    exact (summable_const_iff (P ∅)).1 h.summable
  -- The turns of `V` by different rationals are disjoint.
  have hdisjV : ∀ r s : ℚ, (r : ℝ) ∈ Ico (0 : ℝ) 1 → (s : ℝ) ∈ Ico (0 : ℝ) 1 → r ≠ s →
      Disjoint (circleTurn r V) (circleTurn s V) := by
    intro r s hr hs hrs
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hvw
    have hwv : w = v := (hVuniq v (hVsub hv)).unique ⟨hw, s - r - z, by push_cast; linarith⟩
      ⟨hv, 0, by simp⟩
    subst hwv
    have hz1 : (z : ℝ) < 1 := by linarith [hr.1, hs.2]
    have hz2 : (-1 : ℝ) < z := by linarith [hr.2, hs.1]
    have hz0 : z = 0 := by
      have : z < 1 := by exact_mod_cast hz1
      have : -1 < z := by exact_mod_cast hz2
      omega
    subst hz0
    apply hrs
    exact_mod_cast (by push_cast at hz; linarith : (r : ℝ) = s)
  -- The turns of `V` by the rationals of `[0, 1)` cover `[0, 1)`.
  have hcover : ∀ y ∈ Ico (0 : ℝ) 1, ∃ r : ℚ, (r : ℝ) ∈ Ico (0 : ℝ) 1 ∧ y ∈ circleTurn r V := by
    intro y hy
    obtain ⟨v, ⟨hv, q, hq⟩, _⟩ := hVuniq y hy
    refine ⟨Int.fract q, ?_, v, hv, ?_⟩
    · rw [Rat.cast_fract]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · rw [Rat.cast_fract, Int.fract_eq_iff]
      refine ⟨hy.1, hy.2, -⌊(q : ℝ)⌋, ?_⟩
      unfold Int.fract
      push_cast
      linarith
  -- An enumeration of the rationals.
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℚ) := nonempty_equiv_of_countable
  let B : ℕ → Set ℝ := fun n =>
    if ((e n : ℚ) : ℝ) ∈ Ico (0 : ℝ) 1 then circleTurn (e n) V else ∅
  have hBsub : ∀ n, B n ⊆ Ico 0 1 := fun n => by
    simp only [B]
    split_ifs
    · exact circleTurn_subset _ _
    · exact empty_subset _
  have hBdisj : Pairwise (Disjoint on B) := by
    intro i j hij
    simp only [Function.onFun, B]
    split_ifs with hi hj hj
    · exact hdisjV _ _ hi hj (e.injective.ne hij)
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact Set.empty_disjoint _
  have hBunion : (⋃ n, B n) = Ico 0 1 := by
    apply Subset.antisymm (iUnion_subset hBsub)
    intro y hy
    obtain ⟨r, hr, hyr⟩ := hcover y hy
    refine mem_iUnion.2 ⟨e.symm r, ?_⟩
    simp only [B, Equiv.apply_symm_apply, ite_eq_left hr]
    exact hyr
  have hsum := hadd B hBsub hBdisj
  rw [hBunion, huniv] at hsum
  have hBval : ∀ n, P (B n) = if ((e n : ℚ) : ℝ) ∈ Ico (0 : ℝ) 1 then P V else 0 := fun n => by
    simp only [B]
    split_ifs with h
    · exact hturn V hVsub _ h
    · exact hempty
  simp only [hBval] at hsum
  rcases (hbd V hVsub).1.eq_or_lt with h0 | hpos
  · -- If `P(V) = 0`, the sum is 0.
    simp only [← h0, ite_self] at hsum
    exact zero_ne_one (hasSum_zero.unique hsum)
  · -- If `P(V) > 0`, the terms do not tend to 0, since `[0, 1)` has infinitely many rationals.
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hsum.summable.tendsto_atTop_zero.eventually (gt_mem_nhds hpos))
    apply (Set.Ico_infinite (zero_lt_one' ℚ))
    refine ((Set.finite_Iio N).image e).subset fun q hq => ?_
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    by_contra hge
    have hq' : ((q : ℚ) : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩
    have := hN (e.symm q) (not_lt.1 hge)
    rw [Equiv.apply_symm_apply, ite_eq_left hq'] at this
    exact lt_irrefl _ this

end Math3.P1
