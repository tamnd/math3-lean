/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Math3.Core

/-!
# P3 Chapter 1: Measure foundations

This module states and proves results of Chapter 1 of the volume P3.

* The completion of a probability space, by Mathlib's `Measure.completion`.
* A probability is fixed by its values on a π-system: on `ℝ` by the distribution function, on
  `ℝ^n` by the joint distribution function, and on `{0, 1}^ℕ` by the cylinders.
* Random elements, measurability on a generator, laws and the σ-algebra of a random element.
* The Doob-Dynkin lemma, by Mathlib's `Measurable.exists_eq_measurable_comp`.
* The three kinds of laws on the line.

Not stated here: the three models of coin tossing, the Cantor law, the split of a law into a
discrete, an absolutely continuous and a singular continuous part, the quantile transform, and
the two algorithms of the chapter.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory MeasurableSpace Set
open scoped ENNReal

universe u

section Completion

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The family `F̄` of the sets `A ∪ M`, where `A` is an event and `M` is a subset of a null
event. -/
def pspaceCompletedSets (μ : Measure Ω) : Set (Set Ω) :=
  {s | ∃ A M N : Set Ω, MeasurableSet A ∧ MeasurableSet N ∧ μ N = 0 ∧ M ⊆ N ∧ s = A ∪ M}

/-- The sets `A ∪ M` are the null measurable sets of Mathlib. -/
theorem pspace_mem_completedSets_iff (μ : Measure Ω) (s : Set Ω) :
    s ∈ pspaceCompletedSets μ ↔ NullMeasurableSet s μ := by
  constructor
  · rintro ⟨A, M, N, hA, -, hN, hMN, rfl⟩
    exact hA.nullMeasurableSet.union (NullMeasurableSet.of_null (measure_mono_null hMN hN))
  · intro hs
    obtain ⟨t, hts, ht, hae⟩ := hs.exists_measurable_subset_ae_eq
    refine ⟨t, s \ t, toMeasurable μ (s \ t), ht, measurableSet_toMeasurable _ _, ?_,
      subset_toMeasurable _ _, (union_sdiff_cancel hts).symm⟩
    rw [measure_toMeasurable]
    exact (ae_eq_set.1 hae).2

/-- **Proposition (the completion of a probability space).** Let `(Ω, F, P)` be a probability
space, and let `N` be the family of the subsets of null events. Let `F̄` be the family of the sets
`A ∪ M` with `A ∈ F` and `M ∈ N`, and put `P̄(A ∪ M) = P(A)`. Then: 1. `F̄` is a σ-algebra that
contains `F` and `N`; 2. `P̄` is well defined, and it is a probability on `F̄` that extends `P`;
3. each subset of a `P̄`-null set is in `F̄`, and `P̄` is the only probability on `F̄` that
extends `P`.

In Lean: `F̄` is `pspaceCompletedSets μ`. Its members are the null measurable sets, which are the
measurable sets of the σ-algebra `NullMeasurableSpace Ω μ`, and `P̄` is Mathlib's
`μ.completion`. The uniqueness holds for each measure on `F̄` that agrees with `μ` on `F`. -/
@[book "prop:pspace-complete"]
theorem pspace_complete (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ((∀ s, s ∈ pspaceCompletedSets μ ↔ NullMeasurableSet s μ) ∧
      (∀ s, MeasurableSet s → s ∈ pspaceCompletedSets μ) ∧
      (∀ M N : Set Ω, MeasurableSet N → μ N = 0 → M ⊆ N → M ∈ pspaceCompletedSets μ)) ∧
    ((∀ A M N : Set Ω, MeasurableSet A → MeasurableSet N → μ N = 0 → M ⊆ N →
        μ.completion (A ∪ M) = μ A) ∧
      IsProbabilityMeasure μ.completion ∧ (∀ s, MeasurableSet s → μ.completion s = μ s)) ∧
    ((∀ s t : Set Ω, t ⊆ s → μ.completion s = 0 → NullMeasurableSet t μ) ∧
      ∀ ν : Measure (NullMeasurableSpace Ω μ), (∀ s : Set Ω, MeasurableSet s → ν s = μ s) →
        ν = μ.completion) := by
  refine ⟨⟨pspace_mem_completedSets_iff μ, fun s hs => ?_, fun M N hN hN0 hMN => ?_⟩,
    ⟨fun A M N _ _ hN0 hMN => ?_, ⟨?_⟩, fun s _ => Measure.completion_apply μ s⟩,
    fun s t hts hs => ?_, fun ν hν => ?_⟩
  · exact ⟨s, ∅, ∅, hs, MeasurableSet.empty, measure_empty, subset_rfl, (union_empty s).symm⟩
  · exact ⟨∅, M, N, MeasurableSet.empty, hN, hN0, hMN, (empty_union M).symm⟩
  · exact (Measure.completion_apply μ (A ∪ M)).trans (measure_congr
      (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (measure_mono_null hMN hN0))))
  · exact (Measure.completion_apply μ univ).trans measure_univ
  · rw [Measure.completion_apply] at hs
    exact NullMeasurableSet.of_null (measure_mono_null hts hs)
  · ext s hs
    have hs' : NullMeasurableSet (α := Ω) s μ := hs
    obtain ⟨t, hts, ht, htae⟩ := hs'.exists_measurable_subset_ae_eq
    obtain ⟨w, hsw, hw, hwae⟩ := hs'.exists_measurable_superset_ae_eq
    refine Eq.trans ?_ (Measure.completion_apply μ s).symm
    apply le_antisymm
    · calc ν s ≤ ν w := measure_mono hsw
        _ = μ w := hν w hw
        _ = μ s := measure_congr hwae
    · calc μ s = μ t := (measure_congr htae).symm
        _ = ν t := (hν t ht).symm
        _ ≤ ν s := measure_mono hts

end Completion

section LawUnique

/-- Two probabilities that agree on a π-system that generates the σ-algebra are equal. -/
theorem pspace_law_unique_of_isPiSystem {E : Type*} [mE : MeasurableSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {P : Set (Set E)} (hP : IsPiSystem P)
    (hgen : generateFrom P = mE) (h : ∀ A ∈ P, μ A = ν A) : μ = ν :=
  ext_of_generate_finite P hgen.symm hP h (by simp)

/-- Two probabilities on `ℝ^n` with the same joint distribution function are equal. -/
theorem pspace_law_unique_pi {n : ℕ} {μ ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ x, μ (Iic x) = ν (Iic x)) : μ = ν := by
  refine pspace_law_unique_of_isPiSystem (P := pi univ '' pi univ fun _ => range Iic)
    (IsPiSystem.pi fun _ => isPiSystem_Iic) ?_ ?_
  · refine generateFrom_eq_pi (fun _ => ?_) fun _ => ?_
    · rw [← borel_eq_generateFrom_Iic]
      exact BorelSpace.measurable_eq.symm
    · refine ⟨fun k : ℕ => Iic (k : ℝ), fun k => mem_range_self _, ?_⟩
      exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨⌈x⌉₊, Nat.le_ceil x⟩
  · rintro _ ⟨s, hs, rfl⟩
    choose x hx using fun i => hs i (mem_univ i)
    have hsx : s = fun i => Iic (x i) := funext fun i => (hx i).symm
    subst hsx
    rw [pi_univ_Iic]
    exact h x

/-- The cylinder `C(a_1, …, a_n)` of the coin sequences that start with `a_1, …, a_n`. -/
def pspaceCylinder {n : ℕ} (a : Fin n → Bool) : Set (ℕ → Bool) :=
  {ω | ∀ i : Fin n, ω i = a i}

/-- Two probabilities on `{0, 1}^ℕ` that agree on the cylinders are equal. -/
theorem pspace_law_unique_bool {μ ν : Measure (ℕ → Bool)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ n (a : Fin n → Bool), μ (pspaceCylinder a) = ν (pspaceCylinder a)) : μ = ν := by
  let P : Set (Set (ℕ → Bool)) := insert ∅ {s | ∃ n, ∃ a : Fin n → Bool, s = pspaceCylinder a}
  refine pspace_law_unique_of_isPiSystem (P := P) ?_ ?_ ?_
  · refine IsPiSystem.insert_empty ?_
    rintro _ ⟨n, a, rfl⟩ _ ⟨m, b, rfl⟩ ⟨ω, hωa, hωb⟩
    refine ⟨max n m, fun i => ω i, ?_⟩
    ext x
    simp only [pspaceCylinder, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨ha, hb⟩ i
      rcases lt_max_iff.1 i.2 with hi | hi
      · exact (ha ⟨i, hi⟩).trans (hωa ⟨i, hi⟩).symm
      · exact (hb ⟨i, hi⟩).trans (hωb ⟨i, hi⟩).symm
    · intro hx
      exact ⟨fun i => (hx ⟨i, lt_max_of_lt_left i.2⟩).trans (hωa i),
        fun i => (hx ⟨i, lt_max_of_lt_right i.2⟩).trans (hωb i)⟩
  · apply le_antisymm
    · refine generateFrom_le ?_
      rintro _ (rfl | ⟨n, a, rfl⟩)
      · exact MeasurableSet.empty
      · have hcyl : pspaceCylinder a = ⋂ i : Fin n, (fun ω : ℕ → Bool => ω i) ⁻¹' {a i} := by
          ext ω
          simp [pspaceCylinder]
        rw [hcyl]
        exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)
    · refine iSup_le fun k => MeasurableSpace.comap_le_iff_le_map.2 ?_
      intro s _
      change MeasurableSet[generateFrom P] ((fun ω : ℕ → Bool => ω k) ⁻¹' s)
      have hb : ∀ b : Bool, MeasurableSet[generateFrom P] {ω : ℕ → Bool | ω k = b} := by
        intro b
        have hU : MeasurableSet[generateFrom P]
            (⋃ (a : Fin (k + 1) → Bool) (_ : a (Fin.last k) = b), pspaceCylinder a) :=
          MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ =>
            measurableSet_generateFrom (Or.inr ⟨k + 1, a, rfl⟩)
        convert hU using 1
        ext ω
        simp only [mem_iUnion, pspaceCylinder, mem_ofPred_eq, exists_prop]
        constructor
        · rintro rfl
          exact ⟨fun i => ω i, rfl, fun i => rfl⟩
        · rintro ⟨a, rfl, ha⟩
          exact ha (Fin.last k)
      have hpre : (fun ω : ℕ → Bool => ω k) ⁻¹' s = ⋃ b ∈ s, {ω : ℕ → Bool | ω k = b} := by
        ext ω
        simp
      rw [hpre]
      exact MeasurableSet.biUnion s.to_countable fun b _ => hb b
  · rintro _ (rfl | ⟨n, a, rfl⟩)
    · simp
    · exact h n a

/-- **Theorem (a probability is fixed on a π-system).** Let `μ` and `ν` be probabilities on a
measurable space `(E, ℰ)`, and let `𝒫` be a π-system with `σ(𝒫) = ℰ`. If `μ(A) = ν(A)` for every
`A ∈ 𝒫`, then `μ = ν` on `ℰ`. In particular: 1. two probabilities on the Borel sets of `ℝ` with
the same distribution function are equal; 2. two probabilities on the Borel sets of `ℝ^n` with
the same joint distribution function are equal; 3. two probabilities on the product σ-algebra of
`{0, 1}^ℕ` that agree on the cylinder sets are equal.

In Lean: the general part is `ext_of_generate_finite`. The distribution function of `μ` at `x` is
`μ (Iic x)`, also on `ℝ^n` with the product order, and the cylinders are `pspaceCylinder a`. -/
@[book "thm:pspace-law-unique"]
theorem pspace_law_unique :
    (∀ {E : Type u} [mE : MeasurableSpace E] (μ ν : Measure E) [IsProbabilityMeasure μ]
      [IsProbabilityMeasure ν] (P : Set (Set E)), IsPiSystem P → generateFrom P = mE →
        (∀ A ∈ P, μ A = ν A) → μ = ν) ∧
    (∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ x, μ (Iic x) = ν (Iic x)) → μ = ν) ∧
    (∀ (n : ℕ) (μ ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ x, μ (Iic x) = ν (Iic x)) → μ = ν) ∧
    (∀ (μ ν : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ n (a : Fin n → Bool), μ (pspaceCylinder a) = ν (pspaceCylinder a)) → μ = ν) :=
  ⟨fun _ _ _ _ _ hP hgen h => pspace_law_unique_of_isPiSystem hP hgen h,
    fun μ ν _ _ h => Measure.ext_of_Iic μ ν h,
    fun _ _ _ _ _ h => pspace_law_unique_pi h,
    fun _ _ _ _ h => pspace_law_unique_bool h⟩

end LawUnique

section Laws

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- **Definition (random element).** Let `(Ω, F, P)` be a probability space and `(E, ℰ)` a
measurable space. A random element of `E` is a map `X : Ω → E` with `X⁻¹(B) ∈ F` for every
`B ∈ ℰ`.

In Lean: the condition on the preimages. It is Mathlib's `Measurable X`
(`pspaceRandomElement_iff`). -/
@[book "def:pspace-random-element"]
def pspaceRandomElement (X : Ω → E) : Prop :=
  ∀ B : Set E, MeasurableSet B → MeasurableSet (X ⁻¹' B)

theorem pspaceRandomElement_iff {X : Ω → E} : pspaceRandomElement X ↔ Measurable X :=
  Iff.rfl

/-- **Proposition (measurability on a generator).** Let `ℰ = σ(𝒞)` for a family `𝒞` of subsets
of `E`. A map `X : Ω → E` is a random element of `E` if and only if `X⁻¹(C) ∈ F` for every
`C ∈ 𝒞`. -/
@[book "prop:pspace-measurable-generator"]
theorem pspace_measurable_generator {E' : Type*} [mE : MeasurableSpace E'] {C : Set (Set E')}
    (hC : mE = generateFrom C) (X : Ω → E') :
    pspaceRandomElement X ↔ ∀ c ∈ C, MeasurableSet (X ⁻¹' c) := by
  constructor
  · intro h c hc
    exact h c (by rw [hC]; exact measurableSet_generateFrom hc)
  · intro h
    have hm := measurable_generateFrom (α := Ω) h
    rw [← hC] at hm
    exact hm

/-- **Definition (law).** The law of a random element `X` of `(E, ℰ)` is the probability `μ_X`
on `ℰ` given by `μ_X(B) = P(X ∈ B) = P(X⁻¹(B))` for `B ∈ ℰ`. Two random elements `X` and `Y` of
`E`, perhaps on different probability spaces, are equal in law if `μ_X = μ_Y`, and we write
`X =ᵈ Y`.

In Lean: the image measure `P.map X`. Equality in law of `X` on `(Ω, P)` and `Y` on `(Ω', Q)` is
`pspaceLaw P X = pspaceLaw Q Y`. For a measurable `X` the formula for `μ_X(B)` is `pspaceLaw_apply`,
and `μ_X` is a probability by `pspaceLaw_isProbabilityMeasure`. -/
@[book "def:pspace-law"]
noncomputable def pspaceLaw (P : Measure Ω) (X : Ω → E) : Measure E :=
  P.map X

theorem pspaceLaw_apply (P : Measure Ω) {X : Ω → E} (hX : Measurable X) {B : Set E}
    (hB : MeasurableSet B) : pspaceLaw P X B = P (X ⁻¹' B) :=
  Measure.map_apply hX hB

theorem pspaceLaw_isProbabilityMeasure (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → E}
    (hX : Measurable X) : IsProbabilityMeasure (pspaceLaw P X) :=
  (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance

/-- **Definition (the σ-algebra of a random element).** Let `X` be a random element of `(E, ℰ)`.
The family `σ(X) = {X⁻¹(B) : B ∈ ℰ}` is the σ-algebra generated by `X`. For a family `(X_i)` of
random elements, `σ(X_i : i ∈ I)` is the σ-algebra generated by the union of the `σ(X_i)`.

In Lean: `σ(X)` is Mathlib's `MeasurableSpace.comap X`, whose sets are the preimages
(`pspaceSigma_measurableSet_iff`), and the σ-algebra of a family is `pspaceSigmaFamily`. -/
@[book "def:pspace-generated", instance_reducible]
def pspaceSigma {Ω' : Type*} (X : Ω' → E) : MeasurableSpace Ω' :=
  MeasurableSpace.comap X ‹_›

theorem pspaceSigma_measurableSet_iff {Ω' : Type*} (X : Ω' → E) (A : Set Ω') :
    MeasurableSet[pspaceSigma X] A ↔ ∃ B, MeasurableSet B ∧ X ⁻¹' B = A :=
  MeasurableSpace.measurableSet_comap

/-- The σ-algebra generated by a family of random elements. -/
@[instance_reducible]
def pspaceSigmaFamily {Ω' ι : Type*} {F : ι → Type*} [∀ i, MeasurableSpace (F i)]
    (X : ∀ i, Ω' → F i) : MeasurableSpace Ω' :=
  ⨆ i, pspaceSigma (X i)

/-- **Theorem (Doob-Dynkin lemma).** Let `X` be a random element of `(E, ℰ)` and `Y` a random
variable on the same space. Then `Y` is `σ(X)`-measurable if and only if `Y = g(X)` for a
measurable function `g : E → ℝ`. -/
@[book "thm:pspace-doob-dynkin"]
theorem pspace_doob_dynkin {Ω' : Type*} (X : Ω' → E) (Y : Ω' → ℝ) :
    Measurable[pspaceSigma X] Y ↔ ∃ g : E → ℝ, Measurable g ∧ Y = g ∘ X := by
  constructor
  · intro h
    exact h.exists_eq_measurable_comp
  · rintro ⟨g, hg, rfl⟩
    exact hg.comp (comap_measurable X)

end Laws

section Kinds

/-- The three kinds of laws on the line. -/
inductive PspaceLawKind
  /-- A discrete law. -/
  | discrete
  /-- An absolutely continuous law. -/
  | absolutelyContinuous
  /-- A singular continuous law. -/
  | singularContinuous

/-- **Definition (three kinds of laws).** Let `μ` be a finite measure on the Borel sets of `ℝ`,
and let `λ` be Lebesgue measure. 1. The measure `μ` is discrete if `μ(ℝ \ A) = 0` for a countable
set `A`. 2. The measure `μ` is absolutely continuous if `μ(B) = 0` for each Borel set `B` with
`λ(B) = 0`. 3. The measure `μ` is singular continuous if `μ({x}) = 0` for each `x` and
`μ(ℝ \ N) = 0` for a Borel set `N` with `λ(N) = 0`. A probability of the third kind is a singular
continuous law.

In Lean: `pspaceIsKind μ k` says that `μ` is of the kind `k`. The second kind is Mathlib's
`μ ≪ volume`. -/
@[book "def:pspace-singular-law"]
def pspaceIsKind (μ : Measure ℝ) : PspaceLawKind → Prop
  | .discrete => ∃ A : Set ℝ, A.Countable ∧ μ Aᶜ = 0
  | .absolutelyContinuous => ∀ B : Set ℝ, MeasurableSet B → volume B = 0 → μ B = 0
  | .singularContinuous =>
      (∀ x, μ {x} = 0) ∧ ∃ N : Set ℝ, MeasurableSet N ∧ volume N = 0 ∧ μ Nᶜ = 0

theorem pspaceIsKind_absolutelyContinuous_iff (μ : Measure ℝ) :
    pspaceIsKind μ .absolutelyContinuous ↔ μ ≪ volume :=
  ⟨fun h => Measure.AbsolutelyContinuous.mk h, fun h _ _ hB => h hB⟩

end Kinds

end Math3.P3
