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
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.InfinitePi
import Math3.Core
import Math3.P1.Ch03RandomVariables

/-!
# P3 Chapter 1: Measure foundations

This module states and proves results of Chapter 1 of the volume P3.

* The completion of a probability space, by Mathlib's `Measure.completion`.
* A probability is fixed by its values on a π-system: on `ℝ` by the distribution function, on
  `ℝ^n` by the joint distribution function, and on `{0, 1}^ℕ` by the cylinders.
* Random elements, measurability on a generator, laws and the σ-algebra of a random element.
* The Doob-Dynkin lemma, by Mathlib's `Measurable.exists_eq_measurable_comp`.
* The three kinds of laws on the line.
* The three models of coin tossing: the binary digits carry Lebesgue measure on `[0, 1)` to the
  fair coin law, the only probability with the masses `2^{-n}` on the cylinders.
* The Cantor law: it lives on the Cantor set, a Lebesgue null set, and it has no atoms.
* The split of a law into a discrete, an absolutely continuous and a singular continuous part,
  and its uniqueness, by Mathlib's Lebesgue decomposition.
* The quantile transform, by P1's `rv_quantile_transform`, and an independent sequence with
  given laws on `[0, 1)`, by Mathlib's product measure `Measure.infinitePi`.

Not stated here: the distribution function, the mean and the variance of the Cantor law, and the
two algorithms of the chapter, `alg:pspace-cantor` and `alg:pspace-quantile`, which are programs
that sample from a law and state no claim to prove.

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

section ThreeModels

/-- The binary digits `D(x) = (d_1(x), d_2(x), …)` of a real number `x`, with `d_n(x) = 1` as
`true` and `d_n(x) = 0` as `false`. The digit `d_{i+1}(x) = ⌊2^{i+1} x⌋ mod 2` sits at index
`i`. -/
noncomputable def pspaceDigits (x : ℝ) : ℕ → Bool :=
  fun i ↦ decide (Real.digits x 2 i = 1)

theorem pspace_measurable_digits : Measurable pspaceDigits := by
  refine Measurable.of_eval fun i ↦ ?_
  have h : (fun x : ℝ ↦ pspaceDigits x i) =
      (fun m : ℕ ↦ decide ((Fin.ofNat 2 m : Fin 2) = 1)) ∘
        fun x : ℝ ↦ ⌊x * ((2 : ℕ) : ℝ) ^ (i + 1)⌋₊ := rfl
  rw [h]
  exact measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_id.mul_const _))

/-- The fair coin law `P_A(A) = λ(D⁻¹(A) ∩ [0, 1))` on `{0, 1}^ℕ`. -/
noncomputable def pspaceCoinLaw : Measure (ℕ → Bool) :=
  (volume.restrict (Ico (0 : ℝ) 1)).map pspaceDigits

theorem pspace_isProbabilityMeasure_Ico : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

/-- The fair coin law is a probability. -/
instance pspace_isProbabilityMeasure_coinLaw : IsProbabilityMeasure pspaceCoinLaw := by
  have := pspace_isProbabilityMeasure_Ico
  exact (Measure.isProbabilityMeasure_map_iff pspace_measurable_digits.aemeasurable).2
    inferInstance

theorem pspace_coinLaw_apply {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    pspaceCoinLaw A = volume (pspaceDigits ⁻¹' A ∩ Ico 0 1) := by
  rw [pspaceCoinLaw, Measure.map_apply pspace_measurable_digits hA,
    Measure.restrict_apply (pspace_measurable_digits hA)]

theorem pspace_measurableSet_cylinder {n : ℕ} (a : Fin n → Bool) :
    MeasurableSet (pspaceCylinder a) := by
  have hcyl : pspaceCylinder a = ⋂ i : Fin n, (fun ω : ℕ → Bool => ω i) ⁻¹' {a i} := by
    ext ω
    simp [pspaceCylinder]
  rw [hcyl]
  exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)

theorem pspace_coinLaw_cylinder_le {n : ℕ} (a : Fin n → Bool) :
    pspaceCoinLaw (pspaceCylinder a) ≤ ENNReal.ofReal ((2 ^ n)⁻¹) := by
  let d : ℕ → Fin 2 := fun i ↦ if h : i < n then (if a ⟨i, h⟩ then 1 else 0) else 0
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i := ⟨_, rfl⟩
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hsub : pspaceDigits ⁻¹' pspaceCylinder a ∩ Ico 0 1 ⊆ Ico S (S + (2 ^ n)⁻¹) := by
    rintro x ⟨hx, hx01⟩
    have hx' : ∀ j : Fin n, pspaceDigits x j = a j := hx
    have hdig : ∀ i ∈ Finset.range n,
        Real.ofDigitsTerm (Real.digits x 2) i = Real.ofDigitsTerm d i := by
      intro i hi
      have hi' : i < n := Finset.mem_range.1 hi
      have hxi : decide (Real.digits x 2 i = 1) = a ⟨i, hi'⟩ := hx' ⟨i, hi'⟩
      have hdi : Real.digits x 2 i = d i := by
        simp only [d, hi', ↓reduceDIte]
        revert hxi
        generalize Real.digits x 2 i = e
        generalize a ⟨i, hi'⟩ = c
        cases c <;> fin_cases e <;> decide
      simp only [Real.ofDigitsTerm, hdi]
    have hsum : ∑ i ∈ Finset.range n, Real.ofDigitsTerm (Real.digits x 2) i = S := by
      rw [hS]
      exact Finset.sum_congr rfl hdig
    have hfl : (2 : ℝ) ^ n * S = ⌊(2 : ℝ) ^ n * x⌋₊ := by
      have h := Real.ofDigits_digits_sum_eq (b := 2) hx01 n
      rw [hsum] at h
      exact_mod_cast h
    have hxn : 0 ≤ (2 : ℝ) ^ n * x := mul_nonneg h2.le hx01.1
    have hlo : (2 : ℝ) ^ n * S ≤ 2 ^ n * x := by
      rw [hfl]
      exact Nat.floor_le hxn
    have hhi : (2 : ℝ) ^ n * x < 2 ^ n * (S + (2 ^ n)⁻¹) := by
      rw [mul_add, mul_inv_cancel₀ h2.ne', hfl]
      exact Nat.lt_floor_add_one _
    exact ⟨le_of_mul_le_mul_left hlo h2, lt_of_mul_lt_mul_left hhi h2.le⟩
  calc pspaceCoinLaw (pspaceCylinder a)
      = volume (pspaceDigits ⁻¹' pspaceCylinder a ∩ Ico 0 1) :=
        pspace_coinLaw_apply (pspace_measurableSet_cylinder a)
    _ ≤ volume (Ico S (S + (2 ^ n)⁻¹)) := measure_mono hsub
    _ = ENNReal.ofReal ((2 ^ n)⁻¹) := by rw [Real.volume_Ico, add_sub_cancel_left]

theorem pspace_coinLaw_cylinder {n : ℕ} (a : Fin n → Bool) :
    pspaceCoinLaw (pspaceCylinder a) = (2 ^ n)⁻¹ := by
  have hdisj : Pairwise (Function.onFun Disjoint fun b : Fin n → Bool ↦ pspaceCylinder b) := by
    intro b c hbc
    refine Set.disjoint_left.2 fun ω h1 h2 ↦ hbc (funext fun i ↦ ?_)
    have h1' : ∀ j : Fin n, ω j = b j := h1
    have h2' : ∀ j : Fin n, ω j = c j := h2
    exact (h1' i).symm.trans (h2' i)
  have hU : (⋃ b : Fin n → Bool, pspaceCylinder b) = univ :=
    eq_univ_of_forall fun ω ↦
      mem_iUnion.2 ⟨fun i ↦ ω i, show ∀ i : Fin n, ω i = ω i from fun _ ↦ rfl⟩
  have hsum : ∑ b : Fin n → Bool, pspaceCoinLaw.real (pspaceCylinder b) = 1 := by
    rw [← measureReal_iUnion_fintype (μ := pspaceCoinLaw) hdisj
      (fun b ↦ pspace_measurableSet_cylinder b) (fun _ ↦ measure_ne_top _ _), hU, probReal_univ]
  have hle : ∀ b : Fin n → Bool, pspaceCoinLaw.real (pspaceCylinder b) ≤ (2 ^ n)⁻¹ :=
    fun b ↦ ENNReal.toReal_le_of_le_ofReal (by positivity) (pspace_coinLaw_cylinder_le b)
  have hconst : ∑ _b : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have heq := (Finset.sum_eq_sum_iff_of_le fun b _ ↦ hle b).1 (hsum.trans hconst.symm) a
    (Finset.mem_univ a)
  rw [← ENNReal.ofReal_toReal (measure_ne_top pspaceCoinLaw (pspaceCylinder a))]
  change ENNReal.ofReal (pspaceCoinLaw.real (pspaceCylinder a)) = _
  rw [heq, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat]

/-- **Proposition (the digits carry the uniform law to the product law).** The map
`D : [0, 1) → {0, 1}^ℕ` is measurable from the Borel sets to `F_A`. The formula
`P_A(A) = λ(D⁻¹(A))` for `A ∈ F_A` defines a probability on `F_A` with
`P_A(C(a_1, …, a_n)) = 2^{-n}`, and it is the only one.

In Lean: `D` is `pspaceDigits`, defined and measurable on all of `ℝ`, and `P_A` is
`pspaceCoinLaw`, the image of Lebesgue measure on `[0, 1)` under `D`. The cylinders are
`pspaceCylinder a`. -/
@[book "prop:pspace-three-models"]
theorem pspace_three_models :
    Measurable pspaceDigits ∧
    (∀ A : Set (ℕ → Bool), MeasurableSet A →
      pspaceCoinLaw A = volume (pspaceDigits ⁻¹' A ∩ Ico 0 1)) ∧
    IsProbabilityMeasure pspaceCoinLaw ∧
    (∀ n (a : Fin n → Bool), pspaceCoinLaw (pspaceCylinder a) = (2 ^ n)⁻¹) ∧
    ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ →
      (∀ n (a : Fin n → Bool), μ (pspaceCylinder a) = (2 ^ n)⁻¹) → μ = pspaceCoinLaw :=
  ⟨pspace_measurable_digits, fun _ hA ↦ pspace_coinLaw_apply hA, inferInstance,
    fun _ a ↦ pspace_coinLaw_cylinder a,
    fun _ _ h ↦ pspace_law_unique_bool fun n a ↦ (h n a).trans (pspace_coinLaw_cylinder a).symm⟩

end ThreeModels

section CantorLaw

/-- The Cantor variable `C = ∑_j 2 b_j / 3^j` of a coin sequence `b`, with `b_j = 1` as `true`. -/
noncomputable def pspaceCantor (ω : ℕ → Bool) : ℝ :=
  Real.ofDigits fun i ↦ cond (ω i) (2 : Fin 3) 0

theorem pspace_measurable_cantor : Measurable pspaceCantor :=
  (Real.continuous_ofDigits.comp (continuous_pi fun i ↦
    (continuous_of_discreteTopology (f := fun b : Bool ↦ cond b (2 : Fin 3) 0)).comp
      (continuous_apply i))).measurable

theorem pspace_coinLaw_singleton (ω₀ : ℕ → Bool) : pspaceCoinLaw {ω₀} = 0 := by
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)) fun k ↦ ?_)
  calc pspaceCoinLaw {ω₀} ≤ pspaceCoinLaw (pspaceCylinder fun i : Fin k ↦ ω₀ i) :=
        measure_mono fun ω hω ↦ by simp [mem_singleton_iff.1 hω, pspaceCylinder]
    _ = 2⁻¹ ^ k := by rw [pspace_coinLaw_cylinder, ENNReal.inv_pow]

theorem pspace_cantor_injective : Function.Injective pspaceCantor := by
  intro ω ω' h
  have hd := ofDigits_zero_two_sequence_unique
    (fun n ↦ show cond (ω n) (2 : Fin 3) 0 ≠ 1 by cases ω n <;> decide)
    (fun n ↦ show cond (ω' n) (2 : Fin 3) 0 ≠ 1 by cases ω' n <;> decide) h
  funext n
  have h1 : cond (ω n) (2 : Fin 3) 0 = cond (ω' n) 2 0 := congrFun hd n
  revert h1
  cases ω n <;> cases ω' n <;> decide

theorem pspace_cantor_atom (x : ℝ) : pspaceCoinLaw (pspaceCantor ⁻¹' {x}) = 0 := by
  have : NullSingletonClass pspaceCoinLaw := ⟨pspace_coinLaw_singleton⟩
  exact Set.Subsingleton.measure_zero (fun ω hω ω' hω' ↦ pspace_cantor_injective
    ((show pspaceCantor ω = x from hω).trans (show pspaceCantor ω' = x from hω').symm)) _

theorem pspace_volume_preCantorSet_le (n : ℕ) :
    volume (preCantorSet n) ≤ ENNReal.ofReal ((2 / 3) ^ n) := by
  induction n with
  | zero => rw [preCantorSet_zero, Real.volume_Icc, pow_zero, sub_zero]
  | succ n ih =>
    have h1 : (fun x : ℝ ↦ x / 3) = AffineMap.homothety (0 : ℝ) (1 / 3 : ℝ) := by
      funext x
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      ring
    have h2 : (fun x : ℝ ↦ (2 + x) / 3) = AffineMap.homothety (1 : ℝ) (1 / 3 : ℝ) := by
      funext x
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      ring
    have h3 : ENNReal.ofReal |(1 / 3 : ℝ) ^ Module.finrank ℝ ℝ| = ENNReal.ofReal (1 / 3) := by
      rw [Module.finrank_self, pow_one, abs_of_pos (by norm_num)]
    rw [preCantorSet_succ, h1, h2]
    calc volume (AffineMap.homothety (0 : ℝ) (1 / 3 : ℝ) '' preCantorSet n ∪
          AffineMap.homothety (1 : ℝ) (1 / 3 : ℝ) '' preCantorSet n)
        ≤ volume (AffineMap.homothety (0 : ℝ) (1 / 3 : ℝ) '' preCantorSet n) +
          volume (AffineMap.homothety (1 : ℝ) (1 / 3 : ℝ) '' preCantorSet n) :=
          measure_union_le _ _
      _ = ENNReal.ofReal (1 / 3) * volume (preCantorSet n) +
          ENNReal.ofReal (1 / 3) * volume (preCantorSet n) := by
          rw [Measure.addHaar_image_homothety, Measure.addHaar_image_homothety, h3]
      _ ≤ ENNReal.ofReal (1 / 3) * ENNReal.ofReal ((2 / 3) ^ n) +
          ENNReal.ofReal (1 / 3) * ENNReal.ofReal ((2 / 3) ^ n) := by gcongr
      _ = ENNReal.ofReal ((2 / 3) ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring

theorem pspace_volume_cantorSet : volume cantorSet = 0 := by
  have ht := ENNReal.tendsto_ofReal
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num))
  rw [ENNReal.ofReal_zero] at ht
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' ht fun n ↦
    (measure_mono (iInter_subset _ n)).trans (pspace_volume_preCantorSet_le n))

/-- **Proposition (the Cantor law).** Let `C = ∑_j 2 b_j / 3^j` for fair coin flips `b_j`, and
let `K` be the Cantor set. 1. `P(C ∈ K) = 1`, and `λ(K) = 0`. 2. `P(C = x) = 0` for each real
`x`. 3. The distribution function of `C` is the Cantor function `G`. 4. `E[C] = 1/2` and
`Var(C) = 1/8`. So the Cantor law is a singular continuous law.

In Lean: the coin flips are the coordinates of `{0, 1}^ℕ` under the fair coin law
`pspaceCoinLaw`, `C` is `pspaceCantor` and `K` is Mathlib's `cantorSet`. The last clause says that
the law of `C` is of the kind `.singularContinuous`.

Partial: Parts 1 and 2 are proved, and so is the last sentence. Parts 3 and 4, the Cantor
function as the distribution function and the mean and the variance, are not proved in Lean. -/
@[book "prop:pspace-cantor-law"]
theorem pspace_cantor_law :
    Measurable pspaceCantor ∧
    (pspaceCoinLaw (pspaceCantor ⁻¹' cantorSet) = 1 ∧ volume cantorSet = 0) ∧
    (∀ x, pspaceCoinLaw (pspaceCantor ⁻¹' {x}) = 0) ∧
    pspaceIsKind (pspaceCoinLaw.map pspaceCantor) .singularContinuous := by
  have hpre : pspaceCantor ⁻¹' cantorSet = univ :=
    eq_univ_of_forall fun ω ↦ ofDigits_bool_to_fin_three_mem_cantorSet ω
  refine ⟨pspace_measurable_cantor, ⟨by rw [hpre, measure_univ], pspace_volume_cantorSet⟩,
    pspace_cantor_atom, ?_⟩
  simp only [pspaceIsKind]
  refine ⟨fun x ↦ ?_, cantorSet, isClosed_cantorSet.measurableSet, pspace_volume_cantorSet, ?_⟩
  · rw [Measure.map_apply pspace_measurable_cantor (measurableSet_singleton x)]
    exact pspace_cantor_atom x
  · rw [Measure.map_apply pspace_measurable_cantor isClosed_cantorSet.measurableSet.compl,
      preimage_compl, hpre, compl_univ, measure_empty]

end CantorLaw

section Decomposition

/-- `μ = μ_d + μ_ac + μ_sc` with `μ_d` discrete, `μ_ac` absolutely continuous and `μ_sc` singular
continuous. -/
def pspaceIsDecomposition (μ μd μac μsc : Measure ℝ) : Prop :=
  μ = μd + μac + μsc ∧ pspaceIsKind μd .discrete ∧ pspaceIsKind μac .absolutelyContinuous ∧
    pspaceIsKind μsc .singularContinuous

theorem pspace_measure_add_left_cancel {α : Type*} [MeasurableSpace α] {μ ν ρ : Measure α}
    [IsFiniteMeasure μ] (h : μ + ν = μ + ρ) : ν = ρ := by
  ext t _
  have h1 := congrArg (fun m : Measure α ↦ m t) h
  simp only [add_apply] at h1
  exact (ENNReal.add_right_inj (measure_ne_top μ t)).1 h1

theorem pspace_countable_atoms (μ : Measure ℝ) [IsFiniteMeasure μ] :
    {x : ℝ | 0 < μ {x}}.Countable :=
  Measure.countable_meas_pos_of_disjoint_iUnion (As := fun x : ℝ ↦ ({x} : Set ℝ))
    (fun _ ↦ measurableSet_singleton _) fun _ _ hxy ↦ Set.disjoint_singleton.2 hxy

theorem pspace_decomposition_exists (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    pspaceIsDecomposition μ (μ.restrict {x | 0 < μ {x}})
      (volume.withDensity ((μ.restrict {x | 0 < μ {x}}ᶜ).rnDeriv volume))
      ((μ.restrict {x | 0 < μ {x}}ᶜ).singularPart volume) := by
  have hPc := pspace_countable_atoms μ
  set P : Set ℝ := {x | 0 < μ {x}}
  have hPm : MeasurableSet P := hPc.measurableSet
  set ν := μ.restrict Pᶜ
  simp only [pspaceIsDecomposition, pspaceIsKind]
  refine ⟨?_, ⟨P, hPc, ?_⟩, fun B _ hB ↦ withDensity_absolutelyContinuous _ _ hB, fun x ↦ ?_,
    ?_⟩
  · calc μ = μ.restrict P + ν := (Measure.restrict_add_restrict_compl hPm).symm
      _ = μ.restrict P + (ν.singularPart volume + volume.withDensity (ν.rnDeriv volume)) := by
          rw [← Measure.haveLebesgueDecomposition_add ν volume]
      _ = μ.restrict P + volume.withDensity (ν.rnDeriv volume) + ν.singularPart volume := by
          rw [add_comm (ν.singularPart volume), add_assoc]
  · rw [Measure.restrict_apply hPm.compl, compl_inter_self, measure_empty]
  · refine nonpos_iff_eq_zero.1
      ((Measure.le_iff'.1 (Measure.singularPart_le ν volume) {x}).trans ?_)
    change μ.restrict Pᶜ {x} ≤ 0
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hx : x ∈ P
    · exact ((congrArg μ (singleton_inter_eq_empty.2 fun h ↦ absurd hx h)).trans
        measure_empty).le
    · have hx' : ¬ 0 < μ {x} := hx
      exact (measure_mono inter_subset_left).trans (not_lt.1 hx')
  · obtain ⟨S, hS, hS1, hS2⟩ := Measure.mutuallySingular_singularPart ν volume
    exact ⟨Sᶜ, hS.compl, hS2, by rw [compl_compl]; exact hS1⟩

theorem pspace_decomposition_eq {μ d a s : Measure ℝ} [IsProbabilityMeasure μ]
    (h : pspaceIsDecomposition μ d a s) :
    d = μ.restrict {x | 0 < μ {x}} ∧
      a = volume.withDensity ((μ.restrict {x | 0 < μ {x}}ᶜ).rnDeriv volume) ∧
      s = (μ.restrict {x | 0 < μ {x}}ᶜ).singularPart volume := by
  have hPc := pspace_countable_atoms μ
  set P : Set ℝ := {x | 0 < μ {x}}
  have hPm : MeasurableSet P := hPc.measurableSet
  simp only [pspaceIsDecomposition, pspaceIsKind] at h
  obtain ⟨hsum, ⟨A, hAc, hdA⟩, ha, hs0, N, hNm, hN, hsN⟩ := h
  have hsplit : ∀ t, μ t = d t + a t + s t := fun t ↦ by
    rw [hsum, add_apply, add_apply]
  have hle : ∀ t, d t ≤ μ t ∧ a t ≤ μ t ∧ s t ≤ μ t := fun t ↦ by
    rw [hsplit t]
    exact ⟨le_self_add.trans le_self_add, le_add_self.trans le_self_add, le_add_self⟩
  have : IsFiniteMeasure d := ⟨(hle univ).1.trans_lt (measure_lt_top μ univ)⟩
  have : IsFiniteMeasure a := ⟨(hle univ).2.1.trans_lt (measure_lt_top μ univ)⟩
  have : IsFiniteMeasure s := ⟨(hle univ).2.2.trans_lt (measure_lt_top μ univ)⟩
  have : NullSingletonClass s := ⟨hs0⟩
  have ha0 : ∀ t : Set ℝ, t.Countable → a t = 0 :=
    fun t ht ↦ ha t ht.measurableSet (ht.measure_zero volume)
  have hd : d = μ.restrict P := by
    ext t ht
    rw [Measure.restrict_apply ht, hsplit (t ∩ P), ha0 _ (hPc.mono inter_subset_right),
      (hPc.mono inter_subset_right).measure_zero s, add_zero, add_zero,
      ← measure_inter_add_sdiff t hPm]
    suffices h0 : d (t \ P) = 0 by rw [h0, add_zero]
    have h1 : d ((t \ P) ∩ A) = 0 := by
      rw [← biUnion_of_singleton ((t \ P) ∩ A),
        measure_biUnion_null_iff (hAc.mono inter_subset_right)]
      intro x hx
      have hx' : ¬ 0 < μ {x} := hx.1.2
      exact nonpos_iff_eq_zero.1 ((hle {x}).1.trans (not_lt.1 hx'))
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h1 hdA)
    by_cases hxA : x ∈ A
    · exact Or.inl ⟨hx, hxA⟩
    · exact Or.inr hxA
  have hν : μ.restrict Pᶜ = a + s := by
    refine pspace_measure_add_left_cancel (μ := d) ?_
    rw [hd, Measure.restrict_add_restrict_compl hPm, ← add_assoc, ← hd]
    exact hsum
  have hsm : s ⟂ₘ volume := ⟨Nᶜ, hNm.compl, hsN, by rw [compl_compl]; exact hN⟩
  have haw : volume.withDensity (a.rnDeriv volume) = a :=
    Measure.withDensity_rnDeriv_eq a volume (Measure.AbsolutelyContinuous.mk ha)
  have hs' : s = (μ.restrict Pᶜ).singularPart volume :=
    Measure.eq_singularPart (Measure.measurable_rnDeriv a volume) hsm (by rw [hν, haw, add_comm])
  refine ⟨hd, ?_, hs'⟩
  have h2 := Measure.haveLebesgueDecomposition_add (μ.restrict Pᶜ) volume
  rw [← hs'] at h2
  refine pspace_measure_add_left_cancel (μ := s) ?_
  rw [add_comm s a, ← hν]
  exact h2

/-- **Theorem (Lebesgue decomposition of a law).** Each probability `μ` on the Borel sets of `ℝ`
is a sum `μ = μ_d + μ_ac + μ_sc` of three measures: `μ_d` discrete, `μ_ac` absolutely continuous,
and `μ_sc` singular continuous. The three measures are unique.

In Lean: `pspaceIsDecomposition μ μd μac μsc` says that the sum is `μ` and that the three parts
are of the three kinds of `pspaceIsKind`. The parts are `μ` on its atoms, and the
absolutely continuous and the singular part of Mathlib's Lebesgue decomposition of the rest. -/
@[book "thm:pspace-lebesgue-decomposition-law"]
theorem pspace_lebesgue_decomposition_law (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∃ μd μac μsc : Measure ℝ, pspaceIsDecomposition μ μd μac μsc) ∧
    ∀ μd μac μsc νd νac νsc : Measure ℝ, pspaceIsDecomposition μ μd μac μsc →
      pspaceIsDecomposition μ νd νac νsc → μd = νd ∧ μac = νac ∧ μsc = νsc := by
  refine ⟨⟨_, _, _, pspace_decomposition_exists μ⟩, fun _ _ _ _ _ _ h h' ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := pspace_decomposition_eq h
  obtain ⟨h1', h2', h3'⟩ := pspace_decomposition_eq h'
  exact ⟨h1.trans h1'.symm, h2.trans h2'.symm, h3.trans h3'.symm⟩

end Decomposition

section Sequence

/-- The fair coin on `{0, 1}`, with mass `1/2` at each point. -/
noncomputable def pspaceFairBit : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance pspace_isProbabilityMeasure_fairBit : IsProbabilityMeasure pspaceFairBit := by
  constructor
  simp only [pspaceFairBit, smul_apply, add_apply, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

theorem pspace_fairBit_singleton (b : Bool) : pspaceFairBit {b} = 2⁻¹ := by
  cases b <;> simp [pspaceFairBit]

/-- The fair coin law is the product of fair coins. -/
theorem pspace_coinLaw_eq_infinitePi :
    pspaceCoinLaw = Measure.infinitePi fun _ : ℕ ↦ pspaceFairBit := by
  refine pspace_law_unique_bool fun n a ↦ ?_
  rw [pspace_coinLaw_cylinder]
  have hset : pspaceCylinder a = Set.pi (Finset.range n : Set ℕ)
      (fun k ↦ if h : k < n then {a ⟨k, h⟩} else univ) := by
    ext ω
    simp only [pspaceCylinder, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, mem_Iio]
    constructor
    · intro hω k hk
      simpa [hk] using hω ⟨k, hk⟩
    · intro hω i
      simpa [i.isLt] using hω i i.isLt
  have hmeas : ∀ k ∈ Finset.range n,
      MeasurableSet (if h : k < n then ({a ⟨k, h⟩} : Set Bool) else univ) := by
    intro k _
    split_ifs
    exacts [measurableSet_singleton _, MeasurableSet.univ]
  rw [hset, Measure.infinitePi_pi _ hmeas]
  have hprod : ∀ k ∈ Finset.range n,
      pspaceFairBit (if h : k < n then ({a ⟨k, h⟩} : Set Bool) else univ) = 2⁻¹ := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [hk, dite_true, pspace_fairBit_singleton]
  rw [Finset.prod_congr rfl hprod, Finset.prod_const, Finset.card_range, ENNReal.inv_pow]

/-- The binary number `∑_j b_j 2^{-j-1}` of a bit sequence `b`. -/
noncomputable def pspaceBinary (b : ℕ → Bool) : ℝ :=
  Real.ofDigits fun i ↦ cond (b i) (1 : Fin 2) 0

theorem pspace_measurable_binary : Measurable pspaceBinary :=
  (Real.continuous_ofDigits.comp (continuous_pi fun i ↦
    (continuous_of_discreteTopology (f := fun b : Bool ↦ cond b (1 : Fin 2) 0)).comp
      (continuous_apply i))).measurable

theorem pspace_binary_digits {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    pspaceBinary (pspaceDigits x) = x := by
  have h : (fun i ↦ cond (pspaceDigits x i) (1 : Fin 2) 0) = Real.digits x 2 := by
    funext i
    change cond (decide (Real.digits x 2 i = 1)) (1 : Fin 2) 0 = Real.digits x 2 i
    generalize Real.digits x 2 i = d
    revert d
    decide
  unfold pspaceBinary
  rw [h, Real.ofDigits_digits (by norm_num) hx]

/-- The binary number of a fair coin sequence is uniform on `[0, 1)`. -/
theorem pspace_map_binary :
    (Measure.infinitePi fun _ : ℕ ↦ pspaceFairBit).map pspaceBinary =
      volume.restrict (Ico (0 : ℝ) 1) := by
  rw [← pspace_coinLaw_eq_infinitePi, pspaceCoinLaw,
    Measure.map_map pspace_measurable_binary pspace_measurable_digits]
  conv_rhs => rw [← Measure.map_id (μ := volume.restrict (Ico (0 : ℝ) 1))]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact pspace_binary_digits hx

/-- The distribution function of a law has the properties of P1's `RvCdfLike`. -/
theorem pspace_cdfLike (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    P1.RvCdfLike (ProbabilityTheory.cdf μ) :=
  ⟨ProbabilityTheory.monotone_cdf μ,
    fun x ↦ ((ProbabilityTheory.cdf μ).right_continuous x).mono Ioi_subset_Ici_self,
    ProbabilityTheory.tendsto_cdf_atBot μ, ProbabilityTheory.tendsto_cdf_atTop μ⟩

/-- The quantile function of a law carries Lebesgue measure on `[0, 1)` to the law. -/
theorem pspace_map_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume.restrict (Ico (0 : ℝ) 1)).map (P1.rvQuantile (ProbabilityTheory.cdf μ)) = μ := by
  have := pspace_isProbabilityMeasure_Ico
  have hq := P1.rvQuantile_measurable (pspace_cdfLike μ)
  have hUnif : P1.rvDistribution (volume.restrict (Ico (0 : ℝ) 1)) id =
      volume.restrict (Ioo 0 1) := by
    rw [P1.rvDistribution, Measure.map_id]
    exact Measure.restrict_congr_set Ioo_ae_eq_Ico.symm
  obtain ⟨-, hcdf⟩ := P1.rv_quantile_transform _ (pspace_cdfLike μ) measurable_id hUnif
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  have ht : ((volume.restrict (Ico (0 : ℝ) 1)) (P1.rvQuantile (ProbabilityTheory.cdf μ) ⁻¹'
      Iic t)).toReal = (μ (Iic t)).toReal := by
    rw [← measureReal_def, ← measureReal_def, ← ProbabilityTheory.cdf_eq_real]
    exact congrFun hcdf t
  rw [Measure.map_apply hq measurableSet_Iic]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ht

/-- The blocks `(D_{⟨n, j⟩}(x))_j` of the binary digits of `x`, split by `Nat.pair`. -/
noncomputable def pspaceBlocks (x : ℝ) : ℕ → ℕ → Bool :=
  fun n j ↦ pspaceDigits x (Nat.pair n j)

/-- The blocks of the digits are independent fair coin sequences. -/
theorem pspace_map_blocks :
    (volume.restrict (Ico (0 : ℝ) 1)).map pspaceBlocks =
      Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ pspaceFairBit := by
  have hS : Measurable fun (ω : ℕ → Bool) (p : ℕ × ℕ) ↦ ω (Nat.pair p.1 p.2) :=
    Measurable.of_eval fun p ↦ measurable_pi_apply _
  have hinj : Function.Injective fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2 := fun p q h ↦ by
    have h' := congrArg Nat.unpair h
    simp only [Nat.unpair_pair] at h'
    exact h'
  have h1 : pspaceBlocks = (MeasurableEquiv.curry ℕ ℕ Bool) ∘
      (fun (ω : ℕ → Bool) (p : ℕ × ℕ) ↦ ω (Nat.pair p.1 p.2)) ∘ pspaceDigits := rfl
  rw [h1, ← Measure.map_map (MeasurableEquiv.measurable _) (hS.comp pspace_measurable_digits),
    ← Measure.map_map hS pspace_measurable_digits,
    show (volume.restrict (Ico (0 : ℝ) 1)).map pspaceDigits = pspaceCoinLaw from rfl,
    pspace_coinLaw_eq_infinitePi, Measure.map_infinitePi_infinitePi_of_inj hinj]
  exact Measure.infinitePi_map_curry (fun _ _ ↦ pspaceFairBit)

theorem pspace_measurable_blocks : Measurable pspaceBlocks :=
  (Measurable.of_eval fun n ↦ Measurable.of_eval fun j ↦
    measurable_pi_apply (Nat.pair n j)).comp pspace_measurable_digits

/-- The variable `F_n⁻¹(∑_j b_j 2^{-j-1})` of a bit sequence `b`, with `F_n` the distribution
function of `μ_n`. -/
noncomputable def pspaceSampleOf (μ : ℕ → Measure ℝ) (n : ℕ) (b : ℕ → Bool) : ℝ :=
  P1.rvQuantile (ProbabilityTheory.cdf (μ n)) (pspaceBinary b)

theorem pspace_measurable_sampleOf (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (n : ℕ) : Measurable (pspaceSampleOf μ n) :=
  (P1.rvQuantile_measurable (pspace_cdfLike (μ n))).comp pspace_measurable_binary

theorem pspace_map_sampleOf (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ pspaceFairBit).map (pspaceSampleOf μ n) = μ n := by
  have h : pspaceSampleOf μ n = P1.rvQuantile (ProbabilityTheory.cdf (μ n)) ∘ pspaceBinary :=
    rfl
  rw [h, ← Measure.map_map (P1.rvQuantile_measurable (pspace_cdfLike (μ n)))
    pspace_measurable_binary, pspace_map_binary, pspace_map_quantile]

/-- The `n`-th variable of the sequence: `F_n⁻¹` applied to the binary number of block `n`. -/
noncomputable def pspaceSample (μ : ℕ → Measure ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  pspaceSampleOf μ n (pspaceBlocks x n)

theorem pspace_measurable_sample (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (n : ℕ) : Measurable (pspaceSample μ n) :=
  (pspace_measurable_sampleOf μ n).comp ((measurable_pi_apply n).comp pspace_measurable_blocks)

theorem pspace_map_sample (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ) :
    (volume.restrict (Ico (0 : ℝ) 1)).map (pspaceSample μ n) = μ n := by
  have h : pspaceSample μ n = pspaceSampleOf μ n ∘ (fun ω : ℕ → ℕ → Bool ↦ ω n) ∘
      pspaceBlocks := rfl
  rw [h, ← Measure.map_map (pspace_measurable_sampleOf μ n)
      ((measurable_pi_apply n).comp pspace_measurable_blocks),
    ← Measure.map_map (measurable_pi_apply n) pspace_measurable_blocks, pspace_map_blocks,
    Measure.infinitePi_map_eval, pspace_map_sampleOf]

theorem pspace_iIndepFun_sample (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)] :
    ProbabilityTheory.iIndepFun (pspaceSample μ) (volume.restrict (Ico (0 : ℝ) 1)) := by
  have := pspace_isProbabilityMeasure_Ico
  refine (ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map
    (pspace_measurable_sample μ)).2 ?_
  have h : (fun x n ↦ pspaceSample μ n x) =
      (fun (ω : ℕ → ℕ → Bool) n ↦ pspaceSampleOf μ n (ω n)) ∘ pspaceBlocks := rfl
  have hT : Measurable fun (ω : ℕ → ℕ → Bool) n ↦ pspaceSampleOf μ n (ω n) :=
    Measurable.of_eval fun n ↦ (pspace_measurable_sampleOf μ n).comp (measurable_pi_apply n)
  rw [h, ← Measure.map_map hT pspace_measurable_blocks,
    pspace_map_blocks, Measure.infinitePi_map_pi _ (pspace_measurable_sampleOf μ)]
  exact (congrArg Measure.infinitePi (funext (pspace_map_sampleOf μ))).trans
    (congrArg Measure.infinitePi (funext (pspace_map_sample μ))).symm

/-- On `[0, 1)` with Lebesgue measure there are independent random variables with given laws. -/
theorem pspace_independent_sequence (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)] :
    ∃ X : ℕ → ℝ → ℝ, (∀ n, Measurable (X n)) ∧
      (∀ n, (volume.restrict (Ico (0 : ℝ) 1)).map (X n) = μ n) ∧
      ProbabilityTheory.iIndepFun X (volume.restrict (Ico (0 : ℝ) 1)) :=
  ⟨pspaceSample μ, pspace_measurable_sample μ, pspace_map_sample μ, pspace_iIndepFun_sample μ⟩

end Sequence

section Quantile

/-- **Proposition (random variables with given laws).** 1. Let `F` be a distribution function and
`U` a uniform variable on `(0, 1)`. Then `F⁻¹(U)` is a random variable with the distribution
function `F`. 2. Let `μ_1, μ_2, …` be laws on `ℝ`. On the space `[0, 1)` with the Borel sets and
Lebesgue measure, there are independent random variables `X_1, X_2, …` such that `X_n` has the
law `μ_n` for each `n`.

In Lean: Part 1 is P1's `rv_quantile_transform`. A distribution function is a function with the
properties of P1's `RvCdfLike`, `F⁻¹` is P1's `rvQuantile F`, and `U` uniform on `(0, 1)` means
that the law of `U` is Lebesgue measure on `(0, 1)`. In part 2 the space `[0, 1)` is `ℝ` with
Lebesgue measure restricted to `[0, 1)`, and the sequence starts at `X_0`. The proof splits the
binary digits of `x` by `Nat.pair` into independent fair coin sequences, makes each a uniform
variable by `pspaceBinary` and applies the quantile function of `μ_n` to it. -/
@[book "prop:pspace-quantile-sample"]
theorem pspace_quantile_sample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : P1.RvCdfLike F) {U : Ω → ℝ} (hU : Measurable U)
    (hUnif : P.map U = volume.restrict (Ioo 0 1)) :
    (Measurable (fun ω ↦ P1.rvQuantile F (U ω)) ∧
      ∀ x, P.real {ω | P1.rvQuantile F (U ω) ≤ x} = F x) ∧
    ∀ μ : ℕ → Measure ℝ, (∀ n, IsProbabilityMeasure (μ n)) →
      ∃ X : ℕ → ℝ → ℝ, (∀ n, Measurable (X n)) ∧
        (∀ n, (volume.restrict (Ico (0 : ℝ) 1)).map (X n) = μ n) ∧
        ProbabilityTheory.iIndepFun X (volume.restrict (Ico (0 : ℝ) 1)) := by
  obtain ⟨hm, hcdf⟩ := P1.rv_quantile_transform P hF hU hUnif
  exact ⟨⟨hm, fun x ↦ congrFun hcdf x⟩, fun μ _ ↦ pspace_independent_sequence μ⟩

end Quantile

end Math3.P3
