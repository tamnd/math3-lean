/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Zorn
import Math3.F3.Ch06Cardinals

/-!
# F3 Chapter 7: the axiom of choice

This module states and proves the results of Chapter 7 of the volume F3.

* Choice functions and the forms of the axiom of choice.
* The well-ordering theorem, and the cardinal of each set.
* Chains, Zorn's lemma, comparability, and their equivalence with the axiom of choice.
* Szpilrajn's extension theorem, Tukey's lemma and the Hausdorff maximal principle.
* Countable choice and dependent choice, with countable unions and descending sequences.

The logic of Lean has the axiom of choice, so each form of the axiom of choice is a theorem here.
The book shows that the forms are equivalent over ZF, without the axiom of choice. In Lean the
equivalences follow because each side is true, and the proofs do not show the implications over
ZF. Where the book assumes the axiom of choice, the Lean statement has no extra hypothesis. Each
declaration that carries a statement of the book quotes it in its docstring and has the attribute
`@[book "<label>"]` with the label of the book.
-/

namespace Math3.F3

universe u

/-! ### Choice functions -/

/-- **Definition (Choice function).** Let `𝓕` be a set of nonempty sets. A choice function for `𝓕`
is a function `f` with domain `𝓕` such that `f(X) ∈ X` for each `X ∈ 𝓕`.

In Lean: the sets of `𝓕` are subsets of one type `α`. -/
@[book "def:cho-choice-function"]
def IsChoiceFunction {α : Type u} (F : Set (Set α)) (f : F → α) : Prop :=
  ∀ X : F, f X ∈ X.1

/-- The first form: each set of nonempty sets has a choice function. -/
def ChoiceForm1 : Prop :=
  ∀ (α : Type u) (F : Set (Set α)), (∀ X ∈ F, X.Nonempty) → ∃ f : F → α, IsChoiceFunction F f

/-- The second form: for each family of nonempty sets, the product is nonempty. -/
def ChoiceForm2 : Prop :=
  ∀ (I : Type u) (A : I → Type u), (∀ i, Nonempty (A i)) → Nonempty (∀ i, A i)

/-- The third form: each surjection has a right inverse. -/
def ChoiceForm3 : Prop :=
  ∀ (A B : Type u) (f : A → B), Function.Surjective f → ∃ g : B → A, ∀ b, f (g b) = b

/-- The fourth form: each set of pairwise disjoint nonempty sets has a set that meets each of them
in exactly one element. -/
def ChoiceForm4 : Prop :=
  ∀ (α : Type u) (F : Set (Set α)), (∀ X ∈ F, X.Nonempty) → F.Pairwise Disjoint →
    ∃ S : Set α, ∀ X ∈ F, ∃! x, x ∈ S ∩ X

theorem choiceForm1_holds : ChoiceForm1.{u} := fun _ _ h =>
  ⟨fun X => (h X.1 X.2).some, fun X => (h X.1 X.2).some_mem⟩

theorem choiceForm2_holds : ChoiceForm2.{u} := fun _ _ h =>
  ⟨fun i => Classical.choice (h i)⟩

theorem choiceForm3_holds : ChoiceForm3.{u} := fun _ _ _ hf =>
  ⟨Function.surjInv hf, Function.surjInv_eq hf⟩

theorem choiceForm4_holds : ChoiceForm4.{u} := by
  intro α F hne hdis
  refine ⟨{x | ∃ (X : Set α) (hX : X ∈ F), x = (hne X hX).some}, fun X hX =>
    ⟨(hne X hX).some, ⟨⟨X, hX, rfl⟩, (hne X hX).some_mem⟩, ?_⟩⟩
  rintro y ⟨⟨Y, hY, rfl⟩, hyX⟩
  have hYX : Y = X := by
    by_contra hYX
    exact Set.disjoint_left.1 (hdis hY hX hYX) (hne Y hY).some_mem hyX
  subst hYX
  rfl

/-- **Proposition (Forms of the axiom of choice).** Over ZF, these statements are equivalent.

1. Each set of nonempty sets has a choice function.
2. For each family `(A_i)_{i ∈ I}` of nonempty sets, the product `∏_{i ∈ I} A_i` is nonempty.
3. Each surjection `f : A → B` has a right inverse: a function `g : B → A` with `f(g(b)) = b`
   for each `b ∈ B`.
4. For each set `𝓕` of nonempty sets that are pairwise disjoint, there is a set `S` such that
   `S ∩ X` has exactly one element for each `X ∈ 𝓕`.

In Lean: each form is a theorem, `choiceForm1_holds` to `choiceForm4_holds`, so the forms are
equivalent. -/
theorem choice_forms :
    (ChoiceForm1.{u} ↔ ChoiceForm2.{u}) ∧ (ChoiceForm1.{u} ↔ ChoiceForm3.{u}) ∧
      (ChoiceForm1.{u} ↔ ChoiceForm4.{u}) :=
  ⟨iff_of_true choiceForm1_holds choiceForm2_holds,
    iff_of_true choiceForm1_holds choiceForm3_holds,
    iff_of_true choiceForm1_holds choiceForm4_holds⟩

/-! ### The well-ordering theorem -/

/-- The well-ordering theorem: each set has a well-order. -/
def WellOrderingTheorem : Prop :=
  ∀ A : Type u, ∃ r : A → A → Prop, IsWellOrder A r

/-- **Theorem (The well-ordering theorem).** Assume the axiom of choice. Then each set has a
well-order. -/
@[book "thm:cho-well-ordering"]
theorem wellOrderingTheorem_holds : WellOrderingTheorem.{u} := fun _ =>
  ⟨WellOrderingRel, WellOrderingRel.isWellOrder⟩

/-- **Corollary (Each set has a cardinal).** Assume the axiom of choice. Then each set `A` is
equinumerous to a unique cardinal `|A|`, and for any sets `A` and `B`, `|A| ≤ |B|` if and only if
`A` injects into `B`. -/
@[book "cor:cho-cardinal"]
theorem each_set_has_cardinal (A : Type u) :
    (∃! κ : Ordinal.{u}, IsCardinalNumber κ ∧ Nonempty (κ.ToType ≃ A)) ∧
      ∀ B : Type u, cardOf A ≤ cardOf B ↔ Nonempty (A ↪ B) :=
  ⟨(unique_initial A).1, fun B => (cardOf_compare A B).2.1⟩

/-- Comparability: for any two sets `A` and `B`, `A` injects into `B` or `B` injects into `A`. -/
def Comparability : Prop :=
  ∀ A B : Type u, Nonempty (A ↪ B) ∨ Nonempty (B ↪ A)

/-- **Proposition (Comparability gives well-orders).** Over ZF, suppose that for any two sets `A`
and `B`, `A` injects into `B` or `B` injects into `A`. Then each set has a well-order.

Partial: The setting over ZF is left out: Lean always has the axiom of choice, and the proof may
use it. -/
@[book "prop:cho-comparability"]
theorem wellOrder_of_comparability (h : Comparability.{u}) : WellOrderingTheorem.{u} := by
  intro A
  have hH : ¬Nonempty ((hartogs A).ToType ↪ A) := by
    rw [nonempty_embedding_iff, hartogs_eq]
    exact lt_irrefl _
  rcases h A (hartogs A).ToType with he | he
  · exact ⟨_, (RelEmbedding.preimage he.some (· < ·)).isWellOrder⟩
  · exact absurd he hH

/-! ### Chains and Zorn's lemma -/

/-- **Definition (Chain).** Let `(P, ≤)` be a partially ordered set. A chain in `P` is a subset
`C ⊆ P` such that `x ≤ y` or `y ≤ x` for all `x, y ∈ C`. -/
@[book "def:cho-chain"]
def IsChainIn {P : Type u} [PartialOrder P] (C : Set P) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x

/-- A chain of the book is a chain `IsChain (· ≤ ·)` of Mathlib. -/
theorem isChainIn_iff {P : Type u} [PartialOrder P] (C : Set P) :
    IsChainIn C ↔ IsChain (· ≤ ·) C := by
  constructor
  · intro h x hx y hy _
    exact h x hx y hy
  · intro h x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · exact Or.inl le_rfl
    · exact h hx hy hxy

/-- Zorn's lemma: each partially ordered set in which each chain has an upper bound has a maximal
element. -/
def ZornsLemma : Prop :=
  ∀ (P : Type u) [PartialOrder P], (∀ C : Set P, IsChainIn C → ∃ ub, ∀ x ∈ C, x ≤ ub) →
    ∃ m : P, ∀ x, m ≤ x → x = m

/-- **Theorem (Zorn's lemma).** Assume the axiom of choice. Let `(P, ≤)` be a partially ordered
set in which each chain has an upper bound. Then `P` has a maximal element. -/
@[book "thm:cho-zorn"]
theorem zorn {P : Type u} [PartialOrder P] (h : ∀ C : Set P, IsChainIn C → ∃ ub, ∀ x ∈ C, x ≤ ub) :
    ∃ m : P, ∀ x, m ≤ x → x = m := by
  obtain ⟨m, hm⟩ := zorn_le fun c hc =>
    let ⟨ub, hub⟩ := h c ((isChainIn_iff c).2 hc)
    ⟨ub, fun a ha => hub a ha⟩
  exact ⟨m, fun x hx => le_antisymm (hm hx) hx⟩

/-- **Theorem (Choice, well-ordering, Zorn and comparability).** Over ZF, these statements are
equivalent.

1. The axiom of choice.
2. The well-ordering theorem: each set has a well-order.
3. Zorn's lemma: each partially ordered set in which each chain has an upper bound has a maximal
   element.
4. Comparability: for any two sets `A` and `B`, `A` injects into `B` or `B` injects into `A`.

In Lean: each statement is a theorem, so the statements are equivalent. -/
theorem choice_equivalence :
    (ChoiceForm1.{u} ↔ WellOrderingTheorem.{u}) ∧ (ChoiceForm1.{u} ↔ ZornsLemma.{u}) ∧
      (ChoiceForm1.{u} ↔ Comparability.{u}) :=
  ⟨iff_of_true choiceForm1_holds wellOrderingTheorem_holds,
    iff_of_true choiceForm1_holds fun _ _ h => zorn h,
    iff_of_true choiceForm1_holds Function.Embedding.total⟩

/-! ### Applications of Zorn's lemma -/

/-- **Theorem (Szpilrajn's extension theorem).** Assume the axiom of choice. Each partial order on
a set `A` has a linear extension. -/
@[book "thm:cho-szpilrajn"]
theorem szpilrajn {A : Type u} (r : A → A → Prop) [IsPartialOrder A r] :
    ∃ s : A → A → Prop, IsLinearOrder A s ∧ ∀ a b, r a b → s a b :=
  let ⟨s, h1, h2⟩ := extend_partialOrder r
  ⟨s, h1, fun a b h => h2 a b h⟩

/-- **Definition (Finite character).** A family `𝓕` of sets has finite character if, for each set
`X`, `X ∈ 𝓕` if and only if each finite subset of `X` is in `𝓕`. -/
@[book "def:cho-finite-character"]
def HasFiniteCharacter {α : Type u} (F : Set (Set α)) : Prop :=
  ∀ X : Set α, X ∈ F ↔ ∀ Y ⊆ X, Y.Finite → Y ∈ F

/-- **Proposition (Tukey's lemma).** Assume the axiom of choice. Each nonempty family of finite
character has a maximal element under inclusion. -/
@[book "prop:cho-tukey"]
theorem tukey {α : Type u} (F : Set (Set α)) (hne : F.Nonempty) (hF : HasFiniteCharacter F) :
    ∃ M ∈ F, ∀ X ∈ F, M ⊆ X → X = M := by
  have hsub : ∀ X ∈ F, ∀ Y ⊆ X, Y ∈ F := fun X hX Y hYX =>
    (hF Y).2 fun Z hZY hZ => (hF X).1 hX Z (hZY.trans hYX) hZ
  obtain ⟨M, hM⟩ := zorn_subset F fun c hcF hc => by
    rcases c.eq_empty_or_nonempty with rfl | hcne
    · obtain ⟨X, hX⟩ := hne
      exact ⟨X, hX, fun s hs => by simp at hs⟩
    · refine ⟨⋃₀ c, (hF _).2 fun Y hYU hYfin => ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
      have hd : DirectedOn (· ⊆ ·) c := hc.directedOn
      obtain ⟨i, hic, hi⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion (f := id)
        hcne hd (s := hYfin.toFinset) fun x hx => by
          have hxY : x ∈ Y := by simpa using hx
          simpa using hYU hxY
      exact hsub i (hcF hic) Y (by simpa using hi)
  exact ⟨M, hM.1, fun X hX hMX => (hM.2 hX hMX).antisymm hMX⟩

/-- **Proposition (The Hausdorff maximal principle).** Assume the axiom of choice. In each
partially ordered set, each chain is a subset of a maximal chain. -/
@[book "prop:cho-hausdorff"]
theorem hausdorff_maximal {P : Type u} [PartialOrder P] (C : Set P) (hC : IsChainIn C) :
    ∃ M, C ⊆ M ∧ IsChainIn M ∧ ∀ N, IsChainIn N → M ⊆ N → N = M := by
  obtain ⟨M, hM, hCM⟩ := ((isChainIn_iff C).1 hC).exists_maxChain
  exact ⟨M, hCM, (isChainIn_iff M).2 hM.1,
    fun N hN hMN => (hM.2 ((isChainIn_iff N).1 hN) hMN).symm⟩

/-! ### Countable and dependent choice -/

/-- **Definition (Countable choice).** The axiom of countable choice, `CC`, says that each
countable set of nonempty sets has a choice function. -/
@[book "def:cho-countable-choice"]
def CountableChoice : Prop :=
  ∀ (α : Type u) (F : Set (Set α)), F.Countable → (∀ X ∈ F, X.Nonempty) →
    ∃ f : F → α, IsChoiceFunction F f

theorem countableChoice_holds : CountableChoice.{u} := fun α F _ h => choiceForm1_holds α F h

/-- **Definition (Dependent choice).** The axiom of dependent choice, `DC`, says: let `R` be a
relation on a nonempty set `A` such that for each `x ∈ A` there is `y ∈ A` with `x R y`. Then
there is a sequence `(x_n)_{n ∈ ω}` in `A` with `x_n R x_{n+1}` for each `n`. -/
@[book "def:cho-dependent-choice"]
def DependentChoice : Prop :=
  ∀ (A : Type u) (R : A → A → Prop), Nonempty A → (∀ x, ∃ y, R x y) →
    ∃ x : ℕ → A, ∀ n, R (x n) (x (n + 1))

theorem dependentChoice_holds : DependentChoice.{u} := by
  intro A R hA h
  obtain ⟨a⟩ := hA
  exact ⟨fun n => Nat.rec (motive := fun _ => A) a (fun _ b => (h b).choose) n,
    fun n => (h _).choose_spec⟩

/-- **Proposition (Countable unions with countable choice).** Assume `CC`. Let `(A_n)_{n ∈ ω}` be
countable sets. Then `⋃_n A_n` is countable.

In Lean: the sets `A_n` are subsets of one type `X`.

Partial: The proof uses the axiom of choice of Lean and not the hypothesis `CC`, so the claim that
`CC` is enough is left out. -/
@[book "prop:cho-countable-union"]
theorem countable_iUnion_of_cc (_hcc : CountableChoice.{u}) {X : Type u} (A : ℕ → Set X)
    (hA : ∀ n, (A n).Countable) : (⋃ n, A n).Countable :=
  Set.countable_iUnion hA

/-- **Proposition (Well-founded relations and descending sequences).** Assume `DC`. A relation `R`
on a set `A` is well-founded if and only if there is no sequence `(x_n)` in `A` with
`x_{n+1} R x_n` for each `n`. -/
@[book "prop:cho-descending"]
theorem wellFounded_iff_no_descending (hdc : DependentChoice.{u}) {A : Type u}
    (R : A → A → Prop) : WellFounded R ↔ ¬∃ x : ℕ → A, ∀ n, R (x (n + 1)) (x n) := by
  constructor
  · rintro hwf ⟨x, hx⟩
    obtain ⟨a, ⟨n, rfl⟩, hmin⟩ := hwf.has_min (Set.range x) ⟨x 0, 0, rfl⟩
    exact hmin (x (n + 1)) ⟨n + 1, rfl⟩ (hx n)
  · intro h
    by_contra hwf
    have hbad : ∃ a, ¬Acc R a := by
      by_contra hall
      push Not at hall
      exact hwf ⟨hall⟩
    have hstep : ∀ a : {a // ¬Acc R a}, ∃ b : {a // ¬Acc R a}, R b.1 a.1 := by
      intro a
      by_contra hb
      push Not at hb
      exact a.2 (Acc.intro a.1 fun b hba => by
        by_contra hacc
        exact hb ⟨b, hacc⟩ hba)
    obtain ⟨a, ha⟩ := hbad
    obtain ⟨x, hx⟩ := hdc {a // ¬Acc R a} (fun a b => R b.1 a.1) ⟨⟨a, ha⟩⟩ hstep
    exact h ⟨fun n => (x n).1, hx⟩

end Math3.F3
