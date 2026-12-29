/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Satisfiability
import Mathlib.SetTheory.Cardinal.Finite
import Math3.Core

/-!
# F8 Chapter 1: structures, diagrams and elementary extensions

This module ties the first seven sections of Chapter 1 of the volume F8 to the model theory of
Mathlib.

* Expansions, reducts and names for elements, and the lemma on new constants.
* The atomic and the elementary diagram and their models.
* Partial elementary maps, the extension theorem and common elementary extensions.
* The union of an elementary chain.
* Elementary substructures of a given size, models of each size and Vaught's test.

The size `|L|` of a language in the book is the number of its formulas. In Lean it is
`mstrSize L = max ℵ₀ L.card`, where `L.card` counts the symbols.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal

universe u v u' v' w w'

/-! ### Expansions, reducts and names -/

/-- **Definition (Expansions).** Let `L ⊆ L'` be languages, `M` an `L`-structure and `M'` an
`L'`-structure with the same universe, such that each symbol of `L` has the same meaning in both.
Then `M'` is an expansion of `M` to `L'`.

In Lean: the inclusion of the languages is an injective language map `φ : L →ᴸ L'`, and
`φ.IsExpansionOn M` says that each symbol keeps its meaning.

Partial: The reduct, the language `L(A)` and the structure `M_A` are left out here; they are
`mstrReduct`, `MstrNames` and `mstrNamesStructure`. -/
@[book "def:mstr-expansion"]
def MstrIsExpansion {L : Language.{u, v}} {L' : Language.{u', v'}} (φ : L →ᴸ L') (M : Type w)
    [L.Structure M] [L'.Structure M] : Prop :=
  φ.Injective ∧ φ.IsExpansionOn M

/-- **Definition (Reducts).** The reduct of an `L'`-structure to `L ⊆ L'` is the `L`-structure
with the same universe in which each symbol of `L` has the same meaning.

In Lean: Mathlib's `LHom.reduct`.

Partial: The expansion, the language `L(A)` and the structure `M_A` are left out here; they are
`MstrIsExpansion`, `MstrNames` and `mstrNamesStructure`. -/
@[book "def:mstr-expansion"]
abbrev mstrReduct {L : Language.{u, v}} {L' : Language.{u', v'}} (φ : L →ᴸ L') (M : Type w)
    [L'.Structure M] : L.Structure M :=
  φ.reduct M

/-- **Definition (The language with names).** Let `A ⊆ M`. The language `L(A)` is `L` with a new
constant symbol `c_a` for each `a ∈ A`, and different elements have different symbols.

In Lean: Mathlib's `L[[A]]`; the symbol `c_a` is `L.con a`.

Partial: The expansion, the reduct and the structure `M_A` are left out here; they are
`MstrIsExpansion`, `mstrReduct` and `mstrNamesStructure`. -/
@[book "def:mstr-expansion"]
abbrev MstrNames (L : Language.{u, v}) {M : Type w} (A : Set M) : Language :=
  L[[A]]

/-- **Definition (The structure with names).** The structure `M_A` is the expansion of `M` to
`L(A)` in which `c_a` has the value `a`.

In Lean: Mathlib's structure for `L[[A]]` on `M`. The lemma `mstr_names_isExpansion` shows that
it is an expansion, and `mstr_names_con` gives the values of the new constants.

Partial: The expansion and the reduct in general and the language `L(A)` are left out here as
separate notions; they are `MstrIsExpansion`, `mstrReduct` and `MstrNames`. -/
@[book "def:mstr-expansion"]
abbrev mstrNamesStructure (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M) :
    (MstrNames L A).Structure M :=
  inferInstance

theorem mstr_names_isExpansion (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M) :
    MstrIsExpansion (L.lhomWithConstants A) M :=
  ⟨L.lhomWithConstants_injective A, inferInstance⟩

theorem mstr_names_con (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M) (a : A) :
    ((L.con a : L[[A]].Constants) : M) = a :=
  rfl

/-! ### New constants -/

section NewConstants

variable {L : Language.{u, v}}

/-- The sentence `∀ x, φ(x)` for a formula `φ(x)` with finitely many variables. -/
noncomputable def mstrAll {α : Type*} [Finite α] (φ : L.Formula α) : L.Sentence :=
  Formula.iAlls α (φ.relabel Sum.inr : L.Formula (Empty ⊕ α))

/-- The sentence `∃ x, φ(x)` for a formula `φ(x)` with finitely many variables. -/
noncomputable def mstrEx {α : Type*} [Finite α] (φ : L.Formula α) : L.Sentence :=
  Formula.iExs α (φ.relabel Sum.inr : L.Formula (Empty ⊕ α))

theorem mstr_realize_all (M : Type w) [L.Structure M] {α : Type*} [Finite α]
    (φ : L.Formula α) : M ⊨ mstrAll φ ↔ ∀ x : α → M, φ.Realize x :=
  Formula.realize_iAlls.trans (forall_congr' fun _ => Formula.realize_relabel)

theorem mstr_realize_ex (M : Type w) [L.Structure M] {α : Type*} [Finite α]
    (φ : L.Formula α) : M ⊨ mstrEx φ ↔ ∃ x : α → M, φ.Realize x :=
  Formula.realize_iExs.trans (exists_congr fun _ => Formula.realize_relabel)

/-- **Lemma (New constants).** Let `T` be a set of `L`-sentences, let `φ(x)` be an `L`-formula
with `x = (x₁, …, xₙ)`, and let `c = (c₁, …, cₙ)` be different constant symbols that are not in
`L`.

1. `T ⊨ φ(c)` if and only if `T ⊨ ∀ x, φ(x)`.
2. `T ∪ {φ(c)}` has a model if and only if `T ∪ {∃ x, φ(x)}` has a model.

On the left sides the language is `L` with the constants `c₁, …, cₙ`.

In Lean: the language with the new constants is `L[[Fin n]]`, `T` is mapped into it, and
`Formula.equivSentence φ` is the sentence `φ(c)`. -/
@[book "lem:mstr-new-constants"]
theorem mstr_new_constants (T : L.Theory) {n : ℕ} (φ : L.Formula (Fin n)) :
    ((L.lhomWithConstants (Fin n)).onTheory T ⊨ᵇ Formula.equivSentence φ ↔ T ⊨ᵇ mstrAll φ) ∧
    (((L.lhomWithConstants (Fin n)).onTheory T ∪ {Formula.equivSentence φ}).IsSatisfiable ↔
      (T ∪ {mstrEx φ}).IsSatisfiable) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Theory.models_formula_iff_onTheory_models_equivSentence, Theory.models_formula_iff,
      Theory.models_sentence_iff]
    exact forall_congr' fun M => (mstr_realize_all M φ).symm
  · rintro ⟨M⟩
    let _ : L.Structure M := (L.lhomWithConstants (Fin n)).reduct M
    have hT : M ⊨ (L.lhomWithConstants (Fin n)).onTheory T :=
      M.is_model.mono Set.subset_union_left
    have hφ : M ⊨ Formula.equivSentence φ :=
      Theory.realize_sentence_of_mem
        ((L.lhomWithConstants (Fin n)).onTheory T ∪ {Formula.equivSentence φ})
        (Set.mem_union_right _ (Set.mem_singleton _))
    have h1 : M ⊨ T := (LHom.onTheory_model _ _).1 hT
    have h2 : M ⊨ mstrEx φ :=
      (mstr_realize_ex M φ).2 ⟨_, (Formula.realize_equivSentence M φ).1 hφ⟩
    have h3 : M ⊨ T ∪ {mstrEx φ} := h1.union (Theory.model_singleton_iff.2 h2)
    exact Theory.Model.isSatisfiable M
  · rintro ⟨M⟩
    have h1 : M ⊨ T := M.is_model.mono Set.subset_union_left
    have h2 : M ⊨ mstrEx φ :=
      Theory.realize_sentence_of_mem (T ∪ {mstrEx φ})
        (Set.mem_union_right _ (Set.mem_singleton _))
    obtain ⟨x, hx⟩ := (mstr_realize_ex M φ).1 h2
    let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure x
    have h3 : M ⊨ (L.lhomWithConstants (Fin n)).onTheory T := (LHom.onTheory_model _ _).2 h1
    have h4 : M ⊨ Formula.equivSentence φ := (Formula.realize_equivSentence M φ).2 hx
    have h5 : M ⊨ (L.lhomWithConstants (Fin n)).onTheory T ∪ {Formula.equivSentence φ} :=
      h3.union (Theory.model_singleton_iff.2 h4)
    exact Theory.Model.isSatisfiable M

end NewConstants

/-! ### Diagrams -/

section Diagrams

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- **Definition (Atomic diagram).** The atomic diagram of `M` is the set of all atomic sentences
and all negations of atomic sentences of `L(M)` that are true in `M_M`.

In Lean: `BoundedFormula.IsAtomic` says that a formula is an equation or a relation symbol
applied to terms.

Partial: The elementary diagram in part 2 is left out here; it is `mstrElementaryDiagram`. -/
@[book "def:mstr-diagrams"]
def mstrDiagram : L[[M]].Theory :=
  {σ | (BoundedFormula.IsAtomic σ ∨
    ∃ τ : L[[M]].Sentence, BoundedFormula.IsAtomic τ ∧ σ = Formula.not τ) ∧ M ⊨ σ}

/-- **Definition (Elementary diagram).** The elementary diagram of `M` is the set `Th(M_M)` of
all sentences of `L(M)` that are true in `M_M`.

In Lean: Mathlib's `L.elementaryDiagram M`.

Partial: The atomic diagram in part 1 is left out here; it is `mstrDiagram`. -/
@[book "def:mstr-diagrams"]
abbrev mstrElementaryDiagram : L[[M]].Theory :=
  L.elementaryDiagram M

end Diagrams

section DiagramModels

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

section Names

variable [L[[M]].Structure N]

omit [L.Structure N] in
/-- A structure is a model of the atomic diagram exactly when it agrees with `M_M` on all atomic
sentences. -/
theorem mstr_model_diagram_iff :
    N ⊨ mstrDiagram L M ↔
      ∀ σ : L[[M]].Sentence, BoundedFormula.IsAtomic σ → (N ⊨ σ ↔ M ⊨ σ) := by
  rw [Theory.model_iff]
  constructor
  · intro h σ hσ
    refine ⟨fun hN => ?_, fun hM => h σ ⟨Or.inl hσ, hM⟩⟩
    by_contra hM
    exact (Sentence.realize_not N).1
      (h (Formula.not σ) ⟨Or.inr ⟨σ, hσ, rfl⟩, (Sentence.realize_not M).2 hM⟩) hN
  · rintro h σ ⟨hσ | ⟨τ, hτ, rfl⟩, hM⟩
    · exact (h σ hσ).2 hM
    · exact (Sentence.realize_not N).2 fun hN =>
        (Sentence.realize_not M).1 hM ((h τ hτ).1 hN)

variable [(L.lhomWithConstants M).IsExpansionOn N]

/-- An embedding that sends each `a` to the value of `c_a` respects the names too. -/
theorem mstr_embedding_names (f : M ↪[L] N) (hf : ∀ a, f a = (L.con a : N)) :
    ∃ g : M ↪[L[[M]]] N, ∀ a, g a = f a := by
  refine ⟨⟨f.toEmbedding, ?_, ?_⟩, fun _ => rfl⟩
  · intro n F x
    cases F with
    | inl F => exact (f.map_fun' F x).trans (withConstants_funMap_sumInl (L := L)).symm
    | inr c =>
      cases n with
      | zero =>
        exact (hf c).trans
          (congrArg (funMap (L.con c : L[[M]].Constants)) (Subsingleton.elim _ _))
      | succ n => exact isEmptyElim c
  · intro n R x
    cases R with
    | inl R => exact (iff_of_eq (withConstants_relMap_sumInl (L := L))).trans (f.map_rel' R x)
    | inr r => exact isEmptyElim r

/-- Part 1 of the proposition on the models of the diagrams. -/
theorem mstr_model_diagram_iff_embedding :
    N ⊨ mstrDiagram L M ↔ ∃ f : M ↪[L] N, ∀ a, f a = (L.con a : N) := by
  rw [mstr_model_diagram_iff]
  constructor
  · intro h
    refine ⟨⟨⟨fun a => (L.con a : N), ?_⟩, ?_, ?_⟩, fun _ => rfl⟩
    · intro a b hab
      have h1 : M ⊨ (Term.equal (L.con a).term (L.con b).term : L[[M]].Sentence) :=
        (h _ (.equal _ _)).1 (Formula.realize_equal.2 (by
          rw [Term.realize_constants, Term.realize_constants]; exact hab))
      have h2 := Formula.realize_equal.1 h1
      rw [Term.realize_constants, Term.realize_constants] at h2
      exact h2
    · intro n F x
      have h1 : N ⊨ (Term.equal
          (Term.func (Sum.inl F : L[[M]].Functions n) fun i => (L.con (x i)).term)
          (L.con (funMap F x)).term : L[[M]].Sentence) :=
        (h _ (.equal _ _)).2 (Formula.realize_equal.2 rfl)
      have h2 := Formula.realize_equal.1 h1
      rw [Term.realize_constants] at h2
      have h3 : funMap (L := L[[M]]) (Sum.inl F) (fun i => (L.con (x i) : N)) =
          (L.con (funMap F x) : N) := by
        have h4 : (fun i => (L.con (x i) : N)) = fun i =>
            ((L.con (x i)).term : L[[M]].Term Empty).realize (default : Empty → N) :=
          funext fun i => Term.realize_constants.symm
        rw [h4]
        exact h2
      exact h3.symm.trans (withConstants_funMap_sumInl (L := L))
    · intro n R x
      have h1 := h (Relations.formula (Sum.inl R : L[[M]].Relations n)
        fun i => (L.con (x i)).term) (.rel _ _)
      have hN : N ⊨ (Relations.formula (Sum.inl R : L[[M]].Relations n)
          fun i => (L.con (x i)).term : L[[M]].Sentence) ↔
          RelMap R fun i => (L.con (x i) : N) := by
        refine Formula.realize_rel.trans ?_
        simp only [Term.realize_constants]
        exact iff_of_eq (withConstants_relMap_sumInl (L := L))
      have hM : M ⊨ (Relations.formula (Sum.inl R : L[[M]].Relations n)
          fun i => (L.con (x i)).term : L[[M]].Sentence) ↔ RelMap R x := by
        refine Formula.realize_rel.trans ?_
        simp only [Term.realize_constants]
        exact iff_of_eq (withConstants_relMap_sumInl (L := L))
      exact hN.symm.trans (h1.trans hM)
  · rintro ⟨f, hf⟩ σ hσ
    obtain ⟨g, -⟩ := mstr_embedding_names f hf
    have key := hσ.isQF.realize_embedding g (v := default) (xs := default)
    rw [Subsingleton.elim (g ∘ (default : Empty → M)) default,
      Subsingleton.elim (g ∘ (default : Fin 0 → M)) default] at key
    exact key

/-- Part 2 of the proposition on the models of the diagrams. -/
theorem mstr_model_elementaryDiagram_iff :
    N ⊨ mstrElementaryDiagram L M ↔ ∃ f : M ↪ₑ[L] N, ∀ a, f a = (L.con a : N) := by
  constructor
  · intro h
    exact ⟨ElementaryEmbedding.ofModelsElementaryDiagram L M N, fun _ => rfl⟩
  · rintro ⟨f, hf⟩
    rw [Theory.model_iff]
    intro σ hσ
    refine (Formula.realize_equivSentence_symm_con N σ).1 ?_
    have e : (fun a : M => (L.con a : N)) = f ∘ (id : M → M) := funext fun a => (hf a).symm
    rw [e, f.map_formula]
    exact (Formula.realize_equivSentence_symm_con M σ).2 hσ

end Names

/-- Part 3 of the proposition on the models of the diagrams. -/
theorem mstr_rename (f : M ↪[L] N) :
    ∃ (K : Set (M ⊕ N)) (hK : ∀ a : M, Sum.inl a ∈ K) (_ : L.Structure K) (k : N ≃[L] K)
      (j : M ↪[L] K), (∀ a, k (f a) = ⟨Sum.inl a, hK a⟩) ∧ (∀ a, j a = ⟨Sum.inl a, hK a⟩) ∧
      ((∃ g : M ↪ₑ[L] N, ∀ a, g a = f a) →
        ∃ j' : M ↪ₑ[L] K, ∀ a, j' a = ⟨Sum.inl a, hK a⟩) := by
  classical
  let s : N → M ⊕ N := fun n => if h : ∃ a, f a = n then Sum.inl h.choose else Sum.inr n
  have hs1 : ∀ a, s (f a) = Sum.inl a := fun a => by
    have h : ∃ b, f b = f a := ⟨a, rfl⟩
    exact (dite_eq_left h).trans (congrArg Sum.inl (f.injective h.choose_spec))
  have hs2 : ∀ n, (¬∃ a, f a = n) → s n = Sum.inr n := fun n h => dite_eq_right h
  have hs : Function.Injective s := by
    intro x y hxy
    by_cases hx : ∃ a, f a = x
    · obtain ⟨a, rfl⟩ := hx
      by_cases hy : ∃ b, f b = y
      · obtain ⟨b, rfl⟩ := hy
        rw [hs1, hs1] at hxy
        rw [Sum.inl.inj hxy]
      · rw [hs1, hs2 y hy] at hxy
        exact absurd hxy Sum.inl_ne_inr
    · by_cases hy : ∃ b, f b = y
      · obtain ⟨b, rfl⟩ := hy
        rw [hs1, hs2 x hx] at hxy
        exact absurd hxy Sum.inr_ne_inl
      · rw [hs2 x hx, hs2 y hy] at hxy
        exact Sum.inr.inj hxy
  let e := _root_.Equiv.ofInjective s hs
  let iK : L.Structure (Set.range s) := e.inducedStructure
  let k : N ≃[L] Set.range s := e.inducedStructureEquiv
  have hk : ∀ a, k (f a) = ⟨Sum.inl a, ⟨f a, hs1 a⟩⟩ := fun a => Subtype.ext (hs1 a)
  refine ⟨Set.range s, fun a => ⟨f a, hs1 a⟩, iK, k, k.toEmbedding.comp f, hk, hk, ?_⟩
  rintro ⟨g, hg⟩
  exact ⟨k.toElementaryEmbedding.comp g, fun a => (congrArg k (hg a)).trans (hk a)⟩

/-- **Proposition (Models of the diagrams).** Let `N'` be an `L(M)`-structure, let `N` be its
reduct to `L`, and let `h : M → N` map `a` to the value of `c_a` in `N'`.

1. `N'` is a model of the atomic diagram of `M` if and only if `h` is an embedding of `M` into
   `N`.
2. `N'` is a model of the elementary diagram of `M` if and only if `h` is an elementary embedding
   of `M` into `N`.
3. Let `h` be an embedding. Then there are an extension `N*` of `M` and an isomorphism
   `k : N → N*` with `k(h(a)) = a` for all `a ∈ M`. If `h` is elementary, then `M ≼ N*`.

In Lean: `N` carries both structures, and `IsExpansionOn` says that one is the reduct of the
other. For part 3 a type does not contain another type, so `N*` is a subset `K` of the disjoint
union `M ⊕ N` that contains `M`, and the inclusion of `M` in `K` is an embedding, or an
elementary embedding. -/
@[book "prop:mstr-diagram"]
theorem mstr_diagram [L[[M]].Structure N] [(L.lhomWithConstants M).IsExpansionOn N] :
    (N ⊨ mstrDiagram L M ↔ ∃ f : M ↪[L] N, ∀ a, f a = (L.con a : N)) ∧
    (N ⊨ mstrElementaryDiagram L M ↔ ∃ f : M ↪ₑ[L] N, ∀ a, f a = (L.con a : N)) ∧
    ∀ f : M ↪[L] N, (∀ a, f a = (L.con a : N)) →
      ∃ (K : Set (M ⊕ N)) (hK : ∀ a : M, Sum.inl a ∈ K) (_ : L.Structure K) (k : N ≃[L] K)
        (j : M ↪[L] K), (∀ a, k (f a) = ⟨Sum.inl a, hK a⟩) ∧ (∀ a, j a = ⟨Sum.inl a, hK a⟩) ∧
        ((∃ g : M ↪ₑ[L] N, ∀ a, g a = f a) →
          ∃ j' : M ↪ₑ[L] K, ∀ a, j' a = ⟨Sum.inl a, hK a⟩) :=
  ⟨mstr_model_diagram_iff_embedding, mstr_model_elementaryDiagram_iff,
    fun f _ => mstr_rename f⟩

end DiagramModels

/-! ### Partial elementary maps -/

section PartialMaps

variable {M : Type w} {N : Type w'}

/-- **Definition (Partial elementary map).** Let `M` and `N` be `L`-structures and `A ⊆ M`. A map
`f : A → N` is a partial elementary map from `M` to `N` if `M ⊨ φ(a)` is equivalent to
`N ⊨ φ(f(a))` for each `L`-formula `φ(x)` and each finite tuple `a` in `A`. The formulas without
free variables, with the empty tuple, are included.

In Lean: a tuple of length `n` is a map from `Fin n`, and `n = 0` is allowed. -/
@[book "def:mstr-partial-elementary"]
def MstrIsPartialElementary (L : Language.{u, v}) [L.Structure M] [L.Structure N] (A : Set M)
    (f : A → N) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n)) (a : Fin n → A),
    φ.Realize (fun i => (a i : M)) ↔ φ.Realize (f ∘ a)

variable {L : Language.{u, v}} [L.Structure M] [L.Structure N]

/-- A partial elementary map keeps the formulas with any set of variables, because a formula has
only finitely many free variables. -/
theorem mstr_partial_formula {A : Set M} {f : A → N} (h : MstrIsPartialElementary L A f)
    {α : Type*} (φ : L.Formula α) (a : α → A) :
    φ.Realize (fun i => (a i : M)) ↔ φ.Realize (f ∘ a) := by
  classical
  let e := Fintype.equivFin φ.freeVarFinset
  let ψ : L.Formula (Fin (Fintype.card φ.freeVarFinset)) := φ.restrictFreeVar e
  let b : Fin (Fintype.card φ.freeVarFinset) → A := fun i => a (e.symm i)
  have hb : ∀ x : φ.freeVarFinset, b (e x) = a x := fun x =>
    congrArg (fun y : φ.freeVarFinset => a y) (e.symm_apply_apply x)
  have h1 : ψ.Realize (fun i => (b i : M)) ↔ φ.Realize (fun i => (a i : M)) :=
    BoundedFormula.realize_restrictFreeVar _ fun x => congrArg Subtype.val (hb x)
  have h2 : ψ.Realize (f ∘ b) ↔ φ.Realize (f ∘ a) :=
    BoundedFormula.realize_restrictFreeVar _ fun x => congrArg f (hb x)
  exact h1.symm.trans ((h _ ψ b).trans h2)

/-- One formula that is true in `M` at the elements of `M` becomes true in `N` for a map that
extends a given partial elementary map. -/
theorem mstr_extend_formula [Nonempty N] {A : Set M} {f : A → N}
    (h : MstrIsPartialElementary L A f) (φ : L.Formula M) (hφ : φ.Realize (id : M → M)) :
    ∃ b : M → N, (∀ a : A, b a = f a) ∧ φ.Realize b := by
  classical
  let P := {m : φ.freeVarFinset // (m : M) ∈ A}
  let Q := {m : φ.freeVarFinset // (m : M) ∉ A}
  have hQ : Finite Q := inferInstanceAs (Finite {m : φ.freeVarFinset // (m : M) ∉ A})
  let d : φ.freeVarFinset → P ⊕ Q := fun m =>
    if hm : (m : M) ∈ A then Sum.inl ⟨m, hm⟩ else Sum.inr ⟨m, hm⟩
  have hd1 : ∀ (m : φ.freeVarFinset) (hm : (m : M) ∈ A), d m = Sum.inl ⟨m, hm⟩ :=
    fun m hm => dite_eq_left hm
  have hd2 : ∀ (m : φ.freeVarFinset) (hm : (m : M) ∉ A), d m = Sum.inr ⟨m, hm⟩ :=
    fun m hm => dite_eq_right hm
  let ψ : L.Formula (P ⊕ Q) := φ.restrictFreeVar d
  let p : P → A := fun m => ⟨m.1, m.2⟩
  have hM : (ψ.iExs Q).Realize (fun m : P => (p m : M)) := by
    refine Formula.realize_iExs.2 ⟨fun m => (m.1 : M),
      (BoundedFormula.realize_restrictFreeVar (id : M → M) fun m => ?_).2 hφ⟩
    by_cases hm : (m : M) ∈ A
    · rw [hd1 m hm]; rfl
    · rw [hd2 m hm]; rfl
  obtain ⟨q, hq⟩ := Formula.realize_iExs.1 ((mstr_partial_formula h (ψ.iExs Q) p).1 hM)
  obtain ⟨n₀⟩ := ‹Nonempty N›
  let b : M → N := fun m =>
    if hm : m ∈ A then f ⟨m, hm⟩
    else if hm' : m ∈ φ.freeVarFinset then q ⟨⟨m, hm'⟩, hm⟩ else n₀
  have hb1 : ∀ (m : M) (hm : m ∈ A), b m = f ⟨m, hm⟩ := fun m hm => dite_eq_left hm
  have hb2 : ∀ (m : M) (hm : m ∉ A) (hm' : m ∈ φ.freeVarFinset), b m = q ⟨⟨m, hm'⟩, hm⟩ :=
    fun m hm hm' => (dite_eq_right hm).trans (dite_eq_left hm')
  refine ⟨b, fun a => hb1 a a.2,
    (BoundedFormula.realize_restrictFreeVar b fun m => ?_).1 hq⟩
  by_cases hm : (m : M) ∈ A
  · rw [hd1 m hm]
    exact (hb1 m hm).symm
  · rw [hd2 m hm]
    exact (hb2 m hm m.2).symm

/-- A map that keeps the true formulas with parameters is elementary. -/
theorem mstr_elementary_of_true {K : Type*} [L.Structure K] {j : M → K}
    (h : ∀ ψ : L.Formula M, ψ.Realize (id : M → M) → ψ.Realize j) ⦃n : ℕ⦄
    (φ : L.Formula (Fin n)) (x : Fin n → M) : φ.Realize (j ∘ x) ↔ φ.Realize x := by
  refine ⟨fun hK => ?_, fun hM => Formula.realize_relabel.1
    (h (φ.relabel x) (Formula.realize_relabel.2 hM))⟩
  by_contra hM
  have h1 : (φ.not.relabel x).Realize (id : M → M) :=
    Formula.realize_relabel.2 (Formula.realize_not.2 hM)
  exact Formula.realize_not.1 (Formula.realize_relabel.1 (h _ h1)) hK

/-- **Theorem (Extension of a partial elementary map).** Let `M` and `N` be `L`-structures, let
`A ⊆ M`, and let `f : A → N` be a partial elementary map from `M` to `N`. Then there are an
elementary extension `N*` of `N` and an elementary embedding `g : M → N*` with `g(a) = f(a)` for
all `a ∈ A`.

In Lean: the elementary extension `N*` is a structure `K` with an elementary embedding `i` of
`N`, and the equation is `g(a) = i(f(a))`. The proof follows the book: the constants are the
elements of `N ⊕ M`, and `d m` is the constant for `m`. -/
@[book "thm:mstr-extend-map"]
theorem mstr_extend_map [Nonempty N] {A : Set M} {f : A → N}
    (h : MstrIsPartialElementary L A f) :
    ∃ (K : Type (max u v w w')) (_ : L.Structure K) (i : N ↪ₑ[L] K) (g : M ↪ₑ[L] K),
      ∀ a : A, g a = i (f a) := by
  classical
  let d : M → N ⊕ M := fun m => if hm : m ∈ A then Sum.inl (f ⟨m, hm⟩) else Sum.inr m
  have hd1 : ∀ (m : M) (hm : m ∈ A), d m = Sum.inl (f ⟨m, hm⟩) := fun m hm => dite_eq_left hm
  have hd2 : ∀ m : M, m ∉ A → d m = Sum.inr m := fun m hm => dite_eq_right hm
  let S₁ : L[[N ⊕ M]].Theory := {σ | ∃ φ : L.Formula N, φ.Realize (id : N → N) ∧
    σ = Formula.equivSentence (φ.relabel (Sum.inl : N → N ⊕ M))}
  let S₂ : L[[N ⊕ M]].Theory := {σ | ∃ φ : L.Formula M, φ.Realize (id : M → M) ∧
    σ = Formula.equivSentence (φ.relabel d)}
  have hsat : (S₁ ∪ S₂).IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro T₀ hT₀
    let ι := {σ : L[[N ⊕ M]].Sentence // σ ∈ T₀ ∧ σ ∈ S₂}
    have hι : Finite ι := Finite.of_injective (fun x : ι => (⟨x.1, x.2.1⟩ : T₀))
      fun x y hxy => Subtype.ext (Subtype.mk.inj hxy)
    have hex : ∀ x : ι, ∃ φ : L.Formula M, φ.Realize (id : M → M) ∧
        x.1 = Formula.equivSentence (φ.relabel d) := fun x => x.2.2
    choose φ hφ hσ using hex
    obtain ⟨b, hb, hΦ⟩ :=
      mstr_extend_formula h (Formula.iInf φ) (Formula.realize_iInf.2 hφ)
    let v : N ⊕ M → N := Sum.elim id b
    have hv : v ∘ d = b := funext fun m => by
      by_cases hm : m ∈ A
      · rw [Function.comp_apply, hd1 m hm]
        exact (hb ⟨m, hm⟩).symm
      · rw [Function.comp_apply, hd2 m hm]
        rfl
    let _ : (constantsOn (N ⊕ M)).Structure N := constantsOn.structure v
    have hN : N ⊨ (T₀ : L[[N ⊕ M]].Theory) := by
      rw [Theory.model_iff]
      intro σ hσ₀
      rcases hT₀ hσ₀ with h1 | h2
      · obtain ⟨ψ, hψ, rfl⟩ := h1
        exact (Formula.realize_equivSentence N _).2 (Formula.realize_relabel.2 hψ)
      · have h3 := hσ ⟨σ, hσ₀, h2⟩
        have h4 : (φ ⟨σ, hσ₀, h2⟩).Realize (v ∘ d) := by
          rw [hv]
          exact Formula.realize_iInf.1 hΦ ⟨σ, hσ₀, h2⟩
        have h5 : N ⊨ Formula.equivSentence ((φ ⟨σ, hσ₀, h2⟩).relabel d) :=
          (Formula.realize_equivSentence N _).2 (Formula.realize_relabel.2 h4)
        rw [← h3] at h5
        exact h5
    exact Theory.Model.isSatisfiable N
  obtain ⟨K⟩ := hsat
  let iK : L.Structure K := (L.lhomWithConstants (N ⊕ M)).reduct K
  have hK : ∀ ψ : L.Formula (N ⊕ M), Formula.equivSentence ψ ∈ S₁ ∪ S₂ →
      ψ.Realize (fun a => (L.con a : K)) := fun ψ hψ =>
    (Formula.realize_equivSentence K ψ).1 (Theory.realize_sentence_of_mem (S₁ ∪ S₂) hψ)
  have hi : ∀ φ : L.Formula N, φ.Realize (id : N → N) →
      φ.Realize (fun b : N => (L.con (Sum.inl b : N ⊕ M) : K)) := fun φ hφ =>
    Formula.realize_relabel.1 (hK _ (Or.inl ⟨φ, hφ, rfl⟩))
  have hg : ∀ φ : L.Formula M, φ.Realize (id : M → M) →
      φ.Realize (fun m : M => (L.con (d m) : K)) := fun φ hφ =>
    Formula.realize_relabel.1 (hK _ (Or.inr ⟨φ, hφ, rfl⟩))
  refine ⟨K, iK, ⟨_, mstr_elementary_of_true hi⟩, ⟨_, mstr_elementary_of_true hg⟩, fun a => ?_⟩
  exact congrArg (fun x : N ⊕ M => (L.con x : K)) (hd1 a a.2)

/-- A surjective elementary embedding is an isomorphism. -/
theorem mstr_equiv_of_bijective {K : Type*} [L.Structure K] (g : M ↪ₑ[L] K)
    (h : Function.Bijective g) : Nonempty (M ≃[L] K) :=
  ⟨{ _root_.Equiv.ofBijective g h with
      map_fun' := fun F x => g.map_fun F x
      map_rel' := fun R x => g.map_rel R x }⟩

/-- A structure that is elementarily equivalent to a finite structure has the same number of
elements. -/
theorem mstr_card_eq_of_equivalent (h : M ≅[L] N) [Finite M] :
    Finite N ∧ Nat.card N = Nat.card M := by
  have key : ∀ m : ℕ, (m : Cardinal) ≤ #M ↔ (m : Cardinal) ≤ #N := fun m => by
    simpa only [Sentence.realize_cardGe] using
      elementarilyEquivalent_iff.1 h (Sentence.cardGe L m)
  have h1 : #N ≤ (Nat.card M : Cardinal) := by
    by_contra hlt
    have h2 := Cardinal.natCast_add_one_le_iff.2 (not_le.1 hlt)
    have h3 := (key (Nat.card M + 1)).2 (by push_cast; exact h2)
    rw [← Nat.cast_card, Nat.cast_le] at h3
    omega
  have hN : Finite N :=
    Cardinal.lt_aleph0_iff_finite.1 (h1.trans_lt Cardinal.natCast_lt_aleph0)
  refine ⟨hN, le_antisymm ?_ ?_⟩
  · rw [← Nat.cast_card, Nat.cast_le] at h1
    exact h1
  · have h4 := (key (Nat.card M)).1 (Nat.cast_card (α := M)).le
    rw [← Nat.cast_card, Nat.cast_le] at h4
    exact h4

/-- The empty map is partial elementary between equivalent structures. -/
theorem mstr_empty_partial (h : M ≅[L] N) (f : (∅ : Set M) → N) :
    MstrIsPartialElementary L ∅ f := by
  intro n φ a
  have h1 := elementarilyEquivalent_iff.1 h (φ.relabel fun i => ((a i).2 : False).elim)
  have hM : Sentence.Realize M (φ.relabel fun i => ((a i).2 : False).elim) ↔
      φ.Realize (fun i => (a i : M)) := by
    refine Formula.realize_relabel.trans (iff_of_eq (congrArg φ.Realize ?_))
    exact funext fun i => ((a i).2 : False).elim
  have hN : Sentence.Realize N (φ.relabel fun i => ((a i).2 : False).elim) ↔
      φ.Realize (f ∘ a) := by
    refine Formula.realize_relabel.trans (iff_of_eq (congrArg φ.Realize ?_))
    exact funext fun i => ((a i).2 : False).elim
  exact hM.symm.trans (h1.trans hN)

/-- **Corollary (Common elementary extension).** Two `L`-structures `M` and `N` are elementarily
equivalent if and only if there is an elementary extension `N*` of `N` with an elementary
embedding of `M` into `N*`. If `M ≡ N` and `N` is finite, then `M` and `N` are isomorphic.

In Lean: the elementary extension is a structure `K` with an elementary embedding of `N`. -/
@[book "cor:mstr-common-extension"]
theorem mstr_common_extension [Nonempty M] [Nonempty N] :
    ((M ≅[L] N) ↔ ∃ (K : Type (max u v w w')) (_ : L.Structure K),
      Nonempty (N ↪ₑ[L] K) ∧ Nonempty (M ↪ₑ[L] K)) ∧
    ((M ≅[L] N) → Finite N → Nonempty (M ≃[L] N)) := by
  have h1 : (M ≅[L] N) → ∃ (K : Type (max u v w w')) (_ : L.Structure K),
      Nonempty (N ↪ₑ[L] K) ∧ Nonempty (M ↪ₑ[L] K) := fun h => by
    obtain ⟨K, iK, i, g, -⟩ :=
      mstr_extend_map (mstr_empty_partial h fun a => (a.2 : False).elim)
    exact ⟨K, iK, ⟨i⟩, ⟨g⟩⟩
  refine ⟨⟨h1, ?_⟩, fun h hN => ?_⟩
  · rintro ⟨K, _, ⟨i⟩, ⟨g⟩⟩
    exact g.elementarilyEquivalent.trans i.elementarilyEquivalent.symm
  · obtain ⟨K, _, ⟨i⟩, ⟨g⟩⟩ := h1 h
    obtain ⟨hK, hKN⟩ := mstr_card_eq_of_equivalent i.elementarilyEquivalent
    obtain ⟨hM, hMN⟩ := mstr_card_eq_of_equivalent h.symm
    obtain ⟨e₁⟩ := mstr_equiv_of_bijective i (i.injective.bijective_of_nat_card_le hKN.le)
    obtain ⟨e₂⟩ := mstr_equiv_of_bijective g
      (g.injective.bijective_of_nat_card_le (hKN.trans hMN.symm).le)
    exact ⟨e₁.symm.comp e₂⟩

end PartialMaps

/-! ### Elementary chains -/

section Chains

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {I : Type*} [LinearOrder I]

/-- A family of substructures `Mᵢ` of `M` is an elementary chain when `Mᵢ ≼ Mⱼ` for `i < j`: the
inclusion of `Mᵢ` in `Mⱼ` is an elementary embedding. -/
def MstrIsElementaryChain (S : I → L.Substructure M) : Prop :=
  ∀ i j, i < j → ∃ f : S i ↪ₑ[L] S j, ∀ x, (f x : M) = x

/-- The induction of the theorem on elementary chains, for all members at the same time. -/
theorem mstr_chain_realize {S : I → L.Substructure M} (hS : MstrIsElementaryChain S)
    (hU : ∀ x : M, ∃ i, x ∈ S i) {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∀ (i : I) (v : Empty → M) (w : Empty → S i) (xs : Fin n → S i),
      φ.Realize v ((S i).subtype ∘ xs) ↔ φ.Realize w xs := by
  induction φ with
  | falsum => exact fun i v w xs => Iff.rfl
  | equal t₁ t₂ =>
    intro i v w xs
    obtain rfl : v = (S i).subtype ∘ w := Subsingleton.elim _ _
    exact (BoundedFormula.IsAtomic.equal t₁ t₂).isQF.realize_embedding (S i).subtype
  | rel R ts =>
    intro i v w xs
    obtain rfl : v = (S i).subtype ∘ w := Subsingleton.elim _ _
    exact (BoundedFormula.IsAtomic.rel R ts).isQF.realize_embedding (S i).subtype
  | imp φ ψ ih₁ ih₂ =>
    intro i v w xs
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, ih₁ i v w xs, ih₂ i v w xs]
  | all φ ih =>
    intro i v w xs
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    refine ⟨fun h a => ?_, fun h a => ?_⟩
    · have h1 := h ((S i).subtype a)
      rw [← Fin.comp_snoc] at h1
      exact (ih i v w _).1 h1
    · obtain ⟨j, hij, ha⟩ : ∃ j, i ≤ j ∧ a ∈ S j := by
        obtain ⟨j, hj⟩ := hU a
        rcases le_or_gt i j with hij | hij
        · exact ⟨j, hij, hj⟩
        · obtain ⟨f, hf⟩ := hS j i hij
          exact ⟨i, le_rfl, by simpa only [hf] using (f ⟨a, hj⟩).2⟩
      obtain ⟨f, hf⟩ : ∃ f : S i ↪ₑ[L] S j, ∀ x, (f x : M) = x := by
        rcases hij.eq_or_lt with rfl | hij
        · exact ⟨ElementaryEmbedding.refl L _, fun _ => rfl⟩
        · exact hS i j hij
      have h1 : φ.all.Realize (f ∘ w) (f ∘ xs) :=
        (f.map_boundedFormula φ.all w xs).2 (BoundedFormula.realize_all.2 h)
      have h2 := (ih j v (f ∘ w) (Fin.snoc (f ∘ xs) ⟨a, ha⟩)).2
        (BoundedFormula.realize_all.1 h1 ⟨a, ha⟩)
      rw [Fin.comp_snoc] at h2
      have e : (S j).subtype ∘ (f ∘ xs) = (S i).subtype ∘ xs := funext fun k => hf (xs k)
      rw [e] at h2
      exact h2

/-- **Theorem (Union of an elementary chain).** Let `M` be the union of an elementary chain
`(Mᵢ)`, for `i` in a nonempty linear order `I`.

1. `Mᵢ ≼ M` for each `i`.
2. If `N` is a structure with `Mᵢ ≼ N` for each `i`, then `M ≼ N`.

In Lean: the members of the chain are substructures `S i` of `M` whose union is `M`. In part 2 a
map `g : M → N` takes the place of the inclusion of `M` in `N`: when `g` is an elementary
embedding on each `S i`, it is an elementary embedding. -/
@[book "thm:mstr-elementary-chain"]
theorem mstr_elementary_chain [Nonempty I] {S : I → L.Substructure M}
    (hS : MstrIsElementaryChain S) (hU : ∀ x : M, ∃ i, x ∈ S i) :
    (∀ i, (S i).IsElementary) ∧
    ∀ (N : Type w') [L.Structure N] (g : M → N),
      (∀ i, ∃ f : S i ↪ₑ[L] N, ∀ x, f x = g x) → ∃ f : M ↪ₑ[L] N, ∀ x, f x = g x := by
  have h1 : ∀ i, (S i).IsElementary := fun i n φ x =>
    φ.realize_relabel_sumInr.symm.trans
      ((mstr_chain_realize hS hU _ i default default x).trans φ.realize_relabel_sumInr)
  refine ⟨h1, fun N _ g hg => ⟨⟨g, fun n φ x => ?_⟩, fun _ => rfl⟩⟩
  choose m hm using fun k => hU (x k)
  obtain ⟨i, hi⟩ := Finite.exists_le m
  have hx : ∀ k, x k ∈ S i := fun k => by
    rcases (hi k).eq_or_lt with h | h
    · exact h ▸ hm k
    · obtain ⟨f, hf⟩ := hS (m k) i h
      simpa only [hf] using (f ⟨x k, hm k⟩).2
  obtain ⟨f, hf⟩ := hg i
  let y : Fin n → S i := fun k => ⟨x k, hx k⟩
  have e : g ∘ x = f ∘ y := funext fun k => (hf (y k)).symm
  rw [e, f.map_formula]
  exact (h1 i φ y).symm

end Chains

/-! ### Elementary substructures and models of a given size -/

section Sizes

/-- The size `|L|` of a language in the book: the number of its formulas, which is the larger one
of `ℵ₀` and the number of its symbols. -/
noncomputable def mstrSize (L : Language.{u, v}) : Cardinal.{max u v} :=
  max ℵ₀ L.card

variable {L : Language.{u, v}}

theorem mstr_aleph0_le {κ : Cardinal.{w}}
    (h : Cardinal.lift.{w} (mstrSize L) ≤ Cardinal.lift.{max u v} κ) : ℵ₀ ≤ κ :=
  Cardinal.aleph0_le_lift.1 ((Cardinal.aleph0_le_lift.2 (le_max_left _ _)).trans h)

theorem mstr_card_le {κ : Cardinal.{w}}
    (h : Cardinal.lift.{w} (mstrSize L) ≤ Cardinal.lift.{max u v} κ) :
    Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ :=
  (Cardinal.lift_le.2 (le_max_right _ _)).trans h

/-- **Theorem (Elementary substructures of a given size).** Let `M` be an `L`-structure, let
`X ⊆ M`, and let `κ` be a cardinal with `|X| + |L| ≤ κ ≤ |M|`. Then there is an elementary
substructure `N` of `M` with `X ⊆ N` and `|N| = κ`.

In Lean: `|L|` is `mstrSize L`, and the sizes are compared as lifted cardinals. The proof is
Mathlib's `exists_elementarySubstructure_card_eq`. -/
@[book "thm:mstr-downward"]
theorem mstr_downward {M : Type w} [L.Structure M] (X : Set M) (κ : Cardinal.{w})
    (h₁ : Cardinal.lift.{max u v} #X + Cardinal.lift.{w} (mstrSize L) ≤
      Cardinal.lift.{max u v} κ) (h₂ : κ ≤ #M) :
    ∃ S : L.ElementarySubstructure M, X ⊆ S ∧ #S = κ := by
  have hX : #X ≤ κ := Cardinal.lift_le.1 (le_self_add.trans h₁)
  have hL : Cardinal.lift.{w} (mstrSize L) ≤ Cardinal.lift.{max u v} κ := le_add_self.trans h₁
  obtain ⟨S, hXS, hS⟩ := exists_elementarySubstructure_card_eq (L := L) X κ (mstr_aleph0_le hL)
    (Cardinal.lift_le.2 hX) (mstr_card_le hL) (Cardinal.lift_le.2 h₂)
  exact ⟨S, hXS, Cardinal.lift_inj.1 hS⟩

/-- **Corollary (A model of each size).** Let `M` be an infinite `L`-structure and let
`κ ≥ |L|` be a cardinal. Then there is a structure `N` with `N ≡ M` and `|N| = κ`. So a set of
`L`-sentences with an infinite model has a model of size `κ` for each `κ ≥ |L|`.

In Lean: `|L|` is `mstrSize L`. The proof is Mathlib's `exists_elementarilyEquivalent_card_eq`. -/
@[book "cor:mstr-each-size"]
theorem mstr_each_size (M : Type w) [L.Structure M] [Infinite M] (κ : Cardinal.{w'})
    (h : Cardinal.lift.{w'} (mstrSize L) ≤ Cardinal.lift.{max u v} κ) :
    (∃ N : CategoryTheory.Bundled.{w'} L.Structure, (N ≅[L] M) ∧ #N = κ) ∧
    ∀ T : L.Theory, M ⊨ T → ∃ N : Theory.ModelType.{u, v, w'} T, #N = κ := by
  obtain ⟨N, hMN, hN⟩ :=
    exists_elementarilyEquivalent_card_eq L M κ (mstr_aleph0_le h) (mstr_card_le h)
  refine ⟨⟨N, hMN.symm, hN⟩, fun T hT => ?_⟩
  have h1 : Nonempty N := hMN.nonempty
  have h2 : N ⊨ T := hMN.theory_model
  exact ⟨Theory.ModelType.of T N, hN⟩

/-- **Theorem (Vaught's test).** Let `T` be a set of `L`-sentences that has a model and has no
finite models. Suppose that `T` is `κ`-categorical for one cardinal `κ ≥ |L|`. Then `T` is
complete.

In Lean: `|L|` is `mstrSize L`, and `κ.Categorical T` says that all models of size `κ` are
isomorphic. The proof is Mathlib's `Cardinal.Categorical.isComplete`. -/
@[book "thm:mstr-vaught"]
theorem mstr_vaught (T : L.Theory) (κ : Cardinal.{w}) (hS : T.IsSatisfiable)
    (hT : ∀ M : Theory.ModelType.{u, v, max u v} T, Infinite M) (hκ : κ.Categorical T)
    (h : Cardinal.lift.{w} (mstrSize L) ≤ Cardinal.lift.{max u v} κ) : T.IsComplete :=
  Cardinal.Categorical.isComplete κ T hκ (mstr_aleph0_le h) (mstr_card_le h) hS hT

end Sizes

end Math3.F8
