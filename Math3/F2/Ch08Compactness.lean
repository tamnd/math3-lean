/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.ModelTheory.Skolem
import Mathlib.ModelTheory.Algebra.Field.CharP
import Mathlib.Order.Filter.Bases.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Math3.Core

/-!
# F2 Chapter 8: compactness and the Löwenheim-Skolem theorems

This module ties the definitions and the main results of Chapter 8 of the volume F2 to the model
theory of Mathlib.

* The compactness theorem, for satisfiability and for consequence.
* Large finite models give an infinite model, finiteness is not first-order, and a sentence true
  in characteristic `0` is true in each large characteristic.
* Ultrafilters, ultraproducts, the theorem of Łoś and the diagonal embedding.
* Elementary equivalence, elementary substructures and embeddings, and the Tarski-Vaught test.
* The downward and the upward Löwenheim-Skolem theorems.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F2

open FirstOrder FirstOrder.Language Cardinal

universe u v w w' w''

/-! ### Compactness -/

/-- **Theorem (Compactness).** A set `T` of sentences has a model if and only if each finite
subset of `T` has a model.

In Lean: Mathlib's `Theory.isSatisfiable_iff_isFinitelySatisfiable`. A finite subset is a
`Finset` of sentences. -/
@[book "thm:lsk-compactness"]
theorem lsk_compactness {L : Language.{u, v}} (T : L.Theory) :
    T.IsSatisfiable ↔
      ∀ T0 : Finset L.Sentence, (T0 : L.Theory) ⊆ T → Theory.IsSatisfiable (T0 : L.Theory) :=
  Theory.isSatisfiable_iff_isFinitelySatisfiable

/-- **Corollary (Compactness for consequences).** If `T ⊨ σ`, then `T₀ ⊨ σ` for some finite
subset `T₀` of `T`.

In Lean: one direction of Mathlib's `Theory.models_iff_finset_models`. -/
@[book "cor:lsk-compactness-consequence"]
theorem lsk_compactness_consequence {L : Language.{u, v}} (T : L.Theory) (σ : L.Sentence)
    (h : T ⊨ᵇ σ) : ∃ T0 : Finset L.Sentence, (T0 : L.Theory) ⊆ T ∧ (T0 : L.Theory) ⊨ᵇ σ :=
  Theory.models_iff_finset_models.1 h

/-! ### First uses of compactness -/

/-- **Proposition (Large finite models give an infinite model).** Let `T` have, for each `n`, a
finite model with at least `n` elements. Then `T` has an infinite model.

In Lean: the models are bundled as `T.ModelType`, and `Nat.card` counts a finite model. The
proof applies compactness to `T` together with the sentences `λₙ` of `Sentence.cardGe`. -/
@[book "prop:lsk-large-finite-models"]
theorem lsk_large_finite_models {L : Language.{u, v}} (T : L.Theory)
    (h : ∀ n : ℕ, ∃ M : Theory.ModelType.{u, v, w} T, Finite M ∧ n ≤ Nat.card M) :
    ∃ M : Theory.ModelType.{u, v, max u v} T, Infinite M := by
  have hsat : Theory.IsSatisfiable (⋃ n : ℕ, T ∪ {Sentence.cardGe L n}) := by
    rw [Theory.isSatisfiable_iUnion_iff_isSatisfiable_iUnion_finset]
    intro s
    obtain ⟨M, hfin, hM⟩ := h (s.sup id)
    have hmod : (M : Type w) ⊨ ⋃ i ∈ s, T ∪ {Sentence.cardGe L i} := by
      rw [Theory.model_iff]
      intro φ hφ
      obtain ⟨i, hi, hφ'⟩ := Set.mem_iUnion₂.1 hφ
      rcases hφ' with hφ' | hφ'
      · exact Theory.realize_sentence_of_mem T hφ'
      · rw [Set.mem_singleton_iff.1 hφ', Sentence.realize_cardGe, ← Nat.cast_card]
        exact Nat.cast_le.2 ((Finset.le_sup (f := id) hi).trans hM)
    exact Theory.Model.isSatisfiable M
  obtain ⟨N⟩ := hsat
  have hT : (N : Type (max u v)) ⊨ T :=
    Theory.Model.mono N.is_model fun φ hφ => Set.mem_iUnion.2 ⟨0, Set.mem_union_left _ hφ⟩
  have hinf : (N : Type (max u v)) ⊨ L.infiniteTheory := by
    refine Theory.Model.mono N.is_model ?_
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.2 ⟨n, Set.mem_union_right _ (Set.mem_singleton _)⟩
  exact ⟨Theory.ModelType.of T N, (model_infiniteTheory_iff (L := L)).1 hinf⟩

/-- The structure on an inhabited type in which each function symbol takes the default value and
no relation holds. -/
@[instance_reducible]
def lskTrivialStructure (L : Language.{u, v}) (M : Type w) [Inhabited M] : L.Structure M where
  funMap := fun _ _ => default
  RelMap := fun _ _ => False

/-- **Proposition (Finiteness is not first-order).** No set of sentences has as its models
exactly the structures with a finite universe. No single sentence has as its models exactly the
structures with an infinite universe.

In Lean: the structures range over the nonempty types of the universe `max u v` of the
language. The first part uses `lsk_large_finite_models` on the finite structures
`ULift (Fin (n + 1))`, and the second part applies the first one to `{¬σ}`. -/
@[book "prop:lsk-finite-not-axiomatizable"]
theorem lsk_finite_not_axiomatizable (L : Language.{u, v}) :
    (¬∃ T : L.Theory, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M],
      M ⊨ T ↔ Finite M) ∧
    ¬∃ σ : L.Sentence, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M],
      M ⊨ σ ↔ Infinite M := by
  have h1 : ¬∃ T : L.Theory, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M],
      M ⊨ T ↔ Finite M := by
    rintro ⟨T, hT⟩
    have hmod : ∀ n : ℕ, ∃ M : Theory.ModelType.{u, v, max u v} T, Finite M ∧ n ≤ Nat.card M := by
      intro n
      let _ := lskTrivialStructure L (ULift.{max u v} (Fin (n + 1)))
      have : ULift.{max u v} (Fin (n + 1)) ⊨ T := (hT _).2 inferInstance
      refine ⟨Theory.ModelType.of T (ULift.{max u v} (Fin (n + 1))),
        inferInstanceAs (Finite (ULift.{max u v} (Fin (n + 1)))), ?_⟩
      change n ≤ Nat.card (ULift.{max u v} (Fin (n + 1)))
      rw [Nat.card_ulift, Nat.card_fin]
      omega
    obtain ⟨M, hM⟩ := lsk_large_finite_models T hmod
    exact absurd ((hT M).1 M.is_model) (not_finite_iff_infinite.2 hM)
  refine ⟨h1, ?_⟩
  rintro ⟨σ, hσ⟩
  refine h1 ⟨{∼σ}, ?_⟩
  intro M _ _
  rw [Theory.model_singleton_iff, Sentence.realize_not, hσ M, not_infinite_iff_finite]

/-- **Proposition (From characteristic 0 to large characteristic).** Let `σ` be a sentence of
the language of rings that is true in each field of characteristic `0`. Then there is `N` such
that `σ` is true in each field of characteristic `p`, for each prime `p > N`.

In Lean: Mathlib's `Theory.fieldOfChar p` is the theory of the fields of characteristic `p`.
Compactness gives finitely many axioms `p ≠ 0` that suffice, and `N` bounds their primes. -/
@[book "prop:lsk-char-p"]
theorem lsk_char_p (σ : Language.ring.Sentence) (h : Theory.fieldOfChar 0 ⊨ᵇ σ) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → Theory.fieldOfChar p ⊨ᵇ σ := by
  rw [Theory.models_iff_finset_models] at h
  obtain ⟨T0, hT0, h⟩ := h
  have f : ∀ ψ ∈ Theory.fieldOfChar 0,
      ∃ b : ℕ, ∀ p : ℕ, p.Prime → b < p → Theory.fieldOfChar p ⊨ᵇ ψ := by
    intro ψ hψ
    simp only [Theory.fieldOfChar, ↓reduceIte, Set.mem_union, Set.mem_image] at hψ
    rcases hψ with hψ | ⟨q, hq, rfl⟩
    · refine ⟨0, fun p _ _ => Theory.models_sentence_of_mem ?_⟩
      rw [Theory.fieldOfChar]
      exact Set.mem_union_left _ hψ
    · refine ⟨q, fun p hp hqp => ?_⟩
      rw [Theory.models_sentence_iff]
      intro K
      have : Theory.field.Model K := by
        refine Theory.Model.mono K.is_model ?_
        rw [Theory.fieldOfChar]
        exact Set.subset_union_left
      let _ := Field.fieldOfModelField K
      let _ := Field.compatibleRingOfModelField K
      have := Field.charP_of_model_fieldOfChar p K
      change ¬Formula.Realize (Field.eqZero q) (default : Empty → K)
      rw [Field.realize_eqZero, CharP.cast_eq_zero_iff K p]
      intro hdvd
      exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).1 hdvd) (by omega)
  choose! b hb using f
  refine ⟨T0.sup b, fun p hp hNp => Theory.models_of_models_theory (fun ψ hψ => ?_) h⟩
  exact hb ψ (hT0 hψ) p hp ((Finset.le_sup (f := b) (Finset.mem_coe.1 hψ)).trans_lt hNp)

/-! ### Ultraproducts -/

/-- **Lemma (Ultrafilters that contain a family).** Let `X` be a family of subsets of `I` such
that each intersection of finitely many members of `X` is nonempty. Then there is an
ultrafilter `U` on `I` with `X ⊆ U`.

In Lean: the hypothesis is the one of Mathlib's `Filter.generate_neBot_iff`, with the empty
intersection `I` included. The ultrafilter is `Ultrafilter.of` the filter generated by `X`. -/
@[book "lem:lsk-fip"]
theorem lsk_fip {I : Type w} (X : Set (Set I))
    (h : ∀ t ⊆ X, t.Finite → (⋂₀ t).Nonempty) : ∃ U : Ultrafilter I, ∀ s ∈ X, s ∈ U := by
  have : (Filter.generate X).NeBot := Filter.generate_neBot_iff.2 h
  exact ⟨Ultrafilter.of (Filter.generate X),
    fun s hs => Ultrafilter.of_le _ (Filter.mem_generate_of_mem hs)⟩

/-- **Definition (Ultraproduct).** For an ultrafilter `U` on `I`, the ultraproduct `∏ Aᵢ / U` has
as elements the classes of the maps `a` with `a(i) ∈ Aᵢ`, two maps being equal when they agree
on a set of `U`.

In Lean: Mathlib's `Filter.Product`, with the structure `Ultraproduct.structure` when each
`M a` is an `L`-structure. -/
@[book "def:lsk-ultraproduct"]
abbrev LskUltraproduct {I : Type w} (U : Ultrafilter I) (M : I → Type w') : Type (max w w') :=
  (U : Filter I).Product M

/-- **Theorem (Łoś).** Let `A = ∏ Aᵢ / U`. Then `A ⊨ φ[[a₁], …, [aₙ]]` if and only if the set of
the `i` with `Aᵢ ⊨ φ[a₁(i), …, aₙ(i)]` is in `U`. In particular, a sentence is true in `A` if
and only if it is true in the `Aᵢ` for a set of `i` in `U`.

In Lean: Mathlib's `Ultraproduct.realize_formula_cast` and `Ultraproduct.sentence_realize`. The
free variables of `φ` range over a type `β`, and "a set in `U`" is `∀ᶠ i in U`. -/
@[book "thm:lsk-los"]
theorem lsk_los {L : Language.{u, v}} {I : Type w} (U : Ultrafilter I) {M : I → Type w'}
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] {β : Type w''} (φ : L.Formula β)
    (x : β → ∀ i, M i) :
    (φ.Realize (fun b => (x b : (U : Filter I).Product M)) ↔
      ∀ᶠ i in (U : Filter I), φ.Realize fun b => x b i) ∧
    ∀ σ : L.Sentence, ((U : Filter I).Product M ⊨ σ ↔ ∀ᶠ i in (U : Filter I), M i ⊨ σ) :=
  ⟨Ultraproduct.realize_formula_cast φ x, fun σ => Ultraproduct.sentence_realize σ⟩

/-- **Proposition (The diagonal embedding).** The map that sends `b` to the class of the constant
map with value `b` is an elementary embedding of `B` into the ultrapower `B^I / U`.

In Lean: the statement says that the map keeps each formula, which is what an elementary
embedding means. It follows from Łoś, since a statement that does not depend on `i` holds on a
set of `U` exactly when it holds. -/
@[book "prop:lsk-diagonal"]
theorem lsk_diagonal {L : Language.{u, v}} {I : Type w} (U : Ultrafilter I) (B : Type w')
    [L.Structure B] [Nonempty B] {β : Type w''} (φ : L.Formula β) (x : β → B) :
    φ.Realize (fun b => ((fun _ => x b : I → B) : (U : Filter I).Product fun _ => B)) ↔
      φ.Realize x :=
  (Ultraproduct.realize_formula_cast (M := fun _ : I => B) φ fun b _ => x b).trans
    Filter.eventually_const

/-! ### Elementary substructures -/

/-- **Definition (Elementary equivalence).** Two structures are elementarily equivalent when they
satisfy the same sentences.

In Lean: Mathlib's `M ≅[L] N`, which says that `M` and `N` have the same complete theory. -/
@[book "def:lsk-elementary-equivalence"]
abbrev LskElementarilyEquivalent (L : Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  M ≅[L] N

/-- **Definition (Elementary substructure).** A substructure `A ⊆ B` is elementary when each
formula has the same truth value in `A` and in `B` at each tuple of `A`.

In Lean: Mathlib's `L.ElementarySubstructure M`, a substructure with the property
`Substructure.IsElementary`. -/
@[book "def:lsk-elementary-substructure"]
abbrev LskElementarySubstructure (L : Language.{u, v}) (M : Type w) [L.Structure M] : Type w :=
  L.ElementarySubstructure M

/-- **Definition (Elementary embedding).** An elementary embedding of `A` into `B` is a map
`h : A → B` such that `A ⊨ φ[a₁, …, aₙ]` if and only if `B ⊨ φ[h(a₁), …, h(aₙ)]` for each
formula `φ`.

In Lean: Mathlib's `M ↪ₑ[L] N`. -/
@[book "def:lsk-elementary-embedding"]
abbrev LskElementaryEmbedding (L : Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Type (max w w') :=
  M ↪ₑ[L] N

/-- **Theorem (Tarski-Vaught test).** Let `A ⊆ B`. Then `A ≼ B` if and only if, for each formula
`φ(x₁, …, xₙ, y)` and all `a₁, …, aₙ ∈ A`: if `B ⊨ ∃y φ[a₁, …, aₙ]`, then
`B ⊨ φ[a₁, …, aₙ, b]` for some `b ∈ A`.

In Lean: the formula `φ` has its `n + 1` variables as bound variables, the last one being `y`,
and `Fin.snoc` appends the value of `y`. Mathlib's `Substructure.isElementary_of_exists` is the
direction from right to left. -/
@[book "thm:lsk-tarski-vaught"]
theorem lsk_tarski_vaught {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (S : L.Substructure M) :
    S.IsElementary ↔ ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) (x : Fin n → S) (a : M),
      φ.Realize default (Fin.snoc ((↑) ∘ x) a : _ → M) →
        ∃ b : S, φ.Realize default (Fin.snoc ((↑) ∘ x) b : _ → M) := by
  refine ⟨fun hS n φ x a ha => ?_, S.isElementary_of_exists⟩
  let E : L.ElementarySubstructure M := ⟨S, hS⟩
  have key : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty k) (xs : Fin k → S),
      ψ.Realize default (((↑) : S → M) ∘ xs) ↔ ψ.Realize default xs := by
    intro k ψ xs
    have h := E.subtype.map_boundedFormula ψ default xs
    rw [Unique.eq_default (E.subtype ∘ default), ElementarySubstructure.coe_subtype] at h
    exact h
  have hex : (φ.ex).Realize default (((↑) : S → M) ∘ x) := BoundedFormula.realize_ex.2 ⟨a, ha⟩
  obtain ⟨b, hb⟩ := BoundedFormula.realize_ex.1 ((key φ.ex x).1 hex)
  refine ⟨b, ?_⟩
  have h := (key φ (Fin.snoc x b : Fin (n + 1) → S)).2 hb
  rwa [Fin.comp_snoc] at h

/-! ### The Löwenheim-Skolem theorems -/

/-- **Definition (Skolem function).** A Skolem function for `φ(x₁, …, xₙ, y)` in `B` is a map
`f : Bⁿ → B` such that `B ⊨ φ[b₁, …, bₙ, f(b₁, …, bₙ)]` whenever `B ⊨ ∃y φ[b₁, …, bₙ]`.

In Lean: the formula has its `n + 1` variables as bound variables, the last one being `y`. -/
@[book "def:lsk-skolem-function"]
def LskIsSkolemFunction {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    (φ : L.BoundedFormula Empty (n + 1)) (f : (Fin n → M) → M) : Prop :=
  ∀ b : Fin n → M, (∃ a : M, φ.Realize default (Fin.snoc b a : _ → M)) →
    φ.Realize default (Fin.snoc b (f b) : _ → M)

/-- **Theorem (Downward Löwenheim-Skolem theorem).** Let `L` be countable, `B` an `L`-structure
and `X ⊆ B` countable. Then `B` has a countable elementary substructure that contains `X`.

In Lean: `L.card ≤ ℵ₀` says that `L` is countable. For an infinite `M` this is Mathlib's
`exists_elementarySubstructure_card_eq` with `κ = ℵ₀`; a finite `M` is its own elementary
substructure. -/
@[book "thm:lsk-downward"]
theorem lsk_downward {L : Language.{u, v}} (hL : L.card ≤ ℵ₀) {M : Type w} [L.Structure M]
    (X : Set M) (hX : X.Countable) :
    ∃ S : L.ElementarySubstructure M, X ⊆ S ∧ Countable S := by
  rcases finite_or_infinite M with hM | hM
  · exact ⟨⊤, fun x _ => ElementarySubstructure.mem_top x, inferInstance⟩
  · obtain ⟨S, hXS, hS⟩ := exists_elementarySubstructure_card_eq (L := L) X (ℵ₀ : Cardinal.{w})
      le_rfl (by simpa using Cardinal.mk_le_aleph0_iff.2 hX.to_subtype) (by simpa using hL)
      (by simp)
    have hS' : #S = ℵ₀ := by simpa using hS
    exact ⟨S, hXS, Cardinal.mk_le_aleph0_iff.1 hS'.le⟩

/-- **Theorem (Upward Löwenheim-Skolem theorem).** Let `A` be infinite and let `K` be at least as
large as `A` and as the set of formulas. Then there is a structure `B` with a bijection from `K`
onto `B` and an elementary embedding of `A` into `B`.

In Lean: the sizes are compared as lifted cardinals. Since `A` is infinite, `K` is at least as
large as the set of formulas when `#K` is at least `L.card`. The proof is Mathlib's
`exists_elementaryEmbedding_card_eq_of_ge` with `κ = #K`. -/
@[book "thm:lsk-upward"]
theorem lsk_upward {L : Language.{u, v}} (M : Type w) [L.Structure M] [Infinite M] (K : Type w')
    (hM : Cardinal.lift.{w'} #M ≤ Cardinal.lift.{w} #K)
    (hL : Cardinal.lift.{w'} L.card ≤ Cardinal.lift.{max u v} #K) :
    ∃ N : CategoryTheory.Bundled.{w'} L.Structure, Nonempty (K ≃ N) ∧ Nonempty (M ↪ₑ[L] N) := by
  obtain ⟨N, hN, hcard⟩ :=
    exists_elementaryEmbedding_card_eq_of_ge (L := L) (M := M) (κ := #K) hL hM
  exact ⟨N, ⟨(Cardinal.eq.1 hcard).some.symm⟩, hN⟩

/-- **Corollary (Models of each infinite size).** Let `L` be countable and let `T` have an
infinite model. Then for each infinite set `K`, `T` has a model whose universe is in bijection
with `K`.

In Lean: Mathlib's `Theory.exists_model_card_eq` with `κ = #K`. -/
@[book "cor:lsk-no-fixed-size"]
theorem lsk_no_fixed_size {L : Language.{u, v}} (hL : L.card ≤ ℵ₀) (T : L.Theory)
    (h : ∃ M : Theory.ModelType.{u, v, max u v} T, Infinite M) (K : Type w) [Infinite K] :
    ∃ N : Theory.ModelType.{u, v, w} T, Nonempty (K ≃ N) := by
  have h2 : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} #K :=
    (Cardinal.lift_le_aleph0.2 hL).trans (Cardinal.aleph0_le_lift.2 (Cardinal.aleph0_le_mk K))
  obtain ⟨N, hN⟩ := Theory.exists_model_card_eq h #K (Cardinal.aleph0_le_mk K) h2
  exact ⟨N, ⟨(Cardinal.eq.1 hN).some.symm⟩⟩

end Math3.F2
