/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Satisfiability
import Math3.Core

/-!
# F2 Chapter 5: first-order languages

This module ties the definitions and the main results of Chapter 5 of the volume F2 to the model
theory of Mathlib.

* Languages, terms, formulas, sentences and structures, as `FirstOrder.Language`,
  `Language.Term`, `Language.Formula`, `Language.Sentence` and `Language.Structure`.
* The value of a term, satisfaction and the coincidence lemma.
* Models, consequence and the sentences that count elements.
* Substitution in terms and in formulas.
* Substructures, isomorphisms and the prenex form.

Mathlib writes formulas with de Bruijn indices for the bound variables: a formula of
`L.BoundedFormula α n` has free variables in `α` and `n` bound variables that are still free in
the body. So substitution never captures a variable, and the condition "substitutable" of the
book always holds.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F2

open FirstOrder FirstOrder.Language Cardinal

universe u v w w' w''

/-! ### Languages and terms -/

/-- **Definition (First-order language).** A first-order language is a set of constant symbols,
function symbols and relation symbols, each function or relation symbol with an arity.

In Lean: a language of Mathlib's type `FirstOrder.Language` is given by a type `Functions n` of
the `n`-ary function symbols and a type `Relations n` of the `n`-ary relation symbols, for each
`n`. A constant symbol is a function symbol of arity `0`. -/
@[book "def:fol-language"]
abbrev FolLanguage (Funcs : ℕ → Type u) (Rels : ℕ → Type v) : Language.{u, v} :=
  ⟨Funcs, Rels⟩

/-- **Definition (Term).** A term of `L` is a variable, or `f t₁ ⋯ tₙ` for an `n`-ary function
symbol `f` and terms `t₁, …, tₙ`.

In Lean: Mathlib's `L.Term α` is the inductive type of the terms with variables in `α`, with the
two constructors `var` and `func`. A constant symbol is a function symbol of arity `0`. -/
@[book "def:fol-term"]
abbrev FolTerm (L : Language.{u, v}) (α : Type w) : Type (max u w) := L.Term α

/-- **Theorem (Unique readability of terms).** Each term is a variable or `f t₁ ⋯ tₙ`, and not
both. In the last case `f` and the terms `t₁, …, tₙ` are determined by the term.

In Lean: terms form an inductive type, so the two forms are different constructors, and each
constructor is injective. The function symbol and the terms are equal up to the arity, which
also agrees. -/
@[book "thm:fol-unique-readability"]
theorem fol_unique_readability {L : Language.{u, v}} {α : Type w} :
    (∀ (x : α) {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term α),
      (Term.var x : L.Term α) ≠ Term.func f ts) ∧
    (∀ x y : α, (Term.var x : L.Term α) = Term.var y → x = y) ∧
    (∀ {l l' : ℕ} (f : L.Functions l) (g : L.Functions l') (ts : Fin l → L.Term α)
      (us : Fin l' → L.Term α), Term.func f ts = Term.func g us →
        l = l' ∧ HEq f g ∧ HEq ts us) := by
  refine ⟨fun x l f ts h => ?_, fun x y h => ?_, fun f g ts us h => ?_⟩
  · cases h
  · cases h
    rfl
  · cases h
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩

/-- **Definition (First-order formula).** A formula of `L` is built from the atomic formulas
`⊥`, `t₁ = t₂` and `R t₁ ⋯ tₙ` with the connectives and the quantifiers.

In Lean: Mathlib's `L.Formula α` is `L.BoundedFormula α 0`, the formulas with free variables in
`α`. The connectives `¬`, `∧`, `∨` and `↔` and the quantifier `∃` are defined from `⊥`, `→` and
`∀`. -/
@[book "def:fol-formula"]
abbrev FolFormula (L : Language.{u, v}) (α : Type w) : Type (max u v w) := L.Formula α

/-- **Definition (Sentence).** A sentence is a formula with no free variable.

In Lean: Mathlib's `L.Sentence` is `L.Formula Empty`, the formulas whose type of free variables
is empty. -/
@[book "def:fol-sentence"]
abbrev FolSentence (L : Language.{u, v}) : Type (max u v) := L.Sentence

/-! ### Structures and satisfaction -/

/-- **Definition (Structure).** An `L`-structure is a universe `A` with an interpretation of each
constant symbol in `A`, of each `n`-ary function symbol as a map `Aⁿ → A`, and of each `n`-ary
relation symbol as a subset of `Aⁿ`.

In Lean: Mathlib's `L.Structure M` gives the maps `funMap` and the relations `RelMap` on the
type `M`. The universe is not asked to be nonempty; results that need it ask for
`[Nonempty M]`. -/
@[book "def:fol-structure"]
abbrev FolStructure (L : Language.{u, v}) (M : Type w) : Type (max u v w) := L.Structure M

/-- **Definition (Variable assignment).** A variable assignment for a structure with universe
`A` is a map from the variables to `A`.

In Lean: an assignment is a map `α → M` from the type `α` of the variables. The assignment
`s(x | a)` is `Function.update s x a`. -/
@[book "def:fol-assignment"]
abbrev FolAssignment (α : Type w) (M : Type w') : Type (max w w') := α → M

/-- **Proposition (The value of a term).** There is exactly one map `t ↦ t^A[s]` from the terms
to `A` with `x^A[s] = s(x)` and `(f t₁ ⋯ tₙ)^A[s] = f^A(t₁^A[s], …, tₙ^A[s])`.

In Lean: `Term.realize s` satisfies the two equations, and each map with the two equations is
equal to it. The constant symbols are the function symbols of arity `0`. -/
@[book "prop:fol-term-value"]
theorem fol_term_value {L : Language.{u, v}} {M : Type w} {α : Type w'} [L.Structure M]
    (s : α → M) :
    (∀ x : α, (Term.var x : L.Term α).realize s = s x) ∧
    (∀ {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term α),
      (Term.func f ts).realize s = Structure.funMap f fun i => (ts i).realize s) ∧
    ∀ val : L.Term α → M, (∀ x, val (Term.var x) = s x) →
      (∀ {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term α),
        val (Term.func f ts) = Structure.funMap f fun i => val (ts i)) →
      val = Term.realize s := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun val hv hf => funext fun t => ?_⟩
  induction t with
  | var x => exact hv x
  | func f ts ih => simp only [hf, ih, Term.realize_func]

/-- **Definition (Satisfaction).** The relation `A ⊨ φ[s]` is defined by recursion on `φ`, with
the truth tables for the connectives and with `A ⊨ ∀x ψ[s]` when `A ⊨ ψ[s(x | a)]` for each
`a ∈ A`.

In Lean: Mathlib's `Formula.Realize φ s` is this relation, defined by recursion on the formula.
The quantifier clause reads the new value as the last bound variable. -/
@[book "def:fol-satisfaction"]
abbrev FolSatisfies {L : Language.{u, v}} {M : Type w} {α : Type w'} [L.Structure M]
    (φ : L.Formula α) (s : α → M) : Prop :=
  φ.Realize s

/-- **Theorem (Coincidence lemma).** Let `s₁` and `s₂` be assignments that agree on the free
variables of `φ`. Then `A ⊨ φ[s₁]` if and only if `A ⊨ φ[s₂]`.

In Lean: `φ.freeVarFinset` is the finite set of the free variables of `φ`. The proof goes
through Mathlib's `BoundedFormula.realize_restrictFreeVar`. -/
@[book "thm:fol-coincidence"]
theorem fol_coincidence {L : Language.{u, v}} {M : Type w} {α : Type w'} [L.Structure M]
    [DecidableEq α] (φ : L.Formula α) (s₁ s₂ : α → M)
    (h : ∀ x ∈ φ.freeVarFinset, s₁ x = s₂ x) : φ.Realize s₁ ↔ φ.Realize s₂ := by
  have h1 := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := Subtype.val) (v := s₁)
    (xs := default) s₁ fun _ => rfl
  have h2 := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := Subtype.val) (v := s₁)
    (xs := default) s₂ fun a => h a a.2
  exact h1.symm.trans h2

/-! ### Models and consequence -/

/-- **Definition (Model).** A structure is a model of a set `Γ` of sentences when it satisfies
each sentence of `Γ`.

In Lean: Mathlib writes `M ⊨ T` for a theory `T : L.Theory`, a set of sentences. -/
@[book "def:fol-model"]
abbrev FolModel {L : Language.{u, v}} (M : Type w) [L.Structure M] (T : L.Theory) : Prop :=
  M ⊨ T

/-- **Definition (Consequence and validity).** A formula `φ` is a consequence of `Γ` when each
structure and assignment that satisfy `Γ` satisfy `φ`.

In Lean: Mathlib's `T ⊨ᵇ φ` says that `φ` holds in each nonempty model of the set `T` of
sentences under each assignment. The formula `φ` is valid when `∅ ⊨ᵇ φ`. -/
@[book "def:fol-consequence"]
abbrev FolConsequence {L : Language.{u, v}} {α : Type w} {n : ℕ} (T : L.Theory)
    (φ : L.BoundedFormula α n) : Prop :=
  T ⊨ᵇ φ

/-- **Proposition (Counting with sentences).** For each structure `A` and each `n`:
`A ⊨ λₙ` if and only if `A` has at least `n` elements; `A ⊨ λₙ ∧ ¬λₙ₊₁` if and only if `A` has
exactly `n` elements; and `A` is a model of all the `λₙ` if and only if `A` is infinite.

In Lean: Mathlib's `Sentence.cardGe L n` is the sentence `λₙ`, and `L.infiniteTheory` is the set
of all of them. The size of `M` is the cardinal `#M`. -/
@[book "prop:fol-at-least-n"]
theorem fol_at_least_n {L : Language.{u, v}} (M : Type w) [L.Structure M] (n : ℕ) :
    (M ⊨ Sentence.cardGe L n ↔ (n : Cardinal) ≤ #M) ∧
    (M ⊨ Sentence.cardGe L n ⊓ ∼(Sentence.cardGe L (n + 1)) ↔ #M = n) ∧
    (M ⊨ L.infiniteTheory ↔ Infinite M) := by
  refine ⟨Sentence.realize_cardGe (L := L) (M := M) n, ?_, model_infiniteTheory_iff (L := L)⟩
  rw [Sentence.realize_inf, Sentence.realize_not, Sentence.realize_cardGe,
    Sentence.realize_cardGe, not_le]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.1 (h2.trans (Cardinal.lt_aleph0.2 ⟨n + 1, rfl⟩))
    rw [hk, Nat.cast_le] at h1
    rw [hk, Nat.cast_lt] at h2
    rw [hk, Nat.cast_inj]
    omega
  · intro h
    rw [h, Nat.cast_le, Nat.cast_lt]
    omega

/-! ### Substitution -/

/-- **Lemma (Substitution in terms).** `(u[t/x])^A[s] = u^A[s(x | t^A[s])]`.

In Lean: the substitution of `t` for `x` is `Term.subst` with the map
`Function.update Term.var x t`, which sends `x` to `t` and each other variable to itself. -/
@[book "lem:fol-term-substitution"]
theorem fol_term_substitution {L : Language.{u, v}} {M : Type w} {α : Type w'} [L.Structure M]
    [DecidableEq α] (u : L.Term α) (x : α) (t : L.Term α) (s : α → M) :
    (u.subst (Function.update Term.var x t)).realize s =
      u.realize (Function.update s x (t.realize s)) := by
  rw [Term.realize_subst]
  congr 1
  funext a
  simp only [Function.update_apply]
  split_ifs <;> rfl

/-- **Theorem (Substitution lemma).** Let `t` be substitutable for `x` in `φ`. Then
`A ⊨ φ[t/x][s]` if and only if `A ⊨ φ[s(x | t^A[s])]`.

In Lean: Mathlib's `BoundedFormula.subst` never captures a variable, since the bound variables
are de Bruijn indices. So the hypothesis that `t` is substitutable is not needed. -/
@[book "thm:fol-substitution"]
theorem fol_substitution {L : Language.{u, v}} {M : Type w} {α : Type w'} [L.Structure M]
    [DecidableEq α] (φ : L.Formula α) (x : α) (t : L.Term α) (s : α → M) :
    Formula.Realize (BoundedFormula.subst φ (Function.update Term.var x t)) s ↔
      φ.Realize (Function.update s x (t.realize s)) := by
  have h : (fun a => (Function.update Term.var x t a).realize s) =
      Function.update s x (t.realize s) :=
    funext fun a => fol_term_substitution (Term.var a) x t s
  unfold Formula.Realize
  rw [BoundedFormula.realize_subst, h]

/-! ### Substructures and isomorphisms -/

/-- **Definition (Substructure).** `A` is a substructure of `B` when `A ⊆ B` and the constants,
functions and relations of `A` are those of `B` restricted to `A`.

In Lean: Mathlib's `L.Substructure M` is a subset of `M` closed under the functions. It carries
the induced structure, and its inclusion is the embedding `S.subtype`. -/
@[book "def:fol-substructure"]
abbrev FolSubstructure (L : Language.{u, v}) (M : Type w) [L.Structure M] : Type w :=
  L.Substructure M

/-- **Proposition (Substructures keep formulas with no quantifiers).** Let `A ⊆ B` and let `φ`
have no quantifiers. Then `A ⊨ φ[s]` if and only if `B ⊨ φ[s]`.

In Lean: `φ.IsQF` says that `φ` has no quantifiers. The assignment `s` into `S` is read in `M`
through the inclusion `S.subtype`. -/
@[book "prop:fol-substructure-qf"]
theorem fol_substructure_qf {L : Language.{u, v}} {M : Type w} {α : Type w'} {n : ℕ}
    [L.Structure M] (S : L.Substructure M) {φ : L.BoundedFormula α n} (hφ : φ.IsQF)
    (s : α → S) (xs : Fin n → S) :
    φ.Realize (S.subtype ∘ s) (S.subtype ∘ xs) ↔ φ.Realize s xs :=
  hφ.realize_embedding S.subtype

/-- **Definition (Isomorphism of structures).** An isomorphism from `A` to `B` is a bijection
`h : A → B` that keeps the constants, the functions and the relations.

In Lean: Mathlib's `M ≃[L] N` is the type of these isomorphisms. -/
@[book "def:fol-isomorphism"]
abbrev FolIso (L : Language.{u, v}) (M : Type w) (N : Type w') [L.Structure M]
    [L.Structure N] : Type (max w w') :=
  M ≃[L] N

/-- **Theorem (Isomorphisms keep satisfaction).** Let `h` be an isomorphism from `A` to `B`.
Then `A ⊨ φ[s]` if and only if `B ⊨ φ[h ∘ s]`. In particular, isomorphic structures satisfy the
same sentences.

In Lean: Mathlib's `StrongHomClass.realize_formula` and `StrongHomClass.realize_sentence`. -/
@[book "thm:fol-isomorphism-invariance"]
theorem fol_isomorphism_invariance {L : Language.{u, v}} {M : Type w} {N : Type w'} {α : Type w''}
    [L.Structure M] [L.Structure N] (h : M ≃[L] N) :
    (∀ (φ : L.Formula α) (s : α → M), φ.Realize (h ∘ s) ↔ φ.Realize s) ∧
    ∀ σ : L.Sentence, M ⊨ σ ↔ N ⊨ σ :=
  ⟨fun φ _ => StrongHomClass.realize_formula h φ, StrongHomClass.realize_sentence h⟩

/-! ### Prenex form -/

/-- **Definition (Prenex form).** A formula is in prenex form when it is a string of quantifiers
followed by a formula with no quantifiers.

In Lean: Mathlib's `BoundedFormula.IsPrenex` is the inductive predicate of these formulas. -/
@[book "def:fol-prenex"]
abbrev FolIsPrenex {L : Language.{u, v}} {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) :
    Prop :=
  φ.IsPrenex

/-- **Theorem (Prenex form).** Each formula is logically equivalent to a formula in prenex form
with the same free variables.

In Lean: Mathlib's `toPrenex` gives the formula, with the same type `α` of free variables, and it
holds in each nonempty structure exactly when `φ` does.

Partial: That `ψ` has the same set of free variables as `φ` is left out: only the type `α` of the
variables is the same. -/
@[book "thm:fol-prenex"]
theorem fol_prenex {L : Language.{u, v}} {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsPrenex ∧
      ∀ (M : Type w') [L.Structure M] [Nonempty M] (s : α → M) (xs : Fin n → M),
        ψ.Realize s xs ↔ φ.Realize s xs :=
  ⟨φ.toPrenex, φ.toPrenex_isPrenex, fun _ _ _ _ _ => φ.realize_toPrenex⟩

end Math3.F2
