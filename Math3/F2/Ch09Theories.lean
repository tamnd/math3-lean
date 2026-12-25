/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Order
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.ModelTheory.Arithmetic.Presburger.Definability
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.FieldTheory.AxGrothendieck
import Mathlib.Analysis.Complex.Polynomial.Basic
import Math3.Core

/-!
# F2 Chapter 9: definability and theories

This module ties the definitions and the main results of Chapter 9 of the volume F2 to the model
theory of Mathlib.

* Definable sets and their invariance under automorphisms.
* The theory of a structure, complete theories and elementary equivalence.
* Categoricity, Vaught's test, Cantor's theorem and the completeness of `DLO` and `ACF_p`.
* The definable sets of Presburger arithmetic.
* The theorem of Ax and Grothendieck and the Lefschetz principle.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F2

open FirstOrder FirstOrder.Language Cardinal

universe u v w w'

/-! ### Definable sets -/

/-- **Definition (Definable set).** A set `X ⊆ Aⁿ` is definable with parameters from `B` when
`X` is the set of the tuples that satisfy a formula `φ(x₁, …, xₙ, b₁, …, bₘ)` with parameters
`bⱼ` in `B`.

In Lean: Mathlib's `Set.Definable B L X`, for a set `X` of maps `α → M`, uses a formula of the
language `L[[B]]` with a constant symbol for each element of `B`. -/
@[book "def:dfn-definable"]
abbrev DfnDefinable {M : Type w} (B : Set M) (L : Language.{u, v}) [L.Structure M] {α : Type w'}
    (X : Set (α → M)) : Prop :=
  B.Definable L X

/-- **Theorem (Automorphisms keep definable sets).** Let `π` be an automorphism of `A`, and let
`X ⊆ Aⁿ` be definable with parameters from `B`, where `π` fixes each element of `B`. Then
`(a₁, …, aₙ) ∈ X` if and only if `(π(a₁), …, π(aₙ)) ∈ X`.

In Lean: the formula with parameters comes from Mathlib's
`Set.definable_iff_exists_formula_sum`, and `StrongHomClass.realize_formula` moves it along
`π`. -/
@[book "thm:dfn-automorphism"]
theorem dfn_automorphism {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type w'}
    {B : Set M} {X : Set (α → M)} (hX : B.Definable L X) (π : M ≃[L] M)
    (hπ : ∀ b ∈ B, π b = b) (a : α → M) : a ∈ X ↔ π ∘ a ∈ X := by
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.1 hX
  simp only [Set.mem_ofPred_eq]
  have h : Sum.elim ((↑) : B → M) (π ∘ a) = π ∘ Sum.elim (↑) a := by
    funext x
    rcases x with b | i
    · exact (hπ b b.2).symm
    · rfl
  rw [h]
  exact (StrongHomClass.realize_formula π φ).symm

/-! ### Theories -/

/-- **Definition (Theory of a structure).** `Th(A)` is the set of the sentences true in `A`.

In Lean: Mathlib's `L.completeTheory M`. -/
@[book "def:dfn-theory-of-structure"]
abbrev DfnTh (L : Language.{u, v}) (M : Type w) [L.Structure M] : L.Theory :=
  L.completeTheory M

/-- **Definition (Complete theory).** A theory `T` is complete when it has a model and, for each
sentence `σ`, `T ⊨ σ` or `T ⊨ ¬σ`.

In Lean: Mathlib's `Theory.IsComplete`. -/
@[book "def:dfn-complete-theory"]
abbrev DfnIsComplete {L : Language.{u, v}} (T : L.Theory) : Prop :=
  T.IsComplete

/-- **Proposition (The theory of a structure is complete).** For each structure `A`, `Th(A)` is
complete.

In Lean: Mathlib's `completeTheory.isComplete`, for a nonempty structure. -/
@[book "prop:dfn-th-complete"]
theorem dfn_th_complete (L : Language.{u, v}) (M : Type w) [L.Structure M] [Nonempty M] :
    (L.completeTheory M).IsComplete :=
  completeTheory.isComplete L M

/-- **Proposition (Complete theories and elementary equivalence).** Let `T` have a model. Then
`T` is complete if and only if any two models of `T` are elementarily equivalent. In that case
`Cn(T) = Th(A)` for each model `A` of `T`.

In Lean: Mathlib's `Theory.IsComplete.isComplete_iff_models_elementarily_equivalent` and
`Theory.IsComplete.eq_complete_theory`. The set `Cn(T)` is `{φ | T ⊨ᵇ φ}`. -/
@[book "prop:dfn-complete-iff-equivalent"]
theorem dfn_complete_iff_equivalent {L : Language.{u, v}} (T : L.Theory)
    (hT : T.IsSatisfiable) :
    (T.IsComplete ↔ ∀ M N : Theory.ModelType.{u, v, max u v} T, M ≅[L] N) ∧
    (T.IsComplete → ∀ (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M],
      {φ : L.Sentence | T ⊨ᵇ φ} = L.completeTheory M) := by
  refine ⟨?_, ?_⟩
  · rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent]
    exact and_iff_right hT
  · intro h M _ _ _
    exact h.eq_complete_theory M

/-! ### Categoricity -/

/-- **Definition (Dense linear order without endpoints).** `DLO` is the theory of the linear
orders that are dense and have no least and no greatest element.

In Lean: Mathlib's `Language.order.dlo`, in the language with the one symbol `≤`. -/
@[book "def:dfn-dlo"]
abbrev DfnDLO : Language.order.Theory :=
  Language.order.dlo

/-- **Theorem (Cantor's theorem on countable dense orders).** Any two countable models of `DLO`
are isomorphic. So each countable dense linear order without endpoints is isomorphic to `ℚ`.

In Lean: Mathlib's `Order.iso_of_countable_dense`, for linear orders that are nonempty,
countable, dense and without endpoints. -/
@[book "thm:dfn-cantor"]
theorem dfn_cantor (α : Type w) (β : Type w') [LinearOrder α] [LinearOrder β] [Countable α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] [Nonempty α] [Countable β]
    [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β] [Nonempty β] :
    Nonempty (α ≃o β) ∧ Nonempty (α ≃o ℚ) :=
  ⟨Order.iso_of_countable_dense α β, Order.iso_of_countable_dense α ℚ⟩

/-- **Definition (Categorical theory).** A theory is categorical in the size of an infinite set
`K` when any two models whose universes are in bijection with `K` are isomorphic.

In Lean: Mathlib's `Cardinal.Categorical κ T`, for the cardinal `κ = #K`. -/
@[book "def:dfn-categorical"]
abbrev DfnCategorical {L : Language.{u, v}} (κ : Cardinal.{w}) (T : L.Theory) : Prop :=
  κ.Categorical T

/-- **Theorem (Vaught's test).** Let `L` be countable, and let `T` have a model, have no finite
models, and be categorical in the size of some infinite set. Then `T` is complete.

In Lean: `L.card ≤ ℵ₀` says that `L` is countable, and the infinite size is a cardinal
`κ ≥ ℵ₀`. The proof is Mathlib's `Cardinal.Categorical.isComplete`. -/
@[book "thm:dfn-vaught"]
theorem dfn_vaught {L : Language.{u, v}} (hL : L.card ≤ ℵ₀) (T : L.Theory) (κ : Cardinal.{w})
    (h : κ.Categorical T) (hκ : ℵ₀ ≤ κ) (hS : T.IsSatisfiable)
    (hT : ∀ M : Theory.ModelType.{u, v, max u v} T, Infinite M) : T.IsComplete :=
  Cardinal.Categorical.isComplete κ T h hκ
    ((Cardinal.lift_le_aleph0.2 hL).trans (Cardinal.aleph0_le_lift.2 hκ)) hS hT

/-- **Proposition (DLO is complete).** The theory `DLO` is complete. So any two dense linear
orders without endpoints, such as `ℚ` and `ℝ`, are elementarily equivalent.

In Lean: Mathlib's `aleph0_categorical_dlo` and `dlo_isComplete`, and
`Theory.IsComplete.models_elementarily_equivalent` for two nonempty models.

Partial: The equalities `Th(ℚ, <) = Th(ℝ, <) = DLO` and the case `(ℚ, <) ≡ (ℝ, <)` are left out
as statements of their own; the last part gives the equivalence for any two nonempty models of
`DLO`. -/
@[book "prop:dfn-dlo-complete"]
theorem dfn_dlo_complete :
    (ℵ₀ : Cardinal.{0}).Categorical Language.order.dlo ∧ Language.order.dlo.IsComplete ∧
    ∀ (M : Type w) (N : Type w') [Language.order.Structure M] [Language.order.Structure N]
      [M ⊨ Language.order.dlo] [N ⊨ Language.order.dlo] [Nonempty M] [Nonempty N],
      M ≅[Language.order] N := by
  refine ⟨aleph0_categorical_dlo, dlo_isComplete, ?_⟩
  intro M N _ _ _ _ _ _
  exact dlo_isComplete.models_elementarily_equivalent M N

/-- **Proposition (ACF is complete).** Let `p` be `0` or a prime. Any two algebraically closed
fields of characteristic `p` of the same uncountable size are isomorphic. So `ACF_p` is
categorical in each uncountable size, and `ACF_p` is complete.

In Lean: Mathlib's `Field.ACF_categorical` and `Field.ACF_isComplete`, for the theory
`Theory.ACF p` in the language of rings. -/
@[book "prop:dfn-acf-complete"]
theorem dfn_acf_complete {p : ℕ} (hp : p.Prime ∨ p = 0) :
    (∀ κ : Cardinal.{w}, ℵ₀ < κ → κ.Categorical (Theory.ACF p)) ∧ (Theory.ACF p).IsComplete :=
  ⟨fun κ hκ => Field.ACF_categorical κ hκ, Field.ACF_isComplete hp⟩

/-! ### Presburger arithmetic -/

/-- **Proposition (Definable sets of Presburger arithmetic).** A set `X ⊆ ℕ` is definable in
`(ℕ, +)` with parameters if and only if it is periodic from some point on.

In Lean: Mathlib's `presburger.definable₁_iff_ultimately_periodic`. Mathlib's language
`Language.presburger` has the symbols `0`, `1` and `+`, which define the same sets with
parameters as `+` alone. -/
@[book "prop:dfn-presburger-periodic"]
theorem dfn_presburger_periodic (A X : Set ℕ) :
    A.Definable₁ Language.presburger X ↔ ∃ k, ∃ p > 0, ∀ x ≥ k, x ∈ X ↔ x + p ∈ X :=
  presburger.definable₁_iff_ultimately_periodic

/-! ### Ax-Grothendieck -/

/-- **Proposition (Ax-Grothendieck).** Each injective polynomial map `f : ℂⁿ → ℂⁿ` is
surjective.

In Lean: Mathlib's `ax_grothendieck_univ`. The map is given by `n` polynomials in `n`
variables, and a point of `ℂⁿ` is a map `Fin n → ℂ`. -/
@[book "prop:dfn-ax-grothendieck"]
theorem dfn_ax_grothendieck {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ)
    (hf : Function.Injective fun (x : Fin n → ℂ) i => MvPolynomial.eval x (f i)) :
    Function.Surjective fun (x : Fin n → ℂ) i => MvPolynomial.eval x (f i) :=
  ax_grothendieck_univ f hf

/-- **Lemma (The Lefschetz principle).** For each sentence `σ` of the language of rings these
are equivalent: `ℂ ⊨ σ`; `ACF₀ ⊨ σ`; there is `N` with `ACF_p ⊨ σ` for each prime `p > N`;
`ACF_p ⊨ σ` for infinitely many primes `p`.

In Lean: the first condition is stated for each algebraically closed field `K` of
characteristic `0`, such as `ℂ`. The proof uses Mathlib's `Field.ACF_isComplete`,
`Field.ACF_zero_realize_iff_finite_ACF_prime_not_realize` and
`Field.ACF_zero_realize_iff_infinite_ACF_prime_realize`. -/
@[book "lem:dfn-lefschetz"]
theorem dfn_lefschetz (σ : Language.ring.Sentence) (K : Type w) [Field K] [Ring.CompatibleRing K]
    [CharZero K] [IsAlgClosed K] :
    (K ⊨ σ ↔ Theory.ACF 0 ⊨ᵇ σ) ∧
    (Theory.ACF 0 ⊨ᵇ σ ↔ ∃ N : ℕ, ∀ p : Nat.Primes, N < (p : ℕ) → Theory.ACF p ⊨ᵇ σ) ∧
    (Theory.ACF 0 ⊨ᵇ σ ↔ Set.Infinite {p : Nat.Primes | Theory.ACF p ⊨ᵇ σ}) := by
  refine ⟨(Field.ACF_isComplete (Or.inr rfl)).realize_sentence_iff σ K, ?_,
    Field.ACF_zero_realize_iff_infinite_ACF_prime_realize⟩
  rw [Field.ACF_zero_realize_iff_finite_ACF_prime_not_realize]
  constructor
  · intro hfin
    obtain ⟨N, hN⟩ := (hfin.image ((↑) : Nat.Primes → ℕ)).bddAbove
    refine ⟨N, fun p hp => ?_⟩
    by_contra hc
    exact absurd (hN ⟨p, hc, rfl⟩) (not_le.2 hp)
  · rintro ⟨N, hN⟩
    refine ((Set.finite_Iic N).preimage Subtype.val_injective.injOn).subset fun p hp => ?_
    by_contra hc
    exact hp (hN p (not_le.1 hc))

end Math3.F2
