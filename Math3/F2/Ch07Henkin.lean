/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F2.Ch06FirstOrderDeduction
import Math3.Core

/-!
# F2 Chapter 7: the completeness of first-order logic

This module states and proves results of Chapter 7 of the volume F2, on the derivability
relation `FolDerivable` of Chapter 6.

* Maximal consistent theories and Henkin theories, and the properties of a maximal consistent
  Henkin theory.
* Provable equality of closed terms, which is a congruence.
* The term model of a theory, and the facts that make it well defined.

The witness language, Lindenbaum's lemma, the truth lemma and the completeness theorem are not
formalized here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F2

open FirstOrder FirstOrder.Language

universe u v w

variable {L : Language.{u, v}} {α : Type w} [DecidableEq α]

/-! ### Free variables of an instance -/

theorem mem_varFinsetLeft_subst {β : Type*} [DecidableEq β] {n : ℕ} (f : α → L.Term β)
    (t : L.Term (α ⊕ Fin n)) {y : β}
    (h : y ∈ (t.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr))).varFinsetLeft) :
    ∃ a ∈ t.varFinsetLeft, y ∈ (f a).varFinset := by
  induction t with
  | var z =>
    rcases z with a | i
    · refine ⟨a, by simp, ?_⟩
      have h' : y ∈ ((f a).relabel (Sum.inl : β → β ⊕ Fin n)).varFinsetLeft := h
      rwa [varFinsetLeft_relabel_inl] at h'
    · exact absurd h (by simp [Term.subst])
  | func g ts ih =>
    simp only [Term.subst, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨a, ha, e⟩ := ih i hi
    refine ⟨a, ?_, e⟩
    simp only [Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, ha⟩

theorem mem_fv_subst {β : Type*} [DecidableEq β] (f : α → L.Term β) {n : ℕ}
    (φ : L.BoundedFormula α n) {y : β} (h : y ∈ (φ.subst f).freeVarFinset) :
    ∃ a ∈ φ.freeVarFinset, y ∈ (f a).varFinset := by
  induction φ with
  | falsum => exact absurd h (by simp [BoundedFormula.subst, BoundedFormula.mapTermRel])
  | equal t₁ t₂ =>
    have h' : y ∈
        (t₁.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr))).varFinsetLeft ∪
          (t₂.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr))).varFinsetLeft :=
      h
    rcases Finset.mem_union.1 h' with h₁ | h₁
    · obtain ⟨a, ha, e⟩ := mem_varFinsetLeft_subst f t₁ h₁
      exact ⟨a, Finset.mem_union_left _ ha, e⟩
    · obtain ⟨a, ha, e⟩ := mem_varFinsetLeft_subst f t₂ h₁
      exact ⟨a, Finset.mem_union_right _ ha, e⟩
  | rel R ts =>
    have h' : y ∈ Finset.univ.biUnion fun i =>
        ((ts i).subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr))).varFinsetLeft :=
      h
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h'
    obtain ⟨a, ha, e⟩ := mem_varFinsetLeft_subst f (ts i) hi
    exact ⟨a, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩, e⟩
  | imp f₁ f₂ ih₁ ih₂ =>
    have h' : y ∈ (f₁.subst f).freeVarFinset ∪ (f₂.subst f).freeVarFinset := h
    rcases Finset.mem_union.1 h' with h₁ | h₁
    · obtain ⟨a, ha, e⟩ := ih₁ h₁
      exact ⟨a, Finset.mem_union_left _ ha, e⟩
    · obtain ⟨a, ha, e⟩ := ih₂ h₁
      exact ⟨a, Finset.mem_union_right _ ha, e⟩
  | all ψ ih => exact ih h

/-- A closed term is a term with no variables. -/
def FolClosedTerm (t : L.Term α) : Prop :=
  t.varFinset = ∅

theorem closedTerm_const (c : L.Constants) : FolClosedTerm (c.term : L.Term α) := by
  ext y
  simp [Constants.term]

theorem closedTerm_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    (h : ∀ i, FolClosedTerm (ts i)) : FolClosedTerm (Term.func f ts) := by
  have h' : ∀ i, (ts i).varFinset = ∅ := h
  ext y
  simp [h']

theorem isSentence_not {σ : L.Formula α} (h : FolIsSentence σ) : FolIsSentence σ.not :=
  (fv_not σ).trans h

theorem isSentence_imp {σ τ : L.Formula α} (h₁ : FolIsSentence σ) (h₂ : FolIsSentence τ) :
    FolIsSentence (σ.imp τ) := by
  unfold FolIsSentence at h₁ h₂ ⊢
  rw [fv_imp, h₁, h₂, Finset.empty_union]

theorem isSentence_inf {σ τ : L.Formula α} (h₁ : FolIsSentence σ) (h₂ : FolIsSentence τ) :
    FolIsSentence (σ ⊓ τ) := by
  unfold FolIsSentence at h₁ h₂ ⊢
  rw [fv_inf, h₁, h₂, Finset.empty_union]

theorem isSentence_sup {σ τ : L.Formula α} (h₁ : FolIsSentence σ) (h₂ : FolIsSentence τ) :
    FolIsSentence (σ ⊔ τ) := by
  unfold FolIsSentence at h₁ h₂ ⊢
  rw [fv_sup, h₁, h₂, Finset.empty_union]

theorem isSentence_folAll {x : α} {φ : L.Formula α} (hφ : φ.freeVarFinset ⊆ {x}) :
    FolIsSentence (folAll x φ) := by
  unfold FolIsSentence
  ext y
  simp only [Finset.notMem_empty, iff_false]
  intro h
  obtain ⟨h1, h2⟩ := mem_freeVarFinset_folAll h
  exact h2 (Finset.mem_singleton.1 (hφ h1))

theorem isSentence_folEx {x : α} {φ : L.Formula α} (hφ : φ.freeVarFinset ⊆ {x}) :
    FolIsSentence (folEx x φ) := by
  unfold FolIsSentence
  rw [freeVarFinset_folEx]
  exact isSentence_folAll hφ

theorem isSentence_folInst {x : α} {φ : L.Formula α} (hφ : φ.freeVarFinset ⊆ {x})
    {t : L.Term α} (ht : FolClosedTerm t) : FolIsSentence (folInst φ x t) := by
  unfold FolIsSentence folInst
  ext y
  simp only [Finset.notMem_empty, iff_false]
  intro h
  obtain ⟨a, ha, hy⟩ := mem_fv_subst _ φ h
  rw [Finset.mem_singleton.1 (hφ ha), Function.update_self] at hy
  rw [show t.varFinset = ∅ from ht] at hy
  exact Finset.notMem_empty y hy

theorem FolDerivable.cut_single {Γ : Set (L.Formula α)} {ψ χ : L.Formula α}
    (h : FolDerivable {ψ} χ) (hψ : FolDerivable Γ ψ) : FolDerivable Γ χ :=
  .impE (.impI (h.mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))) hψ

/-! ### Maximal consistent theories and Henkin theories -/

/-- A maximal consistent theory: a consistent theory `T` such that, for each sentence
`σ ∉ T`, the theory `T ∪ {σ}` is inconsistent. -/
def FolMaximalConsistent (T : Set (L.Formula α)) : Prop :=
  FolConsistentTheory T ∧ ∀ σ, FolIsSentence σ → σ ∉ T → FolDerivable (insert σ T) ⊥

/-- **Definition (Maximal consistent theory and Henkin theory).** Let `T` be a theory in a
language `L'`. Then `T` is a maximal consistent theory if `T` is consistent and, for each
sentence `σ` of `L'` with `σ ∉ T`, the theory `T ∪ {σ}` is inconsistent. A theory `T` in `L'`
is a Henkin theory if, for each sentence `∃ x φ` of `L'`, there is a constant symbol `c` of
`L'` with `T ⊢ ∃ x φ → φ[c/x]`.

In Lean: `FolHenkin T` is the Henkin property; the maximal consistent theories are
`FolMaximalConsistent`. -/
@[book "def:henk-henkin-theory"]
def FolHenkin (T : Set (L.Formula α)) : Prop :=
  ∀ (x : α) (φ : L.Formula α), FolIsSentence (folEx x φ) →
    ∃ c : L.Constants, FolDerivable T ((folEx x φ).imp (folInst φ x c.term))

namespace FolMaximalConsistent

variable {T : Set (L.Formula α)}

theorem mem_of_derivable (hT : FolMaximalConsistent T) {σ : L.Formula α}
    (hσ : FolIsSentence σ) (h : FolDerivable T σ) : σ ∈ T := by
  by_contra hn
  exact hT.1.2 (.impE (.impI (hT.2 σ hσ hn)) h)

theorem not_mem_not (hT : FolMaximalConsistent T) {σ : L.Formula α} (hσ : FolIsSentence σ)
    (hn : σ ∉ T) : σ.not ∈ T :=
  hT.mem_of_derivable (isSentence_not hσ) (.impI (hT.2 σ hσ hn))

theorem not_both (hT : FolMaximalConsistent T) {σ : L.Formula α} (h₁ : σ ∈ T)
    (h₂ : σ.not ∈ T) : False :=
  hT.1.2 (.impE (.assum h₂) (.assum h₁))

end FolMaximalConsistent

/-- **Proposition (Properties of maximal consistent Henkin theories).** Let `T*` be a maximal
consistent Henkin theory in `L'`. For all sentences `σ` and `τ` of `L'`, and each formula `φ` of
`L'` with no free variable other than `x`:
1. if `T* ⊢ σ`, then `σ ∈ T*`;
2. `⊥ ∉ T*`;
3. exactly one of `σ` and `¬σ` lies in `T*`;
4. `σ ∧ τ ∈ T*` if and only if `σ ∈ T*` and `τ ∈ T*`;
5. `σ ∨ τ ∈ T*` if and only if `σ ∈ T*` or `τ ∈ T*`;
6. `σ → τ ∈ T*` if and only if `σ ∉ T*` or `τ ∈ T*`;
7. `∃ x φ ∈ T*` if and only if `φ[t/x] ∈ T*` for some closed term `t`;
8. `∀ x φ ∈ T*` if and only if `φ[t/x] ∈ T*` for each closed term `t`. -/
@[book "prop:henk-maximal-properties"]
theorem fol_maximal_properties {T : Set (L.Formula α)} (hT : FolMaximalConsistent T)
    (hH : FolHenkin T) :
    (∀ σ, FolIsSentence σ → FolDerivable T σ → σ ∈ T) ∧
      (⊥ : L.Formula α) ∉ T ∧
      (∀ σ, FolIsSentence σ → (σ ∈ T ∧ σ.not ∉ T) ∨ (σ.not ∈ T ∧ σ ∉ T)) ∧
      (∀ σ τ, FolIsSentence σ → FolIsSentence τ → (σ ⊓ τ ∈ T ↔ σ ∈ T ∧ τ ∈ T)) ∧
      (∀ σ τ, FolIsSentence σ → FolIsSentence τ → (σ ⊔ τ ∈ T ↔ σ ∈ T ∨ τ ∈ T)) ∧
      (∀ σ τ, FolIsSentence σ → FolIsSentence τ → (σ.imp τ ∈ T ↔ σ ∉ T ∨ τ ∈ T)) ∧
      (∀ (x : α) (φ : L.Formula α), φ.freeVarFinset ⊆ {x} →
        (folEx x φ ∈ T ↔ ∃ t, FolClosedTerm t ∧ folInst φ x t ∈ T)) ∧
      (∀ (x : α) (φ : L.Formula α), φ.freeVarFinset ⊆ {x} →
        (folAll x φ ∈ T ↔ ∀ t, FolClosedTerm t → folInst φ x t ∈ T)) := by
  refine ⟨fun σ hσ h => hT.mem_of_derivable hσ h, fun h => hT.1.2 (.assum h), ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro σ hσ
    by_cases h : σ ∈ T
    · exact Or.inl ⟨h, fun h' => hT.not_both h h'⟩
    · exact Or.inr ⟨hT.not_mem_not hσ h, h⟩
  · intro σ τ hσ hτ
    refine ⟨fun h => ⟨hT.mem_of_derivable hσ (.andE1 (.assum h)),
      hT.mem_of_derivable hτ (.andE2 (.assum h))⟩, fun h => ?_⟩
    exact hT.mem_of_derivable (isSentence_inf hσ hτ) (.andI (.assum h.1) (.assum h.2))
  · intro σ τ hσ hτ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hn
      rcases not_or.1 hn with ⟨hn₁, hn₂⟩
      exact hT.1.2 (.orE (.assum h)
        (.impE (.assum (Set.mem_insert_of_mem _ (hT.not_mem_not hσ hn₁))) .head)
        (.impE (.assum (Set.mem_insert_of_mem _ (hT.not_mem_not hτ hn₂))) .head))
    · rcases h with h | h
      · exact hT.mem_of_derivable (isSentence_sup hσ hτ) (.orI1 (.assum h))
      · exact hT.mem_of_derivable (isSentence_sup hσ hτ) (.orI2 (.assum h))
  · intro σ τ hσ hτ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases h' : σ ∈ T
      · exact Or.inr (hT.mem_of_derivable hτ (.impE (.assum h) (.assum h')))
      · exact Or.inl h'
    · rcases h with h | h
      · exact hT.mem_of_derivable (isSentence_imp hσ hτ) (.impI (.botE
          (.impE (.assum (Set.mem_insert_of_mem _ (hT.not_mem_not hσ h))) .head)))
      · exact hT.mem_of_derivable (isSentence_imp hσ hτ)
          (.impI (.assum (Set.mem_insert_of_mem _ h)))
  · intro x φ hφ
    refine ⟨fun h => ?_, fun ⟨t, ht, h⟩ => ?_⟩
    · obtain ⟨c, hc⟩ := hH x φ (isSentence_folEx hφ)
      exact ⟨c.term, closedTerm_const c, hT.mem_of_derivable
        (isSentence_folInst hφ (closedTerm_const c)) (.impE hc (.assum h))⟩
    · exact hT.mem_of_derivable (isSentence_folEx hφ) (.exI t (.assum h))
  · intro x φ hφ
    refine ⟨fun h t ht => hT.mem_of_derivable (isSentence_folInst hφ ht) (.allE t (.assum h)),
      fun h => ?_⟩
    by_contra hn
    have hnφ : φ.not.freeVarFinset ⊆ {x} := by rw [fv_not]; exact hφ
    have h1 := hT.not_mem_not (isSentence_folAll hφ) hn
    have h2 : FolDerivable T (folEx x φ.not) :=
      (fol_quantifier_negation x φ).1.cut_single (.assum h1)
    obtain ⟨c, hc⟩ := hH x φ.not (isSentence_folEx hnφ)
    have h3 := FolDerivable.impE hc h2
    rw [folInst_not] at h3
    exact hT.1.2 (.impE h3 (.assum (h c.term (closedTerm_const c))))

/-! ### Provable equality and the term model -/

/-- The closed terms of `L`, with variables in `α`. -/
abbrev FolClosedTerms (L : Language.{u, v}) (α : Type w) [DecidableEq α] :=
  {t : L.Term α // FolClosedTerm t}

/-- **Definition (Provable equality of closed terms).** For closed terms `t` and `u` of `L'`,
let `t ∼_T u` if `T ⊢ t = u`. -/
@[book "def:henk-closed-term"]
def FolProvEq (T : Set (L.Formula α)) (t u : FolClosedTerms L α) : Prop :=
  FolDerivable T (t.1.equal u.1)

section TermModel

variable [Infinite α]

/-- **Proposition (Provable equality is a congruence).**
1. The relation `∼_T` is an equivalence relation on the closed terms.
2. Let `f` be an `n`-ary function symbol, and let `tᵢ ∼_T uᵢ` for `i = 1, …, n`. Then
   `f(t₁, …, tₙ) ∼_T f(u₁, …, uₙ)`.
3. Let `R` be an `n`-ary relation symbol, and let `tᵢ ∼_T uᵢ` for `i = 1, …, n`. Then
   `T ⊢ R(t₁, …, tₙ)` if and only if `T ⊢ R(u₁, …, uₙ)`.

In Lean: parts 2 and 3 are stated for all terms, closed or not. The type `α` of the variables
is infinite, as in the book. -/
@[book "prop:henk-congruence"]
theorem fol_provEq_congruence (T : Set (L.Formula α)) :
    Equivalence (FolProvEq (L := L) T) ∧
      (∀ {n : ℕ} (f : L.Functions n) (t u : Fin n → L.Term α),
        (∀ i, FolDerivable T ((t i).equal (u i))) →
          FolDerivable T ((Term.func f t).equal (Term.func f u))) ∧
      (∀ {n : ℕ} (R : L.Relations n) (t u : Fin n → L.Term α),
        (∀ i, FolDerivable T ((t i).equal (u i))) →
          (FolDerivable T (R.formula t) ↔ FolDerivable T (R.formula u))) :=
  ⟨⟨fun t => FolDerivable.eqI t.1, fun h => eq_symm' h, fun h₁ h₂ => eq_trans' h₁ h₂⟩,
    fun f _ _ h => eq_congr_func f h,
    fun R _ _ h => ⟨eq_congr_rel R h, eq_congr_rel R fun i => eq_symm' (h i)⟩⟩

/-- Provable equality as a setoid on the closed terms. -/
abbrev folProvEqSetoid (T : Set (L.Formula α)) : Setoid (FolClosedTerms L α) :=
  ⟨FolProvEq T, (fol_provEq_congruence T).1⟩

/-- The universe of the term model: the classes of closed terms under `∼_T`. -/
abbrev FolTermModel (T : Set (L.Formula α)) : Type _ :=
  Quotient (folProvEqSetoid (L := L) T)

/-- **Definition (Term model).** The term model of `T` is the structure `A_T` with the
following parts. Write `[t]` for the class of `t` under `∼_T`.
1. The universe is the quotient set `C / ∼_T`.
2. For a constant symbol `c`, `c^{A_T} = [c]`.
3. For an `n`-ary function symbol `f`, `f^{A_T}([t₁], …, [tₙ]) = [f(t₁, …, tₙ)]`.
4. For an `n`-ary relation symbol `R`, `([t₁], …, [tₙ]) ∈ R^{A_T}` if and only if
   `T ⊢ R(t₁, …, tₙ)`.

In Lean: the function and the relation of a symbol take a chosen closed term in each class.
A constant symbol is a function symbol of arity `0`, so part 2 is the case `n = 0` of part 3.
`fol_term_model_well_defined` shows that the choice does not matter. -/
@[book "def:henk-term-model"]
noncomputable instance folTermModelStructure (T : Set (L.Formula α)) :
    L.Structure (FolTermModel (L := L) T) where
  funMap f xs := Quotient.mk (folProvEqSetoid T)
    ⟨Term.func f fun i => (xs i).out.1, closedTerm_func f _ fun i => (xs i).out.2⟩
  RelMap R xs := FolDerivable T (R.formula fun i => (xs i).out.1)

theorem termModel_funMap (T : Set (L.Formula α)) {n : ℕ} (f : L.Functions n)
    (t : Fin n → FolClosedTerms L α) :
    Structure.funMap (M := FolTermModel (L := L) T) f
        (fun i => Quotient.mk (folProvEqSetoid T) (t i)) =
      Quotient.mk (folProvEqSetoid T)
        ⟨Term.func f fun i => (t i).1, closedTerm_func f _ fun i => (t i).2⟩ := by
  apply Quotient.sound
  exact eq_congr_func f fun i => Quotient.mk_out (s := folProvEqSetoid T) (t i)

theorem termModel_relMap (T : Set (L.Formula α)) {n : ℕ} (R : L.Relations n)
    (t : Fin n → FolClosedTerms L α) :
    Structure.RelMap (M := FolTermModel (L := L) T) R
        (fun i => Quotient.mk (folProvEqSetoid T) (t i)) ↔
      FolDerivable T (R.formula fun i => (t i).1) := by
  have h : ∀ i, FolDerivable T
      (((Quotient.mk (folProvEqSetoid T) (t i)).out).1.equal (t i).1) :=
    fun i => Quotient.mk_out (s := folProvEqSetoid T) (t i)
  exact ⟨fun h' => eq_congr_rel R h h', eq_congr_rel R fun i => eq_symm' (h i)⟩

theorem termModel_realize (T : Set (L.Formula α)) (s : α → FolTermModel (L := L) T) :
    ∀ (t : L.Term α) (ht : FolClosedTerm t),
      t.realize s = Quotient.mk (folProvEqSetoid T) ⟨t, ht⟩
  | Term.var a, ht => by
    have : a ∈ (Term.var a : L.Term α).varFinset := by simp
    rw [show (Term.var a : L.Term α).varFinset = ∅ from ht] at this
    exact absurd this (Finset.notMem_empty a)
  | Term.func f ts, ht => by
    have hts : ∀ i, FolClosedTerm (ts i) := by
      intro i
      have h' : (Term.func f ts).varFinset = ∅ := ht
      ext y
      simp only [Finset.notMem_empty, iff_false]
      intro hy
      have : y ∈ (Term.func f ts).varFinset := by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hy⟩
      rw [h'] at this
      exact Finset.notMem_empty y this
    have e : (fun i => (ts i).realize s) =
        fun i => Quotient.mk (folProvEqSetoid T) (⟨ts i, hts i⟩ : FolClosedTerms L α) :=
      funext fun i => termModel_realize T s (ts i) (hts i)
    change Structure.funMap f (fun i => (ts i).realize s) = _
    exact (congrArg (Structure.funMap f) e).trans (termModel_funMap T f fun i => ⟨ts i, hts i⟩)

/-- **Proposition (The term model is well defined).**
1. Parts 3 and 4 of the definition of the term model do not depend on the terms `tᵢ` that we
   choose in the classes `[tᵢ]`.
2. For each closed term `t`, `t^{A_T} = [t]`.
3. For closed terms `t` and `u`, `A_T ⊨ t = u` if and only if `T ⊢ t = u`. For an `n`-ary
   relation symbol `R` and closed terms `t₁, …, tₙ`, `A_T ⊨ R(t₁, …, tₙ)` if and only if
   `T ⊢ R(t₁, …, tₙ)`.

In Lean: the value of a closed term and the truth of a closed formula are taken under an
arbitrary assignment `s`. -/
@[book "prop:henk-well-defined"]
theorem fol_term_model_well_defined (T : Set (L.Formula α)) (s : α → FolTermModel (L := L) T) :
    (∀ {n : ℕ} (f : L.Functions n) (t : Fin n → FolClosedTerms L α),
      Structure.funMap (M := FolTermModel (L := L) T) f
          (fun i => Quotient.mk (folProvEqSetoid T) (t i)) =
        Quotient.mk (folProvEqSetoid T)
          ⟨Term.func f fun i => (t i).1, closedTerm_func f _ fun i => (t i).2⟩) ∧
      (∀ {n : ℕ} (R : L.Relations n) (t : Fin n → FolClosedTerms L α),
        Structure.RelMap (M := FolTermModel (L := L) T) R
            (fun i => Quotient.mk (folProvEqSetoid T) (t i)) ↔
          FolDerivable T (R.formula fun i => (t i).1)) ∧
      (∀ (t : L.Term α) (ht : FolClosedTerm t),
        t.realize s = Quotient.mk (folProvEqSetoid T) ⟨t, ht⟩) ∧
      (∀ t u : FolClosedTerms L α, (t.1.equal u.1).Realize s ↔ FolDerivable T (t.1.equal u.1)) ∧
      (∀ {n : ℕ} (R : L.Relations n) (t : Fin n → FolClosedTerms L α),
        (R.formula fun i => (t i).1).Realize s ↔ FolDerivable T (R.formula fun i => (t i).1)) := by
  refine ⟨fun f t => termModel_funMap T f t, fun R t => termModel_relMap T R t,
    termModel_realize T s, fun t u => ?_, fun R t => ?_⟩
  · rw [Formula.realize_equal, termModel_realize T s t.1 t.2, termModel_realize T s u.1 u.2]
    exact Quotient.eq
  · have e : (fun i => (t i).1.realize s) = fun i => Quotient.mk (folProvEqSetoid T) (t i) :=
      funext fun i => termModel_realize T s (t i).1 (t i).2
    rw [Formula.realize_rel]
    exact (iff_of_eq (congrArg (Structure.RelMap R) e)).trans (termModel_relMap T R t)

end TermModel

end Math3.F2
