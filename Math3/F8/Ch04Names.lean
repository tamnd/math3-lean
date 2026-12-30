/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch04Elimination

/-!
# F8 Chapter 4: elimination by names

This module proves that each theory eliminates quantifiers after we add a name for each formula,
from Chapter 4 of the volume F8.

* `qelmDefTheory T ρ` is the theory `T` with new predicates `R`, each with an axiom
  `∀ x (R(x) ↔ ρ_R(x))`. The new predicates are those of a language `P` without functions.
* `qelmNames L` is the language with one predicate for each `L`-formula with `n ≥ 1` variables.
* `qelmNamesTheory T` is the theory `T⁺`: the theory `T` with the axiom `∀ x (P_φ(x) ↔ φ(x))` for
  each of these predicates.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v w w' u' v'

variable {L : Language.{u, v}} {P : Language.{u', v'}}

/-! ### New predicates with a definition -/

/-- A new predicate, as a predicate of the larger language. -/
abbrev qelmNew (L : Language.{u, v}) {n : ℕ} (R : P.Relations n) : (L.sum P).Relations n :=
  Sum.inr R

/-- The axiom `∀ x (R(x) ↔ ρ_R(x))` of a new predicate `R`. -/
noncomputable def qelmDefAxiom (ρ : ∀ n, P.Relations n → L.Formula (Fin n)) {n : ℕ}
    (R : P.Relations n) : (L.sum P).Sentence :=
  Formula.iAlls (Fin n) (((qelmNew L R).formula fun i => Term.var (Sum.inr i)).iff
    (LHom.sumInl.onFormula ((ρ n R).relabel Sum.inr)) : (L.sum P).Formula (Empty ⊕ Fin n))

/-- The theory `T` with the axioms of the new predicates. -/
def qelmDefTheory (T : L.Theory) (ρ : ∀ n, P.Relations n → L.Formula (Fin n)) :
    (L.sum P).Theory :=
  LHom.sumInl.onTheory T ∪ {σ | ∃ (n : ℕ) (R : P.Relations n), σ = qelmDefAxiom ρ R}

/-- The new predicates of a structure mean what their definitions say. -/
def QelmDefined (ρ : ∀ n, P.Relations n → L.Formula (Fin n)) (M : Type w) [L.Structure M]
    [(L.sum P).Structure M] : Prop :=
  ∀ (n : ℕ) (R : P.Relations n) (y : Fin n → M),
    RelMap (qelmNew L R) y ↔ (ρ n R).Realize y

section
variable {ρ : ∀ n, P.Relations n → L.Formula (Fin n)} {M : Type w} [L.Structure M]
  [(L.sum P).Structure M] [(LHom.sumInl : L →ᴸ L.sum P).IsExpansionOn M]

theorem qelm_realize_defAxiom {n : ℕ} (R : P.Relations n) :
    M ⊨ qelmDefAxiom ρ R ↔ ∀ y : Fin n → M,
      RelMap (qelmNew L R) y ↔ (ρ n R).Realize y := by
  refine Formula.realize_iAlls.trans (forall_congr' fun y => ?_)
  rw [Formula.realize_iff, LHom.realize_onFormula, Formula.realize_relabel, Sum.elim_comp_inr,
    Formula.realize_rel]
  exact Iff.rfl

theorem qelm_model_def (T : L.Theory) :
    M ⊨ qelmDefTheory T ρ ↔ M ⊨ T ∧ QelmDefined ρ M := by
  rw [qelmDefTheory, Theory.model_union_iff, LHom.onTheory_model]
  refine and_congr_right fun _ => ?_
  rw [Theory.model_iff]
  constructor
  · intro h n R
    exact (qelm_realize_defAxiom R).1 (h _ ⟨n, R, rfl⟩)
  · rintro h _ ⟨n, R, rfl⟩
    exact (qelm_realize_defAxiom R).2 (h n R)

end

/-! ### Formulas without the new predicates -/

/-- A term of the larger language is a term of `L`. -/
def qelmTerm [P.IsRelational] {α : Type w} : (L.sum P).Term α → L.Term α
  | .var x => .var x
  | .func (Sum.inl f) ts => .func f fun i => qelmTerm (ts i)
  | .func (Sum.inr f) _ => isEmptyElim f

/-- The formula of `L` that we get when each part `R(t₁, ..., tₖ)` with a new predicate `R` is
replaced by `ρ_R(t₁, ..., tₖ)`. -/
def qelmPlain [P.IsRelational] (ρ : ∀ n, P.Relations n → L.Formula (Fin n)) {α : Type w} :
    {n : ℕ} → (L.sum P).BoundedFormula α n → L.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (qelmTerm t₁) (qelmTerm t₂)
  | _, .rel (Sum.inl R) ts => .rel R fun i => qelmTerm (ts i)
  | n, .rel (l := k) (Sum.inr R) ts => BoundedFormula.relabel (n := n) (k := 0) id
      (BoundedFormula.subst (ρ k R) fun i => qelmTerm (ts i))
  | _, .imp φ ψ => .imp (qelmPlain ρ φ) (qelmPlain ρ ψ)
  | _, .all φ => .all (qelmPlain ρ φ)

section
variable [P.IsRelational] {ρ : ∀ n, P.Relations n → L.Formula (Fin n)} {M : Type w}
  [L.Structure M] [(L.sum P).Structure M] [(LHom.sumInl : L →ᴸ L.sum P).IsExpansionOn M]

theorem qelm_realize_term {α : Type w'} (t : (L.sum P).Term α) (x : α → M) :
    (qelmTerm t).realize x = t.realize x := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    cases f with
    | inl f =>
      have h1 := (LHom.sumInl : L →ᴸ L.sum P).map_onFunction (M := M) f
        fun i => (ts i).realize x
      refine Eq.trans ?_ h1.symm
      exact congrArg (funMap f) (funext ih)
    | inr f => exact isEmptyElim f

theorem qelm_realize_plain (hM : QelmDefined ρ M) {α : Type w'} {n : ℕ}
    (ψ : (L.sum P).BoundedFormula α n) (x : α → M) (y : Fin n → M) :
    (qelmPlain ρ ψ).Realize x y ↔ ψ.Realize x y := by
  induction ψ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    refine iff_of_eq ?_
    exact congrArg₂ (· = ·) (qelm_realize_term t₁ _) (qelm_realize_term t₂ _)
  | @rel n k R ts =>
    have h2 : (fun i => (qelmTerm (ts i)).realize (Sum.elim x y)) =
        fun i => (ts i).realize (Sum.elim x y) := funext fun i => qelm_realize_term _ _
    cases R with
    | inl R =>
      have h1 := (LHom.sumInl : L →ᴸ L.sum P).map_onRelation (M := M) R
        fun i => (ts i).realize (Sum.elim x y)
      refine Iff.trans ?_ (iff_of_eq h1.symm)
      exact iff_of_eq (congrArg (RelMap R) h2)
    | inr R =>
      refine Iff.trans ?_ (hM k R fun i => (ts i).realize (Sum.elim x y)).symm
      refine BoundedFormula.realize_relabel.trans ?_
      refine BoundedFormula.realize_subst.trans ?_
      rw [Function.comp_id, Fin.castAdd_zero]
      refine Eq.to_iff (congrArg₂ (BoundedFormula.Realize (ρ k R)) h2 (Subsingleton.elim _ _))
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ y) (ih₂ y)
  | all _ ih => exact forall_congr' fun d => ih (Fin.snoc y d)

end

/-- Each formula of the larger language is equivalent, modulo the theory with the definitions, to
a formula of `L`. -/
theorem qelm_plain_iff [P.IsRelational] {ρ : ∀ n, P.Relations n → L.Formula (Fin n)}
    (T : L.Theory) {α : Type w} (ψ : (L.sum P).Formula α)
    (M : Type w') [(L.sum P).Structure M] [M ⊨ qelmDefTheory T ρ] (x : α → M) :
    letI := (LHom.sumInl : L →ᴸ L.sum P).reduct M
    M ⊨ T ∧ QelmDefined ρ M ∧ (Formula.Realize (qelmPlain ρ ψ : L.Formula α) x ↔
      ψ.Realize x) := by
  let _ := (LHom.sumInl : L →ᴸ L.sum P).reduct M
  have h := (qelm_model_def (M := M) (ρ := ρ) T).1 inferInstance
  exact ⟨h.1, h.2, qelm_realize_plain h.2 ψ x default⟩

/-! ### The expansion of a model -/

/-- The structure for the new predicates that gives each of them its meaning. -/
@[instance_reducible]
def qelmDefStructure [P.IsRelational] (ρ : ∀ n, P.Relations n → L.Formula (Fin n)) (M : Type w)
    [L.Structure M] : P.Structure M where
  funMap f _ := isEmptyElim f
  RelMap {n} R y := (ρ n R).Realize y

theorem qelm_exists_expansion [P.IsRelational] (ρ : ∀ n, P.Relations n → L.Formula (Fin n))
    (T : L.Theory) (M : Type w) [L.Structure M] [M ⊨ T] :
    ∃ _ : (L.sum P).Structure M, (LHom.sumInl : L →ᴸ L.sum P).IsExpansionOn M ∧
      M ⊨ qelmDefTheory T ρ := by
  let _ := qelmDefStructure ρ M
  exact ⟨inferInstance, inferInstance, (qelm_model_def T).2
    ⟨inferInstance, fun n φ y => Iff.rfl⟩⟩

theorem qelm_expansion_unique [P.IsRelational] (ρ : ∀ n, P.Relations n → L.Formula (Fin n))
    (T : L.Theory) (M : Type w) [L.Structure M] (S S' : (L.sum P).Structure M)
    (h : @LHom.IsExpansionOn _ _ (LHom.sumInl : L →ᴸ L.sum P) M _ S)
    (h' : @LHom.IsExpansionOn _ _ (LHom.sumInl : L →ᴸ L.sum P) M _ S')
    (hT : @Theory.Model _ M S (qelmDefTheory T ρ))
    (hT' : @Theory.Model _ M S' (qelmDefTheory T ρ)) : S = S' := by
  have hn := (@qelm_model_def L P ρ M _ S h T).1 hT
  have hn' := (@qelm_model_def L P ρ M _ S' h' T).1 hT'
  refine Structure.ext ?_ ?_
  · funext n f x
    cases f with
    | inl f => exact (h.map_onFunction f x).trans (h'.map_onFunction f x).symm
    | inr f => exact isEmptyElim f
  · funext n R x
    cases R with
    | inl R => exact (h.map_onRelation R x).trans (h'.map_onRelation R x).symm
    | inr R => exact propext ((hn.2 n R x).trans (hn'.2 n R x).symm)

/-! ### A name for each formula -/

/-- The predicates with one name for each formula: one with `n` places for each `L`-formula in the
variables `x₁, ..., xₙ`, for each `n ≥ 1`. -/
def qelmNames (L : Language.{u, v}) : Language.{u, max u v} :=
  ⟨fun _ => PEmpty, fun n => {_φ : L.Formula (Fin n) // 1 ≤ n}⟩

instance (L : Language.{u, v}) : (qelmNames L).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty PEmpty)

/-- The language `L⁺`: the language `L` with a predicate for each formula. -/
abbrev QelmPlus (L : Language.{u, v}) : Language.{u, max u v} := L.sum (qelmNames L)

/-- The predicate `P_φ`. -/
def qelmName {n : ℕ} (φ : L.Formula (Fin n)) (h : 1 ≤ n) : (QelmPlus L).Relations n :=
  Sum.inr ⟨φ, h⟩

/-- The definition of the predicate `P_φ` is `φ`. -/
def qelmNameDef (L : Language.{u, v}) (n : ℕ) (φ : (qelmNames L).Relations n) :
    L.Formula (Fin n) := φ.1

/-- The theory `T⁺`: the theory `T` with the axiom `∀ x (P_φ(x) ↔ φ(x))` for each predicate
`P_φ`. -/
abbrev qelmNamesTheory (T : L.Theory) : (QelmPlus L).Theory :=
  qelmDefTheory T (qelmNameDef L)

/-- Part 2: a formula with at least one variable is equivalent to one of the names. -/
theorem qelm_name_iff (T : L.Theory) {n : ℕ} (h : 1 ≤ n) (ψ : (QelmPlus L).Formula (Fin n)) :
    qelmNamesTheory T ⊨ᵇ ψ.iff ((qelmName (qelmPlain (qelmNameDef L) ψ : L.Formula (Fin n))
      h).formula fun i => Term.var i) := by
  refine Theory.models_formula_iff.2 fun M x => ?_
  have hM : M ⊨ qelmDefTheory T (qelmNameDef L) := M.is_model
  obtain ⟨-, h1, h2⟩ := qelm_plain_iff (ρ := qelmNameDef L) T ψ M x
  let _ := (LHom.sumInl : L →ᴸ QelmPlus L).reduct M
  rw [Formula.realize_iff, Formula.realize_rel]
  exact h2.symm.trans (h1 n ⟨_, h⟩ x).symm

/-- **Proposition (Elimination by names).** For an `L`-theory `T`, let `L⁺` be `L` with a new
predicate `P_φ` of `n` places for each `L`-formula `φ(x₁, ..., xₙ)` with `n ≥ 1`, and let `T⁺` be
`T` together with the sentences `∀ x (P_φ(x) ↔ φ(x))`.

1. Each model of `T` has exactly one expansion to a model of `T⁺`, and the reduct of each model of
   `T⁺` is a model of `T`.
2. Each `L⁺`-formula `ψ(x₁, ..., xₙ)` with `n ≥ 1` is equivalent modulo `T⁺` to a formula
   `P_φ(x₁, ..., xₙ)`.
3. If `L` has a constant symbol, then `T⁺` eliminates quantifiers. If not, then `T⁺` eliminates
   quantifiers if and only if `T` is complete or has no model.

In Lean: `QelmPlus L` is `L⁺` and `qelmNamesTheory T` is `T⁺`. A language can have predicates of
`0` places, which the book does not have. So the second half of part 3 also says that `L` has no
such predicates. -/
@[book "prop:qelm-every-theory"]
theorem qelm_every_theory (T : L.Theory) :
    ((∀ (M : Type w) [L.Structure M] [M ⊨ T], ∃! _ : (QelmPlus L).Structure M,
        (LHom.sumInl : L →ᴸ QelmPlus L).IsExpansionOn M ∧ M ⊨ qelmNamesTheory T) ∧
      ∀ (M : Type w) [(QelmPlus L).Structure M] [M ⊨ qelmNamesTheory T],
        letI := (LHom.sumInl : L →ᴸ QelmPlus L).reduct M
        M ⊨ T) ∧
      (∀ (n : ℕ) (h : 1 ≤ n) (ψ : (QelmPlus L).Formula (Fin n)), ∃ φ : L.Formula (Fin n),
        qelmNamesTheory T ⊨ᵇ ψ.iff ((qelmName φ h).formula fun i => Term.var i)) ∧
      (Nonempty (L.Functions 0) → QelmEliminates (qelmNamesTheory T)) ∧
      (IsEmpty (L.Functions 0) → IsEmpty (L.Relations 0) →
        (QelmEliminates (qelmNamesTheory T) ↔ T.IsComplete ∨ ¬ T.IsSatisfiable)) := by
  refine ⟨⟨fun M _ _ => ?_, fun M _ _ => ?_⟩, fun n h ψ => ⟨_, qelm_name_iff T h ψ⟩, ?_, ?_⟩
  · obtain ⟨S, hS⟩ := qelm_exists_expansion (qelmNameDef L) T M
    exact ⟨S, hS, fun S' hS' =>
      qelm_expansion_unique (qelmNameDef L) T M S' S hS'.1 hS.1 hS'.2 hS.2⟩
  · exact (qelm_plain_iff (ρ := qelmNameDef L) T (⊤ : (QelmPlus L).Formula M) M id).1
  · rintro ⟨c⟩ n ψ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · let ψ' : (QelmPlus L).Formula (Fin 1) := ψ.relabel Fin.elim0
      let c' : (QelmPlus L).Constants := Sum.inl c
      let χ : L.Formula (Fin 1) := qelmPlain (qelmNameDef L) ψ'
      refine ⟨(qelmName χ le_rfl).formula fun _ => c'.term,
        (BoundedFormula.IsAtomic.rel _ _).isQF, Theory.models_formula_iff.2 fun M x => ?_⟩
      have h1 := qelm_realize_iff (qelm_name_iff T le_rfl ψ') M
        (fun _ => (c'.term : (QelmPlus L).Term (Fin 0)).realize x)
      rw [Formula.realize_relabel, Formula.realize_rel] at h1
      rw [Formula.realize_iff, Formula.realize_rel]
      refine Iff.trans ?_ h1
      exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
    · exact ⟨_, (BoundedFormula.IsAtomic.rel _ _).isQF, qelm_name_iff T hn ψ⟩
  · intro hF hR
    have hF' : IsEmpty ((QelmPlus L).Functions 0) := ⟨fun f => f.elim hF.elim PEmpty.elim⟩
    have hR' : IsEmpty ((QelmPlus L).Relations 0) :=
      ⟨fun R => R.elim hR.elim fun φ => absurd φ.2 (by decide)⟩
    constructor
    · intro h
      by_cases hT : T.IsSatisfiable
      · refine Or.inl ⟨hT, fun σ => ?_⟩
        have hsat : (qelmNamesTheory T).IsSatisfiable := by
          obtain ⟨M⟩ := hT
          obtain ⟨_, -, hS⟩ := qelm_exists_expansion (qelmNameDef L) T M
          exact Theory.Model.isSatisfiable M
        have hc := (qelm_complete.{u, max u v, 0} h hsat).2 hF' hR'
        have key : ∀ τ : L.Sentence, qelmNamesTheory T ⊨ᵇ LHom.sumInl.onSentence τ → T ⊨ᵇ τ :=
          fun τ hτ => Theory.models_sentence_iff.2 fun M => by
            obtain ⟨S, hS, hS'⟩ := qelm_exists_expansion (qelmNameDef L) T M
            exact (LHom.realize_onSentence M LHom.sumInl τ).1 (hτ.realize_sentence M)
        rcases hc.2 (LHom.sumInl.onSentence σ) with h1 | h1
        · exact Or.inl (key σ h1)
        · refine Or.inr (key σ.not ?_)
          exact h1
      · exact Or.inr hT
    · intro h n ψ
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · by_cases hT : T.IsSatisfiable
        · have hc := h.resolve_right (not_not_intro hT)
          let χ : L.Formula (Fin 0) := qelmPlain (qelmNameDef L) ψ
          let σ : L.Sentence := χ.relabel Fin.elim0
          have key : ∀ (M : Theory.ModelType.{u, max u v, max u v} (qelmNamesTheory T))
              (x : Fin 0 → M), letI := (LHom.sumInl : L →ᴸ QelmPlus L).reduct M
              M ⊨ T ∧ (ψ.Realize x ↔ M ⊨ σ) := fun M x => by
            obtain ⟨h1, -, h2⟩ := qelm_plain_iff (ρ := qelmNameDef L) T ψ M x
            let _ := (LHom.sumInl : L →ᴸ QelmPlus L).reduct M
            have h3 : Formula.Realize σ (default : Empty → M) ↔
                χ.Realize x := by
              refine Formula.realize_relabel.trans ?_
              exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
            exact ⟨h1, h2.symm.trans h3.symm⟩
          rcases hc.2 σ with h1 | h1
          · refine ⟨⊤, BoundedFormula.IsQF.top, Theory.models_formula_iff.2 fun M x => ?_⟩
            obtain ⟨h2, h3⟩ := key M x
            let _ := (LHom.sumInl : L →ᴸ QelmPlus L).reduct M
            exact Formula.realize_iff.2 (iff_of_true (h3.2 (h1.realize_sentence M))
              (Formula.realize_top.2 trivial))
          · refine ⟨⊥, BoundedFormula.isQF_bot, Theory.models_formula_iff.2 fun M x => ?_⟩
            obtain ⟨h2, h3⟩ := key M x
            let _ := (LHom.sumInl : L →ᴸ QelmPlus L).reduct M
            refine Formula.realize_iff.2 (iff_of_false (fun h4 => ?_) fun h4 => h4)
            exact (Sentence.realize_not M).1 (h1.realize_sentence M) (h3.1 h4)
        · refine ⟨⊤, BoundedFormula.IsQF.top, Theory.models_formula_iff.2 fun M x => ?_⟩
          have h1 := (qelm_plain_iff (ρ := qelmNameDef L) T ψ M x).1
          let _ := (LHom.sumInl : L →ᴸ QelmPlus L).reduct M
          exact absurd (Theory.Model.isSatisfiable M) hT
      · exact ⟨_, (BoundedFormula.IsAtomic.rel _ _).isQF, qelm_name_iff T hn ψ⟩

end Math3.F8
