/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Equivalence
import Mathlib.ModelTheory.Satisfiability
import Math3.F8.Ch01Structures

/-!
# F8 Chapter 2: universal theories

This module proves the preservation theorems for substructures, from Chapter 2 of the volume F8.

* Compactness for formulas with new names, `cpct_compactness`.
* The models of `T_∀` are the substructures of the models of `T`.
* The theorem of Łoś and Tarski, for theories and for formulas.

A structure has at least one element, as in the book. So the theorems have the assumption
`[Nonempty M]`, which Mathlib does not put into `L.Structure M`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language

universe u v w w' w''

variable {L : Language.{u, v}}

/-! ### Compactness with new names -/

/-- Compactness for a theory `T` and a set `Γ` of formulas with names from `α`. If for each finite
part of `Γ` there are a model of `T` and values of the names that make it true, then there are a
model of `T` and values of the names that make all of `Γ` true. -/
theorem cpct_compactness {α : Type w} (T : L.Theory) (Γ : Set (L.Formula α))
    (h : ∀ Γ₀ : Set (L.Formula α), Γ₀ ⊆ Γ → Γ₀.Finite →
      ∃ (N : Type w') (_ : L.Structure N) (_ : Nonempty N) (x : α → N),
        N ⊨ T ∧ ∀ φ ∈ Γ₀, φ.Realize x) :
    ∃ (K : Type (max u v w)) (_ : L.Structure K) (_ : Nonempty K) (x : α → K),
      K ⊨ T ∧ ∀ φ ∈ Γ, φ.Realize x := by
  let S₁ : L[[α]].Theory := (L.lhomWithConstants α).onTheory T
  let S₂ : L[[α]].Theory := Formula.equivSentence '' Γ
  have hsat : (S₁ ∪ S₂).IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro T₀ hT₀
    have hfin : {φ : L.Formula α | φ ∈ Γ ∧ Formula.equivSentence φ ∈ T₀}.Finite :=
      (T₀.finite_toSet.preimage Formula.equivSentence.injective.injOn).subset fun φ hφ => hφ.2
    obtain ⟨N, iN, hne, x, hT, hx⟩ :=
      h {φ | φ ∈ Γ ∧ Formula.equivSentence φ ∈ T₀} (fun φ hφ => hφ.1) hfin
    let _ : (constantsOn α).Structure N := constantsOn.structure x
    have hN : N ⊨ (T₀ : L[[α]].Theory) := by
      rw [Theory.model_iff]
      intro σ hσ₀
      rcases hT₀ hσ₀ with h1 | h2
      · have hS₁ : N ⊨ S₁ := ((L.lhomWithConstants α).onTheory_model T).2 hT
        exact Theory.realize_sentence_of_mem S₁ h1
      · obtain ⟨φ, hφ, rfl⟩ := h2
        exact (Formula.realize_equivSentence N φ).2 (hx φ ⟨hφ, hσ₀⟩)
    exact Theory.Model.isSatisfiable N
  obtain ⟨K⟩ := hsat
  let iK : L.Structure K := (L.lhomWithConstants α).reduct K
  have hK : K ⊨ S₁ ∪ S₂ := K.is_model
  refine ⟨K, iK, inferInstance, fun a => (L.con a : K), ?_, fun φ hφ => ?_⟩
  · exact ((L.lhomWithConstants α).onTheory_model T).1 (Theory.model_union_iff.1 hK).1
  · exact (Formula.realize_equivSentence K φ).1
      (Theory.realize_sentence_of_mem (S₁ ∪ S₂) (Or.inr ⟨φ, hφ, rfl⟩))

/-! ### Rules for quantifier-free, universal and existential formulas -/

section Rules

variable {α : Type w} {β : Type w'}

theorem cpct_isQF_iInf [Finite β] {f : β → L.Formula α} (h : ∀ b, BoundedFormula.IsQF (f b)) :
    BoundedFormula.IsQF (Formula.iInf f) := by
  have key : ∀ l : List (L.BoundedFormula α 0), (∀ φ ∈ l, φ.IsQF) →
      (l.foldr (· ⊓ ·) ⊤).IsQF := by
    intro l
    induction l with
    | nil => exact fun _ => BoundedFormula.IsQF.top
    | cons φ l ih =>
      intro hl
      exact (hl φ List.mem_cons_self).inf (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))
  refine key _ fun φ hφ => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hφ
  exact h b

theorem cpct_isQF_toFormula {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF) :
    BoundedFormula.IsQF φ.toFormula := by
  induction h with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

theorem cpct_isQF_restrictFreeVar [DecidableEq α] {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsQF) : ∀ f : φ.freeVarFinset → β, (φ.restrictFreeVar f).IsQF := by
  induction h with
  | falsum => exact fun _ => BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ => exact fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact fun f => (ih₁ _).imp (ih₂ _)

theorem cpct_isUniversal_alls : ∀ {n : ℕ} {φ : L.BoundedFormula α n},
    φ.IsUniversal → BoundedFormula.IsUniversal φ.alls
  | 0, _, h => h
  | _ + 1, φ, h => cpct_isUniversal_alls (φ := φ.all) h.all

theorem cpct_isExistential_exs : ∀ {n : ℕ} {φ : L.BoundedFormula α n},
    φ.IsExistential → BoundedFormula.IsExistential φ.exs
  | 0, _, h => h
  | _ + 1, φ, h => cpct_isExistential_exs (φ := φ.ex) h.ex

theorem cpct_isUniversal_iAlls [Finite β] {φ : L.Formula (α ⊕ β)}
    (h : BoundedFormula.IsQF φ) : BoundedFormula.IsUniversal (Formula.iAlls β φ) :=
  cpct_isUniversal_alls (h.relabel _).isUniversal

theorem cpct_isExistential_iExs [Finite β] {φ : L.Formula (α ⊕ β)}
    (h : BoundedFormula.IsQF φ) : BoundedFormula.IsExistential (Formula.iExs β φ) :=
  cpct_isExistential_exs (h.relabel _).isExistential

theorem cpct_universal_form {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsUniversal) :
    ∃ (k : ℕ) (θ : L.BoundedFormula α k), θ.IsQF ∧ φ.alls = θ.alls := by
  induction h with
  | of_isQF h => exact ⟨_, _, h, rfl⟩
  | all _ ih => exact ih

/-- A universal formula says that a quantifier-free formula is true for all values of finitely
many more variables. -/
theorem cpct_universal_matrix {φ : L.Formula α} (h : BoundedFormula.IsUniversal φ) :
    ∃ (k : ℕ) (χ : L.Formula (α ⊕ Fin k)), BoundedFormula.IsQF χ ∧
      ∀ (N : Type w'') [L.Structure N] (x : α → N),
        φ.Realize x ↔ ∀ y : Fin k → N, χ.Realize (Sum.elim x y) := by
  obtain ⟨k, θ, hθ, he⟩ := cpct_universal_form h
  refine ⟨k, θ.toFormula, cpct_isQF_toFormula hθ, fun N _ x => ?_⟩
  have he' : φ = θ.alls := he
  rw [he', BoundedFormula.realize_alls]
  exact forall_congr' fun y => by
    rw [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem cpct_inf_universal {φ₁ φ₂ : L.Formula α} (h₁ : BoundedFormula.IsUniversal φ₁)
    (h₂ : BoundedFormula.IsUniversal φ₂) :
    ∃ ψ : L.Formula α, BoundedFormula.IsUniversal ψ ∧
      ∀ (N : Type w'') [L.Structure N] [Nonempty N] (x : α → N),
        ψ.Realize x ↔ φ₁.Realize x ∧ φ₂.Realize x := by
  obtain ⟨k₁, χ₁, hχ₁, e₁⟩ := cpct_universal_matrix.{u, v, w, w''} h₁
  obtain ⟨k₂, χ₂, hχ₂, e₂⟩ := cpct_universal_matrix.{u, v, w, w''} h₂
  let ρ₁ : L.Formula (α ⊕ (Fin k₁ ⊕ Fin k₂)) := χ₁.relabel (Sum.map id Sum.inl)
  let ρ₂ : L.Formula (α ⊕ (Fin k₁ ⊕ Fin k₂)) := χ₂.relabel (Sum.map id Sum.inr)
  have hρ : BoundedFormula.IsQF (ρ₁ ⊓ ρ₂) := (hχ₁.relabel _).inf (hχ₂.relabel _)
  refine ⟨Formula.iAlls (Fin k₁ ⊕ Fin k₂) (ρ₁ ⊓ ρ₂), cpct_isUniversal_iAlls hρ,
    fun N _ _ x => ?_⟩
  have r₁ : ∀ z : Fin k₁ ⊕ Fin k₂ → N,
      ρ₁.Realize (Sum.elim x z) ↔ χ₁.Realize (Sum.elim x (z ∘ Sum.inl)) := fun z => by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  have r₂ : ∀ z : Fin k₁ ⊕ Fin k₂ → N,
      ρ₂.Realize (Sum.elim x z) ↔ χ₂.Realize (Sum.elim x (z ∘ Sum.inr)) := fun z => by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  rw [Formula.realize_iAlls, e₁, e₂]
  constructor
  · intro h
    have h' := fun z => Formula.realize_inf.1 (h z)
    obtain ⟨n₀⟩ := ‹Nonempty N›
    exact ⟨fun y => (r₁ (Sum.elim y fun _ => n₀)).1 (h' _).1,
      fun y => (r₂ (Sum.elim (fun _ => n₀) y)).1 (h' _).2⟩
  · intro h z
    exact Formula.realize_inf.2 ⟨(r₁ z).2 (h.1 _), (r₂ z).2 (h.2 _)⟩

/-- Finitely many universal formulas are together equivalent to one universal formula. -/
theorem cpct_conj_universal {Γ : Set (L.Formula α)} (hfin : Γ.Finite)
    (h : ∀ φ ∈ Γ, BoundedFormula.IsUniversal φ) :
    ∃ ψ : L.Formula α, BoundedFormula.IsUniversal ψ ∧
      ∀ (N : Type w'') [L.Structure N] [Nonempty N] (x : α → N),
        ψ.Realize x ↔ ∀ φ ∈ Γ, φ.Realize x := by
  induction Γ, hfin using Set.Finite.induction_on with
  | empty =>
    refine ⟨⊤, BoundedFormula.IsQF.top.isUniversal, fun N _ _ x => ?_⟩
    exact iff_of_true (Formula.realize_top.2 trivial) fun φ hφ => (Set.notMem_empty φ hφ).elim
  | @insert φ Γ _ _ ih =>
    obtain ⟨ψ, hψ, e⟩ := ih fun φ' hφ' => h φ' (Set.mem_insert_of_mem φ hφ')
    obtain ⟨ψ', hψ', e'⟩ := cpct_inf_universal.{u, v, w, w''} (h φ (Set.mem_insert φ Γ)) hψ
    refine ⟨ψ', hψ', fun N _ _ x => ?_⟩
    rw [e' N x, e N x, Set.forall_mem_insert]

/-- The same for a finite family, in a form that holds for the structures of each universe. -/
theorem cpct_iInf_universal {ι : Type w'} [Finite ι] {f : ι → L.Formula α}
    (h : ∀ i, BoundedFormula.IsUniversal (f i)) :
    ∃ ψ : L.Formula α, BoundedFormula.IsUniversal ψ ∧
      (∅ : L.Theory) ⊨ᵇ ψ.iff (Formula.iInf f) := by
  obtain ⟨ψ, hψ, e⟩ := cpct_conj_universal.{u, v, w, max u v w} (Set.finite_range f)
    (Set.forall_mem_range.2 h)
  refine ⟨ψ, hψ, Theory.models_formula_iff.2 fun N x => Formula.realize_iff.2 ?_⟩
  exact (e N x).trans (Set.forall_mem_range.trans Formula.realize_iInf.symm)

/-- The negation of a universal formula is equivalent to an existential formula. -/
theorem cpct_not_universal {φ : L.Formula α} (h : BoundedFormula.IsUniversal φ) :
    ∃ ρ : L.Formula α, BoundedFormula.IsExistential ρ ∧
      (∅ : L.Theory) ⊨ᵇ ρ.iff φ.not := by
  obtain ⟨k, θ, hθ, he⟩ := cpct_universal_form h
  have he' : φ = θ.alls := he
  refine ⟨θ.not.exs, cpct_isExistential_exs hθ.not.isExistential,
    Theory.models_formula_iff.2 fun N x => Formula.realize_iff.2 ?_⟩
  rw [Formula.realize_not, he', BoundedFormula.realize_alls, BoundedFormula.realize_exs,
    not_forall]
  exact exists_congr fun y => BoundedFormula.realize_not

theorem cpct_universal_down {φ : L.Formula α} (h : BoundedFormula.IsUniversal φ) {M : Type w'}
    [L.Structure M] {N : Type w''} [L.Structure N] (f : M ↪[L] N) (x : α → M)
    (hx : φ.Realize (f ∘ x)) : φ.Realize x := by
  refine h.realize_embedding f (xs := default) ?_
  rw [Subsingleton.elim (f ∘ default) default]
  exact hx

theorem cpct_qf_iff {φ : L.Formula α} (h : BoundedFormula.IsQF φ) {M : Type w'}
    [L.Structure M] {N : Type w''} [L.Structure N] (f : M ↪[L] N) (x : α → M) :
    φ.Realize (f ∘ x) ↔ φ.Realize x := by
  refine Iff.trans ?_ (h.realize_embedding f (v := x) (xs := default))
  rw [Subsingleton.elim (f ∘ default) default]
  exact Iff.rfl

/-! ### All values of the names of one kind -/

/-- The names of the kind `β` in a formula. -/
def CpctNames [DecidableEq (α ⊕ β)] (χ : L.Formula (α ⊕ β)) : Type w' :=
  {b : β // Sum.inr b ∈ χ.freeVarFinset}

instance [DecidableEq (α ⊕ β)] (χ : L.Formula (α ⊕ β)) : Finite (CpctNames χ) :=
  Finite.of_injective (β := χ.freeVarFinset) (fun b : CpctNames χ => ⟨Sum.inr b.1, b.2⟩)
    fun _ _ hbc => Subtype.ext (Sum.inr.inj (Subtype.mk.inj hbc))

/-- The kind of a name that is free in a formula. -/
def cpctKind [DecidableEq (α ⊕ β)] (χ : L.Formula (α ⊕ β)) :
    χ.freeVarFinset → α ⊕ CpctNames χ
  | ⟨Sum.inl a, _⟩ => Sum.inl a
  | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, h⟩

open Classical in
/-- The formula `∀ y, χ(x, y)`, where `y` stands for all names of the kind `β`, of which only
finitely many are in `χ`. -/
noncomputable def cpctAllOver (χ : L.Formula (α ⊕ β)) : L.Formula α :=
  Formula.iAlls (CpctNames χ) (χ.restrictFreeVar (cpctKind χ))

theorem cpct_isUniversal_allOver {χ : L.Formula (α ⊕ β)} (h : BoundedFormula.IsQF χ) :
    BoundedFormula.IsUniversal (cpctAllOver χ) := by
  classical
  exact cpct_isUniversal_iAlls (cpct_isQF_restrictFreeVar h _)

theorem cpct_realize_allOver (χ : L.Formula (α ⊕ β)) {N : Type w''} [L.Structure N]
    [Nonempty N] (x : α → N) :
    (cpctAllOver χ).Realize x ↔ ∀ y : β → N, χ.Realize (Sum.elim x y) := by
  classical
  have key : ∀ (z : CpctNames χ → N) (y : β → N), (∀ b : CpctNames χ, z b = y b.1) →
      (Formula.Realize (χ.restrictFreeVar (cpctKind χ)) (Sum.elim x z) ↔
        χ.Realize (Sum.elim x y)) := by
    intro z y hzy
    refine BoundedFormula.realize_restrictFreeVar (Sum.elim x y) ?_
    rintro ⟨a | b, hab⟩
    · rfl
    · exact hzy ⟨b, hab⟩
  refine Formula.realize_iAlls.trans ⟨fun h y => ?_, fun h z => ?_⟩
  · exact (key (fun b => y b.1) y fun _ => rfl).1 (h _)
  · obtain ⟨n₀⟩ := ‹Nonempty N›
    let y : β → N := fun b => if hb : Sum.inr b ∈ χ.freeVarFinset then z ⟨b, hb⟩ else n₀
    have hy : ∀ b : CpctNames χ, y b.1 = z b := fun b => dite_eq_left b.2
    exact (key z y fun b => (hy b).symm).2 (h y)

end Rules

/-! ### Embeddings from names -/

/-- A map that keeps the true quantifier-free formulas with parameters is an embedding. -/
theorem cpct_embedding_of_qf {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]
    {j : M → N} (h : ∀ χ : L.Formula M, BoundedFormula.IsQF χ → χ.Realize (id : M → M) →
      χ.Realize j) : ∃ g : M ↪[L] N, ⇑g = j := by
  have hiff : ∀ χ : L.Formula M, BoundedFormula.IsQF χ →
      (χ.Realize j ↔ χ.Realize (id : M → M)) := fun χ hχ => by
    refine ⟨fun hj => ?_, h χ hχ⟩
    by_contra hM
    exact Formula.realize_not.1 (h χ.not hχ.not (Formula.realize_not.2 hM)) hj
  have hinj : Function.Injective j := fun a b hab => by
    have h1 := hiff (Term.equal (Term.var a) (Term.var b))
      (BoundedFormula.IsAtomic.equal _ _).isQF
    rw [Formula.realize_equal, Formula.realize_equal] at h1
    exact h1.1 hab
  refine ⟨⟨⟨j, hinj⟩, fun {n} F x => ?_, fun {n} R x => ?_⟩, rfl⟩
  · have h1 := hiff (Term.equal (Term.var (Structure.funMap F x))
      (Term.func F fun i => Term.var (x i))) (BoundedFormula.IsAtomic.equal _ _).isQF
    rw [Formula.realize_equal, Formula.realize_equal] at h1
    exact h1.2 rfl
  · have h1 := hiff (R.formula fun i => Term.var (x i)) (BoundedFormula.IsAtomic.rel _ _).isQF
    rw [Formula.realize_rel, Formula.realize_rel] at h1
    exact h1

/-! ### Universal theories -/

/-- **Definition (Universal theory).** A universal theory is a theory that has the same models as
some set of universal sentences.

In Lean: `S` is the set of universal sentences, and the models are those in the universe of `L`.
Then `T` and `S` have the same models in each universe, by `cpct_model_iff_of_small`.

Partial: The set `T_∀` is left out here; it is `cpctUniversalPart`. -/
@[book "def:cpct-universal-theory"]
def CpctIsUniversalTheory (T : L.Theory) : Prop :=
  ∃ S : L.Theory, (∀ σ ∈ S, BoundedFormula.IsUniversal σ) ∧
    ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ S ↔ M ⊨ T

/-- **Definition (Universal theory), continued.** For a theory `T` let `T_∀` be the set of all
universal sentences `σ` with `T ⊨ σ`.

Partial: The universal theory is left out here; it is `CpctIsUniversalTheory`. -/
@[book "def:cpct-universal-theory"]
def cpctUniversalPart (T : L.Theory) : L.Theory :=
  {σ | BoundedFormula.IsUniversal σ ∧ T ⊨ᵇ σ}

/-- Two theories with the same models in the universe of `L` have the same models in each
universe. -/
theorem cpct_model_iff_of_small {S T : L.Theory}
    (h : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ S ↔ M ⊨ T)
    (M : Type w) [L.Structure M] [Nonempty M] : M ⊨ S ↔ M ⊨ T := by
  constructor
  · intro hM
    refine (Theory.model_iff _).2 fun σ hσ => ?_
    have h1 : S ⊨ᵇ σ := Theory.models_sentence_iff.2 fun N => by
      have hN : N ⊨ T := (h N).1 N.is_model
      exact Theory.realize_sentence_of_mem T hσ
    exact h1.realize_sentence M
  · intro hM
    refine (Theory.model_iff _).2 fun σ hσ => ?_
    have h1 : T ⊨ᵇ σ := Theory.models_sentence_iff.2 fun N => by
      have hN : N ⊨ S := (h N).2 N.is_model
      exact Theory.realize_sentence_of_mem S hσ
    exact h1.realize_sentence M

/-- The main step, with names. Let `a` be values in `M` for the names `A`, and let `φ` be a formula
with these names. If each universal formula that follows from `φ` in the models of `T` is true at
`a` in `M`, then `M` embeds into a model of `T` in which `φ` is true at `a`. -/
theorem cpct_universal_extend {A : Type w'} {M : Type w} [L.Structure M] [Nonempty M]
    (T : L.Theory) (a : A → M) (φ : L.Formula A)
    (h : ∀ ψ : L.Formula A, BoundedFormula.IsUniversal ψ → T ⊨ᵇ φ.imp ψ → ψ.Realize a) :
    ∃ (N : Type (max u v w w')) (_ : L.Structure N) (_ : Nonempty N) (j : M ↪[L] N),
      N ⊨ T ∧ φ.Realize (j ∘ a) := by
  let Γ : Set (L.Formula (A ⊕ M)) :=
    {χ | BoundedFormula.IsQF χ ∧ χ.Realize (Sum.elim a (id : M → M))}
  let φ' : L.Formula (A ⊕ M) := φ.relabel Sum.inl
  have hfin : ∀ Γ₀ : Set (L.Formula (A ⊕ M)), Γ₀ ⊆ insert φ' Γ → Γ₀.Finite →
      ∃ (N : Type (max u v w')) (_ : L.Structure N) (_ : Nonempty N) (x : A ⊕ M → N),
        N ⊨ T ∧ ∀ θ ∈ Γ₀, θ.Realize x := by
    intro Γ₀ hΓ₀ hf
    by_contra hno
    let ι := {χ : L.Formula (A ⊕ M) // χ ∈ Γ₀ ∧ χ ∈ Γ}
    have hΓf : Finite Γ₀ := hf.to_subtype
    have hι : Finite ι := Finite.of_injective (fun c : ι => (⟨c.1, c.2.1⟩ : Γ₀))
      fun c d hcd => Subtype.ext (Subtype.mk.inj hcd)
    let χ : L.Formula (A ⊕ M) := Formula.iInf fun c : ι => c.1
    have hχ : BoundedFormula.IsQF χ := cpct_isQF_iInf fun c => c.2.2.1
    have hT : T ⊨ᵇ φ.imp (cpctAllOver χ.not) := by
      refine Theory.models_formula_iff.2 fun N x => Formula.realize_imp.2 fun hx => ?_
      refine (cpct_realize_allOver _ x).2 fun y => Formula.realize_not.2 fun hy => hno ?_
      refine ⟨N, inferInstance, inferInstance, Sum.elim x y, N.is_model, fun θ hθ => ?_⟩
      rcases Set.mem_insert_iff.1 (hΓ₀ hθ) with h1 | h1
      · rw [h1]
        exact Formula.realize_relabel.2 hx
      · exact Formula.realize_iInf.1 hy ⟨θ, hθ, h1⟩
    have h2 := (cpct_realize_allOver _ a).1 (h _ (cpct_isUniversal_allOver hχ.not) hT) id
    exact Formula.realize_not.1 h2 (Formula.realize_iInf.2 fun c => c.2.2.2)
  obtain ⟨K, iK, hne, x, hKT, hx⟩ := cpct_compactness T _ hfin
  obtain ⟨j, hj⟩ := cpct_embedding_of_qf (j := fun m : M => x (Sum.inr m)) fun χ hχ hM =>
    Formula.realize_relabel.1 (hx (χ.relabel Sum.inr)
      (Set.mem_insert_of_mem _ ⟨hχ.relabel _, Formula.realize_relabel.2 hM⟩))
  have ha : x ∘ Sum.inl = j ∘ a := funext fun b => by
    have h1 := hx (Term.equal (Term.var (Sum.inl b)) (Term.var (Sum.inr (a b))))
      (Set.mem_insert_of_mem _ ⟨(BoundedFormula.IsAtomic.equal _ _).isQF,
        Formula.realize_equal.2 rfl⟩)
    exact (Formula.realize_equal.1 h1).trans (congrFun hj.symm (a b))
  refine ⟨K, iK, hne, j, hKT, ?_⟩
  rw [← ha]
  exact Formula.realize_relabel.1 (hx φ' (Set.mem_insert _ _))

/-- A model of `T_∀` embeds into a model of `T`. -/
theorem cpct_universal_part_extend (T : L.Theory) (M : Type w) [L.Structure M] [Nonempty M]
    (hM : M ⊨ cpctUniversalPart T) :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N), N ⊨ T ∧
      Nonempty (M ↪[L] N) := by
  obtain ⟨N, iN, hne, j, hN, -⟩ := cpct_universal_extend (A := Empty) T (default : Empty → M) ⊤
    fun ψ hψ hT => by
      have h1 : T ⊨ᵇ ψ := Theory.models_formula_iff.2 fun N x =>
        Formula.realize_imp.1 (Theory.models_formula_iff.1 hT N x) (Formula.realize_top.2 trivial)
      exact Theory.realize_sentence_of_mem (cpctUniversalPart T) (φ := ψ) ⟨hψ, h1⟩
  exact ⟨N, iN, hne, hN, ⟨j⟩⟩

/-- **Theorem (Models of the universal part).** Let `T` be an `L`-theory. An `L`-structure `M` is
a model of `T_∀` if and only if `M` is a substructure of a model of `T`.

In Lean: `M` is a substructure of `N` up to isomorphism, which is an embedding `M ↪[L] N`. -/
@[book "thm:cpct-universal-part"]
theorem cpct_universal_part (T : L.Theory) (M : Type w) [L.Structure M] [Nonempty M] :
    M ⊨ cpctUniversalPart T ↔
      ∃ (N : Type (max u v w)) (_ : L.Structure N), N ⊨ T ∧ Nonempty (M ↪[L] N) := by
  constructor
  · intro hM
    obtain ⟨N, iN, _, hN, hj⟩ := cpct_universal_part_extend T M hM
    exact ⟨N, iN, hN, hj⟩
  · rintro ⟨N, iN, hN, ⟨j⟩⟩
    have hne : Nonempty N := ‹Nonempty M›.map j
    have hU : (cpctUniversalPart T).IsUniversal := ⟨fun σ hσ => hσ.1⟩
    have hN' : N ⊨ cpctUniversalPart T :=
      (Theory.model_iff _).2 fun σ hσ => hσ.2.realize_sentence N
    exact Theory.IsUniversal.models_of_embedding j

/-- **Theorem (Łoś and Tarski).** Let `T` be an `L`-theory.

1. `T` is universal if and only if each substructure of a model of `T` is a model of `T`.
2. Let `φ(x)` be an `L`-formula. The following are equivalent. (a) If `M ⊆ N` are models of `T`
   and `a` is a tuple in `M` with `N ⊨ φ(a)`, then `M ⊨ φ(a)`. (b) There is a universal formula
   `ψ(x)` with `T ⊨ ∀ x (φ(x) ↔ ψ(x))`.

In Lean: a substructure has at least one element, and the models are those in the universe of `L`.

Partial: Part 2, on formulas, is left out here; it is `cpct_los_tarski_formula`. -/
@[book "thm:cpct-los-tarski"]
theorem cpct_los_tarski (T : L.Theory) :
    CpctIsUniversalTheory T ↔ ∀ (N : Type (max u v)) [L.Structure N] (S : L.Substructure N)
      [Nonempty S], N ⊨ T → S ⊨ T := by
  constructor
  · rintro ⟨S₀, hS₀, h⟩ N _ S hS hN
    have hne : Nonempty N := hS.map Subtype.val
    have hU : S₀.IsUniversal := ⟨fun σ hσ => hS₀ σ hσ⟩
    have hN' : N ⊨ S₀ := (h N).2 hN
    exact (h S).1 (Theory.IsUniversal.models_of_embedding S.subtype)
  · intro h
    refine ⟨cpctUniversalPart T, fun σ hσ => hσ.1, fun M _ _ => ⟨fun hM => ?_, fun hM => ?_⟩⟩
    · obtain ⟨N, iN, _, hN, ⟨j⟩⟩ := cpct_universal_part_extend T M hM
      have hne : Nonempty j.toHom.range := ‹Nonempty M›.map j.equivRange
      have hR : j.toHom.range ⊨ T := h N j.toHom.range hN
      exact (StrongHomClass.elementarilyEquivalent j.equivRange).theory_model_iff.2 hR
    · exact (Theory.model_iff _).2 fun σ hσ => hσ.2.realize_sentence M

/-- **Theorem (Łoś and Tarski), part 2.** Let `φ(x)` be an `L`-formula. The following are
equivalent. (a) If `M ⊆ N` are models of `T` and `a` is a tuple in `M` with `N ⊨ φ(a)`, then
`M ⊨ φ(a)`. (b) There is a universal formula `ψ(x)` with `T ⊨ ∀ x (φ(x) ↔ ψ(x))`.

In Lean: `M ⊆ N` is an embedding of `M` into `N`, and in (a) both models belong to the universe of
`L`.

Partial: Part 1, on theories, is left out here; it is `cpct_los_tarski`. -/
@[book "thm:cpct-los-tarski"]
theorem cpct_los_tarski_formula (T : L.Theory) {n : ℕ} (φ : L.Formula (Fin n)) :
    (∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] (f : M ↪[L] N),
      M ⊨ T → N ⊨ T → ∀ a : Fin n → M, φ.Realize (f ∘ a) → φ.Realize a) ↔
    ∃ ψ : L.Formula (Fin n), BoundedFormula.IsUniversal ψ ∧ T ⊨ᵇ φ.iff ψ := by
  constructor
  swap
  · rintro ⟨ψ, hψ, hT⟩ M N _ _ _ f hM hN a ha
    have hne : Nonempty N := ‹Nonempty M›.map f
    have h1 := Formula.realize_iff.1 (hT.realize_formula N (v := f ∘ a))
    have h2 := Formula.realize_iff.1 (hT.realize_formula M (v := a))
    exact h2.2 (cpct_universal_down hψ f a (h1.1 ha))
  intro ha
  let Ψ : Set (L.Formula (Fin n)) := {ψ | BoundedFormula.IsUniversal ψ ∧ T ⊨ᵇ φ.imp ψ}
  have key : ∃ Γ₀ : Set (L.Formula (Fin n)), Γ₀ ⊆ Ψ ∧ Γ₀.Finite ∧
      ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N] (x : Fin n → N), N ⊨ T →
        (∀ ψ ∈ Γ₀, ψ.Realize x) → φ.Realize x := by
    by_contra hno
    have hfin : ∀ Γ₀ : Set (L.Formula (Fin n)), Γ₀ ⊆ insert φ.not Ψ → Γ₀.Finite →
        ∃ (N : Type (max u v)) (_ : L.Structure N) (_ : Nonempty N) (x : Fin n → N),
          N ⊨ T ∧ ∀ θ ∈ Γ₀, θ.Realize x := by
      intro Γ₀ hΓ₀ hf
      by_contra hN
      refine hno ⟨Γ₀ ∩ Ψ, Set.inter_subset_right, hf.subset Set.inter_subset_left,
        fun N iN hne x hT hx => ?_⟩
      by_contra hφ
      refine hN ⟨N, iN, hne, x, hT, fun θ hθ => ?_⟩
      rcases Set.mem_insert_iff.1 (hΓ₀ hθ) with h1 | h1
      · rw [h1]
        exact Formula.realize_not.2 hφ
      · exact hx θ ⟨hθ, h1⟩
    obtain ⟨K, iK, hne, x, hKT, hx⟩ := cpct_compactness T _ hfin
    obtain ⟨N, iN, _, j, hN, hj⟩ := cpct_universal_extend T x φ fun ψ hψ hT =>
      hx ψ (Set.mem_insert_of_mem _ ⟨hψ, hT⟩)
    exact Formula.realize_not.1 (hx φ.not (Set.mem_insert _ _)) (ha K N j hKT hN x hj)
  obtain ⟨Γ₀, hΓ₀, hf, h⟩ := key
  obtain ⟨ψ, hψ, e⟩ := cpct_conj_universal.{u, v, 0, max u v} hf fun θ hθ => (hΓ₀ hθ).1
  refine ⟨ψ, hψ, Theory.models_formula_iff.2 fun N x => Formula.realize_iff.2 ⟨fun hx => ?_,
    fun hx => h N x N.is_model ((e N x).1 hx)⟩⟩
  exact (e N x).2 fun θ hθ => Formula.realize_imp.1 ((hΓ₀ hθ).2.realize_formula N) hx

end Math3.F8
