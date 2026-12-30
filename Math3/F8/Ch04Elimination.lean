/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.List.TFAE
import Mathlib.ModelTheory.ElementaryMaps
import Math3.F8.Ch02Universal

/-!
# F8 Chapter 4: quantifier elimination

This module proves the general results on quantifier elimination, from Chapter 4 of the
volume F8.

* A formula is equivalent to a quantifier-free one if and only if two models with a common
  substructure agree about it.
* The test for quantifier elimination, with one variable and conjunctions of literals.
* Embeddings between models are elementary, and a small common structure makes a theory complete.
* Elimination by names: each theory eliminates quantifiers in a larger language.

A common substructure of `M` and `N` is a structure `A` with embeddings into `M` and into `N`.
Up to the names of the elements this is the same as in the book. A structure in Lean can be empty
if the language has no constant symbols, so the exception of the book for the empty set is no
exception here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language

universe u v w w' w''

variable {L : Language.{u, v}}

/-! ### Quantifier-free formulas -/

/-- The theory `T` eliminates quantifiers: each formula with the free variables `x₁, ..., xₙ` is
equivalent modulo `T` to a quantifier-free formula with the same variables. -/
def QelmEliminates (T : L.Theory) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ θ : L.Formula (Fin n),
    BoundedFormula.IsQF θ ∧ T ⊨ᵇ φ.iff θ

theorem qelm_isQF_relabel {α : Type w} {β : Type w'} {φ : L.Formula α}
    (h : BoundedFormula.IsQF φ) (g : α → β) : BoundedFormula.IsQF (φ.relabel g) :=
  BoundedFormula.IsQF.relabel h (Sum.inl ∘ g)

theorem qelm_isQF_subst {α : Type w} {β : Type w'} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsQF) (t : α → L.Term β) : (φ.subst t).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

/-- Two formulas that are equivalent modulo `T` have the same truth in each model of `T`. -/
theorem qelm_realize_iff {α : Type w} {T : L.Theory} {φ θ : L.Formula α} (h : T ⊨ᵇ φ.iff θ)
    (M : Type w') [L.Structure M] [Nonempty M] [M ⊨ T] (x : α → M) :
    φ.Realize x ↔ θ.Realize x :=
  Formula.realize_iff.1 (h.realize_formula M)

/-! ### When one formula is equivalent to a quantifier-free one -/

/-- The separation theorem for variables from any type `α`. -/
theorem qelm_separation_aux {α : Type w} (T : L.Theory) (φ : L.Formula α) :
    (∃ θ : L.Formula α, BoundedFormula.IsQF θ ∧ T ⊨ᵇ φ.iff θ) ↔
      ∀ (M N A : Type (max u v w)) [L.Structure M] [L.Structure N] [L.Structure A]
        [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (f : A ↪[L] M) (g : A ↪[L] N) (a : α → A),
        φ.Realize (f ∘ a) → φ.Realize (g ∘ a) := by
  constructor
  · rintro ⟨θ, hθ, h⟩ M N A _ _ _ _ _ _ _ f g a hφ
    rw [qelm_realize_iff h, cpct_qf_iff hθ] at hφ ⊢
    exact hφ
  · intro h
    by_contra hno
    let Γ : Set (L.Formula α) := {χ | BoundedFormula.IsQF χ ∧ T ⊨ᵇ φ.imp χ}
    obtain ⟨N, _, _, a, hNT, ha⟩ : ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N)
        (a : α → N), N ⊨ T ∧ ∀ ψ ∈ insert φ.not Γ, ψ.Realize a := by
      refine cpct_compactness.{u, v, w, max u v w} T _ fun Γ₀ hΓ₀ hfin => ?_
      have : Finite ↥(Γ₀ ∩ Γ) := (hfin.subset Set.inter_subset_left).to_subtype
      let θ : L.Formula α := Formula.iInf fun χ : ↥(Γ₀ ∩ Γ) => χ.1
      have hθ : BoundedFormula.IsQF θ := cpct_isQF_iInf fun χ => χ.2.2.1
      have h1 : ¬ T ⊨ᵇ φ.iff θ := fun h1 => hno ⟨θ, hθ, h1⟩
      rw [Theory.models_formula_iff] at h1
      push Not at h1
      obtain ⟨N, x, hx⟩ := h1
      have himp : φ.Realize x → θ.Realize x := fun hφ =>
        Formula.realize_iInf.2 fun χ =>
          Formula.realize_imp.1 (χ.2.2.2.realize_formula N (v := x)) hφ
      have hx' : ¬ φ.Realize x ∧ θ.Realize x := by
        rw [Formula.realize_iff] at hx
        tauto
      refine ⟨N, inferInstance, inferInstance, x, inferInstance, fun ψ hψ => ?_⟩
      rcases hΓ₀ hψ with rfl | hψΓ
      · exact Formula.realize_not.2 hx'.1
      · exact Formula.realize_iInf.1 hx'.2 ⟨ψ, hψ, hψΓ⟩
    have hnφ : ¬ φ.Realize a := Formula.realize_not.1 (ha _ (Set.mem_insert _ _))
    let Δ : Set (L.Formula α) := {χ | BoundedFormula.IsQF χ ∧ χ.Realize a}
    obtain ⟨M, _, _, b, hMT, hb⟩ : ∃ (M : Type (max u v w)) (_ : L.Structure M) (_ : Nonempty M)
        (b : α → M), M ⊨ T ∧ ∀ ψ ∈ insert φ Δ, ψ.Realize b := by
      refine cpct_compactness.{u, v, w, max u v w} T _ fun Γ₀ hΓ₀ hfin => ?_
      have : Finite ↥(Γ₀ ∩ Δ) := (hfin.subset Set.inter_subset_left).to_subtype
      let θ : L.Formula α := Formula.iInf fun χ : ↥(Γ₀ ∩ Δ) => χ.1
      have hθ : BoundedFormula.IsQF θ := cpct_isQF_iInf fun χ => χ.2.2.1
      have hθa : θ.Realize a := Formula.realize_iInf.2 fun χ => χ.2.2.2
      have h1 : ¬ T ⊨ᵇ φ.imp θ.not := fun h1 =>
        Formula.realize_not.1 (ha θ.not (Set.mem_insert_of_mem _ ⟨hθ.not, h1⟩)) hθa
      rw [Theory.models_formula_iff] at h1
      push Not at h1
      obtain ⟨M, x, hx⟩ := h1
      have hx' : φ.Realize x ∧ θ.Realize x := by
        rw [Formula.realize_imp, Formula.realize_not] at hx
        tauto
      refine ⟨M, inferInstance, inferInstance, x, inferInstance, fun ψ hψ => ?_⟩
      rcases hΓ₀ hψ with rfl | hψΔ
      · exact hx'.1
      · exact Formula.realize_iInf.1 hx'.2 ⟨ψ, hψ, hψΔ⟩
    let A : L.Substructure N := Substructure.closure L (Set.range a)
    have ht : ∀ x : A, ∃ t : L.Term α, t.realize a = (x : N) := fun x => by
      obtain ⟨t, ht⟩ := Substructure.mem_closure_iff_exists_term.1 x.2
      refine ⟨t.relabel fun p => p.2.choose, ?_⟩
      rw [Term.realize_relabel, ← ht]
      congr 1
      funext p
      exact p.2.choose_spec
    choose t ht using ht
    obtain ⟨f, hf⟩ := cpct_embedding_of_qf (M := A) (N := M) (j := fun x => (t x).realize b)
      fun χ hχ hid => by
        have h1 : BoundedFormula.Realize (χ.subst t) a default := by
          refine BoundedFormula.realize_subst.2 ?_
          have h2 : (fun x => (t x).realize a) = A.subtype ∘ (id : A → A) := funext ht
          rw [h2]
          exact (cpct_qf_iff hχ A.subtype id).2 hid
        exact BoundedFormula.realize_subst.1
          (hb (χ.subst t) (Set.mem_insert_of_mem _ ⟨qelm_isQF_subst hχ t, h1⟩))
    let a' : α → A := fun i => ⟨a i, Substructure.subset_closure ⟨i, rfl⟩⟩
    have hfa : f ∘ a' = b := by
      funext i
      have h1 : ((t (a' i)).equal (Term.var i)).Realize b :=
        hb _ (Set.mem_insert_of_mem _ ⟨(BoundedFormula.IsAtomic.equal _ _).isQF,
          Formula.realize_equal.2 (ht (a' i))⟩)
      have h2 := Formula.realize_equal.1 h1
      rw [Function.comp_apply, hf]
      exact h2
    refine hnφ (h M N A f A.subtype a' ?_)
    rw [hfa]
    exact hb φ (Set.mem_insert _ _)

/-- **Theorem (When one formula is equivalent to a quantifier-free one).** Let `T` be an
`L`-theory and `φ(x)` an `L`-formula, where `x` is a tuple of `n ≥ 0` variables. The following
are equivalent.

1. There is a quantifier-free formula `θ(x)` with `T ⊨ ∀ x (φ(x) ↔ θ(x))`.
2. Let `M` and `N` be models of `T` with a common substructure `A`, and let `a` be a tuple of
   length `n` in `A`. If `M ⊨ φ(a)`, then `N ⊨ φ(a)`.

In Lean: the common substructure is a structure `A`, possibly empty, with embeddings `f` into `M`
and `g` into `N`. -/
@[book "thm:qelm-separation"]
theorem qelm_separation (T : L.Theory) {n : ℕ} (φ : L.Formula (Fin n)) :
    (∃ θ : L.Formula (Fin n), BoundedFormula.IsQF θ ∧ T ⊨ᵇ φ.iff θ) ↔
      ∀ (M N A : Type (max u v)) [L.Structure M] [L.Structure N] [L.Structure A]
        [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (f : A ↪[L] M) (g : A ↪[L] N) (a : Fin n → A),
        φ.Realize (f ∘ a) → φ.Realize (g ∘ a) :=
  qelm_separation_aux.{u, v, 0} T φ

/-! ### Conjunctions of literals -/

/-- The conjunctions of literals. A literal is an atomic formula or the negation of one. The
empty conjunction is `⊤`. -/
inductive QelmIsLitConj {α : Type w} {n : ℕ} : L.BoundedFormula α n → Prop
  | top : QelmIsLitConj ⊤
  | atomic {φ : L.BoundedFormula α n} : φ.IsAtomic → QelmIsLitConj φ
  | not_atomic {φ : L.BoundedFormula α n} : φ.IsAtomic → QelmIsLitConj φ.not
  | inf {φ ψ : L.BoundedFormula α n} : QelmIsLitConj φ → QelmIsLitConj ψ → QelmIsLitConj (φ ⊓ ψ)

theorem QelmIsLitConj.isQF {α : Type w} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : QelmIsLitConj φ) : φ.IsQF := by
  induction h with
  | top => exact BoundedFormula.IsQF.top
  | atomic h => exact h.isQF
  | not_atomic h => exact h.isQF.not
  | inf _ _ h₁ h₂ => exact h₁.inf h₂

theorem QelmIsLitConj.relabel {α : Type w} {β : Type w'} {φ : L.Formula α}
    (h : QelmIsLitConj φ) (g : α → β) : QelmIsLitConj (Formula.relabel g φ) := by
  induction h with
  | top => exact QelmIsLitConj.top
  | atomic h => exact QelmIsLitConj.atomic (h.relabel _)
  | not_atomic h => exact QelmIsLitConj.not_atomic (h.relabel _)
  | inf _ _ h₁ h₂ => exact QelmIsLitConj.inf h₁ h₂

/-- For each quantifier-free formula and each point there is a conjunction of literals that is
true at the point and fixes the truth of the formula. -/
theorem qelm_litConj {α : Type w} {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF)
    {M : Type w'} [L.Structure M] (x : α → M) (y : Fin n → M) :
    ∃ χ : L.BoundedFormula α n, QelmIsLitConj χ ∧ χ.Realize x y ∧
      ∀ (N : Type w'') [L.Structure N] (x' : α → N) (y' : Fin n → N),
        χ.Realize x' y' → (φ.Realize x' y' ↔ φ.Realize x y) := by
  induction h with
  | falsum => exact ⟨⊤, .top, BoundedFormula.realize_top.2 trivial, fun N _ x' y' _ => Iff.rfl⟩
  | @of_isAtomic ψ h =>
    by_cases hψ : ψ.Realize x y
    · exact ⟨ψ, .atomic h, hψ, fun N _ x' y' h' => iff_of_true h' hψ⟩
    · exact ⟨ψ.not, .not_atomic h, BoundedFormula.realize_not.2 hψ, fun N _ x' y' h' =>
        iff_of_false (BoundedFormula.realize_not.1 h') hψ⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨χ₁, h₁, ht₁, hi₁⟩ := ih₁
    obtain ⟨χ₂, h₂, ht₂, hi₂⟩ := ih₂
    refine ⟨χ₁ ⊓ χ₂, .inf h₁ h₂, BoundedFormula.realize_inf.2 ⟨ht₁, ht₂⟩, fun N _ x' y' h' => ?_⟩
    have h'' := BoundedFormula.realize_inf.1 h'
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, hi₁ N x' y' h''.1,
      hi₂ N x' y' h''.2]

/-! ### The test -/

/-- Condition 3 of the test: a solution of a conjunction of literals in one model gives a solution
in an elementary extension of the other model. -/
def QelmTest (T : L.Theory) : Prop :=
  ∀ (n : ℕ) (χ : L.Formula (Fin n ⊕ Fin 1)), QelmIsLitConj χ →
    ∀ (M N A : Type (max u v)) [L.Structure M] [L.Structure N] [L.Structure A]
      [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (f : A ↪[L] M) (g : A ↪[L] N) (a : Fin n → A),
      (∃ d : M, χ.Realize (Sum.elim (f ∘ a) fun _ => d)) →
        ∃ (N' : Type (max u v)) (_ : L.Structure N') (e : N ↪ₑ[L] N') (d : N'),
          χ.Realize (Sum.elim (e ∘ g ∘ a) fun _ => d)

theorem qelm_exists_fin_one {M : Type w} {p : (Fin 1 → M) → Prop} :
    (∃ y, p y) ↔ ∃ d : M, p fun _ => d :=
  ⟨fun ⟨y, hy⟩ => ⟨y 0, by
    have h : (fun _ => y 0) = y := funext fun i => congrArg y (Subsingleton.elim _ _)
    rwa [h]⟩, fun ⟨d, hd⟩ => ⟨_, hd⟩⟩

/-- The step of the test: one existential quantifier in front of a quantifier-free formula. -/
theorem qelm_ex_step {T : L.Theory} (h : QelmTest T) {α : Type} [Finite α]
    {θ : L.Formula (α ⊕ Fin 1)} (hθ : BoundedFormula.IsQF θ) :
    ∃ θ' : L.Formula α, BoundedFormula.IsQF θ' ∧ T ⊨ᵇ (θ.iExs (Fin 1)).iff θ' := by
  rw [qelm_separation_aux.{u, v, 0}]
  intro M N A _ _ _ _ _ _ _ f g a hM
  rw [Formula.realize_iExs, qelm_exists_fin_one] at hM ⊢
  obtain ⟨d, hd⟩ := hM
  obtain ⟨χ, hχ, hχd, hχi⟩ := qelm_litConj.{u, v, 0, max u v, max u v} hθ
    (Sum.elim (f ∘ a) fun _ => d) default
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨N', _, i, d', hd'⟩ := h n (Formula.relabel (Sum.map e id) χ) (hχ.relabel _) M N A f g
    (a ∘ e.symm) ⟨d, by
      rw [Formula.realize_relabel, Sum.elim_comp_map]
      have h1 : (f ∘ a ∘ e.symm) ∘ e = f ∘ a := by
        funext x
        exact congrArg (fun y => f (a y)) (e.symm_apply_apply x)
      rw [h1]
      exact hχd⟩
  rw [Formula.realize_relabel, Sum.elim_comp_map] at hd'
  have h1 : (i ∘ g ∘ a ∘ e.symm) ∘ e = i ∘ g ∘ a := by
    funext x
    exact congrArg (fun y => i (g (a y))) (e.symm_apply_apply x)
  rw [h1] at hd'
  have h2 : θ.Realize (Sum.elim (i ∘ g ∘ a) fun _ => d') := by
    refine (hχi N' _ default ?_).2 hd
    exact hd'
  have h3 : (θ.iExs (Fin 1)).Realize (i ∘ g ∘ a) :=
    Formula.realize_iExs.2 (qelm_exists_fin_one.2 ⟨d', h2⟩)
  rw [ElementaryEmbedding.map_formula i (θ.iExs (Fin 1)) (g ∘ a), Formula.realize_iExs,
    qelm_exists_fin_one] at h3
  exact h3

/-- The induction of the test: each formula, also one with bound variables that are still open, is
equivalent modulo `T` to a quantifier-free one. -/
theorem qelm_bounded {T : L.Theory} (h : QelmTest T) {α : Type} [Finite α] {n : ℕ}
    (φ : L.BoundedFormula α n) :
    ∃ θ : L.BoundedFormula α n, θ.IsQF ∧ T ⊨ᵇ φ.iff θ := by
  induction φ with
  | falsum => exact ⟨⊥, BoundedFormula.isQF_bot, fun M x y => BoundedFormula.realize_iff.2 Iff.rfl⟩
  | equal t₁ t₂ =>
    exact ⟨_, (BoundedFormula.IsAtomic.equal t₁ t₂).isQF, fun M x y =>
      BoundedFormula.realize_iff.2 Iff.rfl⟩
  | rel R ts =>
    exact ⟨_, (BoundedFormula.IsAtomic.rel R ts).isQF, fun M x y =>
      BoundedFormula.realize_iff.2 Iff.rfl⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨θ₁, h₁, he₁⟩ := ih₁
    obtain ⟨θ₂, h₂, he₂⟩ := ih₂
    refine ⟨θ₁.imp θ₂, h₁.imp h₂, fun M x y => ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_imp, BoundedFormula.realize_imp,
      BoundedFormula.realize_iff.1 (he₁ M x y), BoundedFormula.realize_iff.1 (he₂ M x y)]
  | @all n φ ih =>
    obtain ⟨θ, hθ, he⟩ := ih
    let r : α ⊕ Fin (n + 1) → (α ⊕ Fin n) ⊕ Fin 1 :=
      Sum.elim (fun x => Sum.inl (Sum.inl x)) fun i =>
        Fin.lastCases (Sum.inr 0) (fun j => Sum.inl (Sum.inr j)) i
    obtain ⟨θ', hθ', he'⟩ := qelm_ex_step h (α := α ⊕ Fin n)
      (θ := Formula.relabel r θ.not.toFormula) (qelm_isQF_relabel (cpct_isQF_toFormula hθ.not) r)
    let ρ : L.BoundedFormula α n := BoundedFormula.relabel (n := n) (k := 0) id θ'
    have hρ : ∀ (M : Theory.ModelType.{u, v, max u v} T) (x : α → M) (y : Fin n → M),
        ρ.Realize x y ↔ θ'.Realize (Sum.elim x y) := fun M x y => by
      refine BoundedFormula.realize_relabel.trans ?_
      rw [Function.comp_id, Fin.castAdd_zero]
      exact iff_of_eq (congrArg (fun z => BoundedFormula.Realize θ' (Sum.elim x y) z)
        (Subsingleton.elim _ _))
    refine ⟨ρ.not, (BoundedFormula.IsQF.relabel hθ' id).not, fun M x y => ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_not, hρ, ← qelm_realize_iff he' M,
      Formula.realize_iExs, qelm_exists_fin_one, BoundedFormula.realize_all, not_exists]
    refine forall_congr' fun d => ?_
    rw [BoundedFormula.realize_iff.1 (he M x (Fin.snoc y d)), Formula.realize_relabel,
      BoundedFormula.realize_toFormula, BoundedFormula.realize_not, not_not]
    have h2 : (Sum.elim (Sum.elim x y) (fun _ => d) ∘ r) ∘ Sum.inr = Fin.snoc y d := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [r]
      · simp [r]
    rw [h2]
    exact Iff.rfl

theorem qelm_eliminates_of_test {T : L.Theory} (h : QelmTest T) : QelmEliminates T :=
  fun _ φ => qelm_bounded h φ

/-- A theory that eliminates quantifiers does so for free variables from each finite type. -/
theorem QelmEliminates.formula {T : L.Theory} (h : QelmEliminates T) {α : Type w} [Finite α]
    (φ : L.Formula α) : ∃ θ : L.Formula α, BoundedFormula.IsQF θ ∧ T ⊨ᵇ φ.iff θ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨θ, hθ, he⟩ := h n (φ.relabel e)
  refine ⟨θ.relabel e.symm, qelm_isQF_relabel hθ _, Theory.models_formula_iff.2 fun M x => ?_⟩
  have h1 := qelm_realize_iff he M (x ∘ e.symm)
  rw [Formula.realize_relabel, Function.comp_assoc, e.symm_comp_self, Function.comp_id] at h1
  rw [Formula.realize_iff, h1, Formula.realize_relabel]

/-- **Theorem (Test for quantifier elimination).** For an `L`-theory `T` the following are
equivalent.

1. `T` eliminates quantifiers.
2. Let `M` and `N` be models of `T` with a common substructure `A`. Let `φ(x, a)` be a conjunction
   of literals in one variable `x` with a tuple `a` of parameters in `A`. If `φ(x, a)` has a
   solution in `M`, then it has a solution in `N`.
3. The same as 2, but the solution is only required in some elementary extension of `N`.

In Lean: `Fin 1` is the type of the one variable `x`, and `Fin n` is the type of the variables for
the parameters. -/
@[book "thm:qelm-test"]
theorem qelm_test (T : L.Theory) :
    List.TFAE [QelmEliminates T,
      ∀ (n : ℕ) (χ : L.Formula (Fin n ⊕ Fin 1)), QelmIsLitConj χ →
        ∀ (M N A : Type (max u v)) [L.Structure M] [L.Structure N] [L.Structure A]
          [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (f : A ↪[L] M) (g : A ↪[L] N)
          (a : Fin n → A), (∃ d : M, χ.Realize (Sum.elim (f ∘ a) fun _ => d)) →
            ∃ d : N, χ.Realize (Sum.elim (g ∘ a) fun _ => d),
      ∀ (n : ℕ) (χ : L.Formula (Fin n ⊕ Fin 1)), QelmIsLitConj χ →
        ∀ (M N A : Type (max u v)) [L.Structure M] [L.Structure N] [L.Structure A]
          [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (f : A ↪[L] M) (g : A ↪[L] N)
          (a : Fin n → A), (∃ d : M, χ.Realize (Sum.elim (f ∘ a) fun _ => d)) →
            ∃ (N' : Type (max u v)) (_ : L.Structure N') (e : N ↪ₑ[L] N') (d : N'),
              χ.Realize (Sum.elim (e ∘ g ∘ a) fun _ => d)] := by
  tfae_have 1 → 2 := by
    intro h n χ _ M N A _ _ _ _ _ _ _ f g a hM
    have h1 := (qelm_separation T (χ.iExs (Fin 1))).1 (h n _) M N A f g a
    rw [Formula.realize_iExs, Formula.realize_iExs, qelm_exists_fin_one,
      qelm_exists_fin_one] at h1
    exact h1 hM
  tfae_have 2 → 3 := by
    intro h n χ hχ M N A _ _ _ _ _ _ _ f g a hM
    obtain ⟨d, hd⟩ := h n χ hχ M N A f g a hM
    exact ⟨N, inferInstance, ElementaryEmbedding.refl L N, d, hd⟩
  tfae_have 3 → 1 := fun h => qelm_eliminates_of_test h
  tfae_finish

/-! ### Submodels are elementary -/

/-- **Proposition (Submodels are elementary).** Let `T` eliminate quantifiers, and let `M` and `N`
be models of `T`.

1. If `A` is a substructure of `M` and of `N`, then `M ⊨ φ(a)` if and only if `N ⊨ φ(a)`, for each
   formula `φ(x)` and each tuple `a` in `A`.
2. If `M ⊆ N`, then `M ≼ N`.

In Lean: a substructure is a structure with an embedding. So part 2 says that each embedding of
`M` into `N` is elementary. -/
@[book "prop:qelm-elementary"]
theorem qelm_elementary {T : L.Theory} (h : QelmEliminates T) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] :
    (∀ (A : Type w'') [L.Structure A] (f : A ↪[L] M) (g : A ↪[L] N) (n : ℕ)
      (φ : L.Formula (Fin n)) (a : Fin n → A), φ.Realize (f ∘ a) ↔ φ.Realize (g ∘ a)) ∧
      ∀ i : M ↪[L] N, ∃ e : M ↪ₑ[L] N, ⇑e = i := by
  constructor
  · intro A _ f g n φ a
    obtain ⟨θ, hθ, he⟩ := h n φ
    rw [qelm_realize_iff he, qelm_realize_iff he, cpct_qf_iff hθ, cpct_qf_iff hθ]
  · intro i
    refine ⟨⟨i, fun n φ x => ?_⟩, rfl⟩
    obtain ⟨θ, hθ, he⟩ := h n φ
    rw [qelm_realize_iff he, qelm_realize_iff he, cpct_qf_iff hθ]

/-! ### Complete by one small structure -/

theorem qelm_complete_of_embeds {T : L.Theory} (h : QelmEliminates T) (hT : T.IsSatisfiable)
    (A : Type w) [L.Structure A]
    (hA : ∀ M : Theory.ModelType.{u, v, max u v} T, Nonempty (A ↪[L] M)) : T.IsComplete := by
  refine ⟨hT, fun σ => ?_⟩
  obtain ⟨θ, hθ, he⟩ := h.formula σ
  have key : ∀ M : Theory.ModelType.{u, v, max u v} T,
      M ⊨ σ ↔ θ.Realize (default : Empty → A) := fun M => by
    obtain ⟨f⟩ := hA M
    refine (qelm_realize_iff he M default).trans ?_
    rw [← cpct_qf_iff hθ f default]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  by_cases hθA : θ.Realize (default : Empty → A)
  · exact Or.inl (Theory.models_sentence_iff.2 fun M => (key M).2 hθA)
  · exact Or.inr (Theory.models_sentence_iff.2 fun M =>
      (Sentence.realize_not M).2 fun hM => hθA ((key M).1 hM))

/-- The empty structure of a language without constant symbols. -/
@[instance_reducible]
def qelmEmptyStructure (L : Language.{u, v}) [IsEmpty (L.Functions 0)] : L.Structure Empty where
  funMap {n} f x := match n, f, x with
    | 0, f, _ => isEmptyElim f
    | _ + 1, _, x => x 0
  RelMap _ _ := False

/-- **Proposition (Complete by one small structure).** Let `T` eliminate quantifiers and have a
model.

1. If some `L`-structure `A` can be embedded into each model of `T`, then `T` is complete.
2. If `L` has no constant symbols, then `T` is complete.

In Lean: a language can have predicates of `0` places, which the book does not have. Part 2 says
that `L` has no constant symbols and no such predicates. -/
@[book "prop:qelm-complete"]
theorem qelm_complete {T : L.Theory} (h : QelmEliminates T) (hT : T.IsSatisfiable) :
    (∀ (A : Type w) [L.Structure A],
      (∀ M : Theory.ModelType.{u, v, max u v} T, Nonempty (A ↪[L] M)) → T.IsComplete) ∧
      (IsEmpty (L.Functions 0) → IsEmpty (L.Relations 0) → T.IsComplete) := by
  refine ⟨fun A _ hA => qelm_complete_of_embeds h hT A hA, fun _ _ => ?_⟩
  let _ := qelmEmptyStructure L
  refine qelm_complete_of_embeds h hT Empty fun M => ⟨⟨⟨Empty.elim, fun x => x.elim⟩, ?_, ?_⟩⟩
  · intro n f x
    cases n with
    | zero => exact isEmptyElim f
    | succ n => exact (x 0).elim
  · intro n r x
    cases n with
    | zero => exact isEmptyElim r
    | succ n => exact (x 0).elim

end Math3.F8
