/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.ModelTheory.Satisfiability
import Math3.F8.Ch09Fraisse

/-!
# F8 Chapter 9: the axioms of the limit

This module has the definitions of Section 9.5 of the volume F8, for a finite language `L` of
relations and a class `K` of finite `L`-structures.

* `fraiPull L a` is the structure on the index set of a family `a` in a structure.
* `fraiOn K n` is the set of the structures on `Fin n` that belong to `K`.
* `fraiDiag S` is the conjunction of the atomic formulas that are true in `S` and of the negations
  of the others, and `fraiDistinct L n` says that `n` elements are different.
* `fraiTheory K` is the theory of the book, with the two kinds of axioms. `frai_theory_model` says
  what its models are, without formulas.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure CategoryTheory

universe u v w w'

variable {L : Language.{u, v}}

/-! ### Families of elements -/

section Pull

variable [L.IsRelational]

variable (L) in
/-- The structure on the index set `ι` of a family `a` of elements of `N`. A relation holds for
indices if it holds for the elements of the family. -/
@[instance_reducible]
def fraiPull {ι : Type*} {N : Type*} [L.Structure N] (a : ι → N) : L.Structure ι where
  funMap f := isEmptyElim f
  RelMap r x := RelMap r (a ∘ x)

variable {ι : Type*} {N : Type*} {N' : Type*} [L.Structure N] [L.Structure N']

/-- The structure of a family is `S` if the family has the relations of `S`. -/
theorem frai_pull_eq {a : ι → N} {S : L.Structure ι} : fraiPull L a = S ↔
    ∀ {m : ℕ} (r : L.Relations m) (x : Fin m → ι), RelMap r (a ∘ x) ↔ @RelMap L ι S m r x := by
  constructor
  · rintro rfl m r x
    exact Iff.rfl
  · intro h
    ext m
    · exact isEmptyElim (α := L.Functions m) ‹_›
    · rename_i r x
      exact h r x

/-- Two families have the same structure if they have the same relations. -/
theorem frai_pull_iff {a : ι → N} {b : ι → N'} : fraiPull L a = fraiPull L b ↔
    ∀ {m : ℕ} (r : L.Relations m) (x : Fin m → ι), RelMap r (a ∘ x) ↔ RelMap r (b ∘ x) :=
  frai_pull_eq (S := fraiPull L b)

/-- An embedding keeps the structure of a family. -/
theorem frai_pull_embedding (g : N ↪[L] N') (a : ι → N) : fraiPull L (g ∘ a) = fraiPull L a :=
  frai_pull_iff.2 fun r x => g.map_rel r (a ∘ x)

/-- A family without repetitions in `N` with the structure of `D` is an embedding of `D`. -/
def fraiEmbOf (e : ι ≃ N) (a : ι → N') (ha : Function.Injective a)
    (h : fraiPull L a = fraiPull L e) : N ↪[L] N' where
  toFun x := a (e.symm x)
  inj' := ha.comp e.symm.injective
  map_fun' f := isEmptyElim f
  map_rel' r x := by
    have h1 := frai_pull_iff.1 h r (e.symm ∘ x)
    have h2 : e ∘ (e.symm ∘ x) = x := funext fun i => e.apply_symm_apply (x i)
    rw [h2] at h1
    exact h1

/-- The value of the embedding at a member of the family. -/
theorem frai_embOf_apply (e : ι ≃ N) (a : ι → N') (ha : Function.Injective a)
    (h : fraiPull L a = fraiPull L e) (i : ι) : fraiEmbOf e a ha h (e i) = a i :=
  congrArg a (e.symm_apply_apply i)

/-- The structures on `Fin n` that belong to the class `K`: they come from a numbering of the
elements of a member of `K`. -/
def fraiOn (K : Set (Bundled.{w} L.Structure)) (n : ℕ) : Set (L.Structure (Fin n)) :=
  {S | ∃ D ∈ K, ∃ e : Fin n ≃ D, S = fraiPull L e}

end Pull

/-! ### Formulas for a finite structure -/

/-- The atomic formulas with variables in `ι` that are not equations: a relation symbol and its
variables. -/
abbrev FraiAtom (L : Language.{u, v}) (ι : Type*) :=
  Σ r : (Σ m, L.Relations m), (Fin r.1 → ι)

section Formulas

variable [Finite (Σ m, L.Relations m)] {ι : Type*} [Finite ι] {N : Type*} [L.Structure N]

/-- A finite language of relations has finitely many structures on a finite set. -/
instance frai_finite_structures [L.IsRelational] : Finite (L.Structure ι) := by
  refine Finite.of_injective
    (fun (S : L.Structure ι) (p : FraiAtom L ι) => @RelMap L ι S p.1.1 p.1.2 p.2) ?_
  intro S T h
  ext m
  · exact isEmptyElim (α := L.Functions m) ‹_›
  · rename_i r x
    exact iff_of_eq (congrFun h ⟨⟨m, r⟩, x⟩)

open Classical in
/-- The formula `δ⁻` of a finite structure: the atomic formulas that are true in it, and the
negations of the others. -/
noncomputable def fraiDiag (S : L.Structure ι) : L.Formula ι :=
  Formula.iInf fun p : FraiAtom L ι =>
    if @RelMap L ι S p.1.1 p.1.2 p.2 then p.1.2.formula fun i => Term.var (p.2 i)
    else (p.1.2.formula fun i => Term.var (p.2 i)).not

/-- A family satisfies `δ⁻` of `S` if its structure is `S`. -/
theorem frai_diag_realize [L.IsRelational] {S : L.Structure ι} {a : ι → N} :
    (fraiDiag S).Realize a ↔ fraiPull L a = S := by
  rw [fraiDiag, Formula.realize_iInf, frai_pull_eq]
  constructor
  · intro h m r x
    have h1 := h ⟨⟨m, r⟩, x⟩
    by_cases hS : @RelMap L ι S m r x
    · rw [ite_eq_left hS, Formula.realize_rel] at h1
      exact iff_of_true h1 hS
    · rw [ite_eq_right hS, Formula.realize_not, Formula.realize_rel] at h1
      exact iff_of_false h1 hS
  · rintro h ⟨⟨m, r⟩, x⟩
    by_cases hS : @RelMap L ι S m r x
    · rw [ite_eq_left hS, Formula.realize_rel]
      exact (h r x).2 hS
    · rw [ite_eq_right hS, Formula.realize_not, Formula.realize_rel]
      exact fun h1 => hS ((h r x).1 h1)

end Formulas

variable (L) in
/-- The formula that says that `n` elements are different: `x_i ≠ x_j` for `i < j`. -/
noncomputable def fraiDistinct (n : ℕ) : L.Formula (Fin n) :=
  Formula.iInf fun p : {p : Fin n × Fin n // p.1 < p.2} =>
    ((Term.var p.1.1).equal (Term.var p.1.2)).not

/-- A family satisfies the formula if it has no repetitions. -/
theorem frai_distinct_realize {N : Type*} [L.Structure N] {n : ℕ} {a : Fin n → N} :
    (fraiDistinct L n).Realize a ↔ Function.Injective a := by
  rw [fraiDistinct, Formula.realize_iInf]
  constructor
  · intro h i j hij
    have h1 : ∀ i j : Fin n, i < j → a i ≠ a j := fun i j hlt => by
      have h2 := h ⟨(i, j), hlt⟩
      rw [Formula.realize_not, Formula.realize_equal] at h2
      exact h2
    rcases lt_trichotomy i j with hlt | heq | hlt
    · exact absurd hij (h1 i j hlt)
    · exact heq
    · exact absurd hij.symm (h1 j i hlt)
  · rintro h ⟨⟨i, j⟩, hlt⟩
    rw [Formula.realize_not, Formula.realize_equal]
    exact fun h1 => hlt.ne (h h1)

/-! ### The axioms -/

section Axioms

variable [L.IsRelational] [Finite (Σ m, L.Relations m)]

/-- The axiom of the first kind: `n` different elements satisfy `δ⁻` of a member of `K` on
`Fin n`. -/
noncomputable def fraiAxiomAge (K : Set (Bundled.{w} L.Structure)) (n : ℕ) : L.Sentence :=
  Formula.iAlls (Fin n)
    (((fraiDistinct L n).imp (Formula.iSup fun S : fraiOn K n => fraiDiag S.1)).relabel Sum.inr)

/-- The extension axiom for `A` on `Fin n` and `B` on `Fin (n + 1)`: elements that satisfy `δ` of
`A` have a further element with which they satisfy `δ` of `B`. -/
noncomputable def fraiAxiomExt {n : ℕ} (A : L.Structure (Fin n)) (B : L.Structure (Fin (n + 1))) :
    L.Sentence :=
  Formula.iAlls (Fin n) (((fraiDistinct L n ⊓ fraiDiag A).relabel Sum.inr).imp
    (Formula.iExs (Fin 1) ((fraiDistinct L (n + 1) ⊓ fraiDiag B).relabel
      (Fin.lastCases (Sum.inr 0) fun j => Sum.inl (Sum.inr j)))))

/-- The theory `T_K` of the book: the axioms of the first kind for `n ≥ 1`, and the extension axioms
for `A ⊆ B` in `K` on `Fin n` and `Fin (n + 1)` with `n ≥ 1`. -/
def fraiTheory (K : Set (Bundled.{w} L.Structure)) : L.Theory :=
  {σ | ∃ n, 1 ≤ n ∧ σ = fraiAxiomAge K n} ∪
  {σ | ∃ n, 1 ≤ n ∧ ∃ A ∈ fraiOn K n, ∃ B ∈ fraiOn K (n + 1),
    @fraiPull L _ (Fin n) (Fin (n + 1)) B Fin.castSucc = A ∧ σ = fraiAxiomExt A B}

variable {N : Type w'} [L.Structure N]

/-- The meaning of the axiom of the first kind. -/
theorem frai_axiomAge_realize {K : Set (Bundled.{w} L.Structure)} {n : ℕ} :
    N ⊨ fraiAxiomAge K n ↔
      ∀ a : Fin n → N, Function.Injective a → fraiPull L a ∈ fraiOn K n := by
  refine Formula.realize_iAlls.trans (forall_congr' fun a => ?_)
  refine Formula.realize_relabel.trans (Formula.realize_imp.trans
    (imp_congr frai_distinct_realize (Formula.realize_iSup.trans ?_)))
  constructor
  · rintro ⟨S, hS⟩
    have h1 := frai_diag_realize.1 hS
    have h2 := S.2
    rw [← h1] at h2
    exact h2
  · exact fun h => ⟨⟨_, h⟩, frai_diag_realize.2 rfl⟩

/-- The meaning of the extension axiom. -/
theorem frai_axiomExt_realize {n : ℕ} {A : L.Structure (Fin n)} {B : L.Structure (Fin (n + 1))} :
    N ⊨ fraiAxiomExt A B ↔ ∀ a : Fin n → N, Function.Injective a → fraiPull L a = A →
      ∃ y : N, Function.Injective (Fin.snoc a y : Fin (n + 1) → N) ∧
        fraiPull L (Fin.snoc a y : Fin (n + 1) → N) = B := by
  refine Formula.realize_iAlls.trans (forall_congr' fun a => ?_)
  refine Formula.realize_imp.trans ((imp_congr (Formula.realize_relabel.trans
    (Formula.realize_inf.trans (and_congr frai_distinct_realize frai_diag_realize))) ?_).trans
    and_imp)
  refine Formula.realize_iExs.trans ?_
  have key : ∀ i : Fin 1 → N,
      (Sum.elim (fun x => Sum.elim (default : Empty → N) a x) i) ∘
        (Fin.lastCases (Sum.inr 0) fun j => Sum.inl (Sum.inr j) :
          Fin (n + 1) → (Empty ⊕ Fin n) ⊕ Fin 1) = Fin.snoc a (i 0) := by
    intro i
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simp
  have h1 : ∀ i : Fin 1 → N, ((fraiDistinct L (n + 1) ⊓ fraiDiag B).relabel
      (Fin.lastCases (Sum.inr 0) fun j => Sum.inl (Sum.inr j) :
        Fin (n + 1) → (Empty ⊕ Fin n) ⊕ Fin 1)).Realize
      (Sum.elim (fun x => Sum.elim (default : Empty → N) a x) i) ↔
      Function.Injective (Fin.snoc a (i 0) : Fin (n + 1) → N) ∧
        fraiPull L (Fin.snoc a (i 0) : Fin (n + 1) → N) = B := by
    intro i
    rw [Formula.realize_relabel, key, Formula.realize_inf, frai_distinct_realize,
      frai_diag_realize]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i 0, (h1 i).1 hi⟩
  · rintro ⟨y, hy⟩
    exact ⟨fun _ => y, (h1 fun _ => y).2 hy⟩

omit [Finite (Σ m, L.Relations m)] in
/-- The two properties of the models of `T_K`, without formulas. -/
structure FraiModel (K : Set (Bundled.{w} L.Structure)) (N : Type w') [L.Structure N] : Prop where
  /-- Finitely many different elements have the structure of a member of `K`. -/
  age : ∀ n, 1 ≤ n → ∀ a : Fin n → N, Function.Injective a → fraiPull L a ∈ fraiOn K n
  /-- The extension property for one new element. -/
  ext : ∀ n, 1 ≤ n → ∀ a : Fin n → N, Function.Injective a → ∀ B ∈ fraiOn K (n + 1),
    @fraiPull L _ (Fin n) (Fin (n + 1)) B Fin.castSucc = fraiPull L a →
      ∃ y : N, Function.Injective (Fin.snoc a y : Fin (n + 1) → N) ∧
        fraiPull L (Fin.snoc a y : Fin (n + 1) → N) = B

/-- The models of the theory `T_K`. -/
theorem frai_theory_model {K : Set (Bundled.{w} L.Structure)} :
    N ⊨ fraiTheory K ↔ FraiModel K N := by
  rw [Theory.model_iff]
  constructor
  · intro h
    have h1 : ∀ n, 1 ≤ n → ∀ a : Fin n → N, Function.Injective a → fraiPull L a ∈ fraiOn K n :=
      fun n hn => frai_axiomAge_realize.1 (h _ (Or.inl ⟨n, hn, rfl⟩))
    exact ⟨h1, fun n hn a ha B hB hBa => frai_axiomExt_realize.1
      (h _ (Or.inr ⟨n, hn, _, h1 n hn a ha, B, hB, hBa, rfl⟩)) a ha rfl⟩
  · rintro h σ (⟨n, hn, rfl⟩ | ⟨n, hn, A, _, B, hB, hBA, rfl⟩)
    · exact frai_axiomAge_realize.2 (h.age n hn)
    · exact frai_axiomExt_realize.2 fun a ha haA => h.ext n hn a ha B hB (hBA.trans haA.symm)

end Axioms

end Math3.F8
