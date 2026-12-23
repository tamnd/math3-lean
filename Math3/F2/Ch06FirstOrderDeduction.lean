/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F2.Ch05FirstOrder
import Math3.Core

/-!
# F2 Chapter 6: first-order deduction

This module states and proves the results of Chapter 6 of the volume F2.

* The quantifier `∀ x` and `∃ x` on a named variable `x`, and the instance `φ[t/x]`.
* The rules for the quantifiers and for equality, the eigenvariable condition, and first-order
  derivability as an inductive relation `FolDerivable Γ φ`.
* Symmetry, transitivity and congruence of equality, the negation and the exchange of
  quantifiers, the drinker formula and the uniqueness of the identity of a group.
* Soundness, countermodels, consistent theories, closure under `∀` and the deduction theorem.

The formulas are Mathlib's `L.Formula α`, with free variables in `α`. Mathlib writes the bound
variables as de Bruijn indices, so `∀ x φ` binds the free variable `x` of `φ` by relabelling it
to the bound variable `0`. Substitution never captures a variable, and the condition
"substitutable" of the book always holds.

A derivation is a proof of the relation `FolDerivable Γ φ`, whose first argument is a set that
contains the formulas of the open assumptions. A rule with an eigenvariable condition takes the
condition on a set `Δ ⊆ Γ` that contains the open assumptions of its premise.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F2

open FirstOrder FirstOrder.Language

universe u v w w'

variable {L : Language.{u, v}} {α : Type w} [DecidableEq α]

/-! ### Quantifiers on named variables -/

/-- The map that turns the variable `x` into the bound variable `0` and keeps the other
variables. -/
def bindVar (x y : α) : α ⊕ Fin 1 :=
  if y = x then Sum.inr 0 else Sum.inl y

/-- The formula `∀ x φ`. -/
def folAll (x : α) (φ : L.Formula α) : L.Formula α :=
  BoundedFormula.all (n := 0) (BoundedFormula.relabel (bindVar x) φ)

/-- The formula `∃ x φ`. -/
def folEx (x : α) (φ : L.Formula α) : L.Formula α :=
  BoundedFormula.ex (n := 0) (BoundedFormula.relabel (bindVar x) φ)

/-- The instance `φ[t/x]`: the formula `φ` with the term `t` in place of the variable `x`. -/
def folInst (φ : L.Formula α) (x : α) (t : L.Term α) : L.Formula α :=
  φ.subst (Function.update Term.var x t)

theorem bindVar_comp {M : Type w'} (s : α → M) (x : α) (a : M) :
    Sum.elim s (Fin.snoc (default : Fin 0 → M) a ∘ Fin.castAdd 0) ∘ bindVar x =
      Function.update s x a := by
  have h1 : ∀ i : Fin 1, Fin.snoc (α := fun _ => M) (default : Fin 0 → M) a i = a := by
    intro i
    rw [Subsingleton.elim i (Fin.last 0)]
    exact Fin.snoc_last (α := fun _ => M) _ _
  funext y
  by_cases hy : y = x
  · subst hy
    simp [bindVar, h1]
  · simp [bindVar, hy]

theorem realize_folAll {M : Type w'} [L.Structure M] (x : α) (φ : L.Formula α) (s : α → M) :
    (folAll x φ).Realize s ↔ ∀ a : M, φ.Realize (Function.update s x a) := by
  unfold folAll Formula.Realize
  rw [BoundedFormula.realize_all]
  refine forall_congr' fun a => ?_
  rw [BoundedFormula.realize_relabel, bindVar_comp]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

theorem realize_folEx {M : Type w'} [L.Structure M] (x : α) (φ : L.Formula α) (s : α → M) :
    (folEx x φ).Realize s ↔ ∃ a : M, φ.Realize (Function.update s x a) := by
  unfold folEx Formula.Realize
  rw [BoundedFormula.realize_ex]
  refine exists_congr fun a => ?_
  rw [BoundedFormula.realize_relabel, bindVar_comp]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-! ### Syntax: substitution and free variables -/

theorem term_subst_var {β : Type*} (t : L.Term β) : t.subst Term.var = t := by
  induction t with
  | var => rfl
  | func f ts ih => simp only [Term.subst, ih]

omit [DecidableEq α] in
theorem subst_var_formula {n : ℕ} (φ : L.BoundedFormula α n) : φ.subst Term.var = φ := by
  have key : ∀ {k : ℕ} (t : L.Term (α ⊕ Fin k)),
      t.subst (Sum.elim (Term.relabel Sum.inl ∘ (Term.var : α → L.Term α))
        (Term.var ∘ Sum.inr)) = t := by
    intro k t
    induction t with
    | var z => rcases z with a | i <;> rfl
    | func f ts ih => simp only [Term.subst, ih]
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => exact congrArg₂ BoundedFormula.equal (key t₁) (key t₂)
  | rel R ts => exact congrArg (BoundedFormula.rel R) (funext fun i => key (ts i))
  | imp f₁ f₂ ih₁ ih₂ => exact congrArg₂ BoundedFormula.imp ih₁ ih₂
  | all f ih => exact congrArg BoundedFormula.all ih

theorem folInst_var (φ : L.Formula α) (x : α) : folInst φ x (Term.var x) = φ := by
  unfold folInst
  rw [Function.update_eq_self]
  exact subst_var_formula φ

omit [DecidableEq α] in
theorem relabel_inl_subst {n : ℕ} {β : Type*} (t : L.Term α) (f : α → L.Term β) :
    (t.relabel (Sum.inl : α → α ⊕ Fin n)).subst
        (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr)) =
      (t.subst f).relabel Sum.inl := by
  induction t with
  | var a => rfl
  | func g ts ih => simp only [Term.relabel, Term.subst, ih]

omit [DecidableEq α] in
theorem subst_equal {β : Type*} (t₁ t₂ : L.Term α) (f : α → L.Term β) :
    (t₁.equal t₂).subst f = (t₁.subst f).equal (t₂.subst f) :=
  congrArg₂ BoundedFormula.equal (relabel_inl_subst t₁ f) (relabel_inl_subst t₂ f)

omit [DecidableEq α] in
theorem subst_rel {β : Type*} {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term α)
    (f : α → L.Term β) : (R.formula ts).subst f = R.formula fun i => (ts i).subst f :=
  congrArg (BoundedFormula.rel R) (funext fun i => relabel_inl_subst (ts i) f)

theorem folInst_equal (t₁ t₂ : L.Term α) (x : α) (t : L.Term α) :
    folInst (t₁.equal t₂) x t =
      (t₁.subst (Function.update Term.var x t)).equal (t₂.subst (Function.update Term.var x t)) :=
  subst_equal t₁ t₂ _

theorem folInst_imp (φ ψ : L.Formula α) (x : α) (t : L.Term α) :
    folInst (φ.imp ψ) x t = (folInst φ x t).imp (folInst ψ x t) := rfl

theorem folInst_not (φ : L.Formula α) (x : α) (t : L.Term α) :
    folInst φ.not x t = (folInst φ x t).not := rfl

theorem folInst_inf (φ ψ : L.Formula α) (x : α) (t : L.Term α) :
    folInst (φ ⊓ ψ) x t = folInst φ x t ⊓ folInst ψ x t := rfl

/-- A term in which `z` does not occur does not change when a term is put in place of `z`. -/
theorem term_subst_fresh {z : α} {t : L.Term α} (h : z ∉ t.varFinset) (s : L.Term α) :
    t.subst (Function.update Term.var z s) = t := by
  induction t with
  | var a =>
    have ha : a ≠ z := fun e => h (by simp [e])
    simp [Function.update_of_ne ha]
  | func f ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    refine ih i fun hi => h ?_
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, hi⟩

theorem varFinsetLeft_relabel_inl {β : Type*} [DecidableEq β] {n : ℕ} (t : L.Term β) :
    (t.relabel (Sum.inl : β → β ⊕ Fin n)).varFinsetLeft = t.varFinset := by
  induction t with
  | var a => rfl
  | func f ts ih => simp only [Term.relabel, Term.varFinsetLeft, Term.varFinset, ih]

theorem varFinsetLeft_relabel_map {β γ : Type*} (g : β → γ) (t : L.Term (α ⊕ β)) :
    (t.relabel (Sum.map id g)).varFinsetLeft = t.varFinsetLeft := by
  induction t with
  | var z => rcases z with a | b <;> rfl
  | func f ts ih => simp only [Term.relabel, Term.varFinsetLeft, ih]

theorem fv_bot {n : ℕ} : (⊥ : L.BoundedFormula α n).freeVarFinset = ∅ := rfl

theorem fv_imp {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    (φ.imp ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl

theorem fv_not {n : ℕ} (φ : L.BoundedFormula α n) :
    φ.not.freeVarFinset = φ.freeVarFinset :=
  Finset.union_empty _

theorem fv_inf (φ ψ : L.Formula α) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change ((φ.imp ψ.not).not).freeVarFinset = _
  rw [fv_not, fv_imp, fv_not]

theorem fv_sup (φ ψ : L.Formula α) :
    (φ ⊔ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change (φ.not.imp ψ).freeVarFinset = _
  rw [fv_imp, fv_not]

theorem fv_equal (t₁ t₂ : L.Term α) :
    (t₁.equal t₂).freeVarFinset = t₁.varFinset ∪ t₂.varFinset := by
  change (t₁.relabel (Sum.inl : α → α ⊕ Fin 0)).varFinsetLeft ∪
    (t₂.relabel (Sum.inl : α → α ⊕ Fin 0)).varFinsetLeft = _
  rw [varFinsetLeft_relabel_inl, varFinsetLeft_relabel_inl]

theorem fv_formula {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term α) :
    (R.formula ts).freeVarFinset = Finset.univ.biUnion fun i => (ts i).varFinset := by
  change (Finset.univ.biUnion fun i =>
    ((ts i).relabel (Sum.inl : α → α ⊕ Fin 0)).varFinsetLeft) = _
  simp only [varFinsetLeft_relabel_inl]

theorem mem_varFinsetLeft_relabel {β γ δ : Type*} [DecidableEq β] (h : β ⊕ γ → α ⊕ δ)
    (hr : ∀ c, ∃ d, h (Sum.inr c) = Sum.inr d) (t : L.Term (β ⊕ γ)) {y : α}
    (hy : y ∈ (t.relabel h).varFinsetLeft) : ∃ b ∈ t.varFinsetLeft, h (Sum.inl b) = Sum.inl y := by
  induction t with
  | var z =>
    rcases z with b | c
    · refine ⟨b, by simp, ?_⟩
      rcases hb : h (Sum.inl b) with a | d
      · simp only [Term.relabel, hb, Term.varFinsetLeft, Finset.mem_singleton] at hy
        rw [hy]
      · simp [hb] at hy
    · obtain ⟨d, hd⟩ := hr c
      simp [hd] at hy
  | func f ts ih =>
    simp only [Term.relabel, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hy
    obtain ⟨i, hi⟩ := hy
    obtain ⟨b, hb, e⟩ := ih i hi
    refine ⟨b, ?_, e⟩
    simp only [Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, hb⟩

omit [DecidableEq α] in
theorem relabelAux_inr {β : Type*} {m k : ℕ} (g : β → α ⊕ Fin m) (c : Fin k) :
    ∃ d, BoundedFormula.relabelAux g k (Sum.inr c) = Sum.inr d :=
  ⟨_, rfl⟩

omit [DecidableEq α] in
theorem relabelAux_inl {β : Type*} {m k : ℕ} (g : β → α ⊕ Fin m) (b : β) (y : α)
    (h : BoundedFormula.relabelAux g k (Sum.inl b) = Sum.inl y) : g b = Sum.inl y := by
  rcases hb : g b with a | i
  · simpa [BoundedFormula.relabelAux, hb] using h
  · simp [BoundedFormula.relabelAux, hb] at h

theorem mem_freeVarFinset_relabel {β : Type*} [DecidableEq β] {m : ℕ} (g : β → α ⊕ Fin m)
    {k : ℕ} (φ : L.BoundedFormula β k) {y : α} (h : y ∈ (φ.relabel g).freeVarFinset) :
    ∃ b ∈ φ.freeVarFinset, g b = Sum.inl y := by
  induction φ with
  | falsum => exact absurd h (by simp [BoundedFormula.relabel, BoundedFormula.mapTermRel])
  | equal t₁ t₂ =>
    have h' : y ∈ (t₁.relabel (BoundedFormula.relabelAux g _)).varFinsetLeft ∪
        (t₂.relabel (BoundedFormula.relabelAux g _)).varFinsetLeft := h
    rcases Finset.mem_union.1 h' with h₁ | h₁
    · obtain ⟨b, hb, e⟩ := mem_varFinsetLeft_relabel _ (relabelAux_inr g) t₁ h₁
      exact ⟨b, Finset.mem_union_left _ hb, relabelAux_inl g b y e⟩
    · obtain ⟨b, hb, e⟩ := mem_varFinsetLeft_relabel _ (relabelAux_inr g) t₂ h₁
      exact ⟨b, Finset.mem_union_right _ hb, relabelAux_inl g b y e⟩
  | rel R ts =>
    have h' : y ∈ Finset.univ.biUnion fun i =>
        ((ts i).relabel (BoundedFormula.relabelAux g _)).varFinsetLeft := h
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h'
    obtain ⟨b, hb, e⟩ := mem_varFinsetLeft_relabel _ (relabelAux_inr g) (ts i) hi
    exact ⟨b, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hb⟩, relabelAux_inl g b y e⟩
  | imp f₁ f₂ ih₁ ih₂ =>
    have h' : y ∈ (f₁.relabel g).freeVarFinset ∪ (f₂.relabel g).freeVarFinset := h
    rcases Finset.mem_union.1 h' with h₁ | h₁
    · obtain ⟨b, hb, e⟩ := ih₁ h₁
      exact ⟨b, Finset.mem_union_left _ hb, e⟩
    · obtain ⟨b, hb, e⟩ := ih₂ h₁
      exact ⟨b, Finset.mem_union_right _ hb, e⟩
  | all f ih =>
    rw [BoundedFormula.relabel_all] at h
    exact ih h

theorem mem_freeVarFinset_folAll {x y : α} {φ : L.Formula α}
    (h : y ∈ (folAll x φ).freeVarFinset) : y ∈ φ.freeVarFinset ∧ y ≠ x := by
  obtain ⟨b, hb, e⟩ := mem_freeVarFinset_relabel (bindVar x) φ
    (h : y ∈ (BoundedFormula.relabel (bindVar x) φ).freeVarFinset)
  by_cases hbx : b = x
  · simp [bindVar, hbx] at e
  · simp only [bindVar, hbx, ↓reduceIte, Sum.inl.injEq] at e
    subst e
    exact ⟨hb, hbx⟩

theorem freeVarFinset_folEx (x : α) (φ : L.Formula α) :
    (folEx x φ).freeVarFinset = (folAll x φ).freeVarFinset := by
  unfold folEx BoundedFormula.ex
  rw [fv_not]
  exact fv_not _

theorem mem_freeVarFinset_folEx {x y : α} {φ : L.Formula α}
    (h : y ∈ (folEx x φ).freeVarFinset) : y ∈ φ.freeVarFinset ∧ y ≠ x := by
  rw [freeVarFinset_folEx] at h
  exact mem_freeVarFinset_folAll h

theorem notMem_fv_folAll (x : α) (φ : L.Formula α) : x ∉ (folAll x φ).freeVarFinset :=
  fun h => (mem_freeVarFinset_folAll h).2 rfl

theorem notMem_fv_folEx (x : α) (φ : L.Formula α) : x ∉ (folEx x φ).freeVarFinset :=
  fun h => (mem_freeVarFinset_folEx h).2 rfl

/-! ### The rules and derivability -/

/-- **Definition (Eigenvariable condition).** In a step of `∀I` from `φ` to `∀ x φ`, the
variable `x` is the eigenvariable of the step. The eigenvariable condition of the step says
that `x` is not free in any open assumption of the derivation of `φ`. The rule `∃E` has a
condition of the same kind.

In Lean: `FolEigen x Δ` says that `x` is free in no formula of the set `Δ`. -/
@[book "def:fnd-eigenvariable"]
def FolEigen (x : α) (Δ : Set (L.Formula α)) : Prop :=
  ∀ ψ ∈ Δ, x ∉ ψ.freeVarFinset

/-- **Definition (Rules for the universal quantifier).** The rule `∀E` infers `φ[t/x]` from
`∀ x φ`, for each term `t` substitutable for `x` in `φ`. The rule `∀I` infers `∀ x φ` from
`φ`, if `x` is not free in any open assumption of the derivation of the premise `φ`.

In Lean: `FolForallRules D` says that the relation `D Γ φ` is closed under the two rules. In
`∀I` the set `Δ ⊆ Γ` holds the open assumptions of the derivation of the premise. -/
@[book "def:fnd-forall-rules"]
def FolForallRules (D : Set (L.Formula α) → L.Formula α → Prop) : Prop :=
  (∀ Γ x φ (t : L.Term α), D Γ (folAll x φ) → D Γ (folInst φ x t)) ∧
    ∀ Γ Δ x φ, D Δ φ → FolEigen x Δ → Δ ⊆ Γ → D Γ (folAll x φ)

/-- **Definition (Rules for the existential quantifier).** The rule `∃I` infers `∃ x φ` from
`φ[t/x]`. The rule `∃E` has the premises `∃ x φ` and `ψ` and the conclusion `ψ`; it discharges
the assumptions `φ` of the derivation of the second premise. Its eigenvariable condition says
that `x` is not free in `ψ` and not free in any other open assumption of the derivation of `ψ`.

In Lean: `FolExistsRules D` says that `D` is closed under the two rules. In `∃E` the set
`Δ ⊆ Γ` holds the other open assumptions of the derivation of `ψ`. -/
@[book "def:fnd-exists-rules"]
def FolExistsRules (D : Set (L.Formula α) → L.Formula α → Prop) : Prop :=
  (∀ Γ x φ (t : L.Term α), D Γ (folInst φ x t) → D Γ (folEx x φ)) ∧
    ∀ Γ Δ x φ ψ, D Γ (folEx x φ) → D (insert φ Δ) ψ → FolEigen x Δ →
      x ∉ ψ.freeVarFinset → Δ ⊆ Γ → D Γ ψ

/-- **Definition (Rules for equality).** The rule `=I` has no premises and the conclusion
`t = t`. The rule `=E` infers `φ[u/x]` from `t = u` and `φ[t/x]`.

In Lean: `FolEqualityRules D` says that `D` is closed under the two rules. -/
@[book "def:fnd-equality-rules"]
def FolEqualityRules (D : Set (L.Formula α) → L.Formula α → Prop) : Prop :=
  (∀ Γ (t : L.Term α), D Γ (t.equal t)) ∧
    ∀ Γ x (φ : L.Formula α) (t u : L.Term α), D Γ (t.equal u) → D Γ (folInst φ x t) →
      D Γ (folInst φ x u)

/-- **Definition (First-order derivation).** A first-order derivation is a derivation whose
formulas are formulas of `L` and whose steps are instances of the propositional rules, of the
rules for the quantifiers or of the rules for equality, with their conditions. For a set `Γ`
of formulas, `Γ ⊢ φ` means that a first-order derivation has the conclusion `φ` and all its
open assumptions in `Γ`.

In Lean: the relation is generated by the rules. Negation is `φ → ⊥`, and `∧` and `∨` are
Mathlib's `⊓` and `⊔` on formulas. -/
@[book "def:fnd-derivable"]
inductive FolDerivable : Set (L.Formula α) → L.Formula α → Prop
  | assum {Γ φ} : φ ∈ Γ → FolDerivable Γ φ
  | andI {Γ φ ψ} : FolDerivable Γ φ → FolDerivable Γ ψ → FolDerivable Γ (φ ⊓ ψ)
  | andE1 {Γ φ ψ} : FolDerivable Γ (φ ⊓ ψ) → FolDerivable Γ φ
  | andE2 {Γ φ ψ} : FolDerivable Γ (φ ⊓ ψ) → FolDerivable Γ ψ
  | impI {Γ φ ψ} : FolDerivable (insert φ Γ) ψ → FolDerivable Γ (φ.imp ψ)
  | impE {Γ φ ψ} : FolDerivable Γ (φ.imp ψ) → FolDerivable Γ φ → FolDerivable Γ ψ
  | orI1 {Γ φ ψ} : FolDerivable Γ φ → FolDerivable Γ (φ ⊔ ψ)
  | orI2 {Γ φ ψ} : FolDerivable Γ ψ → FolDerivable Γ (φ ⊔ ψ)
  | orE {Γ φ ψ χ} : FolDerivable Γ (φ ⊔ ψ) → FolDerivable (insert φ Γ) χ →
      FolDerivable (insert ψ Γ) χ → FolDerivable Γ χ
  | botE {Γ φ} : FolDerivable Γ ⊥ → FolDerivable Γ φ
  | raa {Γ φ} : FolDerivable (insert φ.not Γ) ⊥ → FolDerivable Γ φ
  | allE {Γ x φ} (t : L.Term α) : FolDerivable Γ (folAll x φ) → FolDerivable Γ (folInst φ x t)
  | allI {Γ Δ x φ} : FolDerivable Δ φ → FolEigen x Δ → Δ ⊆ Γ → FolDerivable Γ (folAll x φ)
  | exI {Γ x φ} (t : L.Term α) : FolDerivable Γ (folInst φ x t) → FolDerivable Γ (folEx x φ)
  | exE {Γ Δ x φ ψ} : FolDerivable Γ (folEx x φ) → FolDerivable (insert φ Δ) ψ →
      FolEigen x Δ → x ∉ ψ.freeVarFinset → Δ ⊆ Γ → FolDerivable Γ ψ
  | eqI {Γ} (t : L.Term α) : FolDerivable Γ (t.equal t)
  | eqE {Γ x φ t u} : FolDerivable Γ (t.equal u) → FolDerivable Γ (folInst φ x t) →
      FolDerivable Γ (folInst φ x u)

theorem folDerivable_rules :
    FolForallRules (L := L) (α := α) FolDerivable ∧ FolExistsRules (L := L) (α := α) FolDerivable ∧
      FolEqualityRules (L := L) (α := α) FolDerivable :=
  ⟨⟨fun _ _ _ t h => .allE t h, fun _ _ _ _ h₁ h₂ h₃ => .allI h₁ h₂ h₃⟩,
    ⟨fun _ _ _ t h => .exI t h, fun _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ => .exE h₁ h₂ h₃ h₄ h₅⟩,
    ⟨fun _ t => .eqI t, fun _ _ _ _ _ h₁ h₂ => .eqE h₁ h₂⟩⟩

namespace FolDerivable

theorem mono {Γ Γ' : Set (L.Formula α)} {φ : L.Formula α} (h : FolDerivable Γ φ)
    (hΓ : Γ ⊆ Γ') : FolDerivable Γ' φ := by
  induction h generalizing Γ' with
  | assum hφ => exact .assum (hΓ hφ)
  | andI _ _ ih1 ih2 => exact .andI (ih1 hΓ) (ih2 hΓ)
  | andE1 _ ih => exact .andE1 (ih hΓ)
  | andE2 _ ih => exact .andE2 (ih hΓ)
  | impI _ ih => exact .impI (ih (Set.insert_subset_insert hΓ))
  | impE _ _ ih1 ih2 => exact .impE (ih1 hΓ) (ih2 hΓ)
  | orI1 _ ih => exact .orI1 (ih hΓ)
  | orI2 _ ih => exact .orI2 (ih hΓ)
  | orE _ _ _ ih1 ih2 ih3 =>
    exact .orE (ih1 hΓ) (ih2 (Set.insert_subset_insert hΓ)) (ih3 (Set.insert_subset_insert hΓ))
  | botE _ ih => exact .botE (ih hΓ)
  | raa _ ih => exact .raa (ih (Set.insert_subset_insert hΓ))
  | allE t _ ih => exact .allE t (ih hΓ)
  | allI hd he hs _ => exact .allI hd he (hs.trans hΓ)
  | exI t _ ih => exact .exI t (ih hΓ)
  | exE _ h2 he hx hs ih1 _ => exact .exE (ih1 hΓ) h2 he hx (hs.trans hΓ)
  | eqI t => exact .eqI t
  | eqE _ _ ih1 ih2 => exact .eqE (ih1 hΓ) (ih2 hΓ)

theorem head {Γ : Set (L.Formula α)} {φ : L.Formula α} : FolDerivable (insert φ Γ) φ :=
  .assum (Set.mem_insert _ _)

theorem allE_self {Γ : Set (L.Formula α)} {x : α} {φ : L.Formula α}
    (h : FolDerivable Γ (folAll x φ)) : FolDerivable Γ φ := by
  have h' := FolDerivable.allE (Term.var x) h
  rwa [folInst_var] at h'

theorem exI_self {Γ : Set (L.Formula α)} {x : α} {φ : L.Formula α}
    (h : FolDerivable Γ φ) : FolDerivable Γ (folEx x φ) := by
  refine .exI (Term.var x) ?_
  rwa [folInst_var]

end FolDerivable

theorem folEigen_singleton {x : α} {ψ : L.Formula α} (h : x ∉ ψ.freeVarFinset) :
    FolEigen x {ψ} := by
  intro χ hχ
  rw [Set.mem_singleton_iff.1 hχ]
  exact h

theorem notMem_fv_bot (x : α) : x ∉ (⊥ : L.Formula α).freeVarFinset := by
  simp

/-! ### Equality -/

section Equality

variable [Infinite α]

omit [DecidableEq α] in
theorem exists_fresh (s : Finset α) : ∃ z, z ∉ s :=
  Infinite.exists_notMem_finset s

theorem eq_symm' {Γ : Set (L.Formula α)} {t u : L.Term α} (h : FolDerivable Γ (t.equal u)) :
    FolDerivable Γ (u.equal t) := by
  obtain ⟨z, hz⟩ := exists_fresh t.varFinset
  have h1 := FolDerivable.eqE (φ := (Term.var z).equal t) (x := z) h
    (by rw [folInst_equal, term_subst_fresh hz]; simpa using FolDerivable.eqI t)
  rw [folInst_equal, term_subst_fresh hz] at h1
  simpa using h1

theorem eq_trans' {Γ : Set (L.Formula α)} {t u v : L.Term α} (h₁ : FolDerivable Γ (t.equal u))
    (h₂ : FolDerivable Γ (u.equal v)) : FolDerivable Γ (t.equal v) := by
  obtain ⟨z, hz⟩ := exists_fresh t.varFinset
  have h1 := FolDerivable.eqE (φ := t.equal (Term.var z)) (x := z) h₂
    (by rw [folInst_equal, term_subst_fresh hz]; simpa using h₁)
  rw [folInst_equal, term_subst_fresh hz] at h1
  simpa using h1

/-- The tuple with `u i` at the places `i < k` and `t i` at the other places. -/
def mixTuple {n : ℕ} (t u : Fin n → L.Term α) (k : ℕ) (i : Fin n) : L.Term α :=
  if (i : ℕ) < k then u i else t i

/-- The tuple with `u i` at the places `i < k`, the variable `z` at the place `k`, and `t i` at
the other places. -/
def holeTuple {n : ℕ} (t u : Fin n → L.Term α) (z : α) (k : ℕ) (i : Fin n) : L.Term α :=
  if (i : ℕ) < k then u i else if (i : ℕ) = k then Term.var z else t i

omit [Infinite α] in
theorem holeTuple_subst {n : ℕ} {t u : Fin n → L.Term α} {z : α}
    (ht : ∀ i, z ∉ (t i).varFinset) (hu : ∀ i, z ∉ (u i).varFinset) (k : ℕ)
    (s : L.Term α) :
    (fun i => (holeTuple t u z k i).subst (Function.update Term.var z s)) =
      fun i : Fin n => if (i : ℕ) < k then u i else if (i : ℕ) = k then s else t i := by
  funext i
  unfold holeTuple
  split_ifs
  · exact term_subst_fresh (hu i) s
  · simp
  · exact term_subst_fresh (ht i) s

omit [DecidableEq α] [Infinite α] in
theorem mixTuple_succ {n : ℕ} (t u : Fin n → L.Term α) (k : ℕ) (hk : k < n) :
    (fun i : Fin n => if (i : ℕ) < k then u i else if (i : ℕ) = k then u ⟨k, hk⟩ else t i) =
      mixTuple t u (k + 1) := by
  funext i
  unfold mixTuple
  by_cases h1 : (i : ℕ) < k
  · rw [ite_eq_left h1, ite_eq_left (Nat.lt_succ_of_lt h1)]
  · rw [ite_eq_right h1]
    by_cases h2 : (i : ℕ) = k
    · rw [ite_eq_left h2, ite_eq_left (show (i : ℕ) < k + 1 by omega),
        show i = ⟨k, hk⟩ from Fin.ext h2]
    · rw [ite_eq_right h2, ite_eq_right (show ¬ (i : ℕ) < k + 1 by omega)]

omit [DecidableEq α] [Infinite α] in
theorem mixTuple_self {n : ℕ} (t u : Fin n → L.Term α) (k : ℕ) (hk : k < n) :
    (fun i : Fin n => if (i : ℕ) < k then u i else if (i : ℕ) = k then t ⟨k, hk⟩ else t i) =
      mixTuple t u k := by
  funext i
  unfold mixTuple
  split_ifs with h1 h2
  · rfl
  · rw [show i = ⟨k, hk⟩ from Fin.ext h2]
  · rfl

theorem fresh_tuples {n : ℕ} (t u : Fin n → L.Term α) (s : Finset α) :
    ∃ z, z ∉ s ∧ (∀ i, z ∉ (t i).varFinset) ∧ ∀ i, z ∉ (u i).varFinset := by
  obtain ⟨z, hz⟩ := exists_fresh
    (s ∪ (Finset.univ.biUnion fun i => (t i).varFinset) ∪
      Finset.univ.biUnion fun i => (u i).varFinset)
  refine ⟨z, fun h => hz (by simp [h]), fun i h => hz ?_, fun i h => hz ?_⟩
  · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨i, h⟩)
  · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr ⟨i, h⟩

theorem eq_congr_func {Γ : Set (L.Formula α)} {n : ℕ} (f : L.Functions n)
    {t u : Fin n → L.Term α} (h : ∀ i, FolDerivable Γ ((t i).equal (u i))) :
    FolDerivable Γ ((Term.func f t).equal (Term.func f u)) := by
  obtain ⟨z, -, ht, hu⟩ := fresh_tuples t u ∅
  have hz : z ∉ (Term.func f t).varFinset := by
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    exact ht
  have step : ∀ k, FolDerivable Γ ((Term.func f t).equal (Term.func f (mixTuple t u k))) := by
    intro k
    induction k with
    | zero =>
      have : mixTuple t u 0 = t := by funext i; simp [mixTuple]
      rw [this]
      exact .eqI _
    | succ k ih =>
      by_cases hk : k < n
      · have e := FolDerivable.eqE (φ := (Term.func f t).equal (Term.func f (holeTuple t u z k)))
          (x := z) (h ⟨k, hk⟩) (by
            rw [folInst_equal, term_subst_fresh hz]
            simp only [Term.subst]
            rw [holeTuple_subst ht hu k, mixTuple_self t u k hk]
            exact ih)
        rw [folInst_equal, term_subst_fresh hz] at e
        simp only [Term.subst] at e
        rwa [holeTuple_subst ht hu k, mixTuple_succ t u k hk] at e
      · have : mixTuple t u (k + 1) = mixTuple t u k := by
          funext i
          have hi : (i : ℕ) < k := by omega
          simp [mixTuple, hi, Nat.lt_succ_of_lt hi]
        rw [this]
        exact ih
  have : mixTuple t u n = u := by funext i; simp [mixTuple]
  simpa [this] using step n

theorem eq_congr_rel {Γ : Set (L.Formula α)} {n : ℕ} (R : L.Relations n)
    {t u : Fin n → L.Term α} (h : ∀ i, FolDerivable Γ ((t i).equal (u i)))
    (hR : FolDerivable Γ (R.formula t)) : FolDerivable Γ (R.formula u) := by
  obtain ⟨z, -, ht, hu⟩ := fresh_tuples t u ∅
  have step : ∀ k, FolDerivable Γ (R.formula (mixTuple t u k)) := by
    intro k
    induction k with
    | zero =>
      have : mixTuple t u 0 = t := by funext i; simp [mixTuple]
      rw [this]
      exact hR
    | succ k ih =>
      by_cases hk : k < n
      · have e := FolDerivable.eqE (φ := R.formula (holeTuple t u z k))
          (x := z) (h ⟨k, hk⟩) (by
            unfold folInst
            rw [subst_rel, holeTuple_subst ht hu k, mixTuple_self t u k hk]
            exact ih)
        unfold folInst at e
        rwa [subst_rel, holeTuple_subst ht hu k, mixTuple_succ t u k hk] at e
      · have : mixTuple t u (k + 1) = mixTuple t u k := by
          funext i
          have hi : (i : ℕ) < k := by omega
          simp [mixTuple, hi, Nat.lt_succ_of_lt hi]
        rw [this]
        exact ih
  have : mixTuple t u n = u := by funext i; simp [mixTuple]
  simpa [this] using step n

/-- **Proposition (Symmetry, transitivity and congruence).** For all terms `t`, `u`, `v`,
`t₁, …, tₙ` and `u₁, …, uₙ`, each function symbol `f` and each relation symbol `R` of arity
`n`:
1. `t = u ⊢ u = t`;
2. `t = u, u = v ⊢ t = v`;
3. `t₁ = u₁, …, tₙ = uₙ ⊢ f(t₁, …, tₙ) = f(u₁, …, uₙ)`;
4. `t₁ = u₁, …, tₙ = uₙ, R(t₁, …, tₙ) ⊢ R(u₁, …, uₙ)`.

In Lean: the derivations use `=E` with a variable that occurs in none of the terms, so the type
`α` of the variables is infinite, as in the book. -/
@[book "prop:fnd-equality-derived"]
theorem fol_equality_derived (t u v : L.Term α) {n : ℕ} (ts us : Fin n → L.Term α)
    (f : L.Functions n) (R : L.Relations n) :
    FolDerivable {t.equal u} (u.equal t) ∧
      FolDerivable {t.equal u, u.equal v} (t.equal v) ∧
      FolDerivable (Set.range fun i => (ts i).equal (us i))
        ((Term.func f ts).equal (Term.func f us)) ∧
      FolDerivable (insert (R.formula ts) (Set.range fun i => (ts i).equal (us i)))
        (R.formula us) :=
  ⟨eq_symm' (.assum rfl),
    eq_trans' (.assum (Set.mem_insert _ _)) (.assum (Set.mem_insert_of_mem _ rfl)),
    eq_congr_func f fun i => .assum ⟨i, rfl⟩,
    eq_congr_rel R (fun i => .assum (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) FolDerivable.head⟩

end Equality

/-! ### Derivations in practice -/

/-- **Proposition (Negation of quantifiers).** For each formula `φ` and each variable `x`:
1. `¬∀ x φ ⊢ ∃ x ¬φ`;
2. `∃ x ¬φ ⊢ ¬∀ x φ`;
3. `¬∃ x φ ⊢ ∀ x ¬φ`;
4. `∀ x ¬φ ⊢ ¬∃ x φ`.

In Lean: each part is one statement on derivability from one formula.

Partial: The last sentence, that parts 2, 3 and 4 have derivations without RAA, is left out. -/
@[book "prop:fnd-quantifier-negation"]
theorem fol_quantifier_negation (x : α) (φ : L.Formula α) :
    FolDerivable {(folAll x φ).not} (folEx x φ.not) ∧
      FolDerivable {folEx x φ.not} (folAll x φ).not ∧
      FolDerivable {(folEx x φ).not} (folAll x φ.not) ∧
      FolDerivable {folAll x φ.not} (folEx x φ).not := by
  have e1 : FolEigen x {(folEx x φ.not).not} := folEigen_singleton (by
    rw [fv_not]; exact notMem_fv_folEx x _)
  have e2 : FolEigen x {folAll x φ} := folEigen_singleton (notMem_fv_folAll x φ)
  have e3 : FolEigen x {(folEx x φ).not} := folEigen_singleton (by
    rw [fv_not]; exact notMem_fv_folEx x _)
  have e4 : FolEigen x {folAll x φ.not} := folEigen_singleton (notMem_fv_folAll x _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine .raa (.impE (.assum (Set.mem_insert_of_mem _ rfl)) (.allI (Δ := {(folEx x φ.not).not})
      (.raa (.impE (.assum (Set.mem_insert_of_mem _ rfl)) (.exI_self .head))) e1
      (Set.singleton_subset_iff.2 (Set.mem_insert _ _))))
  · refine .impI (.exE (φ := φ.not) (Δ := {folAll x φ}) (.assum (Set.mem_insert_of_mem _ rfl))
      (.impE .head (.allE_self (.assum (Set.mem_insert_of_mem _ rfl)))) e2 (notMem_fv_bot x)
      (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))
  · exact .allI (.impI (.impE (.assum (Set.mem_insert_of_mem _ rfl)) (.exI_self .head))) e3
      subset_rfl
  · refine .impI (.exE (φ := φ) (Δ := {folAll x φ.not}) .head
      (.impE (.allE_self (.assum (Set.mem_insert_of_mem _ rfl))) .head) e4 (notMem_fv_bot x)
      (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ rfl)))

/-- **Proposition (Exchange of quantifiers).** For each formula `φ` and all variables `x` and
`y`, `∃ x ∀ y φ ⊢ ∀ y ∃ x φ`. -/
@[book "prop:fnd-exchange"]
theorem fol_exchange (x y : α) (φ : L.Formula α) :
    FolDerivable {folEx x (folAll y φ)} (folAll y (folEx x φ)) := by
  have hy : y ∉ (folEx x (folAll y φ)).freeVarFinset := fun h =>
    (mem_freeVarFinset_folAll (mem_freeVarFinset_folEx h).1).2 rfl
  refine .allI (.exE (Δ := ∅) (.assum rfl) (.exI_self (.allE_self .head)) (fun _ h => h.elim)
    (notMem_fv_folEx x φ) (Set.empty_subset _)) (folEigen_singleton hy) subset_rfl

/-- **Proposition (The drinker formula).** For each unary relation symbol `D`,
`⊢ ∃ x (D(x) → ∀ y D(y))`. -/
@[book "prop:fnd-drinker"]
theorem fol_drinker (D : L.Relations 1) (x y : α) :
    FolDerivable ∅ (folEx x ((D.formula₁ (Term.var x)).imp
      (folAll y (D.formula₁ (Term.var y))))) := by
  set Dx := D.formula₁ (Term.var x) with hDx
  set Dy := D.formula₁ (Term.var y) with hDy
  set dr := folEx x (Dx.imp (folAll y Dy)) with hdr
  have fvD : ∀ z : α, (D.formula₁ (Term.var z)).freeVarFinset = {z} := by
    intro z
    simp [Relations.formula₁, fv_formula]
  have hy : y ∉ dr.freeVarFinset := by
    intro h
    obtain ⟨h1, h2⟩ := mem_freeVarFinset_folEx h
    rw [fv_imp, Finset.mem_union, hDx, fvD, Finset.mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact h2 h1
    · exact notMem_fv_folAll y _ h1
  have hD : folInst Dx x (Term.var y) = Dy := by
    rw [hDx, hDy]
    unfold folInst Relations.formula₁
    rw [subst_rel]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
    simp
  set Γ₁ : Set (L.Formula α) := insert dr.not ∅ with hΓ₁
  have hAll : FolDerivable Γ₁ (folAll y Dy) := by
    refine .allI (Δ := Γ₁) (.raa (.impE (.assum (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (.exI (Term.var y) ?_))) ?_ subset_rfl
    · rw [folInst_imp]
      refine .impI (.botE (.impE (.assum (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) ?_))
      rw [hD]
      exact .head
    · intro χ hχ
      rcases hχ with rfl | hχ
      · rw [fv_not]; exact hy
      · exact hχ.elim
  exact .raa (.impE .head (.exI_self (.impI (hAll.mono (Set.subset_insert _ _)))))

/-- **Proposition (The identity is unique).** `G2 ⊢ ∀ y (∀ x (y · x = x) → y = e)`, where G2
is the axiom `∀ x (x · e = x ∧ e · x = x)`.

In Lean: the language has a binary function symbol `·` and a constant symbol `e`, and `x` and
`y` are distinct variables. -/
@[book "prop:fnd-group-identity"]
theorem fol_group_identity (mul : L.Functions 2) (e : L.Constants) (x y : α) (hxy : x ≠ y) :
    FolDerivable
      {folAll x ((mul.apply₂ (Term.var x) e.term).equal (Term.var x) ⊓
        (mul.apply₂ e.term (Term.var x)).equal (Term.var x))}
      (folAll y ((folAll x ((mul.apply₂ (Term.var y) (Term.var x)).equal (Term.var x))).imp
        ((Term.var y).equal e.term))) := by
  have hc : ∀ s : L.Term α, e.term.subst (Function.update Term.var x s) = e.term := by
    intro s
    simp only [Constants.term, Term.subst]
    congr 1
    funext i
    exact i.elim0
  have hm : ∀ (s t₁ t₂ : L.Term α), (mul.apply₂ t₁ t₂).subst (Function.update Term.var x s) =
      mul.apply₂ (t₁.subst (Function.update Term.var x s))
        (t₂.subst (Function.update Term.var x s)) := by
    intro s t₁ t₂
    simp only [Functions.apply₂, Term.subst]
    congr 1
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
  have hvx : ∀ s : L.Term α, (Term.var x).subst (Function.update Term.var x s) = s := by
    intro s; simp
  have hvy : ∀ s : L.Term α, (Term.var y).subst (Function.update Term.var x s) = Term.var y := by
    intro s; simp [Function.update_of_ne hxy.symm]
  set G2 := folAll x ((mul.apply₂ (Term.var x) e.term).equal (Term.var x) ⊓
    (mul.apply₂ e.term (Term.var x)).equal (Term.var x)) with hG2
  set A := folAll x ((mul.apply₂ (Term.var y) (Term.var x)).equal (Term.var x)) with hA
  have hG : y ∉ G2.freeVarFinset := by
    intro h
    obtain ⟨h1, h2⟩ := mem_freeVarFinset_folAll h
    simp [fv_inf, fv_equal, Functions.apply₂, Constants.term, h2] at h1
  have h1 : FolDerivable (insert A {G2}) ((mul.apply₂ (Term.var y) e.term).equal (Term.var y)) := by
    have := FolDerivable.allE (Term.var y) (FolDerivable.assum (Γ := insert A {G2})
      (Set.mem_insert_of_mem _ rfl))
    rw [folInst_inf, folInst_equal, hm, hvx, hc] at this
    exact this.andE1
  have h2 : FolDerivable (insert A {G2}) ((mul.apply₂ (Term.var y) e.term).equal e.term) := by
    have := FolDerivable.allE e.term (FolDerivable.head (Γ := {G2}) (φ := A))
    rwa [folInst_equal, hm, hvx, hvy] at this
  have h3 := FolDerivable.eqE (φ := (Term.var x).equal e.term) (x := x) h1
    (by rwa [folInst_equal, hvx, hc])
  rw [folInst_equal, hvx, hc] at h3
  exact .allI (.impI h3) (folEigen_singleton hG) subset_rfl

/-! ### Soundness -/

omit [DecidableEq α] in
theorem realize_insert {M : Type w'} [L.Structure M] {Γ : Set (L.Formula α)} {φ : L.Formula α}
    {s : α → M} (h₁ : φ.Realize s) (h₂ : ∀ ψ ∈ Γ, ψ.Realize s) :
    ∀ ψ ∈ insert φ Γ, ψ.Realize s := by
  intro ψ hψ
  rcases hψ with rfl | hψ
  · exact h₁
  · exact h₂ ψ hψ

theorem realize_update_of_eigen {M : Type w'} [L.Structure M] {Δ : Set (L.Formula α)}
    {x : α} (he : FolEigen x Δ) {s : α → M} (hs : ∀ ψ ∈ Δ, ψ.Realize s) (a : M) :
    ∀ ψ ∈ Δ, ψ.Realize (Function.update s x a) := fun ψ hψ =>
  (fol_coincidence ψ s _ fun _ hy =>
    (Function.update_of_ne (ne_of_mem_of_not_mem hy (he ψ hψ)) a s).symm).1 (hs ψ hψ)

/-- **Theorem (Soundness for first-order logic).** For each set `Γ` of formulas and each
formula `φ` of a first-order language: if `Γ ⊢ φ`, then `Γ ⊨ φ`.

In Lean: `Γ ⊨ φ` says that each structure `M` and each assignment `s` that satisfy all
formulas of `Γ` satisfy `φ`. -/
@[book "thm:fnd-soundness"]
theorem fol_soundness {Γ : Set (L.Formula α)} {φ : L.Formula α} (h : FolDerivable Γ φ)
    (M : Type w') [L.Structure M] : ∀ s : α → M, (∀ ψ ∈ Γ, ψ.Realize s) → φ.Realize s := by
  induction h with
  | assum hφ => exact fun s hs => hs _ hφ
  | andI _ _ ih1 ih2 => exact fun s hs => Formula.realize_inf.2 ⟨ih1 s hs, ih2 s hs⟩
  | andE1 _ ih => exact fun s hs => (Formula.realize_inf.1 (ih s hs)).1
  | andE2 _ ih => exact fun s hs => (Formula.realize_inf.1 (ih s hs)).2
  | impI _ ih => exact fun s hs => Formula.realize_imp.2 fun hφ => ih s (realize_insert hφ hs)
  | impE _ _ ih1 ih2 => exact fun s hs => Formula.realize_imp.1 (ih1 s hs) (ih2 s hs)
  | orI1 _ ih => exact fun s hs => Formula.realize_sup.2 (Or.inl (ih s hs))
  | orI2 _ ih => exact fun s hs => Formula.realize_sup.2 (Or.inr (ih s hs))
  | orE _ _ _ ih1 ih2 ih3 =>
    intro s hs
    rcases Formula.realize_sup.1 (ih1 s hs) with h | h
    · exact ih2 s (realize_insert h hs)
    · exact ih3 s (realize_insert h hs)
  | botE _ ih => exact fun s hs => (Formula.realize_bot.1 (ih s hs)).elim
  | raa _ ih =>
    intro s hs
    by_contra hn
    exact Formula.realize_bot.1 (ih s (realize_insert (Formula.realize_not.2 hn) hs))
  | allE t _ ih =>
    exact fun s hs => (fol_substitution _ _ t s).2 ((realize_folAll _ _ s).1 (ih s hs) _)
  | allI _ he hsub ih =>
    exact fun s hs => (realize_folAll _ _ s).2 fun a =>
      ih _ (realize_update_of_eigen he (fun ψ hψ => hs ψ (hsub hψ)) a)
  | exI t _ ih =>
    exact fun s hs => (realize_folEx _ _ s).2 ⟨_, (fol_substitution _ _ t s).1 (ih s hs)⟩
  | exE _ _ he hx hsub ih1 ih2 =>
    intro s hs
    obtain ⟨a, ha⟩ := (realize_folEx _ _ s).1 (ih1 s hs)
    have h := ih2 _ (realize_insert ha
      (realize_update_of_eigen he (fun ψ hψ => hs ψ (hsub hψ)) a))
    exact (fol_coincidence _ s _ fun _ hy =>
      (Function.update_of_ne (ne_of_mem_of_not_mem hy hx) a s).symm).2 h
  | eqI t => exact fun s _ => Formula.realize_equal.2 rfl
  | eqE _ _ ih1 ih2 =>
    intro s hs
    have e := Formula.realize_equal.1 (ih1 s hs)
    have h2 := (fol_substitution _ _ _ s).1 (ih2 s hs)
    rw [e] at h2
    exact (fol_substitution _ _ _ s).2 h2

/-- **Corollary (Countermodels).** If a structure `A` and an assignment `s` satisfy each
formula of `Γ` and do not satisfy `φ`, then `Γ ⊬ φ`. In particular, `⊬ ⊥`. -/
@[book "cor:fnd-countermodel"]
theorem fol_countermodel :
    (∀ (Γ : Set (L.Formula α)) (φ : L.Formula α) (M : Type w') [L.Structure M] (s : α → M),
      (∀ ψ ∈ Γ, ψ.Realize s) → ¬ φ.Realize s → ¬ FolDerivable Γ φ) ∧
      ¬ FolDerivable (∅ : Set (L.Formula α)) ⊥ := by
  refine ⟨fun Γ φ M _ s hΓ hφ h => hφ (fol_soundness h M s hΓ), fun h => ?_⟩
  let _ : L.Structure PUnit.{w' + 1} := ⟨fun _ _ => PUnit.unit, fun _ _ => True⟩
  exact Formula.realize_bot.1 (fol_soundness h PUnit.{w' + 1} (fun _ => PUnit.unit)
    fun _ h => h.elim)

/-! ### Theories -/

/-- A sentence is a formula with no free variables. -/
def FolIsSentence (φ : L.Formula α) : Prop :=
  φ.freeVarFinset = ∅

/-- A theory is a set of sentences. -/
def FolTheory (T : Set (L.Formula α)) : Prop :=
  ∀ σ ∈ T, FolIsSentence σ

/-- **Definition (Theory, consistent theory).** A theory in `L` is a set `T` of sentences of
`L`. A sentence `σ` is a theorem of `T` when `T ⊢ σ`. A consistent theory is a theory `T` with
`T ⊬ ⊥`.

In Lean: a sentence is a formula of `L.Formula α` with no free variables. -/
@[book "def:fnd-consistent-theory"]
def FolConsistentTheory (T : Set (L.Formula α)) : Prop :=
  FolTheory T ∧ ¬ FolDerivable T ⊥

/-- **Proposition (Free variables in theorems).** Let `T` be a theory, `φ` a formula and `x` a
variable. Then `T ⊢ φ` if and only if `T ⊢ ∀ x φ`. -/
@[book "prop:fnd-closure"]
theorem fol_closure {T : Set (L.Formula α)} (hT : FolTheory T) (φ : L.Formula α) (x : α) :
    FolDerivable T φ ↔ FolDerivable T (folAll x φ) := by
  refine ⟨fun h => .allI h (fun σ hσ => ?_) subset_rfl, fun h => h.allE_self⟩
  have h0 : σ.freeVarFinset = ∅ := hT σ hσ
  simp [h0]

/-- **Corollary (A theory with a model is consistent).** If a theory `T` has a model, then `T`
is consistent.

In Lean: a model is a structure with a nonempty universe that satisfies each sentence of `T`
under each assignment. -/
@[book "cor:fnd-consistent-if-model"]
theorem fol_consistent_of_model {T : Set (L.Formula α)} (hT : FolTheory T) (M : Type w')
    [L.Structure M] [Nonempty M] (hM : ∀ σ ∈ T, ∀ s : α → M, σ.Realize s) :
    FolConsistentTheory T := by
  refine ⟨hT, fun h => ?_⟩
  obtain ⟨m⟩ := ‹Nonempty M›
  exact Formula.realize_bot.1 (fol_soundness h M (fun _ => m) fun σ hσ => hM σ hσ _)

/-- **Theorem (Deduction theorem).** Let `T` be a theory, `σ` a sentence and `φ` a formula.
Then `T ∪ {σ} ⊢ φ` if and only if `T ⊢ σ → φ`.

In Lean: the proof needs no hypothesis on `T` and `σ`, so the statement is for each set `T` of
formulas and each formula `σ`. -/
@[book "thm:fnd-deduction"]
theorem fol_deduction (T : Set (L.Formula α)) (σ φ : L.Formula α) :
    FolDerivable (T ∪ {σ}) φ ↔ FolDerivable T (σ.imp φ) := by
  rw [Set.union_singleton]
  exact ⟨.impI, fun h => .impE (h.mono (Set.subset_insert _ _)) .head⟩

end Math3.F2
