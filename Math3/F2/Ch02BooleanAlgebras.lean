/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Atoms.Finite
import Mathlib.Order.Zorn
import Math3.F2.Ch01Formulas
import Math3.Core

/-!
# F2 Chapter 2: Boolean algebras and satisfiability

This module states and proves the results of Chapter 2 of the volume F2.

* Literals, clauses, conjunctive and disjunctive normal forms, and the normal form theorem.
* Boolean functions, functionally complete sets of connectives, the completeness of
  `{¬, ∧, ∨}`, and the incompleteness of `{∧, ∨, →}`.
* The axioms of a Boolean algebra, the Lindenbaum algebra, the laws of Boolean algebra, and
  Boolean rings.
* Atoms, homomorphisms, and the representation of a finite Boolean algebra as a power set.
* Filters and ultrafilters, the ultrafilter lemma (for countable algebras and, by Zorn's lemma,
  in general), and Stone's representation theorem.
* The satisfiability problem and Horn formulas.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F2

open PropForm

variable {σ : Type*}

/-! ### Normal forms -/

/-- **Definition (Literal and clause).** A literal is a variable `p` or the negation `¬ p` of a
variable. -/
@[book "def:bool-literal"]
inductive IsLit : PropForm σ → Prop
  | pos (p : σ) : IsLit (var p)
  | negVar (p : σ) : IsLit (PropForm.neg (var p))

/-- **Definition (Literal and clause).** A clause is a disjunction `ℓ₁ ∨ ⋯ ∨ ℓₖ` of literals.
The clause with `k = 0` is the empty clause `⊥`.

In Lean: a disjunction may have any bracketing. -/
@[book "def:bool-literal"]
inductive IsClause : PropForm σ → Prop
  | bot : IsClause PropForm.bot
  | lit {φ : PropForm σ} : IsLit φ → IsClause φ
  | disj {φ ψ : PropForm σ} : IsClause φ → IsClause ψ → IsClause (PropForm.disj φ ψ)

/-- **Definition (Conjunctive normal form).** A formula is in conjunctive normal form, or CNF,
when it is a conjunction `C₁ ∧ ⋯ ∧ Cₘ` of clauses.

In Lean: a conjunction may have any bracketing, and the empty conjunction is `⊤`. -/
@[book "def:bool-cnf"]
inductive IsCNF : PropForm σ → Prop
  | top : IsCNF PropForm.top
  | clause {φ : PropForm σ} : IsClause φ → IsCNF φ
  | conj {φ ψ : PropForm σ} : IsCNF φ → IsCNF ψ → IsCNF (PropForm.conj φ ψ)

/-- A conjunction of literals. The empty conjunction is `⊤`. -/
inductive IsTerm : PropForm σ → Prop
  | top : IsTerm PropForm.top
  | lit {φ : PropForm σ} : IsLit φ → IsTerm φ
  | conj {φ ψ : PropForm σ} : IsTerm φ → IsTerm ψ → IsTerm (PropForm.conj φ ψ)

/-- **Definition (Disjunctive normal form).** A formula is in disjunctive normal form, or DNF,
when it is a disjunction `D₁ ∨ ⋯ ∨ Dₘ` in which each `Dᵢ` is a conjunction of literals.

In Lean: a disjunction may have any bracketing, and the empty disjunction is `⊥`. -/
@[book "def:bool-dnf"]
inductive IsDNF : PropForm σ → Prop
  | bot : IsDNF PropForm.bot
  | term {φ : PropForm σ} : IsTerm φ → IsDNF φ
  | disj {φ ψ : PropForm σ} : IsDNF φ → IsDNF ψ → IsDNF (PropForm.disj φ ψ)

theorem vars_neg (φ : PropForm σ) : vars (PropForm.neg φ) = vars φ := by
  change vars φ ∪ ∅ = vars φ
  exact Set.union_empty _

theorem IsLit.negate {l : PropForm σ} (hl : IsLit l) : ∃ c, IsLit c ∧
    (∀ v, eval v c = !eval v l) ∧ vars c ⊆ vars l := by
  cases hl with
  | pos p =>
    exact ⟨PropForm.neg (var p), .negVar p, fun v => eval_neg v _, (vars_neg _).le⟩
  | negVar p =>
    refine ⟨var p, .pos p, fun v => ?_, (vars_neg _).ge⟩
    rw [eval_neg, Bool.not_not]

theorem IsTerm.negate {t : PropForm σ} (ht : IsTerm t) : ∃ c, IsClause c ∧
    (∀ v, eval v c = !eval v t) ∧ vars c ⊆ vars t := by
  induction ht with
  | top => exact ⟨PropForm.bot, .bot, fun _ => rfl, Set.empty_subset _⟩
  | lit hl =>
    obtain ⟨c, hc, e, s⟩ := hl.negate
    exact ⟨c, .lit hc, e, s⟩
  | @conj t₁ t₂ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, h₁, e₁, s₁⟩ := ih₁
    obtain ⟨c₂, h₂, e₂, s₂⟩ := ih₂
    refine ⟨PropForm.disj c₁ c₂, .disj h₁ h₂, fun v => ?_, Set.union_subset_union s₁ s₂⟩
    change (eval v c₁ || eval v c₂) = !(eval v t₁ && eval v t₂)
    rw [e₁, e₂]
    cases eval v t₁ <;> cases eval v t₂ <;> rfl

theorem IsDNF.negate {d : PropForm σ} (hd : IsDNF d) : ∃ c, IsCNF c ∧
    (∀ v, eval v c = !eval v d) ∧ vars c ⊆ vars d := by
  induction hd with
  | bot => exact ⟨PropForm.top, .top, fun _ => rfl, (vars_neg _).le⟩
  | term ht =>
    obtain ⟨c, hc, e, s⟩ := ht.negate
    exact ⟨c, .clause hc, e, s⟩
  | @disj d₁ d₂ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, h₁, e₁, s₁⟩ := ih₁
    obtain ⟨c₂, h₂, e₂, s₂⟩ := ih₂
    refine ⟨PropForm.conj c₁ c₂, .conj h₁ h₂, fun v => ?_, Set.union_subset_union s₁ s₂⟩
    change (eval v c₁ && eval v c₂) = !(eval v d₁ || eval v d₂)
    rw [e₁, e₂]
    cases eval v d₁ <;> cases eval v d₂ <;> rfl

theorem IsDNF.conj_term {t d : PropForm σ} (ht : IsTerm t) (hd : IsDNF d) : ∃ c, IsDNF c ∧
    (∀ v, eval v c = (eval v t && eval v d)) ∧ vars c ⊆ vars t ∪ vars d := by
  induction hd with
  | bot =>
    refine ⟨PropForm.bot, .bot, fun v => ?_, Set.empty_subset _⟩
    change false = (eval v t && false)
    cases eval v t <;> rfl
  | @term s hs =>
    exact ⟨PropForm.conj t s, .term (.conj ht hs), fun _ => rfl, subset_rfl⟩
  | @disj d₁ d₂ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, h₁, e₁, s₁⟩ := ih₁
    obtain ⟨c₂, h₂, e₂, s₂⟩ := ih₂
    refine ⟨PropForm.disj c₁ c₂, .disj h₁ h₂, fun v => ?_, ?_⟩
    · change (eval v c₁ || eval v c₂) = (eval v t && (eval v d₁ || eval v d₂))
      rw [e₁, e₂]
      cases eval v t <;> cases eval v d₁ <;> cases eval v d₂ <;> rfl
    · change vars c₁ ∪ vars c₂ ⊆ vars t ∪ (vars d₁ ∪ vars d₂)
      exact Set.union_subset
        (s₁.trans (Set.union_subset_union subset_rfl Set.subset_union_left))
        (s₂.trans (Set.union_subset_union subset_rfl Set.subset_union_right))

theorem IsDNF.conj {a b : PropForm σ} (ha : IsDNF a) (hb : IsDNF b) : ∃ c, IsDNF c ∧
    (∀ v, eval v c = (eval v a && eval v b)) ∧ vars c ⊆ vars a ∪ vars b := by
  induction ha with
  | bot => exact ⟨PropForm.bot, .bot, fun _ => rfl, Set.empty_subset _⟩
  | term ht => exact hb.conj_term ht
  | @disj a₁ a₂ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, h₁, e₁, s₁⟩ := ih₁
    obtain ⟨c₂, h₂, e₂, s₂⟩ := ih₂
    refine ⟨PropForm.disj c₁ c₂, .disj h₁ h₂, fun v => ?_, ?_⟩
    · change (eval v c₁ || eval v c₂) = ((eval v a₁ || eval v a₂) && eval v b)
      rw [e₁, e₂]
      cases eval v a₁ <;> cases eval v a₂ <;> cases eval v b <;> rfl
    · change vars c₁ ∪ vars c₂ ⊆ (vars a₁ ∪ vars a₂) ∪ vars b
      exact Set.union_subset
        (s₁.trans (Set.union_subset_union Set.subset_union_left subset_rfl))
        (s₂.trans (Set.union_subset_union Set.subset_union_right subset_rfl))

/-- Each formula and its negation have equivalent DNFs in the variables of the formula. -/
theorem exists_dnf (φ : PropForm σ) :
    (∃ d, IsDNF d ∧ (∀ v, eval v d = eval v φ) ∧ vars d ⊆ vars φ) ∧
      ∃ d, IsDNF d ∧ (∀ v, eval v d = !eval v φ) ∧ vars d ⊆ vars φ := by
  induction φ with
  | var p =>
    exact ⟨⟨var p, .term (.lit (.pos p)), fun _ => rfl, subset_rfl⟩,
      ⟨PropForm.neg (var p), .term (.lit (.negVar p)), fun v => eval_neg v _, (vars_neg _).le⟩⟩
  | bot =>
    exact ⟨⟨PropForm.bot, .bot, fun _ => rfl, subset_rfl⟩,
      ⟨PropForm.top, .term .top, fun _ => rfl, (vars_neg _).le⟩⟩
  | conj a b iha ihb =>
    obtain ⟨⟨pa, hpa, epa, spa⟩, ⟨na, hna, ena, sna⟩⟩ := iha
    obtain ⟨⟨pb, hpb, epb, spb⟩, ⟨nb, hnb, enb, snb⟩⟩ := ihb
    obtain ⟨c, hc, ec, sc⟩ := hpa.conj hpb
    refine ⟨⟨c, hc, fun v => ?_, sc.trans (Set.union_subset_union spa spb)⟩,
      ⟨disj na nb, .disj hna hnb, fun v => ?_, Set.union_subset_union sna snb⟩⟩
    · change eval v c = (eval v a && eval v b)
      rw [ec, epa, epb]
    · change (eval v na || eval v nb) = !(eval v a && eval v b)
      rw [ena, enb]
      cases eval v a <;> cases eval v b <;> rfl
  | disj a b iha ihb =>
    obtain ⟨⟨pa, hpa, epa, spa⟩, ⟨na, hna, ena, sna⟩⟩ := iha
    obtain ⟨⟨pb, hpb, epb, spb⟩, ⟨nb, hnb, enb, snb⟩⟩ := ihb
    obtain ⟨c, hc, ec, sc⟩ := hna.conj hnb
    refine ⟨⟨disj pa pb, .disj hpa hpb, fun v => ?_, Set.union_subset_union spa spb⟩,
      ⟨c, hc, fun v => ?_, sc.trans (Set.union_subset_union sna snb)⟩⟩
    · change (eval v pa || eval v pb) = (eval v a || eval v b)
      rw [epa, epb]
    · change eval v c = !(eval v a || eval v b)
      rw [ec, ena, enb]
      cases eval v a <;> cases eval v b <;> rfl
  | imp a b iha ihb =>
    obtain ⟨⟨pa, hpa, epa, spa⟩, ⟨na, hna, ena, sna⟩⟩ := iha
    obtain ⟨⟨pb, hpb, epb, spb⟩, ⟨nb, hnb, enb, snb⟩⟩ := ihb
    obtain ⟨c, hc, ec, sc⟩ := hpa.conj hnb
    refine ⟨⟨disj na pb, .disj hna hpb, fun v => ?_, Set.union_subset_union sna spb⟩,
      ⟨c, hc, fun v => ?_, sc.trans (Set.union_subset_union spa snb)⟩⟩
    · change (eval v na || eval v pb) = (!eval v a || eval v b)
      rw [ena, epb]
    · change eval v c = !(!eval v a || eval v b)
      rw [ec, epa, enb]
      cases eval v a <;> cases eval v b <;> rfl

/-- **Theorem (Normal forms).** Each formula `φ` is logically equivalent to a formula in DNF and
to a formula in CNF, both with variables in `var(φ)`. -/
@[book "thm:bool-normal-form"]
theorem normal_form (φ : PropForm σ) :
    (∃ ψ, IsDNF ψ ∧ LogEquiv φ ψ ∧ vars ψ ⊆ vars φ) ∧
      ∃ ψ, IsCNF ψ ∧ LogEquiv φ ψ ∧ vars ψ ⊆ vars φ := by
  obtain ⟨⟨d, hd, ed, sd⟩, ⟨n, hn, en, sn⟩⟩ := exists_dnf φ
  obtain ⟨c, hc, ec, sc⟩ := hn.negate
  refine ⟨⟨d, hd, fun v => (ed v).symm, sd⟩, ⟨c, hc, fun v => ?_, sc.trans sn⟩⟩
  rw [ec, en, Bool.not_not]

/-! ### Functionally complete sets of connectives -/

/-- **Definition (Boolean function).** A Boolean function of `n` arguments is a function
`f : {0, 1}ⁿ → {0, 1}`. -/
@[book "def:bool-function"]
abbrev BoolFun (n : ℕ) := (Fin n → Bool) → Bool

/-- The connectives. -/
inductive Conn
  | bot
  | neg
  | conj
  | disj
  | imp
  deriving DecidableEq

/-- The formulas that use only the connectives of the set `S`. -/
inductive Uses (S : Set Conn) : PropForm σ → Prop
  | var (p : σ) : Uses S (var p)
  | bot : Conn.bot ∈ S → Uses S PropForm.bot
  | neg {φ : PropForm σ} : Conn.neg ∈ S → Uses S φ → Uses S (PropForm.neg φ)
  | conj {φ ψ : PropForm σ} : Conn.conj ∈ S → Uses S φ → Uses S ψ → Uses S (PropForm.conj φ ψ)
  | disj {φ ψ : PropForm σ} : Conn.disj ∈ S → Uses S φ → Uses S ψ → Uses S (PropForm.disj φ ψ)
  | imp {φ ψ : PropForm σ} : Conn.imp ∈ S → Uses S φ → Uses S ψ → Uses S (PropForm.imp φ ψ)

/-- **Definition (Functionally complete set).** A set `S` of connectives is functionally
complete if for each `n ≥ 1`, each Boolean function of `n` arguments is the function of a
formula that uses only the connectives of `S` and the variables `p₁, …, pₙ`. -/
@[book "def:bool-complete-set"]
def FunctionallyComplete (S : Set Conn) : Prop :=
  ∀ n ≥ 1, ∀ f : BoolFun n, ∃ φ : PropForm (Fin n), Uses S φ ∧ ∀ v, eval v φ = f v

/-- The conjunction `g x₁ ∧ (g x₂ ∧ ⋯ ∧ (g xₖ ∧ base))` along a list. -/
def bigConj {α : Type*} (g : α → PropForm σ) (base : PropForm σ) : List α → PropForm σ
  | [] => base
  | x :: l => conj (g x) (bigConj g base l)

/-- The disjunction `g x₁ ∨ (g x₂ ∨ ⋯ ∨ (g xₖ ∨ base))` along a list. -/
def bigDisj {α : Type*} (g : α → PropForm σ) (base : PropForm σ) : List α → PropForm σ
  | [] => base
  | x :: l => disj (g x) (bigDisj g base l)

theorem eval_bigConj {α : Type*} (w : Assignment σ) (g : α → PropForm σ) (base : PropForm σ)
    (l : List α) : eval w (bigConj g base l) = true ↔
      (∀ x ∈ l, eval w (g x) = true) ∧ eval w base = true := by
  induction l with
  | nil =>
    change eval w base = true ↔ _
    simp
  | cons x l ih =>
    change (eval w (g x) && eval w (bigConj g base l)) = true ↔ _
    rw [Bool.and_eq_true, ih, List.forall_mem_cons, and_assoc]

theorem eval_bigDisj {α : Type*} (w : Assignment σ) (g : α → PropForm σ) (base : PropForm σ)
    (l : List α) : eval w (bigDisj g base l) = true ↔
      (∃ x ∈ l, eval w (g x) = true) ∨ eval w base = true := by
  induction l with
  | nil =>
    change eval w base = true ↔ _
    simp
  | cons x l ih =>
    change (eval w (g x) || eval w (bigDisj g base l)) = true ↔ _
    rw [Bool.or_eq_true, ih]
    simp [or_assoc]

theorem Uses.bigConj {S : Set Conn} {α : Type*} {g : α → PropForm σ} {base : PropForm σ}
    (hc : Conn.conj ∈ S) (hg : ∀ x, Uses S (g x)) (hb : Uses S base) (l : List α) :
    Uses S (bigConj g base l) := by
  induction l with
  | nil => exact hb
  | cons x l ih => exact .conj hc (hg x) ih

theorem Uses.bigDisj {S : Set Conn} {α : Type*} {g : α → PropForm σ} {base : PropForm σ}
    (hd : Conn.disj ∈ S) (hg : ∀ x, Uses S (g x)) (hb : Uses S base) (l : List α) :
    Uses S (bigDisj g base l) := by
  induction l with
  | nil => exact hb
  | cons x l ih => exact .disj hd (hg x) ih

/-- The literal `p` when `b` is true, and `¬ p` when `b` is false. -/
def litOf (p : σ) (b : Bool) : PropForm σ := cond b (var p) (PropForm.neg (var p))

theorem eval_litOf (w : Assignment σ) (p : σ) (b : Bool) :
    eval w (litOf p b) = true ↔ w p = b := by
  cases b <;> simp [litOf, eval]

theorem Uses.litOf {S : Set Conn} (hn : Conn.neg ∈ S) (p : σ) (b : Bool) :
    Uses S (litOf p b) := by
  cases b
  · exact .neg hn (.var p)
  · exact .var p

/-- The conjunction of the literals that hold exactly at the assignment `v`. -/
def minterm {n : ℕ} (i₀ : Fin n) (v : Fin n → Bool) : PropForm (Fin n) :=
  bigConj (fun i => litOf i (v i)) (litOf i₀ (v i₀)) (List.finRange n)

theorem eval_minterm {n : ℕ} (i₀ : Fin n) (v w : Fin n → Bool) :
    eval w (minterm i₀ v) = true ↔ w = v := by
  rw [minterm, eval_bigConj]
  constructor
  · rintro ⟨h, -⟩
    funext i
    exact (eval_litOf w i (v i)).mp (h i (List.mem_finRange i))
  · rintro rfl
    exact ⟨fun i _ => (eval_litOf w i (w i)).mpr rfl, (eval_litOf w i₀ (w i₀)).mpr rfl⟩

/-- The contradiction `p ∧ ¬ p`. -/
def contra (p : σ) : PropForm σ := conj (var p) (PropForm.neg (var p))

theorem eval_contra (w : Assignment σ) (p : σ) : eval w (contra p) = false := by
  simp [contra, eval]

/-- **Theorem (Functional completeness).** The set `{¬, ∧, ∨}` is functionally complete. -/
@[book "thm:bool-functional-completeness"]
theorem functional_completeness :
    FunctionallyComplete ({Conn.neg, Conn.conj, Conn.disj} : Set Conn) := by
  intro n hn f
  have i₀ : Fin n := ⟨0, hn⟩
  have hng : Conn.neg ∈ ({Conn.neg, Conn.conj, Conn.disj} : Set Conn) := by simp
  have hcj : Conn.conj ∈ ({Conn.neg, Conn.conj, Conn.disj} : Set Conn) := by simp
  have hdj : Conn.disj ∈ ({Conn.neg, Conn.conj, Conn.disj} : Set Conn) := by simp
  have hcon : Uses {Conn.neg, Conn.conj, Conn.disj} (contra i₀) :=
    .conj hcj (.var i₀) (.neg hng (.var i₀))
  refine ⟨bigDisj (fun v => cond (f v) (minterm i₀ v) (contra i₀)) (contra i₀)
    (Finset.univ : Finset (Fin n → Bool)).toList, ?_, fun w => ?_⟩
  · refine Uses.bigDisj hdj (fun v => ?_) hcon _
    cases f v
    · exact hcon
    · exact Uses.bigConj hcj (fun i => Uses.litOf hng i _) (Uses.litOf hng i₀ _) _
  · have hg : ∀ v, eval w (cond (f v) (minterm i₀ v) (contra i₀)) = true ↔
        f v = true ∧ w = v := by
      intro v
      cases f v <;> simp [eval_minterm, eval_contra]
    rw [Bool.eq_iff_iff, eval_bigDisj]
    constructor
    · rintro (⟨v, -, hv⟩ | h)
      · obtain ⟨h1, rfl⟩ := (hg v).mp hv
        exact h1
      · rw [eval_contra] at h
        exact absurd h Bool.false_ne_true
    · intro h
      exact Or.inl ⟨w, Finset.mem_toList.mpr (Finset.mem_univ w), (hg w).mpr ⟨h, rfl⟩⟩

theorem eval_true_of_uses {φ : PropForm σ} (h : Uses {Conn.conj, Conn.disj, Conn.imp} φ) :
    eval (fun _ => true) φ = true := by
  induction h with
  | var p => rfl
  | bot h => simp at h
  | neg h _ _ => simp at h
  | conj _ _ _ ih₁ ih₂ => simp [eval, ih₁, ih₂]
  | disj _ _ _ ih₁ _ => simp [eval, ih₁]
  | imp _ _ _ _ ih₂ => simp [eval, ih₂]

/-- **Proposition (A set that is not complete).** Let `φ` be a formula built from variables with
only `∧`, `∨` and `→`. Then `v̄(φ) = 1` for the assignment `v` that gives 1 to each variable.
So `{∧, ∨, →}` is not functionally complete. -/
@[book "prop:bool-monotone-incomplete"]
theorem monotone_incomplete :
    (∀ φ : PropForm σ, Uses {Conn.conj, Conn.disj, Conn.imp} φ →
      eval (fun _ => true) φ = true) ∧
      ¬ FunctionallyComplete ({Conn.conj, Conn.disj, Conn.imp} : Set Conn) := by
  refine ⟨fun φ h => eval_true_of_uses h, fun h => ?_⟩
  obtain ⟨φ, hφ, he⟩ := h 1 le_rfl (fun _ => false)
  exact Bool.false_ne_true ((he _).symm.trans (eval_true_of_uses hφ))

/-! ### Boolean algebras -/

/-- **Definition (Boolean algebra).** A Boolean algebra is a set `B` with operations `∨` (join),
`∧` (meet) and `a ↦ a'` (complement), and with two elements `0 ≠ 1`, such that for all
`a, b, c ∈ B`: `a ∨ b = b ∨ a` and `a ∧ b = b ∧ a`; `a ∨ (b ∧ c) = (a ∨ b) ∧ (a ∨ c)` and
`a ∧ (b ∨ c) = (a ∧ b) ∨ (a ∧ c)`; `a ∨ 0 = a` and `a ∧ 1 = a`; `a ∨ a' = 1` and `a ∧ a' = 0`.

In Lean: the join is `⊔`, the meet is `⊓`, the complement is `aᶜ`, `0` is `⊥` and `1` is `⊤`.
Mathlib's class `BooleanAlgebra` gives the same structure; see `isBoolAlg`. -/
@[book "def:bool-algebra"]
structure IsBoolAlg (B : Type*) [Max B] [Min B] [Compl B] [Bot B] [Top B] : Prop where
  bot_ne_top : (⊥ : B) ≠ ⊤
  sup_comm : ∀ a b : B, a ⊔ b = b ⊔ a
  inf_comm : ∀ a b : B, a ⊓ b = b ⊓ a
  sup_inf : ∀ a b c : B, a ⊔ b ⊓ c = (a ⊔ b) ⊓ (a ⊔ c)
  inf_sup : ∀ a b c : B, a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c
  sup_bot : ∀ a : B, a ⊔ ⊥ = a
  inf_top : ∀ a : B, a ⊓ ⊤ = a
  sup_compl : ∀ a : B, a ⊔ aᶜ = ⊤
  inf_compl : ∀ a : B, a ⊓ aᶜ = ⊥

/-- Each nontrivial Boolean algebra of Mathlib satisfies the axioms of the book. -/
theorem isBoolAlg (B : Type*) [BooleanAlgebra B] [Nontrivial B] : IsBoolAlg B where
  bot_ne_top := bot_ne_top
  sup_comm a b := by rw [sup_comm]
  inf_comm a b := by rw [inf_comm]
  sup_inf a b c := by rw [sup_inf_left]
  inf_sup a b c := by rw [inf_sup_left]
  sup_bot a := by simp
  inf_top a := by simp
  sup_compl a := by simp
  inf_compl a := by simp

/-- Logical equivalence as a setoid on the formulas. -/
abbrev logSetoid (σ : Type*) : Setoid (PropForm σ) where
  r := LogEquiv
  iseqv := ⟨fun _ _ => rfl, fun h v => (h v).symm, fun h₁ h₂ v => (h₁ v).trans (h₂ v)⟩

attribute [local instance] logSetoid

/-- The Lindenbaum algebra: the formulas up to logical equivalence. -/
def Lindenbaum (σ : Type*) := Quotient (logSetoid σ)

namespace Lindenbaum

/-- The class `[φ]` of a formula. -/
def mk (φ : PropForm σ) : Lindenbaum σ := Quotient.mk (logSetoid σ) φ

instance : Max (Lindenbaum σ) :=
  ⟨Quotient.map₂ disj (by
    intro a₁ a₂ h₁ b₁ b₂ h₂ v
    change (eval v a₁ || eval v b₁) = (eval v a₂ || eval v b₂)
    rw [h₁ v, h₂ v])⟩

instance : Min (Lindenbaum σ) :=
  ⟨Quotient.map₂ conj (by
    intro a₁ a₂ h₁ b₁ b₂ h₂ v
    change (eval v a₁ && eval v b₁) = (eval v a₂ && eval v b₂)
    rw [h₁ v, h₂ v])⟩

instance : Compl (Lindenbaum σ) :=
  ⟨Quotient.map PropForm.neg (by
    intro a b h v
    rw [eval_neg, eval_neg, h v])⟩

instance : Bot (Lindenbaum σ) := ⟨mk PropForm.bot⟩

instance : Top (Lindenbaum σ) := ⟨mk PropForm.top⟩

theorem mk_eq_mk {φ ψ : PropForm σ} : mk φ = mk ψ ↔ LogEquiv φ ψ :=
  Quotient.eq (r := logSetoid σ)

theorem ind {P : Lindenbaum σ → Prop} (h : ∀ φ, P (mk φ)) (x : Lindenbaum σ) : P x :=
  Quotient.ind h x

end Lindenbaum

open Lindenbaum in
/-- **Proposition (The Lindenbaum algebra).** The operations `[φ] ∨ [ψ] = [φ ∨ ψ]`,
`[φ] ∧ [ψ] = [φ ∧ ψ]` and `[φ]' = [¬ φ]` are well defined on `𝓛_V`. With `0 = [⊥]` and
`1 = [¬ ⊥]` they make `𝓛_V` a Boolean algebra.

In Lean: the operations are defined on the quotient, which checks that they are well defined;
the first five parts say that they act on classes as in the book. -/
@[book "prop:bool-lindenbaum"]
theorem lindenbaum_algebra :
    (∀ φ ψ : PropForm σ, mk φ ⊔ mk ψ = mk (disj φ ψ)) ∧
      (∀ φ ψ : PropForm σ, mk φ ⊓ mk ψ = mk (conj φ ψ)) ∧
      (∀ φ : PropForm σ, (mk φ)ᶜ = mk (PropForm.neg φ)) ∧
      (⊥ : Lindenbaum σ) = mk PropForm.bot ∧ (⊤ : Lindenbaum σ) = mk PropForm.top ∧
      IsBoolAlg (Lindenbaum σ) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl, ?_⟩
  refine
    { bot_ne_top := fun h => ?_
      sup_comm := ind fun a => ind fun b =>
        (mk_eq_mk.mpr fun v => ?_ : mk (disj a b) = mk (disj b a))
      inf_comm := ind fun a => ind fun b =>
        (mk_eq_mk.mpr fun v => ?_ : mk (conj a b) = mk (conj b a))
      sup_inf := ind fun a => ind fun b => ind fun c =>
        (mk_eq_mk.mpr fun v => ?_ : mk (disj a (conj b c)) = mk (conj (disj a b) (disj a c)))
      inf_sup := ind fun a => ind fun b => ind fun c =>
        (mk_eq_mk.mpr fun v => ?_ : mk (conj a (disj b c)) = mk (disj (conj a b) (conj a c)))
      sup_bot := ind fun a => (mk_eq_mk.mpr fun v => ?_ : mk (disj a PropForm.bot) = mk a)
      inf_top := ind fun a => (mk_eq_mk.mpr fun v => ?_ : mk (conj a PropForm.top) = mk a)
      sup_compl := ind fun a =>
        (mk_eq_mk.mpr fun v => ?_ : mk (disj a (PropForm.neg a)) = mk PropForm.top)
      inf_compl := ind fun a =>
        (mk_eq_mk.mpr fun v => ?_ : mk (conj a (PropForm.neg a)) = mk PropForm.bot) }
  · exact Bool.false_ne_true (mk_eq_mk.mp (h : mk PropForm.bot = mk PropForm.top) fun _ => false)
  · change (eval v a || eval v b) = (eval v b || eval v a)
    cases eval v a <;> cases eval v b <;> rfl
  · change (eval v a && eval v b) = (eval v b && eval v a)
    cases eval v a <;> cases eval v b <;> rfl
  · change (eval v a || (eval v b && eval v c)) =
      ((eval v a || eval v b) && (eval v a || eval v c))
    cases eval v a <;> cases eval v b <;> cases eval v c <;> rfl
  · change (eval v a && (eval v b || eval v c)) =
      (eval v a && eval v b || eval v a && eval v c)
    cases eval v a <;> cases eval v b <;> cases eval v c <;> rfl
  · change (eval v a || false) = eval v a
    cases eval v a <;> rfl
  · change (eval v a && true) = eval v a
    cases eval v a <;> rfl
  · change (eval v a || (!eval v a || false)) = true
    cases eval v a <;> rfl
  · change (eval v a && (!eval v a || false)) = false
    cases eval v a <;> rfl

variable {B : Type*} [BooleanAlgebra B]

/-- **Proposition (Laws of Boolean algebra).** In each Boolean algebra, for all `a, b, c`:
(1) `a ∨ a = a` and `a ∧ a = a`; (2) `a ∨ 1 = 1` and `a ∧ 0 = 0`; (3) `a ∨ (a ∧ b) = a` and
`a ∧ (a ∨ b) = a`; (4) if `a ∨ b = 1` and `a ∧ b = 0`, then `b = a'`; so `a'' = a`, `0' = 1`
and `1' = 0`; (5) `(a ∨ b) ∨ c = a ∨ (b ∨ c)` and `(a ∧ b) ∧ c = a ∧ (b ∧ c)`;
(6) `(a ∨ b)' = a' ∧ b'` and `(a ∧ b)' = a' ∨ b'`. -/
@[book "prop:bool-laws"]
theorem laws :
    (∀ a : B, a ⊔ a = a ∧ a ⊓ a = a) ∧
      (∀ a : B, a ⊔ ⊤ = ⊤ ∧ a ⊓ ⊥ = ⊥) ∧
      (∀ a b : B, a ⊔ a ⊓ b = a ∧ a ⊓ (a ⊔ b) = a) ∧
      ((∀ a b : B, a ⊔ b = ⊤ → a ⊓ b = ⊥ → b = aᶜ) ∧ (∀ a : B, aᶜᶜ = a) ∧
        (⊥ : B)ᶜ = ⊤ ∧ (⊤ : B)ᶜ = ⊥) ∧
      (∀ a b c : B, a ⊔ b ⊔ c = a ⊔ (b ⊔ c) ∧ a ⊓ b ⊓ c = a ⊓ (b ⊓ c)) ∧
      (∀ a b : B, (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ ∧ (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ) :=
  ⟨fun _ => ⟨by simp, by simp⟩, fun _ => ⟨by simp, by simp⟩, fun _ _ => ⟨by simp, by simp⟩,
    ⟨fun _ _ h₁ h₂ => (IsCompl.of_eq h₂ h₁).compl_eq.symm, fun _ => by simp, by simp, by simp⟩,
    fun _ _ _ => ⟨by rw [sup_assoc], by rw [inf_assoc]⟩, fun _ _ => ⟨by simp, by simp⟩⟩

/-- **Proposition (Boolean algebras are rings).** In a Boolean algebra `B`, let
`a ⊕ b = (a ∧ b') ∨ (a' ∧ b)` and `ab = a ∧ b`. Then `(B, ⊕, ·, 0, 1)` is a commutative ring
with `aa = a` and `a ⊕ a = 0` for each `a`. Conversely, in a ring `R` with `aa = a` for each
`a`, the operations `a ∨ b = a + b + ab`, `a ∧ b = ab` and `a' = 1 + a` make `R` a Boolean
algebra when `0 ≠ 1`.

In Lean: Mathlib's `AsBoolRing B` is `B` with the ring structure, and `AsBoolAlg R` is a
Boolean ring `R` with the Boolean algebra structure. -/
@[book "prop:bool-ring"]
theorem boolean_ring :
    (∀ a b : B, toBoolRing (a ⊓ bᶜ ⊔ aᶜ ⊓ b) = toBoolRing a + toBoolRing b) ∧
      (∀ a b : B, toBoolRing (a ⊓ b) = toBoolRing a * toBoolRing b) ∧
      Nonempty (CommRing (AsBoolRing B)) ∧
      (∀ x : AsBoolRing B, x * x = x ∧ x + x = 0) ∧
      ∀ (R : Type*) [BooleanRing R] (a b : AsBoolAlg R),
        ofBoolAlg (a ⊔ b) = ofBoolAlg a + ofBoolAlg b + ofBoolAlg a * ofBoolAlg b ∧
        ofBoolAlg (a ⊓ b) = ofBoolAlg a * ofBoolAlg b ∧ ofBoolAlg aᶜ = 1 + ofBoolAlg a := by
  refine ⟨fun a b => ?_, toBoolRing_inf, ⟨inferInstance⟩,
    fun _ => ⟨by rw [BooleanRing.mul_self], by rw [BooleanRing.add_self]⟩,
    fun R _ a b => ⟨ofBoolAlg_sup a b, ofBoolAlg_inf a b, ofBoolAlg_compl a⟩⟩
  rw [← toBoolRing_symmDiff, symmDiff_def, sdiff_eq, sdiff_eq, inf_comm b]

/-! ### Atoms and finite Boolean algebras -/

/-- **Definition (Atom).** An atom of a Boolean algebra `B` is an element `a ≠ 0` such that
`b ≤ a` implies `b = 0` or `b = a`.

In Lean: `atom_iff_isAtom` shows that this is Mathlib's `IsAtom`. -/
@[book "def:bool-atom"]
def Atom (a : B) : Prop := a ≠ ⊥ ∧ ∀ b ≤ a, b = ⊥ ∨ b = a

theorem atom_iff_isAtom {a : B} : Atom a ↔ IsAtom a := by
  constructor
  · rintro ⟨h₀, h⟩
    refine ⟨h₀, fun b hb => ?_⟩
    rcases h b hb.le with h' | h'
    · exact h'
    · exact absurd h' hb.ne
  · intro h
    refine ⟨h.1, fun b hb => ?_⟩
    rcases hb.lt_or_eq with h' | h'
    · exact Or.inl (h.2 b h')
    · exact Or.inr h'

theorem sup_inf_compl_le (x y : B) : (x ⊔ y) ⊓ xᶜ ≤ y := by
  rw [inf_sup_right, inf_compl_eq_bot, bot_sup_eq]
  exact inf_le_left

/-- **Lemma (Atoms and complements).** Let `a` be an atom and `b` an element of `B`. Then
exactly one of `a ≤ b` and `a ≤ b'` holds. Two different atoms `a` and `c` have `a ∧ c = 0`. -/
@[book "lem:bool-atom-split"]
theorem atom_split {a : B} (ha : Atom a) :
    (∀ b : B, (a ≤ b ∨ a ≤ bᶜ) ∧ ¬ (a ≤ b ∧ a ≤ bᶜ)) ∧
      ∀ c : B, Atom c → a ≠ c → a ⊓ c = ⊥ := by
  refine ⟨fun b => ⟨?_, ?_⟩, fun c hc hac => ?_⟩
  · rcases ha.2 (a ⊓ b) inf_le_left with h | h
    · right
      rw [le_compl_iff_disjoint_right, disjoint_iff]
      exact h
    · left
      exact inf_eq_left.mp h
  · rintro ⟨h₁, h₂⟩
    exact ha.1 (by simpa using le_inf h₁ h₂)
  · rcases ha.2 (a ⊓ c) inf_le_left with h | h
    · exact h
    · rcases hc.2 a (inf_eq_left.mp h) with h' | h'
      · exact absurd h' ha.1
      · exact absurd h' hac

/-- **Definition (Homomorphism of Boolean algebras).** A homomorphism of Boolean algebras is a
function `h : B → C` with `h(a ∨ b) = h(a) ∨ h(b)`, `h(a ∧ b) = h(a) ∧ h(b)`, `h(a') = h(a)'`,
`h(0) = 0` and `h(1) = 1`. An isomorphism is a homomorphism that is a bijection. -/
@[book "def:bool-homomorphism"]
structure BoolHom (B C : Type*) [BooleanAlgebra B] [BooleanAlgebra C] where
  /-- The underlying function. -/
  toFun : B → C
  map_sup : ∀ a b, toFun (a ⊔ b) = toFun a ⊔ toFun b
  map_inf : ∀ a b, toFun (a ⊓ b) = toFun a ⊓ toFun b
  map_compl : ∀ a, toFun aᶜ = (toFun a)ᶜ
  map_bot : toFun ⊥ = ⊥
  map_top : toFun ⊤ = ⊤

/-- The set of the atoms below `b`. -/
def atomsBelow (b : B) : Set {a : B // IsAtom a} := {a | a.1 ≤ b}

theorem le_or_le_compl_of_isAtom {a : B} (ha : IsAtom a) (b : B) : a ≤ b ∨ a ≤ bᶜ :=
  ((atom_split (atom_iff_isAtom.mpr ha)).1 b).1

theorem not_le_and_le_compl_of_isAtom {a : B} (ha : IsAtom a) (b : B) : ¬ (a ≤ b ∧ a ≤ bᶜ) :=
  ((atom_split (atom_iff_isAtom.mpr ha)).1 b).2

/-- The map `b ↦ {a ∈ At(B) : a ≤ b}` as a homomorphism to the power set of the atoms. -/
def atomsHom (B : Type*) [BooleanAlgebra B] : BoolHom B (Set {a : B // IsAtom a}) where
  toFun := atomsBelow
  map_sup x y := by
    ext ⟨a, ha⟩
    change a ≤ x ⊔ y ↔ a ≤ x ∨ a ≤ y
    constructor
    · intro h
      rcases le_or_le_compl_of_isAtom ha x with hx | hx
      · exact Or.inl hx
      · exact Or.inr ((le_inf h hx).trans (sup_inf_compl_le x y))
    · rintro (h | h)
      · exact le_sup_of_le_left h
      · exact le_sup_of_le_right h
  map_inf x y := by
    ext ⟨a, _⟩
    exact le_inf_iff
  map_compl x := by
    ext ⟨a, ha⟩
    change a ≤ xᶜ ↔ ¬ a ≤ x
    constructor
    · exact fun h h' => not_le_and_le_compl_of_isAtom ha x ⟨h', h⟩
    · exact fun h => (le_or_le_compl_of_isAtom ha x).resolve_left h
  map_bot := by
    ext ⟨a, ha⟩
    exact ⟨fun h => ha.1 (le_bot_iff.mp h), False.elim⟩
  map_top := by
    ext ⟨a, _⟩
    exact ⟨fun _ => trivial, fun _ => le_top⟩

theorem le_of_atomsBelow_subset [Finite B] {x y : B} (h : atomsBelow x ⊆ atomsBelow y) :
    x ≤ y := by
  by_contra hxy
  have hne : x ⊓ yᶜ ≠ ⊥ := fun h' => hxy (by rwa [← sdiff_eq, sdiff_eq_bot_iff] at h')
  obtain ⟨a, ha, hle⟩ := (eq_bot_or_exists_atom_le (x ⊓ yᶜ)).resolve_left hne
  have hay : a ≤ y := h (show (⟨a, ha⟩ : {a : B // IsAtom a}) ∈ atomsBelow x from
    hle.trans inf_le_left)
  exact not_le_and_le_compl_of_isAtom ha y ⟨hay, hle.trans inf_le_right⟩

/-- **Theorem (Finite Boolean algebras).** Let `B` be a finite Boolean algebra and
`A = At(B)`. The function `h(b) = {a ∈ A : a ≤ b}` is an isomorphism from `B` onto `𝒫(A)`. So
`B` has `2ⁿ` elements, where `n` is the number of atoms.

In Lean: `atomsHom B` is the homomorphism `h`, and the theorem says that it is a bijection. -/
@[book "thm:bool-finite-representation"]
theorem finite_representation [Finite B] :
    Function.Bijective (atomsHom B).toFun ∧
      Nat.card B = 2 ^ Nat.card {a : B // IsAtom a} := by
  have hinj : Function.Injective (atomsHom B).toFun := fun x y h =>
    le_antisymm (le_of_atomsBelow_subset h.le) (le_of_atomsBelow_subset h.ge)
  have hsurj : Function.Surjective (atomsHom B).toFun := by
    intro S
    refine ⟨(Set.toFinite S).toFinset.sup Subtype.val, ?_⟩
    ext ⟨a, ha⟩
    change a ≤ (Set.toFinite S).toFinset.sup Subtype.val ↔ ⟨a, ha⟩ ∈ S
    constructor
    · intro h
      by_contra hS
      have hbot : a ⊓ (Set.toFinite S).toFinset.sup Subtype.val = ⊥ := by
        rw [Finset.sup_inf_distrib_left, Finset.sup_eq_bot_iff]
        intro c hc
        refine ha.inf_eq_bot_of_ne c.2 fun hac => hS ?_
        rw [Set.Finite.mem_toFinset] at hc
        rwa [show (⟨a, ha⟩ : {a : B // IsAtom a}) = c from Subtype.ext hac]
      exact ha.1 (by rwa [inf_eq_left.mpr h] at hbot)
    · intro h
      exact Finset.le_sup (f := Subtype.val) ((Set.Finite.mem_toFinset _).mpr h)
  refine ⟨⟨hinj, hsurj⟩, ?_⟩
  rw [Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)]
  classical
  have := Fintype.ofFinite {a : B // IsAtom a}
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_set]

/-! ### Filters and ultrafilters -/

/-- **Definition (Filter).** A filter of a Boolean algebra `B` is a subset `F ⊆ B` such that
`1 ∈ F`; if `a, b ∈ F` then `a ∧ b ∈ F`; and if `a ∈ F` and `a ≤ b` then `b ∈ F`. -/
@[book "def:bool-filter"]
structure IsFilter (F : Set B) : Prop where
  top_mem : ⊤ ∈ F
  inf_mem : ∀ {a b}, a ∈ F → b ∈ F → a ⊓ b ∈ F
  mem_of_le : ∀ {a b}, a ∈ F → a ≤ b → b ∈ F

/-- **Definition (Filter).** The filter is proper if `0 ∉ F`. -/
@[book "def:bool-filter"]
def IsProperFilter (F : Set B) : Prop := IsFilter F ∧ ⊥ ∉ F

/-- **Definition (Ultrafilter).** An ultrafilter of `B` is a proper filter `U` that is not
contained in any other proper filter. -/
@[book "def:bool-ultrafilter"]
def IsUltrafilter (U : Set B) : Prop :=
  IsProperFilter U ∧ ∀ G : Set B, IsProperFilter G → U ⊆ G → G = U

/-- The filter generated by `F` and `a`. -/
def genFilter (F : Set B) (a : B) : Set B := {x | ∃ u ∈ F, u ⊓ a ≤ x}

theorem isFilter_genFilter {F : Set B} (hF : IsFilter F) (a : B) :
    IsFilter (genFilter F a) where
  top_mem := ⟨⊤, hF.top_mem, le_top⟩
  inf_mem := by
    rintro x y ⟨u₁, hu₁, h₁⟩ ⟨u₂, hu₂, h₂⟩
    exact ⟨u₁ ⊓ u₂, hF.inf_mem hu₁ hu₂, le_inf ((inf_le_inf inf_le_left le_rfl).trans h₁)
      ((inf_le_inf inf_le_right le_rfl).trans h₂)⟩
  mem_of_le := by
    rintro x y ⟨u, hu, h⟩ hxy
    exact ⟨u, hu, h.trans hxy⟩

theorem subset_genFilter {F : Set B} (a : B) : F ⊆ genFilter F a :=
  fun u hu => ⟨u, hu, inf_le_left⟩

theorem mem_genFilter {F : Set B} (hF : IsFilter F) (a : B) : a ∈ genFilter F a :=
  ⟨⊤, hF.top_mem, inf_le_right⟩

theorem le_compl_of_inf_le_bot {u a : B} (h : u ⊓ a ≤ ⊥) : u ≤ aᶜ :=
  le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (le_bot_iff.mp h))

theorem IsProperFilter.genFilter_or {F : Set B} (hF : IsProperFilter F) (a : B) :
    IsProperFilter (genFilter F a) ∨ IsProperFilter (genFilter F aᶜ) := by
  by_contra h
  obtain ⟨h₁, h₂⟩ := not_or.mp h
  have hb₁ : ⊥ ∈ genFilter F a := by
    by_contra hb
    exact h₁ ⟨isFilter_genFilter hF.1 a, hb⟩
  have hb₂ : ⊥ ∈ genFilter F aᶜ := by
    by_contra hb
    exact h₂ ⟨isFilter_genFilter hF.1 aᶜ, hb⟩
  obtain ⟨u₁, hu₁, e₁⟩ := hb₁
  obtain ⟨u₂, hu₂, e₂⟩ := hb₂
  have k₁ : u₁ ≤ aᶜ := le_compl_of_inf_le_bot e₁
  have k₂ : u₂ ≤ a := by simpa using le_compl_of_inf_le_bot e₂
  refine hF.2 (hF.1.mem_of_le (hF.1.inf_mem hu₁ hu₂) ?_)
  exact (le_inf (inf_le_left.trans k₁) (inf_le_right.trans k₂)).trans compl_inf_eq_bot.le

theorem IsUltrafilter.mem_or_compl_mem {U : Set B} (hU : IsUltrafilter U) (a : B) :
    a ∈ U ∨ aᶜ ∈ U := by
  rcases hU.1.genFilter_or a with h | h
  · left
    rw [← hU.2 _ h (subset_genFilter a)]
    exact mem_genFilter hU.1.1 a
  · right
    rw [← hU.2 _ h (subset_genFilter aᶜ)]
    exact mem_genFilter hU.1.1 aᶜ

theorem isUltrafilter_of_mem_or_compl_mem {U : Set B} (hU : IsProperFilter U)
    (h : ∀ a, a ∈ U ∨ aᶜ ∈ U) : IsUltrafilter U := by
  refine ⟨hU, fun G hG hUG => Set.Subset.antisymm (fun g hg => ?_) hUG⟩
  rcases h g with h' | h'
  · exact h'
  · exact absurd (hG.1.mem_of_le (hG.1.inf_mem hg (hUG h')) inf_compl_eq_bot.le) hG.2

/-- **Proposition (Ultrafilters).** For a proper filter `U` of `B`, these are equivalent:
(1) `U` is an ultrafilter; (2) for each `a ∈ B`, `a ∈ U` or `a' ∈ U`; (3) for all `a, b ∈ B`,
if `a ∨ b ∈ U` then `a ∈ U` or `b ∈ U`. -/
@[book "prop:bool-ultrafilter-char"]
theorem ultrafilter_char {U : Set B} (hU : IsProperFilter U) :
    (IsUltrafilter U ↔ ∀ a, a ∈ U ∨ aᶜ ∈ U) ∧
      ((∀ a, a ∈ U ∨ aᶜ ∈ U) ↔ ∀ a b, a ⊔ b ∈ U → a ∈ U ∨ b ∈ U) := by
  refine ⟨⟨fun h => h.mem_or_compl_mem, isUltrafilter_of_mem_or_compl_mem hU⟩,
    ⟨fun h a b hab => ?_, fun h a => h a aᶜ (by rw [sup_compl_eq_top]; exact hU.1.top_mem)⟩⟩
  rcases h a with ha | ha
  · exact Or.inl ha
  · exact Or.inr (hU.1.mem_of_le (hU.1.inf_mem hab ha) (sup_inf_compl_le a b))

theorem IsUltrafilter.sup_mem_iff {U : Set B} (hU : IsUltrafilter U) {a b : B} :
    a ⊔ b ∈ U ↔ a ∈ U ∨ b ∈ U :=
  ⟨(ultrafilter_char hU.1).2.mp hU.mem_or_compl_mem a b,
    by rintro (h | h); exacts [hU.1.1.mem_of_le h le_sup_left, hU.1.1.mem_of_le h le_sup_right]⟩

/-- The increasing sequence of proper filters in the proof of the countable ultrafilter
lemma. -/
noncomputable def ultraSeq (F : Set B) (e : ℕ → B) : ℕ → Set B
  | 0 => F
  | n + 1 => by
    classical
    exact if IsProperFilter (genFilter (ultraSeq F e n) (e n)) then
      genFilter (ultraSeq F e n) (e n) else genFilter (ultraSeq F e n) (e n)ᶜ

theorem ultraSeq_succ (F : Set B) (e : ℕ → B) (n : ℕ) :
    ultraSeq F e (n + 1) = genFilter (ultraSeq F e n) (e n) ∨
      ultraSeq F e (n + 1) = genFilter (ultraSeq F e n) (e n)ᶜ := by
  classical
  by_cases h : IsProperFilter (genFilter (ultraSeq F e n) (e n))
  · left
    simp only [ultraSeq, h, ↓reduceIte]
  · right
    simp only [ultraSeq, h, ↓reduceIte]

theorem ultraSeq_proper {F : Set B} (hF : IsProperFilter F) (e : ℕ → B) (n : ℕ) :
    IsProperFilter (ultraSeq F e n) := by
  classical
  induction n with
  | zero => exact hF
  | succ n ih =>
    by_cases h : IsProperFilter (genFilter (ultraSeq F e n) (e n))
    · simp only [ultraSeq, h, ↓reduceIte]
    · simp only [ultraSeq, h, ↓reduceIte]
      exact (ih.genFilter_or (e n)).resolve_left h

theorem ultraSeq_mono (F : Set B) (e : ℕ → B) : Monotone (ultraSeq F e) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases ultraSeq_succ F e n with h | h <;> rw [h]
  exacts [subset_genFilter _, subset_genFilter _]

/-- **Lemma (Ultrafilter lemma, countable case).** Let `B` be a countable Boolean algebra. Each
proper filter `F` of `B` is contained in an ultrafilter. -/
@[book "lem:bool-ultrafilter-exists"]
theorem ultrafilter_exists_countable [Countable B] {F : Set B} (hF : IsProperFilter F) :
    ∃ U, IsUltrafilter U ∧ F ⊆ U := by
  have : Nonempty B := ⟨⊥⟩
  obtain ⟨e, he⟩ := exists_surjective_nat B
  have hp := ultraSeq_proper hF e
  have hm := ultraSeq_mono F e
  have hU : IsProperFilter (⋃ n, ultraSeq F e n) := by
    refine ⟨⟨Set.mem_iUnion.mpr ⟨0, (hp 0).1.top_mem⟩, ?_, ?_⟩, ?_⟩
    · intro a b ha hb
      obtain ⟨m, hm'⟩ := Set.mem_iUnion.mp ha
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb
      exact Set.mem_iUnion.mpr ⟨max m k, (hp _).1.inf_mem (hm (le_max_left m k) hm')
        (hm (le_max_right m k) hk)⟩
    · intro a b ha hab
      obtain ⟨m, hm'⟩ := Set.mem_iUnion.mp ha
      exact Set.mem_iUnion.mpr ⟨m, (hp m).1.mem_of_le hm' hab⟩
    · intro hb
      obtain ⟨m, hm'⟩ := Set.mem_iUnion.mp hb
      exact (hp m).2 hm'
  refine ⟨_, isUltrafilter_of_mem_or_compl_mem hU fun a => ?_,
    Set.subset_iUnion_of_subset 0 subset_rfl⟩
  obtain ⟨n, rfl⟩ := he a
  rcases ultraSeq_succ F e n with h | h
  · left
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [h]
    exact mem_genFilter (hp n).1 (e n)
  · right
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [h]
    exact mem_genFilter (hp n).1 (e n)ᶜ

/-- **Theorem (Ultrafilter lemma).** Let `B` be a Boolean algebra. Each proper filter `F` of `B`
is contained in an ultrafilter. -/
@[book "thm:bool-ultrafilter-lemma"]
theorem ultrafilter_lemma {F : Set B} (hF : IsProperFilter F) :
    ∃ U, IsUltrafilter U ∧ F ⊆ U := by
  obtain ⟨m, hFm, hm⟩ := zorn_subset_nonempty {G : Set B | IsProperFilter G ∧ F ⊆ G}
    (fun c hc hch hne => by
      obtain ⟨G₀, hG₀⟩ := hne
      refine ⟨⋃₀ c, ⟨⟨⟨Set.mem_sUnion_of_mem (hc hG₀).1.1.top_mem hG₀, ?_, ?_⟩, ?_⟩,
        (hc hG₀).2.trans (Set.subset_sUnion_of_mem hG₀)⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · rintro a b ⟨G₁, hG₁, ha⟩ ⟨G₂, hG₂, hb⟩
        rcases hch.total hG₁ hG₂ with h | h
        · exact ⟨G₂, hG₂, (hc hG₂).1.1.inf_mem (h ha) hb⟩
        · exact ⟨G₁, hG₁, (hc hG₁).1.1.inf_mem ha (h hb)⟩
      · rintro a b ⟨G, hG, ha⟩ hab
        exact ⟨G, hG, (hc hG).1.1.mem_of_le ha hab⟩
      · rintro ⟨G, hG, hb⟩
        exact (hc hG).1.2 hb)
    F ⟨hF, subset_rfl⟩
  refine ⟨m, ⟨hm.1.1, fun G hG hmG => Set.Subset.antisymm ?_ hmG⟩, hFm⟩
  exact hm.2 ⟨hG, hm.1.2.trans hmG⟩ hmG

/-- The Stone map `s(a) = {U ∈ Ult(B) : a ∈ U}`. -/
def stoneMap (a : B) : Set {U : Set B // IsUltrafilter U} := {U | a ∈ U.1}

/-- **Theorem (Stone's representation theorem).** Let `B` be a Boolean algebra in which each
proper filter lies in an ultrafilter, for example a countable one. Let `X = Ult(B)` and
`s(a) = {U ∈ X : a ∈ U}`. Then `s` is an injective homomorphism from `B` to `𝒫(X)`. So `B` is
isomorphic to the Boolean algebra `s(B)` of subsets of `X`.

In Lean: the hypothesis `hB` is the property of `B`; by `ultrafilter_lemma` it holds for each
Boolean algebra. -/
@[book "thm:bool-stone"]
theorem stone (hB : ∀ F : Set B, IsProperFilter F → ∃ U, IsUltrafilter U ∧ F ⊆ U) :
    Function.Injective (stoneMap (B := B)) ∧
      (∀ a b : B, stoneMap (a ⊔ b) = stoneMap a ∪ stoneMap b) ∧
      (∀ a b : B, stoneMap (a ⊓ b) = stoneMap a ∩ stoneMap b) ∧
      (∀ a : B, stoneMap aᶜ = (stoneMap a)ᶜ) ∧
      stoneMap (⊥ : B) = ∅ ∧ stoneMap (⊤ : B) = Set.univ := by
  have key : ∀ x y : B, ¬ x ≤ y → stoneMap x ≠ stoneMap y := by
    intro x y hxy hs
    have hne : x ⊓ yᶜ ≠ ⊥ := fun h' => hxy (by rwa [← sdiff_eq, sdiff_eq_bot_iff] at h')
    have hP : IsProperFilter {z : B | x ⊓ yᶜ ≤ z} :=
      ⟨⟨le_top, fun ha hb => le_inf ha hb, fun ha hab => ha.trans hab⟩,
        fun h => hne (le_bot_iff.mp h)⟩
    obtain ⟨U, hU, hPU⟩ := hB _ hP
    have hxy' : x ⊓ yᶜ ∈ U := hPU (show x ⊓ yᶜ ∈ {z : B | x ⊓ yᶜ ≤ z} from le_rfl)
    have hx : (⟨U, hU⟩ : {U : Set B // IsUltrafilter U}) ∈ stoneMap x :=
      hU.1.1.mem_of_le hxy' inf_le_left
    have hyc : yᶜ ∈ U := hU.1.1.mem_of_le hxy' inf_le_right
    have hy : y ∈ U := by
      rw [hs] at hx
      exact hx
    exact hU.1.2 (hU.1.1.mem_of_le (hU.1.1.inf_mem hy hyc) inf_compl_eq_bot.le)
  refine ⟨fun a b h => le_antisymm (not_not.mp fun h' => key a b h' h)
    (not_not.mp fun h' => key b a h' h.symm), fun a b => ?_, fun a b => ?_, fun a => ?_, ?_, ?_⟩
  · ext ⟨U, hU⟩
    exact hU.sup_mem_iff
  · ext ⟨U, hU⟩
    exact ⟨fun h => ⟨hU.1.1.mem_of_le h inf_le_left, hU.1.1.mem_of_le h inf_le_right⟩,
      fun h => hU.1.1.inf_mem h.1 h.2⟩
  · ext ⟨U, hU⟩
    change aᶜ ∈ U ↔ a ∉ U
    exact ⟨fun h h' => hU.1.2 (hU.1.1.mem_of_le (hU.1.1.inf_mem h' h) inf_compl_eq_bot.le),
      fun h => (hU.mem_or_compl_mem a).resolve_left h⟩
  · ext ⟨U, hU⟩
    exact ⟨fun h => hU.1.2 h, False.elim⟩
  · ext ⟨U, hU⟩
    exact ⟨fun _ => trivial, fun _ => hU.1.1.top_mem⟩

/-! ### Satisfiability -/

/-- **Definition (The satisfiability problem).** The satisfiability problem, or SAT, asks:
given a finite set `S` of clauses, is there a truth assignment that satisfies each clause of
`S`?

In Lean: the instances with the answer yes. -/
@[book "def:bool-sat"]
def SAT (S : Finset (PropForm σ)) : Prop :=
  (∀ C ∈ S, IsClause C) ∧ Satisfiable (S : Set (PropForm σ))

/-- The number of positive literals of a formula. -/
def posCount : PropForm σ → ℕ
  | var _ => 1
  | disj a b => posCount a + posCount b
  | _ => 0

/-- A clause with at most one positive literal. -/
def IsHornClause (C : PropForm σ) : Prop := IsClause C ∧ posCount C ≤ 1

/-- **Definition (Horn formula).** A Horn formula is a CNF in which each clause has at most one
positive literal. -/
@[book "def:bool-horn"]
inductive IsHorn : PropForm σ → Prop
  | top : IsHorn PropForm.top
  | clause {φ : PropForm σ} : IsHornClause φ → IsHorn φ
  | conj {φ ψ : PropForm σ} : IsHorn φ → IsHorn ψ → IsHorn (PropForm.conj φ ψ)

theorem IsHorn.isCNF {φ : PropForm σ} (h : IsHorn φ) : IsCNF φ := by
  induction h with
  | top => exact .top
  | clause hc => exact .clause hc.1
  | conj _ _ ih₁ ih₂ => exact .conj ih₁ ih₂

end Math3.F2
