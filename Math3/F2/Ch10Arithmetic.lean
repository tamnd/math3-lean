/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.ModelTheory.Skolem
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Definability
import Math3.Core

/-!
# F2 Chapter 10: Peano arithmetic

This module ties the definitions and the main results of Chapter 10 of the volume F2 to Lean.

* The language of arithmetic `{0, S, +, ·, <}`, the standard model `ℕ` and the numerals.
* Robinson arithmetic `Q`, the induction schema and Peano arithmetic `PA`, with a proof that
  `ℕ` is a model of `PA`.
* Bounded formulas and standard elements.
* The existence of a countable nonstandard model of each set of sentences true in `ℕ`, built
  as a countable elementary substructure of an ultrapower of `ℕ`.
* Multiplication is not definable in Presburger arithmetic.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F2

open FirstOrder FirstOrder.Language Cardinal Filter

universe u

/-! ### The language of arithmetic -/

/-- The function symbols of the language of arithmetic, indexed by their arity. -/
inductive PaFunc : ℕ → Type
  /-- The constant symbol `0`. -/
  | zero : PaFunc 0
  /-- The successor symbol `S`. -/
  | succ : PaFunc 1
  /-- The addition symbol `+`. -/
  | add : PaFunc 2
  /-- The multiplication symbol `·`. -/
  | mul : PaFunc 2

/-- The relation symbols of the language of arithmetic, indexed by their arity. -/
inductive PaRel : ℕ → Type
  /-- The order symbol `<`. -/
  | lt : PaRel 2

/-- **Definition (Language of arithmetic).** The language of arithmetic `L_A` has a constant
symbol `0`, a unary function symbol `S`, two binary function symbols `+` and `·`, and a binary
relation symbol `<`.

In Lean: a Mathlib `Language` whose function symbols are `PaFunc` and whose relation symbols
are `PaRel`. -/
@[book "def:pa-language"]
abbrev paLanguage : Language.{0, 0} :=
  ⟨PaFunc, PaRel⟩

/-- A code of each function symbol, used to count the symbols. -/
def PaFunc.code : ∀ {n : ℕ}, PaFunc n → ℕ
  | _, .zero => 0
  | _, .succ => 1
  | _, .add => 2
  | _, .mul => 3

theorem PaFunc.code_injective (n : ℕ) : Function.Injective (@PaFunc.code n) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

instance (n : ℕ) : Countable (PaFunc n) :=
  (PaFunc.code_injective n).countable

instance (n : ℕ) : Countable (PaRel n) := by
  refine Function.Injective.countable (f := fun _ : PaRel n => ()) ?_
  intro a b _
  cases a
  cases b
  rfl

/-- The language of arithmetic is countable. -/
theorem paLanguage_card_le : paLanguage.card ≤ ℵ₀ := by
  have : Countable paLanguage.Symbols := by
    change Countable ((Σ l, PaFunc l) ⊕ (Σ l, PaRel l))
    infer_instance
  exact Cardinal.mk_le_aleph0_iff.2 this

/-! ### The standard model -/

/-- The interpretation of the function symbols in `ℕ`. -/
def paFunMap : ∀ {n : ℕ}, PaFunc n → (Fin n → ℕ) → ℕ
  | _, .zero, _ => 0
  | _, .succ, v => v 0 + 1
  | _, .add, v => v 0 + v 1
  | _, .mul, v => v 0 * v 1

/-- The interpretation of the relation symbols in `ℕ`. -/
def paRelMap : ∀ {n : ℕ}, PaRel n → (Fin n → ℕ) → Prop
  | _, .lt, v => v 0 < v 1

/-- **Definition (Standard model).** The standard model of arithmetic is the `L_A`-structure
`(ℕ, 0, S, +, ·, <)`, in which `S(n) = n + 1` and the other symbols have their usual meaning.

In Lean: a Mathlib `Structure` of `paLanguage` on `ℕ`, declared as an instance. -/
@[book "def:pa-standard-model"]
instance paStandardModel : paLanguage.Structure ℕ where
  funMap f v := paFunMap f v
  RelMap r v := paRelMap r v

/-! ### Terms and numerals -/

/-- The term `0`. -/
def paZero {β : Type u} : paLanguage.Term β :=
  Term.func (L := paLanguage) PaFunc.zero ![]

/-- The term `S(t)`. -/
def paSucc {β : Type u} (t : paLanguage.Term β) : paLanguage.Term β :=
  Term.func (L := paLanguage) PaFunc.succ ![t]

/-- The term `t + s`. -/
def paAdd {β : Type u} (t s : paLanguage.Term β) : paLanguage.Term β :=
  Term.func (L := paLanguage) PaFunc.add ![t, s]

/-- The term `t · s`. -/
def paMul {β : Type u} (t s : paLanguage.Term β) : paLanguage.Term β :=
  Term.func (L := paLanguage) PaFunc.mul ![t, s]

/-- The formula `t < s`. -/
def paLt {β : Type u} {n : ℕ} (t s : paLanguage.Term (β ⊕ Fin n)) :
    paLanguage.BoundedFormula β n :=
  Relations.boundedFormula₂ (L := paLanguage) PaRel.lt t s

/-- **Definition (Numeral).** For each `n ∈ ℕ` the numeral `n̄` is the closed term with
`0̄ = 0` and `(n + 1)‾ = S(n̄)`.

In Lean: a term of `paLanguage` with no variables, that is with variables in `Empty`. -/
@[book "def:pa-numeral"]
def paNumeral : ℕ → paLanguage.Term Empty
  | 0 => paZero
  | n + 1 => paSucc (paNumeral n)

/-- In `ℕ` the numeral `n̄` has the value `n`. -/
theorem realize_paNumeral_nat (n : ℕ) (v : Empty → ℕ) : (paNumeral n).realize v = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

/-! ### Robinson arithmetic and Peano arithmetic -/

/-- Q1: `∀x S(x) ≠ 0`. -/
def paQ1 : paLanguage.Sentence := ∀' ∼(paSucc &0 =' paZero)

/-- Q2: `∀x ∀y (S(x) = S(y) → x = y)`. -/
def paQ2 : paLanguage.Sentence := ∀' ∀' ((paSucc &0 =' paSucc &1) ⟹ (&0 =' &1))

/-- Q3: `∀x (x ≠ 0 → ∃y x = S(y))`. -/
def paQ3 : paLanguage.Sentence := ∀' (∼(&0 =' paZero) ⟹ ∃' (&0 =' paSucc &1))

/-- Q4: `∀x x + 0 = x`. -/
def paQ4 : paLanguage.Sentence := ∀' (paAdd &0 paZero =' &0)

/-- Q5: `∀x ∀y x + S(y) = S(x + y)`. -/
def paQ5 : paLanguage.Sentence := ∀' ∀' (paAdd &0 (paSucc &1) =' paSucc (paAdd &0 &1))

/-- Q6: `∀x x · 0 = 0`. -/
def paQ6 : paLanguage.Sentence := ∀' (paMul &0 paZero =' paZero)

/-- Q7: `∀x ∀y x · S(y) = x · y + x`. -/
def paQ7 : paLanguage.Sentence := ∀' ∀' (paMul &0 (paSucc &1) =' paAdd (paMul &0 &1) &0)

/-- Q8: `∀x ∀y (x < y ↔ ∃z x + S(z) = y)`. -/
def paQ8 : paLanguage.Sentence := ∀' ∀' (paLt &0 &1 ⇔ ∃' (paAdd &0 (paSucc &2) =' &1))

/-- **Definition (Robinson arithmetic).** Robinson arithmetic `Q` is the set of the universal
closures of the eight formulas Q1 to Q8: `S(x) ≠ 0`; `S(x) = S(y) → x = y`;
`x ≠ 0 → ∃y (x = S(y))`; `x + 0 = x`; `x + S(y) = S(x + y)`; `x · 0 = 0`;
`x · S(y) = x · y + x`; `x < y ↔ ∃z (x + S(z) = y)`.

In Lean: a set of eight sentences of `paLanguage`, written with Mathlib's notation for bounded
formulas, in which `&i` is the `i`-th bound variable. -/
@[book "def:pa-robinson"]
def robinsonQ : paLanguage.Theory :=
  {paQ1, paQ2, paQ3, paQ4, paQ5, paQ6, paQ7, paQ8}

/-- The standard model `ℕ` is a model of `Q`. -/
theorem nat_model_robinsonQ : ℕ ⊨ robinsonQ := by
  rw [Theory.model_iff]
  intro φ hφ
  simp only [robinsonQ, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (fun x h => Nat.succ_ne_zero x h : ∀ x : ℕ, x + 1 = 0 → False)
  · exact (fun x y h => Nat.succ_injective h : ∀ x y : ℕ, x + 1 = y + 1 → x = y)
  · intro x hx
    rw [BoundedFormula.realize_ex]
    have hx' : x ≠ 0 := hx
    exact ⟨x - 1, (by omega : x = x - 1 + 1)⟩
  · exact (fun x => Nat.add_zero x : ∀ x : ℕ, x + 0 = x)
  · exact (fun x y => Nat.add_succ x y : ∀ x y : ℕ, x + (y + 1) = x + y + 1)
  · exact (fun x => Nat.mul_zero x : ∀ x : ℕ, x * 0 = 0)
  · exact (fun x y => Nat.mul_succ x y : ∀ x y : ℕ, x * (y + 1) = x * y + x)
  · intro x y
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex]
    exact (⟨fun h => ⟨y - x - 1, by omega⟩, fun ⟨z, hz⟩ => by omega⟩ :
      x < y ↔ ∃ z : ℕ, x + (z + 1) = y)

/-- **Definition (Induction schema).** Let `φ(x, y₁, …, yₘ)` be a formula. Its induction axiom
`I_φ` is the sentence `∀y₁ ⋯ ∀yₘ ((φ(0, y) ∧ ∀x (φ(x, y) → φ(S(x), y))) → ∀x φ(x, y))`. The
induction schema is the set of the sentences `I_φ` for all formulas `φ`.

In Lean: `φ` is a formula with free variables in `Fin m ⊕ Unit`, where `Sum.inl i` is `yᵢ` and
`Sum.inr ()` is `x`. Mathlib's `Formula.iAlls` takes universal closures, and
`BoundedFormula.subst` substitutes terms for free variables. -/
@[book "def:pa-induction-schema"]
noncomputable def paInductionAxiom {m : ℕ} (φ : paLanguage.Formula (Fin m ⊕ Unit)) :
    paLanguage.Sentence :=
  let φ0 : paLanguage.Formula (Fin m) := φ.subst (Sum.elim Term.var fun _ => paZero)
  let φS : paLanguage.Formula (Fin m ⊕ Unit) :=
    φ.subst (Sum.elim (fun i => Term.var (Sum.inl i)) fun _ => paSucc (Term.var (Sum.inr ())))
  let body : paLanguage.Formula (Fin m) :=
    (φ0 ⊓ (φ.imp φS).iAlls Unit).imp (φ.iAlls Unit)
  (body.relabel (Sum.inr : Fin m → Empty ⊕ Fin m)).iAlls (Fin m)

/-- The induction schema, the set of all induction axioms. -/
noncomputable def paInductionSchema : paLanguage.Theory :=
  {σ | ∃ (m : ℕ) (φ : paLanguage.Formula (Fin m ⊕ Unit)), σ = paInductionAxiom φ}

/-- **Definition (Peano arithmetic).** Peano arithmetic `PA` consists of the axioms of `Q` and
the induction schema.

In Lean: the union of `robinsonQ` and `paInductionSchema`. -/
@[book "def:pa-peano-arithmetic"]
noncomputable def peanoArithmetic : paLanguage.Theory :=
  robinsonQ ∪ paInductionSchema

/-- The induction principle for one formula in `ℕ`, with the parameters fixed to `v`. -/
theorem nat_realize_induction {m : ℕ} (φ : paLanguage.Formula (Fin m ⊕ Unit)) (v : Fin m → ℕ)
    (h0 : Formula.Realize (φ.subst (Sum.elim Term.var fun _ => paZero)) v)
    (hS : ∀ n : ℕ, φ.Realize (Sum.elim v fun _ => n) →
      Formula.Realize (φ.subst (Sum.elim (fun i => Term.var (Sum.inl i))
        fun _ => paSucc (Term.var (Sum.inr ())))) (Sum.elim v fun _ => n))
    (n : ℕ) : φ.Realize (Sum.elim v fun _ => n) := by
  induction n with
  | zero =>
    have h := BoundedFormula.realize_subst.1 h0
    have e : (fun a : Fin m ⊕ Unit => (Sum.elim Term.var (fun _ => paZero) a :
        paLanguage.Term (Fin m)).realize v) = Sum.elim v fun _ => 0 := by
      funext a
      rcases a with a | a <;> rfl
    rw [e] at h
    exact h
  | succ n ih =>
    have h := BoundedFormula.realize_subst.1 (hS n ih)
    have e : (fun a : Fin m ⊕ Unit => (Sum.elim (fun i => Term.var (Sum.inl i))
        (fun _ => paSucc (Term.var (Sum.inr ()))) a :
        paLanguage.Term (Fin m ⊕ Unit)).realize (Sum.elim v fun _ => n)) =
        Sum.elim v fun _ => n + 1 := by
      funext a
      rcases a with a | a <;> rfl
    rw [e] at h
    exact h

/-- Each induction axiom is true in `ℕ`. -/
theorem nat_realize_paInductionAxiom {m : ℕ} (φ : paLanguage.Formula (Fin m ⊕ Unit)) :
    ℕ ⊨ paInductionAxiom φ := by
  simp only [paInductionAxiom, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
    Formula.realize_imp, Formula.realize_inf]
  intro ys ⟨h0, hS⟩ i
  exact nat_realize_induction φ _ h0 (fun n hn => hS (fun _ => n) hn) (i ())

/-- The standard model `ℕ` is a model of `PA`. -/
theorem nat_model_peanoArithmetic : ℕ ⊨ peanoArithmetic := by
  rw [Theory.model_iff]
  rintro φ (hφ | ⟨m, ψ, rfl⟩)
  · have h := nat_model_robinsonQ
    rw [Theory.model_iff] at h
    exact h φ hφ
  · exact nat_realize_paInductionAxiom ψ

/-- **Definition (Bounded formula).** The bounded formulas, or `Δ₀` formulas, form the least
set of formulas that contains the atomic formulas and is closed under the connectives and under
the bounded quantifiers `∀x < t` and `∃x < t`.

In Lean: an inductive predicate on Mathlib's bounded formulas of `paLanguage`. The connectives
are `⊥` and `→`, from which the others are built, and `∀x < t` is `∀x (x < t → φ)`, where the
new variable `x` does not occur in `t`. The quantifier `∃x < t` is `¬∀x < t ¬`. -/
@[book "def:pa-delta-zero"]
inductive PaDeltaZero {α : Type u} : ∀ {n : ℕ}, paLanguage.BoundedFormula α n → Prop
  /-- The formula `⊥` is bounded. -/
  | falsum {n : ℕ} : PaDeltaZero (BoundedFormula.falsum : paLanguage.BoundedFormula α n)
  /-- Each equation is bounded. -/
  | equal {n : ℕ} (t s : paLanguage.Term (α ⊕ Fin n)) : PaDeltaZero (t.bdEqual s)
  /-- Each formula `t < s` is bounded. -/
  | lt {n : ℕ} (t s : paLanguage.Term (α ⊕ Fin n)) : PaDeltaZero (paLt t s)
  /-- The bounded formulas are closed under `→`. -/
  | imp {n : ℕ} {φ ψ : paLanguage.BoundedFormula α n} :
      PaDeltaZero φ → PaDeltaZero ψ → PaDeltaZero (φ.imp ψ)
  /-- The bounded formulas are closed under `∀x < t`. -/
  | ball {n : ℕ} (t : paLanguage.Term (α ⊕ Fin n)) {φ : paLanguage.BoundedFormula α (n + 1)} :
      PaDeltaZero φ →
      PaDeltaZero (∀' (paLt (Term.var (Sum.inr (Fin.last n)))
        (t.relabel (Sum.map id Fin.castSucc)) ⟹ φ))

/-! ### Nonstandard models -/

/-- **Definition (Standard element).** Let `M` be a model of `PA`. An element of `M` is standard
when it is the value of a numeral, and nonstandard otherwise. The model is nonstandard when it
has a nonstandard element.

In Lean: the predicate makes sense in each structure of `paLanguage`. -/
@[book "def:pa-standard-element"]
def PaIsStandard (M : Type u) [paLanguage.Structure M] (a : M) : Prop :=
  ∃ n : ℕ, (paNumeral n).realize (Empty.elim : Empty → M) = a

/-- Each element of `ℕ` is standard. -/
theorem nat_isStandard (a : ℕ) : PaIsStandard ℕ a :=
  ⟨a, realize_paNumeral_nat a _⟩

/-- The ultrapower of `ℕ` by a nonprincipal ultrafilter. -/
abbrev PaUltrapower : Type :=
  ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product fun _ : ℕ => ℕ

/-- Two elements of the ultrapower are equal when they agree on a set of the ultrafilter. -/
theorem paUltrapower_eq_iff (f g : ℕ → ℕ) :
    ((f : PaUltrapower) = (g : PaUltrapower)) ↔
      ∀ᶠ a in (Filter.hyperfilter ℕ : Filter ℕ), f a = g a := by
  have h := Ultraproduct.realize_formula_cast (M := fun _ : ℕ => ℕ) (u := Filter.hyperfilter ℕ)
    ((Term.var 0).equal (Term.var 1) : paLanguage.Formula (Fin 2)) ![f, g]
  simp only [Formula.realize_equal, Term.realize_var] at h
  exact h

/-- In the ultrapower the numeral `n̄` is the class of the constant sequence `n`. -/
theorem paUltrapower_numeral (n : ℕ) :
    (paNumeral n).realize (Empty.elim : Empty → PaUltrapower) =
      ((fun _ => n : ℕ → ℕ) : PaUltrapower) := by
  have h := Ultraproduct.term_realize_cast (M := fun _ : ℕ => ℕ)
    (u := Filter.hyperfilter ℕ) (Empty.elim : Empty → ℕ → ℕ) (paNumeral n)
  have hv : (Empty.elim : Empty → PaUltrapower) =
      fun i => ((Empty.elim i : ℕ → ℕ) : PaUltrapower) := Subsingleton.elim _ _
  have hn : (fun a : ℕ => (paNumeral n).realize fun i : Empty => (Empty.elim i : ℕ → ℕ) a) =
      fun _ => n :=
    funext fun _ => realize_paNumeral_nat n _
  exact (congrArg (fun v : Empty → PaUltrapower => (paNumeral n).realize v) hv).trans
    (h.trans (congrArg (fun f : ℕ → ℕ => (f : PaUltrapower)) hn))

/-- **Theorem (Nonstandard models exist).** Let `T` be a set of sentences of `L_A` that are
true in `ℕ`, for instance `PA` or `Th(ℕ)`. Then `T` has a countable nonstandard model.

In Lean: the model is a countable elementary substructure, from Mathlib's
`exists_elementarySubstructure_card_eq`, of the ultrapower of `ℕ` by a nonprincipal
ultrafilter. By Łoś's theorem the ultrapower is a model of `T`, and the class of the identity
sequence is not the value of any numeral. -/
@[book "thm:pa-nonstandard-exists"]
theorem pa_nonstandard_exists (T : paLanguage.Theory) (hT : ℕ ⊨ T) :
    ∃ M : Theory.ModelType.{0, 0, 0} T, Countable M ∧ ∃ c : M, ¬ PaIsStandard M c := by
  have hP : PaUltrapower ⊨ T := by
    rw [Theory.model_iff] at hT ⊢
    intro φ hφ
    exact (Ultraproduct.sentence_realize φ).2 (Eventually.of_forall fun _ => hT φ hφ)
  have hc : ∀ n : ℕ, (paNumeral n).realize (Empty.elim : Empty → PaUltrapower) ≠
      ((id : ℕ → ℕ) : PaUltrapower) := by
    intro n h
    rw [paUltrapower_numeral] at h
    have hev := (paUltrapower_eq_iff _ _).1 h
    have hne : ∀ᶠ a in (Filter.hyperfilter ℕ : Filter ℕ), a ≠ n :=
      (Set.finite_singleton n).compl_mem_hyperfilter
    obtain ⟨a, h1, h2⟩ := (hev.and hne).exists
    exact h2 h1.symm
  have hinj : Function.Injective fun n : ℕ => ((fun _ => n : ℕ → ℕ) : PaUltrapower) := by
    intro n m h
    exact eventually_const.1 ((paUltrapower_eq_iff _ _).1 h)
  have : Infinite PaUltrapower := Infinite.of_injective _ hinj
  obtain ⟨S, hS, hcard⟩ := exists_elementarySubstructure_card_eq paLanguage
    ({((id : ℕ → ℕ) : PaUltrapower)} : Set PaUltrapower) (ℵ₀ : Cardinal.{0}) le_rfl
    (Cardinal.lift_le.2 (Set.finite_singleton _).lt_aleph0.le)
    (Cardinal.lift_le.2 paLanguage_card_le)
    (Cardinal.lift_le.2 (Cardinal.aleph0_le_mk PaUltrapower))
  have hcS : ((id : ℕ → ℕ) : PaUltrapower) ∈ S := hS (Set.mem_singleton _)
  have : Nonempty S := ⟨⟨_, hcS⟩⟩
  have hcount : Countable S := Cardinal.mk_le_aleph0_iff.1 (Cardinal.lift_le.1 hcard.le)
  refine ⟨Theory.ModelType.of T S, hcount, ⟨_, hcS⟩, ?_⟩
  rintro ⟨n, hn⟩
  change (paNumeral n).realize (Empty.elim : Empty → S) = ⟨_, hcS⟩ at hn
  have h1 : (paNumeral n).realize (S.subtype ∘ (Empty.elim : Empty → S)) =
      S.subtype ((paNumeral n).realize (Empty.elim : Empty → S)) :=
    HomClass.realize_term S.subtype
  rw [hn] at h1
  exact hc n ((congrArg (fun v : Empty → PaUltrapower => (paNumeral n).realize v)
    (Subsingleton.elim _ _)).trans h1)

/-- `PA` has a countable nonstandard model. -/
theorem pa_has_nonstandard_model :
    ∃ M : Theory.ModelType.{0, 0, 0} peanoArithmetic,
      Countable M ∧ ∃ c : M, ¬ PaIsStandard M c :=
  pa_nonstandard_exists peanoArithmetic nat_model_peanoArithmetic

/-! ### Presburger arithmetic -/

/-- **Proposition (Multiplication is not definable from addition).** No formula `φ(x, y, z)` of
the language of Presburger arithmetic defines the set `{(x, y, z) ∈ ℕ³ : x · y = z}` in
`(ℕ, 0, S, +, <)`.

In Lean: Mathlib's `presburger.mul_not_definable`, which allows parameters from any set `A`.
Mathlib's language `Language.presburger` has the symbols `0`, `1` and `+`. They define the same
sets as `0`, `S`, `+` and `<`, since `S(x) = x + 1` and `x < y ↔ ∃z (x + z + 1 = y)`. A point
of `ℕ³` is a map `v : Fin 3 → ℕ`, and the set is written `v 0 = v 1 * v 2`. -/
@[book "prop:pa-mul-not-definable"]
theorem pa_mul_not_definable (A : Set ℕ) :
    ¬ A.Definable Language.presburger {v : Fin 3 → ℕ | v 0 = v 1 * v 2} :=
  presburger.mul_not_definable

end Math3.F2
