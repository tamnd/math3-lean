/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch01Structures

/-!
# F8 Chapter 1: imaginary elements

This module defines the language `L^eq`, the structure `M^eq` and the theory `T^eq` of Chapter 1
of the volume F8, and it proves that formulas on classes are formulas on representatives.

* `MstrEq T` is the set `𝓔` of the formulas that define an equivalence relation in each model
  of `T`.
* `mstrEqLang T` is `L^eq`, and `MstrEqStr T M` is the universe of `M^eq`.
* `mstrEqTheory T` is `T^eq`. The theorem `mstr_eqTheory_iff` says in words of the structure what
  its sentences say.
* `MstrRealPart T K` is the real part of a model `K` of `T^eq`.

The proof of the proposition follows the book. The variables have positions: a sort in a finite
set `F` of sorts, or outside with a number. The book first makes the terms short with new
quantifiers. In Lean a term gets its position and its representatives directly (`mstrEval`), so
this step is not needed.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Function

universe u v u' w w'

/-! ### Definable equivalence relations -/

section Relations

variable {L : Language.{u, v}}

/-- A formula with new names for its variables, with the values of the variables given. -/
theorem mstr_relabel_iff {M : Type w} [L.Structure M] {α β : Type*} {φ : L.Formula α}
    {g : α → β} {x : β → M} {y : α → M} (h : ∀ a, x (g a) = y a) :
    (φ.relabel g).Realize x ↔ φ.Realize y :=
  Formula.realize_relabel.trans (iff_of_eq (congrArg φ.Realize (funext h)))

/-- The set `𝓔` of the `L`-formulas `ε(x, y)` without parameters, with `n`-tuples `x` and `y` for
some `n ≥ 1`, that define an equivalence relation on the `n`-tuples in each model of `T`.

It is enough to ask this for the models in one universe of types; the lemma `mstr_rel_equiv`
gives it for all models. -/
structure MstrEq (T : L.Theory) where
  /-- The length of the tuples. -/
  n : ℕ
  /-- The tuples are not empty. -/
  pos : 0 < n
  /-- The formula `ε(x, y)`. -/
  ε : L.Formula (Fin n ⊕ Fin n)
  /-- In each model of `T` it defines an equivalence relation. -/
  equivalence : ∀ M : Theory.ModelType.{u, v, max u v} T,
    Equivalence fun x y : Fin n → M => ε.Realize (Sum.elim x y)

variable {T : L.Theory}

/-- The relation `E` of `ε` on the `n`-tuples of a structure `M`. -/
def MstrEq.Rel (E : MstrEq T) (M : Type w) [L.Structure M] (x y : Fin E.n → M) : Prop :=
  E.ε.Realize (Sum.elim x y)

/-- `E` is an equivalence relation on the `n`-tuples of each model of `T`. -/
theorem mstr_rel_equiv (E : MstrEq T) (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M] :
    Equivalence (E.Rel M) := by
  have h1 : T ⊨ᵇ E.ε.relabel (Sum.elim id id : Fin E.n ⊕ Fin E.n → Fin E.n) :=
    Theory.models_formula_iff.2 fun N x =>
      (mstr_relabel_iff (y := Sum.elim x x) (by rintro (i | i) <;> rfl)).2
        ((E.equivalence N).refl x)
  have h2 : T ⊨ᵇ Formula.imp E.ε (E.ε.relabel Sum.swap) :=
    Theory.models_formula_iff.2 fun N x => Formula.realize_imp.2 fun h =>
      (mstr_relabel_iff (y := Sum.elim (x ∘ Sum.inr) (x ∘ Sum.inl))
        (by rintro (i | i) <;> rfl)).2 ((E.equivalence N).symm
          (x := x ∘ Sum.inl) (y := x ∘ Sum.inr) (by rwa [Sum.elim_comp_inl_inr]))
  let g : Fin 3 → Fin 3 → Fin E.n ⊕ Fin E.n → Fin 3 × Fin E.n := fun a b =>
    Sum.elim (fun i => (a, i)) fun i => (b, i)
  have h3 : T ⊨ᵇ Formula.imp (E.ε.relabel (g 0 1))
      (Formula.imp (E.ε.relabel (g 1 2)) (E.ε.relabel (g 0 2))) :=
    Theory.models_formula_iff.2 fun N x => by
      have key : ∀ a b, (E.ε.relabel (g a b)).Realize x ↔
          E.ε.Realize (Sum.elim (fun i => x (a, i)) fun i => x (b, i)) := fun a b =>
        mstr_relabel_iff (by rintro (i | i) <;> rfl)
      rw [Formula.realize_imp, Formula.realize_imp, key, key, key]
      exact fun h h' => (E.equivalence N).trans h h'
  refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h h' => ?_⟩
  · exact (mstr_relabel_iff (by rintro (i | i) <;> rfl)).1 (h1.realize_formula M (v := x))
  · exact (mstr_relabel_iff (by rintro (i | i) <;> rfl)).1
      (Formula.realize_imp.1 (h2.realize_formula M (v := Sum.elim x y)) h)
  · have key : ∀ a b, (E.ε.relabel (g a b)).Realize (fun p : Fin 3 × Fin E.n =>
        (![x, y, z] p.1) p.2) ↔ E.ε.Realize (Sum.elim (![x, y, z] a) (![x, y, z] b)) :=
      fun a b => mstr_relabel_iff (by rintro (i | i) <;> rfl)
    have h4 := h3.realize_formula M (v := fun p : Fin 3 × Fin E.n => (![x, y, z] p.1) p.2)
    rw [Formula.realize_imp, Formula.realize_imp, key, key, key] at h4
    exact h4 h h'

/-- The equality of `(n + 1)`-tuples is in `𝓔`. So `𝓔` is infinite. -/
noncomputable def mstrEqTuple (T : L.Theory) (n : ℕ) : MstrEq T where
  n := n + 1
  pos := n.succ_pos
  ε := Formula.iInf fun i : Fin (n + 1) =>
    Term.equal (Term.var (Sum.inl i)) (Term.var (Sum.inr i))
  equivalence := fun M => by
    have h : (fun x y : Fin (n + 1) → M => (Formula.iInf fun i : Fin (n + 1) =>
        (Term.equal (Term.var (Sum.inl i)) (Term.var (Sum.inr i)) :
          L.Formula (Fin (n + 1) ⊕ Fin (n + 1)))).Realize (Sum.elim x y)) = Eq := by
      funext x y
      rw [Formula.realize_iInf, funext_iff]
      exact propext (forall_congr' fun i => Formula.realize_equal)
    rw [h]
    exact eq_equivalence

end Relations

/-! ### The language and the structure -/

section EqStructure

variable {L : Language.{u, v}}

/-- The function symbols of `L^eq`: the symbols of `L` and a symbol `π_E` for each `E ∈ 𝓔`. -/
inductive MstrEqFunctions (T : L.Theory) : ℕ → Type (max u v)
  /-- A function symbol of `L`. -/
  | old {n : ℕ} (f : L.Functions n) : MstrEqFunctions T n
  /-- The symbol `π_E`, with as many places as the tuples of `E` have entries. -/
  | proj (E : MstrEq T) : MstrEqFunctions T E.n

/-- The relation symbols of `L^eq`: the symbols of `L`, the predicate `P` (the sort `none`) and a
predicate `P_E` for each `E ∈ 𝓔` (the sort `some E`). -/
inductive MstrEqRelations (T : L.Theory) : ℕ → Type (max u v)
  /-- A relation symbol of `L`. -/
  | old {n : ℕ} (R : L.Relations n) : MstrEqRelations T n
  /-- The predicate of a sort. -/
  | sort (s : Option (MstrEq T)) : MstrEqRelations T 1

/-- **Definition (The language of the imaginary elements).** The language `L^eq` is `L` with a new
unary predicate `P` and, for each `E ∈ 𝓔` on `n`-tuples, a new unary predicate `P_E` and a new
`n`-ary function symbol `π_E`.

Partial: The structure `M^eq` and the imaginary elements are left out here; they are `MstrEqStr` for
the universe, `mstrEqStructure` for the symbols and `MstrIsImaginary`. -/
@[book "def:mstr-eq"]
def mstrEqLang (T : L.Theory) : Language.{max u v, max u v} :=
  ⟨MstrEqFunctions T, MstrEqRelations T⟩

/-- `L` is a part of `L^eq`. -/
def mstrOld (T : L.Theory) : L →ᴸ mstrEqLang T where
  onFunction := fun _ f => MstrEqFunctions.old f
  onRelation := fun _ R => MstrEqRelations.old R

variable (T : L.Theory)

/-- **Definition (The universe of `M^eq`).** The universe is the disjoint union of `M` and of the
sets `Mⁿ / E` for all `E ∈ 𝓔`.

Partial: The language `L^eq`, the meaning of its symbols in parts 2 to 4 and the imaginary elements
are left out here; they are `mstrEqLang`, `mstrEqStructure` and `MstrIsImaginary`. -/
@[book "def:mstr-eq"]
def MstrEqStr (M : Type w) [L.Structure M] : Type (max u v w) :=
  M ⊕ Σ E : MstrEq T, Quot (E.Rel M)

variable {M : Type w} [L.Structure M]

/-- The real element of `M^eq` that is given by `m ∈ M`. -/
def mstrInl (m : M) : MstrEqStr T M :=
  Sum.inl m

variable {T}

/-- The class `a / E`, as an element of `M^eq`. -/
def mstrCls (E : MstrEq T) (a : Fin E.n → M) : MstrEqStr T M :=
  Sum.inr ⟨E, Quot.mk _ a⟩

/-- **Definition (Imaginary elements).** An imaginary element of `M` is an element `a / E` of
`M^eq`.

Partial: The language `L^eq` and the structure `M^eq` are left out here; they are `mstrEqLang`,
`MstrEqStr` and `mstrEqStructure`. -/
@[book "def:mstr-eq"]
def MstrIsImaginary (e : MstrEqStr T M) : Prop :=
  ∃ (E : MstrEq T) (a : Fin E.n → M), e = mstrCls E a

theorem mstr_inl_injective : Injective (mstrInl T : M → MstrEqStr T M) :=
  Sum.inl_injective

theorem mstr_inl_ne_cls (m : M) (E : MstrEq T) (a : Fin E.n → M) : mstrInl T m ≠ mstrCls E a :=
  fun h => nomatch h

theorem mstr_cls_sort {E E' : MstrEq T} {a : Fin E.n → M} {a' : Fin E'.n → M}
    (h : mstrCls E a = mstrCls E' a') : E = E' :=
  congrArg Sigma.fst (Sum.inr_injective h)

theorem mstr_cls_eq_iff [M ⊨ T] [Nonempty M] (E : MstrEq T) (a b : Fin E.n → M) :
    mstrCls E a = mstrCls E b ↔ E.Rel M a b := by
  rw [← (mstr_rel_equiv E M).quot_mk_eq_iff]
  constructor
  · intro h
    exact eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2
  · intro h
    exact congrArg (fun q => (Sum.inr ⟨E, q⟩ : MstrEqStr T M)) h

theorem mstr_pos_of_not_real {n : ℕ} {x : Fin n → MstrEqStr T M}
    (h : ¬∃ a : Fin n → M, x = mstrInl T ∘ a) : 0 < n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact absurd ⟨fun i => i.elim0, funext fun i => i.elim0⟩ h
  · exact hn

/-- The functions of `M^eq` on real tuples. -/
def mstrRealFun : ∀ {n : ℕ}, MstrEqFunctions T n → (Fin n → M) → MstrEqStr T M
  | _, .old f, a => mstrInl T (Structure.funMap f a)
  | _, .proj E, a => mstrCls E a

open Classical in
/-- The functions of `M^eq`: if not all arguments are real, the value is the first argument. -/
noncomputable def mstrEqFun {n : ℕ} (f : MstrEqFunctions T n) (x : Fin n → MstrEqStr T M) :
    MstrEqStr T M :=
  if h : ∃ a : Fin n → M, x = mstrInl T ∘ a then mstrRealFun f h.choose
  else x ⟨0, mstr_pos_of_not_real h⟩

/-- The relations of `M^eq`: a relation of `L` is false if not all arguments are real. -/
def mstrEqRel : ∀ {n : ℕ}, MstrEqRelations T n → (Fin n → MstrEqStr T M) → Prop
  | _, .old R, x => ∃ a, x = mstrInl T ∘ a ∧ Structure.RelMap R a
  | _, .sort none, x => ∃ m, x 0 = mstrInl T m
  | _, .sort (some E), x => ∃ a, x 0 = mstrCls E a

/-- **Definition (The structure `M^eq`).** For a model `M` of `T` let `M^eq` be this
`L^eq`-structure.

1. The universe is the disjoint union of `M` and of the sets `Mⁿ / E` for all `E ∈ 𝓔`.
2. `P` is `M` and `P_E` is `Mⁿ / E`. For `a ∈ Mⁿ`, `π_E(a) = a / E`.
3. The symbols of `L` have on `M` the same meaning as in `M`.
4. If not all arguments lie in `M`, a relation symbol of `L` is false, and a function symbol of
   `L` or `π_E` returns its first argument.

Partial: The language `L^eq`, the universe in part 1 and the imaginary elements are left out here as
separate notions; they are `mstrEqLang`, `MstrEqStr` and `MstrIsImaginary`. -/
@[book "def:mstr-eq"]
noncomputable instance mstrEqStructure : (mstrEqLang T).Structure (MstrEqStr T M) where
  funMap := fun {_} f x => mstrEqFun f x
  RelMap := fun {_} R x => mstrEqRel R x

theorem mstr_eqFun_real {n : ℕ} (f : MstrEqFunctions T n) (a : Fin n → M) :
    mstrEqFun f (mstrInl T ∘ a) = mstrRealFun f a := by
  have h : ∃ b : Fin n → M, mstrInl T ∘ a = mstrInl T ∘ b := ⟨a, rfl⟩
  rw [mstrEqFun, dite_eq_left h]
  exact congrArg (mstrRealFun f) (mstr_inl_injective.comp_left h.choose_spec).symm

theorem mstr_eqFun_first {n : ℕ} (f : MstrEqFunctions T n) (x : Fin n → MstrEqStr T M)
    (hn : 0 < n) (h : ¬∃ a : Fin n → M, x = mstrInl T ∘ a) : mstrEqFun f x = x ⟨0, hn⟩ :=
  dite_eq_right h

end EqStructure

/-! ### The theory `T^eq` -/

section EqTheory

variable {L : Language.{u, v}} (T : L.Theory)

/-- The element `k` is in the sort `s`: in `P` for `s = none`, in `P_E` for `s = some E`. -/
def mstrSort {K : Type w} [(mstrEqLang T).Structure K] (s : Option (MstrEq T)) (k : K) : Prop :=
  Structure.RelMap (L := mstrEqLang T) (MstrEqRelations.sort s) fun _ => k

variable {T}

/-- The value of the function `π_E`. -/
def mstrProj {K : Type w} [(mstrEqLang T).Structure K] (E : MstrEq T) (x : Fin E.n → K) : K :=
  Structure.funMap (L := mstrEqLang T) (MstrEqFunctions.proj E) x

/-- The formula that says that `t` is in the sort `s`. -/
def mstrSortF {β : Type*} (s : Option (MstrEq T)) (t : (mstrEqLang T).Term β) :
    (mstrEqLang T).Formula β :=
  Relations.formula (MstrEqRelations.sort s : (mstrEqLang T).Relations 1) fun _ => t

/-- The formula that says that the variables `g i` are in the sort `P`. -/
noncomputable def mstrRealF {β : Type*} {n : ℕ} (g : Fin n → β) : (mstrEqLang T).Formula β :=
  Formula.iInf fun i => mstrSortF none (Term.var (g i))

theorem mstr_realize_sortF {K : Type w} [(mstrEqLang T).Structure K] {β : Type*}
    {s : Option (MstrEq T)} {t : (mstrEqLang T).Term β} {x : β → K} :
    (mstrSortF s t).Realize x ↔ mstrSort T s (t.realize x) :=
  Formula.realize_rel

theorem mstr_realize_realF {K : Type w} [(mstrEqLang T).Structure K] {β : Type*} {n : ℕ}
    {g : Fin n → β} {x : β → K} :
    (mstrRealF g : (mstrEqLang T).Formula β).Realize x ↔ ∀ i, mstrSort T none (x (g i)) :=
  Formula.realize_iInf.trans (forall_congr' fun _ => mstr_realize_sortF)

/-- The `L^eq`-formula that is an `L`-formula with all quantifiers restricted to `P`. -/
def mstrRestrict {β : Type*} : ∀ {n : ℕ}, L.BoundedFormula β n →
    (mstrEqLang T).BoundedFormula β n
  | _, .falsum => .falsum
  | _, .equal t t' => .equal ((mstrOld T).onTerm t) ((mstrOld T).onTerm t')
  | _, .rel R ts => .rel ((mstrOld T).onRelation R) fun i => (mstrOld T).onTerm (ts i)
  | _, .imp φ ψ => .imp (mstrRestrict φ) (mstrRestrict ψ)
  | n, .all φ => .all (.imp
      (.rel (MstrEqRelations.sort none : (mstrEqLang T).Relations 1)
        fun _ => Term.var (Sum.inr (Fin.last n)))
      (mstrRestrict φ))

/-- The sentences of `T^eq`. -/
inductive MstrEqAxiom (T : L.Theory) : (mstrEqLang T).Sentence → Prop
  /-- `P` is not empty. -/
  | nonempty : MstrEqAxiom T (mstrEx (mstrSortF none (Term.var 0) : (mstrEqLang T).Formula (Fin 1)))
  /-- `P` is closed under the functions of `L` and contains the constants. -/
  | closed {n : ℕ} (f : L.Functions n) : MstrEqAxiom T (mstrAll
      (Formula.imp (mstrRealF id) (mstrSortF none
        (Term.func ((mstrOld T).onFunction f) Term.var)) : (mstrEqLang T).Formula (Fin n)))
  /-- The axioms of `T` are true with all quantifiers restricted to `P`. -/
  | restrict (σ : L.Sentence) (h : σ ∈ T) : MstrEqAxiom T (mstrRestrict σ)
  /-- Different sorts are disjoint. -/
  | disjoint (s t : Option (MstrEq T)) (h : s ≠ t) : MstrEqAxiom T (mstrAll
      (Formula.imp (mstrSortF s (Term.var 0)) (Formula.not (mstrSortF t (Term.var 0))) :
        (mstrEqLang T).Formula (Fin 1)))
  /-- `π_E` maps `Pⁿ` into `P_E`. -/
  | proj (E : MstrEq T) : MstrEqAxiom T (mstrAll
      (Formula.imp (mstrRealF id) (mstrSortF (some E)
        (Term.func (MstrEqFunctions.proj E : (mstrEqLang T).Functions E.n) Term.var)) :
          (mstrEqLang T).Formula (Fin E.n)))
  /-- `π_E` maps `Pⁿ` onto `P_E`. -/
  | onto (E : MstrEq T) : MstrEqAxiom T (mstrAll
      (Formula.imp (mstrSortF (some E) (Term.var 0)) (Formula.iExs (Fin E.n)
        (mstrRealF Sum.inr ⊓ Term.equal
          (Term.func (MstrEqFunctions.proj E : (mstrEqLang T).Functions E.n)
            fun i => Term.var (Sum.inr i)) (Term.var (Sum.inl 0)))) :
              (mstrEqLang T).Formula (Fin 1)))
  /-- For `x, y` in `P`, `π_E(x) = π_E(y)` holds if and only if `ε(x, y)` does, with quantifiers
  restricted to `P`. -/
  | eq (E : MstrEq T) : MstrEqAxiom T (mstrAll
      (Formula.imp (mstrRealF Sum.inl ⊓ mstrRealF Sum.inr) (Formula.iff
        (Term.equal
          (Term.func (MstrEqFunctions.proj E : (mstrEqLang T).Functions E.n)
            fun i => Term.var (Sum.inl i))
          (Term.func (MstrEqFunctions.proj E : (mstrEqLang T).Functions E.n)
            fun i => Term.var (Sum.inr i)))
        (mstrRestrict E.ε)) : (mstrEqLang T).Formula (Fin E.n ⊕ Fin E.n)))
  /-- A function returns its first argument if not all arguments are in `P`. -/
  | func {n : ℕ} (f : (mstrEqLang T).Functions n) (h : 0 < n) : MstrEqAxiom T (mstrAll
      (Formula.imp (Formula.not (mstrRealF id))
        (Term.equal (Term.func f Term.var) (Term.var ⟨0, h⟩)) : (mstrEqLang T).Formula (Fin n)))
  /-- A relation of `L` is false if not all arguments are in `P`. -/
  | rel {n : ℕ} (R : L.Relations n) : MstrEqAxiom T (mstrAll
      (Formula.imp (Relations.formula ((mstrOld T).onRelation R) Term.var) (mstrRealF id) :
        (mstrEqLang T).Formula (Fin n)))

/-- The set `T^eq` of the `L^eq`-sentences that say the following.

* `P` is not empty and closed under the functions of `L`, and it contains the constants. The
  axioms of `T` are true with all quantifiers restricted to `P`.
* The sets `P` and `P_E` are disjoint in pairs.
* `π_E` maps `Pⁿ` onto `P_E`. For `x, y` in `P`, `π_E(x) = π_E(y)` holds if and only if `ε(x, y)`
  does, with quantifiers restricted to `P`.
* Rule 4 of the definition of `M^eq` holds. -/
def mstrEqTheory (T : L.Theory) : (mstrEqLang T).Theory :=
  {σ | MstrEqAxiom T σ}

/-- What the sentences of `T^eq` say on a structure `K`. -/
structure MstrEqConditions (T : L.Theory) (K : Type w) [(mstrEqLang T).Structure K] : Prop where
  real : ∃ k : K, mstrSort T none k
  closed : ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → K), (∀ i, mstrSort T none (x i)) →
    mstrSort T none (Structure.funMap ((mstrOld T).onFunction f) x)
  restrict : ∀ σ ∈ T, Sentence.Realize K (mstrRestrict σ : (mstrEqLang T).Sentence)
  disjoint : ∀ {s t : Option (MstrEq T)} {k : K}, mstrSort T s k → mstrSort T t k → s = t
  proj : ∀ (E : MstrEq T) (x : Fin E.n → K), (∀ i, mstrSort T none (x i)) →
    mstrSort T (some E) (mstrProj E x)
  onto : ∀ (E : MstrEq T) (k : K), mstrSort T (some E) k →
    ∃ x : Fin E.n → K, (∀ i, mstrSort T none (x i)) ∧ mstrProj E x = k
  eq : ∀ (E : MstrEq T) (x y : Fin E.n → K), (∀ i, mstrSort T none (x i)) →
    (∀ i, mstrSort T none (y i)) → (mstrProj E x = mstrProj E y ↔
      Formula.Realize (mstrRestrict E.ε : (mstrEqLang T).Formula _) (Sum.elim x y))
  func : ∀ {n : ℕ} (f : (mstrEqLang T).Functions n) (h : 0 < n) (x : Fin n → K),
    (¬∀ i, mstrSort T none (x i)) → Structure.funMap f x = x ⟨0, h⟩
  rel : ∀ {n : ℕ} (R : L.Relations n) (x : Fin n → K),
    Structure.RelMap ((mstrOld T).onRelation R) x → ∀ i, mstrSort T none (x i)

section Meaning

variable (K : Type w) [(mstrEqLang T).Structure K]

theorem mstr_ax_nonempty : K ⊨ mstrEx (mstrSortF none (Term.var 0) :
    (mstrEqLang T).Formula (Fin 1)) ↔ ∃ k : K, mstrSort T none k :=
  (mstr_realize_ex K _).trans ⟨fun ⟨x, hx⟩ => ⟨x 0, mstr_realize_sortF.1 hx⟩,
    fun ⟨k, hk⟩ => ⟨fun _ => k, mstr_realize_sortF.2 hk⟩⟩

theorem mstr_ax_closed {n : ℕ} (f : L.Functions n) : K ⊨ mstrAll
    (Formula.imp (mstrRealF id) (mstrSortF none
      (Term.func ((mstrOld T).onFunction f) Term.var)) : (mstrEqLang T).Formula (Fin n)) ↔
    ∀ x : Fin n → K, (∀ i, mstrSort T none (x i)) →
      mstrSort T none (Structure.funMap ((mstrOld T).onFunction f) x) :=
  (mstr_realize_all K _).trans (forall_congr' fun _ => Formula.realize_imp.trans
    (imp_congr mstr_realize_realF mstr_realize_sortF))

theorem mstr_ax_disjoint (s t : Option (MstrEq T)) : K ⊨ mstrAll
    (Formula.imp (mstrSortF s (Term.var 0)) (Formula.not (mstrSortF t (Term.var 0))) :
      (mstrEqLang T).Formula (Fin 1)) ↔ ∀ k : K, mstrSort T s k → ¬mstrSort T t k := by
  rw [mstr_realize_all]
  have key : ∀ x : Fin 1 → K, (Formula.imp (mstrSortF s (Term.var 0))
      (Formula.not (mstrSortF t (Term.var 0))) : (mstrEqLang T).Formula (Fin 1)).Realize x ↔
      (mstrSort T s (x 0) → ¬mstrSort T t (x 0)) := fun x =>
    Formula.realize_imp.trans (imp_congr mstr_realize_sortF
      (Formula.realize_not.trans (not_congr mstr_realize_sortF)))
  exact ⟨fun h k => (key _).1 (h fun _ => k), fun h x => (key x).2 (h (x 0))⟩

theorem mstr_ax_proj (E : MstrEq T) : K ⊨ mstrAll
    (Formula.imp (mstrRealF id) (mstrSortF (some E)
      (Term.func (MstrEqFunctions.proj E : (mstrEqLang T).Functions E.n) Term.var)) :
        (mstrEqLang T).Formula (Fin E.n)) ↔
    ∀ x : Fin E.n → K, (∀ i, mstrSort T none (x i)) → mstrSort T (some E) (mstrProj E x) :=
  (mstr_realize_all K _).trans (forall_congr' fun _ => Formula.realize_imp.trans
    (imp_congr mstr_realize_realF mstr_realize_sortF))

theorem mstr_ax_onto (E : MstrEq T) : K ⊨ mstrAll
    (Formula.imp (mstrSortF (some E) (Term.var 0)) (Formula.iExs (Fin E.n)
      (mstrRealF Sum.inr ⊓ Term.equal
        (Term.func (MstrEqFunctions.proj E : (mstrEqLang T).Functions E.n)
          fun i => Term.var (Sum.inr i)) (Term.var (Sum.inl 0)))) :
            (mstrEqLang T).Formula (Fin 1)) ↔
    ∀ k : K, mstrSort T (some E) k →
      ∃ x : Fin E.n → K, (∀ i, mstrSort T none (x i)) ∧ mstrProj E x = k := by
  rw [mstr_realize_all]
  have key : ∀ z : Fin 1 → K, (Formula.imp (mstrSortF (some E) (Term.var 0))
      (Formula.iExs (Fin E.n) (mstrRealF Sum.inr ⊓ Term.equal
        (Term.func (MstrEqFunctions.proj E : (mstrEqLang T).Functions E.n)
          fun i => Term.var (Sum.inr i)) (Term.var (Sum.inl 0)))) :
            (mstrEqLang T).Formula (Fin 1)).Realize z ↔ (mstrSort T (some E) (z 0) →
      ∃ x : Fin E.n → K, (∀ i, mstrSort T none (x i)) ∧ mstrProj E x = z 0) := fun z =>
    Formula.realize_imp.trans (imp_congr mstr_realize_sortF (Formula.realize_iExs.trans
      (exists_congr fun x => Formula.realize_inf.trans
        (and_congr mstr_realize_realF Formula.realize_equal))))
  exact ⟨fun h k => (key _).1 (h fun _ => k), fun h z => (key z).2 (h (z 0))⟩

theorem mstr_ax_eq (E : MstrEq T) : K ⊨ mstrAll
    (Formula.imp (mstrRealF Sum.inl ⊓ mstrRealF Sum.inr) (Formula.iff
      (Term.equal
        (Term.func (MstrEqFunctions.proj E : (mstrEqLang T).Functions E.n)
          fun i => Term.var (Sum.inl i))
        (Term.func (MstrEqFunctions.proj E : (mstrEqLang T).Functions E.n)
          fun i => Term.var (Sum.inr i)))
      (mstrRestrict E.ε)) : (mstrEqLang T).Formula (Fin E.n ⊕ Fin E.n)) ↔
    ∀ x y : Fin E.n → K, (∀ i, mstrSort T none (x i)) → (∀ i, mstrSort T none (y i)) →
      (mstrProj E x = mstrProj E y ↔
        Formula.Realize (mstrRestrict E.ε : (mstrEqLang T).Formula _) (Sum.elim x y)) := by
  rw [mstr_realize_all]
  have key : ∀ z : Fin E.n ⊕ Fin E.n → K, (Formula.imp (mstrRealF Sum.inl ⊓ mstrRealF Sum.inr)
      (Formula.iff (Term.equal
        (Term.func (MstrEqFunctions.proj E : (mstrEqLang T).Functions E.n)
          fun i => Term.var (Sum.inl i))
        (Term.func (MstrEqFunctions.proj E : (mstrEqLang T).Functions E.n)
          fun i => Term.var (Sum.inr i))) (mstrRestrict E.ε)) :
            (mstrEqLang T).Formula (Fin E.n ⊕ Fin E.n)).Realize z ↔
      ((∀ i, mstrSort T none (z (Sum.inl i))) ∧ (∀ i, mstrSort T none (z (Sum.inr i))) →
        (mstrProj E (fun i => z (Sum.inl i)) = mstrProj E (fun i => z (Sum.inr i)) ↔
          Formula.Realize (mstrRestrict E.ε : (mstrEqLang T).Formula _) z)) := fun z =>
    Formula.realize_imp.trans (imp_congr
      (Formula.realize_inf.trans (and_congr mstr_realize_realF mstr_realize_realF))
      (Formula.realize_iff.trans (iff_congr Formula.realize_equal Iff.rfl)))
  constructor
  · exact fun h x y hx hy => (key _).1 (h (Sum.elim x y)) ⟨hx, hy⟩
  · intro h z
    refine (key z).2 fun hz => ?_
    have h1 := h (z ∘ Sum.inl) (z ∘ Sum.inr) hz.1 hz.2
    rw [Sum.elim_comp_inl_inr] at h1
    exact h1

theorem mstr_ax_func {n : ℕ} (f : (mstrEqLang T).Functions n) (h : 0 < n) : K ⊨ mstrAll
    (Formula.imp (Formula.not (mstrRealF id))
      (Term.equal (Term.func f Term.var) (Term.var ⟨0, h⟩)) : (mstrEqLang T).Formula (Fin n)) ↔
    ∀ x : Fin n → K, (¬∀ i, mstrSort T none (x i)) → Structure.funMap f x = x ⟨0, h⟩ :=
  (mstr_realize_all K _).trans (forall_congr' fun _ => Formula.realize_imp.trans
    (imp_congr (Formula.realize_not.trans (not_congr mstr_realize_realF)) Formula.realize_equal))

theorem mstr_ax_rel {n : ℕ} (R : L.Relations n) : K ⊨ mstrAll
    (Formula.imp (Relations.formula ((mstrOld T).onRelation R) Term.var) (mstrRealF id) :
      (mstrEqLang T).Formula (Fin n)) ↔
    ∀ x : Fin n → K, Structure.RelMap ((mstrOld T).onRelation R) x →
      ∀ i, mstrSort T none (x i) :=
  (mstr_realize_all K _).trans (forall_congr' fun _ => Formula.realize_imp.trans
    (imp_congr Formula.realize_rel mstr_realize_realF))

/-- The models of `T^eq` are the structures that have the properties in the list. -/
theorem mstr_eqTheory_iff : K ⊨ mstrEqTheory T ↔ MstrEqConditions T K := by
  constructor
  · intro h
    have key : ∀ σ, MstrEqAxiom T σ → K ⊨ σ := fun σ hσ => h.realize_of_mem σ hσ
    exact
      { real := (mstr_ax_nonempty K).1 (key _ .nonempty)
        closed := fun f => (mstr_ax_closed K f).1 (key _ (.closed f))
        restrict := fun σ hσ => key _ (.restrict σ hσ)
        disjoint := fun {s t k} hs ht => by
          by_contra hst
          exact (mstr_ax_disjoint K s t).1 (key _ (.disjoint s t hst)) k hs ht
        proj := fun E => (mstr_ax_proj K E).1 (key _ (.proj E))
        onto := fun E => (mstr_ax_onto K E).1 (key _ (.onto E))
        eq := fun E => (mstr_ax_eq K E).1 (key _ (.eq E))
        func := fun f hn => (mstr_ax_func K f hn).1 (key _ (.func f hn))
        rel := fun R => (mstr_ax_rel K R).1 (key _ (.rel R)) }
  · intro h
    refine ⟨fun σ hσ => ?_⟩
    cases hσ with
    | nonempty => exact (mstr_ax_nonempty K).2 h.real
    | closed f => exact (mstr_ax_closed K f).2 (h.closed f)
    | restrict σ hσ => exact h.restrict σ hσ
    | disjoint s t hst =>
      exact (mstr_ax_disjoint K s t).2 fun k hs ht => hst (h.disjoint hs ht)
    | proj E => exact (mstr_ax_proj K E).2 (h.proj E)
    | onto E => exact (mstr_ax_onto K E).2 (h.onto E)
    | eq E => exact (mstr_ax_eq K E).2 (h.eq E)
    | func f hn => exact (mstr_ax_func K f hn).2 (h.func f hn)
    | rel R => exact (mstr_ax_rel K R).2 (h.rel R)

end Meaning

/-! ### The real part -/

/-- The map `j` identifies the `L`-structure `N` with the sort `P` of `K`. -/
structure MstrIsReal (T : L.Theory) {N : Type w'} {K : Type w} [L.Structure N]
    [(mstrEqLang T).Structure K] (j : N → K) : Prop where
  inj : Injective j
  sort : ∀ k, mstrSort T none k ↔ ∃ m, j m = k
  func : ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → N),
    Structure.funMap ((mstrOld T).onFunction f) (fun i => j (a i)) = j (Structure.funMap f a)
  rel : ∀ {n : ℕ} (R : L.Relations n) (a : Fin n → N),
    Structure.RelMap ((mstrOld T).onRelation R) (fun i => j (a i)) ↔ Structure.RelMap R a

section RealPart

variable {N : Type w'} {K : Type w} [L.Structure N] [(mstrEqLang T).Structure K] {j : N → K}

theorem mstr_real_term (h : MstrIsReal T j) {β : Type*} (t : L.Term β) (x : β → N) :
    ((mstrOld T).onTerm t).realize (j ∘ x) = j (t.realize x) := by
  induction t with
  | var => rfl
  | func f ts ih =>
    exact (congrArg (Structure.funMap ((mstrOld T).onFunction f)) (funext ih)).trans (h.func f _)

theorem mstr_realize_restrict (h : MstrIsReal T j) {β : Type*} {n : ℕ}
    (φ : L.BoundedFormula β n) (x : β → N) (y : Fin n → N) :
    (mstrRestrict φ : (mstrEqLang T).BoundedFormula β n).Realize (j ∘ x) (j ∘ y) ↔
      φ.Realize x y := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t t' =>
    change ((mstrOld T).onTerm t).realize (Sum.elim (j ∘ x) (j ∘ y)) =
      ((mstrOld T).onTerm t').realize (Sum.elim (j ∘ x) (j ∘ y)) ↔
        t.realize (Sum.elim x y) = t'.realize (Sum.elim x y)
    rw [← Sum.comp_elim, mstr_real_term h, mstr_real_term h, h.inj.eq_iff]
  | rel R ts =>
    change Structure.RelMap ((mstrOld T).onRelation R)
      (fun i => ((mstrOld T).onTerm (ts i)).realize (Sum.elim (j ∘ x) (j ∘ y))) ↔
        Structure.RelMap R fun i => (ts i).realize (Sum.elim x y)
    simp only [← Sum.comp_elim, mstr_real_term h]
    exact h.rel R _
  | imp φ ψ ih ih' => exact imp_congr (ih y) (ih' y)
  | @all n φ ih =>
    have key : ∀ m : N, (Fin.snoc (α := fun _ => K) (j ∘ y) (j m) : Fin (n + 1) → K) =
        j ∘ (Fin.snoc (α := fun _ => N) y m : Fin (n + 1) → N) := fun m => by
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp only [Fin.snoc_last, Function.comp_apply]
      · simp only [Fin.snoc_castSucc, Function.comp_apply]
    have hl : ∀ k : K, (Term.var (Sum.inr (Fin.last n)) :
        (mstrEqLang T).Term (β ⊕ Fin (n + 1))).realize
          (Sum.elim (j ∘ x) (Fin.snoc (α := fun _ => K) (j ∘ y) k)) = k := fun k =>
      Fin.snoc_last (α := fun _ => K) k (j ∘ y)
    change (∀ k : K, Structure.RelMap (L := mstrEqLang T) (MstrEqRelations.sort none)
        (fun _ => (Term.var (Sum.inr (Fin.last n)) :
          (mstrEqLang T).Term (β ⊕ Fin (n + 1))).realize
            (Sum.elim (j ∘ x) (Fin.snoc (α := fun _ => K) (j ∘ y) k))) →
        (mstrRestrict φ : (mstrEqLang T).BoundedFormula β (n + 1)).Realize (j ∘ x)
          (Fin.snoc (α := fun _ => K) (j ∘ y) k)) ↔
      ∀ m : N, φ.Realize x (Fin.snoc (α := fun _ => N) y m)
    simp only [hl]
    constructor
    · intro hk m
      have h1 := hk (j m) ((h.sort _).2 ⟨m, rfl⟩)
      rw [key] at h1
      exact (ih _).1 h1
    · intro hm k hk
      obtain ⟨m, rfl⟩ := (h.sort k).1 hk
      rw [key]
      exact (ih _).2 (hm m)

theorem mstr_restrict_formula (h : MstrIsReal T j) {β : Type*} (φ : L.Formula β) (x : β → N) :
    Formula.Realize (mstrRestrict φ : (mstrEqLang T).Formula β) (j ∘ x) ↔ φ.Realize x := by
  have h1 := mstr_realize_restrict h φ x default
  rwa [Subsingleton.elim (j ∘ (default : Fin 0 → N)) default] at h1

theorem mstr_restrict_sentence (h : MstrIsReal T j) (σ : L.Sentence) :
    Sentence.Realize K (mstrRestrict σ : (mstrEqLang T).Sentence) ↔ N ⊨ σ := by
  have h1 := mstr_restrict_formula h σ default
  rwa [Subsingleton.elim (j ∘ (default : Empty → N)) default] at h1

/-- On classes `π_E(x) = π_E(y)` means `ε(x, y)`. -/
theorem mstr_proj_eq_iff (h : MstrIsReal T j) (hK : MstrEqConditions T K) (E : MstrEq T)
    (x y : Fin E.n → N) : mstrProj E (fun i => j (x i)) = mstrProj E (fun i => j (y i)) ↔
      E.ε.Realize (Sum.elim x y) := by
  rw [hK.eq E _ _ (fun i => (h.sort _).2 ⟨x i, rfl⟩) fun i => (h.sort _).2 ⟨y i, rfl⟩,
    ← mstr_restrict_formula h, Sum.comp_elim]
  rfl

end RealPart

section

variable (T) (K : Type w) [(mstrEqLang T).Structure K]

/-- The real part of a model `K` of `T^eq`: the elements of the sort `P`. -/
def MstrRealPart : Type w :=
  {k : K // mstrSort T none k}

variable [hK : K ⊨ mstrEqTheory T]

/-- The real part is an `L`-structure. -/
instance mstrRealPartStructure : L.Structure (MstrRealPart T K) where
  funMap := fun {_} f x => ⟨Structure.funMap ((mstrOld T).onFunction f) fun i => (x i).1,
    ((mstr_eqTheory_iff K).1 hK).closed f _ fun i => (x i).2⟩
  RelMap := fun {_} R x => Structure.RelMap ((mstrOld T).onRelation R) fun i => (x i).1

theorem mstr_realPart_isReal : MstrIsReal (N := MstrRealPart T K) T Subtype.val where
  inj := Subtype.val_injective
  sort := fun k => ⟨fun h => ⟨⟨k, h⟩, rfl⟩, by rintro ⟨m, rfl⟩; exact m.2⟩
  func := fun _ _ => rfl
  rel := fun _ _ => Iff.rfl

/-- The real part of a model of `T^eq` is a model of `T`. -/
instance mstr_realPart_model : MstrRealPart T K ⊨ T :=
  ⟨fun σ hσ => (mstr_restrict_sentence (mstr_realPart_isReal T K) σ).1
    (((mstr_eqTheory_iff K).1 hK).restrict σ hσ)⟩

end

section

variable {M : Type w} [L.Structure M]

theorem mstr_real_iff {n : ℕ} {x : Fin n → MstrEqStr T M} :
    (∀ i, mstrSort T none (x i)) ↔ ∃ a : Fin n → M, x = mstrInl T ∘ a := by
  constructor
  · intro h
    choose a ha using (h : ∀ i, ∃ m, x i = mstrInl T m)
    exact ⟨a, funext ha⟩
  · rintro ⟨a, rfl⟩ i
    exact ⟨a i, rfl⟩

theorem mstr_eq_isReal (T : L.Theory) :
    MstrIsReal T (mstrInl T : M → MstrEqStr T M) where
  inj := mstr_inl_injective
  sort := fun _ => exists_congr fun _ => eq_comm
  func := fun f a => mstr_eqFun_real (.old f) a
  rel := fun R a => by
    constructor
    · rintro ⟨b, hb, h⟩
      exact mstr_inl_injective.comp_left hb ▸ h
    · exact fun h => ⟨a, rfl, h⟩

theorem mstr_eq_proj (E : MstrEq T) (a : Fin E.n → M) :
    mstrProj E (fun i => mstrInl T (a i)) = mstrCls E a :=
  mstr_eqFun_real (.proj E) a

theorem mstr_eq_conditions [M ⊨ T] [Nonempty M] : MstrEqConditions T (MstrEqStr T M) where
  real := ⟨mstrInl T (Classical.arbitrary M), Classical.arbitrary M, rfl⟩
  closed := fun f x hx => by
    obtain ⟨a, rfl⟩ := mstr_real_iff.1 hx
    exact ⟨_, mstr_eqFun_real (.old f) a⟩
  restrict := fun σ hσ => (mstr_restrict_sentence (mstr_eq_isReal T) σ).2
    (Theory.realize_sentence_of_mem T hσ)
  disjoint := fun {s t k} hs ht => by
    cases s with
    | none =>
      obtain ⟨m, hm⟩ := (hs : ∃ m, k = mstrInl T m)
      cases t with
      | none => rfl
      | some E =>
        obtain ⟨a, ha⟩ := (ht : ∃ a, k = mstrCls E a)
        exact absurd (hm.symm.trans ha) (mstr_inl_ne_cls _ _ _)
    | some E =>
      obtain ⟨a, ha⟩ := (hs : ∃ a, k = mstrCls E a)
      cases t with
      | none =>
        obtain ⟨m, hm⟩ := (ht : ∃ m, k = mstrInl T m)
        exact absurd (hm.symm.trans ha) (mstr_inl_ne_cls _ _ _)
      | some E' =>
        obtain ⟨a', ha'⟩ := (ht : ∃ a, k = mstrCls E' a)
        exact congrArg some (mstr_cls_sort (ha.symm.trans ha'))
  proj := fun E x hx => by
    obtain ⟨a, rfl⟩ := mstr_real_iff.1 hx
    exact ⟨a, mstr_eq_proj E a⟩
  onto := fun E k hk => by
    obtain ⟨a, ha⟩ := (hk : ∃ a, k = mstrCls E a)
    exact ⟨mstrInl T ∘ a, mstr_real_iff.2 ⟨a, rfl⟩, (mstr_eq_proj E a).trans ha.symm⟩
  eq := fun E x y hx hy => by
    obtain ⟨a, rfl⟩ := mstr_real_iff.1 hx
    obtain ⟨b, rfl⟩ := mstr_real_iff.1 hy
    rw [← Sum.comp_elim, mstr_restrict_formula (mstr_eq_isReal T)]
    exact (iff_of_eq (congrArg₂ Eq (mstr_eq_proj E a) (mstr_eq_proj E b))).trans
      (mstr_cls_eq_iff E a b)
  func := fun f hn x hx => mstr_eqFun_first f x hn fun h => hx (mstr_real_iff.2 h)
  rel := fun R x hx => by
    obtain ⟨a, ha, -⟩ := (hx : ∃ a, x = mstrInl T ∘ a ∧ Structure.RelMap R a)
    exact mstr_real_iff.2 ⟨a, ha⟩

/-- If `M` is a model of `T`, then `M^eq` is a model of `T^eq`. -/
instance mstr_eq_model [M ⊨ T] [Nonempty M] : MstrEqStr T M ⊨ mstrEqTheory T :=
  (mstr_eqTheory_iff _).2 mstr_eq_conditions

end

end EqTheory

/-! ### Positions of variables and terms -/

section Positions

variable {L : Language.{u, v}} {T : L.Theory}

/-- The position of an element: a sort, or outside with a number. -/
abbrev MstrPos (T : L.Theory) :=
  Option (MstrEq T) ⊕ ℕ

/-- The number of representatives of an element of a sort. -/
def mstrArity : Option (MstrEq T) → ℕ
  | none => 1
  | some E => E.n

theorem mstr_arity_pos : ∀ s : Option (MstrEq T), 0 < mstrArity s
  | none => Nat.one_pos
  | some E => E.pos

/-- The number of representatives of an element in a position. An outside element gets one
representative, which has no meaning. -/
def mstrAr : MstrPos T → ℕ
  | .inl s => mstrArity s
  | .inr _ => 1

theorem mstr_ar_pos : ∀ p : MstrPos T, 0 < mstrAr p
  | .inl s => mstr_arity_pos s
  | .inr _ => Nat.one_pos

/-- The number `i` as an element of `Fin a`, and `0` if it is too large. -/
def mstrClip {a : ℕ} (h : 0 < a) (i : ℕ) : Fin a :=
  if hi : i < a then ⟨i, hi⟩ else ⟨0, h⟩

theorem mstr_clip_coe {a : ℕ} (h : 0 < a) (i : Fin a) : mstrClip h i = i :=
  dite_eq_left i.2

/-- The position and the representatives of `f(t₁, …, tₙ)` when all arguments are real. -/
def mstrEvalReal {β : Type*} : ∀ {n : ℕ}, MstrEqFunctions T n → (Fin n → L.Term β) →
    MstrPos T × (ℕ → L.Term β)
  | _, .old f, t => (.inl none, fun _ => .func f t)
  | _, .proj E, t => (.inl (some E), fun i => t (mstrClip E.pos i))

theorem mstr_pos_of_not_forall {n : ℕ} {P : Fin n → Prop} (h : ¬∀ i, P i) : 0 < n := by
  obtain ⟨i, -⟩ := not_forall.1 h
  exact i.val.zero_le.trans_lt i.2

open Classical in
/-- The position and the representatives of `f(t₁, …, tₙ)`. -/
noncomputable def mstrEvalFun {β : Type*} {n : ℕ} (f : MstrEqFunctions T n)
    (r : Fin n → MstrPos T × (ℕ → L.Term β)) : MstrPos T × (ℕ → L.Term β) :=
  if h : ∀ i, (r i).1 = .inl none then mstrEvalReal f fun i => (r i).2 0
  else r ⟨0, mstr_pos_of_not_forall h⟩

/-- The position and the representatives of a term, when the variables have the positions `pos`.
The variable `(v, i)` is the representative number `i` of `v`. -/
noncomputable def mstrEval {γ : Type*} (pos : γ → MstrPos T) :
    (mstrEqLang T).Term γ → MstrPos T × (ℕ → L.Term (γ × ℕ))
  | .var v => (pos v, fun i => .var (v, i))
  | .func f ts => mstrEvalFun f fun i => mstrEval pos (ts i)

section Values

variable {N : Type w'} {K : Type w} [L.Structure N] [(mstrEqLang T).Structure K]

/-- The element of `K` with a position and representatives, where `o` lists the outside
elements. -/
def mstrVal (j : N → K) (o : ℕ → K) : MstrPos T → (ℕ → N) → K
  | .inl none, x => j (x 0)
  | .inl (some E), x => mstrProj E fun i => j (x i)
  | .inr i, _ => o i

/-- The element of the sort `s` with the representatives `x`. -/
def mstrRep (j : N → K) : ∀ s : Option (MstrEq T), (Fin (mstrArity s) → N) → K
  | none, x => j (x ⟨0, Nat.one_pos⟩)
  | some E, x => mstrProj E fun i => j (x i)

omit [L.Structure N] in
theorem mstr_val_clip (j : N → K) (o : ℕ → K) (s : Option (MstrEq T))
    (x : Fin (mstrArity s) → N) :
    mstrVal j o (.inl s) (fun i => x (mstrClip (mstr_arity_pos s) i)) = mstrRep j s x := by
  cases s with
  | none => exact congrArg (fun i => j (x i)) (Subsingleton.elim (α := Fin 1) _ _)
  | some E => exact congrArg (mstrProj E) (funext fun i => congrArg (fun i => j (x i))
      (mstr_clip_coe E.pos i))

variable {j : N → K} (hj : MstrIsReal T j) (hK : MstrEqConditions T K)

include hj in
theorem mstr_sort_real (m : N) : mstrSort T none (j m) :=
  (hj.sort _).2 ⟨m, rfl⟩

include hj hK

theorem mstr_sort_val (o : ℕ → K) (s : Option (MstrEq T)) (x : ℕ → N) :
    mstrSort T s (mstrVal j o (.inl s) x) := by
  cases s with
  | none => exact mstr_sort_real hj _
  | some E => exact hK.proj E _ fun i => mstr_sort_real hj _

theorem mstr_rep_surj (s : Option (MstrEq T)) (k : K) (hk : mstrSort T s k) :
    ∃ x : Fin (mstrArity s) → N, mstrRep j s x = k := by
  cases s with
  | none =>
    obtain ⟨m, hm⟩ := (hj.sort k).1 hk
    exact ⟨fun _ => m, hm⟩
  | some E =>
    obtain ⟨y, hy, hk⟩ := hK.onto E k hk
    choose x hx using fun i => (hj.sort _).1 (hy i)
    exact ⟨x, (congrArg (mstrProj E) (funext hx)).trans hk⟩

variable {o : ℕ → K}

/-- The value of a term `f(t₁, …, tₙ)` is the value of its position and representatives. -/
theorem mstr_evalFun_val (ho : ∀ i, ¬mstrSort T none (o i)) {β : Type*} (z : β → N) {n : ℕ}
    (f : MstrEqFunctions T n) (r : Fin n → MstrPos T × (ℕ → L.Term β)) :
    Structure.funMap (L := mstrEqLang T) f
        (fun i => mstrVal j o (r i).1 fun k => ((r i).2 k).realize z) =
      mstrVal j o (mstrEvalFun f r).1 fun k => ((mstrEvalFun f r).2 k).realize z := by
  by_cases h : ∀ i, (r i).1 = .inl none
  · have h1 : (fun i => mstrVal j o (r i).1 fun k => ((r i).2 k).realize z) =
        fun i => j (((r i).2 0).realize z) := funext fun i => by
      rw [h i]
      rfl
    have h2 : mstrEvalFun f r = mstrEvalReal f fun i => (r i).2 0 := dite_eq_left h
    rw [h1, h2]
    cases f with
    | old f => exact hj.func f _
    | proj E =>
      refine congrArg (mstrProj E) (funext fun i => ?_)
      exact congrArg (fun i => j (((r i).2 0).realize z)) (mstr_clip_coe E.pos i).symm
  · have h2 : mstrEvalFun f r = r ⟨0, mstr_pos_of_not_forall h⟩ := dite_eq_right h
    rw [h2]
    refine hK.func f (mstr_pos_of_not_forall h) _ fun h3 => h fun i => ?_
    have h4 : mstrSort T none (mstrVal j o (r i).1 fun k => ((r i).2 k).realize z) := h3 i
    rcases hr : (r i).1 with s | l <;> rw [hr] at h4
    · exact congrArg Sum.inl (hK.disjoint (mstr_sort_val hj hK o s _) h4)
    · exact absurd h4 (ho l)

theorem mstr_eval_val (ho : ∀ i, ¬mstrSort T none (o i)) {γ : Type*} (pos : γ → MstrPos T)
    (x : γ → ℕ → N) (t : (mstrEqLang T).Term γ) :
    t.realize (fun a => mstrVal j o (pos a) (x a)) =
      mstrVal j o (mstrEval pos t).1
        fun k => ((mstrEval pos t).2 k).realize fun p : γ × ℕ => x p.1 p.2 := by
  induction t with
  | var => rfl
  | func f ts ih =>
    exact (congrArg (Structure.funMap f) (funext ih)).trans (mstr_evalFun_val hj hK ho _ f _)

end Values

/-- A position is in `F` if it is outside or a sort in `F`. -/
def MstrPosIn (F : Set (Option (MstrEq T))) (p : MstrPos T) : Prop :=
  ∀ s, p = .inl s → s ∈ F

/-- The position of a term is in `F`, if `F` contains the positions of the variables and a finite
set of sorts that depends only on the term. -/
theorem mstr_eval_sorts {γ : Type*} (t : (mstrEqLang T).Term γ) :
    ∃ F₀ : Set (Option (MstrEq T)), F₀.Finite ∧ none ∈ F₀ ∧ ∀ F, F₀ ⊆ F →
      ∀ pos : γ → MstrPos T, (∀ a, MstrPosIn F (pos a)) → MstrPosIn F (mstrEval pos t).1 := by
  induction t with
  | var a => exact ⟨{none}, Set.finite_singleton _, rfl, fun _ _ _ hp => hp a⟩
  | @func n f ts ih =>
    choose G hG hn hG' using ih
    obtain ⟨S, hS, hS'⟩ : ∃ S : Set (Option (MstrEq T)), S.Finite ∧
        ∀ t : Fin n → L.Term (γ × ℕ), ∃ s ∈ S, (mstrEvalReal f t).1 = .inl s := by
      cases f with
      | old f => exact ⟨{none}, Set.finite_singleton _, fun _ => ⟨none, rfl, rfl⟩⟩
      | proj E => exact ⟨{some E}, Set.finite_singleton _, fun _ => ⟨some E, rfl, rfl⟩⟩
    refine ⟨insert none (S ∪ ⋃ i, G i), (hS.union (Set.finite_iUnion hG)).insert _,
      Set.mem_insert _ _, fun F hF pos hp => ?_⟩
    have hF1 : S ⊆ F := fun s hs => hF (Set.mem_insert_of_mem _ (Or.inl hs))
    have hF2 : ∀ i, G i ⊆ F := fun i s hs =>
      hF (Set.mem_insert_of_mem _ (Or.inr (Set.mem_iUnion.2 ⟨i, hs⟩)))
    change MstrPosIn F (mstrEvalFun f fun i => mstrEval pos (ts i)).1
    by_cases h : ∀ i, (mstrEval pos (ts i)).1 = .inl none
    · have h2 : mstrEvalFun f (fun i => mstrEval pos (ts i)) =
          mstrEvalReal f fun i => (mstrEval pos (ts i)).2 0 := dite_eq_left h
      rw [h2]
      obtain ⟨s, hs, hs'⟩ := hS' fun i => (mstrEval pos (ts i)).2 0
      rw [hs']
      intro s' h'
      exact Sum.inl_injective h' ▸ hF1 hs
    · have h2 : mstrEvalFun f (fun i => mstrEval pos (ts i)) =
          mstrEval pos (ts ⟨0, mstr_pos_of_not_forall h⟩) := dite_eq_right h
      rw [h2]
      exact hG' _ F (hF2 _) pos hp

/-! ### The formula `ψ*` for atomic formulas -/

open Classical in
/-- The formula `ψ*` for the atomic formula `z = z'`. -/
noncomputable def mstrEqForm {β : Type*} :
    MstrPos T → (ℕ → L.Term β) → MstrPos T → (ℕ → L.Term β) → L.Formula β
  | .inl none, t, .inl none, t' => (t 0).equal (t' 0)
  | .inl (some E), t, .inl (some E'), t' =>
    if E = E' then BoundedFormula.subst E.ε (Sum.elim (fun i => t i) fun i => t' i) else ⊥
  | .inr i, _, .inr i', _ => if i = i' then ⊤ else ⊥
  | .inl none, _, .inl (some _), _ => ⊥
  | .inl (some _), _, .inl none, _ => ⊥
  | .inl _, _, .inr _, _ => ⊥
  | .inr _, _, .inl _, _ => ⊥

section Atomic

variable {N : Type w'} {K : Type w} [L.Structure N] [(mstrEqLang T).Structure K]
  {j : N → K} (hj : MstrIsReal T j) (hK : MstrEqConditions T K) {o : ℕ → K}

include hj hK

theorem mstr_realize_eqForm {F : Set (Option (MstrEq T))}
    (ho : Injective o) (hF : ∀ i, ∀ s ∈ F, ¬mstrSort T s (o i)) {β : Type*} (z : β → N)
    (p : MstrPos T) (t : ℕ → L.Term β) (p' : MstrPos T) (t' : ℕ → L.Term β)
    (hp : MstrPosIn F p) (hp' : MstrPosIn F p') :
    (mstrEqForm p t p' t').Realize z ↔
      mstrVal j o p (fun k => (t k).realize z) = mstrVal j o p' fun k => (t' k).realize z := by
  have hd : ∀ s s' x x', mstrVal j o (.inl s) x = mstrVal j o (.inl s') x' → s = s' :=
    fun s s' x x' h => hK.disjoint (mstr_sort_val hj hK o s x)
      (h ▸ mstr_sort_val hj hK o s' x')
  rcases p with (_ | E) | i <;> rcases p' with (_ | E') | i'
  · exact Formula.realize_equal.trans hj.inj.eq_iff.symm
  · exact iff_of_false (fun h => h) fun h => nomatch hd none (some E') _ _ h
  · exact iff_of_false (fun h => h) fun h => hF i' none (hp none rfl)
      ((show j _ = o i' from h) ▸ mstr_sort_real hj _)
  · exact iff_of_false (fun h => h) fun h => nomatch hd (some E) none _ _ h
  · by_cases h : E = E'
    · subst h
      have h1 : mstrEqForm (.inl (some E)) t (.inl (some E)) t' =
          BoundedFormula.subst E.ε (Sum.elim (fun i => t i) fun i => t' i) := ite_eq_left rfl
      rw [h1]
      refine BoundedFormula.realize_subst.trans (Iff.trans ?_ (mstr_proj_eq_iff hj hK E
        (fun i => (t i).realize z) fun i => (t' i).realize z).symm)
      refine iff_of_eq (congrArg E.ε.Realize (funext ?_))
      rintro (i | i) <;> rfl
    · have h1 : mstrEqForm (.inl (some E)) t (.inl (some E')) t' = ⊥ := ite_eq_right h
      rw [h1]
      exact iff_of_false (fun h => h) fun h2 => h (Option.some.inj (hd _ _ _ _ h2))
  · exact iff_of_false (fun h => h) fun h => hF i' (some E) (hp _ rfl)
      ((show mstrVal j o (.inl (some E)) _ = o i' from h) ▸ mstr_sort_val hj hK o (some E) _)
  · exact iff_of_false (fun h => h) fun h => hF i none (hp' none rfl)
      ((show o i = j _ from h) ▸ mstr_sort_real hj _)
  · exact iff_of_false (fun h => h) fun h => hF i (some E') (hp' _ rfl)
      ((show o i = mstrVal j o (.inl (some E')) _ from h) ▸
        mstr_sort_val hj hK o (some E') _)
  · by_cases h : i = i'
    · have h1 : mstrEqForm (T := T) (.inr i) t (.inr i') t' = ⊤ := ite_eq_left h
      rw [h1]
      exact iff_of_true (Formula.realize_top.2 trivial) (congrArg o h)
    · have h1 : mstrEqForm (T := T) (.inr i) t (.inr i') t' = ⊥ := ite_eq_right h
      rw [h1]
      exact iff_of_false (fun h => h) fun h2 => h (ho h2)

/-- The position decides the predicates of the sorts in `F`. -/
theorem mstr_sort_val_iff {F : Set (Option (MstrEq T))}
    (hF : ∀ i, ∀ s ∈ F, ¬mstrSort T s (o i)) {s : Option (MstrEq T)} (hs : s ∈ F)
    (p : MstrPos T) (x : ℕ → N) : mstrSort T s (mstrVal j o p x) ↔ p = .inl s := by
  rcases p with s' | i
  · constructor
    · exact fun h => congrArg Sum.inl (hK.disjoint (mstr_sort_val hj hK o s' x) h)
    · intro h
      obtain rfl := Sum.inl_injective h
      exact mstr_sort_val hj hK o _ x
  · exact iff_of_false (hF i s hs) fun h => nomatch h

end Atomic

/-! ### One more variable -/

section Snoc

variable {α : Type u'} {n : ℕ} {X Y Z : Type*}

/-- A map on `n` variables, and a value for one more variable. -/
def mstrSnoc (g : α ⊕ Fin n → X) (a : X) : α ⊕ Fin (n + 1) → X
  | .inl b => g (.inl b)
  | .inr i => Fin.lastCases (motive := fun _ => X) a (fun k => g (.inr k)) i

theorem mstr_snoc_last (g : α ⊕ Fin n → X) (a : X) :
    mstrSnoc g a (.inr (Fin.last n)) = a :=
  Fin.lastCases_last (motive := fun _ => X)

theorem mstr_snoc_castSucc (g : α ⊕ Fin n → X) (a : X) (k : Fin n) :
    mstrSnoc g a (.inr k.castSucc) = g (.inr k) :=
  Fin.lastCases_castSucc (motive := fun _ => X) k

theorem mstr_snoc_forall {P : α ⊕ Fin (n + 1) → Prop} (h1 : ∀ a, P (.inl a))
    (h2 : ∀ k : Fin n, P (.inr k.castSucc)) (h3 : P (.inr (Fin.last n))) : ∀ v, P v
  | .inl a => h1 a
  | .inr i => Fin.lastCases (motive := fun i => P (.inr i)) h3 h2 i

theorem mstr_snoc_map (f : X → Y → Z) (g : α ⊕ Fin n → X) (a : X) (g' : α ⊕ Fin n → Y)
    (a' : Y) : (fun i : Fin (n + 1) => f (mstrSnoc g a (.inr i)) (mstrSnoc g' a' (.inr i))) =
      Fin.snoc (α := fun _ => Z) (fun i => f (g (.inr i)) (g' (.inr i))) (f a a') := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [mstr_snoc_last, mstr_snoc_last, Fin.snoc_last]
  · rw [mstr_snoc_castSucc, mstr_snoc_castSucc, Fin.snoc_castSucc]

/-- The new names of the variables of `χ*`: the representatives of the last variable become the
quantified variables. -/
def mstrRename (p : MstrPos T) (q : (α ⊕ Fin (n + 1)) × ℕ) :
    ((α ⊕ Fin n) × ℕ) ⊕ Fin (mstrAr p) :=
  mstrSnoc (X := ℕ → ((α ⊕ Fin n) × ℕ) ⊕ Fin (mstrAr p)) (fun a k => .inl (a, k))
    (fun k => .inr (mstrClip (mstr_ar_pos p) k)) q.1 q.2

theorem mstr_rename_val {N : Type w'} (p : MstrPos T) (x : α ⊕ Fin n → ℕ → N)
    (y : Fin (mstrAr p) → N) (q : (α ⊕ Fin (n + 1)) × ℕ) :
    Sum.elim (fun q : (α ⊕ Fin n) × ℕ => x q.1 q.2) y (mstrRename p q) =
      mstrSnoc x (fun k => y (mstrClip (mstr_ar_pos p) k)) q.1 q.2 := by
  obtain ⟨a, k⟩ := q
  revert a
  refine mstr_snoc_forall (fun a => rfl) (fun i => ?_) ?_
  · simp only [mstrRename, mstr_snoc_castSucc, Sum.elim_inl]
  · simp only [mstrRename, mstr_snoc_last, Sum.elim_inr]

end Snoc

/-! ### Outside elements -/

section Outside

variable {K : Type w} [(mstrEqLang T).Structure K]

/-- There are infinitely many outside elements, because `𝓔` is infinite and each sort has an
element. -/
theorem mstr_outside (hK : MstrEqConditions T K) {F : Set (Option (MstrEq T))} (hF : F.Finite) :
    ∃ o : ℕ → K, Injective o ∧ ∀ i, ∀ s ∈ F, ¬mstrSort T s (o i) := by
  obtain ⟨k, hk⟩ := hK.real
  have h1 : Injective fun n => some (mstrEqTuple T n) := fun a b h =>
    Nat.succ_injective (congrArg MstrEq.n (Option.some.inj h))
  have h2 : ((fun n => some (mstrEqTuple T n)) ⁻¹' F)ᶜ.Infinite :=
    (hF.preimage h1.injOn).infinite_compl
  let e := h2.natEmbedding
  have h3 : ∀ i, mstrSort T (some (mstrEqTuple T (e i)))
      (mstrProj (mstrEqTuple T (e i)) fun _ => k) := fun i => hK.proj _ _ fun _ => hk
  refine ⟨fun i => mstrProj (mstrEqTuple T (e i)) fun _ => k, fun a b h => ?_, fun i s hs h => ?_⟩
  · have h4 := h3 a
    rw [show mstrProj (mstrEqTuple T (e a)) (fun _ => k) =
      mstrProj (mstrEqTuple T (e b)) fun _ => k from h] at h4
    exact e.injective (Subtype.ext (h1 (hK.disjoint h4 (h3 b))))
  · obtain rfl := hK.disjoint h (h3 i)
    exact (e i).2 hs

/-- An outside element that is not one of the first `m` elements of the list `o` can get the
number `m`. -/
theorem mstr_outside_change {F : Set (Option (MstrEq T))} {o : ℕ → K} (ho : Injective o)
    (hF : ∀ i, ∀ s ∈ F, ¬mstrSort T s (o i)) {z : K} (hz : ∀ s ∈ F, ¬mstrSort T s z) (m : ℕ)
    (hm : ∀ i < m, o i ≠ z) : ∃ o' : ℕ → K, Injective o' ∧
      (∀ i, ∀ s ∈ F, ¬mstrSort T s (o' i)) ∧ o' m = z ∧ ∀ i < m, o' i = o i := by
  classical
  by_cases h : ∃ k, o k = z
  · obtain ⟨k, rfl⟩ := h
    refine ⟨o ∘ Equiv.swap m k, ho.comp (Equiv.injective _), fun i => hF _,
      congrArg o (Equiv.swap_apply_left m k), fun i hi => ?_⟩
    exact congrArg o (Equiv.swap_apply_of_ne_of_ne hi.ne fun h => hm i hi (congrArg o h))
  · have h' : ∀ i, o i ≠ z := fun i hi => h ⟨i, hi⟩
    refine ⟨Function.update o m z, fun a b hab => ?_, fun i => ?_, Function.update_self _ _ _,
      fun i hi => Function.update_of_ne hi.ne _ _⟩
    · by_cases ha : a = m <;> by_cases hb : b = m
      · exact ha.trans hb.symm
      · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
        exact absurd hab.symm (h' b)
      · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
        exact absurd hab (h' a)
      · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact ho hab
    · by_cases hi : i = m
      · rw [hi, Function.update_self]
        exact hz
      · rw [Function.update_of_ne hi]
        exact hF i

end Outside

end Positions

/-! ### The induction -/

/-- The `L`-formula `ψ` decides the `L^eq`-formula `φ` when the variables have the positions
`pos`: for all elements in this position, `φ` is true in `K` if and only if `ψ` is true in the
real part for the representatives. -/
def MstrDecides.{a, b, c, d, e} {L : Language.{a, b}} {T : L.Theory} {α : Type c} {n : ℕ}
    (F : Set (Option (MstrEq T))) (pos : α ⊕ Fin n → MstrPos T)
    (φ : (mstrEqLang T).BoundedFormula α n) (ψ : L.Formula ((α ⊕ Fin n) × ℕ)) : Prop :=
  ∀ (N : Type d) (K : Type e) [L.Structure N] [(mstrEqLang T).Structure K] [Nonempty N]
    (j : N → K), MstrIsReal T j → MstrEqConditions T K → ∀ o : ℕ → K, Injective o →
    (∀ i, ∀ s ∈ F, ¬mstrSort T s (o i)) → ∀ x : α ⊕ Fin n → ℕ → N,
    (φ.Realize (fun a => mstrVal j o (pos (.inl a)) (x (.inl a)))
        (fun i => mstrVal j o (pos (.inr i)) (x (.inr i))) ↔
      ψ.Realize fun q => x q.1 q.2)

section Induction

variable {L : Language.{u, v}} {T : L.Theory} {α : Type u'}

theorem mstr_val_elim {N : Type w'} {K : Type w} [(mstrEqLang T).Structure K] (j : N → K)
    (o : ℕ → K) {n : ℕ} (pos : α ⊕ Fin n → MstrPos T) (x : α ⊕ Fin n → ℕ → N) :
    Sum.elim (fun a => mstrVal j o (pos (.inl a)) (x (.inl a)))
        (fun i => mstrVal j o (pos (.inr i)) (x (.inr i))) =
      fun a => mstrVal j o (pos a) (x a) := by
  funext a
  cases a <;> rfl

theorem mstr_decides_equal {n : ℕ} {F : Set (Option (MstrEq T))} (hF : none ∈ F)
    (pos : α ⊕ Fin n → MstrPos T) (t t' : (mstrEqLang T).Term (α ⊕ Fin n))
    (ht : MstrPosIn F (mstrEval pos t).1) (ht' : MstrPosIn F (mstrEval pos t').1) :
    MstrDecides.{u, v, u', w', w} F pos (.equal t t')
      (mstrEqForm (mstrEval pos t).1 (mstrEval pos t).2
        (mstrEval pos t').1 (mstrEval pos t').2) := by
  intro N K _ _ _ j hj hK o ho hout x
  have h1 : (BoundedFormula.equal t t').Realize
      (fun a => mstrVal j o (pos (.inl a)) (x (.inl a)))
      (fun i => mstrVal j o (pos (.inr i)) (x (.inr i))) ↔
        t.realize (fun a => mstrVal j o (pos a) (x a)) =
          t'.realize (fun a => mstrVal j o (pos a) (x a)) := by
    rw [← mstr_val_elim]
    exact Iff.rfl
  rw [h1, mstr_eval_val hj hK (fun i => hout i none hF) pos x t,
    mstr_eval_val hj hK (fun i => hout i none hF) pos x t']
  exact (mstr_realize_eqForm hj hK ho hout _ _ _ _ _ ht ht').symm

open Classical in
theorem mstr_decides_rel {n l : ℕ} {F : Set (Option (MstrEq T))} (hF : none ∈ F)
    (pos : α ⊕ Fin n → MstrPos T) (R : L.Relations l)
    (ts : Fin l → (mstrEqLang T).Term (α ⊕ Fin n)) :
    MstrDecides.{u, v, u', w', w} F pos (.rel ((mstrOld T).onRelation R) ts)
      (if ∀ i, (mstrEval pos (ts i)).1 = .inl none then
        Relations.formula R fun i => (mstrEval pos (ts i)).2 0 else ⊥) := by
  intro N K _ _ _ j hj hK o ho hout x
  have h1 : (BoundedFormula.rel ((mstrOld T).onRelation R) ts).Realize
      (fun a => mstrVal j o (pos (.inl a)) (x (.inl a)))
      (fun i => mstrVal j o (pos (.inr i)) (x (.inr i))) ↔
        Structure.RelMap ((mstrOld T).onRelation R) fun i => mstrVal j o (mstrEval pos (ts i)).1
          fun k => ((mstrEval pos (ts i)).2 k).realize fun q : (α ⊕ Fin n) × ℕ => x q.1 q.2 := by
    refine Iff.trans ?_ (iff_of_eq (congrArg _ (funext fun i =>
      mstr_eval_val hj hK (fun i => hout i none hF) pos x (ts i))))
    rw [← mstr_val_elim]
    exact Iff.rfl
  rw [h1]
  by_cases h : ∀ i, (mstrEval pos (ts i)).1 = .inl none
  · rw [ite_eq_left h, Formula.realize_rel, ← hj.rel R]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    rw [h i]
    rfl
  · rw [ite_eq_right h]
    refine iff_of_false (fun h2 => h fun i => ?_) fun h => h
    exact (mstr_sort_val_iff hj hK hout hF _ _).1 (hK.rel R _ h2 i)

open Classical in
theorem mstr_decides_sort {n : ℕ} {F : Set (Option (MstrEq T))} (hF : none ∈ F)
    (pos : α ⊕ Fin n → MstrPos T) {s : Option (MstrEq T)} (hs : s ∈ F)
    (ts : Fin 1 → (mstrEqLang T).Term (α ⊕ Fin n)) :
    MstrDecides.{u, v, u', w', w} F pos
      (.rel (MstrEqRelations.sort s : (mstrEqLang T).Relations 1) ts)
      (if (mstrEval pos (ts 0)).1 = .inl s then ⊤ else ⊥) := by
  intro N K _ _ _ j hj hK o ho hout x
  have hts : ts = fun _ => ts 0 := funext fun i => congrArg ts (Subsingleton.elim i 0)
  have h1 : (BoundedFormula.rel (MstrEqRelations.sort s : (mstrEqLang T).Relations 1) ts).Realize
      (fun a => mstrVal j o (pos (.inl a)) (x (.inl a)))
      (fun i => mstrVal j o (pos (.inr i)) (x (.inr i))) ↔
        mstrSort T s (mstrVal j o (mstrEval pos (ts 0)).1
          fun k => ((mstrEval pos (ts 0)).2 k).realize fun q : (α ⊕ Fin n) × ℕ => x q.1 q.2) := by
    rw [← mstr_eval_val hj hK (fun i => hout i none hF) pos x (ts 0), ← mstr_val_elim]
    rw [hts]
    exact Iff.rfl
  rw [h1, mstr_sort_val_iff hj hK hout hs]
  by_cases h : (mstrEval pos (ts 0)).1 = .inl s
  · rw [ite_eq_left h]
    exact iff_of_true h (Formula.realize_top.2 trivial)
  · rw [ite_eq_right h]
    exact iff_of_false h fun h => h

/-- The step for a quantifier. The new variable is in a sort in `F`, or it is one of the outside
elements with a number below `m`, or it is a new outside element, which gets the number `m`. -/
theorem mstr_decides_all {n : ℕ} {F : Set (Option (MstrEq T))} (hF : F.Finite) (m : ℕ)
    (pos : α ⊕ Fin n → MstrPos T) (hm : ∀ a i, pos a = .inr i → i < m)
    (φ : (mstrEqLang T).BoundedFormula α (n + 1))
    (h : ∀ p : MstrPos T, MstrPosIn F p → (∀ i, p = .inr i → i < m + 1) →
      ∃ ψ, MstrDecides.{u, v, u', w', w} F (mstrSnoc pos p) φ ψ) :
    ∃ ψ, MstrDecides.{u, v, u', w', w} F pos (.all φ) ψ := by
  let Q : Set (MstrPos T) := (Sum.inl '' F) ∪ (Sum.inr '' Set.Iio (m + 1))
  have hQ : Q.Finite := (hF.image _).union ((Set.finite_lt_nat (m + 1)).image _)
  have : Finite Q := hQ.to_subtype
  have hin : ∀ p : Q, ∃ ψ, MstrDecides.{u, v, u', w', w} F (mstrSnoc pos p) φ ψ := by
    rintro ⟨_, ⟨s, hs, rfl⟩ | ⟨i, hi, rfl⟩⟩
    · exact h _ (fun s' hs' => Sum.inl_injective hs' ▸ hs) fun i hi => nomatch hi
    · exact h _ (fun s hs => nomatch hs) fun i' hi' => Sum.inr_injective hi' ▸ hi
  choose ψ hψ using hin
  refine ⟨Formula.iInf fun p : Q => Formula.iAlls (Fin (mstrAr p.1))
    ((ψ p).relabel (mstrRename p.1)), ?_⟩
  intro N K _ _ _ j hj hK o ho hout x
  have key : ∀ (p : Q) (o' : ℕ → K), Injective o' → (∀ i, ∀ s ∈ F, ¬mstrSort T s (o' i)) →
      ∀ y : ℕ → N, (φ.Realize (fun a => mstrVal j o' (pos (.inl a)) (x (.inl a)))
        (Fin.snoc (α := fun _ => K) (fun i => mstrVal j o' (pos (.inr i)) (x (.inr i)))
          (mstrVal j o' p.1 y)) ↔ (ψ p).Realize fun q => mstrSnoc x y q.1 q.2) := by
    intro p o' ho' hout' y
    have h1 := hψ p N K j hj hK o' ho' hout' (mstrSnoc x y)
    rw [mstr_snoc_map (mstrVal j o') pos p.1 x y] at h1
    exact h1
  rw [Formula.realize_iInf]
  refine BoundedFormula.realize_all.trans ⟨fun h1 p => ?_, fun h1 z => ?_⟩
  · rw [Formula.realize_iAlls]
    intro y
    exact (mstr_relabel_iff (mstr_rename_val p.1 x y)).2 ((key p o ho hout _).1 (h1 _))
  · have h2 : ∀ (p : Q) (y : Fin (mstrAr p.1) → N), (ψ p).Realize fun q =>
        mstrSnoc x (fun k => y (mstrClip (mstr_ar_pos p.1) k)) q.1 q.2 := fun p y =>
      (mstr_relabel_iff (mstr_rename_val p.1 x y)).1 (Formula.realize_iAlls.1 (h1 p) y)
    by_cases hz : ∃ s ∈ F, mstrSort T s z
    · obtain ⟨s, hs, hz⟩ := hz
      obtain ⟨y, rfl⟩ := mstr_rep_surj hj hK s z hz
      let p : Q := ⟨.inl s, Or.inl ⟨s, hs, rfl⟩⟩
      have h3 := (key p o ho hout _).2 (h2 p y)
      rw [← mstr_val_clip j o s y]
      exact h3
    · by_cases hz2 : ∃ i < m, o i = z
      · obtain ⟨i, hi, rfl⟩ := hz2
        let p : Q := ⟨.inr i, Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩⟩
        exact (key p o ho hout _).2 (h2 p fun _ => Classical.arbitrary N)
      · obtain ⟨o', ho', hout', e1, e2⟩ := mstr_outside_change ho hout
          (fun s hs h => hz ⟨s, hs, h⟩) m fun i hi h => hz2 ⟨i, hi, h⟩
        let p : Q := ⟨.inr m, Or.inr ⟨m, Nat.lt_succ_self m, rfl⟩⟩
        have h3 := (key p o' ho' hout' _).2 (h2 p fun _ => Classical.arbitrary N)
        have e3 : ∀ a, mstrVal j o' (pos a) (x a) = mstrVal j o (pos a) (x a) := by
          intro a
          rcases hp : pos a with (_ | E) | i
          · rfl
          · rfl
          · exact e2 i (hm a i hp)
        simp only [e3] at h3
        rw [← e1]
        exact h3

/-- The claim in the proof of the book: for each formula there is a finite set `F₀` of sorts, and
for each finite `F ⊇ F₀` and each position of the variables there is an `L`-formula `ψ` that
decides it. -/
theorem mstr_decides_exists {n : ℕ} (φ : (mstrEqLang T).BoundedFormula α n) :
    ∃ F₀ : Set (Option (MstrEq T)), F₀.Finite ∧ none ∈ F₀ ∧ ∀ F : Set (Option (MstrEq T)),
      F.Finite → F₀ ⊆ F → ∀ (m : ℕ) (pos : α ⊕ Fin n → MstrPos T), (∀ a, MstrPosIn F (pos a)) →
        (∀ a i, pos a = .inr i → i < m) → ∃ ψ, MstrDecides.{u, v, u', w', w} F pos φ ψ := by
  classical
  induction φ with
  | falsum =>
    exact ⟨{none}, Set.finite_singleton _, rfl, fun _ _ _ _ _ _ _ =>
      ⟨⊥, fun N K _ _ _ j _ _ o _ _ x => Iff.rfl⟩⟩
  | equal t t' =>
    obtain ⟨G, hG, hn, h⟩ := mstr_eval_sorts t
    obtain ⟨G', hG', -, h'⟩ := mstr_eval_sorts t'
    refine ⟨G ∪ G', hG.union hG', Or.inl hn, fun F _ hF _ pos hp _ => ?_⟩
    refine ⟨_, mstr_decides_equal (hF (Or.inl hn)) pos t t'
      (h F (Set.subset_union_left.trans hF) pos hp)
      (h' F (Set.subset_union_right.trans hF) pos hp)⟩
  | rel R ts =>
    cases R with
    | old R => exact ⟨{none}, Set.finite_singleton _, rfl, fun F _ hF _ pos _ _ =>
        ⟨_, mstr_decides_rel (hF rfl) pos R ts⟩⟩
    | sort s => exact ⟨{none, s}, Set.toFinite _, Or.inl rfl, fun F _ hF _ pos _ _ =>
        ⟨_, mstr_decides_sort (hF (Or.inl rfl)) pos (hF (Or.inr rfl)) ts⟩⟩
  | imp φ φ' ih ih' =>
    obtain ⟨G, hG, hn, h⟩ := ih
    obtain ⟨G', hG', -, h'⟩ := ih'
    refine ⟨G ∪ G', hG.union hG', Or.inl hn, fun F hFf hF m pos hp hm => ?_⟩
    obtain ⟨ψ, hψ⟩ := h F hFf (Set.subset_union_left.trans hF) m pos hp hm
    obtain ⟨ψ', hψ'⟩ := h' F hFf (Set.subset_union_right.trans hF) m pos hp hm
    exact ⟨Formula.imp ψ ψ', fun N K _ _ _ j hj hK o ho hout x =>
      imp_congr (hψ N K j hj hK o ho hout x) (hψ' N K j hj hK o ho hout x)⟩
  | all φ ih =>
    obtain ⟨G, hG, hn, h⟩ := ih
    refine ⟨G, hG, hn, fun F hFf hF m pos hp hm => mstr_decides_all hFf m pos hm φ ?_⟩
    intro p hp' hm'
    refine h F hFf hF (m + 1) (mstrSnoc pos p) ?_ ?_
    · refine mstr_snoc_forall (fun a => hp _) (fun k => ?_) ?_
      · rw [mstr_snoc_castSucc]
        exact hp _
      · rw [mstr_snoc_last]
        exact hp'
    · refine mstr_snoc_forall (fun a i hi => Nat.lt_succ_of_lt (hm _ i hi)) (fun k => ?_) ?_
      · rw [mstr_snoc_castSucc]
        exact fun i hi => Nat.lt_succ_of_lt (hm _ i hi)
      · rw [mstr_snoc_last]
        exact hm'

/-- The proposition for a model `K` of `T^eq` and an `L`-structure `N` that is identified with the
real part of `K`. -/
theorem mstr_eq_formulas_real {ι : Type u'} [Finite ι] (φ : (mstrEqLang T).Formula ι)
    (s : ι → Option (MstrEq T)) :
    ∃ ψ : L.Formula (Σ i, Fin (mstrArity (s i))),
      ∀ (N : Type w') (K : Type w) [L.Structure N] [(mstrEqLang T).Structure K] (j : N → K),
        MstrIsReal T j → MstrEqConditions T K → ∀ x : ∀ i, Fin (mstrArity (s i)) → N,
          (φ.Realize (fun i => mstrRep j (s i) (x i)) ↔ ψ.Realize fun p => x p.1 p.2) := by
  obtain ⟨F₀, hF₀, hn, h⟩ := mstr_decides_exists.{u, v, u', w, w'} φ
  let F := F₀ ∪ Set.range s
  have hF : F.Finite := hF₀.union (Set.finite_range s)
  let pos : ι ⊕ Fin 0 → MstrPos T := Sum.elim (fun i => .inl (s i)) fun i => i.elim0
  obtain ⟨ψ, hψ⟩ := h F hF Set.subset_union_left 0 pos
    (by
      rintro (i | i) s' hs'
      · exact Sum.inl_injective hs' ▸ Or.inr ⟨i, rfl⟩
      · exact i.elim0)
    (by
      rintro (i | i) k hk
      · exact nomatch hk
      · exact i.elim0)
  let g : (ι ⊕ Fin 0) × ℕ → Σ i, Fin (mstrArity (s i)) := fun q =>
    match q with
    | (.inl i, k) => ⟨i, mstrClip (mstr_arity_pos (s i)) k⟩
    | (.inr i, _) => i.elim0
  refine ⟨ψ.relabel g, fun N K _ _ j hj hK x => ?_⟩
  obtain ⟨o, ho, hout⟩ := mstr_outside hK hF
  have hN : Nonempty N := by
    obtain ⟨k, hk⟩ := hK.real
    obtain ⟨m, -⟩ := (hj.sort k).1 hk
    exact ⟨m⟩
  let x' : ι ⊕ Fin 0 → ℕ → N :=
    Sum.elim (fun i k => x i (mstrClip (mstr_arity_pos (s i)) k)) fun i => i.elim0
  have h1 := hψ N K j hj hK o ho hout x'
  have h2 : (ψ.relabel g).Realize (fun p => x p.1 p.2) ↔ ψ.Realize fun q => x' q.1 q.2 :=
    mstr_relabel_iff (by
      rintro ⟨i | i, k⟩
      · rfl
      · exact i.elim0)
  rw [h2, ← h1]
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (funext fun i => ?_)
    (Subsingleton.elim _ _))
  exact (mstr_val_clip j o (s i) (x i)).symm

/-- **Proposition (Formulas on classes are formulas on representatives).** Let `φ(z₁, …, z_k)` be
an `L^eq`-formula, and choose for each `i` a sort `P_{E_i}`, with `E_i` on `n_i`-tuples. Then
there is an `L`-formula `φ*(x₁, …, x_k)`, where `x_i` is an `n_i`-tuple, such that for each model
`K` of `T^eq` with real part `N` and all `x_i ∈ N^{n_i}`,

`K ⊨ φ(π_{E₁}(x₁), …, π_{E_k}(x_k)) ↔ N ⊨ φ*(x₁, …, x_k)`.

The same holds if some of the `z_i` are in the sort `P`. Then `x_i` is one variable, and it takes
the place of `π_{E_i}(x_i)`.

In Lean: the sort of `z_i` is `s i`, which is `none` for `P` and `some E` for `P_E`. The number
`mstrArity (s i)` is `1` or `n_i`, and `mstrRep Subtype.val (s i) (x i)` is `x_i` or
`π_{E_i}(x_i)`. The model `K` can have elements in no sort. -/
@[book "prop:mstr-eq-formulas"]
theorem mstr_eq_formulas {k : ℕ} (φ : (mstrEqLang T).Formula (Fin k))
    (s : Fin k → Option (MstrEq T)) :
    ∃ ψ : L.Formula (Σ i, Fin (mstrArity (s i))),
      ∀ (K : Type w) [(mstrEqLang T).Structure K] [K ⊨ mstrEqTheory T]
        (x : ∀ i, Fin (mstrArity (s i)) → MstrRealPart T K),
          φ.Realize (fun i => mstrRep (Subtype.val : MstrRealPart T K → K) (s i) (x i)) ↔
            ψ.Realize fun p => x p.1 p.2 := by
  obtain ⟨ψ, hψ⟩ := mstr_eq_formulas_real.{u, v, 0, w, w} φ s
  exact ⟨ψ, fun K _ hK x => hψ (MstrRealPart T K) K Subtype.val (mstr_realPart_isReal T K)
    ((mstr_eqTheory_iff K).1 hK) x⟩

end Induction

end Math3.F8
