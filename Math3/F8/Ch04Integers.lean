/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Order.Interval.Finset.Defs
import Math3.F8.Ch04Examples
import Math3.F8.Ch04IntegerGroups

/-!
# F8 Chapter 4: the integers with addition

This module proves that the theory `T_ℤ` of the integers with addition eliminates quantifiers in the
language `L_ℤ` with predicates for divisibility, and that it is complete, from Chapter 4 of the
volume F8.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe w w'

/-! ### The language and the theory -/

/-- The function symbols `0`, `1` and `+` of the language `L_ℤ`. -/
inductive QelmIntFunc : ℕ → Type
  | zero : QelmIntFunc 0
  | one : QelmIntFunc 0
  | add : QelmIntFunc 2

/-- The relation symbols `<` and `D_n`, for `n ≥ 2`, of the language `L_ℤ`. -/
inductive QelmIntRel : ℕ → Type
  | lt : QelmIntRel 2
  | dvd (n : ℕ) (hn : 2 ≤ n) : QelmIntRel 1

/-- The language `L_ℤ = {+, <, 0, 1} ∪ {D_n : n ≥ 2}`. -/
def qelmIntLang : Language.{0, 0} :=
  ⟨QelmIntFunc, QelmIntRel⟩

/-- The symbol `0`. -/
abbrev qelmIntZero : qelmIntLang.Functions 0 := QelmIntFunc.zero

/-- The symbol `1`. -/
abbrev qelmIntOne : qelmIntLang.Functions 0 := QelmIntFunc.one

/-- The symbol `+`. -/
abbrev qelmIntAdd : qelmIntLang.Functions 2 := QelmIntFunc.add

/-- The symbol `<`. -/
abbrev qelmIntLt : qelmIntLang.Relations 2 := QelmIntRel.lt

/-- The symbol `D_n`. -/
abbrev qelmIntDvd (n : ℕ) (hn : 2 ≤ n) : qelmIntLang.Relations 1 := QelmIntRel.dvd n hn

/-- An ordered group with an element `1` is a structure for `L_ℤ`, in which `D_n(x)` means that
`x = n y` for some `y`. -/
instance qelmIntStructure (G : Type w) [AddCommGroup G] [LT G] [One G] :
    qelmIntLang.Structure G where
  funMap
    | QelmIntFunc.zero, _ => 0
    | QelmIntFunc.one, _ => 1
    | QelmIntFunc.add, x => x 0 + x 1
  RelMap
    | QelmIntRel.lt, x => x 0 < x 1
    | QelmIntRel.dvd n _, x => ∃ y, x 0 = n • y

/-- The operations and relations of a structure are those of the ordered group on the same set. -/
structure QelmIntCompat (M : Type w) [qelmIntLang.Structure M] [AddCommGroup M] [LinearOrder M]
    [One M] : Prop extends QelmOagCompat qelmIntZero qelmIntAdd qelmIntLt M where
  one : ∀ x : Fin 0 → M, funMap qelmIntOne x = 1
  dvd : ∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin 1 → M), RelMap (qelmIntDvd n hn) x ↔ ∃ y, x 0 = n • y

theorem qelm_int_compat (G : Type w) [AddCommGroup G] [LinearOrder G] [One G] :
    QelmIntCompat G :=
  ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩, fun _ => rfl, fun _ _ _ => Iff.rfl⟩

/-- The term `1`. -/
def qelmOneT {α : Type w} : qelmIntLang.Term α :=
  Term.func qelmIntOne ![]

/-- The formula `D_n(t)`. -/
def qelmDvdT {α : Type w} (n : ℕ) (hn : 2 ≤ n) (t : qelmIntLang.Term α) : qelmIntLang.Formula α :=
  (qelmIntDvd n hn).formula₁ t

section Compat

variable {M : Type w} [qelmIntLang.Structure M] [AddCommGroup M] [LinearOrder M] [One M]
  (hM : QelmIntCompat M) {α : Type w'}

include hM

theorem QelmIntCompat.oneT (v : α → M) : qelmOneT.realize v = (1 : M) :=
  hM.one _

theorem QelmIntCompat.dvdT (n : ℕ) (hn : 2 ≤ n) (t : qelmIntLang.Term α) (v : α → M) :
    (qelmDvdT n hn t).Realize v ↔ ∃ y, t.realize v = n • y :=
  Formula.realize_rel₁.trans (hM.dvd n hn _)

end Compat

/-- The axioms of the theory `T_ℤ`. -/
inductive QelmIntAxiom : qelmIntLang.Sentence → Prop
  | oag {σ : qelmIntLang.Sentence} : QelmOagAxiom qelmIntZero qelmIntAdd qelmIntLt σ →
      QelmIntAxiom σ
  | one_pos : QelmIntAxiom
      (mstrAll (α := Fin 3) (qelmLtT qelmIntLt (qelmZeroT qelmIntZero) qelmOneT))
  | one_least : QelmIntAxiom (mstrAll (qelmLtT qelmIntLt (qelmZeroT qelmIntZero) (qelmX 0) ⊓
      qelmLtT qelmIntLt (qelmX 0) qelmOneT).not)
  | div (n : ℕ) (hn : 2 ≤ n) : QelmIntAxiom (mstrAll (Formula.iExs (Fin 1)
      (Formula.iSup fun r : Fin n => (Term.var (Sum.inl (0 : Fin 3))).equal
        (qelmAddT qelmIntAdd (qelmTimesT qelmIntZero qelmIntAdd n (Term.var (Sum.inr 0)))
          (qelmTimesT qelmIntZero qelmIntAdd r qelmOneT)))))
  | dvd (n : ℕ) (hn : 2 ≤ n) : QelmIntAxiom (mstrAll ((qelmDvdT n hn (qelmX 0)).iff
      (Formula.iExs (Fin 1) ((Term.var (Sum.inl (0 : Fin 3))).equal
        (qelmTimesT qelmIntZero qelmIntAdd n (Term.var (Sum.inr 0)))))))

/-- The theory `T_ℤ` of the integers with addition. Its axioms say that the structure is an ordered
abelian group, that `0 < 1` and no `x` has `0 < x < 1`, that for each `n ≥ 2` each `x` is `n y + r`
for some `y` and some `r` in `{0, 1, ..., n - 1}`, and that `D_n(x)` holds if and only if `x = n y`
for some `y`. -/
def qelmIntTheory : qelmIntLang.Theory :=
  {σ | QelmIntAxiom σ}

theorem QelmIntCompat.model {M : Type w} [qelmIntLang.Structure M] [AddCommGroup M]
    [LinearOrder M] [One M] (hM : QelmIntCompat M) (h : QelmIsZGroup M) : M ⊨ qelmIntTheory := by
  have := h.toIsOrderedAddMonoid
  refine (Theory.model_iff _).2 ?_
  rintro φ (hφ : QelmIntAxiom φ)
  cases hφ with
  | oag hσ => exact (Theory.model_iff _).1 hM.toQelmOagCompat.model φ hσ
  | one_pos =>
    refine (mstr_realize_all M _).2 fun x => (hM.ltT _ _ _).2 ?_
    rw [hM.zeroT, hM.oneT]
    exact h.one_pos
  | one_least =>
    refine (mstr_realize_all M _).2 fun x => Formula.realize_not.2 fun h1 => ?_
    obtain ⟨h2, h3⟩ := Formula.realize_inf.1 h1
    have h4 := (hM.ltT _ _ _).1 h2
    have h5 := (hM.ltT _ _ _).1 h3
    rw [hM.zeroT] at h4
    rw [hM.oneT] at h5
    exact h.one_least _ ⟨h4, h5⟩
  | div n hn =>
    refine (mstr_realize_all M _).2 fun x => Formula.realize_iExs.2 ?_
    obtain ⟨y, r, hr, hy⟩ := h.div n hn (x 0)
    refine ⟨fun _ => y, Formula.realize_iSup.2 ⟨⟨r, hr⟩, Formula.realize_equal.2 ?_⟩⟩
    rw [hM.addT, hM.timesT, hM.timesT, hM.oneT]
    exact hy
  | dvd n hn =>
    refine (mstr_realize_all M _).2 fun x => Formula.realize_iff.2 ((hM.dvdT n hn _ _).trans ?_)
    refine Iff.trans ?_ Formula.realize_iExs.symm
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨fun _ => y, Formula.realize_equal.2 ?_⟩
      rw [hM.timesT]
      exact hy
    · rintro ⟨y, hy⟩
      have h1 := Formula.realize_equal.1 hy
      rw [hM.timesT] at h1
      exact ⟨y 0, h1⟩

/-- The models of `T_ℤ` are the ordered abelian groups with a least positive element `1` and
division with remainder by each `n ≥ 2`. -/
theorem qelm_int_model {M : Type w} [S : qelmIntLang.Structure M] :
    M ⊨ qelmIntTheory ↔ ∃ (_ : AddCommGroup M) (_ : LinearOrder M) (_ : One M),
      QelmIsZGroup M ∧ QelmIntCompat M := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, h, hM⟩ => hM.model h⟩
  have law : ∀ {φ : qelmIntLang.Formula (Fin 3)}, QelmIntAxiom (mstrAll φ) →
      ∀ x : Fin 3 → M, φ.Realize x := fun {φ} hφ =>
    (mstr_realize_all M φ).1 ((Theory.model_iff _).1 h _ hφ)
  obtain ⟨_, _, _, hM⟩ := qelm_oag_model (M := M)
    ((Theory.model_iff _).2 fun σ hσ => (Theory.model_iff _).1 h _ (.oag hσ))
  let _ : One M := ⟨funMap qelmIntOne ![]⟩
  have hone : ∀ x : Fin 0 → M, funMap qelmIntOne x = 1 := fun x =>
    congrArg (funMap qelmIntOne) (Subsingleton.elim _ _)
  have honeT : ∀ {α : Type} (v : α → M), qelmOneT.realize v = (1 : M) := fun v => hone _
  refine ⟨inferInstance, inferInstance, inferInstance, ⟨‹_›, ?_, ?_, ?_⟩, ⟨hM, hone, ?_⟩⟩
  · have h1 := (hM.ltT _ _ _).1 (law .one_pos fun _ => (1 : M))
    rwa [hM.zeroT, honeT] at h1
  · rintro x ⟨h1, h2⟩
    refine Formula.realize_not.1 (law .one_least fun _ => x) (Formula.realize_inf.2
      ⟨(hM.ltT _ _ _).2 ?_, (hM.ltT _ _ _).2 ?_⟩)
    · rw [hM.zeroT]
      exact h1
    · rw [honeT]
      exact h2
  · intro n hn x
    obtain ⟨y, hy⟩ := Formula.realize_iExs.1 (law (.div n hn) fun _ => x)
    obtain ⟨r, hr⟩ := Formula.realize_iSup.1 hy
    have h1 := Formula.realize_equal.1 hr
    rw [hM.addT, hM.timesT, hM.timesT, honeT] at h1
    exact ⟨y 0, r, r.2, h1⟩
  · intro n hn x
    have h1 := Formula.realize_iff.1 (law (.dvd n hn) fun _ => x 0)
    have h2 : ![x 0] = x := funext fun i => by
      fin_cases i
      rfl
    have h3 : (qelmDvdT n hn (qelmX 0)).Realize (fun _ => x 0) ↔
        RelMap (qelmIntDvd n hn) ![x 0] := Formula.realize_rel₁
    rw [h2] at h3
    refine h3.symm.trans (h1.trans (Formula.realize_iExs.trans ?_))
    constructor
    · rintro ⟨y, hy⟩
      have h4 := Formula.realize_equal.1 hy
      rw [hM.timesT] at h4
      exact ⟨y 0, h4⟩
    · rintro ⟨y, hy⟩
      refine ⟨fun _ => y, Formula.realize_equal.2 ?_⟩
      rw [hM.timesT]
      exact hy

/-! ### Atomic formulas -/

/-- The value of a term in an ordered group is `m x + b(a)`, where `x` is one of the variables and
`b` is a term in the other variables. -/
theorem qelm_int_term {n : ℕ} (t : qelmIntLang.Term (Fin n ⊕ Fin 1)) :
    ∃ (m : ℤ) (b : qelmIntLang.Term (Fin n)), ∀ (M : Type w) [AddCommGroup M] [LinearOrder M]
      [One M] [qelmIntLang.Structure M], QelmIntCompat M → ∀ (a : Fin n → M) (d : M),
        t.realize (Sum.elim a fun _ => d) = m • d + b.realize a := by
  induction t with
  | var i =>
    obtain i | i := i
    · refine ⟨0, Term.var i, fun M _ _ _ _ _ a d => ?_⟩
      rw [zero_smul, zero_add]
      rfl
    · refine ⟨1, qelmZeroT qelmIntZero, fun M _ _ _ _ hM a d => ?_⟩
      rw [hM.zeroT, one_smul, add_zero]
      rfl
  | func f ts ih =>
    choose m b h using ih
    cases f with
    | zero =>
      refine ⟨0, qelmZeroT qelmIntZero, fun M _ _ _ _ hM a d => ?_⟩
      rw [hM.zeroT, zero_smul, add_zero]
      exact hM.zero _
    | one =>
      refine ⟨0, qelmOneT, fun M _ _ _ _ hM a d => ?_⟩
      rw [hM.oneT, zero_smul, zero_add]
      exact hM.one _
    | add =>
      refine ⟨m 0 + m 1, qelmAddT qelmIntAdd (b 0) (b 1), fun M _ _ _ _ hM a d =>
        (hM.add _).trans ?_⟩
      rw [hM.addT, h 0 M hM, h 1 M hM, add_smul, add_add_add_comm]

/-- The truth of an atomic formula in a model of `T_ℤ` depends only on the sign of an expression
`m x + b(a) - c(a)` and on its divisibility by an integer `k`. -/
theorem qelm_int_atom {n : ℕ} {q : qelmIntLang.Formula (Fin n ⊕ Fin 1)}
    (hq : BoundedFormula.IsAtomic q) : ∃ (m k : ℤ) (b c : qelmIntLang.Term (Fin n)), 0 < k ∧
      ∀ (M N : Type w) [AddCommGroup M] [LinearOrder M] [One M] [qelmIntLang.Structure M]
        [AddCommGroup N] [LinearOrder N] [One N] [qelmIntLang.Structure N],
        QelmIsZGroup M → QelmIsZGroup N → QelmIntCompat M → QelmIntCompat N →
          ∀ (a : Fin n → M) (d : M) (a' : Fin n → N) (d' : N),
            QelmSameSign (m • d + (b.realize a - c.realize a))
              (m • d' + (b.realize a' - c.realize a')) →
            ((∃ y, m • d + (b.realize a - c.realize a) = k • y) ↔
              ∃ y, m • d' + (b.realize a' - c.realize a') = k • y) →
              (q.Realize (Sum.elim a fun _ => d) ↔ q.Realize (Sum.elim a' fun _ => d')) := by
  cases hq with
  | equal t₁ t₂ =>
    obtain ⟨s₁, hs₁⟩ := qelm_term_down.{0, 0, 0, w} t₁
    obtain ⟨s₂, hs₂⟩ := qelm_term_down.{0, 0, 0, w} t₂
    obtain ⟨m₁, b₁, h₁⟩ := qelm_int_term.{w} s₁
    obtain ⟨m₂, b₂, h₂⟩ := qelm_int_term.{w} s₂
    have key : ∀ (M : Type w) [AddCommGroup M] [LinearOrder M] [One M] [qelmIntLang.Structure M],
        QelmIntCompat M → ∀ (a : Fin n → M) (d : M),
          (Formula.Realize (t₁.bdEqual t₂) (Sum.elim a fun _ => d) ↔
            (m₁ - m₂) • d + (b₁.realize a - b₂.realize a) = 0) := by
      intro M _ _ _ _ hM a d
      refine (BoundedFormula.realize_bdEqual _ _).trans ?_
      rw [hs₁, hs₂, h₁ M hM, h₂ M hM, ← sub_eq_zero]
      refine iff_of_eq (congrArg (· = 0) ?_)
      module
    exact ⟨m₁ - m₂, 1, b₁, b₂, one_pos,
      fun M N _ _ _ _ _ _ _ _ _ _ hM hN a d a' d' h _ =>
        (key M hM a d).trans (h.eq_zero.trans (key N hN a' d').symm)⟩
  | rel R ts =>
    cases R with
    | lt =>
      obtain ⟨s₁, hs₁⟩ := qelm_term_down.{0, 0, 0, w} (ts 0)
      obtain ⟨s₂, hs₂⟩ := qelm_term_down.{0, 0, 0, w} (ts 1)
      obtain ⟨m₁, b₁, h₁⟩ := qelm_int_term.{w} s₁
      obtain ⟨m₂, b₂, h₂⟩ := qelm_int_term.{w} s₂
      have key : ∀ (M : Type w) [AddCommGroup M] [LinearOrder M] [One M]
          [qelmIntLang.Structure M], QelmIsZGroup M → QelmIntCompat M → ∀ (a : Fin n → M) (d : M),
            (Formula.Realize (qelmIntLt.boundedFormula ts) (Sum.elim a fun _ => d) ↔
              0 < (m₂ - m₁) • d + (b₂.realize a - b₁.realize a)) := by
        intro M _ _ _ _ hG hM a d
        have := hG.toIsOrderedAddMonoid
        refine BoundedFormula.realize_rel.trans ((hM.lt _).trans ?_)
        rw [hs₁, hs₂, h₁ M hM, h₂ M hM, ← sub_pos]
        refine iff_of_eq (congrArg (0 < ·) ?_)
        module
      exact ⟨m₂ - m₁, 1, b₂, b₁, one_pos,
        fun M N _ _ _ _ _ _ _ _ hG hG' hM hN a d a' d' h _ =>
          (key M hG hM a d).trans (h.1.trans (key N hG' hN a' d').symm)⟩
    | dvd k hk =>
      obtain ⟨s, hs⟩ := qelm_term_down.{0, 0, 0, w} (ts 0)
      obtain ⟨m, b, h⟩ := qelm_int_term.{w} s
      have key : ∀ (M : Type w) [AddCommGroup M] [LinearOrder M] [One M]
          [qelmIntLang.Structure M], QelmIntCompat M → ∀ (a : Fin n → M) (d : M),
            (Formula.Realize ((qelmIntDvd k hk).boundedFormula ts) (Sum.elim a fun _ => d) ↔
              ∃ y, m • d + (b.realize a - (qelmZeroT qelmIntZero).realize a) = (k : ℤ) • y) := by
        intro M _ _ _ _ hM a d
        refine BoundedFormula.realize_rel.trans ((hM.dvd k hk _).trans ?_)
        rw [hs, h M hM, hM.zeroT, sub_zero]
        simp only [natCast_zsmul]
      exact ⟨m, k, b, qelmZeroT qelmIntZero, by omega,
        fun M N _ _ _ _ _ _ _ _ _ _ hM hN a d a' d' _ h1 =>
          (key M hM a d).trans (h1.trans (key N hN a' d').symm)⟩

/-! ### Elimination of quantifiers -/

/-- The pairs `(f x - f y, g x - g y)` for two embeddings of a common substructure into models of
`T_ℤ` have the same signs and the same divisors. -/
theorem qelm_int_linked {M N A : Type w} [AddCommGroup M] [LinearOrder M] [One M]
    [AddCommGroup N] [LinearOrder N] [One N] [qelmIntLang.Structure M] [qelmIntLang.Structure N]
    [qelmIntLang.Structure A] (hG : QelmIsZGroup M) (hG' : QelmIsZGroup N) (hM : QelmIntCompat M)
    (hN : QelmIntCompat N) (f : A ↪[qelmIntLang] M) (g : A ↪[qelmIntLang] N) :
    ∃ H : AddSubgroup (M × N), QelmLinked H ∧ ∀ x y : A, (f x - f y, g x - g y) ∈ H := by
  have := hG.toIsOrderedAddMonoid
  have := hG'.toIsOrderedAddMonoid
  have hf0 : f (funMap qelmIntZero ![]) = 0 := (f.map_fun qelmIntZero _).trans (hM.zero _)
  have hg0 : g (funMap qelmIntZero ![]) = 0 := (g.map_fun qelmIntZero _).trans (hN.zero _)
  have hf1 : f (funMap qelmIntOne ![]) = 1 := (f.map_fun qelmIntOne _).trans (hM.one _)
  have hg1 : g (funMap qelmIntOne ![]) = 1 := (g.map_fun qelmIntOne _).trans (hN.one _)
  have hfa : ∀ x y, f (funMap qelmIntAdd ![x, y]) = f x + f y := fun x y =>
    (f.map_fun qelmIntAdd _).trans (hM.add _)
  have hga : ∀ x y, g (funMap qelmIntAdd ![x, y]) = g x + g y := fun x y =>
    (g.map_fun qelmIntAdd _).trans (hN.add _)
  have hlt : ∀ s t : A, f s < f t ↔ g s < g t := fun s t =>
    (hM.lt (f ∘ ![s, t])).symm.trans ((f.map_rel qelmIntLt ![s, t]).trans
      ((g.map_rel qelmIntLt ![s, t]).symm.trans (hN.lt (g ∘ ![s, t]))))
  have hdvd : ∀ (k : ℕ) (hk : 2 ≤ k) (s : A), (∃ y, f s = k • y) ↔ ∃ y, g s = k • y :=
    fun k hk s => (hM.dvd k hk (f ∘ ![s])).symm.trans ((f.map_rel (qelmIntDvd k hk) ![s]).trans
      ((g.map_rel (qelmIntDvd k hk) ![s]).symm.trans (hN.dvd k hk (g ∘ ![s]))))
  let H : AddSubgroup (M × N) :=
    { carrier := {z | ∃ x y : A, z = (f x - f y, g x - g y)}
      zero_mem' := ⟨funMap qelmIntZero ![], funMap qelmIntZero ![],
        Prod.ext (sub_self _).symm (sub_self _).symm⟩
      add_mem' := by
        rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
        refine ⟨funMap qelmIntAdd ![x, x'], funMap qelmIntAdd ![y, y'], ?_⟩
        rw [hfa, hfa, hga, hga]
        exact Prod.ext (sub_add_sub_comm _ _ _ _) (sub_add_sub_comm _ _ _ _)
      neg_mem' := by
        rintro _ ⟨x, y, rfl⟩
        exact ⟨y, x, Prod.ext (neg_sub _ _) (neg_sub _ _)⟩ }
  refine ⟨H, ⟨⟨funMap qelmIntOne ![], funMap qelmIntZero ![], ?_⟩, ?_, ?_⟩,
    fun x y => ⟨x, y, rfl⟩⟩
  · rw [hf0, hf1, hg0, hg1, sub_zero, sub_zero]
  · rintro _ ⟨x, y, rfl⟩
    exact sub_pos.trans ((hlt y x).trans sub_pos.symm)
  · rintro _ ⟨x, y, rfl⟩ n hn
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    obtain hk | hk := lt_or_ge k 2
    · have h1 : k = 1 := by omega
      subst h1
      exact iff_of_true ⟨f x - f y, by rw [Nat.cast_one, one_smul]⟩
        ⟨g x - g y, by rw [Nat.cast_one, one_smul]⟩
    · let t : qelmIntLang.Term (Fin 2) := qelmAddT qelmIntAdd (Term.var 0)
        (qelmTimesT qelmIntZero qelmIntAdd (k - 1) (Term.var 1))
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have h1 : f (t.realize ![x, y]) = (k : ℤ) • f y + (f x - f y) := by
        rw [← HomClass.realize_term f, hM.addT, hM.timesT, ← natCast_zsmul, hk1]
        change f x + ((k : ℤ) - 1) • f y = _
        module
      have h2 : g (t.realize ![x, y]) = (k : ℤ) • g y + (g x - g y) := by
        rw [← HomClass.realize_term g, hN.addT, hN.timesT, ← natCast_zsmul, hk1]
        change g x + ((k : ℤ) - 1) • g y = _
        module
      have h3 := hdvd k hk (t.realize ![x, y])
      simp only [← natCast_zsmul] at h3
      rw [h1, h2, qelm_dvd_add, qelm_dvd_add] at h3
      exact h3

/-- **Theorem (Elimination for the integers with addition).** The theory `T_ℤ` eliminates
quantifiers in `L_ℤ`, and there is a program that finds the quantifier-free formulas.

In Lean: the language is `qelmIntLang`, and the theory is `qelmIntTheory`. The theorem
`qelm_int_model` says which groups are its models.

Partial: The claim that a program finds the quantifier-free formulas is left out here. -/
@[book "thm:qelm-presburger"]
theorem qelm_presburger : QelmEliminates qelmIntTheory := by
  refine qelm_eliminates_of_test fun n χ hχ M N A _ _ _ _ _ hMT hNT f g a ⟨d, hd⟩ =>
    ⟨N, inferInstance, ElementaryEmbedding.refl qelmIntLang N, ?_⟩
  obtain ⟨_, _, _, hMG, hM⟩ := qelm_int_model.1 hMT
  obtain ⟨_, _, _, hNG, hN⟩ := qelm_int_model.1 hNT
  obtain ⟨Q, hQf, hQa, hQ⟩ := qelm_atoms.{0, 0, 0, 0, 0} hχ.isQF
  have := hQf.to_subtype
  choose m k b c hk hmb using fun q : Q => qelm_int_atom.{0} (hQa q.1 q.2)
  obtain ⟨H, hH, hHm⟩ := qelm_int_linked hMG hNG hM hN f g
  obtain ⟨e, he⟩ := qelm_int_same hH hMG hNG m k hk
    (fun q => ((b q).realize (f ∘ a) - (c q).realize (f ∘ a),
      (b q).realize (g ∘ a) - (c q).realize (g ∘ a))) (fun q => by
      rw [HomClass.realize_term f, HomClass.realize_term f, HomClass.realize_term g,
        HomClass.realize_term g]
      exact hHm _ _) d
  refine ⟨e, (hQ M N _ _ _ _ fun q hq => ?_).1 hd⟩
  have h1 := hmb ⟨q, hq⟩ M N hMG hNG hM hN (f ∘ a) d (g ∘ a) e (he ⟨q, hq⟩).1 (he ⟨q, hq⟩).2
  exact (Subsingleton.elim (default : Fin 0 → N) _) ▸ h1

/-! ### Completeness -/

/-- The integers can be embedded into each model of `T_ℤ`, by `k ↦ k · 1`. -/
theorem qelm_int_embeds {M : Type w} [qelmIntLang.Structure M] [AddCommGroup M] [LinearOrder M]
    [One M] (hG : QelmIsZGroup M) (hM : QelmIntCompat M) : Nonempty (ℤ ↪[qelmIntLang] M) := by
  have := hG.toIsOrderedAddMonoid
  have hlt : ∀ k l : ℤ, k • (1 : M) < l • (1 : M) ↔ k < l := fun k l =>
    zsmul_lt_zsmul_iff_left hG.one_pos
  refine ⟨⟨⟨fun k => k • (1 : M), fun k l h => ?_⟩, ?_, ?_⟩⟩
  · exact le_antisymm (not_lt.1 fun h1 => ((hlt _ _).2 h1).ne' h)
      (not_lt.1 fun h1 => ((hlt _ _).2 h1).ne h)
  · intro n f x
    cases f with
    | zero => exact (zero_smul ℤ (1 : M)).trans (hM.zero _).symm
    | one => exact (one_smul ℤ (1 : M)).trans (hM.one _).symm
    | add =>
      exact (add_smul (x 0) (x 1) (1 : M)).trans
        (hM.add fun i => x i • (1 : M)).symm
  · intro n r x
    cases r with
    | lt => exact (hM.lt _).trans (hlt _ _)
    | dvd k hk =>
      refine (hM.dvd k hk _).trans ?_
      have h1 := hG.dvd_iff (n := (k : ℤ)) (by omega) (x 0)
      simp only [natCast_zsmul] at h1
      refine h1.trans (exists_congr fun y => ?_)
      rw [nsmul_eq_mul]

/-- The integers are a model of `T_ℤ`. -/
instance qelm_int_models : ℤ ⊨ qelmIntTheory :=
  (qelm_int_compat ℤ).model qelm_int_group

/-- **Corollary (The theory of the integers with addition).** `T_ℤ` is complete, so its
consequences are exactly the sentences of `L_ℤ` that are true in `ℤ`. There is a program that
decides if a sentence of `L_ℤ` is true in `ℤ`.

Partial: The claim that a program decides the truth of a sentence is left out here. -/
@[book "cor:qelm-presburger-complete"]
theorem qelm_presburger_complete :
    qelmIntTheory.IsComplete ∧ ∀ σ : qelmIntLang.Sentence, qelmIntTheory ⊨ᵇ σ ↔ ℤ ⊨ σ := by
  have h : qelmIntTheory.IsComplete := by
    refine qelm_complete_of_embeds qelm_presburger (Theory.Model.isSatisfiable ℤ) ℤ fun M => ?_
    obtain ⟨_, _, _, hG, hM⟩ := qelm_int_model.1 M.is_model
    exact qelm_int_embeds hG hM
  exact ⟨h, fun σ => (h.realize_sentence_iff σ ℤ).symm⟩

end Math3.F8
