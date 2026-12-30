/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.MonoidLocalization.Order
import Mathlib.Tactic.FinCases
import Math3.F8.Ch04Integers

/-!
# F8 Chapter 4: Presburger arithmetic is complete

This module defines Presburger arithmetic and proves that it is complete, as in Chapter 4 of the
volume F8. The proof embeds a model of Presburger arithmetic as the nonnegative part of a model of
the theory of the integers.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe w

/-! ### The language and the theory -/

/-- The function symbols `0`, `S` and `+`. -/
inductive QelmPrFunc : ℕ → Type
  | zero : QelmPrFunc 0
  | succ : QelmPrFunc 1
  | add : QelmPrFunc 2

/-- The relation symbol `<`. -/
inductive QelmPrRel : ℕ → Type
  | lt : QelmPrRel 2

/-- The language `{0, S, +, <}` of Presburger arithmetic. -/
def qelmPrLang : Language.{0, 0} :=
  ⟨QelmPrFunc, QelmPrRel⟩

/-- The symbol `0`. -/
abbrev qelmPrZero : qelmPrLang.Functions 0 := QelmPrFunc.zero

/-- The symbol `S`. -/
abbrev qelmPrSucc : qelmPrLang.Functions 1 := QelmPrFunc.succ

/-- The symbol `+`. -/
abbrev qelmPrAdd : qelmPrLang.Functions 2 := QelmPrFunc.add

/-- The symbol `<`. -/
abbrev qelmPrLt : qelmPrLang.Relations 2 := QelmPrRel.lt

/-- The term `S(t)`. -/
def qelmPrSuccT {α : Type} (t : qelmPrLang.Term α) : qelmPrLang.Term α :=
  Functions.apply₁ qelmPrSucc t

/-- The induction axiom `∀ y ((φ(0, y) ∧ ∀ x (φ(x, y) → φ(S(x), y))) → ∀ x φ(x, y))`. The variable
`x` is `Sum.inr ()`, and the variables `y` are `Sum.inl i`. -/
noncomputable def qelmPrInduction {m : ℕ} (φ : qelmPrLang.Formula (Fin m ⊕ Unit)) :
    qelmPrLang.Sentence :=
  mstrAll ((((φ.subst (Sum.elim Term.var fun _ => qelmZeroT qelmPrZero) :
      qelmPrLang.Formula (Fin m)) ⊓
    Formula.iAlls Unit (φ.imp (φ.subst (Sum.elim (fun i => Term.var (Sum.inl i))
      fun _ => qelmPrSuccT (Term.var (Sum.inr ()))) :
        qelmPrLang.Formula (Fin m ⊕ Unit)))).imp (Formula.iAlls Unit φ)))

/-- The axioms of Presburger arithmetic: the axioms Q1 to Q5 and Q8 of Robinson arithmetic, and the
induction axioms. -/
inductive QelmPrAxiom : qelmPrLang.Sentence → Prop
  | q1 : QelmPrAxiom (mstrAll ((qelmPrSuccT (qelmX 0)).equal (qelmZeroT qelmPrZero)).not)
  | q2 : QelmPrAxiom (mstrAll
      (((qelmPrSuccT (qelmX 0)).equal (qelmPrSuccT (qelmX 1))).imp ((qelmX 0).equal (qelmX 1))))
  | q3 : QelmPrAxiom (mstrAll (((qelmX 0).equal (qelmZeroT qelmPrZero)).not.imp
      (Formula.iExs (Fin 1) ((Term.var (Sum.inl (0 : Fin 3))).equal
        (qelmPrSuccT (Term.var (Sum.inr 0)))))))
  | q4 : QelmPrAxiom (mstrAll
      ((qelmAddT qelmPrAdd (qelmX 0) (qelmZeroT qelmPrZero)).equal (qelmX 0)))
  | q5 : QelmPrAxiom (mstrAll ((qelmAddT qelmPrAdd (qelmX 0) (qelmPrSuccT (qelmX 1))).equal
      (qelmPrSuccT (qelmAddT qelmPrAdd (qelmX 0) (qelmX 1)))))
  | q8 : QelmPrAxiom (mstrAll ((qelmLtT qelmPrLt (qelmX 0) (qelmX 1)).iff
      (Formula.iExs (Fin 1) ((qelmAddT qelmPrAdd (Term.var (Sum.inl (0 : Fin 3)))
        (qelmPrSuccT (Term.var (Sum.inr 0)))).equal (Term.var (Sum.inl 1))))))
  | induction {m : ℕ} (φ : qelmPrLang.Formula (Fin m ⊕ Unit)) : QelmPrAxiom (qelmPrInduction φ)

/-- Presburger arithmetic `Pr`: the theory with the axioms Q1 to Q5 and Q8 of Robinson arithmetic
and the induction axioms for all formulas of the language `{0, S, +, <}`. -/
def qelmPrTheory : qelmPrLang.Theory :=
  {σ | QelmPrAxiom σ}

/-! ### The operations of a structure -/

section Raw

variable {N : Type w} [qelmPrLang.Structure N]

variable (N) in
/-- The value of `0`. -/
def qelmPrZ : N := funMap qelmPrZero ![]

/-- The value of `S`. -/
def qelmPrS (x : N) : N := funMap qelmPrSucc ![x]

/-- The value of `+`. -/
def qelmPrP (x y : N) : N := funMap qelmPrAdd ![x, y]

/-- The value of `<`. -/
def qelmPrL (x y : N) : Prop := RelMap qelmPrLt ![x, y]

theorem qelm_pr_zeroT {α : Type} (v : α → N) :
    (qelmZeroT qelmPrZero).realize v = qelmPrZ N :=
  congrArg (funMap qelmPrZero) (Subsingleton.elim _ _)

theorem qelm_pr_succT {α : Type} (t : qelmPrLang.Term α) (v : α → N) :
    (qelmPrSuccT t).realize v = qelmPrS (t.realize v) :=
  Term.realize_functions_apply₁

theorem qelm_pr_addT {α : Type} (s t : qelmPrLang.Term α) (v : α → N) :
    (qelmAddT qelmPrAdd s t).realize v = qelmPrP (s.realize v) (t.realize v) :=
  Term.realize_functions_apply₂

theorem qelm_pr_ltT {α : Type} (s t : qelmPrLang.Term α) (v : α → N) :
    (qelmLtT qelmPrLt s t).Realize v ↔ qelmPrL (s.realize v) (t.realize v) :=
  Formula.realize_rel₂

/-- The meaning of an induction axiom. -/
theorem qelm_pr_induction {m : ℕ} (φ : qelmPrLang.Formula (Fin m ⊕ Unit)) :
    N ⊨ qelmPrInduction φ ↔ ∀ v : Fin m → N, φ.Realize (Sum.elim v fun _ => qelmPrZ N) →
      (∀ x, φ.Realize (Sum.elim v fun _ => x) → φ.Realize (Sum.elim v fun _ => qelmPrS x)) →
      ∀ x, φ.Realize (Sum.elim v fun _ => x) := by
  refine (mstr_realize_all N _).trans (forall_congr' fun v => ?_)
  have h0 : Formula.Realize (φ.subst (Sum.elim Term.var fun _ => qelmZeroT qelmPrZero) :
      qelmPrLang.Formula (Fin m)) v ↔ φ.Realize (Sum.elim v fun _ => qelmPrZ N) := by
    refine BoundedFormula.realize_subst.trans (iff_of_eq (congrArg (fun u => φ.Realize u) ?_))
    funext a
    rcases a with a | a
    · rfl
    · exact qelm_pr_zeroT v
  have hS : ∀ y : Unit → N, Formula.Realize (φ.subst (Sum.elim (fun i => Term.var (Sum.inl i))
      fun _ => qelmPrSuccT (Term.var (Sum.inr ()))) : qelmPrLang.Formula (Fin m ⊕ Unit))
      (Sum.elim v y) ↔ φ.Realize (Sum.elim v fun _ => qelmPrS (y ())) := fun y => by
    refine BoundedFormula.realize_subst.trans (iff_of_eq (congrArg (fun u => φ.Realize u) ?_))
    funext a
    rcases a with a | a
    · rfl
    · exact qelm_pr_succT _ _
  rw [Formula.realize_imp, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iAlls, h0]
  constructor
  · exact fun h h1 h2 x => h ⟨h1, fun y => Formula.realize_imp.2 fun hy =>
      (hS y).2 (h2 (y ()) hy)⟩ fun _ => x
  · exact fun h h1 y => h h1.1 (fun x hx =>
      (hS fun _ => x).1 (Formula.realize_imp.1 (h1.2 fun _ => x) hx)) (y ())

/-- Induction in a model of Presburger arithmetic, for a property `P` that a formula defines. -/
theorem qelm_pr_induct (hN : N ⊨ qelmPrTheory) {m : ℕ} (φ : qelmPrLang.Formula (Fin m ⊕ Unit))
    (v : Fin m → N) {P : N → Prop} (hP : ∀ x, φ.Realize (Sum.elim v fun _ => x) ↔ P x)
    (h0 : P (qelmPrZ N)) (hS : ∀ x, P x → P (qelmPrS x)) (x : N) : P x :=
  (hP x).1 ((qelm_pr_induction φ).1 ((Theory.model_iff _).1 hN _ (.induction φ)) v ((hP _).2 h0)
    (fun y hy => (hP _).2 (hS y ((hP y).1 hy))) x)

end Raw

/-! ### The laws of addition and of the order -/

/-- The laws of addition, order and division with remainder in a model of Presburger arithmetic. -/
structure QelmPrLaws (N : Type w) [AddCommMonoid N] [LinearOrder N] [One N] : Prop where
  cancel : ∀ a b x : N, a + x = b + x → a = b
  le_iff : ∀ a b : N, a ≤ b ↔ ∃ x, a + x = b
  one_ne : (1 : N) ≠ 0
  one_le : ∀ a : N, a ≠ 0 → 1 ≤ a
  div : ∀ n : ℕ, 2 ≤ n → ∀ a : N, ∃ (q : N) (r : ℕ), r < n ∧ a = n • q + r • (1 : N)

/-- The symbols of `{0, S, +, <}` have their usual meaning in `N`. -/
structure QelmPrCompat (N : Type w) [qelmPrLang.Structure N] [AddCommMonoid N] [LinearOrder N]
    [One N] : Prop where
  zero : ∀ x : Fin 0 → N, funMap qelmPrZero x = 0
  succ : ∀ x : Fin 1 → N, funMap qelmPrSucc x = x 0 + 1
  add : ∀ x : Fin 2 → N, funMap qelmPrAdd x = x 0 + x 1
  lt : ∀ x : Fin 2 → N, RelMap qelmPrLt x ↔ x 0 < x 1

/-- Division with remainder in a model of Presburger arithmetic. -/
theorem qelm_pr_div {N : Type w} [qelmPrLang.Structure N] [AddCommMonoid N] [LinearOrder N]
    [One N] (hN : N ⊨ qelmPrTheory) (hC : QelmPrCompat N) {n : ℕ} (hn : 2 ≤ n) (a : N) :
    ∃ (q : N) (r : ℕ), r < n ∧ a = n • q + r • (1 : N) := by
  have hz : qelmPrZ N = 0 := hC.zero _
  have hs : ∀ x : N, qelmPrS x = x + 1 := fun x => hC.succ _
  have hT : ∀ {α : Type} (k : ℕ) (t : qelmPrLang.Term α) (v : α → N),
      (qelmTimesT qelmPrZero qelmPrAdd k t).realize v = k • t.realize v := fun k t v => by
    induction k with
    | zero => exact (qelm_pr_zeroT v).trans (hz.trans (zero_nsmul _).symm)
    | succ k ih =>
      have h1 : (qelmTimesT qelmPrZero qelmPrAdd (k + 1) t).realize v =
          (qelmTimesT qelmPrZero qelmPrAdd k t).realize v + t.realize v :=
        (qelm_pr_addT _ _ _).trans (hC.add _)
      rw [h1, ih, succ_nsmul]
  refine qelm_pr_induct hN (m := 0) (Formula.iExs (Fin 1) (Formula.iSup fun r : Fin n =>
    (Term.var (Sum.inl (Sum.inr ()))).equal (qelmAddT qelmPrAdd
      (qelmTimesT qelmPrZero qelmPrAdd n (Term.var (Sum.inr 0)))
      (qelmTimesT qelmPrZero qelmPrAdd r (qelmPrSuccT (qelmZeroT qelmPrZero)))))) ![]
    (P := fun a => ∃ (q : N) (r : ℕ), r < n ∧ a = n • q + r • (1 : N)) (fun x => ?_) ?_ ?_ a
  · have h1 : ∀ (q : Fin 1 → N) (r : Fin n), Formula.Realize
        ((Term.var (Sum.inl (Sum.inr ()))).equal (qelmAddT qelmPrAdd
          (qelmTimesT qelmPrZero qelmPrAdd n (Term.var (Sum.inr 0)))
          (qelmTimesT qelmPrZero qelmPrAdd r (qelmPrSuccT (qelmZeroT qelmPrZero)))))
        (Sum.elim (Sum.elim (![] : Fin 0 → N) fun _ : Unit => x) q) ↔
        x = n • q 0 + (r : ℕ) • (1 : N) := fun q r => by
      refine Formula.realize_equal.trans (iff_of_eq (congrArg (x = ·) ?_))
      refine (qelm_pr_addT _ _ _).trans ((hC.add _).trans ?_)
      have h2 : (qelmPrSuccT (qelmZeroT qelmPrZero)).realize
          (Sum.elim (Sum.elim (![] : Fin 0 → N) fun _ : Unit => x) q) = 1 := by
        rw [qelm_pr_succT, qelm_pr_zeroT, hs, hz, zero_add]
      exact congrArg₂ (· + ·) (hT _ _ _) ((hT _ _ _).trans (congrArg _ h2))
    refine Formula.realize_iExs.trans ⟨fun ⟨q, h⟩ => ?_, fun ⟨q, r, hr, h⟩ => ?_⟩
    · obtain ⟨r, h⟩ := Formula.realize_iSup.1 h
      exact ⟨q 0, r, r.2, (h1 q r).1 h⟩
    · exact ⟨fun _ => q, Formula.realize_iSup.2 ⟨⟨r, hr⟩, (h1 (fun _ => q) ⟨r, hr⟩).2 h⟩⟩
  · exact ⟨0, 0, by omega, by rw [hz, smul_zero, zero_nsmul, zero_add]⟩
  · rintro x ⟨q, r, hr, rfl⟩
    rw [hs]
    obtain h | h := lt_or_ge (r + 1) n
    · exact ⟨q, r + 1, h, by rw [succ_nsmul, add_assoc]⟩
    · have h1 : n = r + 1 := by omega
      refine ⟨q + 1, 0, by omega, ?_⟩
      rw [zero_nsmul, add_zero, nsmul_add, add_assoc, ← succ_nsmul, ← h1]

/-- In a model of Presburger arithmetic the laws of addition and of the order hold. -/
theorem qelm_pr_model {N : Type w} [qelmPrLang.Structure N] (hN : N ⊨ qelmPrTheory) :
    ∃ (_ : AddCommMonoid N) (_ : LinearOrder N) (_ : One N), QelmPrLaws N ∧ QelmPrCompat N := by
  have law : ∀ {φ : qelmPrLang.Formula (Fin 3)}, QelmPrAxiom (mstrAll φ) →
      ∀ x : Fin 3 → N, φ.Realize x := fun {φ} hφ =>
    (mstr_realize_all N φ).1 ((Theory.model_iff _).1 hN _ hφ)
  have q1 : ∀ x : N, qelmPrS x ≠ qelmPrZ N := fun x h =>
    Formula.realize_not.1 (law .q1 fun _ => x) (Formula.realize_equal.2 (by
      rw [qelm_pr_succT, qelm_pr_zeroT]
      exact h))
  have q2 : ∀ x y : N, qelmPrS x = qelmPrS y → x = y := fun x y h =>
    Formula.realize_equal.1 (Formula.realize_imp.1 (law .q2 ![x, y, y])
      (Formula.realize_equal.2 (by
        rw [qelm_pr_succT, qelm_pr_succT]
        exact h)))
  have q3 : ∀ x : N, x ≠ qelmPrZ N → ∃ y, x = qelmPrS y := fun x h => by
    obtain ⟨y, hy⟩ := Formula.realize_iExs.1 (Formula.realize_imp.1 (law .q3 fun _ => x)
      (Formula.realize_not.2 fun h1 =>
        h ((Formula.realize_equal.1 h1).trans (qelm_pr_zeroT _))))
    exact ⟨y 0, (Formula.realize_equal.1 hy).trans (qelm_pr_succT _ _)⟩
  have q4 : ∀ x : N, qelmPrP x (qelmPrZ N) = x := fun x => by
    have h := Formula.realize_equal.1 (law .q4 fun _ => x)
    rw [qelm_pr_addT, qelm_pr_zeroT] at h
    exact h
  have q5 : ∀ x y : N, qelmPrP x (qelmPrS y) = qelmPrS (qelmPrP x y) := fun x y => by
    have h := Formula.realize_equal.1 (law .q5 ![x, y, y])
    rw [qelm_pr_addT, qelm_pr_succT, qelm_pr_succT, qelm_pr_addT] at h
    exact h
  have q8 : ∀ x y : N, qelmPrL x y ↔ ∃ u, qelmPrP x (qelmPrS u) = y := fun x y => by
    refine (qelm_pr_ltT (qelmX 0) (qelmX 1) ![x, y, y]).symm.trans
      ((Formula.realize_iff.1 (law .q8 ![x, y, y])).trans (Formula.realize_iExs.trans
        ⟨fun ⟨u, hu⟩ => ⟨u 0, ?_⟩, fun ⟨u, hu⟩ => ⟨fun _ => u, Formula.realize_equal.2 ?_⟩⟩))
    · have h := Formula.realize_equal.1 hu
      rw [qelm_pr_addT, qelm_pr_succT] at h
      exact h
    · rw [qelm_pr_addT, qelm_pr_succT]
      exact hu
  let X : ∀ {m : ℕ}, qelmPrLang.Term (Fin m ⊕ Unit) := fun {m} => Term.var (Sum.inr ())
  let Y : ∀ {m : ℕ}, Fin m → qelmPrLang.Term (Fin m ⊕ Unit) := fun {m} i => Term.var (Sum.inl i)
  have h0a : ∀ x : N, qelmPrP (qelmPrZ N) x = x :=
    qelm_pr_induct hN (m := 0) ((qelmAddT qelmPrAdd (qelmZeroT qelmPrZero) X).equal X) ![]
      (fun x => Formula.realize_equal.trans (by
        rw [qelm_pr_addT, qelm_pr_zeroT]
        exact Iff.rfl))
      (q4 _) fun x h => (q5 _ _).trans (congrArg qelmPrS h)
  have hSa : ∀ a x : N, qelmPrP (qelmPrS a) x = qelmPrS (qelmPrP a x) := fun a =>
    qelm_pr_induct hN (m := 1) ((qelmAddT qelmPrAdd (qelmPrSuccT (Y 0)) X).equal
        (qelmPrSuccT (qelmAddT qelmPrAdd (Y 0) X))) ![a]
      (fun x => Formula.realize_equal.trans (by
        rw [qelm_pr_addT, qelm_pr_succT, qelm_pr_succT, qelm_pr_addT]
        exact Iff.rfl))
      ((q4 _).trans (congrArg qelmPrS (q4 a).symm))
      fun x h => (q5 _ _).trans (congrArg qelmPrS (h.trans (q5 a x).symm))
  have hcomm : ∀ a x : N, qelmPrP a x = qelmPrP x a := fun a =>
    qelm_pr_induct hN (m := 1) ((qelmAddT qelmPrAdd (Y 0) X).equal
        (qelmAddT qelmPrAdd X (Y 0))) ![a]
      (fun x => Formula.realize_equal.trans (by
        rw [qelm_pr_addT, qelm_pr_addT]
        exact Iff.rfl))
      ((q4 a).trans (h0a a).symm)
      fun x h => (q5 _ _).trans ((congrArg qelmPrS h).trans (hSa x a).symm)
  have hassoc : ∀ a b x : N, qelmPrP (qelmPrP a b) x = qelmPrP a (qelmPrP b x) := fun a b =>
    qelm_pr_induct hN (m := 2) ((qelmAddT qelmPrAdd (qelmAddT qelmPrAdd (Y 0) (Y 1)) X).equal
        (qelmAddT qelmPrAdd (Y 0) (qelmAddT qelmPrAdd (Y 1) X))) ![a, b]
      (fun x => Formula.realize_equal.trans (by
        simp only [qelm_pr_addT]
        exact Iff.rfl))
      ((q4 _).trans (congrArg (qelmPrP a) (q4 b).symm))
      fun x h => (q5 _ _).trans ((congrArg qelmPrS h).trans
        ((q5 a _).symm.trans (congrArg (qelmPrP a) (q5 b x).symm)))
  have hcancel : ∀ a b x : N, qelmPrP a x = qelmPrP b x → a = b := fun a b =>
    qelm_pr_induct hN (m := 2) (((qelmAddT qelmPrAdd (Y 0) X).equal
        (qelmAddT qelmPrAdd (Y 1) X)).imp ((Y 0).equal (Y 1))) ![a, b]
      (fun x => Formula.realize_imp.trans (imp_congr (Formula.realize_equal.trans (by
        rw [qelm_pr_addT, qelm_pr_addT]
        exact Iff.rfl)) Formula.realize_equal))
      (fun h => (q4 a).symm.trans (h.trans (q4 b)))
      fun x h h1 => h (q2 _ _ ((q5 a x).symm.trans (h1.trans (q5 b x))))
  have hone : ∀ a : N, qelmPrP a (qelmPrS (qelmPrZ N)) = qelmPrS a := fun a =>
    (q5 _ _).trans (congrArg qelmPrS (q4 a))
  have htotal : ∀ y x : N, qelmPrL x y ∨ x = y ∨ qelmPrL y x := fun y => by
    refine qelm_pr_induct hN (m := 1) (qelmLtT qelmPrLt X (Y 0) ⊔ (X.equal (Y 0) ⊔
      qelmLtT qelmPrLt (Y 0) X)) ![y] (P := fun x => qelmPrL x y ∨ x = y ∨ qelmPrL y x)
      (fun x => Formula.realize_sup.trans (or_congr (qelm_pr_ltT _ _ _)
        (Formula.realize_sup.trans (or_congr Formula.realize_equal (qelm_pr_ltT _ _ _)))))
      ?_ fun x h => ?_
    · by_cases hy : y = qelmPrZ N
      · exact Or.inr (Or.inl hy.symm)
      · obtain ⟨u, hu⟩ := q3 y hy
        exact Or.inl ((q8 _ _).2 ⟨u, (h0a _).trans hu.symm⟩)
    · obtain h | h | h := h
      · obtain ⟨u, hu⟩ := (q8 _ _).1 h
        by_cases hu0 : u = qelmPrZ N
        · rw [hu0, hone] at hu
          exact Or.inr (Or.inl hu)
        · obtain ⟨t, rfl⟩ := q3 u hu0
          exact Or.inl ((q8 _ _).2 ⟨t, (hSa _ _).trans ((q5 _ _).symm.trans hu)⟩)
      · exact Or.inr (Or.inr ((q8 _ _).2 ⟨qelmPrZ N, (hone y).trans (congrArg qelmPrS h.symm)⟩))
      · obtain ⟨u, hu⟩ := (q8 _ _).1 h
        exact Or.inr (Or.inr ((q8 _ _).2 ⟨qelmPrS u, (q5 _ _).trans (congrArg qelmPrS hu)⟩))
  have hneg : ∀ a u t : N, qelmPrP (qelmPrP a (qelmPrS u)) t ≠ a := fun a u t h => by
    rw [hassoc, hcomm a, hSa] at h
    exact q1 _ (hcancel _ _ a (h.trans (h0a a).symm))
  let _ : AddCommMonoid N :=
    { add := qelmPrP
      zero := qelmPrZ N
      add_assoc := hassoc
      zero_add := h0a
      add_zero := q4
      add_comm := hcomm
      nsmul := @nsmulRec N ⟨qelmPrZ N⟩ ⟨qelmPrP⟩ }
  let _ : LinearOrder N :=
    { le := fun a b => ∃ x, qelmPrP a x = b
      lt := qelmPrL
      le_refl := fun a => ⟨_, q4 a⟩
      le_trans := fun a b d ⟨x, hx⟩ ⟨y, hy⟩ =>
        ⟨qelmPrP x y, (hassoc _ _ _).symm.trans ((congrArg (qelmPrP · y) hx).trans hy)⟩
      le_antisymm := fun a b ⟨x, hx⟩ ⟨y, hy⟩ => by
        by_cases h : x = qelmPrZ N
        · rw [h, q4] at hx
          exact hx
        · obtain ⟨u, rfl⟩ := q3 x h
          rw [← hx] at hy
          exact absurd hy (hneg a u y)
      le_total := fun a b => by
        obtain h | h | h := htotal b a
        · obtain ⟨u, hu⟩ := (q8 _ _).1 h
          exact Or.inl ⟨_, hu⟩
        · exact Or.inl ⟨_, (q4 a).trans h⟩
        · obtain ⟨u, hu⟩ := (q8 _ _).1 h
          exact Or.inr ⟨_, hu⟩
      lt_iff_le_not_ge := fun a b => by
        refine (q8 a b).trans ⟨fun ⟨u, hu⟩ => ⟨⟨_, hu⟩, fun ⟨y, hy⟩ => ?_⟩, fun ⟨⟨x, hx⟩, h⟩ => ?_⟩
        · rw [← hu] at hy
          exact hneg a u y hy
        · by_cases h1 : x = qelmPrZ N
          · rw [h1, q4] at hx
            exact absurd ⟨_, (q4 b).trans hx.symm⟩ h
          · obtain ⟨u, rfl⟩ := q3 x h1
            exact ⟨u, hx⟩
      toDecidableLE := Classical.decRel _ }
  let _ : One N := ⟨qelmPrS (qelmPrZ N)⟩
  have hC : QelmPrCompat N := by
    refine ⟨fun x => congrArg (funMap qelmPrZero) (Subsingleton.elim _ _), fun x => ?_,
      fun x => ?_, fun x => ?_⟩
    · have h : x = ![x 0] := funext fun i => by
        fin_cases i
        rfl
      exact (congrArg (funMap qelmPrSucc) h).trans (hone (x 0)).symm
    · have h : x = ![x 0, x 1] := funext fun i => by
        fin_cases i <;> rfl
      exact congrArg (funMap qelmPrAdd) h
    · have h : x = ![x 0, x 1] := funext fun i => by
        fin_cases i <;> rfl
      exact iff_of_eq (congrArg (RelMap qelmPrLt) h)
  refine ⟨inferInstance, inferInstance, inferInstance, ⟨hcancel, fun _ _ => Iff.rfl, q1 _,
    fun a ha => ?_, fun n hn => qelm_pr_div hN hC hn⟩, hC⟩
  obtain ⟨u, hu⟩ := q3 a ha
  exact ⟨u, (hSa _ _).trans ((congrArg qelmPrS (h0a u)).trans hu.symm)⟩

/-! ### The group of a model -/

/-- The map `f` identifies `N` with the set of the elements `≥ 0` of the ordered group `G`. -/
structure QelmPrCone {N G : Type w} [AddCommMonoid N] [LinearOrder N] [One N] [AddCommGroup G]
    [LinearOrder G] [One G] (f : N → G) : Prop where
  zero : f 0 = 0
  one : f 1 = 1
  add : ∀ a b, f (a + b) = f a + f b
  lt : ∀ a b, f a < f b ↔ a < b
  nonneg : ∀ g, 0 ≤ g ↔ ∃ a, f a = g

/-- The element `a - 0` of the group of differences. -/
def qelmPrOf {N : Type w} [AddCommMonoid N] (a : N) : Algebra.GrothendieckAddGroup N :=
  AddLocalization.mk a 0

/-- The group of the differences `a - b` of elements of `N` is a model of `T_ℤ`, and `N` is the set
of its elements `≥ 0`. -/
theorem qelm_pr_group {N : Type w} [AddCommMonoid N] [LinearOrder N] [One N]
    (h : QelmPrLaws N) : ∃ (G : Type w) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : One G)
      (f : N → G), QelmIsZGroup G ∧ QelmPrCone f := by
  have h1 : ∀ a b : N, a ≤ b → ∀ x, a + x ≤ b + x := fun a b hab x => by
    obtain ⟨y, rfl⟩ := (h.le_iff _ _).1 hab
    exact (h.le_iff _ _).2 ⟨y, add_right_comm _ _ _⟩
  have h2 : ∀ x a b : N, x + a ≤ x + b → a ≤ b := fun x a b hab => by
    obtain ⟨y, hy⟩ := (h.le_iff _ _).1 hab
    refine (h.le_iff _ _).2 ⟨y, h.cancel _ _ x ?_⟩
    rw [add_comm _ x, ← add_assoc, hy, add_comm]
  have : IsOrderedCancelAddMonoid N :=
    { add_le_add_left := h1
      le_of_add_le_add_left := h2 }
  let _ : One (Algebra.GrothendieckAddGroup N) := ⟨qelmPrOf 1⟩
  have hadd : ∀ a b : N, qelmPrOf (a + b) = qelmPrOf a + qelmPrOf b := fun a b => by
    refine Eq.trans ?_ (AddLocalization.mk_add a b 0 0).symm
    rw [add_zero]
    rfl
  have hzero : qelmPrOf (0 : N) = 0 := AddLocalization.mk_zero
  have hlt : ∀ a b : N, qelmPrOf a < qelmPrOf b ↔ a < b := fun a b => by
    refine AddLocalization.mk_lt_mk.trans ?_
    rw [AddSubmonoid.coe_zero, zero_add, zero_add]
  have hsurj : ∀ g : Algebra.GrothendieckAddGroup N, ∃ a b : N,
      g + qelmPrOf b = qelmPrOf a := fun g => by
    refine AddLocalization.induction_on g fun ⟨a, b⟩ => ⟨a, b, ?_⟩
    refine (AddLocalization.mk_add a b b 0).trans ?_
    have h3 : ((0 : (⊤ : AddSubmonoid N)) : N) + (a + b) =
        ((b + 0 : (⊤ : AddSubmonoid N)) : N) + a := by
      rw [AddSubmonoid.coe_zero, zero_add, add_zero, add_comm]
    exact le_antisymm (AddLocalization.mk_le_mk.2 h3.le) (AddLocalization.mk_le_mk.2 h3.ge)
  have hsmul : ∀ (n : ℕ) (a : N), qelmPrOf (n • a) = n • qelmPrOf a := fun n a => by
    induction n with
    | zero => rw [zero_nsmul, zero_nsmul, hzero]
    | succ n ih => rw [succ_nsmul, succ_nsmul, hadd, ih]
  have h0 : ∀ a : N, 0 ≤ a := fun a => (h.le_iff _ _).2 ⟨a, zero_add a⟩
  have hnonneg : ∀ g : Algebra.GrothendieckAddGroup N, 0 ≤ g ↔ ∃ a, qelmPrOf a = g := fun g => by
    constructor
    · intro hg
      obtain ⟨a, b, hab⟩ := hsurj g
      have h3 : b ≤ a := by
        refine not_lt.1 fun h4 => not_le.2 ((hlt a b).2 h4) ?_
        rw [← hab]
        exact le_add_of_nonneg_left hg
      obtain ⟨x, rfl⟩ := (h.le_iff _ _).1 h3
      rw [hadd, add_comm] at hab
      exact ⟨x, (add_left_cancel hab).symm⟩
    · rintro ⟨a, rfl⟩
      rw [← hzero]
      exact not_lt.1 fun h3 => not_lt.2 (h0 a) ((hlt a 0).1 h3)
  refine ⟨Algebra.GrothendieckAddGroup N, inferInstance, inferInstance, inferInstance, qelmPrOf,
    ⟨inferInstance, ?_, ?_, ?_⟩, ⟨hzero, rfl, hadd, hlt, hnonneg⟩⟩
  · rw [← hzero]
    exact (hlt 0 1).2 (lt_of_le_of_ne (h0 1) h.one_ne.symm)
  · rintro x ⟨hx0, hx1⟩
    obtain ⟨a, rfl⟩ := (hnonneg x).1 hx0.le
    have h3 : a ≠ 0 := fun ha => by
      rw [ha, hzero] at hx0
      exact lt_irrefl _ hx0
    exact not_lt.2 (h.one_le a h3) ((hlt a 1).1 hx1)
  · intro n hn x
    obtain ⟨a, b, hab⟩ := hsurj x
    obtain ⟨q, r, hr, hq⟩ := h.div n hn (a + (n - 1) • b)
    refine ⟨qelmPrOf q - qelmPrOf b, r, hr, ?_⟩
    have h3 : qelmPrOf a + (n - 1) • qelmPrOf b =
        n • qelmPrOf q + r • (1 : Algebra.GrothendieckAddGroup N) := by
      have h4 := congrArg qelmPrOf hq
      rw [hadd, hadd, hsmul, hsmul, hsmul] at h4
      exact h4
    have h5 : n • qelmPrOf b = (n - 1) • qelmPrOf b + qelmPrOf b := by
      rw [← succ_nsmul]
      congr 1
      omega
    rw [nsmul_sub, sub_add_eq_add_sub, ← h3, ← hab, eq_sub_iff_add_eq, h5]
    abel

/-! ### The translation of the sentences -/

/-- The translation of a function symbol. -/
def qelmPrFuncPlus {α : Type} :
    ∀ {l : ℕ}, QelmPrFunc l → (Fin l → qelmIntLang.Term α) → qelmIntLang.Term α
  | _, .zero, _ => qelmZeroT qelmIntZero
  | _, .succ, t => qelmAddT qelmIntAdd (t 0) qelmOneT
  | _, .add, t => qelmAddT qelmIntAdd (t 0) (t 1)

/-- The translation of a term: `t + 1` in the place of `S(t)`. -/
def qelmPrTermPlus {α : Type} : qelmPrLang.Term α → qelmIntLang.Term α
  | .var a => .var a
  | .func g t => qelmPrFuncPlus g fun i => qelmPrTermPlus (t i)

/-- The translation of a relation symbol. -/
def qelmPrRelPlus {α : Type} {n : ℕ} : ∀ {l : ℕ}, QelmPrRel l →
    (Fin l → qelmIntLang.Term (α ⊕ Fin n)) → qelmIntLang.BoundedFormula α n
  | _, .lt, t => Relations.boundedFormula₂ qelmIntLt (t 0) (t 1)

/-- The formula `φ⁺`: it has `t + 1` in the place of `S(t)`, and each quantifier ranges over the
elements `y ≥ 0` only. -/
def qelmPrPlus {α : Type} :
    ∀ {n : ℕ}, qelmPrLang.BoundedFormula α n → qelmIntLang.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal s t => .equal (qelmPrTermPlus s) (qelmPrTermPlus t)
  | _, .rel R t => qelmPrRelPlus R fun i => qelmPrTermPlus (t i)
  | _, .imp φ ψ => .imp (qelmPrPlus φ) (qelmPrPlus ψ)
  | n, .all φ => .all (.imp (∼(Relations.boundedFormula₂ qelmIntLt
      (Term.var (Sum.inr (Fin.last n))) (qelmZeroT qelmIntZero))) (qelmPrPlus φ))

section Plus

variable {N G : Type w} [qelmPrLang.Structure N] [AddCommMonoid N] [LinearOrder N] [One N]
  [qelmIntLang.Structure G] [AddCommGroup G] [LinearOrder G] [One G] {f : N → G}
  (hf : QelmPrCone f) (hN : QelmPrCompat N) (hG : QelmIntCompat G) {α : Type}

include hf hN hG

theorem qelm_pr_func {l : ℕ} (g : QelmPrFunc l) (t : Fin l → qelmIntLang.Term α) (x : Fin l → N)
    (v : α → G) (h : ∀ i, (t i).realize v = f (x i)) :
    (qelmPrFuncPlus g t).realize v = f (funMap (L := qelmPrLang) g x) := by
  cases g with
  | zero => exact (hG.zeroT _).trans (hf.zero.symm.trans (congrArg f (hN.zero x)).symm)
  | succ =>
    have h1 : (qelmPrFuncPlus .succ t).realize v = (t 0).realize v + qelmOneT.realize v :=
      hG.addT _ _ _
    rw [h1, h 0, hG.oneT, ← hf.one, ← hf.add]
    exact congrArg f (hN.succ x).symm
  | add =>
    have h1 : (qelmPrFuncPlus .add t).realize v = (t 0).realize v + (t 1).realize v :=
      hG.addT _ _ _
    rw [h1, h 0, h 1, ← hf.add]
    exact congrArg f (hN.add x).symm

theorem qelm_pr_term (t : qelmPrLang.Term α) (v : α → N) :
    (qelmPrTermPlus t).realize (f ∘ v) = f (t.realize v) := by
  induction t with
  | var a => rfl
  | func g t ih => exact qelm_pr_func hf hN hG g _ _ _ ih

theorem qelm_pr_rel {n l : ℕ} (R : QelmPrRel l) (t : Fin l → qelmIntLang.Term (α ⊕ Fin n))
    (x : Fin l → N) (v : α → G) (xs : Fin n → G)
    (h : ∀ i, (t i).realize (Sum.elim v xs) = f (x i)) :
    (qelmPrRelPlus R t).Realize v xs ↔ RelMap (L := qelmPrLang) R x := by
  cases R with
  | lt =>
    refine BoundedFormula.realize_rel₂.trans ((hG.lt _).trans (Iff.trans ?_ (hN.lt x).symm))
    refine Iff.trans (iff_of_eq (congrArg₂ (· < ·) (h 0) (h 1))) (hf.lt _ _)

theorem qelm_pr_plus {n : ℕ} (φ : qelmPrLang.BoundedFormula α n) (v : α → N) :
    ∀ xs : Fin n → N, (qelmPrPlus φ).Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  have hinj : Function.Injective f := fun a b h => by
    obtain h1 | h1 | h1 := lt_trichotomy a b
    · exact absurd h ((hf.lt _ _).2 h1).ne
    · exact h1
    · exact absurd h.symm ((hf.lt _ _).2 h1).ne
  have hterm : ∀ {n : ℕ} (t : qelmPrLang.Term (α ⊕ Fin n)) (xs : Fin n → N),
      (qelmPrTermPlus t).realize (Sum.elim (f ∘ v) (f ∘ xs)) = f (t.realize (Sum.elim v xs)) :=
    fun t xs => by
      rw [← Sum.comp_elim]
      exact qelm_pr_term hf hN hG t _
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal s t =>
    intro xs
    refine Iff.trans (iff_of_eq (congrArg₂ (· = ·) (hterm s xs) (hterm t xs))) hinj.eq_iff
  | rel R t => exact fun xs => qelm_pr_rel hf hN hG R _ _ _ _ fun i => hterm (t i) xs
  | imp φ ψ ih₁ ih₂ => exact fun xs => imp_congr (ih₁ xs) (ih₂ xs)
  | @all n φ ih =>
    intro xs
    have key : ∀ g : G, (BoundedFormula.imp (∼(Relations.boundedFormula₂ qelmIntLt
        (Term.var (Sum.inr (Fin.last n))) (qelmZeroT qelmIntZero))) (qelmPrPlus φ)).Realize
        (f ∘ v) (Fin.snoc (f ∘ xs) g) ↔
        (0 ≤ g → (qelmPrPlus φ).Realize (f ∘ v) (Fin.snoc (f ∘ xs) g)) := fun g => by
      refine BoundedFormula.realize_imp.trans (imp_congr
        (BoundedFormula.realize_not.trans ((not_congr ?_).trans not_lt)) Iff.rfl)
      refine BoundedFormula.realize_rel₂.trans ((hG.lt _).trans ?_)
      exact iff_of_eq (congrArg₂ (· < ·) (Fin.snoc_last (α := fun _ => G) g (f ∘ xs)) (hG.zeroT _))
    refine BoundedFormula.realize_all.trans (Iff.trans ?_ BoundedFormula.realize_all.symm)
    constructor
    · intro h a
      have h1 := (key (f a)).1 (h (f a)) ((hf.nonneg _).2 ⟨a, rfl⟩)
      rw [← Fin.comp_snoc] at h1
      exact (ih _).1 h1
    · intro h g
      refine (key g).2 fun hg => ?_
      obtain ⟨a, rfl⟩ := (hf.nonneg g).1 hg
      rw [← Fin.comp_snoc]
      exact (ih _).2 (h a)

end Plus

/-! ### Completeness -/

/-- The standard model `(ℕ, 0, S, +, <)`. -/
instance qelmPrNat : qelmPrLang.Structure ℕ where
  funMap
    | QelmPrFunc.zero, _ => 0
    | QelmPrFunc.succ, x => x 0 + 1
    | QelmPrFunc.add, x => x 0 + x 1
  RelMap
    | QelmPrRel.lt, x => x 0 < x 1

/-- The natural numbers are a model of Presburger arithmetic. -/
instance qelm_pr_nat : ℕ ⊨ qelmPrTheory := by
  refine (Theory.model_iff _).2 fun σ hσ => ?_
  cases hσ with
  | q1 => exact (mstr_realize_all ℕ _).2 fun x h => Nat.succ_ne_zero (x 0) h
  | q2 => exact (mstr_realize_all ℕ _).2 fun x h => Nat.succ_injective h
  | q3 =>
    refine (mstr_realize_all ℕ _).2 fun x => Formula.realize_imp.2 fun h =>
      Formula.realize_iExs.2 ⟨fun _ => x 0 - 1, ?_⟩
    have h1 : x 0 ≠ 0 := h
    exact (by omega : x 0 = x 0 - 1 + 1)
  | q4 => exact (mstr_realize_all ℕ _).2 fun x => Nat.add_zero (x 0)
  | q5 => exact (mstr_realize_all ℕ _).2 fun x => Nat.add_succ (x 0) (x 1)
  | q8 =>
    refine (mstr_realize_all ℕ _).2 fun x => Formula.realize_iff.2 ⟨fun h =>
      Formula.realize_iExs.2 ⟨fun _ => x 1 - x 0 - 1, ?_⟩, fun h => ?_⟩
    · have h1 : x 0 < x 1 := h
      exact (by omega : x 0 + (x 1 - x 0 - 1 + 1) = x 1)
    · obtain ⟨u, hu⟩ := Formula.realize_iExs.1 h
      have h1 : x 0 + (u 0 + 1) = x 1 := hu
      exact (by omega : x 0 < x 1)
  | induction φ =>
    refine (qelm_pr_induction φ).2 fun v h0 hS x => ?_
    induction x with
    | zero => exact h0
    | succ x ih => exact hS x ih

/-- A sentence `σ` is true in a model of Presburger arithmetic if and only if `σ⁺` is true in
`ℤ`. -/
theorem qelm_pr_sentence {N : Type} [qelmPrLang.Structure N] (hN : N ⊨ qelmPrTheory)
    (σ : qelmPrLang.Sentence) : N ⊨ σ ↔ ℤ ⊨ (qelmPrPlus σ : qelmIntLang.Sentence) := by
  obtain ⟨_, _, _, hL, hC⟩ := qelm_pr_model hN
  obtain ⟨G, _, _, _, f, hG, hf⟩ := qelm_pr_group hL
  have : G ⊨ qelmIntTheory := (qelm_int_compat G).model hG
  have h1 := qelm_presburger_complete.1.realize_sentence_iff (qelmPrPlus σ) G
  have h2 := qelm_pr_plus hf hC (qelm_int_compat G) σ default default
  rw [Subsingleton.elim (f ∘ (default : Empty → N)) default,
    Subsingleton.elim (f ∘ (default : Fin 0 → N)) default] at h2
  exact h2.symm.trans (h1.trans (qelm_presburger_complete.2 _))

/-- **Corollary (Presburger arithmetic is complete).** `Pr` is complete. A program decides which
sentences of `{0, S, +, <}` are true in `ℕ`.

In Lean: `Pr` is `qelmPrTheory`, whose axioms are the axioms Q1 to Q5 and Q8 of Robinson arithmetic
and the induction axioms for all formulas of the language. The theorem says also that the
consequences of `Pr` are exactly the sentences that are true in `ℕ`.

Partial: The claim that a program decides the truth of a sentence is left out here. -/
@[book "cor:qelm-pr-complete"]
theorem qelm_pr_complete :
    qelmPrTheory.IsComplete ∧ ∀ σ : qelmPrLang.Sentence, qelmPrTheory ⊨ᵇ σ ↔ ℕ ⊨ σ := by
  have h : qelmPrTheory.IsComplete := by
    refine ⟨Theory.Model.isSatisfiable ℕ, fun σ => ?_⟩
    by_cases hσ : ℕ ⊨ σ
    · exact Or.inl (Theory.models_sentence_iff.2 fun M =>
        (qelm_pr_sentence M.is_model σ).2 ((qelm_pr_sentence qelm_pr_nat σ).1 hσ))
    · refine Or.inr (Theory.models_sentence_iff.2 fun M => (Sentence.realize_not M).2 fun h => ?_)
      exact hσ ((qelm_pr_sentence qelm_pr_nat σ).2 ((qelm_pr_sentence M.is_model σ).1 h))
  exact ⟨h, fun σ => (h.realize_sentence_iff σ ℕ).symm⟩

end Math3.F8
