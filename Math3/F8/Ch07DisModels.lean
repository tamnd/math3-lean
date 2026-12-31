/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch07Orders
import Math3.F8.Ch04OrderedGroups
import Mathlib.Algebra.Order.Group.End
import Mathlib.Order.Hom.Lex

/-!
# F8 Chapter 7: the models of the theory of discrete orders

This module has the language `{<, S, S⁻¹}` and the theory `T_dis` of the discrete orders without
ends. It shows that each model is isomorphic to `I × ℤ` with the lexicographic order, where `I` is
the order of the classes of elements at finite distance. It also describes the quantifier-free type
of a tuple in such a model, and finds a partner for one more element. The module
`Ch07DiscreteOrders` has the main theorem.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe w w' w₁ w₂

/-! ### The language and the theory -/

/-- The function symbols `S` and `S⁻¹`. -/
inductive MtypDisFunc : ℕ → Type
  | succ : MtypDisFunc 1
  | pred : MtypDisFunc 1

/-- The relation symbol `<`. -/
inductive MtypDisRel : ℕ → Type
  | lt : MtypDisRel 2

/-- The language `{<, S, S⁻¹}` of the discrete orders. -/
def mtypDisLang : Language.{0, 0} :=
  ⟨MtypDisFunc, MtypDisRel⟩

/-- The symbol `S`. -/
abbrev mtypDisSucc : mtypDisLang.Functions 1 := MtypDisFunc.succ

/-- The symbol `S⁻¹`. -/
abbrev mtypDisPred : mtypDisLang.Functions 1 := MtypDisFunc.pred

/-- The symbol `<`. -/
abbrev mtypDisLt : mtypDisLang.Relations 2 := MtypDisRel.lt

/-- The term `S(t)`. -/
def mtypDisSuccT {α : Type w₁} (t : mtypDisLang.Term α) : mtypDisLang.Term α :=
  Functions.apply₁ mtypDisSucc t

/-- The term `S⁻¹(t)`. -/
def mtypDisPredT {α : Type w₁} (t : mtypDisLang.Term α) : mtypDisLang.Term α :=
  Functions.apply₁ mtypDisPred t

/-- The axioms of `T_dis`: `<` is a linear order, `S(S⁻¹(x)) = x = S⁻¹(S(x))`, `x < S(x)`, and no
`y` lies strictly between `x` and `S(x)`. -/
inductive MtypDisAxiom : mtypDisLang.Sentence → Prop
  | irrefl : MtypDisAxiom (mstrAll (qelmLtT mtypDisLt (qelmX 0) (qelmX 0)).not)
  | trans : MtypDisAxiom (mstrAll ((qelmLtT mtypDisLt (qelmX 0) (qelmX 1)).imp
      ((qelmLtT mtypDisLt (qelmX 1) (qelmX 2)).imp (qelmLtT mtypDisLt (qelmX 0) (qelmX 2)))))
  | total : MtypDisAxiom (mstrAll (qelmLtT mtypDisLt (qelmX 0) (qelmX 1) ⊔
      ((qelmX 0).equal (qelmX 1) ⊔ qelmLtT mtypDisLt (qelmX 1) (qelmX 0))))
  | succ_pred : MtypDisAxiom (mstrAll ((mtypDisSuccT (mtypDisPredT (qelmX 0))).equal (qelmX 0)))
  | pred_succ : MtypDisAxiom (mstrAll ((mtypDisPredT (mtypDisSuccT (qelmX 0))).equal (qelmX 0)))
  | lt_succ : MtypDisAxiom (mstrAll (qelmLtT mtypDisLt (qelmX 0) (mtypDisSuccT (qelmX 0))))
  | gap : MtypDisAxiom (mstrAll (qelmLtT mtypDisLt (qelmX 0) (qelmX 1) ⊓
      qelmLtT mtypDisLt (qelmX 1) (mtypDisSuccT (qelmX 0))).not)

/-- The theory `T_dis` of the discrete orders without ends, in the language `{<, S, S⁻¹}`. -/
def mtypDisTheory : mtypDisLang.Theory :=
  {σ | MtypDisAxiom σ}

/-! ### The operations of a structure -/

section Raw

variable {M : Type w} [mtypDisLang.Structure M]

/-- The value of `S`. -/
def mtypDisS (x : M) : M := funMap mtypDisSucc ![x]

/-- The value of `S⁻¹`. -/
def mtypDisP (x : M) : M := funMap mtypDisPred ![x]

/-- The value of `<`. -/
def mtypDisL (x y : M) : Prop := RelMap mtypDisLt ![x, y]

theorem mtyp_dis_succT {α : Type w₁} (t : mtypDisLang.Term α) (v : α → M) :
    (mtypDisSuccT t).realize v = mtypDisS (t.realize v) :=
  Term.realize_functions_apply₁

theorem mtyp_dis_predT {α : Type w₁} (t : mtypDisLang.Term α) (v : α → M) :
    (mtypDisPredT t).realize v = mtypDisP (t.realize v) :=
  Term.realize_functions_apply₁

theorem mtyp_dis_ltT {α : Type w₁} (s t : mtypDisLang.Term α) (v : α → M) :
    (qelmLtT mtypDisLt s t).Realize v ↔ mtypDisL (s.realize v) (t.realize v) :=
  Formula.realize_rel₂

theorem mtyp_dis_fun_succ (x : Fin 1 → M) : funMap mtypDisSucc x = mtypDisS (x 0) :=
  congrArg (funMap mtypDisSucc) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)

theorem mtyp_dis_fun_pred (x : Fin 1 → M) : funMap mtypDisPred x = mtypDisP (x 0) :=
  congrArg (funMap mtypDisPred) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)

theorem mtyp_dis_rel (x : Fin 2 → M) : RelMap mtypDisLt x ↔ mtypDisL (x 0) (x 1) :=
  iff_of_eq (congrArg (RelMap mtypDisLt) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))

end Raw

/-- The structure `M` is given by a linear order and an order isomorphism `σ` that moves each
element to the next one. -/
structure MtypDisCompat (M : Type w) [LinearOrder M] [mtypDisLang.Structure M] (σ : M ≃o M) :
    Prop where
  succ : ∀ x : M, mtypDisS x = σ x
  pred : ∀ x : M, mtypDisP x = σ.symm x
  lt : ∀ x y : M, mtypDisL x y ↔ x < y
  up : ∀ x : M, x < σ x
  gap : ∀ x y : M, x < y → σ x ≤ y

theorem MtypDisCompat.model {M : Type w} [LinearOrder M] [mtypDisLang.Structure M] {σ : M ≃o M}
    (h : MtypDisCompat M σ) : M ⊨ mtypDisTheory := by
  have hl : ∀ (s t : mtypDisLang.Term (Fin 3)) (x : Fin 3 → M),
      (qelmLtT mtypDisLt s t).Realize x ↔ s.realize x < t.realize x := fun s t x =>
    (mtyp_dis_ltT s t x).trans (h.lt _ _)
  refine (Theory.model_iff _).2 fun φ hφ => ?_
  cases hφ with
  | irrefl =>
    exact (mstr_realize_all M _).2 fun x => Formula.realize_not.2 fun h1 =>
      lt_irrefl _ ((hl _ _ x).1 h1)
  | trans =>
    exact (mstr_realize_all M _).2 fun x => Formula.realize_imp.2 fun h1 =>
      Formula.realize_imp.2 fun h2 => (hl _ _ x).2 (((hl _ _ x).1 h1).trans ((hl _ _ x).1 h2))
  | total =>
    refine (mstr_realize_all M _).2 fun x => Formula.realize_sup.2 ?_
    rcases lt_trichotomy (x 0) (x 1) with h1 | h1 | h1
    · exact Or.inl ((hl _ _ x).2 h1)
    · exact Or.inr (Formula.realize_sup.2 (Or.inl (Formula.realize_equal.2 h1)))
    · exact Or.inr (Formula.realize_sup.2 (Or.inr ((hl _ _ x).2 h1)))
  | succ_pred =>
    refine (mstr_realize_all M _).2 fun x => Formula.realize_equal.2 ?_
    rw [mtyp_dis_succT, mtyp_dis_predT, h.succ, h.pred]
    exact σ.apply_symm_apply _
  | pred_succ =>
    refine (mstr_realize_all M _).2 fun x => Formula.realize_equal.2 ?_
    rw [mtyp_dis_predT, mtyp_dis_succT, h.succ, h.pred]
    exact σ.symm_apply_apply _
  | lt_succ =>
    refine (mstr_realize_all M _).2 fun x => (hl _ _ x).2 ?_
    rw [mtyp_dis_succT, h.succ]
    exact h.up _
  | gap =>
    refine (mstr_realize_all M _).2 fun x => Formula.realize_not.2 fun h1 => ?_
    obtain ⟨h2, h3⟩ := Formula.realize_inf.1 h1
    have h4 := (hl _ _ x).1 h3
    rw [mtyp_dis_succT, h.succ] at h4
    exact absurd h4 (not_lt_of_ge (h.gap _ _ ((hl _ _ x).1 h2)))

/-- A model of `T_dis` is a linear order with a map `σ` to the next element. -/
theorem mtyp_dis_compat (N : Type w) [mtypDisLang.Structure N] [hN : N ⊨ mtypDisTheory] :
    ∃ (_ : LinearOrder N) (σ : N ≃o N), MtypDisCompat N σ := by
  have law : ∀ {φ : mtypDisLang.Formula (Fin 3)}, MtypDisAxiom (mstrAll φ) →
      ∀ x : Fin 3 → N, φ.Realize x := fun {φ} hφ =>
    (mstr_realize_all N φ).1 ((Theory.model_iff _).1 hN _ hφ)
  have irr : ∀ x : N, ¬mtypDisL x x := fun x h =>
    Formula.realize_not.1 (law .irrefl fun _ => x) ((mtyp_dis_ltT _ _ _).2 h)
  have tr : ∀ x y z : N, mtypDisL x y → mtypDisL y z → mtypDisL x z := fun x y z h1 h2 =>
    (mtyp_dis_ltT (qelmX 0) (qelmX 2) ![x, y, z]).1
      (Formula.realize_imp.1 (Formula.realize_imp.1 (law .trans ![x, y, z])
        ((mtyp_dis_ltT (qelmX 0) (qelmX 1) ![x, y, z]).2 h1))
        ((mtyp_dis_ltT (qelmX 1) (qelmX 2) ![x, y, z]).2 h2))
  have tot : ∀ x y : N, mtypDisL x y ∨ x = y ∨ mtypDisL y x := fun x y =>
    (Formula.realize_sup.1 (law .total ![x, y, y])).imp
      (mtyp_dis_ltT (qelmX 0) (qelmX 1) ![x, y, y]).1 fun h =>
        (Formula.realize_sup.1 h).imp Formula.realize_equal.1
          (mtyp_dis_ltT (qelmX 1) (qelmX 0) ![x, y, y]).1
  have sp : ∀ x : N, mtypDisS (mtypDisP x) = x := fun x => by
    have h := Formula.realize_equal.1 (law .succ_pred fun _ => x)
    rw [mtyp_dis_succT, mtyp_dis_predT] at h
    exact h
  have ps : ∀ x : N, mtypDisP (mtypDisS x) = x := fun x => by
    have h := Formula.realize_equal.1 (law .pred_succ fun _ => x)
    rw [mtyp_dis_predT, mtyp_dis_succT] at h
    exact h
  have up : ∀ x : N, mtypDisL x (mtypDisS x) := fun x => by
    have h := (mtyp_dis_ltT _ _ _).1 (law .lt_succ fun _ => x)
    rw [mtyp_dis_succT] at h
    exact h
  have gap : ∀ x y : N, mtypDisL x y → ¬mtypDisL y (mtypDisS x) := fun x y h1 h2 => by
    refine Formula.realize_not.1 (law .gap ![x, y, y]) (Formula.realize_inf.2
      ⟨(mtyp_dis_ltT _ _ _).2 h1, (mtyp_dis_ltT _ _ _).2 ?_⟩)
    rw [mtyp_dis_succT]
    exact h2
  let ord : LinearOrder N :=
    { le := fun x y => x = y ∨ mtypDisL x y
      lt := fun x y => mtypDisL x y
      le_refl := fun x => Or.inl rfl
      le_trans := by
        rintro x y z (rfl | h1) (rfl | h2)
        · exact Or.inl rfl
        · exact Or.inr h2
        · exact Or.inr h1
        · exact Or.inr (tr _ _ _ h1 h2)
      le_antisymm := by
        rintro x y (rfl | h1) (h | h2)
        · rfl
        · rfl
        · exact h.symm
        · exact absurd (tr _ _ _ h1 h2) (irr _)
      le_total := fun x y => by
        rcases tot x y with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inr h)
      lt_iff_le_not_ge := fun x y => by
        constructor
        · intro h
          refine ⟨Or.inr h, ?_⟩
          rintro (rfl | h1)
          · exact irr _ h
          · exact irr _ (tr _ _ _ h h1)
        · rintro ⟨rfl | h, h1⟩
          · exact absurd (Or.inl rfl) h1
          · exact h
      toDecidableLE := Classical.decRel _ }
  have hg : ∀ x y : N, x < y → mtypDisS x ≤ y := fun x y h => not_lt.1 (gap x y h)
  have hm : StrictMono (mtypDisS : N → N) := fun x y h => (hg x y h).trans_lt (up y)
  exact ⟨ord,
    { toFun := mtypDisS
      invFun := mtypDisP
      left_inv := ps
      right_inv := sp
      map_rel_iff' := fun {_ _} => hm.le_iff_le },
    fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, up, hg⟩

/-! ### The powers of the map to the next element -/

section Powers

variable {M : Type w} [LinearOrder M] (σ : M ≃o M)

theorem mtyp_dis_zero (x : M) : (σ ^ (0 : ℤ)) x = x := by
  rw [zpow_zero]
  rfl

theorem mtyp_dis_add (k l : ℤ) (x : M) : (σ ^ (k + l)) x = (σ ^ k) ((σ ^ l) x) := by
  rw [zpow_add]
  rfl

theorem mtyp_dis_succ (k : ℤ) (x : M) : (σ ^ (k + 1)) x = σ ((σ ^ k) x) := by
  rw [add_comm, mtyp_dis_add, zpow_one]

theorem mtyp_dis_pred (k : ℤ) (x : M) : (σ ^ (k - 1)) x = σ.symm ((σ ^ k) x) := by
  refine σ.injective (((mtyp_dis_succ σ (k - 1) x).symm.trans ?_).trans
    (σ.apply_symm_apply _).symm)
  rw [sub_add_cancel]

theorem mtyp_dis_lt_iff (k l : ℤ) (x y : M) :
    (σ ^ k) x < (σ ^ l) y ↔ (σ ^ (k - l)) x < y := by
  have h : (σ ^ k) x = (σ ^ l) ((σ ^ (k - l)) x) := by
    rw [← mtyp_dis_add, add_sub_cancel]
  rw [h]
  exact (σ ^ l).lt_iff_lt

variable {σ}

theorem mtyp_dis_mono (up : ∀ x, x < σ x) (x : M) : StrictMono fun k : ℤ => (σ ^ k) x :=
  strictMono_int_of_lt_succ fun k => by
    rw [mtyp_dis_succ]
    exact up _

/-- Two elements at infinite distance: the whole class of the smaller one is below the whole class
of the larger one. -/
theorem mtyp_dis_far (up : ∀ x, x < σ x) (gap : ∀ x y, x < y → σ x ≤ y) {x y : M} (h : x < y)
    (hn : ∀ k : ℤ, (σ ^ k) x ≠ y) (k l : ℤ) : (σ ^ k) x < (σ ^ l) y := by
  rw [mtyp_dis_lt_iff]
  have key : ∀ n : ℕ, (σ ^ (n : ℤ)) x < y := fun n => by
    induction n with
    | zero =>
      rw [Nat.cast_zero, mtyp_dis_zero]
      exact h
    | succ n ih =>
      refine lt_of_le_of_ne ?_ (hn _)
      rw [Nat.cast_succ, mtyp_dis_succ]
      exact gap _ _ ih
  exact ((mtyp_dis_mono up x).monotone (Int.self_le_toNat (k - l))).trans_lt (key _)

/-- The classes of the elements at finite distance form a linear order `I`, and the whole order is
`I × ℤ` with the lexicographic order. -/
theorem mtyp_dis_classes (up : ∀ x, x < σ x) (gap : ∀ x y, x < y → σ x ≤ y) :
    ∃ (I : Type w) (_ : LinearOrder I) (e : (I ×ₗ ℤ) ≃o M),
      ∀ p : I ×ₗ ℤ, e (toLex ((ofLex p).1, (ofLex p).2 + 1)) = σ (e p) := by
  let r : Setoid M :=
    { r := fun x y => ∃ k : ℤ, (σ ^ k) x = y
      iseqv :=
        { refl := fun x => ⟨0, mtyp_dis_zero σ x⟩
          symm := fun {x y} ⟨k, h⟩ => ⟨-k, by
            rw [← h, ← mtyp_dis_add, neg_add_cancel, mtyp_dis_zero]⟩
          trans := fun {x y z} ⟨k, h⟩ ⟨l, h'⟩ => ⟨l + k, by rw [mtyp_dis_add, h, h']⟩ } }
  let I := Quotient r
  let rep : I → M := Quotient.out
  have hrep : ∀ i : I, Quotient.mk r (rep i) = i := Quotient.out_eq
  have hinj : Function.Injective rep := fun i j h =>
    (hrep i).symm.trans ((congrArg (Quotient.mk r) h).trans (hrep j))
  let _ : LinearOrder I := LinearOrder.lift' rep hinj
  let g : I ×ₗ ℤ → M := fun p => (σ ^ (ofLex p).2) (rep (ofLex p).1)
  have hg : StrictMono g := fun p q h => by
    change (σ ^ (ofLex p).2) (rep (ofLex p).1) < (σ ^ (ofLex q).2) (rep (ofLex q).1)
    rcases Prod.Lex.lt_iff.1 h with h1 | ⟨h1, h2⟩
    · refine mtyp_dis_far up gap h1 (fun k hk => ?_) _ _
      have h3 : (ofLex p).1 = (ofLex q).1 :=
        (hrep _).symm.trans ((Quotient.sound (s := r) ⟨k, hk⟩).trans (hrep _))
      exact h1.ne h3
    · rw [h1]
      exact mtyp_dis_mono up _ h2
  have hs : Function.Surjective g := fun x => by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (σ ^ k) (rep (Quotient.mk r x)) = x :=
      Quotient.exact (s := r) (hrep (Quotient.mk r x))
    exact ⟨toLex (Quotient.mk r x, k), hk⟩
  exact ⟨I, inferInstance, hg.orderIsoOfSurjective g hs, fun p => mtyp_dis_succ σ _ _⟩

end Powers

/-! ### The structures `ℤ` and `I × ℤ` -/

/-- The structure on a linear order `M` with an order isomorphism `σ`, which is the value of `S`. -/
@[instance_reducible]
def mtypDisStr {M : Type w} [LinearOrder M] (σ : M ≃o M) : mtypDisLang.Structure M where
  funMap
    | MtypDisFunc.succ, x => σ (x 0)
    | MtypDisFunc.pred, x => σ.symm (x 0)
  RelMap
    | MtypDisRel.lt, x => x 0 < x 1

/-- The map `S(i, k) = (i, k + 1)` on `I × ℤ`. -/
def mtypDisShift (I : Type w) [LinearOrder I] : (I ×ₗ ℤ) ≃o (I ×ₗ ℤ) :=
  Prod.Lex.prodLexCongr (OrderIso.refl I) (OrderIso.addRight 1)

/-- The structure on `I × ℤ`: the lexicographic order with `S(i, k) = (i, k + 1)`. -/
instance mtypDisProd (I : Type w) [LinearOrder I] : mtypDisLang.Structure (I ×ₗ ℤ) :=
  mtypDisStr (mtypDisShift I)

/-- The structure `(ℤ, <, S, S⁻¹)` with `S(k) = k + 1`. -/
instance mtypDisInt : mtypDisLang.Structure ℤ :=
  mtypDisStr (OrderIso.addRight 1)

theorem mtyp_dis_int_compat : MtypDisCompat ℤ (OrderIso.addRight 1) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun x => lt_add_one x, fun _ _ h => h⟩

section Prod

variable {I : Type w} [LinearOrder I]

theorem mtyp_dis_shift_apply (p : I ×ₗ ℤ) :
    mtypDisShift I p = toLex ((ofLex p).1, (ofLex p).2 + 1) :=
  rfl

theorem mtyp_dis_shift_pow (k : ℤ) (p : I ×ₗ ℤ) :
    (mtypDisShift I ^ k) p = toLex ((ofLex p).1, (ofLex p).2 + k) := by
  induction k using Int.induction_on with
  | zero =>
    rw [mtyp_dis_zero, add_zero]
    rfl
  | succ i ih =>
    rw [mtyp_dis_succ, ih, mtyp_dis_shift_apply, ← add_assoc]
    rfl
  | pred i ih =>
    refine (mtypDisShift I).injective (((mtyp_dis_succ _ (-(i : ℤ) - 1) p).symm.trans ?_))
    rw [sub_add_cancel, ih, mtyp_dis_shift_apply]
    change toLex ((ofLex p).1, (ofLex p).2 + -(i : ℤ)) =
      toLex ((ofLex p).1, (ofLex p).2 + (-(i : ℤ) - 1) + 1)
    rw [add_assoc, sub_add_cancel]

variable (I) in
theorem mtyp_dis_prod_compat : MtypDisCompat (I ×ₗ ℤ) (mtypDisShift I) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl,
    fun _ => Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, lt_add_one _⟩),
    fun _ _ h => Prod.Lex.le_iff.2 ((Prod.Lex.lt_iff.1 h).imp id fun h1 => ⟨h1.1, h1.2⟩)⟩

instance mtyp_dis_int_model : ℤ ⊨ mtypDisTheory :=
  mtyp_dis_int_compat.model

variable (I) in
instance mtyp_dis_prod_model : (I ×ₗ ℤ) ⊨ mtypDisTheory :=
  (mtyp_dis_prod_compat I).model

end Prod

/-! ### Isomorphisms -/

/-- An order isomorphism that respects the maps to the next element is an isomorphism of the
structures. -/
theorem mtyp_dis_iso {M : Type w} [LinearOrder M] [mtypDisLang.Structure M] {σ : M ≃o M}
    (hM : MtypDisCompat M σ) {N : Type w'} [LinearOrder N] [mtypDisLang.Structure N]
    {τ : N ≃o N} (hN : MtypDisCompat N τ) (f : M ≃o N) (hf : ∀ x, f (σ x) = τ (f x)) :
    ∃ e : M ≃[mtypDisLang] N, ∀ x, e x = f x := by
  have hs : ∀ x, f (σ.symm x) = τ.symm (f x) := fun x => τ.injective (by
    rw [← hf, σ.apply_symm_apply, τ.apply_symm_apply])
  refine ⟨⟨f.toEquiv, fun {n} g x => ?_, fun {n} r x => ?_⟩, fun _ => rfl⟩
  · cases g with
    | succ =>
      exact (congrArg f ((mtyp_dis_fun_succ x).trans (hM.succ _))).trans ((hf _).trans
        ((mtyp_dis_fun_succ (f ∘ x)).trans (hN.succ _)).symm)
    | pred =>
      exact (congrArg f ((mtyp_dis_fun_pred x).trans (hM.pred _))).trans ((hs _).trans
        ((mtyp_dis_fun_pred (f ∘ x)).trans (hN.pred _)).symm)
  · cases r with
    | lt =>
      exact (mtyp_dis_rel (f ∘ x)).trans ((hN.lt _ _).trans (f.lt_iff_lt.trans
        ((hM.lt _ _).symm.trans (mtyp_dis_rel x).symm)))

/-- Each model of `T_dis` is isomorphic to `I × ℤ` for some linear order `I`. -/
theorem mtyp_dis_models (M : Type w) [mtypDisLang.Structure M] [M ⊨ mtypDisTheory] :
    ∃ (I : Type w) (_ : LinearOrder I), Nonempty (M ≃[mtypDisLang] (I ×ₗ ℤ)) := by
  obtain ⟨_, σ, hσ⟩ := mtyp_dis_compat M
  obtain ⟨I, _, e, he⟩ := mtyp_dis_classes hσ.up hσ.gap
  obtain ⟨g, -⟩ := mtyp_dis_iso (mtyp_dis_prod_compat I) hσ e he
  exact ⟨I, inferInstance, ⟨g.symm⟩⟩

/-! ### Quantifier-free types -/

section QF

variable {M : Type w} [LinearOrder M] [mtypDisLang.Structure M] {σ : M ≃o M}
  (hM : MtypDisCompat M σ) {N : Type w'} [LinearOrder N] [mtypDisLang.Structure N] {τ : N ≃o N}
  (hN : MtypDisCompat N τ) {α : Type w₁}

include hM hN

/-- Each term is some `Sᵏ(x)` with a variable `x`. -/
theorem mtyp_dis_term (t : mtypDisLang.Term α) : ∃ (i : α) (k : ℤ), ∀ (a : α → M) (b : α → N),
    t.realize a = (σ ^ k) (a i) ∧ t.realize b = (τ ^ k) (b i) := by
  induction t with
  | var i => exact ⟨i, 0, fun a b => ⟨(mtyp_dis_zero σ _).symm, (mtyp_dis_zero τ _).symm⟩⟩
  | func f ts ih =>
    cases f with
    | succ =>
      obtain ⟨i, k, h⟩ := ih 0
      refine ⟨i, k + 1, fun a b => ⟨?_, ?_⟩⟩
      · rw [mtyp_dis_succ, ← (h a b).1]
        exact (mtyp_dis_fun_succ _).trans (hM.succ _)
      · rw [mtyp_dis_succ, ← (h a b).2]
        exact (mtyp_dis_fun_succ _).trans (hN.succ _)
    | pred =>
      obtain ⟨i, k, h⟩ := ih 0
      refine ⟨i, k - 1, fun a b => ⟨?_, ?_⟩⟩
      · rw [mtyp_dis_pred, ← (h a b).1]
        exact (mtyp_dis_fun_pred _).trans (hM.pred _)
      · rw [mtyp_dis_pred, ← (h a b).2]
        exact (mtyp_dis_fun_pred _).trans (hN.pred _)

/-- Each `Sᵏ(x)` with `k ∈ ℤ` is the value of a term. -/
theorem mtyp_dis_pow (k : ℤ) (i : α) : ∃ t : mtypDisLang.Term α, ∀ (a : α → M) (b : α → N),
    t.realize a = (σ ^ k) (a i) ∧ t.realize b = (τ ^ k) (b i) := by
  induction k using Int.induction_on with
  | zero =>
    exact ⟨Term.var i, fun a b => ⟨(mtyp_dis_zero σ _).symm, (mtyp_dis_zero τ _).symm⟩⟩
  | succ n ih =>
    obtain ⟨t, h⟩ := ih
    refine ⟨mtypDisSuccT t, fun a b => ⟨?_, ?_⟩⟩
    · rw [mtyp_dis_succT, (h a b).1, mtyp_dis_succ, hM.succ]
    · rw [mtyp_dis_succT, (h a b).2, mtyp_dis_succ, hN.succ]
  | pred n ih =>
    obtain ⟨t, h⟩ := ih
    refine ⟨mtypDisPredT t, fun a b => ⟨?_, ?_⟩⟩
    · rw [mtyp_dis_predT, (h a b).1, mtyp_dis_pred, hM.pred]
    · rw [mtyp_dis_predT, (h a b).2, mtyp_dis_pred, hN.pred]

omit [mtypDisLang.Structure M] [mtypDisLang.Structure N] hM hN in
theorem mtyp_eq_iff_not_lt (x y : M) : x = y ↔ ¬x < y ∧ ¬y < x :=
  ⟨fun h => ⟨h.not_lt, h.symm.not_lt⟩, fun h => le_antisymm (not_lt.1 h.2) (not_lt.1 h.1)⟩

theorem mtyp_dis_qf {n : ℕ} {φ : mtypDisLang.BoundedFormula α n} (hφ : BoundedFormula.IsQF φ)
    {a : α → M} {x : Fin n → M} {b : α → N} {y : Fin n → N}
    (h : ∀ i j (k : ℤ), (σ ^ k) (Sum.elim a x i) < Sum.elim a x j ↔
      (τ ^ k) (Sum.elim b y i) < Sum.elim b y j) : φ.Realize a x ↔ φ.Realize b y := by
  have h' : ∀ i j (k l : ℤ), (σ ^ k) (Sum.elim a x i) < (σ ^ l) (Sum.elim a x j) ↔
      (τ ^ k) (Sum.elim b y i) < (τ ^ l) (Sum.elim b y j) := fun i j k l => by
    rw [mtyp_dis_lt_iff, mtyp_dis_lt_iff]
    exact h i j _
  induction hφ with
  | falsum => exact Iff.rfl
  | of_isAtomic hat =>
    cases hat with
    | equal t₁ t₂ =>
      obtain ⟨i, k, h1⟩ := mtyp_dis_term hM hN t₁
      obtain ⟨j, l, h2⟩ := mtyp_dis_term hM hN t₂
      change t₁.realize (Sum.elim a x) = t₂.realize (Sum.elim a x) ↔
        t₁.realize (Sum.elim b y) = t₂.realize (Sum.elim b y)
      rw [(h1 _ (Sum.elim b y)).1, (h2 _ (Sum.elim b y)).1, (h1 (Sum.elim a x) _).2,
        (h2 (Sum.elim a x) _).2, mtyp_eq_iff_not_lt, mtyp_eq_iff_not_lt, h', h']
    | rel R ts =>
      cases R with
      | lt =>
        obtain ⟨i, k, h1⟩ := mtyp_dis_term hM hN (ts 0)
        obtain ⟨j, l, h2⟩ := mtyp_dis_term hM hN (ts 1)
        refine (mtyp_dis_rel fun m => (ts m).realize (Sum.elim a x)).trans ((hM.lt _ _).trans
          (Iff.trans ?_ ((mtyp_dis_rel fun m => (ts m).realize (Sum.elim b y)).trans
            (hN.lt _ _)).symm))
        rw [(h1 _ (Sum.elim b y)).1, (h2 _ (Sum.elim b y)).1, (h1 (Sum.elim a x) _).2,
          (h2 (Sum.elim a x) _).2]
        exact h' _ _ _ _
  | imp _ _ ih₁ ih₂ =>
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp]
    exact imp_congr ih₁ ih₂

/-- The order of the elements `Sᵏ(aᵢ)` decides the quantifier-free type of a tuple. -/
theorem mtyp_dis_sameQF {a : α → M} {b : α → N}
    (h : ∀ i j (k : ℤ), (σ ^ k) (a i) < a j ↔ (τ ^ k) (b i) < b j) :
    MtypSameQF mtypDisLang a b := by
  intro θ hθ
  refine mtyp_dis_qf hM hN hθ fun i j k => ?_
  rcases i with i | i
  · rcases j with j | j
    · exact h i j k
    · exact j.elim0
  · exact i.elim0

/-- The quantifier-free type of a tuple decides the order of the elements `Sᵏ(aᵢ)`. -/
theorem MtypSameQF.dis {a : α → M} {b : α → N} (h : MtypSameQF mtypDisLang a b) (i j : α)
    (k : ℤ) : (σ ^ k) (a i) < a j ↔ (τ ^ k) (b i) < b j := by
  obtain ⟨t, ht⟩ := mtyp_dis_pow hM hN k i
  have h1 := h (qelmLtT mtypDisLt t (Term.var j)) (BoundedFormula.IsAtomic.rel _ _).isQF
  rw [mtyp_dis_ltT, mtyp_dis_ltT, hM.lt, hN.lt, (ht a b).1, (ht a b).2] at h1
  exact h1

end QF

/-! ### Tuples in `I × ℤ` -/

section Same

variable {J : Type w} [LinearOrder J] {I : Type w'} [LinearOrder I] {α : Type w₁}

theorem mtyp_dis_shift_lt (p q : I ×ₗ ℤ) (k : ℤ) : (mtypDisShift I ^ k) p < q ↔
    (ofLex p).1 < (ofLex q).1 ∨ (ofLex p).1 = (ofLex q).1 ∧ (ofLex p).2 + k < (ofLex q).2 := by
  rw [mtyp_dis_shift_pow]
  exact Prod.Lex.lt_iff

theorem mtyp_dis_shift_lt_of_eq {p q : I ×ₗ ℤ} (h : (ofLex p).1 = (ofLex q).1) (k : ℤ) :
    (mtypDisShift I ^ k) p < q ↔ (ofLex p).2 + k < (ofLex q).2 :=
  (mtyp_dis_shift_lt p q k).trans
    ⟨fun h1 => h1.elim (fun h2 => absurd h h2.ne) And.right, fun h1 => Or.inr ⟨h, h1⟩⟩

theorem mtyp_dis_le_of_shift {p q : I ×ₗ ℤ} {k : ℤ} (h : (mtypDisShift I ^ k) p < q) :
    (ofLex p).1 ≤ (ofLex q).1 :=
  ((mtyp_dis_shift_lt p q k).1 h).elim le_of_lt fun h1 => h1.1.le

theorem mtyp_dis_le_iff (p q : I ×ₗ ℤ) :
    (ofLex p).1 ≤ (ofLex q).1 ↔ ∃ k : ℤ, (mtypDisShift I ^ k) p < q := by
  refine ⟨fun h => ?_, fun ⟨k, h⟩ => mtyp_dis_le_of_shift h⟩
  rcases h.lt_or_eq with h1 | h1
  · exact ⟨0, (mtyp_dis_shift_lt p q 0).2 (Or.inl h1)⟩
  · exact ⟨(ofLex q).2 - (ofLex p).2 - 1, (mtyp_dis_shift_lt_of_eq h1 _).2 (by omega)⟩

/-- Two tuples with the same order of the classes and the same finite distances. -/
def MtypDisSame (a : α → J ×ₗ ℤ) (b : α → I ×ₗ ℤ) : Prop :=
  (∀ i j, (ofLex (a i)).1 ≤ (ofLex (a j)).1 ↔ (ofLex (b i)).1 ≤ (ofLex (b j)).1) ∧
    ∀ i j, (ofLex (a i)).1 = (ofLex (a j)).1 →
      (ofLex (a j)).2 - (ofLex (a i)).2 = (ofLex (b j)).2 - (ofLex (b i)).2

theorem mtyp_dis_same_iff {a : α → J ×ₗ ℤ} {b : α → I ×ₗ ℤ} :
    (∀ i j (k : ℤ), (mtypDisShift J ^ k) (a i) < a j ↔ (mtypDisShift I ^ k) (b i) < b j) ↔
      MtypDisSame a b := by
  constructor
  · intro h
    have h1 : ∀ i j, (ofLex (a i)).1 ≤ (ofLex (a j)).1 ↔ (ofLex (b i)).1 ≤ (ofLex (b j)).1 :=
      fun i j => (mtyp_dis_le_iff _ _).trans ((exists_congr (h i j)).trans
        (mtyp_dis_le_iff _ _).symm)
    refine ⟨h1, fun i j e => ?_⟩
    have e2 : (ofLex (b i)).1 = (ofLex (b j)).1 :=
      le_antisymm ((h1 i j).1 e.le) ((h1 j i).1 e.ge)
    have h3 : ∀ k : ℤ, (ofLex (a i)).2 + k < (ofLex (a j)).2 ↔
        (ofLex (b i)).2 + k < (ofLex (b j)).2 := fun k =>
      (mtyp_dis_shift_lt_of_eq e k).symm.trans ((h i j k).trans (mtyp_dis_shift_lt_of_eq e2 k))
    have s1 := h3 ((ofLex (a j)).2 - (ofLex (a i)).2)
    have s2 := h3 ((ofLex (b j)).2 - (ofLex (b i)).2)
    omega
  · rintro ⟨h1, h2⟩ i j k
    rcases lt_trichotomy (ofLex (a i)).1 (ofLex (a j)).1 with h | h | h
    · have h3 : (ofLex (b i)).1 < (ofLex (b j)).1 := lt_of_not_ge fun h4 =>
        not_le_of_gt h ((h1 j i).2 h4)
      exact iff_of_true ((mtyp_dis_shift_lt _ _ _).2 (Or.inl h))
        ((mtyp_dis_shift_lt _ _ _).2 (Or.inl h3))
    · have h3 : (ofLex (b i)).1 = (ofLex (b j)).1 :=
        le_antisymm ((h1 i j).1 h.le) ((h1 j i).1 h.ge)
      rw [mtyp_dis_shift_lt_of_eq h, mtyp_dis_shift_lt_of_eq h3]
      have h4 := h2 i j h
      omega
    · exact iff_of_false (fun h3 => not_le_of_gt h (mtyp_dis_le_of_shift h3)) fun h3 =>
        not_le_of_gt h ((h1 i j).2 (mtyp_dis_le_of_shift h3))

/-- The quantifier-free type of a tuple in `I × ℤ` is given by the order of the classes and the
finite distances. -/
theorem mtyp_dis_same_qf {a : α → J ×ₗ ℤ} {b : α → I ×ₗ ℤ} :
    MtypSameQF mtypDisLang a b ↔ MtypDisSame a b :=
  ⟨fun h => mtyp_dis_same_iff.1 (h.dis (mtyp_dis_prod_compat J) (mtyp_dis_prod_compat I)),
    fun h => mtyp_dis_sameQF (mtyp_dis_prod_compat J) (mtyp_dis_prod_compat I)
      (mtyp_dis_same_iff.2 h)⟩

/-- When `I` is dense without endpoints, one more element `c` has a partner `d` in `I × ℤ`. -/
theorem mtyp_dis_partner [DenselyOrdered I] [NoMinOrder I] [NoMaxOrder I] [Nonempty I] [Finite α]
    {a : α → J ×ₗ ℤ} {b : α → I ×ₗ ℤ} (h : MtypDisSame a b) (c : J ×ₗ ℤ) :
    ∃ d : I ×ₗ ℤ, ∀ {β : Type w₂} (x : β → J ×ₗ ℤ) (y : β → I ×ₗ ℤ),
      (∀ k, (∃ i, x k = a i ∧ y k = b i) ∨ (x k = c ∧ y k = d)) → MtypDisSame x y := by
  obtain ⟨d, hd1, hd2⟩ : ∃ d : I ×ₗ ℤ,
      (∀ i, ((ofLex (a i)).1 ≤ (ofLex c).1 ↔ (ofLex (b i)).1 ≤ (ofLex d).1) ∧
        ((ofLex c).1 ≤ (ofLex (a i)).1 ↔ (ofLex d).1 ≤ (ofLex (b i)).1)) ∧
      ∀ i, (ofLex (a i)).1 = (ofLex c).1 →
        (ofLex c).2 - (ofLex (a i)).2 = (ofLex d).2 - (ofLex (b i)).2 := by
    by_cases hc : ∃ i, (ofLex (a i)).1 = (ofLex c).1
    · obtain ⟨i, hi⟩ := hc
      refine ⟨toLex ((ofLex (b i)).1, (ofLex (b i)).2 + ((ofLex c).2 - (ofLex (a i)).2)),
        fun j => ⟨?_, ?_⟩, fun j hj => ?_⟩
      · rw [← hi]
        exact h.1 j i
      · rw [← hi]
        exact h.1 i j
      · have h1 := h.2 i j (hi.trans hj.symm)
        change _ = (ofLex (b i)).2 + ((ofLex c).2 - (ofLex (a i)).2) - (ofLex (b j)).2
        omega
    · obtain ⟨e, he⟩ := mtyp_order_partner (a := fun i => (ofLex (a i)).1)
        (b := fun i => (ofLex (b i)).1) h.1 (ofLex c).1
      exact ⟨toLex (e, (ofLex c).2), he, fun i hi => absurd ⟨i, hi⟩ hc⟩
  refine ⟨d, fun {β} x y hβ => ⟨?_, fun k l hkl => ?_⟩⟩
  · exact mtyp_order_cases (a := fun i => (ofLex (a i)).1) (b := fun i => (ofLex (b i)).1)
      (x := fun k => (ofLex (x k)).1) (y := fun k => (ofLex (y k)).1) h.1 hd1 fun k =>
        (hβ k).imp
          (fun ⟨i, h1, h2⟩ => ⟨i, congrArg (fun p => (ofLex p).1) h1,
            congrArg (fun p => (ofLex p).1) h2⟩)
          fun h1 => ⟨congrArg (fun p => (ofLex p).1) h1.1, congrArg (fun p => (ofLex p).1) h1.2⟩
  · rcases hβ k with ⟨i, h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hβ l with ⟨j, h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h1, h3] at hkl <;> rw [h1, h2, h3, h4]
    · exact h.2 i j hkl
    · exact hd2 i hkl
    · have h5 := hd2 j hkl.symm
      omega
    · omega

end Same

end Math3.F8
