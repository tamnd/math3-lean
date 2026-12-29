/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch01Closure
import Math3.F8.Ch01Imaginaries

/-!
# F8 Chapter 1: codes and elimination of imaginaries

This module defines codes of imaginary elements and elimination of imaginaries, and it proves the
last results of Chapter 1 of the volume F8.

* A tuple `d` is a code of a class if and only if a formula `ψ(x, w)` without parameters gives the
  class for `w = d` and for no other `w`.
* An infinite set without structure has no code for a pair of two different elements.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Function

universe u v w

/-! ### Definitions -/

section Definitions

variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]

/-- **Definition (Codes).** Let `e` be an imaginary element of `M`. A code of `e` is a finite
tuple `d` in `M` such that, in the structure `M^eq`, `e ∈ dcl(d)` and each entry of `d` is in
`dcl(e)`. The empty tuple is a code if `e ∈ dcl(∅)`.

Partial: The elimination of imaginaries of a structure and of a theory is left out here; it is
`MstrElimStructure` and `MstrElimImaginaries`. -/
@[book "def:mstr-elimination-imaginaries"]
def MstrIsCode (e : MstrEqStr T M) {m : ℕ} (d : Fin m → M) : Prop :=
  e ∈ mstrDcl (mstrEqLang T) (Set.range fun i => mstrInl T (d i)) ∧
    ∀ i, mstrInl T (d i) ∈ mstrDcl (mstrEqLang T) {e}

variable (L M) in
/-- **Definition (Elimination of imaginaries in a structure).** The structure `M` has elimination
of imaginaries if each imaginary element of `M` has a code.

In Lean: for one structure the relations `E ∈ 𝓔` are those of the theory of `M`, as in the
book.

Partial: The codes of an imaginary element and the elimination of imaginaries of a theory are left
out here; they are `MstrIsCode` and `MstrElimImaginaries`. -/
@[book "def:mstr-elimination-imaginaries"]
def MstrElimStructure : Prop :=
  ∀ e : MstrEqStr (L.completeTheory M) M, MstrIsImaginary e →
    ∃ (m : ℕ) (d : Fin m → M), MstrIsCode e d

end Definitions

/-- **Definition (Elimination of imaginaries).** A theory has elimination of imaginaries if each
of its models has it.

In Lean: the models are the models in one universe `w` of types.

Partial: The codes of an imaginary element and the elimination of imaginaries of one structure are
left out here; they are `MstrIsCode` and `MstrElimStructure`. -/
@[book "def:mstr-elimination-imaginaries"]
def MstrElimImaginaries.{a, b, c} {L : Language.{a, b}} (T : L.Theory) : Prop :=
  ∀ (M : Type c) [L.Structure M] [M ⊨ T] [Nonempty M], MstrElimStructure L M

/-! ### The test for codes -/

section Test

variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]

/-- A formula on a real tuple `w` and a class `x / E` is a formula on `w` and `x`. -/
theorem mstr_formula_tuple_class [M ⊨ T] [Nonempty M] (E : MstrEq T) {m : ℕ}
    (φ : (mstrEqLang T).Formula (Fin m ⊕ Fin 1)) :
    ∃ ψ : L.Formula (Fin E.n ⊕ Fin m), ∀ (x : Fin E.n → M) (z : Fin m → M),
      ψ.Realize (Sum.elim x z) ↔
        φ.Realize (Sum.elim (fun i => mstrInl T (z i)) fun _ => mstrCls E x) := by
  let s : Fin m ⊕ Fin 1 → Option (MstrEq T) := Sum.elim (fun _ => none) fun _ => some E
  obtain ⟨ψ, hψ⟩ := mstr_eq_formulas_real.{u, v, 0, max u v w, w} φ s
  let g : (Σ i, Fin (mstrArity (s i))) → Fin E.n ⊕ Fin m := fun p =>
    match p with
    | ⟨.inl i, _⟩ => .inr i
    | ⟨.inr _, k⟩ => .inl k
  refine ⟨ψ.relabel g, fun x z => ?_⟩
  let y : ∀ i, Fin (mstrArity (s i)) → M := fun i =>
    match i with
    | .inl i => fun _ => z i
    | .inr _ => x
  have h1 := hψ M (MstrEqStr T M) (mstrInl T) (mstr_eq_isReal T) mstr_eq_conditions y
  have h2 : (ψ.relabel g).Realize (Sum.elim x z) ↔ ψ.Realize fun p => y p.1 p.2 :=
    mstr_relabel_iff (by rintro ⟨i | i, k⟩ <;> rfl)
  rw [h2, ← h1]
  refine iff_of_eq (congrArg φ.Realize (funext ?_))
  rintro (i | i)
  · rfl
  · exact mstr_eq_proj E x

/-- The formula `ψ` on real tuples of `M^eq`, with quantifiers restricted to `M`. -/
theorem mstr_restrict_relabel {α β : Type*} (ψ : L.Formula α) (g : α → β)
    {y : β → MstrEqStr T M} {x : α → M} (h : ∀ a, y (g a) = mstrInl T (x a)) :
    (Formula.relabel g (mstrRestrict ψ : (mstrEqLang T).Formula α)).Realize y ↔ ψ.Realize x :=
  (mstr_relabel_iff (y := mstrInl T ∘ x) h).trans (mstr_restrict_formula (mstr_eq_isReal T) ψ x)

/-- If `ψ(M, d)` is the class of `a`, then `a / E` is definable over `d`. -/
theorem mstr_cls_mem_dcl [M ⊨ T] [Nonempty M] (E : MstrEq T) (a : Fin E.n → M) {m : ℕ}
    (d : Fin m → M) (ψ : L.Formula (Fin E.n ⊕ Fin m))
    (hd : ∀ x, ψ.Realize (Sum.elim x d) ↔ E.Rel M a x) :
    mstrCls E a ∈ mstrDcl (mstrEqLang T) (Set.range fun i => mstrInl T (d i)) := by
  let θ : (mstrEqLang T).Formula (Fin m ⊕ Fin 1) := Formula.iExs (Fin E.n)
    (mstrRealF Sum.inr ⊓
      (Formula.relabel (Sum.elim Sum.inr fun i => Sum.inl (Sum.inl i))
          (mstrRestrict ψ : (mstrEqLang T).Formula (Fin E.n ⊕ Fin m)) ⊓
        Term.equal (Term.func (MstrEqFunctions.proj E : (mstrEqLang T).Functions E.n)
          fun i => Term.var (Sum.inr i)) (Term.var (Sum.inl (Sum.inr 0)))))
  refine mstr_mem_dcl_range.2 ⟨θ, Set.ext fun z => ?_⟩
  rw [mstr_mem_sol, Formula.realize_iExs, Set.mem_singleton_iff]
  have key : ∀ x : Fin E.n → M, (Formula.relabel (Sum.elim Sum.inr fun i => Sum.inl (Sum.inl i))
      (mstrRestrict ψ : (mstrEqLang T).Formula (Fin E.n ⊕ Fin m))).Realize
        (Sum.elim (Sum.elim (fun i => mstrInl T (d i)) fun _ : Fin 1 => z) (mstrInl T ∘ x)) ↔
          E.Rel M a x := fun x =>
    (mstr_restrict_relabel ψ _ (by rintro (i | i) <;> rfl)).trans (hd x)
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨h1, h2⟩ := Formula.realize_inf.1 hy
    obtain ⟨h2, h3⟩ := Formula.realize_inf.1 h2
    have h0 := mstr_realize_realF.1 h1
    obtain ⟨x, rfl⟩ : ∃ x : Fin E.n → M, y = mstrInl T ∘ x := mstr_real_iff.1 h0
    have h4 : mstrCls E x = z := (mstr_eq_proj E x).symm.trans (Formula.realize_equal.1 h3)
    rw [← h4]
    exact ((mstr_cls_eq_iff E a x).2 ((key x).1 h2)).symm
  · rintro rfl
    refine ⟨mstrInl T ∘ a, Formula.realize_inf.2 ⟨mstr_realize_realF.2 (mstr_real_iff.2 ⟨a, rfl⟩),
      Formula.realize_inf.2 ⟨(key a).2 ((mstr_rel_equiv E M).refl a), ?_⟩⟩⟩
    exact Formula.realize_equal.2 (mstr_eq_proj E a)

/-- If `d` is the only `w` such that `ψ(M, w)` is the class of `a`, then each entry of `d` is
definable over `a / E`. -/
theorem mstr_entry_mem_dcl [M ⊨ T] [Nonempty M] (E : MstrEq T) (a : Fin E.n → M) {m : ℕ}
    (d : Fin m → M) (ψ : L.Formula (Fin E.n ⊕ Fin m))
    (hψ : ∀ z : Fin m → M, (∀ x, ψ.Realize (Sum.elim x z) ↔ E.Rel M a x) ↔ z = d) (i : Fin m) :
    mstrInl T (d i) ∈ mstrDcl (mstrEqLang T) {mstrCls E a} := by
  rw [← Set.range_const (ι := Fin 1) (c := mstrCls E a)]
  let ρ : (mstrEqLang T).Formula (((Fin 1 ⊕ Fin 1) ⊕ Fin m) ⊕ Fin E.n) :=
    Formula.imp (mstrRealF Sum.inr) (Formula.iff
      (Formula.relabel (Sum.elim Sum.inr fun k => Sum.inl (Sum.inr k))
        (mstrRestrict ψ : (mstrEqLang T).Formula (Fin E.n ⊕ Fin m)))
      (Term.equal (Term.func (MstrEqFunctions.proj E : (mstrEqLang T).Functions E.n)
        fun k => Term.var (Sum.inr k)) (Term.var (Sum.inl (Sum.inl (Sum.inl 0))))))
  let η : (mstrEqLang T).Formula (Fin 1 ⊕ Fin 1) := Formula.iExs (Fin m)
    (mstrRealF Sum.inr ⊓
      (Term.equal (Term.var (Sum.inr i)) (Term.var (Sum.inl (Sum.inr 0))) ⊓
        Formula.iAlls (Fin E.n) ρ))
  refine mstr_mem_dcl_range.2 ⟨η, Set.ext fun z => ?_⟩
  rw [mstr_mem_sol, Formula.realize_iExs, Set.mem_singleton_iff]
  have key : ∀ t : Fin m → M, (Formula.iAlls (Fin E.n) ρ).Realize
      (Sum.elim (Sum.elim (fun _ : Fin 1 => mstrCls E a) fun _ : Fin 1 => z) (mstrInl T ∘ t)) ↔
        t = d := by
    intro t
    rw [← hψ t, Formula.realize_iAlls]
    have h1 : ∀ x : Fin E.n → M, ρ.Realize (Sum.elim (Sum.elim
        (Sum.elim (fun _ : Fin 1 => mstrCls E a) fun _ : Fin 1 => z) (mstrInl T ∘ t))
          (mstrInl T ∘ x)) ↔ (ψ.Realize (Sum.elim x t) ↔ E.Rel M a x) := by
      intro x
      have hr : (mstrRealF Sum.inr :
          (mstrEqLang T).Formula (((Fin 1 ⊕ Fin 1) ⊕ Fin m) ⊕ Fin E.n)).Realize (Sum.elim (Sum.elim
            (Sum.elim (fun _ : Fin 1 => mstrCls E a) fun _ : Fin 1 => z) (mstrInl T ∘ t))
              (mstrInl T ∘ x)) :=
        mstr_realize_realF.2 (mstr_real_iff.2 ⟨x, rfl⟩)
      refine Formula.realize_imp.trans ((imp_iff_right hr).trans ?_)
      refine Formula.realize_iff.trans (iff_congr ?_ (Formula.realize_equal.trans ?_))
      · exact mstr_restrict_relabel ψ _ (by rintro (k | k) <;> rfl)
      refine Iff.trans ?_ (mstr_cls_eq_iff E a x)
      exact ⟨fun h => h.symm.trans (mstr_eq_proj E x), fun h => (mstr_eq_proj E x).trans h.symm⟩
    constructor
    · exact fun h x => (h1 x).1 (h _)
    · intro h y
      refine Formula.realize_imp.2 fun hy => ?_
      have h0 := mstr_realize_realF.1 hy
      obtain ⟨x, rfl⟩ : ∃ x : Fin E.n → M, y = mstrInl T ∘ x := mstr_real_iff.1 h0
      exact Formula.realize_imp.1 ((h1 x).2 (h x)) hy
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨h1, h2⟩ := Formula.realize_inf.1 hy
    obtain ⟨h2, h3⟩ := Formula.realize_inf.1 h2
    have h0 := mstr_realize_realF.1 h1
    obtain ⟨t, rfl⟩ : ∃ t : Fin m → M, y = mstrInl T ∘ t := mstr_real_iff.1 h0
    obtain rfl := (key t).1 h3
    exact (Formula.realize_equal.1 h2).symm
  · rintro rfl
    exact ⟨mstrInl T ∘ d, Formula.realize_inf.2 ⟨mstr_realize_realF.2 (mstr_real_iff.2 ⟨d, rfl⟩),
      Formula.realize_inf.2 ⟨Formula.realize_equal.2 rfl, (key d).2 rfl⟩⟩⟩

/-- **Lemma (A test for codes).** Let `X ⊆ Mⁿ` be the class of `a` for `E ∈ 𝓔`, and let `d ∈ Mᵐ`.
Then `d` is a code of `a / E` if and only if there is an `L`-formula `ψ(x, w)` without parameters
such that `d` is the only `w ∈ Mᵐ` with `ψ(M, w) = X`. -/
@[book "lem:mstr-codes"]
theorem mstr_codes [M ⊨ T] [Nonempty M] (E : MstrEq T) (a : Fin E.n → M) {m : ℕ}
    (d : Fin m → M) : MstrIsCode (mstrCls E a) d ↔
      ∃ ψ : L.Formula (Fin E.n ⊕ Fin m), ∀ z : Fin m → M,
        {x | ψ.Realize (Sum.elim x z)} = {x | E.Rel M a x} ↔ z = d := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨θ, hθ⟩ := mstr_mem_dcl_range.1 h1
    have h3 : ∀ i, ∃ η : (mstrEqLang T).Formula (Fin 1 ⊕ Fin 1),
        mstrSol η (fun _ => mstrCls E a) = {mstrInl T (d i)} := fun i => by
      have h4 := h2 i
      rw [← Set.range_const (ι := Fin 1) (c := mstrCls E a)] at h4
      exact mstr_mem_dcl_range.1 h4
    choose η hη using h3
    obtain ⟨θ', hθ'⟩ := mstr_formula_tuple_class (M := M) E θ
    choose η' hη' using fun i =>
      mstr_formula_tuple_class (M := M) E ((η i).relabel (Sum.swap : _ → Fin 1 ⊕ Fin 1))
    let ψ : L.Formula (Fin E.n ⊕ Fin m) :=
      θ' ⊓ Formula.iInf fun i => (η' i).relabel (Sum.map id fun _ => i)
    have hψ : ∀ (x : Fin E.n → M) (z : Fin m → M), ψ.Realize (Sum.elim x z) ↔
        mstrCls E x ∈ mstrSol θ (fun i => mstrInl T (z i)) ∧
          ∀ i, mstrInl T (z i) ∈ mstrSol (η i) fun _ => mstrCls E x := by
      intro x z
      refine Formula.realize_inf.trans (and_congr (hθ' x z)
        (Formula.realize_iInf.trans (forall_congr' fun i => ?_)))
      refine (mstr_relabel_iff (y := Sum.elim x fun _ => z i)
        (by rintro (k | k) <;> rfl)).trans ((hη' i x fun _ => z i).trans ?_)
      exact mstr_relabel_iff (by rintro (k | k) <;> rfl)
    refine ⟨ψ, fun z => ⟨fun hz => ?_, ?_⟩⟩
    · have ha : a ∈ {x | ψ.Realize (Sum.elim x z)} := by
        rw [hz]
        exact (mstr_rel_equiv E M).refl a
      have h4 := ((hψ a z).1 ha).2
      funext i
      have h5 := h4 i
      rw [hη i] at h5
      exact mstr_inl_injective h5
    · rintro rfl
      ext x
      refine (hψ x z).trans ⟨fun h => ?_, fun h => ?_⟩
      · have h4 := h.1
        rw [hθ] at h4
        exact (mstr_cls_eq_iff E a x).1 (Set.mem_singleton_iff.1 h4).symm
      · rw [← (mstr_cls_eq_iff E a x).2 h]
        refine ⟨?_, fun i => ?_⟩
        · rw [hθ]
          exact Set.mem_singleton _
        · rw [hη i]
          exact Set.mem_singleton _
  · rintro ⟨ψ, hψ⟩
    have hd : ∀ z : Fin m → M, (∀ x, ψ.Realize (Sum.elim x z) ↔ E.Rel M a x) ↔ z = d := fun z =>
      Set.ext_iff.symm.trans (hψ z)
    exact ⟨mstr_cls_mem_dcl E a d ψ ((hd d).2 rfl), mstr_entry_mem_dcl E a d ψ hd⟩

end Test

/-! ### No code for a pair -/

section Pairs

/-- The formula `{x₁, x₂} = {y₁, y₂}`, written with equations. -/
def mstrPairFormula : Language.empty.Formula (Fin 2 ⊕ Fin 2) :=
  (Term.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)) ⊓
      Term.equal (Term.var (Sum.inl 1)) (Term.var (Sum.inr 1))) ⊔
    (Term.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inr 1)) ⊓
      Term.equal (Term.var (Sum.inl 1)) (Term.var (Sum.inr 0)))

theorem mstr_realize_pairFormula {M : Type w} [Language.empty.Structure M] (x y : Fin 2 → M) :
    mstrPairFormula.Realize (Sum.elim x y) ↔ ({x 0, x 1} : Set M) = {y 0, y 1} := by
  rw [Set.pair_eq_pair_iff]
  exact Formula.realize_sup.trans (or_congr
    (Formula.realize_inf.trans (and_congr Formula.realize_equal Formula.realize_equal))
    (Formula.realize_inf.trans (and_congr Formula.realize_equal Formula.realize_equal)))

/-- The relation on pairs with `{x₁, x₂} = {y₁, y₂}`, for each theory in the language without
symbols. -/
def mstrPair (T : Language.empty.Theory) : MstrEq T where
  n := 2
  pos := Nat.two_pos
  ε := mstrPairFormula
  equivalence := fun _ =>
    ⟨fun x => (mstr_realize_pairFormula x x).2 rfl,
      fun {x y} h => (mstr_realize_pairFormula y x).2 ((mstr_realize_pairFormula x y).1 h).symm,
      fun {x y z} h h' => (mstr_realize_pairFormula x z).2
        (((mstr_realize_pairFormula x y).1 h).trans ((mstr_realize_pairFormula y z).1 h'))⟩

/-- **Proposition (No code for a pair).** Let `M` be an infinite set, in the language without
symbols, and let `a ≠ b` in `M`. Let `E` be the relation on `M²` with `(x₁, x₂) E (y₁, y₂)` if and
only if `{x₁, x₂} = {y₁, y₂}`. Then the class of `(a, b)` has no code.

In Lean: the relation is `mstrPair T`, and the first part says what it is on `M²`. The structure
`M^eq` is taken for an arbitrary theory `T` with the model `M`; the theory of infinite sets of the
book is one of them.

Partial: The last sentence, on the theory of infinite sets, is left out here; it is
`mstr_pairs_elimination`. -/
@[book "prop:mstr-pairs"]
theorem mstr_pairs (T : Language.empty.Theory) (M : Type w) [Infinite M]
    [Language.empty.Structure M] [M ⊨ T] :
    (∀ x y : Fin 2 → M, (mstrPair T).Rel M x y ↔ ({x 0, x 1} : Set M) = {y 0, y 1}) ∧
    ∀ a b : M, a ≠ b → ¬∃ (m : ℕ) (d : Fin m → M),
      MstrIsCode (mstrCls (mstrPair T) (![a, b] : Fin 2 → M)) d := by
  classical
  refine ⟨mstr_realize_pairFormula, ?_⟩
  rintro a b hab ⟨m, d, hd⟩
  obtain ⟨ψ, hψ⟩ := (mstr_codes (mstrPair T) (![a, b] : Fin 2 → M) d).1 hd
  replace hψ : ∀ z : Fin m → M, (∀ x : Fin 2 → M, Formula.Realize (α := Fin 2 ⊕ Fin m) ψ
      (Sum.elim x z) ↔ ({a, b} : Set M) = {x 0, x 1}) ↔ z = d := fun z =>
    (forall_congr' fun x => iff_congr Iff.rfl
      (mstr_realize_pairFormula (![a, b] : Fin 2 → M) x).symm).trans
        (Set.ext_iff.symm.trans (hψ z))
  have h0 := (hψ d).2 rfl
  have hσ : ∀ (σ : Equiv.Perm M) (x : Fin 2 → M) (z : Fin m → M),
      Formula.Realize (α := Fin 2 ⊕ Fin m) ψ (Sum.elim (σ ∘ x) (σ ∘ z)) ↔
        Formula.Realize (α := Fin 2 ⊕ Fin m) ψ (Sum.elim x z) := fun σ x z => by
    rw [← Sum.comp_elim]
    exact StrongHomClass.realize_formula σ (α := Fin 2 ⊕ Fin m) ψ
  have hs : ∀ (p q : M) (z : Fin 2 → M),
      Equiv.swap p q ∘ (Equiv.swap p q ∘ z) = z := fun p q z =>
    funext fun i => Equiv.congr_fun (Equiv.swap_swap p q) (z i)
  have h1 : ∀ x : Fin 2 → M, ({a, b} : Set M) = {x 0, x 1} →
      ({a, b} : Set M) = {(Equiv.swap a b ∘ x) 0, (Equiv.swap a b ∘ x) 1} := by
    intro x hx
    have h2 : ({(Equiv.swap a b ∘ x) 0, (Equiv.swap a b ∘ x) 1} : Set M) =
        Equiv.swap a b '' {x 0, x 1} := (Set.image_pair (Equiv.swap a b) (x 0) (x 1)).symm
    rw [h2, ← hx, Set.image_pair, Equiv.swap_apply_left, Equiv.swap_apply_right, Set.pair_comm]
  -- The exchange of `a` and `b` fixes `d`, so neither `a` nor `b` is an entry of `d`.
  have h2 : Equiv.swap a b ∘ d = d := by
    refine (hψ _).1 fun x => ?_
    have h3 := hσ (Equiv.swap a b) (Equiv.swap a b ∘ x) d
    rw [hs] at h3
    refine h3.trans ((h0 _).trans ⟨fun h => ?_, h1 x⟩)
    have h4 := h1 _ h
    rwa [hs] at h4
  have ha : a ∉ Set.range d := by
    rintro ⟨i, hi⟩
    have h3 := congrFun h2 i
    rw [Function.comp_apply, hi, Equiv.swap_apply_left] at h3
    exact hab h3.symm
  -- Exchange `a` with a new element `c`.
  obtain ⟨c, hc⟩ := ((Set.finite_range d).union (Set.toFinite {a, b})).exists_notMem
  have hcd : c ∉ Set.range d := fun h => hc (Or.inl h)
  have hcab : c ∉ ({a, b} : Set M) := fun h => hc (Or.inr h)
  have hcb : b ≠ c := fun h => hcab (h ▸ Or.inr rfl)
  have h3 : Equiv.swap a c ∘ d = d := funext fun i =>
    Equiv.swap_apply_of_ne_of_ne (fun h => ha ⟨i, h⟩) fun h => hcd ⟨i, h⟩
  have h4 := (hσ (Equiv.swap a c) (![a, b] : Fin 2 → M) d).2 ((h0 _).2 rfl)
  rw [h3, h0] at h4
  refine hcab (h4 ▸ Or.inl ?_)
  exact (Equiv.swap_apply_left a c).symm

/-- **Proposition (No code for a pair), the theory.** The theory of infinite sets, in the language
without symbols, does not have elimination of imaginaries.

In Lean: Mathlib's `infiniteTheory` says that there are at least `n` elements, for each `n`. The
statement holds for the models in each universe of types.

Partial: The first claim, that the class of `(a, b)` has no code, is left out here; it is
`mstr_pairs`. -/
@[book "prop:mstr-pairs"]
theorem mstr_pairs_elimination :
    ¬MstrElimImaginaries.{0, 0, w} (Language.empty.infiniteTheory : Language.empty.Theory) := by
  intro h
  let _ : Language.empty.Structure (ULift.{w} ℕ) := Language.emptyStructure
  have h1 := h (ULift.{w} ℕ) (mstrCls (mstrPair _) (![⟨0⟩, ⟨1⟩] : Fin 2 → ULift.{w} ℕ))
    ⟨_, _, rfl⟩
  exact (mstr_pairs (Language.empty.completeTheory (ULift.{w} ℕ)) (ULift.{w} ℕ)).2 ⟨0⟩ ⟨1⟩
    (fun h => Nat.zero_ne_one (congrArg ULift.down h)) h1

end Pairs

end Math3.F8
