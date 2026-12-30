/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch05Closures
import Math3.F8.Ch05Codes

/-!
# F8 Chapter 5: elimination of imaginaries

This module contains the theorem that the theory of algebraically closed fields has elimination of
imaginaries, from Chapter 5 of the volume F8.

A nonempty definable set over `B` in `K^eq` has a point with entries in `acl(B)`. So the class of an
imaginary element `e` contains a finite set `F` that is definable over `e`, and the code of `F` is a
code of `e`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language

universe u v w

section Transfer

variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]

/-- Each element of `M^eq` is given by representatives in `M`. -/
theorem acfm_eq_rep (e : MstrEqStr T M) :
    ∃ (s : Option (MstrEq T)) (y : Fin (mstrArity s) → M), mstrRep (mstrInl T) s y = e := by
  rcases e with m | ⟨E, q⟩
  · exact ⟨none, fun _ => m, rfl⟩
  · obtain ⟨a, rfl⟩ := Quot.exists_rep q
    exact ⟨some E, a, mstr_eq_proj E a⟩

variable [M ⊨ T] [Nonempty M]

/-- A set of real elements that is definable in `M^eq` is definable in `M`. -/
theorem acfm_eq_definable {B : Set (MstrEqStr T M)} {S : Set M}
    (hS : B.Definable₁ (mstrEqLang T) (mstrInl T '' S)) :
    (Set.univ : Set M).Definable₁ L S := by
  obtain ⟨B₀, -, h⟩ := Set.definable_iff_finitely_definable.1 hS
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 h
  choose s y hy using fun b : MstrEqStr T M => acfm_eq_rep b
  let s' : (B₀ : Set (MstrEqStr T M)) ⊕ Fin 1 → Option (MstrEq T) :=
    Sum.elim (fun b => s b) fun _ => none
  let x : M → ∀ i, Fin (mstrArity (s' i)) → M := fun d i =>
    match i with
    | .inl b => y b
    | .inr _ => fun _ => d
  obtain ⟨ψ, hψ⟩ := mstr_eq_formulas_real.{u, v, max u v w, max u v w, w} φ s'
  have key : ∀ d, d ∈ S ↔ ψ.Realize fun p => x d p.1 p.2 := fun d => by
    refine Iff.trans ?_
      (hψ M (MstrEqStr T M) (mstrInl T) (mstr_eq_isReal T) mstr_eq_conditions (x d))
    have h1 : (fun i => mstrRep (mstrInl T) (s' i) (x d i)) =
        Sum.elim (fun b : (B₀ : Set (MstrEqStr T M)) => (b : MstrEqStr T M))
          fun _ => mstrInl T d := by
      funext i
      rcases i with b | i
      · exact hy b
      · rfl
    rw [h1]
    exact mstr_inl_injective.mem_set_image.symm.trans (Set.ext_iff.1 hφ fun _ => mstrInl T d)
  let g : (Σ i, Fin (mstrArity (s' i))) → (Set.univ : Set M) ⊕ Fin 1 := fun p =>
    match p with
    | ⟨.inl b, j⟩ => .inl ⟨y b j, trivial⟩
    | ⟨.inr _, _⟩ => .inr 0
  refine Set.definable_iff_exists_formula_sum.2 ⟨ψ.relabel g, Set.ext fun z =>
    (key (z 0)).trans ?_⟩
  refine Iff.trans (iff_of_eq (congrArg ψ.Realize (funext ?_))) Formula.realize_relabel.symm
  rintro ⟨b | i, j⟩ <;> rfl

omit [M ⊨ T] [Nonempty M] in
/-- An element of `M` that is algebraic over the empty set in `M` is algebraic over each set in
`M^eq`. -/
theorem acfm_inl_mem_acl {q : M} (hq : q ∈ mstrAcl L (∅ : Set M)) (B : Set (MstrEqStr T M)) :
    mstrInl T q ∈ mstrAcl (mstrEqLang T) B := by
  obtain ⟨S, hS, hd, hq⟩ := hq
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.1 hd
  refine mstr_acl_mono (Set.empty_subset B) ⟨mstrInl T '' S, hS.image _,
    Set.empty_definable_iff.2 ⟨mstrSortF none (Term.var 0) ⊓ mstrRestrict φ, Set.ext fun z => ?_⟩,
    Set.mem_image_of_mem _ hq⟩
  constructor
  · rintro ⟨m, hm, h⟩
    have hz : z = mstrInl T ∘ fun _ => m :=
      funext fun i => (congrArg z (Subsingleton.elim i 0)).trans h.symm
    refine Formula.realize_inf.2 ⟨mstr_realize_sortF.2 ⟨m, h.symm⟩, ?_⟩
    rw [hz]
    exact (mstr_restrict_formula (mstr_eq_isReal T) φ _).2 ((Set.ext_iff.1 hφ fun _ => m).1 hm)
  · intro h
    obtain ⟨h1, h2⟩ := Formula.realize_inf.1 h
    obtain ⟨m, hm⟩ := mstr_realize_sortF.1 h1
    have hz : z = mstrInl T ∘ fun _ => m :=
      funext fun i => (congrArg z (Subsingleton.elim i 0)).trans hm
    rw [hz] at h2
    refine ⟨m, (Set.ext_iff.1 hφ fun _ => m).2 ?_, hm.symm⟩
    exact (mstr_restrict_formula (mstr_eq_isReal T) φ _).1 h2

end Transfer

section Imaginaries

variable {K : Type w} [Field K] [Ring.CompatibleRing K] [IsAlgClosed K]
  {T : Language.ring.Theory} [K ⊨ T]

/-- The case of one variable. -/
theorem acfm_point_line {B : Set (MstrEqStr T K)} {S : Set K} (hS : S.Nonempty)
    (hd : B.Definable₁ (mstrEqLang T) (mstrInl T '' S)) :
    ∃ d ∈ S, mstrInl T d ∈ mstrAcl (mstrEqLang T) B := by
  rcases acfm_finite_or_cofinite (acfm_eq_definable hd) with h | h
  · obtain ⟨d, hdS⟩ := hS
    exact ⟨d, hdS, _, h.image _, hd, Set.mem_image_of_mem _ hdS⟩
  · have hinf : (mstrAcl Language.ring (∅ : Set K)).Infinite := by
      obtain ⟨C, hC, hC'⟩ := (acfm_closure (∅ : Set K)).1.2
      have _ : IsAlgClosed C := hC'.isAlgClosed
      rw [← hC]
      exact Set.infinite_coe_iff.1 (inferInstanceAs (Infinite C))
    obtain ⟨q, hq, hqS⟩ := (hinf.sdiff h).nonempty
    exact ⟨q, not_not.1 hqS, acfm_inl_mem_acl hq B⟩

/-- **Lemma (A point over the algebraic closure).** Let `K` be an algebraically closed field, let
`B` be a set of elements of `K^eq`, and let `X ⊆ Kⁿ` be a nonempty set that is definable over `B`
in `K^eq`. Then `X` has a point with all entries in `acl(B)`, where `acl` is the algebraic closure
in `K^eq`.

In Lean: `K^eq` is taken for any theory `T` that has `K` as a model, such as the theory of `K`, and
an element `m` of `K` is the element `mstrInl T m` of `K^eq`. -/
@[book "lem:acfm-algebraic-point"]
theorem acfm_algebraic_point {n : ℕ} (B : Set (MstrEqStr T K)) (X : Set (Fin n → K))
    (hX : X.Nonempty) (hd : B.Definable (mstrEqLang T) {z | ∃ x ∈ X, z = mstrInl T ∘ x}) :
    ∃ x ∈ X, ∀ i, mstrInl T (x i) ∈ mstrAcl (mstrEqLang T) B := by
  induction n generalizing B with
  | zero =>
    obtain ⟨x, hx⟩ := hX
    exact ⟨x, hx, fun i => i.elim0⟩
  | succ n ih =>
    have h1 : B.Definable₁ (mstrEqLang T) (mstrInl T '' ((fun x => x 0) '' X)) := by
      have h := hd.image_comp fun _ : Fin 1 => (0 : Fin (n + 1))
      refine (congrArg (B.Definable (mstrEqLang T)) (Set.ext fun z => ⟨?_, ?_⟩)).mp h
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x 0, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
        exact ⟨mstrInl T ∘ x, ⟨x, hx, rfl⟩,
          funext fun i => h.trans (congrArg z (Subsingleton.elim 0 i))⟩
    obtain ⟨_, ⟨x₁, hx₁, rfl⟩, ha⟩ := acfm_point_line (hX.image _) h1
    let B' := insert (mstrInl T (x₁ 0)) B
    have h2 : B'.Definable (mstrEqLang T)
        {z | ∃ y ∈ {y : Fin n → K | (Fin.cons (x₁ 0) y : Fin (n + 1) → K) ∈ X},
          z = mstrInl T ∘ y} := by
      have h3 : B'.Definable (mstrEqLang T)
          ((fun g : Fin (n + 1) → MstrEqStr T K => g ∘ fun _ : Fin 1 => (0 : Fin (n + 1))) ⁻¹'
            {x : Fin 1 → MstrEqStr T K | x 0 ∈ ({mstrInl T (x₁ 0)} : Set (MstrEqStr T K))}) :=
        Set.Definable.preimage_comp _ (Set.Definable.singleton_of_mem _ (Set.mem_insert _ B))
      have h := ((hd.mono (Set.subset_insert _ B)).inter h3).image_comp Fin.succ
      refine (congrArg (B'.Definable (mstrEqLang T)) (Set.ext fun z => ⟨?_, ?_⟩)).mp h
      · rintro ⟨_, ⟨⟨x, hx, rfl⟩, h0⟩, rfl⟩
        have h0' : x 0 = x₁ 0 := mstr_inl_injective h0
        refine ⟨Fin.tail x, ?_, rfl⟩
        rw [Set.mem_ofPred_eq, ← h0', Fin.cons_self_tail]
        exact hx
      · rintro ⟨y, hy, rfl⟩
        exact ⟨mstrInl T ∘ (Fin.cons (x₁ 0) y : Fin (n + 1) → K), ⟨⟨_, hy, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨y, hy, hy'⟩ := ih B' _ ⟨Fin.tail x₁, by
      rw [Set.mem_ofPred_eq, Fin.cons_self_tail]
      exact hx₁⟩ h2
    refine ⟨Fin.cons (x₁ 0) y, hy, Fin.cases ha fun i => ?_⟩
    rw [← mstr_acl_idem]
    exact mstr_acl_mono (Set.insert_subset ha
      ((mstr_subset_dcl B).trans (mstr_dcl_subset_acl B))) (hy' i)

/-- Each class of a relation without parameters in an algebraically closed field has a code. -/
theorem acfm_class_code (E : MstrEq T) (a : Fin E.n → K) :
    ∃ (m : ℕ) (d : Fin m → K), MstrIsCode (mstrCls E a) d := by
  have hE := mstr_rel_equiv E K
  let e : MstrEqStr T K := mstrCls E a
  let X : Set (Fin E.n → K) := {x | E.Rel K a x}
  have hXd : ({e} : Set (MstrEqStr T K)).Definable (mstrEqLang T)
      {z | ∃ x ∈ X, z = mstrInl T ∘ x} := by
    refine Set.definable_iff_exists_formula_sum.2 ⟨mstrRealF Sum.inr ⊓
      Term.equal (Term.func (MstrEqFunctions.proj E : (mstrEqLang T).Functions E.n)
        fun i => Term.var (Sum.inr i)) (Term.var (Sum.inl ⟨e, rfl⟩)), Set.ext fun z => ?_⟩
    refine Iff.trans ?_
      (Formula.realize_inf.trans (and_congr mstr_realize_realF Formula.realize_equal)).symm
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mstr_real_iff.2 ⟨x, rfl⟩,
        (mstr_eq_proj E x).trans ((mstr_cls_eq_iff E x a).2 (hE.symm hx))⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx⟩ := mstr_real_iff.1 h1
      have hz : z = mstrInl T ∘ x := hx
      subst hz
      exact ⟨x, (mstr_cls_eq_iff E a x).1 (h2.symm.trans (mstr_eq_proj E x)), rfl⟩
  obtain ⟨b, hbX, hb⟩ := acfm_algebraic_point {e} X ⟨a, hE.refl a⟩ hXd
  choose S hS hSd hbS using hb
  let F : Set (Fin E.n → K) := {x | x ∈ X ∧ ∀ i, mstrInl T (x i) ∈ S i}
  have hF : F.Finite :=
    ((Set.Finite.pi' hS).preimage (mstr_inl_injective (T := T)).comp_left.injOn).subset
      fun x hx => hx.2
  have hFd : ({e} : Set (MstrEqStr T K)).Definable (mstrEqLang T)
      {z | ∃ x ∈ F, z = mstrInl T ∘ x} := by
    have h := hXd.inter (Set.definable_iInter_of_finite fun i =>
      Set.Definable.preimage_comp (fun _ : Fin 1 => i) (hSd i))
    refine (congrArg (Set.Definable _ (mstrEqLang T)) (Set.ext fun z => ⟨?_, ?_⟩)).mp h
    · rintro ⟨⟨x, hx, rfl⟩, h2⟩
      exact ⟨x, ⟨hx, fun i => Set.mem_iInter.1 h2 i⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, Set.mem_iInter.2 fun i => hx.2 i⟩
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hFd
  obtain ⟨χ, hχ⟩ := mstr_formula_tuple_class (M := K) E (φ.relabel
    (Sum.elim (fun _ => Sum.inr 0) Sum.inl :
      ({e} : Set (MstrEqStr T K)) ⊕ Fin E.n → Fin E.n ⊕ Fin 1))
  have hχF : ∀ x ∈ X, ∀ y, χ.Realize (Sum.elim x y) ↔ y ∈ F := fun x hx y => by
    have h1 : mstrCls E x = e := (mstr_cls_eq_iff E x a).2 (hE.symm hx)
    have h2 : mstrInl T ∘ y ∈ {z | ∃ x ∈ F, z = mstrInl T ∘ x} ↔ y ∈ F :=
      ⟨fun ⟨y', hy', h⟩ => (mstr_inl_injective.comp_left h) ▸ hy', fun h => ⟨y, h, rfl⟩⟩
    rw [hχ, h1, ← h2, hφ]
    refine mstr_relabel_iff ?_
    rintro (⟨_, rfl⟩ | i) <;> rfl
  obtain ⟨-, -, ⟨h1, h2⟩, -⟩ := acfm_finite_sets hF.toFinset
  rw [hF.coe_toFinset] at h1 h2
  let N := acfmCodeSize E.n hF.toFinset.card
  let ψ := acfmPsi E.n hF.toFinset.card
  let Θ : Language.ring.Formula (Fin E.n ⊕ Fin N) :=
    Formula.iAlls (Fin E.n) (Formula.iff
      (ψ.relabel (Sum.elim Sum.inr fun i => Sum.inl (Sum.inr i)))
      (χ.relabel (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr))) ⊓
    Formula.iExs (Fin E.n)
      (ψ.relabel (Sum.elim Sum.inr fun i => Sum.inl (Sum.inr i)) ⊓
        E.ε.relabel (Sum.elim Sum.inr fun i => Sum.inl (Sum.inl i)))
  have hΘ : ∀ (x : Fin E.n → K) (z : Fin N → K), Θ.Realize (Sum.elim x z) ↔
      (∀ y : Fin E.n → K, ψ.Realize (Sum.elim y z) ↔ χ.Realize (Sum.elim x y)) ∧
        ∃ y : Fin E.n → K, ψ.Realize (Sum.elim y z) ∧ E.Rel K y x := fun x z => by
    rw [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs]
    refine and_congr (forall_congr' fun y => ?_) (exists_congr fun y => ?_)
    · rw [Formula.realize_iff]
      refine iff_congr (mstr_relabel_iff ?_) (mstr_relabel_iff ?_) <;> rintro (i | i) <;> rfl
    · rw [Formula.realize_inf]
      refine and_congr (mstr_relabel_iff ?_) (mstr_relabel_iff ?_) <;> rintro (i | i) <;> rfl
  have h1' : ∀ y, ψ.Realize (Sum.elim y (acfmCode hF.toFinset)) ↔ y ∈ F := Set.ext_iff.1 h1
  refine ⟨N, acfmCode hF.toFinset, (mstr_codes E a _).2 ⟨Θ, fun z => ⟨fun h => ?_, ?_⟩⟩⟩
  · have h3 : Θ.Realize (Sum.elim a z) := (Set.ext_iff.1 h a).2 (hE.refl a)
    exact h2 z fun y hy => (((hΘ a z).1 h3).1 y).2 ((hχF a (hE.refl a) y).2 hy)
  · rintro rfl
    refine Set.ext fun x => (hΘ x _).trans ⟨?_, fun hx => ?_⟩
    · rintro ⟨-, y, hy, hyx⟩
      exact hE.trans ((h1' y).1 hy).1 hyx
    · exact ⟨fun y => (h1' y).trans (hχF x hx y).symm, b, (h1' b).2 ⟨hbX, hbS⟩,
        hE.trans (hE.symm hbX) hx⟩

end Imaginaries

/-- **Theorem (Elimination of imaginaries).** The theory `ACF` has elimination of imaginaries. -/
@[book "thm:acfm-imaginaries"]
theorem acfm_imaginaries : MstrElimImaginaries.{0, 0, w} acfmACF := by
  intro M _ hM _
  obtain ⟨_, _, rfl, _⟩ := acfm_closed_of_model hM
  rintro _ ⟨E, a, rfl⟩
  exact acfm_class_code E a

end Math3.F8
