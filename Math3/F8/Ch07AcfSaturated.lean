/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch07AcfTypes
import Math3.F8.Ch07Saturated
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.SetTheory.Cardinal.Subfield

/-!
# F8 Chapter 7: saturated algebraically closed fields

An algebraically closed field is saturated if and only if its transcendence degree is infinite.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe w

section Closed

variable {K : Type w} [Field K]

/-- An integer polynomial in names for the elements `c i` and in one variable, as a polynomial over
`K` in one variable. -/
noncomputable def mtypOne {P : Type w} (c : P → K) :
    MvPolynomial (P ⊕ Fin 1) ℤ →+* Polynomial K :=
  (MvPolynomial.aeval (Sum.elim (Polynomial.C ∘ c) fun _ => Polynomial.X)).toRingHom

theorem mtyp_eval_one {P : Type w} (c : P → K) (x : Fin 1 → K) (Q : MvPolynomial (P ⊕ Fin 1) ℤ) :
    MvPolynomial.aeval (Sum.elim c x) Q = (mtypOne c Q).eval (x 0) := by
  have h1 : (Sum.elim c x : P ⊕ Fin 1 → K) =
      Polynomial.evalRingHom (x 0) ∘ Sum.elim (Polynomial.C ∘ c) fun _ => Polynomial.X := by
    funext i
    rcases i with i | i
    · exact Polynomial.eval_C.symm
    · rw [Subsingleton.elim i 0]
      exact Polynomial.eval_X.symm
  rw [h1]
  exact (acfm_map_aeval (Polynomial.evalRingHom (x 0)) _ Q).symm

open Classical in
theorem mtyp_one_roots {f : Polynomial K} (hf : f ≠ 0) : {x : K | f.eval x = 0}.Finite :=
  (f.roots.toFinset.finite_toSet).subset fun _ hx =>
    Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hf).2 hx))

/-- A root of a nonzero integer polynomial with parameters in `A` is algebraic over `F[A]`. -/
theorem mtyp_algebraic_of_root (F : Subfield K) {A : Set K} {Q : MvPolynomial (A ⊕ Fin 1) ℤ}
    (hQ : mtypOne (Subtype.val : A → K) Q ≠ 0) {x : K}
    (hx : (mtypOne (Subtype.val : A → K) Q).eval x = 0) :
    IsAlgebraic (Algebra.adjoin F A) x := by
  let c : A → Algebra.adjoin F A := fun a => ⟨a, Algebra.subset_adjoin a.2⟩
  let q : Polynomial (Algebra.adjoin F A) :=
    MvPolynomial.aeval (Sum.elim (Polynomial.C ∘ c) fun _ => Polynomial.X) Q
  have h1 : q.map (algebraMap (Algebra.adjoin F A) K) = mtypOne (Subtype.val : A → K) Q := by
    refine (acfm_map_aeval (Polynomial.mapRingHom (algebraMap (Algebra.adjoin F A) K)) _ Q).trans ?_
    refine congrArg (fun v => MvPolynomial.aeval v Q) (funext ?_)
    rintro (i | i)
    · exact Polynomial.map_C _
    · exact Polynomial.map_X _
  refine ⟨q, fun h => hQ ?_, ?_⟩
  · rw [← h1, h, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, h1]
    exact hx

/-- An element that is algebraic over `ℤ[B]` is a root of a nonzero integer polynomial with
parameters in `B`. -/
theorem mtyp_root_of_algebraic {B : Set K} {x : K} (hx : IsAlgebraic (Subring.closure B) x) :
    ∃ Q : MvPolynomial (B ⊕ Fin 1) ℤ, mtypOne (Subtype.val : B → K) Q ≠ 0 ∧
      (mtypOne (Subtype.val : B → K) Q).eval x = 0 := by
  obtain ⟨q, hq, hqx⟩ := hx
  let T := (mtypOne (Subtype.val : B → K)).range
  have hC : Subring.closure B ≤ T.comap Polynomial.C := by
    refine Subring.closure_le.2 fun b hb => ⟨MvPolynomial.X (Sum.inl ⟨b, hb⟩), ?_⟩
    exact MvPolynomial.aeval_X _ _
  have hX : (Polynomial.X : Polynomial K) ∈ T :=
    ⟨MvPolynomial.X (Sum.inr 0), MvPolynomial.aeval_X _ _⟩
  have key : ∀ f : Polynomial (Subring.closure B),
      f.map (algebraMap (Subring.closure B) K) ∈ T := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [Polynomial.map_add]
      exact T.add_mem hf hg
    | monomial n a =>
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      exact T.mul_mem (hC a.2) (T.pow_mem hX n)
  obtain ⟨Q, hQ⟩ := key q
  refine ⟨Q, ?_, ?_⟩
  · rw [hQ]
    exact (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hq
  · rw [hQ, ← Polynomial.eval₂_eq_eval_map]
    exact hqx

/-- A field that is algebraic over `F[B]`, for its prime field `F`, is algebraic over `ℤ[B]`. -/
theorem mtyp_algebraic_int {B : Set K}
    (h : Algebra.IsAlgebraic (Algebra.adjoin (⊥ : Subfield K) B) K) :
    Algebra.IsAlgebraic (Subring.closure B) K := by
  let R := Subring.closure B
  let k := Subfield.closure B
  have hle : R ≤ k.toSubring := Subring.closure_le.2 Subfield.subset_closure
  let i : R →+* k := Subring.inclusion hle
  let _ : Algebra R k := i.toAlgebra
  have : IsScalarTower R k K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : Algebra.IsAlgebraic R k := by
    refine ⟨fun x => (isAlgebraic_algebraMap_iff (algebraMap k K).injective).1 ?_⟩
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 x.2
    change IsAlgebraic R (x : K)
    rw [← hyz, div_eq_mul_inv]
    exact IsAlgebraic.mul (isAlgebraic_algebraMap (⟨y, hy⟩ : R))
      (IsAlgebraic.inv (isAlgebraic_algebraMap (⟨z, hz⟩ : R)))
  have h2 : ∀ y ∈ Algebra.adjoin (⊥ : Subfield K) B, y ∈ k := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem b hb => exact Subfield.subset_closure hb
    | algebraMap r => exact (bot_le : (⊥ : Subfield K) ≤ k) r.2
    | add _ _ _ _ h3 h4 => exact k.add_mem h3 h4
    | mul _ _ _ _ h3 h4 => exact k.mul_mem h3 h4
  let j : Algebra.adjoin (⊥ : Subfield K) B →+* k :=
    (algebraMap (Algebra.adjoin (⊥ : Subfield K) B) K).codRestrict k fun y => h2 _ y.2
  have hj : Function.Injective j := fun a b hab =>
    Subtype.ext (congrArg (Subtype.val : k → K) hab)
  have h3 : Algebra.IsAlgebraic k K := by
    refine ⟨fun x => ?_⟩
    obtain ⟨q, hq, hqx⟩ := h.isAlgebraic x
    refine ⟨q.map j, (Polynomial.map_ne_zero_iff hj).2 hq, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hqx
  exact Algebra.IsAlgebraic.trans R k K

variable [IsAlgClosed K]

/-- The size of an algebraically closed field. -/
theorem mtyp_acf_card {B : Set K} (hB : IsTranscendenceBasis (⊥ : Subfield K) ((↑) : B → K)) :
    #K = max ℵ₀ #B := by
  have h1 : #(⊥ : Subfield K) ≤ ℵ₀ := by
    have h2 := Subfield.cardinalMk_closure_le_max (∅ : Set K)
    rw [Subfield.closure_empty] at h2
    exact h2.trans (max_le ((Cardinal.mk_eq_zero (∅ : Set K)).le.trans zero_le) le_rfl)
  refine le_antisymm ?_ (max_le (Cardinal.aleph0_le_mk K) (Cardinal.mk_set_le B))
  exact (IsAlgClosed.cardinal_le_max_transcendence_basis' _ hB).trans
    (max_le (max_le (h1.trans (le_max_left _ _)) (le_max_right _ _)) (le_max_left _ _))

variable [Ring.CompatibleRing K]

omit [IsAlgClosed K] in
theorem mtyp_realize_one {P : Type w} (c : P → K) (x : Fin 1 → K)
    (Q : MvPolynomial (P ⊕ Fin 1) ℤ) :
    (acfmZero Q).Realize (Sum.elim c x) ↔ (mtypOne c Q).eval (x 0) = 0 := by
  rw [acfm_realize_zero, mtyp_eval_one]

/-- An algebraically closed field of infinite transcendence degree is saturated. -/
theorem mtyp_acf_saturated_of_infinite {B : Set K}
    (hB : IsTranscendenceBasis (⊥ : Subfield K) ((↑) : B → K)) (hi : B.Infinite) :
    MtypIsSaturated Language.ring K := by
  classical
  have hcard : #K = #B := (mtyp_acf_card hB).trans
    (max_eq_right (Cardinal.infinite_iff.1 hi.to_subtype))
  intro A hA p hp
  by_cases H : ∃ Q, acfmZero Q ∈ p ∧ mtypOne (Subtype.val : A → K) Q ≠ 0
  · -- The type contains an equation with finitely many solutions.
    obtain ⟨Q, hQp, hQ⟩ := H
    by_contra hno
    have h1 : ∀ x : K, ∃ φ ∈ p, ¬ φ.Realize (Sum.elim (Subtype.val : A → K) fun _ => x) := by
      intro x
      by_contra h2
      push Not at h2
      exact hno ⟨fun _ => x, h2⟩
    choose g hg hgx using h1
    obtain ⟨b, hb⟩ := hp.1
      (insert (acfmZero Q) (g '' {x | (mtypOne (Subtype.val : A → K) Q).eval x = 0}))
      (Set.insert_subset hQp (Set.image_subset_iff.2 fun x _ => hg x))
      (((mtyp_one_roots hQ).image g).insert _)
    have h2 := (mtyp_realize_one _ b Q).1 (hb _ (Set.mem_insert _ _))
    have h3 := hb _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem g h2))
    have h4 : (fun _ : Fin 1 => b 0) = b := funext fun i => congrArg b (Subsingleton.elim 0 i)
    have h5 := hgx (b 0)
    rw [h4] at h5
    exact h5 h3
  · -- The type is the generic type, and some element is transcendental over `A`.
    push Not at H
    obtain ⟨d, hd⟩ : ∃ d : K, ∀ Q, mtypOne (Subtype.val : A → K) Q ≠ 0 →
        (mtypOne (Subtype.val : A → K) Q).eval d ≠ 0 := by
      by_contra h1
      push Not at h1
      have : Algebra.IsAlgebraic (Algebra.adjoin (⊥ : Subfield K) A) K := ⟨fun x => by
        obtain ⟨Q, hQ, hx⟩ := h1 x
        exact mtyp_algebraic_of_root _ hQ hx⟩
      have h2 : #B ≤ #A := hB.cardinalMk_eq_trdeg.trans_le
        (Algebra.IsAlgebraic.trdeg_le_cardinalMk _ A)
      exact absurd (hcard.trans_le h2) (not_le_of_gt hA)
    refine ⟨fun _ => d, hp.realizes_iff.2 (mtyp_acf_ext (mtyp_tp_complete _ _) hp fun Q => ?_)⟩
    refine (mtyp_realize_one _ _ Q).trans ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have h2 : mtypOne (Subtype.val : A → K) Q = 0 := by
        by_contra h3
        exact hd Q h3 h1
      refine hp.mem_of_finite (Set.empty_subset _) Set.finite_empty fun b _ => ?_
      rw [mtyp_realize_one, h2, Polynomial.eval_zero]
    · rw [H Q h1, Polynomial.eval_zero]

/-- A saturated algebraically closed field has infinite transcendence degree. -/
theorem mtyp_acf_infinite_of_saturated {B : Set K}
    (hB : IsTranscendenceBasis (⊥ : Subfield K) ((↑) : B → K))
    (h : MtypIsSaturated Language.ring K) : B.Infinite := by
  intro hf
  have : Finite B := hf
  have hlt : #(Set.range (Subtype.val : B → K)) < #K :=
    (Cardinal.lt_aleph0_iff_finite.2 inferInstance).trans_le (Cardinal.aleph0_le_mk K)
  let S : Set (MvPolynomial (B ⊕ Fin 1) ℤ) := {Q | mtypOne (Subtype.val : B → K) Q ≠ 0}
  -- The generic type over `B`.
  have hp : MtypIsPartial (Subtype.val : B → K) ((fun Q => (acfmZero Q).not) '' S) := by
    intro Γ hΓ hΓf
    obtain ⟨t, ht, htf, rfl⟩ := (Set.exists_subset_image_finite_and (p := fun t => t = Γ)).1
      ⟨Γ, hΓ, hΓf, rfl⟩
    obtain ⟨d, hd⟩ := (htf.biUnion fun Q hQ => mtyp_one_roots (ht hQ)).exists_notMem
    refine ⟨fun _ => d, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    refine Formula.realize_not.2 fun h1 => hd ?_
    exact Set.mem_biUnion hQ ((mtyp_realize_one _ _ Q).1 h1)
  obtain ⟨x, hx⟩ := h.family _ hlt hp
  have h1 := hB.isAlgebraic
  rw [Subtype.range_coe] at h1
  obtain ⟨Q, hQ, hQx⟩ := mtyp_root_of_algebraic ((mtyp_algebraic_int h1).isAlgebraic (x 0))
  exact Formula.realize_not.1 (hx _ (Set.mem_image_of_mem _ hQ)) ((mtyp_realize_one _ x Q).2 hQx)

/-- **Saturated algebraically closed fields.** "Let `K` be an algebraically closed field with prime
field `F`, and `B` a transcendence basis of `K` over `F`. Then `|K| = max(ℵ₀, |B|)`, and `K` is
saturated if and only if `B` is infinite. In particular each uncountable algebraically closed field
is saturated."

In Lean: the prime field is the least subfield `⊥`. -/
@[book "prop:mtyp-acf-saturated"]
theorem mtyp_acf_saturated {B : Set K}
    (hB : IsTranscendenceBasis (⊥ : Subfield K) ((↑) : B → K)) :
    #K = max ℵ₀ #B ∧ (MtypIsSaturated Language.ring K ↔ B.Infinite) ∧
      (ℵ₀ < #K → MtypIsSaturated Language.ring K) := by
  refine ⟨mtyp_acf_card hB, ⟨mtyp_acf_infinite_of_saturated hB,
    mtyp_acf_saturated_of_infinite hB⟩, fun h => mtyp_acf_saturated_of_infinite hB fun hf => ?_⟩
  have : Finite B := hf
  rw [mtyp_acf_card hB, max_eq_left (Cardinal.lt_aleph0_iff_finite.2 inferInstance).le] at h
  exact lt_irrefl _ h

end Closed

end Math3.F8
