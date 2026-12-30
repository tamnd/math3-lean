/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.RingTheory.FreeCommRing
import Mathlib.Tactic.LinearCombination
import Math3.F8.Ch04Companion
import Math3.F8.Ch04Elimination

/-!
# F8 Chapter 5: elimination for algebraically closed fields

This module proves that the theory `ACF` of the algebraically closed fields eliminates quantifiers,
from Chapter 5 of the volume F8.

* When two monic quadratic polynomials have a common root.
* Two algebraically closed fields with a common subring have a common algebraically closed subfield.
* `ACF` eliminates quantifiers.
* `ACF_p` is complete, `ACF` is model complete, and `ACF` is a model companion of the theory of
  fields.

Mathlib has the theory `Theory.ACF p` for a fixed characteristic `p`. The theory `acfmACF` here has
the axioms for all characteristics. A field `K` that is a structure for the language of rings is
given by the classes `Field K` and `Ring.CompatibleRing K`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Polynomial

universe u v w w'

/-! ### Two quadratics -/

/-- **Proposition (A common root of two quadratics).** Let `K` be a field and `a, b, c, d ∈ K`. Let
`f = x² + ax + b` and `g = x² + cx + d`, and let `R = (b - d)² - (a - c)(bc - ad)`.

1. If `f` and `g` have a common root in `K`, then `R = 0`.
2. If `R = 0`, then `f` and `g` have a common root in `K`, or `f = g` and `f` has no root in `K`.
3. If `K` is algebraically closed, then `f` and `g` have a common root in `K` if and only if
   `R = 0`.

In Lean: `f = g` is stated as `a = c` and `b = d`. -/
@[book "prop:acfm-common-root"]
theorem acfm_common_root {K : Type u} [Field K] (a b c d : K) :
    ((∃ x : K, x ^ 2 + a * x + b = 0 ∧ x ^ 2 + c * x + d = 0) →
      (b - d) ^ 2 - (a - c) * (b * c - a * d) = 0) ∧
    ((b - d) ^ 2 - (a - c) * (b * c - a * d) = 0 →
      (∃ x : K, x ^ 2 + a * x + b = 0 ∧ x ^ 2 + c * x + d = 0) ∨
        ((a = c ∧ b = d) ∧ ¬ ∃ x : K, x ^ 2 + a * x + b = 0)) ∧
    (IsAlgClosed K → ((∃ x : K, x ^ 2 + a * x + b = 0 ∧ x ^ 2 + c * x + d = 0) ↔
      (b - d) ^ 2 - (a - c) * (b * c - a * d) = 0)) := by
  have h1 : (∃ x : K, x ^ 2 + a * x + b = 0 ∧ x ^ 2 + c * x + d = 0) →
      (b - d) ^ 2 - (a - c) * (b * c - a * d) = 0 := by
    rintro ⟨x, hf, hg⟩
    have h2 : (a - c) * x + (b - d) = 0 := by linear_combination hf - hg
    linear_combination (a - c) ^ 2 * hf + (b - d - (a - c) * x - a * (a - c)) * h2
  have h2 : (b - d) ^ 2 - (a - c) * (b * c - a * d) = 0 →
      (∃ x : K, x ^ 2 + a * x + b = 0 ∧ x ^ 2 + c * x + d = 0) ∨
        ((a = c ∧ b = d) ∧ ¬ ∃ x : K, x ^ 2 + a * x + b = 0) := by
    intro hR
    by_cases hac : a = c
    · have hbd : b = d := by
        rw [hac, sub_self, zero_mul, sub_zero] at hR
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hR)
      subst hac hbd
      by_cases hx : ∃ x : K, x ^ 2 + a * x + b = 0
      · obtain ⟨x, hx⟩ := hx
        exact Or.inl ⟨x, hx, hx⟩
      · exact Or.inr ⟨⟨rfl, rfl⟩, hx⟩
    · have h0 : a - c ≠ 0 := sub_ne_zero.2 hac
      have h3 : ((d - b) / (a - c)) ^ 2 + a * ((d - b) / (a - c)) + b = 0 := by
        have h4 : ((d - b) / (a - c)) ^ 2 + a * ((d - b) / (a - c)) + b =
            ((b - d) ^ 2 - (a - c) * (b * c - a * d)) / (a - c) ^ 2 := by
          field_simp
          ring
        rw [h4, hR, zero_div]
      refine Or.inl ⟨(d - b) / (a - c), h3, ?_⟩
      have h5 : (a - c) * ((d - b) / (a - c)) = d - b := mul_div_cancel₀ _ h0
      linear_combination h3 - h5
  refine ⟨h1, h2, fun _ => ⟨h1, fun hR => ?_⟩⟩
  obtain h | ⟨-, h⟩ := h2 hR
  · exact h
  · refine absurd ?_ h
    have hd : (X ^ 2 + C a * X + C b : K[X]).degree ≠ 0 := by
      rw [show (X ^ 2 + C a * X + C b : K[X]) = C 1 * X ^ 2 + C a * X + C b by
        rw [C_1, one_mul], degree_quadratic one_ne_zero]
      decide
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
    refine ⟨x, ?_⟩
    simpa [IsRoot.def] using hx

/-! ### A common algebraically closed subfield -/

/-- **Lemma (A common algebraically closed subfield).** Let `M` and `N` be algebraically closed
fields with a common subring `A`. Then there are a subfield `C` of `M` and an embedding `τ : C → N`
with `τ(c) = c` for `c ∈ A`, such that `C` is algebraically closed and each element of `M` that is
algebraic over `A` lies in `C`.

In Lean: `A` is a ring with one to one ring homomorphisms `f` into `M` and `g` into `N`. An element
`m` is algebraic over `A` if it is a root of a nonzero polynomial over `A`. -/
@[book "lem:acfm-common-closure"]
theorem acfm_common_closure {A : Type u} {M : Type v} {N : Type w} [CommRing A] [Field M] [Field N]
    [IsAlgClosed M] [IsAlgClosed N] (f : A →+* M) (g : A →+* N) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    ∃ (C : Subfield M) (τ : C →+* N), IsAlgClosed C ∧
      (∀ m : M, (∃ P : A[X], P ≠ 0 ∧ P.eval₂ f m = 0) → m ∈ C) ∧
      ∀ a : A, ∃ h : f a ∈ C, τ ⟨f a, h⟩ = g a := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  have _ : IsDomain A := hf.isDomain f
  have _ : FaithfulSMul A M := (faithfulSMul_iff_algebraMap_injective A M).2 hf
  have _ : FaithfulSMul A N := (faithfulSMul_iff_algebraMap_injective A N).2 hg
  let _ := FractionRing.liftAlgebra A M
  let _ := FractionRing.liftAlgebra A N
  have hM := FractionRing.isScalarTower_liftAlgebra A M
  have hN := FractionRing.isScalarTower_liftAlgebra A N
  let C := algebraicClosure (FractionRing A) M
  have hC : IsAlgClosure (FractionRing A) C := algebraicClosure.isAlgClosure _ _
  let τ : C →ₐ[FractionRing A] N := IsAlgClosed.lift
  refine ⟨C.toSubfield, τ.toRingHom, hC.isAlgClosed, fun m ⟨P, hP, hm⟩ => ?_, fun a => ?_⟩
  · have h1 : IsAlgebraic A m := ⟨P, hP, hm⟩
    exact mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff A (FractionRing A) M).1 h1)
  · have h1 : f a = algebraMap (FractionRing A) M (algebraMap A (FractionRing A) a) :=
      IsScalarTower.algebraMap_apply A (FractionRing A) M a
    have h2 : g a = algebraMap (FractionRing A) N (algebraMap A (FractionRing A) a) :=
      IsScalarTower.algebraMap_apply A (FractionRing A) N a
    have h3 : f a ∈ C := h1 ▸ C.algebraMap_mem _
    refine ⟨h3, ?_⟩
    have h4 : (⟨f a, h3⟩ : C) = algebraMap (FractionRing A) C (algebraMap A (FractionRing A) a) :=
      Subtype.ext h1
    exact (congrArg τ h4).trans ((τ.commutes _).trans h2.symm)

/-! ### Terms and polynomials -/

section Terms

variable {σ : Type w'}

/-- A homomorphism commutes with the evaluation of a polynomial with integer coefficients. -/
theorem acfm_map_aeval {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : σ → R) (p : MvPolynomial σ ℤ) :
    φ (MvPolynomial.aeval x p) = MvPolynomial.aeval (φ ∘ x) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => simp [hp]

/-- A term takes in each ring the value of a polynomial with integer coefficients. -/
theorem acfm_term_poly (t : Language.ring.Term σ) :
    ∃ p : MvPolynomial σ ℤ, ∀ (R : Type w) [CommRing R] [Ring.CompatibleRing R] (x : σ → R),
      t.realize x = MvPolynomial.aeval x p := by
  induction t with
  | var i => exact ⟨MvPolynomial.X i, fun R _ _ x => (MvPolynomial.aeval_X x i).symm⟩
  | func f ts ih =>
    choose p hp using ih
    cases f with
    | add =>
      refine ⟨p 0 + p 1, fun R _ _ x => ?_⟩
      rw [map_add, ← hp, ← hp]
      exact Ring.CompatibleRing.funMap_add _
    | mul =>
      refine ⟨p 0 * p 1, fun R _ _ x => ?_⟩
      rw [map_mul, ← hp, ← hp]
      exact Ring.CompatibleRing.funMap_mul _
    | neg =>
      refine ⟨-p 0, fun R _ _ x => ?_⟩
      rw [map_neg, ← hp]
      exact Ring.CompatibleRing.funMap_neg _
    | zero =>
      refine ⟨0, fun R _ _ x => ?_⟩
      rw [map_zero]
      exact Ring.CompatibleRing.funMap_zero _
    | one =>
      refine ⟨1, fun R _ _ x => ?_⟩
      rw [map_one]
      exact Ring.CompatibleRing.funMap_one _

/-- The formula `p = 0` for a polynomial `p` with integer coefficients. -/
noncomputable def acfmZero (p : MvPolynomial σ ℤ) : Language.ring.Formula σ :=
  (Ring.termOfFreeCommRing ((freeCommRingEquivMvPolynomialInt σ).symm p)).equal 0

theorem acfm_zero_isQF (p : MvPolynomial σ ℤ) : BoundedFormula.IsQF (acfmZero p) :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

theorem acfm_realize_zero {R : Type w} [CommRing R] [Ring.CompatibleRing R]
    (p : MvPolynomial σ ℤ) (x : σ → R) :
    (acfmZero p).Realize x ↔ MvPolynomial.aeval x p = 0 := by
  have h1 : (FreeCommRing.lift x : FreeCommRing σ →+* R) =
      (MvPolynomial.aeval x : MvPolynomial σ ℤ →ₐ[ℤ] R).toRingHom.comp
        (freeCommRingEquivMvPolynomialInt σ).toRingHom := by
    refine FreeCommRing.hom_ext fun i => (FreeCommRing.lift_of x i).trans ?_
    exact ((MvPolynomial.aeval_X x i).symm.trans
      (congrArg (MvPolynomial.aeval x) (FreeCommRing.lift_of _ i)).symm)
  have h2 := congrArg (fun φ => φ ((freeCommRingEquivMvPolynomialInt σ).symm p)) h1
  rw [acfmZero, Formula.realize_equal, Ring.realize_termOfFreeCommRing, Ring.realize_zero]
  refine iff_of_eq (congrArg (· = 0) (h2.trans ?_))
  exact congrArg (MvPolynomial.aeval x)
    ((freeCommRingEquivMvPolynomialInt σ).apply_symm_apply p)

/-- A one to one ring homomorphism is an embedding for the language of rings. -/
def acfmEmbedding {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Ring.CompatibleRing R]
    [Ring.CompatibleRing S] (φ : R →+* S) (h : Function.Injective φ) : R ↪[Language.ring] S where
  toFun := φ
  inj' := h
  map_fun' f x := by cases f <;> simp
  map_rel' r := by cases r

/-- Let `b` be a root of no nonzero polynomial over the ring `A`. Then a quantifier-free formula
with parameters in `A` has the same truth at `b` and at all but finitely many elements of a domain
`N ⊇ A`. -/
theorem acfm_generic {α : Type w'} {θ : Language.ring.Formula (α ⊕ Fin 1)}
    (hθ : BoundedFormula.IsQF θ) {A : Type u} {M N : Type w} [CommRing A] [CommRing M] [CommRing N]
    [IsDomain N] [Ring.CompatibleRing M] [Ring.CompatibleRing N] (f : A →+* M) (g : A →+* N)
    (hg : Function.Injective g) (a : α → A) (b : M)
    (hb : ∀ P : A[X], P ≠ 0 → P.eval₂ f b ≠ 0) :
    {d : N | ¬ (θ.Realize (Sum.elim (g ∘ a) fun _ => d) ↔
      θ.Realize (Sum.elim (f ∘ a) fun _ => b))}.Finite := by
  have hterm : ∀ t : Language.ring.Term ((α ⊕ Fin 1) ⊕ Fin 0), ∃ P : A[X],
      (∀ y : Fin 0 → M, t.realize (Sum.elim (Sum.elim (f ∘ a) fun _ => b) y) = P.eval₂ f b) ∧
      ∀ (d : N) (y : Fin 0 → N),
        t.realize (Sum.elim (Sum.elim (g ∘ a) fun _ => d) y) = P.eval₂ g d := fun t => by
    obtain ⟨p, hp⟩ := acfm_term_poly.{w, w'} t
    let s : (α ⊕ Fin 1) ⊕ Fin 0 → A[X] :=
      Sum.elim (Sum.elim (fun i => C (a i)) fun _ => X) fun i => i.elim0
    refine ⟨MvPolynomial.aeval s p, fun y => ?_, fun d y => ?_⟩
    · refine (hp M _).trans (Eq.trans ?_ (acfm_map_aeval (eval₂RingHom f b) s p).symm)
      refine congrArg (fun z => MvPolynomial.aeval z p) (funext fun i => ?_)
      rcases i with (i | i) | i
      · exact (eval₂_C f b).symm
      · exact (eval₂_X f b).symm
      · exact i.elim0
    · refine (hp N _).trans (Eq.trans ?_ (acfm_map_aeval (eval₂RingHom g d) s p).symm)
      refine congrArg (fun z => MvPolynomial.aeval z p) (funext fun i => ?_)
      rcases i with (i | i) | i
      · exact (eval₂_C g d).symm
      · exact (eval₂_X g d).symm
      · exact i.elim0
  induction hθ with
  | falsum => exact Set.finite_empty.subset fun d hd => hd Iff.rfl
  | of_isAtomic h =>
    cases h with
    | rel R ts => cases R
    | equal t₁ t₂ =>
      obtain ⟨P, hPM, hPN⟩ := hterm t₁
      obtain ⟨Q, hQM, hQN⟩ := hterm t₂
      by_cases hPQ : P = Q
      · refine Set.finite_empty.subset fun d hd => hd (iff_of_true ?_ ?_)
        · exact (BoundedFormula.realize_bdEqual _ _).2 ((hPN d _).trans (hPQ ▸ (hQN d _).symm))
        · exact (BoundedFormula.realize_bdEqual _ _).2 ((hPM _).trans (hPQ ▸ (hQM _).symm))
      · have h0 : (P - Q).map g ≠ 0 := by
          rw [Ne, Polynomial.map_eq_zero_iff hg, sub_eq_zero]
          exact hPQ
        classical
        refine ((P - Q).map g).roots.toFinset.finite_toSet.subset fun d hd => ?_
        have h1 : ¬ BoundedFormula.Realize (t₁.bdEqual t₂)
            (Sum.elim (f ∘ a) fun _ : Fin 1 => b) default := fun h2 => by
          refine hb (P - Q) (sub_ne_zero.2 hPQ) ?_
          rw [eval₂_sub, ← hPM default, ← hQM default, sub_eq_zero]
          exact (BoundedFormula.realize_bdEqual _ _).1 h2
        have h2 : BoundedFormula.Realize (t₁.bdEqual t₂)
            (Sum.elim (g ∘ a) fun _ : Fin 1 => d) default := by
          by_contra h3
          exact hd (iff_of_false h3 h1)
        have h3 := (BoundedFormula.realize_bdEqual _ _).1 h2
        rw [hPN, hQN] at h3
        refine Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((mem_roots h0).2 ?_))
        rw [IsRoot.def, eval_map, eval₂_sub, h3, sub_self]
  | imp _ _ ih₁ ih₂ =>
    refine (ih₁.union ih₂).subset fun d hd => ?_
    by_contra h1
    rw [Set.mem_union, not_or] at h1
    exact hd (imp_congr (not_not.1 h1.1) (not_not.1 h1.2))

end Terms

/-! ### The theory -/

/-- The theory `ACF` of the algebraically closed fields: the axioms of the fields and, for each
`n ≥ 1`, the sentence that each monic polynomial of degree `n` has a root. -/
noncomputable def acfmACF : Language.ring.Theory :=
  Theory.field ∪ Field.genericMonicPolyHasRoot '' {n | 0 < n}

theorem acfm_model_iff {K : Type w} [Field K] [Ring.CompatibleRing K] :
    K ⊨ acfmACF ↔ IsAlgClosed K := by
  refine ⟨fun h => IsAlgClosed.of_exists_root _ fun p hpm hpi => ?_, fun _ => ?_⟩
  · have h1 := Theory.realize_sentence_of_mem (M := K) acfmACF
      (Or.inr ⟨p.natDegree, natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hpi), rfl⟩)
    exact (Field.realize_genericMonicPolyHasRoot _).1 h1 ⟨p, hpm, rfl⟩
  · refine Theory.model_union_iff.2 ⟨inferInstance, Theory.model_iff _ |>.2 ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    refine (Field.realize_genericMonicPolyHasRoot _).2 ?_
    rintro ⟨p, _, rfl⟩
    exact IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.1 hn).ne'

/-- A model of the theory of fields is a field, and its structure comes from the field. -/
theorem acfm_field_of_model {M : Type w} [S : Language.ring.Structure M] (h : M ⊨ Theory.field) :
    ∃ (_ : Field M) (R : Ring.CompatibleRing M), S = R.toStructure :=
  ⟨Field.fieldOfModelField M, Field.compatibleRingOfModelField M, rfl⟩

/-- A model of `ACF` is an algebraically closed field, and its structure comes from the field. -/
theorem acfm_closed_of_model {M : Type w} [S : Language.ring.Structure M] (h : M ⊨ acfmACF) :
    ∃ (_ : Field M) (R : Ring.CompatibleRing M), S = R.toStructure ∧ IsAlgClosed M := by
  obtain ⟨_, _, rfl⟩ := acfm_field_of_model (h.mono Set.subset_union_left)
  exact ⟨_, _, rfl, acfm_model_iff.1 h⟩

theorem acfm_ACF_subset (p : ℕ) : acfmACF ⊆ Theory.ACF p :=
  Set.union_subset_union_left _ Set.subset_union_left

/-! ### Elimination -/

/-- **Theorem (Elimination for algebraically closed fields).** The theory `ACF` eliminates
quantifiers. So for each formula `φ(x)` in the language of rings there is a quantifier-free formula
`θ(x)` such that `ACF ⊨ ∀ x, (φ(x) ↔ θ(x))`. -/
@[book "thm:acfm-elimination"]
theorem acfm_elimination : QelmEliminates acfmACF := by
  refine qelm_eliminates_of_test fun n χ hχ M N A _ _ _ _ _ hM hN f g a ⟨d, hd⟩ => ?_
  obtain ⟨_, _, rfl, _⟩ := acfm_closed_of_model hM
  obtain ⟨_, _, rfl, _⟩ := acfm_closed_of_model hN
  suffices h : ∃ e : N, χ.Realize (Sum.elim (g ∘ a) fun _ => e) by
    obtain ⟨e, he⟩ := h
    exact ⟨N, inferInstance, ElementaryEmbedding.refl _ N, e, he⟩
  let φM : MvPolynomial (Fin n) ℤ →+* M := (MvPolynomial.aeval (f ∘ a)).toRingHom
  let φN : MvPolynomial (Fin n) ℤ →+* N := (MvPolynomial.aeval (g ∘ a)).toRingHom
  have hker : ∀ p, φM p = 0 ↔ φN p = 0 := fun p =>
    (acfm_realize_zero p (f ∘ a)).symm.trans ((cpct_qf_iff (acfm_zero_isQF p) f a).trans
      ((cpct_qf_iff (acfm_zero_isQF p) g a).symm.trans (acfm_realize_zero p (g ∘ a))))
  let f' := RingHom.kerLift φM
  let g' := Ideal.Quotient.lift (RingHom.ker φM) φN fun p hp => (hker p).1 hp
  have hf' : Function.Injective f' := RingHom.kerLift_injective φM
  have hg' : Function.Injective g' :=
    RingHom.lift_injective_of_ker_le_ideal _ _ fun p hp => (hker p).2 hp
  let a' : Fin n → MvPolynomial (Fin n) ℤ ⧸ RingHom.ker φM :=
    fun i => Ideal.Quotient.mk _ (MvPolynomial.X i)
  have hfa : f' ∘ a' = f ∘ a := funext fun i => MvPolynomial.aeval_X (f ∘ a) i
  have hga : g' ∘ a' = g ∘ a := funext fun i => MvPolynomial.aeval_X (g ∘ a) i
  obtain ⟨C, τ, -, hC, hτ⟩ := acfm_common_closure f' g' hf' hg'
  by_cases hdC : d ∈ C
  · let _ := Ring.compatibleRingOfRing C
    let x : Fin n ⊕ Fin 1 → C :=
      Sum.elim (fun i => ⟨f' (a' i), (hτ (a' i)).choose⟩) fun _ => ⟨d, hdC⟩
    have h1 := cpct_qf_iff hχ.isQF (acfmEmbedding C.subtype C.subtype_injective) x
    have h2 := cpct_qf_iff hχ.isQF (acfmEmbedding τ τ.injective) x
    refine ⟨τ ⟨d, hdC⟩, ?_⟩
    have e1 : (acfmEmbedding C.subtype C.subtype_injective) ∘ x =
        Sum.elim (f ∘ a) fun _ => d := by
      funext i
      cases i with
      | inl i => exact congrFun hfa i
      | inr i => rfl
    have e2 : (acfmEmbedding τ τ.injective) ∘ x = Sum.elim (g ∘ a) fun _ => τ ⟨d, hdC⟩ := by
      funext i
      cases i with
      | inl i => exact (hτ (a' i)).choose_spec.trans (congrFun hga i)
      | inr i => rfl
    rw [e1] at h1
    rw [e2] at h2
    exact h2.2 (h1.1 hd)
  · have h1 := acfm_generic hχ.isQF f' g' hg' a' d fun P hP h0 => hdC (hC d ⟨P, hP, h0⟩)
    obtain ⟨e, he⟩ := h1.infinite_compl.nonempty
    rw [hfa, hga] at he
    exact ⟨e, (not_not.1 he).2 hd⟩

/-! ### Consequences -/

/-- A larger theory in the same language eliminates quantifiers too. -/
theorem QelmEliminates.mono {L : Language.{u, v}} {T T' : L.Theory} (h : QelmEliminates T)
    (hT : T ⊆ T') : QelmEliminates T' := fun n φ => by
  obtain ⟨θ, hθ, he⟩ := h n φ
  refine ⟨θ, hθ, Theory.models_formula_iff.2 fun M x => ?_⟩
  have _ : M ⊨ T := M.is_model.mono hT
  exact Formula.realize_iff.2 (qelm_realize_iff he M x)

/-- The axioms of the fields as `∀∃`-sentences. Only the axiom of the inverse is written in
another way: for each `x` there is `y` such that `x ≠ 0` implies `x y = 1`. -/
def acfmFieldSentence : Field.FieldAxiom → Language.ring.Sentence
  | .existsInv => ∀' ∃' (∼(&0 =' 0) ⟹ ((&0 * &1) =' 1))
  | a => a.toSentence

theorem acfm_fieldSentence_forallExists (a : Field.FieldAxiom) :
    CpctIsForallExists (n := 0) (acfmFieldSentence a) := by
  have hq : ∀ {n : ℕ} (s t : Language.ring.Term (Empty ⊕ Fin n)),
      BoundedFormula.IsQF (s =' t) := fun s t => (BoundedFormula.IsAtomic.equal s t).isQF
  cases a with
  | addAssoc => exact .all (.all (.all (.of_isExistential (.of_isQF (hq _ _)))))
  | zeroAdd => exact .all (.of_isExistential (.of_isQF (hq _ _)))
  | negAddCancel => exact .all (.all (.of_isExistential (.of_isQF (hq _ _))))
  | mulAssoc => exact .all (.all (.all (.of_isExistential (.of_isQF (hq _ _)))))
  | mulComm => exact .all (.all (.of_isExistential (.of_isQF (hq _ _))))
  | oneMul => exact .all (.of_isExistential (.of_isQF (hq _ _)))
  | existsInv => exact .all (.of_isExistential (.ex (.of_isQF ((hq _ _).not.imp (hq _ _)))))
  | leftDistrib => exact .all (.all (.all (.of_isExistential (.of_isQF (hq _ _)))))
  | existsPairNE => exact .of_isExistential (.ex (.ex (.of_isQF (hq _ _).not)))

theorem acfm_realize_fieldSentence {M : Type w} [Language.ring.Structure M] [Nonempty M]
    (a : Field.FieldAxiom) : M ⊨ acfmFieldSentence a ↔ M ⊨ a.toSentence := by
  cases a with
  | existsInv =>
    simp only [acfmFieldSentence, Field.FieldAxiom.toSentence, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp]
    have key : ∀ x y : M, BoundedFormula.Realize (&0 =' 0 : Language.ring.BoundedFormula Empty 2)
        default (Fin.snoc (Fin.snoc default x) y) ↔ BoundedFormula.Realize
          (&0 =' 0 : Language.ring.BoundedFormula Empty 1) default (Fin.snoc default x) :=
      fun x y => iff_of_eq (congrArg (fun z => x = z)
        (congrArg (Structure.funMap Ring.zeroFunc) (funext fun i => i.elim0)))
    refine forall_congr' fun x => ⟨fun ⟨y, hy⟩ hx => ⟨y, hy fun h => hx ((key x y).1 h)⟩,
      fun h => ?_⟩
    · by_cases hx : BoundedFormula.Realize (∼(&0 =' 0) : Language.ring.BoundedFormula Empty 1)
          (default : Empty → M) (Fin.snoc default x)
      · obtain ⟨y, hy⟩ := h hx
        exact ⟨y, fun _ => hy⟩
      · exact ⟨x, fun h1 => absurd (fun h2 => h1 ((key x x).2 h2)) hx⟩
  | _ => exact Iff.rfl

/-- The theory of fields is inductive. -/
theorem acfm_field_inductive : CpctIsInductiveTheory Theory.field := by
  refine ⟨Set.range acfmFieldSentence, ?_, fun M _ _ => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact acfm_fieldSentence_forallExists a
  · rw [Theory.model_iff, Theory.field, Theory.model_iff, Set.forall_mem_range,
      Set.forall_mem_range]
    exact forall_congr' acfm_realize_fieldSentence

/-- `ACF` is model complete. -/
theorem acfm_model_complete : QelmIsModelComplete acfmACF := fun M N _ _ _ hM hN i => by
  have _ : Nonempty N := ‹Nonempty M›.map i
  exact (qelm_elementary.{0, 0, 0, 0, 0} acfm_elimination).2 i

/-- `ACF` is a model companion of the theory of fields. -/
theorem acfm_companion : QelmIsModelCompanion Theory.field acfmACF := by
  refine ⟨acfm_model_complete, fun M _ _ hM => ?_, fun M _ _ hM => ?_⟩
  · obtain ⟨_, _, rfl⟩ := acfm_field_of_model hM
    let _ := Ring.compatibleRingOfRing (AlgebraicClosure M)
    exact ⟨AlgebraicClosure M, inferInstance, acfm_model_iff.2 inferInstance,
      ⟨acfmEmbedding (algebraMap M (AlgebraicClosure M)) (algebraMap M _).injective⟩⟩
  · exact ⟨M, inferInstance, hM.mono Set.subset_union_left, ⟨Embedding.refl _ M⟩⟩

/-- **Corollary (Completeness and model completeness).**

1. For `p = 0` and for each prime `p`, the theory `ACF_p` eliminates quantifiers and is complete.
2. The theory `ACF` is model complete. If `K ⊆ L` are algebraically closed fields, then `K ≼ L`.
3. `ACF` is a model companion of the theory of fields. A field is existentially closed for the
   theory of fields if and only if it is algebraically closed.

In Lean: `ACF_p` is Mathlib's `Theory.ACF p`. In part 2 the inclusion `K ⊆ L` is a ring
homomorphism `i`, and `K ≼ L` says that `i` is an elementary embedding. In the last sentence of
part 3 the field belongs to the universe of the language, as in the definition of the existentially
closed structures. -/
@[book "cor:acfm-complete"]
theorem acfm_complete :
    (∀ p : ℕ, p.Prime ∨ p = 0 → QelmEliminates (Theory.ACF p) ∧ (Theory.ACF p).IsComplete) ∧
    (QelmIsModelComplete acfmACF ∧
      ∀ (K : Type w) (L : Type w') [Field K] [Field L] [Ring.CompatibleRing K]
        [Ring.CompatibleRing L] [IsAlgClosed K] [IsAlgClosed L] (i : K →+* L),
        ∃ e : K ↪ₑ[Language.ring] L, ⇑e = i) ∧
    (QelmIsModelCompanion Theory.field acfmACF ∧
      ∀ (K : Type) [Field K] [Ring.CompatibleRing K],
        QelmIsExistentiallyClosed Theory.field K ↔ IsAlgClosed K) := by
  refine ⟨fun p hp => ⟨acfm_elimination.mono (acfm_ACF_subset p), Field.ACF_isComplete hp⟩,
    ⟨acfm_model_complete, fun K L _ _ _ _ _ _ i => ?_⟩, acfm_companion, fun K _ _ => ?_⟩
  · have _ : K ⊨ acfmACF := acfm_model_iff.2 inferInstance
    have _ : L ⊨ acfmACF := acfm_model_iff.2 inferInstance
    exact (qelm_elementary.{0, 0, w, w', 0} acfm_elimination).2 (acfmEmbedding i i.injective)
  · exact ((qelm_companion.{0, 0, 0} Theory.field).2.1 acfm_field_inductive _ acfm_companion
      K).symm.trans acfm_model_iff

end Math3.F8
