/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Math3.F8.Ch01Codes
import Math3.F8.Ch05Elimination

/-!
# F8 Chapter 5: codes for finite sets of points

This module contains the codes for finite sets of points of `Kⁿ`, for a field `K`, from Chapter 5
of the volume F8. The code of a set `F` with `k` elements is the tuple of the coefficients of the
polynomial `∏ (t - a · u)`, where `a` runs over `F` and `a · u = a₁ u₁ + … + aₙ uₙ`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language MvPolynomial

universe u v w w'

section Polynomials

/-- The monomials of degree `k` in `t, u₁, …, uₙ` other than `t ^ k`. The variable `t` has the index
`none`. -/
noncomputable def acfmMonomials (n k : ℕ) : Finset (Option (Fin n) →₀ ℕ) :=
  (Finset.univ.finsuppAntidiag k).erase (Finsupp.single none k)

theorem acfm_mem_monomials {n k : ℕ} {m : Option (Fin n) →₀ ℕ} :
    m ∈ acfmMonomials n k ↔ m ≠ Finsupp.single none k ∧ m.degree = k := by
  rw [acfmMonomials, Finset.mem_erase, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  exact and_congr Iff.rfl (and_iff_left (Finset.subset_univ _))

/-- The length of the code of a set of `k` points of `Kⁿ`. -/
noncomputable def acfmCodeSize (n k : ℕ) : ℕ :=
  (acfmMonomials n k).card

/-- The list of the monomials. -/
noncomputable def acfmMonomial (n k : ℕ) (i : Fin (acfmCodeSize n k)) : Option (Fin n) →₀ ℕ :=
  (acfmMonomials n k).equivFin.symm i

theorem acfm_monomial_mem {n k : ℕ} (i : Fin (acfmCodeSize n k)) :
    acfmMonomial n k i ≠ Finsupp.single none k ∧ (acfmMonomial n k i).degree = k :=
  acfm_mem_monomials.1 ((acfmMonomials n k).equivFin.symm i).2

theorem acfm_monomial_injective (n k : ℕ) : Function.Injective (acfmMonomial n k) :=
  Subtype.val_injective.comp (acfmMonomials n k).equivFin.symm.injective

theorem acfm_monomial_surj {n k : ℕ} {m : Option (Fin n) →₀ ℕ} (h : m ≠ Finsupp.single none k)
    (h' : m.degree = k) : ∃ i, acfmMonomial n k i = m :=
  ⟨(acfmMonomials n k).equivFin ⟨m, acfm_mem_monomials.2 ⟨h, h'⟩⟩,
    congrArg Subtype.val ((acfmMonomials n k).equivFin.symm_apply_apply _)⟩

theorem acfm_monomial_none_lt {n k : ℕ} (i : Fin (acfmCodeSize n k)) :
    acfmMonomial n k i none < k := by
  obtain ⟨h1, h2⟩ := acfm_monomial_mem i
  rw [Finsupp.degree_eq_sum, Fintype.sum_option] at h2
  by_contra h
  have h3 : ∑ j, acfmMonomial n k i (some j) = 0 := by omega
  refine h1 (Finsupp.ext fun o => ?_)
  rcases o with _ | j
  · rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne (Option.some_ne_none j)]
    exact Finset.sum_eq_zero_iff.1 h3 j (Finset.mem_univ j)

variable {R : Type w} [CommRing R] {n : ℕ}

/-- The polynomial `x · u = x₁ u₁ + … + xₙ uₙ`. -/
noncomputable def acfmDot (x : Fin n → R) : MvPolynomial (Fin n) R :=
  ∑ i, C (x i) * X i

/-- The polynomial `W_w` in `t` and `u`: the sum of `t ^ k` and of the monomials of the list with
the coefficients `w`. -/
noncomputable def acfmForm (n k : ℕ) (w : Fin (acfmCodeSize n k) → R) :
    MvPolynomial (Option (Fin n)) R :=
  X none ^ k + ∑ i, monomial (acfmMonomial n k i) (w i)

/-- The polynomial `P(x · u, u)`, for a polynomial `P` in `t` and `u`. -/
noncomputable def acfmPut (x : Fin n → R) (P : MvPolynomial (Option (Fin n)) R) :
    MvPolynomial (Fin n) R :=
  aeval (fun o => o.elim (acfmDot x) X) P

/-- The polynomial `G_F = ∏ (t - a · u)`, where `a` runs over the finite set `F`. -/
noncomputable def acfmProduct (F : Finset (Fin n → R)) : MvPolynomial (Option (Fin n)) R :=
  ∏ a ∈ F, (X none - ∑ i, C (a i) * X (some i))

/-- The code `d_F` of a finite set `F` of points: the coefficients of `G_F` at the monomials of the
list. -/
noncomputable def acfmCode (F : Finset (Fin n → R)) : Fin (acfmCodeSize n F.card) → R :=
  fun i => (acfmProduct F).coeff (acfmMonomial n F.card i)

theorem acfm_put_form (k : ℕ) (x : Fin n → R) (w : Fin (acfmCodeSize n k) → R) :
    acfmPut x (acfmForm n k w) = acfmDot x ^ k + ∑ i, C (w i) *
      (acfmMonomial n k i).prod fun o e => (o.elim (acfmDot x) X : MvPolynomial (Fin n) R) ^ e := by
  rw [acfmPut, acfmForm, map_add, map_pow, aeval_X, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [aeval_monomial]
  rfl

theorem acfm_map_dot {S : Type w'} [CommRing S] (f : R →+* S) (x : Fin n → R) :
    map f (acfmDot x) = acfmDot (f ∘ x) := by
  simp [acfmDot]

theorem acfm_map_put {S : Type w'} [CommRing S] (f : R →+* S) (k : ℕ) (x : Fin n → R)
    (w : Fin (acfmCodeSize n k) → R) :
    map f (acfmPut x (acfmForm n k w)) = acfmPut (f ∘ x) (acfmForm n k (f ∘ w)) := by
  have h : ∀ o : Option (Fin n), map f (o.elim (acfmDot x) X : MvPolynomial (Fin n) R) =
      o.elim (acfmDot (f ∘ x)) X := fun o => by
    cases o
    · exact acfm_map_dot f x
    · exact map_X f _
  rw [acfm_put_form, acfm_put_form, map_add, map_pow, acfm_map_dot, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_mul, map_C, map_finsuppProd]
  refine congrArg _ (Finsupp.prod_congr fun o _ => ?_)
  rw [map_pow, h]

/-- The polynomial `W_w(x · u, u)` for variables `x` and `w`. Its coefficients are polynomials in
`x` and `w` with integer coefficients. -/
noncomputable def acfmUniversal (n k : ℕ) :
    MvPolynomial (Fin n) (MvPolynomial (Fin n ⊕ Fin (acfmCodeSize n k)) ℤ) :=
  acfmPut (fun i => X (Sum.inl i)) (acfmForm n k fun i => X (Sum.inr i))

/-- The formula `ψ(x, w)` that says that `W_w(x · u, u) = 0` as a polynomial in `u`. -/
noncomputable def acfmPsi (n k : ℕ) : Language.ring.Formula (Fin n ⊕ Fin (acfmCodeSize n k)) :=
  Formula.iInf fun e : (acfmUniversal n k).support => acfmZero ((acfmUniversal n k).coeff e)

theorem acfm_realize_psi [Ring.CompatibleRing R] {k : ℕ} (x : Fin n → R)
    (w : Fin (acfmCodeSize n k) → R) :
    (acfmPsi n k).Realize (Sum.elim x w) ↔ acfmPut x (acfmForm n k w) = 0 := by
  let f : MvPolynomial (Fin n ⊕ Fin (acfmCodeSize n k)) ℤ →+* R :=
    (aeval (Sum.elim x w) : MvPolynomial (Fin n ⊕ Fin (acfmCodeSize n k)) ℤ →ₐ[ℤ] R).toRingHom
  have h : map f (acfmUniversal n k) = acfmPut x (acfmForm n k w) := by
    rw [acfmUniversal, acfm_map_put]
    exact congrArg₂ (fun a b => acfmPut a (acfmForm n k b))
      (funext fun i => aeval_X (Sum.elim x w) (Sum.inl i))
      (funext fun i => aeval_X (Sum.elim x w) (Sum.inr i))
  rw [← h, acfmPsi, Formula.realize_iInf]
  constructor
  · intro h1
    ext e
    rw [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases he : e ∈ (acfmUniversal n k).support
    · exact (acfm_realize_zero _ _).1 (h1 ⟨e, he⟩)
    · rw [notMem_support_iff.1 he, map_zero]
  · intro h1 e
    refine (acfm_realize_zero _ _).2 ?_
    have h2 := congrArg (fun P => P.coeff (e : Fin n →₀ ℕ)) h1
    rwa [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h2

/-! ### Polynomials in `t` over the ring of polynomials in `u` -/

/-- A polynomial in `t` and `u` as a polynomial in `t`. -/
noncomputable def acfmLeft (P : MvPolynomial (Option (Fin n)) R) :
    Polynomial (MvPolynomial (Fin n) R) :=
  optionEquivLeft R (Fin n) P

theorem acfm_put_eval (x : Fin n → R) (P : MvPolynomial (Option (Fin n)) R) :
    acfmPut x P = (acfmLeft P).eval (acfmDot x) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [acfmPut, acfmLeft, optionEquivLeft_C, Polynomial.eval_C, aeval_C]
    rfl
  | add P Q hP hQ =>
    rw [acfmPut, acfmLeft] at hP hQ ⊢
    rw [map_add, map_add, Polynomial.eval_add, hP, hQ]
  | mul_X P o hP =>
    rw [acfmPut, acfmLeft] at hP ⊢
    rw [map_mul, map_mul, Polynomial.eval_mul, hP, aeval_X]
    rcases o with _ | i
    · rw [optionEquivLeft_X_none, Polynomial.eval_X]
      rfl
    · rw [optionEquivLeft_X_some, Polynomial.eval_C]
      rfl

theorem acfm_left_product (F : Finset (Fin n → R)) :
    acfmLeft (acfmProduct F) = ∏ a ∈ F, (Polynomial.X - Polynomial.C (acfmDot a)) := by
  rw [acfmLeft, acfmProduct, map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [map_sub, optionEquivLeft_X_none, map_sum, acfmDot, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_mul, optionEquivLeft_C, optionEquivLeft_X_some, map_mul]

theorem acfm_left_form [Nontrivial R] (k : ℕ) (w : Fin (acfmCodeSize n k) → R) :
    (acfmLeft (acfmForm n k w)).Monic ∧ (acfmLeft (acfmForm n k w)).natDegree = k := by
  have h1 : (∑ i, acfmLeft (monomial (acfmMonomial n k i) (w i))).degree < k := by
    refine Polynomial.mem_degreeLT.1 (Submodule.sum_mem _ fun i _ => Polynomial.mem_degreeLT.2 ?_)
    rw [acfmLeft, optionEquivLeft_monomial]
    exact (Polynomial.degree_monomial_le _ _).trans_lt (Nat.cast_lt.2 (acfm_monomial_none_lt i))
  have h2 : acfmLeft (acfmForm n k w) =
      Polynomial.X ^ k + ∑ i, acfmLeft (monomial (acfmMonomial n k i) (w i)) := by
    rw [acfmLeft, acfmForm, map_add, map_pow, optionEquivLeft_X_none, map_sum]
    rfl
  rw [h2]
  refine ⟨Polynomial.monic_X_pow_add h1, Polynomial.natDegree_eq_of_degree_eq_some ?_⟩
  rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.degree_X_pow]

theorem acfm_coeff_form (k : ℕ) (w : Fin (acfmCodeSize n k) → R) (i : Fin (acfmCodeSize n k)) :
    (acfmForm n k w).coeff (acfmMonomial n k i) = w i := by
  classical
  rw [acfmForm, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow,
    ite_eq_right (acfm_monomial_mem i).1.symm, zero_add, coeff_sum, Finset.sum_eq_single i]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro j _ hj
    rw [coeff_monomial, ite_eq_right fun h => hj (acfm_monomial_injective n k h)]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem acfm_natDegree_prod [Nontrivial R] (F : Finset (Fin n → R)) :
    (∏ a ∈ F, (Polynomial.X - Polynomial.C (acfmDot a))).natDegree = F.card := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

/-- The polynomial with the coefficients `d_F` is `G_F`. -/
theorem acfm_form_code [Nontrivial R] (F : Finset (Fin n → R)) :
    acfmForm n F.card (acfmCode F) = acfmProduct F := by
  classical
  have hhom : (acfmProduct F).IsHomogeneous F.card := by
    have h := IsHomogeneous.prod F (fun a : Fin n → R =>
      (X none - ∑ i, C (a i) * X (some i) : MvPolynomial (Option (Fin n)) R)) (fun _ => 1)
      fun a _ => (isHomogeneous_X _ _).sub (IsHomogeneous.sum _ _ _ fun i _ =>
        isHomogeneous_C_mul_X _ _)
    rwa [Finset.sum_const, smul_eq_mul, mul_one] at h
  ext m
  by_cases h1 : m = Finsupp.single none F.card
  · have h2 : (acfmProduct F).coeff m = 1 := by
      have h3 : (Finsupp.single none F.card : Option (Fin n) →₀ ℕ).some = 0 :=
        Finsupp.ext fun i => Finsupp.single_eq_of_ne (Option.some_ne_none i)
      have h4 : (acfmLeft (acfmProduct F)).coeff F.card = 1 := by
        rw [acfm_left_product]
        have h5 := Polynomial.monic_prod_X_sub_C (fun a : Fin n → R => acfmDot a) F
        have h6 := acfm_natDegree_prod F
        rw [Polynomial.Monic, Polynomial.leadingCoeff, h6] at h5
        exact h5
      rw [h1, ← optionEquivLeft_coeff_some_coeff_none, h3, Finsupp.single_eq_same]
      refine (congrArg (fun P => P.coeff 0) h4).trans ?_
      exact AddMonoidAlgebra.coeff_one_zero
    rw [h2, h1, acfmForm, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow,
      ite_eq_left rfl, coeff_sum, Finset.sum_eq_zero, add_zero]
    intro i _
    rw [coeff_monomial, ite_eq_right (acfm_monomial_mem i).1]
  · by_cases h2 : m.degree = F.card
    · obtain ⟨i, rfl⟩ := acfm_monomial_surj h1 h2
      exact acfm_coeff_form _ _ i
    · rw [hhom.coeff_eq_zero h2, acfmForm, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        coeff_X_pow, ite_eq_right (Ne.symm h1), zero_add, coeff_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      refine (coeff_monomial _ _ _).trans (ite_eq_right fun h => h2 ?_)
      rw [← h]
      exact (acfm_monomial_mem i).2

theorem acfm_dot_injective :
    Function.Injective (acfmDot : (Fin n → R) → MvPolynomial (Fin n) R) := by
  classical
  have h : ∀ (x : Fin n → R) (j : Fin n), (acfmDot x).coeff (Finsupp.single j 1) = x j :=
    fun x j => by
      rw [acfmDot, coeff_sum, Finset.sum_eq_single j]
      · rw [coeff_C_mul, coeff_X_same, mul_one]
      · intro i _ hi
        rw [coeff_C_mul, coeff_X, ite_eq_right, mul_zero]
        exact fun h => hi (Finsupp.single_left_injective one_ne_zero h)
      · exact fun h => absurd (Finset.mem_univ j) h
  exact fun x y hxy => funext fun j => by rw [← h x j, hxy, h y j]

end Polynomials

section FiniteSets

variable {K : Type w} [Field K] {n : ℕ}

theorem acfm_root_iff {k : ℕ} (x : Fin n → K) (w : Fin (acfmCodeSize n k) → K) :
    acfmPut x (acfmForm n k w) = 0 ↔ acfmDot x ∈ (acfmLeft (acfmForm n k w)).roots := by
  rw [Polynomial.mem_roots (acfm_left_form k w).1.ne_zero, acfm_put_eval]
  exact Iff.rfl

theorem acfm_solutions_card {k : ℕ} (w : Fin (acfmCodeSize n k) → K) :
    {x : Fin n → K | acfmPut x (acfmForm n k w) = 0}.Finite ∧
      {x : Fin n → K | acfmPut x (acfmForm n k w) = 0}.ncard ≤ k := by
  classical
  have h1 : acfmDot '' {x : Fin n → K | acfmPut x (acfmForm n k w) = 0} ⊆
      ((acfmLeft (acfmForm n k w)).roots.toFinset : Set (MvPolynomial (Fin n) K)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((acfm_root_iff x w).1 hx))
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset h1)
    acfm_dot_injective.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective _ acfm_dot_injective]
  refine (Set.ncard_le_ncard h1 (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
  exact (acfm_left_form k w).2.le

theorem acfm_put_code (F : Finset (Fin n → K)) (x : Fin n → K) :
    acfmPut x (acfmForm n F.card (acfmCode F)) = 0 ↔ x ∈ F := by
  rw [acfm_form_code, acfm_put_eval, acfm_left_product, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h
    rwa [acfm_dot_injective h]
  · intro hx
    refine ⟨x, hx, ?_⟩
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

theorem acfm_code_unique (F : Finset (Fin n → K)) (w : Fin (acfmCodeSize n F.card) → K)
    (h : ∀ x ∈ F, acfmPut x (acfmForm n F.card w) = 0) : w = acfmCode F := by
  classical
  obtain ⟨h1, h2⟩ := acfm_left_form F.card w
  have h3 : ∏ a ∈ F, (Polynomial.X - Polynomial.C (acfmDot a)) ∣
      acfmLeft (acfmForm n F.card w) := by
    have h4 : F.val.map acfmDot ≤ (acfmLeft (acfmForm n F.card w)).roots := by
      refine (Multiset.le_iff_subset (F.nodup.map acfm_dot_injective)).2 fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      exact (acfm_root_iff x w).1 (h x hx)
    have h5 := (Multiset.prod_X_sub_C_dvd_iff_le_roots h1.ne_zero _).2 h4
    rwa [Multiset.map_map] at h5
  have h4 := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (Polynomial.monic_prod_X_sub_C (fun a : Fin n → K => acfmDot a) F) h1 h3
    (by rw [acfm_natDegree_prod, h2])
  rw [← acfm_left_product, ← acfm_form_code] at h4
  have h5 := (optionEquivLeft K (Fin n)).injective h4
  funext i
  rw [← acfm_coeff_form F.card w i, h5, acfm_coeff_form]

end FiniteSets

/-! ### Lists of points -/

section Lists

variable {n k : ℕ}

/-- The point number `i` in a list of `k` points, when the list is one tuple of length `kn`. -/
def acfmPoint {M : Type w} (a : Fin (k * n) → M) (i : Fin k) : Fin n → M :=
  fun j => a (finProdFinEquiv (i, j))

/-- Two lists of `k` points are related if they have the same set of entries and both have `k`
different entries, or if neither has `k` different entries. -/
def acfmListRel {M : Type w} (a b : Fin (k * n) → M) : Prop :=
  (Function.Injective (acfmPoint a) ∧ Function.Injective (acfmPoint b) ∧
      Set.range (acfmPoint a) = Set.range (acfmPoint b)) ∨
    (¬Function.Injective (acfmPoint a) ∧ ¬Function.Injective (acfmPoint b))

theorem acfm_listRel_equiv (M : Type w) :
    Equivalence (acfmListRel : (Fin (k * n) → M) → (Fin (k * n) → M) → Prop) where
  refl a := (em (Function.Injective (acfmPoint a))).imp (fun h => ⟨h, h, rfl⟩) fun h => ⟨h, h⟩
  symm h := h.imp (fun h => ⟨h.2.1, h.1, h.2.2.symm⟩) fun h => ⟨h.2, h.1⟩
  trans h h' := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h4, h5, h6⟩ | ⟨h4, h5⟩
    · exact Or.inl ⟨h1, h5, h3.trans h6⟩
    · exact absurd h2 h4
    · exact absurd h4 h2
    · exact Or.inr ⟨h1, h5⟩

variable {L : Language.{u, v}} {β : Type w'}

/-- The formula that says that two points are equal. -/
noncomputable def acfmSamePoint (p q : Fin n → β) : L.Formula β :=
  Formula.iInf fun j => Term.equal (Term.var (p j)) (Term.var (q j))

theorem acfm_realize_samePoint {M : Type w} [L.Structure M] (p q : Fin n → β) (x : β → M) :
    (acfmSamePoint p q : L.Formula β).Realize x ↔ x ∘ p = x ∘ q :=
  Formula.realize_iInf.trans ((forall_congr' fun _ => Formula.realize_equal).trans
    funext_iff.symm)

/-- The formula that says that the points of a list are different. -/
noncomputable def acfmDifferent (p : Fin k → Fin n → β) : L.Formula β :=
  Formula.iInf fun s : {s : Fin k × Fin k // s.1 ≠ s.2} =>
    (acfmSamePoint (p s.1.1) (p s.1.2) : L.Formula β).not

theorem acfm_realize_different {M : Type w} [L.Structure M] (p : Fin k → Fin n → β) (x : β → M) :
    (acfmDifferent p : L.Formula β).Realize x ↔ Function.Injective fun i => x ∘ p i := by
  rw [acfmDifferent, Formula.realize_iInf]
  constructor
  · intro h i j hij
    by_contra h1
    exact Formula.realize_not.1 (h ⟨(i, j), h1⟩) ((acfm_realize_samePoint _ _ x).2 hij)
  · exact fun h s => Formula.realize_not.2 fun h1 =>
      s.2 (h ((acfm_realize_samePoint _ _ x).1 h1))

/-- The formula that says that each point of the first list is in the second list. -/
noncomputable def acfmContained (p q : Fin k → Fin n → β) : L.Formula β :=
  Formula.iInf fun i => Formula.iSup fun j => acfmSamePoint (p i) (q j)

theorem acfm_realize_contained {M : Type w} [L.Structure M] (p q : Fin k → Fin n → β)
    (x : β → M) : (acfmContained p q : L.Formula β).Realize x ↔
      Set.range (fun i => x ∘ p i) ⊆ Set.range fun i => x ∘ q i := by
  rw [acfmContained, Formula.realize_iInf, Set.range_subset_iff]
  refine forall_congr' fun i => Formula.realize_iSup.trans (exists_congr fun j => ?_)
  exact (acfm_realize_samePoint _ _ x).trans eq_comm

/-- The formula for the relation between two lists of points. -/
noncomputable def acfmListFormula (L : Language.{u, v}) (n k : ℕ) :
    L.Formula (Fin (k * n) ⊕ Fin (k * n)) :=
  (acfmDifferent (acfmPoint Sum.inl) ⊓ (acfmDifferent (acfmPoint Sum.inr) ⊓
      (acfmContained (acfmPoint Sum.inl) (acfmPoint Sum.inr) ⊓
        acfmContained (acfmPoint Sum.inr) (acfmPoint Sum.inl)))) ⊔
    ((acfmDifferent (acfmPoint Sum.inl)).not ⊓ (acfmDifferent (acfmPoint Sum.inr)).not)

theorem acfm_realize_listFormula {M : Type w} [L.Structure M] (a b : Fin (k * n) → M) :
    (acfmListFormula L n k).Realize (Sum.elim a b) ↔ acfmListRel a b := by
  rw [acfmListFormula, Formula.realize_sup, Formula.realize_inf, Formula.realize_inf,
    Formula.realize_inf, Formula.realize_inf, Formula.realize_not, Formula.realize_not,
    acfm_realize_different, acfm_realize_different, acfm_realize_contained,
    acfm_realize_contained, ← Set.Subset.antisymm_iff]
  exact Iff.rfl

/-- The relation `E` between lists of `k` points of `Kⁿ`, as a relation without parameters. -/
noncomputable def acfmListEq (T : L.Theory) (hk : 0 < k) (hn : 0 < n) : MstrEq T where
  n := k * n
  pos := Nat.mul_pos hk hn
  ε := acfmListFormula L n k
  equivalence := fun M => by
    have h : (fun x y : Fin (k * n) → M => (acfmListFormula L n k).Realize (Sum.elim x y)) =
        acfmListRel := funext fun x => funext fun y => propext (acfm_realize_listFormula x y)
    rw [h]
    exact acfm_listRel_equiv M

end Lists

/-- **Lemma (Codes for finite sets).** Let `K` be a field, and let `F ⊆ Kⁿ` have `k` elements. Let
`d_F` be the tuple of the coefficients of `∏ (t - a · u)`, where `a` runs over `F`, and let
`ψ(x, w)` say that `W_w(x · u, u) = 0`, where `W_w` is the polynomial with the coefficients `w`.

1. For each `w` the set `ψ(K, w)` has at most `k` elements.
2. `ψ(K, d_F) = F`, and `d_F` is the only `w` with `ψ(K, w) ⊇ F`.
3. Let `E` relate two `k`-tuples of points of `Kⁿ` if they have the same set of entries and both
   have `k` different entries, or if neither has `k` different entries. Then `d_F` is a code of the
   class of each list of the points of `F`.

In Lean: the formula `ψ` is `acfmPsi n k`, the tuple `d_F` is `acfmCode F`, and the first line says
what `ψ` means. In part 3 a list of `k` points is one tuple of length `kn`, and `T` is any theory
that has `K` as a model, such as the theory of `K`. The book has only relations on tuples that are
not empty, so `k ≥ 1` and `n ≥ 1` there. -/
@[book "lem:acfm-finite-sets"]
theorem acfm_finite_sets {K : Type w} [Field K] [Ring.CompatibleRing K] {n : ℕ}
    (F : Finset (Fin n → K)) :
    (∀ (x : Fin n → K) (w : Fin (acfmCodeSize n F.card) → K),
      (acfmPsi n F.card).Realize (Sum.elim x w) ↔ acfmPut x (acfmForm n F.card w) = 0) ∧
    (∀ w : Fin (acfmCodeSize n F.card) → K,
      {x : Fin n → K | (acfmPsi n F.card).Realize (Sum.elim x w)}.Finite ∧
        {x : Fin n → K | (acfmPsi n F.card).Realize (Sum.elim x w)}.ncard ≤ F.card) ∧
    ({x : Fin n → K | (acfmPsi n F.card).Realize (Sum.elim x (acfmCode F))} = F ∧
      ∀ w : Fin (acfmCodeSize n F.card) → K,
        (F : Set (Fin n → K)) ⊆ {x | (acfmPsi n F.card).Realize (Sum.elim x w)} →
          w = acfmCode F) ∧
    ∀ (T : Language.ring.Theory) [K ⊨ T] (hk : 0 < F.card) (hn : 0 < n),
      (∀ a b, (acfmListEq T hk hn).Rel K a b ↔ acfmListRel (k := F.card) (n := n) a b) ∧
      ∀ a : Fin (F.card * n) → K, Set.range (acfmPoint a) = F →
        MstrIsCode (mstrCls (acfmListEq T hk hn) a) (acfmCode F) := by
  have h2 : {x : Fin n → K | (acfmPsi n F.card).Realize (Sum.elim x (acfmCode F))} = F :=
    Set.ext fun x => (acfm_realize_psi x _).trans (acfm_put_code F x)
  have h3 : ∀ w : Fin (acfmCodeSize n F.card) → K,
      (F : Set (Fin n → K)) ⊆ {x | (acfmPsi n F.card).Realize (Sum.elim x w)} → w = acfmCode F :=
    fun w h => acfm_code_unique F w fun x hx => (acfm_realize_psi x w).1 (h hx)
  refine ⟨fun x w => acfm_realize_psi x w, fun w => ?_, ⟨h2, h3⟩, fun T _ hk hn =>
    ⟨acfm_realize_listFormula, fun a ha => ?_⟩⟩
  · have h : {x : Fin n → K | (acfmPsi n F.card).Realize (Sum.elim x w)} =
        {x : Fin n → K | acfmPut x (acfmForm n F.card w) = 0} :=
      Set.ext fun x => acfm_realize_psi x w
    rw [h]
    exact acfm_solutions_card w
  have hinj : ∀ b : Fin (F.card * n) → K, (∀ i, acfmPoint b i ∈ F) →
      (Function.Injective (acfmPoint b) ↔ Set.range (acfmPoint b) = F) := fun b hb => by
    classical
    have h4 : Finset.univ.image (acfmPoint b) ⊆ F := Finset.image_subset_iff.2 fun i _ => hb i
    have h5 : Set.range (acfmPoint b) = F ↔ Finset.univ.image (acfmPoint b) = F := by
      rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [h5]
    constructor
    · intro h6
      refine Finset.eq_of_subset_of_card_le h4 ?_
      rw [Finset.card_image_of_injective _ h6, Finset.card_univ, Fintype.card_fin]
    · intro h6
      have h7 : (Finset.univ.image (acfmPoint b)).card =
          (Finset.univ : Finset (Fin F.card)).card := by
        rw [h6, Finset.card_univ, Fintype.card_fin]
      exact fun i j hij => Finset.card_image_iff.1 h7 (Finset.mem_coe.2 (Finset.mem_univ i))
        (Finset.mem_coe.2 (Finset.mem_univ j)) hij
  have ha' : ∀ i, acfmPoint a i ∈ F := fun i =>
    Finset.mem_coe.1 (ha ▸ Set.mem_range_self i)
  have hai := (hinj a ha').2 ha
  let v : Fin F.card → Fin n ⊕ Fin (acfmCodeSize n F.card) →
      Fin (F.card * n) ⊕ Fin (acfmCodeSize n F.card) := fun i =>
    Sum.map (fun j => finProdFinEquiv (i, j)) id
  let ψ : Language.ring.Formula (Fin (F.card * n) ⊕ Fin (acfmCodeSize n F.card)) :=
    (Formula.iInf fun i : Fin F.card => (acfmPsi n F.card).relabel (v i)) ⊓
      acfmDifferent (acfmPoint Sum.inl)
  have hψ : ∀ (x : Fin (F.card * n) → K) (z : Fin (acfmCodeSize n F.card) → K),
      ψ.Realize (Sum.elim x z) ↔ (∀ i, (acfmPsi n F.card).Realize (Sum.elim (acfmPoint x i) z)) ∧
        Function.Injective (acfmPoint x) := fun x z => by
    rw [Formula.realize_inf, Formula.realize_iInf, acfm_realize_different]
    refine and_congr (forall_congr' fun i => mstr_relabel_iff ?_) Iff.rfl
    rintro (j | j) <;> rfl
  have hE : ∀ x, (acfmListEq T hk hn).Rel K a x ↔
      Function.Injective (acfmPoint x) ∧ Set.range (acfmPoint x) = F := fun x => by
    refine (acfm_realize_listFormula a x).trans ⟨?_, fun h => Or.inl ⟨hai, h.1, ha.trans h.2.symm⟩⟩
    rintro (⟨-, h4, h5⟩ | ⟨h4, -⟩)
    · exact ⟨h4, h5.symm.trans ha⟩
    · exact absurd hai h4
  refine (mstr_codes (acfmListEq T hk hn) a (acfmCode F)).2 ⟨ψ, fun z => ⟨fun h => ?_, ?_⟩⟩
  · refine h3 z fun x hx => ?_
    have h4 : ψ.Realize (Sum.elim a z) := (Set.ext_iff.1 h a).2 ((hE a).2 ⟨hai, ha⟩)
    obtain ⟨i, rfl⟩ : x ∈ Set.range (acfmPoint a) := by rwa [ha]
    exact ((hψ a z).1 h4).1 i
  · rintro rfl
    refine Set.ext fun x => (hψ x _).trans (Iff.trans ?_ (hE x).symm)
    have h4 : (∀ i, (acfmPsi n F.card).Realize (Sum.elim (acfmPoint x i) (acfmCode F))) ↔
        ∀ i, acfmPoint x i ∈ F := forall_congr' fun i => Set.ext_iff.1 h2 (acfmPoint x i)
    rw [h4]
    constructor
    · exact fun h => ⟨h.2, (hinj x h.1).1 h.2⟩
    · exact fun h => ⟨fun i => Finset.mem_coe.1 (h.2 ▸ Set.mem_range_self i), h.1⟩

end Math3.F8
