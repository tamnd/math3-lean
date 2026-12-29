/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.ModelTheory.Algebra.Field.Basic
import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
import Math3.F8.Ch03Pseudofinite

/-!
# F8 Chapter 3: the extensions of a pseudofinite field

This module ties the last proposition of Section 3.7 of the volume F8. A pseudofinite field is
perfect, it has an extension of each degree `n ≥ 1`, and two extensions of the same degree are
isomorphic over the field.

The proof follows the book. For each `n` there are sentences that say that a monic irreducible
polynomial of degree `n` exists, and that each of two such polynomials has a root in the field that
the other one defines. A third sentence says that each element is a `p`-th power if `p = 0`. These
sentences are true in all finite fields.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Math3.F2 Polynomial

universe u w w' w''

/-! ### Monic polynomials and their tuples of coefficients -/

section Polynomials

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] {n : ℕ}

/-- The polynomial `t₀ + t₁ x + ... + tₙ₋₁ xⁿ⁻¹` of a tuple `t`. -/
noncomputable def ulprLow (t : Fin n → R) : R[X] :=
  ∑ i, C (t i) * X ^ (i : ℕ)

/-- The monic polynomial `xⁿ + uₙ₋₁ xⁿ⁻¹ + ... + u₀` of a tuple `u`. -/
noncomputable def ulprPoly (u : Fin n → R) : R[X] :=
  X ^ n + ulprLow u

theorem ulpr_low_map (t : Fin n → R) (f : R →+* S) :
    (ulprLow t).map f = ulprLow fun i => f (t i) := by
  simp [ulprLow, Polynomial.map_sum]

theorem ulpr_poly_map (t : Fin n → R) (f : R →+* S) :
    (ulprPoly t).map f = ulprPoly fun i => f (t i) := by
  simp [ulprPoly, ulpr_low_map]

theorem ulpr_poly_monic (t : Fin n → R) : (ulprPoly t).Monic :=
  monic_X_pow_add (degree_sum_fin_lt t)

theorem ulpr_poly_natDegree [Nontrivial R] (t : Fin n → R) : (ulprPoly t).natDegree = n := by
  refine natDegree_eq_of_degree_eq_some ?_
  refine (degree_add_eq_left_of_degree_lt ?_).trans (degree_X_pow n)
  rw [degree_X_pow]
  exact degree_sum_fin_lt t

theorem ulpr_exists_poly {p : R[X]} (hp : p.Monic) (hn : p.natDegree = n) :
    ∃ u : Fin n → R, ulprPoly u = p := by
  subst hn
  refine ⟨fun i => p.coeff i, ?_⟩
  conv_rhs => rw [hp.as_sum]
  rw [ulprPoly, ulprLow, Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) p.natDegree]

theorem ulpr_exists_low {p : R[X]} (hp : p.degree < n) : ∃ t : Fin n → R, ulprLow t = p := by
  by_cases h0 : p = 0
  · exact ⟨fun _ => 0, by simp [ulprLow, h0]⟩
  · refine ⟨fun i => p.coeff i, ?_⟩
    rw [ulprLow, Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) n]
    exact (p.as_sum_range_C_mul_X_pow' ((natDegree_lt_iff_degree_lt h0).2 hp)).symm

end Polynomials

/-! ### Polynomials in formulas -/

section Formulas

variable {α : Type} {K : Type w} [Field K] [Ring.CompatibleRing K]

/-- The formula `r = 0` for a polynomial `r` with integer coefficients in the variables `α`. -/
noncomputable def ulprZero (r : FreeCommRing α) : Language.ring.Formula α :=
  (Ring.termOfFreeCommRing r).equal (Ring.termOfFreeCommRing 0)

theorem ulpr_realize_zero (r : FreeCommRing α) (z : α → K) :
    (ulprZero r).Realize z ↔ FreeCommRing.lift z r = 0 := by
  rw [ulprZero, Formula.realize_equal, Ring.realize_termOfFreeCommRing,
    Ring.realize_termOfFreeCommRing, map_zero]

/-- The formula `G = 0` for a polynomial `G` in `x` whose coefficients are polynomials in the
variables `α`. -/
noncomputable def ulprVanish (G : (FreeCommRing α)[X]) : Language.ring.Formula α :=
  Formula.iInf fun m : Fin (G.natDegree + 1) => ulprZero (G.coeff m)

theorem ulpr_realize_vanish (G : (FreeCommRing α)[X]) (z : α → K) :
    (ulprVanish G).Realize z ↔ G.map (FreeCommRing.lift z) = 0 := by
  refine Formula.realize_iInf.trans ⟨fun h => ?_, fun h m => ?_⟩
  · ext m
    rw [coeff_map, coeff_zero]
    by_cases hm : m < G.natDegree + 1
    · exact (ulpr_realize_zero _ z).1 (h ⟨m, hm⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  · refine (ulpr_realize_zero _ z).2 ?_
    rw [← coeff_map, h, coeff_zero]

/-- The formula `A ∣ B` for a monic polynomial `A`: the remainder of the division is zero. -/
noncomputable def ulprDvd (A B : (FreeCommRing α)[X]) : Language.ring.Formula α :=
  ulprVanish (B %ₘ A)

theorem ulpr_realize_dvd {A : (FreeCommRing α)[X]} (hA : A.Monic) (B : (FreeCommRing α)[X])
    (z : α → K) :
    (ulprDvd A B).Realize z ↔
      A.map (FreeCommRing.lift z) ∣ B.map (FreeCommRing.lift z) := by
  rw [ulprDvd, ulpr_realize_vanish, map_modByMonic _ hA, modByMonic_eq_zero_iff_dvd (hA.map _)]

/-- The monic polynomial whose coefficients are the variables `g i`. -/
noncomputable def ulprVarPoly {n : ℕ} (g : Fin n → α) : (FreeCommRing α)[X] :=
  ulprPoly fun i => FreeCommRing.of (g i)

/-- The polynomial of degree less than `n` whose coefficients are the variables `g i`. -/
noncomputable def ulprVarLow {n : ℕ} (g : Fin n → α) : (FreeCommRing α)[X] :=
  ulprLow fun i => FreeCommRing.of (g i)

omit [Ring.CompatibleRing K] in
theorem ulpr_varPoly_map {n : ℕ} (g : Fin n → α) (z : α → K) :
    (ulprVarPoly g).map (FreeCommRing.lift z) = ulprPoly fun i => z (g i) := by
  rw [ulprVarPoly, ulpr_poly_map]
  simp only [FreeCommRing.lift_of]

omit [Ring.CompatibleRing K] in
theorem ulpr_varLow_map {n : ℕ} (g : Fin n → α) (z : α → K) :
    (ulprVarLow g).map (FreeCommRing.lift z) = ulprLow fun i => z (g i) := by
  rw [ulprVarLow, ulpr_low_map]
  simp only [FreeCommRing.lift_of]

/-- The formula `ι(u)`: no monic polynomial of a degree from `1` to `n / 2` divides the monic
polynomial of the tuple `u`. -/
noncomputable def ulprIrreducible (n : ℕ) : Language.ring.Formula (Fin n) :=
  Formula.iInf fun k : Fin (n / 2) =>
    (Formula.iExs (Fin (k + 1)) (ulprDvd (ulprVarPoly Sum.inr) (ulprVarPoly Sum.inl))).not

theorem ulpr_realize_irreducible {n : ℕ} (hn : 1 ≤ n) (u : Fin n → K) :
    (ulprIrreducible n).Realize u ↔ Irreducible (ulprPoly u) := by
  have h1 : ulprPoly u ≠ 1 := fun h => by
    have h2 := ulpr_poly_natDegree u
    rw [h, natDegree_one] at h2
    omega
  have key : ∀ k : ℕ, (Formula.iExs (Fin (k + 1)) (ulprDvd (ulprVarPoly Sum.inr)
      (ulprVarPoly Sum.inl)) : Language.ring.Formula (Fin n)).Realize u ↔
        ∃ v : Fin (k + 1) → K, ulprPoly v ∣ ulprPoly u := fun k => by
    refine Formula.realize_iExs.trans (exists_congr fun v => ?_)
    refine (ulpr_realize_dvd (A := ulprVarPoly Sum.inr) (ulpr_poly_monic _) _ _).trans ?_
    rw [ulpr_varPoly_map, ulpr_varPoly_map]
    simp only [Sum.elim_inl, Sum.elim_inr]
  rw [(ulpr_poly_monic u).irreducible_iff_lt_natDegree_lt h1, ulpr_poly_natDegree]
  refine Formula.realize_iInf.trans ⟨fun h q hq hd hqu => ?_, fun h k => ?_⟩
  · obtain ⟨hd1, hd2⟩ := Finset.mem_Ioc.1 hd
    obtain ⟨v, hv⟩ := ulpr_exists_poly hq (n := (q.natDegree - 1) + 1) (by omega)
    exact Formula.realize_not.1 (h ⟨q.natDegree - 1, by omega⟩) ((key _).2 ⟨v, hv ▸ hqu⟩)
  · intro hk
    obtain ⟨v, hv⟩ := (key k).1 hk
    refine h _ (ulpr_poly_monic v) ?_ hv
    rw [ulpr_poly_natDegree, Finset.mem_Ioc]
    have := k.2
    omega

/-- The sentence `αₙ`: there is a monic irreducible polynomial of degree `n`. -/
noncomputable def ulprExistsSentence (n : ℕ) : Language.ring.Sentence :=
  Formula.iExs (Fin n) ((ulprIrreducible n).relabel Sum.inr)

theorem ulpr_realize_existsSentence {n : ℕ} (hn : 1 ≤ n) :
    K ⊨ ulprExistsSentence n ↔ ∃ u : Fin n → K, Irreducible (ulprPoly u) := by
  refine Formula.realize_iExs.trans (exists_congr fun u => ?_)
  rw [Formula.realize_relabel, Sum.elim_comp_inr]
  exact ulpr_realize_irreducible hn u

/-- The part of the sentence `βₙ` after the quantifiers for the tuples `u` and `w`. -/
noncomputable def ulprRootFormula (n : ℕ) : Language.ring.Formula (Empty ⊕ (Fin n ⊕ Fin n)) :=
  ((ulprIrreducible n).relabel (Sum.inr ∘ Sum.inl)).imp
    (((ulprIrreducible n).relabel (Sum.inr ∘ Sum.inr)).imp
      (Formula.iExs (Fin n) (ulprDvd (ulprVarPoly (Sum.inl ∘ Sum.inr ∘ Sum.inl))
        ((ulprVarPoly (Sum.inl ∘ Sum.inr ∘ Sum.inr)).comp (ulprVarLow Sum.inr)))))

/-- The sentence `βₙ`: if the monic polynomials of `u` and `w` are irreducible of degree `n`, then
the second one has a root `t₀ + ... + tₙ₋₁ xⁿ⁻¹` modulo the first one. -/
noncomputable def ulprRootSentence (n : ℕ) : Language.ring.Sentence :=
  Formula.iAlls (Fin n ⊕ Fin n) (ulprRootFormula n)

theorem ulpr_realize_rootFormula {n : ℕ} (hn : 1 ≤ n) (z : Empty ⊕ (Fin n ⊕ Fin n) → K) :
    (ulprRootFormula n).Realize z ↔ (Irreducible (ulprPoly fun i => z (Sum.inr (Sum.inl i))) →
      Irreducible (ulprPoly fun i => z (Sum.inr (Sum.inr i))) →
        ∃ t : Fin n → K, ulprPoly (fun i => z (Sum.inr (Sum.inl i))) ∣
          (ulprPoly fun i => z (Sum.inr (Sum.inr i))).comp (ulprLow t)) := by
  have key :
      (Formula.iExs (Fin n) (ulprDvd (ulprVarPoly (Sum.inl ∘ Sum.inr ∘ Sum.inl))
        ((ulprVarPoly (Sum.inl ∘ Sum.inr ∘ Sum.inr)).comp (ulprVarLow Sum.inr))) :
          Language.ring.Formula (Empty ⊕ (Fin n ⊕ Fin n))).Realize z ↔
        ∃ t : Fin n → K, ulprPoly (fun i => z (Sum.inr (Sum.inl i))) ∣
          (ulprPoly fun i => z (Sum.inr (Sum.inr i))).comp (ulprLow t) := by
    refine Formula.realize_iExs.trans (exists_congr fun t => ?_)
    refine (ulpr_realize_dvd (A := ulprVarPoly (Sum.inl ∘ Sum.inr ∘ Sum.inl))
      (ulpr_poly_monic _) _ _).trans ?_
    rw [Polynomial.map_comp, ulpr_varPoly_map, ulpr_varPoly_map, ulpr_varLow_map]
    simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  have h1 := Formula.realize_relabel (φ := ulprIrreducible n) (v := z)
    (g := (Sum.inr ∘ Sum.inl : Fin n → Empty ⊕ (Fin n ⊕ Fin n)))
  have h2 := Formula.realize_relabel (φ := ulprIrreducible n) (v := z)
    (g := (Sum.inr ∘ Sum.inr : Fin n → Empty ⊕ (Fin n ⊕ Fin n)))
  exact Formula.realize_imp.trans (imp_congr (h1.trans (ulpr_realize_irreducible hn _))
    (Formula.realize_imp.trans (imp_congr (h2.trans (ulpr_realize_irreducible hn _)) key)))

theorem ulpr_realize_rootSentence {n : ℕ} (hn : 1 ≤ n) :
    K ⊨ ulprRootSentence n ↔ ∀ u w : Fin n → K, Irreducible (ulprPoly u) →
      Irreducible (ulprPoly w) →
        ∃ t : Fin n → K, ulprPoly u ∣ (ulprPoly w).comp (ulprLow t) := by
  refine Formula.realize_iAlls.trans ⟨fun h u w => ?_, fun h z => ?_⟩
  · have h1 := (ulpr_realize_rootFormula hn _).1 (h (Sum.elim u w))
    exact h1
  · exact (ulpr_realize_rootFormula hn _).2 (h _ _)

/-- The sentence "if `p = 0`, then each element is a `p`-th power". -/
noncomputable def ulprPowerSentence (p : ℕ) : Language.ring.Sentence :=
  (ulprZero (p : FreeCommRing Empty)).imp (Formula.iAlls Unit (Formula.iExs Unit
    (ulprZero (FreeCommRing.of (Sum.inr ()) ^ p - FreeCommRing.of (Sum.inl (Sum.inr ()))))))

theorem ulpr_realize_powerSentence (p : ℕ) :
    K ⊨ ulprPowerSentence p ↔ ((p : K) = 0 → ∀ x : K, ∃ y : K, y ^ p = x) := by
  refine Formula.realize_imp.trans (imp_congr ?_ ?_)
  · rw [ulpr_realize_zero, map_natCast]
  · refine Formula.realize_iAlls.trans ⟨fun h x => ?_, fun h x => ?_⟩
    · obtain ⟨y, hy⟩ := Formula.realize_iExs.1 (h fun _ => x)
      have h1 := (ulpr_realize_zero _ _).1 hy
      rw [map_sub, map_pow, FreeCommRing.lift_of, FreeCommRing.lift_of, sub_eq_zero] at h1
      exact ⟨y (), h1⟩
    · obtain ⟨y, hy⟩ := h (x ())
      refine Formula.realize_iExs.2 ⟨fun _ => y, (ulpr_realize_zero _ _).2 ?_⟩
      rw [map_sub, map_pow, FreeCommRing.lift_of, FreeCommRing.lift_of, sub_eq_zero]
      exact hy

end Formulas

/-! ### Transfer from the finite fields -/

/-- A sentence that is true in all finite fields is true in each pseudofinite field. -/
theorem ulpr_field_transfer {K : Type w} [Field K] [Ring.CompatibleRing K]
    (hK : UlprIsPseudofiniteField K) (σ : Language.ring.Sentence)
    (h : ∀ (F : Type) [Field F] [Ring.CompatibleRing F] [Finite F], F ⊨ σ) : K ⊨ σ := by
  classical
  by_contra hσ
  let A : Finset FirstOrder.Field.FieldAxiom :=
    {.addAssoc, .zeroAdd, .negAddCancel, .mulAssoc, .mulComm, .oneMul, .existsInv, .leftDistrib,
      .existsPairNE}
  have hA : ∀ a, a ∈ A := fun a => by cases a <;> simp [A]
  obtain ⟨N, hN, hΔ⟩ := hK.2 (ulprConj (insert σ.not (A.image fun a => a.toSentence)))
    ((ulpr_realize_conj _ K).2 fun τ hτ => by
      rcases Finset.mem_insert.1 hτ with rfl | hτ
      · exact hσ
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hτ
        exact Theory.realize_sentence_of_mem Theory.field (Set.mem_range_self a))
  have h1 := (ulpr_realize_conj _ N).1 hΔ
  have h2 : Theory.field.Model N := ⟨by
    rintro _ ⟨a, rfl⟩
    exact h1 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hA a)))⟩
  let _ : Field N := FirstOrder.Field.fieldOfModelField N
  let _ : Ring.CompatibleRing N := FirstOrder.Field.compatibleRingOfModelField N
  exact h1 _ (Finset.mem_insert_self _ _) (h N)

section FiniteFields

variable (F : Type u) [Field F] [Finite F]

/-- A finite field has a monic irreducible polynomial of each degree `n ≥ 1`. -/
theorem ulpr_finite_exists {n : ℕ} (hn : 1 ≤ n) :
    ∃ u : Fin n → F, Irreducible (ulprPoly u) := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero n := ⟨by omega⟩
  let pb := Field.powerBasisOfFiniteOfSeparable F (FiniteField.Extension F p n)
  obtain ⟨u, hu⟩ := ulpr_exists_poly (n := n) (minpoly.monic pb.isIntegral_gen)
    (by rw [pb.natDegree_minpoly, ← pb.finrank, FiniteField.finrank_extension])
  exact ⟨u, hu ▸ minpoly.irreducible pb.isIntegral_gen⟩

/-- Over a finite field, a monic irreducible polynomial of degree `n` has a root modulo each other
one. -/
theorem ulpr_finite_root {n : ℕ} (u w : Fin n → F) (hu : Irreducible (ulprPoly u))
    (hw : Irreducible (ulprPoly w)) :
    ∃ t : Fin n → F, ulprPoly u ∣ (ulprPoly w).comp (ulprLow t) := by
  have : Fact (Irreducible (ulprPoly u)) := ⟨hu⟩
  have : Fact (Irreducible (ulprPoly w)) := ⟨hw⟩
  let pu := AdjoinRoot.powerBasis hu.ne_zero
  let pw := AdjoinRoot.powerBasis hw.ne_zero
  have : Module.Finite F (AdjoinRoot (ulprPoly u)) := pu.finite
  have : Finite (AdjoinRoot (ulprPoly u)) := Module.finite_of_finite F
  have h1 : Module.finrank F (AdjoinRoot (ulprPoly u)) = n :=
    pu.finrank.trans (ulpr_poly_natDegree u)
  have h2 : Module.finrank F (AdjoinRoot (ulprPoly w)) = n :=
    pw.finrank.trans (ulpr_poly_natDegree w)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := F)
    (K := AdjoinRoot (ulprPoly w)) (L := AdjoinRoot (ulprPoly u)) (by rw [h1, h2])
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (f (AdjoinRoot.root (ulprPoly w)))
  have hd : (g %ₘ ulprPoly u).degree < n := by
    have h3 := degree_modByMonic_lt g (ulpr_poly_monic u)
    rwa [degree_eq_natDegree (ulpr_poly_monic u).ne_zero, ulpr_poly_natDegree] at h3
  obtain ⟨t, ht⟩ := ulpr_exists_low hd
  have h4 : AdjoinRoot.mk (ulprPoly u) (ulprLow t) = f (AdjoinRoot.root (ulprPoly w)) := by
    rw [ht, ← hg, AdjoinRoot.mk_eq_mk]
    refine ⟨-(g /ₘ ulprPoly u), ?_⟩
    have h5 := modByMonic_add_div g (ulprPoly u)
    linear_combination h5
  refine ⟨t, AdjoinRoot.mk_eq_zero.1 ?_⟩
  rw [← AdjoinRoot.aeval_eq, aeval_comp, AdjoinRoot.aeval_eq, h4, aeval_algHom_apply,
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]

/-- In a finite field in which the prime number `p` is zero, each element is a `p`-th power. -/
theorem ulpr_finite_power {p : ℕ} (hp : p.Prime) (h : (p : F) = 0) (x : F) :
    ∃ y : F, y ^ p = x := by
  have : CharP F p := (CharP.ringChar_of_prime_eq_zero hp h) ▸ inferInstance
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := surjective_frobenius F p x
  exact ⟨y, hy⟩

end FiniteFields

/-! ### The proposition -/

/-- **Proposition (Extensions of a pseudofinite field).** Let `K` be a pseudofinite field. Then `K`
is perfect. For each `n ≥ 1`, `K` has an extension of degree `n`, and two extensions of degree `n`
are isomorphic over `K`. -/
@[book "prop:ulpr-field-extensions"]
theorem ulpr_field_extensions (K : Type w) [Field K] [Ring.CompatibleRing K]
    (hK : UlprIsPseudofiniteField K) :
    PerfectField K ∧ ∀ n : ℕ, 1 ≤ n →
      (∃ (E : Type w) (_ : Field E) (_ : Algebra K E), Module.finrank K E = n) ∧
      ∀ (E : Type w') (E' : Type w'') [Field E] [Field E'] [Algebra K E] [Algebra K E'],
        Module.finrank K E = n → Module.finrank K E' = n → Nonempty (E ≃ₐ[K] E') := by
  have hperf : PerfectField K := by
    obtain ⟨p, hp⟩ := CharP.exists K
    rcases CharP.char_is_prime_or_zero K p with hprime | rfl
    · have : Fact p.Prime := ⟨hprime⟩
      have h1 := (ulpr_realize_powerSentence (K := K) p).1
        (ulpr_field_transfer hK _ fun F _ _ _ =>
          (ulpr_realize_powerSentence p).2 (ulpr_finite_power F hprime)) (CharP.cast_eq_zero K p)
      have : PerfectRing K p := PerfectRing.ofSurjective K p fun x => h1 x
      exact PerfectRing.toPerfectField K p
    · have : CharZero K := CharP.charP_to_charZero K
      infer_instance
  refine ⟨hperf, fun n hn => ⟨?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := (ulpr_realize_existsSentence (K := K) hn).1
      (ulpr_field_transfer hK _ fun F _ _ _ =>
        (ulpr_realize_existsSentence hn).2 (ulpr_finite_exists F hn))
    have : Fact (Irreducible (ulprPoly u)) := ⟨hu⟩
    exact ⟨AdjoinRoot (ulprPoly u), inferInstance, inferInstance,
      (AdjoinRoot.powerBasis hu.ne_zero).finrank.trans (ulpr_poly_natDegree u)⟩
  · intro E E' _ _ _ _ hE hE'
    have : Module.Finite K E := Module.finite_of_finrank_pos (by omega)
    have : Module.Finite K E' := Module.finite_of_finrank_pos (by omega)
    let a := Field.powerBasisOfFiniteOfSeparable K E
    let b := Field.powerBasisOfFiniteOfSeparable K E'
    obtain ⟨u, hu⟩ := ulpr_exists_poly (n := n) (minpoly.monic a.isIntegral_gen)
      (by rw [a.natDegree_minpoly, ← a.finrank, hE])
    obtain ⟨v, hv⟩ := ulpr_exists_poly (n := n) (minpoly.monic b.isIntegral_gen)
      (by rw [b.natDegree_minpoly, ← b.finrank, hE'])
    obtain ⟨t, ht⟩ := (ulpr_realize_rootSentence (K := K) hn).1
      (ulpr_field_transfer hK _ fun F _ _ _ =>
        (ulpr_realize_rootSentence hn).2 (ulpr_finite_root F)) u v
      (hu ▸ minpoly.irreducible a.isIntegral_gen) (hv ▸ minpoly.irreducible b.isIntegral_gen)
    rw [hu, hv] at ht
    have hroot : aeval (aeval a.gen (ulprLow t)) (minpoly K b.gen) = 0 := by
      rw [← aeval_comp]
      exact aeval_eq_zero_of_dvd_aeval_eq_zero ht (minpoly.aeval K a.gen)
    let f : E' →ₐ[K] E := b.lift _ hroot
    have hinj : Function.Injective f := f.toRingHom.injective
    have hsurj : Function.Surjective f :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
        (hE'.trans hE.symm)).1 hinj
    exact ⟨(AlgEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

end Math3.F8
