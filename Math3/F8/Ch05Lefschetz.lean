/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Localization.FractionRing
import Math3.F2.Ch09Theories
import Math3.F8.Ch02Universal
import Math3.F8.Ch03Ultraproducts
import Math3.F8.Ch05Codes
import Math3.F8.Ch05Constructible

/-!
# F8 Chapter 5: from characteristic `p` to characteristic `0`

This module contains the Lefschetz principle with its form for ultraproducts, and the uniform bounds
for the degrees in the theorem of the zeros, from Chapter 5 of the volume F8.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Math3.F2

universe u v w w'

/-! ### The Lefschetz principle -/

section Lefschetz

variable (F : Nat.Primes → Type w) [∀ p, Field (F p)] [∀ p : Nat.Primes, Algebra (ZMod p) (F p)]
  [∀ p : Nat.Primes, IsAlgClosure (ZMod p) (F p)] [∀ p, Ring.CompatibleRing (F p)]

/-- A sentence that is true in all but finitely many characteristics is true in the ultraproduct. -/
theorem acfm_ultraproduct_of_large {σ : Language.ring.Sentence}
    (h : ∃ N : ℕ, ∀ p : Nat.Primes, N < (p : ℕ) → Theory.ACF p ⊨ᵇ σ) {U : Ultrafilter Nat.Primes}
    (hU : UlprIsNonprincipal U) : LskUltraproduct U F ⊨ σ := by
  obtain ⟨N, hN⟩ := h
  refine ((lsk_los U (M := F) (⊥ : Language.ring.Formula Empty) fun x => x.elim).2 σ).2 ?_
  have h1 : {p : Nat.Primes | N < (p : ℕ)} ∈ (U : Filter Nat.Primes) := by
    refine ulpr_nonprincipal_iff.1 hU (Filter.mem_cofinite.2 ?_)
    refine ((Set.finite_Iic N).preimage Subtype.val_injective.injOn).subset fun p hp => ?_
    exact not_lt.1 (show ¬ N < (p : ℕ) from hp)
  refine Filter.mem_of_superset h1 fun p hp => ?_
  have _ : CharP (F p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (F p)).injective p
  have _ : IsAlgClosed (F p) := IsAlgClosure.isAlgClosed (ZMod p)
  exact ((Field.ACF_isComplete (Or.inl p.2)).realize_sentence_iff σ (F p)).2 (hN p hp)

/-- **Theorem (The Lefschetz principle).** For each sentence `σ` in the language of rings these
statements are equivalent.

1. `ℂ ⊨ σ`.
2. `ACF₀ ⊨ σ`.
3. There is a number `N` such that `ACF_p ⊨ σ` for each prime `p > N`.
4. `ACF_p ⊨ σ` for infinitely many primes `p`.
5. The ultraproduct of the algebraic closures of the fields `F_p` over `U` satisfies `σ`, for each
   nonprincipal ultrafilter `U` on the set of the primes.

In Lean: `F p` is any algebraic closure of the field `ZMod p`, and the field `ℂ` is any
algebraically closed field `K` of characteristic `0`. The first four statements are `dfn_lefschetz`
in the volume F2. -/
@[book "thm:acfm-lefschetz"]
theorem acfm_lefschetz (K : Type w') [Field K] [IsAlgClosed K] [CharZero K] [Ring.CompatibleRing K]
    (σ : Language.ring.Sentence) :
    List.TFAE [K ⊨ σ,
      Theory.ACF 0 ⊨ᵇ σ,
      ∃ N : ℕ, ∀ p : Nat.Primes, N < (p : ℕ) → Theory.ACF p ⊨ᵇ σ,
      Set.Infinite {p : Nat.Primes | Theory.ACF p ⊨ᵇ σ},
      ∀ U : Ultrafilter Nat.Primes, UlprIsNonprincipal U → LskUltraproduct U F ⊨ σ] := by
  obtain ⟨h1, h2, h3⟩ := dfn_lefschetz σ K
  tfae_have 1 ↔ 2 := h1
  tfae_have 2 ↔ 3 := h2
  tfae_have 2 ↔ 4 := h3
  tfae_have 3 → 5 := fun h U hU => acfm_ultraproduct_of_large F h hU
  tfae_have 5 → 2 := fun h => by
    obtain ⟨U, hU, -⟩ := ulpr_exists_nonprincipal (Set.infinite_univ (α := Nat.Primes))
    have h4 : LskUltraproduct U F ⊨ Theory.ACF 0 := (Theory.model_iff _).2 fun τ hτ =>
      acfm_ultraproduct_of_large F
        ((dfn_lefschetz τ K).2.1.1 (Theory.models_sentence_of_mem hτ)) hU
    exact ((Field.ACF_isComplete (Or.inr rfl)).realize_sentence_iff σ
      (LskUltraproduct U F)).1 (h U hU)
  tfae_finish

end Lefschetz

/-! ### Polynomials of bounded degree -/

section Bounded

open MvPolynomial

variable {σ : Type} [Finite σ]

/-- The monomials of degree at most `d`. -/
noncomputable def acfmSmall (σ : Type) [Finite σ] (d : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := σ) d).toFinset

theorem acfm_mem_small {d : ℕ} {m : σ →₀ ℕ} : m ∈ acfmSmall σ d ↔ m.degree ≤ d :=
  Set.Finite.mem_toFinset _

variable {R : Type w} [CommRing R] {S : Type w'} [CommRing S]

/-- The polynomial of degree at most `d` with the coefficients `c`. -/
noncomputable def acfmPoly {d : ℕ} (c : acfmSmall σ d → R) : MvPolynomial σ R :=
  ∑ e : acfmSmall σ d, monomial (e : σ →₀ ℕ) (c e)

theorem acfm_poly_degree {d : ℕ} (c : acfmSmall σ d → R) : (acfmPoly c).totalDegree ≤ d := by
  refine totalDegree_finsetSum_le fun e _ => (totalDegree_monomial_le (e : σ →₀ ℕ) (c e)).trans ?_
  exact acfm_mem_small.1 e.2

theorem acfm_exists_poly {d : ℕ} {P : MvPolynomial σ R} (h : P.totalDegree ≤ d) :
    acfmPoly (fun e : acfmSmall σ d => P.coeff e) = P := by
  have h1 : P.support ⊆ acfmSmall σ d := fun m hm =>
    acfm_mem_small.2 ((le_totalDegree hm).trans h)
  have h2 : ∑ e ∈ acfmSmall σ d, monomial e (P.coeff e) = P := by
    rw [← Finset.sum_subset h1 fun m _ hm => by
      rw [notMem_support_iff.1 hm]; exact map_zero _]
    exact P.as_sum.symm
  exact (Finset.sum_coe_sort (acfmSmall σ d) fun e => monomial e (P.coeff e)).trans h2

theorem acfm_map_poly {d : ℕ} (f : R →+* S) (c : acfmSmall σ d → R) :
    map f (acfmPoly c) = acfmPoly (f ∘ c) := by
  rw [acfmPoly, map_sum]
  exact Finset.sum_congr rfl fun e _ => map_monomial _ _ _

/-- The coefficients of a polynomial with variable coefficients, as polynomials in the variables,
are all `0`. -/
noncomputable def acfmVanish {α : Type v} (P : MvPolynomial σ (MvPolynomial α ℤ)) :
    Language.ring.Formula α :=
  Formula.iInf fun e : P.support => acfmZero (P.coeff e)

omit [Finite σ] in
theorem acfm_realize_vanish {α : Type v} [Ring.CompatibleRing R]
    (P : MvPolynomial σ (MvPolynomial α ℤ)) (z : α → R) :
    (acfmVanish P).Realize z ↔ map (aeval z : MvPolynomial α ℤ →ₐ[ℤ] R).toRingHom P = 0 := by
  rw [acfmVanish, Formula.realize_iInf]
  constructor
  · intro h
    ext e
    rw [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases he : e ∈ P.support
    · exact (acfm_realize_zero _ _).1 (h ⟨e, he⟩)
    · rw [notMem_support_iff.1 he, map_zero]
  · intro h e
    refine (acfm_realize_zero _ _).2 ?_
    have h2 := congrArg (fun P => P.coeff (e : σ →₀ ℕ)) h
    rwa [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h2

variable {ι : Type} [Fintype ι]

/-- The formula `τ_D(c)`: there are polynomials `gᵢ` of degree at most `D` with
`∑ gᵢ f_{c,i} = 1`. -/
noncomputable def acfmCertificate (σ ι : Type) [Finite σ] [Fintype ι] (d D : ℕ) :
    Language.ring.Formula (ι × acfmSmall σ d) :=
  Formula.iExs (ι × acfmSmall σ D) (acfmVanish
    ((∑ i, acfmPoly (fun e : acfmSmall σ D => X (Sum.inr (i, e))) *
      acfmPoly (fun e : acfmSmall σ d => X (Sum.inl (i, e)))) - 1))

theorem acfm_realize_certificate {d D : ℕ} [Ring.CompatibleRing R] (c : ι × acfmSmall σ d → R) :
    (acfmCertificate σ ι d D).Realize c ↔ ∃ g : ι → MvPolynomial σ R,
      (∀ i, (g i).totalDegree ≤ D) ∧ ∑ i, g i * acfmPoly (fun e => c (i, e)) = 1 := by
  have key : ∀ g : ι × acfmSmall σ D → R, (acfmVanish
      ((∑ i, acfmPoly (fun e : acfmSmall σ D => X (Sum.inr (i, e))) *
        acfmPoly (fun e : acfmSmall σ d => X (Sum.inl (i, e)))) - 1 :
          MvPolynomial σ (MvPolynomial ((ι × acfmSmall σ d) ⊕ (ι × acfmSmall σ D)) ℤ))).Realize
        (Sum.elim c g) ↔
      ∑ i, acfmPoly (fun e => g (i, e)) * acfmPoly (fun e => c (i, e)) = 1 := fun g => by
    rw [acfm_realize_vanish, map_sub, map_one, sub_eq_zero, map_sum]
    refine iff_of_eq (congrArg (· = 1) (Finset.sum_congr rfl fun i _ => ?_))
    rw [map_mul, acfm_map_poly, acfm_map_poly]
    exact congrArg₂ (fun a b => acfmPoly a * acfmPoly b)
      (funext fun e => aeval_X (Sum.elim c g) (Sum.inr (i, e)))
      (funext fun e => aeval_X (Sum.elim c g) (Sum.inl (i, e)))
  rw [acfmCertificate, Formula.realize_iExs]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨_, fun i => acfm_poly_degree _, (key g).1 hg⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨fun p => (g p.1).coeff p.2, (key _).2 ?_⟩
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [acfm_exists_poly (hg i)]

/-- The formula `ζ(c)`: the polynomials `f_{c,i}` have no common zero. -/
noncomputable def acfmNoZero (σ ι : Type) [Finite σ] [Fintype ι] (d : ℕ) :
    Language.ring.Formula (ι × acfmSmall σ d) :=
  (Formula.iExs σ (Formula.iInf fun i : ι => acfmZero
    (∑ e : acfmSmall σ d, X (Sum.inl (i, e)) *
      (e : σ →₀ ℕ).prod fun s k => X (Sum.inr s) ^ k))).not

theorem acfm_realize_noZero {d : ℕ} [Ring.CompatibleRing R] (c : ι × acfmSmall σ d → R) :
    (acfmNoZero σ ι d).Realize c ↔
      ¬ ∃ x : σ → R, ∀ i, eval x (acfmPoly fun e => c (i, e)) = 0 := by
  rw [acfmNoZero, Formula.realize_not, Formula.realize_iExs]
  refine not_congr (exists_congr fun x => Formula.realize_iInf.trans (forall_congr' fun i => ?_))
  rw [acfm_realize_zero, map_sum, acfmPoly, map_sum]
  refine iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun e _ => ?_))
  rw [map_mul, aeval_X, eval_monomial, map_finsuppProd]
  refine congrArg _ (Finsupp.prod_congr fun s _ => ?_)
  rw [map_pow, aeval_X]
  rfl

/-- The first step for the bound: the case of algebraically closed fields, by compactness. -/
theorem acfm_bound_closed (σ ι : Type) [Finite σ] [Fintype ι] (d : ℕ) :
    ∃ D : ℕ, ∀ (K : Type w) [Field K] [IsAlgClosed K] (f : ι → MvPolynomial σ K),
      (∀ i, (f i).totalDegree ≤ d) → (¬ ∃ x : σ → K, ∀ i, eval x (f i) = 0) →
        ∃ g : ι → MvPolynomial σ K, (∀ i, (g i).totalDegree ≤ D) ∧ ∑ i, g i * f i = 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨M, _, _, c, hM, hc⟩ := cpct_compactness.{0, 0, 0, w} acfmACF
    (insert (acfmNoZero σ ι d) (Set.range fun D => (acfmCertificate σ ι d D).not))
    fun Γ₀ hΓ hfin => by
      have h1 : ∀ φ : Γ₀, ∃ D : ℕ, (φ : Language.ring.Formula (ι × acfmSmall σ d)) =
          acfmNoZero σ ι d ∨ (φ : Language.ring.Formula (ι × acfmSmall σ d)) =
            (acfmCertificate σ ι d D).not := fun φ => by
        rcases hΓ φ.2 with h | ⟨D, h⟩
        · exact ⟨0, Or.inl h⟩
        · exact ⟨D, Or.inr h.symm⟩
      choose D hD using h1
      have _ := hfin.to_subtype
      obtain ⟨B, hB⟩ := (Set.finite_range D).bddAbove
      obtain ⟨K, _, _, f, hf, h2, h3⟩ := hcon B
      let _ := Ring.compatibleRingOfRing K
      have hfc : ∀ i, acfmPoly (fun e : acfmSmall σ d => (f i).coeff e) = f i := fun i =>
        acfm_exists_poly (hf i)
      refine ⟨K, inferInstance, inferInstance, fun p => (f p.1).coeff p.2,
        acfm_model_iff.2 inferInstance, fun φ hφ => ?_⟩
      rcases hD ⟨φ, hφ⟩ with h | h
      · rw [show φ = _ from h, acfm_realize_noZero]
        rintro ⟨x, hx⟩
        obtain ⟨i, hi⟩ := h2 x
        exact hi (by rw [← hfc i]; exact hx i)
      · rw [show φ = _ from h, Formula.realize_not, acfm_realize_certificate]
        rintro ⟨g, hg, h4⟩
        refine h3 g (fun i => (hg i).trans (hB (Set.mem_range_self _))) ?_
        rw [← h4]
        exact Finset.sum_congr rfl fun i _ => by rw [hfc i]
  obtain ⟨_, _, rfl, _⟩ := acfm_closed_of_model hM
  have h1 := (acfm_realize_noZero c).1 (hc _ (Set.mem_insert _ _))
  let f : ι → MvPolynomial σ M := fun i => acfmPoly fun e => c (i, e)
  have h2 : Ideal.span (Set.range f) = ⊤ := by
    let e := Finite.equivFin σ
    let r := renameEquiv M e
    by_contra h
    have h3 : (Ideal.span (Set.range f)).comap r.symm ≠ ⊤ := fun h4 => by
      have h5 := (Ideal.eq_top_iff_one _).1 h4
      rw [Ideal.mem_comap, map_one] at h5
      exact h ((Ideal.eq_top_iff_one _).2 h5)
    obtain ⟨a, ha⟩ := (acfm_nullstellensatz _).1 h3
    refine h1 ⟨a ∘ e, fun i => ?_⟩
    have h6 := ha (r (f i)) (Ideal.mem_comap.2 (by
      rw [AlgEquiv.symm_apply_apply]
      exact Ideal.subset_span (Set.mem_range_self i)))
    rwa [renameEquiv_apply, eval_rename] at h6
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 h2)
  let D := Finset.univ.sup fun i => (g i).totalDegree
  refine Formula.realize_not.1 (hc _ (Set.mem_insert_of_mem _ ⟨D, rfl⟩)) ?_
  exact (acfm_realize_certificate c).2 ⟨g, fun i =>
    Finset.le_sup (f := fun i => (g i).totalDegree) (Finset.mem_univ i), hg⟩

omit [Finite σ] in
theorem acfm_coeff_mul (m e : σ →₀ ℕ) (a : R) (P : MvPolynomial σ R) :
    (monomial e a * P).coeff m = a * (monomial e 1 * P).coeff m := by
  classical
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs
  · rw [one_mul]
  · rw [mul_zero]

/-- The second step for the bound: a solution of a linear system with coefficients in `K` in a
larger field gives a solution in `K`. -/
theorem acfm_descent {K : Type w} {L : Type w'} [Field K] [Field L] [Algebra K L] {D : ℕ}
    (f : ι → MvPolynomial σ K) (g : ι → MvPolynomial σ L) (hg : ∀ i, (g i).totalDegree ≤ D)
    (h : ∑ i, g i * map (algebraMap K L) (f i) = 1) :
    ∃ g' : ι → MvPolynomial σ K, (∀ i, (g' i).totalDegree ≤ D) ∧ ∑ i, g' i * f i = 1 := by
  classical
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap K L).injective)
  have hρ1 : ∀ a : K, ρ (algebraMap K L a) = a := fun a => LinearMap.congr_fun hρ a
  have hρ2 : ∀ (b : L) (a : K), ρ (b * algebraMap K L a) = ρ b * a := fun b a => by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun i => acfmPoly fun e : acfmSmall σ D => ρ ((g i).coeff e),
    fun i => acfm_poly_degree _, ?_⟩
  ext m
  have h1 : ∀ i, (acfmPoly (fun e : acfmSmall σ D => ρ ((g i).coeff e)) * f i).coeff m =
      ρ ((g i * map (algebraMap K L) (f i)).coeff m) := fun i => by
    conv_rhs => rw [← acfm_exists_poly (hg i)]
    rw [acfmPoly, acfmPoly, Finset.sum_mul, Finset.sum_mul, coeff_sum, coeff_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h2 : monomial (e : σ →₀ ℕ) 1 * map (algebraMap K L) (f i) =
        map (algebraMap K L) (monomial (e : σ →₀ ℕ) 1 * f i) := by
      rw [map_mul, map_monomial, (algebraMap K L).map_one]
    rw [acfm_coeff_mul, acfm_coeff_mul m _ ((g i).coeff e), h2, coeff_map, hρ2]
  rw [coeff_sum, Finset.sum_congr rfl fun i _ => h1 i, ← map_sum, ← coeff_sum, h, coeff_one,
    coeff_one]
  split_ifs
  · exact (congrArg ρ (algebraMap K L).map_one.symm).trans (hρ1 1)
  · exact map_zero ρ

omit [Finite σ] in
theorem acfm_map_degree (j : R →+* S) (P : MvPolynomial σ R) :
    (map j P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset j P)

/-- The bound for each field. -/
theorem acfm_bound_field (σ ι : Type) [Finite σ] [Fintype ι] (d : ℕ) :
    ∃ D : ℕ, ∀ (K : Type w) (L : Type w') [Field K] [Field L] [Algebra K L] [IsAlgClosure K L]
      (f : ι → MvPolynomial σ K), (∀ i, (f i).totalDegree ≤ d) →
        (¬ ∃ x : σ → L, ∀ i, aeval x (f i) = 0) →
          ∃ g : ι → MvPolynomial σ K, (∀ i, (g i).totalDegree ≤ D) ∧ ∑ i, g i * f i = 1 := by
  obtain ⟨D, hD⟩ := acfm_bound_closed.{w'} σ ι d
  refine ⟨D, fun K L _ _ _ _ f hf h => ?_⟩
  have _ : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  obtain ⟨g, hg, h1⟩ := hD L (fun i => map (algebraMap K L) (f i))
    (fun i => (acfm_map_degree _ _).trans (hf i)) fun ⟨x, hx⟩ => h ⟨x, fun i => by
      rw [aeval_def, ← eval_map]
      exact hx i⟩
  exact acfm_descent f g hg h1

/-- The polynomial `f ^ m · g(x, 1/f)`, for a polynomial `g` in `x` and `t` of degree at most
`m`. -/
noncomputable def acfmClear (m : ℕ) (f : MvPolynomial σ R) (g : MvPolynomial (Option σ) R) :
    MvPolynomial σ R :=
  ∑ e ∈ g.support, monomial e.some (g.coeff e) * f ^ (m - e none)

omit [Finite σ] in
theorem acfm_degree_option (e : Option σ →₀ ℕ) : e.some.degree + e none = e.degree := by
  rw [add_comm]
  exact (Finsupp.sum_option_index e (fun _ k => k) (fun _ => rfl) fun _ _ _ => rfl).symm

omit [Finite σ] in
theorem acfm_clear_degree {m d : ℕ} {f : MvPolynomial σ R} {g : MvPolynomial (Option σ) R}
    (hf : f.totalDegree ≤ d) (hg : g.totalDegree ≤ m) :
    (acfmClear m f g).totalDegree ≤ (d + 1) * m := by
  refine totalDegree_finsetSum_le fun e he => ?_
  have h1 : e.degree ≤ m := (le_totalDegree he).trans hg
  have h2 := acfm_degree_option e
  have h3 : (monomial e.some (g.coeff e)).totalDegree ≤ e.some.degree :=
    totalDegree_monomial_le _ _
  have h4 : (f ^ (m - e none)).totalDegree ≤ m * d :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) hf)
  calc _ ≤ _ := totalDegree_mul _ _
    _ ≤ m + m * d := by omega
    _ = (d + 1) * m := by ring

omit [Finite σ] in
theorem acfm_clear_eq {K : Type w} [Field K] {F : Type w'} [Field F] {m : ℕ}
    (j : MvPolynomial σ K →+* F) (f : MvPolynomial σ K) (hf : j f ≠ 0)
    (g : MvPolynomial (Option σ) K) (hg : g.totalDegree ≤ m) :
    j (acfmClear m f g) = j f ^ m *
      eval₂ (j.comp C) (fun o => o.elim (j f)⁻¹ fun s => j (X s)) g := by
  rw [acfmClear, map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have h1 : e none ≤ m := by
    have h1 : e.degree ≤ m := (le_totalDegree he).trans hg
    have h2 := acfm_degree_option e
    omega
  have h2 : j f ^ (m - e none) = j f ^ m * (j f)⁻¹ ^ e none := by
    rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hf), ← pow_add, Nat.sub_add_cancel h1]
  have h3 : ∏ i ∈ e.support, ((fun o : Option σ => o.elim (j f)⁻¹ fun s => j (X s)) i) ^ e i =
      (j f)⁻¹ ^ e none * e.some.prod fun s k => j (X s) ^ k :=
    Finsupp.prod_option_index e (fun o k => (o.elim (j f)⁻¹ fun s => j (X s)) ^ k)
      (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
  rw [h3, map_mul, map_pow, h2, monomial_eq, map_mul, map_finsuppProd]
  simp only [map_pow, RingHom.comp_apply]
  ring

end Bounded

open MvPolynomial in
/-- **Corollary (A uniform bound for the theorem of the zeros).**

1. For all `n, r, d ≥ 1` there is a number `D` with this property. For each field `K` and all
   `f₁, …, fᵣ` in `K[x₁, …, xₙ]` of degree at most `d` without a common zero in `Lⁿ`, for an
   algebraic closure `L` of `K`, there are `g₁, …, gᵣ` in `K[x]` of degree at most `D` with
   `1 = g₁ f₁ + … + gᵣ fᵣ`.
2. For all `n, r, d ≥ 1` there are numbers `m ≥ 1` and `D'` with this property. Let `K` be a field,
   and let `f, f₁, …, fᵣ` in `K[x]` have degree at most `d`. If `f` is `0` at each common zero of
   the `fᵢ` in `Lⁿ`, then there are `hᵢ` in `K[x]` of degree at most `D'` with
   `f ^ m = h₁ f₁ + … + hᵣ fᵣ`.

In Lean: the degree is the total degree, and `n`, `r` and `d` may also be `0`. -/
@[book "cor:acfm-degree-bound"]
theorem acfm_degree_bound (n r d : ℕ) :
    (∃ D : ℕ, ∀ (K : Type w) (L : Type w') [Field K] [Field L] [Algebra K L] [IsAlgClosure K L]
      (f : Fin r → MvPolynomial (Fin n) K), (∀ i, (f i).totalDegree ≤ d) →
        (¬ ∃ x : Fin n → L, ∀ i, aeval x (f i) = 0) →
          ∃ g : Fin r → MvPolynomial (Fin n) K,
            (∀ i, (g i).totalDegree ≤ D) ∧ 1 = ∑ i, g i * f i) ∧
    ∃ m D' : ℕ, 1 ≤ m ∧ ∀ (K : Type w) (L : Type w') [Field K] [Field L] [Algebra K L]
      [IsAlgClosure K L] (f : MvPolynomial (Fin n) K) (f' : Fin r → MvPolynomial (Fin n) K),
        f.totalDegree ≤ d → (∀ i, (f' i).totalDegree ≤ d) →
          (∀ x : Fin n → L, (∀ i, aeval x (f' i) = 0) → aeval x f = 0) →
            ∃ h : Fin r → MvPolynomial (Fin n) K,
              (∀ i, (h i).totalDegree ≤ D') ∧ f ^ m = ∑ i, h i * f' i := by
  constructor
  · obtain ⟨D, hD⟩ := acfm_bound_field.{w, w'} (Fin n) (Fin r) d
    refine ⟨D, fun K L _ _ _ _ f hf h => ?_⟩
    obtain ⟨g, hg, h1⟩ := hD K L f hf h
    exact ⟨g, hg, h1.symm⟩
  obtain ⟨D, hD⟩ := acfm_bound_field.{w, w'} (Option (Fin n)) (Option (Fin r)) (d + 1)
  refine ⟨max 1 D, (d + 1) * max 1 D, le_max_left _ _, fun K L _ _ _ _ f f' hf hf' h => ?_⟩
  by_cases hf0 : f = 0
  · refine ⟨fun _ => 0, fun i => by rw [totalDegree_zero]; exact Nat.zero_le _, ?_⟩
    rw [hf0, zero_pow (Nat.one_le_iff_ne_zero.1 (le_max_left 1 D))]
    simp
  let P : Option (Fin r) → MvPolynomial (Option (Fin n)) K := fun o =>
    o.elim (1 - X none * rename some f) fun i => rename some (f' i)
  have hP : ∀ o, (P o).totalDegree ≤ d + 1 := by
    rintro (_ | i)
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [totalDegree_one]
        exact Nat.zero_le _
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, add_comm]
        exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans hf) 1
    · exact ((totalDegree_rename_le _ _).trans (hf' i)).trans (Nat.le_succ d)
  obtain ⟨g, hg, h1⟩ := hD K L P hP fun ⟨x, hx⟩ => by
    have h2 : aeval (x ∘ some) f = 0 := h _ fun i => by
      have h3 := hx (some i)
      rwa [show P (some i) = rename some (f' i) from rfl, aeval_rename] at h3
    have h3 := hx none
    rw [show P none = 1 - X none * rename some f from rfl, map_sub, map_mul, aeval_rename, h2,
      mul_zero, sub_zero, map_one] at h3
    exact one_ne_zero h3
  let j := algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hjf : j f ≠ 0 := fun h => hf0 (hj (h.trans (map_zero j).symm))
  let θ := eval₂Hom (j.comp C) fun o : Option (Fin n) => o.elim (j f)⁻¹ fun s => j (X s)
  have hθ : ∀ p : MvPolynomial (Fin n) K, θ (rename some p) = j p := fun p => by
    have h2 : θ.comp (rename some : MvPolynomial (Fin n) K →ₐ[K] _).toRingHom = j := by
      refine ringHom_ext (fun a => ?_) fun s => ?_
      · simp [θ]
      · simp [θ]
    exact RingHom.congr_fun h2 p
  have h2 : θ (P none) = 0 := by
    rw [show P none = 1 - X none * rename some f from rfl, map_sub, map_mul, hθ, map_one,
      show θ (X none) = (j f)⁻¹ from eval₂Hom_X' _ _ _, inv_mul_cancel₀ hjf, sub_self]
  refine ⟨fun i => acfmClear (max 1 D) f (g (some i)),
    fun i => acfm_clear_degree hf ((hg _).trans (le_max_right _ _)), hj ?_⟩
  have h3 := congrArg θ h1
  rw [map_sum, map_one, Fintype.sum_option, map_mul, h2, mul_zero, zero_add] at h3
  rw [map_pow, map_sum, ← mul_one (j f ^ max 1 D), ← h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, acfm_clear_eq j f hjf _ ((hg _).trans (le_max_right _ _)),
    show P (some i) = rename some (f' i) from rfl, hθ, ← mul_assoc]
  rfl

end Math3.F8
