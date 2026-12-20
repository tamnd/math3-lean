/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.WellQuasiOrder
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Lasker
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Math3.Core

/-!
# A4 Chapter 11: Noetherian Rings

The statements of Chapter 11 of A4 Rings. The three conditions on a Noetherian module are
`monotone_stabilizes_iff_noetherian`, `set_has_maximal_iff_noetherian` and `isNoetherian_def`.
The Hilbert basis theorem is `Polynomial.isNoetherianRing`, the membership test for a monomial
ideal is `MvPolynomial.mem_ideal_span_monomial_image`, Dickson's lemma is the well quasi-order of
`ℕ^n`, and the Lasker-Noether theorem is `Submodule.isLasker`.

The standard monomials of a monomial ideal, the ideal of leading monomials, the irreducible
components of a variety and the primary ideals of `ℤ` are not stated here. These are
`prop:noeth-standard-basis`, `prop:noeth-leading-terms`, `prop:noeth-components` and
`prop:noeth-primary-z`.
-/

namespace Math3.A4

open Polynomial

/-! ### The ascending chain condition -/

section Chains

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- An `R`-module `M` satisfies the ascending chain condition when every ascending chain of
submodules of `M` stops. A ring `R` satisfies it when `R` does as an `R`-module.

In Lean: an ascending chain is a monotone map `ℕ →o Submodule R M`. For a ring, take `M = R`. -/
@[book "def:noeth-acc"]
def SatisfiesACC : Prop :=
  ∀ f : ℕ →o Submodule R M, ∃ n, ∀ m, n ≤ m → f n = f m

/-- For an `R`-module `M` the following are equivalent.

1. `M` satisfies the ascending chain condition.
2. Every nonempty set of submodules of `M` has a maximal element.
3. Every submodule of `M` is finitely generated. -/
@[book "thm:noeth-equivalent"]
theorem noeth_equivalent :
    List.TFAE [SatisfiesACC R M,
      ∀ a : Set (Submodule R M), a.Nonempty → ∃ N ∈ a, ∀ I ∈ a, ¬N < I,
      ∀ N : Submodule R M, N.FG] := by
  tfae_have 1 ↔ 3 := monotone_stabilizes_iff_noetherian.trans isNoetherian_def
  tfae_have 2 ↔ 3 := set_has_maximal_iff_noetherian.trans isNoetherian_def
  tfae_finish

/-- An `R`-module is a Noetherian module when it satisfies the three conditions of
`noeth_equivalent`.

In Lean: this is Mathlib's `IsNoetherian R M`. By `isNoetherian_def` it says that every submodule
is finitely generated, and by `noeth_equivalent` this is each of the three conditions. -/
@[book "def:noeth-noetherian-module"]
abbrev NoethModule : Prop :=
  IsNoetherian R M

/-- A ring `R` is a Noetherian ring when it is a Noetherian module over itself.

In Lean: this is Mathlib's `IsNoetherianRing R`, which is `IsNoetherian R R`. -/
@[book "def:noeth-noetherian-ring"]
abbrev NoethRing : Prop :=
  IsNoetherianRing R

end Chains

/-- Every field and every principal ideal domain is a Noetherian ring. So are `ℤ`, `F[x]` for a
field `F`, the Gaussian integers `ℤ[i]`, and the rings `ℤ/n`. -/
@[book "prop:noeth-pid"]
theorem noeth_pid :
    (∀ (K : Type) [Field K], IsNoetherianRing K) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R], IsNoetherianRing R) ∧
    IsNoetherianRing ℤ ∧ (∀ (F : Type) [Field F], IsNoetherianRing F[X]) ∧
    IsNoetherianRing GaussianInt ∧ ∀ n : ℕ, IsNoetherianRing (ZMod n) :=
  ⟨fun _ _ => inferInstance, fun _ _ _ _ => inferInstance, inferInstance,
    fun _ _ => inferInstance, inferInstance,
    fun n => isNoetherianRing_of_surjective ℤ (ZMod n) (Int.castRingHom (ZMod n))
      ZMod.intCast_surjective⟩

/-! ### Noetherian modules -/

section Modules

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Let `N` be a submodule of an `R`-module `M`. Then `M` is Noetherian exactly when `N` and
`M/N` are Noetherian. -/
@[book "prop:noeth-module-extension"]
theorem noeth_module_extension (N : Submodule R M) :
    IsNoetherian R M ↔ IsNoetherian R N ∧ IsNoetherian R (M ⧸ N) :=
  isNoetherian_iff_submodule_quotient N

/-- A direct sum `M_1 ⊕ ⋯ ⊕ M_n` of Noetherian modules is Noetherian. If `R` is a Noetherian ring,
then `R^n` is a Noetherian module.

In Lean: the finite direct sum is the product `∀ i, M i` over a finite index type. -/
@[book "cor:noeth-direct-sum"]
theorem noeth_direct_sum {ι : Type*} [Finite ι] (N : ι → Type*) [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (N i)] [∀ i, IsNoetherian R (N i)] :
    IsNoetherian R (∀ i, N i) ∧ (IsNoetherianRing R → ∀ n : ℕ, IsNoetherian R (Fin n → R)) :=
  ⟨inferInstance, fun _ _ => inferInstance⟩

end Modules

section CommModules

variable {R : Type*} [CommRing R]

/-- Let `R` be a Noetherian ring. Every finitely generated `R`-module is Noetherian. So every
submodule of a finitely generated `R`-module is finitely generated. -/
@[book "prop:noeth-fg-module"]
theorem noeth_fg_module [IsNoetherianRing R] (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    IsNoetherian R M ∧ ∀ N : Submodule R M, N.FG :=
  ⟨inferInstance, fun N => IsNoetherian.noetherian N⟩

/-- Let `R` be a Noetherian ring and `I` an ideal. Then `R/I` is a Noetherian ring. If
`φ : R → S` is an onto ring homomorphism, then `S` is Noetherian. -/
@[book "prop:noeth-quotient"]
theorem noeth_quotient [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (R ⧸ I) ∧
      ∀ (S : Type*) [CommRing S] (φ : R →+* S), Function.Surjective φ → IsNoetherianRing S :=
  ⟨inferInstance, fun S _ φ hφ => isNoetherianRing_of_surjective R S φ hφ⟩

/-! ### The Hilbert basis theorem -/

/-- For an ideal `I` of `R[x]`, `L_d(I)` is the set of the leading coefficients of the
polynomials in `I` of degree `d`, together with `0`. -/
def leadingSet (I : Ideal R[X]) (d : ℕ) : Set R :=
  {0} ∪ {a | ∃ f ∈ I, f.degree = d ∧ f.leadingCoeff = a}

/-- `L_d(I)` is the ideal `Ideal.leadingCoeffNth I d` of the leading coefficients of the
polynomials in `I` of degree at most `d`. -/
theorem leadingSet_eq (I : Ideal R[X]) (d : ℕ) :
    leadingSet I d = (I.leadingCoeffNth d : Set R) := by
  ext x
  simp only [leadingSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    SetLike.mem_coe, Ideal.mem_leadingCoeffNth]
  constructor
  · rintro (rfl | ⟨f, hf, hdeg, rfl⟩)
    · exact ⟨0, I.zero_mem, by simp, leadingCoeff_zero⟩
    · exact ⟨f, hf, hdeg.le, rfl⟩
  · rintro ⟨p, hp, hdeg, rfl⟩
    by_cases hx : p.leadingCoeff = 0
    · exact Or.inl hx
    · right
      have : Nontrivial R := ⟨⟨p.leadingCoeff, 0, hx⟩⟩
      have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mp hx
      have hnat : p.natDegree ≤ d := natDegree_le_iff_degree_le.mpr hdeg
      refine ⟨p * X ^ (d - p.natDegree), I.mul_mem_right _ hp, ?_, leadingCoeff_mul_X_pow⟩
      have hq0 : p * X ^ (d - p.natDegree) ≠ 0 := by
        rw [← leadingCoeff_ne_zero, leadingCoeff_mul_X_pow]
        exact hx
      rw [degree_eq_natDegree hq0, natDegree_mul_X_pow _ hp0]
      exact_mod_cast (by omega : p.natDegree + (d - p.natDegree) = d)

/-- Each `L_d(I)` is an ideal of `R`, and `L_0(I) ⊆ L_1(I) ⊆ L_2(I) ⊆ ⋯`. -/
@[book "lem:noeth-leading"]
theorem noeth_leading (I : Ideal R[X]) :
    (∀ d : ℕ, ∃ J : Ideal R, (J : Set R) = leadingSet I d) ∧
      ∀ d : ℕ, leadingSet I d ⊆ leadingSet I (d + 1) := by
  refine ⟨fun d => ⟨I.leadingCoeffNth d, (leadingSet_eq I d).symm⟩, fun d => ?_⟩
  rw [leadingSet_eq, leadingSet_eq]
  exact Ideal.leadingCoeffNth_mono I (Nat.le_succ d)

/-- If `R` is a Noetherian ring, then `R[x]` is a Noetherian ring. -/
@[book "thm:noeth-hilbert-basis"]
theorem noeth_hilbert_basis [IsNoetherianRing R] : IsNoetherianRing R[X] :=
  Polynomial.isNoetherianRing

/-- If `R` is Noetherian, then so is `R[x_1, …, x_n]`. In particular `F[x_1, …, x_n]` for a field
`F` and `ℤ[x_1, …, x_n]` are Noetherian, and so is every quotient of these rings. -/
@[book "cor:noeth-polynomials"]
theorem noeth_polynomials [IsNoetherianRing R] (n : ℕ) :
    IsNoetherianRing (MvPolynomial (Fin n) R) ∧
    (∀ (F : Type) [Field F], IsNoetherianRing (MvPolynomial (Fin n) F)) ∧
    IsNoetherianRing (MvPolynomial (Fin n) ℤ) ∧
    ∀ I : Ideal (MvPolynomial (Fin n) R), IsNoetherianRing (MvPolynomial (Fin n) R ⧸ I) :=
  ⟨inferInstance, fun _ _ => inferInstance, inferInstance, fun _ => inferInstance⟩

end CommModules

/-! ### Monomial ideals and Dickson's lemma -/

section Monomials

variable {F : Type*} [Field F] {n : ℕ}

/-- A monomial ideal of `F[x_1, …, x_n]` is an ideal generated by a set of monomials. The set may
be infinite.

In Lean: the monomial `x^α` is `MvPolynomial.monomial α 1`, for an exponent `α : Fin n →₀ ℕ`. -/
@[book "def:noeth-monomial-ideal"]
def IsMonomialIdeal (I : Ideal (MvPolynomial (Fin n) F)) : Prop :=
  ∃ S : Set (Fin n →₀ ℕ), I = Ideal.span ((fun α => MvPolynomial.monomial α (1 : F)) '' S)

/-- Let `I` be the ideal generated by a set `M` of monomials.

1. A monomial `x^β` lies in `I` exactly when some `x^α ∈ M` divides it.
2. A polynomial `f` lies in `I` exactly when each term of `f` lies in `I`.

In Lean: `M` is the set of the `x^α` for `α` in a set `S` of exponents, and `x^α ∣ x^β` is
`α ≤ β`. The terms of `f` are the `c_β x^β` for `β` in the support of `f`. -/
@[book "lem:noeth-monomial-membership"]
theorem noeth_monomial_membership (S : Set (Fin n →₀ ℕ)) :
    (∀ β : Fin n →₀ ℕ, MvPolynomial.monomial β (1 : F) ∈
        Ideal.span ((fun α => MvPolynomial.monomial α (1 : F)) '' S) ↔ ∃ α ∈ S, α ≤ β) ∧
    ∀ f : MvPolynomial (Fin n) F,
      f ∈ Ideal.span ((fun α => MvPolynomial.monomial α (1 : F)) '' S) ↔
        ∀ β ∈ f.support, MvPolynomial.monomial β (f.coeff β) ∈
          Ideal.span ((fun α => MvPolynomial.monomial α (1 : F)) '' S) := by
  classical
  refine ⟨fun β => ?_, fun f => ?_⟩
  · rw [MvPolynomial.mem_ideal_span_monomial_image]
    simp [MvPolynomial.support_monomial]
  · rw [MvPolynomial.mem_ideal_span_monomial_image]
    refine forall₂_congr fun β hβ => ?_
    have hc : f.coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
    rw [MvPolynomial.mem_ideal_span_monomial_image]
    simp [MvPolynomial.support_monomial, hc]

/-- 1. Let `I` be the ideal of `F[x_1, …, x_n]` generated by a set `M` of monomials. Then
   finitely many monomials of `M` generate `I`.
2. For every infinite sequence `α(1), α(2), …` in `ℕ^n` there are indices `i < j` with
   `α(i) ≤ α(j)`.

In Lean: in part 1, `M` is the set of the `x^α` for `α` in a set `S` of exponents, and the finite
part is a finite subset `T` of `S`. -/
@[book "thm:noeth-dickson"]
theorem noeth_dickson :
    (∀ S : Set (Fin n →₀ ℕ), ∃ T ⊆ S, T.Finite ∧
      Ideal.span ((fun α => MvPolynomial.monomial α (1 : F)) '' T) =
        Ideal.span ((fun α => MvPolynomial.monomial α (1 : F)) '' S)) ∧
    ∀ α : ℕ → (Fin n → ℕ), ∃ i j, i < j ∧ α i ≤ α j := by
  refine ⟨fun S => ?_, fun α => wellQuasiOrdered_le α⟩
  set mono : (Fin n →₀ ℕ) → MvPolynomial (Fin n) F := fun α => MvPolynomial.monomial α 1
  have hinj : Function.Injective mono := fun a b h =>
    (MvPolynomial.monomial_left_inj one_ne_zero).mp h
  have hfg : (Ideal.span (mono '' S)).FG := IsNoetherian.noetherian _
  obtain ⟨t, hts, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  refine ⟨S ∩ mono ⁻¹' t, Set.inter_subset_left, ?_, ?_⟩
  · exact (t.finite_toSet.preimage hinj.injOn).subset Set.inter_subset_right
  · have himg : mono '' (S ∩ mono ⁻¹' t) = t := by
      ext p
      constructor
      · rintro ⟨a, ⟨-, ha⟩, rfl⟩
        exact ha
      · intro hp
        obtain ⟨a, ha, rfl⟩ := hts hp
        exact ⟨a, ⟨ha, hp⟩, rfl⟩
    rw [himg]
    exact hspan.symm

end Monomials

/-! ### Affine varieties -/

section Varieties

variable {F : Type*} [Field F] {n : ℕ}

/-- For a set `S` of polynomials in `F[x_1, …, x_n]`, the zero set of `S` is
`V(S) = {a ∈ F^n : f(a) = 0 for every f ∈ S}`. -/
@[book "def:noeth-variety"]
def zeroSet (S : Set (MvPolynomial (Fin n) F)) : Set (Fin n → F) :=
  {a | ∀ f ∈ S, MvPolynomial.eval a f = 0}

/-- An affine variety in `F^n` is a set of the form `V(S)`. -/
@[book "def:noeth-variety"]
def IsAffineVariety (V : Set (Fin n → F)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) F), V = zeroSet S

/-- For a set `X ⊆ F^n`, `I(X) = {f ∈ F[x_1, …, x_n] : f(a) = 0 for every a ∈ X}`. -/
@[book "def:noeth-variety"]
def vanishingSet (X : Set (Fin n → F)) : Set (MvPolynomial (Fin n) F) :=
  {f | ∀ a ∈ X, MvPolynomial.eval a f = 0}

/-- A point lies in `V(S)` exactly when the ideal generated by `S` lies in the kernel of the
evaluation at the point. -/
theorem mem_zeroSet_iff (S : Set (MvPolynomial (Fin n) F)) (a : Fin n → F) :
    a ∈ zeroSet S ↔ Ideal.span S ≤ RingHom.ker (MvPolynomial.eval a) := by
  rw [Ideal.span_le]
  rfl

/-- `V(S)` is the zero set of the ideal generated by `S`. -/
theorem zeroSet_span (S : Set (MvPolynomial (Fin n) F)) :
    zeroSet (Ideal.span S : Set (MvPolynomial (Fin n) F)) = zeroSet S := by
  ext a
  rw [mem_zeroSet_iff, mem_zeroSet_iff, Ideal.span_eq]

/-- Let `I` and `J` be ideals of `F[x_1, …, x_n]`. Then `V(I) ∪ V(J) = V(IJ)` and
`V(I) ∩ V(J) = V(I + J)`. The union and the intersection of two affine varieties are affine
varieties. -/
@[book "prop:noeth-variety-operations"]
theorem noeth_variety_operations (I J : Ideal (MvPolynomial (Fin n) F)) :
    zeroSet (I : Set (MvPolynomial (Fin n) F)) ∪ zeroSet (J : Set (MvPolynomial (Fin n) F)) =
      zeroSet ((I * J : Ideal _) : Set (MvPolynomial (Fin n) F)) ∧
    zeroSet (I : Set (MvPolynomial (Fin n) F)) ∩ zeroSet (J : Set (MvPolynomial (Fin n) F)) =
      zeroSet ((I ⊔ J : Ideal _) : Set (MvPolynomial (Fin n) F)) ∧
    ∀ V W : Set (Fin n → F), IsAffineVariety V → IsAffineVariety W →
      IsAffineVariety (V ∪ W) ∧ IsAffineVariety (V ∩ W) := by
  have hI : ∀ (K : Ideal (MvPolynomial (Fin n) F)) (a : Fin n → F),
      a ∈ zeroSet (K : Set (MvPolynomial (Fin n) F)) ↔ K ≤ RingHom.ker (MvPolynomial.eval a) :=
    fun K a => by rw [mem_zeroSet_iff, Ideal.span_eq]
  have hunion : ∀ I J : Ideal (MvPolynomial (Fin n) F),
      zeroSet (I : Set (MvPolynomial (Fin n) F)) ∪ zeroSet (J : Set (MvPolynomial (Fin n) F)) =
        zeroSet ((I * J : Ideal _) : Set (MvPolynomial (Fin n) F)) := by
    intro I J
    ext a
    rw [Set.mem_union, hI, hI, hI, (RingHom.ker_isPrime (MvPolynomial.eval a)).mul_le]
  have hinter : ∀ I J : Ideal (MvPolynomial (Fin n) F),
      zeroSet (I : Set (MvPolynomial (Fin n) F)) ∩ zeroSet (J : Set (MvPolynomial (Fin n) F)) =
        zeroSet ((I ⊔ J : Ideal _) : Set (MvPolynomial (Fin n) F)) := by
    intro I J
    ext a
    rw [Set.mem_inter_iff, hI, hI, hI, sup_le_iff]
  refine ⟨hunion I J, hinter I J, ?_⟩
  rintro V W ⟨S, rfl⟩ ⟨T, rfl⟩
  rw [← zeroSet_span S, ← zeroSet_span T]
  exact ⟨⟨_, hunion _ _⟩, ⟨_, hinter _ _⟩⟩

/-- An affine variety is the zero set of the polynomials that vanish on it: `V(I(V)) = V`. -/
theorem zeroSet_vanishingSet {V : Set (Fin n → F)} (hV : IsAffineVariety V) :
    zeroSet (vanishingSet V) = V := by
  obtain ⟨S, rfl⟩ := hV
  refine Set.Subset.antisymm (fun a ha f hf => ?_) fun a ha f hf => hf a ha
  exact ha f fun b hb => hb f hf

/-- 1. Every affine variety in `F^n` is `V(f_1, …, f_m)` for finitely many polynomials
   `f_1, …, f_m`.
2. Every descending chain `V_1 ⊇ V_2 ⊇ V_3 ⊇ ⋯` of affine varieties in `F^n` stops:
   `V_k = V_{k+1} = ⋯` for some `k`. -/
@[book "prop:noeth-varieties-stop"]
theorem noeth_varieties_stop :
    (∀ V : Set (Fin n → F), IsAffineVariety V →
      ∃ G : Finset (MvPolynomial (Fin n) F), V = zeroSet (G : Set (MvPolynomial (Fin n) F))) ∧
    ∀ V : ℕ → Set (Fin n → F), (∀ k, IsAffineVariety (V k)) → Antitone V →
      ∃ k, ∀ m, k ≤ m → V m = V k := by
  refine ⟨fun V ⟨S, hS⟩ => ?_, fun V hV hanti => ?_⟩
  · have hfg : (Ideal.span S).FG := IsNoetherian.noetherian _
    obtain ⟨G, -, hG⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
    refine ⟨G, ?_⟩
    rw [hS, ← zeroSet_span S, ← zeroSet_span (G : Set (MvPolynomial (Fin n) F))]
    exact congrArg (fun K : Ideal _ => zeroSet (K : Set (MvPolynomial (Fin n) F))) hG
  · let f : ℕ →o Ideal (MvPolynomial (Fin n) F) :=
      ⟨fun k => Ideal.span (vanishingSet (V k)), fun i j hij =>
        Ideal.span_mono fun g hg a ha => hg a (hanti hij ha)⟩
    obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
    refine ⟨k, fun m hm => ?_⟩
    rw [← zeroSet_vanishingSet (hV m), ← zeroSet_vanishingSet (hV k), ← zeroSet_span,
      ← zeroSet_span (vanishingSet (V k))]
    exact congrArg (fun K : Ideal _ => zeroSet (K : Set (MvPolynomial (Fin n) F))) (hk m hm).symm

end Varieties

/-! ### Factorization and primary decomposition -/

section Primary

variable {R : Type*} [CommRing R]

/-- Let `R` be a Noetherian domain. Every nonzero element of `R` that is not a unit is a product
of irreducible elements.

In Lean: the product is the product of a nonempty multiset of irreducible elements. -/
@[book "prop:noeth-factorization-exists"]
theorem noeth_factorization_exists [IsDomain R] [IsNoetherianRing R] (a : R) (ha : a ≠ 0)
    (hu : ¬IsUnit a) :
    ∃ f : Multiset R, f ≠ 0 ∧ (∀ b ∈ f, Irreducible b) ∧ f.prod = a := by
  obtain ⟨f, hf, u, hfu⟩ := WfDvdMonoid.exists_factors a ha
  rcases Multiset.empty_or_exists_mem f with rfl | ⟨b, hb⟩
  · rw [Multiset.prod_zero, one_mul] at hfu
    exact absurd (hfu ▸ u.isUnit) hu
  · obtain ⟨g, rfl⟩ := Multiset.exists_cons_of_mem hb
    refine ⟨(b * u) ::ₘ g, Multiset.cons_ne_zero, fun c hc => ?_, ?_⟩
    · rcases Multiset.mem_cons.mp hc with rfl | hc
      · exact (irreducible_mul_isUnit u.isUnit).mpr (hf b (Multiset.mem_cons_self b g))
      · exact hf c (Multiset.mem_cons_of_mem hc)
    · rw [Multiset.prod_cons, ← hfu, Multiset.prod_cons]
      ring

/-- Let `R` be a Noetherian ring and `I ≠ R` an ideal. Then `I` lies in a maximal ideal of `R`.

In Lean: Mathlib proves this for every ring, by Zorn's lemma. -/
@[book "prop:noeth-maximal-ideal"]
theorem noeth_maximal_ideal [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ M : Ideal R, M.IsMaximal ∧ I ≤ M :=
  Ideal.exists_le_maximal I hI

/-- An ideal `Q ≠ R` of a ring `R` is a primary ideal if `ab ∈ Q` and `a ∉ Q` imply `b^n ∈ Q` for
some `n ≥ 1`.

In Lean: by `isPrimaryIdeal_iff`, this is Mathlib's `Ideal.IsPrimary`. -/
@[book "def:noeth-primary"]
def IsPrimaryIdeal (Q : Ideal R) : Prop :=
  Q ≠ ⊤ ∧ ∀ a b : R, a * b ∈ Q → a ∉ Q → ∃ n : ℕ, 1 ≤ n ∧ b ^ n ∈ Q

/-- The primary ideals of the book are the primary ideals of Mathlib. -/
theorem isPrimaryIdeal_iff (Q : Ideal R) : IsPrimaryIdeal Q ↔ Q.IsPrimary := by
  rw [Ideal.isPrimary_iff]
  refine and_congr_right fun hQ => ⟨fun h x y hxy => ?_, fun h a b hab ha => ?_⟩
  · by_cases hx : x ∈ Q
    · exact Or.inl hx
    · obtain ⟨n, -, hn⟩ := h x y hxy hx
      exact Or.inr (Ideal.mem_radical_iff.mpr ⟨n, hn⟩)
  · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ((h hab).resolve_left ha)
    refine ⟨n, Nat.one_le_iff_ne_zero.mpr fun h0 => hQ ?_, hn⟩
    rw [h0, pow_zero] at hn
    exact (Ideal.eq_top_iff_one Q).mpr hn

/-- If `Q` is a primary ideal, then `√Q` is a prime ideal, and it is the smallest prime ideal
that contains `Q`. -/
@[book "prop:noeth-primary-radical"]
theorem noeth_primary_radical {Q : Ideal R} (hQ : IsPrimaryIdeal Q) :
    Q.radical.IsPrime ∧ Q ≤ Q.radical ∧
      ∀ P : Ideal R, P.IsPrime → Q ≤ P → Q.radical ≤ P :=
  ⟨Ideal.isPrime_radical ((isPrimaryIdeal_iff Q).mp hQ), Ideal.le_radical,
    fun _ hP h => (Ideal.radical_mono h).trans hP.radical.le⟩

/-- Let `R` be a Noetherian ring. Every ideal `I ≠ R` is an intersection of finitely many primary
ideals: `I = Q_1 ∩ Q_2 ∩ ⋯ ∩ Q_r`.

In Lean: the intersection is the infimum of a nonempty finite set of ideals. -/
@[book "thm:noeth-lasker-noether"]
theorem noeth_lasker_noether [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ s : Finset (Ideal R), s.Nonempty ∧ s.inf id = I ∧ ∀ Q ∈ s, IsPrimaryIdeal Q := by
  obtain ⟨s, hs, hprim⟩ := Submodule.isLasker R R I
  refine ⟨s, ?_, hs, fun Q hQ => (isPrimaryIdeal_iff Q).mpr (hprim hQ)⟩
  rcases s.eq_empty_or_nonempty with rfl | h
  · exact absurd (hs.symm.trans Finset.inf_empty) hI
  · exact h

end Primary

/-! ### Artinian rings -/

section Artinian

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- A module is Artinian if every descending chain of submodules stops.

In Lean: a descending chain is an antitone sequence `ℕ → Submodule R M`. -/
@[book "def:noeth-artinian"]
def SatisfiesDCC : Prop :=
  ∀ N : ℕ → Submodule R M, Antitone N → ∃ n, ∀ m, n ≤ m → N m = N n

/-- A ring `R` is an Artinian ring if every descending chain of ideals
`I_1 ⊇ I_2 ⊇ I_3 ⊇ ⋯` stops: there is an `n` with `I_m = I_n` for all `m ≥ n`. -/
@[book "def:noeth-artinian"]
abbrev ArtinianRingBook : Prop :=
  SatisfiesDCC R R

/-- The Artinian modules of the book are the Artinian modules of Mathlib. -/
theorem satisfiesDCC_iff : SatisfiesDCC R M ↔ IsArtinian R M := by
  rw [← monotone_stabilizes_iff_artinian]
  constructor
  · intro h f
    obtain ⟨n, hn⟩ := h (fun k => OrderDual.ofDual (f k)) fun i j hij => f.monotone hij
    exact ⟨n, fun m hm => (hn m hm).symm⟩
  · intro h N hN
    obtain ⟨n, hn⟩ := h ⟨fun k => OrderDual.toDual (N k), fun i j hij => hN hij⟩
    exact ⟨n, fun m hm => (hn m hm).symm⟩

/-- Let `R` be an Artinian domain. Then `R` is a field. -/
@[book "prop:noeth-artinian-domain"]
theorem noeth_artinian_domain [IsDomain R] (h : ArtinianRingBook R) : IsField R := by
  have : IsArtinianRing R := (satisfiesDCC_iff R R).mp h
  exact IsArtinianRing.isField_of_isDomain R

/-- 1. Every finite ring is Artinian and Noetherian.
2. Let `F` be a field and `R` a ring that contains `F` as a subring and has finite dimension as a
   vector space over `F`. Then `R` is Artinian and Noetherian. In particular `F[x]/(f)` is
   Artinian and Noetherian for every nonzero `f ∈ F[x]`.

In Lean: `R` contains `F` through an algebra map `F → R`. -/
@[book "prop:noeth-artinian-examples"]
theorem noeth_artinian_examples :
    (∀ (S : Type) [CommRing S] [Finite S], IsArtinianRing S ∧ IsNoetherianRing S) ∧
    (∀ (F S : Type) [Field F] [CommRing S] [Algebra F S] [FiniteDimensional F S],
      IsArtinianRing S ∧ IsNoetherianRing S) ∧
    ∀ (F : Type) [Field F] (f : F[X]), f ≠ 0 →
      IsArtinianRing (F[X] ⧸ Ideal.span {f}) ∧ IsNoetherianRing (F[X] ⧸ Ideal.span {f}) := by
  have hfin : ∀ (F S : Type) [Field F] [CommRing S] [Algebra F S] [FiniteDimensional F S],
      IsArtinianRing S ∧ IsNoetherianRing S := by
    intro F S _ _ _ _
    exact ⟨IsArtinianRing.of_finite F S, isNoetherian_of_tower F inferInstance⟩
  refine ⟨fun S _ _ => ⟨isArtinian_of_finite, inferInstance⟩, hfin, fun F _ f hf => ?_⟩
  have hu : IsUnit (C (f.leadingCoeff)⁻¹) :=
    isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hf)).isUnit
  have hspan : Ideal.span {f * C (f.leadingCoeff)⁻¹} = Ideal.span {f} :=
    Ideal.span_singleton_mul_right_unit hu f
  have hmon : (f * C (f.leadingCoeff)⁻¹).Monic := monic_mul_leadingCoeff_inv hf
  have : Module.Finite F (F[X] ⧸ Ideal.span {f * C (f.leadingCoeff)⁻¹}) := hmon.finite_quotient
  have : Module.Finite F (F[X] ⧸ Ideal.span {f}) :=
    Module.Finite.equiv (Ideal.quotientEquivAlgOfEq F hspan).toLinearEquiv
  exact hfin F _

end Artinian

end Math3.A4
