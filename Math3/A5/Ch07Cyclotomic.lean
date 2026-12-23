/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.RootsOfUnity.Complex
import Math3.Core

/-!
# A5 Galois Theory, Chapter 7: cyclotomic extensions

This file states the chapter on cyclotomic extensions. It covers:

* roots of unity and the cyclic group they form;
* cyclotomic fields and cyclotomic polynomials, the product formula and integer coefficients;
* the irreducibility of $\Phi_n$ and the Galois group of $\mathbb{Q}(\zeta_n)$;
* Gauss periods and abelian extensions;
* cyclotomic polynomials modulo a prime and primes congruent to 1 modulo $n$.

Not stated here: the coefficients of $\Phi_{105}$, composites and intersections of cyclotomic
fields, the subfields given by Gauss periods, the periods of 17, the Gauss-Wantzel theorem, the
quadratic subfield, quadratic fields inside cyclotomic fields, and the Kronecker-Weber theorem.
The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u v

open Polynomial Module IntermediateField

namespace Math3.A5

/-- **Roots of unity form a cyclic group.** Let $F$ be a field and $n \geq 1$. The $n$-th roots
of unity in $F$ form a cyclic group, and its order divides $n$.

1. If the characteristic of $F$ does not divide $n$ and $x^n - 1$ splits over $F$, then the
   group has exactly $n$ elements.
2. If $F$ has characteristic $p$ and $n = p^k m$ with $p \nmid m$, then the $n$-th roots of
   unity are the $m$-th roots of unity.

In Lean: the group is `rootsOfUnity n F`. In part 1 the condition on the characteristic is
$(n : F) \neq 0$; part 2 holds for every $m$. -/
@[book "prop:cycl-roots-cyclic"]
theorem cycl_roots_cyclic (F : Type u) [Field F] (n : ℕ) [NeZero n] :
    (IsCyclic (rootsOfUnity n F) ∧ Nat.card (rootsOfUnity n F) ∣ n) ∧
      ((n : F) ≠ 0 → (X ^ n - 1 : F[X]).Splits → Nat.card (rootsOfUnity n F) = n) ∧
      (∀ (p : ℕ) [Fact p.Prime] [CharP F p] (k m : ℕ),
        rootsOfUnity (p ^ k * m) F = rootsOfUnity m F) := by
  refine ⟨⟨inferInstance, ?_⟩, fun hn hspl => ?_, fun p _ _ k m => ?_⟩
  · rw [← IsCyclic.exponent_eq_card]
    exact Monoid.exponent_dvd.mpr fun g =>
      orderOf_dvd_of_pow_eq_one (Subtype.ext ((mem_rootsOfUnity n g.1).mp g.2))
  · have hsep : (X ^ n - C (1 : F)).Separable := separable_X_pow_sub_C 1 hn one_ne_zero
    have hspl' : (X ^ n - C (1 : F)).Splits := by rwa [C_1]
    have hcard : (nthRoots n (1 : F)).card = n := by
      rw [nthRoots, ← hspl'.natDegree_eq_card_roots, natDegree_X_pow_sub_C]
    have hnd : (nthRoots n (1 : F)).Nodup := nodup_roots hsep
    classical
    rw [Nat.card_congr (rootsOfUnityEquivNthRoots F n),
      Nat.card_congr (Equiv.subtypeEquivRight fun x => Multiset.mem_toFinset.symm),
      Nat.card_eq_fintype_card, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnd, hcard]
  · ext ζ
    exact mem_rootsOfUnity_prime_pow_mul_iff F p k m

/-- **Cyclotomic field.** Let $n \geq 1$ and $\zeta_n = e^{2\pi i/n}$. The cyclotomic field of
level $n$ is $\mathbb{Q}(\zeta_n) \subset \mathbb{C}$.

In Lean: an intermediate field of $\mathbb{C}/\mathbb{Q}$. -/
@[book "def:cycl-cyclotomic-field"]
noncomputable def cyclotomicFieldBook (n : ℕ) : IntermediateField ℚ ℂ :=
  ℚ⟮Complex.exp (2 * Real.pi * Complex.I / n)⟯

/-- The cyclotomic field of the book is a cyclotomic extension in the sense of Mathlib. -/
theorem cycl_cyclotomic_field (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (cyclotomicFieldBook n) :=
  (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).intermediateField_adjoin_isCyclotomicExtension ℚ

/-- The root of unity $\zeta_n$ as an element of the cyclotomic field. -/
noncomputable def cyclotomicZetaBook (n : ℕ) : cyclotomicFieldBook n :=
  AdjoinSimple.gen ℚ (Complex.exp (2 * Real.pi * Complex.I / n))

/-- **Cyclotomic polynomial.** Let $n \geq 1$. The $n$-th cyclotomic polynomial is
$\Phi_n(x) = \prod (x - \zeta_n^a)$ over $1 \leq a \leq n$ with $\gcd(a, n) = 1$, the product of
$x - \zeta$ over the primitive $n$-th roots of unity $\zeta$ in $\mathbb{C}$.

In Lean: the product over `primitiveRoots n ℂ`. -/
@[book "def:cycl-cyclotomic-polynomial"]
noncomputable def cyclotomicPolyBook (n : ℕ) : ℂ[X] :=
  ∏ μ ∈ primitiveRoots n ℂ, (X - C μ)

/-- The cyclotomic polynomial of the book is `Polynomial.cyclotomic n ℂ`. -/
theorem cycl_cyclotomic_polynomial {n : ℕ} (hn : n ≠ 0) :
    cyclotomicPolyBook n = cyclotomic n ℂ :=
  (cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n hn)).symm

/-- **The product formula.** For every $n \geq 1$, $x^n - 1 = \prod_{d \mid n} \Phi_d(x)$.

In Lean: `Polynomial.prod_cyclotomic_eq_X_pow_sub_one`. -/
@[book "prop:cycl-product"]
theorem cycl_product {n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors, cyclotomicPolyBook d = X ^ n - 1 := by
  rw [Finset.prod_congr rfl fun d hd =>
    cycl_cyclotomic_polynomial (Nat.pos_of_mem_divisors hd).ne']
  exact prod_cyclotomic_eq_X_pow_sub_one hn ℂ

/-- **Cyclotomic polynomials have integer coefficients.** For every $n \geq 1$, $\Phi_n$ is a
monic polynomial in $\mathbb{Z}[x]$.

In Lean: $\Phi_n$ is the image of the monic `Polynomial.cyclotomic n ℤ`. -/
@[book "thm:cycl-integer-coeffs"]
theorem cycl_integer_coeffs {n : ℕ} (hn : n ≠ 0) :
    ∃ g : ℤ[X], g.Monic ∧ g.map (Int.castRingHom ℂ) = cyclotomicPolyBook n :=
  ⟨cyclotomic n ℤ, cyclotomic.monic n ℤ, by
    rw [map_cyclotomic_int, cycl_cyclotomic_polynomial hn]⟩

/-- **Cyclotomic polynomials are irreducible.** For every $n \geq 1$ the polynomial $\Phi_n$ is
irreducible over $\mathbb{Q}$. So $\Phi_n$ is the minimal polynomial of each primitive $n$-th
root of unity, and $[\mathbb{Q}(\zeta_n) : \mathbb{Q}] = \varphi(n)$.

In Lean: $\Phi_n$ over $\mathbb{Q}$ is `Polynomial.cyclotomic n ℚ`, whose image in
$\mathbb{C}[x]$ is the polynomial of the book. -/
@[book "thm:cycl-irreducible"]
theorem cycl_irreducible {n : ℕ} (hn : 0 < n) :
    (cyclotomic n ℚ).map (algebraMap ℚ ℂ) = cyclotomicPolyBook n ∧
      Irreducible (cyclotomic n ℚ) ∧
      (∀ μ : ℂ, IsPrimitiveRoot μ n → minpoly ℚ μ = cyclotomic n ℚ) ∧
      finrank ℚ (cyclotomicFieldBook n) = n.totient := by
  have hx := Complex.isPrimitiveRoot_exp n hn.ne'
  refine ⟨by rw [map_cyclotomic, cycl_cyclotomic_polynomial hn.ne'],
    cyclotomic.irreducible_rat hn, fun μ hμ => (cyclotomic_eq_minpoly_rat hμ hn).symm, ?_⟩
  rw [cyclotomicFieldBook, adjoin.finrank (hx.isIntegral hn).tower_top,
    ← cyclotomic_eq_minpoly_rat hx hn, natDegree_cyclotomic]

/-- **The Galois group of a cyclotomic field.** Let $n \geq 1$ and $\zeta = \zeta_n$. For each
$a$ with $\gcd(a, n) = 1$ there is exactly one $\sigma_a \in
\operatorname{Gal}(\mathbb{Q}(\zeta)/\mathbb{Q})$ with $\sigma_a(\zeta) = \zeta^a$. The map
$a \bmod n \mapsto \sigma_a$ is an isomorphism
$(\mathbb{Z}/n\mathbb{Z})^\times \to \operatorname{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q})$. In
particular the group is abelian of order $\varphi(n)$.

In Lean: the isomorphism is the inverse of `IsCyclotomicExtension.autEquivPow`; the first
conjunct says that $e(a)$ is the only automorphism with $\sigma(\zeta) = \zeta^a$. -/
@[book "thm:cycl-galois-group"]
theorem cycl_galois_group (n : ℕ) [NeZero n] :
    ∃ e : (ZMod n)ˣ ≃* (cyclotomicFieldBook n ≃ₐ[ℚ] cyclotomicFieldBook n),
      (∀ (a : (ZMod n)ˣ) (σ : cyclotomicFieldBook n ≃ₐ[ℚ] cyclotomicFieldBook n),
        σ (cyclotomicZetaBook n) = cyclotomicZetaBook n ^ (a : ZMod n).val ↔ σ = e a) ∧
      (∀ σ τ : cyclotomicFieldBook n ≃ₐ[ℚ] cyclotomicFieldBook n, σ * τ = τ * σ) ∧
      Nat.card (cyclotomicFieldBook n ≃ₐ[ℚ] cyclotomicFieldBook n) = n.totient := by
  have hx := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have : IsCyclotomicExtension {n} ℚ (cyclotomicFieldBook n) := cycl_cyclotomic_field n
  have hz : IsPrimitiveRoot (cyclotomicZetaBook n) n :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hx
  have hirr := cyclotomic.irreducible_rat (NeZero.pos n)
  set f := IsCyclotomicExtension.autEquivPow (cyclotomicFieldBook n) hirr
  have hspec : ∀ σ, σ (cyclotomicZetaBook n) = cyclotomicZetaBook n ^ (f σ : ZMod n).val :=
    fun σ => IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one _ hirr σ hz.pow_eq_one
  refine ⟨f.symm, fun a σ => ⟨fun h => ?_, fun h => ?_⟩, fun σ τ => ?_, ?_⟩
  · rw [MulEquiv.eq_symm_apply]
    rw [hspec σ] at h
    exact Units.ext (ZMod.val_injective n (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))
  · rw [h, hspec, MulEquiv.apply_symm_apply]
  · exact f.injective (by rw [map_mul, map_mul, mul_comm])
  · rw [← Nat.card_congr f.symm.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

open scoped Classical in
/-- **Gauss period.** Let $f \mid p - 1$, and let $H$ be the subgroup of order $f$ of
$(\mathbb{Z}/p\mathbb{Z})^\times$. For $a$ prime to $p$, the Gauss period of length $f$ through
$a$ is $\eta_a = \sum_{h \in H} \zeta^{ah}$.

In Lean: $H$ is any subgroup of $(\mathbb{Z}/p\mathbb{Z})^\times$, $\zeta = e^{2\pi i/p}$ and
$\zeta^{ah}$ is $\zeta$ to the power of the residue of $ah$. -/
@[book "def:cycl-gauss-period"]
noncomputable def gaussPeriodBook (p : ℕ) [Fact p.Prime] (H : Subgroup (ZMod p)ˣ)
    (a : ZMod p) : ℂ :=
  ∑ h : H, Complex.exp (2 * Real.pi * Complex.I / p) ^ (a * ((h : (ZMod p)ˣ) : ZMod p)).val

/-- **Abelian extension.** A finite Galois extension $L/K$ is an abelian extension when its
Galois group $\operatorname{Gal}(L/K)$ is abelian.

In Lean: finite, Galois, and any two automorphisms commute. -/
@[book "def:cycl-abelian-extension"]
def IsAbelianExtBook (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] : Prop :=
  FiniteDimensional K L ∧ IsGalois K L ∧ ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ

/-- The book's abelian extensions are the finite ones of Mathlib's `IsAbelianGalois`. -/
theorem cycl_abelian_extension (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] :
    IsAbelianExtBook K L ↔ FiniteDimensional K L ∧ IsAbelianGalois K L := by
  constructor
  · rintro ⟨hf, hg, hc⟩
    exact ⟨hf, { toIsGalois := hg, toIsMulCommutative := ⟨⟨hc⟩⟩ }⟩
  · rintro ⟨hf, ha⟩
    exact ⟨hf, ha.toIsGalois, fun σ τ => ha.is_comm.comm σ τ⟩

/-- **Cyclotomic polynomials modulo a prime.** Let $q$ be a prime with $q \nmid n$, and let $e$
be the order of $q$ modulo $n$. Then $\bar\Phi_n$ is a product of $\varphi(n)/e$ distinct monic
irreducible polynomials in $\mathbb{F}_q[x]$, each of degree $e$. In particular:

1. $\bar\Phi_n$ is a product of linear factors exactly when $q \equiv 1 \pmod n$;
2. $\bar\Phi_n$ is irreducible exactly when $q$ generates $(\mathbb{Z}/n\mathbb{Z})^\times$.

In Lean: $e$ is `orderOf (q : ZMod n)`, and the factors form a finite set, so they are
distinct. The proof uses `Polynomial.natDegree_of_mem_normalizedFactors_cyclotomic` and
`Polynomial.normalizedFactors_cyclotomic_card`.
Partial: The two special cases 1 and 2 are left out. -/
@[book "thm:cycl-mod-q"]
theorem cycl_mod_q {n q : ℕ} [Fact q.Prime] (hqn : ¬q ∣ n) :
    ∃ s : Finset (ZMod q)[X], (∀ g ∈ s, g.Monic ∧ Irreducible g ∧
        g.natDegree = orderOf (q : ZMod n)) ∧
      s.card = n.totient / orderOf (q : ZMod n) ∧ cyclotomic n (ZMod q) = ∏ g ∈ s, g := by
  classical
  have hq : q.Prime := Fact.out
  have hcop : q.Coprime n := hq.coprime_iff_not_dvd.mpr hqn
  have hK : Fintype.card (ZMod q) = q ^ 1 := by rw [ZMod.card, pow_one]
  have he : orderOf (ZMod.unitOfCoprime (q ^ 1) (hcop.pow_left 1)) = orderOf (q : ZMod n) := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime, pow_one]
  have hn0 : NeZero (n : ZMod q) := ⟨fun h => hqn ((ZMod.natCast_eq_zero_iff n q).mp h)⟩
  have hc0 : cyclotomic n (ZMod q) ≠ 0 := cyclotomic_ne_zero n (ZMod q)
  have hnodup := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hc0).mp
    (squarefree_cyclotomic n (ZMod q))
  have hmem : ∀ g ∈ (UniqueFactorizationMonoid.normalizedFactors (cyclotomic n (ZMod q))).toFinset,
      g.Monic ∧ Irreducible g ∧ g.natDegree = orderOf (q : ZMod n) := by
    intro g hg
    rw [Multiset.mem_toFinset] at hg
    have hi := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
    refine ⟨(normalize_eq_self_iff_monic hi.ne_zero).mp
      (UniqueFactorizationMonoid.normalize_normalized_factor g hg), hi, ?_⟩
    rw [natDegree_of_mem_normalizedFactors_cyclotomic hK hcop.symm.symm hg, he]
  refine ⟨_, hmem, by rw [normalizedFactors_cyclotomic_card hK hcop, he], ?_⟩
  have hprod : Associated
      (∏ g ∈ (UniqueFactorizationMonoid.normalizedFactors (cyclotomic n (ZMod q))).toFinset, g)
      (cyclotomic n (ZMod q)) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup,
      Multiset.map_id']
    exact UniqueFactorizationMonoid.prod_normalizedFactors hc0
  exact (eq_of_monic_of_associated (monic_prod_of_monic _ _ fun g hg => (hmem g hg).1)
    (cyclotomic.monic n (ZMod q)) hprod).symm

/-- **Primes congruent to 1 modulo n.**

1. Let $a$ be an integer and $q$ a prime with $q \nmid n$. If $q$ divides $\Phi_n(a)$, then
   $q \equiv 1 \pmod n$.
2. For every $n \geq 1$ there are infinitely many primes $q \equiv 1 \pmod n$.

In Lean: $\Phi_n$ is `Polynomial.cyclotomic n ℤ`; part 2 is `Nat.exists_prime_gt_modEq_one`. -/
@[book "prop:cycl-primes-1-mod-n"]
theorem cycl_primes_1_mod_n {n : ℕ} (hn : 0 < n) :
    (∀ (a : ℤ) (q : ℕ), q.Prime → ¬q ∣ n → (q : ℤ) ∣ (cyclotomic n ℤ).eval a →
        q ≡ 1 [MOD n]) ∧
      {q : ℕ | q.Prime ∧ q ≡ 1 [MOD n]}.Infinite := by
  refine ⟨fun a q hq hqn hdvd => ?_, Set.infinite_of_not_bddAbove ?_⟩
  · have : Fact q.Prime := ⟨hq⟩
    have hn0 : NeZero (n : ZMod q) := ⟨fun h => hqn ((ZMod.natCast_eq_zero_iff n q).mp h)⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (a : ZMod q) := by
      rw [← map_cyclotomic_int, IsRoot.def, eval_intCast_map, eq_intCast,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd
    have hprim : IsPrimitiveRoot (a : ZMod q) n := isRoot_cyclotomic_iff.mp hroot
    have hpow := ZMod.pow_card_sub_one_eq_one (hprim.ne_zero hn.ne')
    exact ((Nat.modEq_iff_dvd' hq.one_lt.le).mpr ((hprim.pow_eq_one_iff_dvd _).mp hpow)).symm
  · rintro ⟨b, hb⟩
    obtain ⟨p, hp, hlt, hmod⟩ := Nat.exists_prime_gt_modEq_one b hn.ne'
    exact absurd (hb ⟨hp, hmod⟩) (not_le.mpr hlt)

end Math3.A5
