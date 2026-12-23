/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Math3.Core

/-!
# A5 Galois Theory, Chapter 5: finite fields

This file states the chapter on finite fields. It covers:

* finite fields and the roots of $x^q - x$;
* the existence and the uniqueness of the field with $p^n$ elements;
* generators of the multiplicative group and the discrete logarithm;
* the subfields of a finite field;
* the Frobenius automorphism and the Galois group of a finite field;
* the factorization of $x^{p^n} - x$ and Rabin's test;
* linear feedback shift registers.

Not stated here: the conjugates of an element and its minimal polynomial, and the period of a
shift register. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u v

open Polynomial Module Finset UniqueFactorizationMonoid

namespace Math3.A5

/-- **Finite field.** A finite field is a field with finitely many elements. A finite field is
also called a Galois field.

In Lean: the type of the field is `Finite`. -/
@[book "def:ffld-finite-field"]
def IsFiniteFieldBook (F : Type u) [Field F] : Prop :=
  Finite F

/-- **The elements of a finite field are the roots of $x^q - x$.** Let $F$ be a finite field
with $q$ elements. Then $a^q = a$ for every $a \in F$, and
$x^q - x = \prod_{a \in F} (x - a)$ in $F[x]$.

In Lean: `FiniteField.pow_card`, `FiniteField.roots_X_pow_card_sub_X` and
`prod_multiset_X_sub_C_of_monic_of_roots_card_eq`. -/
@[book "prop:ffld-roots-xq"]
theorem ffld_roots_xq (F : Type u) [Field F] [Fintype F] :
    (∀ a : F, a ^ Fintype.card F = a) ∧
      (X ^ Fintype.card F - X : F[X]) = ∏ a : F, (X - C a) := by
  refine ⟨FiniteField.pow_card, ?_⟩
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hmon : (X ^ Fintype.card F - X : F[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast h1)
  symm
  calc ∏ a : F, (X - C a)
      = ((X ^ Fintype.card F - X : F[X]).roots.map fun a => X - C a).prod := by
        rw [FiniteField.roots_X_pow_card_sub_X]
        rfl
    _ = _ := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by
        rw [FiniteField.roots_X_pow_card_sub_X, natDegree_X_pow_sub_X h1]
        exact Finset.card_univ)

/-- **A field with $p^n$ elements exists.** Let $p$ be a prime, $n \geq 1$ and $q = p^n$. Let
$L$ be a splitting field of $x^q - x$ over $\mathbb{F}_p$. Then the roots of $x^q - x$ in $L$ are
distinct and form a subfield, and this subfield is $L$. So $L$ is a field with exactly $q$
elements.

In Lean: the polynomial is separable by `galois_poly_separable`, every element of $L$ is a root,
and $L$ has $p^n$ elements by `GaloisField.card` and the uniqueness of splitting fields. -/
@[book "thm:ffld-existence"]
theorem ffld_existence (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) (L : Type v) [Field L]
    [Algebra (ZMod p) L] [IsSplittingField (ZMod p) L (X ^ p ^ n - X)] :
    (X ^ p ^ n - X : (ZMod p)[X]).Separable ∧ (∀ a : L, a ^ p ^ n = a) ∧ Nat.card L = p ^ n := by
  have hcard : Nat.card L = p ^ n := by
    rw [Nat.card_congr (IsSplittingField.algEquiv L (X ^ p ^ n - X : (ZMod p)[X])).toEquiv]
    exact GaloisField.card p n hn
  have : Finite L := Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos
    (Fact.out : p.Prime).pos n).ne')
  have : Fintype L := Fintype.ofFinite L
  refine ⟨galois_poly_separable p (p ^ n) (dvd_pow_self p hn), fun a => ?_, hcard⟩
  rw [← hcard, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card a

/-- **Fields with the same number of elements are isomorphic.** Let $F$ and $F'$ be finite
fields with the same number $q$ of elements. Then $F \cong F'$.

In Lean: `FiniteField.ringEquivOfCardEq`. -/
@[book "thm:ffld-uniqueness"]
theorem ffld_uniqueness (F F' : Type u) [Field F] [Field F'] [Fintype F] [Fintype F']
    (h : Fintype.card F = Fintype.card F') : Nonempty (F ≃+* F') :=
  ⟨FiniteField.ringEquivOfCardEq h⟩

section Generator

variable {F : Type u} [Field F] [Fintype F]

/-- **Generator and discrete logarithm.** Let $\mathbb{F}_q$ be a finite field. A generator of
the multiplicative group is an element $g$ whose powers $g^0, g^1, \dots, g^{q-2}$ are all the
elements of $\mathbb{F}_q^\times$. For such $g$ and $a \in \mathbb{F}_q^\times$, the discrete
logarithm of $a$ to the base $g$ is the unique $k$ with $0 \leq k < q - 1$ and $g^k = a$.

In Lean: the generator condition on a unit `g`; the discrete logarithm is below. -/
@[book "def:ffld-generator"]
def IsGeneratorBook (g : Fˣ) : Prop :=
  ∀ a : Fˣ, ∃ k < Fintype.card F - 1, g ^ k = a

/-- **Generator and discrete logarithm.** The discrete logarithm of `a` to the base `g`. -/
@[book "def:ffld-generator"]
noncomputable def discreteLogBook (g : Fˣ) (hg : IsGeneratorBook g) (a : Fˣ) : ℕ :=
  (hg a).choose

/-- The discrete logarithm is less than $q - 1$, and $g$ to this power is $a$. -/
theorem ffld_discreteLog_spec (g : Fˣ) (hg : IsGeneratorBook g) (a : Fˣ) :
    discreteLogBook g hg a < Fintype.card F - 1 ∧ g ^ discreteLogBook g hg a = a :=
  (hg a).choose_spec

/-- **Generators of the multiplicative group.** Let $q$ be a prime power.
1. The group $\mathbb{F}_q^\times$ is cyclic of order $q - 1$.
2. If $g$ is a generator, then $g^k$ is a generator exactly when $\gcd(k, q - 1) = 1$. So there
are $\varphi(q - 1)$ generators.
3. An element $a \neq 0$ is a generator exactly when $a^{(q-1)/\ell} \neq 1$ for every prime
$\ell$ that divides $q - 1$.

In Lean: a generator is a unit of order $q - 1$. The proof uses `Fintype.card_units`,
`orderOf_pow`, `IsCyclic.card_orderOf_eq_totient` and `orderOf_eq_of_pow_and_pow_div_prime`. -/
@[book "prop:ffld-generators"]
theorem ffld_generators [DecidableEq F] :
    (IsCyclic Fˣ ∧ Fintype.card Fˣ = Fintype.card F - 1) ∧
      (∀ g : Fˣ, orderOf g = Fintype.card F - 1 → ∀ k : ℕ,
        (orderOf (g ^ k) = Fintype.card F - 1 ↔ Nat.Coprime k (Fintype.card F - 1))) ∧
      #{g : Fˣ | orderOf g = Fintype.card F - 1} = Nat.totient (Fintype.card F - 1) ∧
      (∀ a : Fˣ, orderOf a = Fintype.card F - 1 ↔
        ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Fintype.card F - 1 → a ^ ((Fintype.card F - 1) / ℓ) ≠ 1) := by
  have hc : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have hpos : 0 < Fintype.card F - 1 := by
    have := Fintype.one_lt_card (α := F)
    omega
  refine ⟨⟨inferInstance, hc⟩, fun g hg k => ?_, ?_, fun a => ⟨fun ha ℓ hℓ hdvd => ?_, fun h => ?_⟩⟩
  · rw [orderOf_pow, hg, Nat.div_eq_self, Nat.coprime_comm]
    exact ⟨fun h => h.resolve_left hpos.ne', Or.inr⟩
  · rw [← hc]
    exact IsCyclic.card_orderOf_eq_totient dvd_rfl
  · apply pow_ne_one_of_lt_orderOf
    · exact (Nat.div_pos (Nat.le_of_dvd hpos hdvd) hℓ.pos).ne'
    · rw [ha]
      exact Nat.div_lt_self hpos hℓ.one_lt
  · refine orderOf_eq_of_pow_and_pow_div_prime ?_ h
    rw [← hc]
    exact pow_card_eq_one

end Generator

/-- A subfield of a finite field with $N$ elements is the set of the roots of $x^N - x$. -/
theorem subfield_eq_setOf_pow_eq {K : Type u} [Field K] [Finite K] {N : ℕ} (E : Subfield K)
    (hE : Nat.card E = N) : (E : Set K) = {a | a ^ N = a} := by
  classical
  have hsub : (E : Set K) ⊆ {a | a ^ N = a} := by
    intro a ha
    have : Fintype E := Fintype.ofFinite E
    have h := FiniteField.pow_card (⟨a, ha⟩ : E)
    rw [Fintype.card_eq_nat_card, hE] at h
    exact congrArg Subtype.val h
  have hN : 1 < N := by
    rw [← hE]
    exact Finite.one_lt_card
  have hS : {a : K | a ^ N = a} = ((X ^ N - X : K[X]).roots.toFinset : Set K) := by
    ext a
    simp [mem_roots (X_pow_sub_X_ne_zero hN), sub_eq_zero]
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
  rw [hS, Set.ncard_coe_finset, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hE]
  calc _ ≤ Multiset.card (X ^ N - X : K[X]).roots := Multiset.toFinset_card_le _
    _ ≤ (X ^ N - X : K[X]).natDegree := card_roots' _
    _ = N := natDegree_X_pow_sub_X hN

/-- **The subfields of a finite field.** Let $p$ be a prime and $n \geq 1$. If $E$ is a subfield
of $\mathbb{F}_{p^n}$, then $E$ has $p^m$ elements for some $m$ that divides $n$. For each $m$
that divides $n$, the field $\mathbb{F}_{p^n}$ has exactly one subfield with $p^m$ elements,
namely $\{a \in \mathbb{F}_{p^n} : a^{p^m} = a\}$.

In Lean: the count comes from `Module.natCard_eq_pow_finrank`; the subfield is the image of
`GaloisField p m` under `FiniteField.nonempty_algHom_of_finrank_dvd`; a subfield with $N$
elements is the set of roots of $x^N - x$. -/
@[book "thm:ffld-subfields"]
theorem ffld_subfields (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Fintype K] [CharP K p]
    {n : ℕ} (hK : Fintype.card K = p ^ n) :
    (∀ E : Subfield K, ∃ m, m ∣ n ∧ Nat.card E = p ^ m) ∧
      (∀ m, m ∣ n → ∃! E : Subfield K, Nat.card E = p ^ m) ∧
      (∀ (m : ℕ) (E : Subfield K), Nat.card E = p ^ m → (E : Set K) = {a | a ^ p ^ m = a}) := by
  have hp : p.Prime := Fact.out
  have hK' : Nat.card K = p ^ n := by rw [Nat.card_eq_fintype_card, hK]
  refine ⟨fun E => ?_, fun m hm => ?_, fun m E hE => subfield_eq_setOf_pow_eq E hE⟩
  · have hd : Nat.card K = Nat.card E ^ finrank E K := Module.natCard_eq_pow_finrank
    have hpn : Nat.card E ∣ p ^ n := by
      rw [← hK', hd]
      exact dvd_pow_self _ Module.finrank_pos.ne'
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hpn
    refine ⟨m, ⟨finrank E K, ?_⟩, hm⟩
    rw [hm, ← pow_mul, hK'] at hd
    exact Nat.pow_right_injective hp.one_lt hd
  · have hn : n ≠ 0 := by
      rintro rfl
      have := Fintype.one_lt_card (α := K)
      rw [hK, pow_zero] at this
      exact lt_irrefl _ this
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hn (Nat.eq_zero_of_zero_dvd hm)
    let _ : Algebra (ZMod p) K := ZMod.algebra K p
    have hfr : finrank (ZMod p) K = n := by
      have := FiniteField.pow_finrank_eq_card p K
      rw [hK] at this
      exact Nat.pow_right_injective hp.one_lt this
    obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p)
      (K := GaloisField p m) (L := K) (by rw [GaloisField.finrank p hm0, hfr]; exact hm)
    have hcard : Nat.card f.fieldRange.toSubfield = p ^ m := by
      rw [← GaloisField.card p m hm0]
      exact Nat.card_congr (AlgHom.equivFieldRange f).toEquiv.symm
    refine ⟨f.fieldRange.toSubfield, hcard, fun E hE => SetLike.coe_injective ?_⟩
    rw [subfield_eq_setOf_pow_eq E hE, subfield_eq_setOf_pow_eq _ hcard]

/-- **Frobenius automorphism.** Let $q = p^n$. The Frobenius automorphism of $\mathbb{F}_q$ is
the map $\operatorname{Fr}(a) = a^p$.

In Lean: the map $a \mapsto a^p$; in characteristic $p$ it is Mathlib's `frobenius`. -/
@[book "def:ffld-frobenius"]
def frobeniusBook {F : Type u} [Field F] (p : ℕ) (a : F) : F :=
  a ^ p

/-- The book's Frobenius map is Mathlib's `frobenius`. -/
theorem ffld_frobenius {F : Type u} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (a : F) :
    frobeniusBook p a = frobenius F p a :=
  rfl

/-- **The automorphisms of a finite field.** Let $q = p^n$. The group
$\operatorname{Aut}(\mathbb{F}_q/\mathbb{F}_p)$ is cyclic of order $n$, generated by
$\operatorname{Fr}$. More generally, if $m$ divides $n$, then
$\operatorname{Aut}(\mathbb{F}_{p^n}/\mathbb{F}_{p^m})$ is cyclic of order $n/m$, generated by
$\operatorname{Fr}^m$.

In Lean: the general case, with `FiniteField.frobeniusAlgEquivOfAlgebraic E L`, the map
$x \mapsto x^{p^m}$. The case $m = 1$ is the first claim. The proof uses
`IsGalois.card_aut_eq_finrank` and `FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow`. -/
@[book "thm:ffld-galois-cyclic"]
theorem ffld_galois_cyclic (p : ℕ) [Fact p.Prime] {m n : ℕ} (E : Type u) (L : Type v) [Field E]
    [Field L] [Algebra E L] [Fintype E] [Finite L] (hE : Fintype.card E = p ^ m)
    (hL : Nat.card L = p ^ n) :
    IsCyclic (L ≃ₐ[E] L) ∧ Nat.card (L ≃ₐ[E] L) = n / m ∧
      Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic E L) = ⊤ ∧
      ∀ x : L, FiniteField.frobeniusAlgEquivOfAlgebraic E L x = x ^ p ^ m := by
  have hp : p.Prime := Fact.out
  have : Module.Finite E L := .of_finite
  have hd : Nat.card L = Nat.card E ^ finrank E L := Module.natCard_eq_pow_finrank
  rw [hL, Nat.card_eq_fintype_card (α := E), hE, ← pow_mul] at hd
  have hn : n = m * finrank E L := Nat.pow_right_injective hp.one_lt hd
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · have := Fintype.one_lt_card (α := E)
      rw [hE, pow_zero] at this
      exact absurd this (lt_irrefl _)
    · exact h
  refine ⟨inferInstance, ?_, ?_, fun x => ?_⟩
  · rw [IsGalois.card_aut_eq_finrank, hn, Nat.mul_div_cancel_left _ hm]
  · rw [eq_top_iff]
    rintro g -
    obtain ⟨k, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow E L).2 g
    exact Subgroup.npow_mem_zpowers _ _
  · simp only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hE]

/-- **The factorization of $x^{p^n} - x$.** Let $p$ be a prime and $n \geq 1$. In
$\mathbb{F}_p[x]$, $x^{p^n} - x = \prod g$, where $g$ runs over the monic irreducible polynomials
over $\mathbb{F}_p$ whose degree divides $n$, each taken once.

In Lean: the finite set of these $g$ is the set of normalized factors of $x^{p^n} - x$, which
has no repeats as the polynomial is separable. The degree condition is
`Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`. -/
@[book "thm:ffld-factor-xq"]
theorem ffld_factor_xq (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    ∃ s : Finset (ZMod p)[X], (∀ g, g ∈ s ↔ g.Monic ∧ Irreducible g ∧ g.natDegree ∣ n) ∧
      (X ^ p ^ n - X : (ZMod p)[X]) = ∏ g ∈ s, g := by
  classical
  have hp : p.Prime := Fact.out
  have h1 : 1 < p ^ n := Nat.one_lt_pow hn hp.one_lt
  have hf0 : (X ^ p ^ n - X : (ZMod p)[X]) ≠ 0 := X_pow_sub_X_ne_zero h1
  have hmon : (X ^ p ^ n - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast h1)
  have hsep : (X ^ p ^ n - X : (ZMod p)[X]).Separable :=
    galois_poly_separable p (p ^ n) (dvd_pow_self p hn)
  have hnodup := (squarefree_iff_nodup_normalizedFactors hf0).mp hsep.squarefree
  have hmem : ∀ g, g ∈ (normalizedFactors (X ^ p ^ n - X : (ZMod p)[X])).toFinset ↔
      g.Monic ∧ Irreducible g ∧ g.natDegree ∣ n := by
    intro g
    rw [Multiset.mem_toFinset, mem_normalizedFactors_iff' hf0]
    constructor
    · rintro ⟨hi, hnorm, hd⟩
      refine ⟨(normalize_eq_self_iff_monic hi.ne_zero).mp hnorm, hi, ?_⟩
      rw [hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_zmod]
      exact hd
    · rintro ⟨hm, hi, hd⟩
      refine ⟨hi, hm.normalize_eq_self, ?_⟩
      rw [hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_zmod] at hd
      exact hd
  refine ⟨_, hmem, ?_⟩
  have hprod : Associated (∏ g ∈ (normalizedFactors (X ^ p ^ n - X : (ZMod p)[X])).toFinset, g)
      (X ^ p ^ n - X) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup,
      Multiset.map_id']
    exact prod_normalizedFactors hf0
  exact (eq_of_monic_of_associated (monic_prod_of_monic _ _ fun g hg => ((hmem g).mp hg).1)
    hmon hprod).symm

/-- **Rabin's test.** Let $f \in \mathbb{F}_p[x]$ be monic of degree $n \geq 1$. Then $f$ is
irreducible exactly when $f$ divides $x^{p^n} - x$, and $\gcd(f, x^{p^{n/\ell}} - x) = 1$ for
every prime $\ell$ that divides $n$.

In Lean: the gcd condition is `IsCoprime`; the test holds for every $f$ of positive degree. The
proof reduces to `irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime`, which asks for all
proper divisors $m$ of $n$. -/
@[book "prop:ffld-rabin"]
theorem ffld_rabin (p : ℕ) [Fact p.Prime] {f : (ZMod p)[X]} (hd : 0 < f.natDegree) :
    Irreducible f ↔ f ∣ X ^ p ^ f.natDegree - X ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ f.natDegree → IsCoprime f (X ^ p ^ (f.natDegree / ℓ) - X) := by
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime hd, Nat.card_zmod]
  apply and_congr_right
  intro _
  constructor
  · intro h ℓ hℓ hdvd
    exact h _ (Nat.div_dvd_of_dvd hdvd) (Nat.div_lt_self hd hℓ.one_lt).ne
  · intro h m hm hmne
    obtain ⟨k, hk⟩ := hm
    have hk1 : k ≠ 1 := by
      rintro rfl
      exact hmne (by rw [hk, mul_one])
    obtain ⟨ℓ, hℓ, hℓk⟩ := Nat.exists_prime_and_dvd hk1
    have hℓN : ℓ ∣ f.natDegree := hk ▸ dvd_mul_of_dvd_right hℓk m
    have hmdvd : m ∣ f.natDegree / ℓ := by
      obtain ⟨j, rfl⟩ := hℓk
      refine ⟨j, ?_⟩
      rw [hk, ← mul_assoc, mul_comm m ℓ, mul_assoc, Nat.mul_div_cancel_left _ hℓ.pos]
    exact (h ℓ hℓ hℓN).of_isCoprime_of_dvd_right (dvd_pow_pow_sub_self_of_dvd hmdvd)

/-- **Linear feedback shift register.** Let
$f = x^n + c_{n-1}x^{n-1} + \dots + c_1x + c_0 \in \mathbb{F}_2[x]$. The linear feedback shift
register with feedback polynomial $f$ has $n$ cells $s_0, \dots, s_{n-1}$, each holding a bit.
One step replaces the state $(s_0, \dots, s_{n-1})$ by
$(c_0s_{n-1}, s_0 + c_1s_{n-1}, s_1 + c_2s_{n-1}, \dots, s_{n-2} + c_{n-1}s_{n-1})$.

In Lean: the register has $n + 1$ cells indexed by `Fin (n + 1)`, and `c` lists the
coefficients $c_0, \dots, c_n$ below the leading one. -/
@[book "def:ffld-lfsr"]
def lfsrStepBook {n : ℕ} (c s : Fin (n + 1) → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  fun i => (if h : (i : ℕ) = 0 then 0 else s ⟨i - 1, by have := i.isLt; omega⟩) +
    c i * s (Fin.last n)

end Math3.A5
