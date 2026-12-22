/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Cotangent
import Math3.A7.Ch06Nullstellensatz

/-!
# A7 Chapter 7: The principal ideal theorem

The statements of Chapter 7 of A7 Commutative Algebra. The height of an ideal is Mathlib's
`Ideal.height`, which agrees with the height of a prime of Chapter 1. A prime that is minimal over
an ideal `I` is an element of Mathlib's set `Ideal.minimalPrimes I`.

All numbered definitions and statements of the chapter are stated here.
-/

namespace Math3.A7

universe u v

/-! ### Prime avoidance and the height of an ideal -/

/-- **Proposition (prime avoidance).** Let `p₁, …, pₙ` be prime ideals of a ring `A`, and `I` an
ideal that is contained in the union of the `pᵢ`. Then `I ⊆ pᵢ` for some `i`. Equivalently, if `I`
is contained in no `pᵢ`, then some `a` in `I` lies in none of the `pᵢ`. -/
@[book "prop:kpit-avoidance"]
theorem kpit_avoidance {A : Type u} [CommRing A] {n : ℕ} (p : Fin n → Ideal A)
    (hp : ∀ i, (p i).IsPrime) (I : Ideal A) :
    ((I : Set A) ⊆ ⋃ i, (p i : Set A) → ∃ i, I ≤ p i) ∧
      ((∀ i, ¬ I ≤ p i) → ∃ a ∈ I, ∀ i, a ∉ p i) := by
  have key : (I : Set A) ⊆ ⋃ i, (p i : Set A) → ∃ i, I ≤ p i := by
    intro h
    have h1 := (Ideal.subset_union_prime_finite (Set.finite_range p) (f := id) ⊤ ⊤
      (by rintro _ ⟨i, rfl⟩ - -; exact hp i) (I := I)).mp (by
        intro x hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h hx)
        exact Set.mem_iUnion₂.mpr ⟨p i, ⟨i, rfl⟩, hi⟩)
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h1
    exact ⟨i, hi⟩
  refine ⟨key, fun h => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := key fun a ha => Set.mem_iUnion.mpr (hne a ha)
  exact h i hi

/-- The height of an ideal `I` is the infimum of the heights of the primes that contain `I`. For
`I = A` there are no such primes, and the height is `∞`.

In Lean: Mathlib's `Ideal.height`, the infimum over the primes that are minimal over `I`. The two
infima agree by `kpit_height_eq`. -/
@[book "def:kpit-ideal-height"]
noncomputable abbrev kpitHeight {A : Type u} [CommRing A] (I : Ideal A) : ℕ∞ := I.height

/-- The height of an ideal is the infimum of the heights of the primes that contain it, the height
of the whole ring is `∞`, and the height of a prime is the one of Chapter 1. -/
theorem kpit_height_eq {A : Type u} [CommRing A] (I : Ideal A) :
    (kpitHeight I = ⨅ (p : PrimeSpectrum A) (_ : I ≤ p.asIdeal), prspHeight p) ∧
      kpitHeight (⊤ : Ideal A) = ⊤ ∧
      ∀ p : PrimeSpectrum A, kpitHeight p.asIdeal = prspHeight p := by
  refine ⟨le_antisymm ?_ ?_, by simp [kpitHeight], fun p => (prsp_height_eq p).2.symm⟩
  · refine le_iInf₂ fun p hp => ?_
    rw [(prsp_height_eq p).2]
    exact Ideal.height_mono hp
  · rw [kpitHeight, Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun J hJ => ?_
    refine (iInf₂_le (⟨J, hJ.isPrime⟩ : PrimeSpectrum A) hJ.le).trans ?_
    rw [(prsp_height_eq _).2]

/-- **Proposition (height and dimension).** For every proper ideal `I` of a ring `A`,
`ht(I) + dim(A / I) ≤ dim(A)`. -/
@[book "prop:kpit-height-dim"]
theorem kpit_height_add_dim_le {A : Type u} [CommRing A] (I : Ideal A) (hI : I ≠ ⊤) :
    (kpitHeight I : WithBot ℕ∞) + prspDim (A ⧸ I) ≤ prspDim A := by
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : Nontrivial A := (Ideal.Quotient.mk_surjective (I := I)).nontrivial
  rw [prspDim, prspDim, ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_coheight_of_nonempty,
    ← WithBot.coe_add, ENat.add_iSup, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty,
    WithBot.coe_le_coe]
  refine iSup_le fun q => ?_
  let p := PrimeSpectrum.comap (Ideal.Quotient.mk I) q
  have h1 : kpitHeight I ≤ Order.height p := by
    rw [← PrimeSpectrum.height_eq_orderHeight]
    refine Ideal.height_mono fun x hx => ?_
    change Ideal.Quotient.mk I x ∈ q.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact q.asIdeal.zero_mem
  have h2 : Order.coheight q ≤ Order.coheight p :=
    Order.coheight_le_coheight_apply_of_strictMono _
      (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective) q
  exact (add_le_add h1 h2).trans
    (le_iSup (fun r : PrimeSpectrum A => Order.height r + Order.coheight r) p)

/-! ### Krull's theorems -/

section Noetherian

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- **Theorem (Krull's principal ideal theorem).** Let `A` be a Noetherian ring, `x` in `A`, and `p`
a prime ideal that is minimal over `(x)`. Then `ht(p) ≤ 1`. -/
@[book "thm:kpit-principal"]
theorem kpit_principal (x : A) (p : Ideal A) (hp : p ∈ (Ideal.span {x}).minimalPrimes) :
    kpitHeight p ≤ 1 :=
  Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {x}) p hp

/-- **Proposition (principal primes have height one).** Let `A` be a Noetherian domain and `x ≠ 0` a
nonunit. Every prime that is minimal over `(x)` has height `1`. In particular, a nonzero principal
prime of `A` has height `1`. -/
@[book "prop:kpit-principal-prime"]
theorem kpit_principal_prime [IsDomain A] :
    (∀ x : A, x ≠ 0 → ¬ IsUnit x → ∀ p ∈ (Ideal.span {x}).minimalPrimes, kpitHeight p = 1) ∧
      ∀ p : Ideal A, p.IsPrime → p ≠ ⊥ → p.IsPrincipal → kpitHeight p = 1 := by
  have key : ∀ x : A, x ≠ 0 → ∀ p ∈ (Ideal.span {x}).minimalPrimes, kpitHeight p = 1 := by
    intro x hx p hp
    refine le_antisymm (kpit_principal x p hp) ?_
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    rintro rfl
    exact hx ((Ideal.mem_bot).mp (hp.le (Ideal.mem_span_singleton_self x)))
  refine ⟨fun x hx _ => key x hx, fun p hp h0 ⟨x, hx⟩ => ?_⟩
  have hx' : p = Ideal.span {x} := hx
  refine key x ?_ p ?_
  · rintro rfl
    exact h0 (by rw [hx', Ideal.span_singleton_eq_bot])
  · rw [← hx', Ideal.minimalPrimes_eq_subsingleton_self]
    rfl

/-- **Theorem (Krull's height theorem).** Let `A` be a Noetherian ring, `I = (x₁, …, xₙ)`, and `p` a
prime that is minimal over `I`. Then `ht(p) ≤ n`. In particular `ht(I) ≤ n` when `I ≠ A`. -/
@[book "thm:kpit-height"]
theorem kpit_height_le {n : ℕ} (x : Fin n → A) :
    (∀ p ∈ (Ideal.span (Set.range x)).minimalPrimes, kpitHeight p ≤ n) ∧
      (Ideal.span (Set.range x) ≠ ⊤ → kpitHeight (Ideal.span (Set.range x)) ≤ n) := by
  classical
  have h1 : ((Finset.univ.image x : Finset A) : Set A) = Set.range x := by simp
  have h2 : ((Finset.univ.image x).card : ℕ∞) ≤ n := by
    exact_mod_cast Finset.card_image_le.trans (by simp)
  rw [← h1]
  exact ⟨fun p hp => (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp).trans h2,
    fun h => (Ideal.height_span_le_card_of_span_ne_top h).trans h2⟩

/-- **Corollary (local rings have finite dimension).** A Noetherian local ring `A` with maximal
ideal `m` and residue field `k` has `dim A ≤ dim_k(m / m²) < ∞`. Every prime of a Noetherian ring
has finite height, at most the number of its generators.

In Lean: `m / m²` is Mathlib's `IsLocalRing.CotangentSpace A`. That its dimension is finite is the
statement `FiniteDimensional`. -/
@[book "cor:kpit-local-finite"]
theorem kpit_local_finite :
    (∀ [IsLocalRing A],
      FiniteDimensional (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) ∧
        prspDim A ≤ Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A)) ∧
      ∀ p : PrimeSpectrum A, prspHeight p ≠ ⊤ ∧
        ∀ s : Finset A, Ideal.span (s : Set A) = p.asIdeal → prspHeight p ≤ s.card := by
  refine ⟨fun {_} => ⟨inferInstance, ?_⟩, fun p => ⟨?_, fun s hs => ?_⟩⟩
  · rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    exact ringKrullDim_le_spanFinrank_maximalIdeal A
  · rw [(prsp_height_eq p).2]
    exact Ideal.height_ne_top p.isPrime.ne_top
  · rw [(prsp_height_eq p).2, ← hs]
    exact Ideal.height_span_le_card_of_span_ne_top (hs ▸ p.isPrime.ne_top)

/-- The elements of the converse of the height theorem, chosen one after the other. -/
private theorem kpit_converse_aux (p : Ideal A) [p.IsPrime] :
    ∀ i : ℕ, (i : ℕ∞) ≤ kpitHeight p → ∃ x : ℕ → A, (∀ j, x j ∈ p) ∧
      ∀ m ≤ i, ∀ q ∈ (Ideal.span (x '' Set.Iio m)).minimalPrimes, kpitHeight q = m
  | 0, _ => by
    refine ⟨fun _ => 0, fun _ => p.zero_mem, fun m hm q hq => ?_⟩
    obtain rfl : m = 0 := by omega
    have := hq.isPrime
    have h0 : (Set.Iio 0 : Set ℕ) = ∅ := by ext; simp
    rw [h0, Set.image_empty, Ideal.span_empty] at hq
    rw [Nat.cast_zero]
    exact Ideal.height_eq_zero_iff.mpr hq
  | i + 1, hi => by
    have hi' : (i : ℕ∞) < kpitHeight p :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self i) hi
    obtain ⟨x, hx, hq⟩ := kpit_converse_aux p i hi'.le
    let I := Ideal.span (x '' Set.Iio i)
    obtain ⟨a, hap, ha⟩ : ∃ a ∈ p, ∀ q ∈ I.minimalPrimes, a ∉ q := by
      by_contra hne
      push Not at hne
      obtain ⟨q, hqI, hpq⟩ := (Ideal.subset_union_prime_finite
        (Ideal.finite_minimalPrimes_of_isNoetherianRing A I) (f := id) ⊤ ⊤
        (fun q hq _ _ => hq.isPrime) (I := p)).mp fun a ha => by
          obtain ⟨q, hq, haq⟩ := hne a ha
          exact Set.mem_iUnion₂.mpr ⟨q, hq, haq⟩
      have h1 : kpitHeight p ≤ kpitHeight q := Ideal.height_mono hpq
      rw [hq i le_rfl q hqI] at h1
      exact absurd h1 hi'.not_ge
    refine ⟨Function.update x i a, fun j => ?_, fun m hm q hqm => ?_⟩
    · by_cases h : j = i
      · subst h
        rwa [Function.update_self]
      · rw [Function.update_of_ne h]
        exact hx j
    have him : ∀ m ≤ i, Function.update x i a '' Set.Iio m = x '' Set.Iio m := by
      intro m hm
      refine Set.image_congr fun j hj => Function.update_of_ne ?_ _ _
      have : j < m := hj
      omega
    rcases Nat.lt_or_ge i m with him' | him'
    · obtain rfl : m = i + 1 := by omega
      have hset : Function.update x i a '' Set.Iio (i + 1) = insert a (x '' Set.Iio i) := by
        rw [← him i le_rfl]
        have : (Set.Iio (i + 1) : Set ℕ) = insert i (Set.Iio i) := by
          ext j
          simp only [Set.mem_Iio, Set.mem_insert_iff]
          omega
        rw [this, Set.image_insert_eq, Function.update_self]
      have hqp := hqm.isPrime
      apply le_antisymm
      · refine (Ideal.height_le_ncard_of_mem_minimalPrimes_span
          ((Set.finite_Iio _).image _) hqm).trans ?_
        have h1 := Set.ncard_image_le (f := Function.update x i a) (Set.finite_Iio (i + 1))
        have h2 : (Set.Iio (i + 1) : Set ℕ).ncard = i + 1 := by
          rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
        rw [h2] at h1
        exact_mod_cast h1
      · rw [hset] at hqm
        have hIq : I ≤ q := (Ideal.span_mono (Set.subset_insert _ _)).trans hqm.le
        obtain ⟨q', hq', hle⟩ := Ideal.exists_minimalPrimes_le hIq
        have hq'p := hq'.isPrime
        have hlt : q' < q := lt_of_le_of_ne hle fun h =>
          ha q' hq' (h ▸ hqm.le (Ideal.subset_span (Set.mem_insert _ _)))
        have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
        rw [show q'.height = i from hq i le_rfl q' hq'] at h1
        exact_mod_cast h1
    · rw [him m him'] at hqm
      exact hq m him' q hqm

/-- **Theorem (converse of the height theorem).** Let `A` be a Noetherian ring and `p` a prime of
height `n`.

1. There are `x₁, …, xₙ` in `p` such that `p` is minimal over `(x₁, …, xₙ)`. They can be chosen so
   that, for each `i ≤ n`, every prime that is minimal over `(x₁, …, xᵢ)` has height `i`.
2. If `A` is local with maximal ideal `m` and of dimension `d`, there are `x₁, …, x_d` in `m` such
   that `m` is the radical of `(x₁, …, x_d)`.

In Lean: the ideal `(x₁, …, xᵢ)` is the ideal that is spanned by the `x j` with `j < i`, where `j`
starts at `0`. -/
@[book "thm:kpit-converse"]
theorem kpit_converse :
    (∀ (p : Ideal A) [p.IsPrime] (n : ℕ), kpitHeight p = n →
      ∃ x : Fin n → A, (∀ j, x j ∈ p) ∧ p ∈ (Ideal.span (Set.range x)).minimalPrimes ∧
        ∀ i ≤ n, ∀ q ∈ (Ideal.span (x '' {j | (j : ℕ) < i})).minimalPrimes, kpitHeight q = i) ∧
      ∀ [IsLocalRing A] (d : ℕ), prspDim A = d →
        ∃ x : Fin d → A, (∀ j, x j ∈ IsLocalRing.maximalIdeal A) ∧
          prspRadical (Ideal.span (Set.range x)) = IsLocalRing.maximalIdeal A := by
  have key : ∀ (p : Ideal A) [p.IsPrime] (n : ℕ), kpitHeight p = n →
      ∃ x : Fin n → A, (∀ j, x j ∈ p) ∧ p ∈ (Ideal.span (Set.range x)).minimalPrimes ∧
        ∀ i ≤ n, ∀ q ∈ (Ideal.span (x '' {j | (j : ℕ) < i})).minimalPrimes,
          kpitHeight q = i := by
    intro p _ n hn
    obtain ⟨x, hx, hq⟩ := kpit_converse_aux p n hn.ge
    have him : ∀ i ≤ n, (fun j : Fin n => x j) '' {j | (j : ℕ) < i} = x '' Set.Iio i := by
      intro i hi
      ext a
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, lt_of_lt_of_le hj hi⟩, hj, rfl⟩
    have hrange : Set.range (fun j : Fin n => x j) = x '' Set.Iio n := by
      rw [← him n le_rfl, ← Set.image_univ]
      congr 1
      ext j
      simp
    refine ⟨fun j => x j, fun j => hx j, ?_, fun i hi q hqi => ?_⟩
    · have hle : Ideal.span (Set.range fun j : Fin n => x j) ≤ p := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact hx j
      refine Ideal.mem_minimalPrimes_of_height_le hle ?_
      rw [show p.height = n from hn, Ideal.height_eq_inf_minimalPrimes, hrange]
      exact le_iInf₂ fun q hqn => (hq n le_rfl q hqn).ge
    · rw [him i hi] at hqi
      exact hq i hi q hqi
  refine ⟨key, fun {_} d hd => ?_⟩
  have h1 : kpitHeight (IsLocalRing.maximalIdeal A) = d := by
    have h2 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
    rw [show ringKrullDim A = d from hd] at h2
    exact_mod_cast h2
  obtain ⟨x, hx, hmin, -⟩ := key (IsLocalRing.maximalIdeal A) d h1
  refine ⟨x, hx, ?_⟩
  rw [prspRadical, Ideal.radical_eq_sInf]
  refine le_antisymm (sInf_le ⟨hmin.le, hmin.isPrime⟩) (le_sInf ?_)
  rintro q ⟨hq, hqp⟩
  exact hmin.2 ⟨hqp, hq⟩ (IsLocalRing.le_maximalIdeal hqp.ne_top)

/-- **Proposition (unique factorization by primes of height one).** A Noetherian domain `A` is a
unique factorization domain exactly when every prime of height `1` in `A` is principal. -/
@[book "prop:kpit-ufd"]
theorem kpit_ufd [IsDomain A] :
    UniqueFactorizationMonoid A ↔
      ∀ p : PrimeSpectrum A, prspHeight p = 1 → p.asIdeal.IsPrincipal := by
  rw [UniqueFactorizationMonoid.iff_forall_isPrincipal_of_height_eq_one]
  constructor
  · intro h p hp
    rw [(prsp_height_eq p).2] at hp
    exact h p.asIdeal hp
  · intro h p hp h1
    refine h ⟨p, hp⟩ ?_
    rw [(prsp_height_eq _).2]
    exact h1

/-- **Theorem (dimension of a polynomial ring).** For a Noetherian ring `A`,
`dim A[x] = dim A + 1`. -/
@[book "thm:kpit-polynomial"]
theorem kpit_polynomial : prspDim (Polynomial A) = prspDim A + 1 :=
  Polynomial.ringKrullDim_of_isNoetherianRing

end Noetherian

/-- **Proposition (dimension and fibres).** Let `A → B` be a local homomorphism of Noetherian local
rings, and let `m` be the maximal ideal of `A`. Then `dim B ≤ dim A + dim B / mB`. -/
@[book "prop:kpit-fibre-dimension"]
theorem kpit_fibre_dimension (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] :
    prspDim B ≤
      prspDim A + prspDim (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) := by
  let I := (IsLocalRing.maximalIdeal A).map (algebraMap A B)
  have h0 : IsLocalHom (algebraMap A B) ↔ I ≤ IsLocalRing.maximalIdeal B :=
    (IsLocalRing.local_hom_tfae (algebraMap A B)).out 1 3
  have hI : I ≤ IsLocalRing.maximalIdeal B := h0.mp inferInstance
  have h1 := Ideal.height_le_height_add_of_liesOver (IsLocalRing.maximalIdeal A)
    (IsLocalRing.maximalIdeal B)
  have h2 : (IsLocalRing.maximalIdeal B).map (Ideal.Quotient.mk I) ≠ ⊤ := by
    refine (Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_).ne_top
    rwa [Ideal.mk_ker]
  rw [prspDim, prspDim, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A),
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := B)]
  refine le_trans (WithBot.coe_le_coe.mpr h1) ?_
  rw [WithBot.coe_add]
  gcongr
  exact Ideal.height_le_ringKrullDim_of_ne_top h2

/-! ### The twisted cubic -/

section Cubic

open MvPolynomial

variable (k : Type u) [Field k]

/-- The homomorphism `k[x, y, z, w] → k[s, t]` with `x ↦ s³`, `y ↦ s² t`, `z ↦ s t²`, `w ↦ t³`. Its
kernel is the ideal of the twisted cubic. -/
noncomputable def kpitCubicHom : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval ![X 0 ^ 3, X 0 ^ 2 * X 1, X 0 * X 1 ^ 2, X 1 ^ 3]

/-- The ideal of the three minors. -/
private noncomputable def kpitMinors : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span {X 0 * X 2 - X 1 ^ 2, X 0 * X 3 - X 1 * X 2, X 1 * X 3 - X 2 ^ 2}

/-- The polynomials in `x` and `w`. -/
private noncomputable def kpitIncl : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 4) k :=
  aeval ![X 0, X 3]

variable {k}

private theorem kpit_minors_le : kpitMinors k ≤ RingHom.ker (kpitCubicHom k) := by
  rw [kpitMinors, Ideal.span_le]
  rintro _ (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, RingHom.mem_ker] <;>
    simp [kpitCubicHom] <;> ring

/-- Modulo the minors every polynomial is `a(x, w) + y b(x, w) + z c(x, w)`. -/
private theorem kpit_normal (f : MvPolynomial (Fin 4) k) :
    ∃ a b c : MvPolynomial (Fin 2) k,
      f - (kpitIncl k a + X 1 * kpitIncl k b + X 2 * kpitIncl k c) ∈ kpitMinors k := by
  have h1 : (X 0 * X 2 - X 1 ^ 2 : MvPolynomial (Fin 4) k) ∈ kpitMinors k :=
    Ideal.subset_span (by simp)
  have h2 : (X 0 * X 3 - X 1 * X 2 : MvPolynomial (Fin 4) k) ∈ kpitMinors k :=
    Ideal.subset_span (by simp)
  have h3 : (X 1 * X 3 - X 2 ^ 2 : MvPolynomial (Fin 4) k) ∈ kpitMinors k :=
    Ideal.subset_span (by simp)
  have e0 : kpitIncl k (X 0) = X 0 := by simp [kpitIncl]
  have e1 : kpitIncl k (X 1) = X 3 := by simp [kpitIncl]
  induction f using MvPolynomial.induction_on with
  | C r =>
    refine ⟨C r, 0, 0, ?_⟩
    have : kpitIncl k (C r) = C r := (kpitIncl k).commutes r
    simp [this]
  | add p q hp hq =>
    obtain ⟨a, b, c, hp⟩ := hp
    obtain ⟨a', b', c', hq⟩ := hq
    refine ⟨a + a', b + b', c + c', ?_⟩
    convert Ideal.add_mem _ hp hq using 1
    simp only [map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨a, b, c, hp⟩ := hp
    have hi := Ideal.mul_mem_right (X i) _ hp
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    · refine ⟨a * X 0, b * X 0, c * X 0, ?_⟩
      convert hi using 1
      simp only [map_mul, e0]
      ring
    · refine ⟨X 0 * X 1 * c, a, X 0 * b, ?_⟩
      convert Ideal.sub_mem _ (Ideal.sub_mem _ hi (Ideal.mul_mem_right (kpitIncl k b) _ h1))
        (Ideal.mul_mem_right (kpitIncl k c) _ h2) using 1
      simp only [map_mul, e0, e1]
      ring
    · refine ⟨X 0 * X 1 * b, X 1 * c, a, ?_⟩
      convert Ideal.sub_mem _ (Ideal.sub_mem _ hi (Ideal.mul_mem_right (kpitIncl k b) _ h2))
        (Ideal.mul_mem_right (kpitIncl k c) _ h3) using 1
      simp only [map_mul, e0, e1]
      ring
    · refine ⟨a * X 1, b * X 1, c * X 1, ?_⟩
      convert hi using 1
      simp only [map_mul, e1]
      ring

/-- A coefficient of `m · expand 3 g` is zero if its exponent does not fit modulo `3`. -/
private theorem kpit_coeff_zero (g : MvPolynomial (Fin 2) k) (e m : Fin 2 →₀ ℕ)
    (h : ¬ m 0 ≡ e 0 [MOD 3]) :
      (monomial e 1 * expand 3 g : MvPolynomial (Fin 2) k).coeff m = 0 := by
  rw [coeff_monomial_mul']
  split_ifs with hle
  · rw [one_mul]
    refine coeff_expand_of_not_dvd g (i := 0) fun hd => h ?_
    rw [Finsupp.tsub_apply] at hd
    exact ((Nat.modEq_iff_dvd' (hle 0)).mpr hd).symm
  · rfl

private theorem kpit_coeff_eq (g : MvPolynomial (Fin 2) k) (e m : Fin 2 →₀ ℕ) :
    (monomial e 1 * expand 3 g : MvPolynomial (Fin 2) k).coeff (e + 3 • m) = g.coeff m := by
  rw [coeff_monomial_mul, one_mul, coeff_expand_smul _ (by norm_num)]

/-- The images of the normal forms are independent. -/
private theorem kpit_independent (a b c : MvPolynomial (Fin 2) k)
    (h : kpitCubicHom k (kpitIncl k a + X 1 * kpitIncl k b + X 2 * kpitIncl k c) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 : ∀ g, kpitCubicHom k (kpitIncl k g) = expand 3 g := by
    intro g
    rw [← AlgHom.comp_apply]
    congr 1
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [kpitCubicHom, kpitIncl]
  let e0 : Fin 2 →₀ ℕ := 0
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  let e2 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  have hE : (monomial e0 1 * expand 3 a + monomial e1 1 * expand 3 b + monomial e2 1 * expand 3 c :
      MvPolynomial (Fin 2) k) = 0 := by
    rw [← h, map_add, map_add, map_mul, map_mul, h0, h0, h0]
    have m1 : (monomial e1 1 : MvPolynomial (Fin 2) k) = X 0 ^ 2 * X 1 ^ 1 := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    have x1 : kpitCubicHom k (X 1) = monomial e1 1 := by
      rw [m1]
      simp [kpitCubicHom]
    have m2 : (monomial e2 1 : MvPolynomial (Fin 2) k) = X 0 ^ 1 * X 1 ^ 2 := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    have x2 : kpitCubicHom k (X 2) = monomial e2 1 := by
      rw [m2]
      simp [kpitCubicHom]
    rw [x1, x2]
    simp [e0]
  have v0 : e0 0 = 0 := rfl
  have v1 : e1 0 = 2 := by simp [e1]
  have v2 : e2 0 = 1 := by simp [e2]
  have hm : ∀ (e m : Fin 2 →₀ ℕ), (e + 3 • m) 0 % 3 = e 0 % 3 := by
    intro e m
    simp
  refine ⟨?_, ?_, ?_⟩ <;> ext m <;> change _ = (0 : k)
  · have := congrArg (fun p : MvPolynomial (Fin 2) k => p.coeff (e0 + 3 • m)) hE
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at this
    rwa [kpit_coeff_eq, kpit_coeff_zero b e1 _ (by
      rw [Nat.ModEq, hm, v0, v1]; decide), kpit_coeff_zero c e2 _ (by
      rw [Nat.ModEq, hm, v0, v2]; decide), add_zero, add_zero] at this
  · have := congrArg (fun p : MvPolynomial (Fin 2) k => p.coeff (e1 + 3 • m)) hE
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at this
    rwa [kpit_coeff_eq, kpit_coeff_zero a e0 _ (by
      rw [Nat.ModEq, hm, v0, v1]; decide), kpit_coeff_zero c e2 _ (by
      rw [Nat.ModEq, hm, v1, v2]; decide), add_zero, zero_add] at this
  · have := congrArg (fun p : MvPolynomial (Fin 2) k => p.coeff (e2 + 3 • m)) hE
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at this
    rwa [kpit_coeff_eq, kpit_coeff_zero a e0 _ (by
      rw [Nat.ModEq, hm, v0, v2]; decide), kpit_coeff_zero b e1 _ (by
      rw [Nat.ModEq, hm, v1, v2]; decide), zero_add, zero_add] at this

private theorem kpit_ker_eq : RingHom.ker (kpitCubicHom k) = kpitMinors k := by
  refine le_antisymm (fun f hf => ?_) kpit_minors_le
  obtain ⟨a, b, c, h⟩ := kpit_normal f
  have h1 := kpit_minors_le h
  rw [RingHom.mem_ker, map_sub, RingHom.mem_ker.mp hf, zero_sub, neg_eq_zero] at h1
  obtain ⟨rfl, rfl, rfl⟩ := kpit_independent a b c h1
  simpa using h

/-- The quotient by the ideal of the twisted cubic has dimension `2`. -/
private theorem kpit_dim_quotient :
    prspDim (MvPolynomial (Fin 4) k ⧸ RingHom.ker (kpitCubicHom k)) = 2 := by
  let S := (kpitCubicHom k).range
  have hX : ∀ i : Fin 2, IsIntegral S (X i : MvPolynomial (Fin 2) k) := by
    intro i
    refine IsIntegral.of_pow (n := 3) (by norm_num) ?_
    have : (X i ^ 3 : MvPolynomial (Fin 2) k) ∈ S := by
      fin_cases i
      · exact ⟨X 0, by simp [kpitCubicHom]⟩
      · exact ⟨X 3, by simp [kpitCubicHom]⟩
    exact isIntegral_algebraMap (R := S) (x := ⟨_, this⟩)
  have hint : Algebra.IsIntegral S (MvPolynomial (Fin 2) k) := by
    refine ⟨fun f => ?_⟩
    have hle : Algebra.adjoin k (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) ≤
        (integralClosure S (MvPolynomial (Fin 2) k)).restrictScalars k := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      exact hX i
    exact hle (MvPolynomial.adjoin_range_X (R := k) (σ := Fin 2) ▸ Algebra.mem_top)
  have hf : FaithfulSMul S (MvPolynomial (Fin 2) k) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  have h1 := (nlst_polynomial_dimension.{u, u} k 2).1.1
  rw [intx_dimension S (MvPolynomial (Fin 2) k)] at h1
  exact (ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientKerEquivRange (kpitCubicHom k)).toRingEquiv).trans (h1.trans Nat.cast_ofNat)

/-- The three coefficients at `y²`, `yz` and `z²`. -/
private noncomputable def kpitQuadric : MvPolynomial (Fin 4) k →ₗ[k] (Fin 3 → k) :=
  LinearMap.pi ![lcoeff k (Finsupp.single 1 1 + Finsupp.single 1 1),
    lcoeff k (Finsupp.single 1 1 + Finsupp.single 2 1),
    lcoeff k (Finsupp.single 2 1 + Finsupp.single 2 1)]

private theorem kpit_coeff_self (r : MvPolynomial (Fin 4) k) (i j : Fin 4) :
    (r * (X i * X j)).coeff (Finsupp.single i 1 + Finsupp.single j 1) = constantCoeff r := by
  have h : (X i * X j : MvPolynomial (Fin 4) k) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
  have h1 := coeff_mul_monomial (0 : Fin 4 →₀ ℕ) (Finsupp.single i 1 + Finsupp.single j 1) (1 : k) r
  rw [zero_add, mul_one] at h1
  rw [h, h1, constantCoeff_eq]

private theorem kpit_coeff_other (r : MvPolynomial (Fin 4) k) (i j a b l : Fin 4)
    (h : (Finsupp.single i 1 + Finsupp.single j 1 : Fin 4 →₀ ℕ) l <
      (Finsupp.single a 1 + Finsupp.single b 1 : Fin 4 →₀ ℕ) l) :
    (r * (X a * X b)).coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0 := by
  have h1 : (X a * X b : MvPolynomial (Fin 4) k) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
  rw [h1, coeff_mul_monomial', ite_eq_right fun hle => (hle l).not_gt h]

private theorem kpit_quadric_apply (r : MvPolynomial (Fin 4) k) :
    kpitQuadric (r * (X 0 * X 2 - X 1 ^ 2)) = ![-constantCoeff r, 0, 0] ∧
      kpitQuadric (r * (X 0 * X 3 - X 1 * X 2)) = ![0, -constantCoeff r, 0] ∧
      kpitQuadric (r * (X 1 * X 3 - X 2 ^ 2)) = ![0, 0, -constantCoeff r] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp only [kpitQuadric, sq, mul_sub]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = -constantCoeff r
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 1 1 0 2 0 (by simp), kpit_coeff_self, zero_sub]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 1 2 0 2 0 (by simp),
      kpit_coeff_other r 1 2 1 1 1 (by simp), sub_zero]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 2 2 0 2 0 (by simp),
      kpit_coeff_other r 2 2 1 1 1 (by simp), sub_zero]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 1 1 0 3 0 (by simp),
      kpit_coeff_other r 1 1 1 2 2 (by simp), sub_zero]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = -constantCoeff r
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 1 2 0 3 0 (by simp), kpit_coeff_self, zero_sub]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 2 2 0 3 0 (by simp),
      kpit_coeff_other r 2 2 1 2 1 (by simp), sub_zero]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 1 1 1 3 3 (by simp),
      kpit_coeff_other r 1 1 2 2 2 (by simp), sub_zero]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 1 2 1 3 3 (by simp),
      kpit_coeff_other r 1 2 2 2 2 (by simp), sub_zero]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = -constantCoeff r
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 2 2 1 3 3 (by simp), kpit_coeff_self, zero_sub]

/-- On the ideal of the minors only the constant term of a factor counts. -/
private theorem kpit_quadric_mul (h : MvPolynomial (Fin 4) k) (hh : h ∈ kpitMinors k) :
    ∀ r, kpitQuadric (r * h) = constantCoeff r • kpitQuadric h := by
  rw [kpitMinors] at hh
  induction hh using Submodule.span_induction with
  | mem h hh =>
    intro r
    have h1 := kpit_quadric_apply r
    have h2 := kpit_quadric_apply (1 : MvPolynomial (Fin 4) k)
    simp only [one_mul, map_one] at h2
    rcases hh with rfl | rfl | rfl
    · rw [h1.1, h2.1]
      simp
    · rw [h1.2.1, h2.2.1]
      simp
    · rw [h1.2.2, h2.2.2]
      simp
  | zero => simp
  | add a b _ _ ha hb =>
    intro r
    rw [mul_add, map_add, map_add, ha, hb, smul_add]
  | smul c a _ ha =>
    intro r
    rw [smul_eq_mul, ← mul_assoc, ha, ha, map_mul, mul_smul]

variable (k) in
/-- **Proposition (the twisted cubic).** Let `P` be the kernel of the homomorphism
`k[x, y, z, w] → k[s, t]` with `x ↦ s³`, `y ↦ s² t`, `z ↦ s t²`, `w ↦ t³`.

1. `P = (xz - y², xw - yz, yw - z²)`, and `P` is prime.
2. `ht(P) = 2`.
3. `P` cannot be generated by two elements.

In Lean: `x, y, z, w` are the variables `X 0, X 1, X 2, X 3`. -/
@[book "prop:kpit-twisted-cubic"]
theorem kpit_twisted_cubic :
    (RingHom.ker (kpitCubicHom k) =
        Ideal.span {X 0 * X 2 - X 1 ^ 2, X 0 * X 3 - X 1 * X 2, X 1 * X 3 - X 2 ^ 2} ∧
      (RingHom.ker (kpitCubicHom k)).IsPrime) ∧
      kpitHeight (RingHom.ker (kpitCubicHom k)) = 2 ∧
      ∀ f g : MvPolynomial (Fin 4) k, RingHom.ker (kpitCubicHom k) ≠ Ideal.span {f, g} := by
  have hprime : (RingHom.ker (kpitCubicHom k)).IsPrime := RingHom.ker_isPrime _
  refine ⟨⟨kpit_ker_eq, hprime⟩, ?_, fun f g hfg => ?_⟩
  · have h1 := (nlst_catenary k (MvPolynomial (Fin 4) k)).1 ⟨_, hprime⟩
    have h3 : prspHeight (⟨_, hprime⟩ : PrimeSpectrum (MvPolynomial (Fin 4) k)) =
        kpitHeight (RingHom.ker (kpitCubicHom k)) := (prsp_height_eq _).2
    rw [kpit_dim_quotient, (nlst_polynomial_dimension.{u, u} k 4).1.1, h3] at h1
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hprime.ne_top)
    rw [kpitHeight, ← hm] at h1 ⊢
    have h4 : (((m + 2 : ℕ) : ℕ∞) : WithBot ℕ∞) = ((4 : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, WithBot.coe_add]
      exact h1
    have h2 : m + 2 = 4 := Nat.cast_injective (WithBot.coe_injective h4)
    obtain rfl : m = 2 := by omega
    rfl
  · let b : Fin 2 → Fin 3 → k := ![kpitQuadric f, kpitQuadric g]
    have hmem : ∀ h ∈ kpitMinors k, kpitQuadric h ∈ Submodule.span k (Set.range b) := by
      intro h hh
      rw [← kpit_ker_eq, hfg] at hh
      obtain ⟨r, s, rfl⟩ := Ideal.mem_span_pair.mp hh
      have hf : f ∈ kpitMinors k := by
        rw [← kpit_ker_eq, hfg]
        exact Ideal.subset_span (by simp)
      have hg : g ∈ kpitMinors k := by
        rw [← kpit_ker_eq, hfg]
        exact Ideal.subset_span (by simp)
      rw [map_add, kpit_quadric_mul f hf, kpit_quadric_mul g hg]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have htop : Submodule.span k (Set.range b) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨h1, h2, h3⟩ := kpit_quadric_apply (1 : MvPolynomial (Fin 4) k)
      simp only [one_mul, map_one] at h1 h2 h3
      have hv : v = -v 0 • ![(-1 : k), 0, 0] + -v 1 • ![(0 : k), -1, 0] +
          -v 2 • ![(0 : k), 0, -1] := by
        funext i
        fin_cases i <;> simp
      rw [hv, ← h1, ← h2, ← h3]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
        (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_) <;>
        exact hmem _ (Ideal.subset_span (by simp))
    have h1 := finrank_range_le_card (R := k) b
    rw [Set.finrank, htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
    omega

end Cubic

end Math3.A7
