/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Math3.A7.Ch01PrimeSpectrum

/-!
# A7 Chapter 3: Noetherian and Artinian rings

The statements of Chapter 3 of A7 Commutative Algebra. A Noetherian ring is Mathlib's
`IsNoetherianRing A` and an Artinian ring is `IsArtinianRing A`. The length of a module `M` over
`A` is `Module.length A M`, a natural number or `⊤`. The maximal ideals of `A` are the points of
the type `MaximalSpectrum A`, which is finite for an Artinian ring.

All numbered definitions and statements of the chapter are stated here.
-/

namespace Math3.A7

open PrimeSpectrum

universe u v

variable {A : Type u} [CommRing A]

/-! ### Noetherian rings -/

/-- **Proposition (new Noetherian rings from old).** Let `A` be a Noetherian ring. Every quotient
`A / I` and every ring of fractions `S⁻¹A` is Noetherian. A finitely generated `A`-algebra is
Noetherian. If `A'` is Noetherian too, then so is `A × A'`. -/
@[book "prop:nart-stability"]
theorem nart_stability (A : Type u) [CommRing A] [IsNoetherianRing A] :
    ((∀ I : Ideal A, IsNoetherianRing (A ⧸ I)) ∧
      ∀ S : Submonoid A, IsNoetherianRing (Localization S)) ∧
      (∀ (B : Type v) [CommRing B] [Algebra A B], Algebra.FiniteType A B → IsNoetherianRing B) ∧
        ∀ (A' : Type v) [CommRing A'], IsNoetherianRing A' → IsNoetherianRing (A × A') :=
  ⟨⟨fun _ => inferInstance, fun S => IsLocalization.isNoetherianRing S _ inferInstance⟩,
    fun B _ _ _ => Algebra.FiniteType.isNoetherianRing A B, fun _ _ _ => inferInstance⟩

/-- The step of a Noetherian induction for a property `P` of ideals: if `P` holds for every ideal
that strictly contains `I`, then it holds for `I`. -/
@[book "def:nart-noetherian-induction"]
def NartInductionStep (P : Ideal A → Prop) : Prop :=
  ∀ I : Ideal A, (∀ J : Ideal A, I < J → P J) → P I

/-- **Proposition (Noetherian induction works).** Let `A` be a Noetherian ring. If the step of the
Noetherian induction holds for `P`, then `P` holds for every ideal of `A`. -/
@[book "prop:nart-noetherian-induction"]
theorem nart_noetherian_induction [IsNoetherianRing A] {P : Ideal A → Prop}
    (h : NartInductionStep P) (I : Ideal A) : P I :=
  IsNoetherian.induction (R := A) (M := A) (P := P) h I

/-- **Proposition (a power of the radical).** Let `A` be a Noetherian ring and `I` an ideal. Then
`rad(I) ^ N ⊆ I` for some `N ≥ 1`. In particular the nilradical is nilpotent. -/
@[book "prop:nart-radical-power"]
theorem nart_radical_power [IsNoetherianRing A] (I : Ideal A) :
    (∃ N, 1 ≤ N ∧ prspRadical I ^ N ≤ I) ∧ IsNilpotent (prspNilradical A) := by
  obtain ⟨n, hn⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  exact ⟨⟨n + 1, by lia, (Ideal.pow_le_pow_right n.le_succ).trans hn⟩,
    IsNoetherianRing.isNilpotent_nilradical A⟩

/-- **Cohen's theorem.** A ring is Noetherian exactly when every prime ideal is finitely
generated. -/
@[book "thm:nart-cohen"]
theorem nart_cohen : IsNoetherianRing A ↔ ∀ p : Ideal A, p.IsPrime → p.FG :=
  ⟨fun _ p _ => IsNoetherian.noetherian p, IsNoetherianRing.of_prime⟩

/-- **Proposition (principal primes).** If every prime ideal of `A` is principal, then every ideal
of `A` is principal. -/
@[book "prop:nart-principal-primes"]
theorem nart_principal_primes (h : ∀ p : Ideal A, p.IsPrime → ∃ a, p = Ideal.span {a})
    (I : Ideal A) : ∃ a, I = Ideal.span {a} :=
  have := IsPrincipalIdealRing.of_prime fun p hp => ⟨h p hp⟩
  (IsPrincipalIdealRing.principal I).principal

/-! ### Artinian rings -/

/-- **Proposition (primes are maximal).** In an Artinian ring every prime ideal is maximal. So a
nonzero Artinian ring has dimension `0`. -/
@[book "prop:nart-primes-maximal"]
theorem nart_primes_maximal (A : Type u) [CommRing A] [IsArtinianRing A] :
    (∀ p : Ideal A, p.IsPrime → p.IsMaximal) ∧ (Nontrivial A → prspDim A = 0) :=
  ⟨Ring.krullDimLE_zero_iff.mp inferInstance,
    fun _ => ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance⟩

/-- **Proposition (finitely many maximal ideals).** An Artinian ring has only finitely many maximal
ideals. -/
@[book "prop:nart-finite-maximal"]
theorem nart_finite_maximal (A : Type u) [CommRing A] [IsArtinianRing A] :
    {m : Ideal A | m.IsMaximal}.Finite :=
  (Set.finite_range (MaximalSpectrum.asIdeal (R := A))).subset fun m hm => ⟨⟨m, hm⟩, rfl⟩

/-- **Corollary (the radical of an Artinian ring).** The nilradical of an Artinian ring is the
intersection of its maximal ideals `m₁, ..., mᵣ`, it is nilpotent, and
`(m₁ m₂ ⋯ mᵣ) ^ N = 0` for some `N ≥ 1`.

In Lean: the product runs over the type `MaximalSpectrum A`, which is finite. -/
@[book "cor:nart-artinian-radical"]
theorem nart_artinian_radical (A : Type u) [CommRing A] [IsArtinianRing A]
    [Fintype (MaximalSpectrum A)] :
    (prspNilradical A = ⨅ m : MaximalSpectrum A, m.asIdeal) ∧ IsNilpotent (prspNilradical A) ∧
      ∃ N, 1 ≤ N ∧ (∏ m : MaximalSpectrum A, m.asIdeal) ^ N = 0 := by
  have h : prspNilradical A = ⨅ m : MaximalSpectrum A, m.asIdeal := by
    rw [prspNilradical, nilradical_eq_sInf]
    refine le_antisymm (le_iInf fun m => sInf_le m.isMaximal.isPrime) (le_sInf fun p hp => ?_)
    exact iInf_le (fun m : MaximalSpectrum A => m.asIdeal)
      ⟨p, (nart_primes_maximal A).1 p hp⟩
  have hn : IsNilpotent (prspNilradical A) := IsArtinianRing.isNilpotent_nilradical A
  refine ⟨h, hn, ?_⟩
  obtain ⟨n, hn⟩ := hn
  refine ⟨n + 1, by lia, ?_⟩
  rw [Ideal.zero_eq_bot, eq_bot_iff] at *
  calc (∏ m : MaximalSpectrum A, m.asIdeal) ^ (n + 1)
      ≤ (∏ m : MaximalSpectrum A, m.asIdeal) ^ n := Ideal.pow_le_pow_right n.le_succ
    _ ≤ prspNilradical A ^ n := by
        refine Ideal.pow_right_mono ?_ n
        rw [h]
        exact le_iInf fun m => Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ m))
    _ ≤ ⊥ := hn

/-- **Lemma (a product of maximal ideals equal to zero).** Let `m₁, ..., mₙ` be maximal ideals of
`A`, not necessarily distinct, with `m₁ m₂ ⋯ mₙ = 0`. Then `A` is Noetherian exactly when it is
Artinian, and in that case `A` has finite length. -/
@[book "lem:nart-chain-length"]
theorem nart_chain_length {n : ℕ} (m : Fin n → Ideal A) (hm : ∀ i, (m i).IsMaximal)
    (h : ∏ i, m i = 0) :
    (IsNoetherianRing A ↔ IsArtinianRing A) ∧ (IsNoetherianRing A → Module.length A A ≠ ⊤) := by
  have h0 : Ring.KrullDimLE 0 A := by
    refine Ring.krullDimLE_zero_iff.mpr fun p hp => ?_
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_le hp).mp (h.le.trans bot_le : ∏ i, m i ≤ p)
    exact (hm i).eq_of_le hp.ne_top hi ▸ hm i
  have h1 : IsNoetherianRing A ↔ IsArtinianRing A :=
    ⟨fun _ => isArtinianRing_iff_krullDimLE_zero.mpr h0, fun _ => inferInstance⟩
  exact ⟨h1, fun hA => have := h1.mp hA; Module.length_ne_top⟩

/-- **Akizuki's theorem.** A ring is Artinian exactly when it is Noetherian and every prime ideal
is maximal. For `A ≠ 0` the second condition says that `dim A = 0`. -/
@[book "thm:nart-akizuki"]
theorem nart_akizuki :
    (IsArtinianRing A ↔ IsNoetherianRing A ∧ ∀ p : Ideal A, p.IsPrime → p.IsMaximal) ∧
      (Nontrivial A → ((∀ p : Ideal A, p.IsPrime → p.IsMaximal) ↔ prspDim A = 0)) := by
  refine ⟨?_, fun _ => ?_⟩
  · rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero, Ring.krullDimLE_zero_iff]
  · rw [← Ring.krullDimLE_zero_iff]
    exact ringKrullDimZero_iff_ringKrullDim_eq_zero

/-! ### The structure theorem -/

section Structure

variable {ι : Type v} {B : ι → Type u} [∀ j, CommRing (B j)]

/-- For an isomorphism `e` of `A` with a finite product of rings, an element of `A` that `e` sends
to the element with `1` at the place `j` and `0` elsewhere. -/
private theorem nart_exists_idem (e : A ≃+* Π j, B j) (j : ι) :
    ∃ c : A, e c j = 1 ∧ ∀ i, i ≠ j → e c i = 0 := by
  classical
  refine ⟨e.symm (Pi.single j 1), by simp, fun i hi => by simp [hi]⟩

/-- A factor `B j` of a finite product that is isomorphic to `A` is, if it is local, the
localization of `A` at the inverse image of the maximal ideal of `B j`. -/
private theorem nart_factor (e : A ≃+* Π j, B j) (j : ι) [IsLocalRing (B j)] :
    let f : A →+* B j := (Pi.evalRingHom B j).comp e.toRingHom
    Nonempty (B j ≃+*
      Localization.AtPrime ((IsLocalRing.maximalIdeal (B j)).comap f)) := by
  intro f
  let : Algebra A (B j) := f.toAlgebra
  have hf : ∀ a, algebraMap A (B j) a = e a j := fun _ => rfl
  obtain ⟨c, hc, hc'⟩ := nart_exists_idem e j
  set p := (IsLocalRing.maximalIdeal (B j)).comap f with hp
  have hmem : ∀ a, a ∈ p ↔ ¬ IsUnit (e a j) := fun a => Iff.rfl
  have : IsLocalization p.primeCompl (B j) := by
    refine ⟨fun y => ?_, fun z => ?_, fun {a b} hab => ?_⟩
    · exact not_not.mp fun h => y.2 ((hmem _).mpr h)
    · classical
      refine ⟨(e.symm (Pi.single j z), 1), ?_⟩
      simp [hf]
    · refine ⟨⟨c, fun h => (hmem c).mp h (hc ▸ isUnit_one)⟩, e.injective (funext fun i => ?_)⟩
      by_cases hi : i = j
      · subst hi
        simpa [hc, hf] using hab
      · simp [hc' i hi]
  exact ⟨(IsLocalization.algEquiv p.primeCompl (B j) (Localization.AtPrime p)).toRingEquiv⟩

/-- The structure theorem, the part on uniqueness, for any finite product of local rings. -/
theorem nart_structure_unique [Finite ι] (e : A ≃+* Π j, B j) [∀ j, IsLocalRing (B j)] :
    ∃ σ : ι ≃ MaximalSpectrum A,
      ∀ j, Nonempty (B j ≃+* Localization.AtPrime (σ j).asIdeal) := by
  let f (j : ι) : A →+* B j := (Pi.evalRingHom B j).comp e.toRingHom
  have hf : ∀ j, Function.Surjective (f j) := fun j =>
    (Function.surjective_eval j).comp e.surjective
  let m (j : ι) : MaximalSpectrum A :=
    ⟨(IsLocalRing.maximalIdeal (B j)).comap (f j), Ideal.comap_isMaximal_of_surjective _ (hf j)⟩
  have hmem : ∀ j a, a ∈ (m j).asIdeal ↔ ¬ IsUnit (e a j) := fun _ _ => Iff.rfl
  have hinj : Function.Injective m := by
    intro i j hij
    by_contra hne
    obtain ⟨c, hc, hc'⟩ := nart_exists_idem e i
    have h1 : c ∈ (m j).asIdeal := by
      rw [hmem, hc' j (Ne.symm hne)]
      exact not_isUnit_zero
    rw [← hij, hmem, hc] at h1
    exact h1 isUnit_one
  have hsurj : Function.Surjective m := by
    classical
    intro q
    have := Fintype.ofFinite ι
    have hsum : ∑ j, e.symm (Pi.single j (1 : B j)) = 1 := by
      rw [← map_sum, ← map_one e.symm]
      congr 1
      exact Finset.univ_sum_single (1 : Π j, B j)
    obtain ⟨j, hj⟩ : ∃ j, e.symm (Pi.single j (1 : B j)) ∉ q.asIdeal := by
      by_contra h
      push Not at h
      exact q.isMaximal.ne_top
        ((Ideal.eq_top_iff_one _).mpr (hsum ▸ Ideal.sum_mem _ fun j _ => h j))
    refine ⟨j, MaximalSpectrum.ext (q.isMaximal.eq_of_le (m j).isMaximal.ne_top ?_).symm⟩
    intro a ha
    rw [hmem]
    rintro ⟨u, hu⟩
    refine hj ?_
    have : e.symm (Pi.single j (1 : B j)) = a * e.symm (Pi.single j (↑u⁻¹ : B j)) := by
      apply e.injective
      funext i
      by_cases hi : i = j
      · subst hi
        simp [← hu]
      · simp [hi]
    exact this ▸ Ideal.mul_mem_right _ _ ha
  exact ⟨Equiv.ofBijective m ⟨hinj, hsurj⟩, fun j => nart_factor e j⟩

end Structure

/-- **The structure theorem for Artinian rings.** Let `A` be an Artinian ring. The natural map from
`A` to the product of the localizations at its maximal ideals is an isomorphism, and each of these
localizations is an Artinian local ring. If `A` is isomorphic to a product `B₁ × ⋯ × Bₛ` of
Artinian local rings, then the `Bⱼ` are, after a renumbering, the localizations of `A` at its
maximal ideals. In particular `s` is the number of maximal ideals.

In Lean: the renumbering is a bijection `σ` of `Fin s` with `MaximalSpectrum A`. This part does not
need that the `Bⱼ` are Artinian. -/
@[book "thm:nart-structure"]
theorem nart_structure (A : Type u) [CommRing A] [IsArtinianRing A] :
    (Function.Bijective (MaximalSpectrum.toPiLocalization A) ∧
      ∀ m : MaximalSpectrum A, IsArtinianRing (Localization.AtPrime m.asIdeal) ∧
        IsLocalRing (Localization.AtPrime m.asIdeal)) ∧
      ∀ (s : ℕ) (B : Fin s → Type u) [∀ j, CommRing (B j)] [∀ j, IsLocalRing (B j)],
        (A ≃+* Π j, B j) → ∃ σ : Fin s ≃ MaximalSpectrum A,
          ∀ j, Nonempty (B j ≃+* Localization.AtPrime (σ j).asIdeal) :=
  ⟨⟨(MaximalSpectrum.toPiLocalizationEquiv A).bijective, fun _ => ⟨inferInstance, inferInstance⟩⟩,
    fun _ _ _ _ e => nart_structure_unique e⟩

/-! ### Artinian local rings -/

/-- An Artinian local ring: a ring that is Artinian and local. Its maximal ideal is
`IsLocalRing.maximalIdeal A` and its residue field is `IsLocalRing.ResidueField A`. -/
@[book "def:nart-artinian-local"]
def NartArtinianLocal (A : Type u) [CommRing A] : Prop := IsArtinianRing A ∧ IsLocalRing A

open IsLocalRing in
/-- One step of the filtration of a local ring by the powers of the maximal ideal. -/
private theorem nart_length_step (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (i : ℕ) :
    Module.length A ↥(maximalIdeal A ^ i) = Module.length A ↥(maximalIdeal A ^ (i + 1)) +
      (Module.finrank (A ⧸ maximalIdeal A) (↥(maximalIdeal A ^ i) ⧸
        (maximalIdeal A • ⊤ : Submodule A ↥(maximalIdeal A ^ i))) : ℕ∞) := by
  set m := maximalIdeal A
  set N : Submodule A ↥(m ^ i) := m • ⊤ with hN
  have h1 := Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype
    N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
  have h2 : N.map (Submodule.subtype (m ^ i)) = m ^ (i + 1) := by
    rw [hN, Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, pow_succ']
    rfl
  have h3 : Module.length A N = Module.length A ↥(m ^ (i + 1)) := by
    rw [(Submodule.equivMapOfInjective _ (Submodule.injective_subtype (m ^ i)) N).length_eq, h2]
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have h4 : Module.length A (↥(m ^ i) ⧸ N) = Module.length (A ⧸ m) (↥(m ^ i) ⧸ N) :=
    Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
  have h5 : Module.Finite (A ⧸ m) (↥(m ^ i) ⧸ N) := Module.Finite.of_restrictScalars_finite A _ _
  rw [h1, h3, h4, Module.length_eq_finrank]

open IsLocalRing in
/-- **Proposition (the length of an Artinian local ring).** Let `(A, m, k)` be an Artinian local
ring. Then `mⁿ = 0` for some `n`, each `mⁱ / mⁱ⁺¹` is a vector space of finite dimension over `k`,
and for such an `n` the length of `A` is the sum of the dimensions of `mⁱ / mⁱ⁺¹` for `i < n`.

In Lean: `mⁱ / mⁱ⁺¹` is the quotient of the module `mⁱ` by its submodule `m • mⁱ`, on which
`A ⧸ m` acts. -/
@[book "prop:nart-local-length"]
theorem nart_local_length (A : Type u) [CommRing A] [IsLocalRing A] [IsArtinianRing A] :
    ((∃ n, maximalIdeal A ^ n = ⊥) ∧
      ∀ i, Module.Finite (A ⧸ maximalIdeal A) (↥(maximalIdeal A ^ i) ⧸
        (maximalIdeal A • ⊤ : Submodule A ↥(maximalIdeal A ^ i)))) ∧
      ∀ n, maximalIdeal A ^ n = ⊥ → Module.length A A =
        ((∑ i ∈ Finset.range n, Module.finrank (A ⧸ maximalIdeal A) (↥(maximalIdeal A ^ i) ⧸
          (maximalIdeal A • ⊤ : Submodule A ↥(maximalIdeal A ^ i))) : ℕ) : ℕ∞) := by
  refine ⟨⟨(isArtinianRing_iff_isNilpotent_maximalIdeal A).mp inferInstance,
    fun i => Module.Finite.of_restrictScalars_finite A _ _⟩, fun n hn => ?_⟩
  have key : ∀ j, Module.length A A = Module.length A ↥(maximalIdeal A ^ j) +
      ((∑ i ∈ Finset.range j, Module.finrank (A ⧸ maximalIdeal A) (↥(maximalIdeal A ^ i) ⧸
        (maximalIdeal A • ⊤ : Submodule A ↥(maximalIdeal A ^ i))) : ℕ) : ℕ∞) := by
    intro j
    induction j with
    | zero =>
      rw [Finset.sum_range_zero, Nat.cast_zero, add_zero, pow_zero, Ideal.one_eq_top]
      exact Submodule.topEquiv.length_eq.symm
    | succ j ih =>
      rw [ih, nart_length_step A j, Finset.sum_range_succ, Nat.cast_add]
      ring
  rw [key n, hn, Module.length_bot, zero_add]

/-- The dimension of an Artinian local algebra `B` over a field `k` is the length of `B` times the
degree of its residue field over `k`. -/
private theorem nart_length_field (k : Type v) [Field k] (B : Type u) [CommRing B] [Algebra k B]
    [IsLocalRing B] [Module.Finite k (IsLocalRing.ResidueField B)] :
    Module.length k B =
      Module.length B B * (Module.finrank k (IsLocalRing.ResidueField B) : ℕ∞) := by
  have h : Module.length k (IsLocalRing.ResidueField B) =
      Module.length (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField B) :=
    Module.length_eq_of_surjective IsLocalRing.residue_surjective
  rw [IsLocalRing.length_restrictScalars k B B, ← h, Module.length_eq_finrank]

/-- **Proposition (finite algebras over a field).** Let `A` be a `k`-algebra of finite dimension
over a field `k`. Then `A` is Artinian, and the dimension of `A` over `k` is the sum over the
maximal ideals `m` of the products of the length of the ring `A_m` with the degree `[A/m : k]`. In
particular the number of maximal ideals is at most the dimension. -/
@[book "prop:nart-finite-algebra"]
theorem nart_finite_algebra (k : Type v) [Field k] (A : Type u) [CommRing A] [Algebra k A]
    [Module.Finite k A] [Fintype (MaximalSpectrum A)] :
    IsArtinianRing A ∧
      ((Module.finrank k A : ℕ∞) = ∑ m : MaximalSpectrum A,
        Module.length (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal) *
          (Module.finrank k (A ⧸ m.asIdeal) : ℕ∞)) ∧
        Fintype.card (MaximalSpectrum A) ≤ Module.finrank k A := by
  have hA : IsArtinianRing A := IsArtinianRing.of_finite k A
  have hterm : ∀ m : MaximalSpectrum A, Module.length k (Localization.AtPrime m.asIdeal) =
      Module.length (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal) *
        (Module.finrank k (A ⧸ m.asIdeal) : ℕ∞) := by
    intro m
    let e : (A ⧸ m.asIdeal) ≃ₗ[k] m.asIdeal.ResidueField :=
      ((AlgEquiv.ofBijective (Algebra.ofId (A ⧸ m.asIdeal) m.asIdeal.ResidueField)
        m.asIdeal.bijective_algebraMap_quotient_residueField).restrictScalars k).toLinearEquiv
    have : Module.Finite k m.asIdeal.ResidueField := Module.Finite.equiv e
    rw [nart_length_field k, e.finrank_eq]
  have hsum : (Module.finrank k A : ℕ∞) = ∑ m : MaximalSpectrum A,
      Module.length (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal) *
        (Module.finrank k (A ⧸ m.asIdeal) : ℕ∞) := by
    rw [← Module.length_eq_finrank,
      ((MaximalSpectrum.toPiLocalizationEquiv A).restrictScalars k).toLinearEquiv.length_eq,
      Module.length_pi_of_fintype]
    exact Finset.sum_congr rfl fun m _ => hterm m
  refine ⟨hA, hsum, ?_⟩
  rw [← Nat.cast_le (α := ℕ∞), hsum, Fintype.card, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have h1 : 0 < Module.finrank k (A ⧸ m.asIdeal) := Module.finrank_pos
  rw [Nat.cast_one]
  exact one_le_mul (Order.one_le_iff_pos.mpr Module.length_pos) (by exact_mod_cast h1)

/-- **Corollary (Artinian rings and their spectra).** For a Noetherian ring `A` the following are
equivalent: `A` is Artinian; `A` has finitely many prime ideals, and all of them are maximal;
`Spec A` is finite and discrete. -/
@[book "cor:nart-discrete"]
theorem nart_discrete (A : Type u) [CommRing A] [IsNoetherianRing A] :
    List.TFAE [IsArtinianRing A,
      Finite (PrimeSpectrum A) ∧ ∀ p : PrimeSpectrum A, p.asIdeal.IsMaximal,
      Finite (PrimeSpectrum A) ∧ DiscreteTopology (PrimeSpectrum A)] := by
  tfae_have 1 → 3 := fun _ =>
    have : Finite (PrimeSpectrum A) := inferInstance
    ⟨this, discreteTopology_iff_finite_and_krullDimLE_zero.mpr ⟨this, inferInstance⟩⟩
  tfae_have 3 → 2 := fun ⟨h, h'⟩ =>
    ⟨h, fun p => Ring.krullDimLE_zero_iff.mp
      (discreteTopology_iff_finite_and_krullDimLE_zero.mp h').2 _ p.isPrime⟩
  tfae_have 2 → 1 := fun ⟨_, h⟩ =>
    isArtinianRing_iff_krullDimLE_zero.mpr (Ring.krullDimLE_zero_iff.mpr fun p hp => h ⟨p, hp⟩)
  tfae_finish

end Math3.A7
