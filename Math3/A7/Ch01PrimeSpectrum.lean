/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Math3.Core

/-!
# A7 Chapter 1: Prime ideals and the spectrum

The statements of Chapter 1 of A7 Commutative Algebra. The prime spectrum is Mathlib's
`PrimeSpectrum A`. A point `p` of it holds the prime ideal `p.asIdeal`. The closed set `V(I)` is
`PrimeSpectrum.zeroLocus I`, the open set `D(f)` is `PrimeSpectrum.basicOpen f`, and the ideal
`I(Y)` is `PrimeSpectrum.vanishingIdeal Y`.

All the labelled statements of the chapter are stated here. The parts of the statements that are
not stated are named in the docstring of each declaration.
-/

namespace Math3.A7

open PrimeSpectrum TopologicalSpace

universe u v

variable {A : Type u} [CommRing A]

/-! ### The spectrum and the radical -/

/-- The prime spectrum of `A` is the set `Spec A` of the prime ideals of `A`.

In Lean: Mathlib's structure `PrimeSpectrum A`, a prime ideal `asIdeal` with a proof that it is
prime. The value of `f` at a point is `prsp_vanishes_iff`. -/
@[book "def:prsp-spectrum"]
abbrev PrspSpectrum (A : Type u) [CommRing A] : Type u := PrimeSpectrum A

/-- The element `f` vanishes at `p`, that is, its image in the field of fractions of `A / p` is
zero, exactly when `f` lies in `p`. -/
theorem prsp_vanishes_iff (p : PrimeSpectrum A) (f : A) :
    algebraMap (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal)) (Ideal.Quotient.mk p.asIdeal f) = 0 ↔
      f ∈ p.asIdeal := by
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

/-- The nilradical of `A` is the set of the nilpotent elements of `A`.

In Lean: Mathlib's ideal `nilradical A`, the radical of the ideal `0`. Its members are the
nilpotent elements, by `prsp_mem_nilradical`. -/
@[book "def:prsp-nilradical"]
abbrev prspNilradical (A : Type u) [CommRing A] : Ideal A := nilradical A

/-- An element lies in the nilradical exactly when it is nilpotent. -/
theorem prsp_mem_nilradical (f : A) : f ∈ prspNilradical A ↔ IsNilpotent f := mem_nilradical

/-- **Theorem (the nilradical is the intersection of the primes).** The nilradical of `A` is the
intersection of all prime ideals of `A`. So `f` lies in every prime exactly when `f` is
nilpotent. -/
@[book "thm:prsp-nilradical"]
theorem prsp_nilradical_eq (A : Type u) [CommRing A] :
    (prspNilradical A = ⨅ p : PrimeSpectrum A, p.asIdeal) ∧
      ∀ f : A, (∀ p : PrimeSpectrum A, f ∈ p.asIdeal) ↔ IsNilpotent f := by
  have h : prspNilradical A = ⨅ p : PrimeSpectrum A, p.asIdeal := PrimeSpectrum.nilradical_eq_iInf
  refine ⟨h, fun f => ?_⟩
  rw [← mem_nilradical, show nilradical A = _ from h, Submodule.mem_iInf]

/-- The radical of an ideal `I` is the set of the elements with a power in `I`.

In Lean: Mathlib's `Ideal.radical`. Its members have a power `f ^ n` in `I` with `n ≥ 1`, by
`prsp_mem_radical`. -/
@[book "def:prsp-radical"]
abbrev prspRadical (I : Ideal A) : Ideal A := I.radical

/-- An element lies in the radical of `I` exactly when a power with a positive exponent lies in
`I`. -/
theorem prsp_mem_radical (I : Ideal A) (f : A) :
    f ∈ prspRadical I ↔ ∃ n : ℕ, 1 ≤ n ∧ f ^ n ∈ I := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, Nat.le_add_left 1 n, by rw [pow_succ]; exact I.mul_mem_right f hn⟩
  · rintro ⟨n, -, hn⟩
    exact ⟨n, hn⟩

/-- **Corollary (the radical is the intersection of the primes above).** The radical of `I` is the
intersection of the prime ideals that contain `I`. -/
@[book "cor:prsp-radical-primes"]
theorem prsp_radical_eq (I : Ideal A) : prspRadical I = sInf {J : Ideal A | I ≤ J ∧ J.IsPrime} :=
  Ideal.radical_eq_sInf I

/-- A ring `A` is reduced if its nilradical is zero.

In Lean: Mathlib's class `IsReduced A`, which says that every nilpotent element is zero. The two
forms agree by `prsp_reduced_iff`. The second part of the definition is `PrspRadicalIdeal`. -/
@[book "def:prsp-reduced"]
abbrev PrspReduced (A : Type u) [CommRing A] : Prop := IsReduced A

/-- A ring is reduced exactly when its nilradical is zero. -/
theorem prsp_reduced_iff : PrspReduced A ↔ prspNilradical A = ⊥ := nilradical_eq_bot_iff.symm

/-- An ideal `I` is a radical ideal if it is equal to its radical.

In Lean: Mathlib's `Ideal.IsRadical`, which asks that the radical lies in `I`. The two forms agree
by `prsp_radicalIdeal_iff`. -/
@[book "def:prsp-reduced"]
abbrev PrspRadicalIdeal (I : Ideal A) : Prop := I.IsRadical

/-- An ideal is a radical ideal exactly when it is equal to its radical. -/
theorem prsp_radicalIdeal_iff (I : Ideal A) : PrspRadicalIdeal I ↔ prspRadical I = I :=
  Ideal.radical_eq_iff.symm

/-! ### The Zariski topology -/

/-- **Proposition (the rules for the sets V(I)).** `V(0)` is the whole spectrum and `V(1)` is
empty. The set of a sum of ideals is the intersection of their sets. The sets of `I I'` and of
`I ∩ I'` are both the union of `V(I)` and `V(I')`. A larger ideal has a smaller set. -/
@[book "prop:prsp-closed-sets"]
theorem prsp_closed_sets {ι : Type v} (I J : Ideal A) (K : ι → Ideal A) :
    (zeroLocus ((⊥ : Ideal A) : Set A) = Set.univ ∧ zeroLocus ((⊤ : Ideal A) : Set A) = ∅) ∧
      zeroLocus ((⨆ i, K i : Ideal A) : Set A) = ⋂ i, zeroLocus (K i : Set A) ∧
      (zeroLocus ((I * J : Ideal A) : Set A) = zeroLocus (I : Set A) ∪ zeroLocus (J : Set A) ∧
        zeroLocus ((I ⊓ J : Ideal A) : Set A) = zeroLocus (I : Set A) ∪ zeroLocus (J : Set A)) ∧
      (I ≤ J → zeroLocus (J : Set A) ⊆ zeroLocus (I : Set A)) :=
  ⟨⟨zeroLocus_bot, zeroLocus_empty_iff_eq_top.mpr rfl⟩, zeroLocus_iSup K,
    ⟨zeroLocus_mul I J, zeroLocus_inf I J⟩, fun h => zeroLocus_anti_mono_ideal h⟩

/-- The Zariski topology on `Spec A` is the topology whose closed sets are the sets `V(I)`.

In Lean: Mathlib's instance `PrimeSpectrum.zariskiTopology`. Its closed sets are the sets `V(I)`
by `prsp_isClosed_iff`. -/
@[book "def:prsp-zariski"]
abbrev prspZariski (A : Type u) [CommRing A] : TopologicalSpace (PrimeSpectrum A) :=
  PrimeSpectrum.zariskiTopology

/-- A subset of the spectrum is closed exactly when it is `V(I)` for an ideal `I`. -/
theorem prsp_isClosed_iff (Z : Set (PrimeSpectrum A)) :
    @IsClosed _ (prspZariski A) Z ↔ ∃ I : Ideal A, Z = zeroLocus (I : Set A) :=
  isClosed_iff_zeroLocus_ideal Z

/-- **Proposition (the spectrum is quasi-compact).** Every cover of `Spec A` by open sets has a
finite subcover. -/
@[book "prop:prsp-quasi-compact"]
theorem prsp_quasi_compact {ι : Type v} (U : ι → Set (PrimeSpectrum A)) (hU : ∀ i, IsOpen (U i))
    (hc : ⋃ i, U i = Set.univ) : ∃ t : Finset ι, ⋃ i ∈ t, U i = Set.univ := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hc.symm.subset
  exact ⟨t, Set.univ_subset_iff.mp ht⟩

/-- **Proposition (a ring map gives a continuous map).** The map `q ↦ φ⁻¹(q)` from `Spec B` to
`Spec A` is continuous. The inverse image of `V(I)` is `V(φ(I) B)`, and the inverse image of `D(f)`
is `D(φ(f))`. For the quotient map to `A / I` it is a homeomorphism onto the closed set `V(I)`.

In Lean: the last part says that the map is a closed embedding with the range `V(I)`. -/
@[book "prop:prsp-functorial"]
theorem prsp_functorial {B : Type v} [CommRing B] (φ : A →+* B) (I : Ideal A) (f : A) :
    (Continuous (comap φ) ∧
      comap φ ⁻¹' zeroLocus (I : Set A) = zeroLocus (I.map φ : Set B) ∧
      comap φ ⁻¹' (basicOpen f : Set (PrimeSpectrum A)) = basicOpen (φ f)) ∧
      Topology.IsClosedEmbedding (comap (Ideal.Quotient.mk I)) ∧
      Set.range (comap (Ideal.Quotient.mk I)) = zeroLocus (I : Set A) := by
  refine ⟨⟨continuous_comap φ, ?_, ?_⟩,
    isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, ?_⟩
  · rw [preimage_comap_zeroLocus, Ideal.map, zeroLocus_span]
  · ext q
    simp
  · rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]

/-! ### Closed sets and radical ideals -/

/-- **Theorem (radical ideals and closed sets).** For every ideal, `I(V(I)) = rad(I)`. For every
subset `Y` of the spectrum, `V(I(Y))` is the closure of `Y`. So `V` and `I` are inverse bijections
between the radical ideals and the closed subsets, and both reverse inclusions.

In Lean: the last sentence is stated as the two composites on radical ideals and on closed sets,
and as two equivalences for the inclusions. -/
@[book "thm:prsp-correspondence"]
theorem prsp_correspondence (A : Type u) [CommRing A] :
    (∀ I : Ideal A, vanishingIdeal (zeroLocus (I : Set A)) = I.radical) ∧
      (∀ Y : Set (PrimeSpectrum A), zeroLocus (vanishingIdeal Y : Set A) = closure Y) ∧
      (∀ I : Ideal A, I.IsRadical → vanishingIdeal (zeroLocus (I : Set A)) = I) ∧
      (∀ Z : Set (PrimeSpectrum A), IsClosed Z →
        (vanishingIdeal Z).IsRadical ∧ zeroLocus (vanishingIdeal Z : Set A) = Z) ∧
      (∀ I J : Ideal A, I.IsRadical → (zeroLocus (I : Set A) ⊆ zeroLocus (J : Set A) ↔ J ≤ I)) ∧
      ∀ Y Z : Set (PrimeSpectrum A), IsClosed Z →
        (Y ⊆ Z ↔ vanishingIdeal Z ≤ vanishingIdeal Y) := by
  refine ⟨vanishingIdeal_zeroLocus_eq_radical, zeroLocus_vanishingIdeal_eq_closure,
    fun I hI => by rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical],
    fun Z hZ => ⟨isRadical_vanishingIdeal Z, by
      rw [zeroLocus_vanishingIdeal_eq_closure, hZ.closure_eq]⟩, fun I J hI => ?_,
    fun Y Z hZ => vanishingIdeal_anti_mono_iff hZ⟩
  rw [zeroLocus_subset_zeroLocus_iff, hI.radical]

/-- **Proposition (idempotents and the pieces of the spectrum).** The map `e ↦ V(1 - e)` is a
bijection from the idempotents of `A` to the subsets of `Spec A` that are open and closed. So for
`A ≠ 0`, the spectrum is connected exactly when `0` and `1` are the only idempotents.

In Lean: the bijection is stated as a statement of unique existence, with the fact that each
`V(1 - e)` is open and closed. -/
@[book "prop:prsp-idempotents"]
theorem prsp_idempotents (A : Type u) [CommRing A] :
    (∀ e : A, IsIdempotentElem e → IsClopen (zeroLocus ({1 - e} : Set A))) ∧
      (∀ Z : Set (PrimeSpectrum A), IsClopen Z →
        ∃! e : A, IsIdempotentElem e ∧ Z = zeroLocus ({1 - e} : Set A)) ∧
      (Nontrivial A → (ConnectedSpace (PrimeSpectrum A) ↔
        ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1)) := by
  have key : ∀ e : A, IsIdempotentElem e →
      zeroLocus ({1 - e} : Set A) = (basicOpen e : Set (PrimeSpectrum A)) := fun e he =>
    (basicOpen_eq_zeroLocus_of_isIdempotentElem e he).symm
  have uniq : ∀ e f : A, IsIdempotentElem e → IsIdempotentElem f →
      (basicOpen e : Set (PrimeSpectrum A)) = basicOpen f → e = f := fun e f he hf h => by
    have h' : isIdempotentElemEquivClopens (⟨e, he⟩ : {e : A // IsIdempotentElem e}) =
        isIdempotentElemEquivClopens ⟨f, hf⟩ := Clopens.ext h
    exact congrArg Subtype.val (isIdempotentElemEquivClopens.injective h')
  refine ⟨fun e he => ?_, fun Z hZ => ?_, fun _ => ⟨fun hc e he => ?_, fun h => ?_⟩⟩
  · rw [key e he]
    exact PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
  · obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hZ
    refine ⟨e, ⟨he, (key e he).symm⟩, fun f hf => ?_⟩
    exact uniq f e hf.1 he (((key f hf.1).symm.trans hf.2.symm))
  · rcases _root_.isClopen_iff.mp (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩) with h | h
    · exact Or.inl (uniq e 0 he IsIdempotentElem.zero (by rw [h]; simp))
    · exact Or.inr (uniq e 1 he IsIdempotentElem.one (by rw [h]; simp))
  · refine connectedSpace_iff_clopen.mpr ⟨inferInstance, fun Z hZ => ?_⟩
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hZ
    rcases h e he with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)

/-! ### Irreducible components -/

/-- A topological space is irreducible if it is not empty and is not the union of two closed
subsets that both differ from the space.

In Lean: Mathlib's class `IrreducibleSpace X`, with `IsIrreducible s` for a subset. The form of the
book is `prsp_irreducible_iff`. The irreducible components are `prspComponents`. -/
@[book "def:prsp-irreducible"]
abbrev PrspIrreducible (X : Type u) [TopologicalSpace X] : Prop := IrreducibleSpace X

/-- A space is irreducible exactly when it is not empty and, for two closed subsets with the union
`X`, one of them is `X`. -/
theorem prsp_irreducible_iff (X : Type u) [TopologicalSpace X] :
    PrspIrreducible X ↔ Nonempty X ∧
      ∀ F G : Set X, IsClosed F → IsClosed G → F ∪ G = Set.univ → F = Set.univ ∨ G = Set.univ := by
  rw [PrspIrreducible, irreducibleSpace_def, IsIrreducible,
    isPreirreducible_iff_isClosed_union_isClosed, Set.top_eq_univ, ← Set.nonempty_iff_univ_nonempty]
  simp only [Set.univ_subset_iff]

/-- The irreducible components of `X`: the irreducible subsets that lie in no larger irreducible
subset.

In Lean: Mathlib's `irreducibleComponents X`, the set of the maximal irreducible subsets. -/
@[book "def:prsp-irreducible"]
abbrev prspComponents (X : Type u) [TopologicalSpace X] : Set (Set X) := irreducibleComponents X

/-- A point `z` is a generic point of `Z` if the closure of `{z}` is `Z`.

In Lean: Mathlib's `IsGenericPoint z Z`. Such a set `Z` is closed. -/
@[book "def:prsp-generic-point"]
abbrev PrspGenericPoint {X : Type u} [TopologicalSpace X] (z : X) (Z : Set X) : Prop :=
  IsGenericPoint z Z

/-- **Theorem (primes and irreducible closed sets).** A closed subset `Z` of the spectrum is
irreducible exactly when `Z = V(p)` for a prime `p`. Then `p = I(Z)`, and `p` is the only generic
point of `Z`. So `p ↦ V(p)` is a bijection onto the set of the irreducible closed subsets. -/
@[book "thm:prsp-irreducible"]
theorem prsp_irreducible_closed (A : Type u) [CommRing A] :
    (∀ Z : Set (PrimeSpectrum A), IsClosed Z →
      (IsIrreducible Z ↔ ∃ p : PrimeSpectrum A, Z = zeroLocus (p.asIdeal : Set A))) ∧
      (∀ p : PrimeSpectrum A, vanishingIdeal (zeroLocus (p.asIdeal : Set A)) = p.asIdeal ∧
        ∀ q : PrimeSpectrum A, IsGenericPoint q (zeroLocus (p.asIdeal : Set A)) ↔ q = p) ∧
      Set.BijOn (fun p : PrimeSpectrum A => zeroLocus (p.asIdeal : Set A)) Set.univ
        {Z | IsClosed Z ∧ IsIrreducible Z} := by
  have h1 : ∀ Z : Set (PrimeSpectrum A), IsClosed Z →
      (IsIrreducible Z ↔ ∃ p : PrimeSpectrum A, Z = zeroLocus (p.asIdeal : Set A)) := by
    intro Z hZ
    rw [isIrreducible_iff_vanishingIdeal_isPrime]
    constructor
    · intro h
      exact ⟨⟨_, h⟩, by
        change Z = zeroLocus (vanishingIdeal Z : Set A)
        rw [zeroLocus_vanishingIdeal_eq_closure, hZ.closure_eq]⟩
    · rintro ⟨p, rfl⟩
      rw [vanishingIdeal_zeroLocus_eq_radical, p.isPrime.radical]
      exact p.isPrime
  have h2 : ∀ p : PrimeSpectrum A, vanishingIdeal (zeroLocus (p.asIdeal : Set A)) = p.asIdeal :=
    fun p => by rw [vanishingIdeal_zeroLocus_eq_radical, p.isPrime.radical]
  have h3 : ∀ p q : PrimeSpectrum A,
      zeroLocus (q.asIdeal : Set A) = zeroLocus (p.asIdeal : Set A) → q = p := fun p q h =>
    PrimeSpectrum.ext (by rw [← h2 q, h, h2 p])
  refine ⟨h1, fun p => ⟨h2 p, fun q => ?_⟩, fun p _ => ?_, fun p _ q _ h => h3 q p h, ?_⟩
  · rw [isGenericPoint_def, PrimeSpectrum.closure_singleton]
    exact ⟨h3 p q, fun h => by rw [h]⟩
  · exact ⟨isClosed_zeroLocus _, (h1 _ (isClosed_zeroLocus _)).mpr ⟨p, rfl⟩⟩
  · rintro Z ⟨hZ, hi⟩
    obtain ⟨p, rfl⟩ := (h1 Z hZ).mp hi
    exact ⟨p, Set.mem_univ p, rfl⟩

/-- **Proposition (every prime contains a minimal prime).** A prime that contains `I` contains a
prime that is minimal over `I`. In particular, every prime contains a minimal prime of `A`. -/
@[book "prop:prsp-minimal-exist"]
theorem prsp_minimal_exist (I p : Ideal A) [p.IsPrime] :
    (I ≤ p → ∃ q ∈ I.minimalPrimes, q ≤ p) ∧ ∃ q ∈ minimalPrimes A, q ≤ p :=
  ⟨fun h => Ideal.exists_minimalPrimes_le h, Ideal.exists_minimalPrimes_le bot_le⟩

/-- **Corollary (minimal primes and irreducible components).** The irreducible components of
`Spec A` are the sets `V(p)` for the minimal primes `p`, and the generic points of the components
are the minimal primes. The irreducible components of `V(I)` are the sets `V(p)` for the primes
`p` minimal over `I`.

In Lean: a component of `V(I)` is a maximal irreducible subset of `V(I)`. -/
@[book "cor:prsp-minimal-components"]
theorem prsp_minimal_components (I : Ideal A) :
    irreducibleComponents (PrimeSpectrum A) =
        (fun p : Ideal A => zeroLocus (p : Set A)) '' minimalPrimes A ∧
      (∀ p : PrimeSpectrum A, p.asIdeal ∈ minimalPrimes A ↔
        ∃ Z ∈ irreducibleComponents (PrimeSpectrum A), IsGenericPoint p Z) ∧
      {Z | Maximal (fun s : Set (PrimeSpectrum A) => IsIrreducible s ∧ s ⊆ zeroLocus (I : Set A)) Z}
        = (fun p : Ideal A => zeroLocus (p : Set A)) '' I.minimalPrimes := by
  have h1 := (zeroLocus_minimalPrimes A).symm
  refine ⟨h1, fun p => ⟨fun hp => ⟨zeroLocus (p.asIdeal : Set A), ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [h1]
    exact ⟨p.asIdeal, hp, rfl⟩
  · exact ((prsp_irreducible_closed A).2.1 p).2 p |>.mpr rfl
  · rintro ⟨Z, hZ, hp⟩
    rw [h1] at hZ
    obtain ⟨q, hq, rfl⟩ := hZ
    have := ((prsp_irreducible_closed A).2.1 ⟨q, hq.1.1⟩).2 p |>.mp hp
    rw [this]
    exact hq
  · ext Z
    constructor
    · rintro ⟨⟨hi, hs⟩, hm⟩
      have hc : closure Z ⊆ zeroLocus (I : Set A) :=
        closure_minimal hs (isClosed_zeroLocus _)
      have hZ : IsClosed Z := isClosed_of_closure_subset (hm ⟨hi.closure, hc⟩ subset_closure)
      obtain ⟨p, rfl⟩ := ((prsp_irreducible_closed A).1 Z hZ).mp hi
      have hIp : I ≤ p.asIdeal := hs (show p.asIdeal ≤ p.asIdeal from le_rfl)
      refine ⟨p.asIdeal, ⟨⟨p.isPrime, hIp⟩, fun q hq hqp => ?_⟩, rfl⟩
      have h := hm (y := zeroLocus (q : Set A))
        ⟨((prsp_irreducible_closed A).1 _ (isClosed_zeroLocus _)).mpr ⟨⟨q, hq.1⟩, rfl⟩,
          zeroLocus_anti_mono_ideal hq.2⟩ (zeroLocus_anti_mono_ideal hqp)
      exact h (show q ≤ (⟨q, hq.1⟩ : PrimeSpectrum A).asIdeal from le_rfl)
    · rintro ⟨p, hp, rfl⟩
      have hpp : p.IsPrime := hp.1.1
      refine ⟨⟨((prsp_irreducible_closed A).1 _ (isClosed_zeroLocus _)).mpr ⟨⟨p, hpp⟩, rfl⟩,
        zeroLocus_anti_mono_ideal hp.1.2⟩, ?_⟩
      rintro Y ⟨hY, hYs⟩ hle
      have hY' : (vanishingIdeal Y).IsPrime := isIrreducible_iff_vanishingIdeal_isPrime.mp hY
      have h2 : I ≤ vanishingIdeal Y := by
        intro f hf
        rw [mem_vanishingIdeal]
        exact fun q hq => hYs hq hf
      have h3 : vanishingIdeal Y ≤ p := by
        have := vanishingIdeal_anti_mono hle
        rwa [vanishingIdeal_zeroLocus_eq_radical, hpp.radical] at this
      have h4 : p ≤ vanishingIdeal Y := hp.2 ⟨hY', h2⟩ h3
      exact fun q hq f hf => (mem_vanishingIdeal Y f).mp (h4 hf) q hq

/-! ### Noetherian spaces -/

/-- A topological space is Noetherian if every descending chain of closed subsets stops.

In Lean: Mathlib's class `NoetherianSpace X`. The form with chains is `prsp_noetherian_iff`. -/
@[book "def:prsp-noetherian-space"]
abbrev PrspNoetherianSpace (X : Type u) [TopologicalSpace X] : Prop := NoetherianSpace X

/-- A space is Noetherian exactly when every descending sequence of closed subsets is constant from
some index on. -/
theorem prsp_noetherian_iff (X : Type u) [TopologicalSpace X] :
    PrspNoetherianSpace X ↔
      ∀ F : ℕ → Closeds X, Antitone F → ∃ n, ∀ m, n ≤ m → F n = F m := by
  have h : NoetherianSpace X ↔ WellFoundedLT (Closeds X) := (noetherianSpace_tfae X).out 1 2
  rw [PrspNoetherianSpace, h, ← wellFoundedGT_dual_iff,
    wellFoundedGT_iff_monotone_chain_condition]
  exact ⟨fun h F hF => h ⟨F, hF⟩, fun h F => h F F.monotone⟩

/-- **Proposition (the spectrum of a Noetherian ring).** The spectrum of a Noetherian ring is a
Noetherian topological space. -/
@[book "prop:prsp-noetherian-space"]
theorem prsp_noetherianSpace (A : Type u) [CommRing A] [IsNoetherianRing A] :
    PrspNoetherianSpace (PrimeSpectrum A) := inferInstance

/-- **Theorem (a Noetherian space has finitely many components).** A Noetherian space is the union
of finitely many irreducible closed subsets. If no one of them lies in another, then they are
exactly the irreducible components. -/
@[book "thm:prsp-components"]
theorem prsp_components (X : Type u) [TopologicalSpace X] [NoetherianSpace X] :
    (∃ S : Finset (Set X), (∀ Z ∈ S, IsClosed Z ∧ IsIrreducible Z) ∧ ⋃ Z ∈ S, Z = Set.univ) ∧
      ∀ S : Finset (Set X), (∀ Z ∈ S, IsClosed Z ∧ IsIrreducible Z) → ⋃ Z ∈ S, Z = Set.univ →
        (∀ Z ∈ S, ∀ Y ∈ S, Z ⊆ Y → Z = Y) → (S : Set (Set X)) = irreducibleComponents X := by
  have big : ∀ S : Finset (Set X), (∀ Z ∈ S, IsClosed Z ∧ IsIrreducible Z) →
      ⋃ Z ∈ S, Z = Set.univ → ∀ Y : Set X, IsIrreducible Y → ∃ Z ∈ S, Y ⊆ Z := by
    intro S hS hU Y hY
    refine (isIrreducible_iff_sUnion_isClosed.mp hY) S (fun Z hZ => (hS Z hZ).1) ?_
    rw [Set.sUnion_eq_biUnion]
    simp only [Finset.mem_coe]
    rw [hU]
    exact Set.subset_univ Y
  refine ⟨?_, fun S hS hU hn => ?_⟩
  · have hf := NoetherianSpace.finite_irreducibleComponents (α := X)
    refine ⟨hf.toFinset, fun Z hZ => ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset] at hZ
      exact ⟨isClosed_of_mem_irreducibleComponents Z hZ, hZ.1⟩
    · refine Set.eq_univ_of_forall fun x => ?_
      simp only [Set.Finite.mem_toFinset, Set.mem_iUnion]
      exact ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x,
        mem_irreducibleComponent⟩
  · ext Z
    constructor
    · intro hZ
      refine ⟨(hS Z hZ).2, fun Y hY hle => ?_⟩
      obtain ⟨W, hW, hYW⟩ := big S hS hU Y hY
      rw [hn Z hZ W hW (hle.trans hYW)]
      exact hYW
    · intro hZ
      obtain ⟨W, hW, hZW⟩ := big S hS hU Z hZ.1
      rw [Set.Subset.antisymm hZW (hZ.2 (hS W hW).2 hZW)]
      exact hW

/-! ### Dimension and height -/

/-- A chain of prime ideals of length `n` is a sequence of prime ideals
`p 0 < p 1 < ... < p n`.

In Lean: Mathlib's type `LTSeries (PrimeSpectrum A)` of the finite strictly increasing sequences,
with the length `length`. -/
@[book "def:prsp-chain"]
abbrev PrspChain (A : Type u) [CommRing A] : Type u := LTSeries (PrimeSpectrum A)

/-- The Krull dimension of `A` is the supremum of the lengths of the chains of prime ideals. For
the zero ring it is `-∞`.

In Lean: Mathlib's `ringKrullDim A` with values in `WithBot ℕ∞`. It is the supremum over all
chains, and the bottom element for the zero ring, by `prsp_dim_eq`. -/
@[book "def:prsp-krull-dimension"]
noncomputable abbrev prspDim (A : Type u) [CommRing A] : WithBot ℕ∞ := ringKrullDim A

/-- The dimension is the supremum of the lengths of the chains, and it is `-∞` for the zero
ring. -/
theorem prsp_dim_eq (A : Type u) [CommRing A] :
    (prspDim A = ⨆ c : PrspChain A, (c.length : WithBot ℕ∞)) ∧ (Subsingleton A → prspDim A = ⊥) :=
  ⟨rfl, fun _ => ringKrullDim_eq_bot_of_subsingleton⟩

/-- The height of a prime `p` is the supremum of the lengths of the chains of prime ideals that end
at `p`.

In Lean: Mathlib's `Order.height` in the ordered set `PrimeSpectrum A`. It is a supremum over the
chains with the last term `p` by `prsp_height_eq`, and it agrees with Mathlib's `Ideal.height`. -/
@[book "def:prsp-height"]
noncomputable abbrev prspHeight (p : PrimeSpectrum A) : ℕ∞ := Order.height p

/-- The height is the supremum over the chains that end at `p`, and it is Mathlib's height of the
ideal `p`. -/
theorem prsp_height_eq (p : PrimeSpectrum A) :
    (prspHeight p = ⨆ (c : PrspChain A) (_ : c.last = p), (c.length : ℕ∞)) ∧
      prspHeight p = p.asIdeal.height :=
  ⟨Order.height_eq_iSup_last_eq p, (PrimeSpectrum.height_eq_orderHeight p).symm⟩

/-- **Proposition (the dimension of Z[x]).** The ring `ℤ[x]` has dimension 2. -/
@[book "prop:prsp-dim-zx"]
theorem prsp_dim_int_polynomial : prspDim (Polynomial ℤ) = 2 := by
  rw [prspDim, Polynomial.ringKrullDim_of_isNoetherianRing,
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]
  rfl

/-- **Proposition (height and dimension).** For every prime `p` of `A`,
`ht(p) + dim(A / p) ≤ dim(A)`. -/
@[book "prop:prsp-height-dim"]
theorem prsp_height_add_dim_le (p : PrimeSpectrum A) :
    (prspHeight p : WithBot ℕ∞) + prspDim (A ⧸ p.asIdeal) ≤ prspDim A := by
  have h : prspDim (A ⧸ p.asIdeal) = (Order.coheight p : WithBot ℕ∞) := by
    rw [prspDim, ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
    rfl
  have : Nonempty (PrimeSpectrum A) := ⟨p⟩
  rw [h, prspDim, ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  exact le_iSup (fun q : PrimeSpectrum A => Order.height q + Order.coheight q) p

end Math3.A7
