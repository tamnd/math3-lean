/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Support
import Math3.A7.Ch01PrimeSpectrum

/-!
# A7 Chapter 2: Localization

The statements of Chapter 2 of A7 Commutative Algebra. The ring `S⁻¹A` is Mathlib's
`Localization S` for a submonoid `S` of `A`, and the fraction `a / s` is `Localization.mk a s`. The
module `S⁻¹M` is `LocalizedModule S M`. The ring `A_p` is `Localization.AtPrime p`, that is, the
localization at the submonoid `p.primeCompl`.

The proposition that Fitting ideals count local generators is stated in the module of Chapter 12
(`flt_fitting_generators`), where the Fitting ideals are defined.
-/

namespace Math3.A7

open PrimeSpectrum TensorProduct

universe u v w

variable {A : Type u} [CommRing A]

/-! ### Rings of fractions -/

/-- The localization of `A` at a multiplicative set `S`: the ring of the classes `a / s`, where
`a / s = b / t` if `u (a t - b s) = 0` for some `u` in `S`.

In Lean: Mathlib's `Localization S`. The rule for equality and the formulas for the sum and the
product are `lclz_mk_eq_iff` and `lclz_add_mul`. The map `ι` is `algebraMap A (Localization S)`. -/
@[book "def:lclz-localization"]
abbrev LclzLocalization (S : Submonoid A) : Type u := Localization S

/-- Two fractions `a / s` and `b / t` are equal exactly when `u (a t - b s) = 0` for some `u` in
`S`. -/
theorem lclz_mk_eq_iff (S : Submonoid A) (a b : A) (s t : S) :
    Localization.mk a s = Localization.mk b t ↔ ∃ u ∈ S, u * (a * t - b * s) = 0 := by
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, c.2, by linear_combination hc⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨⟨u, hu⟩, by linear_combination h⟩

/-- The formulas for the sum and the product of two fractions, and for the map `ι`. -/
theorem lclz_add_mul (S : Submonoid A) (a b : A) (s t : S) :
    (Localization.mk a s + Localization.mk b t = Localization.mk (a * t + b * s) (s * t) ∧
      Localization.mk a s * Localization.mk b t = Localization.mk (a * b) (s * t)) ∧
      algebraMap A (Localization S) a = Localization.mk a 1 := by
  refine ⟨⟨?_, Localization.mk_mul a b s t⟩, (Localization.mk_one_eq_algebraMap a).symm⟩
  rw [Localization.add_mk]
  congr 1
  ring

/-- **Theorem (the universal property).** Let `φ : A → B` be a ring map that sends every `s` in `S`
to a unit. There is exactly one ring map `ψ : S⁻¹A → B` with `ψ ∘ ι = φ`, and
`ψ(a / s) = φ(a) φ(s)⁻¹`.

In Lean: the formula is written as `ψ(a / s) φ(s) = φ(a)`. -/
@[book "thm:lclz-universal"]
theorem lclz_universal {B : Type v} [CommRing B] (S : Submonoid A) (φ : A →+* B)
    (h : ∀ s ∈ S, IsUnit (φ s)) :
    (∃! ψ : Localization S →+* B, ψ.comp (algebraMap A (Localization S)) = φ) ∧
      ∀ ψ : Localization S →+* B, ψ.comp (algebraMap A (Localization S)) = φ →
        ∀ (a : A) (s : S), ψ (Localization.mk a s) * φ s = φ a := by
  refine ⟨⟨IsLocalization.lift (M := S) fun s => h s s.2, ?_, fun ψ hψ => ?_⟩, fun ψ hψ a s => ?_⟩
  · exact IsLocalization.lift_comp _
  · refine IsLocalization.ringHom_ext S ?_
    rw [IsLocalization.lift_comp, hψ]
  · rw [← hψ, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, Localization.mk_eq_mk',
      IsLocalization.mk'_spec]

/-- The localization `A_f` of `A` at an element `f`: the localization at the set of the powers
of `f`.

In Lean: Mathlib's `Localization.Away f`. Its elements are the fractions `a / f ^ n`, by
`lclz_away_surj`. -/
@[book "def:lclz-away"]
abbrev LclzAway (f : A) : Type u := Localization.Away f

/-- Every element of `A_f` is a fraction `a / f ^ n`. -/
theorem lclz_away_surj (f : A) (x : LclzAway f) :
    ∃ (a : A) (n : ℕ), x = Localization.mk a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) := by
  induction x using Localization.induction_on with
  | H y =>
    obtain ⟨a, ⟨_, n, rfl⟩⟩ := y
    exact ⟨a, n, rfl⟩

/-- **Proposition (inverting one element).** The ring `A[x] / (f x - 1)` is isomorphic to `A_f`, by
a map that is the canonical map on `A` and sends `x` to `1 / f`. -/
@[book "prop:lclz-away-quotient"]
theorem lclz_away_quotient (f : A) :
    ∃ e : AdjoinRoot (Polynomial.C f * Polynomial.X - 1) ≃ₐ[A] Localization.Away f,
      e (AdjoinRoot.root _) = Localization.mk 1 (⟨f, 1, pow_one f⟩ : Submonoid.powers f) := by
  refine ⟨(Localization.awayEquivAdjoin f).symm, ?_⟩
  set e := (Localization.awayEquivAdjoin f).symm
  have h1 : algebraMap A (Localization.Away f) f * e (AdjoinRoot.root _) = 1 := by
    rw [← e.commutes, ← map_mul, AdjoinRoot.algebraMap_eq, AdjoinRoot.root_isInv, map_one]
  have h2 : algebraMap A (Localization.Away f) f *
      Localization.mk 1 (⟨f, 1, pow_one f⟩ : Submonoid.powers f) = 1 := by
    rw [Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one]
    exact IsLocalization.mk'_self _ _
  calc e (AdjoinRoot.root _)
      = e (AdjoinRoot.root _) * (algebraMap A (Localization.Away f) f *
          Localization.mk 1 (⟨f, 1, pow_one f⟩ : Submonoid.powers f)) := by rw [h2, mul_one]
    _ = algebraMap A (Localization.Away f) f * e (AdjoinRoot.root _) *
          Localization.mk 1 (⟨f, 1, pow_one f⟩ : Submonoid.powers f) := by ring
    _ = _ := by rw [h1, one_mul]

/-- The localization `A_p` of `A` at a prime `p`: the localization at the complement of `p`.

In Lean: Mathlib's `Localization.AtPrime p`. Its elements are the fractions `a / s` with `s` not
in `p`, by `lclz_atPrime_surj`. -/
@[book "def:lclz-at-prime"]
abbrev LclzAtPrime (p : Ideal A) [p.IsPrime] : Type u := Localization.AtPrime p

/-- Every element of `A_p` is a fraction `a / s` with `s` not in `p`. -/
theorem lclz_atPrime_surj (p : Ideal A) [p.IsPrime] (x : LclzAtPrime p) :
    ∃ (a s : A) (hs : s ∉ p), x = Localization.mk a ⟨s, hs⟩ := by
  induction x using Localization.induction_on with
  | H y => exact ⟨y.1, y.2, y.2.2, rfl⟩

/-- **Proposition (the local rings of Z/12).** The localization of `ℤ/12` at the prime `(2)` is
`ℤ/4`, and the localization at the prime `(3)` is `ℤ/3`. -/
@[book "prop:lclz-z12"]
theorem lclz_z12 :
    (∃ p : PrimeSpectrum (ZMod 12), p.asIdeal = Ideal.span {2} ∧
      Nonempty (Localization.AtPrime p.asIdeal ≃+* ZMod 4)) ∧
      ∃ p : PrimeSpectrum (ZMod 12), p.asIdeal = Ideal.span {3} ∧
        Nonempty (Localization.AtPrime p.asIdeal ≃+* ZMod 3) := by
  have key : ∀ (n : ℕ) [NeZero n] (f : ZMod 12 →+* ZMod n) (p : PrimeSpectrum (ZMod 12)),
      Function.Surjective f → (∀ s, s ∉ p.asIdeal → IsUnit (f s)) →
      (∀ a, f a = 0 → ∃ s, s ∉ p.asIdeal ∧ s * a = 0) →
      Nonempty (Localization.AtPrime p.asIdeal ≃+* ZMod n) := by
    intro n _ f p hs hu hk
    let : Algebra (ZMod 12) (ZMod n) := f.toAlgebra
    have : IsLocalization.AtPrime (ZMod n) p.asIdeal :=
      { map_units := fun s => hu s s.2
        surj := fun z => by
          obtain ⟨a, ha⟩ := hs z
          exact ⟨(a, 1), by rw [OneMemClass.coe_one, map_one, mul_one]; exact ha.symm⟩
        exists_of_eq := fun {a b} hab => by
          obtain ⟨s, hs, h⟩ := hk (a - b) (by rw [map_sub, sub_eq_zero]; exact hab)
          exact ⟨⟨s, hs⟩, by linear_combination h⟩ }
    exact ⟨(IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
      (ZMod n)).toRingEquiv⟩
  have h2 : RingHom.ker (ZMod.castHom (show 2 ∣ 12 by norm_num) (ZMod 2)) = Ideal.span {2} := by
    ext a
    rw [RingHom.mem_ker, Ideal.mem_span_singleton']
    revert a
    decide
  have h3 : RingHom.ker (ZMod.castHom (show 3 ∣ 12 by norm_num) (ZMod 3)) = Ideal.span {3} := by
    ext a
    rw [RingHom.mem_ker, Ideal.mem_span_singleton']
    revert a
    decide
  have u4 : ∀ s, ZMod.castHom (show 2 ∣ 12 by norm_num) (ZMod 2) s ≠ 0 →
      IsUnit (ZMod.castHom (show 4 ∣ 12 by norm_num) (ZMod 4) s) := by
    decide
  have k4 : ∀ a, ZMod.castHom (show 4 ∣ 12 by norm_num) (ZMod 4) a = 0 →
      ∃ s, ZMod.castHom (show 2 ∣ 12 by norm_num) (ZMod 2) s ≠ 0 ∧ s * a = 0 := by
    decide
  have u3 : ∀ s, ZMod.castHom (show 3 ∣ 12 by norm_num) (ZMod 3) s ≠ 0 →
      IsUnit (ZMod.castHom (show 3 ∣ 12 by norm_num) (ZMod 3) s) := by
    decide
  have k3 : ∀ a, ZMod.castHom (show 3 ∣ 12 by norm_num) (ZMod 3) a = 0 →
      ∃ s, ZMod.castHom (show 3 ∣ 12 by norm_num) (ZMod 3) s ≠ 0 ∧ s * a = 0 := by
    decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨⟨⟨_, RingHom.ker_isPrime (ZMod.castHom (show 2 ∣ 12 by norm_num) (ZMod 2))⟩, h2, ?_⟩,
    ⟨⟨_, RingHom.ker_isPrime (ZMod.castHom (show 3 ∣ 12 by norm_num) (ZMod 3))⟩, h3, ?_⟩⟩
  · exact key 4 (ZMod.castHom (by norm_num) (ZMod 4)) _ (ZMod.castHom_surjective _) u4 k4
  · exact key 3 (ZMod.castHom (by norm_num) (ZMod 3)) _ (ZMod.castHom_surjective _) u3 k3

/-! ### Ideals of a localization -/

/-- The extended ideal of `I` along a ring map `φ : A → B` is the ideal of `B` generated by
`φ(I)`.

In Lean: Mathlib's `Ideal.map`. The contracted ideal is `lclzContracted`. -/
@[book "def:lclz-extended-contracted"]
abbrev lclzExtended {B : Type v} [CommRing B] (φ : A →+* B) (I : Ideal A) : Ideal B := I.map φ

/-- The contracted ideal of `J` along a ring map `φ : A → B` is the inverse image of `J`.

In Lean: Mathlib's `Ideal.comap`. -/
@[book "def:lclz-extended-contracted"]
abbrev lclzContracted {B : Type v} [CommRing B] (φ : A →+* B) (J : Ideal B) : Ideal A := J.comap φ

/-- **Lemma (ideals of S⁻¹A).** Every ideal of `S⁻¹A` is the extension of its contraction. The
extension of an ideal `I` of `A` is the whole ring exactly when `I` meets `S`. -/
@[book "lem:lclz-ideals"]
theorem lclz_ideals (S : Submonoid A) :
    (∀ J : Ideal (Localization S),
      lclzExtended (algebraMap A (Localization S)) (lclzContracted (algebraMap A _) J) = J) ∧
      ∀ I : Ideal A, lclzExtended (algebraMap A (Localization S)) I = ⊤ ↔
        ((I : Set A) ∩ S).Nonempty := by
  refine ⟨fun J => IsLocalization.map_under S (Localization S) J, fun I => ?_⟩
  have h := IsLocalization.map_algebraMap_ne_top_iff_disjoint S (Localization S) I
  rw [← not_iff_not, Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty,
    disjoint_comm]
  exact h

/-- **Theorem (the primes of a localization).** Extension and contraction are inverse bijections
between the primes of `A` that do not meet `S` and the primes of `S⁻¹A`. Both keep inclusions.

In Lean: an isomorphism of ordered sets, with formulas for the map and its inverse. -/
@[book "thm:lclz-prime-correspondence"]
theorem lclz_prime_correspondence (S : Submonoid A) :
    ∃ e : {p : Ideal A // p.IsPrime ∧ Disjoint (S : Set A) p} ≃o
        {q : Ideal (Localization S) // q.IsPrime},
      (∀ p, (e p : Ideal (Localization S)) = lclzExtended (algebraMap A _) p) ∧
        ∀ q, (e.symm q : Ideal A) = lclzContracted (algebraMap A (Localization S)) q :=
  ⟨(IsLocalization.orderIsoOfPrime S (Localization S)).symm, fun _ => rfl, fun _ => rfl⟩

/-- **Proposition (the ring A_p is local).** The ring `A_p` is local. Its maximal ideal is
`p A_p`, the set of the fractions `a / s` with `a` in `p` and `s` not in `p`. -/
@[book "prop:lclz-local"]
theorem lclz_local (p : Ideal A) [p.IsPrime] :
    IsLocalRing (LclzAtPrime p) ∧
      IsLocalRing.maximalIdeal (LclzAtPrime p) = lclzExtended (algebraMap A (LclzAtPrime p)) p ∧
      ∀ x : LclzAtPrime p, x ∈ IsLocalRing.maximalIdeal (LclzAtPrime p) ↔
        ∃ a ∈ p, ∃ s : p.primeCompl, x = Localization.mk a s := by
  refine ⟨inferInstance, Localization.AtPrime.map_eq_maximalIdeal.symm, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
    exact ⟨a, (IsLocalization.AtPrime.mk'_mem_maximal_iff _ p a s).mp hx, s,
      (Localization.mk_eq_mk'_apply a s).symm⟩
  · rintro ⟨a, ha, s, rfl⟩
    rw [Localization.mk_eq_mk'_apply]
    exact (IsLocalization.AtPrime.mk'_mem_maximal_iff _ p a s).mpr ha

/-- **Proposition (height is the dimension of the local ring).** For every prime `p` of `A`, the
height of `p` is the dimension of `A_p`. -/
@[book "prop:lclz-height"]
theorem lclz_height (p : PrimeSpectrum A) :
    (prspHeight p : WithBot ℕ∞) = prspDim (LclzAtPrime p.asIdeal) := by
  rw [prspDim, IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal, (prsp_height_eq p).2]

/-! ### Localization of modules -/

/-- **Proposition (localization and the operations on submodules).** Localization commutes with
the sum and the intersection of two submodules, with quotient modules, and with the radical of an
ideal.

In Lean: `S⁻¹N` inside `S⁻¹M` is Mathlib's `Submodule.localized`, and `S⁻¹I` inside `S⁻¹A` is the
extension of the ideal `I`. The third part says that an isomorphism exists. -/
@[book "prop:lclz-operations"]
theorem lclz_operations {M : Type v} [AddCommGroup M] [Module A M] (S : Submonoid A)
    (N P : Submodule A M) (I : Ideal A) :
    (N ⊔ P).localized S = N.localized S ⊔ P.localized S ∧
      (N ⊓ P).localized S = N.localized S ⊓ P.localized S ∧
      Nonempty (LocalizedModule S (M ⧸ N) ≃ₗ[Localization S]
        LocalizedModule S M ⧸ N.localized S) ∧
      I.radical.map (algebraMap A (Localization S)) =
        (I.map (algebraMap A (Localization S))).radical :=
  ⟨(Submodule.localized'gi (Localization S) S (LocalizedModule.mkLinearMap S M)).gc.l_sup,
    Submodule.localized'_inf _ S _ N P, ⟨(localizedQuotientEquiv S N).symm⟩,
    IsLocalization.map_radical S (Localization S) I⟩

/-- **Proposition (localizations of Noetherian rings).** If `A` is Noetherian, then so is
`S⁻¹A`. -/
@[book "prop:lclz-noetherian"]
theorem lclz_noetherian [IsNoetherianRing A] (S : Submonoid A) :
    IsNoetherianRing (Localization S) :=
  IsLocalization.isNoetherianRing S (Localization S) inferInstance

/-! ### Local properties -/

/-- A property of rings is a local property if a ring `A` has it exactly when `A_p` has it for
every prime `p` of `A`.

In Lean: the property is a predicate on the commutative rings of one universe. The form for modules
and for maps is not stated on its own. It is used in `lclz_exact_local`. -/
@[book "def:lclz-local-property"]
def LclzLocalProperty (P : ∀ (A : Type u) [CommRing A], Prop) : Prop :=
  ∀ (A : Type u) [CommRing A], P A ↔ ∀ (p : Ideal A) [p.IsPrime], P (Localization.AtPrime p)

/-- **Proposition (exactness is local).** Let `L → M → N` be maps `f` and `g` of `A`-modules. The
following hold as soon as they hold at every prime, or only at every maximal ideal: `M = 0`, `f` is
injective, `f` is onto, and the sequence is exact at `M`. -/
@[book "prop:lclz-exact-local"]
theorem lclz_exact_local {L M N : Type v} [AddCommGroup L] [Module A L] [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] (f : L →ₗ[A] M) (g : M →ₗ[A] N) :
    [Subsingleton M, ∀ (p : Ideal A) [p.IsPrime], Subsingleton (LocalizedModule p.primeCompl M),
      ∀ (p : Ideal A) [p.IsMaximal], Subsingleton (LocalizedModule p.primeCompl M)].TFAE ∧
    [Function.Injective f,
      ∀ (p : Ideal A) [p.IsPrime], Function.Injective (LocalizedModule.map p.primeCompl f),
      ∀ (p : Ideal A) [p.IsMaximal],
        Function.Injective (LocalizedModule.map p.primeCompl f)].TFAE ∧
    [Function.Surjective f,
      ∀ (p : Ideal A) [p.IsPrime], Function.Surjective (LocalizedModule.map p.primeCompl f),
      ∀ (p : Ideal A) [p.IsMaximal],
        Function.Surjective (LocalizedModule.map p.primeCompl f)].TFAE ∧
    [Function.Exact f g,
      ∀ (p : Ideal A) [p.IsPrime],
        Function.Exact (LocalizedModule.map p.primeCompl f) (LocalizedModule.map p.primeCompl g),
      ∀ (p : Ideal A) [p.IsMaximal], Function.Exact (LocalizedModule.map p.primeCompl f)
        (LocalizedModule.map p.primeCompl g)].TFAE := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · tfae_have 1 → 2 := fun h p _ => by
      refine ⟨fun x y => ?_⟩
      induction x using LocalizedModule.induction_on with
      | h m s =>
        induction y using LocalizedModule.induction_on with
        | h m' s' =>
          rw [Subsingleton.elim m 0, Subsingleton.elim m' 0, LocalizedModule.zero_mk,
            LocalizedModule.zero_mk]
    tfae_have 2 → 3 := fun h p _ => h p
    tfae_have 3 → 1 := fun h => Module.subsingleton_of_localization_maximal
      (fun P _ => LocalizedModule P.primeCompl M)
      (fun P _ => LocalizedModule.mkLinearMap P.primeCompl M) h
    tfae_finish
  · tfae_have 1 → 2 := fun h p _ => LocalizedModule.map_injective p.primeCompl f h
    tfae_have 2 → 3 := fun h p _ => h p
    tfae_have 3 → 1 := fun h => injective_of_localized_maximal f h
    tfae_finish
  · tfae_have 1 → 2 := fun h p _ => LocalizedModule.map_surjective p.primeCompl f h
    tfae_have 2 → 3 := fun h p _ => h p
    tfae_have 3 → 1 := fun h => surjective_of_localized_maximal f h
    tfae_finish
  · tfae_have 1 → 2 := fun h p _ => LocalizedModule.map_exact p.primeCompl f g h
    tfae_have 2 → 3 := fun h p _ => h p
    tfae_have 3 → 1 := fun h => exact_of_localized_maximal f g h
    tfae_finish

/-- **Proposition (being reduced is local).** A ring `A` is reduced exactly when `A_p` is reduced
for every prime `p`. It suffices that this holds for every maximal ideal. -/
@[book "prop:lclz-reduced-local"]
theorem lclz_reduced_local :
    LclzLocalProperty.{u} (fun A _ => PrspReduced A) ∧
      ∀ (A : Type u) [CommRing A],
        (∀ (m : Ideal A) [m.IsMaximal], PrspReduced (Localization.AtPrime m)) → PrspReduced A := by
  have h : ∀ (A : Type u) [CommRing A],
      (∀ (m : Ideal A) [m.IsMaximal], PrspReduced (Localization.AtPrime m)) → PrspReduced A :=
    fun A _ h => isReduced_ofLocalizationMaximal A fun J hJ => h J
  exact ⟨fun A _ => ⟨fun _ p _ => inferInstance, fun h' => h A fun m _ => h' m⟩, h⟩

/-! ### The support of a module -/

/-- The annihilator of a module `M` over `A` is the ideal of the `a` with `a m = 0` for all `m`.

In Lean: Mathlib's `Module.annihilator A M`, with the membership rule
`Module.mem_annihilator`. -/
@[book "def:lclz-annihilator"]
abbrev lclzAnnihilator (A : Type u) [CommRing A] (M : Type v) [AddCommGroup M] [Module A M] :
    Ideal A := Module.annihilator A M

/-- The support of a module `M` over `A` is the set of the primes `p` with `M_p ≠ 0`.

In Lean: Mathlib's `Module.support A M`. -/
@[book "def:lclz-support"]
abbrev lclzSupport (A : Type u) [CommRing A] (M : Type v) [AddCommGroup M] [Module A M] :
    Set (PrimeSpectrum A) := Module.support A M

/-- **Theorem (the support of a finitely generated module).** The support of a finitely generated
module is `V(Ann(M))`. In particular it is closed. -/
@[book "thm:lclz-support"]
theorem lclz_support (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    lclzSupport A M = zeroLocus (lclzAnnihilator A M : Set A) ∧ IsClosed (lclzSupport A M) := by
  have h : lclzSupport A M = zeroLocus (lclzAnnihilator A M : Set A) := Module.support_eq_zeroLocus
  exact ⟨h, h ▸ isClosed_zeroLocus _⟩

/-- **Proposition (support in an exact sequence).** For an exact sequence `0 → M' → M → M'' → 0`,
the support of `M` is the union of the supports of `M'` and `M''`. -/
@[book "prop:lclz-support-exact"]
theorem lclz_support_exact {M' : Type v} {M : Type w} {M'' : Type*} [AddCommGroup M'] [Module A M']
    [AddCommGroup M] [Module A M] [AddCommGroup M''] [Module A M''] (f : M' →ₗ[A] M)
    (g : M →ₗ[A] M'') (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) : lclzSupport A M = lclzSupport A M' ∪ lclzSupport A M'' :=
  Module.support_of_exact hfg hf hg

/-! ### Residue fields and fibres -/

/-- The residue field of a prime `p` is the field `k(p) = A_p / p A_p`, the residue field of the
local ring `A_p`.

In Lean: Mathlib's `Ideal.ResidueField p`. -/
@[book "def:lclz-residue-field"]
abbrev LclzResidueField (p : Ideal A) [p.IsPrime] : Type u := p.ResidueField

/-- The fibre of a ring map `φ : A → B` over a prime `p` of `A` is the set of the primes `q` of `B`
with `φ⁻¹(q) = p`. -/
@[book "def:lclz-fibre"]
abbrev lclzFibre {B : Type v} [CommRing B] (φ : A →+* B) (p : PrimeSpectrum A) :
    Set (PrimeSpectrum B) := comap φ ⁻¹' {p}

/-- **Theorem (the fibre is a spectrum).** Contraction along `B → B ⊗ k(p)` is a bijection from the
primes of `B ⊗ k(p)` onto the fibre of `φ` over `p`. The bijection keeps inclusions.

In Lean: `φ` is the structure map of an `A`-algebra `B`, and the tensor product is written with the
factors in the order `k(p) ⊗ B`. The bijection is an isomorphism of ordered sets. -/
@[book "thm:lclz-fibre"]
theorem lclz_fibre (B : Type v) [CommRing B] [Algebra A B] (p : PrimeSpectrum A) :
    ∃ e : PrimeSpectrum (LclzResidueField p.asIdeal ⊗[A] B) ≃o lclzFibre (algebraMap A B) p,
      ∀ q, (e q : PrimeSpectrum B) = comap
        (Algebra.TensorProduct.includeRight : B →ₐ[A] LclzResidueField p.asIdeal ⊗[A] B).toRingHom
        q :=
  ⟨(preimageOrderIsoFiber A B p).symm, fun _ => rfl⟩

/-! ### Generators at a prime -/

/-- The case of a local ring: for a finitely generated module `M` over a local ring with the maximal
ideal `m`, the least number of generators is the dimension of `M / m M`, and a set generates `M`
exactly when its image spans `M / m M`. -/
theorem lclz_generators_local (R : Type u) [CommRing R] [IsLocalRing R] (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (⊤ : Submodule R M).spanFinrank = Module.finrank (R ⧸ IsLocalRing.maximalIdeal R)
        (M ⧸ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)) ∧
      ∀ s : Set M, Submodule.span R s = ⊤ ↔
        Submodule.span (R ⧸ IsLocalRing.maximalIdeal R)
          ((IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)).mkQ '' s) = ⊤ := by
  set m := IsLocalRing.maximalIdeal R
  constructor
  · rw [IsLocalRing.spanFinrank_eq_finrank_quotient ⊤ Module.Finite.fg_top]
    let e : ((⊤ : Submodule R M) ⧸ m • (⊤ : Submodule R (⊤ : Submodule R M))) ≃ₗ[R]
        M ⧸ m • (⊤ : Submodule R M) :=
      Submodule.Quotient.equiv _ _ Submodule.topEquiv (by
        rw [Submodule.map_smul'']
        congr 1
        rw [Submodule.map_top, LinearEquiv.range])
    exact (e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective).finrank_eq
  · intro s
    have h1 : Submodule.span (R ⧸ m) ((m • (⊤ : Submodule R M)).mkQ '' s) = ⊤ ↔
        (Submodule.span R s).map (m • (⊤ : Submodule R M)).mkQ = ⊤ := by
      rw [← Submodule.restrictScalars_eq_top_iff R, Submodule.restrictScalars_span R (R ⧸ m)
        Ideal.Quotient.mk_surjective, Submodule.map_span]
    rw [h1]
    constructor
    · intro h
      rw [h, Submodule.map_top, Submodule.range_mkQ]
    · intro h
      have h2 : (⊤ : Submodule R M) ≤ Submodule.span R s ⊔ m • ⊤ := by
        have h3 := congrArg (Submodule.comap (m • (⊤ : Submodule R M)).mkQ) h
        rw [Submodule.comap_map_mkQ, Submodule.comap_top] at h3
        rw [sup_comm, h3]
      exact top_le_iff.mp (Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
        (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge h2)

/-- **Proposition (generators at a prime).** Let `M` be a finitely generated `A`-module and `p` a
prime. The least number of elements that generate `M_p` over `A_p` is the dimension of
`M_p / p M_p` over `k(p)`. Elements of `M_p` generate it exactly when their images span this vector
space.

In Lean: the least number of generators is Mathlib's `Submodule.spanFinrank`. The field `k(p)` is
written as the quotient of `A_p` by its maximal ideal, and `p M_p` as the product of this ideal
with `M_p`. -/
@[book "prop:lclz-generators"]
theorem lclz_generators (p : Ideal A) [p.IsPrime] (M : Type v) [AddCommGroup M] [Module A M]
    [Module.Finite A M] :
    let m := IsLocalRing.maximalIdeal (LclzAtPrime p)
    let Mp := LocalizedModule p.primeCompl M
    (⊤ : Submodule (LclzAtPrime p) Mp).spanFinrank =
        Module.finrank (LclzAtPrime p ⧸ m) (Mp ⧸ m • (⊤ : Submodule (LclzAtPrime p) Mp)) ∧
      ∀ s : Set Mp, Submodule.span (LclzAtPrime p) s = ⊤ ↔
        Submodule.span (LclzAtPrime p ⧸ m)
          ((m • (⊤ : Submodule (LclzAtPrime p) Mp)).mkQ '' s) = ⊤ :=
  lclz_generators_local (LclzAtPrime p) (LocalizedModule p.primeCompl M)

/-- **Corollary (the support of a tensor product).** For finitely generated modules `M` and `N`,
the support of `M ⊗ N` is the intersection of the supports. -/
@[book "cor:lclz-support-tensor"]
theorem lclz_support_tensor (M : Type v) (N : Type w) [AddCommGroup M] [Module A M]
    [Module.Finite A M] [AddCommGroup N] [Module A N] [Module.Finite A N] :
    lclzSupport A (M ⊗[A] N) = lclzSupport A M ∩ lclzSupport A N := by
  ext p
  let k := p.asIdeal.ResidueField
  have e := TensorProduct.AlgebraTensorModule.distribBaseChange A k M N
  rw [Set.mem_inter_iff, Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct]
  constructor
  · intro h
    have h' : Nontrivial ((k ⊗[A] M) ⊗[k] (k ⊗[A] N)) := e.symm.toEquiv.nontrivial
    constructor
    · by_contra hM
      have := not_nontrivial_iff_subsingleton.mp hM
      exact not_subsingleton ((k ⊗[A] M) ⊗[k] (k ⊗[A] N)) inferInstance
    · by_contra hN
      have := not_nontrivial_iff_subsingleton.mp hN
      exact not_subsingleton ((k ⊗[A] M) ⊗[k] (k ⊗[A] N)) inferInstance
  · rintro ⟨hM, hN⟩
    have : Nontrivial ((k ⊗[A] M) ⊗[k] (k ⊗[A] N)) := inferInstance
    exact e.toEquiv.nontrivial

end Math3.A7
