/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Tactic.NoncommRing
import Math3.Core

/-!
# A6 Chapter 12: The Jacobson radical

This module states and proves results of Chapter 12 of the volume A6.

* The Jacobson radical, its test by left inverses, and the radical of a quotient.
* Nil and nilpotent ideals, Nakayama's lemma, and generators modulo the radical.
* The radical of an Artinian ring, the Hopkins-Levitzki theorem, and lifting idempotents.

Not stated here: conditions 2, 4 and 5 of `thm:jrad-characterizations` and the right ideals,
part 2 of `prop:jrad-unit-criterion`, the count `d` in `prop:jrad-minimal-generators`, local
rings that are not commutative in `prop:jrad-minimal-generators` and `prop:jrad-local-free`,
the length `|A|` in `lem:jrad-semisimple-chains`, the iteration in
`thm:jrad-lifting-idempotents`, and the rows of the chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A6

section Radical

variable {R : Type*} [Ring R]

variable (R) in
/-- **Definition.** The Jacobson radical `J(R)` of a ring `R` is the intersection of all
maximal left ideals of `R`.

In Lean: the `sInf` of the maximal left ideals. `jacobsonRadicalBook_eq` shows that this is
the Mathlib ideal `Ring.jacobson R`. -/
@[book "def:jrad-jacobson-radical"]
def JacobsonRadicalBook : Ideal R :=
  sInf {I : Ideal R | I.IsMaximal}

variable (R) in
theorem jacobsonRadicalBook_eq : JacobsonRadicalBook R = Ring.jacobson R :=
  (Ring.jacobson_eq_sInf_isMaximal R).symm

/-- **Theorem.** For `x` in a ring `R` the following are equivalent. 1. `x ∈ J(R)`.
2. `xS = 0` for each simple left `R`-module `S`. 3. `1 - rx` has a left inverse for each
`r ∈ R`. 4. `1 - rx` is a unit for each `r ∈ R`. 5. `1 - xr` is a unit for each `r ∈ R`. So
`J(R) = ⋂_S Ann(S)` is a two-sided ideal, and it is also the intersection of the maximal right
ideals of `R`.

In Lean: partial. Conditions 1 and 3 are equivalent, by `Ideal.mem_jacobson_iff` for the ideal
`⊥` and `Ideal.jacobson_bot`, and `J(R)` is a two-sided ideal, by a Mathlib instance. The other
conditions and the right ideals are not stated. -/
@[book "thm:jrad-characterizations"]
theorem jrad_characterizations_book :
    (∀ x : R, x ∈ Ring.jacobson R ↔ ∀ r : R, ∃ z : R, z * (1 - r * x) = 1) ∧
      (Ring.jacobson R).IsTwoSided := by
  refine ⟨fun x => ?_, inferInstance⟩
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  refine ⟨fun h r => ?_, fun h y => ?_⟩
  · obtain ⟨z, hz⟩ := h (-r)
    refine ⟨z, ?_⟩
    rw [Ideal.mem_bot] at hz
    calc z * (1 - r * x) = z * -r * x + z - 1 + 1 := by noncomm_ring
      _ = 1 := by rw [hz, zero_add]
  · obtain ⟨z, hz⟩ := h (-y)
    refine ⟨z, ?_⟩
    rw [Ideal.mem_bot]
    calc z * y * x + z - 1 = z * (1 - -y * x) - 1 := by noncomm_ring
      _ = 0 := by rw [hz, sub_self]

/-- **Proposition.** Let `R` be a ring. 1. If `x ∈ R` is nilpotent, then `1 - x` is a unit.
2. An element `u ∈ R` is a unit exactly when its image `ū` in `R/J(R)` is a unit.

In Lean: partial. Part 1, by `IsNilpotent.isUnit_one_sub`. Part 2 is not stated. -/
@[book "prop:jrad-unit-criterion"]
theorem jrad_unit_criterion_book {x : R} (hx : IsNilpotent x) : IsUnit (1 - x) :=
  hx.isUnit_one_sub

/-- **Proposition.** Let `f : R → R'` be an onto ring homomorphism. Then `f(J(R)) ⊆ J(R')`. If
`I` is a two-sided ideal with `I ⊆ J(R)`, then `J(R/I) = J(R)/I`. In particular
`J(R/J(R)) = 0`.

In Lean: `Ring.map_jacobson_le`, `Ring.jacobson_quotient_of_le` and
`Ring.jacobson_quotient_jacobson`. The ideal `J(R)/I` is the image of `J(R)` in `R/I`. -/
@[book "prop:jrad-quotient"]
theorem jrad_quotient_book {R' : Type*} [Ring R'] (f : R →+* R') (hf : Function.Surjective f) :
    (∀ x ∈ Ring.jacobson R, f x ∈ Ring.jacobson R') ∧
    (∀ (I : Ideal R) [I.IsTwoSided], I ≤ Ring.jacobson R →
      Ring.jacobson (R ⧸ I) =
        Submodule.map (Ideal.Quotient.mk I).toSemilinearMap (Ring.jacobson R)) ∧
    Ring.jacobson (R ⧸ Ring.jacobson R) = ⊥ := by
  have : RingHomSurjective f := ⟨hf⟩
  refine ⟨fun x hx => Ring.map_jacobson_le f (Submodule.mem_map_of_mem hx),
    fun I _ hI => Ring.jacobson_quotient_of_le hI, Ring.jacobson_quotient_jacobson R⟩

/-- **Definition.** A left ideal `I` of `R` is a nil ideal when each element of `I` is
nilpotent. It is a nilpotent ideal when `I^m = 0` for some `m ≥ 1`, where `I^m` is the set of
sums of products `x_1 ⋯ x_m` with all `x_i ∈ I`.

In Lean: a nil ideal is the new def below. A nilpotent ideal is `IsNilpotent I` in the
semiring `Ideal R`, where `I^m` is the ideal product. -/
@[book "def:jrad-nil-ideal"]
def IsNilIdealBook (I : Ideal R) : Prop :=
  ∀ x ∈ I, IsNilpotent x

/-- **Proposition.** Each nil left ideal `I` of `R` lies in `J(R)`.

In Lean: for `x ∈ I` and `y ∈ R`, the element `yx ∈ I` is nilpotent, so `1 + yx` is a unit,
and `Ideal.mem_jacobson_iff` applies. -/
@[book "prop:jrad-nil-in-radical"]
theorem jrad_nil_in_radical_book (I : Ideal R) (hI : IsNilIdealBook I) :
    I ≤ Ring.jacobson R := by
  intro x hx
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  have hn : IsNilpotent (-(y * x)) := (hI _ (I.mul_mem_left y hx)).neg
  obtain ⟨u, hu⟩ := hn.isUnit_one_sub
  refine ⟨↑u⁻¹, ?_⟩
  rw [Ideal.mem_bot]
  have h1 : (↑u⁻¹ : R) * (1 - -(y * x)) = 1 := by rw [← hu, Units.inv_mul]
  calc (↑u⁻¹ : R) * y * x + ↑u⁻¹ - 1 = ↑u⁻¹ * (1 - -(y * x)) - 1 := by noncomm_ring
    _ = 0 := by rw [h1, sub_self]

end Radical

section Nakayama

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- **Theorem (Nakayama's lemma).** Let `M` be a finitely generated left `R`-module, and
`J = J(R)`. 1. If `JM = M`, then `M = 0`. 2. If `N` is a submodule with `N + JM = M`, then
`N = M`.

In Lean: part 1, by `Submodule.FG.eq_bot_of_le_jacobson_smul`, with `M = 0` written as
`⊤ = ⊥`. Part 2, by part 1 for the quotient `M/N`. -/
@[book "thm:jrad-nakayama"]
theorem jrad_nakayama_book [Module.Finite R M] :
    (Ring.jacobson R • (⊤ : Submodule R M) = ⊤ → (⊤ : Submodule R M) = ⊥) ∧
    ∀ N : Submodule R M, N ⊔ Ring.jacobson R • ⊤ = ⊤ → N = ⊤ := by
  refine ⟨fun h => Submodule.FG.eq_bot_of_le_jacobson_smul Module.Finite.fg_top h.ge,
    fun N hN => ?_⟩
  have hQ : Ring.jacobson R • (⊤ : Submodule R (M ⧸ N)) = ⊤ := by
    have h := congrArg (Submodule.map N.mkQ) hN
    rwa [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ,
      Submodule.mkQ_map_self, bot_sup_eq] at h
  have h2 : (⊤ : Submodule R (M ⧸ N)) = ⊥ :=
    Submodule.FG.eq_bot_of_le_jacobson_smul Module.Finite.fg_top hQ.ge
  rw [eq_top_iff]
  intro m _
  have hm : N.mkQ m ∈ (⊥ : Submodule R (M ⧸ N)) := h2 ▸ Submodule.mem_top
  rwa [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hm

/-- **Corollary.** Let `M` be finitely generated, and let `m_1, ..., m_n ∈ M` have images that
generate `M/J(R)M`. Then `m_1, ..., m_n` generate `M`.

In Lean: part 2 of `jrad_nakayama_book` for the span of the `m_i`, with
`Submodule.map_mkQ_eq_top`. -/
@[book "cor:jrad-lift-generators"]
theorem jrad_lift_generators_book [Module.Finite R M] {n : ℕ} (m : Fin n → M)
    (h : Submodule.span R (Set.range ((Ring.jacobson R • (⊤ : Submodule R M)).mkQ ∘ m)) = ⊤) :
    Submodule.span R (Set.range m) = ⊤ := by
  apply (jrad_nakayama_book (R := R) (M := M)).2
  rw [sup_comm, ← Submodule.map_mkQ_eq_top, Submodule.map_span, ← Set.range_comp]
  exact h

end Nakayama

/-- **Proposition.** Let `R` be a local ring with `𝔪 = J(R)` and `D = R/𝔪`, and let `M` be
finitely generated. Then `M/𝔪M` is a vector space over the division ring `D` of finite
dimension `d`. A finite set `m_1, ..., m_n` is a minimal generating set of `M` exactly when the
images form a basis of `M/𝔪M`. So every minimal generating set has `d` elements.

In Lean: partial. For a commutative local ring, a set generates `M` exactly when its image
spans `M/𝔪M`, by `IsLocalRing.map_mkQ_eq_top`. The minimal sets, the bases and the count `d`
are not stated. -/
@[book "prop:jrad-minimal-generators"]
theorem jrad_minimal_generators_book {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (s : Set M) :
    Submodule.span R ((IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)).mkQ '' s) = ⊤ ↔
      Submodule.span R s = ⊤ := by
  rw [← Submodule.map_span]
  exact IsLocalRing.map_mkQ_eq_top

/-- **Proposition.** Let `R` be a local ring. Each finitely generated projective left
`R`-module `P` is free.

In Lean: partial. For a commutative local ring: `P` is flat, by `Module.Flat.of_projective`,
and `Module.free_of_flat_of_isLocalRing` applies. Local rings that are not commutative are not
covered. -/
@[book "prop:jrad-local-free"]
theorem jrad_local_free_book {R P : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup P]
    [Module R P] [Module.Finite R P] [Module.Projective R P] : Module.Free R P :=
  Module.free_of_flat_of_isLocalRing

section Artinian

variable {R : Type*} [Ring R]

/-- **Theorem.** Let `R` be a left Artinian ring and `J = J(R)`. Then `J^k = 0` for some `k`.
So `J` is the largest nilpotent left ideal of `R`, and also the largest nil left ideal.

In Lean: `IsArtinianRing.isNilpotent_jacobson`. A nilpotent left ideal is nil, by
`Ideal.pow_mem_pow`, and a nil left ideal lies in `J`, by `jrad_nil_in_radical_book`. -/
@[book "thm:jrad-artinian-nilpotent"]
theorem jrad_artinian_nilpotent_book [IsArtinianRing R] :
    IsNilpotent (Ring.jacobson R) ∧
    (∀ I : Ideal R, IsNilpotent I → I ≤ Ring.jacobson R) ∧
    IsNilIdealBook (Ring.jacobson R) ∧
    ∀ I : Ideal R, IsNilIdealBook I → I ≤ Ring.jacobson R := by
  have nil_of : ∀ I : Ideal R, IsNilpotent I → IsNilIdealBook I := by
    rintro I ⟨n, hn⟩ x hx
    refine ⟨n, ?_⟩
    have h := Ideal.pow_mem_pow hx n
    rwa [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at h
  have hJ := IsArtinianRing.isNilpotent_jacobson R
  exact ⟨hJ, fun I hI => jrad_nil_in_radical_book I (nil_of I hI), nil_of _ hJ,
    jrad_nil_in_radical_book⟩

/-- **Theorem.** Let `R` be a left Artinian ring and `J = J(R)`. 1. `R/J` is a semisimple
ring. 2. `R` is semisimple exactly when `J = 0`.

In Lean: part 1, by the Mathlib instance that an Artinian ring is semiprimary. Part 2, by
`IsArtinianRing.isSemisimpleRing_iff_jacobson`. -/
@[book "thm:jrad-semisimple-quotient"]
theorem jrad_semisimple_quotient_book [IsArtinianRing R] :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ (IsSemisimpleRing R ↔ Ring.jacobson R = ⊥) :=
  ⟨inferInstance, IsArtinianRing.isSemisimpleRing_iff_jacobson⟩

/-- **Lemma.** Let `M = ⨁_{a ∈ A} S_a` be a direct sum of simple modules. Then `M` is Artinian
exactly when `A` is finite, and also Noetherian exactly when `A` is finite. For finite `A`,
`M` has length `|A|`.

In Lean: partial. For a semisimple module `M`, by `IsSemisimpleModule.finite_tfae`: `M` is
Artinian exactly when it is Noetherian, exactly when `M` is the independent sum of a finite set
of simple submodules. The length `|A|` is not stated. -/
@[book "lem:jrad-semisimple-chains"]
theorem jrad_semisimple_chains_book {M : Type*} [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] :
    (IsArtinian R M ↔ IsNoetherian R M) ∧
    (IsNoetherian R M ↔ ∃ s : Set (Submodule R M), s.Finite ∧ sSupIndep s ∧
      sSup s = ⊤ ∧ ∀ m ∈ s, IsSimpleModule R m) :=
  ⟨IsSemisimpleModule.finite_tfae.out 3 2, IsSemisimpleModule.finite_tfae.out 2 5⟩

/-- **Theorem (Hopkins-Levitzki).** Let `R` be a left Artinian ring, and `M` a left
`R`-module. Then `M` is Artinian exactly when `M` is Noetherian, and then `M` has finite
length. In particular `R` is left Noetherian.

In Lean: `IsArtinianRing.tfae`, which rests on
`IsSemiprimaryRing.isNoetherian_iff_isArtinian`, and the Mathlib instance that an Artinian ring
is Noetherian. -/
@[book "thm:jrad-hopkins-levitzki"]
theorem jrad_hopkins_levitzki_book [IsArtinianRing R] (M : Type*) [AddCommGroup M]
    [Module R M] :
    (IsArtinian R M ↔ IsNoetherian R M) ∧ (IsNoetherian R M → IsFiniteLength R M) ∧
      IsNoetherianRing R :=
  ⟨(IsArtinianRing.tfae R M).out 3 2, ((IsArtinianRing.tfae R M).out 2 4).mp, inferInstance⟩

/-- **Theorem.** Let `N` be a nil two-sided ideal of `R`, and `a ∈ R` with `n = a^2 - a ∈ N`.
Define `a_0 = a` and `a_{i+1} = 3a_i^2 - 2a_i^3`. If `n^m = 0` and `2^k ≥ m`, then `e = a_k` is
an idempotent with `e - a ∈ N`.

In Lean: partial. An idempotent `e` with `e - a ∈ N` exists, by
`exists_isIdempotentElem_eq_of_ker_isNilpotent` for the map `R → R/N`. The iteration and its
bound are not stated. -/
@[book "thm:jrad-lifting-idempotents"]
theorem jrad_lifting_idempotents_book (N : Ideal R) [N.IsTwoSided] (hN : IsNilIdealBook N)
    (a : R) (ha : a ^ 2 - a ∈ N) : ∃ e : R, IsIdempotentElem e ∧ e - a ∈ N := by
  have hk : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk N), IsNilpotent x := by
    intro x hx
    rw [Ideal.mk_ker] at hx
    exact hN x hx
  have hi : IsIdempotentElem (Ideal.Quotient.mk N a) := by
    change Ideal.Quotient.mk N a * Ideal.Quotient.mk N a = Ideal.Quotient.mk N a
    rw [← map_mul, Ideal.Quotient.eq, ← sq]
    exact ha
  obtain ⟨e, he, he'⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent (Ideal.Quotient.mk N) hk
    _ (RingHom.mem_range.mpr ⟨a, rfl⟩) hi
  exact ⟨e, he, Ideal.Quotient.eq.mp he'⟩

/-- **Proposition.** Let `N` be a nil two-sided ideal of `R`, and `ē_1, ..., ē_r` complete
orthogonal idempotents of `R̄ = R/N`. Then there are complete orthogonal idempotents
`e_1, ..., e_r` of `R` with images `ē_i`.

In Lean: `CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker` for the map `R → R/N`, whose
kernel `N` is nil. -/
@[book "prop:jrad-lift-orthogonal"]
theorem jrad_lift_orthogonal_book (N : Ideal R) [N.IsTwoSided] (hN : IsNilIdealBook N) {r : ℕ}
    (e : Fin r → R ⧸ N) (he : CompleteOrthogonalIdempotents e) :
    ∃ e' : Fin r → R, CompleteOrthogonalIdempotents e' ∧
      ∀ i, Ideal.Quotient.mk N (e' i) = e i := by
  have hk : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk N), IsNilpotent x := by
    intro x hx
    rw [Ideal.mk_ker] at hx
    exact hN x hx
  obtain ⟨e', he', h⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker
    (Ideal.Quotient.mk N) hk he (fun i => RingHom.mem_range.mpr (Ideal.Quotient.mk_surjective _))
  exact ⟨e', he', fun i => congrFun h i⟩

/-- **Definition.** An idempotent `e ≠ 0` is a primitive idempotent when it is not the sum of
two nonzero orthogonal idempotents, that is, when `Re` is indecomposable. For a left Artinian
ring `R`, a principal indecomposable module is a left module `Re` with `e` a primitive
idempotent.

In Lean: the first form, with `IsIdempotentElem`. The principal indecomposable module is
`IsPrincipalIndecomposableBook`, a left ideal `Re = Submodule.span R {e}`, for any ring. That
the two forms agree is not stated. -/
@[book "def:jrad-principal-indecomposable"]
def IsPrimitiveIdempotentBook (e : R) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧ ∀ a b : R, IsIdempotentElem a → IsIdempotentElem b →
    a * b = 0 → b * a = 0 → a + b = e → a = 0 ∨ b = 0

/-- A principal indecomposable module: a left ideal `Re` with `e` a primitive idempotent. -/
def IsPrincipalIndecomposableBook (L : Ideal R) : Prop :=
  ∃ e : R, IsPrimitiveIdempotentBook e ∧ L = Submodule.span R {e}

end Artinian

end Math3.A6
