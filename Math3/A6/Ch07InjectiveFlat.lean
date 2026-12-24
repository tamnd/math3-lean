/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.AddCircle.Defs
import Math3.Core

/-!
# A6 Chapter 7: Injective and flat modules

This module states and proves results of Chapter 7 of the volume A6.

* Injective modules, Baer's criterion, divisible modules and the Prüfer groups.
* Character modules and the embedding of each module in an injective module.
* Flat modules: projective modules are flat, flat means torsion free over a PID, and the
  character module test of Lambek.
* Localized modules, localization as a tensor product, exactness, and local to global tests.

Not stated here: part 2 of `prop:injf-injective-forms`, the splitting `B = j(E) ⊕ ker r` of
part 3, parts 2 and 3 of `prop:injf-prufer`, part 1 of `thm:injf-enough-injectives`, the
right module structure of `def:injf-character-module` over a ring that is not commutative,
and the rows of the chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A6

open Function TensorProduct DirectSum

universe u v w

section Injective

variable {R : Type u} [Ring R] {E : Type v} [AddCommGroup E] [Module R E]

/-- **Definition.** Let `R` be a ring. A left `R`-module `E` is an injective module if each
`R`-linear map `f : A → E` extends along each injective `R`-linear map `i : A → B` of left
`R`-modules. That is, there is an `R`-linear map `g : B → E` with `gi = f`.

In Lean: the Mathlib class `Module.Injective R E`. It asks for the extension for modules `A`
and `B` in the universe of `E`; `injectiveBook_iff` gives the form `gi = f`. -/
@[book "def:injf-injective"]
abbrev InjectiveBook (R : Type u) [Ring R] (E : Type v) [AddCommGroup E] [Module R E] : Prop :=
  Module.Injective R E

/-- The definition `InjectiveBook` in the form `g ∘ i = f`. -/
theorem injectiveBook_iff : InjectiveBook R E ↔
    ∀ ⦃A B : Type v⦄ [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
      (i : A →ₗ[R] B), Injective i → ∀ f : A →ₗ[R] E, ∃ g : B →ₗ[R] E, g ∘ₗ i = f := by
  constructor
  · intro h A B _ _ _ _ i hi f
    have : Module.Injective R E := h
    obtain ⟨g, hg⟩ := Module.Injective.out i hi f
    exact ⟨g, LinearMap.ext hg⟩
  · intro h
    refine ⟨?_⟩
    intro A B _ _ _ _ i hi f
    obtain ⟨g, hg⟩ := h i hi f
    exact ⟨g, fun x => LinearMap.congr_fun hg x⟩

/-- **Proposition.** For a left `R`-module `E` the following are equivalent. 1. `E` is
injective. 2. Hom into `E` takes short exact sequences to short exact sequences. 3. Each
injective `R`-linear map `j : E → B` splits: there is `r : B → E` with `rj = 1_E`.

In Lean: partial. Only 1 implies 3, for `B` in the universe of `E`, by the field of
`Module.Injective` applied to the identity of `E`. -/
theorem injective_forms_book [Module.Injective R E] {B : Type v} [AddCommGroup B] [Module R B]
    (j : E →ₗ[R] B) (hj : Injective j) : ∃ r : B →ₗ[R] E, r ∘ₗ j = LinearMap.id := by
  obtain ⟨r, hr⟩ := Module.Injective.out j hj LinearMap.id
  exact ⟨r, LinearMap.ext hr⟩

/-- **Theorem (Baer's criterion).** Let `R` be a ring and `E` a left `R`-module. Then `E` is
injective exactly when, for each left ideal `I` of `R`, each `R`-linear map `f : I → E`
extends to an `R`-linear map `R → E`. Equivalently, for each such `f` there is `e ∈ E` with
`f(a) = ae` for all `a ∈ I`.

In Lean: `Module.Baer.iff_injective`, when `R` is small in the universe of `E`, and the form
with `e` from `e = g(1)`. -/
@[book "thm:injf-baer"]
theorem baer_book [Small.{v} R] :
    (Module.Injective R E ↔ Module.Baer R E) ∧
    (Module.Baer R E ↔ ∀ (I : Ideal R) (f : I →ₗ[R] E), ∃ e : E,
      ∀ (a : R) (ha : a ∈ I), f ⟨a, ha⟩ = a • e) := by
  refine ⟨Module.Baer.iff_injective.symm, fun h I f => ?_, fun h I f => ?_⟩
  · obtain ⟨g, hg⟩ := h I f
    refine ⟨g 1, fun a ha => ?_⟩
    rw [← hg a ha, ← map_smul, smul_eq_mul, mul_one]
  · obtain ⟨e, he⟩ := h I f
    exact ⟨LinearMap.toSpanSingleton R E e, fun a ha => by
      rw [LinearMap.toSpanSingleton_apply, he a ha]⟩

end Injective

section Divisible

/-- **Definition.** Let `R` be an integral domain. An `R`-module `D` is a divisible module if
for each `d ∈ D` and each nonzero `r ∈ R` there is `x ∈ D` with `rx = d`, that is, if
`rD = D` for each `r ≠ 0`. A divisible `ℤ`-module is a divisible group.

In Lean: a `Prop` on a module over a commutative ring. -/
@[book "def:injf-divisible"]
def IsDivisibleBook (R : Type*) [CommRing R] (D : Type*) [AddCommGroup D] [Module R D] : Prop :=
  ∀ r : R, r ≠ 0 → ∀ d : D, ∃ x : D, r • x = d

variable {R : Type u} [CommRing R]

/-- **Theorem.** Let `R` be an integral domain and `E` an `R`-module. 1. If `E` is
injective, then `E` is divisible. 2. If `R` is a principal ideal domain and `E` is
divisible, then `E` is injective.

In Lean: part 1 for `E` in the universe of `R`, by the extension of `x ↦ x d` along
`x ↦ x r`. Part 2 by `Module.Baer.injective`, with a generator of each ideal. -/
@[book "thm:injf-pid-divisible"]
theorem pid_divisible_book [IsDomain R] {E : Type u} [AddCommGroup E] [Module R E] :
    (Module.Injective R E → IsDivisibleBook R E) ∧
    (IsPrincipalIdealRing R → IsDivisibleBook R E → Module.Injective R E) := by
  refine ⟨fun _ r hr d => ?_, fun hpid hd => ?_⟩
  · have hinj : Injective (LinearMap.toSpanSingleton R R r) := fun x y hxy =>
      mul_right_cancel₀ hr (by simpa using hxy)
    obtain ⟨h, hh⟩ := Module.Injective.out _ hinj (LinearMap.toSpanSingleton R E d)
    refine ⟨h 1, ?_⟩
    have h1 := hh 1
    simp only [LinearMap.toSpanSingleton_apply, one_smul] at h1
    rw [← h1, ← map_smul, smul_eq_mul, mul_one]
  · refine Module.Baer.injective fun I g => ?_
    rcases hpid.principal I with ⟨m, rfl⟩
    obtain rfl | h0 := eq_or_ne m 0
    · refine ⟨0, fun n hn => ?_⟩
      rw [Submodule.span_zero_singleton, Submodule.mem_bot] at hn
      subst hn
      exact (map_zero g).symm
    · obtain ⟨x, hx⟩ := hd m h0 (g ⟨m, Submodule.subset_span (Set.mem_singleton _)⟩)
      refine ⟨LinearMap.toSpanSingleton R E x, fun n hn => ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hn
      rw [LinearMap.toSpanSingleton_apply, smul_assoc, hx, ← map_smul]
      rfl

/-- **Definition.** Let `p` be a prime. The Prüfer group `ℤ(p^∞)` is the subgroup of `ℚ/ℤ`
of the elements whose order is a power of `p`:
`ℤ(p^∞) = { a/p^k + ℤ : a ∈ ℤ, k ≥ 0 }`.

In Lean: the subgroup of the classes `a/p^k` in `AddCircle (1 : ℚ)`, which is `ℚ/ℤ`.

Partial: The subgroups `H_k` are left out. -/
@[book "def:injf-prufer-group"]
def PruferBook (p : ℕ) [hp : Fact p.Prime] : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {x | ∃ (a : ℤ) (k : ℕ), x = (((a : ℚ) / (p : ℚ) ^ k : ℚ) : AddCircle (1 : ℚ))}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rintro _ _ ⟨a, k, rfl⟩ ⟨b, l, rfl⟩
    refine ⟨a * p ^ l + b * p ^ k, k + l, ?_⟩
    rw [← AddCircle.coe_add]
    congr 1
    push_cast
    rw [div_add_div _ _ (pow_ne_zero _ hp0) (pow_ne_zero _ hp0), pow_add]
    ring
  neg_mem' := by
    rintro _ ⟨a, k, rfl⟩
    refine ⟨-a, k, ?_⟩
    rw [← AddCircle.coe_neg]
    congr 1
    push_cast
    ring

/-- Two rationals with an integer difference have the same class in `ℚ/ℤ`. -/
theorem addCircle_coe_eq_of_sub_int {q₁ q₂ : ℚ} (z : ℤ) (h : q₁ = q₂ + z) :
    (q₁ : AddCircle (1 : ℚ)) = q₂ := by
  have h0 : ((z : ℚ) : AddCircle (1 : ℚ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).mpr ⟨z, by simp⟩
  rw [h, AddCircle.coe_add, h0, add_zero]

/-- **Proposition.** Let `p` be a prime. 1. `ℤ(p^∞)` is divisible, so it is an injective
`ℤ`-module.

In Lean: part 1, the divisibility: for `n = p^e m` with `p ∤ m` and `um + vp^(k+e) = 1`, the class
of `au/p^(k+e)` times `n` is `a/p^k`.

Partial: Parts 2 and 3 are left out. -/
theorem prufer_book (p : ℕ) [hp : Fact p.Prime] : IsDivisibleBook ℤ (PruferBook p) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have key : ∀ n : ℕ, n ≠ 0 → ∀ d : PruferBook p, ∃ x : PruferBook p, (n : ℤ) • x = d := by
    rintro n hn ⟨_, a, k, rfl⟩
    obtain ⟨e, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
    have hcop : IsCoprime (m : ℤ) ((p : ℤ) ^ (k + e)) := by
      rw [← Nat.cast_pow, Nat.isCoprime_iff_coprime]
      exact Nat.Coprime.pow_right _
        (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpm))
    obtain ⟨u, w, huw⟩ := hcop
    have huwQ : (u : ℚ) * m + w * (p : ℚ) ^ (k + e) = 1 := by exact_mod_cast huw
    refine ⟨⟨_, a * u, k + e, rfl⟩, Subtype.ext ?_⟩
    change ((p ^ e * m : ℕ) : ℤ) • ((((a * u : ℤ) : ℚ) / (p : ℚ) ^ (k + e) : ℚ) :
      AddCircle (1 : ℚ)) = (((a : ℚ) / (p : ℚ) ^ k : ℚ) : AddCircle (1 : ℚ))
    rw [← AddCircle.coe_zsmul]
    refine addCircle_coe_eq_of_sub_int (-(a * w * (p : ℤ) ^ e)) ?_
    have hq : (p : ℚ) ^ k * ((p : ℚ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hp0)
    have hr : (p : ℚ) ^ e * ((p : ℚ) ^ e)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hp0)
    rw [zsmul_eq_mul]
    push_cast
    linear_combination (a * ((p : ℚ) ^ k)⁻¹ * m * u) * hr + (a * ((p : ℚ) ^ k)⁻¹) * huwQ -
      (a * w * (p : ℚ) ^ e) * hq
  intro r hr d
  have hn : r.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr
  obtain ⟨x, hx⟩ := key r.natAbs hn d
  rcases Int.natAbs_eq r with h | h
  · exact ⟨x, by rw [h]; exact hx⟩
  · exact ⟨-x, by rw [h, neg_smul_neg]; exact hx⟩

end Divisible

section Character

variable {R : Type u} [CommRing R]

/-- **Definition.** Let `R` be a ring and `M` a left `R`-module. The character module of `M`
is the abelian group `M⁺ = Hom_ℤ(M, ℚ/ℤ)`, which is a right `R`-module by
`(φ r)(m) = φ(rm)`. For a linear map `u : M → N`, the map `u⁺ : N⁺ → M⁺` is `φ ↦ φ u`.

In Lean: the Mathlib type `CharacterModule M`, the maps from `M` to `AddCircle (1 : ℚ)`; over a
commutative ring it is an `R`-module, and `u⁺` is `CharacterModule.dual u`.

Partial: The right module structure over a ring that is not commutative is left out. -/
@[book "def:injf-character-module"]
abbrev CharacterModuleBook (M : Type*) [AddCommGroup M] : Type _ := CharacterModule M

/-- **Proposition.** Let `M` be a left `R`-module. 1. For each nonzero `m ∈ M` there is
`φ ∈ M⁺` with `φ(m) ≠ 0`. 2. A linear map `u : M → N` is injective exactly when
`u⁺ : N⁺ → M⁺` is onto.

In Lean: part 1, by `CharacterModule.exists_character_apply_ne_zero_of_ne_zero`, and part 2 over a
commutative ring, by `CharacterModule.dual_surjective_iff_injective`.

Partial: Part 2 for rings that are not commutative is left out. -/
@[book "prop:injf-character"]
theorem character_book {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] :
    (∀ m : M, m ≠ 0 → ∃ φ : CharacterModuleBook M, φ m ≠ 0) ∧
    ∀ u : M →ₗ[R] N, Injective u ↔ Surjective (CharacterModule.dual u) :=
  ⟨fun _ hm => CharacterModule.exists_character_apply_ne_zero_of_ne_zero hm,
    fun _ => CharacterModule.dual_surjective_iff_injective.symm⟩

end Character

/-- **Theorem.** Let `R` be a ring. 2. Each left `R`-module `M` is a submodule of an
injective left `R`-module.

In Lean: part 2, for `R` small in the universe of `M`, by the Mathlib instance
`EnoughInjectives (ModuleCat R)`.

Partial: Part 1, the module `Hom_ℤ(R, D)`, is left out. -/
@[book "thm:injf-enough-injectives"]
theorem enough_injectives_book {R : Type u} [Ring R] [Small.{v} R] (M : Type v)
    [AddCommGroup M] [Module R M] :
    ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q) (f : M →ₗ[R] Q),
      Module.Injective R Q ∧ Injective f := by
  let X : ModuleCat.{v} R := ModuleCat.of R M
  let Y : ModuleCat.{v} R := CategoryTheory.Injective.under X
  have : CategoryTheory.Injective (ModuleCat.of R Y) :=
    (inferInstance : CategoryTheory.Injective (CategoryTheory.Injective.under X))
  exact ⟨Y, inferInstance, inferInstance, (CategoryTheory.Injective.ι X).hom,
    Module.injective_module_of_injective_object R Y,
    (ModuleCat.mono_iff_injective (CategoryTheory.Injective.ι X)).mp inferInstance⟩

section Flat

variable {R : Type u} [CommRing R]

/-- **Definition.** Let `R` be a ring. A left `R`-module `N` is a flat module if for each
injective linear map `f : A → B` of right `R`-modules, the map `f ⊗ 1 : A ⊗_R N → B ⊗_R N`
is injective.

In Lean: the Mathlib class `Module.Flat R N`, over a commutative ring; `flatBook_iff` gives the form
with `f ⊗ 1`.

Partial: Rings that are not commutative are left out. -/
@[book "def:injf-flat"]
abbrev FlatBook (R : Type u) [CommRing R] (N : Type v) [AddCommGroup N] [Module R N] : Prop :=
  Module.Flat R N

/-- The definition `FlatBook` in the form with `f ⊗ 1`. -/
theorem flatBook_iff {N : Type v} [AddCommGroup N] [Module R N] : FlatBook R N ↔
    ∀ ⦃A B : Type (max u v)⦄ [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
      (f : A →ₗ[R] B), Injective f → Injective (f.rTensor N) :=
  Module.Flat.iff_rTensor_preserves_injective_linearMap

/-- **Proposition.** Let `R` be a ring. 1. The left `R`-module `R` is flat. 2. A direct sum
`⨁ N_j` of left `R`-modules is flat exactly when each `N_j` is flat. 3. Each free module and
each projective module is flat.

In Lean: `Module.Flat.self`, `Module.Flat.directSum_iff`, `Module.Flat.of_free` and
`Module.Flat.of_projective`. -/
@[book "prop:injf-projective-flat"]
theorem projective_flat_book :
    Module.Flat R R ∧
    (∀ {ι : Type v} (N : ι → Type w) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)],
      Module.Flat R (⨁ i, N i) ↔ ∀ i, Module.Flat R (N i)) ∧
    (∀ (P : Type v) [AddCommGroup P] [Module R P], Module.Free R P → Module.Flat R P) ∧
    (∀ (P : Type v) [AddCommGroup P] [Module R P], Module.Projective R P → Module.Flat R P) :=
  ⟨inferInstance, fun _ _ _ => Module.Flat.directSum_iff .., fun _ _ _ _ => inferInstance,
    fun _ _ _ _ => inferInstance⟩

/-- **Theorem.** Let `R` be an integral domain and `N` an `R`-module. 1. If `N` is flat, then
`N` has no torsion elements except `0`. 2. If `R` is a principal ideal domain and `N` has no
torsion elements except `0`, then `N` is flat.

In Lean: the torsion submodule `Submodule.torsion R N` is `⊥`. By
`Module.Flat.torsion_eq_bot` and `Module.Flat.flat_iff_torsion_eq_bot_of_isBezout`; a
principal ideal domain is a Bézout domain. -/
@[book "thm:injf-flat-torsion-free"]
theorem flat_torsion_free_book [IsDomain R] {N : Type v} [AddCommGroup N] [Module R N] :
    (Module.Flat R N → Submodule.torsion R N = ⊥) ∧
    (IsPrincipalIdealRing R → Submodule.torsion R N = ⊥ → Module.Flat R N) :=
  ⟨fun _ => Module.Flat.torsion_eq_bot,
    fun _ h => Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr h⟩

/-- Each `ℤ`-linear map `ℚ → ℤ` is zero: its value at `x` is divisible by each `n ≥ 1`. -/
theorem rat_to_int_eq_zero (φ : ℚ →ₗ[ℤ] ℤ) : φ = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (φ x).natAbs + 1 := ⟨_, rfl⟩
  have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx : x = (n : ℤ) • (x / n) := by
    rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ x hq]
  have key : φ x = (n : ℤ) * φ (x / n) := by
    conv_lhs => rw [hx]
    rw [map_zsmul, smul_eq_mul]
  rw [LinearMap.zero_apply]
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, key⟩ (by rw [Int.natAbs_natCast, hn]; omega)

/-- **Proposition.** Over `ℤ`, the group `ℚ` is flat and injective, but it is not
projective.

In Lean: flat by `IsLocalization.flat`, injective by `pid_divisible_book`, and not
projective as each map `ℚ → ℤ` is zero, so a section of `ℚ^(ℚ) → ℚ` is zero. -/
@[book "prop:injf-q-not-projective"]
theorem q_not_projective_book :
    Module.Flat ℤ ℚ ∧ Module.Injective ℤ ℚ ∧ ¬ Module.Projective ℤ ℚ := by
  have hdiv : IsDivisibleBook ℤ ℚ := fun r hr d => by
    have hr' : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr
    exact ⟨d / r, by rw [zsmul_eq_mul, mul_div_cancel₀ d hr']⟩
  refine ⟨IsLocalization.flat ℚ (nonZeroDivisors ℤ),
    (pid_divisible_book (R := ℤ) (E := ℚ)).2 inferInstance hdiv, fun hP => ?_⟩
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hP
  have h1 : s 1 = 0 := Finsupp.ext fun i => by
    simpa using LinearMap.congr_fun (rat_to_int_eq_zero (Finsupp.lapply i ∘ₗ s)) 1
  have h2 := LinearMap.congr_fun hs 1
  rw [LinearMap.comp_apply, h1, map_zero, LinearMap.id_apply] at h2
  exact one_ne_zero h2.symm

/-- **Proposition.** Let `R` be a commutative ring and `N` an `R`-module. Then `N` is flat
exactly when `N⁺` is an injective `R`-module.

In Lean: `Module.Flat.iff_characterModule_injective`, for `R` small in the universe of
`N`. -/
@[book "prop:injf-lambek"]
theorem lambek_book [Small.{v} R] {N : Type v} [AddCommGroup N] [Module R N] :
    Module.Flat R N ↔ Module.Injective R (CharacterModuleBook N) :=
  Module.Flat.iff_characterModule_injective

end Flat

section Localization

variable {R : Type u} [CommRing R]

/-- **Definition.** Let `R` be a commutative ring, `S` a multiplicative set of `R`, and `M`
an `R`-module. On `M × S` put `(m, s) ∼ (m', s')` when `u(s'm - sm') = 0` for some
`u ∈ S`. The localized module `S⁻¹M` is the set of classes `m/s` of the pairs, with
`m/s + m'/s' = (s'm + sm')/(ss')` and `(r/t)(m/s) = rm/(ts)`.

In Lean: the Mathlib type `LocalizedModule S M`, with the sum `LocalizedModule.mk_add_mk` and the
product `LocalizedModule.mk_smul_mk`.

Partial: The names `M_p` and `M_(p)` are left out. -/
@[book "def:injf-localized-module"]
abbrev LocalizedModuleBook (S : Submonoid R) (M : Type*) [AddCommGroup M] [Module R M] :
    Type _ :=
  LocalizedModule S M

/-- **Theorem.** Let `R` be a commutative ring, `S` a multiplicative set and `M` an
`R`-module. There is an isomorphism of `S⁻¹R`-modules `S⁻¹R ⊗_R M ≅ S⁻¹M`,
`r/s ⊗ m ↦ rm/s`, with inverse `m/s ↦ (1/s) ⊗ m`.

In Lean: the inverse of `LocalizedModule.equivTensorProduct`. -/
@[book "thm:injf-localization-tensor"]
theorem localization_tensor_book (S : Submonoid R) (M : Type*) [AddCommGroup M]
    [Module R M] :
    ∃ e : Localization S ⊗[R] M ≃ₗ[Localization S] LocalizedModuleBook S M,
      (∀ (r : R) (s : S) (m : M),
        e (Localization.mk r s ⊗ₜ m) = LocalizedModule.mk (r • m) s) ∧
      ∀ (m : M) (s : S), e.symm (LocalizedModule.mk m s) = Localization.mk 1 s ⊗ₜ m := by
  refine ⟨(LocalizedModule.equivTensorProduct S M).symm, fun r s m => ?_, fun m s => ?_⟩
  · rw [LocalizedModule.equivTensorProduct_symm_apply_tmul, LocalizedModule.smul'_mk]
  · rw [LinearEquiv.symm_symm, ← LinearEquiv.eq_symm_apply,
      LocalizedModule.equivTensorProduct_symm_apply_tmul, one_smul]

/-- **Proposition.** Let `R` be a commutative ring and `S` a multiplicative set. For a linear
map `f : A → B`, put `S⁻¹f(a/s) = f(a)/s`. 1. If `A → B → C` is exact at `B`, then
`S⁻¹A → S⁻¹B → S⁻¹C` is exact at `S⁻¹B`. 2. `S⁻¹R` is a flat `R`-module.

In Lean: `S⁻¹f` is `IsLocalizedModule.map S` of `f`. By `LocalizedModule.map_exact` and
`IsLocalization.flat`. -/
@[book "prop:injf-localization-exact"]
theorem localization_exact_book (S : Submonoid R) {A B C : Type*} [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : Exact f g) :
    Exact (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S A)
        (LocalizedModule.mkLinearMap S B) f)
      (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S B)
        (LocalizedModule.mkLinearMap S C) g) ∧
    Module.Flat R (Localization S) :=
  ⟨LocalizedModule.map_exact S f g hfg, IsLocalization.flat _ S⟩

/-- **Theorem.** Let `R` be a commutative ring and `M` an `R`-module. 1. If `M_m = 0` for
each maximal ideal `m` of `R`, then `M = 0`. 2. A linear map `f : M → N` is injective
exactly when `f_m` is injective for each maximal ideal `m`. It is onto exactly when `f_m` is
onto for each `m`.

In Lean: `M = 0` is `Subsingleton M`, and `f_m` is `LocalizedModule.map`. By
`Module.subsingleton_of_localization_maximal`, `injective_of_localized_maximal`,
`surjective_of_localized_maximal` and the exactness of localization. -/
@[book "thm:injf-local-global"]
theorem local_global_book {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] :
    ((∀ (J : Ideal R) [J.IsMaximal], Subsingleton (LocalizedModule J.primeCompl M)) →
      Subsingleton M) ∧
    ∀ f : M →ₗ[R] N,
      (Injective f ↔
        ∀ (J : Ideal R) [J.IsMaximal], Injective (LocalizedModule.map J.primeCompl f)) ∧
      (Surjective f ↔
        ∀ (J : Ideal R) [J.IsMaximal], Surjective (LocalizedModule.map J.primeCompl f)) :=
  ⟨fun h => Module.subsingleton_of_localization_maximal
      (fun J _ => LocalizedModule J.primeCompl M)
      (fun J _ => LocalizedModule.mkLinearMap J.primeCompl M) h,
    fun f => ⟨⟨fun hf _ _ => LocalizedModule.map_injective _ f hf,
      injective_of_localized_maximal f⟩,
      ⟨fun hf _ _ => LocalizedModule.map_surjective _ f hf,
      surjective_of_localized_maximal f⟩⟩⟩

end Localization

end Math3.A6
