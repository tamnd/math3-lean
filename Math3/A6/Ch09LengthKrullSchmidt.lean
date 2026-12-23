/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Module.Opposite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.JordanHolder
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Math3.Core

/-!
# A6 Chapter 9: Length and the Krull-Schmidt theorem

This module states and proves results of Chapter 9 of the volume A6.

* Artinian and Noetherian modules, and the chain conditions on a ring.
* Composition series, the Jordan-Hölder theorem, and the length of a module.
* Fitting's lemma, indecomposable modules and local rings.

Not stated here: part 2 of `thm:flen-jordan-holder` on strict chains, the chain bound of
`prop:flen-vector-space`, the nilpotent and invertible parts in `thm:flen-fitting`, the rank
loop of `alg:flen-fitting`, and the rows of the chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A6

open Function Filter

section ChainConditions

variable (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M]

/-- **Definition.** A module `M` is an Artinian module when each descending chain of
submodules `N_1 ⊇ N_2 ⊇ N_3 ⊇ ...` stops: there is an `n` with `N_m = N_n` for all `m ≥ n`.

In Lean: the Mathlib class `IsArtinian R M`; `isArtinianBook_iff` gives the chain form. -/
@[book "def:flen-artinian-module"]
abbrev IsArtinianBook : Prop :=
  IsArtinian R M

/-- The chain form of `IsArtinianBook`: a descending chain is a monotone map into the dual
order of the submodules. -/
theorem isArtinianBook_iff :
    IsArtinianBook R M ↔ ∀ f : ℕ →o (Submodule R M)ᵒᵈ, ∃ n, ∀ m, n ≤ m → f n = f m :=
  (monotone_stabilizes_iff_artinian).symm

variable {R M}

/-- **Lemma.** Let `N`, `A` and `B` be submodules of `M` with `A ⊆ B`. If `A ∩ N = B ∩ N` and
`A + N = B + N`, then `A = B`.

In Lean: `eq_of_le_of_inf_le_of_sup_le` in the modular lattice of submodules. -/
@[book "lem:flen-modular"]
theorem modular_book (N A B : Submodule R M) (h : A ≤ B) (hi : A ⊓ N = B ⊓ N)
    (hs : A ⊔ N = B ⊔ N) : A = B :=
  eq_of_le_of_inf_le_of_sup_le h hi.ge hs.ge

/-- **Proposition.** Let `N` be a submodule of `M`. Then `M` is Artinian exactly when `N` and
`M/N` are Artinian. The same holds for Noetherian.

In Lean: `isArtinian_iff_submodule_quotient` and `isNoetherian_iff_submodule_quotient`. -/
@[book "prop:flen-extension"]
theorem extension_book (N : Submodule R M) :
    (IsArtinian R M ↔ IsArtinian R N ∧ IsArtinian R (M ⧸ N)) ∧
      (IsNoetherian R M ↔ IsNoetherian R N ∧ IsNoetherian R (M ⧸ N)) :=
  ⟨isArtinian_iff_submodule_quotient N, isNoetherian_iff_submodule_quotient N⟩

/-- **Corollary.** Let `R` be Artinian as a left module over itself. Then each finitely
generated left `R`-module is Artinian. The same holds for Noetherian.

In Lean: the Mathlib instances for a module with `Module.Finite R M`. -/
@[book "cor:flen-finitely-generated"]
theorem finitely_generated_book [Module.Finite R M] :
    (IsArtinianRing R → IsArtinian R M) ∧ (IsNoetherianRing R → IsNoetherian R M) :=
  ⟨fun _ => inferInstance, fun _ => inferInstance⟩

variable (R) in
/-- **Definition.** A ring `R` is left Noetherian (left Artinian) when `R`, as a left module
over itself, is Noetherian (Artinian). It is right Noetherian (right Artinian) when `R`, as a
right module over itself, is Noetherian (Artinian).

In Lean: the flag `left` picks the side and the flag `noetherian` picks the chain condition.
A right ideal of `R` is a left ideal of the opposite ring `Rᵐᵒᵖ`, so the right conditions are
`IsNoetherianRing Rᵐᵒᵖ` and `IsArtinianRing Rᵐᵒᵖ`. -/
@[book "def:flen-left-artinian"]
def ChainConditionBook (left noetherian : Bool) : Prop :=
  match left, noetherian with
  | true, true => IsNoetherianRing R
  | true, false => IsArtinianRing R
  | false, true => IsNoetherianRing Rᵐᵒᵖ
  | false, false => IsArtinianRing Rᵐᵒᵖ

end ChainConditions

section Length

variable (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M]

/-- **Definition.** A composition series of a module `M` is a chain of submodules
`M = M_0 ⊃ M_1 ⊃ ... ⊃ M_n = 0` in which each factor `M_{i-1}/M_i` is simple. The number `n`
is its length, and the factors are the composition factors. Two composition series are
equivalent when they have the same length and there is a bijection between their factors
that matches each factor with an isomorphic one.

In Lean: a Mathlib `CompositionSeries` of submodules from `⊥` to `⊤`, written from the bottom
up. Each step is a covering pair, so each factor is simple by
`compositionSeriesBook_factor_simple`. Equivalence is in `jordan_holder_book`. -/
@[book "def:flen-composition-series"]
abbrev CompositionSeriesBook : Type _ :=
  {s : CompositionSeries (Submodule R M) // s.head = ⊥ ∧ s.last = ⊤}

variable {R M}

/-- Each factor of a composition series is a simple module. -/
theorem compositionSeriesBook_factor_simple (s : CompositionSeries (Submodule R M))
    (i : Fin s.length) :
    IsSimpleModule R (s i.succ ⧸ (s (Fin.castSucc i)).comap (s i.succ).subtype) := by
  have h : s (Fin.castSucc i) ⋖ s i.succ := s.step i
  exact (covBy_iff_quot_is_simple h.le).mp h

/-- **Theorem (Jordan-Hölder).** Let `M` have a composition series of length `n`. 1. Each
composition series of `M` is equivalent to it. 2. Each strict chain `L_0 ⊃ ... ⊃ L_r` of
submodules of `M` has `r ≤ n`, and we can add terms to it to get a composition series.

In Lean: partial. Part 1, by `CompositionSeries.jordan_holder` and
`JordanHolderLattice.Iso.linearEquiv`: the two series have the same length, and a bijection of
the steps matches isomorphic factors. Part 2 is not stated. -/
@[book "thm:flen-jordan-holder"]
theorem jordan_holder_book (s₁ s₂ : CompositionSeriesBook R M) :
    s₁.1.length = s₂.1.length ∧ ∃ f : Fin s₁.1.length ≃ Fin s₂.1.length, ∀ i,
      Nonempty ((s₁.1 i.succ ⧸ (s₁.1 (Fin.castSucc i)).comap (s₁.1 i.succ).subtype) ≃ₗ[R]
        (s₂.1 (f i).succ ⧸ (s₂.1 (Fin.castSucc (f i))).comap (s₂.1 (f i).succ).subtype)) := by
  obtain ⟨f, hf⟩ := CompositionSeries.jordan_holder s₁.1 s₂.1 (s₁.2.1.trans s₂.2.1.symm)
    (s₁.2.2.trans s₂.2.2.symm)
  exact ⟨by simpa using Fintype.card_congr f, f, fun i => ⟨(hf i).linearEquiv⟩⟩

variable (R M) in
/-- **Definition.** A module `M` has finite length when it has a composition series. Then the
length of `M`, written `ℓ(M)`, is the length of a composition series. If `M` has no
composition series, put `ℓ(M) = ∞`.

In Lean: the Mathlib function `Module.length R M` with values in `ℕ∞`;
`lengthBook_eq` gives the length of a composition series. -/
@[book "def:flen-length"]
noncomputable abbrev LengthBook : ℕ∞ :=
  Module.length R M

/-- The length of a module is the length of each of its composition series. -/
theorem lengthBook_eq (s : CompositionSeriesBook R M) : LengthBook R M = s.1.length :=
  (Module.length_compositionSeries s.1 s.2.1 s.2.2).symm

/-- **Theorem.** A module has finite length exactly when it is Noetherian and Artinian.

In Lean: a module has finite length when it has a composition series from `⊥` to `⊤`; then
`isFiniteLength_iff_exists_compositionSeries` and
`isFiniteLength_iff_isNoetherian_isArtinian`. -/
@[book "thm:flen-finite-length"]
theorem finite_length_book :
    Nonempty (CompositionSeriesBook R M) ↔ IsNoetherian R M ∧ IsArtinian R M := by
  rw [← isFiniteLength_iff_isNoetherian_isArtinian, isFiniteLength_iff_exists_compositionSeries]
  exact ⟨fun ⟨s⟩ => ⟨s.1, s.2⟩, fun ⟨s, hs⟩ => ⟨⟨s, hs⟩⟩⟩

/-- **Theorem.** Let `0 → A → B → C → 0` be a short exact sequence of modules, with maps `f`
and `g`. Then `B` has finite length exactly when `A` and `C` have finite length, and then
`ℓ(B) = ℓ(A) + ℓ(C)`.

In Lean: `Module.length_eq_add_of_exact`, and `Module.length_ne_top_iff` for finite
length. -/
@[book "thm:flen-length-additive"]
theorem length_additive_book {A C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup C]
    [Module R C] (f : A →ₗ[R] M) (g : M →ₗ[R] C) (hf : Injective f) (hg : Surjective g)
    (H : Exact f g) :
    (IsFiniteLength R M ↔ IsFiniteLength R A ∧ IsFiniteLength R C) ∧
      Module.length R M = Module.length R A + Module.length R C := by
  have h := Module.length_eq_add_of_exact f g hf hg H
  refine ⟨?_, h⟩
  rw [← Module.length_ne_top_iff, ← Module.length_ne_top_iff, ← Module.length_ne_top_iff, h,
    ne_eq, ENat.add_eq_top, not_or]

/-- **Corollary.** Let `M` and `N` have finite length. 1. `ℓ(M ⊕ N) = ℓ(M) + ℓ(N)`. 2. If
`N ⊆ M` and `ℓ(N) = ℓ(M)`, then `N = M`. 3. For an endomorphism `f` of `M`, the three
conditions `f` is injective, `f` is onto, and `f` is an isomorphism are equivalent.

In Lean: `Module.length_prod`, `Submodule.length_lt`, and the two Mathlib lemmas on
endomorphisms of Artinian and Noetherian modules. Part 1 holds for all modules. -/
@[book "cor:flen-length-rules"]
theorem length_rules_book {N : Type*} [AddCommGroup N] [Module R N] [IsNoetherian R M]
    [IsArtinian R M] :
    Module.length R (M × N) = Module.length R M + Module.length R N ∧
      (∀ P : Submodule R M, Module.length R P = Module.length R M → P = ⊤) ∧
      ∀ f : M →ₗ[R] M, (Injective f ↔ Surjective f) ∧ (Surjective f ↔ Bijective f) := by
  refine ⟨Module.length_prod R M N, fun P hP => ?_, fun f => ?_⟩
  · by_contra hne
    exact (Submodule.length_lt hne).ne hP
  · refine ⟨⟨IsArtinian.surjective_of_injective_endomorphism f,
      IsNoetherian.injective_of_surjective_endomorphism f⟩, ⟨fun h => ?_, fun h => h.2⟩⟩
    exact ⟨IsNoetherian.injective_of_surjective_endomorphism f h, h⟩

end Length

/-- **Proposition.** Let `D` be a division ring. 1. `D` is simple as a left module over itself.
2. `ℓ(D^n) = n`. So `D^m ≅ D^n` only when `m = n`, and a strict chain of subspaces of `D^n`
has at most `n + 1` terms.

In Lean: partial. Parts 1 and 2, and `D^m ≅ D^n` only when `m = n`, by `Module.length_eq_one`
and `Module.length_eq_finrank`. The bound on chains is not stated. -/
@[book "prop:flen-vector-space"]
theorem vector_space_book (D : Type*) [DivisionRing D] :
    IsSimpleModule D D ∧ (∀ n : ℕ, Module.length D (Fin n → D) = n) ∧
      ∀ m n : ℕ, Nonempty ((Fin m → D) ≃ₗ[D] (Fin n → D)) → m = n := by
  have h : ∀ n : ℕ, Module.length D (Fin n → D) = n := fun n => by
    rw [Module.length_eq_finrank, Module.finrank_fin_fun]
  refine ⟨inferInstance, h, fun m n ⟨e⟩ => ?_⟩
  have := e.length_eq
  rw [h, h] at this
  exact_mod_cast this

section Fitting

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **Theorem (Fitting).** Let `M` have finite length, and let `f` be an endomorphism of `M`.
There is an `n ≥ 0` with `M = ker f^n ⊕ f^n(M)`. Both summands are mapped into themselves by
`f`. On `ker f^n`, `f` is nilpotent, and on `f^n(M)`, `f` is an automorphism.

In Lean: partial. The splitting, by `LinearMap.eventually_isCompl_ker_pow_range_pow`, for a
module that is Noetherian and Artinian. The two parts of `f` are not stated. -/
@[book "thm:flen-fitting"]
theorem fitting_book [IsNoetherian R M] [IsArtinian R M] (f : Module.End R M) :
    ∃ n : ℕ, IsCompl (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n)) :=
  f.eventually_isCompl_ker_pow_range_pow.exists

/-- **Algorithm.** Input: a `d × d` matrix `A` over `ℚ`. Output: the `n` of the Fitting
splitting, and bases of `ker A^n` and `A^n(ℚ^d)`. 1. `P ← I`, `r_0 ← d`, `k ← 0`. 2. Repeat:
`P ← PA`, `k ← k + 1`, `r_k ← rank P`, until `r_k = r_{k-1}`. 3. `n ← k - 1`, and `P ← A^n`.
4. Return `n`, a basis of the null space of `P`, and a basis of the column space of `P`.

In Lean: partial. The output exists: there is an `n` with `ℚ^d = ker A^n ⊕ A^n(ℚ^d)`, as in
`fitting_book`. The loop on ranks is not stated. -/
@[book "alg:flen-fitting"]
theorem fitting_algorithm_book {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) :
    ∃ n : ℕ, IsCompl (LinearMap.ker (Matrix.toLin' A ^ n))
      (LinearMap.range (Matrix.toLin' A ^ n)) :=
  fitting_book (Matrix.toLin' A)

variable (R M) in
/-- **Definition.** A module `M` is indecomposable when `M ≠ 0`, and `M = N ⊕ K` implies
`N = 0` or `K = 0`.

In Lean: `M = N ⊕ K` is `IsCompl N K` for two submodules. -/
@[book "def:flen-indecomposable"]
def IsIndecomposableBook : Prop :=
  Nontrivial M ∧ ∀ N K : Submodule R M, IsCompl N K → N = ⊥ ∨ K = ⊥

/-- **Corollary.** Let `M` be indecomposable of finite length. Then each endomorphism of `M`
is nilpotent or an automorphism.

In Lean: one part of the Fitting splitting of `f^n` with `n ≥ 1` is zero. If the kernel is
zero, `f` is injective, so it is bijective. If the range is zero, `f^n = 0`. -/
@[book "cor:flen-nilpotent-or-unit"]
theorem nilpotent_or_unit_book [IsNoetherian R M] [IsArtinian R M]
    (h : IsIndecomposableBook R M) (f : Module.End R M) : IsNilpotent f ∨ IsUnit f := by
  obtain ⟨n, hn, h1⟩ :=
    (f.eventually_isCompl_ker_pow_range_pow.and (eventually_ge_atTop 1)).exists
  rcases h.2 _ _ hn with hk | hr
  · right
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hi : Injective (f ^ (m + 1)) := LinearMap.ker_eq_bot.mp hk
    rw [pow_succ, Module.End.mul_eq_comp, LinearMap.coe_comp] at hi
    have hf : Injective f := hi.of_comp
    exact (Module.End.isUnit_iff f).mpr
      ⟨hf, IsArtinian.surjective_of_injective_endomorphism f hf⟩
  · left
    exact ⟨n, LinearMap.range_eq_bot.mp hr⟩

end Fitting

/-- **Definition.** A ring `R ≠ 0` is a local ring when the sum of two non-units of `R` is a
non-unit.

In Lean: `isLocalRingBook_iff` shows that this is the Mathlib class `IsLocalRing R`. -/
@[book "def:flen-local-ring"]
def IsLocalRingBook (R : Type*) [Ring R] : Prop :=
  Nontrivial R ∧ ∀ a b : R, a ∈ nonunits R → b ∈ nonunits R → a + b ∈ nonunits R

/-- `IsLocalRingBook` is the Mathlib class `IsLocalRing`. -/
theorem isLocalRingBook_iff (R : Type*) [Ring R] : IsLocalRingBook R ↔ IsLocalRing R := by
  refine ⟨fun ⟨_, h⟩ => IsLocalRing.of_nonunits_add h, fun _ => ⟨inferInstance, ?_⟩⟩
  exact fun a b ha hb => IsLocalRing.nonunits_add ha hb

end Math3.A6
