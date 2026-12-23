/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Morita.Basic
import Mathlib.RingTheory.Morita.Matrix
import Math3.A6.Ch12JacobsonRadical

/-!
# A6 Chapter 14: Morita equivalence

This module states and proves results of Chapter 14 of the volume A6.

* Modules over a matrix ring, Morita equivalence, and what an equivalence keeps.
* Generators and progenerators, the module `Re`, and basic rings.

Not stated here: the explicit maps of `thm:mrt-matrix` and its parts on submodules, parts 2 to 5
of `thm:mrt-keeps`, parts 2 and 3 of `prop:mrt-full-idempotent`, and the rows of the chapter
that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A6

open CategoryTheory

universe w

/-- **Theorem.** Let `R` be a ring, `n ≥ 1` and `S = M_n(R)`. 1. For each left `R`-module `M`,
the map `m ↦ (m, 0, ..., 0)` is an isomorphism of `R`-modules `M → E_{11}M^n`. 2. For each left
`S`-module `N`, the map `φ_N : (E_{11}N)^n → N`, `(x_1, ..., x_n) ↦ E_{11}x_1 + ... + E_{n1}x_n`,
is an isomorphism of `S`-modules. 3. The maps `L ↦ L^n` and `U ↦ {m : (m, 0, ..., 0) ∈ U}` are
inverse bijections between the submodules of `M` and the submodules of `M^n`, and they keep
inclusions. A homomorphism `f : M → M'` gives the map `f^n`, which applies `f` to each entry,
and an `S`-linear `g : N → N'` maps `E_{11}N` into `E_{11}N'`. The isomorphisms of 1 and 2
commute with these maps.

In Lean: partial. The equivalence of categories `ModuleCat.matrixEquivalence`, which sends `M`
to `M^n` and `N` to `E_{ii}N`. The explicit maps and part 3 are not stated. -/
@[book "thm:mrt-matrix"]
theorem mrt_matrix_book (R : Type*) [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    Nonempty (ModuleCat.{w} R ≌ ModuleCat.{w} (Matrix ι ι R)) :=
  ⟨ModuleCat.matrixEquivalence R i⟩

/-- **Definition.** Rings `R` and `S` are Morita equivalent when there are additive functors
`F : R-Mod → S-Mod` and `G : S-Mod → R-Mod` and natural isomorphisms `η : 1 → GF` and
`ε : FG → 1`. Then `F` and `G` are equivalences. For algebras over a commutative ring `k`, the
rings are Morita equivalent over `k` when `F` and `G` can be chosen `k`-linear on each set of
maps. We write `R ∼ S`.

In Lean: the Mathlib predicate `IsMoritaEquivalent k R S`, a `k`-linear equivalence of the
module categories. For `k = ℤ` a `ℤ`-linear functor is an additive functor, which gives the
first form. -/
@[book "def:mrt-equivalence"]
abbrev IsMoritaEquivalentBook (k : Type*) [CommRing k] (R S : Type*) [Ring R] [Algebra k R]
    [Ring S] [Algebra k S] : Prop :=
  IsMoritaEquivalent k R S

/-- **Theorem.** Let `F : R-Mod → S-Mod` be an equivalence with `G`, `η`, `ε` as above, and let
`f : M → M'` be `R`-linear. 1. `f` is injective exactly when `F(f)` is injective, and `f` is
surjective exactly when `F(f)` is surjective. 2. `F` gives a bijection, which keeps
inclusions, from the submodules of `M` to the submodules of `FM`. 3. `M` is simple,
semisimple, Noetherian or Artinian exactly when `FM` is, and `M` and `FM` have the same
length. 4. `M` is finitely generated, projective or injective exactly when `FM` is.
5. `F(M_1 ⊕ M_2) ≅ FM_1 ⊕ FM_2`, and `M` is indecomposable exactly when `FM` is.

In Lean: partial. Part 1: the injective and onto maps of `ModuleCat` are the monos and epis,
by `ModuleCat.mono_iff_injective` and `ModuleCat.epi_iff_surjective`, and an equivalence keeps
and reflects them. Parts 2 to 5 are not stated. -/
@[book "thm:mrt-keeps"]
theorem mrt_keeps_book {R S : Type*} [Ring R] [Ring S] (F : ModuleCat.{w} R ≌ ModuleCat.{w} S)
    {M M' : ModuleCat.{w} R} (f : M ⟶ M') :
    (Function.Injective f ↔ Function.Injective (F.functor.map f)) ∧
    (Function.Surjective f ↔ Function.Surjective (F.functor.map f)) := by
  rw [← ModuleCat.mono_iff_injective, ← ModuleCat.mono_iff_injective,
    ← ModuleCat.epi_iff_surjective, ← ModuleCat.epi_iff_surjective,
    F.functor.mono_map_iff_mono, F.functor.epi_map_iff_epi]
  exact ⟨Iff.rfl, Iff.rfl⟩

section Generators

variable (R : Type*) [Ring R]

/-- **Definition.** A left `R`-module `P` is a generator of a module category, here of
`R-Mod`, when `R` is isomorphic to a direct summand of `P^n` for some `n ≥ 1`. We then call `P`
a generator.

In Lean: there are linear maps `i : R → P^n` and `p : P^n → R` with `p ∘ i = id`. -/
@[book "def:mrt-generator"]
def IsGeneratorBook (P : Type*) [AddCommGroup P] [Module R P] : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (i : R →ₗ[R] (Fin n → P)) (p : (Fin n → P) →ₗ[R] R),
    p ∘ₗ i = LinearMap.id

/-- **Definition.** A progenerator is a finitely generated projective generator.

In Lean: `Module.Finite`, `Module.Projective` and `IsGeneratorBook`. -/
@[book "def:mrt-progenerator"]
def IsProgeneratorBook (P : Type*) [AddCommGroup P] [Module R P] : Prop :=
  Module.Finite R P ∧ Module.Projective R P ∧ IsGeneratorBook R P

variable {R} in
/-- **Proposition.** Let `e` be an idempotent of a ring `R` and `M` a left `R`-module. 1. The
map `f ↦ f(e)` is an isomorphism of groups `Hom_R(Re, M) → eM`. 2. `End_R(Re) ≅ (eRe)^op`; the
element `ebe` acts by `x ↦ xebe`. 3. `Re` is a generator exactly when `e` is full.

In Lean: partial. Part 1: `Re` is the left ideal `Submodule.span R {e}`. The map `f ↦ f(e)` is
additive, it is injective, its values lie in `eM`, and each `em` is a value. Parts 2 and 3 are
not stated. -/
@[book "prop:mrt-full-idempotent"]
theorem mrt_full_idempotent_book {e : R} (he : IsIdempotentElem e) (M : Type*)
    [AddCommGroup M] [Module R M] :
    let E : Submodule.span R {e} := ⟨e, Submodule.mem_span_singleton_self e⟩
    (∀ f g : Submodule.span R {e} →ₗ[R] M, f E = g E → f = g) ∧
    (∀ f : Submodule.span R {e} →ₗ[R] M, ∃ m : M, f E = e • m) ∧
    (∀ m : M, ∃ f : Submodule.span R {e} →ₗ[R] M, f E = e • m) := by
  intro E
  have key : ∀ x : Submodule.span R {e}, x = (x : R) • E := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact Subtype.ext (by
      change a • e = (a • e) * e
      rw [smul_eq_mul, mul_assoc, he.eq])
  have hE : e • E = E := (key E).symm
  refine ⟨fun f g h => LinearMap.ext fun x => ?_, fun f => ⟨f E, ?_⟩, fun m => ⟨
    (LinearMap.toSpanSingleton R M (e • m)).comp (Submodule.span R {e}).subtype, ?_⟩⟩
  · rw [key x, map_smul, map_smul, h]
  · rw [← f.map_smul, hE]
  · change e • (e • m) = e • m
    rw [smul_smul, he.eq]

/-- **Definition.** A left Artinian ring `R` is a basic ring when, in a decomposition
`R = Re_1 ⊕ ... ⊕ Re_m` into principal indecomposable modules, no two of the `Re_i` are
isomorphic. A basic algebra over a field is a basic ring that is a finite dimensional algebra.

In Lean: `R` is Artinian, and there are complete orthogonal primitive idempotents
`e_1, ..., e_m` such that `Re_i ≅ Re_j` only for `i = j`. A basic algebra over `k` adds
`FiniteDimensional k R`. -/
@[book "def:mrt-basic-algebra"]
def IsBasicRingBook : Prop :=
  IsArtinianRing R ∧ ∃ (m : ℕ) (e : Fin m → R), CompleteOrthogonalIdempotents e ∧
    (∀ i, IsPrimitiveIdempotentBook (e i)) ∧
    ∀ i j, Nonempty (Submodule.span R {e i} ≃ₗ[R] Submodule.span R {e j}) → i = j

end Generators

end Math3.A6
