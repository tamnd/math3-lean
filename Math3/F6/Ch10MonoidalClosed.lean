/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Distributive.Monoidal
import Mathlib.CategoryTheory.Monad.EquivMon
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.Topology.CompactOpen
import Math3.F6.Ch09AbelianCategories

/-!
# F6 Chapter 10: Monoidal and closed categories

The statements of Chapter 10 of F6 Category Theory. A monoidal category is Mathlib's class
`MonoidalCategory C`, a lax monoidal functor is `F.LaxMonoidal` and a strong monoidal functor is
`F.Monoidal`. A monoid object is `MonObj X`, and the category of monoid objects is `Mon C`.

Mathlib's closed monoidal categories ask for a right adjoint of `A ⊗ -`, the functor
`tensorLeft A`, where the book asks for a right adjoint of `- ⊗ A`. In a symmetric monoidal
category, such as a cartesian one, the two agree through the braiding. A cartesian closed category
is a closed monoidal category whose monoidal structure is cartesian, given by
`CartesianMonoidalCategory C`.

The sign rule on graded vector spaces (`prop:mcc-graded-symmetric`), the failure of `- × ℚ` to
have a right adjoint (`prop:mcc-top-not-ccc`) and the `β` and `η` rules of the typed lambda
calculus (`prop:mcc-beta-eta`) are not stated. The parts of the other statements that are not
stated are named in the docstring of each declaration.
-/

universe v u u'

namespace Math3.F6

open CategoryTheory Limits MonoidalCategory

/-! ### Monoidal categories and coherence -/

/-- A monoidal category: a category with a monoidal product `⊗`, a unit object `𝟙_ C`, and the
associator `α_`, the left unitor `λ_` and the right unitor `ρ_`, such that the pentagon and the
triangle commute.

In Lean: Mathlib's class `MonoidalCategory C`. -/
@[book "def:mcc-monoidal"]
abbrev MonoidalCategoryBook (C : Type u) [Category.{v} C] : Type (max u v) :=
  MonoidalCategory C

/-- The coherence theorem: two formal morphisms between the same two words, built from the
associators, the unitors and their inverses, give the same morphism of a monoidal category `D`
for each choice of objects `c` for the variables. The formal morphisms are the morphisms of the
free monoidal category `FreeMonoidalCategory C`, and `FreeMonoidalCategory.project c` sends them
to `D`.

The equivalence with a strict monoidal category is not stated. -/
@[book "thm:mcc-coherence"]
theorem coherence {C : Type u} {D : Type u'} [Category.{v} D] [MonoidalCategory D] (c : C → D)
    {X Y : FreeMonoidalCategory C} (f g : X ⟶ Y) :
    (FreeMonoidalCategory.project c).map f = (FreeMonoidalCategory.project c).map g := by
  rw [Subsingleton.elim f g]

section Functors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v} D] [MonoidalCategory D]

/-- A lax monoidal functor `(F, φ, φ₀)`: a functor `F` with a morphism `ε : 𝟙_ D ⟶ F(𝟙_ C)` and
a natural transformation `μ : F(A) ⊗ F(B) ⟶ F(A ⊗ B)` that satisfy the associativity and the two
unit conditions.

In Lean: Mathlib's class `F.LaxMonoidal`. -/
@[book "def:mcc-monoidal-functor"]
abbrev LaxMonoidalBook (F : C ⥤ D) : Type (max u v) :=
  F.LaxMonoidal

/-- A strong monoidal functor: a lax monoidal functor whose `ε` and `μ` are isomorphisms.

In Lean: Mathlib's class `F.Monoidal`. -/
@[book "def:mcc-monoidal-functor"]
abbrev MonoidalFunctorBook (F : C ⥤ D) : Type (max u v) :=
  F.Monoidal

end Functors

/-- The free module functor `X ↦ R^(X)` is a strong monoidal functor from `(Type, ×, 1)` to the
`R`-modules, and its `μ` sends `e_x ⊗ e_y` to `e_(x, y)`.

The book states this for a field `K`; here `R` is a commutative ring. -/
@[book "prop:mcc-free-strong"]
theorem free_strongMonoidal (R : Type u) [CommRing R] :
    Nonempty (ModuleCat.free R).Monoidal ∧
      ∀ {X Y : Type u} (x : X) (y : Y),
        Functor.LaxMonoidal.μ (ModuleCat.free R) X Y
          (ModuleCat.freeMk x ⊗ₜ ModuleCat.freeMk y) = ModuleCat.freeMk (x, y) :=
  ⟨⟨inferInstance⟩, fun x y => ModuleCat.FreeMonoidal.μIso_hom_freeMk_tmul_freeMk R x y⟩

/-! ### Braided and symmetric monoidal categories -/

section Braided

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- A braided monoidal category: a monoidal category with a natural isomorphism
`β_ A B : A ⊗ B ≅ B ⊗ A` such that the two hexagons commute.

In Lean: Mathlib's class `BraidedCategory C`. -/
@[book "def:mcc-braided"]
abbrev BraidedCategoryBook : Type (max u v) :=
  BraidedCategory C

/-- A symmetric monoidal category: a braided monoidal category with
`(β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B)`.

In Lean: Mathlib's class `SymmetricCategory C`. -/
@[book "def:mcc-braided"]
abbrev SymmetricCategoryBook : Type (max u v) :=
  SymmetricCategory C

end Braided

/-! ### Monoid objects -/

/-- A monoid object `(M, μ, η)`: an object `M` with morphisms `μ : M ⊗ M ⟶ M` and
`η : 𝟙_ C ⟶ M` that satisfy the associativity and the two unit laws.

In Lean: Mathlib's class `MonObj M`. The morphisms of monoid objects are the morphisms of the
category `Mon C`. -/
@[book "def:mcc-monoid-object"]
abbrev MonObjBook {C : Type u} [Category.{v} C] [MonoidalCategory C] (M : C) : Type v :=
  MonObj M

/-- The monoid objects of `(Type, ×, 1)` are the monoids, and the monoid objects of the
`R`-modules are the `R`-algebras, with the homomorphisms as morphisms in both cases. With
`R = ℤ`, the monoid objects of the abelian groups, as `ℤ`-modules, are the rings.

The topological monoids of part 4 are not stated. -/
@[book "thm:mcc-monoid-objects"]
theorem monObj_equivalences (R : Type u) [CommRing R] :
    Nonempty (Mon (Type u) ≌ MonCat.{u}) ∧ Nonempty (Mon (ModuleCat.{u} R) ≌ AlgCat.{u} R) :=
  ⟨⟨monTypeEquivalenceMon⟩, ⟨ModuleCat.monModuleEquivalenceAlgebra⟩⟩

attribute [local instance] endofunctorMonoidalCategory in
/-- The monads on `C` are the monoid objects of the endofunctors `C ⥤ C`, with the composition
as the monoidal product. -/
@[book "thm:mcc-endofunctor-monads"]
theorem monad_equiv_mon (C : Type u) [Category.{v} C] : Nonempty (Monad C ≌ Mon (C ⥤ C)) :=
  ⟨Monad.monadMonEquiv C⟩

/-! ### Closed categories -/

/-- A closed monoidal category: for each object `A` the functor `A ⊗ -` has a right adjoint
`ihom A`, the internal hom, and the counit is the evaluation `ihom.ev A`.

In Lean: Mathlib's class `MonoidalClosed C`, with `A ⊗ -` in place of the book's `- ⊗ A`. -/
@[book "def:mcc-closed"]
abbrev MonoidalClosedBook (C : Type u) [Category.{v} C] [MonoidalCategory C] : Type (max u v) :=
  MonoidalClosed C

/-- The `R`-modules form a closed monoidal category. The internal hom `[M, N]` is the module of
the linear maps, and the evaluation sends `m ⊗ f` to `f(m)`. -/
@[book "thm:mcc-vect-closed"]
theorem moduleCat_closed (R : Type u) [CommRing R] :
    Nonempty (MonoidalClosed (ModuleCat.{u} R)) ∧
      ∀ {M N P : ModuleCat.{u} R} (f : N ⟶ (ihom M).obj P) (m : M) (n : N),
        MonoidalClosed.uncurry f (m ⊗ₜ n) = (f n).hom m :=
  ⟨⟨inferInstance⟩, fun f m n => ModuleCat.monoidalClosed_uncurry f m n⟩

/-- A cartesian closed category: a category with finite products, as a cartesian monoidal
category, in which each functor `A × -` has a right adjoint. Its value at `B` is the exponential
object.

In Lean: Mathlib's `MonoidalClosed C` for a `CartesianMonoidalCategory C`. -/
@[book "def:mcc-cartesian-closed"]
abbrev CartesianClosedBook (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :
    Type (max u v) :=
  MonoidalClosed C

/-- The category of types is cartesian closed. The exponential `B^A` is the type of the maps
`A ⟶ B`, and the evaluation sends `(a, g)` to `g a`. -/
@[book "thm:mcc-set-ccc"]
theorem types_cartesianClosed :
    Nonempty (MonoidalClosed (Type u)) ∧
      ∀ {A B : Type u} (a : A) (g : (ihom A).obj B),
        (ihom.ev A).app B (a, g) = (show A ⟶ B from g).hom a :=
  ⟨⟨inferInstance⟩, fun _ _ => rfl⟩

/-- The presheaves on a small category form a cartesian closed category.

The formula for the exponential `G^F` is not stated. -/
@[book "thm:mcc-presheaf-ccc"]
theorem presheaf_cartesianClosed (C : Type v) [SmallCategory C] :
    Nonempty (MonoidalClosed (Cᵒᵖ ⥤ Type v)) :=
  ⟨FunctorToTypes.monoidalClosed.{v}⟩

/-- For a locally compact space `A`, the evaluation `C(A, B) × A → B` is continuous, and each
continuous map `f : X × A → B` is `ev ∘ (f̂ × 1)` for exactly one continuous map
`f̂ : X → C(A, B)`. So `C(A, -)`, with the compact-open topology, is right adjoint to `- × A`.

The book asks `A` to be Hausdorff too; here it is not needed. -/
@[book "prop:mcc-exponential-law"]
theorem exponential_law (X A B : Type u) [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [LocallyCompactSpace A] :
    Continuous (fun p : C(A, B) × A => p.1 p.2) ∧
      ∀ f : C(X × A, B), ∃! g : C(X, C(A, B)), ∀ x a, g x a = f (x, a) :=
  ⟨continuous_eval, fun f =>
    ⟨f.curry, fun _ _ => rfl, fun _ hg => ContinuousMap.ext fun x =>
      ContinuousMap.ext fun a => hg x a⟩⟩

/-- In a cartesian closed category with binary coproducts, the morphism
`(X × A) + (X × B) ⟶ X × (A + B)` given by `1 × i₁` and `1 × i₂` is an isomorphism, and
`X × 0` is an initial object for an initial object `0`.

The book puts the factor `X` on the right; the two forms agree through the symmetry. -/
@[book "prop:mcc-distributive"]
theorem distributive {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] [HasBinaryCoproducts C] (X A B : C) {I : C} (t : IsInitial I) :
    IsIso (coprod.desc (X ◁ coprod.inl) (X ◁ coprod.inr) : (X ⊗ A) ⨿ (X ⊗ B) ⟶ X ⊗ (A ⨿ B)) ∧
      Nonempty (IsInitial (X ⊗ I)) := by
  refine ⟨?_, ⟨t.ofIso (zeroMul t).symm⟩⟩
  have : (leftDistrib X A B).hom = coprod.desc (X ◁ coprod.inl) (X ◁ coprod.inr) := by
    ext <;> simp [leftDistrib_hom]
  rw [← this]
  infer_instance

end Math3.F6
