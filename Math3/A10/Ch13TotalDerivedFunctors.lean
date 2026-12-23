/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 13: total derived functors

This file states the chapter on total derived functors. It covers:

* total derived functors by their universal property;
* the existence of the total right derived functor on bounded below complexes, as a triangulated
  functor, for a category with enough injective objects.

Not stated here: adapted classes and the general existence theorem, the four adapted classes,
the derived functor of a composite and its spectral sequence, derived Hom and the derived tensor
product, K-projective complexes and flatness, the derived adjunctions, perfect complexes and
their duals, base change and the projection formula, sheaves, tilting modules and complexes,
Rickard's theorem, and dg enhancements. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe w w' v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

namespace Math3.A10

/-- **Total derived functors.** A total derived functor of $F$ on the right is a functor
$\mathbf{R}F\colon \mathcal{D} \to \mathcal{T}$ with a natural transformation
$\eta\colon F \to \mathbf{R}F \circ Q$ of the following kind. For each functor
$G\colon \mathcal{D} \to \mathcal{T}$ and each natural $\theta\colon F \to G \circ Q$ there is
exactly one natural $\bar\theta\colon \mathbf{R}F \to G$ with
$\theta_A = \bar\theta_A \circ \eta_A$ for all $A$. A total derived functor on the left is a
functor $\mathbf{L}F$ with $\varepsilon\colon \mathbf{L}F \circ Q \to F$, such that each
$G \circ Q \to F$ factors through $\varepsilon$ in exactly one way.

In Lean: the universal property as written, for a functor $L$ in place of $Q$, and Mathlib's
class `Functor.IsRightDerivedFunctor`, which gives it by `tdrf_right` below when $L$ is a
localization functor. Partial: the left version is Mathlib's `Functor.IsLeftDerivedFunctor` and
is not restated. -/
@[book "def:tdrf-right"]
def IsTotalRightDerivedBook {C : Type u₁} {D : Type u₂} {H : Type u₃} [Category.{v₁} C]
    [Category.{v₂} D] [Category.{v₃} H] (F : C ⥤ H) (L : C ⥤ D) (RF : D ⥤ H)
    (η : F ⟶ L ⋙ RF) : Prop :=
  ∀ (G : D ⥤ H) (θ : F ⟶ L ⋙ G), ∃! θ' : RF ⟶ G, η ≫ Functor.whiskerLeft L θ' = θ

/-- A right derived functor in the sense of Mathlib, along a localization functor $L$, has the
universal property of the book, by `Functor.rightDerivedDesc`, `Functor.rightDerived_fac` and
`Functor.rightDerived_ext`. -/
theorem tdrf_right {C : Type u₁} {D : Type u₂} {H : Type u₃} [Category.{v₁} C]
    [Category.{v₂} D] [Category.{v₃} H] (F : C ⥤ H) (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] (RF : D ⥤ H) (α : F ⟶ L ⋙ RF) [RF.IsRightDerivedFunctor α W] :
    IsTotalRightDerivedBook F L RF α := fun G θ =>
  ⟨RF.rightDerivedDesc α W G θ, RF.rightDerived_fac α W G θ, fun _ h =>
    RF.rightDerived_ext α W G _ _ (h.trans (RF.rightDerived_fac α W G θ).symm)⟩

/-- **Existence of derived functors.** Let $\mathcal{L}$ be an adapted class for $F$ on the
right. Then $\mathbf{R}F$ exists, it is a triangulated functor, and $\eta_L$ is an isomorphism
for $L \in \mathcal{L}$. If $s\colon A \to L$ is a quasi-isomorphism with $L \in \mathcal{L}$,
then $\mathbf{R}F(A) \cong F(L)$, and $\eta_A$ becomes $F(s)$. The same holds on the left for
quasi-isomorphisms $L \to A$.

In Lean: Mathlib's `Functor.rightDerivedFunctorPlus` on the bounded below derived category,
with its instances `IsRightDerivedFunctor` and `IsTriangulated`, and the isomorphism $\eta_L$ on
bounded below complexes of injective objects. Partial: only the class of bounded below
complexes of injective objects is treated, for an additive functor out of an abelian category
with enough injective objects; the left version and the general adapted class are not stated. -/
@[book "thm:tdrf-existence"]
theorem tdrf_existence {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [Abelian C] [Abelian D] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
    (F : C ⥤ D) [F.Additive] [EnoughInjectives C] :
    F.rightDerivedFunctorPlus.IsRightDerivedFunctor F.rightDerivedFunctorPlusUnit
        (CochainComplex.Plus.quasiIso C) ∧
      F.rightDerivedFunctorPlus.IsTriangulated ∧
      ∀ X : HomotopyCategory.Plus (InjectiveObject C),
        IsIso (F.rightDerivedFunctorPlusUnith.app
          ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj X)) :=
  ⟨inferInstance, inferInstance, fun _ => inferInstance⟩

end Math3.A10
