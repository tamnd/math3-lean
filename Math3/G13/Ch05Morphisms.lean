/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Topology.KrullDimension
import Math3.Core

/-!
# G13 Schemes, Chapter 5: properties of morphisms

This file states the chapter on quasi-compact, affine, finite type and finite morphisms. It
covers:

* quasi-compact and affine morphisms, and their permanence under composition and base change;
* morphisms of finite type and the rules for them;
* Chevalley's theorem on images;
* finite morphisms, the tests for finite and integral, and integral morphisms as closed maps;
* the dimension of a scheme;
* normal schemes.

Not stated here: affine communication on the target, the test on one affine cover, the choice of
generators, finite type on pieces and on one pair of covers, the structure over a small open set,
the image near the generic point, closed points and their count, dimension and local rings,
dimension over a field and of the fibres, spreading out, normal schemes on affine pieces, the
finite closure of a polynomial ring, normalization, leading coefficients, and Zariski's main
theorem. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Math3.G13

/-- **Quasi-compact morphism.** A morphism $f : X \to Y$ is a **quasi-compact morphism** if
$f^{-1}(V)$ is quasi-compact for each affine open set $V$ of $Y$. It is a quasi-separated
morphism if each $f^{-1}(V)$ is a quasi-separated scheme.

In Lean: Mathlib's class `QuasiCompact`, defined by the preimages of all quasi-compact open
sets; this is equivalent. Mathlib has `QuasiSeparated` too. -/
@[book "def:mph-quasi-compact"]
abbrev QuasiCompactBook {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  QuasiCompact f

/-- **Affine morphism.** A morphism $f : X \to Y$ is an **affine morphism** if $f^{-1}(V)$ is
affine for each affine open set $V$ of $Y$.

In Lean: Mathlib's class `IsAffineHom`. -/
@[book "def:mph-affine"]
abbrev IsAffineHomBook {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  IsAffineHom f

/-- **Composition and base change.** The properties quasi-compact, quasi-separated and affine
are kept under composition and under base change.

In Lean: Mathlib's instances `MorphismProperty.IsMultiplicative` (stable under composition and
holding for identities) and `MorphismProperty.IsStableUnderBaseChange` for the three classes. -/
@[book "prop:mph-permanence"]
theorem mph_permanence :
    (MorphismProperty.IsMultiplicative @QuasiCompact ∧
      MorphismProperty.IsStableUnderBaseChange @QuasiCompact) ∧
    (MorphismProperty.IsMultiplicative @QuasiSeparated ∧
      MorphismProperty.IsStableUnderBaseChange @QuasiSeparated) ∧
    (MorphismProperty.IsMultiplicative @IsAffineHom ∧
      MorphismProperty.IsStableUnderBaseChange @IsAffineHom) :=
  ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance⟩⟩

/-- **Morphism of finite type and of finite presentation.** A morphism $f : X \to Y$ is locally
of finite type if $\mathcal{O}_X(U)$ is an $\mathcal{O}_Y(V)$-algebra of finite type for all
affine open sets $V \subseteq Y$ and $U \subseteq f^{-1}(V)$. It is a **morphism of finite
type** if it is also quasi-compact. Finite presentation is defined in the same way.

In Lean: Mathlib's classes `LocallyOfFiniteType` and `QuasiCompact`. Mathlib has
`LocallyOfFinitePresentation` too. -/
@[book "def:mph-finite-type"]
def IsOfFiniteTypeBook {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  LocallyOfFiniteType f ∧ QuasiCompact f

/-- **Rules for finite type.** (1) "Locally of finite type", "of finite type", and the same
with "presentation" are local on the target. They are kept under composition and under base
change. (2) Open immersions are locally of finite presentation. Closed immersions are of finite
type. (3) Let $f : X \to Y$ and $g : Y \to S$ be morphisms. If $g \circ f$ is locally of finite
type, then $f$ is locally of finite type. (4) Let $Y$ be locally Noetherian and $f : X \to Y$
locally of finite type. Then $X$ is locally Noetherian, and $f$ is locally of finite
presentation. If $Y$ is Noetherian and $f$ is of finite type, then $X$ is Noetherian.

In Lean: Mathlib's instances for `LocallyOfFiniteType` and `LocallyOfFinitePresentation`, with
`locallyOfFiniteType_of_comp` and `LocallyOfFinitePresentation.iff_locallyOfFiniteType`.

Partial: The locality on the target is left out, and in (1) the versions with "of finite type"
and "of finite presentation". In (4) the statements that $X$ is locally Noetherian or Noetherian
are left out. -/
@[book "prop:mph-finite-type-permanence"]
theorem mph_finite_type_permanence :
    (MorphismProperty.IsMultiplicative @LocallyOfFiniteType.{u} ∧
      MorphismProperty.IsStableUnderBaseChange @LocallyOfFiniteType.{u}) ∧
    (MorphismProperty.IsStableUnderComposition @LocallyOfFinitePresentation.{u} ∧
      MorphismProperty.IsStableUnderBaseChange @LocallyOfFinitePresentation.{u}) ∧
    (∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f], LocallyOfFinitePresentation f) ∧
    (∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f],
      LocallyOfFiniteType f ∧ QuasiCompact f) ∧
    (∀ {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) [LocallyOfFiniteType (f ≫ g)],
      LocallyOfFiniteType f) ∧
    (∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsLocallyNoetherian Y] [LocallyOfFiniteType f],
      LocallyOfFinitePresentation f) := by
  refine ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩, ?_, ?_, ?_, ?_⟩
  · intro X Y f _
    infer_instance
  · intro X Y f _
    exact ⟨inferInstance, inferInstance⟩
  · intro X Y S f g _
    exact locallyOfFiniteType_of_comp f g
  · intro X Y f _ _
    exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance

/-- **Chevalley's theorem on images.** Let $Y$ be a Noetherian scheme and $f : X \to Y$ a
morphism of finite type. If $C \subseteq X$ is constructible, then $f(C)$ is constructible in
$Y$. In particular $f(X)$ is constructible.

In Lean: Mathlib's `Scheme.Hom.isConstructible_image`.

Partial: The step from a morphism of finite type to a Noetherian scheme is left out. Mathlib asks
for a quasi-compact morphism locally of finite presentation to a quasi-compact and
quasi-separated scheme, and a morphism of finite type to a Noetherian scheme has these
properties. -/
@[book "thm:mph-chevalley"]
theorem mph_chevalley {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    [QuasiCompact f] [CompactSpace Y] [QuasiSeparatedSpace Y] {C : Set X}
    (hC : Topology.IsConstructible C) : Topology.IsConstructible (f.base '' C) :=
  f.isConstructible_image hC

/-- **Finite, integral and quasi-finite morphisms.** (1) $f : X \to Y$ is a **finite morphism of
schemes** if it is affine and $\mathcal{O}_X(f^{-1}(V))$ is a finite $\mathcal{O}_Y(V)$-algebra
for each affine open set $V$ of $Y$. (2) It is an **integral morphism** if these algebras are
integral. (3) It is a **quasi-finite morphism** if it is of finite type with finite fibres.

In Lean: Mathlib's class `IsFinite`. The others are `IsIntegralHom` and `LocallyQuasiFinite`. -/
@[book "def:mph-finite"]
abbrev IsFiniteBook {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  IsFinite f

/-- **Tests for finite and integral.** (1) Finite and integral can be checked on one affine
open cover of $Y$. (2) Finite and integral morphisms are kept under composition and base
change. Quasi-finite morphisms are kept under composition. (3) A morphism is finite exactly
when it is integral and of finite type.

In Lean: Mathlib's instances for `IsFinite` and `IsIntegralHom`, and
`IsFinite.iff_isIntegralHom_and_locallyOfFiniteType`.

Partial: Part (1) and the quasi-finite morphisms are left out. -/
@[book "prop:mph-finite-local"]
theorem mph_finite_local :
    (MorphismProperty.IsMultiplicative @IsFinite ∧
      MorphismProperty.IsStableUnderBaseChange @IsFinite) ∧
    (MorphismProperty.IsMultiplicative @IsIntegralHom ∧
      MorphismProperty.IsStableUnderBaseChange @IsIntegralHom) ∧
    ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsFinite f ↔ IsIntegralHom f ∧ LocallyOfFiniteType f :=
  ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩,
    fun f => IsFinite.iff_isIntegralHom_and_locallyOfFiniteType f⟩

/-- **Finite morphisms are closed with finite fibres.** (1) If $f$ is integral, then $f(Z)$ is
closed in $Y$ for each closed subset $Z$ of $X$. (2) If $f$ is finite, then $f$ is quasi-finite,
with a bound on the number of points of the fibres.

In Lean: an integral morphism is universally closed in Mathlib, so `f.isClosedMap` applies.

Partial: Part (2) is left out. -/
@[book "prop:mph-finite-closed"]
theorem mph_finite_closed {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f] :
    IsClosedMap f.base :=
  f.isClosedMap

/-- **Dimension and codimension.** The **dimension of a scheme** $X$ is the supremum of the $n$
for which there is a chain $Z_0 \subsetneq \dots \subsetneq Z_n$ of irreducible closed subsets.
We put $\dim\varnothing = -\infty$. The **codimension of a closed subset** is defined with
chains that start at $Z$.

In Lean: Mathlib's `topologicalKrullDim` of the space, with values in `WithBot ℕ∞`.

Partial: The codimension is left out. -/
@[book "def:mph-dimension"]
noncomputable abbrev DimensionBook (X : Scheme.{u}) : WithBot ℕ∞ :=
  topologicalKrullDim X

/-- **Normal scheme.** A scheme $X$ is a **normal scheme** if the local ring $\mathcal{O}_{X,x}$
is an integrally closed domain for each $x \in X$.

In Lean: the condition on the stalks `X.presheaf.stalk x`. -/
@[book "def:mph-normal"]
def IsNormalSchemeBook (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

end Math3.G13
