/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Math3.Core

/-!
# G13 Schemes, Chapter 4: fibre products

This file states the chapter on fibre products, immersions and geometric properties. It covers:

* schemes over a base, fibre products and their existence;
* the fibre product of two spectra;
* the fibre of a morphism and the base change;
* closed immersions, and immersions under composition and base change;
* geometric points and geometrically irreducible schemes.

Not stated here: the open pieces of a fibre product, the points over a pair, the closed
subschemes of an affine scheme and on affine pieces, the intersection of closed subschemes,
closed subschemes from ideals, the reduced structure, the scheme-theoretic image, domains over an
algebraically closed field, the test with the algebraic closure, and reduced schemes over a
perfect field. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace Math3.G13

/-- **Scheme over a base.** Let $S$ be a scheme. An **S-scheme** is a scheme $X$ together with a
morphism $X \to S$, the structure morphism. An $S$-morphism is a morphism that commutes with the
structure morphisms.

In Lean: the category `Over S` of Mathlib, whose objects are the morphisms to `S` and whose
morphisms are the $S$-morphisms. -/
@[book "def:fpr-over"]
abbrev OverBook (S : Scheme.{u}) : Type (u + 1) :=
  Over S

/-- **Fibre product of schemes.** Let $f : X \to S$ and $g : Y \to S$ be morphisms of schemes.
A **fibre product of schemes** $X$ and $Y$ over $S$ is a scheme $X \times_S Y$ with morphisms
$p$ and $q$ such that $f \circ p = g \circ q$, with the universal property for pairs
$a : T \to X$ and $b : T \to Y$ with $f \circ a = g \circ b$.

In Lean: Mathlib's `pullback f g` in the category of schemes, with the projections
`pullback.fst` and `pullback.snd` and the map `pullback.lift`. -/
@[book "def:fpr-fibre-product"]
noncomputable abbrev FibreProductBook {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) :
    Scheme.{u} :=
  pullback f g

/-- **Fibre products of affine schemes.** Let $R \to A$ and $R \to B$ be ring homomorphisms.
Then $\operatorname{Spec}(A \otimes_R B)$ is a fibre product of $\operatorname{Spec} A$ and
$\operatorname{Spec} B$ over $\operatorname{Spec} R$. The projections belong to
$a \mapsto a \otimes 1$ and $b \mapsto 1 \otimes b$.

In Lean: the square is an `IsPullback`; it is Mathlib's `isPullback_SpecMap_of_isPushout` with
the pushout `CommRingCat.isPushout_tensorProduct`. -/
@[book "lem:fpr-affine"]
theorem fpr_affine (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] B)))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R A B)

/-- **Fibre products exist.** Let $f : X \to S$ and $g : Y \to S$ be morphisms of schemes. (1)
The fibre product $X \times_S Y$ exists. (2) It is covered by the affine open sets
$\operatorname{Spec}(A \otimes_R B)$ of affine open sets of $X$, $Y$ and $S$.

In Lean: the instance `HasPullbacks Scheme` of Mathlib.

Partial: Part (2) is left out. -/
@[book "thm:fpr-existence"]
theorem fpr_existence : HasPullbacks Scheme.{u} :=
  inferInstance

/-- **Fibre of a morphism.** Let $f : X \to S$ be a morphism and $s \in S$. The **fibre of a
morphism** $f$ over $s$ is the $\kappa(s)$-scheme $X_s = X \times_S \operatorname{Spec}\kappa(s)$.

In Lean: Mathlib's `f.fiber s`, the pullback of `f` along `S.fromSpecResidueField s`. -/
@[book "def:fpr-fibre"]
noncomputable abbrev FibreBook {X S : Scheme.{u}} (f : X ⟶ S) (s : S) : Scheme.{u} :=
  f.fiber s

/-- **Base change.** Let $X$ be an $S$-scheme and $S' \to S$ a morphism. The **base change of a
scheme** $X$ to $S'$ is the $S'$-scheme $X_{S'} = X \times_S S'$, with the second projection as
structure morphism. An $S$-morphism $u$ gives the $S'$-morphism $u_{S'}$.

In Lean: Mathlib's functor `Over.pullback g : Over S ⥤ Over S'`, which does both. -/
@[book "def:fpr-base-change"]
noncomputable abbrev BaseChangeBook {S S' : Scheme.{u}} (g : S' ⟶ S) : Over S ⥤ Over S' :=
  Over.pullback g

/-- **Immersions.** Let $i : Z \to X$ be a morphism of schemes. (1) $i$ is an open immersion if
it is an isomorphism onto an open subscheme. (2) $i$ is a **closed immersion of schemes** if
$i(Z)$ is closed, $i : Z \to i(Z)$ is a homeomorphism, and $\mathcal{O}_X \to i_*\mathcal{O}_Z$
is surjective. (3) $i$ is an immersion if it is a closed immersion followed by an open
immersion.

In Lean: Mathlib's class `IsClosedImmersion`, which asks for a closed embedding and surjective
maps on stalks. The other two are `IsOpenImmersion` and `IsImmersion`. -/
@[book "def:fpr-immersions"]
abbrev IsClosedImmersionBook {Z X : Scheme.{u}} (i : Z ⟶ X) : Prop :=
  IsClosedImmersion i

/-- **Immersions under composition and base change.** (1) The composite of two closed
immersions is a closed immersion, and the base change of a closed immersion is a closed
immersion. (2) The same holds for open immersions and for immersions. (3) An open immersion
followed by a closed immersion is an immersion.

In Lean: Mathlib's instances `MorphismProperty.IsMultiplicative` (stable under composition and
holding for identities) or `MorphismProperty.IsStableUnderComposition`, and
`MorphismProperty.IsStableUnderBaseChange`.

Partial: Part (3) is left out. -/
@[book "prop:fpr-immersions"]
theorem fpr_immersions :
    (MorphismProperty.IsMultiplicative @IsClosedImmersion ∧
      MorphismProperty.IsStableUnderBaseChange @IsClosedImmersion) ∧
    (MorphismProperty.IsStableUnderComposition @IsOpenImmersion ∧
      MorphismProperty.IsStableUnderBaseChange @IsOpenImmersion) ∧
    (MorphismProperty.IsMultiplicative @IsImmersion ∧
      MorphismProperty.IsStableUnderBaseChange @IsImmersion) :=
  ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance⟩⟩

/-- **Geometric point.** A **geometric point** of a scheme $X$ is a morphism
$\operatorname{Spec}\Omega \to X$ with an algebraically closed field $\Omega$.

In Lean: a structure with the field `Ω` and the morphism. -/
@[book "def:fpr-geometric-point"]
structure GeometricPointBook (X : Scheme.{u}) where
  /-- The algebraically closed field. -/
  Ω : Type u
  [field : Field Ω]
  [isAlgClosed : IsAlgClosed Ω]
  /-- The morphism from its spectrum. -/
  point : Spec (.of Ω) ⟶ X

/-- **Geometrically irreducible, reduced, connected.** Let $X$ be a scheme over a field $k$. It
is a **geometrically irreducible scheme** over $k$ if $X_K$ is irreducible for each extension
field $K$ of $k$. Geometrically reduced, connected and integral are defined in the same way.

In Lean: Mathlib's class `GeometricallyIrreducible` of the structure morphism, which asks that
every base change to the spectrum of a field is irreducible. Mathlib has
`GeometricallyReduced` and `GeometricallyIntegral` too. -/
@[book "def:fpr-geometrically"]
abbrev GeometricallyIrreducibleBook {X : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) : Prop :=
  GeometricallyIrreducible f

end Math3.G13
