/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Math3.Core

/-!
# G13 Schemes, Chapter 6: separated and proper morphisms

This file states the chapter on separated and proper morphisms and the valuative criteria. It
covers:

* the diagonal as an immersion;
* separated morphisms, the first examples and the rules;
* quasi-separated morphisms and the diagonal;
* specialization;
* the valuative criterion of separatedness;
* proper morphisms, finite morphisms as proper morphisms, and the rules;
* the valuative criterion of properness.

Not stated here: separatedness on a cover, the two definitions of G7, the intersection of
affine open sets, graphs and equalizers, morphisms equal on a dense set, images and
specialization, closed maps, specializations and valuation rings, lifts and base change, the
affine line, the images of proper schemes, constant regular functions, spreading out from a
local ring, the extension from normal curves, rational and integral points, and Nagata's
compactification. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Math3.G13

/-- **The diagonal is an immersion.** Let $f : X \to S$ be a morphism of schemes. (1)
$\Delta_X^{-1}(U \times_S V) = U \cap V$. (2) $\Delta_X$ is a closed immersion into an open
subscheme of $X \times_S X$, so it is an immersion. (3) $\Delta_X$ is a closed immersion exactly
when its image is closed.

In Lean: Mathlib's instance `IsImmersion (pullback.diagonal f)`.

Partial: Parts (1) and (3) are left out. -/
@[book "prop:vlc-diagonal"]
theorem vlc_diagonal {X S : Scheme.{u}} (f : X ⟶ S) : IsImmersion (pullback.diagonal f) :=
  inferInstance

/-- **Separated morphism.** A morphism $f : X \to S$ is a **separated morphism** if its diagonal
$\Delta_X : X \to X \times_S X$ is a closed immersion. A scheme is separated if it is separated
over $\operatorname{Spec}\mathbb{Z}$.

In Lean: the condition on `pullback.diagonal f`. It is the field of Mathlib's class
`IsSeparated`. -/
@[book "def:vlc-separated"]
def IsSeparatedBook {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  IsClosedImmersion (pullback.diagonal f)

/-- **First separated morphisms.** (1) Affine morphisms are separated. So closed immersions and
finite morphisms are separated. (2) Immersions are separated. (3) The morphism
$\mathbb{P}^n_S \to S$ is separated.

In Lean: Mathlib's instances for `IsAffineHom` and for monomorphisms; an immersion is a
monomorphism.

Partial: Part (3) is left out, since Mathlib has no projective space over a scheme. -/
@[book "prop:vlc-examples"]
theorem vlc_examples {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (IsAffineHom f → IsSeparated f) ∧ (IsImmersion f → IsSeparated f) :=
  ⟨fun _ => inferInstance, fun _ => inferInstance⟩

/-- **Rules for separated morphisms.** (1) Separated morphisms are local on the target. They
are kept under base change and under composition. (2) If $g \circ f$ is separated, then $f$ is
separated.

In Lean: Mathlib's instances for `IsSeparated` and `IsSeparated.of_comp`.

Partial: The locality on the target is left out. -/
@[book "prop:vlc-separated-rules"]
theorem vlc_separated_rules :
    (MorphismProperty.IsMultiplicative @IsSeparated ∧
      MorphismProperty.IsStableUnderBaseChange @IsSeparated) ∧
    ∀ {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S), IsSeparated (f ≫ g) → IsSeparated f :=
  ⟨⟨inferInstance, inferInstance⟩, fun f g _ => IsSeparated.of_comp f g⟩

/-- **Quasi-separated and the diagonal.** A morphism $f : X \to S$ is quasi-separated if and
only if $\Delta_X$ is quasi-compact. So separated morphisms are quasi-separated.

In Lean: Mathlib defines `QuasiSeparated f` by the diagonal. -/
@[book "prop:vlc-quasi-separated"]
theorem vlc_quasi_separated {X S : Scheme.{u}} (f : X ⟶ S) :
    (QuasiSeparated f ↔ QuasiCompact (pullback.diagonal f)) ∧
      (IsSeparated f → QuasiSeparated f) :=
  ⟨⟨fun h => h.1, fun h => ⟨h⟩⟩, fun _ => inferInstance⟩

/-- **Specialization.** Let $X$ be a scheme and $x, y \in X$. The point $x$ is a
**specialization** of $y$ if $x \in \overline{\{y\}}$. A subset is stable under specialization
if it contains all specializations of its points.

In Lean: the closure of `{y}`. Mathlib writes this `y ⤳ x`. -/
@[book "def:vlc-specialization"]
def IsSpecializationBook {X : Scheme.{u}} (x y : X) : Prop :=
  x ∈ closure {y}

/-- **Valuative criterion of separatedness.** Let $f : X \to S$ be a quasi-separated morphism.
Then $f$ is separated if and only if every valuative diagram for $f$ has at most one lift.

In Lean: Mathlib's `IsSeparated.eq_valuativeCriterion`, with the property
`ValuativeCriterion.Uniqueness` of the valuative diagrams. -/
@[book "thm:vlc-separated"]
theorem vlc_separated :
    @IsSeparated = ValuativeCriterion.Uniqueness ⊓ @QuasiSeparated :=
  IsSeparated.eq_valuativeCriterion

/-- **Proper morphism.** (1) $f$ is closed if $f(Z)$ is closed for each closed $Z$, and a
**universally closed morphism** if each base change is closed. (2) $f$ is a **proper morphism**
if it is separated, of finite type and universally closed.

In Lean: Mathlib's classes `IsSeparated`, `LocallyOfFiniteType`, `QuasiCompact` and
`UniversallyClosed`. Mathlib's `IsProper` leaves out `QuasiCompact`, which follows. -/
@[book "def:vlc-proper"]
def IsProperBook {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  IsSeparated f ∧ LocallyOfFiniteType f ∧ QuasiCompact f ∧ UniversallyClosed f

/-- **Finite morphisms and the affine line.** (1) Finite morphisms are proper. In particular
closed immersions are proper. (2) For $n \ge 1$ and a nonempty $S$ the morphism
$\mathbb{A}^n_S \to S$ is not proper.

In Lean: Mathlib's instances.

Partial: Part (2) is left out. -/
@[book "prop:vlc-finite-proper"]
theorem vlc_finite_proper {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (IsFinite f → IsProper f) ∧ (IsClosedImmersion f → IsProper f) :=
  ⟨fun _ => inferInstance, fun _ => inferInstance⟩

/-- **Rules for proper morphisms.** (1) Proper morphisms are local on the target. Base changes
and composites of proper morphisms are proper. (2) Let $X$ be proper over $S$ and $Y$ separated
over $S$. Then each $S$-morphism $u : X \to Y$ is proper.

In Lean: Mathlib's instances for `IsProper`, and its property
`MorphismProperty.HasOfPostcompProperty @IsProper @IsSeparated`.

Partial: The locality on the target is left out. -/
@[book "prop:vlc-proper-rules"]
theorem vlc_proper_rules :
    (MorphismProperty.IsMultiplicative @IsProper ∧
      MorphismProperty.IsStableUnderBaseChange @IsProper) ∧
    ∀ {X Y S : Scheme.{u}} (u : X ⟶ Y) (g : Y ⟶ S), IsProper (u ≫ g) → IsSeparated g →
      IsProper u :=
  ⟨⟨inferInstance, inferInstance⟩, fun u g hu hg =>
    MorphismProperty.of_postcomp (W' := @IsSeparated) @IsProper u g hg hu⟩

/-- **Valuative criterion of properness.** Let $f : X \to S$ be a quasi-separated morphism of
finite type. Then $f$ is proper if and only if every valuative diagram for $f$ has exactly one
lift.

In Lean: Mathlib's `IsProper.eq_valuativeCriterion`, where `ValuativeCriterion` asks for
exactly one lift. -/
@[book "thm:vlc-proper"]
theorem vlc_proper :
    @IsProper = ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType :=
  IsProper.eq_valuativeCriterion

end Math3.G13
