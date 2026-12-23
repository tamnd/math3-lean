/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.Extension
import Mathlib.Algebra.Lie.UniversalEnveloping
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 7: Lie algebra and Hochschild cohomology

This file states the chapter on the cohomology of Lie algebras and of associative algebras. It
covers:

* the universal property of the enveloping algebra;
* abelian extensions of Lie algebras and their two-cocycles.

Not stated here: the theorem of Poincare, Birkhoff and Witt, Lie algebra cohomology as Ext and
the Chevalley-Eilenberg resolution, the first cohomology group and derivations, the Casimir
element and Whitehead's lemmas, complete reducibility, Hochschild cohomology and its relation
to Ext, separable algebras, square zero extensions, deformations and the obstruction class,
Wedderburn's principal theorem, the theorem of Hochschild, Kostant and Rosenberg, the dual
numbers, and the theorem of Levi. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Function LieModule.Cohomology

namespace Math3.A10

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The universal property.** Let $A$ be an algebra and $f\colon \mathfrak{g} \to A$ a linear
map with $f([x, y]) = f(x)f(y) - f(y)f(x)$. Then exactly one homomorphism of algebras
$U(\mathfrak{g}) \to A$ sends the class of $x$ to $f(x)$.

In Lean: Mathlib's `UniversalEnvelopingAlgebra.lift`, with `lift_ι_apply` and `lift_unique`.
Partial: the second part, that a $\mathfrak{g}$-module is the same as a left
$U(\mathfrak{g})$-module, is not stated. -/
@[book "prop:lieh-enveloping"]
theorem lieh_enveloping {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A]
    [Algebra R A] (f : L →ₗ⁅R⁆ A) :
    ∃! g : UniversalEnvelopingAlgebra R L →ₐ[R] A,
      ∀ x, g (UniversalEnvelopingAlgebra.ι R x) = f x :=
  ⟨UniversalEnvelopingAlgebra.lift R f, fun x => UniversalEnvelopingAlgebra.lift_ι_apply R f x,
    fun g hg => (UniversalEnvelopingAlgebra.lift_unique R f g).mp (funext hg)⟩

/-- **Abelian extensions and $H^2$.** Let $M$ be a $\mathfrak{g}$-module. The map
$\mathfrak{e} \mapsto [f]$ is a bijection from the equivalence classes of extensions of
$\mathfrak{g}$ by $M$ with the action @eq:lieh-action equal to the given one, to
$H^2(\mathfrak{g}, M)$. An extension splits exactly when its class is $0$.

In Lean: Mathlib's `LieAlgebra.Extension`, its two-cocycle `twoCocycleOf` for a linear section,
the extension `LieAlgebra.Extension.ofTwoCocycle` of a two-cocycle, and
`d₁₂_oneCochainOfTwoSplitting`: two sections give cocycles that differ by a coboundary, so the
class $[f]$ does not depend on the section. Partial: the bijection on classes and the rule on
split extensions are not stated. -/
@[book "thm:lieh-extensions"]
theorem lieh_extensions {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M]
    [LieAlgebra R M] [IsLieAbelian M] (E : LieAlgebra.Extension R M L) {s₁ s₂ : L →ₗ[R] E.L}
    (hs₁ : LeftInverse E.proj s₁) (hs₂ : LeftInverse E.proj s₂) :
    letI := E.ringModuleOf
    letI := E.lieModuleOf
    d₁₂ R L M (E.oneCochainOfTwoSplitting hs₁ hs₂) = E.twoCocycleOf hs₁ - E.twoCocycleOf hs₂ :=
  E.d₁₂_oneCochainOfTwoSplitting hs₁ hs₂

end Math3.A10
