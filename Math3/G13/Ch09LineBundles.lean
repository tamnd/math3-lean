/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Math3.Core

/-!
# G13 Schemes, Chapter 9: line bundles and divisors

This file states the chapter on invertible sheaves, Weil divisors and Cartier divisors. It
covers:

* the class group of a domain and its Picard group;
* Weil divisors as cycles of codimension one;
* locally factorial schemes.

Not stated here: invertible sheaves and the Picard group of a scheme, invertible means locally
free of rank one, line bundles from units, the associated primes of a principal ideal, the
intersection of the localizations at primes of height one, functions and sections, zeros and
poles, the class group of a scheme, of an open set and of projective space, the plane without a
curve, Cartier divisors and their sheaves, effective Cartier divisors, zeros of sections, Weil
and Cartier divisors on a locally factorial scheme, line bundles on projective space, the
quadric cone, morphisms to projective space and its automorphisms, linear systems, ample and
very ample sheaves, the universal property of the blow-up, and the class group from generators
and relations. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Math3.G13

/-- **Fractional ideals and the Picard group.** Let $A$ be a domain with the field of fractions
$K$. The rule $I \mapsto \widetilde{I}$ gives an isomorphism from the group of invertible
fractional ideals modulo the principal ones onto $\operatorname{Pic}(\operatorname{Spec} A)$.
For a Dedekind domain $A$ it is an isomorphism
$\operatorname{Cl}(A) \cong \operatorname{Pic}(\operatorname{Spec} A)$.

In Lean: Mathlib's `ClassGroup.equivPic`, an isomorphism from `ClassGroup A`, the invertible
fractional ideals modulo the principal ones, onto `CommRing.Pic A`.

Partial: The step from invertible modules to invertible sheaves on `Spec A` by `M ↦ M^~` is left
out. Mathlib's `CommRing.Pic A` is the group of the invertible `A`-modules. -/
@[book "prop:lbd-dedekind"]
theorem lbd_dedekind (A : Type u) [CommRing A] [IsDomain A] :
    Nonempty (ClassGroup A ≃* CommRing.Pic A) :=
  ⟨ClassGroup.equivPic A⟩

/-- **Prime divisor, Weil divisor.** A **prime divisor on a scheme** $X$ is a closed integral
subscheme $Y$ of codimension $1$. A **Weil divisor** on $X$ is an element $D = \sum_Y n_Y Y$ of
the free abelian group $\operatorname{Div}(X)$ on the prime divisors: $n_Y \in \mathbb{Z}$, and
only finitely many $n_Y$ are not $0$. The divisor $D$ is *effective* if all $n_Y \geq 0$.

In Lean: Mathlib's subgroup `AlgebraicCycle.weilDivisors X ℤ` of the cycles with integer
coefficients that live on the points of codimension one, the generic points of the prime divisors.

Partial: The effective divisors are left out. Mathlib asks for a locally finite support, which is
the same as a finite one on a quasi-compact scheme. -/
@[book "def:lbd-weil"]
noncomputable abbrev weilDivisorsBook (X : Scheme.{u}) : AddSubgroup (AlgebraicCycle X ℤ) :=
  AlgebraicCycle.weilDivisors X ℤ

/-- **Locally factorial.** A **locally factorial scheme** is a scheme whose local rings
$\mathcal{O}_{X, x}$ are all unique factorization domains.

In Lean: each stalk is a domain and a `UniqueFactorizationMonoid`. -/
@[book "def:lbd-factorial"]
def IsLocallyFactorialBook (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ UniqueFactorizationMonoid (X.presheaf.stalk x)

end Math3.G13
