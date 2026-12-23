/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Geometry.RingedSpace.Basic
import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Math3.Core

/-!
# G13 Schemes, Chapter 1: sheaves and locally ringed spaces

This file states the chapter on sheaves, ringed spaces and locally ringed spaces. It covers:

* ringed spaces and locally ringed spaces;
* local homomorphisms of local rings and the three forms of the condition;
* the open set where a function is invertible.

Not stated here: sheaves on a basis, finite covers, the gluing of morphisms of sheaves and of
sheaves, the support of a section, images and exact sequences, spaces with functions, the zeros
of a morphism, the gluing of morphisms and of locally ringed spaces, and the idempotents. The
handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u

open CategoryTheory TopologicalSpace Opposite IsLocalRing

namespace Math3.G13

/-- **Ringed space.** A **ringed space** is a pair $(X, \mathcal{O}_X)$ of a topological space
$X$ and a sheaf of rings $\mathcal{O}_X$ on $X$. A morphism of ringed spaces is a pair
$(f, f^\flat)$ of a continuous map $f : X \to Y$ and a morphism of sheaves of rings
$f^\flat : \mathcal{O}_Y \to f_\ast\mathcal{O}_X$.

In Lean: Mathlib's `AlgebraicGeometry.RingedSpace`, the sheafed spaces with values in
commutative rings. Its morphisms are the pairs of the book. -/
@[book "def:lrs-ringed"]
abbrev RingedSpaceBook : Type (u + 1) :=
  AlgebraicGeometry.RingedSpace.{u}

/-- **Local homomorphism.** Let $A$ and $B$ be local rings with the maximal ideals
$\mathfrak{m}_A$ and $\mathfrak{m}_B$. A ring homomorphism $\varphi : A \to B$ is a **local
homomorphism of local rings** if $\varphi(\mathfrak{m}_A) \subseteq \mathfrak{m}_B$.

In Lean: the image of the maximal ideal is read as the ideal `Ideal.map φ` that it generates,
which lies in $\mathfrak{m}_B$ exactly when the image does. -/
@[book "def:lrs-local-hom"]
def IsLocalHomBook {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    (φ : A →+* B) : Prop :=
  (maximalIdeal A).map φ ≤ maximalIdeal B

/-- **Three forms of the condition.** For a homomorphism $\varphi : A \to B$ of local rings the
following are equivalent: (1) $\varphi$ is local; (2) $\varphi^{-1}(\mathfrak{m}_B) =
\mathfrak{m}_A$; (3) if $\varphi(a)$ is a unit of $B$, then $a$ is a unit of $A$. In this case
$\varphi$ induces a homomorphism of fields $A/\mathfrak{m}_A \to B/\mathfrak{m}_B$.

In Lean: condition (3) is Mathlib's class `IsLocalHom φ`. The induced homomorphism is
`IsLocalRing.ResidueField.map φ`, and it sends the class of $a$ to the class of $\varphi(a)$. -/
@[book "lem:lrs-local-hom"]
theorem lrs_local_hom {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    (φ : A →+* B) :
    (IsLocalHomBook φ ↔ (maximalIdeal B).comap φ = maximalIdeal A) ∧
      (IsLocalHomBook φ ↔ IsLocalHom φ) ∧
      (IsLocalHomBook φ → ∃ ψ : ResidueField A →+* ResidueField B,
        ∀ a, ψ (residue A a) = residue B (φ a)) := by
  have h := local_hom_tfae φ
  unfold IsLocalHomBook
  refine ⟨h.out 3 5, h.out 3 1, fun hφ => ?_⟩
  have : IsLocalHom φ := (h.out 3 1).mp hφ
  exact ⟨ResidueField.map φ, ResidueField.map_residue φ⟩

/-- **Locally ringed space.** A **locally ringed space** is a ringed space
$(X, \mathcal{O}_X)$ such that the stalk $\mathcal{O}_{X,x}$ is a local ring for each $x \in X$.
A morphism of locally ringed spaces is a morphism of ringed spaces such that
$f^\flat_x : \mathcal{O}_{Y,f(x)} \to \mathcal{O}_{X,x}$ is a local homomorphism for each
$x \in X$.

In Lean: Mathlib's `AlgebraicGeometry.LocallyRingedSpace`. Its morphisms have stalk maps with
the class `IsLocalHom`. -/
@[book "def:lrs-locally-ringed"]
abbrev LocallyRingedSpaceBook : Type (u + 1) :=
  AlgebraicGeometry.LocallyRingedSpace.{u}

/-- **The set where a function is invertible.** Let $X$ be a locally ringed space and
$f \in \Gamma(X, \mathcal{O}_X)$, and put $X_f = \{ x \in X : f(x) \ne 0 \}$. (1) $x \in X_f$
exactly when the germ $f_x$ is a unit of $\mathcal{O}_{X,x}$. (2) $X_f$ is open, and $f|_{X_f}$
is a unit of $\mathcal{O}_X(X_f)$. (3) $X_{fg} = X_f \cap X_g$. (4) For a morphism
$\varphi : Y \to X$ of locally ringed spaces, $\varphi^{-1}(X_f) = Y_{\varphi^\flat(f)}$.

In Lean: Mathlib's open set `X.basicOpen f` of a section `f` over an open set `U`, for a ringed
space `X`. It is defined by part (1).

Partial: The converse in part (2) and part (4) are left out. -/
@[book "prop:lrs-invertible"]
theorem lrs_invertible (X : AlgebraicGeometry.RingedSpace.{u}) {U : Opens X}
    (f g : X.presheaf.obj (op U)) :
    (∀ (x : X) (hx : x ∈ U), x ∈ X.basicOpen f ↔ IsUnit (X.presheaf.germ U x hx f)) ∧
      IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) ∧
      X.basicOpen (f * g) = X.basicOpen f ⊓ X.basicOpen g :=
  ⟨fun x hx => X.mem_basicOpen f x hx, X.isUnit_res_basicOpen f, X.basicOpen_mul f g⟩

end Math3.G13
