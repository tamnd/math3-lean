/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.RingTheory.Grassmannian
import Mathlib.RingTheory.RootsOfUnity.Basic
import Math3.Core

/-!
# G13 Schemes, Chapter 12: the functor of points

This file states the chapter on the functor of points. It covers:

* the functor of points of a scheme over a base;
* Zariski sheaves, and that the functor of points of a scheme is one;
* the representability of a Zariski sheaf with a cover by representable open subfunctors;
* the Grassmannian functor on rings;
* the tangent space of a functor;
* group schemes and the roots of unity;
* fine moduli spaces.

Not stated here: points with values in rings, the bijectivity of a map of sheaves that is
bijective on affine schemes, open subfunctors and the test by fields, representability over
the pieces of the base, the Grassmannian scheme with its charts and the Plücker embedding,
projective bundles, the tangent spaces of a scheme and of the Grassmannian, the points on a
line, the Hilbert functor, and the functor of line bundles. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u v

open CategoryTheory AlgebraicGeometry

namespace Math3.G13

/-- **Functor of points.** The **functor of points** of an $S$-scheme $X$ is the contravariant
functor $h_X$ from $S$-schemes to sets with $h_X(T) = X(T) = \operatorname{Hom}_S(T, X)$. It
sends an $S$-morphism $g : T' \to T$ to the map $X(T) \to X(T')$, $s \mapsto s \circ g$.

In Lean: the Yoneda functor `yoneda.obj X` on the category `Over S` of $S$-schemes. -/
@[book "def:fop-points"]
abbrev PointsBook {S : Scheme.{u}} (X : Over S) : (Over S)ᵒᵖ ⥤ Type u :=
  yoneda.obj X

/-- **Zariski sheaf.** The functor $F$ is a **Zariski sheaf** if the following holds for each
$S$-scheme $T$ and each open cover $T = \bigcup_i T_i$. For every family $\xi_i \in F(T_i)$
with $\xi_i|_{T_i \cap T_j} = \xi_j|_{T_i \cap T_j}$ for all $i, j$ there is exactly one
$\xi \in F(T)$ with $\xi|_{T_i} = \xi_i$ for all $i$. A covariant functor $G$ on $k$-algebras
is a *Zariski sheaf* if the following holds for all $a_1, \dots, a_r$ that generate the unit
ideal of a $k$-algebra $A$. The map $G(A) \to \prod_i G(A_{a_i})$ is injective. Its image is
the set of the families with $\xi_i = \xi_j$ in $G(A_{a_ia_j})$ for all $i, j$.

In Lean: Mathlib's `Presieve.IsSheaf` for the big Zariski topology `Scheme.zariskiTopology`.

Partial: The form on $k$-algebras is left out, and so are functors on $S$-schemes for a base
other than $S = \operatorname{Spec} {Z}$. -/
@[book "def:fop-sheaf"]
abbrev IsZariskiSheafBook (F : Scheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  Presieve.IsSheaf Scheme.zariskiTopology F

/-- **Points glue.** (1) For an $S$-scheme $X$ the functor $h_X$ is a Zariski sheaf. If
$S = \operatorname{Spec} k$, then $A \mapsto X(A)$ is a Zariski sheaf on $k$-algebras. (2) Let
$u : F \to G$ be a natural transformation of Zariski sheaves on $S$-schemes. If $u$ is
bijective on $T$ for all affine schemes $T$, then it is bijective for all $T$.

In Lean: Mathlib's instance that `Scheme.zariskiTopology` is subcanonical, with
`GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable`.

Partial: Part (2) and the second sentence of (1) are left out. The statement is for
$S = \operatorname{Spec} {Z}$. -/
@[book "prop:fop-sheaf"]
theorem fop_sheaf (X : Scheme.{u}) :
    Presieve.IsSheaf Scheme.zariskiTopology (yoneda.obj X) :=
  GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

/-- **Functors with a cover by schemes.** Let $F$ be a Zariski sheaf on $S$-schemes, and let
$F_i$ ($i \in I$) be open subfunctors that cover $F$. If each $F_i$ is represented by an
$S$-scheme $X_i$, then $F$ is represented by an $S$-scheme $X$. The $X_i$ are open subschemes
of $X$ that cover $X$, and $X_i \cap X_j$ represents the subfunctor $F_i \cap F_j$.

In Lean: Mathlib's `Scheme.LocalRepresentability.isRepresentable`. There the open subfunctors are
maps `yoneda.obj (X i) ⟶ F` that are open immersions after each base change to a scheme, and the
cover is the local surjectivity of their sum.

Partial: The last sentence, on the cover of $X$ by the $X_i$, is left out. The statement is for
$S = \operatorname{Spec} {Z}$. -/
@[book "thm:fop-representable"]
theorem fop_representable (F : Sheaf Scheme.zariskiTopology.{u} (Type u)) {ι : Type u}
    {X : ι → Scheme.{u}} (f : (i : ι) → yoneda.obj (X i) ⟶ F.1)
    (hf : ∀ i, IsOpenImmersion.presheaf (f i))
    [Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc f)] :
    F.1.IsRepresentable :=
  Scheme.LocalRepresentability.isRepresentable hf

/-- **Grassmannian functor.** Let $0 \le r \le n$. A submodule
$\mathcal{W} \subseteq \mathcal{O}_T^n$ is *locally a direct summand of rank* $r$ if $T$ has an
open cover by sets $V$ such that $\mathcal{W}|_V$ is free of rank $r$ and
$\mathcal{O}_V^n = \mathcal{W}|_V \oplus \mathcal{W}'$ with a free submodule $\mathcal{W}'$.
Let $\operatorname{Gr}(r, n)(T)$ be the set of these submodules. A morphism $g : T' \to T$
sends $\mathcal{W}$ to $g^\ast\mathcal{W}$. The **Grassmannian scheme** $\operatorname{Gr}(r,
n)$ is the scheme that represents this functor.

In Lean: Mathlib's `Module.Grassmannian.functor` for `ℤ` and the module `Fin n → ℤ`. It sends a ring
`A` to the submodules of `Aⁿ` whose quotient is finite, projective and of rank `n - r` at each
prime, which are the submodules that are locally direct summands of rank `r`.

Partial: The values on schemes that are not affine and the Grassmannian scheme are left out. -/
@[book "def:fop-grassmannian"]
abbrev GrassmannianBook (r n : ℕ) : CommAlgCat.{u} ℤ ⥤ Type u :=
  Module.Grassmannian.functor (R := ℤ) (M := Fin n → ℤ) (n - r)

/-- **Tangent space of a functor.** Let $x \in F(k)$. The **tangent space of a functor** $F$ at
$x$ is the set $T_xF = \{ v \in F(k[\varepsilon]) : v \mapsto x \text{ under } \varepsilon
\mapsto 0 \}$.

In Lean: a subtype of `F.obj` of the dual numbers `DualNumber k`, with the map
`TrivSqZeroExt.fstHom` that sends $\varepsilon$ to $0$.

Partial: Functors that are given only on $k$-algebras are left out. The definition is for a
functor on all rings. -/
@[book "def:fop-tangent"]
abbrev TangentBook {k : CommRingCat.{u}} (F : CommRingCat.{u} ⥤ Type v) (x : F.obj k) :
    Type v :=
  {w : F.obj (CommRingCat.of (DualNumber k)) //
    F.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) w = x}

/-- **Group scheme.** A **group scheme** over $S$ is an $S$-scheme $G$ with a group structure on
$G(T)$ for each $S$-scheme $T$ such that the maps $G(T) \to G(T')$ are homomorphisms. A
*homomorphism of group schemes* $G \to H$ is an $S$-morphism such that all maps
$G(T) \to H(T)$ are homomorphisms of groups.

In Lean: Mathlib's category `Grp (Over S)` of group objects in the category of $S$-schemes,
with the fibre product over $S$ as the product. By the Yoneda lemma a group object is the same
as a group structure on each $G(T)$ that is natural in $T$. -/
@[book "def:fop-group-scheme"]
abbrev GroupSchemeBook (S : Scheme.{u}) : Type (u + 1) :=
  Grp (Over S)

/-- **Roots of unity.** Let $n \ge 1$. The **scheme of n-th roots of unity** $\mu_n$ over $S$
is the kernel of $\mathbb{G}_m \to \mathbb{G}_m$, $a \mapsto a^n$. So
$\mu_n(A) = \{ a \in A : a^n = 1 \}$, and $\mu_n = \operatorname{Spec} k[x]/(x^n - 1)$ for
$S = \operatorname{Spec} k$.

In Lean: Mathlib's subgroup `rootsOfUnity n A` of the units of `A`. Partial: only the group
$\mu_n(A)$ of points with values in a ring, not the scheme. -/
abbrev MuBook (n : ℕ) (A : Type u) [CommRing A] : Subgroup Aˣ :=
  rootsOfUnity n A

/-- **Fine moduli space.** Let $F$ be a functor that sends a scheme $T$ to the set of the
isomorphism classes of families over $T$ of some kind of objects. A scheme $M$ with an
isomorphism $h_M \cong F$ is a **fine moduli space** for these objects. The family over $M$
that belongs to $\operatorname{id}_M$ is the *universal family*.

In Lean: Mathlib's structure `F.RepresentableBy M`, a natural bijection between the morphisms
`T ⟶ M` and `F.obj T`. The universal family is the image of `𝟙 M`. -/
@[book "def:fop-moduli"]
abbrev FineModuliBook (F : Scheme.{u}ᵒᵖ ⥤ Type u) (M : Scheme.{u}) : Type (u + 1) :=
  F.RepresentableBy M

end Math3.G13
