/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 12: derived categories

This file states the chapter on derived categories. It covers:

* the derived category, the morphisms as roofs, and homotopic morphisms;
* the triangulated structure and the triangle of a short exact sequence;
* morphisms out of K-projective and into K-injective complexes, and bounded below complexes of
  injective objects;
* the abelian category in degree $0$, and Ext as morphisms of the derived category;
* K-injective and K-projective complexes, and t-structures.

Not stated here: direct sums in the derived category of modules, small resolutions over a
Noetherian ring, the closure properties of K-projective complexes, resolutions without bounds,
sheaves and Grothendieck categories, hereditary rings and their complexes, the class of a
complex with two cohomology groups, the heart of a t-structure, the tilted t-structure, perfect
complexes, cells, direct summands, compact objects, and rings of finite global dimension. The
handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe w w' v u

open CategoryTheory Limits Pretriangulated

namespace Math3.A10

/-- **Homotopy is forced.** If $F$ sends every quasi-isomorphism to an isomorphism, then
$F(f) = F(g)$ for homotopic morphisms $f, g\colon A \to B$.

In Lean: Mathlib's `DerivedCategory.Q_map_eq_of_homotopy`, for the functor $Q$ to the derived
category.

Partial: The step from $Q$ to a general functor $F$, which factors through $Q$ by the universal
property of the localization, is left out. -/
theorem dcat_homotopy {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {K L : CochainComplex C ℤ} {f g : K ⟶ L} (h : Homotopy f g) :
    DerivedCategory.Q.map f = DerivedCategory.Q.map g :=
  DerivedCategory.Q_map_eq_of_homotopy _ h

/-- **Derived category.** The derived category of $\mathcal{A}$ is the Verdier quotient
$\mathsf{D}(\mathcal{A}) = \mathsf{K}(\mathcal{A})/\mathcal{N}$, with
$Q\colon \mathsf{K}(\mathcal{A}) \to \mathsf{D}(\mathcal{A})$. The full subcategories
$\mathsf{D}^+(\mathcal{A})$, $\mathsf{D}^-(\mathcal{A})$ and $\mathsf{D}^b(\mathcal{A})$
consist of the complexes whose cohomology is bounded below, bounded above, and bounded.

In Lean: Mathlib's `DerivedCategory C`, the localization of the cochain complexes at the
quasi-isomorphisms, with `DerivedCategory.Q` from complexes and `DerivedCategory.Qh` from the
homotopy category, which is a localization at the class `trW` of the acyclic complexes.

Partial: The bounded derived categories are left out. -/
@[book "def:dcat-derived-category"]
abbrev DerivedCategoryBook (C : Type u) [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w} C] : Type (max u v) :=
  DerivedCategory C

/-- **Morphisms of the derived category.** Every morphism $A \to B$ in $\mathsf{D}(\mathcal{A})$
is a left roof $A \leftarrow W \to B$, and it is also a right roof $A \to W' \leftarrow B$, with
quasi-isomorphisms as the arrows that point back.

In Lean: Mathlib's `DerivedCategory.right_fac` and `DerivedCategory.left_fac`.

Partial: The second part, on the morphisms that $Q$ sends to $0$, is left out. -/
@[book "prop:dcat-roofs"]
theorem dcat_roofs {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {X Y : CochainComplex C ℤ} (f : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) :
    (∃ (X' : CochainComplex C ℤ) (s : X' ⟶ X) (_ : IsIso (DerivedCategory.Q.map s))
        (g : X' ⟶ Y), f = inv (DerivedCategory.Q.map s) ≫ DerivedCategory.Q.map g) ∧
      ∃ (Y' : CochainComplex C ℤ) (g : X ⟶ Y') (s : Y ⟶ Y')
        (_ : IsIso (DerivedCategory.Q.map s)),
        f = DerivedCategory.Q.map g ≫ inv (DerivedCategory.Q.map s) :=
  ⟨DerivedCategory.right_fac f, DerivedCategory.left_fac f⟩

/-- **The derived category is triangulated.** $\mathsf{D}(\mathcal{A})$ is a triangulated
category, and $Q$ is a triangulated functor. Let $0 \to A \to B \to C \to 0$ be a short exact
sequence of complexes. Then $A \to B \to C \to A[1]$, with $h = Q(\pi)Q(\varphi)^{-1}$, is a
distinguished triangle of $\mathsf{D}(\mathcal{A})$, natural in the sequence. On cohomology
$H^i(h) = -\delta$.

In Lean: Mathlib's instances `IsTriangulated (DerivedCategory C)` and
`DerivedCategory.Qh.IsTriangulated`, and `DerivedCategory.triangleOfSES_distinguished` for the
triangle `DerivedCategory.triangleOfSES` of a short exact sequence. Its third map is defined in
Mathlib as $Q(\pi)Q(\varphi)^{-1}$, written from left to right.

Partial: The naturality in the sequence and the formula $H^i(h) = -\delta$ are left out. -/
@[book "thm:dcat-triangulated"]
theorem dcat_triangulated {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] :
    IsTriangulated (DerivedCategory C) ∧ (DerivedCategory.Qh (C := C)).IsTriangulated ∧
      ∀ {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact),
        DerivedCategory.triangleOfSES hS ∈ distTriang (DerivedCategory C) :=
  ⟨inferInstance, inferInstance, fun hS => DerivedCategory.triangleOfSES_distinguished hS⟩

/-- **When no roof is needed.** Let $P$ be a complex with
$\operatorname{Hom}_{\mathsf{K}(\mathcal{A})}(P, N) = 0$ for every acyclic $N$. Then for every
complex $X$ the map $Q\colon \operatorname{Hom}_{\mathsf{K}(\mathcal{A})}(P, X) \to
\operatorname{Hom}_{\mathsf{D}(\mathcal{A})}(P, X)$ is bijective. In the same way, if
$\operatorname{Hom}_{\mathsf{K}(\mathcal{A})}(N, I) = 0$ for every acyclic $N$, then
$\operatorname{Hom}_{\mathsf{K}(\mathcal{A})}(X, I) \to
\operatorname{Hom}_{\mathsf{D}(\mathcal{A})}(X, I)$ is bijective.

In Lean: Mathlib's `CochainComplex.IsKProjective.Qh_map_bijective` and
`CochainComplex.IsKInjective.Qh_map_bijective`. The conditions on $P$ and $I$ are
`CochainComplex.IsKProjective` and `CochainComplex.IsKInjective`. -/
@[book "prop:dcat-hom"]
theorem dcat_hom {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (P I : CochainComplex C ℤ) [P.IsKProjective] [I.IsKInjective]
    (X : HomotopyCategory C (ComplexShape.up ℤ)) :
    Function.Bijective (DerivedCategory.Qh.map :
      ((HomotopyCategory.quotient _ _).obj P ⟶ X) → _) ∧
    Function.Bijective (DerivedCategory.Qh.map :
      (X ⟶ (HomotopyCategory.quotient _ _).obj I) → _) :=
  ⟨CochainComplex.IsKProjective.Qh_map_bijective P X,
    CochainComplex.IsKInjective.Qh_map_bijective X I⟩

/-- **The abelian category in degree 0.** The functor $\mathcal{A} \to \mathsf{D}(\mathcal{A})$
that puts an object in degree $0$ is fully faithful. A complex $X$ is isomorphic to an object of
its image exactly when $H^i(X) = 0$ for all $i \neq 0$, and then $X \cong H^0(X)$.

In Lean: Mathlib's instances that `DerivedCategory.singleFunctor C 0` is full and faithful.

Partial: The description of the image is left out. -/
@[book "thm:dcat-embedding"]
theorem dcat_embedding (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] :
    (DerivedCategory.singleFunctor C 0).Full ∧ (DerivedCategory.singleFunctor C 0).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- **Ext is a group of morphisms.** Let $\mathcal{A}$ have enough injectives or enough
projectives, and let $A$ and $B$ be objects. For all $n$ there is an isomorphism, natural in $A$
and $B$, $\operatorname{Ext}^n(A, B) \cong \operatorname{Hom}_{\mathsf{D}(\mathcal{A})}(A, B[n])$.

In Lean: Mathlib's `CategoryTheory.Abelian.Ext.homEquiv`. Mathlib defines `Abelian.Ext` by morphisms
in a localization, so the bijection holds without enough injectives or projectives.

Partial: The formulas by resolutions, the Yoneda product and the class of an extension are left
out. -/
@[book "thm:dcat-ext"]
theorem dcat_ext {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    [HasDerivedCategory.{w'} C] (A B : C) (n : ℕ) :
    Nonempty (Abelian.Ext.{w} A B n ≃ ShiftedHom ((DerivedCategory.singleFunctor C 0).obj A)
      ((DerivedCategory.singleFunctor C 0).obj B) (n : ℤ)) :=
  ⟨Abelian.Ext.homEquiv⟩

/-- **Complexes of injective objects.** Let $\mathcal{A}$ have enough injectives. For every
complex $X$ and every bounded below complex $I$ of injective objects the map
$\operatorname{Hom}_{\mathsf{K}(\mathcal{A})}(X, I) \to
\operatorname{Hom}_{\mathsf{D}(\mathcal{A})}(X, I)$ is bijective.

In Lean: Mathlib's `CochainComplex.isKInjective_of_injective` with
`CochainComplex.IsKInjective.Qh_map_bijective`.

Partial: The equivalence of $\mathsf{K}^+(\operatorname{Inj}\mathcal{A})$ with
$\mathsf{D}^+(\mathcal{A})$ is left out. -/
@[book "thm:dcat-injectives"]
theorem dcat_injectives {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (X : HomotopyCategory C (ComplexShape.up ℤ)) (I : CochainComplex C ℤ) (d : ℤ)
    [I.IsStrictlyGE d] [∀ n : ℤ, Injective (I.X n)] :
    Function.Bijective (DerivedCategory.Qh.map :
      (X ⟶ (HomotopyCategory.quotient _ _).obj I) → _) :=
  haveI := I.isKInjective_of_injective d
  CochainComplex.IsKInjective.Qh_map_bijective X I

/-- **K-injective and K-projective.** A complex $I$ is a K-injective complex if
$\operatorname{Hom}^\bullet(N, I)$ is acyclic for every acyclic complex $N$. A complex $P$ is a
K-projective complex if $\operatorname{Hom}^\bullet(P, N)$ is acyclic for every acyclic $N$.

In Lean: Mathlib's `CochainComplex.IsKInjective` and `CochainComplex.IsKProjective`. Mathlib
asks that each morphism from an acyclic complex to $I$ is homotopic to $0$; since the shifts of
an acyclic complex are acyclic, this is the condition of the book. -/
@[book "def:dcat-k-injective"]
abbrev IsKInjectiveBook {C : Type u} [Category.{v} C] [Abelian C] (I : CochainComplex C ℤ) :
    Prop :=
  I.IsKInjective

/-- **t-structure.** A t-structure on a triangulated category $\mathcal{T}$ is a pair of full
subcategories $\mathcal{T}^{\le 0}$ and $\mathcal{T}^{\ge 1}$, closed under isomorphisms, with
$\operatorname{Hom}(X, Y) = 0$ for $X$ in $\mathcal{T}^{\le 0}$ and $Y$ in $\mathcal{T}^{\ge 1}$,
with $\mathcal{T}^{\le 0}[1] \subseteq \mathcal{T}^{\le 0}$ and
$\mathcal{T}^{\ge 1}[-1] \subseteq \mathcal{T}^{\ge 1}$, and such that each object is in a
distinguished triangle $A \to X \to B \to A[1]$ with $A$ in $\mathcal{T}^{\le 0}$ and $B$ in
$\mathcal{T}^{\ge 1}$. The heart of a t-structure is $\mathcal{T}^{\le 0} \cap \mathcal{T}^{\ge 0}$.

In Lean: Mathlib's `CategoryTheory.Triangulated.TStructure`, with the subcategories `t.le n`
and `t.ge n` for all $n$, and `TStructure.heart`. Mathlib's `DerivedCategory.TStructure.t` is
the standard t-structure on the derived category. -/
@[book "def:dcat-t-structure"]
abbrev TStructureBook (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] :=
  Triangulated.TStructure C

end Math3.A10
