/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.CategoryTheory.Localization.CalculusOfFractions
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 11: triangulated categories

This file states the chapter on triangulated categories. It covers:

* triangulated categories and the octahedral axiom;
* the composites in a distinguished triangle, the long exact sequences, the third object, and
  monomorphisms in a distinguished triangle;
* the homotopy category as a triangulated category;
* homological functors, and adjoints of triangulated functors;
* localizations and the calculus of fractions;
* triangulated subcategories and the calculus of fractions of a Verdier quotient.

Not stated here: compact objects and generators, the Grothendieck group, the universal property
and the kernel of the Verdier quotient, functorial cones, Brown representability, and homotopy
colimits. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe v u v' u'

open CategoryTheory Limits Pretriangulated

namespace Math3.A10

/-- **Triangulated category.** A triangulated category is an additive category $\mathcal{T}$
with a shift and a class of triangles, the distinguished triangles, such that four axioms hold:
TR1 (isomorphic triangles, the triangle of the identity, and a triangle on each morphism), TR2
(rotation), TR3 (morphisms of triangles) and TR4 (the octahedral axiom).

In Lean: Mathlib's `Pretriangulated C`, with the axioms TR1 to TR3, and `IsTriangulated C`,
which adds the octahedral axiom `Triangulated.Octahedron`. -/
@[book "def:tria-triangulated"]
abbrev IsTriangulatedBook (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] : Prop :=
  IsTriangulated C

/-- **Composites are zero.** In a distinguished triangle, $vu = 0$, $wv = 0$ and $u[1]w = 0$.

In Lean: Mathlib's `comp_distTriang_mor_zero₁₂`, `comp_distTriang_mor_zero₂₃` and
`comp_distTriang_mor_zero₃₁`. -/
@[book "prop:tria-composites"]
theorem tria_composites {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (T : Triangle C)
    (hT : T ∈ distTriang C) :
    T.mor₁ ≫ T.mor₂ = 0 ∧ T.mor₂ ≫ T.mor₃ = 0 ∧ T.mor₃ ≫ T.mor₁⟦(1 : ℤ)⟧' = 0 :=
  ⟨comp_distTriang_mor_zero₁₂ T hT, comp_distTriang_mor_zero₂₃ T hT,
    comp_distTriang_mor_zero₃₁ T hT⟩

/-- **Long exact sequences.** Let $(u, v, w)$ be a distinguished triangle and let $W$ be an
object of $\mathcal{T}$. The sequences of abelian groups
$\cdots \to \operatorname{Hom}(W, X[n]) \to \operatorname{Hom}(W, Y[n]) \to
\operatorname{Hom}(W, Z[n]) \to \operatorname{Hom}(W, X[n+1]) \to \cdots$ and
$\cdots \to \operatorname{Hom}(X[n+1], W) \to \operatorname{Hom}(Z[n], W) \to
\operatorname{Hom}(Y[n], W) \to \operatorname{Hom}(X[n], W) \to \cdots$ are exact.

In Lean: Mathlib's `Pretriangulated.Triangle.coyoneda_exact₂` and
`Pretriangulated.Triangle.yoneda_exact₂`, the exactness at $\operatorname{Hom}(W, Y)$ and at
$\operatorname{Hom}(Y, W)$.

Partial: The exactness at the other places, which follows by rotation of the triangle, is left
out. -/
@[book "prop:tria-long-exact"]
theorem tria_long_exact {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (T : Triangle C)
    (hT : T ∈ distTriang C) (W : C) :
    (∀ f : W ⟶ T.obj₂, f ≫ T.mor₂ = 0 → ∃ g : W ⟶ T.obj₁, f = g ≫ T.mor₁) ∧
      (∀ f : T.obj₂ ⟶ W, T.mor₁ ≫ f = 0 → ∃ g : T.obj₃ ⟶ W, f = T.mor₂ ≫ g) :=
  ⟨fun f hf => Triangle.coyoneda_exact₂ T hT f hf, fun f hf => Triangle.yoneda_exact₂ T hT f hf⟩

/-- **The third object.** Let $(a, b, c)$ be a morphism of distinguished triangles. If $a$ and
$b$ are isomorphisms, so is $c$. The third object of a distinguished triangle on $u$ is unique
up to isomorphism. In a distinguished triangle $u$ is an isomorphism exactly when $Z = 0$.

In Lean: Mathlib's `Pretriangulated.isIso₃_of_isIso₁₂` and
`Pretriangulated.Triangle.isZero₃_iff_isIso₁`.

Partial: The uniqueness of the third object is left out. -/
@[book "prop:tria-five"]
theorem tria_five {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {T T' : Triangle C}
    (φ : T ⟶ T') (hT : T ∈ distTriang C) (hT' : T' ∈ distTriang C) :
    (IsIso φ.hom₁ → IsIso φ.hom₂ → IsIso φ.hom₃) ∧ (IsZero T.obj₃ ↔ IsIso T.mor₁) :=
  ⟨fun h₁ h₂ => isIso₃_of_isIso₁₂ φ hT hT' h₁ h₂, T.isZero₃_iff_isIso₁ hT⟩

/-- **Every mono splits.** For a distinguished triangle $(u, v, w)$ these are equivalent: $u$ is
mono; $w = 0$; there is an $r\colon Y \to X$ with $ru = 1$; there is an $s\colon Z \to Y$ with
$vs = 1$.

In Lean: Mathlib's `Pretriangulated.Triangle.mor₃_eq_zero_iff_mono₁`. Partial: the two
conditions on retractions and sections are left out; Mathlib's
`exists_iso_binaryBiproduct_of_distTriang` gives the splitting when $w = 0$. -/
theorem tria_mono_splits {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (T : Triangle C)
    (hT : T ∈ distTriang C) : Mono T.mor₁ ↔ T.mor₃ = 0 :=
  (T.mor₃_eq_zero_iff_mono₁ hT).symm

/-- **The homotopy category.** With the shift of complexes and these distinguished triangles,
$\mathsf{K}(\mathcal{A})$ is a triangulated category. The same holds for
$\mathsf{K}^+(\mathcal{A})$, $\mathsf{K}^-(\mathcal{A})$ and $\mathsf{K}^b(\mathcal{A})$.

In Lean: Mathlib's instance `IsTriangulated (HomotopyCategory C (ComplexShape.up ℤ))`, with the
triangles of mapping cones.

Partial: The bounded homotopy categories are left out. -/
@[book "thm:tria-homotopy-category"]
theorem tria_homotopy_category (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] : IsTriangulated (HomotopyCategory C (ComplexShape.up ℤ)) :=
  inferInstance

/-- **Homological and triangulated functors.** An additive functor $H$ from $\mathcal{T}$ to an
abelian category is a homological functor if $H(X) \to H(Y) \to H(Z)$ is exact for each
distinguished triangle $X \to Y \to Z \to X[1]$. A triangulated functor is an additive functor
$F\colon \mathcal{T} \to \mathcal{T}'$ with a natural isomorphism
$\varphi_X\colon F(X[1]) \to F(X)[1]$, such that $(Fu, Fv, \varphi_X \circ Fw)$ is
distinguished for each distinguished triangle $(u, v, w)$.

In Lean: Mathlib's `Functor.IsHomological`. The triangulated functors are `Functor.CommShift` with
`Functor.IsTriangulated`.

Partial: The triangulated functors are left out of the definition. In Mathlib they are
`Functor.CommShift` with `Functor.IsTriangulated`. -/
@[book "def:tria-homological"]
abbrev IsHomologicalBook {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {A : Type u'} [Category.{v'} A] [Abelian A] (F : C ⥤ A) : Prop :=
  F.IsHomological

/-- **Adjoints are triangulated.** Let $F\colon \mathcal{S} \to \mathcal{T}$ be a triangulated
functor with a right adjoint $G$. Then $G$ is a triangulated functor, with natural isomorphisms
$\psi_T\colon G(T[1]) \to G(T)[1]$. The same holds for a left adjoint.

In Lean: Mathlib's `Adjunction.isTriangulated_rightAdjoint` and
`Adjunction.isTriangulated_leftAdjoint`.

Partial: The construction of the shift isomorphisms of $G$ and their compatibility with the
adjunction are left out. They are assumed as `Adjunction.CommShift`. -/
@[book "thm:tria-adjoint"]
theorem tria_adjoint {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) [F.CommShift ℤ] [G.CommShift ℤ] [adj.CommShift ℤ] [F.IsTriangulated] :
    G.IsTriangulated :=
  adj.isTriangulated_rightAdjoint

/-- **Localization of a category.** Let $S$ be a class of morphisms of a category
$\mathcal{C}$. A localization of a category $\mathcal{C}$ at $S$ is a functor
$Q\colon \mathcal{C} \to \mathcal{C}[S^{-1}]$ that sends each $s \in S$ to an isomorphism, and
that is universal.

In Lean: Mathlib's `Functor.IsLocalization`, with the construction `MorphismProperty.Q`. -/
@[book "def:tria-localization"]
abbrev IsLocalizationBook {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (L : C ⥤ D) (W : MorphismProperty C) : Prop :=
  L.IsLocalization W

/-- **Calculus of fractions.** The class $S$ admits a calculus of fractions if three
conditions hold. F1: $S$ contains the identities, and it is closed under composition. F2: for
$f\colon X \to Y$ and $s\colon Y' \to Y$ in $S$ there are $t\colon X' \to X$ in $S$ and
$f'\colon X' \to Y'$ with $sf' = ft$. F3: if $sf = sg$ with $s \in S$, then $ft = gt$ for some
$t \in S$.

In Lean: Mathlib's `MorphismProperty.HasRightCalculusOfFractions`, which extends
`MorphismProperty.IsMultiplicative`. The dual conditions are
`MorphismProperty.HasLeftCalculusOfFractions`. -/
@[book "def:tria-calculus"]
abbrev HasCalculusOfFractionsBook {C : Type u} [Category.{v} C] (W : MorphismProperty C) :
    Prop :=
  W.HasRightCalculusOfFractions

/-- **Morphisms are roofs.** Let $S$ admit a calculus of fractions in $\mathcal{C}$. The
equivalence classes of roofs are the morphisms of a category $\mathcal{C}[S^{-1}]$ with the
objects of $\mathcal{C}$. The functor $Q(f) = (1, f)$ is a localization of $\mathcal{C}$ at
$S$, and $(s, f) = Q(f)Q(s)^{-1}$. $Q(f) = Q(g)$ exactly when $ft = gt$ for some $t \in S$. If
$\mathcal{C}$ is additive, then so are $\mathcal{C}[S^{-1}]$ and $Q$.

In Lean: Mathlib's `Localization.exists_rightFraction`, that each morphism of a localization is a
roof, and `MorphismProperty.map_eq_iff_precomp`.

Partial: The construction of the category of roofs and the additive structure are left out. -/
@[book "thm:tria-fractions"]
theorem tria_fractions {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] [W.HasRightCalculusOfFractions]
    {X Y : C} :
    (∀ f : L.obj X ⟶ L.obj Y,
        ∃ φ : W.RightFraction X Y, f = φ.map L (Localization.inverts L W)) ∧
      ∀ f₁ f₂ : X ⟶ Y, L.map f₁ = L.map f₂ ↔ ∃ (X' : C) (s : X' ⟶ X) (_ : W s), s ≫ f₁ = s ≫ f₂ :=
  ⟨fun f => Localization.exists_rightFraction L W f,
    fun f₁ f₂ => MorphismProperty.map_eq_iff_precomp L W f₁ f₂⟩

/-- **Triangulated and thick subcategories.** A triangulated subcategory $\mathcal{N}$ of a
triangulated category $\mathcal{T}$ is a full subcategory that contains $0$ and is closed under
isomorphisms and under the shifts $[1]$ and $[-1]$. If it contains the first two objects of a
distinguished triangle, it also contains the third one. It is a thick subcategory if it also
contains $X$ and $Y$ whenever it contains $X \oplus Y$.

In Lean: Mathlib's `ObjectProperty.IsTriangulated`.

Partial: Thick subcategories are left out. Mathlib does not ask for the closure under
isomorphisms, which is `ObjectProperty.IsClosedUnderIsomorphisms`. -/
@[book "def:tria-thick"]
abbrev IsTriangulatedSubcategoryBook {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (P : ObjectProperty C) : Prop :=
  P.IsTriangulated

/-- **Verdier quotient.** Let $\mathcal{N}$ be a triangulated subcategory of $\mathcal{T}$.
Then $S_{\mathcal{N}}$ admits a calculus of fractions. The quotient
$\mathcal{T}/\mathcal{N} = \mathcal{T}[S_{\mathcal{N}}^{-1}]$ is a triangulated category, $Q$
is a triangulated functor, and $Q$ is universal among triangulated functors that kill
$\mathcal{N}$.

In Lean: Mathlib's `ObjectProperty.trW` for the class $S_{\mathcal{N}}$, with its instances of
`HasLeftCalculusOfFractions` and `HasRightCalculusOfFractions`. Partial: only the first part is
stated. -/
theorem tria_verdier_quotient {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    (P : ObjectProperty C) [P.IsTriangulated] :
    P.trW.HasLeftCalculusOfFractions ∧ P.trW.HasRightCalculusOfFractions :=
  ⟨inferInstance, inferInstance⟩

end Math3.A10
