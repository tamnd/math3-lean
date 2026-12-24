/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Abelian.Refinements
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 1: chain complexes and homology

This file states the chapter on complexes, their cohomology and homotopies. It covers:

* cochain complexes, their cohomology and the abelian category of complexes;
* epimorphisms and exactness by covers, the five lemma and the snake lemma;
* homotopies, their action on cohomology and on composites, the homotopy category and additive
  functors;
* quasi-isomorphisms and the shift;
* the Hom complex and the total complex of a double complex.

Not stated here: the Euler characteristic, descent along a cover, the three by three lemma, an
acyclic complex that is not contractible, exact functors on complexes, truncations, the
cohomology of the Hom complex, the tensor product of complexes and its adjunction, the signs of
shifts, and the lemmas on acyclic rows. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe v u

open CategoryTheory Limits

namespace Math3.A10

variable {V : Type u} [Category.{v} V]

/-- **Complex and morphism of complexes.** Let $\mathcal{A}$ be an additive category. A
*cochain complex* $C$ in $\mathcal{A}$ is a family of objects $C^i$ and morphisms
$d^i\colon C^i \to C^{i+1}$, for all $i \in \mathbb{Z}$, such that $d^{i+1} d^i = 0$ for every
$i$. A *morphism of complexes* $f\colon A \to B$ is a family of morphisms $f^i$ with
$f^{i+1} d_A^i = d_B^i f^i$. The complexes and their morphisms form a category
$\mathsf{Ch}(\mathcal{A})$.

In Lean: Mathlib's `CochainComplex V ℤ`, the complexes of the shape `ComplexShape.up ℤ`, with
its category of morphisms. -/
@[book "def:chcx-complex"]
abbrev ComplexBook (V : Type u) [Category.{v} V] [Preadditive V] : Type (max u v) :=
  CochainComplex V ℤ

/-- **Cohomology of a complex.** Let $C$ be a complex in an abelian category. The cocycles and
coboundaries of degree $i$ are $Z^i(C) = \ker d^i$ and $B^i(C) = \operatorname{im} d^{i-1}$.
The cohomology is $H^i(C) = Z^i(C)/B^i(C)$. The complex $C$ is *acyclic* when $H^i(C) = 0$ for
every $i$.

In Lean: Mathlib's `HomologicalComplex.homology`, and `HomologicalComplex.Acyclic` for the
acyclic complexes. -/
@[book "def:chcx-cohomology"]
noncomputable abbrev CohomologyBook [Abelian V] (C : CochainComplex V ℤ) (i : ℤ) : V :=
  C.homology i

/-- **Complexes form an abelian category.** Let $\mathcal{A}$ be abelian. Then
$\mathsf{Ch}(\mathcal{A})$ is abelian. Kernels, cokernels and biproducts are taken in each
degree. A sequence of complexes is exact exactly when it is exact in every degree.

In Lean: Mathlib's instance `Abelian (HomologicalComplex V c)`.

Partial: The statements on kernels, cokernels and exactness in each degree are left out. -/
@[book "prop:chcx-abelian"]
theorem chcx_abelian [Abelian V] : Nonempty (Abelian (CochainComplex V ℤ)) :=
  ⟨inferInstance⟩

/-- **Epimorphisms and covers.** A morphism $f\colon A \to B$ in an abelian category is epi
exactly when for every $x\colon X \to B$ there are an epi $p\colon Y \to X$ and a morphism
$y\colon Y \to A$ with $fy = xp$.

In Lean: Mathlib's `epi_iff_surjective_up_to_refinements`. -/
@[book "prop:chcx-covers"]
theorem chcx_covers [Abelian V] {A B : V} (f : A ⟶ B) :
    Epi f ↔ ∀ ⦃X : V⦄ (x : X ⟶ B), ∃ (Y : V) (p : Y ⟶ X) (_ : Epi p) (y : Y ⟶ A),
      p ≫ x = y ≫ f :=
  epi_iff_surjective_up_to_refinements f

/-- **Exactness and covers.** Let $A \xrightarrow{f} B \xrightarrow{g} C$ satisfy $gf = 0$. It
is exact at $B$ exactly when for every $x\colon X \to B$ with $gx = 0$ there are a cover
$p\colon Y \to X$ and $y\colon Y \to A$ with $fy = xp$.

In Lean: Mathlib's `ShortComplex.exact_iff_exact_up_to_refinements`. -/
@[book "prop:chcx-exact-covers"]
theorem chcx_exact_covers [Abelian V] (S : ShortComplex V) :
    S.Exact ↔ ∀ ⦃X : V⦄ (x : X ⟶ S.X₂) (_ : x ≫ S.g = 0),
      ∃ (Y : V) (p : Y ⟶ X) (_ : Epi p) (y : Y ⟶ S.X₁), p ≫ x = y ≫ S.f :=
  S.exact_iff_exact_up_to_refinements

/-- **Five lemma.** Let a commutative diagram of two rows $A_1 \to \dots \to A_5$ and
$B_1 \to \dots \to B_5$ with vertical maps $a_1, \dots, a_5$ in an abelian category have exact
rows. (3) If $a_1$ is epi, $a_2$ and $a_4$ are isomorphisms and $a_5$ is mono, then $a_3$ is an
isomorphism.

In Lean: Mathlib's `Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono` for exact rows of
`ComposableArrows`.

Partial: Parts (1) and (2) are left out. -/
@[book "thm:chcx-five"]
theorem chcx_five [Abelian V] {R₁ R₂ : ComposableArrows V 4} (hR₁ : R₁.Exact)
    (hR₂ : R₂.Exact) (φ : R₁ ⟶ R₂) (h₀ : Epi (ComposableArrows.app' φ 0))
    (h₁ : IsIso (ComposableArrows.app' φ 1)) (h₃ : IsIso (ComposableArrows.app' φ 3))
    (h₄ : Mono (ComposableArrows.app' φ 4)) : IsIso (ComposableArrows.app' φ 2) :=
  Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono hR₁ hR₂ φ h₀ h₁ h₃ h₄

/-- **Snake lemma.** Given a commutative diagram with exact rows $A \to B \to C \to 0$ and
$0 \to A' \to B' \to C'$ in an abelian category, there is a connecting morphism
$\delta\colon \ker c \to \operatorname{coker} a$, and the sequence
$\ker a \to \ker b \to \ker c \to \operatorname{coker} a \to \operatorname{coker} b \to
\operatorname{coker} c$ is exact.

In Lean: Mathlib's `ShortComplex.SnakeInput.snake_lemma`, which says that the six terms form an
exact sequence.

Partial: The rule for $\delta$ by covers, its uniqueness and its naturality are left out. -/
@[book "thm:chcx-snake"]
theorem chcx_snake [Abelian V] (S : ShortComplex.SnakeInput V) :
    S.composableArrows.Exact :=
  S.snake_lemma

/-- **Homotopy.** Let $f, g\colon A \to B$ be morphisms of complexes in an additive category. A
homotopy from $g$ to $f$ is a family $s^i\colon A^i \to B^{i-1}$ with
$f^i - g^i = d_B^{i-1} s^i + s^{i+1} d_A^i$ for every $i$.

In Lean: Mathlib's structure `Homotopy f g`. -/
@[book "def:chcx-homotopy"]
abbrev HomotopyBook [Preadditive V] {A B : CochainComplex V ℤ} (f g : A ⟶ B) : Type v :=
  Homotopy f g

/-- **Homotopic morphisms agree on cohomology.** Let $\mathcal{A}$ be abelian, and let
$f, g\colon A \to B$ be homotopic. Then $H^i(f) = H^i(g)$ for every $i$.

In Lean: Mathlib's `Homotopy.homologyMap_eq`. -/
@[book "prop:chcx-homotopy-cohomology"]
theorem chcx_homotopy_cohomology [Abelian V] {A B : CochainComplex V ℤ} {f g : A ⟶ B}
    (h : Homotopy f g) (i : ℤ) :
    HomologicalComplex.homologyMap f i = HomologicalComplex.homologyMap g i :=
  h.homologyMap_eq i

/-- **Homotopy and composition.** Homotopy is an equivalence relation on the morphisms
$A \to B$. If $f$ and $g$ are homotopic, then $hfe$ and $hge$ are homotopic, for all
morphisms of complexes $e\colon A' \to A$ and $h\colon B \to B'$.

In Lean: Mathlib's `Homotopy.refl`, `Homotopy.symm`, `Homotopy.trans`, `Homotopy.compLeft` and
`Homotopy.compRight`.

Partial: The subgroup of the morphisms homotopic to $0$ is left out. -/
@[book "prop:chcx-homotopy-ideal"]
theorem chcx_homotopy_ideal [Preadditive V] {A B : CochainComplex V ℤ} :
    Equivalence (fun f g : A ⟶ B => Nonempty (Homotopy f g)) ∧
    ∀ {A' B' : CochainComplex V ℤ} (e : A' ⟶ A) (h : B ⟶ B') {f g : A ⟶ B},
      Nonempty (Homotopy f g) → Nonempty (Homotopy (e ≫ f ≫ h) (e ≫ g ≫ h)) := by
  refine ⟨⟨fun f => ⟨Homotopy.refl f⟩, fun ⟨s⟩ => ⟨s.symm⟩, fun ⟨s⟩ ⟨t⟩ => ⟨s.trans t⟩⟩, ?_⟩
  intro A' B' e h f g hs
  obtain ⟨s⟩ := hs
  exact ⟨(s.compRight h).compLeft e⟩

/-- **Homotopy category.** The homotopy category $\mathsf{K}(\mathcal{A})$ has the complexes
as objects, and its morphisms are the morphisms of complexes modulo the morphisms homotopic to
$0$. A *homotopy equivalence* is a morphism that is an isomorphism in $\mathsf{K}(\mathcal{A})$.
A complex is *contractible* when its identity is homotopic to $0$.

In Lean: Mathlib's `HomotopyCategory V (ComplexShape.up ℤ)`.

Partial: Homotopy equivalences and contractible complexes are left out. -/
@[book "def:chcx-homotopy-category"]
abbrev HomotopyCategoryBook (V : Type u) [Category.{v} V] [Preadditive V] : Type (max u v) :=
  HomotopyCategory V (ComplexShape.up ℤ)

/-- **Additive functors keep homotopies.** Let $F\colon \mathcal{A} \to \mathcal{B}$ be
additive. If $f$ and $g$ are homotopic by $s$, then $F(f)$ and $F(g)$ are homotopic by $F(s)$.
So $F$ induces a functor $\mathsf{K}(\mathcal{A}) \to \mathsf{K}(\mathcal{B})$.

In Lean: Mathlib's `Functor.mapHomotopy`.

Partial: The functor on homotopy categories, and that it keeps homotopy equivalences and
contractible complexes, are left out. -/
@[book "prop:chcx-additive-homotopy"]
theorem chcx_additive_homotopy [Preadditive V] {W : Type*} [Category W] [Preadditive W]
    (F : V ⥤ W) [F.Additive] {A B : CochainComplex V ℤ} {f g : A ⟶ B} (h : Homotopy f g) :
    Nonempty (Homotopy ((F.mapHomologicalComplex _).map f)
      ((F.mapHomologicalComplex _).map g)) :=
  ⟨F.mapHomotopy h⟩

/-- **Quasi-isomorphism.** Let $\mathcal{A}$ be abelian. A morphism of complexes
$f\colon A \to B$ is a quasi-isomorphism when $H^i(f)$ is an isomorphism for every $i$.

In Lean: the condition as written, and Mathlib's class `QuasiIso f`, which agrees with it by
`chcx_quasi_isomorphism` below. -/
@[book "def:chcx-quasi-isomorphism"]
def IsQuasiIsoBook [Abelian V] {A B : CochainComplex V ℤ} (f : A ⟶ B) : Prop :=
  ∀ i, IsIso (HomologicalComplex.homologyMap f i)

/-- A morphism of complexes is a quasi-isomorphism in the sense of the book exactly when it is
one in the sense of Mathlib, by `quasiIso_iff`. -/
theorem chcx_quasi_isomorphism [Abelian V] {A B : CochainComplex V ℤ} (f : A ⟶ B) :
    QuasiIso f ↔ IsQuasiIsoBook f := by
  rw [quasiIso_iff]
  exact forall_congr' fun i => quasiIsoAt_iff_isIso_homologyMap f i

/-- **Shift of a complex.** The shift $C[n]$ of a complex $C$ by $n \in \mathbb{Z}$ has
$C[n]^i = C^{i+n}$ and $d_{C[n]} = (-1)^n d_C$.

In Lean: Mathlib's shift functor on `CochainComplex V ℤ`, with
`CochainComplex.shiftFunctor_obj_X'` and `CochainComplex.shiftFunctor_obj_d'`; the formulas
are `chcx_shift` below. -/
@[book "def:chcx-shift"]
abbrev ShiftBook [Preadditive V] (n : ℤ) : CochainComplex V ℤ ⥤ CochainComplex V ℤ :=
  shiftFunctor (CochainComplex V ℤ) n

/-- The objects and the differential of the shift $C[n]$. -/
theorem chcx_shift [Preadditive V] (C : CochainComplex V ℤ) (n i j : ℤ) :
    ((shiftFunctor (CochainComplex V ℤ) n).obj C).X i = C.X (i + n) ∧
    ((shiftFunctor (CochainComplex V ℤ) n).obj C).d i j = n.negOnePow • C.d (i + n) (j + n) :=
  ⟨rfl, CochainComplex.shiftFunctor_obj_d' C n i j⟩

/-- **Hom complex.** Let $A$ and $B$ be complexes in an additive category. The Hom complex
$\operatorname{Hom}^\bullet(A, B)$ is the complex of abelian groups with
$\operatorname{Hom}^n(A, B) = \prod_i \operatorname{Hom}(A^i, B^{i+n})$ and
$d(f) = d_B f - (-1)^n f d_A$.

In Lean: Mathlib's `CochainComplex.HomComplex A B`, with the cochains
`CochainComplex.HomComplex.Cochain A B n`. Mathlib's differential `δ` has its own sign
convention. -/
@[book "def:chcx-hom-complex"]
noncomputable abbrev HomComplexBook [Preadditive V] (A B : CochainComplex V ℤ) :
    CochainComplex AddCommGrpCat ℤ :=
  CochainComplex.HomComplex A B

/-- **Double complex and total complex.** A double complex $C$ is a family $C^{p,q}$ with
commuting differentials $d_I$ and $d_{II}$. If for each $n$ only finitely many $C^{p,q}$ with
$p + q = n$ are nonzero, the total complex has $\operatorname{Tot}(C)^n =
\bigoplus_{p+q=n} C^{p,q}$ and $D = d_I + (-1)^p d_{II}$.

In Lean: Mathlib's `HomologicalComplex₂.total` for a double complex with `HasTotal`. In Mathlib
the two differentials commute, and the sign is put in the total complex. -/
@[book "def:chcx-total"]
noncomputable abbrev TotalBook [Preadditive V]
    (C : HomologicalComplex₂ V (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [C.HasTotal (ComplexShape.up ℤ)] : CochainComplex V ℤ :=
  C.total (ComplexShape.up ℤ)

end Math3.A10
