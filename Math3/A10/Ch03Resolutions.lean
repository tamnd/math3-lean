/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Abelian.Refinements
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 3: resolutions

This file states the chapter on projective and injective objects and resolutions. It covers:

* projective and injective objects, enough of them, and resolutions;
* adjoints of exact functors, and lifting through an exact sequence;
* the comparison theorem and the uniqueness of resolutions up to homotopy;
* Grothendieck categories and their injectives;
* the projective dimension.

Not stated here: the opening example over a ring of three elements, the independence of the
choice, the horseshoe lemma, injective sheaves and the lack of projective sheaves, the pushout of
a mono, resolutions of complexes and maps into complexes of injectives, Schanuel's lemma,
syzygies and the test by one resolution, minimal free resolutions, essential extensions and
injective hulls, and minimal injective resolutions. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe v u

open CategoryTheory Limits

namespace Math3.A10

variable {V : Type u} [Category.{v} V]

/-- **Projective and injective objects.** Let $\mathcal{A}$ be an abelian category. An object
$P$ is projective when for each epi $g\colon B \to C$ and each $x\colon P \to C$ there is a
$y\colon P \to B$ with $gy = x$. An object $I$ is injective when for each mono
$f\colon A \to B$ and each $x\colon A \to I$ there is a $y\colon B \to I$ with $yf = x$.

In Lean: the two lifting conditions as written, and Mathlib's classes `Projective` and
`Injective`, which agree with them by `resl_projective_injective` below. -/
@[book "def:resl-projective-injective"]
def IsProjectiveInjectiveBook (P I : V) : Prop :=
  (∀ {B C : V} (g : B ⟶ C) [Epi g] (x : P ⟶ C), ∃ y : P ⟶ B, y ≫ g = x) ∧
    (∀ {A B : V} (f : A ⟶ B) [Mono f] (x : A ⟶ I), ∃ y : B ⟶ I, f ≫ y = x)

/-- The lifting conditions of the book are Mathlib's `Projective` and `Injective`, through the
fields `Projective.factors` and `Injective.factors`. -/
theorem resl_projective_injective (P I : V) :
    (Projective P ↔ ∀ {B C : V} (g : B ⟶ C) [Epi g] (x : P ⟶ C), ∃ y : P ⟶ B, y ≫ g = x) ∧
    (Injective I ↔ ∀ {A B : V} (f : A ⟶ B) [Mono f] (x : A ⟶ I), ∃ y : B ⟶ I, f ≫ y = x) :=
  ⟨⟨fun h _ _ g _ x => h.factors x g, fun h => ⟨fun f e _ => h e f⟩⟩,
    ⟨fun h _ _ f _ x => h.factors x f, fun h => ⟨fun g f _ => h f g⟩⟩⟩

/-- **Enough projectives, enough injectives.** The category $\mathcal{A}$ has enough
projectives when every object $A$ has an epi $P \to A$ from a projective object. It has enough
injectives when every object $A$ has a mono $A \to I$ into an injective object.

In Lean: Mathlib's classes `EnoughInjectives` and `EnoughProjectives`. -/
@[book "def:resl-enough"]
abbrev EnoughInjectivesBook (V : Type u) [Category.{v} V] : Prop :=
  EnoughInjectives V

/-- **Resolutions in an abelian category.** Let $M$ be an object of $\mathcal{A}$. An injective
resolution of $M$ is a complex $I$ of injective objects with $I^i = 0$ for $i < 0$, and a
quasi-isomorphism $\eta\colon M \to I$. A projective resolution is defined in the dual way.

In Lean: Mathlib's structures `InjectiveResolution M` and `ProjectiveResolution M`, whose complexes
are indexed by `ℕ`.

Partial: The length of a resolution is left out. -/
@[book "def:resl-resolution"]
abbrev InjectiveResolutionBook [Abelian V] (M : V) : Type (max u v) :=
  InjectiveResolution M

/-- **Adjoints of exact functors.** Let $F\colon \mathcal{A} \to \mathcal{B}$ and
$G\colon \mathcal{B} \to \mathcal{A}$ be additive functors between abelian categories, with $F$
left adjoint to $G$. (1) If $F$ is exact, $G$ sends injective objects to injective objects.
(2) If $G$ is exact, $F$ sends projective objects to projective objects.

In Lean: Mathlib's `Adjunction.map_injective` and `Adjunction.map_projective`, which need only
that $F$ keeps monomorphisms and that $G$ keeps epimorphisms. -/
@[book "prop:resl-adjoint"]
theorem resl_adjoint {W : Type*} [Category W] (F : V ⥤ W) (G : W ⥤ V) (adj : F ⊣ G) :
    (F.PreservesMonomorphisms → ∀ I : W, Injective I → Injective (G.obj I)) ∧
    (G.PreservesEpimorphisms → ∀ P : V, Projective P → Projective (F.obj P)) :=
  ⟨fun _ I hI => adj.map_injective I hI, fun _ P hP => adj.map_projective P hP⟩

/-- **Lifting through an exact sequence.** Let $A \xrightarrow{f} B \xrightarrow{g} C$ be exact
at $B$ in an abelian category, and let $P$ be projective. For each $x\colon P \to B$ with
$gx = 0$ there is a $y\colon P \to A$ with $fy = x$.

In Lean: proved here from Mathlib's `ShortComplex.Exact.exact_up_to_refinements` and
`Projective.factors`. -/
@[book "lem:resl-lift"]
theorem resl_lift [Abelian V] (S : ShortComplex V) (hS : S.Exact) {P : V} [Projective P]
    (x : P ⟶ S.X₂) (hx : x ≫ S.g = 0) : ∃ y : P ⟶ S.X₁, y ≫ S.f = x := by
  obtain ⟨A', π, _, x₁, h⟩ := hS.exact_up_to_refinements x hx
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 P) π
  exact ⟨s ≫ x₁, by rw [Category.assoc, ← h, ← Category.assoc, hs, Category.id_comp]⟩

/-- **Comparison theorem.** Let $f\colon M \to N$ be a morphism in an abelian category. Let $P$
be a complex of projective objects with $P^i = 0$ for $i > 0$ and $\varepsilon\colon P \to M$,
and let $\eta\colon Q \to N$ be a quasi-isomorphism from a complex with $Q^i = 0$ for $i > 0$.
Then there is a morphism of complexes $\varphi\colon P \to Q$ with
$\eta\varphi = f\varepsilon$, and any two such morphisms are homotopic.

In Lean: Mathlib's `ProjectiveResolution.lift`, `ProjectiveResolution.lift_commutes` and
`ProjectiveResolution.liftHomotopy`.

Partial: The injective form is left out, and so is the case where $P$ or $Q$ is not a projective
resolution. -/
@[book "thm:resl-comparison"]
theorem resl_comparison [Abelian V] {M N : V} (f : M ⟶ N) (P : ProjectiveResolution M)
    (Q : ProjectiveResolution N) :
    (∃ φ : P.complex ⟶ Q.complex, φ ≫ Q.π = P.π ≫ (ChainComplex.single₀ V).map f) ∧
    ∀ φ ψ : P.complex ⟶ Q.complex, φ ≫ Q.π = P.π ≫ (ChainComplex.single₀ V).map f →
      ψ ≫ Q.π = P.π ≫ (ChainComplex.single₀ V).map f → Nonempty (Homotopy φ ψ) :=
  ⟨⟨ProjectiveResolution.lift f P Q, ProjectiveResolution.lift_commutes f P Q⟩,
    fun φ ψ hφ hψ => ⟨ProjectiveResolution.liftHomotopy f φ ψ hφ hψ⟩⟩

/-- **Two resolutions of an object.** Let $P$ and $P'$ be projective resolutions of $M$. There
is a homotopy equivalence $\varphi\colon P \to P'$ with $\varepsilon'\varphi = \varepsilon$,
and it is unique up to homotopy. The same holds for two injective resolutions $I$ and $I'$ of
$M$.

In Lean: Mathlib's `InjectiveResolution.homotopyEquiv` and `ProjectiveResolution.homotopyEquiv`.

Partial: The compatibility with $\varepsilon$ and $\eta$ and the uniqueness are left out. -/
@[book "cor:resl-unique"]
theorem resl_unique [Abelian V] {M : V} (I J : InjectiveResolution M) :
    Nonempty (HomotopyEquiv I.cocomplex J.cocomplex) :=
  ⟨InjectiveResolution.homotopyEquiv I J⟩

/-- **Grothendieck category.** A Grothendieck category is an abelian category that has all
coproducts, in which filtered colimits are exact, and that has a generator.

In Lean: Mathlib's class `IsGrothendieckAbelian`, with an auxiliary universe for the size of
the colimits. -/
@[book "def:resl-grothendieck-category"]
abbrev IsGrothendieckBook (V : Type u) [Category.{v} V] [Abelian V] : Prop :=
  IsGrothendieckAbelian.{v} V

/-- **Grothendieck, stated.** Every Grothendieck category has enough injectives.

In Lean: Mathlib's instance `IsGrothendieckAbelian.enoughInjectives`. -/
@[book "thm:resl-grothendieck"]
theorem resl_grothendieck [Abelian V] [IsGrothendieckAbelian.{v} V] : EnoughInjectives V :=
  inferInstance

/-- **Projective and injective dimension.** The projective dimension $\operatorname{pd} M$ is
the least $n \geq 0$ such that $M$ has a projective resolution of length at most $n$. The
injective dimension $\operatorname{id} M$ is defined in the same way with injective
resolutions. If there is no such $n$, the dimension is $\infty$.

In Lean: Mathlib's `projectiveDimension` and `injectiveDimension`, with values in
`WithBot ℕ∞`. Mathlib defines them by the vanishing of `Ext`, which agrees with the book by
the results of Chapter 5. -/
@[book "def:resl-dimension"]
noncomputable abbrev ProjectiveDimensionBook [Abelian V] (M : V) : WithBot ℕ∞ :=
  projectiveDimension M

end Math3.A10
