/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Math3.Core

/-!
# G13 Schemes, Chapter 2: the spectrum of a ring

This file states the chapter on the spectrum of a ring as a locally ringed space. It covers:

* the residue field of a point;
* inclusions of basic open sets;
* the structure sheaf, its global sections and its stalks;
* affine schemes, and basic open sets as affine schemes;
* the adjunction of $\Gamma$ and $\operatorname{Spec}$, and the duality of affine schemes and
  rings;
* the canonical map to an affine scheme and the terminal scheme $\operatorname{Spec}\mathbb{Z}$;
* the closed subscheme of an ideal as a set;
* dual numbers;
* the fibre of a morphism of spectra as a space.

Not stated here: the values as rings of fractions, the gluing of fractions, the punctured plane,
and the count of points with their degrees. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace Math3.G13

/-- **Residue field and value.** Let $x$ be a point of $\operatorname{Spec} A$ with the prime
ideal $\mathfrak{p} = \mathfrak{p}_x$. The **residue field of a point** $x$ is the field
$\kappa(x) = A_{\mathfrak{p}}/\mathfrak{p}A_{\mathfrak{p}}$, which is the field of fractions of
$A/\mathfrak{p}$. The value $f(x) \in \kappa(x)$ of $f \in A$ is the image of $f$.

In Lean: Mathlib's `Ideal.ResidueField`, the residue field of `Localization.AtPrime`. The value
of `f` is `algebraMap A _ f`. -/
@[book "def:aff-residue-field"]
abbrev ResidueFieldBook {A : Type*} [CommRing A] (x : PrimeSpectrum A) : Type _ :=
  x.asIdeal.ResidueField

/-- **Inclusions of basic open sets.** Let $f, g \in A$. The following are equivalent: (1)
$D(f) \subseteq D(g)$; (2) $f^n = bg$ for some $n \ge 1$ and $b \in A$; (3) the image of $g$ in
$A_f$ is a unit.

In Lean: `PrimeSpectrum.basicOpen`.

Partial: Condition (3) is left out. -/
@[book "lem:aff-basic-inclusion"]
theorem aff_basic_inclusion {A : Type*} [CommRing A] (f g : A) :
    PrimeSpectrum.basicOpen f ≤ PrimeSpectrum.basicOpen g ↔ ∃ n ≥ 1, ∃ b : A, f ^ n = b * g := by
  rw [PrimeSpectrum.basicOpen_le_basicOpen_iff, Ideal.mem_radical_iff]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hn
    exact ⟨n + 1, by omega, f * b, by rw [pow_succ', ← hb, mul_assoc]⟩
  · rintro ⟨n, -, b, hb⟩
    exact ⟨n, Ideal.mem_span_singleton'.mpr ⟨b, hb.symm⟩⟩

/-- **The structure sheaf of a spectrum.** Let $A$ be a ring and $X = \operatorname{Spec} A$.
(1) There is a sheaf of rings $\mathcal{O}_X$ on $X$ with $\mathcal{O}_X(D(f)) = A_f$ for all
$f \in A$, unique up to a unique isomorphism. In particular $\Gamma(X, \mathcal{O}_X) = A$. (2)
The stalk $\mathcal{O}_{X,x}$ at the point of the prime $\mathfrak{p}$ is $A_{\mathfrak{p}}$.

In Lean: the sheaf is Mathlib's `Spec.structureSheaf`, and `Scheme.ΓSpecIso` gives the global
sections. The stalk is a localization at the prime in the sense of `IsLocalization.AtPrime`.
Partial: the sections over each $D(f)$ and the uniqueness are left out. -/
theorem aff_structure_sheaf (R : CommRingCat.{u}) :
    Nonempty (Γ(Spec R, ⊤) ≅ R) ∧
      ∀ x : PrimeSpectrum R,
        IsLocalization.AtPrime ((Spec.structureSheaf R).presheaf.stalk x) x.asIdeal :=
  ⟨⟨Scheme.ΓSpecIso R⟩, fun _ => inferInstance⟩

/-- **Structure sheaf and affine scheme.** The sheaf $\mathcal{O}_X$ is the structure sheaf of
$X = \operatorname{Spec} A$. An **affine scheme** is a locally ringed space that is isomorphic
to $\operatorname{Spec} A$ for some ring $A$. A morphism of affine schemes is a morphism of
locally ringed spaces.

In Lean: Mathlib's `AlgebraicGeometry.AffineScheme`, the schemes whose canonical morphism to the
spectrum of their global sections is an isomorphism. -/
@[book "def:aff-affine-scheme"]
abbrev AffineSchemeBook : Type (u + 1) :=
  AffineScheme.{u}

/-- **Basic open sets are affine.** Let $X = \operatorname{Spec} A$ and $f \in A$. The open
subspace $(D(f), \mathcal{O}_X|_{D(f)})$ is isomorphic to $\operatorname{Spec} A_f$.

In Lean: Mathlib's `basicOpenIsoSpecAway`. -/
@[book "prop:aff-basic-affine"]
theorem aff_basic_affine {R : CommRingCat.{u}} (f : R) :
    Nonempty (Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen f) ≅
      Spec (.of (Localization.Away f))) :=
  ⟨basicOpenIsoSpecAway f⟩

/-- **Maps to an affine scheme.** Let $A$ be a ring and $X$ a locally ringed space. The map
$\operatorname{Hom}(X, \operatorname{Spec} A) \to \operatorname{Hom}(A, \Gamma(X, \mathcal{O}_X))$,
$f \mapsto f^\flat_{\operatorname{Spec} A}$, is a bijection.

In Lean: the bijection of Mathlib's adjunction `ΓSpec.locallyRingedSpaceAdjunction`.

Partial: The formula for the points of the morphism is left out. -/
@[book "thm:aff-adjunction"]
theorem aff_adjunction (X : LocallyRingedSpace.{u}) (R : CommRingCat.{u}) :
    Nonempty ((X ⟶ Spec.toLocallyRingedSpace.obj (op R)) ≃
      (R ⟶ LocallyRingedSpace.Γ.obj (op X))) :=
  ⟨(ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R)).symm.trans (opEquiv _ _)⟩

/-- **Affine schemes are dual to rings.** (1) For rings $A$ and $B$ the morphisms
$\operatorname{Spec} B \to \operatorname{Spec} A$ are in bijection with the ring homomorphisms
$A \to B$. (2) $\operatorname{Spec}$ is a dual equivalence between the category of commutative
rings and the category of affine schemes, with the inverse $X \mapsto \Gamma(X, \mathcal{O}_X)$.

In Lean: Mathlib's `Spec.homEquiv` and `AffineScheme.equivCommRingCat`.

Partial: The formulas for the morphism on points, on basic open sets and on stalks are left out. -/
@[book "cor:aff-duality"]
theorem aff_duality :
    (∀ R S : CommRingCat.{u}, Nonempty ((Spec S ⟶ Spec R) ≃ (R ⟶ S))) ∧
      Nonempty (AffineScheme.{u} ≌ CommRingCat.{u}ᵒᵖ) :=
  ⟨fun _ _ => ⟨Spec.homEquiv⟩, ⟨AffineScheme.equivCommRingCat⟩⟩

/-- **The canonical map to an affine scheme.** Let $X$ be a locally ringed space and
$B = \Gamma(X, \mathcal{O}_X)$. The identity of $B$ gives a morphism
$u_X : X \to \operatorname{Spec} B$. The space $X$ is an affine scheme exactly when $u_X$ is an
isomorphism. Moreover, $\operatorname{Spec}\mathbb{Z}$ receives exactly one morphism from each
locally ringed space, and $\operatorname{Spec} 0$ has exactly one morphism to each one.

In Lean: `X.toSpecΓ` for a scheme `X`, the class `IsAffine` and Mathlib's `specZIsTerminal`.

Partial: Locally ringed spaces that are not schemes are left out, and so is the statement on
$\operatorname{Spec} 0$. -/
@[book "cor:aff-canonical-map"]
theorem aff_canonical_map (X : Scheme) :
    (IsAffine X ↔ IsIso X.toSpecΓ) ∧ Nonempty (IsTerminal (Spec (.of ℤ))) :=
  ⟨⟨fun h => h.affine, fun h => ⟨h⟩⟩, ⟨specZIsTerminal⟩⟩

/-- **The closed subscheme of an ideal.** Let $I$ be an ideal of $A$, $X = \operatorname{Spec} A$,
$Z = \operatorname{Spec} A/I$, and let $i : Z \to X$ be the morphism of $A \to A/I$. (1) $i$ is a
homeomorphism from $Z$ onto the closed set $V(I)$. (2) to (4): the sheaf map, the universal
property and the order of the ideals.

In Lean: the map of spectra is `PrimeSpectrum.comap` of the quotient map.

Partial: Parts (2) to (4), the sheaf map, the universal property and the order of the ideals, are
left out. -/
theorem aff_closed {A : Type*} [CommRing A] (I : Ideal A) :
    Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = PrimeSpectrum.zeroLocus I ∧
      Topology.IsClosedEmbedding (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
  refine ⟨?_, PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _
    Ideal.Quotient.mk_surjective⟩
  rw [range_comap_of_surjective (hf := Ideal.Quotient.mk_surjective (I := I)), Ideal.mk_ker]

/-- **Dual numbers and infinitesimal thickenings.** The ring of **dual numbers** over a ring $R$
is $R[\varepsilon] = R[x]/(x^2)$, where $\varepsilon$ is the class of $x$. Let $I$ be a nilpotent
ideal of $A$. Then $\operatorname{Spec} A$ is an **infinitesimal thickening** of
$\operatorname{Spec} A/I$, of first order if $I^2 = 0$.

In Lean: Mathlib's `DualNumber R`, the pairs $a + b\varepsilon$ with $\varepsilon^2 = 0$.

Partial: The thickenings are left out. -/
@[book "def:aff-thickening"]
abbrev DualNumberBook (R : Type*) [CommRing R] : Type _ :=
  DualNumber R

/-- **The fibre over a point.** Let $\varphi : A \to B$ be a ring homomorphism with the morphism
$f : \operatorname{Spec} B \to \operatorname{Spec} A$, and let $y$ be a point with the prime
$\mathfrak{p}$. The map $\operatorname{Spec}(B \otimes_A \kappa(y)) \to \operatorname{Spec} B$ is
a homeomorphism onto $f^{-1}(y)$. If $\mathfrak{p}$ is maximal, then
$B \otimes_A \kappa(y) = B/\mathfrak{p}B$.

In Lean: Mathlib's `PrimeSpectrum.preimageHomeomorphFiber`, with the fibre ring `p.asIdeal.Fiber B`
$= \kappa(y) \otimes_A B$.

Partial: The case of a maximal ideal is left out. -/
@[book "prop:aff-fibre"]
theorem aff_fibre (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] (y : PrimeSpectrum A) :
    Nonempty (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {y} ≃ₜ
      PrimeSpectrum (y.asIdeal.Fiber B)) :=
  ⟨PrimeSpectrum.preimageHomeomorphFiber A B y⟩

end Math3.G13
