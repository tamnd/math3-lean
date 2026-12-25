/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Localization
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 2: long exact sequences

This file states the chapter on the long exact cohomology sequence and the cone. It covers:

* the long exact sequence of a short exact sequence of complexes and its naturality;
* the cone of a morphism of complexes, and that the cone decides quasi-isomorphisms;
* the rotation of the cone, and the exact sequence of homotopy classes into the cone triangle.

Not stated here: the connecting morphism on cocycles, the Bockstein sequence, the exact
sequence of the cone and its connecting morphism, contractible cones, the cone and the quotient,
the sign of the triangle, degreewise split sequences, the cylinder, the Mayer-Vietoris
sequence, the sequence of a triple and filtered colimits. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe v u

open CategoryTheory Limits

namespace Math3.A10

variable {V : Type u} [Category.{v} V]

/-- **Long exact sequence.** Let $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ be a short
exact sequence of complexes in $\mathcal{A}$. There are morphisms
$\delta\colon H^i(C) \to H^{i+1}(A)$ such that the sequence
$\cdots \to H^i(A) \to H^i(B) \to H^i(C) \xrightarrow{\delta} H^{i+1}(A) \to H^{i+1}(B)
\to \cdots$ is exact.

In Lean: Mathlib's `ShortComplex.ShortExact.δ`, with the exactness at the three places
`ShortComplex.ShortExact.homology_exact₁`, `homology_exact₂` and `homology_exact₃`. -/
@[book "thm:lexh-long-exact"]
theorem lexh_long_exact [Abelian V] {S : ShortComplex (CochainComplex V ℤ)}
    (hS : S.ShortExact) (i j : ℤ) (hij : i + 1 = j) :
    (ShortComplex.mk _ _ (hS.δ_comp i j hij)).Exact ∧
    (ShortComplex.mk (HomologicalComplex.homologyMap S.f i)
      (HomologicalComplex.homologyMap S.g i) (by
        rw [← HomologicalComplex.homologyMap_comp, S.zero,
          HomologicalComplex.homologyMap_zero])).Exact ∧
    (ShortComplex.mk _ _ (hS.comp_δ i j hij)).Exact :=
  ⟨hS.homology_exact₁ i j hij, hS.homology_exact₂ i, hS.homology_exact₃ i j hij⟩

/-- **Naturality.** Let $(\alpha, \beta, \gamma)$ be a morphism from a short exact sequence
$0 \to A \to B \to C \to 0$ of complexes to a second one, $0 \to A' \to B' \to C' \to 0$. Then
$\delta' H^i(\gamma) = H^{i+1}(\alpha)\, \delta$, so the two long exact sequences and the maps
$H(\alpha)$, $H(\beta)$, $H(\gamma)$ form a commutative diagram.

In Lean: the two squares with $H(f)$ and $H(g)$ come from `HomologicalComplex.homologyMap_comp`,
and the square with $\delta$ is Mathlib's `HomologicalComplex.HomologySequence.δ_naturality`. The
composites are written from left to right. -/
@[book "prop:lexh-natural"]
theorem lexh_natural [Abelian V] {S₁ S₂ : ShortComplex (CochainComplex V ℤ)} (φ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (i j : ℤ) (hij : i + 1 = j) :
    HomologicalComplex.homologyMap S₁.f i ≫ HomologicalComplex.homologyMap φ.τ₂ i =
      HomologicalComplex.homologyMap φ.τ₁ i ≫ HomologicalComplex.homologyMap S₂.f i ∧
    HomologicalComplex.homologyMap S₁.g i ≫ HomologicalComplex.homologyMap φ.τ₃ i =
      HomologicalComplex.homologyMap φ.τ₂ i ≫ HomologicalComplex.homologyMap S₂.g i ∧
    hS₁.δ i j hij ≫ HomologicalComplex.homologyMap φ.τ₁ j =
      HomologicalComplex.homologyMap φ.τ₃ i ≫ hS₂.δ i j hij := by
  refine ⟨?_, ?_, HomologicalComplex.HomologySequence.δ_naturality φ hS₁ hS₂ i j hij⟩ <;>
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  · rw [φ.comm₁₂]
  · rw [φ.comm₂₃]

/-- **Cone of a morphism.** Let $f\colon A \to B$ be a morphism of complexes in an additive
category. The cone of $f$ is the complex $\operatorname{cone}(f)$ with
$\operatorname{cone}(f)^i = A^{i+1} \oplus B^i$ and $d(a, b) = (-da, fa + db)$. It comes with
the two morphisms of complexes $B \xrightarrow{\iota} \operatorname{cone}(f) \xrightarrow{\pi}
A[1]$.

In Lean: Mathlib's `CochainComplex.mappingCone f`, with `CochainComplex.mappingCone.inr f` for
$\iota$ and the triangle `CochainComplex.mappingCone.triangle f` for $\pi$. -/
@[book "def:lexh-cone"]
noncomputable abbrev ConeBook [Preadditive V] [HasBinaryBiproducts V] {A B : CochainComplex V ℤ}
    (f : A ⟶ B) : CochainComplex V ℤ :=
  CochainComplex.mappingCone f

/-- **The cone decides.** A morphism $f$ of complexes in an abelian category is a
quasi-isomorphism exactly when $\operatorname{cone}(f)$ is acyclic.

In Lean: from Mathlib's `HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic`, which says that
the quasi-isomorphisms are the morphisms whose cone is acyclic in the homotopy category. -/
@[book "cor:lexh-cone-qis"]
theorem lexh_cone_qis [Abelian V] {A B : CochainComplex V ℤ} (f : A ⟶ B) :
    QuasiIso f ↔ (CochainComplex.mappingCone f).Acyclic := by
  rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ((HomotopyCategory.subcategoryAcyclic V).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).trans
      (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _)

/-- **Rotation.** Let $f\colon A \to B$ be a morphism of complexes in an additive category, and
let $\iota\colon B \to \operatorname{cone}(f)$. The morphism
$\rho\colon \operatorname{cone}(\iota) \to A[1]$ is a homotopy equivalence.

In Lean: Mathlib's `CochainComplex.mappingCone.rotateHomotopyEquiv`, a homotopy equivalence between
$A[1]$ and $\operatorname{cone}(\iota)$.

Partial: The formulas for $\rho$, $\sigma$ and the composites are left out. -/
@[book "thm:lexh-rotation"]
theorem lexh_rotation [Preadditive V] [HasBinaryBiproducts V] {A B : CochainComplex V ℤ}
    (f : A ⟶ B) :
    Nonempty (HomotopyEquiv ((shiftFunctor (CochainComplex V ℤ) (1 : ℤ)).obj A)
      (CochainComplex.mappingCone (CochainComplex.mappingCone.inr f))) :=
  ⟨CochainComplex.mappingCone.rotateHomotopyEquiv f⟩

/-- **Homotopy classes and the cone.** Let $f\colon A \to B$ be a morphism of complexes in an
additive category, and let $X$ be a complex. The sequence of abelian groups
$\cdots \to [X, A[n]] \to [X, B[n]] \to [X, \operatorname{cone}(f)[n]] \to [X, A[n+1]] \to
\cdots$ is exact.

In Lean: Mathlib's `Pretriangulated.Triangle.coyoneda_exact₂` for the distinguished triangle
`HomotopyCategory.mappingCone_triangleh_distinguished`.

Partial: The exactness at the other places, which follows by rotation of the triangle, and the
sequence into $X$ are left out. The statement is the exactness at $[X, B]$. -/
@[book "cor:lexh-hom-sequence"]
theorem lexh_hom_sequence [Preadditive V] [HasZeroObject V] [HasBinaryBiproducts V]
    {A B : CochainComplex V ℤ} (f : A ⟶ B) (X : HomotopyCategory V (ComplexShape.up ℤ))
    (g : X ⟶ (HomotopyCategory.quotient V _).obj B)
    (hg : g ≫ (HomotopyCategory.quotient V _).map (CochainComplex.mappingCone.inr f) = 0) :
    ∃ h : X ⟶ (HomotopyCategory.quotient V _).obj A,
      g = h ≫ (HomotopyCategory.quotient V _).map f :=
  Pretriangulated.Triangle.coyoneda_exact₂ _
    (HomotopyCategory.mappingCone_triangleh_distinguished f) g hg

end Math3.A10
