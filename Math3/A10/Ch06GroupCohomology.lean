/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 6: group cohomology

This file states the chapter on the cohomology and the homology of groups. It covers:

* group cohomology and group homology, and the bar resolution;
* the first homology group with trivial coefficients;
* the cohomology of a finite cyclic group;
* the Schur-Zassenhaus theorem, in the existence part;
* Shapiro's lemma;
* Hilbert's Theorem 90.

Not stated here: crossed homomorphisms and the augmentation ideal, free groups, complements and
the first cohomology group, extensions and the second cohomology group, the mean value over the
group and the order that kills, coinduced modules, restriction and corestriction, Sylow
subgroups, the cup product and its rules, the cohomology ring of a cyclic group, profinite
groups and discrete modules, the additive group of a field, Kummer and Artin-Schreier theory,
crossed products and the Brauer group, and cyclic algebras. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u

open CategoryTheory TensorProduct

namespace Math3.A10

/-- **Group cohomology.** The group cohomology $H^n(G, A)$ is the value at $A$ of the right
derived functor of degree $n$ of $A \mapsto A^G$, on the category of $G$-modules.

In Lean: Mathlib's `groupCohomology A n`, defined by the inhomogeneous cochains, for a
representation `A : Rep k G` over a commutative ring $k$. Mathlib's `groupCohomologyIsoExt`
identifies it with $\operatorname{Ext}^n(k, A)$, the derived functor of the invariants. -/
@[book "def:grco-cohomology"]
noncomputable abbrev GroupCohomologyBook {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
    (n : ℕ) : ModuleCat k :=
  groupCohomology A n

/-- **Group homology.** The group homology $H_n(G, A)$ is the value at $A$ of the left derived
functor of degree $n$ of $A \mapsto A_G$.

In Lean: Mathlib's `groupHomology A n`, defined by the inhomogeneous chains. Mathlib's
`groupHomologyIsoTor` identifies it with $\operatorname{Tor}_n(A, k)$, the derived functor of
the coinvariants. -/
@[book "def:grco-homology"]
noncomputable abbrev GroupHomologyBook {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
    (n : ℕ) : ModuleCat k :=
  groupHomology A n

/-- **Bar resolution.** The complex $\cdots \to F_2 \to F_1 \to F_0 \to \mathbb{Z} \to 0$ is
exact, and $F_n$ is a free $G$-module with the basis of all $[g_1 | \cdots | g_n]$.

In Lean: Mathlib's `Rep.barResolution k G`, a projective resolution of the trivial representation
$k$ whose terms are the free modules `Rep.free k G (Fin n → G)`: its augmentation is a
quasi-isomorphism, which is the exactness, and its terms are projective.

Partial: That the terms are free with the basis above and the formula for the differential are
left out. The terms are stated as projective. -/
@[book "thm:grco-bar"]
theorem grco_bar (k G : Type u) [CommRing k] [Group G] :
    QuasiIso (Rep.barResolution k G).π ∧
      ∀ n, Projective ((Rep.barResolution k G).complex.X n) :=
  ⟨inferInstance, fun _ => inferInstance⟩

/-- **The first homology group.** $H_1(G, \mathbb{Z}) \cong I_G/I_G^2 \cong G^{\mathrm{ab}}$,
where $g - 1$ corresponds to the class of $g$.

In Lean: Mathlib's `groupHomology.H1AddEquivOfIsTrivial`, which gives $H_1(G, A) \cong
G^{\mathrm{ab}} \otimes_{\mathbb{Z}} A$ for a trivial representation $A$.

Partial: The isomorphism with $I_G/I_G^2$ is left out. -/
@[book "prop:grco-h1-homology"]
theorem grco_h1_homology {k G : Type u} [CommRing k] [Group G] (A : Rep k G) [A.IsTrivial] :
    Nonempty (groupHomology.H1 A ≃+ (Additive (Group.Abelianization G)) ⊗[ℤ] A) :=
  ⟨groupHomology.H1AddEquivOfIsTrivial A⟩

/-- **Cohomology of a cyclic group.** Let $G = C_n = \langle s \rangle$. For each $G$-module
$A$ and $i \geq 1$, $H^{2i-1}(G, A) \cong {}_NA/(s-1)A$ and $H^{2i}(G, A) \cong A^G/NA$.

In Lean: Mathlib's `Rep.FiniteCyclicGroup.groupCohomologyIsoEven` and
`Rep.FiniteCyclicGroup.groupCohomologyIsoOdd`, with the homology of the short complexes
$A \xrightarrow{N} A \xrightarrow{s-1} A$ and $A \xrightarrow{s-1} A \xrightarrow{N} A$.

Partial: The periodic resolution and the homology groups are left out. -/
@[book "thm:grco-cyclic"]
theorem grco_cyclic {k G : Type u} [CommRing k] [CommGroup G] [Fintype G] (A : Rep k G) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (i : ℕ) [NeZero i] (he : Even i) (j : ℕ) (ho : Odd j) :
    Nonempty (groupCohomology A i ≅ (Rep.FiniteCyclicGroup.normHomCompSub A g).homology) ∧
    Nonempty (groupCohomology A j ≅ (Rep.FiniteCyclicGroup.subCompNormHom A g).homology) :=
  ⟨⟨Rep.FiniteCyclicGroup.groupCohomologyIsoEven (A := A) (g := g) (hg := hg) i he⟩,
    ⟨Rep.FiniteCyclicGroup.groupCohomologyIsoOdd (A := A) (g := g) (hg := hg) j ho⟩⟩

/-- **Schur-Zassenhaus theorem with abelian kernel.** Let $E$ be a finite group with an abelian
normal subgroup $A$ whose order and index are coprime. Then $A$ has a complement in $E$, and all
complements of $A$ are conjugate.

In Lean: Mathlib's `Subgroup.exists_right_complement'_of_coprime`, for any normal subgroup.

Partial: The conjugacy of the complements is left out. -/
@[book "thm:grco-schur-zassenhaus"]
theorem grco_schur_zassenhaus {E : Type u} [Group E] {A : Subgroup E} [A.Normal]
    (hA : Nat.Coprime (Nat.card A) A.index) : ∃ H : Subgroup E, Subgroup.IsComplement' A H :=
  Subgroup.exists_right_complement'_of_coprime hA

/-- **Shapiro's lemma.** Let $H$ be a subgroup of $G$, and let $B$ be an $H$-module. For all
$n$, $H^n(G, \operatorname{Coind}_H^G B) \cong H^n(H, B)$.

In Lean: Mathlib's `groupCohomology.coindIso`.

Partial: The description by restriction and the statement for homology are left out. -/
@[book "thm:grco-shapiro"]
theorem grco_shapiro {k G : Type u} [CommRing k] [Group G] {H : Subgroup G} (B : Rep k H)
    (n : ℕ) : Nonempty (groupCohomology (Rep.coind H.subtype B) n ≅ groupCohomology B n) :=
  ⟨groupCohomology.coindIso B n⟩

/-- **Hilbert's Theorem 90, in the form of Noether.** Let $L/k$ be a finite Galois extension
with group $G$. Then $H^1(G, L^\times) = 0$.

In Lean: Mathlib's `groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`: every
multiplicative cocycle $G \to L^\times$ is a coboundary. Mathlib needs only a finite extension,
with $G$ its group of automorphisms. -/
@[book "thm:grco-hilbert-90"]
theorem grco_hilbert_90 {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (f : (L ≃ₐ[K] L) → Lˣ) (hf : groupCohomology.IsMulCocycle₁ f) :
    groupCohomology.IsMulCoboundary₁ f :=
  groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf

end Math3.A10
