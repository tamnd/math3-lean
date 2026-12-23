/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Math3.Core

/-!
# G13 Schemes, Chapter 7: Proj and projective morphisms

This file states the chapter on the scheme `Proj` of a graded ring. It covers:

* the set `Proj` with its topology;
* the affine pieces `D₊(f)` and the morphism to the spectrum of the part of degree `0`;
* `Proj` as a separated scheme over the part of degree `0`;
* the saturation of a homogeneous ideal;
* the morphism of `Proj` from a homomorphism of graded rings;
* the properness of `Proj` of a graded algebra of finite type.

Not stated here: projective space as a `Proj`, the empty closed sets, the Veronese
isomorphism, weighted projective space, the closed subschemes and saturated ideals, the base
change of `Proj`, the image of a closed set, projective and quasi-projective morphisms, the
Segre embedding, blow-ups and strict transforms, and Chow's lemma. The handbook gives the
reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Math3.G13

section

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- **The set Proj and its topology.** As a set, $\operatorname{Proj} S_\bullet$ consists of
the homogeneous prime ideals $\mathfrak{p}$ of $S_\bullet$ with $S_+ \not\subseteq
\mathfrak{p}$. For a homogeneous ideal $I$ and a homogeneous element $f$ we put
$V_+(I) = \{ \mathfrak{p} : I \subseteq \mathfrak{p} \}$ and
$D_+(f) = \{ \mathfrak{p} : f \notin \mathfrak{p} \}$. The closed sets of
$\operatorname{Proj} S_\bullet$ are the sets $V_+(I)$.

In Lean: Mathlib's `ProjectiveSpectrum 𝒜` with its Zariski topology, whose closed sets are the
sets `ProjectiveSpectrum.zeroLocus 𝒜 s` by `ProjectiveSpectrum.isClosed_iff_zeroLocus`. -/
@[book "def:prj-proj"]
abbrev ProjBook : Type u := ProjectiveSpectrum 𝒜

/-- **Proj is a scheme.** Let $S_\bullet$ be a graded ring, and let $f$ and $g$ be homogeneous
of degrees $d \ge 1$ and $e \ge 1$. (1) The map $\varphi_f : D_+(f) \to \operatorname{Spec}
S_{(f)}$ is a homeomorphism. (2) It maps $D_+(fg)$ onto $D(g^d/f^e)$, and
$S_{(f)}[(g^d/f^e)^{-1}] \cong S_{(fg)}$. (3) There is a sheaf of rings $\mathcal{O}$ on
$\operatorname{Proj} S_\bullet$ with $\mathcal{O}(D_+(f)) = S_{(f)}$. With this sheaf
$\operatorname{Proj} S_\bullet$ is a scheme. The set $D_+(f)$ is an affine open set with the
ring $S_{(f)}$. The homomorphisms $S_0 \to S_{(f)}$ give a morphism $\operatorname{Proj}
S_\bullet \to \operatorname{Spec} S_0$.

In Lean: Mathlib's scheme `Proj 𝒜`, the isomorphism `Proj.basicOpenIsoSpec` of `D₊(f)` with
the spectrum of `HomogeneousLocalization.Away 𝒜 f`, the lemma `Proj.isAffineOpen_basicOpen` and
the morphism `Proj.toSpecZero`. Partial: part (2) is left out. -/
@[book "thm:prj-proj"]
theorem prj_proj {f : A} {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m) :
    Nonempty ((Proj.basicOpen 𝒜 f).toScheme ≅
      Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))) ∧
    IsAffineOpen (Proj.basicOpen 𝒜 f) ∧
    Nonempty (Proj 𝒜 ⟶ Spec (CommRingCat.of (𝒜 0))) :=
  ⟨⟨Proj.basicOpenIsoSpec 𝒜 f f_deg hm⟩, Proj.isAffineOpen_basicOpen 𝒜 f f_deg hm,
    ⟨Proj.toSpecZero 𝒜⟩⟩

/-- **Proj is separated.** (1) The morphism $\operatorname{Proj} S_\bullet \to
\operatorname{Spec} S_0$ is separated for each graded ring $S_\bullet$. (2)
$\operatorname{Proj} S_\bullet$ is quasi-compact if and only if there are finitely many
homogeneous $f_1, \dots, f_r$ of positive degree such that each homogeneous $g \in S_+$ has a
power in $(f_1, \dots, f_r)$.

In Lean: Mathlib's instance `Proj.isSeparated`. Partial: part (2) is left out. -/
@[book "prop:prj-separated"]
theorem prj_separated : IsSeparated (Proj.toSpecZero 𝒜) :=
  inferInstance

/-- **Saturation.** The **saturation of a homogeneous ideal** $I$ of $S_\bullet$ is
$I^{\mathrm{sat}} = \{ a \in S_\bullet : S_+^N a \subseteq I \text{ for some } N \ge 0 \}$.
The ideal $I$ is *saturated* if $I = I^{\mathrm{sat}}$.

In Lean: the set of the `a` with `s * a ∈ I` for all `s` in a power of the irrelevant ideal
`HomogeneousIdeal.irrelevant 𝒜`. -/
@[book "def:prj-saturation"]
def saturationBook (I : Ideal A) : Set A :=
  {a | ∃ N : ℕ, ∀ s ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ N, s * a ∈ I}

/-- **Projective space is proper.** Let $S$ be a scheme and $n \ge 0$. The morphism
$\mathbb{P}^n_S \to S$ is proper.

In Lean: Mathlib's instance that `Proj.toSpecZero 𝒜` is proper when `A` is an algebra of finite
type over `𝒜 0`. Partial: only over an affine base, for `Proj` of a graded algebra of finite
type, which contains `ℙⁿ` over a ring; Mathlib has no `ℙⁿ` over a scheme. -/
@[book "thm:prj-space-proper"]
theorem prj_space_proper [Algebra.FiniteType (𝒜 0) A] : IsProper (Proj.toSpecZero 𝒜) :=
  inferInstance

end

section

variable {σ τ : Type u} {A B : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ}
  [GradedRing 𝒜] [GradedRing ℬ]

/-- **Morphisms from homomorphisms.** Let $\varphi : S_\bullet \to T_\bullet$ be a homomorphism
of rings and $d \ge 1$ with $\varphi(S_n) \subseteq T_{dn}$ for all $n$. Let $U$ be the set of
the $\mathfrak{q} \in \operatorname{Proj} T_\bullet$ with $\varphi(S_+) \not\subseteq
\mathfrak{q}$. (1) $U$ is open, and there is exactly one morphism $\psi : U \to
\operatorname{Proj} S_\bullet$ with $\psi^{-1}(D_+(f)) = D_+(\varphi(f))$ for all homogeneous
$f$ of positive degree, given on this set by $S_{(f)} \to T_{(\varphi(f))}$. (2) If $d = 1$
and $\varphi$ is surjective, then $U = \operatorname{Proj} T_\bullet$, and $\psi$ is a closed
immersion with the image $V_+(\ker\varphi)$.

In Lean: Mathlib's `Proj.map` for a graded homomorphism with `ℬ₊ ≤ 𝒜₊.map φ`, and
`Proj.map_preimage_basicOpen`. Partial: only $d = 1$ with $U = \operatorname{Proj} T_\bullet$;
the uniqueness and part (2) are left out. -/
@[book "prop:prj-maps"]
theorem prj_maps (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ) :
    ∃ ψ : Proj ℬ ⟶ Proj 𝒜, ∀ s : A, ψ ⁻¹ᵁ Proj.basicOpen 𝒜 s = Proj.basicOpen ℬ (φ s) :=
  ⟨Proj.map φ hφ, Proj.map_preimage_basicOpen φ hφ⟩

end

end Math3.G13
