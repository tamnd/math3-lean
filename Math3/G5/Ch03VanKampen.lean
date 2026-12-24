/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 3: The Seifert-van Kampen theorem

This file states the algebra of the chapter on the theorem of Seifert and van Kampen. It covers:

* the free product of a family of groups, its reduced words and its universal property;
* the amalgamated free product of two groups over a third.

Not stated here: the presentation of an amalgamated product, the theorem of Seifert and van
Kampen, the group of a wedge, graphs, maximal trees and bouquets of circles, the group of a graph,
attached cells and glued polygons, the space of a group, the groups of the surfaces, the
abelianization of a presentation, and the complements of a circle and of the trefoil. The
handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G5.Ch03VanKampen`.
-/

namespace Math3.G5

open Monoid

/-! ### Free products -/

section FreeProduct

variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]

/-- **Free product.** Let $(G_\alpha)_{\alpha \in A}$ be a family of groups, with the $G_\alpha$
taken disjoint. The free product $\mathop{\ast}_{\alpha} G_\alpha$ is the set of reduced words,
with the product $u \cdot v = \operatorname{red}(u v)$, the reduced form of the joined word
$u v$. For two groups we write $G \ast H$.

In Lean: Mathlib's `Monoid.CoprodI G`, the quotient of the free monoid on the letters by the
relations of the groups. By `Monoid.CoprodI.Word.equiv` it is in bijection with the reduced
words; see `freeProduct_reduced_words`. For two groups, Mathlib has `G ∗ H`. -/
@[book "def:svk-free-product"]
abbrev FreeProduct : Type _ :=
  CoprodI G

/-- **The free product is a group.** Each word has exactly one reduced form. The free product
$\mathop{\ast}_{\alpha} G_\alpha$ is a group, with the identity $()$ and with
$(g_1, \dots, g_m)^{-1} = (g_m^{-1}, \dots, g_1^{-1})$. For each $\alpha$ the map
$\iota_\alpha \colon G_\alpha \to \mathop{\ast}_{\beta} G_\beta$ with $\iota_\alpha(g) = (g)$ for
$g \neq 1$ and $\iota_\alpha(1) = ()$ is an injective homomorphism.

In Lean: the group structure is Mathlib's instance on `Monoid.CoprodI G`. The statement gives the
bijection with the reduced words, `Monoid.CoprodI.Word`, and the injective maps `of`.

Partial: The formula for the inverse of a reduced word is not stated. -/
@[book "prop:svk-reduced-words"]
theorem freeProduct_reduced_words :
    Nonempty (FreeProduct G ≃ CoprodI.Word G) ∧
      ∀ i, Function.Injective (CoprodI.of : G i →* FreeProduct G) := by
  classical
  exact ⟨⟨CoprodI.Word.equiv⟩, fun i => CoprodI.of_injective i⟩

/-- **The universal property.** Let $H$ be a group, and let
$\varphi_\alpha \colon G_\alpha \to H$ be a homomorphism for each $\alpha$. There is exactly one
homomorphism $\varphi \colon \mathop{\ast}_{\alpha} G_\alpha \to H$ with
$\varphi \circ \iota_\alpha = \varphi_\alpha$ for each $\alpha$. -/
@[book "thm:svk-free-product-universal"]
theorem freeProduct_universal {H : Type*} [Group H] (φ : ∀ i, G i →* H) :
    ∃! ψ : FreeProduct G →* H, ∀ i, ψ.comp CoprodI.of = φ i :=
  ⟨CoprodI.lift φ, fun i => CoprodI.lift_comp_of φ i, fun ψ hψ =>
    CoprodI.ext_hom _ _ fun i => by rw [hψ i, CoprodI.lift_comp_of]⟩

end FreeProduct

/-! ### Amalgamated products -/

/-- **Amalgamated product.** Let $i_1 \colon H \to G_1$ and $i_2 \colon H \to G_2$ be
homomorphisms. Let $N$ be the normal closure in $G_1 \ast G_2$ of the elements
$i_1(h)\, i_2(h)^{-1}$ for $h \in H$. The amalgamated free product of $G_1$ and $G_2$ over $H$ is
$G_1 \ast_H G_2 = (G_1 \ast G_2) / N$.

In Lean: `G₁ ∗ G₂` is Mathlib's `Monoid.Coprod G₁ G₂`. -/
@[book "def:svk-amalgam"]
abbrev Amalgam {H G₁ G₂ : Type*} [Group H] [Group G₁] [Group G₂] (i₁ : H →* G₁) (i₂ : H →* G₂) :
    Type _ :=
  Monoid.Coprod G₁ G₂ ⧸ Subgroup.normalClosure
    (Set.range fun h : H => Monoid.Coprod.inl (i₁ h) * (Monoid.Coprod.inr (i₂ h))⁻¹)

end Math3.G5
