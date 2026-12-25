/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Math3.Core
import Math3.G5.Ch01Homotopy

/-!
# G5 Algebraic Topology, Chapter 7: Exact sequences and excision

This file states the part of the chapter that Mathlib supports. It covers:

* the long exact sequence in homology of a short exact sequence of chain complexes, and its
  naturality;
* the five lemma;
* good pairs.

Not stated here: relative homology, the sequences of a pair and of a triple, excision,
barycentric subdivision, small chains, the quotients of good pairs, the pair of a simplex and
its boundary, the comparison for pairs, the suspension, the homology of spheres, Brouwer's fixed
point theorem, invariance of dimension, the Mayer-Vietoris sequence, local homology, the
boundary of a manifold, the complements of discs and spheres, the Jordan-Brouwer separation
theorem, and invariance of domain. Mathlib has the singular homology of a space, but not the
homology of a pair, excision or the homology of spheres. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G5.Ch07ExactSequencesExcision`.
-/

universe u

namespace Math3.G5

open CategoryTheory HomologicalComplex

/-- **Long exact sequence in homology.** Let
$0 \to A_\bullet \xrightarrow{i} B_\bullet \xrightarrow{j} C_\bullet \to 0$ be a short exact
sequence of chain complexes.
1. The sequence
   $\cdots \to H_n(A_\bullet) \xrightarrow{i_*} H_n(B_\bullet) \xrightarrow{j_*} H_n(C_\bullet)
   \xrightarrow{\partial} H_{n-1}(A_\bullet) \xrightarrow{i_*} H_{n-1}(B_\bullet) \to \cdots$
   is exact.
2. The sequence is natural. Let $0 \to A'_\bullet \to B'_\bullet \to C'_\bullet \to 0$ be a
   second short exact sequence, and let $\alpha$, $\beta$ and $\gamma$ be chain maps from the
   first to the second sequence with $\beta i = i' \alpha$ and $\gamma j = j' \beta$. Then
   $\beta_* i_* = i'_* \alpha_*$, $\gamma_* j_* = j'_* \beta_*$ and
   $\alpha_* \partial = \partial' \gamma_*$.

In Lean: the short exact sequence is a short exact `ShortComplex` of chain complexes of abelian
groups, and the map $\partial$ from degree `i` to degree `j = i - 1` is Mathlib's
`ShortComplex.ShortExact.δ`. Part 1 is exactness at the three places, and part 2 is for a
morphism `φ` of short complexes, whose maps are `φ.τ₁`, `φ.τ₂` and `φ.τ₃`. -/
@[book "thm:exc-long-exact"]
theorem homology_long_exact {S S' : ShortComplex (ChainComplex AddCommGrpCat.{u} ℤ)}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S') (i j : ℤ) (hij : j + 1 = i) :
    ((ShortComplex.mk (homologyMap S.f i) (homologyMap S.g i)
          (by rw [← homologyMap_comp, S.zero, homologyMap_zero])).Exact ∧
        (ShortComplex.mk (homologyMap S.g i) (hS.δ i j hij) (hS.comp_δ i j hij)).Exact ∧
        (ShortComplex.mk (hS.δ i j hij) (homologyMap S.f j) (hS.δ_comp i j hij)).Exact) ∧
      homologyMap S.f i ≫ homologyMap φ.τ₂ i = homologyMap φ.τ₁ i ≫ homologyMap S'.f i ∧
      homologyMap S.g i ≫ homologyMap φ.τ₃ i = homologyMap φ.τ₂ i ≫ homologyMap S'.g i ∧
      hS.δ i j hij ≫ homologyMap φ.τ₁ j = homologyMap φ.τ₃ i ≫ hS'.δ i j hij := by
  refine ⟨⟨hS.homology_exact₂ i, hS.homology_exact₃ i j hij, hS.homology_exact₁ i j hij⟩,
    ?_, ?_, HomologySequence.δ_naturality φ hS hS' i j hij⟩
  · rw [← homologyMap_comp, ← homologyMap_comp, φ.comm₁₂]
  · rw [← homologyMap_comp, ← homologyMap_comp, φ.comm₂₃]

/-- **The five lemma.** Let $A_1 \to A_2 \to A_3 \to A_4 \to A_5$, with the maps
$\alpha_1, \ldots, \alpha_4$, and $B_1 \to B_2 \to B_3 \to B_4 \to B_5$, with the maps
$\beta_1, \ldots, \beta_4$, be exact sequences of abelian groups, and let
$f_k \colon A_k \to B_k$ be homomorphisms with $f_{k+1} \alpha_k = \beta_k f_k$ for
$k = 1, \dots, 4$. In this situation, if $f_1$ is onto, $f_2$ and $f_4$ are isomorphisms and
$f_5$ is injective, then $f_3$ is an isomorphism.

In Lean: `Function.Exact f g` says that the image of `f` is the kernel of `g`. An isomorphism of
groups is a bijective homomorphism. The proof is Mathlib's five lemma
`AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective`. -/
@[book "prop:exc-five-lemma"]
theorem five_lemma {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄] [AddCommGroup B₅]
    (α₁ : A₁ →+ A₂) (α₂ : A₂ →+ A₃) (α₃ : A₃ →+ A₄) (α₄ : A₄ →+ A₅)
    (β₁ : B₁ →+ B₂) (β₂ : B₂ →+ B₃) (β₃ : B₃ →+ B₄) (β₄ : B₄ →+ B₅)
    (f₁ : A₁ →+ B₁) (f₂ : A₂ →+ B₂) (f₃ : A₃ →+ B₃) (f₄ : A₄ →+ B₄) (f₅ : A₅ →+ B₅)
    (hα₁ : Function.Exact α₁ α₂) (hα₂ : Function.Exact α₂ α₃) (hα₃ : Function.Exact α₃ α₄)
    (hβ₁ : Function.Exact β₁ β₂) (hβ₂ : Function.Exact β₂ β₃) (hβ₃ : Function.Exact β₃ β₄)
    (h₁ : f₂.comp α₁ = β₁.comp f₁) (h₂ : f₃.comp α₂ = β₂.comp f₂)
    (h₃ : f₄.comp α₃ = β₃.comp f₃) (h₄ : f₅.comp α₄ = β₄.comp f₄)
    (hf₁ : Function.Surjective f₁) (hf₂ : Function.Bijective f₂) (hf₄ : Function.Bijective f₄)
    (hf₅ : Function.Injective f₅) :
    Function.Bijective f₃ :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective α₁ α₂ α₃ α₄
    β₁ β₂ β₃ β₄ f₁ f₂ f₃ f₄ f₅ h₁.symm h₂.symm h₃.symm h₄.symm hα₁ hα₂ hα₃ hβ₁ hβ₂ hβ₃
    hf₁ hf₂ hf₄ hf₅

/-- **Good pair.** A pair $(X, A)$ is a **good pair** if $A$ is a nonempty closed subspace of
$X$ and a deformation retract of a closed set $V$ whose interior contains $A$.

In Lean: the deformation retraction is a `DeformationRetraction` of the subspace `V` onto the
points of `V` that lie in `A`. -/
@[book "def:exc-good-pair"]
def IsGoodPair {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ ∃ V : Set X, IsClosed V ∧ A ⊆ interior V ∧
    Nonempty (DeformationRetraction ((↑) ⁻¹' A : Set V))

end Math3.G5
