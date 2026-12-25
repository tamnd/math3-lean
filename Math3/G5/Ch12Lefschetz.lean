/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.BigOperators.Finprod
import Math3.Core
import Math3.G5.Ch06SingularHomology

/-!
# G5 Algebraic Topology, Chapter 12: The Lefschetz fixed point theorem

This file states the part of the chapter that Mathlib supports. It covers:

* the Lefschetz number of a map, with the rational singular homology of Mathlib;
* simplicial maps of simplicial complexes.

Not stated here: the rules for the Lefschetz number, traces on a chain complex, the Hopf trace
formula, open stars and simplicial approximation, the Lefschetz fixed point theorem and its
consequences for discs, projective spaces and spheres, the fixed points of the maps of tori and
of the cat map, maps homotopic to the identity, flows, and free actions. Mathlib has no
realization of a simplicial complex as a space with its barycentric coordinates. The handbook
gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G5.Ch12Lefschetz`.
-/

universe u

namespace Math3.G5

open CategoryTheory

/-- The rational singular homology $H_k(X; \mathbb{Q})$, a vector space over `ℚ`. -/
noncomputable abbrev rationalHomology (k : ℕ) (X : TopCat.{0}) : ModuleCat.{0} ℚ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj X

/-- The map $f_* \colon H_k(X; \mathbb{Q}) \to H_k(Y; \mathbb{Q})$ of a map $f$. -/
noncomputable abbrev rationalMap (k : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    rationalHomology k X ⟶ rationalHomology k Y :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).map f

/-- **Lefschetz number.** Let $X$ be a space whose rational homology groups $H_k(X; \mathbb{Q})$
have finite dimension and vanish for large $k$. The Lefschetz number of a map
$f \colon X \to X$ is
$L(f) = \sum_{k \ge 0} (-1)^k \operatorname{tr} ( f_* \colon H_k(X; \mathbb{Q}) \to
H_k(X; \mathbb{Q}) )$.

In Lean: the sum is the sum `∑ᶠ` of Mathlib over all `k`. For a space as in the book only
finitely many terms are not zero, and the sum is the finite sum of the book. The trace is
Mathlib's `LinearMap.trace`. -/
@[book "def:lef-number"]
noncomputable def lefschetzNumber {X : TopCat.{0}} (f : X ⟶ X) : ℚ :=
  ∑ᶠ k : ℕ, (-1 : ℚ) ^ k * LinearMap.trace ℚ (rationalHomology k X) (rationalMap k f).hom

/-- **Simplicial map.** Let $\mathcal{K}$ and $\mathcal{L}$ be finite simplicial complexes. A
simplicial map $g \colon \mathcal{K} \to \mathcal{L}$ is a map of the vertices such that
$g(s) = \{ g(v) : v \in s \}$ is a simplex of $\mathcal{L}$ for each simplex $s$ of
$\mathcal{K}$. It induces the map $|g| \colon |\mathcal{K}| \to |\mathcal{L}|$,
$x \mapsto \sum_v x_v \, e_{g(v)}$.

In Lean: the complexes are `AbstractSimplicialComplex` of Chapter 6, and `s.image g` is the set
$g(s)$. The definition does not ask that the complexes are finite.

Partial: The map $|g|$ is not defined, since the realization $|\mathcal{K}|$ is not defined. -/
@[book "def:lef-simplicial-map"]
def IsSimplicialMap {V W : Type u} [DecidableEq W] (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W) (g : V → W) : Prop :=
  ∀ s ∈ K.faces, s.image g ∈ L.faces

end Math3.G5
