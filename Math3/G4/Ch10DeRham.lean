/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Math3.G4.Ch09IntegrationStokes

/-!
# G4 Manifolds, Chapter 10: De Rham cohomology

This file states two results of the chapter on de Rham cohomology:

* the fundamental theorem of algebra;
* good covers.

Not stated here: the de Rham groups, the group in degree zero, induced maps, the circle, the
homotopy operator, the homotopy formula, homotopy invariance, the Poincaré lemma, exactness, the
connecting map, the Mayer-Vietoris sequence, the cohomology of the spheres, of the torus and of
the projective spaces, Betti numbers, invariant classes, the top degree cohomology, the degree of a
map and its count, the antipodal map, the hairy ball theorem, de Rham's theorem, Poincaré duality
and the two Euler characteristics. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G4.Ch10DeRham`.
-/

namespace Math3.G4

open Set Polynomial
open scoped Manifold ContDiff

/-- **Fundamental theorem of algebra.** Each complex polynomial
$p(z) = z^n + c_{n-1} z^{n-1} + \dots + c_0$ with $n \ge 1$ has a root.

In Lean: the coefficients are `c : Fin n → ℂ`. The proof uses Mathlib's `Complex.exists_root`. -/
@[book "prop:drc-fundamental-algebra"]
theorem fundamental_algebra {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℂ) :
    ∃ z : ℂ, z ^ n + ∑ i : Fin n, c i * z ^ (i : ℕ) = 0 := by
  have hlt : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).degree < (X ^ n : ℂ[X]).degree := by
    rw [degree_X_pow]
    exact degree_sum_fin_lt c
  have hdeg : 0 < (X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)).degree := by
    rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
    exact_mod_cast hn
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  refine ⟨z, ?_⟩
  rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_finset_sum] at hz
  simp only [eval_mul, eval_C, eval_pow, eval_X] at hz
  exact hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Good cover.** A good cover of a manifold $M$ of dimension $n$ is an open cover
$\{U_\alpha\}$ of $M$ in which each nonempty finite intersection
$U_{\alpha_1} \cap \dots \cap U_{\alpha_r}$ is diffeomorphic to $\mathbb{R}^n$.

In Lean: `ℝ^n` is the model space `E` of `M`, with its structure `𝓘(ℝ, E)` of a manifold. Each
nonempty finite intersection is an open subset `V` of `M`, a manifold as in Mathlib, and there is
a diffeomorphism from `V` onto `E`. -/
@[book "def:drc-good-cover"]
def IsGoodCover (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] {ι : Type*} (U : ι → Set M) :
    Prop :=
  (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = univ ∧
    ∀ (s : Finset ι) (V : TopologicalSpace.Opens M), s.Nonempty → (V : Set M) = ⋂ i ∈ s, U i →
      (V : Set M).Nonempty → Nonempty (V ≃ₘ^∞⟮I, 𝓘(ℝ, E)⟯ E)

end Math3.G4
