/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.G3.Ch06GaussCurvature

/-!
# G3 Chapter 10: the global Gauss-Bonnet theorem

This module states and proves the results of Chapter 10 of the volume G3.

* The Euler characteristic of a triangulation, and the moves of refinement that keep it.
* The total curvature of a compact surface of genus `g`, from the Gauss-Bonnet theorem.
* The discrete Gauss-Bonnet theorem, the theorem of Descartes, and the algorithm of the Euler
  characteristic and the total angle defect of a mesh.

Not stated here: regular regions and triangulations (`def:ggb-regular-region`,
`def:ggb-triangulation`) and their existence (`thm:ggb-triangulations-exist`), the formula of
Euler for convex polyhedra (`thm:ggb-euler-polyhedra`), the Gauss-Bonnet theorems
(`thm:ggb-gauss-bonnet-region`, `thm:ggb-gauss-bonnet`), the invariance of the Euler
characteristic (`thm:ggb-chi-invariant`), the torus and the sphere (`prop:ggb-torus-total`),
gluing (`lem:ggb-gluing`), handles and genus (`def:ggb-genus`), the classification of compact
surfaces (`thm:ggb-classification`), surfaces with `K > 0` (`prop:ggb-positive-sphere`,
`prop:ggb-closed-geodesics-meet`), the index of a zero and its properties (`def:ggb-index`,
`lem:ggb-index-region`, `prop:ggb-index-independent`), the theorem of Poincaré and Hopf
(`thm:ggb-poincare-hopf`) and the hairy ball theorem (`thm:ggb-hairy-ball`). The proposition
`prop:ggb-genus-chi` is stated for its formula of the total curvature.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G3

open Real

/-! ### The Euler characteristic -/

/-- Euler characteristic: let `T` be a triangulation of a regular region `R` with `V` vertices,
`E` edges and `F` triangles. The Euler characteristic of `T` is the integer `χ(T) = V - E + F`.

In Lean: as a function of the three numbers. -/
@[book "def:ggb-euler-characteristic"]
def ggbEuler (V E F : ℤ) : ℤ := V - E + F

/-- Refinement does not change the Euler characteristic: let `T` be a triangulation of a regular
region `R`, and let `T'` be a triangulation of `R` obtained from `T` by one of these moves: a new
point inside a triangle, joined to its three vertices; a new point inside an edge between two
triangles, joined to the two vertices opposite the edge; a new point inside an edge on the
boundary of `R`, joined to the vertex opposite the edge. Then `χ(T') = χ(T)`. So each
triangulation obtained from `T` by finitely many moves has the Euler characteristic of `T`.

In Lean: the first two moves add one vertex, three edges and two triangles, and the third move
adds one vertex, two edges and one triangle.

Partial: The triangulations and the moves themselves are left out, only the change of the three
numbers is there. -/
theorem ggb_refinement (V E F : ℤ) :
    ggbEuler (V + 1) (E + 3) (F + 2) = ggbEuler V E F ∧
      ggbEuler (V + 1) (E + 2) (F + 1) = ggbEuler V E F := by
  refine ⟨?_, ?_⟩
  · unfold ggbEuler
    ring
  · unfold ggbEuler
    ring

/-- Genus and Euler characteristic: a compact connected surface of genus `g` has
`χ(S) = 2 - 2g`. So its genus is determined by `S`, and `∬_S K dA = 4π(1 - g)`.

In Lean: the last formula, from the global Gauss-Bonnet theorem `∬_S K dA = 2πχ(S)` and
`χ(S) = 2 - 2g`.

Partial: The claim `χ(S) = 2 - 2g` and that the genus is determined by `S` are left out. -/
theorem ggb_genus_total (g : ℤ) (χ total : ℝ) (hgb : total = 2 * π * χ) (hχ : χ = 2 - 2 * g) :
    total = 4 * π * (1 - g) := by
  rw [hgb, hχ]
  ring

/-! ### Meshes -/

/-- The discrete Gauss-Bonnet theorem: let `M` be a closed mesh with `V` vertices, `E` edges and
`F` triangles, and let `D_1, ..., D_V` be its angle defects. Then `Σ D_i = 2π(V - E + F)`.

In Lean: `θ_i` is the sum of the angles at the vertex `i`, so that `D_i = 2π - θ_i`. The angles of
each triangle add up to `π`, so `Σ θ_i = πF`, and a closed mesh has `3F = 2E`.

Partial: There is no mesh here. That the angles of the triangles add up to `πF` and that a
closed mesh has `3F = 2E` are hypotheses. -/
@[book "thm:ggb-discrete-gauss-bonnet"]
theorem ggb_discrete_gauss_bonnet (V E F : ℕ) (D θ : Fin V → ℝ) (hD : ∀ i, D i = 2 * π - θ i)
    (hθ : ∑ i, θ i = π * F) (hEF : 3 * F = 2 * E) :
    ∑ i, D i = 2 * π * ((V : ℝ) - E + F) := by
  have h : (3 * F : ℝ) = 2 * E := by exact_mod_cast hEF
  simp only [hD, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hθ]
  linear_combination (-π) * h

/-- Descartes's theorem: the angle defects of a convex polyhedron add up to `4π`.

In Lean: the count for a closed mesh with `V - E + F = 2`, as for the triangulated surface of a
convex polyhedron by the formula of Euler.

Partial: The formula of Euler and the mesh of a convex polyhedron are hypotheses, so the theorem for
a convex polyhedron is left out. -/
theorem ggb_descartes (V E F : ℕ) (D θ : Fin V → ℝ) (hD : ∀ i, D i = 2 * π - θ i)
    (hθ : ∑ i, θ i = π * F) (hEF : 3 * F = 2 * E) (hχ : (V : ℤ) - E + F = 2) :
    ∑ i, D i = 4 * π := by
  have h : ((V : ℝ) - E + F) = 2 := by exact_mod_cast hχ
  rw [ggb_discrete_gauss_bonnet V E F D θ hD hθ hEF, h]
  ring

/-- Euler characteristic and total defect of a mesh: the input is a mesh, with the vertices `x_i`
and the triangles. For each triangle and each of its three edges `{i, j}`, written with `i < j`,
add `1` to a count for `{i, j}`. The mesh is closed if every count is `2`. The number `E` is the
number of edges with a count. Return `χ = V - E + F`, and the sum of the angle defects `D_i` of
`alg:gcv-discrete`. For a closed mesh, check that `|Σ_i D_i - 2πχ|` is `0` up to rounding.

In Lean: the triple of `χ`, `Σ D_i` and the test that the mesh is closed, for steps 1 to 3. The
check of step 4 is `ggbDiscreteCheck`, and the theorem behind it is
`ggb_discrete_gauss_bonnet`. -/
@[book "alg:ggb-discrete"]
noncomputable def ggbDiscreteAlg {n : ℕ} (X : Fin n → Fin 3 → ℝ)
    (T : List (Fin n × Fin n × Fin n)) : ℤ × ℝ × Bool :=
  let edges := T.flatMap fun c =>
    [(min c.1 c.2.1, max c.1 c.2.1), (min c.2.1 c.2.2, max c.2.1 c.2.2),
      (min c.1 c.2.2, max c.1 c.2.2)]
  ((n : ℤ) - edges.dedup.length + T.length, ∑ l, (gcvDiscreteAlg X T l).1,
    edges.all fun e => edges.count e = 2)

/-- Step 4 of the Euler characteristic and total defect of a mesh: for a closed mesh, check that
`|Σ_i D_i - 2πχ|` is `0` up to rounding.

In Lean: the rounding bound is `ε`. The check is true when the mesh is closed and
`|Σ_i D_i - 2πχ| ≤ ε`, with `χ` and `Σ_i D_i` from `ggbDiscreteAlg`. -/
@[book "alg:ggb-discrete"]
noncomputable def ggbDiscreteCheck {n : ℕ} (X : Fin n → Fin 3 → ℝ)
    (T : List (Fin n × Fin n × Fin n)) (ε : ℝ) : Bool :=
  let r := ggbDiscreteAlg X T
  r.2.2 && decide (|r.2.1 - 2 * π * (r.1 : ℝ)| ≤ ε)

end Math3.G3
