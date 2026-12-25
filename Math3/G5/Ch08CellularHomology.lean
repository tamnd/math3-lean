/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.CWComplex.Classical.Finite
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 8: Cellular homology and the Euler characteristic

This file states the two definitions of the chapter that Mathlib's CW complexes support: the
Euler characteristic of a finite CW complex, and cellular maps.

Not stated here: the degree of a map of spheres and its properties, the antipodal map, tangent
fields on spheres, local degrees, the homology of the skeleta, the cellular chain complex, the
comparison of cellular and singular homology, the cellular boundary formula, the homology of
the projective spaces and of the closed surfaces, the homotopy invariance of the Euler
characteristic, Euler's formula, the Euler characteristic of a covering, and cellular
approximation. Mathlib has no homology of spheres or of pairs, which these statements need. The
handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G5.Ch08CellularHomology`.
-/

namespace Math3.G5

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Euler characteristic of a CW complex.** Let $X$ be a finite CW complex with $c_k$ cells of
dimension $k$. The Euler characteristic of a CW complex $X$ is the integer
$\chi(X) = \sum_{k \ge 0} (-1)^k c_k = c_0 - c_1 + c_2 - \cdots$.

In Lean: the complex is a set `C` with Mathlib's instances `CWComplex C` and
`RelCWComplex.Finite C`. The type `Σ n, cell C n` of all cells is finite, and the sum runs over
it, with the sign $(-1)^n$ for a cell of dimension $n$. -/
@[book "def:cell-euler"]
noncomputable def cwEulerChar (C : Set X) [CWComplex C] [RelCWComplex.Finite C] : ℤ :=
  haveI := RelCWComplex.finite_cells_of_finite (C := C)
  haveI := Fintype.ofFinite (Σ n, RelCWComplex.cell C n)
  ∑ c : Σ n, RelCWComplex.cell C n, (-1 : ℤ) ^ c.1

/-- **Cellular map.** Let $X$ and $Y$ be CW complexes. A map $f \colon X \to Y$ is a cellular
map if $f(X^n) \subseteq Y^n$ for each $n \ge 0$.

In Lean: the complexes are sets `C` in `X` and `E` in `Y`, and the map is a function `f` that is
continuous on `C`. The skeleta are Mathlib's `skeleton C n`, which ask that `X` and `Y` are
Hausdorff spaces. -/
@[book "def:cell-cellular-map"]
def IsCellularMap [T2Space X] [T2Space Y] (C : Set X) (E : Set Y) [CWComplex C] [CWComplex E]
    (f : X → Y) : Prop :=
  ContinuousOn f C ∧
    ∀ n : ℕ, MapsTo f (RelCWComplex.skeleton C (n : ℕ∞)) (RelCWComplex.skeleton E (n : ℕ∞))

end Math3.G5
