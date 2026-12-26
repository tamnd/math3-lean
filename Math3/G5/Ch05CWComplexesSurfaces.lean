/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 5: CW complexes and the classification of surfaces

This file states the part of the chapter on CW complexes that Mathlib supports. It covers:

* CW complexes, their characteristic maps and their cells;
* the open cells and the closed sets of a CW complex;
* subcomplexes, which are CW complexes again;
* words of polygons.

Mathlib's CW complex is a closed set `C` in a space `X`, with an instance `CWComplex C`. It is
given by its cells and their characteristic maps, and the skeleta are the subcomplexes
`skeleton C n`. Most statements ask that `X` is a Hausdorff space.

Not stated here: attaching cells, the skeleta as closed subspaces, adjunction spaces, the cells of
the projective spaces and of the lens spaces, compact sets in a complex, the homotopy extension
property of a CW pair, quotients by a contractible subcomplex, finite complexes as compact Hausdorff
spaces, the infinite sphere, connected complexes, the fundamental group from the cells, the surfaces
of words, cutting and pasting, connected sums, Radó's theorem, and the classification of surfaces.
The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G5.Ch05CWComplexesSurfaces`.
-/

namespace Math3.G5

open Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- **CW complex.** A CW complex is a space $X$ with a sequence of subspaces
$X^0 \subseteq X^1 \subseteq X^2 \subseteq \cdots$, which satisfies three conditions.
1. $X^0$ is a discrete space.
2. For each $n \ge 1$, the space $X^n$ comes from $X^{n-1}$ by attaching $n$-cells
   $D^n_\alpha$, for $\alpha$ in a set $J_n$, along maps $\varphi_\alpha \colon S^{n-1} \to
   X^{n-1}$.
3. $X$ is the union of the $X^n$, and a set $F \subseteq X$ is closed exactly when
   $F \cap X^n$ is closed in $X^n$ for each $n$.
The space $X^n$ is the $n$-skeleton of $X$.

In Lean: Mathlib's class `CWComplex C` for a set `C` in a space `X`. It gives the cells of each
dimension with their characteristic maps from the closed unit ball of `Fin n → ℝ`. The open
cells are disjoint, the boundary of each cell lies in finitely many cells of lower dimension,
and a subset of `C` is closed when it meets each closed cell in a closed set. The skeleta are
Mathlib's `skeleton C n`. -/
@[book "def:cw-complex"]
abbrev CWStructure (C : Set X) : Type _ :=
  CWComplex C

/-- **Characteristic and attaching maps.** Let $X$ be a CW complex, and let $\alpha \in J_n$.
The characteristic map $\Phi_\alpha \colon D^n \to X$ of the cell $\alpha$ is the map
$D^n_\alpha \to X^n$ of the attachment, followed by the inclusion of $X^n$ in $X$. Its
restriction to $S^{n-1}$ is the attaching map $\varphi_\alpha$ of the cell. The image
$e_\alpha = \Phi_\alpha(\operatorname{int} D^n)$ is the open cell, and $\Phi_\alpha(D^n)$ is the
closed cell.

In Lean: Mathlib's `RelCWComplex.map n i`, a partial equivalence from `Fin n → ℝ` to `X` that
is continuous on the closed unit ball. The open cell, the closed cell and the image of the
sphere are `openCell n i`, `closedCell n i` and `cellFrontier n i`. -/
@[book "def:cw-characteristic-map"]
abbrev characteristicMap (C : Set X) [CWComplex C] (n : ℕ) (i : RelCWComplex.cell C n) :
    PartialEquiv (Fin n → ℝ) X :=
  RelCWComplex.map n i

/-- **Open cells and closed sets of a CW complex.** A CW complex is the disjoint union of its
open cells, and a subset of the complex is closed exactly when it meets each closed cell in a
closed set.

This theorem has no tie: the lemma of the book on the topology of a CW complex also says that each
skeleton is closed with the subspace topology, and it states the closed sets by the preimages
under the characteristic maps. -/
theorem cw_topology [T2Space X] (C : Set X) [CWComplex C] :
    (⋃ (n : ℕ) (j : RelCWComplex.cell C n), RelCWComplex.openCell n j) = C ∧
      (∀ {n m : ℕ} {i : RelCWComplex.cell C n} {j : RelCWComplex.cell C m},
        (⟨n, i⟩ : Σ n, RelCWComplex.cell C n) ≠ ⟨m, j⟩ →
          Disjoint (RelCWComplex.openCell n i) (RelCWComplex.openCell m j)) ∧
      ∀ A ⊆ C, IsClosed A ↔ ∀ n (j : RelCWComplex.cell C n),
        IsClosed (A ∩ RelCWComplex.closedCell n j) :=
  ⟨CWComplex.iUnion_openCell_eq_complex, fun h => RelCWComplex.disjoint_openCell_of_ne h,
    fun A hA => CWComplex.closed C A hA⟩

/-- **Subcomplex.** A subcomplex of a CW complex $X$ is a closed subset $A \subseteq X$ that is
a union of open cells of $X$.

In Lean: Mathlib's structure `RelCWComplex.Subcomplex C`, a closed set with a set of cells of
each dimension whose open cells have the set as their union. -/
@[book "def:cw-subcomplex"]
abbrev CWSubcomplex (C : Set X) [CWComplex C] : Type _ :=
  RelCWComplex.Subcomplex C

/-- **A subcomplex is a CW complex.** Let $A$ be a subcomplex of a CW complex $X$, and let
$A^n = A \cap X^n$. Then $A$ with the skeleta $A^n$, the cells of $X$ that lie in $A$, and their
attaching maps, is a CW complex. Its topology as a complex is the subspace topology from $X$.

In Lean: `C` is a complex in the Hausdorff space `X`, `E` is the subcomplex, and `E.I n` is the
set of its `n`-cells. There is a structure of a CW complex on the set `E`, whose `n`-cells are the
cells in `E.I n` with their characteristic maps in `C`, and so also with their attaching maps. Its
`n`-skeleton is the part of the `n`-skeleton of `C` in `E`. A complex of Mathlib is a set with the
subspace topology from `X`. -/
@[book "prop:cw-subcomplex-complex"]
theorem subcomplex_isCWComplex [T2Space X] (C : Set X) [CWComplex C]
    (E : RelCWComplex.Subcomplex C) :
    ∃ c : CWComplex (E : Set X),
      (∃ e : ∀ n, c.cell n ≃ E.I n, ∀ n i,
        c.map n i = RelCWComplex.map (C := C) n (e n i : RelCWComplex.cell C n)) ∧
      ∀ n : ℕ, (RelCWComplex.skeleton (E : Set X) n : Set X) =
        (E : Set X) ∩ (RelCWComplex.skeleton C n : Set X) := by
  refine ⟨inferInstance, ⟨fun n => Equiv.refl _, fun n i => rfl⟩, fun n => ?_⟩
  rw [← CWComplex.iUnion_openCell_eq_skeleton, ← CWComplex.iUnion_openCell_eq_skeleton]
  ext x
  simp only [mem_iUnion, mem_inter_iff, exists_prop]
  constructor
  · rintro ⟨m, hm, j, hj⟩
    exact ⟨E.openCell_subset_of_mem j.2 hj, m, hm, j.1, hj⟩
  · rintro ⟨hx, m, hm, j, hj⟩
    by_cases h : j ∈ E.I m
    · exact ⟨m, hm, ⟨j, h⟩, hj⟩
    · exact ((CWComplex.Subcomplex.disjoint_openCell_subcomplex_of_notMem E h).notMem_of_mem_left
        hj hx).elim

/-- **Word of a polygon.** A word of a polygon is a word
$w = x_1^{\varepsilon_1} \cdots x_k^{\varepsilon_k}$ with $k \ge 2$ and $\varepsilon_i = \pm 1$, in
which each letter occurs exactly twice. More generally, a family of words is a finite list of such
words, each of length at least $2$, in which each letter occurs exactly twice in all. The surface
$X_w$ of $w$ is the polygon with $k$ edges labelled by $w$, with the edges of each letter glued so
that their arrows match. For a family, take one polygon for each word and glue in the same way.

In Lean: a word is a list of pairs `(x, b)` of a letter and a sign, with `b = true` for the
exponent $1$ and `b = false` for the exponent $-1$, as in Mathlib's free groups. `IsPolygonWord`
is the condition on one word, and `IsWordFamily` the condition on a family.

Partial: The surface $X_w$ is not defined. -/
@[book "def:cw-polygon-word"]
def IsPolygonWord {α : Type*} [DecidableEq α] (w : List (α × Bool)) : Prop :=
  2 ≤ w.length ∧ ∀ x ∈ w.map Prod.fst, (w.map Prod.fst).count x = 2

/-- A family of words of polygons: each word has length at least `2`, and each letter occurs
exactly twice in all the words. -/
@[book "def:cw-polygon-word"]
def IsWordFamily {α : Type*} [DecidableEq α] (W : List (List (α × Bool))) : Prop :=
  (∀ w ∈ W, 2 ≤ w.length) ∧
    ∀ x ∈ (W.flatten).map Prod.fst, ((W.flatten).map Prod.fst).count x = 2

end Math3.G5
