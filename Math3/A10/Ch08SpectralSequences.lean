/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 8: spectral sequences

This file states the chapter on spectral sequences. It covers:

* spectral sequences, their pages, differentials and morphisms.

Not stated here: cycles and boundaries inside the first page, the limit in the first quadrant,
exact couples and the derived couple, explicit pages, filtered complexes over a field,
convergence, edge morphisms, the comparison theorem, the five-term exact sequence, two rows
and two columns, extension problems, and spectral sequences with products. The handbook gives
the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe v u

open CategoryTheory

namespace Math3.A10

/-- **Spectral sequence.** A spectral sequence in $\mathcal{A}$ that starts at $a \geq 0$
consists of the following data for each integer $r \geq a$: a bigraded object $E_r$, the page
$r$ of the spectral sequence; morphisms
$d_r\colon E_r^{p,q} \to E_r^{p+r,\,q-r+1}$ for all $p$ and $q$, with $d_rd_r = 0$; and
isomorphisms from the cohomology of $E_r$ to $E_{r+1}$. A morphism $f\colon E \to E'$ of
spectral sequences is a family of morphisms $f_r\colon E_r^{p,q} \to E_r'^{p,q}$ that commute
with the $d_r$, such that $f_{r+1}$ is the morphism that $f_r$ induces on cohomology.

In Lean: Mathlib's `CohomologicalSpectralSequence C a`. The page `E.page r` is a homological
complex on $\mathbb{Z} \times \mathbb{Z}$ of the shape `ComplexShape.up' (r, 1 - r)`, so its
differential has the bidegree $(r, 1 - r)$, and `E.iso r r' pq` identifies the homology of the
page $r$ with the page $r' = r + 1$. The morphisms are `SpectralSequence.Hom`, and these form a
category. The case $a = 2$ is `E₂CohomologicalSpectralSequence C`. -/
@[book "def:spsq-spectral-sequence"]
abbrev SpectralSequenceBook (C : Type u) [Category.{v} C] [Abelian C] (a : ℤ) :=
  CohomologicalSpectralSequence C a

end Math3.A10
