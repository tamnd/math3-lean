/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 9: double complexes and filtered complexes

This file states the chapter on the spectral sequences of filtered complexes and of double
complexes. It covers:

* filtered complexes of modules.

Not stated here: the spectral sequence of a filtered complex, the first differential, the
agreement with the exact couple, bounded filtrations and filtrations that are bounded below, the
comparison of filtered complexes, the two spectral sequences of a double complex, staircases,
pages from ranks, exact lines in a half plane, resolutions in each degree, change of rings, the
Kunneth spectral sequence, and the half plane of $\mathbb{Z}/4$. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe v u

open CategoryTheory

namespace Math3.A10

/-- **Filtered complex.** A filtered complex is a complex $C$ with subcomplexes $F^pC$ for
$p \in \mathbb{Z}$ such that $F^pC \supseteq F^{p+1}C$ for all $p$. The quotient
$F^pC/F^{p+1}C$ is its layer $p$.

In Lean: a structure of this file, for complexes of modules over a ring $R$ in Mathlib's
`CochainComplex (ModuleCat R) ℤ`, with $F^pC^n$ a submodule of $C^n$ that the differential maps into
$F^pC^{n+1}$.

Partial: The layers, the bounded, bounded below and exhaustive filtrations, and the morphisms of
filtered complexes are left out. -/
@[book "def:dbcx-filtered"]
structure FilteredComplexBook (R : Type u) [Ring R] where
  /-- The complex $C$. -/
  complex : CochainComplex (ModuleCat.{v} R) ℤ
  /-- The submodule $F^pC^n$ of $C^n$. -/
  filt : ℤ → ∀ n : ℤ, Submodule R (complex.X n)
  /-- The filtration decreases: $F^{p+1}C^n \subseteq F^pC^n$. -/
  antitone : ∀ p n, filt (p + 1) n ≤ filt p n
  /-- Each $F^pC$ is a subcomplex. -/
  d_mem : ∀ p n m (x : complex.X n), x ∈ filt p n → (complex.d n m).hom x ∈ filt p m

end Math3.A10
