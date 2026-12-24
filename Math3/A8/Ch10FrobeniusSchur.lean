/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Math3.A8.Ch03CharactersOrthogonality
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 10: the Frobenius-Schur indicator

This file states the chapter on real, complex and quaternionic representations. It covers:

* the real, complex and quaternionic types of an irreducible representation;
* the Frobenius-Schur indicator;
* real elements and real classes;
* the Schur index.

Not stated here: real characters and self-duality, the invariant forms, real forms and
quaternionic structures, the indicator theorem, the count of square roots, the involutions of
`S_n`, the count of real classes, groups of odd order and the real group algebra. The handbook
gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A8

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Real, complex and quaternionic type.** Let $V$ be an irreducible representation of $G$ over
$\mathbb{C}$ with the character $\chi$.
1. $V$ has real type if some basis of $V$ makes all the matrices $\rho(g)$ real.
2. $V$ has complex type if $\chi$ is not real valued.
3. $V$ has quaternionic type if $\chi$ is real valued and $V$ does not have real type.

In Lean: `HasRealTypeBook ρ` is part 1, with the matrices of `ρ g` in a basis of `V`.
`HasComplexTypeBook ρ` and `HasQuaternionicTypeBook ρ` are parts 2 and 3. -/
@[book "def:fsi-type"]
def HasRealTypeBook (ρ : Representation ℂ G V) : Prop :=
  ∃ b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V,
    ∀ g i j, (LinearMap.toMatrix b b (ρ g) i j).im = 0

/-- Complex type: the character is not real valued. -/
def HasComplexTypeBook (ρ : Representation ℂ G V) : Prop :=
  ∃ g, (ρ.character g).im ≠ 0

/-- Quaternionic type: the character is real valued, and `V` does not have real type. -/
def HasQuaternionicTypeBook (ρ : Representation ℂ G V) : Prop :=
  (∀ g, (ρ.character g).im = 0) ∧ ¬ HasRealTypeBook ρ

/-- **Frobenius-Schur indicator.** Let $\chi$ be a character of $G$. Its Frobenius-Schur
indicator is $\nu(\chi) = \frac{1}{|G|}\sum_{g \in G}\chi(g^2)$.

In Lean: the formula, for a function `χ : G → ℂ`. -/
@[book "def:fsi-indicator"]
noncomputable def indicatorBook [Fintype G] (χ : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g, χ (g ^ 2)

/-- **Real class.** An element $g \in G$ is a real element if $g$ is conjugate to $g^{-1}$. A
conjugacy class is a real class if it contains the inverses of its elements.

In Lean: `IsRealElementBook g` is the first sentence, and `IsRealClassBook c` is the second. -/
@[book "def:fsi-real-class"]
def IsRealElementBook (g : G) : Prop :=
  IsConj g g⁻¹

/-- A real class: a conjugacy class that contains the inverses of its elements. -/
def IsRealClassBook (c : ConjClasses G) : Prop :=
  ∀ g : G, ConjClasses.mk g = c → ConjClasses.mk g⁻¹ = c

/-- **Schur index.** Let $\chi$ be an irreducible character of $G$, and let
$F \subseteq \mathbb{C}$ be a field that contains all the values of $\chi$. The Schur index
$m_F(\chi)$ is the least $m \ge 1$ such that $m\chi$ is the character of a representation over
$F$.

In Lean: the least `m ≥ 1` for which some representation of `G` over `F` on a space `Fin d → F`
has the character $m\chi$. Every finite dimensional representation over `F` is equivalent to one
on such a space. -/
@[book "def:fsi-schur-index"]
noncomputable def schurIndexBook (F : Subfield ℂ) (χ : G → ℂ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∃ (d : ℕ) (ρ : Representation F G (Fin d → F)),
    ∀ g, ((ρ.character g : F) : ℂ) = m * χ g}

end Math3.A8
