/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import Math3.Core
import Math3.D2.Ch01Involutions

/-!
# D2 Chapter 12: Lagrange Inversion

The statements of Chapter 12 of D2 Combinatorics. A formal power series over `K` is Mathlib's
`PowerSeries K`, and the composition `F(G(x))` is `F.subst G`. The compositional inverse comes
from Mathlib's `PowerSeries.substInvOfIsUnit`.

These statements are not stated here: the equation `T = x φ(T)` in `thm:lgi-unique-solution`, the
iteration `prop:lgi-iteration`, the Lagrange inversion formulas `thm:lgi-lagrange-inversion` and
`thm:lgi-lagrange-powers`, the residues `prop:lgi-residue`, the words of forests
`prop:lgi-lukasiewicz`, the counts of trees `thm:lgi-plane-trees-degrees`, `thm:lgi-fuss-catalan`,
`thm:lgi-rooted-labelled`, `thm:lgi-cayley`, `thm:lgi-forests` and `thm:lgi-labelled-degrees`, the
Lagrange-Bürmann formula `thm:lgi-burmann`, the mappings `cor:lgi-mappings`, Abel's identity
`thm:lgi-abel`, the Lambert function `prop:lgi-lambert`, and Dwass's formula `thm:lgi-dwass`.
-/

namespace Math3.D2

open PowerSeries

/-! ### Compositional inverses -/

/-- Let `F` be a formal power series with `F(0) = 0`. A formal power series `G` with `G(0) = 0`
and `F(G(x)) = x` is a compositional inverse of `F`. -/
@[book "def:lgi-compositional-inverse"]
def IsCompositionalInverseBook {K : Type*} [CommRing K] (F G : PowerSeries K) : Prop :=
  constantCoeff G = 0 ∧ F.subst G = X

/-- Let `F` be a formal power series with `F(0) = 0` and `f_1 ≠ 0`. Then exactly one series `G`
with `G(0) = 0` satisfies `F(G(x)) = x`. It also satisfies `G(F(x)) = x`.

In Lean: part 2, over a field `K`.

Partial: Part 1, that the equation `T = x φ(T)` has exactly one solution with `T(0) = 0`, is left
out. -/
theorem unique_solution_book {K : Type*} [Field K] (F : PowerSeries K)
    (hF : constantCoeff F = 0) (h1 : coeff 1 F ≠ 0) :
    (∃! G : PowerSeries K, IsCompositionalInverseBook F G) ∧
      ∀ G, IsCompositionalInverseBook F G → G.subst F = X := by
  have hu : IsUnit (coeff 1 F) := h1.isUnit
  refine ⟨⟨F.substInvOfIsUnit hu, ⟨constantCoeff_substInvOfIsUnit F hu,
    F.subst_substInvOfIsUnit_right hF hu⟩, fun Q hQ => ?_⟩, fun Q hQ => ?_⟩
  · exact F.eq_substInvOfIsUnit_of_subst_eq_X hF hu (HasSubst.of_constantCoeff_zero' hQ.1) hQ.2
  · exact F.subst_eq_X_of_subst_eq_X hF hu (HasSubst.of_constantCoeff_zero' hQ.1) hQ.2

/-! ### Plane trees -/

/- The plane trees are `PlaneTreeBook` of Chapter 1. -/

mutual

/-- The Łukasiewicz word of a plane tree is the sequence of the numbers of children of its nodes,
in preorder. The word of a sequence of plane trees, a plane forest, is the concatenation of the
words of its trees. -/
@[book "def:lgi-lukasiewicz-word"]
def lukasiewiczBook : PlaneTreeBook → List ℕ
  | .node cs => cs.length :: forestWordBook cs

/-- The Łukasiewicz word of a plane forest: the concatenation of the words of its trees. -/
@[book "def:lgi-lukasiewicz-word"]
def forestWordBook : List PlaneTreeBook → List ℕ
  | [] => []
  | t :: ts => lukasiewiczBook t ++ forestWordBook ts

end

/-! ### Fuss-Catalan numbers -/

/-- For `m ≥ 1` and `n ≥ 0`, the Fuss-Catalan number is `C^{(m)}_n = binom(mn, n) / ((m-1)n + 1)`.
-/
@[book "def:lgi-fuss-catalan"]
def fussCatalanBook (m n : ℕ) : ℚ :=
  (((m - 1) * n + 1 : ℕ) : ℚ)⁻¹ * (m * n).choose n

end Math3.D2
