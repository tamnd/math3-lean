/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# G12 Lie Groups, Chapter 12: Lattices

Lattices in a group, the Siegel set, the space of unimodular lattices and the equation
`x² + y² = 3z²`.

Not stated here: the modular function of a group with a lattice, the volume of a set of
representatives, the Haar measure in the coordinates `KAN`, Hermite's bound, the best lattices,
Dirichlet's theorem with the factor `1/√3` and the length `ℓ(Λ)` of a shortest vector. The
other statements of the chapter carry a reason in the handbook. The Lean exercise of the
chapter, on the equation `x² + y² = 3z²`, is in `Math3.Exercises.G12.Ch12Lattices`.
-/

namespace Math3.G12

open MeasureTheory
open scoped ENNReal

/-- **Definition (lattice in a Lie group).** A discrete subgroup `Γ` of a Lie group `G` is a
lattice in `G` if `G/Γ` has a `G`-invariant Radon measure `λ` with `0 < λ(G/Γ) < ∞`. The lattice
is cocompact if `G/Γ` is compact.

In Lean: for a topological group `G` and a measurable structure on `G/Γ`, which is meant to be
the Borel one. A Radon measure of finite mass is a regular measure. The cocompact case is
`IsCocompactLattice` below. -/
@[book "def:mahl-lattice"]
def IsLatticeIn {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
    [MeasurableSpace (G ⧸ Γ)] : Prop :=
  DiscreteTopology Γ ∧ ∃ ν : Measure (G ⧸ Γ), ν.Regular ∧ SMulInvariantMeasure G (G ⧸ Γ) ν ∧
    0 < ν Set.univ ∧ ν Set.univ < ∞

/-- A cocompact lattice: a lattice `Γ` with a compact quotient `G/Γ`. -/
def IsCocompactLattice {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
    [MeasurableSpace (G ⧸ Γ)] : Prop :=
  IsLatticeIn Γ ∧ CompactSpace (G ⧸ Γ)

/-- **Definition (Siegel set).** The Siegel set of `SL(n, ℝ)` is the set `𝔖` of the products
`g = kan` with `k ∈ K`, `a ∈ A`, `n ∈ N` and `aᵢ/aᵢ₊₁ ≤ 2/√3` for `1 ≤ i < n` and
`|nᵢⱼ| ≤ 1/2` for `i < j`.

In Lean: `K = SO(n)`, `A` is the group of the diagonal matrices with positive entries and the
determinant `1`, and `N` is the group of the upper triangular matrices with `1` on the
diagonal. -/
@[book "def:mahl-siegel-set"]
def siegelSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {g | ∃ k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∃ a : Fin n → ℝ,
    ∃ u : Matrix (Fin n) (Fin n) ℝ, (∀ i, 0 < a i) ∧ ∏ i, a i = 1 ∧
      (∀ i j, j < i → u i j = 0) ∧ (∀ i, u i i = 1) ∧
      (∀ i j : Fin n, (j : ℕ) = i + 1 → a i / a j ≤ 2 / √3) ∧ (∀ i j, i < j → |u i j| ≤ 1 / 2) ∧
        g = k * Matrix.diagonal a * u}

/-- **Definition (space of lattices).** The space of unimodular lattices is
`X_n = SL(n, ℝ)/SL(n, ℤ)`. The point `g SL(n, ℤ)` is the lattice `gℤⁿ`.

In Lean: the quotient of `SL(n, ℝ)` by the image of `SL(n, ℤ)`.

Partial: the length `ℓ(Λ)` of a shortest nonzero vector of `Λ` is not defined here. -/
@[book "def:mahl-space-of-lattices"]
abbrev SpaceOfLattices (n : ℕ) : Type :=
  Matrix.SpecialLinearGroup (Fin n) ℝ ⧸
    (Matrix.SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)).range

private theorem three_dvd {x y z : ℤ} (h : x ^ 2 + y ^ 2 = 3 * z ^ 2) :
    x % 3 = 0 ∧ y % 3 = 0 := by
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have h' : (x ^ 2 + y ^ 2) % 3 = 0 := by rw [h]; exact Int.mul_emod_right 3 _
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, hx, hy] at h' ⊢

private theorem descent (n : ℕ) :
    ∀ x y z : ℤ, z.natAbs ≤ n → x ^ 2 + y ^ 2 = 3 * z ^ 2 → z = 0 := by
  induction n with
  | zero => intro x y z hz _; omega
  | succ n ih =>
    intro x y z hz h
    obtain ⟨hx, hy⟩ := three_dvd h
    obtain ⟨a, rfl⟩ := Int.dvd_of_emod_eq_zero hx
    obtain ⟨b, rfl⟩ := Int.dvd_of_emod_eq_zero hy
    have hz3 : z % 3 = 0 := by
      have h2 : (z ^ 2) % 3 = 0 := by
        rw [show z ^ 2 = 3 * (a ^ 2 + b ^ 2) by linarith]; exact Int.mul_emod_right 3 _
      have hc : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
      rcases hc with hc | hc | hc <;> simp [pow_two, Int.mul_emod, hc] at h2 ⊢
    obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero hz3
    have hc : c = 0 := ih a b c (by omega) (by linarith)
    omega

/-- **Lemma (an equation with no solution).** If `x, y, z` are integers with `x² + y² = 3z²`,
then `x = y = z = 0`.

In Lean: `3` divides `x` and `y`, since a square leaves the remainder `0` or `1` on division by
`3`. Then `3` divides `z`, and `(x/3, y/3, z/3)` is a solution. An induction on a bound for `|z|`
gives `z = 0`, and then `x² + y² = 0`. -/
@[book "lem:mahl-no-zero"]
theorem mahl_no_zero (x y z : ℤ) (h : x ^ 2 + y ^ 2 = 3 * z ^ 2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain rfl := descent z.natAbs x y z le_rfl h
  have hx : x ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
  have hy : y ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
  exact ⟨pow_eq_zero_iff two_ne_zero |>.mp hx, pow_eq_zero_iff two_ne_zero |>.mp hy, rfl⟩

end Math3.G12
