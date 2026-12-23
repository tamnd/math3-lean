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
import Mathlib.NumberTheory.DiophantineApproximation.Hurwitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# G12 Lie Groups, Chapter 12: Lattices

Lattices in a group, the Siegel set, the space of unimodular lattices, the equation
`x² + y² = 3z²` and Dirichlet's theorem with the factor `1/√3`.

Not stated here: the modular function of a group with a lattice, the volume of a set of
representatives, the Haar measure in the coordinates `KAN`, Hermite's bound, the best lattices
and the length `ℓ(Λ)` of a shortest vector. The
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

/-- **Proposition (Dirichlet's theorem).** For each irrational number `α` there are infinitely
many `q ≥ 1` with `q ‖qα‖ ≤ 1/√3`.

In Lean: the set of the natural numbers `q ≥ 1` for which some integer `p` gives
`q |qα - p| ≤ 1/√3` is infinite. Here `‖qα‖` is the least of the numbers `|qα - p|`, so this is
the statement. The proof uses Hurwitz's theorem of Mathlib: there are infinitely many rationals
`t` with `|α - t| < 1/(√5 d²)`, where `d` is the denominator of `t`. Each such `t` gives
`q = d` with `q |qα - p| < 1/√5 ≤ 1/√3`. If the set of the `q` were bounded by `N`, then all
these `t` would have a denominator at most `N` and a bounded numerator, so there would be only
finitely many of them. -/
@[book "prop:mahl-dirichlet"]
theorem mahl_dirichlet {α : ℝ} (hα : Irrational α) :
    {q : ℕ | 1 ≤ q ∧ ∃ p : ℤ, (q : ℝ) * |q * α - p| ≤ 1 / √3}.Infinite := by
  set S := {t : ℚ | |α - t| < 1 / (√5 * (t.den : ℝ) ^ 2)}
  have hS : S.Infinite :=
    Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational hα
  have h51 : (1 : ℝ) ≤ √5 := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 5 by norm_num)
    rwa [Real.sqrt_one] at h
  have h53 : 1 / √5 ≤ 1 / √3 :=
    one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by norm_num))
  have key : ∀ t ∈ S, (t.den : ℝ) ^ 2 * |α - t| < 1 / √5 := by
    intro t ht
    have ht : |α - t| < 1 / (√5 * (t.den : ℝ) ^ 2) := ht
    have hd2 : (0 : ℝ) < (t.den : ℝ) ^ 2 := by positivity
    calc (t.den : ℝ) ^ 2 * |α - t| < (t.den : ℝ) ^ 2 * (1 / (√5 * (t.den : ℝ) ^ 2)) :=
          mul_lt_mul_of_pos_left ht hd2
      _ = 1 / √5 := by field_simp
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hden : ∀ t ∈ S, t.den ≤ N := by
    intro t ht
    apply hN
    refine ⟨t.pos, t.num, ?_⟩
    have hq : (0 : ℝ) < t.den := by exact_mod_cast t.pos
    have ht' : (t : ℝ) = t.num / t.den := by exact_mod_cast (Rat.num_div_den t).symm
    have e : (t.den : ℝ) * α - t.num = t.den * (α - t) := by
      rw [ht']
      field_simp
    rw [e, abs_mul, abs_of_pos hq, ← mul_assoc, ← pow_two]
    linarith [key t ht]
  apply hS
  set M : ℤ := ⌈(|α| + 1) * N⌉
  refine (((Set.finite_Icc (-M) M).prod (Set.finite_Icc 0 N)).image
    (fun p : ℤ × ℕ => (p.1 : ℚ) / p.2)).subset ?_
  intro t ht
  refine ⟨(t.num, t.den), ⟨?_, ⟨Nat.zero_le _, hden t ht⟩⟩, Rat.num_div_den t⟩
  have hq : (0 : ℝ) < t.den := by exact_mod_cast t.pos
  have hq1 : (1 : ℝ) ≤ (t.den : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ t.den := by exact_mod_cast t.pos
    nlinarith
  have h1 : |α - t| < 1 := by
    have h0 := abs_nonneg (α - t)
    have := key t ht
    have : 1 / √5 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h51
    nlinarith
  have hb : |(t : ℝ)| ≤ |α| + 1 := by
    have := abs_lt.mp h1
    rw [abs_le]
    constructor <;> linarith [neg_abs_le α, le_abs_self α]
  have ht' : (t : ℝ) = t.num / t.den := by exact_mod_cast (Rat.num_div_den t).symm
  have hn : (t.num : ℝ) = t * t.den := by
    rw [ht']
    field_simp
  have hnum : |(t.num : ℝ)| ≤ M := by
    rw [hn, abs_mul, abs_of_pos hq]
    have hN' : (t.den : ℝ) ≤ N := by exact_mod_cast hden t ht
    calc |(t : ℝ)| * t.den ≤ (|α| + 1) * N :=
          mul_le_mul hb hN' hq.le (by positivity)
      _ ≤ M := Int.le_ceil _
  have hnum' : |t.num| ≤ M := by exact_mod_cast hnum
  exact abs_le.mp hnum'

end Math3.G12
