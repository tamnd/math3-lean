/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Math3.Core

/-!
# D2 Chapter 10: Pólya Theory

The statements of Chapter 10 of D2 Combinatorics. A permutation group on `X` is a subgroup of
`Equiv.Perm X`, and a group action is Mathlib's `MulAction G Y`. The orbits are the classes of
`MulAction.orbitRel G Y`. The cycle type of a permutation is Mathlib's `Equiv.Perm.cycleType`,
which lists the lengths of the cycles of length at least 2, so the number `m₁` of the fixed points
is the size of `X` less the sum of the cycle type.

These statements are not stated here: the count `k ^ c(g)` of `lem:pol-fixed-colourings`, the
count of necklaces `thm:pol-necklaces`, the value of `N_k(p)` in `cor:pol-fermat`, the count of
bracelets `thm:pol-bracelets`, the cycle indices `prop:pol-cyclic-cycle-index`,
`prop:pol-dihedral-cycle-index` and `prop:pol-cube`, the formula for `Z(S_n)` in
`lem:pol-cycle-type-count`, the pattern inventory `def:pol-pattern-inventory`, the weighted
Burnside lemma `lem:pol-weighted-burnside`, Pólya's theorem `thm:pol-polya`, the pair group
`prop:pol-pairs-cycle-index`, the count of graphs `thm:pol-graph-count`, and the generating
function `thm:pol-symmetric-cycle-index`.
-/

namespace Math3.D2

open Finset Equiv

/-! ### Permutation groups and Burnside's lemma -/

/-- A permutation group on a set `X` is a nonempty set `G` of permutations of `X` such that
`g h ∈ G` and `g⁻¹ ∈ G` for all `g, h ∈ G`.

In Lean: a subgroup of `Equiv.Perm X`. -/
@[book "def:pol-permutation-group"]
abbrev PermutationGroupBook (X : Type*) : Type _ :=
  Subgroup (Perm X)

/-- Orbit-stabilizer theorem: let a finite group `G` act on `Y` and let `y ∈ Y`. Then
`|G · y| · |G_y| = |G|`.

In Lean: the claim that the stabilizer is a group is Mathlib's `MulAction.stabilizer G y`, which
is a `Subgroup G` by its definition. -/
@[book "thm:pol-orbit-stabilizer"]
theorem orbit_stabilizer_book (G Y : Type*) [Group G] [MulAction G Y] (y : Y) [Fintype G]
    [Fintype (MulAction.orbit G y)] [Fintype (MulAction.stabilizer G y)] :
    Fintype.card (MulAction.orbit G y) * Fintype.card (MulAction.stabilizer G y) =
      Fintype.card G :=
  MulAction.card_orbit_mul_card_stabilizer_eq_card_group G y

/-- Burnside's lemma: let a finite group `G` act on `Y`. Then the number of orbits is
`(1 / |G|) ∑_{g ∈ G} fix(g)`.

In Lean: the form with the denominator cleared, `∑_g fix(g) = (number of orbits) · |G|`. -/
@[book "thm:pol-burnside"]
theorem burnside_book (G Y : Type*) [Group G] [MulAction G Y] [Fintype G]
    [∀ g : G, Fintype (MulAction.fixedBy Y g)] [Fintype (Quotient (MulAction.orbitRel G Y))] :
    ∑ g : G, Fintype.card (MulAction.fixedBy Y g) =
      Fintype.card (Quotient (MulAction.orbitRel G Y)) * Fintype.card G :=
  MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G Y

/-- Let `g` be a permutation of `X` and `f : X → K` a colouring. Then `g · f = f` exactly when `f`
is constant on each cycle of `g`.

In Lean: `f ∘ g = f` exactly when `f x = f y` for all `x, y` in the same cycle of `g`. The count
`k ^ c(g)` of the fixed colourings is not stated. -/
@[book "lem:pol-fixed-colourings"]
theorem fixed_colourings_book {X K : Type*} [Finite X] (g : Perm X) (f : X → K) :
    f ∘ g = f ↔ ∀ x y, g.SameCycle x y → f x = f y := by
  constructor
  · intro h x y hxy
    have hf : ∀ z, f (g z) = f z := fun z => congrFun h z
    obtain ⟨i, -, rfl⟩ := hxy.exists_pow_eq'
    clear hxy
    induction i generalizing x with
    | zero => simp
    | succ i ih => rw [pow_succ, Perm.mul_apply, ← ih (g x), hf]
  · intro h
    funext x
    exact (h x (g x) (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl g x))).symm

/-! ### Necklaces and bracelets -/

/-- Two colourings of the places `ZMod n` differ by a rotation when `g x = f (x + r)` for some
`r` and all `x`. -/
def RotationRelBook (n k : ℕ) (f g : ZMod n → Fin k) : Prop :=
  ∃ r : ZMod n, ∀ x, g x = f (x + r)

/-- A necklace with `n` beads in `k` colours is an orbit of the colourings of the places
`{0, 1, …, n - 1}` with `k` colours under the cyclic group `C_n`.

In Lean: the places are `ZMod n`, and a necklace is a class of the colourings
`ZMod n → Fin k` under the rotations. -/
@[book "def:pol-necklace"]
def NecklaceBook (n k : ℕ) : Type :=
  Quot (RotationRelBook n k)

/-- Let `p` be a prime and `k ≥ 1`. Then `N_k(p) = (k^p - k)/p + k`, and `p` divides `k^p - k`.

In Lean: only the claim that `p` divides `k ^ p - k`, for all integers `k`. The value of `N_k(p)`
is not stated. -/
@[book "cor:pol-fermat"]
theorem fermat_book (p : ℕ) (hp : p.Prime) (k : ℤ) : (p : ℤ) ∣ k ^ p - k := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

/-- Two colourings of the places `ZMod n` differ by a symmetry of the regular `n`-gon when
`g x = f (x + r)` for all `x` or `g x = f (r - x)` for all `x`, for some `r`. -/
def DihedralRelBook (n k : ℕ) (f g : ZMod n → Fin k) : Prop :=
  ∃ r : ZMod n, (∀ x, g x = f (x + r)) ∨ ∀ x, g x = f (r - x)

/-- A bracelet with `n` beads in `k` colours is an orbit of the colourings of the places
`{0, 1, …, n - 1}` with `k` colours under the dihedral group `D_n`.

In Lean: a class of the colourings `ZMod n → Fin k` under the rotations and the reflections. -/
@[book "def:pol-bracelet"]
def BraceletBook (n k : ℕ) : Type :=
  Quot (DihedralRelBook n k)

/-! ### The cycle index -/

/-- The monomial `p₁^{m₁(g)} p₂^{m₂(g)} ⋯` of a permutation `g` of `X`, with the variable `p_j`
as `MvPolynomial.X j`. -/
noncomputable def cycleMonomialBook {X : Type*} [Fintype X] [DecidableEq X] (g : Perm X) :
    MvPolynomial ℕ ℚ :=
  MvPolynomial.X 1 ^ (Fintype.card X - g.cycleType.sum) * (g.cycleType.map MvPolynomial.X).prod

/-- Let `G` be a permutation group on a set with `n` elements, and let `p_1, …, p_n` be
variables. The cycle index of `G` is `Z(G) = (1/|G|) ∑_{g ∈ G} p_1^{m_1(g)} ⋯ p_n^{m_n(g)}`. -/
@[book "def:pol-cycle-index"]
noncomputable def cycleIndexBook {X : Type*} [Fintype X] [DecidableEq X] (G : Subgroup (Perm X))
    [DecidablePred (· ∈ G)] : MvPolynomial ℕ ℚ :=
  (Nat.card G : ℚ)⁻¹ • ∑ g ∈ univ.filter (· ∈ G), cycleMonomialBook g

/-- The number of permutations of `[n]` with cycle type `m` is `n! / z_m`.

In Lean: Mathlib's `Equiv.Perm.card_of_cycleType`, where the cycle type `m` lists the cycles of
length at least 2. The formula for `Z(S_n)` is not stated. -/
@[book "lem:pol-cycle-type-count"]
theorem cycle_type_count_book {X : Type*} [Fintype X] [DecidableEq X] (m : Multiset ℕ) :
    #({g | g.cycleType = m} : Finset (Perm X)) =
      if m.sum ≤ Fintype.card X ∧ ∀ a ∈ m, 2 ≤ a then
        (Fintype.card X).factorial /
          ((Fintype.card X - m.sum).factorial * m.prod * ∏ n ∈ m.toFinset, (m.count n).factorial)
      else 0 :=
  Perm.card_of_cycleType X m

end Math3.D2
