/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Math3.Core

/-!
# D11 Chapter 8: colouring and tiling

This module states and proves the results of Chapter 8 of the volume D11.

* Boards, tiles and tilings, with the cells as points of `ℤ × ℤ`, and polyominoes.
* Weights that vanish on every tile, and the balance of the colours under dominoes.
* The recurrences for the domino tilings of three rows, and their consequence.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D11

open Finset

/-! ### Tilings and weights -/

/-- **Definition (Tiling).** A board is a finite set of cells. A tiling of a board `B` by a set
of shapes is a set of tiles of these shapes that are subsets of `B`, pairwise disjoint, and
together cover `B`.

In Lean: a cell is a point of `ℤ × ℤ`, and `tiles` is the set of all the tiles of the shapes,
at every place and in every allowed position. -/
@[book "def:tile-tiling"]
def TileTiling (B : Finset (ℤ × ℤ)) (tiles : Set (Finset (ℤ × ℤ)))
    (T : Finset (Finset (ℤ × ℤ))) : Prop :=
  (∀ t ∈ T, t ∈ tiles ∧ t ⊆ B) ∧ (T : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id ∧
    T.biUnion id = B

/-- **Proposition (Weights).** Let `w` be a weight on the cells such that every tile of the
allowed shapes, at every place, has weight 0. Then every board that can be tiled by these shapes
has weight 0. -/
@[book "prop:tile-weights"]
theorem tile_weights {B : Finset (ℤ × ℤ)} {tiles : Set (Finset (ℤ × ℤ))}
    {T : Finset (Finset (ℤ × ℤ))} (hT : TileTiling B tiles T) (w : ℤ × ℤ → ℤ)
    (hw : ∀ t ∈ tiles, ∑ c ∈ t, w c = 0) : ∑ c ∈ B, w c = 0 := by
  classical
  obtain ⟨hsub, hdisj, hcover⟩ := hT
  rw [← hcover, sum_biUnion hdisj]
  exact sum_eq_zero fun t ht => hw t (hsub t ht).1

/-- The dominoes: two cells with a common side. -/
def tileDominoes : Set (Finset (ℤ × ℤ)) :=
  {t | ∃ a b : ℤ, t = {(a, b), (a + 1, b)} ∨ t = {(a, b), (a, b + 1)}}

/-- **Proposition (Dominoes balance the colours).** If a board can be tiled by dominoes, then it
has as many dark cells as light cells.

In Lean: the dark cells are the cells `(a, b)` with `a + b` even. -/
@[book "prop:tile-balance"]
theorem tile_balance {B : Finset (ℤ × ℤ)} {T : Finset (Finset (ℤ × ℤ))}
    (hT : TileTiling B tileDominoes T) :
    #{c ∈ B | Even (c.1 + c.2)} = #{c ∈ B | ¬Even (c.1 + c.2)} := by
  classical
  have hw := tile_weights hT (fun c => if Even (c.1 + c.2) then 1 else -1) ?_
  · rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hw
    have : (#{c ∈ B | Even (c.1 + c.2)} : ℤ) = #{c ∈ B | ¬Even (c.1 + c.2)} := by linarith
    exact_mod_cast this
  · rintro t ⟨a, b, rfl | rfl⟩
    · rw [sum_pair (by simp)]
      dsimp only
      simp only [show a + 1 + b = a + b + 1 by omega, Int.even_add_one]
      by_cases h : Even (a + b) <;> simp [h]
    · rw [sum_pair (by simp)]
      dsimp only
      simp only [show a + (b + 1) = a + b + 1 by omega, Int.even_add_one]
      by_cases h : Even (a + b) <;> simp [h]

/-- **Definition (Polyomino).** A polyomino is a finite nonempty set of cells that is connected:
any two of its cells are joined by a sequence of its cells in which consecutive cells have a
common side. -/
@[book "def:tile-polyomino"]
def TilePolyomino (P : Finset (ℤ × ℤ)) : Prop :=
  P.Nonempty ∧ ∀ c ∈ P, ∀ d ∈ P, Relation.ReflTransGen
    (fun x y : ℤ × ℤ => x ∈ P ∧ y ∈ P ∧ |x.1 - y.1| + |x.2 - y.2| = 1) c d

/-! ### Three rows -/

mutual
/-- The number `f(n)` of domino tilings of the `3 × n` board, by its recurrence. -/
def tileF : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => tileF n + 2 * tileG (n + 1)
/-- The number `g(n)` of domino tilings of the `3 × n` board less a corner, by its
recurrence. -/
def tileG : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | n + 3 => tileF (n + 2) + tileG (n + 1)
end

/-- **Proposition (Three rows).** For `n ≥ 2`, `f(n) = f(n - 2) + 2 g(n - 1)`, and for `n ≥ 3`,
`g(n) = f(n - 1) + g(n - 2)`, with `f(0) = 1`, `f(1) = 0`, `g(1) = 1` and `g(2) = 0`. So
`T(3, n) = 4 T(3, n - 2) - T(3, n - 4)` for `n ≥ 4`, and `T(3, 0), T(3, 2), T(3, 4), …` are
`1, 3, 11, 41, 153, 571, 2131, …`.

In Lean: `tileF` and `tileG` are defined by these recurrences, so the statement is the
consequence for `T(3, n) = f(n)`, written with `n + 4` in place of `n` and without subtraction.
The match of the recurrences with the tilings is not formalised. -/
@[book "prop:tile-three-by-n"]
theorem tile_three_by_n :
    (∀ n, tileF (n + 4) + tileF n = 4 * tileF (n + 2)) ∧
      (List.range 7).map (fun k => tileF (2 * k)) = [1, 3, 11, 41, 153, 571, 2131] := by
  refine ⟨fun n => ?_, by decide⟩
  have e1 : tileF (n + 4) = tileF (n + 2) + 2 * tileG (n + 3) := tileF.eq_3 (n + 2)
  have e2 : tileG (n + 3) = tileF (n + 2) + tileG (n + 1) := tileG.eq_4 n
  have e3 : tileF (n + 2) = tileF n + 2 * tileG (n + 1) := tileF.eq_3 n
  omega

end Math3.D11
