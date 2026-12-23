/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Math3.D3.Ch10GraphsAndMatrices

/-!
# D3 Chapter 11: Strongly Regular Graphs

The statements of Chapter 11 of D3 Graph Theory. Mathlib's `SimpleGraph.IsSRGWith n k ℓ μ`
says that `G` has `n` vertices and degree `k`, that two adjacent vertices have `ℓ` common
neighbours, and that two different nonadjacent vertices have `μ` common neighbours.

These statements are not stated here: the direction of `thm:srg-matrix-equation` from the
matrix equation to the graph, `thm:srg-three-eigenvalues`, `thm:srg-multiplicities`,
`thm:srg-integrality`, the Krein conditions `thm:srg-krein`, `thm:srg-paley`, the Moore bound
`thm:srg-moore-bound`,
`thm:srg-moore-srg`, the Hoffman-Singleton theorem `thm:srg-hoffman-singleton`,
`cor:srg-petersen-unique`, the friendship theorem `thm:srg-friendship` and
`prop:srg-friendship-regular`.
-/

namespace Math3.D3

open Finset SimpleGraph

variable {V : Type*}

/-! ### Strongly regular graphs -/

/-- A graph `G` with `n` vertices that is neither complete nor without edges is strongly regular
with the parameters `(n, k, a, c)` if each vertex has degree `k`, two adjacent vertices have
exactly `a` common neighbours, and two nonadjacent vertices have exactly `c` common
neighbours. -/
@[book "def:srg-strongly-regular"]
def IsSRGBook [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n k a c : ℕ) : Prop :=
  G ≠ ⊥ ∧ G ≠ ⊤ ∧ G.IsSRGWith n k a c

/-- The complement of a strongly regular graph with the parameters `(n, k, a, c)` is strongly
regular with the parameters `(n, n - k - 1, n - 2k + c - 2, n - 2k + a)`.

In Lean: with the subtraction of natural numbers the parameters are written
`n - (2k - c) - 2` and `n - (2k - a)`. -/
@[book "prop:srg-complement"]
theorem srg_compl [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k a c : ℕ} (h : G.IsSRGWith n k a c) :
    Gᶜ.IsSRGWith n (n - k - 1) (n - (2 * k - c) - 2) (n - (2 * k - a)) :=
  h.compl

/-- A strongly regular graph with the parameters `(n, k, a, c)` satisfies
`k(k - a - 1) = (n - k - 1)c`. -/
@[book "thm:srg-parameter-relation"]
theorem srg_param_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k a c : ℕ}
    (h : G.IsSRGWith n k a c) (hn : 0 < n) : k * (k - a - 1) = (n - k - 1) * c :=
  IsSRGWith.param_eq G h hn

/-- The adjacency matrix `A` of a strongly regular graph satisfies
`A² = kI + aA + c(J - I - A)`.

In Lean: `J - I - A` is the adjacency matrix of the complement.

Partial: The converse, that a graph with this matrix equation is strongly regular, is left out. -/
theorem srg_matrix_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k a c : ℕ} (h : G.IsSRGWith n k a c) :
    G.adjMatrix ℤ ^ 2 = k • (1 : Matrix V V ℤ) + a • G.adjMatrix ℤ + c • Gᶜ.adjMatrix ℤ :=
  h.matrix_eq

/-- A conference graph is a strongly regular graph with the parameters
`(4c + 1, 2c, c - 1, c)` for some `c ≥ 1`. -/
@[book "def:srg-conference-graph"]
def IsConferenceGraphBook [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ c, 1 ≤ c ∧ IsSRGBook G (4 * c + 1) (2 * c) (c - 1) c

/-! ### Paley graphs, Moore graphs and windmills -/

/-- Let `p` be a prime with `p ≡ 1 (mod 4)`. The Paley graph `P(p)` has the residues modulo `p`
as its vertices, and `x` and `y` are adjacent when `x - y` is a nonzero square.

In Lean: the relation is made symmetric; for `p ≡ 1 (mod 4)` it is symmetric already, as `-1` is
a square. -/
@[book "def:srg-paley-graph"]
def paleyGraphBook (p : ℕ) : SimpleGraph (ZMod p) :=
  SimpleGraph.fromRel fun x y => IsSquare (x - y)

/-- A nonzero residue is a square exactly when its quadratic character is `1`. -/
theorem isSquare_iff_quadraticChar_eq_one {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    IsSquare x ↔ quadraticChar (ZMod p) x = 1 :=
  (quadraticChar_one_iff_isSquare hx).symm

/-- Squares modulo a prime: let `p` be an odd prime. Then
1. exactly `(p - 1)/2` of the `p - 1` nonzero residues are squares;
2. the product of two squares is a square, the product of a square and a non-square is a
   non-square, and the product of two non-squares is a square;
3. if `p ≡ 1 (mod 4)`, then `-1` is a square.

In Lean: part 2 is stated for nonzero residues `x` and `y`. -/
@[book "prop:srg-squares-mod-p"]
theorem squares_mod_p {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Nat.card {x : ZMod p // x ≠ 0 ∧ IsSquare x} = (p - 1) / 2 ∧
    (∀ x y : ZMod p, x ≠ 0 → y ≠ 0 →
      (IsSquare x → IsSquare y → IsSquare (x * y)) ∧
      (IsSquare x → ¬ IsSquare y → ¬ IsSquare (x * y)) ∧
      (¬ IsSquare x → ¬ IsSquare y → IsSquare (x * y))) ∧
    (p % 4 = 1 → IsSquare (-1 : ZMod p)) := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  refine ⟨?_, fun x y hx hy => ?_, fun h4 => ZMod.exists_sq_eq_neg_one_iff.2 (by omega)⟩
  · -- the quadratic character sums to 0, so there are as many squares as non-squares
    have hpt : ∀ a : ZMod p, quadraticChar (ZMod p) a =
        (if a ≠ 0 ∧ IsSquare a then 1 else 0) - (if ¬ IsSquare a then 1 else 0) := by
      intro a
      by_cases ha : a = 0
      · simp [ha]
      by_cases hs : IsSquare a
      · simp [ha, hs, (quadraticChar_one_iff_isSquare ha).2 hs]
      · simp [ha, hs, quadraticChar_neg_one_iff_not_isSquare.2 hs]
    have hsum := quadraticChar_sum_zero hF
    simp only [hpt, sum_sub_distrib, sum_boole] at hsum
    have hone : ∀ a : ZMod p, (1 : ℤ) = (if a = 0 then 1 else 0) +
        (if a ≠ 0 ∧ IsSquare a then 1 else 0) + (if ¬ IsSquare a then 1 else 0) := by
      intro a
      by_cases ha : a = 0
      · simp [ha]
      by_cases hs : IsSquare a <;> simp [ha, hs]
    have hcard : ((Fintype.card (ZMod p) : ℕ) : ℤ) = ∑ a : ZMod p, (1 : ℤ) := by simp
    rw [Fintype.sum_congr _ _ hone, sum_add_distrib, sum_add_distrib, sum_boole, sum_boole,
      sum_boole, ZMod.card] at hcard
    simp only [filter_eq', mem_univ, ↓reduceIte, card_singleton] at hcard
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    push_cast at hsum hcard
    omega
  · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    rw [isSquare_iff_quadraticChar_eq_one hx, isSquare_iff_quadraticChar_eq_one hy,
      isSquare_iff_quadraticChar_eq_one hxy, map_mul]
    rcases quadraticChar_dichotomy hx with h1 | h1 <;>
      rcases quadraticChar_dichotomy hy with h2 | h2 <;> simp [h1, h2]

/-- Paley graphs are self-complementary: let `t` be a non-square modulo `p`. The map `x ↦ tx` is
an isomorphism from `P(p)` to its complement.

In Lean: `p` is a prime with `p ≡ 1 (mod 4)`, as in the definition of `P(p)`. -/
@[book "prop:srg-paley-self-complementary"]
theorem paley_self_complementary {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) {t : ZMod p}
    (ht : ¬ IsSquare t) :
    ∃ e : paleyGraphBook p ≃g (paleyGraphBook p)ᶜ, ∀ x, e x = t * x := by
  have ht0 : t ≠ 0 := fun h => ht (h ▸ IsSquare.zero)
  have hm1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  have hm10 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hmul : ∀ z : ZMod p, z ≠ 0 → (IsSquare (t * z) ↔ ¬ IsSquare z) := by
    intro z hz
    rw [isSquare_iff_quadraticChar_eq_one (mul_ne_zero ht0 hz),
      isSquare_iff_quadraticChar_eq_one hz, map_mul,
      quadraticChar_neg_one_iff_not_isSquare.2 ht]
    rcases quadraticChar_dichotomy hz with h | h <;> simp [h]
  have hneg : ∀ z : ZMod p, IsSquare (-z) ↔ IsSquare z := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    rw [neg_eq_neg_one_mul, isSquare_iff_quadraticChar_eq_one (mul_ne_zero hm10 hz),
      isSquare_iff_quadraticChar_eq_one hz, map_mul,
      (isSquare_iff_quadraticChar_eq_one hm10).1 hm1, one_mul]
  refine ⟨⟨⟨fun x => t * x, fun x => t⁻¹ * x, fun x => inv_mul_cancel_left₀ ht0 x,
    fun x => mul_inv_cancel_left₀ ht0 x⟩, ?_⟩, fun _ => rfl⟩
  intro x y
  simp only [Equiv.coe_fn_mk, compl_adj, paleyGraphBook, fromRel_adj, ne_eq,
    mul_right_inj' ht0, ← mul_sub]
  by_cases hxy : x = y
  · simp [hxy]
  have hz : x - y ≠ 0 := sub_ne_zero.2 hxy
  have hz' : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  rw [hmul _ hz, hmul _ hz', show y - x = -(x - y) by ring, hneg]
  tauto

/-- A Moore graph is a graph with diameter 2 and girth 5. -/
@[book "def:srg-moore-graph"]
def IsMooreGraphBook (G : SimpleGraph V) : Prop :=
  G.diam = 2 ∧ G.girth = 5

/-- The windmill graph with `m` blades: `m` triangles with one common vertex, the centre, and no
other common vertices.

In Lean: the centre is `none`, and the blade `i` has the vertices `some (i, 0)` and
`some (i, 1)`. -/
@[book "def:srg-windmill"]
def windmillBook (m : ℕ) : SimpleGraph (Option (Fin m × Fin 2)) :=
  SimpleGraph.fromRel fun x y => match x, y with
    | none, some _ => True
    | some u, some v => u.1 = v.1
    | _, _ => False

end Math3.D3
