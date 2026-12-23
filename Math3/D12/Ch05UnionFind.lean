/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Batteries.Data.UnionFind.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Monotone.Defs
import Math3.Core

/-!
# D12 Chapter 5: union-find and the inverse Ackermann bound

This module states and proves results of Chapter 5 of the volume D12.

* The disjoint-set structure of Batteries, with the effect of a union.
* Union by rank on a forest, and the ranks of a tree that union by rank builds: each tree of
  rank `r` has at least `2 ^ r` nodes, and at most `n / 2 ^ k` of its nodes have the rank `k`.
* The iterated logarithm and the tower function.
* Ackermann's function `A_k(j)`, its values and its growth, the inverse `α(n)` and the bound
  `α(n) ≤ 4` for `n ≤ 2 ^ 2048`.
* The level and the iteration of a node.

Not stated here: the cost of linked lists with the smaller list relabelled, the bound
`O(m log* n)` of Hopcroft and Ullman, the potential of a non-root and the bound `O(m α(n))` of
Tarjan, the lower bounds for disjoint sets, and the offline least common ancestors.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D12

/-! ### The disjoint-set structure -/

/-- A **disjoint-set structure** keeps a family of disjoint sets. Each set has one of its
elements as its representative. The structure has three operations:

1. MakeSet(`x`) adds the new set `{x}`, for an element `x` that is in no set yet;
2. Find(`x`) returns the representative of the set that contains `x`;
3. Union(`x, y`) replaces the sets of `x` and `y` by their union, if they are different, and
   gives the union a representative.

In Lean: the structure `Batteries.UnionFind` of Batteries, a forest on the elements
`0, 1, ..., size - 1` with union by rank and path compression. MakeSet is `push`, Find is
`rootD` (or `find`, which also compresses the path), and Union is `union`. Two elements are in
the same set when `Equiv` holds, that is, when they have the same root. `dsu_union_equiv` gives
the sets after a union. -/
@[book "def:dsu-disjoint-sets"]
abbrev DsuDisjointSets := Batteries.UnionFind

/-- After Union(`x, y`), the elements `a` and `b` are in the same set exactly when they were
before, or one of them was with `x` and the other with `y`. In particular `x` and `y` are in
the same set. -/
theorem dsu_union_equiv (u : DsuDisjointSets) (x y : Fin u.size) (a b : ℕ) :
    ((u.union x y).Equiv a b ↔
      u.Equiv a b ∨ u.Equiv a x ∧ u.Equiv y b ∨ u.Equiv a y ∧ u.Equiv x b) ∧
    (u.union x y).Equiv x y :=
  ⟨Batteries.UnionFind.equiv_union,
    Batteries.UnionFind.equiv_union.2 (Or.inr (Or.inl ⟨Batteries.UnionFind.Equiv.rfl,
      Batteries.UnionFind.Equiv.rfl⟩))⟩

/-! ### Union by rank -/

/-- A disjoint-set forest: each node has a parent, and a root is its own parent. Each node
has a rank. -/
structure DsuForest (α : Type*) where
  /-- The parent `p(x)` of a node. -/
  parent : α → α
  /-- The rank of a node. -/
  rank : α → ℕ

/-- MakeSet(`x`) makes `x` a root of rank `0`. -/
def DsuForest.makeSet {α : Type*} [DecidableEq α] (F : DsuForest α) (x : α) : DsuForest α :=
  ⟨Function.update F.parent x x, Function.update F.rank x 0⟩

/-- Each node `x` of a disjoint-set forest has an integer `rank(x)`. MakeSet(`x`) sets
`rank(x) = 0`. A link of two roots `r` and `s` with **union by rank** makes the root of
smaller rank a child of the other root. If `rank(r) = rank(s)`, it makes `s` a child of `r`
and adds 1 to `rank(r)`.

In Lean: `DsuForest.makeSet` and `DsuForest.link`. -/
@[book "def:dsu-rank"]
def DsuForest.link {α : Type*} [DecidableEq α] (F : DsuForest α) (r s : α) : DsuForest α :=
  if F.rank r < F.rank s then ⟨Function.update F.parent r s, F.rank⟩
  else if F.rank s < F.rank r then ⟨Function.update F.parent s r, F.rank⟩
  else ⟨Function.update F.parent s r, Function.update F.rank r (F.rank r + 1)⟩

/-- The trees that MakeSet and links by rank build, given by the rank `r` of the root and the
multiset `N` of the ranks of the other nodes. A single node is a tree of rank `0`. A link of
a tree of rank `r` and a tree of smaller rank `s` keeps the rank `r`; a link of two trees of
the same rank `r` gives a tree of rank `r + 1`, and the root of the second tree keeps the rank
`r`. Path compression changes neither the nodes of a tree nor their ranks, so the trees of a
forest with union by rank and path compression have these ranks too. -/
inductive DsuRankTree : ℕ → Multiset ℕ → Prop
  | single : DsuRankTree 0 0
  | link_lt {r s : ℕ} {N M : Multiset ℕ} :
      DsuRankTree r N → DsuRankTree s M → s < r → DsuRankTree r (N + s ::ₘ M)
  | link_eq {r : ℕ} {N M : Multiset ℕ} :
      DsuRankTree r N → DsuRankTree r M → DsuRankTree (r + 1) (N + r ::ₘ M)

/-- The invariants of a tree of `DsuRankTree`: the other nodes have smaller ranks than the
root, the tree has at least `2 ^ r` nodes, and at most `n / 2 ^ k` of its `n` nodes have the
rank `k`. -/
theorem DsuRankTree.invariants {r : ℕ} {N : Multiset ℕ} (h : DsuRankTree r N) :
    (∀ x ∈ N, x < r) ∧ 2 ^ r ≤ N.card + 1 ∧
      ∀ k, 2 ^ k * (r ::ₘ N).count k ≤ N.card + 1 := by
  induction h with
  | single =>
    refine ⟨by simp, by simp, fun k => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : k ≠ 0 := by omega
      simp [this]
  | @link_lt r s N M _ _ hsr ihN ihM =>
    obtain ⟨hN1, hN2, hN3⟩ := ihN
    obtain ⟨hM1, hM2, hM3⟩ := ihM
    refine ⟨?_, ?_, fun k => ?_⟩
    · intro x hx
      rcases Multiset.mem_add.1 hx with hx | hx
      · exact hN1 x hx
      · rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact hsr
        · exact (hM1 x hx).trans hsr
    · simp only [Multiset.card_add, Multiset.card_cons]
      omega
    · have e : (r ::ₘ (N + s ::ₘ M)).count k = (r ::ₘ N).count k + (s ::ₘ M).count k := by
        simp only [Multiset.count_cons, Multiset.count_add]
        ring
      have h1 := hN3 k
      have h2 := hM3 k
      simp only [e, Multiset.card_add, Multiset.card_cons, mul_add]
      omega
  | @link_eq r N M _ _ ihN ihM =>
    obtain ⟨hN1, hN2, hN3⟩ := ihN
    obtain ⟨hM1, hM2, hM3⟩ := ihM
    refine ⟨?_, ?_, fun k => ?_⟩
    · intro x hx
      rcases Multiset.mem_add.1 hx with hx | hx
      · exact (hN1 x hx).trans (Nat.lt_succ_self r)
      · rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact Nat.lt_succ_self x
        · exact (hM1 x hx).trans (Nat.lt_succ_self r)
    · simp only [Multiset.card_add, Multiset.card_cons, pow_succ]
      omega
    · simp only [Multiset.card_add, Multiset.card_cons]
      by_cases hk : k = r + 1
      · subst hk
        have hN0 : N.count (r + 1) = 0 :=
          Multiset.count_eq_zero.2 fun hx => by have := hN1 _ hx; omega
        have hM0 : M.count (r + 1) = 0 :=
          Multiset.count_eq_zero.2 fun hx => by have := hM1 _ hx; omega
        simp only [Multiset.count_cons, Multiset.count_add, hN0, hM0, pow_succ]
        simp only [↓reduceIte, show r + 1 ≠ r by omega]
        omega
      · have hle : ((r + 1) ::ₘ (N + r ::ₘ M)).count k ≤
            (r ::ₘ N).count k + (r ::ₘ M).count k := by
          simp only [Multiset.count_cons, Multiset.count_add, hk, ↓reduceIte]
          split_ifs <;> omega
        have h1 := hN3 k
        have h2 := hM3 k
        calc 2 ^ k * ((r + 1) ::ₘ (N + r ::ₘ M)).count k
            ≤ 2 ^ k * ((r ::ₘ N).count k + (r ::ₘ M).count k) :=
              Nat.mul_le_mul_left _ hle
          _ ≤ N.card + (M.card + 1) + 1 := by rw [mul_add]; omega

/-- Do any sequence of operations on `n` elements with union by rank, with or without path
compression. Then at each moment:

1. `rank(x) < rank(p(x))` for each node `x` that is not a root;
2. the rank of a node does not change after the node stops being a root, and `rank(p(x))`
   never becomes smaller;
3. a root of rank `r` has at least `2 ^ r` nodes in its tree;
4. `rank(x) ≤ ⌊log₂ n⌋` for each node `x`.

In Lean: part 1 for the structure of Batteries, which keeps it as an invariant, and parts 3 and 4
for the trees of `DsuRankTree`, where the root has the largest rank.

Partial: Part 2, how the ranks change over time, is left out. -/
@[book "prop:dsu-rank-properties"]
theorem dsu_rank_properties :
    (∀ (u : DsuDisjointSets) (i : ℕ), u.parent i ≠ i → u.rank i < u.rank (u.parent i)) ∧
    (∀ (r : ℕ) (N : Multiset ℕ), DsuRankTree r N → 2 ^ r ≤ N.card + 1) ∧
    (∀ (r : ℕ) (N : Multiset ℕ) (n : ℕ), DsuRankTree r N → N.card + 1 ≤ n →
      ∀ x ∈ r ::ₘ N, x ≤ Nat.log 2 n) := by
  refine ⟨fun u i h => Batteries.UnionFind.rank_lt h, fun r N h => h.invariants.2.1,
    fun r N n h hn x hx => ?_⟩
  obtain ⟨h1, h2, -⟩ := h.invariants
  have hr : r ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) (h2.trans hn)
  rcases Multiset.mem_cons.1 hx with rfl | hx
  · exact hr
  · exact (h1 x hx).le.trans hr

/-- At each moment, at most `n / 2 ^ r` nodes have the rank `r`.

In Lean: for a tree of `DsuRankTree` with `n` nodes, the number of its nodes of rank `k`
times `2 ^ k` is at most `n`. A forest is a disjoint union of such trees, so the bound holds
for the forest too. -/
@[book "lem:dsu-rank-count"]
theorem dsu_rank_count {r : ℕ} {N : Multiset ℕ} (h : DsuRankTree r N) (k : ℕ) :
    2 ^ k * (r ::ₘ N).count k ≤ (r ::ₘ N).card := by
  rw [Multiset.card_cons]
  exact h.invariants.2.2 k

/-! ### The iterated logarithm -/

/-- The tower function `t(0) = 1`, `t(j) = 2 ^ t(j - 1)`. -/
def dsuTower : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 ^ dsuTower j

/-- Let `log₂^(0) x = x` and `log₂^(i) x = log₂ log₂^(i-1) x`, as long as `log₂^(i-1) x > 0`.
The **iterated logarithm** of a real number `x ≥ 1` is
`log* x = min { i ≥ 0 : log₂^(i) x ≤ 1 }`.
The tower function is `t(0) = 1` and `t(j) = 2 ^ t(j-1)` for `j ≥ 1`.

In Lean: `dsuLogStar` and `dsuTower`. The iterate of `Real.logb 2` is taken with no
condition, since the least `i` with a value at most `1` comes before any value at most `0`.
`dsu_logStar_tower` gives `log* t(j) = j`. -/
@[book "def:dsu-log-star"]
noncomputable def dsuLogStar (x : ℝ) : ℕ :=
  sInf {i : ℕ | (Real.logb 2)^[i] x ≤ 1}

theorem dsu_logb_tower (j : ℕ) :
    Real.logb 2 ((dsuTower (j + 1) : ℕ) : ℝ) = (dsuTower j : ℝ) := by
  rw [dsuTower, Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num),
    mul_one]

theorem dsu_tower_iterate (i j : ℕ) (h : i ≤ j) :
    (Real.logb 2)^[i] ((dsuTower j : ℕ) : ℝ) = (dsuTower (j - i) : ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega),
      show j - i = (j - (i + 1)) + 1 by omega, dsu_logb_tower]

theorem dsu_two_le_tower (j : ℕ) (hj : 1 ≤ j) : 2 ≤ dsuTower j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [dsuTower]
  have : 1 ≤ dsuTower j := by
    cases j with
    | zero => simp [dsuTower]
    | succ j => rw [dsuTower]; exact Nat.one_le_two_pow
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ dsuTower j := Nat.pow_le_pow_right (by norm_num) this

/-- The iterated logarithm of the tower `t(j)` is `j`. -/
theorem dsu_logStar_tower (j : ℕ) : dsuLogStar (dsuTower j) = j := by
  have hj : j ∈ {i : ℕ | (Real.logb 2)^[i] ((dsuTower j : ℕ) : ℝ) ≤ 1} := by
    change (Real.logb 2)^[j] ((dsuTower j : ℕ) : ℝ) ≤ 1
    rw [dsu_tower_iterate j j le_rfl, Nat.sub_self]
    simp [dsuTower]
  refine le_antisymm (Nat.sInf_le hj) (le_csInf ⟨j, hj⟩ fun i hi => ?_)
  by_contra hlt
  push Not at hlt
  have hi' : (Real.logb 2)^[i] ((dsuTower j : ℕ) : ℝ) ≤ 1 := hi
  rw [dsu_tower_iterate i j hlt.le] at hi'
  have h2 := dsu_two_le_tower (j - i) (by omega)
  have : (2 : ℝ) ≤ (dsuTower (j - i) : ℝ) := by exact_mod_cast h2
  linarith

/-! ### Ackermann's function -/

/-- For integers `k ≥ 0` and `j ≥ 0`, **Ackermann's function** is
`A_0(j) = j + 1` and `A_k(j) = A_{k-1}^{(j+1)}(j)` for `k ≥ 1`, where `f^{(i)}` is `f`
applied `i` times, and `f^{(0)}` is the identity. -/
@[book "def:dsu-ackermann"]
def dsuA : ℕ → ℕ → ℕ
  | 0, j => j + 1
  | k + 1, j => (dsuA k)^[j + 1] j

theorem dsuA_zero (j : ℕ) : dsuA 0 j = j + 1 := rfl

theorem dsuA_succ (k j : ℕ) : dsuA (k + 1) j = (dsuA k)^[j + 1] j := rfl

/-- If `f y > y` for all `y`, then `f` applied `n` times adds at least `n`. -/
theorem dsu_iterate_ge {f : ℕ → ℕ} (hf : ∀ y, y < f y) (n x : ℕ) : x + n ≤ f^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := hf (f^[n] x)
    omega

theorem dsuA_gt_and_strictMono (k : ℕ) : (∀ j, j < dsuA k j) ∧ StrictMono (dsuA k) := by
  induction k with
  | zero =>
    refine ⟨fun j => by simp [dsuA_zero], fun a b h => ?_⟩
    simp only [dsuA_zero]
    omega
  | succ k ih =>
    obtain ⟨hgt, hmono⟩ := ih
    refine ⟨fun j => ?_, strictMono_nat_of_lt_succ fun j => ?_⟩
    · rw [dsuA_succ]
      have := dsu_iterate_ge hgt (j + 1) j
      omega
    · rw [dsuA_succ, dsuA_succ]
      have h1 : (dsuA k)^[j + 1 + 1] j < (dsuA k)^[j + 1 + 1] (j + 1) :=
        (hmono.iterate _) (Nat.lt_succ_self j)
      have h2 : (dsuA k)^[j + 1] j < (dsuA k)^[j + 1 + 1] j := by
        rw [Function.iterate_succ_apply' (dsuA k) (j + 1)]
        exact hgt _
      exact h2.trans h1

theorem dsuA_at_zero (k : ℕ) : dsuA k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dsuA_succ]; simpa using ih

theorem dsuA_le_succ (k j : ℕ) : dsuA k j + j ≤ dsuA (k + 1) j := by
  rw [dsuA_succ, Function.iterate_succ_apply]
  exact dsu_iterate_ge (dsuA_gt_and_strictMono k).1 j _

theorem dsuA_one (j : ℕ) : dsuA 1 j = 2 * j + 1 := by
  rw [dsuA_succ]
  have : ∀ i x, (dsuA 0)^[i] x = x + i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => intro x; rw [Function.iterate_succ_apply', ih, dsuA_zero]; omega
  rw [this]
  omega

theorem dsuA_one_iterate (i j : ℕ) : (dsuA 1)^[i] j + 1 = 2 ^ i * (j + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', dsuA_one, pow_succ]
    linear_combination 2 * ih

theorem dsuA_two (j : ℕ) : dsuA 2 j + 1 = 2 ^ (j + 1) * (j + 1) := by
  rw [dsuA_succ]
  exact dsuA_one_iterate (j + 1) j

theorem dsuA_three_one : dsuA 3 1 = 2047 := by
  have h1 : dsuA 2 1 = 7 := by have := dsuA_two 1; norm_num at this; omega
  have h7 : dsuA 2 7 = 2047 := by have := dsuA_two 7; norm_num at this; omega
  rw [dsuA_succ, Function.iterate_succ_apply', Function.iterate_one, h1, h7]

theorem dsuA_two_gt (j : ℕ) (hj : 1 ≤ j) : 2 ^ (j + 1) < dsuA 2 j := by
  have h := dsuA_two j
  have hp : 2 ≤ 2 ^ (j + 1) :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith

set_option exponentiation.threshold 2100 in
/-- For all `k ≥ 0` and `j ≥ 0`:

1. `A_k(j) > j`, and `A_k` is strictly increasing in `j`;
2. `A_k(j) ≥ A_{k-1}(j)` for `k ≥ 1`, with equality only for `j = 0`, where `A_k(0) = 1`;
3. `A_1(j) = 2j + 1` and `A_2(j) = 2^{j+1}(j + 1) - 1`;
4. `A_3(1) = 2047`, and `A_4(1) > 2^{2048}`.

In Lean: part 2 for `k + 1` in place of `k`, and the formula for `A_2` in the form
`A_2(j) + 1 = 2^{j+1}(j + 1)`, with no subtraction. -/
@[book "prop:dsu-ackermann-values"]
theorem dsu_ackermann_values :
    (∀ k j, j < dsuA k j) ∧ (∀ k, StrictMono (dsuA k)) ∧
    (∀ k j, dsuA k j ≤ dsuA (k + 1) j) ∧ (∀ k j, dsuA k j = dsuA (k + 1) j ↔ j = 0) ∧
    (∀ k, dsuA k 0 = 1) ∧
    (∀ j, dsuA 1 j = 2 * j + 1) ∧ (∀ j, dsuA 2 j + 1 = 2 ^ (j + 1) * (j + 1)) ∧
    dsuA 3 1 = 2047 ∧ 2 ^ 2048 < dsuA 4 1 := by
  refine ⟨fun k => (dsuA_gt_and_strictMono k).1, fun k => (dsuA_gt_and_strictMono k).2,
    fun k j => (Nat.le_add_right _ _).trans (dsuA_le_succ k j), fun k j => ⟨fun h => ?_, ?_⟩,
    dsuA_at_zero, dsuA_one, dsuA_two, dsuA_three_one, ?_⟩
  · have := dsuA_le_succ k j
    omega
  · rintro rfl
    rw [dsuA_at_zero, dsuA_at_zero]
  · have h4 : dsuA 4 1 = dsuA 3 2047 := by
      rw [dsuA_succ, Function.iterate_succ_apply', Function.iterate_one, dsuA_three_one]
    have h32 : dsuA 2 2047 ≤ dsuA 3 2047 :=
      (Nat.le_add_right _ _).trans (dsuA_le_succ 2 2047)
    rw [h4]
    exact lt_of_lt_of_le (dsuA_two_gt 2047 (by norm_num)) h32

/-- `A_k(1) ≥ k + 2`. -/
theorem dsuA_one_ge (k : ℕ) : k + 2 ≤ dsuA k 1 := by
  induction k with
  | zero => simp [dsuA_zero]
  | succ k ih =>
    rw [dsuA_succ]
    change k + 1 + 2 ≤ dsuA k (dsuA k 1)
    have := (dsuA_gt_and_strictMono k).1 (dsuA k 1)
    omega

theorem dsu_exists_ackermann_ge (n : ℕ) : ∃ k, n ≤ dsuA k 1 :=
  ⟨n, (Nat.le_add_right n 2).trans (dsuA_one_ge n)⟩

/-- For an integer `n ≥ 1`, the **inverse Ackermann function** is
`α(n) = min { k ≥ 0 : A_k(1) ≥ n }`.

In Lean: defined for all `n`, with `α(0) = 0`. -/
@[book "def:dsu-inverse-ackermann"]
def dsuAlpha (n : ℕ) : ℕ := Nat.find (dsu_exists_ackermann_ge n)

set_option exponentiation.threshold 2100 in
/-- `α(n) ≤ 4` for all `n ≤ 2 ^ 2048`. In particular, `α(n) ≤ 4` for all `n ≤ 10 ^ 616`. -/
@[book "prop:dsu-alpha-small"]
theorem dsu_alpha_small : (∀ n, n ≤ 2 ^ 2048 → dsuAlpha n ≤ 4) ∧
    ∀ n, n ≤ 10 ^ 616 → dsuAlpha n ≤ 4 := by
  have h : ∀ n, n ≤ 2 ^ 2048 → dsuAlpha n ≤ 4 := fun n hn =>
    Nat.find_min' _ (hn.trans dsu_ackermann_values.2.2.2.2.2.2.2.2.le)
  exact ⟨h, fun n hn => h n (hn.trans (by norm_num))⟩

/-! ### Level and iteration -/

/-- Let `x` be a node that is not a root and has `rank(x) ≥ 1`. Its level and its iteration
are
`level(x) = max { k : A_k(rank(x)) ≤ rank(p(x)) }`,
`iter(x) = max { i : A_{level(x)}^{(i)}(rank(x)) ≤ rank(p(x)) }`.

In Lean: `dsuLevel rx rp` and `dsuIter rx rp` for `rx = rank(x)` and `rp = rank(p(x))`, as
the largest values up to `rp`. `dsu_level_spec` shows that they are the maxima of the book
when `1 ≤ rx < rp`. -/
@[book "def:dsu-level"]
def dsuLevel (rx rp : ℕ) : ℕ := Nat.findGreatest (fun k => dsuA k rx ≤ rp) rp

/-- The iteration `iter(x)` of a node, for `rx = rank(x)` and `rp = rank(p(x))`: the largest
`i ≤ rp` with `A_{level(x)}^{(i)}(rx) ≤ rp`. See `dsuLevel`. -/
@[book "def:dsu-level"]
def dsuIter (rx rp : ℕ) : ℕ :=
  Nat.findGreatest (fun i => (dsuA (dsuLevel rx rp))^[i] rx ≤ rp) rp

/-- For `1 ≤ rank(x) < rank(p(x))`, the level is the largest `k` with
`A_k(rank(x)) ≤ rank(p(x))`, and the iteration is at least `1` and the largest `i` with
`A_{level(x)}^{(i)}(rank(x)) ≤ rank(p(x))`. -/
theorem dsu_level_spec {rx rp : ℕ} (h1 : 1 ≤ rx) (h2 : rx < rp) :
    dsuA (dsuLevel rx rp) rx ≤ rp ∧ (∀ k, dsuA k rx ≤ rp → k ≤ dsuLevel rx rp) ∧
    (dsuA (dsuLevel rx rp))^[dsuIter rx rp] rx ≤ rp ∧ 1 ≤ dsuIter rx rp ∧
    ∀ i, (dsuA (dsuLevel rx rp))^[i] rx ≤ rp → i ≤ dsuIter rx rp := by
  have hk : ∀ k, dsuA k rx ≤ rp → k ≤ rp := fun k hk => by
    have := (dsuA_gt_and_strictMono k).2.monotone h1
    have := dsuA_one_ge k
    omega
  have hl : dsuA (dsuLevel rx rp) rx ≤ rp :=
    Nat.findGreatest_spec (P := fun k => dsuA k rx ≤ rp) (Nat.zero_le rp)
      (by rw [dsuA_zero]; omega)
  have hi : ∀ i, (dsuA (dsuLevel rx rp))^[i] rx ≤ rp → i ≤ rp := fun i hi => by
    have := dsu_iterate_ge (dsuA_gt_and_strictMono (dsuLevel rx rp)).1 i rx
    omega
  have h1i : (dsuA (dsuLevel rx rp))^[1] rx ≤ rp := hl
  refine ⟨hl, fun k hk' => Nat.le_findGreatest (hk k hk') hk', ?_, ?_,
    fun i hi' => Nat.le_findGreatest (hi i hi') hi'⟩
  · exact Nat.findGreatest_spec (P := fun i => (dsuA (dsuLevel rx rp))^[i] rx ≤ rp)
      (hi 1 h1i) h1i
  · exact Nat.le_findGreatest (hi 1 h1i) h1i

end Math3.D12
