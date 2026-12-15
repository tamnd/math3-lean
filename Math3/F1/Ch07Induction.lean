/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.F1.Ch05Functions

/-!
# F1 Chapter 7: Induction

This module states and proves the results of Chapter 7 of the volume F1.

* The natural numbers are Lean's `ℕ`, and the four properties of the book are proved for it.
  The principle of induction, induction from a starting number `m`, strong induction and the
  well-ordering principle are proved, the last two from ordinary induction as in the book.
* The sums of Section 2 (Gauss, geometric, Bernoulli) are stated over `ℝ` with Mathlib's
  `Finset` sums. The tromino tiling is stated for boards of squares `(x, y)` in `ℕ × ℕ`: an
  L-tromino is a 2 by 2 block with one square removed, and a tiling is a finite family of
  pairwise disjoint L-trominoes whose union is the set.
* Sum and product notation, the factorial, the Fibonacci numbers and the binomial coefficients
  are defined by the recursions of the book, and each one is proved equal to the Mathlib form
  (`Finset.sum`, `Finset.prod`, `Nat.factorial`, `Nat.fib`, `Nat.choose`). The results about
  them are stated for the Mathlib forms.
* The count of calls of the recursive Fibonacci function, and the iterative algorithm, are
  defined and proved correct.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F1

open Finset

/-! ### The natural numbers and induction -/

/-- The natural numbers are the numbers `0, 1, 2, 3, ...`, and `ℕ` is the set of them. For each
`n ∈ ℕ` the number `n + 1` is the successor of `n`. We use these properties.

1. `0 ∈ ℕ`, and if `n ∈ ℕ`, then `n + 1 ∈ ℕ`.
2. `0` is not the successor of a natural number: `n + 1 ≠ 0` for each `n ∈ ℕ`.
3. Different numbers have different successors: if `n + 1 = m + 1`, then `n = m`.
4. If a set `S ⊆ ℕ` contains 0 and contains `n + 1` whenever it contains `n`, then `S = ℕ`.

In Lean: the natural numbers are the type `ℕ`, built from `0` and the successor. The four
properties are `natNumbers_properties`. -/
@[book "def:natural-numbers"]
abbrev NatNumbers :=
  ℕ

theorem natNumbers_eq : NatNumbers = ℕ :=
  rfl

/-- The four properties of the natural numbers. The first one holds by the type of `n + 1`. -/
theorem natNumbers_properties :
    (∀ n : ℕ, n + 1 ≠ 0) ∧ (∀ n m : ℕ, n + 1 = m + 1 → n = m) ∧
    ∀ S : Set ℕ, 0 ∈ S → (∀ n ∈ S, n + 1 ∈ S) → S = Set.univ := by
  refine ⟨fun n => Nat.succ_ne_zero n, fun n m h => Nat.succ.inj h, fun S h0 hs => ?_⟩
  refine Set.eq_univ_of_forall fun n => ?_
  induction n with
  | zero => exact h0
  | succ k ih => exact hs k ih

/-- Let `P(n)` be a statement about a natural number `n`. Suppose that `P(0)` is true, and that
for each `k ∈ ℕ`, if `P(k)` is true, then `P(k + 1)` is true. Then `P(n)` is true for each
`n ∈ ℕ`. -/
@[book "thm:induction"]
theorem ind_principle (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) : ∀ n, P n := by
  have hS := natNumbers_properties.2.2 {n | P n} h0 hs
  exact fun n => Set.eq_univ_iff_forall.1 hS n

/-- Let `m ∈ ℕ`, and let `P(n)` be a statement about a natural number `n`. Suppose that `P(m)`
is true, and that for each `k ≥ m`, if `P(k)` is true, then `P(k + 1)` is true. Then `P(n)` is
true for each `n ≥ m`. -/
@[book "cor:ind-start-at-m"]
theorem ind_start_at_m (m : ℕ) (P : ℕ → Prop) (hm : P m) (hs : ∀ k ≥ m, P k → P (k + 1)) :
    ∀ n ≥ m, P n := by
  have hQ : ∀ j, P (m + j) :=
    ind_principle (fun j => P (m + j)) (by simpa using hm)
      fun j hj => by simpa [Nat.add_assoc] using hs (m + j) (Nat.le_add_right m j) hj
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hQ j

/-! ### Proofs by induction -/

/-- For each `n ≥ 1`, `1 + 2 + ... + n = n(n + 1)/2`.

In Lean: the sum is over the numbers `i` with `1 ≤ i ≤ n`, in `ℝ`. -/
@[book "prop:gauss-sum"]
theorem gauss_sum (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Icc 1 n, (i : ℝ) = n * (n + 1) / 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- Let `r` be a real number with `r ≠ 1`. For each `n ∈ ℕ`,
`1 + r + r^2 + ... + r^n = (r^(n+1) - 1)/(r - 1)`. -/
@[book "prop:finite-geometric-sum"]
theorem finite_geometric_sum (r : ℝ) (hr : r ≠ 1) (n : ℕ) :
    ∑ i ∈ range (n + 1), r ^ i = (r ^ (n + 1) - 1) / (r - 1) := by
  have h : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  induction n with
  | zero => simp [div_self h]
  | succ k ih =>
    rw [sum_range_succ, ih]
    field_simp
    ring

/-- Let `x` be a real number with `x ≥ -1`. For each `n ∈ ℕ`, `(1 + x)^n ≥ 1 + nx`. -/
@[book "prop:bernoulli-inequality"]
theorem bernoulli_inequality (x : ℝ) (hx : -1 ≤ x) (n : ℕ) : (1 + x) ^ n ≥ 1 + n * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ 1 + x := by linarith
    have h2 : (1 + k * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    rw [pow_succ]
    push_cast
    nlinarith

/-! ### Tromino tilings -/

/-- The square `[a, a + s) × [b, b + s)` of squares `(x, y)` of the grid `ℕ × ℕ`. -/
def indSquare (a b s : ℕ) : Finset (ℕ × ℕ) :=
  Ico a (a + s) ×ˢ Ico b (b + s)

theorem mem_indSquare {a b s x y : ℕ} :
    (x, y) ∈ indSquare a b s ↔ a ≤ x ∧ x < a + s ∧ b ≤ y ∧ y < b + s := by
  simp [indSquare, and_assoc]

/-- The board of `2^n` by `2^n` squares. -/
def indBoard (n : ℕ) : Finset (ℕ × ℕ) :=
  indSquare 0 0 (2 ^ n)

/-- An L-tromino: a block of 2 by 2 squares with one of its four squares removed. -/
def IsLTromino (T : Finset (ℕ × ℕ)) : Prop :=
  ∃ x y : ℕ, ∃ c ∈ indSquare x y 2, T = (indSquare x y 2).erase c

/-- A set of squares can be tiled by L-trominoes when it is the union of a finite family of
pairwise disjoint L-trominoes. -/
def TrominoTileable (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ P : Finset (Finset (ℕ × ℕ)), (∀ T ∈ P, IsLTromino T) ∧
    (P : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id ∧ P.sup id = S

theorem trominoTileable_of_isLTromino {T : Finset (ℕ × ℕ)} (hT : IsLTromino T) :
    TrominoTileable T :=
  ⟨{T}, by simpa using hT, by simp, by simp⟩

theorem trominoTileable_empty : TrominoTileable ∅ :=
  ⟨∅, by simp, by simp, by simp⟩

/-- The union of two disjoint sets that can be tiled can be tiled. -/
theorem TrominoTileable.union {A B : Finset (ℕ × ℕ)} (hA : TrominoTileable A)
    (hB : TrominoTileable B) (hAB : Disjoint A B) : TrominoTileable (A ∪ B) := by
  classical
  obtain ⟨P, hP, hPd, rfl⟩ := hA
  obtain ⟨Q, hQ, hQd, rfl⟩ := hB
  refine ⟨P ∪ Q, ?_, ?_, sup_union⟩
  · intro T hT
    rcases mem_union.1 hT with h | h
    · exact hP T h
    · exact hQ T h
  · rw [coe_union]
    refine hPd.union hQd fun T hT T' hT' _ => ?_
    exact hAB.mono (le_sup (f := id) hT) (le_sup (f := id) hT')

/-- The step of the tiling proof: four tiled parts and one tromino, all disjoint. -/
theorem trominoTileable_of_parts {A B C D T S : Finset (ℕ × ℕ)} (hA : TrominoTileable A)
    (hB : TrominoTileable B) (hC : TrominoTileable C) (hD : TrominoTileable D)
    (hT : IsLTromino T) (h1 : Disjoint A B) (h2 : Disjoint C D) (h3 : Disjoint (A ∪ B) (C ∪ D))
    (h4 : Disjoint (A ∪ B ∪ (C ∪ D)) T) (hS : A ∪ B ∪ (C ∪ D) ∪ T = S) :
    TrominoTileable S :=
  hS ▸ ((hA.union hB h1).union (hC.union hD h2) h3).union (trominoTileable_of_isLTromino hT) h4

/-- The inductive step of the tiling proof, for a square of side `2m` cut into four quarters
of side `m`. -/
theorem trominoTileable_step (m : ℕ) (hm : 1 ≤ m)
    (ih : ∀ a b q, q ∈ indSquare a b m → TrominoTileable ((indSquare a b m).erase q))
    (a b : ℕ) (p : ℕ × ℕ) (hp : p ∈ indSquare a b (2 * m)) :
    TrominoTileable ((indSquare a b (2 * m)).erase p) := by
  obtain ⟨p1, p2⟩ := p
  rw [mem_indSquare] at hp
  by_cases h1 : p1 < a + m <;> by_cases h2 : p2 < b + m
  · refine trominoTileable_of_parts (ih a b (p1, p2) ?_) (ih (a + m) b (a + m, b + m - 1) ?_)
      (ih a (b + m) (a + m - 1, b + m) ?_) (ih (a + m) (b + m) (a + m, b + m) ?_)
      ⟨a + m - 1, b + m - 1, (a + m - 1, b + m - 1), ?_, rfl⟩ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [mem_indSquare]; omega)
      | (rw [disjoint_left]; rintro ⟨x, y⟩
         simp only [mem_union, mem_erase, mem_indSquare, ne_eq, Prod.mk.injEq]; omega)
      | (ext ⟨x, y⟩
         simp only [mem_union, mem_erase, mem_indSquare, ne_eq, Prod.mk.injEq]; omega)
  · refine trominoTileable_of_parts (ih a b (a + m - 1, b + m - 1) ?_)
      (ih (a + m) b (a + m, b + m - 1) ?_) (ih a (b + m) (p1, p2) ?_)
      (ih (a + m) (b + m) (a + m, b + m) ?_)
      ⟨a + m - 1, b + m - 1, (a + m - 1, b + m), ?_, rfl⟩ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [mem_indSquare]; omega)
      | (rw [disjoint_left]; rintro ⟨x, y⟩
         simp only [mem_union, mem_erase, mem_indSquare, ne_eq, Prod.mk.injEq]; omega)
      | (ext ⟨x, y⟩
         simp only [mem_union, mem_erase, mem_indSquare, ne_eq, Prod.mk.injEq]; omega)
  · refine trominoTileable_of_parts (ih a b (a + m - 1, b + m - 1) ?_) (ih (a + m) b (p1, p2) ?_)
      (ih a (b + m) (a + m - 1, b + m) ?_) (ih (a + m) (b + m) (a + m, b + m) ?_)
      ⟨a + m - 1, b + m - 1, (a + m, b + m - 1), ?_, rfl⟩ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [mem_indSquare]; omega)
      | (rw [disjoint_left]; rintro ⟨x, y⟩
         simp only [mem_union, mem_erase, mem_indSquare, ne_eq, Prod.mk.injEq]; omega)
      | (ext ⟨x, y⟩
         simp only [mem_union, mem_erase, mem_indSquare, ne_eq, Prod.mk.injEq]; omega)
  · refine trominoTileable_of_parts (ih a b (a + m - 1, b + m - 1) ?_)
      (ih (a + m) b (a + m, b + m - 1) ?_) (ih a (b + m) (a + m - 1, b + m) ?_)
      (ih (a + m) (b + m) (p1, p2) ?_)
      ⟨a + m - 1, b + m - 1, (a + m, b + m), ?_, rfl⟩ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [mem_indSquare]; omega)
      | (rw [disjoint_left]; rintro ⟨x, y⟩
         simp only [mem_union, mem_erase, mem_indSquare, ne_eq, Prod.mk.injEq]; omega)
      | (ext ⟨x, y⟩
         simp only [mem_union, mem_erase, mem_indSquare, ne_eq, Prod.mk.injEq]; omega)

/-- For each `n ≥ 1` and each square of a board of `2^n` by `2^n` squares, the board with this
square removed can be tiled by L-trominoes.

In Lean: the board is `indBoard n`, the squares `(x, y)` with `x, y < 2^n`. The proof shows the
claim for each square of side `2^n` in the grid, at any place, by induction on `n`. -/
@[book "prop:ind-tromino"]
theorem ind_tromino (n : ℕ) (hn : 1 ≤ n) (p : ℕ × ℕ) (hp : p ∈ indBoard n) :
    TrominoTileable ((indBoard n).erase p) := by
  suffices h : ∀ a b q, q ∈ indSquare a b (2 ^ n) →
      TrominoTileable ((indSquare a b (2 ^ n)).erase q) from h 0 0 p hp
  clear hp p
  induction n, hn using Nat.le_induction with
  | base =>
    intro a b q hq
    exact trominoTileable_of_isLTromino ⟨a, b, q, hq, rfl⟩
  | succ k hk ih =>
    intro a b q hq
    rw [pow_succ, mul_comm] at hq ⊢
    exact trominoTileable_step (2 ^ k) (Nat.one_le_two_pow) ih a b q hq

/-! ### Strong induction -/

/-- Let `P(n)` be a statement about a natural number `n`. Assume that `P(0)` is true, and that
for each `k ∈ ℕ`, if `P(0), P(1), ..., P(k)` are all true, then `P(k + 1)` is true. Then `P(n)`
is true for each `n ∈ ℕ`. -/
@[book "thm:strong-induction"]
theorem strong_induction (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, (∀ j ≤ k, P j) → P (k + 1)) :
    ∀ n, P n := by
  have hQ : ∀ n, ∀ j ≤ n, P j := by
    refine ind_principle (fun n => ∀ j ≤ n, P j) ?_ ?_
    · intro j hj
      rw [Nat.le_zero.1 hj]
      exact h0
    · intro k hk j hj
      rcases Nat.lt_or_eq_of_le hj with h | h
      · exact hk j (Nat.lt_succ_iff.1 h)
      · rw [h]
        exact hs k hk
  exact fun n => hQ n n le_rfl

/-- Each natural number `n ≥ 2` is a product of one or more primes.

In Lean: `n` is the product of a nonempty list of primes. -/
@[book "prop:ind-prime-product"]
theorem ind_prime_product (n : ℕ) (hn : 2 ≤ n) :
    ∃ l : List ℕ, l ≠ [] ∧ (∀ p ∈ l, p.Prime) ∧ l.prod = n := by
  refine ⟨n.primeFactorsList, ?_, fun p hp => Nat.prime_of_mem_primeFactorsList hp,
    Nat.prod_primeFactorsList (by omega)⟩
  rw [Ne, Nat.primeFactorsList_eq_nil]
  omega

/-! ### The well-ordering principle -/

/-- Let `S` be a subset of `ℕ`. An element `m ∈ S` is a least element of `S` if `m ≤ s` for
each `s ∈ S`. -/
@[book "def:least-element"]
def IndIsLeast (S : Set ℕ) (m : ℕ) : Prop :=
  m ∈ S ∧ ∀ s ∈ S, m ≤ s

theorem indIsLeast_iff (S : Set ℕ) (m : ℕ) : IndIsLeast S m ↔ IsLeast S m :=
  Iff.rfl

/-- Each nonempty subset of `ℕ` has a least element. -/
@[book "thm:well-ordering"]
theorem well_ordering (S : Set ℕ) (hS : S.Nonempty) : ∃ m, IndIsLeast S m := by
  by_contra h
  have hnot : ∀ n, n ∉ S := by
    refine strong_induction (fun n => n ∉ S) ?_ ?_
    · intro h0
      exact h ⟨0, h0, fun s _ => Nat.zero_le s⟩
    · intro k hk hk1
      refine h ⟨k + 1, hk1, fun s hs => ?_⟩
      by_contra hlt
      exact hk s (by omega) hs
  obtain ⟨n, hn⟩ := hS
  exact hnot n hn

/-- Assume that each nonempty subset of `ℕ` has a least element. Let `P(n)` be a statement with
`P(0)` true, and with `P(k) ⇒ P(k + 1)` for each `k ∈ ℕ`. Then `P(n)` is true for each
`n ∈ ℕ`. -/
@[book "prop:well-ordering-gives-induction"]
theorem well_ordering_gives_induction
    (hwo : ∀ S : Set ℕ, S.Nonempty → ∃ m, IndIsLeast S m)
    (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) : ∀ n, P n := by
  by_contra h
  obtain ⟨m, hmC, hmin⟩ := hwo {n | ¬ P n} (not_forall.1 h)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun hm0 => ?_
    exact hmC (hm0 ▸ h0)
  have hk : P k := by
    by_contra hk
    have := hmin k hk
    omega
  exact hmC (hs k hk)

/-! ### Recursive definitions -/

/-- Let `(a_n)` and `(b_n)` be two sequences with `a_0 = b_0`. Let `g` be a function, and assume
that `a_(k+1) = g(k, a_k)` and `b_(k+1) = g(k, b_k)` for each `k ∈ ℕ`. Then `a_n = b_n` for each
`n ∈ ℕ`. -/
@[book "prop:recursion-unique"]
theorem recursion_unique {α : Type*} (a b : Sequence α) (g : ℕ → α → α) (h0 : a 0 = b 0)
    (ha : ∀ k, a (k + 1) = g k (a k)) (hb : ∀ k, b (k + 1) = g k (b k)) : ∀ n, a n = b n :=
  ind_principle (fun n => a n = b n) h0 fun k hk => by rw [ha, hb, hk]

/-- Let `a_1, a_2, a_3, ...` be numbers. The sum notation `∑_{i=1}^{n} a_i` is defined by
recursion on `n`: the sum for `n = 0` is `0`, and the sum for `k + 1` is the sum for `k` plus
`a_(k+1)`.

In Lean: the numbers are in a commutative monoid `M` under addition, such as `ℝ`. -/
@[book "def:sum-notation"]
def indSum {M : Type*} [AddCommMonoid M] (a : ℕ → M) : ℕ → M
  | 0 => 0
  | k + 1 => indSum a k + a (k + 1)

/-- The sum notation is Mathlib's sum over the numbers `i` with `1 ≤ i ≤ n`. -/
theorem indSum_eq {M : Type*} [AddCommMonoid M] (a : ℕ → M) (n : ℕ) :
    indSum a n = ∑ i ∈ Icc 1 n, a i := by
  induction n with
  | zero => rfl
  | succ k ih => rw [indSum, ih, sum_Icc_succ_top (by omega)]

/-- The product notation `∏_{i=1}^{n} a_i` is defined by recursion on `n`: the product for
`n = 0` is `1`, and the product for `k + 1` is the product for `k` times `a_(k+1)`. -/
@[book "def:product-notation"]
def indProd {M : Type*} [CommMonoid M] (a : ℕ → M) : ℕ → M
  | 0 => 1
  | k + 1 => indProd a k * a (k + 1)

/-- The product notation is Mathlib's product over the numbers `i` with `1 ≤ i ≤ n`. -/
theorem indProd_eq {M : Type*} [CommMonoid M] (a : ℕ → M) (n : ℕ) :
    indProd a n = ∏ i ∈ Icc 1 n, a i := by
  induction n with
  | zero => rfl
  | succ k ih => rw [indProd, ih, prod_Icc_succ_top (by omega)]

/-- The factorial of `n ∈ ℕ` is defined by `0! = 1` and `(k + 1)! = (k + 1) · k!`. So
`n! = ∏_{i=1}^{n} i`. -/
@[book "def:factorial"]
def indFactorial : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * indFactorial k

/-- The factorial is Mathlib's `Nat.factorial`. -/
theorem indFactorial_eq (n : ℕ) : indFactorial n = n.factorial := by
  induction n with
  | zero => rfl
  | succ k ih => rw [indFactorial, ih, Nat.factorial_succ]

/-- The factorial is the product `n! = ∏_{i=1}^{n} i`. -/
@[book "def:factorial"]
theorem indFactorial_eq_indProd (n : ℕ) : indFactorial n = indProd (fun i => i) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [indFactorial, indProd, ih, mul_comm]

/-- The Fibonacci numbers `F_n` are defined by `F_0 = 0`, `F_1 = 1`, and
`F_(k+2) = F_(k+1) + F_k` for each `k ∈ ℕ`. -/
@[book "def:fibonacci"]
def indFib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => indFib (k + 1) + indFib k

/-- The Fibonacci numbers are Mathlib's `Nat.fib`. -/
theorem indFib_eq : ∀ n, indFib n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by rw [indFib, indFib_eq (k + 1), indFib_eq k, Nat.fib_add_two, add_comm]

/-- For each `n ∈ ℕ`, `F_1^2 + F_2^2 + ... + F_n^2 = F_n F_(n+1)`. -/
@[book "prop:fibonacci-squares"]
theorem fibonacci_squares (n : ℕ) :
    ∑ i ∈ Icc 1 n, Nat.fib i ^ 2 = Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.fib_add_two]
    ring

/-- For each `n ∈ ℕ`, `F_n < 2^n`. -/
@[book "prop:fibonacci-bound"]
theorem fibonacci_bound : ∀ n, Nat.fib n < 2 ^ n
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have h0 := fibonacci_bound k
    have h1 := fibonacci_bound (k + 1)
    rw [Nat.fib_add_two, pow_succ, pow_succ]
    rw [pow_succ] at h1
    generalize 2 ^ k = t at h0 h1 ⊢
    omega

/-- The number of calls `c_n` that the recursive function for `F_n` makes: `c_0 = c_1 = 1` and
`c_(k+2) = 1 + c_(k+1) + c_k`. -/
def fibCalls : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => 1 + fibCalls (k + 1) + fibCalls k

/-- For each `n ∈ ℕ`, the recursive function makes `c_n = 2F_(n+1) - 1` calls. -/
@[book "prop:ind-fib-calls"]
theorem ind_fib_calls : ∀ n, fibCalls n = 2 * Nat.fib (n + 1) - 1
  | 0 => by simp [fibCalls]
  | 1 => by simp [fibCalls]
  | k + 2 => by
    have h0 : fibCalls k = 2 * Nat.fib (k + 1) - 1 := ind_fib_calls k
    have h1 : fibCalls (k + 1) = 2 * Nat.fib (k + 2) - 1 := ind_fib_calls (k + 1)
    have e : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have p0 : 0 < Nat.fib (k + 1) := Nat.fib_pos.2 (by omega)
    have p1 : 0 < Nat.fib (k + 2) := Nat.fib_pos.2 (by omega)
    rw [fibCalls, show k + 2 + 1 = k + 3 from rfl]
    omega

/-- One round of the loop of the iterative algorithm: `(a, b)` becomes `(b, a + b)`. -/
def fibStep (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, p.1 + p.2)

/-- Fibonacci numbers by iteration: given `n ∈ ℕ`, set `(a, b) = (0, 1)`, repeat `n` times
`(a, b) := (b, a + b)`, and return `a`. -/
@[book "alg:fib-iter"]
def fibIter (n : ℕ) : ℕ :=
  (fibStep^[n] (0, 1)).1

/-- The loop invariant: after `k` rounds of the loop, `(a, b) = (F_k, F_(k+1))`. -/
theorem fibStep_iterate (k : ℕ) : fibStep^[k] (0, 1) = (Nat.fib k, Nat.fib (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, fibStep, Nat.fib_add_two]

/-- The iterative algorithm returns `F_n`. -/
@[book "alg:fib-iter"]
theorem fibIter_eq (n : ℕ) : fibIter n = Nat.fib n := by
  rw [fibIter, fibStep_iterate]

/-! ### The binomial theorem -/

/-- The binomial coefficients `C(n, k)`, for `n, k ∈ ℕ`, are defined by recursion on `n`:
`C(n, 0) = 1`, `C(0, k + 1) = 0`, and `C(n + 1, k + 1) = C(n, k) + C(n, k + 1)` (Pascal's
rule). -/
@[book "def:binomial-coefficient"]
def indChoose : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => indChoose n k + indChoose n (k + 1)

/-- The binomial coefficients are Mathlib's `Nat.choose`. -/
theorem indChoose_eq : ∀ n k, indChoose n k = n.choose k
  | _, 0 => by simp [indChoose]
  | 0, _ + 1 => by simp [indChoose]
  | n + 1, k + 1 => by
    rw [indChoose, indChoose_eq n k, indChoose_eq n (k + 1), Nat.choose_succ_succ]

/-- For each `n ∈ ℕ`: `C(n, k) = 0` for each `k > n`, and `C(n, n) = 1`. -/
@[book "lem:ind-choose-edge"]
theorem ind_choose_edge (n : ℕ) : (∀ k, n < k → n.choose k = 0) ∧ n.choose n = 1 :=
  ⟨fun _ hk => Nat.choose_eq_zero_of_lt hk, Nat.choose_self n⟩

/-- For `0 ≤ k ≤ n`, `C(n, k) = n! / (k! (n - k)!)`.

In Lean: the division is in `ℝ`. -/
@[book "prop:ind-choose-factorial"]
theorem ind_choose_factorial (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) = n.factorial / (k.factorial * (n - k).factorial) :=
  Nat.cast_choose ℝ hk

/-- For `n, k ∈ ℕ`, the set `{1, 2, ..., n}` has `C(n, k)` subsets with `k` elements. -/
@[book "prop:ind-choose-subsets"]
theorem ind_choose_subsets (n k : ℕ) :
    ((Icc 1 n).powerset.filter (fun A => A.card = k)).card = n.choose k := by
  rw [← powersetCard_eq_filter, card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]

/-- Let `a` and `b` be real numbers. For each `n ∈ ℕ`,
`(a + b)^n = ∑_{k=0}^{n} C(n, k) a^k b^(n-k)`. -/
@[book "thm:binomial-theorem"]
theorem binomial_theorem (a b : ℝ) (n : ℕ) :
    (a + b) ^ n = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * a ^ k * b ^ (n - k) := by
  rw [add_pow]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- For each `n ∈ ℕ`, `∑_{k=0}^{n} C(n, k) = 2^n`, and for each `n ≥ 1`,
`∑_{k=0}^{n} (-1)^k C(n, k) = 0`.

In Lean: the second sum is in `ℤ`. -/
@[book "cor:ind-row-sums"]
theorem ind_row_sums :
    (∀ n : ℕ, ∑ k ∈ range (n + 1), n.choose k = 2 ^ n) ∧
    ∀ n : ℕ, 1 ≤ n → ∑ k ∈ range (n + 1), ((-1) ^ k * n.choose k : ℤ) = 0 := by
  refine ⟨Nat.sum_range_choose, fun n hn => ?_⟩
  rw [Int.alternating_sum_range_choose, ite_eq_right_iff]
  omega

end Math3.F1
