/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.Partition.Finpartition
import Math3.Core

/-!
# D2 Chapter 1: Involutions

The statements of Chapter 1 of D2 Combinatorics. A signed set is a finite set `A : Finset α` with a
sign `sgn : α → ℤˣ`, and a weighted set is a finite set with a weight `w : α → ℕ`. Dyck paths are
the Dyck words `DyckWord` of Mathlib, and binary trees are `BinaryTree Unit`.

These statements are not stated here: the infinite weighted sets of `def:invol-weighted-set`, the
involutions of `prop:invol-inclusion-exclusion` and `prop:invol-derangement-involution` (only the
counts that they give are stated), the tournaments (`lem:invol-distinct-scores` and the involution
of `thm:invol-vandermonde-tournaments`), the bijection of Garsia and Milne
`thm:invol-garsia-milne`, the bijections of `thm:invol-catalan-bijections` other than the one with
binary trees, the cycle lemma `thm:invol-cycle-lemma`, the proof of `cor:invol-catalan-third-proof`
by the cycle lemma, and the ballot numbers `cor:invol-ballot`.
-/

namespace Math3.D2

open Finset Polynomial
open scoped Nat

/-! ### Signed sets and involutions -/

/-- A weighted set is a set `A` with a weight `w : A → ℕ` such that only finitely many elements
have each weight. Its generating function is `A(x) = ∑_{a ∈ A} x^{w(a)}`.

In Lean: a finite set `A` with a weight `w`. The generating function is the polynomial
`∑ a ∈ A, X ^ w a` with integer coefficients. The coefficient of `X ^ m` is the number of the
elements of weight `m` (`coeff_weightGFBook`). -/
@[book "def:invol-weighted-set"]
noncomputable def weightGFBook {α : Type*} (A : Finset α) (w : α → ℕ) : ℤ[X] :=
  ∑ a ∈ A, X ^ w a

/-- The coefficient of `X ^ m` in the generating function of a weighted set is the number of the
elements of weight `m`. -/
theorem coeff_weightGFBook {α : Type*} (A : Finset α) (w : α → ℕ) (m : ℕ) :
    (weightGFBook A w).coeff m = #{a ∈ A | w a = m} := by
  rw [weightGFBook, finsetSum_coeff]
  simp only [coeff_X_pow, eq_comm (a := m)]
  rw [Finset.sum_boole]

/-- A signed set is a finite set `A` with a sign `sgn : A → {1, -1}`. Its signed sum is
`∑_{a ∈ A} sgn a = |A⁺| - |A⁻|`.

In Lean: a finite set `A : Finset α` with a sign `sgn : α → ℤˣ`. The signed sum is an integer. -/
@[book "def:invol-signed-set"]
def signedSumBook {α : Type*} (A : Finset α) (sgn : α → ℤˣ) : ℤ :=
  ∑ a ∈ A, (sgn a : ℤ)

/-- An involution of `A` is a map `ι` with `ι (ι a) = a`, and its fixed points are the `a` with
`ι a = a`. If `A` is a signed set, `ι` is sign-reversing when `sgn (ι a) = -sgn a` for each `a` that
is not a fixed point.

In Lean: a map `ι : α → α` that sends `A` into `A`, is an involution on `A`, and reverses the sign
of each point of `A` that it moves. -/
@[book "def:invol-sign-reversing"]
def IsSignReversingBook {α : Type*} (A : Finset α) (sgn : α → ℤˣ) (ι : α → α) : Prop :=
  (∀ a ∈ A, ι a ∈ A) ∧ (∀ a ∈ A, ι (ι a) = a) ∧ ∀ a ∈ A, ι a ≠ a → sgn (ι a) = -sgn a

/-- If an involution `ι` of `A` changes the sign of `g` at each point that it moves, the sum of `g`
over `A` is the sum over the fixed points. The values of `g` are in an additive group. -/
theorem sum_eq_sum_fixed_of_involution {α M : Type*} [AddCommGroup M] [DecidableEq α]
    (A : Finset α) (ι : α → α) (g : α → M) (hmem : ∀ a ∈ A, ι a ∈ A)
    (hinv : ∀ a ∈ A, ι (ι a) = a) (hg : ∀ a ∈ A, ι a ≠ a → g (ι a) = -g a) :
    ∑ a ∈ A, g a = ∑ a ∈ A with ι a = a, g a := by
  rw [← Finset.sum_filter_add_sum_filter_not A (fun a => ι a = a), add_eq_left]
  refine Finset.sum_involution (fun a _ => ι a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha
    rw [hg a ha.1 ha.2, add_neg_cancel]
  · intro a ha _
    exact (Finset.mem_filter.1 ha).2
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨hmem a ha.1, ?_⟩
    rw [hinv a ha.1]
    exact fun h => ha.2 h.symm
  · intro a ha
    exact hinv a (Finset.mem_filter.1 ha).1

/-- Let `ι` be a sign-reversing involution of a signed set `A`. Then the signed sum of `A` is the
signed sum of the fixed points of `ι`. If `A` also has a weight with `w (ι a) = w a`, the same holds
with `sgn a · x^{w(a)}` in place of `sgn a`. In particular, if all the fixed points are positive,
the signed sum is the number of the fixed points.

In Lean: the sum with the weight is an equation of polynomials. -/
@[book "thm:invol-signed-sum"]
theorem signed_sum_book {α : Type*} [DecidableEq α] (A : Finset α) (sgn : α → ℤˣ) (ι : α → α)
    (h : IsSignReversingBook A sgn ι) (w : α → ℕ) (hw : ∀ a ∈ A, w (ι a) = w a) :
    signedSumBook A sgn = ∑ a ∈ A with ι a = a, (sgn a : ℤ) ∧
      ∑ a ∈ A, C (sgn a : ℤ) * X ^ w a = ∑ a ∈ A with ι a = a, C (sgn a : ℤ) * X ^ w a ∧
      ((∀ a ∈ A, ι a = a → sgn a = 1) → signedSumBook A sgn = #{a ∈ A | ι a = a}) := by
  have h1 : signedSumBook A sgn = ∑ a ∈ A with ι a = a, (sgn a : ℤ) :=
    sum_eq_sum_fixed_of_involution A ι _ h.1 h.2.1 fun a ha hne => by
      rw [h.2.2 a ha hne, Units.val_neg]
  refine ⟨h1, sum_eq_sum_fixed_of_involution A ι _ h.1 h.2.1 fun a ha hne => ?_, fun hpos => ?_⟩
  · rw [h.2.2 a ha hne, hw a ha, Units.val_neg, C_neg, neg_mul]
  · rw [h1, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_filter] at ha
    rw [hpos a ha.1 ha.2, Units.val_one, Nat.cast_one]

/-- For `n ≥ 1` and `0 ≤ m ≤ n - 1`, `∑_{k=0}^{m} (-1)^k C(n, k) = (-1)^m C(n - 1, m)`.

In Lean: from `Int.alternating_sum_range_choose_eq_choose`. The identity holds for every `m`. -/
@[book "prop:invol-alternating-binomial"]
theorem alternating_binomial_book {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * n.choose k = (-1) ^ m * (n - 1).choose m := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact Int.alternating_sum_range_choose_eq_choose

/-- Inclusion and exclusion by an involution. Each `x ∈ U` has a set `P(x)` of properties. The set
`Ω` of the pairs `(x, T)` with `T ⊆ P(x)`, with the sign `(-1)^|T|`, has a sign-reversing involution
whose fixed points are the pairs `(x, ∅)` with `P(x) = ∅`. So the signed sum of `Ω` is the number of
the `x` with no property.

In Lean: the count that the involution gives. The signed sum of `Ω` is written as a sum over `x` of
a sum over the sets `T ⊆ P(x)`, and it is the number of the `x ∈ U` with `P(x) = ∅`.

Partial: The involution `ι` with its fixed points, and the formula with the sum over `J ⊆ [n]` of
`(-1)^|J| |A_J|`, are left out. -/
theorem inclusion_exclusion_book {α ι : Type*} [DecidableEq ι] (U : Finset α)
    (P : α → Finset ι) :
    ∑ x ∈ U, ∑ T ∈ (P x).powerset, (-1 : ℤ) ^ #T = #{x ∈ U | P x = ∅} := by
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_powerset_neg_one_pow_card, Finset.sum_boole]

/-- The number of derangements of `[n]` is `D_n = ∑_{k=0}^{n} (-1)^k C(n, k) (n - k)!`, from the
involution that toggles the least fixed point of `σ` in `T`.

In Lean: the formula for the number of derangements of `Fin n`, from
`card_derangements_fin_eq_numDerangements` and `numDerangements_sum`.

Partial: The involution on the pairs `(σ, T)` and its fixed points are left out. -/
theorem derangements_book (n : ℕ) :
    (Fintype.card (derangements (Fin n)) : ℤ) =
      ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * n.choose k * (n - k)! := by
  rw [card_derangements_fin_eq_numDerangements, numDerangements_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 := Nat.factorial_mul_ascFactorial k (n - k)
  have h2 := Nat.choose_mul_factorial_mul_factorial hkn
  rw [Nat.add_sub_cancel' hkn] at h1
  have h3 : (k + 1).ascFactorial (n - k) = n.choose k * (n - k)! := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k)
    rw [h1, ← h2]
    ring
  rw [h3, mul_assoc]
  push_cast
  ring

/-- The Vandermonde determinant: `det (x_i^{j-1}) = ∏_{i < j} (x_j - x_i)`. The book proves it by a
sign-reversing involution on the tournaments on `[n]`.

In Lean: the identity, from `Matrix.det_vandermonde`, with the rows of the matrix indexed from `0`.

Partial: The map `ι` on the tournaments, the claim that it is a sign-reversing involution that keeps
the weight, and the proof of the identity by it are left out. -/
theorem vandermonde_book {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    (Matrix.vandermonde x).det = ∏ i : Fin n, ∏ j ∈ Ioi i, (x j - x i) :=
  Matrix.det_vandermonde x

/-! ### Catalan objects -/

/-- A Dyck path of semilength `n` is a word in `U` and `D` with `n` letters of each kind such that
each prefix has at least as many letters `U` as letters `D`.

In Lean: a list of the steps `DyckStep.U` and `DyckStep.D` with as many of each, and each prefix
with at least as many `U` as `D`. These lists are the Dyck words `DyckWord` of Mathlib
(`isDyckPathBook_iff`). -/
@[book "def:invol-dyck-path"]
def IsDyckPathBook (l : List DyckStep) : Prop :=
  l.count DyckStep.U = l.count DyckStep.D ∧
    ∀ i, (l.take i).count DyckStep.D ≤ (l.take i).count DyckStep.U

/-- The Dyck paths are the lists of the Dyck words of Mathlib. -/
theorem isDyckPathBook_iff (l : List DyckStep) : IsDyckPathBook l ↔ ∃ p : DyckWord, p.toList = l :=
  ⟨fun h => ⟨⟨l, h.1, h.2⟩, rfl⟩, fun ⟨p, hp⟩ => hp ▸ ⟨p.count_U_eq_count_D, p.count_D_le_count_U⟩⟩

/-- A plane tree is a root together with a finite list `(T_1, …, T_k)` of plane trees, the subtrees
of the children of the root in order.

In Lean: an inductive type with one constructor, which takes the list of the subtrees. -/
@[book "def:invol-plane-tree"]
inductive PlaneTreeBook : Type
  | node : List PlaneTreeBook → PlaneTreeBook

/-- A partition of `[n]` into blocks is noncrossing if there are no `a < b < c < d` with `a` and `c`
in one block and `b` and `d` in another block.

In Lean: a partition of `Fin n`. If `a, c` lie in a block `B` and `b, d` in a block `B'`, then
`B = B'`. -/
@[book "def:invol-noncrossing-partition"]
def IsNoncrossingBook {n : ℕ} (P : Finpartition (univ : Finset (Fin n))) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d → ∀ B ∈ P.parts, ∀ B' ∈ P.parts,
    a ∈ B → c ∈ B → b ∈ B' → d ∈ B' → B = B'

/-- The Catalan families are in bijection, and each has `C_n` elements.

In Lean: the bijection between the Dyck words of semilength `n` and the binary trees with `n`
internal nodes, from `DyckWord.equivTreesOfNumNodesEq`, and the two counts, from
`DyckWord.card_dyckWord_semilength_eq_catalan` and `BinaryTree.treesOfNumNodesEq_card_eq_catalan`.

Partial: The bijections of parts 1, 3 and 4, with the plane trees, the triangulations and the
noncrossing partitions, are left out. -/
theorem catalan_bijections_book (n : ℕ) :
    Nonempty ({p : DyckWord // p.semilength = n} ≃ BinaryTree.treesOfNumNodesEq n) ∧
      Fintype.card {p : DyckWord // p.semilength = n} = catalan n ∧
      #(BinaryTree.treesOfNumNodesEq n) = catalan n :=
  ⟨⟨DyckWord.equivTreesOfNumNodesEq n⟩, DyckWord.card_dyckWord_semilength_eq_catalan n,
    BinaryTree.treesOfNumNodesEq_card_eq_catalan n⟩

/-- The number of Dyck paths of semilength `n` is
`C_n = C(2n + 1, n) / (2n + 1) = C(2n, n) / (n + 1)`.

In Lean: the count of the Dyck words, and the two formulas without division:
`(2n + 1) C_n = C(2n + 1, n)` and `(n + 1) C_n = C(2n, n)`. The book proves this with the cycle
lemma. -/
@[book "cor:invol-catalan-third-proof"]
theorem catalan_third_proof_book (n : ℕ) :
    Fintype.card {p : DyckWord // p.semilength = n} = catalan n ∧
      (2 * n + 1) * catalan n = (2 * n + 1).choose n ∧
      (n + 1) * catalan n = (2 * n).choose n := by
  have h1 : (n + 1) * catalan n = (2 * n).choose n := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  refine ⟨DyckWord.card_dyckWord_semilength_eq_catalan n, ?_, h1⟩
  have h2 : (2 * n + 1) * (2 * n).choose n = (2 * n + 1).choose (n + 1) * (n + 1) :=
    Nat.add_one_mul_choose_eq (2 * n) n
  rw [← Nat.choose_symm_half]
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  calc (n + 1) * ((2 * n + 1) * catalan n) = (2 * n + 1) * ((n + 1) * catalan n) := by ring
    _ = (2 * n + 1) * (2 * n).choose n := by rw [h1]
    _ = (2 * n + 1).choose (n + 1) * (n + 1) := h2
    _ = (n + 1) * (2 * n + 1).choose (n + 1) := by ring

end Math3.D2
