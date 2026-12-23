/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Data.Int.Interval
import Math3.Core

/-!
# D2 Chapter 5: Partition Identities

The statements of Chapter 5 of D2 Combinatorics. A partition of `n` is a term of
`Nat.Partition n`, with the multiset `parts` of its parts. The conjugate of a partition is
`Nat.Partition.conjugate`, which transposes the Young diagram. Power series in `q` are elements of
`PowerSeries R` with `X` in the place of `q`, and infinite products are taken in the topology of
the coefficients.

These statements are not stated here: the generating functions of `prop:ptid-at-most-k-parts`
(only the equality of the counts is stated), the identity of Durfee `thm:ptid-durfee`, the product
form of `prop:ptid-k-regular` (only the equality of the counts is stated), the bijections of
Glaisher `thm:ptid-glaisher` and of Sylvester `thm:ptid-sylvester` (only the count of
`thm:ptid-sylvester` is stated), the involution of Franklin `prop:ptid-franklin-involution`, the
recurrence `thm:ptid-sigma-recurrence`, the triple product
`thm:ptid-triple-product` with `lem:ptid-wright` and `cor:ptid-gauss-identities`, and the
identities of Rogers and Ramanujan `thm:ptid-rogers-ramanujan` and `cor:ptid-rr-partitions`.
-/

namespace Math3.D2

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### The q-Pochhammer symbol and the Durfee square -/

/-- For an integer `n ≥ 0`, the q-Pochhammer symbol is
`(a; q)_n = (1 - a)(1 - aq)(1 - aq^2) ⋯ (1 - aq^{n-1})`, with `(a; q)_0 = 1`, and
`(q)_n = (q; q)_n`.

In Lean: `a` and `q` are elements of a commutative ring, such as a ring of power series.

Partial: The infinite product `(a; q)_∞` is left out. -/
@[book "def:ptid-q-pochhammer"]
def qPochhammerBook {R : Type*} [CommRing R] (a q : R) (n : ℕ) : R :=
  ∏ i ∈ range n, (1 - a * q ^ i)

/-- The Durfee square of a partition `λ = (λ_1, …, λ_ℓ)` is the largest square of `d × d` cells in
the upper left corner of its Ferrers diagram. Its side `d` is the largest `i` with `λ_i ≥ i`, and
`d = 0` for the empty partition.

In Lean: the parts in decreasing order are `p.parts.sort (· ≥ ·)`, and `λ_i` is the entry with the
index `i - 1`. Each `i` with `λ_i ≥ i` is at most `n`. -/
@[book "def:ptid-durfee-square"]
def durfeeBook {n : ℕ} (p : n.Partition) : ℕ :=
  ({i ∈ range (n + 1) | i ≤ (p.parts.sort (· ≥ ·)).getD (i - 1) 0} : Finset ℕ).sup id

/-! ### Partitions with at most `k` parts -/

/-- The number of parts of the conjugate of `p` is at most `k` exactly when each part of `p` is at
most `k`. -/
theorem card_conjugate_parts_le_iff {n : ℕ} (p : n.Partition) (k : ℕ) :
    Multiset.card p.conjugate.parts ≤ k ↔ ∀ i ∈ p.parts, i ≤ k := by
  have h1 : Multiset.card p.conjugate.parts = (YoungDiagram.ofPartition p).rowLen 0 := by
    simp only [Nat.Partition.conjugate, YoungDiagram.toPartition]
    rw [Multiset.coe_card, YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose]
  have h2 : ∀ i, i ∈ p.parts ↔ i ∈ (YoungDiagram.ofPartition p).rowLens := by
    intro i
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort]
  rw [h1]
  constructor
  · intro h i hi
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((h2 i).1 hi)
    rw [YoungDiagram.get_rowLens]
    exact ((YoungDiagram.ofPartition p).rowLen_anti 0 j (Nat.zero_le j)).trans h
  · intro h
    by_cases h0 : 0 < (YoungDiagram.ofPartition p).rowLens.length
    · have := h _ ((h2 _).2 (List.getElem_mem h0))
      rwa [YoungDiagram.get_rowLens] at this
    · rw [YoungDiagram.length_rowLens, not_lt, Nat.le_zero] at h0
      have h00 : (0, 0) ∉ YoungDiagram.ofPartition p := by
        rw [YoungDiagram.mem_iff_lt_colLen, h0]
        exact Nat.lt_irrefl 0
      rw [YoungDiagram.mem_iff_lt_rowLen, not_lt, Nat.le_zero] at h00
      rw [h00]
      exact Nat.zero_le k

/-- Let `k ≥ 0`. For each `n`, the number of partitions of `n` into at most `k` parts equals the
number of partitions of `n` with all parts at most `k`, and the generating function of the
partitions with at most `k` parts is `1/(q)_k`.

In Lean: the equality of the counts, by conjugation.

Partial: The generating function `1/(q)_k`, and the series `q^k/(q)_k` of the partitions with
exactly `k` parts, are left out. -/
@[book "prop:ptid-at-most-k-parts"]
theorem at_most_k_parts_book (n k : ℕ) :
    #{p : n.Partition | Multiset.card p.parts ≤ k} = #{p : n.Partition | ∀ i ∈ p.parts, i ≤ k} := by
  refine Finset.card_nbij' Nat.Partition.conjugate Nat.Partition.conjugate ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← card_conjugate_parts_le_iff, Nat.Partition.conjugate_conjugate]
    exact hp.2
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, (card_conjugate_parts_le_iff p k).2 hp.2⟩
  · intro p _
    exact Nat.Partition.conjugate_conjugate p
  · intro p _
    exact Nat.Partition.conjugate_conjugate p

/-! ### The theorems of Glaisher and Sylvester -/

/-- Let `k ≥ 2`. Then `∏_{j ≥ 1} (1 - q^{kj})/(1 - q^j) = ∏_{k ∤ j} 1/(1 - q^j)`. So for each `n`,
the partitions of `n` in which no part occurs `k` or more times are as many as the partitions of `n`
with no part divisible by `k`.

In Lean: the equality of the counts, which is
`Nat.Partition.card_restricted_eq_card_countRestricted`.

Partial: The identity of the two infinite products is left out. -/
@[book "prop:ptid-k-regular"]
theorem k_regular_book (n k : ℕ) (hk : 2 ≤ k) :
    #(Nat.Partition.restricted n (¬ k ∣ ·)) = #(Nat.Partition.countRestricted n k) :=
  Nat.Partition.card_restricted_eq_card_countRestricted n (by omega)

/-- The map `S` of Sylvester is a bijection from the partitions of `n` into odd parts to the
partitions of `n` into distinct parts. The number of different parts of `λ` equals the number of
runs of `S(λ)`.

In Lean: the equality of the counts, which is `Nat.Partition.card_odds_eq_card_distincts`.

Partial: The map `S`, the claim that it is a bijection, and the statement on the number of runs are
left out. -/
theorem sylvester_book (n : ℕ) : #(Nat.Partition.odds n) = #(Nat.Partition.distincts n) :=
  Nat.Partition.card_odds_eq_card_distincts n

/-! ### The pentagonal number theorem -/

/-- For an integer `k ≥ 1`, the pentagonal number with index `k` is `k(3k - 1)/2`. For every
integer `k`, the numbers `k(3k - 1)/2` are the generalized pentagonal numbers.

In Lean: the formula for each integer `k`. Mathlib has the same numbers as natural numbers in
`pentagonal`. -/
@[book "def:ptid-pentagonal-number"]
def pentagonalNumberBook (k : ℤ) : ℤ :=
  k * (3 * k - 1) / 2

/-- The pentagonal numbers of the book are those of Mathlib. -/
theorem pentagonalNumberBook_eq (k : ℤ) : pentagonalNumberBook k = (pentagonal k : ℤ) :=
  (natCast_pentagonal k).symm

/-- As formal power series in `q`, `∏_{j ≥ 1} (1 - q^j) = ∑_{k ∈ ℤ} (-1)^k q^{k(3k-1)/2}`.

In Lean: `PowerSeries.WithPiTopology.tprod_one_sub_X_pow`, with the series
`PowerSeries.pentagonalSeries` on the right. Its coefficient at the pentagonal number with index `k`
is `(-1)^k`, and the other coefficients are 0.

Partial: The second form of the series, with the sum over `k ≥ 1`, is left out. -/
@[book "thm:ptid-pentagonal"]
theorem pentagonal_book (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ∏' n, (1 - X ^ (n + 1) : PowerSeries R) = pentagonalSeries R ∧
      (∀ k : ℤ, (pentagonalSeries R).coeff (pentagonal k) = ((k.negOnePow : ℤ) : R)) ∧
      ∀ m : ℕ, m ∉ Set.range pentagonal → (pentagonalSeries R).coeff m = 0 :=
  ⟨WithPiTopology.tprod_one_sub_X_pow R, coeff_pentagonalSeries_pentagonal R,
    fun _ hm => coeff_pentagonalSeries_eq_zero R hm⟩
/-! ### Euler's recurrence -/

/-- The number `p(m)` of the partitions of an integer `m`, with `p(m) = 0` for `m < 0`. -/
def partitionCountBook (m : ℤ) : ℤ :=
  if m < 0 then 0 else Fintype.card m.toNat.Partition

/-- The pentagonal series times the series `∑ p(n) q^n` of the partitions is 1. -/
theorem pentagonalSeries_mul_partitionSeries :
    pentagonalSeries ℤ * mk (fun n => (Fintype.card n.Partition : ℤ)) = 1 := by
  have h2 := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun _ => True)
  have hr : ∀ n, Nat.Partition.restricted n (fun _ => True) = univ := by
    intro n
    ext x
    simp [Nat.Partition.restricted]
  simp only [hr, Finset.card_univ, ↓reduceIte] at h2
  have h3 := (WithPiTopology.hasProd_one_sub_X_pow ℤ).mul h2
  have h4 : (fun i : ℕ => (1 - X ^ (i + 1) : PowerSeries ℤ) * ∑' j : ℕ, X ^ ((i + 1) * j)) =
      fun _ => 1 := by
    funext i
    simp_rw [pow_mul]
    exact WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero (by simp)
  rw [h4] at h3
  exact h3.unique hasProd_one

/-- An integer `k` is at most its pentagonal number in absolute value. -/
theorem abs_le_pentagonal (k : ℤ) : -(pentagonal k : ℤ) ≤ k ∧ k ≤ pentagonal k := by
  have h := two_mul_natCast_pentagonal k
  rcases le_or_gt k 0 with hk | hk <;> constructor <;> nlinarith

/-- For `i ≤ n`, the coefficient of `q^i` in the pentagonal series as a sum over `|k| ≤ n`. -/
theorem coeff_pentagonalSeries_eq_sum (n i : ℕ) (hi : i ≤ n) :
    coeff i (pentagonalSeries ℤ) =
      ∑ k ∈ Icc (-(n : ℤ)) n, (k.negOnePow : ℤ) * if i = pentagonal k then 1 else 0 := by
  by_cases h : i ∈ Set.range pentagonal
  · obtain ⟨k0, rfl⟩ := h
    rw [coeff_pentagonalSeries_pentagonal, Finset.sum_eq_single k0]
    · rw [ite_eq_left rfl, mul_one, Int.cast_id]
    · intro k _ hk
      rw [ite_eq_right fun e => hk (pentagonal_injective e).symm, mul_zero]
    · intro hk0
      exfalso
      apply hk0
      have := abs_le_pentagonal k0
      rw [mem_Icc]
      constructor <;> omega
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right fun e => h ⟨k, e.symm⟩, mul_zero]

/-- A sum over `-n ≤ k ≤ n` as the term `k = 0` and the pairs `k, -k` for `1 ≤ k ≤ n`. -/
theorem sum_Icc_neg_eq (f : ℤ → ℤ) (n : ℕ) :
    ∑ k ∈ Icc (-(n : ℤ)) n, f k = f 0 + ∑ k ∈ Icc 1 n, (f k + f (-k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) =
        insert (-((n : ℤ) + 1)) (insert ((n : ℤ) + 1) (Icc (-(n : ℤ)) n)) := by
      ext x
      simp only [mem_Icc, mem_insert]
      push_cast
      omega
    rw [h, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring

/-- Put `p(m) = 0` for `m < 0`. For each `n ≥ 1`,
`p(n) = ∑_{k ≥ 1} (-1)^{k+1} (p(n - k(3k-1)/2) + p(n - k(3k+1)/2))`.

In Lean: the sum over `1 ≤ k ≤ n`, since the terms with `k > n` are 0. The proof multiplies the
pentagonal theorem of Mathlib, `PowerSeries.WithPiTopology.hasProd_one_sub_X_pow`, with the
product for the partitions, `Nat.Partition.hasProd_powerSeriesMk_card_restricted`, and compares
the coefficients of `q^n`. -/
@[book "thm:ptid-euler-recurrence"]
theorem euler_recurrence_book (n : ℕ) (hn : 1 ≤ n) :
    partitionCountBook n = ∑ k ∈ Icc 1 n, (-1) ^ (k + 1) *
      (partitionCountBook (n - k * (3 * k - 1) / 2) +
        partitionCountBook (n - k * (3 * k + 1) / 2)) := by
  have h0 := congrArg (coeff n) pentagonalSeries_mul_partitionSeries
  rw [coeff_one, ite_eq_right (by omega), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0
  have h1 : ∀ i ∈ range (n + 1), coeff i (pentagonalSeries ℤ) *
      coeff (n - i) (mk fun m => (Fintype.card m.Partition : ℤ)) =
        ∑ k ∈ Icc (-(n : ℤ)) n, (k.negOnePow : ℤ) *
          if i = pentagonal k then partitionCountBook (n - pentagonal k) else 0 := by
    intro i hi
    rw [mem_range] at hi
    rw [coeff_pentagonalSeries_eq_sum n i (by omega), Finset.sum_mul, coeff_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [← h, partitionCountBook, ite_eq_right (by omega), mul_one,
        show ((n : ℤ) - (i : ℤ)).toNat = n - i by omega]
    · rw [mul_zero, zero_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm] at h0
  have h2 : ∀ k ∈ Icc (-(n : ℤ)) n, ∑ i ∈ range (n + 1), (k.negOnePow : ℤ) *
      (if i = pentagonal k then partitionCountBook (n - pentagonal k) else 0) =
        (k.negOnePow : ℤ) * partitionCountBook (n - pentagonal k) := by
    intro k _
    rw [← Finset.mul_sum, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [mem_range, not_lt] at h
      rw [partitionCountBook, ite_eq_left (by omega)]
  rw [Finset.sum_congr rfl h2,
    sum_Icc_neg_eq (fun k => (k.negOnePow : ℤ) * partitionCountBook (n - pentagonal k))] at h0
  have h3 : ∀ k ∈ Icc 1 n,
      ((k : ℤ).negOnePow : ℤ) * partitionCountBook (n - pentagonal (k : ℤ)) +
        ((-(k : ℤ)).negOnePow : ℤ) * partitionCountBook (n - pentagonal (-(k : ℤ))) =
      -((-1) ^ (k + 1) * (partitionCountBook (n - k * (3 * k - 1) / 2) +
        partitionCountBook (n - k * (3 * k + 1) / 2))) := by
    intro k _
    rw [Int.negOnePow_neg, natCast_pentagonal, natCast_pentagonal,
      show -(k : ℤ) * (3 * -(k : ℤ) - 1) = k * (3 * k + 1) by ring, Int.coe_negOnePow_natCast]
    ring
  rw [Finset.sum_congr rfl h3, Finset.sum_neg_distrib, Int.negOnePow_zero,
    show pentagonal 0 = 0 by decide] at h0
  simp only [Units.val_one, Nat.cast_zero, sub_zero, one_mul] at h0
  linarith

end Math3.D2
