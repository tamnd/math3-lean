/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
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
recurrences `thm:ptid-euler-recurrence` and `thm:ptid-sigma-recurrence`, the triple product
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

In Lean: `a` and `q` are elements of a commutative ring, such as a ring of power series. The
infinite product `(a; q)_∞` is not defined here. -/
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

In Lean: the equality of the counts, by conjugation. The generating functions are not stated. -/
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
`Nat.Partition.card_restricted_eq_card_countRestricted`. The identity of products is not
stated. -/
@[book "prop:ptid-k-regular"]
theorem k_regular_book (n k : ℕ) (hk : 2 ≤ k) :
    #(Nat.Partition.restricted n (¬ k ∣ ·)) = #(Nat.Partition.countRestricted n k) :=
  Nat.Partition.card_restricted_eq_card_countRestricted n (by omega)

/-- The map `S` of Sylvester is a bijection from the partitions of `n` into odd parts to the
partitions of `n` into distinct parts. The number of different parts of `λ` equals the number of
runs of `S(λ)`.

In Lean: the equality of the counts, which is `Nat.Partition.card_odds_eq_card_distincts`. The map
`S` and the statement on runs are not stated. -/
@[book "thm:ptid-sylvester"]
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
`PowerSeries.pentagonalSeries` on the right. Its coefficient at the pentagonal number with index
`k` is `(-1)^k`, and the other coefficients are 0. The form with the sum over `k ≥ 1` is not
stated. -/
@[book "thm:ptid-pentagonal"]
theorem pentagonal_book (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ∏' n, (1 - X ^ (n + 1) : PowerSeries R) = pentagonalSeries R ∧
      (∀ k : ℤ, (pentagonalSeries R).coeff (pentagonal k) = ((k.negOnePow : ℤ) : R)) ∧
      ∀ m : ℕ, m ∉ Set.range pentagonal → (pentagonalSeries R).coeff m = 0 :=
  ⟨WithPiTopology.tprod_one_sub_X_pow R, coeff_pentagonalSeries_pentagonal R,
    fun _ hm => coeff_pentagonalSeries_eq_zero R hm⟩

end Math3.D2
