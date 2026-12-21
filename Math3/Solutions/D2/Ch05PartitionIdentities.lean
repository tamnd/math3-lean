/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D2.Ch05PartitionIdentities

/-!
# D2 Combinatorics, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of D2 Combinatorics, stated in
`Math3.Exercises.D2.Ch05PartitionIdentities`. The proof here is complete.
-/

namespace Math3.Solutions.D2

open Math3.Exercises.D2
open Finset

/-- Solution of the exercise `exr:ptid-at-most-k`. By conjugation (`Math3.D2.at_most_k_parts_book`),
count the partitions with all parts at most 2. Such a partition has `j` parts 2 and `n - 2j` parts
1, with `0 ≤ j ≤ n/2`. -/
@[book "exr:ptid-at-most-k"]
theorem ptidAtMostTwo : PtidAtMostTwo :=
  fun n => by
    rw [Math3.D2.at_most_k_parts_book n 2]
    have hsum : ∀ p : n.Partition, (∀ i ∈ p.parts, i ≤ 2) →
        p.parts.count 1 + 2 * p.parts.count 2 = n := by
      intro p hp
      have hsub : p.parts.toFinset ⊆ {1, 2} := by
        intro i hi
        rw [Multiset.mem_toFinset] at hi
        have h1 := p.parts_pos hi
        have h2 := hp i hi
        rw [Finset.mem_insert, Finset.mem_singleton]
        omega
      have h := Finset.sum_multiset_count_of_subset p.parts {1, 2} hsub
      rw [p.parts_sum, Finset.sum_pair (by norm_num), smul_eq_mul, smul_eq_mul] at h
      omega
    have hext : ∀ p : n.Partition, (∀ i ∈ p.parts, i ≤ 2) →
        p.parts = Multiset.replicate (p.parts.count 2) 2 +
          Multiset.replicate (p.parts.count 1) 1 := by
      intro p hp
      ext a
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      rcases (show a = 1 ∨ a = 2 ∨ (a ≠ 1 ∧ a ≠ 2) by omega) with rfl | rfl | ⟨h1, h2⟩
      · simp
      · simp
      · rw [ite_eq_right (Ne.symm h2), ite_eq_right (Ne.symm h1), Multiset.count_eq_zero]
        intro ha
        have h3 := p.parts_pos ha
        have h4 := hp a ha
        omega
    rw [← Finset.card_range (n / 2 + 1)]
    refine Finset.card_nbij' (fun p => p.parts.count 2)
      (fun m => ⟨Multiset.replicate (min m (n / 2)) 2 +
          Multiset.replicate (n - 2 * min m (n / 2)) 1,
        fun {i} hi => by
          rw [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hi
          omega,
        by
          rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul,
            smul_eq_mul]
          omega⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      rw [Finset.mem_coe, Finset.mem_range]
      have h := hsum p hp.2
      dsimp only
      omega
    · intro m _
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      simp only [Multiset.mem_add, Multiset.mem_replicate] at hi
      omega
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      have h1 := hsum p hp.2
      apply Nat.Partition.ext
      change Multiset.replicate (min (p.parts.count 2) (n / 2)) 2 +
          Multiset.replicate (n - 2 * min (p.parts.count 2) (n / 2)) 1 = p.parts
      rw [show min (p.parts.count 2) (n / 2) = p.parts.count 2 by omega,
        show n - 2 * p.parts.count 2 = p.parts.count 1 by omega]
      exact (hext p hp.2).symm
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_range] at hm
      change Multiset.count 2 (Multiset.replicate (min m (n / 2)) 2 +
          Multiset.replicate (n - 2 * min m (n / 2)) 1) = m
      rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_replicate,
        ite_eq_right (by norm_num)]
      omega

end Math3.Solutions.D2
