/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.Exercises.N13.Ch04SingularIntegrals

/-!
# N13 Harmonic Analysis, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of N13 Harmonic Analysis, stated in
`Math3.Exercises.N13.Ch04SingularIntegrals`. The proof here is complete.
-/

namespace Math3.Solutions.N13

open Math3.Exercises.N13

/-- A block is the union of its two halves. -/
theorem blockSum_succ (a : ℕ → ℚ) (s m : ℕ) :
    blockSum a s (m + 1) = blockSum a s m + blockSum a (s + 2 ^ m) m := by
  have h : s + 2 ^ m + 2 ^ m = s + 2 ^ (m + 1) := by ring
  have h2 : s + 2 ^ m ≤ s + 2 ^ (m + 1) := by rw [← h]; exact Nat.le_add_right _ _
  unfold blockSum
  rw [← Finset.sum_Ico_consecutive a (Nat.le_add_right s (2 ^ m)) h2, h]

theorem blockSum_nonneg (a : ℕ → ℚ) (ha : ∀ i, 0 ≤ a i) (s m : ℕ) : 0 ≤ blockSum a s m :=
  Finset.sum_nonneg fun i _ => ha i

theorem blockMean_zero (a : ℕ → ℚ) (s : ℕ) : blockMean a s 0 = a s := by
  simp [blockMean, blockSum]

/-- The mean over a half is at most twice the mean over the whole block. -/
theorem blockMean_half_le (a : ℕ → ℚ) (ha : ∀ i, 0 ≤ a i) (s m : ℕ) :
    blockMean a s m ≤ 2 * blockMean a s (m + 1) ∧
      blockMean a (s + 2 ^ m) m ≤ 2 * blockMean a s (m + 1) := by
  have e : 2 * blockMean a s (m + 1) =
      (blockSum a s m + blockSum a (s + 2 ^ m) m) / 2 ^ m := by
    rw [blockMean, blockSum_succ, pow_succ]
    ring
  have h1 := blockSum_nonneg a ha s m
  have h2 := blockSum_nonneg a ha (s + 2 ^ m) m
  constructor
  · rw [e, blockMean]
    gcongr
    linarith
  · rw [e, blockMean]
    gcongr
    linarith

theorem czBlocks_of_lt {a : ℕ → ℚ} {α : ℚ} {m s : ℕ} (h : α < blockMean a s m) :
    czBlocks a α m s = [(s, m)] := by
  cases m <;> simp only [czBlocks, h, ↓reduceIte]

theorem czBlocks_succ_of_not_lt {a : ℕ → ℚ} {α : ℚ} {m s : ℕ}
    (h : ¬ α < blockMean a s (m + 1)) :
    czBlocks a α (m + 1) s = czBlocks a α m s ++ czBlocks a α m (s + 2 ^ m) := by
  simp only [czBlocks, h, ↓reduceIte]

/-- Each block that the search finds has a mean above `α`. -/
theorem czBlocks_mean_gt (a : ℕ → ℚ) (α : ℚ) :
    ∀ m s, ∀ b ∈ czBlocks a α m s, α < blockMean a b.1 b.2
  | 0, s, b, hb => by
    by_cases h : α < blockMean a s 0
    · rw [czBlocks_of_lt h, List.mem_singleton] at hb
      rw [hb]
      exact h
    · simp [czBlocks, h] at hb
  | m + 1, s, b, hb => by
    by_cases h : α < blockMean a s (m + 1)
    · rw [czBlocks_of_lt h, List.mem_singleton] at hb
      rw [hb]
      exact h
    · rw [czBlocks_succ_of_not_lt h] at hb
      rcases List.mem_append.1 hb with hb | hb
      · exact czBlocks_mean_gt a α m s b hb
      · exact czBlocks_mean_gt a α m (s + 2 ^ m) b hb

/-- If the mean over the whole block is at most `α`, each block that the search finds has a mean
of at most `2 α`. -/
theorem czBlocks_mean_le (a : ℕ → ℚ) (α : ℚ) (ha : ∀ i, 0 ≤ a i) :
    ∀ m s, blockMean a s m ≤ α → ∀ b ∈ czBlocks a α m s, blockMean a b.1 b.2 ≤ 2 * α
  | 0, s, hs, b, hb => by
    by_cases h : α < blockMean a s 0
    · exact absurd hs (not_le.2 h)
    · simp [czBlocks, h] at hb
  | m + 1, s, hs, b, hb => by
    by_cases h : α < blockMean a s (m + 1)
    · exact absurd hs (not_le.2 h)
    · rw [czBlocks_succ_of_not_lt h] at hb
      obtain ⟨c1, c2⟩ := blockMean_half_le a ha s m
      rcases List.mem_append.1 hb with hb | hb
      · by_cases hc : α < blockMean a s m
        · rw [czBlocks_of_lt hc, List.mem_singleton] at hb
          rw [hb]
          exact c1.trans (by linarith)
        · exact czBlocks_mean_le a α ha m s (not_lt.1 hc) b hb
      · by_cases hc : α < blockMean a (s + 2 ^ m) m
        · rw [czBlocks_of_lt hc, List.mem_singleton] at hb
          rw [hb]
          exact c2.trans (by linarith)
        · exact czBlocks_mean_le a α ha m (s + 2 ^ m) (not_lt.1 hc) b hb

/-- Outside the blocks that the search finds, each entry of the table is at most `α`. -/
theorem czBlocks_outside (a : ℕ → ℚ) (α : ℚ) :
    ∀ m s, ∀ i ∈ Finset.Ico s (s + 2 ^ m),
      (∀ b ∈ czBlocks a α m s, i ∉ Finset.Ico b.1 (b.1 + 2 ^ b.2)) → a i ≤ α
  | 0, s, i, hi, hout => by
    have his : i = s := by
      rw [Finset.mem_Ico, pow_zero] at hi
      omega
    by_cases h : α < blockMean a s 0
    · exact absurd hi (hout (s, 0) (by rw [czBlocks_of_lt h, List.mem_singleton]))
    · rw [blockMean_zero] at h
      rw [his]
      exact not_lt.1 h
  | m + 1, s, i, hi, hout => by
    by_cases h : α < blockMean a s (m + 1)
    · exact absurd hi (hout (s, m + 1) (by rw [czBlocks_of_lt h, List.mem_singleton]))
    · have hcz := czBlocks_succ_of_not_lt h
      rw [Finset.mem_Ico, pow_succ] at hi
      by_cases hh : i < s + 2 ^ m
      · refine czBlocks_outside a α m s i (Finset.mem_Ico.2 ⟨hi.1, hh⟩) fun b hb => ?_
        exact hout b (by rw [hcz]; exact List.mem_append_left _ hb)
      · refine czBlocks_outside a α m (s + 2 ^ m) i
          (Finset.mem_Ico.2 ⟨by omega, by omega⟩) fun b hb => ?_
        exact hout b (by rw [hcz]; exact List.mem_append_right _ hb)

/-- Solution of the exercise `exr:hcz-lean`.
The three claims go by induction on the exponent `m` of the length. A block whose mean is above
`α` is taken at once. If the mean of a block is at most `α`, the search goes on in the two halves,
and the mean of a half is at most twice the mean of the block, since the entries are not
negative. An entry outside all blocks lies in a block of length `1` whose mean, the entry itself,
is at most `α`. -/
@[book "exr:hcz-lean"]
theorem hczLean : HczLean := by
  delta HczLean
  intro a α ha m s
  exact ⟨czBlocks_mean_gt a α m s, czBlocks_mean_le a α ha m s, czBlocks_outside a α m s⟩

end Math3.Solutions.N13
