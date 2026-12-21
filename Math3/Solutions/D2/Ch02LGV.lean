/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D2.Ch02LGV

/-!
# D2 Combinatorics, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of D2 Combinatorics, stated in
`Math3.Exercises.D2.Ch02LGV`. The proof here is complete.
-/

namespace Math3.Solutions.D2

open Math3.Exercises.D2

/-- Solution of the exercise `exr:lgv-other-involution`. Write `p = A ++ v :: B` with `v ∉ A`, and
the same for `q`. Then `takeWhile` and `dropWhile` cut each new list at the same place. -/
@[book "exr:lgv-other-involution"]
theorem lgvOtherInvolution : LgvOtherInvolution :=
  fun V _ v p q hp hq => by
    have key : ∀ A B : List V, (∀ x ∈ A, x ≠ v) →
        (A ++ v :: B).takeWhile (· ≠ v) = A ∧ (A ++ v :: B).dropWhile (· ≠ v) = v :: B := by
      intro A B hA
      induction A with
      | nil => simp
      | cons a A ih =>
        have ha : a ≠ v := hA a List.mem_cons_self
        obtain ⟨h1, h2⟩ := ih fun x hx => hA x (List.mem_cons_of_mem a hx)
        simp only [ne_eq, decide_not] at h1 h2
        simp [ha, h1, h2]
    have split : ∀ p : List V, v ∈ p → ∃ A B, (∀ x ∈ A, x ≠ v) ∧ p = A ++ v :: B := by
      intro p hp
      induction p with
      | nil => simp at hp
      | cons a p ih =>
        by_cases ha : a = v
        · exact ⟨[], p, by simp, by simp [ha]⟩
        · have hp' : v ∈ p := by
            rcases List.mem_cons.1 hp with h | h
            · exact absurd h.symm ha
            · exact h
          obtain ⟨A, B, hA, rfl⟩ := ih hp'
          refine ⟨a :: A, B, ?_, rfl⟩
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ha
          · exact hA x hx
    obtain ⟨A, B, hA, rfl⟩ := split p hp
    obtain ⟨C, D, hC, rfl⟩ := split q hq
    obtain ⟨h1, h2⟩ := key A B hA
    obtain ⟨h3, h4⟩ := key C D hC
    rw [h1, h2, h3, h4]
    obtain ⟨h5, h6⟩ := key A D hA
    obtain ⟨h7, h8⟩ := key C B hC
    rw [h5, h6, h7, h8]
    exact ⟨rfl, rfl⟩

end Math3.Solutions.D2
