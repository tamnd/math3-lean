/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D2.Ch01Involutions

/-!
# D2 Combinatorics, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of D2 Combinatorics, stated in
`Math3.Exercises.D2.Ch01Involutions`. The proof here is complete.
-/

namespace Math3.Solutions.D2

open Math3.Exercises.D2

/-- Solution of the exercise `exr:invol-ring-weights`.
The points that `ι` moves have the sum 0 by
`Finset.sum_involution`, since `g a + g (ι a) = 0` for each of them. -/
@[book "exr:invol-ring-weights"]
theorem involRingWeights : InvolRingWeights :=
  fun _ _ _ _ A ι g hmem hinv hg => by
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

end Math3.Solutions.D2
