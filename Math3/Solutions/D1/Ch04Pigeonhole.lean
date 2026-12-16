/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D1.Ch04Pigeonhole

/-!
# D1 Discrete Mathematics, Chapter 4: solutions

The solutions of the Lean exercises of Chapter 4 of D1 Discrete Mathematics. Each proof here is
complete.
-/

namespace Math3.Solutions.D1

/-- Solution of the exercise `exr:pig-lean`. The first part is
`Fintype.exists_ne_map_eq_of_card_lt`, since `12 < 13`. In the second, an injective map would
give `n + 1 ≤ n` by `Fintype.card_le_of_injective`. In the third,
`Finite.exists_infinite_fiber` gives an infinite type, and `Set.infinite_coe_iff` turns it into
an infinite set. -/
@[book "exr:pig-lean"]
theorem pigLean : Math3.Exercises.D1.PigLean := by
  refine ⟨fun f => Fintype.exists_ne_map_eq_of_card_lt f (by simp), fun n f hf => ?_,
    fun f => ?_⟩
  · have h := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin, Fintype.card_fin] at h
    omega
  · obtain ⟨d, hd⟩ := Finite.exists_infinite_fiber f
    exact ⟨d, Set.infinite_coe_iff.mp hd⟩

end Math3.Solutions.D1
