/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D1.Ch08PartitionsStirling

/-!
# D1 Discrete Mathematics, Chapter 8: solutions

The solutions of the Lean exercises of Chapter 8 of D1 Discrete Mathematics, stated in
`Math3.Exercises.D1.Ch08PartitionsStirling`. Each proof here is complete.
-/

namespace Math3.Solutions.D1

/-- Solution of the exercise `exr:ptn-lean`. Part 1 is `Equiv.Perm.card_fixedPoints`: add as many
parts 1 to `σ.cycleType` as there are fixed points to get the cycle type of the chapter. Part 2 is
`Equiv.Perm.cycleType_one`: the identity has no cycle of length at least 2. In part 3 the
recurrence is `Nat.stirlingSecond_succ_succ`, and `decide` computes the two values. In part 4,
`π` is injective, so `l.map π` has no repeats, and
`(π σ π⁻¹)(π(a_i)) = π(σ(a_i)) = π(a_{i+1})`. -/
@[book "exr:ptn-lean"]
theorem ptnLean : Math3.Exercises.D1.PtnLean := by
  refine ⟨fun σ => ?_, Equiv.Perm.cycleType_one, ⟨Nat.stirlingSecond_succ_succ, by decide,
    by decide⟩, fun α σ π l hl hrun => ⟨hl.map π.injective, fun i hi => ?_⟩⟩
  · rw [Equiv.Perm.card_fixedPoints, Fintype.card_fin]
  · rw [List.length_map] at hi
    simp only [List.getElem_map, List.length_map, Equiv.Perm.mul_apply]
    have hinv : π⁻¹ (π l[i]) = l[i] := by simp
    rw [hinv, hrun i hi]

end Math3.Solutions.D1
