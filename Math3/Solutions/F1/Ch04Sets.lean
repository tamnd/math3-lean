/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Math3.Exercises.F1.Ch04Sets

/-!
# F1 Proofs, Chapter 4: solutions

The solutions of the Lean exercises of Chapter 4 of F1 Proofs. Each proof here is complete.
-/

namespace Math3.Solutions.F1

/-- Solution of the exercise `exr:sets-lean-laws`. After `ext x`, each part is a law of logic for
the statements `x ∈ A`, `x ∈ B` and `x ∈ C`, and `tauto` checks it. -/
@[book "exr:sets-lean-laws"]
theorem setsLeanLaws : Math3.Exercises.F1.SetsLeanLaws := by
  intro α A B C
  constructor
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_union]
    tauto
  · ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
    tauto

/-- Solution of the exercise `exr:sets-power-set-induction`. Both sides are powers of 2 by
`Finset.card_powerset`. The set `s` without `a` has one element less, so the exponents differ by
one. -/
@[book "exr:sets-power-set-induction"]
theorem setsPowerSetInduction : Math3.Exercises.F1.SetsPowerSetInduction := by
  intro α _ s a ha
  rw [Finset.card_powerset, Finset.card_powerset, Finset.card_erase_of_mem ha]
  have hpos := Finset.card_pos.mpr ⟨a, ha⟩
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel, pow_succ]
  ring

end Math3.Solutions.F1
