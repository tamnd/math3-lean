/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Math3.Exercises.F4.Ch01LeanAndTheEditor

/-!
# F4 Formal Mathematics, Chapter 1: solutions

The solutions of the Lean exercises of Chapter 1 of F4 Formal Mathematics, stated in
`Math3.Exercises.F4.Ch01LeanAndTheEditor`. Each proof here is complete.
-/

namespace Math3.Solutions.F4

open Finset Math3.Exercises.F4

/-- Solution of the exercise `exr:ide-first-run`. Lean stores a natural number with as many digits
as it needs, so the value of `2 ^ 100` is exact. -/
@[book "exr:ide-first-run"]
theorem ideFirstRun : IdeFirstRun :=
  ⟨rfl, by norm_num, by decide⟩

/-- Solution of the exercise `exr:ide-type-symbols`. The first line is the statement that `f` is
continuous at `a`, by `Metric.continuousAt_iff`. -/
@[book "exr:ide-type-symbols"]
theorem ideTypeSymbols : IdeTypeSymbols := by
  refine ⟨fun f a => ?_, fun _ _ _ hx => Or.inl hx.1⟩
  rw [Metric.continuousAt_iff]
  simp only [Real.dist_eq]

/-- Solution of the exercise `exr:ide-predict`. Division in `ℕ` rounds down, the remainder in `ℤ`
is never negative, and `2 - 3 = 0` in `ℕ`. -/
@[book "exr:ide-predict"]
theorem idePredict : IdePredict :=
  ⟨by decide, rfl, by decide, by decide, by decide, by norm_num⟩

/-- Solution of the exercise `exr:ide-goal-steps`, the proof of the exercise. -/
@[book "exr:ide-goal-steps"]
theorem ideGoalSteps : IdeGoalSteps := by
  intro a b c h1 h2
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  use k * l
  rw [hl, hk]
  ring

/-- Solution of the exercise `exr:ide-fix-five`. The fixes are `hab.le`, the lemma `mul_add`, a
rewrite at the hypothesis, a second `exact`, and `nlinarith` in place of `linarith`. -/
@[book "exr:ide-fix-five"]
theorem ideFixFive : IdeFixFive := by
  refine ⟨fun a b hab => hab.le, fun a b c => mul_add a b c, fun x h => ?_, fun p q hp hq => ?_,
    fun x hx => ?_⟩
  · rw [add_zero] at h
    exact h
  · constructor
    · exact hq
    · exact hp
  · nlinarith

/-- Solution of the exercise `exr:ide-sorry-hunt`, with the lemma `Nat.le_mul_self`. -/
@[book "exr:ide-sorry-hunt"]
theorem ideSorryHunt : IdeSorryHunt :=
  fun n => Nat.le_mul_self n

/-- Solution of the exercise `exr:ide-bullets`, with a dot for each goal. -/
@[book "exr:ide-bullets"]
theorem ideBullets : IdeBullets := by
  intro p q r hp hq hr
  constructor
  · exact hp
  · constructor
    · exact hq
    · exact hr

/-- Solution of the exercise `exr:ide-mwe`. The lemma `Nat.le_self_pow` proves the minimal
example, and so the statement about `u`. -/
@[book "exr:ide-mwe"]
theorem ideMwe : IdeMwe :=
  ⟨fun x => Nat.le_self_pow two_ne_zero x, fun n => Nat.le_self_pow two_ne_zero (ideU n)⟩

/-- Solution of the exercise `exr:ide-read-docs`, with the three lemmas. -/
@[book "exr:ide-read-docs"]
theorem ideReadDocs : IdeReadDocs :=
  ⟨fun f n => sum_range_succ f n, fun _ => Nat.lt_two_pow_self, fun _ _ h => Nat.lt_add_one_of_le h⟩

/-- The theorem `oddSum_eq` of the first file. -/
theorem oddSum_eq (n : ℕ) : oddSum n = n ^ 2 := by
  induction n with
  | zero => simp [oddSum]
  | succ k ih =>
    rw [oddSum, sum_range_succ, ← oddSum, ih]
    ring

/-- Solution of the exercise `exr:ide-project`. The second file uses `oddSum_eq`. -/
@[book "exr:ide-project"]
theorem ideProject : IdeProject := by
  refine ⟨oddSum_eq, ?_⟩
  rw [oddSum_eq]
  norm_num

/-- Solution of the exercise `exr:ide-twice-sum`, by induction on `n`. The factor 2 avoids the
division in `ℕ`, which rounds down. -/
@[book "exr:ide-twice-sum"]
theorem ideTwiceSum : IdeTwiceSum := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

/-- Solution of the exercise `exr:ide-source`. The attribute `@[to_additive]` makes the sum version
from the product version. -/
@[book "exr:ide-source"]
theorem ideSource : IdeSource :=
  ⟨fun f n => sum_range_succ f n, fun f n => prod_range_succ f n⟩

end Math3.Solutions.F4
