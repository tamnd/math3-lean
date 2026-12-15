/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Math3.Exercises.F1.Ch02Quantifiers

/-!
# F1 Proofs, Chapter 2: solutions

The solutions of the Lean exercises of Chapter 2 of F1 Proofs. Each proof here is complete.
-/

namespace Math3.Solutions.F1

/-- Solution of the exercise `exr:quant-lean-read`. The witness of the first line is 5, and the
third line applies `h` to 7. For the last part, a natural number `n` with `n * n = 10` is at most
3, since `4 * 4 = 16`, and none of 0, 1, 2, 3 has the square 10. -/
@[book "exr:quant-lean-read"]
theorem quantLeanRead : Math3.Exercises.F1.QuantLeanRead := by
  refine ⟨⟨5, rfl⟩, fun n => Nat.zero_add n, fun h => h 7, ?_⟩
  rintro ⟨n, hn⟩
  have : n ≤ 3 := by nlinarith
  interval_cases n <;> omega

/-- Solution of the exercise `exr:quant-lean-push-neg`. After `push Not` the first goal is
`∃ n, n * n = 16`, with the witness 4. The second goal is `∀ n, n + 1 ≠ 0`, and `omega` proves
it. -/
@[book "exr:quant-lean-push-neg"]
theorem quantLeanPushNeg : Math3.Exercises.F1.QuantLeanPushNeg := by
  constructor
  · push Not
    exact ⟨4, rfl⟩
  · push Not
    intro n
    omega

end Math3.Solutions.F1
