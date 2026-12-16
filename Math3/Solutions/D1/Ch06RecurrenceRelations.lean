/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.LinearCombination
import Math3.Exercises.D1.Ch06RecurrenceRelations

/-!
# D1 Discrete Mathematics, Chapter 6: solutions

The solutions of the Lean exercises of Chapter 6 of D1 Discrete Mathematics. Each proof here is
complete.
-/

namespace Math3.Solutions.D1

open Real
open scoped goldenRatio

/-- Solution of the exercise `exr:rec-binet-lean`. The first part is `Real.coe_fib_eq 10`. In the
second, the two sides differ by `(φ + 1) (φ ^ 2 - φ - 1)`, so `linear_combination` closes it
from `Real.goldenRatio_sq`. In the third, `Nat.fib_add_two` unfolds `Nat.fib 12` down to
`Nat.fib 0 = 0` and `Nat.fib 1 = 1`. -/
@[book "exr:rec-binet-lean"]
theorem recBinetLean : Math3.Exercises.D1.RecBinetLean :=
  ⟨coe_fib_eq 10, by linear_combination (φ + 1) * goldenRatio_sq,
    by simp [Nat.fib_add_two]⟩

end Math3.Solutions.D1
