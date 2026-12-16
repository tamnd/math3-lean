/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D1.Ch02PermutationsCombinations

/-!
# D1 Discrete Mathematics, Chapter 2: solutions

The solutions of the Lean exercises of Chapter 2 of D1 Discrete Mathematics. Each proof here is
complete.
-/

namespace Math3.Solutions.D1

/-- Solution of the exercise `exr:sel-injections-lean`. `Fintype.card_embedding_eq` and
`Fintype.card_fin` turn both counts into falling factorials, and `8^(3) = 8 · 7 · 6 = 336` is a
computation. -/
@[book "exr:sel-injections-lean"]
theorem selInjectionsLean : Math3.Exercises.D1.SelInjectionsLean := by
  refine ⟨?_, fun k n => ?_⟩
  · rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    rfl
  · rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

end Math3.Solutions.D1
