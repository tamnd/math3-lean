/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F1.Ch06Relations

/-!
# F1 Proofs, Chapter 6: solutions

The solutions of the Lean exercises of Chapter 6 of F1 Proofs. Each proof here is complete.
-/

namespace Math3.Solutions.F1

/-- Solution of the exercise `exr:rel-lean-equivalence`. The missing line of the book is
`exact hab.trans hbc`. The proof for 7 is the same proof with 7 in place of 3. -/
@[book "exr:rel-lean-equivalence"]
theorem relLeanEquivalence : Math3.Exercises.F1.RelLeanEquivalence := by
  constructor
  · constructor
    · intro a
      rfl
    · intro a b h
      exact h.symm
    · intro a b c hab hbc
      exact hab.trans hbc
  · constructor
    · intro a
      rfl
    · intro a b h
      exact h.symm
    · intro a b c hab hbc
      exact hab.trans hbc

/-- Solution of the exercise `exr:rel-lean-dvd-trans`. From `b = a * k` and `c = b * l` we get
`c = a * (k * l)`. Mathlib's one line proof is `Nat.dvd_trans h1 h2`. -/
@[book "exr:rel-lean-dvd-trans"]
theorem relLeanDvdTrans : Math3.Exercises.F1.RelLeanDvdTrans := by
  intro a b c h1 h2
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨k * l, by rw [hl, hk, Nat.mul_assoc]⟩

end Math3.Solutions.F1
