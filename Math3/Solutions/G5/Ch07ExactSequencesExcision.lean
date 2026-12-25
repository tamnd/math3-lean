/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G5.Ch07ExactSequencesExcision

/-!
# G5 Algebraic Topology, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of G5 Algebraic Topology, stated in
`Math3.Exercises.G5.Ch07ExactSequencesExcision`. The proof here is complete.
-/

namespace Math3.Solutions.G5

open Math3.Exercises.G5

/-- Solution of the exercise `exr:exc-lean-exact`.
An integer maps to `0` in `ZMod 2` exactly when `2` divides it, that is, when it is in the image
of the multiplication by `2`. -/
@[book "exr:exc-lean-exact"]
theorem excLeanExact : ExcLeanExact := by
  delta ExcLeanExact
  intro y
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mp h
    exact ⟨k, by simp [hk]⟩
  · rintro ⟨k, rfl⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * k) 2).mpr ⟨k, by simp⟩

end Math3.Solutions.G5
