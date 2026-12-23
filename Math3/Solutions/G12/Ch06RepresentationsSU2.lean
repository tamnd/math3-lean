/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Math3.Exercises.G12.Ch06RepresentationsSU2

/-!
# G12 Lie Groups, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of G12 Lie Groups, stated in
`Math3.Exercises.G12.Ch06RepresentationsSU2`. The proof here is complete.
-/

namespace Math3.Solutions.G12

open Math3.Exercises.G12

open Real

/-- Solution of the exercise `exr:sutw-lean`.
We write `(m + 2)t = (m + 1)t + t` and `mt = (m + 1)t - t`. The two addition formulas have the
sum `2 sin((m + 1)t) cos t`, and `sin 2t = 2 sin t cos t`. -/
@[book "exr:sutw-lean"]
theorem sutwLean : SutwLean := by
  delta SutwLean
  intro m t ht
  have h1 : sin ((m + 2) * t) = sin ((m + 1) * t) * cos t + cos ((m + 1) * t) * sin t := by
    rw [← sin_add]
    ring_nf
  have h2 : sin (m * t) = sin ((m + 1) * t) * cos t - cos ((m + 1) * t) * sin t := by
    rw [← sin_sub]
    ring_nf
  rw [h1, h2, sin_two_mul]
  field_simp
  ring

end Math3.Solutions.G12
