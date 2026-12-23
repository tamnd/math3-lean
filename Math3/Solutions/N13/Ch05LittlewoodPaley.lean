/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Math3.Exercises.N13.Ch05LittlewoodPaley

/-!
# N13 Harmonic Analysis, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of N13 Harmonic Analysis, stated in
`Math3.Exercises.N13.Ch05LittlewoodPaley`. The proof here is complete.
-/

namespace Math3.Solutions.N13

open Math3.Exercises.N13

/-- Solution of the exercise `exr:hlp-lean`.
The step replaces `S(u)` by `S(u + a) + S(u - a)` for the shorter list. So the induction needs
the formula at `u + a` and at `u - a`, and not only at `0`: the hypothesis is for all `u`. -/
@[book "exr:hlp-lean"]
theorem hlpLean : HlpLean := by
  delta HlpLean
  intro l
  induction l with
  | nil => intro u; simp [signSum, powSum]
  | cons a l ih =>
    intro u
    simp only [signSum, powSum, ih, List.length_cons]
    ring

end Math3.Solutions.N13
