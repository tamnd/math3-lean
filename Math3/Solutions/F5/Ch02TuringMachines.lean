/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F5.Ch02TuringMachines

/-!
# F5 Computability, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of F5 Computability, stated in
`Math3.Exercises.F5.Ch02TuringMachines`. The proof here is complete.
-/

namespace Math3.Solutions.F5

open Math3.Exercises.F5

/-- Solution of the exercise `exr:turm-lean`. These are the lemmas `Turing.Tape.move_left_right` and
`Turing.Tape.move_right_left`. -/
@[book "exr:turm-lean"]
theorem turmLean : TurmLean := by
  delta TurmLean
  intro Γ _ T
  exact ⟨T.move_left_right, T.move_right_left⟩

end Math3.Solutions.F5
