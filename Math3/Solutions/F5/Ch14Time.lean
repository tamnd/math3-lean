/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F5.Ch14Time

/-!
# F5 Computability, Chapter 14: solutions

The solution of the Lean exercise of Chapter 14 of F5 Computability, stated in
`Math3.Exercises.F5.Ch14Time`. The proof here is complete.
-/

namespace Math3.Solutions.F5

open Math3.Exercises.F5

/-- Solution of the exercise `exr:pnp-lean`. The machine of `Turing.idComputableInPolyTime` halts at
once, and its time bound is `1` by definition. -/
@[book "exr:pnp-lean"]
theorem pnpLean : PnpLean := by
  delta PnpLean
  exact ⟨⟨Turing.idComputableInPolyTime _⟩, rfl⟩

end Math3.Solutions.F5
