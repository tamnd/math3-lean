/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D1.Ch14Ramsey

/-!
# D1 Discrete Mathematics, Chapter 14: solutions

The solutions of the Lean exercises of Chapter 14 of D1 Discrete Mathematics, stated in
`Math3.Exercises.D1.Ch14Ramsey`. Each proof here is complete.
-/

namespace Math3.Solutions.D1

open Math3.Exercises.D1

/-- Solution of the exercise `exr:ram-lean`. Both parts are finite checks: `decide` tries the
`125` triples of vertices of the pentagon and the `196` pairs `x, y < 14`. -/
@[book "exr:ram-lean"]
theorem ramLean : RamLean :=
  ⟨by decide, by decide⟩

end Math3.Solutions.D1
