/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D2.Ch09MobiusInversion

/-!
# D2 Combinatorics, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of D2 Combinatorics, stated in
`Math3.Exercises.D2.Ch09MobiusInversion`. The proof here is complete.
-/

namespace Math3.Solutions.D2

open Math3.Exercises.D2
open Finset

/-- Solution of the exercise `exr:mob-totient`. The first claim is a finite computation, and the
second is arithmetic in `ℚ`. -/
@[book "exr:mob-totient"]
theorem mobTotient : MobTotient :=
  by
    delta MobTotient
    exact ⟨by decide +kernel, by norm_num⟩

end Math3.Solutions.D2
