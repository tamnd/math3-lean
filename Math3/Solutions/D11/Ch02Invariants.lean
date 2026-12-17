/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D11.Ch02Invariants

/-!
# D11 Olympiad Combinatorics, Chapter 2: solutions

The solutions of the Lean exercises of Chapter 2 of D11 Olympiad Combinatorics, stated in
`Math3.Exercises.D11.Ch02Invariants`. Each proof here is complete.
-/

namespace Math3.Solutions.D11

open Equiv Equiv.Perm Math3.D11 Math3.Exercises.D11

/-- Solution of the exercise `exr:ivt-lean`: the invariant of `ivt_miu`, and the sign of a
product. -/
@[book "exr:ivt-lean"]
theorem ivtLean : IvtLean :=
  ⟨fun _ h => (ivt_miu h).1, fun h => (ivt_miu h).2 rfl, fun _ p _ _ hij => by
    rw [sign_mul, sign_swap hij, mul_neg_one]⟩

end Math3.Solutions.D11
