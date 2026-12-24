/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A5.Ch03RulerCompass

/-!
# A5 Galois Theory, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of A5 Galois Theory, stated in
`Math3.Exercises.A5.Ch03RulerCompass`. The proof here is complete.
-/

namespace Math3.Solutions.A5

open Math3.Exercises.A5

/-- Solution of the exercise `exr:rcc-lean-power-of-two`.
A prime that divides $2^n$ divides $2$, by `Nat.Prime.dvd_of_dvd_pow`, and $3$ does not
divide $2$. -/
@[book "exr:rcc-lean-power-of-two"]
theorem rccLeanPowerOfTwo : RccLeanPowerOfTwo := by
  delta RccLeanPowerOfTwo
  intro n h
  have h3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
  omega

end Math3.Solutions.A5
