/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A5.Ch04SeparabilityNormality

/-!
# A5 Galois Theory, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of A5 Galois Theory, stated in
`Math3.Exercises.A5.Ch04SeparabilityNormality`. The proof here is complete.
-/

open Polynomial

namespace Math3.Solutions.A5

open Math3.Exercises.A5

/-- Solution of the exercise `exr:sepn-lean-separable`.
The lemma `Polynomial.separable_X_pow_sub_C` says that $x^n - a$ is separable when $n \neq 0$
and $a \neq 0$ in the field. -/
@[book "exr:sepn-lean-separable"]
theorem sepnLeanSeparable : SepnLeanSeparable := by
  delta SepnLeanSeparable
  exact separable_X_pow_sub_C (2 : ℚ) (by norm_num) (by norm_num)

end Math3.Solutions.A5
