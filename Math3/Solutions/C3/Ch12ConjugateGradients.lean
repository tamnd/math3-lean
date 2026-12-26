/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C3.Ch12ConjugateGradients

/-!
# C3 Numerical Linear Algebra, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of C3 Numerical Linear Algebra, stated in
`Math3.Exercises.C3.Ch12ConjugateGradients`. The proof here is complete.
-/

namespace Math3.Solutions.C3

open Math3.Exercises.C3

/-- Solution of the exercise `exr:cgm-lean`.
This is the case `k = 0` of
`Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one`: the `0`-th derivative
of a polynomial is the polynomial itself. -/
@[book "exr:cgm-lean"]
theorem cgmLean : CgmLean := by
  delta CgmLean
  intro n P x hdeg hbnd hx
  exact Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hx hdeg hbnd

end Math3.Solutions.C3
