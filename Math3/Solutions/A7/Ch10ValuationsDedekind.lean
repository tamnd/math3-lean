/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A7.Ch10ValuationsDedekind

/-!
# A7 Commutative Algebra, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of A7 Commutative Algebra, stated in
`Math3.Exercises.A7.Ch10ValuationsDedekind`. The proof here is complete.
-/

namespace Math3.Solutions.A7

open Math3.Exercises.A7

/-- Solution of the exercise `exr:dede-lean`.
The proof in Mathlib is an instance. It joins three facts: a principal ideal domain is Noetherian,
its nonzero primes are maximal, and it is integrally closed. The last one goes through unique
factorization, as in `ex:dede-dedekind`. -/
@[book "exr:dede-lean"]
theorem dedeLean : DedeLean := by
  delta DedeLean
  intro A _ _ _
  exact IsPrincipalIdealRing.isDedekindDomain A

end Math3.Solutions.A7
