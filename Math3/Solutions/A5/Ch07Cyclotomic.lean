/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A5.Ch07Cyclotomic

/-!
# A5 Galois Theory, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of A5 Galois Theory, stated in
`Math3.Exercises.A5.Ch07Cyclotomic`. The proof here is complete.
-/

namespace Math3.Solutions.A5

open Math3.Exercises.A5

/-- Solution of the exercise `exr:cycl-lean-phi12`.
The lemma `Polynomial.natDegree_cyclotomic` gives the degree as `Nat.totient 12`, and
`decide` computes it. -/
@[book "exr:cycl-lean-phi12"]
theorem cyclLeanPhi12 : CyclLeanPhi12 := by
  delta CyclLeanPhi12
  rw [Polynomial.natDegree_cyclotomic]
  decide

end Math3.Solutions.A5
