/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A5.Ch11AlgebraicClosure

/-!
# A5 Galois Theory, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of A5 Galois Theory, stated in
`Math3.Exercises.A5.Ch11AlgebraicClosure`. The proof here is complete.
-/

namespace Math3.Solutions.A5

open Math3.Exercises.A5

/-- Solution of the exercise `exr:aclo-lean`.
The lemma `liouville_liouvilleNumber` says that `liouvilleNumber m` is a Liouville number for
$m \geq 2$, and `Liouville.transcendental` says that a Liouville number is transcendental. -/
@[book "exr:aclo-lean"]
theorem acloLean : AcloLean := by
  delta AcloLean
  exact (liouville_liouvilleNumber (by norm_num)).transcendental

end Math3.Solutions.A5
