/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G13.Ch08QuasiCoherent

/-!
# G13 Schemes, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of G13 Schemes, stated in
`Math3.Exercises.G13.Ch08QuasiCoherent`. The proof here is complete.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace Math3.Solutions.G13

open Math3.Exercises.G13

/-- Solution of the exercise `exr:qcoh-lean`.
The functor `tilde.functor R` is additive, so it keeps finite direct sums, and
`Functor.mapBiprod` is the isomorphism for `M ⊞ N`. -/
@[book "exr:qcoh-lean"]
theorem qcohLean : QcohLean.{u} := by
  delta QcohLean
  intro R M N
  have := preservesBinaryBiproducts_of_preservesBiproducts (tilde.functor R)
  exact ⟨(tilde.functor R).mapBiprod M N⟩

end Math3.Solutions.G13
