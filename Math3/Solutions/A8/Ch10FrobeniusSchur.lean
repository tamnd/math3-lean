/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A8.Ch10FrobeniusSchur

/-!
# A8 Representations of Finite Groups, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of A8 Representations of Finite Groups, stated in
`Math3.Exercises.A8.Ch10FrobeniusSchur`. The proof here is complete.
-/

namespace Math3.Solutions.A8

open Math3.Exercises.A8

/-- Solution of the exercise `exr:fsi-lean-quaternion`.
Mathlib has the two claims as `QuaternionGroup.orderOf_xa` and `QuaternionGroup.xa_sq`. -/
@[book "exr:fsi-lean-quaternion"]
theorem fsiLeanQuaternion : FsiLeanQuaternion := by
  delta FsiLeanQuaternion
  intro i
  exact ⟨QuaternionGroup.orderOf_xa i, QuaternionGroup.xa_sq i⟩

end Math3.Solutions.A8
