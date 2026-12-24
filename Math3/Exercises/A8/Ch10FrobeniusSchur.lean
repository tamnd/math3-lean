/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of A8 Representations of Finite Groups. Each
exercise is a `def` of type `Prop` that carries the label of the book, and next to it a stub with
`sorry` for you to fill in. The solution is in `Math3.Solutions.A8.Ch10FrobeniusSchur`.
-/

namespace Math3.Exercises.A8

/-- **Exercise (the quaternion group in Lean).** In Mathlib, `QuaternionGroup 2` is $Q_8$, with
the elements `a i` and `xa i` for `i : ZMod 4`. Here `a 2` is $-1$, and the `xa i` are $\pm j$,
$\pm k$. Show that each `xa i` has order $4$ and square $-1$. -/
@[book "exr:fsi-lean-quaternion"]
def FsiLeanQuaternion : Prop :=
  ∀ i : ZMod (2 * 2),
    orderOf (QuaternionGroup.xa (n := 2) i) = 4 ∧
      QuaternionGroup.xa (n := 2) i ^ 2 = QuaternionGroup.a 2

/-- Replace `sorry` by your proof. -/
theorem fsiLeanQuaternion : FsiLeanQuaternion := by
  sorry

end Math3.Exercises.A8
