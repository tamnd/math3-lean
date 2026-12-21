/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Math3.Core

/-!
# F6 Category Theory, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of F6 Category Theory. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F6.Ch12Sheaves`.
-/

namespace Math3.Exercises.F6

universe u

open CategoryTheory TopologicalSpace Opposite

/-- **Exercise (locality in Lean).** In Mathlib, a sheaf of types on a space `X` is a
`TopCat.Sheaf (Type u) X`, and `Opens.leSupr U i` is the inclusion of `U i` into the union.
Prove the locality condition: two sections on the union that agree on each `U i` are equal. -/
@[book "exr:shv-lean"]
def ShvLean : Prop :=
  ∀ {X : TopCat.{u}} (F : TopCat.Sheaf (Type u) X) {ι : Type u} (U : ι → Opens X)
    (s t : F.1.obj (op (iSup U))),
    (∀ i, F.1.map (Opens.leSupr U i).op s = F.1.map (Opens.leSupr U i).op t) → s = t

/-- Replace `sorry` by your proof. -/
theorem shvLean : ShvLean := by
  sorry

end Math3.Exercises.F6
