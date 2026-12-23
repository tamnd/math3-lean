/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G4.Ch07TensorsLieDerivative

/-!
# G4 Manifolds, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of G4 Manifolds, stated in
`Math3.Exercises.G4.Ch07TensorsLieDerivative`. The proof here is complete.
-/

namespace Math3.Solutions.G4

open Math3.Exercises.G4

/-- Solution of the exercise `exr:tlie-lean`.
The new inner product is `2 • g.inner b`. Each field of the structure follows from the same
field of `g`: the unit ball of the new product lies in the unit ball of `g`. -/
@[book "exr:tlie-lean"]
theorem tlieLean : TlieLean := by
  delta TlieLean
  intro B _ F _ _ E _ _ _ _ _ _ _ _ g
  refine ⟨{ inner := fun b ↦ (2 : ℝ) • g.inner b
            symm := fun b v w ↦ by
              change 2 * g.inner b v w = 2 * g.inner b w v
              rw [g.symm b v w]
            pos := fun b v hv ↦ by
              change 0 < 2 * g.inner b v v
              exact mul_pos two_pos (g.pos b v hv)
            continuousAt := fun b ↦ by
              change ContinuousAt (fun v ↦ 2 * g.inner b v v) 0
              exact (g.continuousAt b).const_mul 2
            isVonNBounded := fun b ↦ by
              refine (g.isVonNBounded b).subset fun v hv ↦ ?_
              change 2 * g.inner b v v < 1 at hv
              change g.inner b v v < 1
              by_contra h
              linarith [not_lt.mp h] }, fun b v w ↦ rfl⟩

end Math3.Solutions.G4
