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
              rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
                ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, g.symm b v w]
            pos := fun b v hv ↦ by
              rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
              exact mul_pos two_pos (g.pos b v hv)
            continuousAt := fun b ↦ by
              refine ((g.continuousAt b).const_mul (2 : ℝ)).congr
                (Filter.Eventually.of_forall fun v ↦ ?_)
              rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
            isVonNBounded := fun b ↦ by
              refine (g.isVonNBounded b).subset fun v hv ↦ ?_
              rw [Set.mem_ofPred_eq] at hv ⊢
              rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
                smul_eq_mul] at hv
              by_contra h
              linarith [not_lt.mp h] }, fun b v w ↦ ?_⟩
  change ((2 : ℝ) • g.inner b) v w = _
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

end Math3.Solutions.G4
