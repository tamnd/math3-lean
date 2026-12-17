/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A2.Ch04Invariant

/-!
# A2 Advanced Linear Algebra, Chapter 4: solutions

The solutions of the Lean exercises of Chapter 4 of A2 Advanced Linear Algebra, stated in
`Math3.Exercises.A2.Ch04Invariant`. Each proof here is complete.
-/

namespace Math3.Solutions.A2

open Math3.Exercises.A2

/-- The first part: if `ST = TS`, then `ker T` and `im T` are invariant under `S`. -/
theorem invLeanKernel_commute {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S T : Module.End K V) (h : S * T = T * S) :
    (∀ v ∈ LinearMap.ker T, S v ∈ LinearMap.ker T) ∧
      ∀ v ∈ LinearMap.range T, S v ∈ LinearMap.range T := by
  refine ⟨fun v hv => ?_, fun v ⟨w, hw⟩ => ⟨S w, ?_⟩⟩
  · rw [LinearMap.mem_ker] at hv ⊢
    change (T * S) v = 0
    rw [← h, mul_apply_eq_comp, hv, map_zero]
  · rw [← hw]
    change (T * S) w = (S * T) w
    rw [h]

/-- Solution of the exercise `exr:inv-lean-kernel`: the first part, and the example with `S`
the swap of the two coordinates and `T` the map `(x, y) ↦ (x, 0)`. The vector `(0, 1)` is in
`ker T`, but `S (0, 1) = (1, 0)` is not; so `ker T` is not invariant under `S`, and by the first
part `S` and `T` do not commute. -/
@[book "exr:inv-lean-kernel"]
theorem invLeanKernel (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    InvLeanKernel K V := by
  refine ⟨invLeanKernel_commute, ?_⟩
  let S : Module.End ℝ (Fin 2 → ℝ) := Matrix.toLin' !![0, 1; 1, 0]
  let T : Module.End ℝ (Fin 2 → ℝ) := Matrix.toLin' !![1, 0; 0, 0]
  have key : ¬∀ v ∈ LinearMap.ker T, S v ∈ LinearMap.ker T := by
    intro h
    have hv : ![(0 : ℝ), 1] ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker]
      ext i
      fin_cases i <;> simp [T]
    have h0 := congrFun (LinearMap.mem_ker.1 (h _ hv)) 0
    simp [S, T, Matrix.vecHead, Matrix.vecTail] at h0
  exact ⟨S, T, fun hc => key (invLeanKernel_commute S T hc).1, key⟩

end Math3.Solutions.A2
