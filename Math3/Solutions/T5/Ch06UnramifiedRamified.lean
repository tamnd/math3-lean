/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.T5.Ch06UnramifiedRamified

/-!
# T5 Local Fields, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of T5 Local Fields, stated in
`Math3.Exercises.T5.Ch06UnramifiedRamified`. The proof here is complete.
-/

open Polynomial

namespace Math3.Solutions.T5

open Math3.Exercises.T5

/-- Solution of the exercise `exr:lunr-lean-cube-roots`.
A polynomial of degree 2 without roots is irreducible. A root `x` with `‖x‖ ≤ 1` lies in
`ℤ_[2]`, and its residue modulo 2 would be a root in `ZMod 2`, which has none. A root with
`‖x‖ > 1` would give `‖x‖ ^ 2 = ‖x + 1‖ ≤ ‖x‖`. -/
@[book "exr:lunr-lean-cube-roots"]
theorem lunrLeanCubeRoots : LunrLeanCubeRoots := by
  delta LunrLeanCubeRoots
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc]
    have : (X ^ 2 + X + 1 : ℚ_[2][X]).natDegree = 2 := by compute_degree!
    omega
  intro x hx
  have hx' : x ^ 2 + x + 1 = 0 := by simpa using hx
  by_cases hn : ‖x‖ ≤ 1
  · let y : ℤ_[2] := ⟨x, hn⟩
    have hy : y ^ 2 + y + 1 = 0 := by
      apply PadicInt.ext
      simp only [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_one, PadicInt.coe_zero]
      exact hx'
    have h := congrArg (PadicInt.toZMod (p := 2)) hy
    rw [map_add, map_add, map_pow, map_one, map_zero] at h
    exact (by decide : ∀ t : ZMod 2, t ^ 2 + t + 1 ≠ 0) _ h
  · push Not at hn
    have h1 : x ^ 2 = -(x + 1) := by linear_combination hx'
    have h2 : ‖x‖ ^ 2 = ‖x + 1‖ := by rw [← norm_pow, h1, norm_neg]
    have h3 : ‖x + 1‖ ≤ max ‖x‖ ‖(1 : ℚ_[2])‖ := Padic.nonarchimedean x 1
    rw [norm_one, max_eq_left hn.le] at h3
    nlinarith

end Math3.Solutions.T5
