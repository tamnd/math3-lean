/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.RepresentationTheory.Basic
import Math3.Exercises.G12.Ch07PeterWeyl

/-!
# G12 Lie Groups, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of G12 Lie Groups, stated in
`Math3.Exercises.G12.Ch07PeterWeyl`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.G12

open Math3.Exercises.G12

/-- Solution of the exercise `exr:pewe-lean`.
The sum `s = ∑_g ρ(g)v` is fixed by each `h ∈ G`, because `hg` runs over all elements of `G` with
`g`. So `s = 0`, and `∑_g f(ρ(g)v) = f(s) = 0`. -/
@[book "exr:pewe-lean"]
theorem peweLean : PeweLean.{u} := by
  delta PeweLean
  intro G V _ _ _ _ ρ h0 f v
  have h : ∑ g, ρ g v = 0 := by
    apply h0
    intro k
    rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft k) (fun g => ρ g v)]
    simp [map_mul]
  rw [← map_sum, h, map_zero]

end Math3.Solutions.G12
