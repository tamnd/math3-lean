/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G5.Ch09Cohomology

/-!
# G5 Algebraic Topology, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of G5 Algebraic Topology, stated in
`Math3.Exercises.G5.Ch09Cohomology`. The proof here is complete.
-/

namespace Math3.Solutions.G5

open Math3.Exercises.G5

/-- Solution of the exercise `exr:coh-lean-hom`.
Since $1 + 1 = 0$ in $\mathbb{Z}/2$, the integer $f(1)$ satisfies $f(1) + f(1) = 0$, so
$f(1) = 0$. Each element of $\mathbb{Z}/2$ is $0$ or $1$. -/
@[book "exr:coh-lean-hom"]
theorem cohLeanHom : CohLeanHom := by
  delta CohLeanHom
  intro f
  have h1 : f 1 = 0 := by
    have h : f 1 + f 1 = 0 := by
      rw [← map_add, show (1 + 1 : ZMod 2) = 0 from rfl, map_zero]
    omega
  refine AddMonoidHom.ext fun x => ?_
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl
  · simp
  · simpa using h1

end Math3.Solutions.G5
