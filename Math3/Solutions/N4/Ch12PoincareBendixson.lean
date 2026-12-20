/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Dynamics.OmegaLimit
import Mathlib.Tactic.NormNum
import Math3.Exercises.N4.Ch12PoincareBendixson

/-!
# N4 Ordinary Differential Equations, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of N4 Ordinary Differential Equations, stated in
`Math3.Exercises.N4.Ch12PoincareBendixson`. The proof here is complete.
-/

namespace Math3.Solutions.N4

open Filter Topology Math3.Exercises.N4

/-- Solution of the exercise `exr:pbt-lean`. The radial field vanishes at `r = 1`, which `norm_num`
checks, and the derivative of a constant is `0`, `hasDerivAt_const`. For the limit set,
`mem_omegaLimit_iff_frequently` says that `p` lies in `omegaLimit atTop ϕ {p}` when every
neighbourhood `n` of `p` meets `ϕ t {p}` for arbitrarily large `t`. Here `ϕ t p = p ∈ n` for every
`t`. -/
@[book "exr:pbt-lean"]
theorem pbtLean : PbtLean := by
  have h0 : (1 : ℝ) * (1 - 1 ^ 2) = 0 := by norm_num
  refine ⟨fun t => ?_, fun α _ ϕ p h => ?_⟩
  · rw [h0]
    exact hasDerivAt_const t 1
  · rw [mem_omegaLimit_iff_frequently]
    intro n hn
    refine Frequently.of_forall fun t => ⟨p, rfl, ?_⟩
    change ϕ t p ∈ n
    rw [h t]
    exact mem_of_mem_nhds hn

end Math3.Solutions.N4
