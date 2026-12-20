/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.ODE.Gronwall
import Math3.Exercises.N4.Ch04Dependence

/-!
# N4 Ordinary Differential Equations, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of N4 Ordinary Differential Equations, stated in
`Math3.Exercises.N4.Ch04Dependence`. The proof here is complete.
-/

namespace Math3.Solutions.N4

open Set Math3.Exercises.N4

/-- Solution of the exercise `exr:dep-lean`. For the first part,
`norm_le_gronwallBound_of_norm_deriv_right_le` with `δ = 1`, `K = 2` and `ε = 0` gives the bound
`gronwallBound 1 2 0 x`, which is `e^{2x}` by `gronwallBound_ε0`. For the second part,
`discrete_gronwall` with `c_n = h` and `b_n = C` gives
`u_n ≤ (u_0 + Σ_{k < n} C) e^{Σ_{k < n} h} = n C e^{nh}`. -/
@[book "exr:dep-lean"]
theorem depLean : DepLean := by
  refine ⟨fun f f' b hf hf' h0 hb x hx => ?_, fun u h C hh hC u0 hu n => ?_⟩
  · have key := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 1) (K := 2) (ε := 0) hf hf' h0
      (fun x hx => by simpa using hb x hx) x hx
    simpa [gronwallBound_ε0] using key
  · have key := discrete_gronwall (u := u) (c := fun _ => h) (b := fun _ => C) (n₀ := 0)
      (by rw [u0]) (fun n _ => hu n) (fun _ _ => hh) (fun _ _ => hC) (Nat.zero_le n)
    simpa [u0, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using key

end Math3.Solutions.N4
