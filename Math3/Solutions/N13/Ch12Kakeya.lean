/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Math3.Exercises.N13.Ch12Kakeya

/-!
# N13 Harmonic Analysis, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of N13 Harmonic Analysis, stated in
`Math3.Exercises.N13.Ch12Kakeya`. The proof here is complete.
-/

namespace Math3.Solutions.N13

open Math3.Exercises.N13 Filter Topology Real

/-- Solution of the exercise `exr:hkk-lean`.
The quotient `log k / k` tends to `0`. For `k ≥ 1` we have `0 ≤ 1 - log k / k` and
`(1 - log k / k) ^ k ≤ exp (-log k) = 1 / k`. So the first term is between `0` and `1 / k²`. -/
@[book "exr:hkk-lean"]
theorem hkkLean : HkkLean := by
  delta HkkLean
  have h1 : Tendsto (fun k : ℕ => log k / k) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ => (1 / (k : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have h3 : Tendsto (fun k : ℕ => (1 - log k / k) ^ (2 * k)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k => ?_) ?_ h2
    · rw [pow_mul]
      positivity
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have hle : log k ≤ k := (log_le_sub_one_of_pos hk').trans (by linarith)
      have hq : (0 : ℝ) ≤ 1 - log k / k := by
        rw [sub_nonneg, div_le_one hk']
        exact hle
      have he : (1 - log k / k) ^ k ≤ 1 / k := by
        calc (1 - log k / k) ^ k ≤ exp (-log k) := one_sub_div_pow_le_exp_neg hle
          _ = 1 / k := by rw [exp_neg, exp_log hk', one_div]
      calc (1 - log k / k) ^ (2 * k) = ((1 - log k / k) ^ k) ^ 2 := by rw [mul_comm, pow_mul]
        _ ≤ (1 / (k : ℝ)) ^ 2 := pow_le_pow_left₀ (pow_nonneg hq k) he 2
  simpa using h3.add (h1.const_mul 2)

end Math3.Solutions.N13
