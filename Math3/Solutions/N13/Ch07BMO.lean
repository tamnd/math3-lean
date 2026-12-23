/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Linarith
import Math3.Exercises.N13.Ch07BMO

/-!
# N13 Harmonic Analysis, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of N13 Harmonic Analysis, stated in
`Math3.Exercises.N13.Ch07BMO`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.N13

open Math3.Exercises.N13 MeasureTheory

/-- Solution of the exercise `exr:hbm-lean`.
The proof is that of part 1 of `prop:hbm-equivalent`: `|f - m| ≤ |f - c| + |c - m|`, and
`μ(X) |c - m|` is the absolute value of the integral of `c - f`. The condition `μ ≠ 0` is not
needed: for `μ = 0` both sides are `0`. -/
@[book "exr:hbm-lean"]
theorem hbmLean : HbmLean.{u} := by
  delta HbmLean
  intro α _ μ _ f hf c
  set m := ⨍ y, f y ∂μ with hm
  have e : μ.real Set.univ * (c - m) = ∫ x, (c - f x) ∂μ := by
    have h := measure_smul_average μ f
    rw [integral_sub (integrable_const c) hf, integral_const, ← h]
    simp only [smul_eq_mul, mul_sub, hm]
  have h1 : μ.real Set.univ * |c - m| ≤ ∫ x, |f x - c| ∂μ := by
    calc μ.real Set.univ * |c - m| = |∫ x, (c - f x) ∂μ| := by
          rw [← e, abs_mul, abs_of_nonneg measureReal_nonneg]
      _ ≤ ∫ x, |c - f x| ∂μ := abs_integral_le_integral_abs
      _ = ∫ x, |f x - c| ∂μ := by simp_rw [abs_sub_comm c]
  have hc : Integrable (fun x => |f x - c|) μ := (hf.sub (integrable_const c)).abs
  calc ∫ x, |f x - m| ∂μ ≤ ∫ x, (|f x - c| + |c - m|) ∂μ :=
        integral_mono (hf.sub (integrable_const m)).abs (hc.add (integrable_const _))
          fun x => abs_sub_le (f x) c m
    _ = ∫ x, |f x - c| ∂μ + μ.real Set.univ * |c - m| := by
        rw [integral_add hc (integrable_const _), integral_const, smul_eq_mul]
    _ ≤ 2 * ∫ x, |f x - c| ∂μ := by linarith

end Math3.Solutions.N13
