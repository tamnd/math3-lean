/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.Exercises.N13.Ch09Weights

/-!
# N13 Harmonic Analysis, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of N13 Harmonic Analysis, stated in
`Math3.Exercises.N13.Ch09Weights`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.N13

open Math3.Exercises.N13

/-- Solution of the exercise `exr:hwt-lean`.
The double sum of `(w i - w j) ^ 2 / (w i * w j)` is `2 (∑ w i) (∑ (w i)⁻¹) - 2 n²`, because each
term is `w i / w j + w j / w i - 2`. Its terms are at least `0`, and the sum is `0` exactly if all
`w i` are equal. -/
@[book "exr:hwt-lean"]
theorem hwtLean : HwtLean.{u} := by
  delta HwtLean
  intro ι s hs w hw
  have key : ∑ i ∈ s, ∑ j ∈ s, (w i - w j) ^ 2 / (w i * w j) =
      2 * ((∑ i ∈ s, w i) * ∑ i ∈ s, (w i)⁻¹) - 2 * (s.card * s.card) := by
    have h1 : ∀ i ∈ s, ∀ j ∈ s, (w i - w j) ^ 2 / (w i * w j) =
        w i * (w j)⁻¹ + (w i)⁻¹ * w j - 2 := by
      intro i hi j hj
      have := (hw i hi).ne'
      have := (hw j hj).ne'
      field_simp
      ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (h1 i hi)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    ring
  have h0 : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (w i - w j) ^ 2 / (w i * w j) := fun i hi j hj =>
    div_nonneg (sq_nonneg _) (mul_pos (hw i hi) (hw j hj)).le
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hS := Finset.sum_nonneg fun i hi => Finset.sum_nonneg (h0 i hi)
  rw [div_mul_div_comm, one_le_div (mul_pos hn hn), div_eq_one_iff_eq (mul_pos hn hn).ne']
  refine ⟨by linarith, fun h i hi j hj => ?_, fun h => ?_⟩
  · have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
      Finset.sum_nonneg (h0 i hi)).1 (by linarith) i hi
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (h0 i hi)).1 h2 j hj
    have h4 := (div_eq_zero_iff.1 h3).resolve_right (mul_pos (hw i hi) (hw j hj)).ne'
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h4]
  · have h2 : ∑ i ∈ s, ∑ j ∈ s, (w i - w j) ^ 2 / (w i * w j) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by simp [h i hi j hj]
    linarith

end Math3.Solutions.N13
