/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Basic
import Math3.Core

/-!
# S23 Chapter 7: The complex plane

The point `(x, y)` of the plane is the complex number `x + y * I`, and the modulus `|z|` of the
book is the norm `‖z‖` of Mathlib.

Each statement of the book has the attribute `@[book "<label>"]` with its label.
-/

namespace Math3.S23

open Complex ComplexConjugate

/-- `|x + yi| = √(x² + y²)`. -/
@[book "def:plane-modulus"]
theorem plane_modulus (x y : ℝ) : ‖(x + y * I : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) :=
  norm_add_mul_I x y

/-- The rules of the modulus. Mathlib gives `|z / w| = |z| / |w|` for
every `w`, with `z / 0 = 0`. -/
@[book "prop:plane-modulus-rules"]
theorem plane_modulus_rules (z w : ℂ) :
    z * conj z = (‖z‖ : ℂ) ^ 2 ∧ (‖conj z‖ = ‖z‖ ∧ ‖-z‖ = ‖z‖) ∧ ‖z * w‖ = ‖z‖ * ‖w‖ ∧
      ‖z / w‖ = ‖z‖ / ‖w‖ ∧ (|z.re| ≤ ‖z‖ ∧ |z.im| ≤ ‖z‖) :=
  ⟨mul_conj' z, ⟨norm_conj z, norm_neg z⟩, norm_mul z w, norm_div z w, abs_re_le_norm z,
    abs_im_le_norm z⟩

/-- `|z + w| ≤ |z| + |w|`. -/
@[book "thm:plane-triangle"]
theorem plane_triangle (z w : ℂ) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ :=
  norm_add_le z w

/-- For `z = x + yi` and `c = p + qi`, `|z - c| = r` is the equation
`(x - p)² + (y - q)² = r²`. -/
@[book "prop:plane-circle"]
theorem plane_circle (p q r x y : ℝ) (hr : 0 < r) :
    ‖(x + y * I) - (p + q * I)‖ = r ↔ (x - p) ^ 2 + (y - q) ^ 2 = r ^ 2 := by
  have key : ‖(x + y * I) - (p + q * I)‖ ^ 2 = (x - p) ^ 2 + (y - q) ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp
    ring
  rw [← key]
  exact (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).symm

/-- `iz` is `z` turned by a right angle counterclockwise, `-z = i(iz)` is
`z` turned by a half turn, and `-iz` is `z` turned by a right angle clockwise. -/
@[book "prop:plane-i-turn"]
theorem plane_i_turn (z : ℂ) :
    ((I * z).re = -z.im ∧ (I * z).im = z.re) ∧ ‖I * z‖ = ‖z‖ ∧ I * (I * z) = -z ∧
      ((-I * z).re = z.im ∧ (-I * z).im = -z.re) := by
  refine ⟨⟨by simp, by simp⟩, by simp, ?_, ⟨by simp, by simp⟩⟩
  rw [← mul_assoc, I_mul_I, neg_one_mul]

end Math3.S23
