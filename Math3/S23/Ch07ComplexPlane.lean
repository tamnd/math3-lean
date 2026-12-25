/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Math3.Core

/-!
# S23 Chapter 7: The complex plane

The point `(x, y)` of the plane is the complex number `x + y * I`, and the modulus `|z|` of the
book is the norm `‖z‖` of Mathlib.

Each statement of the book has the attribute `@[book "<label>"]` with its label.
-/

namespace Math3.S23

open Complex ComplexConjugate

/-- The complex plane: the number `a + bi` is the point `(a, b)`. -/
@[book "def:plane-complex-plane"]
def toPoint (z : ℂ) : ℝ × ℝ := (z.re, z.im)

/-- Each point is one complex number, the real numbers lie on the `x`-axis, the real axis, and
the numbers `yi` lie on the `y`-axis, the imaginary axis. -/
theorem toPoint_spec :
    Function.Bijective toPoint ∧ (∀ x : ℝ, toPoint x = (x, 0)) ∧
      ∀ y : ℝ, toPoint (y * I) = (0, y) := by
  have h : toPoint = Complex.equivRealProd := rfl
  exact ⟨h ▸ Complex.equivRealProd.bijective, fun x => by simp [toPoint],
    fun y => by simp [toPoint]⟩

/-- The modulus of `z = a + bi` is `|z| = √(a² + b²)`. -/
@[book "def:plane-modulus"]
noncomputable def modulus (z : ℂ) : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)

/-- The modulus is the norm `‖z‖` of Mathlib, the distance from `0` to `z`. -/
theorem modulus_eq_norm (z : ℂ) : modulus z = ‖z‖ ∧ modulus z = dist 0 z := by
  have h : modulus z = ‖z‖ := by
    rw [modulus, Complex.norm_eq_sqrt_sq_add_sq]
  exact ⟨h, by rw [h, dist_comm, dist_zero_right]⟩

/-- `|x + yi| = √(x² + y²)`. -/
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
theorem plane_triangle (z w : ℂ) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ :=
  norm_add_le z w

/-- **Theorem (Triangle inequality).** For all complex numbers `z` and `w`,
`|z + w| ≤ |z| + |w|`. Equality holds exactly when `z = 0`, or when `w = t z` for a real number
`t ≥ 0`.

In Lean: the modulus `|z|` is the norm `‖z‖`. The case of equality comes from Mathlib's
`sameRay_iff_norm_add`, since `ℂ` is a strictly convex space. -/
@[book "thm:plane-triangle"]
theorem plane_triangle_eq (z w : ℂ) :
    ‖z + w‖ ≤ ‖z‖ + ‖w‖ ∧
      (‖z + w‖ = ‖z‖ + ‖w‖ ↔ z = 0 ∨ ∃ t : ℝ, 0 ≤ t ∧ w = t * z) := by
  refine ⟨norm_add_le z w, ?_⟩
  rw [← sameRay_iff_norm_add]
  constructor
  · intro h
    by_cases hz : z = 0
    · exact Or.inl hz
    · obtain ⟨t, ht, e⟩ := h.exists_nonneg_left hz
      exact Or.inr ⟨t, ht, by rw [← e, Complex.real_smul]⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact SameRay.zero_left w
    · rw [← Complex.real_smul]
      exact SameRay.sameRay_nonneg_smul_right z ht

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
