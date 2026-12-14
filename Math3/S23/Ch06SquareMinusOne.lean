/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Math3.Core

/-!
# S23 Chapter 6: A number whose square is -1

The complex numbers of the book are Mathlib's `ℂ`. A number `a + bi` is `a + b * I` with `a` and
`b` real, and the conjugate is `conj z`.

Each statement of the book has the attribute `@[book "<label>"]` with its label.
-/

namespace Math3.S23

open Complex ComplexConjugate

/-- `(a + bi)(c + di) = (ac - bd) + (ad + bc)i`. -/
@[book "def:cx-operations"]
theorem cx_mul (a b c d : ℝ) :
    (a + b * I) * (c + d * I) = (a * c - b * d : ℝ) + (a * d + b * c : ℝ) * I := by
  push_cast
  linear_combination (b * d : ℂ) * I_sq

/-- The rules of arithmetic hold for complex numbers. -/
@[book "prop:cx-rules"]
theorem cx_rules (z w u : ℂ) :
    (z + w = w + z ∧ z * w = w * z) ∧ ((z + w) + u = z + (w + u) ∧ (z * w) * u = z * (w * u)) ∧
      z * (w + u) = z * w + z * u ∧ (z + 0 = z ∧ 1 * z = z ∧ z + (-z) = 0) :=
  ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, by ring, by ring, by ring, by ring⟩

/-- `pit:cx-root-product`: `2i` is a square root of `-4` and `3i` is a square root of `-9`, but
their product is `-6`, not `√36 = 6`. -/
theorem cx_root_product : (2 * I) ^ 2 = -4 ∧ (3 * I) ^ 2 = -9 ∧ (2 * I) * (3 * I) = -6 :=
  ⟨by linear_combination 4 * I_sq, by linear_combination 9 * I_sq,
    by linear_combination 6 * I_sq⟩

/-- If `b² - 4ac < 0`, then `az² + bz + c = 0` has exactly the two solutions
`(-b ± i√(-D)) / 2a`. -/
@[book "thm:cx-quadratic"]
theorem cx_quadratic (a b c : ℝ) (ha : a ≠ 0) (hD : b ^ 2 - 4 * a * c < 0) (z : ℂ) :
    a * z ^ 2 + b * z + c = 0 ↔
      z = (-b + I * Real.sqrt (-(b ^ 2 - 4 * a * c))) / (2 * a) ∨
        z = (-b - I * Real.sqrt (-(b ^ 2 - 4 * a * c))) / (2 * a) := by
  set r := Real.sqrt (-(b ^ 2 - 4 * a * c)) with hr
  have hs : (r : ℂ) ^ 2 = -((b : ℂ) ^ 2 - 4 * a * c) := by
    rw [← ofReal_pow, hr, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  have h := quadratic_eq_zero_iff (K := ℂ) (a := (a : ℂ)) (b := b) (c := c)
    (ofReal_ne_zero.mpr ha) (s := I * r)
    (by rw [discrim]; linear_combination hs - (r : ℂ) ^ 2 * I_sq) z
  simpa only [sq] using h

/-- Part of `thm:cx-quadratic`: the two solutions are conjugates of each other. -/
theorem cx_quadratic_conj (a b r : ℝ) :
    conj ((-b + I * r) / (2 * a) : ℂ) = (-b - I * r) / (2 * a) := by
  simp only [map_div₀, map_add, map_neg, map_mul, conj_ofReal, conj_I, map_ofNat]
  ring

/-- The rules of the conjugate. -/
@[book "prop:cx-conj-rules"]
theorem cx_conj_rules (z w : ℂ) :
    (z + conj z = 2 * z.re ∧ z - conj z = 2 * I * z.im) ∧
      (z * conj z = z.re ^ 2 + z.im ^ 2 ∧ (z * conj z = 0 ↔ z = 0)) ∧
      (conj (z + w) = conj z + conj w ∧ conj (z * w) = conj z * conj w) ∧
      (conj (conj z) = z ∧ (conj z = z ↔ ∃ r : ℝ, z = r)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨map_add _ z w, map_mul _ z w⟩, ⟨by simp, conj_eq_iff_real⟩⟩
  · rw [add_conj]
    push_cast
    ring
  · rw [sub_conj]
    push_cast
    ring
  · rw [mul_conj, normSq_apply]
    push_cast
    ring
  · rw [mul_conj, ofReal_eq_zero, normSq_eq_zero]

end Math3.S23
