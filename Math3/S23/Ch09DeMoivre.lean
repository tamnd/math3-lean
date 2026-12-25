/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.RootsOfUnity.Complex
import Math3.S23.Ch08PolarForm

/-!
# S23 Chapter 9: De Moivre's formula

The powers of `cos θ + i sin θ`, the formulas for multiple angles, and the number `e^{iθ}`,
which is `Complex.exp (θ * I)`.

Each statement of the book has the attribute `@[book "<label>"]` with its label.
-/

namespace Math3.S23

open Complex ComplexConjugate
open scoped Real

/-- `(r(cos θ + i sin θ))ⁿ = rⁿ(cos nθ + i sin nθ)` for every whole
number `n`. -/
theorem moivre_formula (r θ : ℝ) (n : ℕ) :
    (r * (cos θ + sin θ * I)) ^ n = r ^ n * (cos (n * θ) + sin (n * θ) * I) := by
  rw [mul_pow, cos_add_sin_mul_I_pow]

/-- Part of `thm:moivre-formula`: `(cos θ + i sin θ)ⁿ = cos nθ + i sin nθ` for every integer `n`. -/
theorem moivre_formula_int (θ : ℝ) (n : ℤ) :
    (cos θ + sin θ * I) ^ n = cos (n * θ) + sin (n * θ) * I := by
  rw [← exp_mul_I, ← exp_mul_I, ← exp_int_mul, mul_assoc]

/-- **Theorem (De Moivre's formula).** Let `z = r(cos θ + i sin θ)` with `r > 0`. For every integer
`n`, `zⁿ = rⁿ(cos nθ + i sin nθ)`. In particular, `(cos θ + i sin θ)ⁿ = cos nθ + i sin nθ`.

In Lean: `n` is an integer, and `zⁿ` and `rⁿ` are integer powers. The formula holds for every
real `r`, so the condition `r > 0` is left out. -/
@[book "thm:moivre-formula"]
theorem moivre_formula_zpow (r θ : ℝ) (n : ℤ) :
    (r * (cos θ + sin θ * I)) ^ n = (r : ℂ) ^ n * (cos (n * θ) + sin (n * θ) * I) ∧
      (cos θ + sin θ * I) ^ n = cos (n * θ) + sin (n * θ) * I :=
  ⟨by rw [mul_zpow, moivre_formula_int], moivre_formula_int θ n⟩

/-- `cos 3θ = 4 cos³ θ - 3 cos θ` and `sin 3θ = 3 sin θ - 4 sin³ θ`. -/
@[book "prop:moivre-triple"]
theorem moivre_triple (θ : ℝ) :
    Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ ∧
      Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 :=
  ⟨Real.cos_three_mul θ, Real.sin_three_mul θ⟩

/-- For `z = cos θ + i sin θ`, `zⁿ + 1/zⁿ = 2 cos nθ` and
`zⁿ - 1/zⁿ = 2i sin nθ`. -/
@[book "prop:moivre-z-plus-inverse"]
theorem moivre_z_plus_inverse (θ : ℝ) (n : ℤ) :
    (cos θ + sin θ * I) ^ n + 1 / (cos θ + sin θ * I) ^ n = 2 * cos (n * θ) ∧
      (cos θ + sin θ * I) ^ n - 1 / (cos θ + sin θ * I) ^ n = 2 * I * sin (n * θ) := by
  rw [moivre_formula_int]
  have h : (cos (n * θ : ℂ) + sin (n * θ : ℂ) * I) * (cos (n * θ : ℂ) - sin (n * θ : ℂ) * I) =
      1 := by
    linear_combination Complex.sin_sq_add_cos_sq (n * θ : ℂ) - sin (n * θ : ℂ) ^ 2 * I_sq
  rw [one_div, inv_eq_of_mul_eq_one_right h]
  constructor <;> ring

/-- `1 - (cos φ + i sin φ) = -2i sin(φ/2)(cos(φ/2) + i sin(φ/2))`. -/
@[book "lem:moivre-half-angle"]
theorem moivre_half_angle (φ : ℝ) :
    1 - (cos φ + sin φ * I) = -2 * I * sin (φ / 2) * (cos (φ / 2) + sin (φ / 2) * I) := by
  have hc : cos (φ : ℂ) = cos (2 * (φ / 2 : ℂ)) := by congr 1; ring
  have hs : sin (φ : ℂ) = sin (2 * (φ / 2 : ℂ)) := by congr 1; ring
  rw [hc, hs, cos_two_mul, sin_two_mul]
  linear_combination (-2) * Complex.sin_sq_add_cos_sq (φ / 2 : ℂ) +
    2 * sin (φ / 2 : ℂ) ^ 2 * I_sq

/-- For `n ≥ 2` the sums of `cos(2πk/n)` and of `sin(2πk/n)` over
`k = 0, …, n - 1` are zero. -/
@[book "cor:moivre-full-turn"]
theorem moivre_full_turn {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range n, Real.cos (2 * π * k / n) = 0 ∧
      ∑ k ∈ Finset.range n, Real.sin (2 * π * k / n) = 0 := by
  have h := (isPrimitiveRoot_exp n (by omega)).geom_sum_eq_zero (by omega)
  have hk : ∀ k : ℕ, exp (2 * π * I / n) ^ k =
      (Real.cos (2 * π * k / n) : ℂ) + (Real.sin (2 * π * k / n) : ℂ) * I := by
    intro k
    rw [← exp_nat_mul]
    push_cast
    rw [← exp_mul_I]
    congr 1
    ring
  simp_rw [hk] at h
  exact ⟨by simpa [-ofReal_cos, -ofReal_sin] using congrArg re h,
    by simpa [-ofReal_cos, -ofReal_sin] using congrArg im h⟩

/-- The step of `thm:moivre-cos-sum`:
`2 sin(nθ/2) cos((n-1)θ/2) + 2 sin(θ/2) cos nθ = 2 sin((n+1)θ/2) cos(nθ/2)`, and the same
with `sin` in place of each `cos`. -/
theorem cos_sin_sum_step (n θ : ℝ) :
    2 * Real.sin (n * θ / 2) * Real.cos ((n - 1) * θ / 2) +
          2 * Real.sin (θ / 2) * Real.cos (n * θ) =
        2 * Real.sin ((n + 1) * θ / 2) * Real.cos (n * θ / 2) ∧
      2 * Real.sin (n * θ / 2) * Real.sin ((n - 1) * θ / 2) +
          2 * Real.sin (θ / 2) * Real.sin (n * θ) =
        2 * Real.sin ((n + 1) * θ / 2) * Real.sin (n * θ / 2) := by
  set x := θ / 2 with hx
  set y := n * θ / 2 with hy
  have e1 : (n - 1) * θ / 2 = y - x := by rw [hx, hy]; ring
  have e2 : n * θ = 2 * y := by rw [hy]; ring
  have e3 : (n + 1) * θ / 2 = y + x := by rw [hx, hy]; ring
  rw [e1, e2, e3]
  constructor
  · rw [Real.cos_sub, Real.sin_add, Real.cos_two_mul]
    linear_combination 2 * Real.sin x * Real.sin_sq_add_cos_sq y
  · rw [Real.sin_sub, Real.sin_add, Real.sin_two_mul]
    ring

/-- For `θ` not a multiple of `2π` and `n ≥ 1`,
`∑_{k=0}^{n-1} cos kθ = sin(nθ/2) / sin(θ/2) · cos((n-1)θ/2)`, and the same with `sin` in
place of the last `cos` for the sum of `sin kθ`. -/
@[book "thm:moivre-cos-sum"]
theorem moivre_cos_sum {θ : ℝ} (hθ : ∀ m : ℤ, θ ≠ 2 * π * m) {n : ℕ} (_hn : 0 < n) :
    ∑ k ∈ Finset.range n, Real.cos (k * θ) =
        Real.sin (n * θ / 2) / Real.sin (θ / 2) * Real.cos ((n - 1) * θ / 2) ∧
      ∑ k ∈ Finset.range n, Real.sin (k * θ) =
        Real.sin (n * θ / 2) / Real.sin (θ / 2) * Real.sin ((n - 1) * θ / 2) := by
  have hs : Real.sin (θ / 2) ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h
    exact hθ m (by linarith)
  have key : ∀ n : ℕ,
      2 * Real.sin (θ / 2) * ∑ k ∈ Finset.range n, Real.cos (k * θ) =
          2 * Real.sin (n * θ / 2) * Real.cos ((n - 1) * θ / 2) ∧
        2 * Real.sin (θ / 2) * ∑ k ∈ Finset.range n, Real.sin (k * θ) =
          2 * Real.sin (n * θ / 2) * Real.sin ((n - 1) * θ / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, ih.1, ih.2,
        Nat.cast_succ, add_sub_cancel_right]
      exact cos_sin_sum_step n θ
  constructor
  · rw [div_mul_eq_mul_div, eq_div_iff hs]
    linarith [(key n).1]
  · rw [div_mul_eq_mul_div, eq_div_iff hs]
    linarith [(key n).2]

/-- For a real number `θ`, `e^{iθ} = cos θ + i sin θ`. -/
@[book "def:moivre-exp-i-theta"]
noncomputable def expI (θ : ℝ) : ℂ := cos θ + sin θ * I

/-- The number `e^{iθ}` of the book is `exp (θ i)` of Mathlib, and each `z ≠ 0` has the
exponential form `r e^{iθ}` with `r = |z| > 0` and `θ = arg z`. -/
theorem expI_eq (θ : ℝ) : expI θ = exp (θ * I) ∧ ∀ z : ℂ, z ≠ 0 →
    0 < ‖z‖ ∧ z = ‖z‖ * expI (arg z) := by
  refine ⟨(exp_mul_I _).symm, fun z hz => ⟨norm_pos_iff.mpr hz, ?_⟩⟩
  rw [expI, norm_mul_cos_add_sin_mul_I]

/-- The rules for `e^{iθ}`. -/
@[book "prop:moivre-exp-rules"]
theorem moivre_exp_rules (α β θ : ℝ) (n : ℤ) :
    exp (α * I) * exp (β * I) = exp ((α + β) * I) ∧
      ‖exp (θ * I)‖ = 1 ∧ (exp (θ * I))⁻¹ = exp (-θ * I) ∧ exp (-θ * I) = conj (exp (θ * I)) ∧
      exp (θ * I) ^ n = exp (n * θ * I) ∧
      (exp (α * I) = exp (β * I) ↔ ∃ k : ℤ, α - β = 2 * π * k) := by
  refine ⟨by rw [← exp_add, add_mul], norm_exp_ofReal_mul_I θ, by rw [← exp_neg, neg_mul], ?_,
    by rw [← exp_int_mul, mul_assoc], polar_exp_eq_iff α β⟩
  rw [← exp_conj]
  congr 1
  simp

end Math3.S23
