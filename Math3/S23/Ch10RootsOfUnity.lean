/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Math3.Core

/-!
# S23 Chapter 10: Roots of unity and regular polygons

The number `ω = cos(2π/n) + i sin(2π/n)` of the book is `omega n`. It is `exp (2πi/n)`, a
primitive `n`-th root of unity in the sense of Mathlib's `IsPrimitiveRoot`.

Each statement of the book has the attribute `@[book "<label>"]` with its label.
-/

namespace Math3.S23

open Complex ComplexConjugate
open scoped Real

/-- `eq:uni-omega`: `ω = cos(2π/n) + i sin(2π/n)`. -/
noncomputable def omega (n : ℕ) : ℂ := cos (2 * π / n) + sin (2 * π / n) * I

theorem omega_eq_exp (n : ℕ) : omega n = exp (2 * π * I / n) := by
  rw [omega, ← exp_mul_I]
  congr 1
  ring

theorem omega_pow (n k : ℕ) :
    omega n ^ k = cos (2 * π * k / n) + sin (2 * π * k / n) * I := by
  rw [omega, cos_add_sin_mul_I_pow, show (k : ℂ) * (2 * π / n) = 2 * π * k / n by ring]

theorem omega_isPrimitiveRoot {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (omega n) n := by
  rw [omega_eq_exp]
  exact isPrimitiveRoot_exp n hn.ne'

/-- `zⁿ = 1` has exactly the `n` solutions `ωᵏ` with `0 ≤ k < n`,
and they lie on the unit circle. -/
@[book "thm:uni-roots-of-unity"]
theorem uni_roots_of_unity {n : ℕ} (hn : 0 < n) :
    (∀ z : ℂ, z ^ n = 1 ↔ ∃ k < n, z = omega n ^ k) ∧
      (∀ j < n, ∀ k < n, omega n ^ j = omega n ^ k → j = k) ∧
      ∀ k : ℕ, ‖omega n ^ k‖ = 1 := by
  have hp := omega_isPrimitiveRoot hn
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨fun z => ⟨fun h => ?_, ?_⟩, fun j hj k hk h => hp.pow_inj hj hk h, fun k => ?_⟩
  · obtain ⟨k, hk, e⟩ := hp.eq_pow_of_pow_eq_one h
    exact ⟨k, hk, e.symm⟩
  · rintro ⟨k, -, rfl⟩
    rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  · rw [norm_pow, hp.norm'_eq_one hn.ne', one_pow]

/-- `ωʲ = 1` exactly when `n ∣ j`; a product of `n`-th roots of unity is one;
and for an `n`-th root of unity `z`, `1/z = z̄` is one too. -/
@[book "prop:uni-powers"]
theorem uni_powers {n : ℕ} (hn : 0 < n) :
    (∀ j : ℕ, omega n ^ j = 1 ↔ n ∣ j) ∧
      (∀ z w : ℂ, z ^ n = 1 → w ^ n = 1 → (z * w) ^ n = 1) ∧
      ∀ z : ℂ, z ^ n = 1 → z⁻¹ = conj z ∧ z⁻¹ ^ n = 1 := by
  refine ⟨(omega_isPrimitiveRoot hn).pow_eq_one_iff_dvd, fun z w hz hw => by
    rw [mul_pow, hz, hw, one_mul], fun z hz => ⟨?_, by rw [inv_pow, hz, inv_one]⟩⟩
  have h1 : ‖z‖ = 1 := by
    have : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').mp this
  apply inv_eq_of_mul_eq_one_right
  rw [mul_conj', h1]
  simp

/-- For `ρ > 0` the number `w = ρ(cos φ + i sin φ)` has exactly the `n`-th
roots `z₀ωᵏ`, `0 ≤ k < n`, with `z₀ = ρ^{1/n}(cos(φ/n) + i sin(φ/n))`. -/
@[book "thm:uni-nth-roots"]
theorem uni_nth_roots {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) (z : ℂ) :
    z ^ n = ρ * (cos φ + sin φ * I) ↔
      ∃ k < n, z = ((ρ ^ (n : ℝ)⁻¹ : ℝ) * (cos (φ / n) + sin (φ / n) * I)) * omega n ^ k := by
  set z0 : ℂ := (ρ ^ (n : ℝ)⁻¹ : ℝ) * (cos (φ / n) + sin (φ / n) * I) with hz0
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h0 : z0 ^ n = ρ * (cos φ + sin φ * I) := by
    have e : (n : ℂ) * (φ / n) = φ := by field_simp
    rw [hz0, mul_pow, cos_add_sin_mul_I_pow, ← ofReal_pow,
      Real.rpow_inv_natCast_pow hρ.le hn.ne', e]
  have hz0ne : z0 ≠ 0 := by
    rw [hz0, ← exp_mul_I]
    exact mul_ne_zero (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hρ _).ne') (exp_ne_zero _)
  have hp := omega_isPrimitiveRoot hn
  rw [← h0]
  constructor
  · intro h
    obtain ⟨k, hk, e⟩ := ((uni_roots_of_unity hn).1 (z / z0)).mp
      (by rw [div_pow, h, div_self (pow_ne_zero _ hz0ne)])
    refine ⟨k, hk, ?_⟩
    rw [← e, mul_div_assoc', mul_comm, mul_div_assoc, div_self hz0ne, mul_one]
  · rintro ⟨k, -, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm k n, pow_mul, hp.pow_eq_one, one_pow, mul_one]

/-- For `n ≥ 2`, `1 + ω + ω² + ⋯ + ωⁿ⁻¹ = 0`. -/
@[book "thm:uni-sum-zero"]
theorem uni_sum_zero {n : ℕ} (hn : 2 ≤ n) : ∑ k ∈ Finset.range n, omega n ^ k = 0 :=
  (omega_isPrimitiveRoot (by omega)).geom_sum_eq_zero (by omega)

/-- `1 + ωᵐ + ω²ᵐ + ⋯ + ω^{(n-1)m}` is `n` if `n ∣ m`, and `0` if not. -/
@[book "prop:uni-power-sums"]
theorem uni_power_sums {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∑ k ∈ Finset.range n, omega n ^ (k * m) = if n ∣ m then (n : ℂ) else 0 := by
  have hp := omega_isPrimitiveRoot hn
  have e : ∀ k : ℕ, omega n ^ (k * m) = (omega n ^ m) ^ k := fun k => by
    rw [← pow_mul, mul_comm]
  simp_rw [e]
  split_ifs with h
  · rw [(hp.pow_eq_one_iff_dvd m).mpr h]
    simp
  · have h1 : omega n ^ m ≠ 1 := fun h' => h ((hp.pow_eq_one_iff_dvd m).mp h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow, sub_self,
      zero_div]

/-- The powers `1, ζ, …, ζⁿ⁻¹` of a primitive root `ζ` give each `n`-th
root of unity once, and `ωᵏ` is primitive exactly when `k` and `n` have no common factor. -/
@[book "prop:uni-primitive"]
theorem uni_primitive {n : ℕ} (hn : 0 < n) :
    (∀ ζ : ℂ, IsPrimitiveRoot ζ n → ∀ z : ℂ, z ^ n = 1 → ∃! k, k < n ∧ ζ ^ k = z) ∧
      ∀ k : ℕ, IsPrimitiveRoot (omega n ^ k) n ↔ k.Coprime n := by
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨fun ζ hζ z hz => ?_, (omega_isPrimitiveRoot hn).pow_iff_coprime hn⟩
  obtain ⟨k, hk, e⟩ := hζ.eq_pow_of_pow_eq_one hz
  exact ⟨k, ⟨hk, e⟩, fun j ⟨hj, ej⟩ => hζ.pow_inj hj hk (ej.trans e.symm)⟩

end Math3.S23
