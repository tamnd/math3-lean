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

/-- For a whole number `n ≥ 1`, a complex number `z` with `zⁿ = 1` is an `n`-th root of
unity. -/
@[book "def:uni-root-of-unity"]
def IsRootOfUnity (n : ℕ) (z : ℂ) : Prop := z ^ n = 1

/-- The `n`-th roots of unity are the elements of Mathlib's `nthRootsFinset n 1`. -/
theorem isRootOfUnity_iff {n : ℕ} (hn : 0 < n) (z : ℂ) :
    IsRootOfUnity n z ↔ z ∈ Polynomial.nthRootsFinset n (1 : ℂ) :=
  (Polynomial.mem_nthRootsFinset hn (1 : ℂ)).symm

/-- For a whole number `n ≥ 1`, a complex number `z` with `zⁿ = w` is an `n`-th root of `w`. -/
@[book "def:uni-nth-root"]
def IsNthRoot (n : ℕ) (w z : ℂ) : Prop := z ^ n = w

/-- The `n`-th roots of `1` are the `n`-th roots of unity. -/
theorem isNthRoot_one (n : ℕ) (z : ℂ) : IsNthRoot n 1 z ↔ IsRootOfUnity n z :=
  Iff.rfl

/-- An `n`-th root of unity `ζ` is primitive if `ζᵐ ≠ 1` for `m = 1, 2, …, n - 1`. -/
@[book "def:uni-primitive"]
def IsPrimitive (n : ℕ) (ζ : ℂ) : Prop := ζ ^ n = 1 ∧ ∀ m : ℕ, 1 ≤ m → m < n → ζ ^ m ≠ 1

/-- For `n ≥ 1`, a primitive `n`-th root of unity is Mathlib's `IsPrimitiveRoot ζ n`. -/
theorem isPrimitive_iff {n : ℕ} (hn : 0 < n) (ζ : ℂ) : IsPrimitive n ζ ↔ IsPrimitiveRoot ζ n :=
  ⟨fun h => IsPrimitiveRoot.mk_of_lt ζ hn h.1 fun l hl hln => h.2 l hl hln,
    fun h => ⟨h.pow_eq_one, fun m hm hmn => h.pow_ne_one_of_pos_of_lt (by omega) hmn⟩⟩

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

/-- For `n ≥ 1` the product of the `n` different `n`-th roots of unity `1, ω, …, ωⁿ⁻¹` is
`(-1)ⁿ⁻¹`. -/
@[book "prop:uni-product"]
theorem uni_product {n : ℕ} (hn : 0 < n) :
    ∏ k ∈ Finset.range n, omega n ^ k = (-1) ^ (n - 1) := by
  rw [Finset.prod_pow_eq_pow_sum, omega_eq_exp, ← exp_nat_mul]
  have hS : ((∑ i ∈ Finset.range n, i : ℕ) : ℂ) * 2 = n * ((n - 1 : ℕ) : ℂ) := by
    exact_mod_cast Finset.sum_range_id_mul_two n
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have e : ((∑ i ∈ Finset.range n, i : ℕ) : ℂ) * (2 * π * I / n) =
      ((n - 1 : ℕ) : ℂ) * (π * I) := by
    field_simp
    linear_combination hS
  rw [e, exp_nat_mul, exp_pi_mul_I]

/-- The algebra of `prop:uni-equilateral`: for `u = (p, q) ≠ 0`, the vector `v = (x, y)` has the
length of `u`, the length of `v - u` is the length of `u`, and `v` lies to the left of `u`, exactly
when `v` is `u` turned counterclockwise by `π/3`, here with `t = sin(π/3)`. -/
theorem equilateral_aux {p q x y t : ℝ} (hN : 0 < p ^ 2 + q ^ 2) (ht : t ^ 2 = 3 / 4)
    (ht0 : 0 < t) (h1 : x ^ 2 + y ^ 2 = p ^ 2 + q ^ 2)
    (h2 : (x - p) ^ 2 + (y - q) ^ 2 = p ^ 2 + q ^ 2) (hD : 0 < y * p - x * q) :
    x = p / 2 - t * q ∧ y = q / 2 + t * p := by
  have hs : x * p + y * q = (p ^ 2 + q ^ 2) / 2 := by linear_combination (h1 - h2) / 2
  have hD2 : (y * p - x * q) ^ 2 = (t * (p ^ 2 + q ^ 2)) ^ 2 := by
    linear_combination (p ^ 2 + q ^ 2) * h1 - (x * p + y * q + (p ^ 2 + q ^ 2) / 2) * hs -
      (p ^ 2 + q ^ 2) ^ 2 * ht
  have hD' : y * p - x * q = t * (p ^ 2 + q ^ 2) :=
    (pow_left_inj₀ hD.le (by positivity) two_ne_zero).mp hD2
  have ex : x * (p ^ 2 + q ^ 2) = (p / 2 - t * q) * (p ^ 2 + q ^ 2) := by
    linear_combination p * hs - q * hD'
  have ey : y * (p ^ 2 + q ^ 2) = (q / 2 + t * p) * (p ^ 2 + q ^ 2) := by
    linear_combination q * hs + p * hD'
  exact ⟨mul_right_cancel₀ hN.ne' ex, mul_right_cancel₀ hN.ne' ey⟩

/-- Let `a ≠ b` and `ω = cos(2π/3) + i sin(2π/3)`. The triangle `a, b, c` is equilateral with its
vertices in counterclockwise order exactly when `a + ωb + ω²c = 0`. Equilateral means
`|b - a| = |c - b| = |a - c|`, and counterclockwise means that `c - a` lies to the left of `b - a`,
that is `Im((c - a) · conj(b - a)) > 0`. -/
@[book "prop:uni-equilateral"]
theorem uni_equilateral {a b : ℂ} (hab : a ≠ b) (c : ℂ) :
    (‖b - a‖ = ‖c - b‖ ∧ ‖c - b‖ = ‖a - c‖ ∧ 0 < ((c - a) * conj (b - a)).im) ↔
      a + omega 3 * b + omega 3 ^ 2 * c = 0 := by
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = √3 / 2 := ⟨_, rfl⟩
  have ht : t ^ 2 = 3 / 4 := by
    rw [ht_def, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have ht0 : 0 < t := by rw [ht_def]; positivity
  have htc : (t : ℂ) ^ 2 = 3 / 4 := by rw [← ofReal_pow, ht]; norm_num
  have hp := omega_isPrimitiveRoot (n := 3) (by norm_num)
  have h1 : 1 + omega 3 + omega 3 ^ 2 = 0 := by
    have := hp.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ] using this
  have h3 : omega 3 ^ 3 = 1 := hp.pow_eq_one
  have hc : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hs : Real.sin (2 * π / 3) = t := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three, ht_def]
  have hω : omega 3 = -1 / 2 + t * I := by
    have e : (2 * (π : ℂ) / ((3 : ℕ) : ℂ)) = ((2 * π / 3 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [omega, e, ← ofReal_cos, ← ofReal_sin, hc, hs]
    simp
  have hρ : -omega 3 ^ 2 = ((1 / 2 : ℝ) : ℂ) + t * I := by
    rw [hω]
    push_cast
    linear_combination htc - (t : ℂ) ^ 2 * I_sq
  have hne : omega 3 ^ 2 ≠ 0 := pow_ne_zero _ (hp.ne_zero (by norm_num))
  have key : a + omega 3 * b + omega 3 ^ 2 * c =
      omega 3 ^ 2 * ((c - a) - (-omega 3 ^ 2) * (b - a)) := by
    linear_combination a * h1 + (a - b) * omega 3 * h3
  rw [key, mul_eq_zero, or_iff_right hne, sub_eq_zero, hρ]
  have hn : ∀ z w : ℂ, ‖z‖ = ‖w‖ ↔ z.re ^ 2 + z.im ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    intro z w
    rw [← pow_left_inj₀ (norm_nonneg z) (norm_nonneg w) two_ne_zero, Complex.sq_norm,
      Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sq]
  have hρre : (((1 / 2 : ℝ) : ℂ) + t * I).re = 1 / 2 := by simp
  have hρim : (((1 / 2 : ℝ) : ℂ) + t * I).im = t := by simp
  have hu : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [show c - b = (c - a) - (b - a) by ring, show a - c = -(c - a) by ring]
  generalize ((1 / 2 : ℝ) : ℂ) + t * I = ρ at hρre hρim ⊢
  generalize b - a = u at hu ⊢
  generalize c - a = v
  have hN : 0 < u.re ^ 2 + u.im ^ 2 := by
    have := normSq_pos.mpr hu
    rw [normSq_apply] at this
    nlinarith
  rw [hn, hn, Complex.ext_iff]
  simp only [sub_re, sub_im, neg_re, neg_im, mul_re, mul_im, conj_re, conj_im, hρre, hρim]
  constructor
  · rintro ⟨e1, e2, hD⟩
    obtain ⟨hx, hy⟩ := equilateral_aux (p := u.re) (q := u.im) (x := v.re) (y := v.im) hN ht ht0
      (by nlinarith) (by nlinarith) (by linarith)
    constructor <;> linarith
  · rintro ⟨hx, hy⟩
    rw [hx, hy]
    refine ⟨by linear_combination -(u.re ^ 2 + u.im ^ 2) * ht, by ring, ?_⟩
    have := mul_pos ht0 hN
    linarith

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
