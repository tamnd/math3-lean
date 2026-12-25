/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Math3.T1.Ch05ArithmeticFunctions

/-!
# T1 Chapter 6: Sums of Squares

The statements of Chapter 6 of T1 Elementary Number Theory. The ring `ℤ[i]` of Gaussian
integers is Mathlib's `GaussianInt`, the ring `ℤ√-1`, and the norm is `Zsqrtd.norm`.

These statements are not stated here: Thue's lemma `thm:sqs-thue`, Zagier's involution
`prop:sqs-zagier-involution`, the formula for `r₂(n)` in `prop:sqs-r2`, the list of the
Gaussian primes `thm:sqs-gaussian-primes` (only the rational primes that stay prime are
stated), and the theorem of Legendre and Gauss `prop:sqs-three-squares`.
-/

namespace Math3.T1

/-! ### Sums of two squares -/

/-- **Theorem.** An odd prime `p` is a sum of two squares if and only if `p ≡ 1 (mod 4)`. -/
@[book "thm:sqs-two-squares-prime"]
theorem sq_add_sq_iff_mod_four {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 = 1 := by
  constructor
  · rintro ⟨a, b, h⟩
    have hodd := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
    have key : ∀ x y : ZMod 4, x ^ 2 + y ^ 2 ≠ 3 := by decide
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    refine h4.resolve_right fun h3 => key a b ?_
    have e : ((a ^ 2 + b ^ 2 : ℕ) : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by
      rw [ZMod.natCast_mod, h]
    rw [h3] at e
    push_cast at e
    exact e
  · intro h
    exact Nat.Prime.sq_add_sq (by omega)

/-- **Proposition.** `(a^2 + b^2)(c^2 + d^2) = (ac - bd)^2 + (ad + bc)^2`. -/
@[book "prop:sqs-brahmagupta"]
theorem brahmagupta {R : Type*} [CommRing R] (a b c d : R) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

/-- **Lemma.** Let `q ≡ 3 (mod 4)` be prime. If `q ∣ x^2 + y^2`, then `q ∣ x` and `q ∣ y`. -/
@[book "lem:sqs-divides-both"]
theorem dvd_of_dvd_sq_add_sq {q : ℕ} [Fact q.Prime] (hq : q % 4 = 3) {x y : ℤ}
    (h : (q : ℤ) ∣ x ^ 2 + y ^ 2) : (q : ℤ) ∣ x ∧ (q : ℤ) ∣ y := by
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
  rw [Int.cast_add, Int.cast_pow, Int.cast_pow] at h'
  have hx : (x : ZMod q) = 0 := by
    by_contra hx
    refine ZMod.exists_sq_eq_neg_one_iff.1 ⟨(y : ZMod q) / (x : ZMod q), ?_⟩ hq
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hx hx)]
    linear_combination -1 * h'
  have hy : (y : ZMod q) = 0 := by
    rw [hx, zero_pow two_ne_zero, zero_add] at h'
    exact pow_eq_zero_iff two_ne_zero |>.1 h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 hx,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 hy⟩

/-- **Theorem (sums of two squares).** A positive integer `n` is a sum of two squares if and only
if every prime `q ≡ 3 (mod 4)` divides `n` to an even power.

In Lean: Mathlib's `Nat.eq_sq_add_sq_iff`, which also holds for `n = 0`. -/
@[book "thm:sqs-two-squares"]
theorem sq_add_sq_iff {n : ℕ} :
    (∃ x y, n = x ^ 2 + y ^ 2) ↔ ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n) :=
  Nat.eq_sq_add_sq_iff

/-! ### Gaussian integers -/

/-- The Gaussian integers `ℤ[i]`, the complex numbers `a + bi` with integers `a` and `b`.

In Lean: Mathlib's `GaussianInt`. -/
@[book "def:sqs-gaussian-integer"]
abbrev GaussianIntBook : Type :=
  GaussianInt

/-- The norm `N(a + bi) = a^2 + b^2`.

In Lean: Mathlib's `Zsqrtd.norm`. -/
@[book "def:sqs-norm"]
abbrev gaussianNormBook (z : GaussianInt) : ℤ :=
  z.norm

/-- The norm of `a + bi` is `a^2 + b^2`. -/
theorem gaussianNorm_eq (z : GaussianInt) : gaussianNormBook z = z.re ^ 2 + z.im ^ 2 := by
  rw [gaussianNormBook, Zsqrtd.norm_def]
  ring

/-- A Gaussian prime is a Gaussian integer that is not `0` and not a unit, and whose divisors are
units and associates of it.

In Lean: Mathlib's `Irreducible`. Since `ℤ[i]` is a Euclidean domain, this is the same as
`Prime`. -/
@[book "def:sqs-gaussian-prime"]
abbrev IsGaussianPrimeBook (z : GaussianInt) : Prop :=
  Irreducible z

/-- **Proposition (division with remainder).** For `α, β ∈ ℤ[i]` with `β ≠ 0` there are `κ` and
`ρ` with `α = κ β + ρ` and `N(ρ) ≤ N(β) / 2`.

In Lean: the bound is `2 N(ρ) ≤ N(β)`. -/
@[book "prop:sqs-gaussian-division"]
theorem gaussian_division (α : GaussianInt) {β : GaussianInt} (hβ : β ≠ 0) :
    ∃ κ ρ : GaussianInt, α = κ * β + ρ ∧ 2 * ρ.norm ≤ β.norm := by
  have hn : 0 < β.norm := GaussianInt.norm_pos.2 hβ
  have bal : ∀ u : ℤ, ∃ m : ℤ, (2 * (u - m * β.norm)) ^ 2 ≤ β.norm ^ 2 := by
    intro u
    refine ⟨(2 * u + β.norm) / (2 * β.norm), ?_⟩
    have h1 := Int.mul_ediv_add_emod (2 * u + β.norm) (2 * β.norm)
    have h2 := Int.emod_nonneg (2 * u + β.norm) (by omega : 2 * β.norm ≠ 0)
    have h3 := Int.emod_lt_of_pos (2 * u + β.norm) (by omega : 0 < 2 * β.norm)
    have h4 : 2 * (u - (2 * u + β.norm) / (2 * β.norm) * β.norm) =
        (2 * u + β.norm) % (2 * β.norm) - β.norm := by linear_combination -h1
    rw [h4]
    nlinarith [mul_nonneg h2 (by linarith : (0 : ℤ) ≤ 2 * β.norm - (2 * u + β.norm) % (2 * β.norm))]
  obtain ⟨m, hm⟩ := bal (α * star β).re
  obtain ⟨k, hk⟩ := bal (α * star β).im
  refine ⟨⟨m, k⟩, α - ⟨m, k⟩ * β, by ring, ?_⟩
  have hb : β * star β = ((β.norm : ℤ) : GaussianInt) := (Zsqrtd.norm_eq_mul_conj β).symm
  have hρ : (α - ⟨m, k⟩ * β) * star β =
      α * star β - ⟨m, k⟩ * ((β.norm : ℤ) : GaussianInt) := by
    rw [← hb]; ring
  have hN := Zsqrtd.norm_mul (α - ⟨m, k⟩ * β) (star β)
  have r1 : ((⟨m, k⟩ : GaussianInt) * ((β.norm : ℤ) : GaussianInt)).re = m * β.norm := by
    simp [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  have i1 : ((⟨m, k⟩ : GaussianInt) * ((β.norm : ℤ) : GaussianInt)).im = k * β.norm := by
    simp [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  rw [Zsqrtd.norm_conj, hρ, Zsqrtd.norm_def (α * star β - _), Zsqrtd.re_sub, Zsqrtd.im_sub, r1,
    i1] at hN
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_lt_mul_of_pos_right hlt hn]

/-- A prime `p` of `ℤ` stays prime in `ℤ[i]` if and only if `p ≡ 3 (mod 4)`. This is one case
of the list of the Gaussian primes in **Theorem (the Gaussian primes)** of the book.

In Lean: Mathlib's `GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime`. -/
theorem gaussian_prime_iff (p : ℕ) [Fact p.Prime] : Prime (p : GaussianInt) ↔ p % 4 = 3 :=
  GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p

/-! ### Sums of four and three squares -/

/-- **Proposition (Euler's four-square identity).** For all numbers `a, b, c, d, w, x, y, z`,
`(a² + b² + c² + d²)(w² + x² + y² + z²) = (aw + bx + cy + dz)² + (ax - bw + cz - dy)²
+ (ay - bz - cw + dx)² + (az + by - cx - dw)²`.

In Lean: the numbers are in a commutative ring `R`. -/
@[book "prop:sqs-euler-identity"]
theorem euler_identity {R : Type*} [CommRing R] (a b c d w x y z : R) :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) =
      (a * w + b * x + c * y + d * z) ^ 2 + (a * x - b * w + c * z - d * y) ^ 2 +
        (a * y - b * z - c * w + d * x) ^ 2 + (a * z + b * y - c * x - d * w) ^ 2 := by
  ring

/-- **Theorem (Lagrange's four-square theorem).** Every nonnegative integer is a sum of four
squares.

In Lean: Mathlib's `Nat.sum_four_squares`. -/
@[book "thm:sqs-four-squares"]
theorem four_squares (n : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n :=
  Nat.sum_four_squares n

/-- The square of an odd number is `1` modulo `8`, and the square of an even number is `0` or
`4` modulo `8`. -/
theorem sq_mod_eight (x : ℕ) :
    (x % 2 = 1 ∧ x ^ 2 % 8 = 1) ∨ (x % 2 = 0 ∧ (x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4)) := by
  obtain ⟨r, hr, hx⟩ : ∃ r < 8, x % 8 = r := ⟨_, Nat.mod_lt _ (by norm_num), rfl⟩
  have h2 : x % 2 = r % 2 := by omega
  rw [Nat.pow_mod, hx, h2]
  interval_cases r <;> decide

/-- **Proposition.** If `n = 4^a (8b + 7)`, then `n` is not a sum of three squares. -/
@[book "prop:sqs-three-squares-obstruction"]
theorem not_sum_three_squares (a b : ℕ) :
    ¬ ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 4 ^ a * (8 * b + 7) := by
  induction a with
  | zero =>
    rintro ⟨x, y, z, h⟩
    rw [pow_zero, one_mul] at h
    have hx := sq_mod_eight x
    have hy := sq_mod_eight y
    have hz := sq_mod_eight z
    omega
  | succ a ih =>
    rintro ⟨x, y, z, h⟩
    have h' : x ^ 2 + y ^ 2 + z ^ 2 = 4 * (4 ^ a * (8 * b + 7)) := by rw [h]; ring
    have hx := sq_mod_eight x
    have hy := sq_mod_eight y
    have hz := sq_mod_eight z
    obtain ⟨x', rfl⟩ : 2 ∣ x := by omega
    obtain ⟨y', rfl⟩ : 2 ∣ y := by omega
    obtain ⟨z', rfl⟩ : 2 ∣ z := by omega
    refine ih ⟨x', y', z', Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) ?_⟩
    rw [← h']
    ring

end Math3.T1
