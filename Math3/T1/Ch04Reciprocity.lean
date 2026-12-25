/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Math3.T1.Ch03QuadraticResidues

/-!
# T1 Chapter 4: Quadratic Reciprocity

The statements of Chapter 4 of T1 Elementary Number Theory. The Legendre symbol `(a/p)` is
Mathlib's `legendreSym p a` and the Jacobi symbol `(a/n)` is `jacobiSym a n`. For an odd number
`p` the number `(p - 1)/2` is `p / 2`.

These statements are not stated here: `prop:rcp-three-five`, `prop:rcp-shift`,
`thm:rcp-gauss-sum-square`, `prop:rcp-frobenius-sum`, `lem:rcp-constant` and the parts 2
and 3 of `prop:rcp-primes-n2-plus-1`.
-/

namespace Math3.T1

open Finset

/-! ### Quadratic reciprocity and the lemma of Eisenstein -/

/-- Quadratic reciprocity: for distinct odd primes `p` and `q`,
`(p/q)(q/p) = (-1)^((p-1)/2 · (q-1)/2)`. -/
@[book "thm:rcp-reciprocity"]
theorem quadratic_reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q ≠ 2)
    (hpq : p ≠ q) : legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2)) :=
  legendreSym.quadratic_reciprocity hp hq hpq

/-- Eisenstein's lemma: for odd `a` with `p ∤ a`, `(a/p) = (-1)^T` with
`T = ∑_{k=1}^{h} ⌊ka/p⌋`. -/
@[book "thm:rcp-eisenstein"]
theorem eisenstein_lemma {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ℕ} (ha1 : a % 2 = 1)
    (ha0 : (a : ZMod p) ≠ 0) :
    legendreSym p a = (-1) ^ ∑ x ∈ Ico 1 (p / 2).succ, x * a / p :=
  ZMod.eisenstein_lemma hp ha1 ha0

/-- Two counts fill a rectangle: `∑_{x=1}^{h} ⌊qx/p⌋ + ∑_{y=1}^{k} ⌊py/q⌋ = hk`. -/
@[book "prop:rcp-lattice-count"]
theorem lattice_count (p q : ℕ) [Fact p.Prime] (hq : (q : ZMod p) ≠ 0) :
    ∑ a ∈ Ico 1 (p / 2).succ, a * q / p + ∑ a ∈ Ico 1 (q / 2).succ, a * p / q =
      p / 2 * (q / 2) :=
  ZMod.sum_mul_div_add_sum_mul_div_eq_mul p q hq

/-! ### Gauss sums and the Jacobi symbol -/

/-- The Gauss sum modulo `p`, `g = ∑_{a=1}^{p-1} (a/p) ζ^a` with `ζ = e^{2πi/p}`. -/
@[book "def:rcp-gauss-sum"]
noncomputable def gaussSumBook (p : ℕ) [Fact p.Prime] : ℂ :=
  ∑ a ∈ Ico 1 p, (legendreSym p a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * a / p)

/-- The Jacobi symbol `(a/n)` for odd `n > 0`, the product of the Legendre symbols `(a/p_i)` over
the prime factors of `n`.

In Lean: Mathlib's `jacobiSym a n`. -/
@[book "def:rcp-jacobi"]
abbrev jacobiBook (a : ℤ) (n : ℕ) : ℤ :=
  jacobiSym a n

/-- Rules for the Jacobi symbol. Let `m` and `n` be odd positive integers, and `a`, `b`
integers.

1. `(a/n)` depends only on `a` modulo `n`. It is `0` when `gcd(a, n) > 1`, and `±1` otherwise.
2. `(ab/n) = (a/n)(b/n)` and `(a/mn) = (a/m)(a/n)`.
3. `(-1/n) = (-1)^((n-1)/2)` and `(2/n) = (-1)^((n^2-1)/8)`. -/
@[book "prop:rcp-jacobi-rules"]
theorem jacobi_rules {m n : ℕ} (hm : Odd m) (hn : Odd n) (a b : ℤ) :
    (jacobiSym a n = jacobiSym (a % n) n ∧ (a.gcd n ≠ 1 → jacobiSym a n = 0) ∧
        (a.gcd n = 1 → jacobiSym a n = 1 ∨ jacobiSym a n = -1)) ∧
      (jacobiSym (a * b) n = jacobiSym a n * jacobiSym b n ∧
        jacobiSym a (m * n) = jacobiSym a m * jacobiSym a n) ∧
      jacobiSym (-1) n = (-1) ^ ((n - 1) / 2) ∧ jacobiSym 2 n = (-1) ^ ((n ^ 2 - 1) / 8) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have : NeZero m := ⟨hm.pos.ne'⟩
  have hn2 : n % 2 = 1 := Nat.odd_iff.1 hn
  refine ⟨⟨jacobiSym.mod_left a n, fun h => jacobiSym.eq_zero_iff_not_coprime.2 h,
    fun h => jacobiSym.eq_one_or_neg_one h⟩,
    ⟨jacobiSym.mul_left a b n, jacobiSym.mul_right a m n⟩, ?_, ?_⟩
  · rw [jacobiSym.at_neg_one hn, ZMod.χ₄_eq_neg_one_pow hn2, show (n - 1) / 2 = n / 2 by omega]
  · rw [jacobiSym.at_two hn, ZMod.χ₈_nat_eq_if_mod_eight]
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 8 ∧ n = 8 * k + r :=
      ⟨n / 8, n % 8, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 8).symm⟩
    rw [show (8 * k + r) % 2 = r % 2 by omega, show (8 * k + r) % 8 = r by omega]
    interval_cases r
    all_goals try omega
    · rw [Nat.sub_eq_of_eq_add (show (8 * k + 1) ^ 2 = 8 * (2 * (4 * k ^ 2 + k)) + 1 by ring),
        Nat.mul_div_cancel_left _ (by norm_num), pow_mul]
      norm_num
    · rw [Nat.sub_eq_of_eq_add
        (show (8 * k + 3) ^ 2 = 8 * (2 * (4 * k ^ 2 + 3 * k) + 1) + 1 by ring),
        Nat.mul_div_cancel_left _ (by norm_num), pow_succ, pow_mul]
      norm_num
    · rw [Nat.sub_eq_of_eq_add
        (show (8 * k + 5) ^ 2 = 8 * (2 * (4 * k ^ 2 + 5 * k + 1) + 1) + 1 by ring),
        Nat.mul_div_cancel_left _ (by norm_num), pow_succ, pow_mul]
      norm_num
    · rw [Nat.sub_eq_of_eq_add
        (show (8 * k + 7) ^ 2 = 8 * (2 * (4 * k ^ 2 + 7 * k + 3)) + 1 by ring),
        Nat.mul_div_cancel_left _ (by norm_num), pow_mul]
      norm_num

/-- Reciprocity for the Jacobi symbol: for odd `m, n > 0`,
`(m/n) = (-1)^((m-1)/2 · (n-1)/2) (n/m)`. -/
@[book "thm:rcp-jacobi-reciprocity"]
theorem jacobi_reciprocity {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    jacobiSym m n = (-1) ^ (m / 2 * (n / 2)) * jacobiSym n m :=
  jacobiSym.quadratic_reciprocity hm hn

/-- An odd prime `p` divides `n² + 1` for some `n` exactly when `p ≡ 1 (mod 4)`.

In Lean: the statement is the part on `n² + 1`, with the condition `p mod 4 ≠ 3`.

Partial: The parts on `n² - 2` and on `n² + n + 1` are left out. -/
theorem dvd_sq_add_one_iff {p : ℕ} [Fact p.Prime] :
    (∃ n : ℤ, (p : ℤ) ∣ n ^ 2 + 1) ↔ p % 4 ≠ 3 := by
  rw [← ZMod.exists_sq_eq_neg_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hn
    rw [Int.cast_add, Int.cast_pow, Int.cast_one] at h
    exact ⟨n, by linear_combination -h⟩
  · rintro ⟨y, hy⟩
    refine ⟨y.val, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ?_⟩
    rw [Int.cast_add, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one]
    linear_combination -hy

end Math3.T1
