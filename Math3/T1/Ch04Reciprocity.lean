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
`thm:rcp-gauss-sum-square`, `prop:rcp-frobenius-sum`, `lem:rcp-constant`, the parts of
`prop:rcp-jacobi-rules` other than the product rule, and the parts 2 and 3 of
`prop:rcp-primes-n2-plus-1`.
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

/-- The Jacobi symbol is multiplicative in `a`: `(ab/n) = (a/n)(b/n)`. -/
@[book "prop:rcp-jacobi-rules"]
theorem jacobi_mul_left (a b : ℤ) (n : ℕ) : jacobiSym (a * b) n = jacobiSym a n * jacobiSym b n :=
  jacobiSym.mul_left a b n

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
