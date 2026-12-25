/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.Multiplicity
import Math3.T1.Ch11PrimalityFactoring

/-!
# T1 Chapter 12: Olympiad Methods

The statements of Chapter 12 of T1 Elementary Number Theory. A congruence modulo `p` is an
equation in `ZMod p`. The valuation `v_p` of the lifting the exponent lemma is Mathlib's
`emultiplicity`, which is `⊤` at `0`.

These statements are not stated here: the problem `prop:oly-imo1988`, the Markov tree
`thm:oly-markov-tree`, Zsigmondy's theorem `thm:oly-zsigmondy` and `prop:oly-zsigmondy-weak`.
-/

namespace Math3.T1

/-! ### Orders and exponents -/

/-- **Proposition (common exponents).** Let `p` be a prime and `a` an integer.

1. If `p ∣ a^m - 1` and `p ∣ a^n - 1`, then `p ∣ a^{gcd(m, n)} - 1`.
2. If `p ∣ a^n - 1` and no prime factor of `n` is smaller than `p`, then `p ∣ a - 1`.

In Lean: `a` is a class in `ZMod p`, so `p ∣ a^n - 1` is `a^n = 1`, and part 2 asks `n ≥ 1`.
Part 1 is Mathlib's `pow_gcd_eq_one`. -/
@[book "prop:oly-order-divides"]
theorem pow_gcd_eq_one_book {p m n : ℕ} [Fact p.Prime] {a : ZMod p} :
    (a ^ m = 1 → a ^ n = 1 → a ^ Nat.gcd m n = 1) ∧
      (0 < n → a ^ n = 1 → (∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) → a = 1) := by
  refine ⟨fun hm hn => pow_gcd_eq_one.2 ⟨hm, hn⟩, fun hn0 hn hq => ?_⟩
  have hp2 := (Fact.out : p.Prime).two_le
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hn
    exact zero_ne_one hn
  have hg : Nat.gcd n (p - 1) = 1 := by
    refine Nat.coprime_of_dvd fun k hk hkn hkp => ?_
    have h1 := hq k hk hkn
    have hk2 : k ≤ p - 1 := Nat.le_of_dvd (by omega) hkp
    omega
  have h1 := pow_gcd_eq_one.2 ⟨hn, ZMod.pow_card_sub_one_eq_one ha⟩
  rwa [hg, pow_one] at h1

/-- **Proposition.** If `n ≥ 1` and `n ∣ 2^n - 1`, then `n = 1`. -/
@[book "prop:oly-n-divides-2n"]
theorem eq_one_of_dvd_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) (h : n ∣ 2 ^ n - 1) : n = 1 := by
  by_contra hne
  have hp : n.minFac.Prime := Nat.minFac_prime hne
  have := Fact.mk hp
  have h2 : (2 : ZMod n.minFac) ^ n = 1 := by
    have h0 : ((2 ^ n - 1 : ℕ) : ZMod n.minFac) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 ((Nat.minFac_dvd n).trans h)
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      sub_eq_zero] at h0
    exact h0
  have h2ne : (2 : ZMod n.minFac) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at h2
    exact zero_ne_one h2
  have hg : Nat.gcd n (n.minFac - 1) = 1 := by
    refine Nat.coprime_of_dvd fun k hk hkn hkp => ?_
    have h1 : n.minFac ≤ k := Nat.minFac_le_of_dvd hk.two_le hkn
    have hk2 : k ≤ n.minFac - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hkp
    exact absurd (h1.trans hk2) (Nat.not_le.2 (Nat.sub_one_lt hp.ne_zero))
  have h1 := pow_gcd_eq_one.2 ⟨h2, ZMod.pow_card_sub_one_eq_one h2ne⟩
  rw [hg, pow_one] at h1
  have h' : (2 : ZMod n.minFac) - 1 = 0 := by rw [h1, sub_self]
  norm_num at h'

/-! ### Lifting the exponent -/

/-- **Theorem (the lifting the exponent lemma).** Let `p` be an odd prime, and let `p ∣ a - b`
and `p ∤ a`. Then `v_p(a^n - b^n) = v_p(a - b) + v_p(n)`.

In Lean: Mathlib's `Int.emultiplicity_pow_sub_pow`. -/
@[book "thm:oly-lte"]
theorem lte {p : ℕ} (hp : p.Prime) (hodd : Odd p) {a b : ℤ} (hab : (p : ℤ) ∣ a - b)
    (ha : ¬(p : ℤ) ∣ a) (n : ℕ) :
    emultiplicity (p : ℤ) (a ^ n - b ^ n) = emultiplicity (p : ℤ) (a - b) + emultiplicity p n :=
  Int.emultiplicity_pow_sub_pow hp hodd hab ha n

/-- **Theorem (the lemma for `p = 2`, odd `n`).** If `a` and `b` are odd and `n` is odd, then
`v_2(a^n - b^n) = v_2(a - b)`.

In Lean: Mathlib's `emultiplicity_pow_sub_pow_of_prime`. -/
@[book "thm:oly-lte-two"]
theorem lte_two_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) {n : ℕ} (hn : Odd n) :
    emultiplicity 2 (a ^ n - b ^ n) = emultiplicity 2 (a - b) :=
  emultiplicity_pow_sub_pow_of_prime Int.prime_two (ha.sub_odd hb).two_dvd
    (fun h => Int.not_even_iff_odd.2 ha (even_iff_two_dvd.2 h))
    (by exact_mod_cast hn.not_two_dvd_nat)

/-- **Theorem (the lemma for `p = 2`, even `n`).** If `a` and `b` are odd and `n` is even, then
`v_2(a^n - b^n) = v_2(a - b) + v_2(a + b) + v_2(n) - 1`.

In Lean: Mathlib's `Int.two_pow_sub_pow`, with the `1` on the other side. -/
@[book "thm:oly-lte-two"]
theorem lte_two_even {a b : ℤ} (ha : Odd a) (hb : Odd b) {n : ℕ} (hn : Even n) :
    emultiplicity 2 (a ^ n - b ^ n) + 1 =
      emultiplicity 2 (a + b) + emultiplicity 2 (a - b) + emultiplicity (2 : ℤ) n :=
  Int.two_pow_sub_pow (ha.sub_odd hb).two_dvd
    (fun h => Int.not_even_iff_odd.2 ha (even_iff_two_dvd.2 h)) hn

/-! ### Vieta jumping -/

/-- The Vieta jump for `F(x, y) = x^2 - B(y) x + C(y)`: it takes the solution `(x, y)` to the
solution `(B(y) - x, y)`, with the other root of `F(·, y)`. -/
@[book "def:oly-vieta-jump"]
def vietaJumpBook (B : ℤ → ℤ) (s : ℤ × ℤ) : ℤ × ℤ :=
  (B s.2 - s.1, s.2)

/-- The Vieta jump gives again a solution, and the two roots have the product `C(y)`. -/
theorem vietaJump_spec {B C : ℤ → ℤ} {s : ℤ × ℤ}
    (h : s.1 ^ 2 - B s.2 * s.1 + C s.2 = 0) :
    (vietaJumpBook B s).1 ^ 2 - B (vietaJumpBook B s).2 * (vietaJumpBook B s).1 +
        C (vietaJumpBook B s).2 = 0 ∧
      s.1 * (vietaJumpBook B s).1 = C s.2 := by
  constructor
  · change (B s.2 - s.1) ^ 2 - B s.2 * (B s.2 - s.1) + C s.2 = 0
    linear_combination h
  · change s.1 * (B s.2 - s.1) = C s.2
    linear_combination -h

/-! ### Primitive prime divisors and cubes -/

/-- A prime `p` is a primitive prime divisor of `a^n - b^n` if `p ∣ a^n - b^n` and
`p ∤ a^k - b^k` for `1 ≤ k < n`. -/
@[book "def:oly-primitive-divisor"]
def IsPrimitiveDivisorBook (a b n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ a ^ n - b ^ n ∧ ∀ k, 1 ≤ k → k < n → ¬p ∣ a ^ k - b ^ k

/-- **Proposition (cubes modulo 7 and 9).** Each cube is `0`, `1` or `-1` modulo `7`, and also
modulo `9`. -/
@[book "prop:oly-cubes-mod-9"]
theorem cubes_mod (x : ℤ) :
    ((x : ZMod 7) ^ 3 = 0 ∨ (x : ZMod 7) ^ 3 = 1 ∨ (x : ZMod 7) ^ 3 = -1) ∧
      ((x : ZMod 9) ^ 3 = 0 ∨ (x : ZMod 9) ^ 3 = 1 ∨ (x : ZMod 9) ^ 3 = -1) := by
  have h7 : ∀ y : ZMod 7, y ^ 3 = 0 ∨ y ^ 3 = 1 ∨ y ^ 3 = -1 := by decide
  have h9 : ∀ y : ZMod 9, y ^ 3 = 0 ∨ y ^ 3 = 1 ∨ y ^ 3 = -1 := by decide
  exact ⟨h7 _, h9 _⟩

end Math3.T1
