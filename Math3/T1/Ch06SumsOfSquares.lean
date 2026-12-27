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
`prop:sqs-zagier-involution`, the formula for `r₂(n)` in `prop:sqs-r2`, and the theorem of
Legendre and Gauss `prop:sqs-three-squares`.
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

/-- A Gaussian integer whose norm is a prime of `ℤ` is a Gaussian prime. -/
theorem gaussian_prime_of_norm_prime {z : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hz : z.norm = p) : Prime z := by
  have hn : z.norm.natAbs = p := by rw [hz]; rfl
  refine irreducible_iff_prime.1 (irreducible_iff.mpr ⟨fun hu => ?_, fun a b hab => ?_⟩)
  · rw [← Zsqrtd.norm_eq_one_iff, hn] at hu
    exact hp.one_lt.ne' hu
  · have h := congrArg (fun w : GaussianInt => w.norm.natAbs) hab
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul, hn] at h
    rcases Nat.prime_mul_iff.mp (h ▸ hp) with ⟨_, hb⟩ | ⟨_, ha⟩
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)

/-- A Gaussian prime divides a prime of `ℤ`. -/
theorem gaussian_prime_dvd_nat_prime {z : GaussianInt} (hz : Prime z) :
    ∃ p : ℕ, p.Prime ∧ z ∣ (p : GaussianInt) := by
  have key : ∀ m : ℕ, m ≠ 0 → z ∣ (m : GaussianInt) → ∃ p : ℕ, p.Prime ∧ z ∣ (p : GaussianInt) := by
    intro m
    induction m using Nat.recOnMul with
    | zero => intro h; exact absurd rfl h
    | one => intro _ h; exact absurd (isUnit_of_dvd_one (by simpa using h)) hz.not_isUnit
    | prime p hp => intro _ h; exact ⟨p, hp, h⟩
    | mul a b ha hb =>
      intro h0 h
      rw [Nat.cast_mul] at h
      rcases hz.dvd_or_dvd h with h' | h'
      · exact ha (left_ne_zero_of_mul h0) h'
      · exact hb (right_ne_zero_of_mul h0) h'
  refine key z.norm.natAbs ?_ ?_
  · rw [Int.natAbs_ne_zero, Ne, GaussianInt.norm_eq_zero]
    exact hz.ne_zero
  · have h1 : ((z.norm.natAbs : ℤ) : GaussianInt) = z * star z := by
      rw [GaussianInt.abs_natCast_norm, Zsqrtd.norm_eq_mul_conj]
    rw [← Int.cast_natCast, h1]
    exact dvd_mul_right z _

/-- The Gaussian integers of norm `2` are the associates of `1 + i`. -/
theorem associated_one_add_i_of_norm_two {z : GaussianInt} (hz : z.norm = 2) :
    Associated z ⟨1, 1⟩ := by
  obtain ⟨r, i⟩ := z
  rw [Zsqrtd.norm_def] at hz
  simp only at hz
  have hr1 : r ≤ 1 := by
    by_contra h; have : 2 ≤ r := by omega
    nlinarith [mul_self_nonneg i]
  have hr0 : -1 ≤ r := by
    by_contra h; have : r ≤ -2 := by omega
    nlinarith [mul_self_nonneg i]
  have hi1 : i ≤ 1 := by
    by_contra h; have : 2 ≤ i := by omega
    nlinarith [mul_self_nonneg r]
  have hi0 : -1 ≤ i := by
    by_contra h; have : i ≤ -2 := by omega
    nlinarith [mul_self_nonneg r]
  interval_cases r <;> interval_cases i <;> norm_num at hz
  · exact associated_of_dvd_dvd ⟨⟨-1, 0⟩, by decide⟩ ⟨⟨-1, 0⟩, by decide⟩
  · exact associated_of_dvd_dvd ⟨⟨0, -1⟩, by decide⟩ ⟨⟨0, 1⟩, by decide⟩
  · exact associated_of_dvd_dvd ⟨⟨0, 1⟩, by decide⟩ ⟨⟨0, -1⟩, by decide⟩
  · exact Associated.refl _

/-- **Theorem (the Gaussian primes).** Up to units, the Gaussian primes are `1 + i`, of norm `2`;
the primes `q ≡ 3 (mod 4)` of `ℤ`, of norm `q^2`; and `a + bi` and `a - bi` for each prime
`p = a^2 + b^2 ≡ 1 (mod 4)`, of norm `p`. These two are not associates.

In Lean: `1 + i` is `⟨1, 1⟩`, and the Gaussian integers `a ± bi` with `a^2 + b^2 = p` are those
of norm `p`. -/
@[book "thm:sqs-gaussian-primes"]
theorem gaussian_primes (z : GaussianInt) :
    ((Prime z ↔ Associated z ⟨1, 1⟩ ∨ (∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ Associated z q) ∨
      ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ z.norm = p) ∧
    (⟨1, 1⟩ : GaussianInt).norm = 2 ∧ ∀ q : ℕ, (q : GaussianInt).norm = q ^ 2) ∧
    ∀ p : ℕ, p.Prime → p % 4 = 1 → z.norm = p → ¬ Associated z (star z) := by
  have hn11 : (⟨1, 1⟩ : GaussianInt).norm = 2 := by decide
  refine ⟨⟨⟨fun hz => ?_, fun h => ?_⟩, hn11, fun q => ?_⟩, ?_⟩
  · obtain ⟨p, hp, hzp⟩ := gaussian_prime_dvd_nat_prime hz
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨w, hw⟩ := hzp
    have hN := congrArg (fun v : GaussianInt => v.norm.natAbs) hw
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul, Zsqrtd.norm_natCast, Int.natAbs_natCast] at hN
    have hdvd : z.norm.natAbs ∣ p ^ 2 := ⟨w.norm.natAbs, by rw [sq, hN]⟩
    obtain ⟨k, hk, hzk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hzn : (z.norm.natAbs : ℤ) = z.norm := GaussianInt.abs_natCast_norm z
    interval_cases k
    · rw [pow_zero, Zsqrtd.norm_eq_one_iff] at hzk
      exact absurd hzk hz.not_isUnit
    · rw [pow_one] at hzk
      have hzp' : z.norm = p := by rw [← hzn, hzk]
      by_cases h2 : p = 2
      · exact Or.inl (associated_one_add_i_of_norm_two (by rw [hzp', h2]; norm_num))
      · refine Or.inr (Or.inr ⟨p, hp, (sq_add_sq_iff_mod_four h2).mp ?_, hzp'⟩)
        refine ⟨z.re.natAbs, z.im.natAbs, ?_⟩
        rw [← hzk, GaussianInt.natAbs_norm_eq, sq, sq]
    · have hw1 : w.norm.natAbs = 1 := by
        rw [hzk, sq] at hN
        have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
        exact Nat.eq_of_mul_eq_mul_left hpp (hN.symm.trans (mul_one _).symm)
      have hwu := Zsqrtd.norm_eq_one_iff.mp hw1
      have hass : Associated z (p : GaussianInt) := ⟨hwu.unit, by rw [hw]; rfl⟩
      refine Or.inr (Or.inl ⟨p, hp, ?_, hass⟩)
      exact GaussianInt.mod_four_eq_three_of_nat_prime_of_prime p (hass.prime_iff.mp hz)
  · rcases h with h | ⟨q, hq, hq3, h⟩ | ⟨p, hp, -, h⟩
    · exact h.prime_iff.mpr (gaussian_prime_of_norm_prime Nat.prime_two (by rw [hn11]; norm_num))
    · have : Fact q.Prime := ⟨hq⟩
      exact h.prime_iff.mpr (GaussianInt.prime_of_nat_prime_of_mod_four_eq_three q hq3)
    · exact gaussian_prime_of_norm_prime hp h
  · rw [Zsqrtd.norm_natCast, sq]
  · intro p hp hp1 hz ⟨u, hu⟩
    have hsq : ∀ c : ℤ, (p : ℤ) ≠ c * c := by
      intro c h
      have h' : p = c.natAbs * c.natAbs := by
        have := congrArg Int.natAbs h
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      rcases Nat.prime_mul_iff.mp (h' ▸ hp) with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
        (rw [h1] at h'; exact hp.one_lt.ne' (by omega))
    have heven : ∀ c : ℤ, (p : ℤ) ≠ 2 * (c * c) := by
      intro c h
      have : (2 : ℤ) ∣ p := ⟨c * c, h⟩
      omega
    have hun : (u : GaussianInt).norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr u.isUnit
    generalize (u : GaussianInt) = w at hu hun
    obtain ⟨a, b⟩ := z
    obtain ⟨ur, ui⟩ := w
    have h1 := congrArg Zsqrtd.re hu
    have h2 := congrArg Zsqrtd.im hu
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star] at h1 h2
    rw [Zsqrtd.norm_def] at hz hun
    simp only at hz hun h1 h2
    have hr1 : ur ≤ 1 := by
      by_contra h; have : 2 ≤ ur := by omega
      nlinarith [mul_self_nonneg ui]
    have hr0 : -1 ≤ ur := by
      by_contra h; have : ur ≤ -2 := by omega
      nlinarith [mul_self_nonneg ui]
    have hi1 : ui ≤ 1 := by
      by_contra h; have : 2 ≤ ui := by omega
      nlinarith [mul_self_nonneg ur]
    have hi0 : -1 ≤ ui := by
      by_contra h; have : ui ≤ -2 := by omega
      nlinarith [mul_self_nonneg ur]
    interval_cases ur <;> interval_cases ui
    all_goals first
      | (exfalso; linarith)
      | (have hb : b = 0 := by linarith
         rw [hb] at hz; exact hsq a (by linarith))
      | (have ha : a = 0 := by linarith
         rw [ha] at hz; exact hsq b (by linarith))
      | (have hab : a = -b := by linarith
         rw [hab] at hz; exact heven b (by linarith))
      | (have hab : a = b := by linarith
         rw [hab] at hz; exact heven b (by linarith))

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
