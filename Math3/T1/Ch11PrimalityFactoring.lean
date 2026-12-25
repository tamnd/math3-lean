/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.CarmichaelNumber
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LucasPrimality
import Math3.T1.Ch10ChebyshevBertrand

/-!
# T1 Chapter 11: Primality and Factoring

The statements of Chapter 11 of T1 Elementary Number Theory. A pseudoprime to the base `a` is
Mathlib's `Nat.FermatPsp n a`, a Carmichael number is `Nat.IsCarmichael n`, the Fermat number
`F_n` is `Nat.fermatNumber n`, the Mersenne number `M_p` is `mersenne p`, and the sequence
`s_k` of Lucas and Lehmer is `LucasLehmer.s k`. The number `lcm(1, 2, …, B)` is Mathlib's
`Nat.lcmUpto B`.

These statements are not stated here: `prop:prt-power-cost`, `prop:prt-solovay`,
`lem:prt-half`, the theorem of Rabin and Monier `thm:prt-miller-rabin`, Pocklington's test
`thm:prt-pocklington`, `prop:prt-fermat-factor`, `prop:prt-rho-birthday` and `prop:prt-rsa-crt`.
-/

namespace Math3.T1

/-! ### Pseudoprimes and Carmichael numbers -/

/-- A composite number `n` is a pseudoprime to the base `a` if `a^{n-1} ≡ 1 (mod n)`.

In Lean: Mathlib's `Nat.FermatPsp n a`. -/
@[book "def:prt-pseudoprime"]
abbrev IsPseudoprimeBook (n a : ℕ) : Prop :=
  n.FermatPsp a

/-- A Carmichael number is a composite `n` with `a^{n-1} ≡ 1 (mod n)` for each `a` coprime to `n`.

In Lean: Mathlib's `Nat.IsCarmichael`. -/
@[book "def:prt-carmichael"]
abbrev IsCarmichaelBook (n : ℕ) : Prop :=
  n.IsCarmichael

/-- **Theorem (Korselt's criterion).** A composite `n` is a Carmichael number if and only if `n` is
squarefree and `p - 1 ∣ n - 1` for each prime `p ∣ n`.

In Lean: Mathlib's `Nat.isCarmichael_iff_korselt`. -/
@[book "thm:prt-korselt"]
theorem korselt {n : ℕ} :
    IsCarmichaelBook n ↔
      2 < n ∧ ¬n.Prime ∧ Squarefree n ∧ ∀ p, p.Prime → p ∣ n → p - 1 ∣ n - 1 :=
  Nat.isCarmichael_iff_korselt

/-- Let `n` be odd and composite, with `n - 1 = 2^s d` and `d` odd, and let `1 ≤ a ≤ n - 1`.
Then `n` is a strong pseudoprime to the base `a` if `a^d ≡ 1 (mod n)` or
`a^{2^r d} ≡ -1 (mod n)` for some `r < s`. -/
@[book "def:prt-strong-pseudoprime"]
def IsStrongPseudoprimeBook (n a : ℕ) : Prop :=
  Odd n ∧ 1 < n ∧ ¬n.Prime ∧ 1 ≤ a ∧ a ≤ n - 1 ∧
    ∃ s d, n - 1 = 2 ^ s * d ∧ Odd d ∧
      ((a : ZMod n) ^ d = 1 ∨ ∃ r < s, (a : ZMod n) ^ (2 ^ r * d) = -1)

/-! ### Tests for primality -/

/-- **Theorem (Lucas's test).** If `a^{n-1} ≡ 1 (mod n)` and `a^{(n-1)/q} ≢ 1 (mod n)` for each
prime `q ∣ n - 1`, then `n` is prime.

In Lean: Mathlib's `lucas_primality`. -/
@[book "thm:prt-lucas"]
theorem lucas_test (n : ℕ) (a : ZMod n) (ha : a ^ (n - 1) = 1)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n - 1 → a ^ ((n - 1) / q) ≠ 1) : n.Prime :=
  lucas_primality n a ha hq

/-- **Proposition (Pépin's test).** Let `n ≥ 1`. Then the Fermat number `F_n` is prime if and
only if `3^{(F_n - 1)/2} ≡ -1 (mod F_n)`.

In Lean: one direction is Mathlib's `Nat.pepin_primality'`. The other one uses Euler's
criterion and quadratic reciprocity: `F_n ≡ 1 (mod 4)` and `F_n ≡ 2 (mod 3)`, so
`(3/F_n) = (F_n/3) = (2/3) = -1`. -/
@[book "prop:prt-pepin"]
theorem pepin {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fermatNumber n).Prime ↔
      3 ^ ((Nat.fermatNumber n - 1) / 2) = (-1 : ZMod (Nat.fermatNumber n)) := by
  refine ⟨fun hp => ?_, Nat.pepin_primality' n⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hF : Nat.fermatNumber (k + 1) = 4 ^ 2 ^ k + 1 := by
    rw [Nat.fermatNumber, pow_succ', pow_mul]; norm_num
  have h4 : Nat.fermatNumber (k + 1) % 4 = 1 := by
    rw [hF, Nat.add_mod, Nat.pow_mod]; norm_num
  have h3 : Nat.fermatNumber (k + 1) % 3 = 2 := by
    rw [hF, Nat.add_mod, Nat.pow_mod]; norm_num
  generalize Nat.fermatNumber (k + 1) = F at *
  have := Fact.mk hp
  have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := F) (q := 3) h4 (by decide)
  push_cast at hrec
  have h32 : legendreSym 3 (2 : ℤ) = -1 := by decide
  have hleg : legendreSym F 3 = -1 := by
    have hF3 : (F : ℤ) % ((3 : ℕ) : ℤ) = 2 := by push_cast; omega
    rw [← hrec, legendreSym.mod 3 (F : ℤ), hF3, h32]
  have hE := legendreSym.eq_pow F 3
  rw [hleg] at hE
  rw [show (F - 1) / 2 = F / 2 by omega]
  simpa using hE.symm

/-- **Theorem (the Lucas-Lehmer test).** Let `p` be an odd prime, `s_0 = 4` and
`s_{k+1} = s_k^2 - 2`. Then `M_p` is prime if and only if `M_p ∣ s_{p-2}`.

In Lean: Mathlib's `lucas_lehmer_sufficiency` and `lucas_lehmer_necessity`. -/
@[book "thm:prt-lucas-lehmer"]
theorem lucas_lehmer {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (mersenne p).Prime ↔ (mersenne p : ℤ) ∣ LucasLehmer.s (p - 2) := by
  have h3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have key : LucasLehmer.LucasLehmerTest p ↔ (mersenne p : ℤ) ∣ LucasLehmer.s (p - 2) := by
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
    rw [LucasLehmer.LucasLehmerTest, LucasLehmer.lucasLehmerResidue, Nat.add_sub_cancel,
      LucasLehmer.sZMod_eq_s, ZMod.intCast_zmod_eq_zero_iff_dvd, mersenne]
  exact ⟨fun h => key.1 (lucas_lehmer_necessity p h3 h),
    fun h => lucas_lehmer_sufficiency p (by omega) (key.2 h)⟩

/-! ### Factoring -/

/-- **Proposition (Pollard's `p - 1` method).** Let `L = lcm(1, 2, …, B)`, and let `p` be a prime
factor of `n` such that each prime power that divides `p - 1` is at most `B`. If `p ∤ a`, then
`p ∣ gcd(a^L - 1, n)`. -/
@[book "prop:prt-pollard-p-1"]
theorem pollard_p_sub_one {p n a B : ℕ} (hp : p.Prime) (hpn : p ∣ n) (ha : ¬p ∣ a)
    (hB : ∀ q k, q.Prime → q ^ k ∣ p - 1 → q ^ k ≤ B) :
    p ∣ Nat.gcd (a ^ Nat.lcmUpto B - 1) n := by
  have := Fact.mk hp
  have hL : p - 1 ∣ Nat.lcmUpto B := by
    have hp1 : p - 1 ≠ 0 := by
      have := hp.two_le
      omega
    rw [← Nat.factorization_prime_le_iff_dvd hp1 (Nat.lcmUpto_ne_zero B)]
    intro q hq
    have h1 : q ^ (p - 1).factorization q ∣ Nat.lcmUpto B :=
      Finset.dvd_lcm (f := id) (Finset.mem_Icc.2
        ⟨Nat.one_le_pow _ _ hq.pos, hB q _ hq (Nat.ordProj_dvd _ _)⟩)
    exact (hq.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero B)).1 h1
  have hapos : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; exact ha (dvd_zero p))
  have hfer : (a : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (by rwa [Ne, ZMod.natCast_eq_zero_iff])
  obtain ⟨m, hm⟩ := hL
  have hpow : (a : ZMod p) ^ Nat.lcmUpto B = 1 := by
    rw [hm, pow_mul, hfer, one_pow]
  have hdvd : p ∣ a ^ Nat.lcmUpto B - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hapos), Nat.cast_pow, hpow,
      Nat.cast_one, sub_self]
  exact Nat.dvd_gcd hdvd hpn

end Math3.T1
