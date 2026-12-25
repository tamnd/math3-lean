/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Math3.T1.Ch09Diophantine

/-!
# T1 Chapter 10: Chebyshev and Bertrand

The statements of Chapter 10 of T1 Elementary Number Theory. The prime-counting function is
Mathlib's `Nat.primeCounting`, the functions `θ` and `ψ` of Chebyshev are `Chebyshev.theta` and
`Chebyshev.psi`, the `p`-adic valuation of a natural number is Mathlib's `multiplicity p n`, and
the primorial `n#` is Mathlib's `primorial n`. Mathlib gives the number of carries of
`prop:cheb-kummer` as the number of `i ≥ 1` with `p^i ≤ (m mod p^i) + (n mod p^i)`.

These statements are not stated here: Chebyshev's bounds `thm:cheb-bounds`, `prop:cheb-gaps`,
and `prop:cheb-reciprocals` (only its last claim, the divergence of the sum, is stated).
-/

namespace Math3.T1

open Polynomial

/-! ### The functions of Chebyshev -/

/-- The prime-counting function `π(x)`, the number of primes `p ≤ x`.

In Lean: Mathlib's `Nat.primeCounting` at `⌊x⌋`. -/
@[book "def:cheb-prime-counting"]
noncomputable abbrev primeCountingBook (x : ℝ) : ℕ :=
  Nat.primeCounting ⌊x⌋₊

/-- The function `θ(x)`, the sum of `log p` over the primes `p ≤ x`.

In Lean: Mathlib's `Chebyshev.theta`. -/
@[book "def:cheb-theta-psi"]
noncomputable abbrev thetaBook (x : ℝ) : ℝ :=
  Chebyshev.theta x

/-- The function `ψ(x)`, the sum of `Λ(n)` over the `n ≤ x`.

In Lean: Mathlib's `Chebyshev.psi`. -/
@[book "def:cheb-theta-psi"]
noncomputable abbrev psiBook (x : ℝ) : ℝ :=
  Chebyshev.psi x

/-- The `p`-adic valuation `v_p(n)`, the largest `k` with `p^k ∣ n`.

In Lean: Mathlib's `multiplicity p n`, for natural numbers. -/
@[book "def:cheb-valuation"]
noncomputable abbrev valuationBook (p n : ℕ) : ℕ :=
  multiplicity p n

/-! ### Factorials and binomial coefficients -/

/-- **Theorem (Legendre's formula).** `v_p(n!) = ∑_{k ≥ 1} ⌊n / p^k⌋`, where the sum can stop
at any `b` with `log_p n < b`.

In Lean: Mathlib's `multiplicity_factorial`. -/
@[book "thm:cheb-legendre-formula"]
theorem legendre_formula {p n b : ℕ} [Fact p.Prime] (hnb : Nat.log p n < b) :
    valuationBook p n.factorial = ∑ i ∈ Finset.Ico 1 b, n / p ^ i :=
  multiplicity_factorial hnb

/-- **Theorem (Legendre's formula, with digits).** `(p - 1) v_p(n!) = n - s_p(n)`, where
`s_p(n)` is the sum of the digits of `n` in base `p`.

In Lean: Mathlib's `Nat.Prime.sub_one_mul_multiplicity_factorial`. -/
@[book "thm:cheb-legendre-formula"]
theorem legendre_formula_digits {p n : ℕ} (hp : p.Prime) :
    (p - 1) * valuationBook p n.factorial = n - (p.digits n).sum :=
  hp.sub_one_mul_multiplicity_factorial

/-- **Proposition (Kummer's theorem).** The valuation `v_p` of `C(m + n, m)` is the number of
carries when `m` and `n` are added in base `p`, that is, the number of `i ≥ 1` with
`p^i ≤ (m mod p^i) + (n mod p^i)`.

In Lean: Mathlib's `Nat.Prime.emultiplicity_choose'`. -/
@[book "prop:cheb-kummer"]
theorem kummer {p m n b : ℕ} (hp : p.Prime) (hb : Nat.log p (n + m) < b) :
    emultiplicity p ((n + m).choose m) =
      (Finset.filter (fun i => p ^ i ≤ m % p ^ i + n % p ^ i) (Finset.Ico 1 b)).card :=
  hp.emultiplicity_choose' hb

/-- **Proposition.** For `n ≥ 1`, `4^n / (2n) ≤ C(2n, n) < 4^n`. -/
@[book "prop:cheb-central-bounds"]
theorem central_bounds {n : ℕ} (hn : 0 < n) :
    4 ^ n ≤ 2 * n * n.centralBinom ∧ n.centralBinom < 4 ^ n :=
  ⟨Nat.four_pow_le_two_mul_self_mul_centralBinom n hn, Nat.centralBinom_lt_four_pow hn.ne'⟩

/-- **Proposition (primes in the central coefficient).** Let `N = C(2n, n)` with `n ≥ 1` and let
`p` be a prime.

1. `p^{v_p(N)} ≤ 2n`. In particular, every prime factor of `N` is at most `2n`.
2. If `p > √(2n)`, then `v_p(N) ≤ 1`.
3. If `n < p ≤ 2n`, then `v_p(N) = 1`.
4. If `n ≥ 3` and `2n/3 < p ≤ n`, then `p ∤ N`.

In Lean: `v_p(N)` is the exponent of `p` in Mathlib's `Nat.factorization`, the condition
`p > √(2n)` is `2n < p^2`, and `p ∤ N` is `v_p(N) = 0`. -/
@[book "prop:cheb-central-primes"]
theorem central_primes {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    p ^ n.centralBinom.factorization p ≤ 2 * n ∧ (p ∣ n.centralBinom → p ≤ 2 * n) ∧
      (2 * n < p ^ 2 → n.centralBinom.factorization p ≤ 1) ∧
      (n < p → p ≤ 2 * n → n.centralBinom.factorization p = 1) ∧
      (2 < n → p ≤ n → 2 * n < 3 * p → n.centralBinom.factorization p = 0) := by
  have hdvd : p ∣ n.centralBinom → 1 ≤ n.centralBinom.factorization p := fun h =>
    (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).1 h
  refine ⟨Nat.pow_factorization_choose_le (by omega), fun h => ?_,
    Nat.factorization_choose_le_one, fun h1 h2 => ?_,
    Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul⟩
  · calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n.centralBinom.factorization p := Nat.pow_le_pow_right hp.pos (hdvd h)
      _ ≤ 2 * n := Nat.pow_factorization_choose_le (by omega)
  · refine le_antisymm (Nat.factorization_choose_le_one (by nlinarith)) (hdvd ?_)
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact hp.dvd_choose h1 (by omega) h2

/-- **Proposition (Erdős's bound for the primorial).** For every `n ≥ 1`, `n# < 4^n`.
Equivalently, `θ(x) < x log 4` for every real `x ≥ 1`.

In Lean: from Mathlib's `primorial_lt_four_pow` and `Chebyshev.theta_eq_log_primorial`. -/
@[book "prop:cheb-primorial"]
theorem primorial_bound :
    (∀ n : ℕ, n ≠ 0 → primorial n < 4 ^ n) ∧
      ∀ x : ℝ, 1 ≤ x → Chebyshev.theta x < x * Real.log 4 := by
  refine ⟨fun n hn => primorial_lt_four_pow n hn, fun x hx => ?_⟩
  have hfl : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 hx
  rw [Chebyshev.theta_eq_log_primorial]
  have hpos : (0 : ℝ) < primorial ⌊x⌋₊ := by exact_mod_cast primorial_pos _
  calc Real.log (primorial ⌊x⌋₊) < Real.log ((4 : ℝ) ^ ⌊x⌋₊) :=
        Real.log_lt_log hpos (by exact_mod_cast primorial_lt_four_pow _ (by omega))
    _ = ⌊x⌋₊ * Real.log 4 := Real.log_pow _ _
    _ ≤ x * Real.log 4 :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (Real.log_nonneg (by norm_num))

/-! ### Bertrand's postulate and the sum of reciprocals -/

/-- **Theorem (Bertrand's postulate).** For each `n ≥ 1` there is a prime `p` with
`n < p ≤ 2n`.

In Lean: Mathlib's `Nat.exists_prime_lt_and_le_two_mul`. -/
@[book "thm:cheb-bertrand"]
theorem bertrand {n : ℕ} (hn : n ≠ 0) : ∃ p, p.Prime ∧ n < p ∧ p ≤ 2 * n :=
  Nat.exists_prime_lt_and_le_two_mul n hn

/-- The sum of `1/p` over all primes `p` diverges. This is the last claim of
**Proposition (Euler's divergence)** of the book.

In Lean: Mathlib's `Nat.Primes.not_summable_one_div`. -/
theorem not_summable_one_div_primes : ¬Summable (fun p : Nat.Primes => (1 / p : ℝ)) :=
  Nat.Primes.not_summable_one_div

/-! ### Primes in arithmetic progressions -/

/-- The `n`th cyclotomic polynomial `Φ_n(x)`, the product of `x - ζ` over the primitive `n`th
roots of unity `ζ`.

In Lean: Mathlib's `Polynomial.cyclotomic n ℤ`. -/
@[book "def:cheb-cyclotomic"]
noncomputable abbrev cyclotomicBook (n : ℕ) : ℤ[X] :=
  cyclotomic n ℤ

/-- **Proposition.** Let `q` be a prime with `q ∣ Φ_n(a)` and `q ∤ n`. Then `a` has the order `n`
modulo `q`, and `n ∣ q - 1`. -/
@[book "prop:cheb-cyclotomic-divisors"]
theorem cyclotomic_divisors {n q : ℕ} [Fact q.Prime] {a : ℤ} (hn : n ≠ 0)
    (hq : (q : ℤ) ∣ (cyclotomicBook n).eval a) (hqn : ¬q ∣ n) :
    orderOf (a : ZMod q) = n ∧ n ∣ q - 1 := by
  have : NeZero (n : ZMod q) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have hroot : IsRoot (cyclotomic n (ZMod q)) (a : ZMod q) := by
    rw [← map_cyclotomic_int, IsRoot.def, eval_intCast_map, eq_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hq
  have hprim := (isRoot_cyclotomic_iff.1 hroot)
  refine ⟨hprim.eq_orderOf.symm, ?_⟩
  rw [hprim.eq_orderOf]
  exact ZMod.orderOf_dvd_card_sub_one (hprim.ne_zero hn)

/-- **Theorem.** For each `n ≥ 1` there are infinitely many primes `p ≡ 1 (mod n)`.

In Lean: Mathlib's `Nat.infinite_setOfPred_prime_modEq_one`. -/
@[book "thm:cheb-primes-one-mod-n"]
theorem primes_one_mod {n : ℕ} (hn : n ≠ 0) : {p : ℕ | p.Prime ∧ p ≡ 1 [MOD n]}.Infinite :=
  Nat.infinite_setOfPred_prime_modEq_one hn

/-- **Theorem (Dirichlet's theorem).** If `gcd(a, n) = 1`, then there are infinitely many primes
`p ≡ a (mod n)`.

In Lean: Mathlib's `Nat.infinite_setOfPred_prime_and_eq_mod`, for a unit `a` of `ZMod n`. -/
@[book "thm:cheb-dirichlet"]
theorem dirichlet {n : ℕ} [NeZero n] {a : ZMod n} (ha : IsUnit a) :
    {p : ℕ | p.Prime ∧ (p : ZMod n) = a}.Infinite :=
  Nat.infinite_setOfPred_prime_and_eq_mod ha

end Math3.T1
