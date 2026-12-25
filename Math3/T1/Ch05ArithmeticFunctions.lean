/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.LucasLehmer
import Math3.T1.Ch04Reciprocity

/-!
# T1 Chapter 5: Arithmetic Functions

The statements of Chapter 5 of T1 Elementary Number Theory. An arithmetic function is Mathlib's
`ArithmeticFunction R`, a function `f : ℕ → R` with `f 0 = 0`; only its values at the positive
integers count. The product of two arithmetic functions is the Dirichlet convolution, the unit
`ε` is `1`, the function `1` of the book (with the value `1` at each positive integer) is
`ArithmeticFunction.zeta`, and `σ_k` is `ArithmeticFunction.sigma k`.

These statements are not stated here: `lem:arf-divisor-split`, the theorem of Euclid and Euler
`thm:arf-euclid-euler`, the part of `prop:arf-convolution-multiplicative` on the inverse,
`prop:arf-irreducible-count`, `lem:arf-harmonic`, `thm:arf-divisor-sum`, `prop:arf-hyperbola`
and `prop:arf-phi-sum`.
-/

namespace Math3.T1

open ArithmeticFunction Finset

/-! ### Arithmetic functions and multiplicative functions -/

/-- An arithmetic function is a function from the positive integers to the complex numbers.

In Lean: Mathlib's `ArithmeticFunction ℂ`, a function on `ℕ` with the value `0` at `0`. -/
@[book "def:arf-arithmetic-function"]
abbrev ArithFunctionBook : Type :=
  ArithmeticFunction ℂ

/-- The Möbius function: `μ(1) = 1`, `μ(n) = (-1)^r` when `n` is a product of `r` distinct
primes, and `μ(n) = 0` when `p^2 ∣ n` for a prime `p`.

In Lean: Mathlib's `ArithmeticFunction.moebius`. -/
@[book "def:arf-mobius"]
abbrev moebiusBook : ArithmeticFunction ℤ :=
  moebius

/-- The Möbius function of a squarefree number `n` is `(-1)^Ω(n)`, with `Ω(n)` the number of
prime factors of `n`. -/
theorem moebius_of_squarefree {n : ℕ} (h : Squarefree n) :
    moebiusBook n = (-1) ^ cardFactors n :=
  moebius_apply_of_squarefree h

/-- An arithmetic function `f` is multiplicative if `f(1) = 1` and `f(mn) = f(m) f(n)` for
coprime `m` and `n`.

In Lean: Mathlib's `ArithmeticFunction.IsMultiplicative`. -/
@[book "def:arf-multiplicative"]
abbrev IsMultiplicativeBook {R : Type*} [MonoidWithZero R] (f : ArithmeticFunction R) :
    Prop :=
  f.IsMultiplicative

/-- An arithmetic function `f` is completely multiplicative if `f(1) = 1` and `f(mn) = f(m) f(n)`
for all positive `m` and `n`. -/
@[book "def:arf-multiplicative"]
def IsCompletelyMultiplicativeBook {R : Type*} [MonoidWithZero R] (f : ArithmeticFunction R) :
    Prop :=
  f 1 = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n

/-- **Theorem.** If `f` is multiplicative, then so is `F(n) = ∑_{d ∣ n} f(d)`.

In Lean: `F` is the product `f * ζ`, whose value at `n` is the sum `∑_{d ∣ n} f(d)` by
`ArithmeticFunction.coe_mul_zeta_apply`. -/
@[book "thm:arf-multiplicative-sum"]
theorem isMultiplicative_sum_divisors {R : Type*} [CommSemiring R] {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) : (f * (zeta : ArithmeticFunction R)).IsMultiplicative :=
  hf.mul isMultiplicative_zeta.natCast

/-- `σ_k(p^a) = ∑_{j=0}^{a} p^{jk}` for a prime `p`. -/
theorem sigma_prime_pow {k p a : ℕ} (hp : p.Prime) :
    sigma k (p ^ a) = ∑ j ∈ range (a + 1), p ^ (j * k) :=
  sigma_apply_prime_pow hp

/-- **Proposition (formulas for `τ` and `σ`).** Let `n = p_1^{a_1} ⋯ p_r^{a_r}` with distinct
primes `p_i`. Then `τ(n) = ∏ (a_i + 1)` and `σ_k(n) = ∏ (p_i^{k(a_i + 1)} - 1) / (p_i^k - 1)`
for `k ≥ 1`. The case `k = 1` is the formula for `σ(n)`.

In Lean: `τ = σ_0`, the exponent `a_i` is `n.factorization p`, and the division is the division
of natural numbers, which is exact here. -/
@[book "prop:arf-tau-sigma-formulas"]
theorem sigma_formulas {n : ℕ} (hn : n ≠ 0) :
    sigma 0 n = ∏ p ∈ n.primeFactors, (n.factorization p + 1) ∧
      ∀ k, 1 ≤ k → sigma k n =
        ∏ p ∈ n.primeFactors, (p ^ (k * (n.factorization p + 1)) - 1) / (p ^ k - 1) := by
  have key : ∀ k, sigma k n =
      ∏ p ∈ n.primeFactors, ∑ j ∈ range (n.factorization p + 1), p ^ (j * k) := by
    intro k
    rw [IsMultiplicative.multiplicative_factorization (sigma k) isMultiplicative_sigma hn,
      Finsupp.prod, Nat.support_factorization]
    exact prod_congr rfl fun p hp => sigma_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)
  refine ⟨by rw [key]; simp, fun k hk => ?_⟩
  rw [key]
  refine prod_congr rfl fun p hp => ?_
  have h2 : 2 ≤ p ^ k :=
    (Nat.prime_of_mem_primeFactors hp).two_le.trans (Nat.le_self_pow (by omega) p)
  rw [pow_mul, ← Nat.geomSum_eq h2]
  exact sum_congr rfl fun j _ => by rw [← pow_mul, mul_comm]

/-! ### Perfect numbers -/

/-- A positive integer `n` is perfect if `σ(n) = 2n`. -/
@[book "def:arf-perfect"]
def IsPerfectBook (n : ℕ) : Prop :=
  0 < n ∧ sigma 1 n = 2 * n

/-- A positive integer `n` is abundant if `σ(n) > 2n`. -/
@[book "def:arf-perfect"]
def IsAbundantBook (n : ℕ) : Prop :=
  0 < n ∧ 2 * n < sigma 1 n

/-- A positive integer `n` is deficient if `σ(n) < 2n`. -/
@[book "def:arf-perfect"]
def IsDeficientBook (n : ℕ) : Prop :=
  0 < n ∧ sigma 1 n < 2 * n

/-- The definition of the book agrees with Mathlib's `Nat.Perfect`, which asks that the proper
divisors add up to `n`. -/
theorem isPerfect_iff (n : ℕ) : IsPerfectBook n ↔ n.Perfect := by
  constructor
  · rintro ⟨hn, h⟩
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn).2 (by rwa [sigma_one_apply] at h)
  · intro h
    exact ⟨h.2, by rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).1 h⟩

/-- **Proposition.** If `2^k - 1` is prime, then `k` is prime.

In Lean: Mathlib's `Nat.Prime.of_mersenne`. -/
@[book "prop:arf-mersenne-prime-exponent"]
theorem prime_of_mersenne_prime {k : ℕ} (h : (2 ^ k - 1).Prime) : k.Prime :=
  Nat.Prime.of_mersenne h

/-! ### The Dirichlet convolution -/

/-- The Dirichlet convolution `(f * g)(n) = ∑_{de = n} f(d) g(e)`.

In Lean: the product of Mathlib's `ArithmeticFunction R`; its value is
`ArithmeticFunction.mul_apply`. -/
@[book "def:arf-convolution"]
abbrev convolutionBook {R : Type*} [Semiring R] (f g : ArithmeticFunction R) :
    ArithmeticFunction R :=
  f * g

/-- The value of the convolution is a sum over the pairs `(d, e)` with `de = n`. -/
theorem convolution_apply {R : Type*} [Semiring R] (f g : ArithmeticFunction R) (n : ℕ) :
    convolutionBook f g n = ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 :=
  ArithmeticFunction.mul_apply

/-- **Proposition (rules of the product).** The convolution is commutative and associative, `ε`
is its unit, and it distributes over the sum. -/
@[book "prop:arf-convolution-rules"]
theorem convolution_rules {R : Type*} [CommSemiring R] (f g h : ArithmeticFunction R) :
    f * g = g * f ∧ f * g * h = f * (g * h) ∧ f * 1 = f ∧ f * (g + h) = f * g + f * h :=
  ⟨mul_comm f g, mul_assoc f g h, mul_one f, mul_add f g h⟩

/-- **Theorem (Dirichlet inverses).** An arithmetic function `f` with values in a field has a
Dirichlet inverse, a function `g` with `f * g = ε`, if and only if `f(1) ≠ 0`. The inverse is
unique, and it is given by `g(1) = 1 / f(1)` and, for `n > 1`,
`g(n) = -(1 / f(1)) ∑_{d ∣ n, d > 1} f(d) g(n/d)`.

In Lean: `f` has an inverse when `f` is a unit of the ring `ArithmeticFunction K`. -/
@[book "thm:arf-convolution-group"]
theorem isUnit_iff_apply_one_ne_zero {K : Type*} [Field K] (f : ArithmeticFunction K) :
    (IsUnit f ↔ f 1 ≠ 0) ∧ (∀ g h : ArithmeticFunction K, f * g = 1 → f * h = 1 → g = h) ∧
      ∀ g : ArithmeticFunction K, f * g = 1 → g 1 = (f 1)⁻¹ ∧
        ∀ n, 1 < n → g n = -(f 1)⁻¹ * ∑ d ∈ n.divisors.erase 1, f d * g (n / d) := by
  refine ⟨isUnit_iff_isUnit_apply_one.trans isUnit_iff_ne_zero, fun g h hg hh => ?_,
    fun g hg => ?_⟩
  · calc g = h * f * g := by rw [mul_comm h, hh, one_mul]
      _ = h := by rw [mul_assoc, hg, mul_one]
  · have hval : ∀ n, ∑ d ∈ n.divisors, f d * g (n / d) = (1 : ArithmeticFunction K) n := by
      intro n
      rw [← hg, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)]
    have h1 : f 1 * g 1 = 1 := by simpa using hval 1
    have hf1 : f 1 ≠ 0 := left_ne_zero_of_mul_eq_one h1
    refine ⟨eq_inv_of_mul_eq_one_right h1, fun n hn => ?_⟩
    have h := hval n
    rw [← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.2 (by omega)), one_apply_ne hn.ne',
      Nat.div_one] at h
    calc g n = (f 1)⁻¹ * (f 1 * g n) := (inv_mul_cancel_left₀ hf1 _).symm
      _ = _ := by rw [eq_neg_of_add_eq_zero_left h]; ring

/-- **Proposition.** If `f` and `g` are multiplicative, then so is `f * g`.

Partial: The claim that the Dirichlet inverse `f⁻¹` of a multiplicative `f` is multiplicative is
left out. -/
@[book "prop:arf-convolution-multiplicative"]
theorem isMultiplicative_convolution {R : Type*} [CommSemiring R] {f g : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) : (f * g).IsMultiplicative :=
  hf.mul hg

/-! ### Möbius inversion -/

/-- **Proposition.** `∑_{d ∣ n} μ(d)` is `1` for `n = 1` and `0` for `n > 1`: `μ * 1 = ε`.

In Lean: Mathlib's `ArithmeticFunction.moebius_mul_coe_zeta`. -/
@[book "prop:arf-mobius-sum"]
theorem moebius_mul_zeta : (moebius * (zeta : ArithmeticFunction ℤ)) = 1 :=
  moebius_mul_coe_zeta

/-- **Theorem (Möbius inversion).** `g(n) = ∑_{d ∣ n} f(d)` for all `n` if and only if
`f(n) = ∑_{d ∣ n} μ(d) g(n/d)` for all `n`.

In Lean: Mathlib's `ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq`, with the second sum over
the pairs `(d, e)` with `de = n`. -/
@[book "thm:arf-mobius-inversion"]
theorem moebius_inversion {R : Type*} [Ring R] {f g : ℕ → R} :
    (∀ n > 0, ∑ d ∈ n.divisors, f d = g n) ↔
      ∀ n > 0, ∑ x ∈ n.divisorsAntidiagonal, (moebius x.1 : R) * g x.2 = f n :=
  sum_eq_iff_sum_mul_moebius_eq

/-- `φ(n) = ∑_{de = n} μ(d) e` for every `n ≥ 1`. -/
theorem totient_eq_sum_moebius {n : ℕ} (hn : 0 < n) :
    ∑ x ∈ n.divisorsAntidiagonal, (moebius x.1 : ℤ) * x.2 = n.totient :=
  (moebius_inversion (f := fun d => (d.totient : ℤ)) (g := fun n => (n : ℤ)) |>.1
    (fun m _ => by rw [← Nat.cast_sum, Nat.sum_totient]) n hn)

/-- **Proposition (phi by inversion).** For every `n ≥ 1`,
`φ(n) = ∑_{d ∣ n} μ(d) (n/d) = n ∏_{p ∣ n} (1 - 1/p)`.

In Lean: the sum is over the pairs `(d, e)` with `de = n`, and the product is in `ℚ`. -/
@[book "prop:arf-phi-mobius"]
theorem totient_formulas {n : ℕ} (hn : 0 < n) :
    ∑ x ∈ n.divisorsAntidiagonal, (moebius x.1 : ℤ) * x.2 = n.totient ∧
      (n.totient : ℚ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
  ⟨totient_eq_sum_moebius hn, Nat.totient_eq_mul_prod_factors n⟩

end Math3.T1
