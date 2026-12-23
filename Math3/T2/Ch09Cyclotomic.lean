/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.ClassGroup.Basic
import Math3.T2.Ch08Quadratic
import Math3.Core

/-!
# Cyclotomic fields

This file states the chapter on cyclotomic fields `ℚ(ζ_n)`. The ring of integers is `ℤ[ζ_n]`,
the discriminant has a closed formula, and a prime `p` splits by the order of `p` modulo the
part of `n` prime to `p`. For `q = p^k` the prime `p` is totally ramified, with the prime
`(1 - ζ_q)` over it. A prime `p` is regular when the class group of `ℚ(ζ_p)` has no element of
order `p`; Bernoulli numbers detect the irregular ones. In `ℤ[ω]` with `ω` a cube root of unity
the chapter proves Fermat's theorem for the exponent `3`, and it ends with Jacobi sums.

Not stated here: the basis given by any `p - 1` powers of `ζ` with its divisibility test (a
determinant computation not in Mathlib), the residue degrees in a subfield fixed by a subgroup
(they need the decomposition group of the cyclotomic field), Kummer's congruence for Gauss
periods (not in Mathlib, a long computation), Kummer's lemma `u/ū = ζ^k` on units (it needs the
real subfield and a Kronecker argument on conjugates) with its corollary on units congruent to
an integer, the class group of `ℚ(ζ₂₃)` at the primes over `2` (explicit ideal computations),
the first case of Fermat's theorem for regular primes (a long argument with Kummer's lemma), the
coprimality of the ideals `(x + ζ^i y)` (ideal arithmetic in `ℤ[ζ]` not in Mathlib), Kummer's
criterion through Bernoulli numbers (it needs the analytic class number formula for cyclotomic
fields) with the infinitude of irregular primes that rests on it, Kummer's theorem for regular
primes and Kummer's second lemma on units (not in Mathlib), the count of points modulo `p` by
`4p = A² + 27B²` (a long computation with cubic characters) with the algorithm and the
corollary on `2` as a cube that use it, `(J(χ, χ)) = p` for a cubic character (it needs the
factorization of `p` in `ℤ[ω]`), Stickelberger's theorem, the theorem of Herbrand and Ribet,
and Mihailescu's theorem (none of them in Mathlib). Within the stated results the following
parts are left out: the norm of `1 - ζ_q` for `p = 2` as an element, the primes that divide
the discriminant, the number `g` of primes over `p`, the norm inequality that makes `ℤ[ζ₃]`
and `ℤ[ζ₅]` Euclidean, the version of Fermat's theorem with a unit in `ℤ[ω]`, the link of the
Bernoulli numbers with regularity, the absolute values `√p` of Gauss and Jacobi sums, and the
values of Jacobi sums at the trivial character in the book's convention.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open NumberField
open scoped nonZeroDivisors

namespace Math3.T2

/-- **Cyclotomic integer.** A cyclotomic integer is an element of a ring $\mathbb{Z}[\zeta_n]$,
that is, a sum of roots of unity with integer coefficients.

In Lean: the subalgebra `Algebra.adjoin ℤ {ζ}` of a field `K`; for a primitive `n`th root of
unity `ζ` its elements are the cyclotomic integers. -/
@[book "def:cyfd-integer"]
abbrev CyclotomicIntegersBook {K : Type*} [Field K] (ζ : K) : Subalgebra ℤ K :=
  Algebra.adjoin ℤ {ζ}

/-- **The prime over `p`.** Let $\lambda = 1 - \zeta_q$. Then $\operatorname{N}(\lambda) = p$,
and $(p) = (\lambda)^m$ in the ring of integers of $\mathbb{Q}(\zeta_q)$. So $p$ is totally
ramified, and $(\lambda)$ is the only prime over $p$. Its residue field is $\mathbb{F}_p$.

In Lean: `q = p^(k+1)` and Mathlib's `ζ - 1`, which is `-λ` and generates the same ideal. The
parts are: the absolute norm of the ideal `(λ)` is `p`; for odd `p` the norm of `ζ - 1` from
`K` to `ℚ` is `p` (it equals the norm of `λ`, since the degree is even); `(p)` is `(λ)^m` with
`m = [K : ℚ] = φ(q)`; every prime over `p` is `(λ)`; and the residue degree of `(λ)` is `1`, so
the residue field is `𝔽_p`. Partial: for `p = 2` the norm of the element `λ` is given only as
the norm of the ideal `(λ)`, that is up to sign. -/
@[book "lem:cyfd-lambda"]
theorem prime_over_p_cyclotomic {p k : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    Ideal.absNorm (Ideal.span {hζ.toInteger - 1}) = p ∧
    (p ≠ 2 → Algebra.norm ℚ (ζ - 1) = p) ∧
    Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) =
      Ideal.span {hζ.toInteger - 1} ^ Module.finrank ℚ K ∧
    (∀ P : Ideal (𝓞 K), P.IsPrime → P.LiesOver (Ideal.span {(p : ℤ)}) →
      P = Ideal.span {hζ.toInteger - 1}) ∧
    Ideal.inertiaDeg (Ideal.span {hζ.toInteger - 1}) ℤ = 1 := by
  refine ⟨IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one p k hζ, fun h2 => ?_,
    IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow p k hζ, fun P _ _ => ?_,
    IsCyclotomicExtension.Rat.inertiaDeg_span_zeta_sub_one p k hζ⟩
  · exact hζ.norm_sub_one_of_prime_ne_two (Polynomial.cyclotomic.irreducible_rat (NeZero.pos _))
      h2
  · exact IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver p k K hζ P

/-- **Integers for a prime power.** The ring of integers of $\mathbb{Q}(\zeta_q)$ is
$\mathbb{Z}[\zeta_q]$, and the discriminant is $\pm$ a power of $p$.

In Lean: `q = p^k`, the subalgebra `ℤ[ζ]` is the integral closure of `ℤ` in `K`, and the
discriminant is `p^e` or `-p^e` for some `e`. -/
@[book "prop:cyfd-prime-power"]
theorem integers_prime_power {p k : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ k} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ k)) :
    IsIntegralClosure (Algebra.adjoin ℤ ({ζ} : Set K)) ℤ K ∧
      ∃ e : ℕ, NumberField.discr K = p ^ e ∨ NumberField.discr K = -p ^ e := by
  refine ⟨IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow hζ,
    p ^ (k - 1) * ((p - 1) * k - 1), ?_⟩
  rw [IsCyclotomicExtension.Rat.discr_prime_pow p k K]
  rcases neg_one_pow_eq_or ℤ ((p ^ k).totient / 2) with h | h <;> rw [h] <;> simp

/-- **Integers of cyclotomic fields.** For every $n \geq 1$ the ring of integers of
$\mathbb{Q}(\zeta_n)$ is $\mathbb{Z}[\zeta_n]$, and the numbers
$1, \zeta_n, \dots, \zeta_n^{\varphi(n)-1}$ are an integral basis. Only primes that divide $n$
can divide the discriminant.

In Lean: `ℤ[ζ]` is the integral closure of `ℤ` in `K`, and `𝓞 K` has a power basis over `ℤ`
with generator `ζ` and dimension `φ(n)`. Partial: the statement on the primes that divide the
discriminant is left out. -/
@[book "thm:cyfd-integers"]
theorem integers_cyclotomic {n : ℕ} [NeZero n] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    IsIntegralClosure (Algebra.adjoin ℤ ({ζ} : Set K)) ℤ K ∧
      ∃ B : PowerBasis ℤ (𝓞 K), B.gen = hζ.toInteger ∧ B.dim = n.totient :=
  ⟨IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hζ,
    hζ.integralPowerBasis, hζ.integralPowerBasis_gen, hζ.integralPowerBasis_dim⟩

/-- **Discriminant of a cyclotomic field.** For $n \geq 3$ the discriminant of
$\mathbb{Q}(\zeta_n)$ is
$$ d = (-1)^{\varphi(n)/2} \, \frac{n^{\varphi(n)}}{\prod_{p \mid n} p^{\varphi(n)/(p-1)}} , $$
where the product is over the primes that divide $n$.

In Lean: the formula holds for every `n ≠ 0`, so the hypothesis `n ≥ 3` is dropped. The
quotients are integer divisions, which are exact here. -/
@[book "prop:cyfd-discriminant"]
theorem discr_cyclotomic {n : ℕ} [NeZero n] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] :
    NumberField.discr K = (-1) ^ (Nat.totient n / 2) *
      (n ^ Nat.totient n / ∏ p ∈ n.primeFactors, p ^ (Nat.totient n / (p - 1))) :=
  IsCyclotomicExtension.Rat.discr n K

/-- **Ramified primes.** Let $n \not\equiv 2 \pmod 4$. A prime $p$ is ramified in
$\mathbb{Q}(\zeta_n)$ exactly when $p$ divides $n$.

In Lean: for every prime `P` of `𝓞 K` over `p`, the ramification index of `P` is `1` exactly
when `p ∤ n`. Partial: ramification is stated through the index of each prime over `p`. -/
@[book "cor:cyfd-ramified"]
theorem ramified_iff_dvd {n p : ℕ} [NeZero n] [Fact p.Prime] {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {n} ℚ K] (hn4 : n % 4 ≠ 2) (P : Ideal (𝓞 K))
    [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    Ideal.ramificationIdx P ℤ = 1 ↔ ¬ p ∣ n := by
  constructor
  · intro he hpn
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne n) p hp1.ne'
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := by
      rcases e with _ | k
      · rw [pow_zero, one_mul] at hnm
        rw [hnm] at hpn
        exact absurd hpn hm
      · exact ⟨k, rfl⟩
    have h1 := (IsCyclotomicExtension.Rat.ramificationIdx_eq n K P hnm hm).symm.trans he
    obtain ⟨hk, hp⟩ := mul_eq_one.mp h1
    rcases Nat.pow_eq_one.mp hk with h | h
    · omega
    · subst h
      have hp2 : p = 2 := by omega
      subst hp2
      rw [zero_add, pow_one] at hnm
      omega
  · exact fun hpn => IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K P hpn

/-- **Splitting in a cyclotomic field.** Let $p$ be a prime, and let $n = p^a m$ with
$a \geq 0$ and $p \nmid m$. Let $f$ be the order of $p$ modulo $m$, and let
$g = \varphi(m)/f$. Then in $\mathbb{Q}(\zeta_n)$
$$ (p) = (\mathfrak{P}_1 \cdots \mathfrak{P}_g)^e \quad \text{with} \quad e = \varphi(p^a) , $$
and all $\mathfrak{P}_i$ are different with residue degree $f$.

In Lean: every prime `P` over `p` has ramification index `φ(p^a)` and residue degree the order
of `p` in `ZMod m`. Partial: the number `g = φ(m)/f` of primes over `p` is left out. -/
@[book "prop:cyfd-splitting"]
theorem splitting_cyclotomic {n m p a : ℕ} [NeZero n] [Fact p.Prime] {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {n} ℚ K] (hn : n = p ^ a * m) (hm : ¬ p ∣ m)
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    Ideal.ramificationIdx P ℤ = (p ^ a).totient ∧
      Ideal.inertiaDeg P ℤ = orderOf (p : ZMod m) := by
  obtain _ | k := a
  · rw [pow_zero, one_mul] at hn
    subst hn
    rw [pow_zero, Nat.totient_one]
    exact ⟨IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K P hm,
      IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K P hm⟩
  · rw [Nat.totient_prime_pow_succ (Fact.out : p.Prime)]
    exact ⟨IsCyclotomicExtension.Rat.ramificationIdx_eq n K P hn hm,
      IsCyclotomicExtension.Rat.inertiaDeg_eq n K P hn hm⟩

/-- **Norms of primes.** Let $\mathfrak{P}$ be a prime of $\mathbb{Q}(\zeta_n)$ that does not
contain $n$. Then $\operatorname{N}\mathfrak{P} \equiv 1 \pmod n$.

In Lean: `P` lies over a prime `p` with `p ∤ n`, which is the same as `n ∉ P`. -/
@[book "cor:cyfd-norms"]
theorem absNorm_prime_modEq_one {n p : ℕ} [NeZero n] [Fact p.Prime] {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {n} ℚ K] (hpn : ¬ p ∣ n) (P : Ideal (𝓞 K))
    [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    Nat.ModEq n (Ideal.absNorm P) 1 := by
  have h1 := Ideal.natAbs_pow_inertiaDeg (p : ℤ) P
  rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K P hpn, Int.natAbs_natCast] at h1
  rw [← h1, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, pow_orderOf_eq_one, Nat.cast_one]

/-- **Cyclotomic unit.** A cyclotomic unit of $\mathbb{Q}(\zeta_p)$ is a product of numbers
$\pm\zeta^k$ and of numbers $(1 - \zeta^a)/(1 - \zeta)$ with $p \nmid a$, and of their
inverses.

In Lean: the subgroup of `(𝓞 K)ˣ` generated by the units `±ζ^k` and the units `u` with
`u (1 - ζ) = 1 - ζ^a` and `p ∤ a`. -/
@[book "def:cyfd-cyclotomic-unit"]
noncomputable def CyclotomicUnitsBook (p : ℕ) [NeZero p] {K : Type*} [Field K] [NumberField K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) : Subgroup (𝓞 K)ˣ :=
  Subgroup.closure {u | (∃ k : ℕ, (u : 𝓞 K) = hζ.toInteger ^ k ∨
      (u : 𝓞 K) = -hζ.toInteger ^ k) ∨
    ∃ a : ℕ, ¬ p ∣ a ∧ (u : 𝓞 K) * (1 - hζ.toInteger) = 1 - hζ.toInteger ^ a}

/-- **Regular prime.** An odd prime $p$ is a regular prime if the ideal class group of
$\mathbb{Q}(\zeta_p)$ has no element of order $p$. Otherwise it is an irregular prime.

In Lean: a predicate on `p` and a field `K`, meant for `K = ℚ(ζ_p)`. -/
@[book "def:cyfd-regular"]
def RegularPrimeBook (p : ℕ) (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] : Prop :=
  p.Prime ∧ Odd p ∧ ∀ c : ClassGroup (𝓞 K), orderOf c ≠ p

/-- Let $p$ be regular, and let $\mathfrak{a}$ be a nonzero ideal of $\mathbb{Z}[\zeta]$ such
that $\mathfrak{a}^p$ is principal. Then $\mathfrak{a}$ is principal.

In Lean: `𝓞 K` stands for `ℤ[ζ]`, and the ideal is a nonzero divisor, that is nonzero. -/
@[book "lem:cyfd-regular"]
theorem regular_principal {p : ℕ} {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (hp : RegularPrimeBook p K) {I : Ideal (𝓞 K)}
    (hI : I ∈ (Ideal (𝓞 K))⁰) (h : (I ^ p).IsPrincipal) : I.IsPrincipal := by
  have hIp : I ^ p ∈ (Ideal (𝓞 K))⁰ := pow_mem hI p
  rw [← ClassGroup.mk0_eq_one_iff hI]
  rw [← ClassGroup.mk0_eq_one_iff hIp] at h
  have h2 : ClassGroup.mk0 ⟨I, hI⟩ ^ p = 1 := by
    rw [← map_pow]
    exact h
  rcases hp.1.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h2) with h4 | h4
  · exact orderOf_eq_one_iff.mp h4
  · exact absurd h4 (hp.2.2 _)

/-- **Two Euclidean rings.** Let $p$ be $3$ or $5$. For all
$\alpha, \beta \in \mathbb{Z}[\zeta_p]$ with $\beta \neq 0$ there is
$\kappa \in \mathbb{Z}[\zeta_p]$ with
$$ \lvert \operatorname{N}(\alpha - \kappa\beta) \rvert < \lvert \operatorname{N}(\beta) \rvert . $$
So $\mathbb{Z}[\zeta_p]$ is a Euclidean domain, every ideal of it is principal, and $3$ and $5$
are regular primes.

In Lean: `𝓞 K` is a principal ideal ring and `p` is regular. Partial: the norm inequality and
the Euclidean property are left out. -/
@[book "prop:cyfd-euclidean"]
theorem pid_three_five {p : ℕ} (hp : p = 3 ∨ p = 5) {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    IsPrincipalIdealRing (𝓞 K) ∧ RegularPrimeBook p K := by
  have h : IsPrincipalIdealRing (𝓞 K) := by
    rcases hp with rfl | rfl
    · exact IsCyclotomicExtension.Rat.three_pid K
    · exact IsCyclotomicExtension.Rat.five_pid K
  have hpp : p.Prime := by
    rcases hp with rfl | rfl
    exacts [Nat.prime_three, Nat.prime_five]
  have hodd : Odd p := by
    rcases hp with rfl | rfl
    exacts [⟨1, rfl⟩, ⟨2, rfl⟩]
  refine ⟨h, hpp, hodd, fun c => ?_⟩
  obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective c
  rw [(ClassGroup.mk0_eq_one_iff hI).mpr (h.principal I), orderOf_one]
  exact hpp.one_lt.ne

/-- **Cubes modulo 9.** If $\lambda \nmid x$ in $\mathbb{Z}[\omega]$, then $x^3 \equiv 1$ or
$x^3 \equiv -1 \pmod 9$.

In Lean: `ω` is a primitive cube root of unity in `K = ℚ(ω)`, `ℤ[ω]` is `𝓞 K`, and `λ` is
Mathlib's `ω - 1`, an associate of `1 - ω`. -/
@[book "lem:cyfd-cubes"]
theorem cubes_mod_nine {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3) {x : 𝓞 K} (hx : ¬ hζ.toInteger - 1 ∣ x) :
    (9 : 𝓞 K) ∣ x ^ 3 - 1 ∨ (9 : 𝓞 K) ∣ x ^ 3 + 1 := by
  have h0 : hζ.toInteger ^ 2 + hζ.toInteger + 1 = 0 :=
    IsCyclotomicExtension.Rat.Three.eta_sq_add_eta_add_one hζ
  have h9 : (9 : 𝓞 K) ∣ (hζ.toInteger - 1) ^ 4 :=
    Dvd.intro (hζ.toInteger ^ 2)
      (by linear_combination (-(hζ.toInteger ^ 2 - 5 * hζ.toInteger + 1)) * h0)
  have hc :=
    IsCyclotomicExtension.Rat.Three.lambda_pow_four_dvd_cube_sub_one_or_add_one_of_lambda_not_dvd
      hζ hx
  rcases hc with h | h
  · exact Or.inl (h9.trans h)
  · exact Or.inr (h9.trans h)

/-- **Units modulo 3.** If a unit $u$ of $\mathbb{Z}[\omega]$ is congruent to $1$ or $-1$
modulo $3$, then $u = 1$ or $u = -1$.

In Lean: `ω` is a primitive cube root of unity in `K = ℚ(ω)`, and `ℤ[ω]` is `𝓞 K`. -/
@[book "lem:cyfd-unit-three"]
theorem unit_mod_three {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (u : (𝓞 K)ˣ)
    (hu : (3 : 𝓞 K) ∣ (u : 𝓞 K) - 1 ∨ (3 : 𝓞 K) ∣ (u : 𝓞 K) + 1) : u = 1 ∨ u = -1 := by
  have h0 : hζ.toInteger ^ 2 + hζ.toInteger + 1 = 0 :=
    IsCyclotomicExtension.Rat.Three.eta_sq_add_eta_add_one hζ
  have h3 : hζ.toInteger ^ 3 = 1 := hζ.toInteger_cube_eq_one
  have hl : (hζ.toInteger - 1) ^ 2 ∣ (3 : 𝓞 K) :=
    Dvd.intro (-hζ.toInteger ^ 2)
      (by linear_combination (-hζ.toInteger ^ 2) * h0 + 3 * h3)
  refine IsCyclotomicExtension.Rat.Three.eq_one_or_neg_one_of_unit_of_congruent hζ u ?_
  rcases hu with h | h
  · refine ⟨1, ?_⟩
    rw [Int.cast_one]
    exact hl.trans h
  · refine ⟨-1, ?_⟩
    rw [Int.cast_neg, Int.cast_one, sub_neg_eq_add]
    exact hl.trans h

/-- **The exponent 3.** Let $u$ be a unit of $\mathbb{Z}[\omega]$. Then the equation
$x^3 + y^3 = uz^3$ has no solution in $\mathbb{Z}[\omega]$ with $xyz \neq 0$. In particular,
there are no integers $x, y, z$ with $x^3 + y^3 = z^3$ and $xyz \neq 0$.

In Lean: the statement for integers, from Mathlib's `fermatLastTheoremThree`. Partial: the
version over `ℤ[ω]` with a unit `u` is left out. -/
@[book "thm:cyfd-three"]
theorem fermat_three :
    ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ 3 + y ^ 3 ≠ z ^ 3 :=
  fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree

/-- **Irregular primes.** Input: an odd prime $p$. Output: the even numbers $k \leq p - 3$ for
which $p$ divides the numerator of $B_k$. The prime $p$ is regular exactly when the list is
empty.

In Lean: the finite set of the even `k` with `0 < k ≤ p - 3` and `p` dividing the numerator of
Mathlib's `bernoulli k`; `irregularIndicesBook_spec` describes it. Partial: the link with
regularity (Kummer's criterion) is left out. -/
@[book "alg:cyfd-irregular"]
def irregularIndicesBook (p : ℕ) : Finset ℕ :=
  (Finset.range (p - 2)).filter fun k => 0 < k ∧ Even k ∧ (p : ℤ) ∣ (bernoulli k).num

theorem irregularIndicesBook_spec (p k : ℕ) :
    k ∈ irregularIndicesBook p ↔
      0 < k ∧ k ≤ p - 3 ∧ Even k ∧ (p : ℤ) ∣ (bernoulli k).num := by
  simp only [irregularIndicesBook, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, by omega, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by omega, h1, h3, h4⟩

/-- **Jacobi sum.** The Jacobi sum of two characters $\chi$ and $\psi$ of $\mathbb{F}_p^\times$
is
$$ J(\chi, \psi) = \sum_{t \in \mathbb{F}_p}\chi(t)\psi(1 - t) . $$

In Lean: Mathlib's `jacobiSum`, for multiplicative characters of any finite commutative ring
with values in a commutative ring. -/
@[book "def:cyfd-jacobi"]
abbrev jacobiSumBook {R R' : Type*} [CommRing R] [Fintype R] [CommRing R']
    (χ ψ : MulChar R R') : R' :=
  jacobiSum χ ψ

/-- **Values of Jacobi sums.** Let $\chi$ and $\psi$ be nontrivial characters of
$\mathbb{F}_p^\times$.

(a) $J(\chi_0, \chi_0) = p$ and $J(\chi_0, \chi) = J(\chi, \chi_0) = 0$.

(b) $J(\chi, \bar\chi) = -\chi(-1)$.

(c) $g(\chi)g(\bar\chi) = \chi(-1)p$ and $\lvert g(\chi) \rvert = \sqrt p$.

(d) If $\chi\psi \neq \chi_0$, then $g(\chi)g(\psi) = J(\chi, \psi)\,g(\chi\psi)$ and
$\lvert J(\chi, \psi) \rvert = \sqrt p$.

In Lean: a finite field `F` with characters to a field `F'` in which `#F ≠ 0`, and a primitive
additive character `e` for the Gauss sums. Part (d) needs only `χψ ≠ 1`, so the hypothesis that
`ψ` is nontrivial is dropped. Partial: in (a) Mathlib's trivial character vanishes at `0`, so
the values are `#F - 2` and `-1` in place of the book's `p` and `0`; the absolute values `√p`
in (c) and (d) are left out. -/
@[book "prop:cyfd-jacobi"]
theorem jacobi_values {F F' : Type*} [Field F] [Fintype F] [Field F']
    (h : (Fintype.card F : F') ≠ 0) {χ ψ : MulChar F F'} (hχ : χ ≠ 1) {e : AddChar F F'}
    (he : e.IsPrimitive) :
    jacobiSum (MulChar.trivial F F') (MulChar.trivial F F') = (Fintype.card F : F') - 2 ∧
    jacobiSum 1 χ = -1 ∧ jacobiSum χ 1 = -1 ∧
    jacobiSum χ χ⁻¹ = -χ (-1) ∧
    gaussSum χ e * gaussSum χ⁻¹ e = χ (-1) * Fintype.card F ∧
    (χ * ψ ≠ 1 → gaussSum χ e * gaussSum ψ e = jacobiSum χ ψ * gaussSum (χ * ψ) e) := by
  refine ⟨jacobiSum_trivial_trivial, jacobiSum_one_nontrivial hχ,
    (jacobiSum_comm χ 1).trans (jacobiSum_one_nontrivial hχ), jacobiSum_nontrivial_inv hχ,
    ?_, fun hχψ => ?_⟩
  · rw [← mul_gaussSum_inv_eq_gaussSum χ⁻¹ e, MulChar.inv_apply', inv_neg_one, mul_left_comm,
      gaussSum_mul_gaussSum_eq_card hχ he]
  · rw [jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum h hχψ he,
      div_mul_cancel₀ _ (gaussSum_ne_zero_of_nontrivial h hχψ he)]

end Math3.T2
