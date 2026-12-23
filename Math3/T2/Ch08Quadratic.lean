/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Pell
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Algebra.Ring.Subring.Units
import Math3.T2.Ch07Units
import Math3.Core

/-!
# Quadratic fields

This file states the chapter on quadratic fields. A quadratic field is described by its
fundamental discriminant `d`, and the splitting of a prime `p` in it is read off the character
`χ_d`, the Kronecker symbol. A field is norm-Euclidean if division with a remainder of smaller
norm is always possible. The narrow class group divides the fractional ideals by the principal
ideals with a generator of positive norm. The units of a real quadratic field are `±ε^k` for a
fundamental unit `ε`.

Not stated here: the factorization of a fundamental discriminant into prime discriminants and
the description of `χ_d` and of the norm character through them (not in Mathlib; a case
analysis on the `2` part), the list of the five norm-Euclidean imaginary quadratic fields (a
covering argument for each `d`), binary quadratic forms, their classes under `SL₂(ℤ)`, the
values they take, reduced forms with the algorithm that counts the class number, composition of
forms with its algorithm, reduced indefinite forms with their cycles and the cycle algorithm
(Mathlib has no binary quadratic forms), the relation `h⁺ = h` or `2h` by the sign of `N ε`
(it needs the exact sequence of the narrow class group), Legendre's theorem on
`ax² + by² + cz² = 0` (a lattice argument with many congruences), the genus characters with
the genus theorem and its corollaries (they rest on the forms and on Legendre's theorem),
Rabinowitsch's criterion (class number one for `d = 1 - 4q` and the splitting of small primes,
a long argument), and the theorem of Baker, Heegner and Stark on class number one (not in
Mathlib). Within the stated results the following parts are left out: the identification of
the fundamental discriminants with the discriminants of the quadratic fields, the link of the
values of `χ_d` with the splitting of primes, and, for the units, those of norm `-1`, the ring
`𝓞 K` when it is larger than `ℤ[√m]`, and the description of `ε` by the least `y`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open NumberField
open scoped nonZeroDivisors

namespace Math3.T2

/-- **Fundamental discriminant.** A fundamental discriminant is the discriminant of a quadratic
field. So it is an integer $d \neq 1$ of one of two kinds: $d \equiv 1 \pmod 4$ is squarefree,
or $d = 4m$ with $m$ squarefree and $m \equiv 2, 3 \pmod 4$.

In Lean: `d ≠ 1` and Mathlib's `Int.IsFundamentalDiscr d`, which allows `d = 1`. The theorem
`isFundamentalDiscrBook_iff` gives the two kinds. Partial: that these are the discriminants of
the quadratic fields is not shown here. -/
@[book "def:qfld-fundamental"]
abbrev IsFundamentalDiscrBook (d : ℤ) : Prop :=
  d ≠ 1 ∧ Int.IsFundamentalDiscr d

theorem isFundamentalDiscrBook_iff (d : ℤ) :
    IsFundamentalDiscrBook d ↔ d ≠ 1 ∧ ((d % 4 = 1 ∧ Squarefree d) ∨
      ∃ m : ℤ, d = 4 * m ∧ Squarefree m ∧ (m % 4 = 2 ∨ m % 4 = 3)) := by
  refine and_congr_right fun _ => Int.isFundamentalDiscr_iff_squarefree.trans
    (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨h0, hsq, hm⟩
    exact ⟨d / 4, by omega, hsq, hm⟩
  · rintro ⟨m, rfl, hsq, hm⟩
    have h4 : 4 * m / 4 = m := by omega
    rw [h4]
    exact ⟨by omega, hsq, hm⟩

/-- The value of the Kronecker symbol `χ_d` at the prime `2`: `0` for even `d`, `1` for
`d ≡ ±1 (mod 8)`, and `-1` for `d ≡ ±3 (mod 8)`. -/
def kroneckerTwoBook (d : ℤ) : ℤ :=
  if d % 2 = 0 then 0 else if d % 8 = 1 ∨ d % 8 = 7 then 1 else -1

/-- **Character of a quadratic field.** The character of a quadratic field with discriminant
$d$ is the function $\chi_d$ on the positive integers with $\chi_d(1) = 1$ and
$\chi_d(nn') = \chi_d(n)\chi_d(n')$ that has for primes $p$ the values $\chi_d(p) = 1$ if $p$
splits in $K$, $\chi_d(p) = -1$ if $p$ is inert, and $\chi_d(p) = 0$ if $p$ is ramified. It is
also called the Kronecker symbol of $d$.

In Lean: `n = 2^e m` with `m` odd is sent to `kroneckerTwoBook d ^ e` times the Jacobi symbol
`J(d | m)`. The theorem `kroneckerBook_spec` shows `χ_d(1) = 1`, the multiplicativity, the value
`J(d | p)` at an odd prime `p` and the value `kroneckerTwoBook d` at `2`. Partial: the values at
the primes are given by the Jacobi symbol and by the table at `2`, and their link with the
splitting of `p` in `K` is not shown here. -/
@[book "def:qfld-character"]
noncomputable def kroneckerBook (d : ℤ) (n : ℕ) : ℤ :=
  kroneckerTwoBook d ^ n.factorization 2 * jacobiSym d (n / 2 ^ n.factorization 2)

theorem kroneckerBook_mul (d : ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    kroneckerBook d (m * n) = kroneckerBook d m * kroneckerBook d n := by
  have hf : (m * n).factorization 2 = m.factorization 2 + n.factorization 2 := by
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
  have hdiv : m * n / 2 ^ (m * n).factorization 2 =
      m / 2 ^ m.factorization 2 * (n / 2 ^ n.factorization 2) := by
    rw [hf, pow_add, Nat.div_mul_div_comm (Nat.ordProj_dvd m 2) (Nat.ordProj_dvd n 2)]
  simp only [kroneckerBook]
  rw [hdiv, hf, pow_add, jacobiSym.mul_right' d (Nat.ordCompl_pos 2 hm).ne'
    (Nat.ordCompl_pos 2 hn).ne']
  ring

theorem kroneckerBook_spec (d : ℤ) :
    kroneckerBook d 1 = 1 ∧
      (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → kroneckerBook d (m * n) = kroneckerBook d m * kroneckerBook d n) ∧
      kroneckerBook d 2 = kroneckerTwoBook d ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → kroneckerBook d p = jacobiSym d p := by
  refine ⟨?_, fun m n hm hn => kroneckerBook_mul d hm hn, ?_, fun p hp hp2 => ?_⟩
  · simp [kroneckerBook, jacobiSym.one_right]
  · simp [kroneckerBook, Nat.prime_two.factorization_self, jacobiSym.one_right]
  · have h0 : p.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
    simp [kroneckerBook, h0]

/-- **Units of a real quadratic field.** Let $d > 0$ be a fundamental discriminant. There is a
least unit $\varepsilon > 1$ in $\mathcal{O}_K$, and every unit is $\pm\varepsilon^k$ with
exactly one $k \in \mathbb{Z}$. We have $\varepsilon = (x + y\sqrt d)/2$, where $y$ is the least
positive integer for which $dy^2 - 4$ or $dy^2 + 4$ is a square $x^2$. If both are squares,
which happens only for $d = 5$, then $x^2 = dy^2 - 4$.

In Lean: the statement is made for the group `Pell.Solution₁ d` of the solutions of
`x² - d y² = 1` for a positive integer `d` that is not a square, which are the units of norm `1`
of `ℤ[√d]`. The least unit `ε > 1` is the fundamental solution `a₁`, the one with the least
`x > 1`, and every solution is `±a₁^k` with exactly one `k`. Partial: the units of norm `-1`,
the ring `𝓞 K` when it is larger than `ℤ[√m]`, and the description of `ε` by the least `y` are
left out. -/
@[book "prop:qfld-units"]
theorem pell_units {d : ℤ} (h₀ : 0 < d) (hd : ¬IsSquare d) :
    ∃ a₁ : Pell.Solution₁ d, Pell.IsFundamental a₁ ∧
      ∀ a : Pell.Solution₁ d, ∃! k : ℤ, a = a₁ ^ k ∨ a = -a₁ ^ k := by
  obtain ⟨a₁, ha₁⟩ := Pell.IsFundamental.exists_of_not_isSquare h₀ hd
  refine ⟨a₁, ha₁, fun a => ?_⟩
  obtain ⟨n, hn⟩ := ha₁.eq_zpow_or_neg_zpow a
  have key : ∀ k l : ℤ, a₁ ^ k = a₁ ^ l → k = l := fun k l hkl => by
    have h1 : a₁ ^ (k - l) = 1 := by rw [zpow_sub, hkl, mul_inv_cancel]
    exact sub_eq_zero.mp ((ha₁.zpow_eq_one_iff _).mp h1)
  refine ⟨n, hn, fun m hm => ?_⟩
  rcases hn with hn | hn <;> rcases hm with hm | hm
  · exact key m n (hm.symm.trans hn)
  · exact absurd (hn.symm.trans hm) ha₁.zpow_ne_neg_zpow
  · exact absurd (hm.symm.trans hn) ha₁.zpow_ne_neg_zpow
  · exact key m n (neg_inj.mp (hm.symm.trans hn))

variable (K : Type*) [Field K] [NumberField K]

/-- **Norm-Euclidean field.** A quadratic field $K$ is a norm-Euclidean field if for all
$\alpha, \beta \in \mathcal{O}_K$ with $\beta \neq 0$ there are $\kappa, \rho \in \mathcal{O}_K$
with $\alpha = \kappa\beta + \rho$ and $\lvert \operatorname{N}(\rho) \rvert <
\lvert \operatorname{N}(\beta) \rvert$.

In Lean: the norm is `Algebra.norm ℤ` on `𝓞 K`, and the definition is made for any number
field `K`. -/
@[book "def:qfld-norm-euclidean"]
def IsNormEuclideanBook : Prop :=
  ∀ α β : 𝓞 K, β ≠ 0 → ∃ κ ρ : 𝓞 K, α = κ * β + ρ ∧
    |Algebra.norm ℤ ρ| < |Algebra.norm ℤ β|

/-- The subgroup of the elements `λ` of `K^×` with `N(λ) > 0`. -/
noncomputable def positiveNormUnitsBook : Subgroup Kˣ :=
  (Units.posSubgroup ℚ).comap (Units.map (Algebra.norm ℚ : K →* ℚ))

theorem mem_positiveNormUnitsBook (x : Kˣ) :
    x ∈ positiveNormUnitsBook K ↔ 0 < Algebra.norm ℚ (x : K) :=
  Iff.rfl

/-- **Narrow class group.** The narrow class group $\operatorname{Cl}^+(K)$ is the group of
nonzero fractional ideals of $\mathcal{O}_K$ modulo the group of the principal ideals
$\lambda\mathcal{O}_K$ with $\operatorname{N}(\lambda) > 0$. Its order is $h^+(d)$, and the
order of $\operatorname{Cl}(K)$ is $h(d)$, the class number.

In Lean: the nonzero fractional ideals are the invertible ones, `(FractionalIdeal (𝓞 K)⁰ K)ˣ`,
and the principal ideals `λ 𝓞 K` with `N(λ) > 0` are the image of `positiveNormUnitsBook K`
under `toPrincipalIdeal`. The definition is made for any number field `K`. -/
@[book "def:qfld-narrow"]
abbrev NarrowClassGroupBook : Type _ :=
  (FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ (positiveNormUnitsBook K).map (toPrincipalIdeal (𝓞 K) K)

end Math3.T2
