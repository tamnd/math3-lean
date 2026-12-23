/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Relrank
import Mathlib.NumberTheory.Fermat
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.ComputeDegree
import Math3.Core

/-!
# A5 Galois Theory, Chapter 3: constructions with ruler and compass

This file states the chapter on ruler and compass. It covers:

* constructible numbers and towers of quadratic extensions;
* the cubics of $\cos 20^\circ$ and of $\cos(2\pi/7)$, and the value of $\cos 72^\circ$;
* the degree of a root of unity of prime power order, and Fermat primes.

Not stated here: the theorems that link constructible numbers to towers of square roots, and so
Wantzel's theorem, the cube, the trisection, the squaring of the circle and the polygons. The
handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Polynomial Module Real

namespace Math3.A5

/-- The point `z` lies on the line through `a` and `b`. -/
def IsOnLineBook (a b z : ℂ) : Prop :=
  ∃ t : ℝ, z = a + t * (b - a)

/-- A set of points is closed under the steps of ruler and compass: it holds the points where two
distinct lines meet, where a line meets a circle, and where two circles with distinct centres
meet. Each line passes through two distinct points of the set, and each circle has its centre in
the set and a radius that is the distance between two points of the set. -/
def IsClosedUnderStepsBook (S : Set ℂ) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ z : ℂ, a ≠ b → c ≠ d →
    ¬ (IsOnLineBook a b c ∧ IsOnLineBook a b d) →
    IsOnLineBook a b z → IsOnLineBook c d z → z ∈ S) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S, ∀ z : ℂ, a ≠ b →
    IsOnLineBook a b z → ‖z - c‖ = ‖d - e‖ → z ∈ S) ∧
  (∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S, ∀ c' ∈ S, ∀ d' ∈ S, ∀ e' ∈ S, ∀ z : ℂ, c ≠ c' →
    ‖z - c‖ = ‖d - e‖ → ‖z - c'‖ = ‖d' - e'‖ → z ∈ S)

/-- **Constructible number.** A complex number $z$ is a constructible number when the point $z$
can be reached from the points 0 and 1 by finitely many steps with ruler and compass. A real
number is constructible when it is constructible as a complex number.

In Lean: `z` lies in every set of points that holds 0 and 1 and is closed under the steps of
ruler and compass, `IsClosedUnderStepsBook`. The smallest such set is the set of points that
finitely many steps reach. -/
@[book "def:rcc-constructible-number"]
def IsConstructibleBook (z : ℂ) : Prop :=
  ∀ S : Set ℂ, 0 ∈ S → 1 ∈ S → IsClosedUnderStepsBook S → z ∈ S

/-- A real number is constructible when it is constructible as a complex number. -/
@[book "def:rcc-constructible-number"]
def IsConstructibleRealBook (x : ℝ) : Prop :=
  IsConstructibleBook (x : ℂ)

/-- **Tower of quadratic extensions.** A tower of quadratic extensions is a chain of subfields of
$\mathbb{C}$, $\mathbb{Q} = K_0 \subset K_1 \subset \dots \subset K_n$, with
$[K_i : K_{i-1}] = 2$ for $i = 1, \dots, n$. By the tower law, $[K_n : \mathbb{Q}] = 2^n$.

In Lean: a chain of intermediate fields of `ℂ` over `ℚ` with `K 0 = ⊥` and relative degree
`IntermediateField.relfinrank` equal to 2 at each step. The theorem `rcc_quadratic_tower` gives
the degree $2^n$. -/
@[book "def:rcc-quadratic-tower"]
def IsQuadraticTowerBook {n : ℕ} (K : Fin (n + 1) → IntermediateField ℚ ℂ) : Prop :=
  K 0 = ⊥ ∧ ∀ i : Fin n, K i.castSucc ≤ K i.succ ∧
    IntermediateField.relfinrank (K i.castSucc) (K i.succ) = 2

/-- The top of a tower of quadratic extensions of length `n` has degree $2^n$ over `ℚ`. -/
theorem rcc_quadratic_tower {n : ℕ} (K : Fin (n + 1) → IntermediateField ℚ ℂ)
    (hK : IsQuadraticTowerBook K) : finrank ℚ (K (Fin.last n)) = 2 ^ n := by
  have key : ∀ i : ℕ, (hi : i ≤ n) → finrank ℚ (K ⟨i, Nat.lt_succ_of_le hi⟩) = 2 ^ i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Fin.zero_eta, hK.1, IntermediateField.finrank_bot, pow_zero]
    | succ i ih =>
      intro hi
      obtain ⟨hle, h2⟩ := hK.2 ⟨i, hi⟩
      have h := IntermediateField.finrank_bot_mul_relfinrank hle
      rw [h2] at h
      change finrank ℚ (K (Fin.succ ⟨i, hi⟩)) = 2 ^ (i + 1)
      rw [← h, pow_succ]
      exact congrArg (· * 2) (ih (Nat.le_of_succ_le hi))
  exact key n le_rfl

/-- A rational root of a monic integer polynomial is an integer that divides the constant
term. -/
theorem rat_root_int {q : ℤ[X]} (hq : q.Monic) {x : ℚ} (hx : aeval x q = 0) :
    ∃ n : ℤ, x = n ∧ n ∣ q.coeff 0 := by
  obtain ⟨n, rfl, hn⟩ := exists_integer_of_is_root_of_monic hq hx
  exact ⟨n, by simp, hn⟩

/-- A real number and its double have minimal polynomials of the same degree over `ℚ`. -/
theorem natDegree_minpoly_two_mul {x : ℝ} (hx : IsIntegral ℚ (2 * x)) :
    (minpoly ℚ x).natDegree = (minpoly ℚ (2 * x)).natDegree := by
  have hx' : IsIntegral ℚ x := by
    have e : x = algebraMap ℚ ℝ (1 / 2) * (2 * x) := by
      rw [show algebraMap ℚ ℝ (1 / 2) = 1 / 2 by norm_num]
      ring
    rw [e]
    exact isIntegral_algebraMap.mul hx
  have heq : IntermediateField.adjoin ℚ {x} = IntermediateField.adjoin ℚ {2 * x} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      have h2 : (2 : ℝ) ∈ IntermediateField.adjoin ℚ {2 * x} := by
        exact_mod_cast natCast_mem (IntermediateField.adjoin ℚ {2 * x}) 2
      have := mul_mem (inv_mem h2) (IntermediateField.mem_adjoin_simple_self ℚ (2 * x))
      rwa [← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul] at this
    · rw [IntermediateField.adjoin_simple_le_iff]
      have h2 : (2 : ℝ) ∈ IntermediateField.adjoin ℚ {x} := by
        exact_mod_cast natCast_mem (IntermediateField.adjoin ℚ {x}) 2
      exact mul_mem h2 (IntermediateField.mem_adjoin_simple_self ℚ x)
  rw [← IntermediateField.adjoin.finrank hx', ← IntermediateField.adjoin.finrank hx, heq]

/-- The cubic $x^3 - 3x - 1$ is irreducible over `ℚ`. -/
theorem irreducible_cubic_cos20 : Irreducible (X ^ 3 - C 3 * X - 1 : ℚ[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show natDegree (X ^ 3 - C 3 * X - 1 : ℚ[X]) = 3 by compute_degree!]
    decide
  · intro x hx
    have hq : (X ^ 3 - 3 * X - 1 : ℤ[X]).Monic := by monicity!
    have hx' : aeval x (X ^ 3 - 3 * X - 1 : ℤ[X]) = 0 := by
      simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hx
      simp only [map_sub, map_pow, aeval_X, map_mul, map_ofNat, map_one]
      exact hx
    obtain ⟨n, rfl, hn⟩ := rat_root_int hq hx'
    have hc : (X ^ 3 - 3 * X - 1 : ℤ[X]).coeff 0 = -1 := by simp
    rw [hc, dvd_neg] at hn
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hn) with rfl | rfl <;> norm_num [IsRoot] at hx

/-- **The cosine of 20 degrees.** The number $x = 2\cos 20^\circ$ is a root of $x^3 - 3x - 1$,
and this polynomial is irreducible over $\mathbb{Q}$. So $\cos 20^\circ$ has degree 3 over
$\mathbb{Q}$.

In Lean: the root comes from `Real.cos_three_mul` and `Real.cos_pi_div_three`, the
irreducibility from the rational root test `exists_integer_of_is_root_of_monic`, and the degree
from `minpoly.eq_of_irreducible_of_monic`. -/
@[book "prop:rcc-cos20"]
theorem rcc_cos20 :
    aeval (2 * cos (π / 9)) (X ^ 3 - C 3 * X - 1 : ℚ[X]) = 0 ∧
      Irreducible (X ^ 3 - C 3 * X - 1 : ℚ[X]) ∧ (minpoly ℚ (cos (π / 9))).natDegree = 3 := by
  have hroot : aeval (2 * cos (π / 9)) (X ^ 3 - C 3 * X - 1 : ℚ[X]) = 0 := by
    have h := Real.cos_three_mul (π / 9)
    rw [show 3 * (π / 9) = π / 3 by ring, Real.cos_pi_div_three] at h
    simp only [map_sub, map_pow, aeval_X, map_mul, aeval_C, map_one, eq_ratCast, Rat.cast_ofNat]
    linear_combination (-2 : ℝ) * h
  have hirr := irreducible_cubic_cos20
  have hmon : (X ^ 3 - C 3 * X - 1 : ℚ[X]).Monic := by monicity!
  refine ⟨hroot, hirr, ?_⟩
  rw [natDegree_minpoly_two_mul ⟨_, hmon, hroot⟩,
    ← minpoly.eq_of_irreducible_of_monic hirr hroot hmon]
  compute_degree!

/-- The cubic $x^3 + x^2 - 2x - 1$ is irreducible over `ℚ`. -/
theorem irreducible_cubic_heptagon : Irreducible (X ^ 3 + X ^ 2 - C 2 * X - 1 : ℚ[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show natDegree (X ^ 3 + X ^ 2 - C 2 * X - 1 : ℚ[X]) = 3 by compute_degree!]
    decide
  · intro x hx
    have hq : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℤ[X]).Monic := by monicity!
    have hx' : aeval x (X ^ 3 + X ^ 2 - 2 * X - 1 : ℤ[X]) = 0 := by
      simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hx
      simp only [map_sub, map_add, map_pow, aeval_X, map_mul, map_ofNat, map_one]
      exact hx
    obtain ⟨n, rfl, hn⟩ := rat_root_int hq hx'
    have hc : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℤ[X]).coeff 0 = -1 := by simp
    rw [hc, dvd_neg] at hn
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hn) with rfl | rfl <;> norm_num [IsRoot] at hx

/-- **The heptagon is not constructible.** The number $2\cos(2\pi/7)$ is a root of
$x^3 + x^2 - 2x - 1$, which is irreducible over $\mathbb{Q}$. So $\cos(2\pi/7)$ has degree 3,
and the regular heptagon is not constructible.

In Lean: the root comes from $\cos 3\theta = \cos 4\theta$ for $\theta = 2\pi/7$ and from
$\cos\theta \ne 1$, the irreducibility from the rational root test, and the degree from
`minpoly.eq_of_irreducible_of_monic`.
Partial: The last step, that the regular heptagon is not constructible, is left out. -/
@[book "prop:rcc-heptagon"]
theorem rcc_heptagon :
    aeval (2 * cos (2 * π / 7)) (X ^ 3 + X ^ 2 - C 2 * X - 1 : ℚ[X]) = 0 ∧
      Irreducible (X ^ 3 + X ^ 2 - C 2 * X - 1 : ℚ[X]) ∧
      (minpoly ℚ (cos (2 * π / 7))).natDegree = 3 := by
  have h3 := Real.cos_three_mul (2 * π / 7)
  have h4 : cos (4 * (2 * π / 7)) = cos (3 * (2 * π / 7)) := by
    rw [← Real.cos_two_pi_sub (3 * (2 * π / 7))]
    congr 1
    ring
  have h4' : cos (4 * (2 * π / 7)) = 2 * (2 * cos (2 * π / 7) ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * (2 * π / 7) = 2 * (2 * (2 * π / 7)) by ring, Real.cos_two_mul,
      Real.cos_two_mul]
  set c := cos (2 * π / 7) with hcdef
  have hc1 : c ≠ 1 := by
    have : cos (2 * π / 7) < cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos])
        (by positivity)
    rw [Real.cos_zero] at this
    exact this.ne
  have hpoly : 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 = 0 := by
    have hprod : (c - 1) * (8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1) = 0 := by
      linear_combination h4'.symm.trans (h4.trans h3)
    rcases mul_eq_zero.mp hprod with h | h
    · exact absurd (sub_eq_zero.mp h) hc1
    · exact h
  have hroot : aeval (2 * c) (X ^ 3 + X ^ 2 - C 2 * X - 1 : ℚ[X]) = 0 := by
    simp only [map_sub, map_add, map_pow, aeval_X, map_mul, aeval_C, map_one, eq_ratCast,
      Rat.cast_ofNat]
    linear_combination hpoly
  have hirr := irreducible_cubic_heptagon
  have hmon : (X ^ 3 + X ^ 2 - C 2 * X - 1 : ℚ[X]).Monic := by monicity!
  refine ⟨hroot, hirr, ?_⟩
  rw [natDegree_minpoly_two_mul ⟨_, hmon, hroot⟩,
    ← minpoly.eq_of_irreducible_of_monic hirr hroot hmon]
  compute_degree!

/-- **The cosine of 72 degrees.** $\cos 72^\circ = \frac{\sqrt 5 - 1}{4}$. So the regular
pentagon is constructible.

In Lean: from `Real.cos_pi_div_five` and `Real.cos_two_mul`.
Partial: The last step, that the regular pentagon is constructible, is left out. -/
@[book "prop:rcc-pentagon"]
theorem rcc_pentagon : cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  linear_combination (1 / 8 : ℝ) * h5

/-- **The degree of a root of unity of prime power order.** Let $p$ be a prime, $a \geq 1$, and
$\zeta = e^{2\pi i/p^a}$. Then $\zeta$ has degree $p^{a-1}(p - 1)$ over $\mathbb{Q}$.

In Lean: the minimal polynomial of `ζ` is the cyclotomic polynomial,
`Polynomial.cyclotomic_eq_minpoly_rat`, whose degree is the totient, and
`Nat.totient_prime_pow`. -/
@[book "lem:rcc-prime-power"]
theorem rcc_prime_power {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : 1 ≤ a) :
    (minpoly ℚ (Complex.exp (2 * π * Complex.I / ((p ^ a : ℕ) : ℂ)))).natDegree =
      p ^ (a - 1) * (p - 1) := by
  have hpos : 0 < p ^ a := pow_pos hp.pos a
  have hζ := Complex.isPrimitiveRoot_exp (p ^ a) hpos.ne'
  rw [← cyclotomic_eq_minpoly_rat hζ hpos, natDegree_cyclotomic, Nat.totient_prime_pow hp ha]

/-- **Fermat prime.** A Fermat prime is a prime number of the form $2^{2^k} + 1$ with
$k \geq 0$.

In Lean: a prime that is a Fermat number `Nat.fermatNumber k`, see `rcc_fermat_prime`. -/
@[book "def:rcc-fermat-prime"]
def IsFermatPrimeBook (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, p = 2 ^ 2 ^ k + 1

/-- The Fermat primes are the primes among Mathlib's Fermat numbers. -/
theorem rcc_fermat_prime (p : ℕ) :
    IsFermatPrimeBook p ↔ p.Prime ∧ ∃ k : ℕ, p = Nat.fermatNumber k :=
  Iff.rfl

end Math3.A5
