/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Hurwitz
import Math3.T1.Ch06SumsOfSquares

/-!
# T1 Chapter 7: Continued Fractions

The statements of Chapter 7 of T1 Elementary Number Theory. The expansion of a real number `x`
is Mathlib's `GenContFract.of x`, a generalized continued fraction whose partial numerators are
all `1`. Its `n`-th numerator `p_n`, denominator `q_n` and convergent `p_n / q_n` are
`(GenContFract.of x).nums n`, `.dens n` and `.convs n`. Mathlib also has the convergents as
rational numbers, `Real.convergent x n`, and `Real.convs_eq_convergent` shows that the two agree.
Mathlib counts from `0`, so its `nums n` and `dens n` are the `p_n` and `q_n` of the book.

These statements are not stated here: the part of `prop:cfr-rational-finite` on the two
expansions, `thm:cfr-recurrence` (only the recurrences for `p_n` and `q_n` are stated), the
second identity of `prop:cfr-determinant` and the gcd, `thm:cfr-error` (only the upper bound
`1 / (q_n q_{n+1})` is stated), `prop:cfr-alternating`, `thm:cfr-best-approximation`, the part
of `prop:cfr-hurwitz` on the golden ratio, `prop:cfr-euler-periodic`, `prop:cfr-sqrt-algorithm`,
Lagrange's theorem `thm:cfr-lagrange-periodic`, Galois's theorem `prop:cfr-galois` and the
Gauss-Kuzmin law `prop:cfr-gauss-kuzmin`.
-/

namespace Math3.T1

open GenContFract

/-! ### Expansions and convergents -/

/-- The value of the continued fraction `[a₀; a₁, …, aₙ]`, by recursion on `n`:
`[a₀] = a₀` and `[a₀; a₁, …, aₙ] = a₀ + 1 / [a₁; …, aₙ]`. The list holds `a₁, …, aₙ`. -/
@[book "def:cfr-continued-fraction"]
noncomputable def cfValueBook : ℝ → List ℝ → ℝ
  | a, [] => a
  | a, b :: l => a + (cfValueBook b l)⁻¹

/-- The partial quotient `a_k` of `x`, or `none` when the expansion has stopped before `k`.

In Lean: the integer parts in Mathlib's `GenContFract.IntFractPair.stream`, which holds the pairs
`(a_k, x_k - a_k)`. -/
@[book "def:cfr-partial-quotient"]
noncomputable def partialQuotientBook (x : ℝ) (k : ℕ) : Option ℤ :=
  (IntFractPair.stream x k).map IntFractPair.b

/-- **Proposition (finite expansions are the rationals).** The expansion of a real number `x`
stops if and only if `x` is rational.

In Lean: Mathlib's `GenContFract.terminates_iff_rat`.

Partial: The claim that a rational number has exactly two expansions as a finite simple
continued fraction, and the form `[a₀; a₁, …, aₙ - 1, 1]` of the second one, are left out. -/
@[book "prop:cfr-rational-finite"]
theorem terminates_iff_rational (x : ℝ) : (GenContFract.of x).Terminates ↔ ∃ q : ℚ, x = q :=
  terminates_iff_rat x

/-- The `n`-th convergent `c_n = [a₀; a₁, …, aₙ]` of `x`, as a rational number.

In Lean: Mathlib's `Real.convergent`. -/
@[book "def:cfr-convergent"]
noncomputable abbrev convergentBook (x : ℝ) (n : ℕ) : ℚ :=
  x.convergent n

/-- The recurrence for the numerators: `p_n = a_n p_{n-1} + p_{n-2}`.

In Lean: Mathlib's `GenContFract.nums_recurrence`, for a generalized continued fraction with the
partial numerator `gp.a` (which is `1` for an expansion) and the partial denominator `gp.b`. -/
theorem nums_recurrence_book {K : Type*} [DivisionRing K] {g : GenContFract K} {n : ℕ}
    {gp : Pair K} {p₀ p₁ : K} (hs : g.s.get? (n + 1) = some gp) (h₀ : g.nums n = p₀)
    (h₁ : g.nums (n + 1) = p₁) : g.nums (n + 2) = gp.b * p₁ + gp.a * p₀ :=
  nums_recurrence hs h₀ h₁

/-- The recurrence for the denominators: `q_n = a_n q_{n-1} + q_{n-2}`.

In Lean: Mathlib's `GenContFract.dens_recurrence`. -/
theorem dens_recurrence_book {K : Type*} [DivisionRing K] {g : GenContFract K} {n : ℕ}
    {gp : Pair K} {q₀ q₁ : K} (hs : g.s.get? (n + 1) = some gp) (h₀ : g.dens n = q₀)
    (h₁ : g.dens (n + 1) = q₁) : g.dens (n + 2) = gp.b * q₁ + gp.a * q₀ :=
  dens_recurrence hs h₀ h₁

/-- **Proposition (the determinant identity).** `p_n q_{n+1} - q_n p_{n+1} = (-1)^(n+1)` while
the expansion goes on at `n`.

In Lean: Mathlib's `SimpContFract.determinant`.

Partial: The second identity `p_n q_{n-2} - p_{n-2} q_n = (-1)^n a_n`, the claim
`gcd(p_n, q_n) = 1` for integer `a_n`, and the formula for `p_n / q_n - p_{n-1} / q_{n-1}` are
left out. -/
@[book "prop:cfr-determinant"]
theorem determinant_book (x : ℝ) {n : ℕ} (h : ¬ (GenContFract.of x).TerminatedAt n) :
    (GenContFract.of x).nums n * (GenContFract.of x).dens (n + 1) -
      (GenContFract.of x).dens n * (GenContFract.of x).nums (n + 1) = (-1) ^ (n + 1) :=
  (SimpContFract.of x).determinant h

/-- An upper bound for the error of a convergent: `|x - p_n / q_n| ≤ 1 / (q_n q_{n+1})` while
the expansion goes on at `n`.

In Lean: Mathlib's `GenContFract.abs_sub_convs_le`. -/
theorem abs_sub_convs_le_book (x : ℝ) {n : ℕ} (h : ¬ (GenContFract.of x).TerminatedAt n) :
    |x - (GenContFract.of x).convs n| ≤
      1 / ((GenContFract.of x).dens n * (GenContFract.of x).dens (n + 1)) :=
  abs_sub_convs_le h

/-! ### Approximation -/

/-- A fraction `p / q` with `q ≥ 1` is a best approximation of `x` if `|q' x - p'| > |q x - p|`
for every other fraction `p' / q'` with `1 ≤ q' ≤ q`. -/
@[book "def:cfr-best-approximation"]
def IsBestApproxBook (x : ℝ) (p q : ℤ) : Prop :=
  1 ≤ q ∧ ∀ p' q' : ℤ, 1 ≤ q' → q' ≤ q → (p' : ℚ) / q' ≠ (p : ℚ) / q →
    |(q : ℝ) * x - p| < |(q' : ℝ) * x - p'|

/-- **Proposition (Dirichlet's approximation theorem).** For each `N ≥ 1` there are integers `p`
and `q` with `1 ≤ q ≤ N` and `|q x - p| ≤ 1 / (N + 1)`.

In Lean: Mathlib's `Real.exists_int_int_abs_mul_sub_le`, with the bound `1 / (N + 1) < 1 / N`
and for every real `x`. -/
@[book "prop:cfr-dirichlet"]
theorem dirichlet_approx (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ p q : ℤ, 0 < q ∧ q ≤ N ∧ |(q : ℝ) * x - p| ≤ 1 / (N + 1) :=
  Real.exists_int_int_abs_mul_sub_le x hN

/-- **Proposition (Dirichlet, second part).** An irrational `x` has infinitely many fractions
`p / q` with `|x - p / q| < 1 / q^2`.

In Lean: Mathlib's `Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational`. -/
@[book "prop:cfr-dirichlet"]
theorem infinite_good_approx {x : ℝ} (hx : Irrational x) :
    {q : ℚ | |x - q| < 1 / (q.den : ℝ) ^ 2}.Infinite :=
  Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx

/-- **Theorem (Legendre's criterion).** If `|x - q| < 1 / (2 d^2)` for a fraction `q` with the
denominator `d`, then `q` is a convergent of `x`.

In Lean: Mathlib's `Real.exists_rat_eq_convergent`, which also holds for rational `x`. -/
@[book "thm:cfr-legendre-criterion"]
theorem legendre_criterion {x : ℝ} {q : ℚ} (h : |x - q| < 1 / (2 * (q.den : ℝ) ^ 2)) :
    ∃ n, q = convergentBook x n :=
  Real.exists_rat_eq_convergent h

/-- **Proposition (Hurwitz's theorem).** An irrational `x` has infinitely many fractions `p / q`
with `|x - p / q| < 1 / (√5 q^2)`.

In Lean: Mathlib's `Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational`.

Partial: That for the golden ratio `φ` no larger constant can take the place of `√5` is left out. -/
@[book "prop:cfr-hurwitz"]
theorem hurwitz {x : ℝ} (hx : Irrational x) :
    {q : ℚ | |x - q| < 1 / (√5 * (q.den : ℝ) ^ 2)}.Infinite :=
  Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational hx

/-! ### Quadratic irrationals -/

/-- A quadratic irrational is an irrational real number `x` with `A x^2 + B x + C = 0` for some
integers `A`, `B` and `C`, not all `0`. -/
@[book "def:cfr-quadratic-irrational"]
def IsQuadIrrationalBook (x : ℝ) : Prop :=
  Irrational x ∧ ∃ A B C : ℤ, (A, B, C) ≠ (0, 0, 0) ∧ A * x ^ 2 + B * x + C = 0

end Math3.T1
