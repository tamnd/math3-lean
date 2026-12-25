/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.PythagoreanTriples
import Math3.T1.Ch08Pell

/-!
# T1 Chapter 9: Diophantine Equations

The statements of Chapter 9 of T1 Elementary Number Theory. A polynomial in `n` unknowns with
integer coefficients is Mathlib's `MvPolynomial (Fin n) ℤ`. Mathlib's `PythagoreanTriple x y z`
is the equation `x * x + y * y = z * z` in integers of any sign, and Fermat's last theorem is
Mathlib's `FermatLastTheorem`.

These statements are not stated here: `prop:dio-rational-circle`, `lem:dio-four-minus`,
Fermat's right triangle theorem `thm:dio-right-triangle`, `prop:dio-conic-line`, Legendre's
theorem `thm:dio-legendre`, `prop:dio-mordell-minus-two` and `prop:dio-lebesgue`.
-/

namespace Math3.T1

/-! ### Diophantine equations and Pythagorean triples -/

/-- A solution in integers of the Diophantine equation `f(x₁, …, xₙ) = 0`, for a polynomial `f`
with integer coefficients. -/
@[book "def:dio-diophantine"]
def IsDiophantineSolutionBook {n : ℕ} (f : MvPolynomial (Fin n) ℤ) (x : Fin n → ℤ) : Prop :=
  MvPolynomial.eval x f = 0

/-- A Pythagorean triple is a triple `(a, b, c)` of positive integers with `a^2 + b^2 = c^2`. -/
@[book "def:dio-pythagorean-triple"]
def IsPythagoreanTripleBook (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2

/-- A Pythagorean triple `(a, b, c)` is primitive if `gcd(a, b) = 1`. -/
@[book "def:dio-primitive"]
def IsPrimitiveTripleBook (a b c : ℕ) : Prop :=
  IsPythagoreanTripleBook a b c ∧ Nat.gcd a b = 1

/-- **Theorem (the primitive triples).** The primitive Pythagorean triples `(a, b, c)` with `b`
even are exactly `a = m^2 - n^2`, `b = 2mn` and `c = m^2 + n^2`, where `m > n > 0` are coprime
integers of opposite parity.

In Lean: the triple is in `ℤ`, with `a, b, c > 0`. The claim that different pairs give
different triples is `primitive_triples_unique`. From Mathlib's
`PythagoreanTriple.coprime_classification'` and `PythagoreanTriple.coprime_classification`. -/
@[book "thm:dio-pythagorean"]
theorem primitive_triples {a b c : ℤ} :
    (0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ Int.gcd a b = 1 ∧ Even b) ↔
      ∃ m n : ℤ, 0 < n ∧ n < m ∧ Int.gcd m n = 1 ∧
        (m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) ∧
        a = m ^ 2 - n ^ 2 ∧ b = 2 * m * n ∧ c = m ^ 2 + n ^ 2 := by
  constructor
  · rintro ⟨ha, hb, hc, h, hg, hev⟩
    have hx : a % 2 = 1 := by
      by_contra hne
      have h2a : (2 : ℤ) ∣ a := by omega
      have h2 := (Int.isCoprime_iff_gcd_eq_one.2 hg).isUnit_of_dvd' h2a (even_iff_two_dvd.1 hev)
      rcases Int.isUnit_iff.1 h2 with h2 | h2 <;> omega
    have hpt : PythagoreanTriple a b c := by
      unfold PythagoreanTriple; linear_combination h
    obtain ⟨m, n, rfl, rfl, rfl, hgmn, hpar, hm⟩ :=
      PythagoreanTriple.coprime_classification' hpt hg hx hc
    have hmn : 0 < m * n := by linarith
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hmn with ⟨hm0, hn0⟩ | ⟨hm0, -⟩
    · refine ⟨m, n, hn0, ?_, hgmn, hpar, rfl, rfl, rfl⟩
      by_contra hle
      rw [not_lt] at hle
      nlinarith
    · omega
  · rintro ⟨m, n, hn, hmn, hg, hpar, rfl, rfl, rfl⟩
    have hm0 : 0 < m := hn.trans hmn
    refine ⟨by nlinarith, by positivity, by positivity, by ring, ?_, ⟨m * n, by ring⟩⟩
    exact (PythagoreanTriple.coprime_classification.2
      ⟨m, n, Or.inl ⟨rfl, rfl⟩, Or.inl rfl, hg, hpar⟩).2

/-- Different pairs `(m, n)` with `m > n > 0` give different triples
`(m^2 - n^2, 2mn, m^2 + n^2)`: already `a` and `c` fix `m` and `n`. -/
@[book "thm:dio-pythagorean"]
theorem primitive_triples_unique {m n m' n' : ℤ} (hn : 0 < n) (hm : n < m) (hn' : 0 < n')
    (hm' : n' < m') (ha : m ^ 2 - n ^ 2 = m' ^ 2 - n' ^ 2) (hc : m ^ 2 + n ^ 2 = m' ^ 2 + n' ^ 2) :
    m = m' ∧ n = n' :=
  ⟨(pow_left_inj₀ (by omega) (by omega) two_ne_zero).1 (by linarith),
    (pow_left_inj₀ (by omega) (by omega) two_ne_zero).1 (by linarith)⟩

/-! ### Descent -/

/-- **Proposition (the principle of descent).** Let `h` assign a natural number to each solution
in `S`. If for every `s ∈ S` there is `s' ∈ S` with `h(s') < h(s)`, then `S` is empty. -/
@[book "prop:dio-descent"]
theorem descent {α : Type*} {S : Set α} (h : α → ℕ) (hS : ∀ s ∈ S, ∃ s' ∈ S, h s' < h s) :
    S = ∅ :=
  Set.eq_empty_of_forall_notMem fun s =>
    (InvImage.wf h wellFounded_lt).induction (C := fun s => s ∉ S) s fun s ih hs => by
      obtain ⟨s', hs', hlt⟩ := hS s hs
      exact ih s' hlt hs'

/-- **Theorem (Fermat).** `x^4 + y^4 = z^2` has no solution with `x` and `y` not zero.

In Lean: Mathlib's `not_fermat_42`. -/
@[book "thm:dio-fermat-four"]
theorem fermat_four {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) : x ^ 4 + y ^ 4 ≠ z ^ 2 :=
  not_fermat_42 hx hy

/-- **Proposition (Fermat's last theorem for `n = 4`).** `x^n + y^n = z^n` has no solution in
positive integers when `4 ∣ n`.

In Lean: Mathlib's `fermatLastTheoremFour` and `FermatLastTheoremFor.mono`. -/
@[book "prop:dio-flt4"]
theorem flt_four_dvd {n : ℕ} (hn : 4 ∣ n) : FermatLastTheoremFor n :=
  fermatLastTheoremFour.mono hn

/-- Fermat's last theorem: for every `n ≥ 3`, `x^n + y^n = z^n` has no solution in positive
integers.

In Lean: Mathlib's `FermatLastTheorem`, a statement and not a theorem. -/
@[book "def:dio-flt"]
abbrev FermatLastTheoremBook : Prop :=
  FermatLastTheorem

end Math3.T1
