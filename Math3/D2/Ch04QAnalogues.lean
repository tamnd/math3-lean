/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.LinearCombination
import Math3.Core

/-!
# D2 Chapter 4: q-Analogues

The statements of Chapter 4 of D2 Combinatorics. The q-integers, the q-factorials and the Gaussian
binomial coefficients are polynomials in `q` with integer coefficients, that is elements of `ℤ[X]`
with `X` in the place of `q`. To put a value `q` from a commutative ring into a polynomial `p`, we
write `Polynomial.aeval q p`.

These statements are not stated here: the inversions of words `thm:qan-inversions-of-words`, the
degree and the coefficients of `prop:qan-polynomial`, the symmetry `prop:qan-symmetry`, unimodality
`thm:qan-unimodal`, the partitions in a box (`thm:qan-partitions-in-box`, `cor:qan-box-limit`),
the q-Vandermonde identity `thm:qan-q-vandermonde`, the count of subspaces
`thm:qan-subspace-count`, the reduced echelon forms `prop:qan-rref-cells`, the series
`prop:qan-negative-q-binomial` and `thm:qan-euler-infinite`, the maximal chains
`thm:qan-maximal-chains`, and the q-multinomial coefficients (`def:qan-q-multinomial`,
`prop:qan-multinomial-meaning`).
-/

namespace Math3.D2

open Finset Polynomial
open scoped Nat

/-! ### q-integers, q-factorials and Gaussian binomial coefficients -/

/-- For `n ≥ 0`, the q-integer is `[n]_q = 1 + q + ⋯ + q^{n-1}`, with `[0]_q = 0`. -/
@[book "def:qan-q-integer"]
noncomputable def qIntBook (n : ℕ) : ℤ[X] :=
  ∑ i ∈ range n, X ^ i

/-- For `n ≥ 0`, the q-factorial is `[n]_q! = [1]_q [2]_q ⋯ [n]_q`, with `[0]_q! = 1`. -/
@[book "def:qan-q-factorial"]
noncomputable def qFactBook (n : ℕ) : ℤ[X] :=
  ∏ i ∈ range n, qIntBook (i + 1)

/-- For `0 ≤ k ≤ n`, the Gaussian binomial coefficient is `[n]_q! / ([k]_q! [n - k]_q!)`, and it is
`0` for `k > n`.

In Lean: the polynomial is defined by the first rule of Pascal `thm:qan-pascal`, from the values
at `k = 0` and at `n = 0`. Then `[k]_q! [n - k]_q! · gaussBook n k = [n]_q!` for `k ≤ n`
(`qFactBook_mul_gaussBook`), which is the formula of the book, and `gaussBook n k = 0` for `k > n`
(`gaussBook_eq_zero_of_lt`). -/
@[book "def:qan-gaussian-binomial"]
noncomputable def gaussBook : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gaussBook n k + X ^ (k + 1) * gaussBook n (k + 1)

/-- `C(n, 0)_q = 1`. -/
theorem gaussBook_zero_right (n : ℕ) : gaussBook n 0 = 1 := by
  cases n <;> rfl

/-- `C(0, k + 1)_q = 0`. -/
theorem gaussBook_zero_succ (k : ℕ) : gaussBook 0 (k + 1) = 0 :=
  rfl

/-- The first rule of Pascal, which is the definition of `gaussBook`. -/
theorem gaussBook_succ_succ (n k : ℕ) :
    gaussBook (n + 1) (k + 1) = gaussBook n k + X ^ (k + 1) * gaussBook n (k + 1) :=
  rfl

/-- `C(n, k)_q = 0` for `k > n`. -/
theorem gaussBook_eq_zero_of_lt (n k : ℕ) (h : n < k) : gaussBook n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rfl
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [gaussBook_succ_succ, ih k (by omega), ih (k + 1) (by omega), mul_zero, add_zero]

/-- `[n + 1]_q = [n]_q + q^n`. -/
theorem qIntBook_succ (n : ℕ) : qIntBook (n + 1) = qIntBook n + X ^ n := by
  rw [qIntBook, qIntBook, Finset.sum_range_succ]

/-- `[a + b]_q = [a]_q + q^a [b]_q`. -/
theorem qIntBook_add (a b : ℕ) : qIntBook (a + b) = qIntBook a + X ^ a * qIntBook b := by
  rw [qIntBook, qIntBook, qIntBook, Finset.sum_range_add, Finset.mul_sum]
  simp only [pow_add]

/-- `[0]_q! = 1`. -/
theorem qFactBook_zero : qFactBook 0 = 1 := by
  rw [qFactBook, Finset.prod_range_zero]

/-- `[n + 1]_q! = [n]_q! [n + 1]_q`. -/
theorem qFactBook_succ (n : ℕ) : qFactBook (n + 1) = qFactBook n * qIntBook (n + 1) := by
  rw [qFactBook, qFactBook, Finset.prod_range_succ]

/-- `C(n, 1)_q = [n]_q`. -/
theorem gaussBook_one (n : ℕ) : gaussBook n 1 = qIntBook n := by
  induction n with
  | zero => rw [gaussBook_zero_succ, qIntBook, Finset.sum_range_zero]
  | succ n ih =>
    have h := gaussBook_succ_succ n 0
    have h1 : qIntBook 1 = 1 := by
      rw [qIntBook, Finset.sum_range_one, pow_zero]
    simp only [zero_add] at h
    rw [h, gaussBook_zero_right, ih, add_comm n 1, qIntBook_add, h1, pow_one]

/-- The formula of the book: `[k]_q! [n - k]_q! · C(n, k)_q = [n]_q!` for `k ≤ n`. -/
theorem qFactBook_mul_gaussBook (n k : ℕ) (hk : k ≤ n) :
    qFactBook k * qFactBook (n - k) * gaussBook n k = qFactBook n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [gaussBook_zero_right, qFactBook_zero, mul_one, mul_one]
  | succ n ih =>
    cases k with
    | zero => rw [gaussBook_zero_right, qFactBook_zero, Nat.sub_zero, one_mul, mul_one]
    | succ j =>
      have e1 := ih j (by omega)
      rw [gaussBook_succ_succ, Nat.add_sub_add_right, qFactBook_succ j, qFactBook_succ n]
      rcases Nat.lt_or_ge j n with hj | hj
      · obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
        have e2 := ih (j + 1) (by omega)
        rw [show j + 1 + m - j = m + 1 by omega, qFactBook_succ m] at e1
        rw [show j + 1 + m - (j + 1) = m by omega, qFactBook_succ j] at e2
        rw [show j + 1 + m - j = m + 1 by omega, qFactBook_succ m,
          show j + 1 + m + 1 = (j + 1) + (m + 1) by omega, qIntBook_add (j + 1) (m + 1)]
        linear_combination qIntBook (j + 1) * e1 + X ^ (j + 1) * qIntBook (m + 1) * e2
      · have hjn : j = n := by omega
        subst hjn
        rw [Nat.sub_self, qFactBook_zero] at e1
        rw [Nat.sub_self, qFactBook_zero, gaussBook_eq_zero_of_lt j (j + 1) (by omega)]
        linear_combination qIntBook (j + 1) * e1

/-- The first and second rules of Pascal: for `1 ≤ k ≤ n - 1`,
`C(n, k)_q = C(n-1, k-1)_q + q^k C(n-1, k)_q = q^{n-k} C(n-1, k-1)_q + C(n-1, k)_q`.

In Lean: with `n + 1` and `k + 1` in the place of `n` and `k`, for `k ≤ n`. The first rule is the
definition of `gaussBook`, and the second one is proved by induction on `n`. -/
@[book "thm:qan-pascal"]
theorem pascal_book (n k : ℕ) (hk : k ≤ n) :
    gaussBook (n + 1) (k + 1) = gaussBook n k + X ^ (k + 1) * gaussBook n (k + 1) ∧
      gaussBook (n + 1) (k + 1) = X ^ (n - k) * gaussBook n k + gaussBook n (k + 1) := by
  refine ⟨gaussBook_succ_succ n k, ?_⟩
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [gaussBook_succ_succ, gaussBook_zero_succ, Nat.sub_self, pow_zero, one_mul, mul_zero,
      add_zero]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_zero]
      rw [gaussBook_one, gaussBook_one, gaussBook_zero_right, qIntBook_succ (n + 1)]
      ring
    | succ j =>
      rcases Nat.lt_or_ge j n with hj | hj
      · obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
        have e1 := ih j (by omega)
        have e2 := ih (j + 1) (by omega)
        rw [show j + 1 + m - j = m + 1 by omega] at e1
        rw [show j + 1 + m - (j + 1) = m by omega] at e2
        rw [show j + 1 + m + 1 - (j + 1) = m + 1 by omega]
        have r1 := gaussBook_succ_succ (j + 1 + m) j
        have r2 := gaussBook_succ_succ (j + 1 + m) (j + 1)
        rw [gaussBook_succ_succ (j + 1 + m + 1) (j + 1)]
        linear_combination e1 + X ^ (j + 1 + 1) * e2 - X ^ (m + 1) * r1 - r2
      · have hjn : j = n := by omega
        subst hjn
        rw [Nat.sub_self, pow_zero, one_mul, gaussBook_succ_succ (j + 1) (j + 1),
          gaussBook_eq_zero_of_lt (j + 1) (j + 1 + 1) (by omega), mul_zero, add_zero]

/-- At `q = 1`, `[n]_1 = n`, `[n]_1! = n!` and `C(n, k)_1 = C(n, k)`. -/
@[book "cor:qan-q-to-one"]
theorem q_to_one_book (n k : ℕ) :
    (qIntBook n).eval 1 = n ∧ (qFactBook n).eval 1 = n ! ∧ (gaussBook n k).eval 1 = n.choose k := by
  have hI : ∀ m, (qIntBook m).eval 1 = m := by
    intro m
    simp [qIntBook, eval_finset_sum]
  refine ⟨hI n, ?_, ?_⟩
  · induction n with
    | zero => simp [qFactBook_zero]
    | succ n ih =>
      rw [qFactBook_succ, eval_mul, ih, hI, Nat.factorial_succ]
      push_cast
      ring
  · induction n generalizing k with
    | zero => cases k <;> simp [gaussBook_zero_right, gaussBook_zero_succ]
    | succ n ih =>
      cases k with
      | zero => simp [gaussBook_zero_right]
      | succ k =>
        rw [gaussBook_succ_succ, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul, ih, ih,
          Nat.choose_succ_succ]
        push_cast
        ring

/-! ### Linear algebra over a finite field -/

/-- Let `0 ≤ k ≤ n`. The number of the sequences of `k` linearly independent vectors of `F_p^n` is
`(p^n - 1)(p^n - p) ⋯ (p^n - p^{k-1})`. For `k = n` this is the number of the invertible `n × n`
matrices.

In Lean: from `card_linearIndependent` and `Matrix.card_GL_field`, for a finite field `K` with
`q` elements in the place of `F_p`, and a vector space `V` of dimension `n` over `K`. -/
@[book "thm:qan-gl-order"]
theorem gl_order_book {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]
    {k : ℕ} (hk : k ≤ Module.finrank K V) (n : ℕ) :
    Nat.card {s : Fin k → V // LinearIndependent K s} =
        ∏ i : Fin k, (Fintype.card K ^ Module.finrank K V - Fintype.card K ^ (i : ℕ)) ∧
      Nat.card (GL (Fin n) K) = ∏ i : Fin n, (Fintype.card K ^ n - Fintype.card K ^ (i : ℕ)) := by
  constructor
  · rw [card_linearIndependent hk]
  · rw [Matrix.card_GL_field]

/-! ### The q-binomial theorem -/

/-- For each `n ≥ 0`, `∏_{i=0}^{n-1} (1 + q^i x) = ∑_{k=0}^{n} q^{C(k, 2)} C(n, k)_q x^k`.

In Lean: for any two elements `q` and `x` of a commutative ring, by induction on `n` with the
second rule of Pascal. -/
@[book "thm:qan-q-binomial-theorem"]
theorem q_binomial_book {R : Type*} [CommRing R] (q x : R) (n : ℕ) :
    ∏ i ∈ range n, (1 + q ^ i * x) =
      ∑ k ∈ range (n + 1), q ^ k.choose 2 * aeval q (gaussBook n k) * x ^ k := by
  have h02 : (0 : ℕ).choose 2 = 0 := rfl
  induction n with
  | zero => simp [gaussBook_zero_right, h02]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Finset.sum_range_succ' _ (n + 1)]
    have h2 : ∀ k ∈ range (n + 1),
        q ^ (k + 1).choose 2 * aeval q (gaussBook (n + 1) (k + 1)) * x ^ (k + 1) =
          q ^ n * x * (q ^ k.choose 2 * aeval q (gaussBook n k) * x ^ k) +
            q ^ (k + 1).choose 2 * aeval q (gaussBook n (k + 1)) * x ^ (k + 1) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [(pascal_book n k hkn).2, map_add, map_mul, map_pow, aeval_X]
      have hc : (k + 1).choose 2 = k.choose 2 + k := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]
        omega
      obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
      rw [Nat.add_sub_cancel_left, hc]
      ring
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h3 : ∑ k ∈ range (n + 1),
          q ^ (k + 1).choose 2 * aeval q (gaussBook n (k + 1)) * x ^ (k + 1) =
        ∑ k ∈ range (n + 1), q ^ k.choose 2 * aeval q (gaussBook n k) * x ^ k - 1 := by
      rw [Finset.sum_range_succ
          (fun k => q ^ (k + 1).choose 2 * aeval q (gaussBook n (k + 1)) * x ^ (k + 1)) n,
        gaussBook_eq_zero_of_lt n (n + 1) (by omega),
        Finset.sum_range_succ' (fun k => q ^ k.choose 2 * aeval q (gaussBook n k) * x ^ k) n]
      simp [gaussBook_zero_right, h02]
    rw [h3, gaussBook_zero_right, h02]
    simp only [pow_zero, map_one, mul_one]
    ring

end Math3.D2
