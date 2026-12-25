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

These statements are not stated here: unimodality `thm:qan-unimodal`, the partitions in a box
(`thm:qan-partitions-in-box`, `cor:qan-box-limit`), the count of subspaces
`thm:qan-subspace-count`, the reduced echelon forms `prop:qan-rref-cells`, the series
`prop:qan-negative-q-binomial` and `thm:qan-euler-infinite`, the maximal chains
`thm:qan-maximal-chains`, and the meanings of the q-multinomial coefficients
`prop:qan-multinomial-meaning`.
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
    simp [qIntBook, eval_finsetSum]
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

/-- The product `∏_{i<n} (q^n - q^i)` is `q^{C(n,2)} (q - 1)^n [n]_q!`. -/
theorem gl_prod_formula (q : ℤ) (n : ℕ) :
    ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) = q ^ n.choose 2 * (q - 1) ^ n * (qFactBook n).eval q := by
  rw [Fin.prod_univ_eq_prod_range (fun i => q ^ n - q ^ i) n]
  have h1 : ∀ i ∈ range n, q ^ n - q ^ i = q ^ i * ((q - 1) * ∑ j ∈ range (n - i), q ^ j) := by
    intro i hi
    have hin : i ≤ n := (mem_range.1 hi).le
    rw [mul_comm (q - 1), geom_sum_mul, mul_sub, ← pow_add, Nat.add_sub_cancel' hin, mul_one]
  have hE : (qFactBook n).eval q = ∏ i ∈ range n, ∑ j ∈ range (n - i), q ^ j := by
    rw [qFactBook, eval_prod]
    simp only [qIntBook, eval_finsetSum, eval_pow, eval_X]
    refine (prod_range_reflect (fun i => ∑ j ∈ range (i + 1), q ^ j) n).symm.trans
      (prod_congr rfl fun i hi => ?_)
    have : n - 1 - i + 1 = n - i := by
      have := mem_range.1 hi
      omega
    simp only [this]
  rw [hE, prod_congr rfl h1, prod_mul_distrib, prod_mul_distrib, prod_const, card_range,
    prod_pow_eq_pow_sum, sum_range_id, ← Nat.choose_two_right]
  ring

/-- The order of `GL_n(K)` for a finite field `K` with `q` elements is
`q^{C(n,2)} (q - 1)^n [n]_q!`. -/
theorem gl_card_formula {K : Type*} [Field K] [Fintype K] (n : ℕ) :
    (Nat.card (GL (Fin n) K) : ℤ) =
      (Fintype.card K : ℤ) ^ n.choose 2 * ((Fintype.card K : ℤ) - 1) ^ n *
        (qFactBook n).eval (Fintype.card K : ℤ) := by
  rw [Matrix.card_GL_field, Nat.cast_prod, ← gl_prod_formula]
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos i.2.le), Nat.cast_pow, Nat.cast_pow]

/-- Let `0 ≤ k ≤ n`. The number of the sequences of `k` linearly independent vectors of `F_p^n` is
`(p^n - 1)(p^n - p) ⋯ (p^n - p^{k-1})`. For `k = n` this is the number of the invertible `n × n`
matrices.

In Lean: from `card_linearIndependent` and `Matrix.card_GL_field`, for a finite field `K` with
`q` elements in the place of `F_p`, and a vector space `V` of dimension `n` over `K`. The last part
is `|GL_n(K)| = q^{C(n,2)} (q - 1)^n [n]_q!`, with `[n]_q!` the polynomial `qFactBook n` at `q`. -/
@[book "thm:qan-gl-order"]
theorem gl_order_book {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]
    {k : ℕ} (hk : k ≤ Module.finrank K V) (n : ℕ) :
    Nat.card {s : Fin k → V // LinearIndependent K s} =
        ∏ i : Fin k, (Fintype.card K ^ Module.finrank K V - Fintype.card K ^ (i : ℕ)) ∧
      Nat.card (GL (Fin n) K) = ∏ i : Fin n, (Fintype.card K ^ n - Fintype.card K ^ (i : ℕ)) ∧
      (Nat.card (GL (Fin n) K) : ℤ) =
        (Fintype.card K : ℤ) ^ n.choose 2 * ((Fintype.card K : ℤ) - 1) ^ n *
          (qFactBook n).eval (Fintype.card K : ℤ) := by
  refine ⟨?_, ?_, gl_card_formula n⟩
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
/-! ### Symmetry, degree and words -/

/-- `[n]_q! ≠ 0`, since its value at `q = 1` is `n! ≠ 0`. -/
theorem qFactBook_ne_zero (n : ℕ) : qFactBook n ≠ 0 := by
  intro h
  have h1 := (q_to_one_book n 0).2.1
  rw [h, eval_zero] at h1
  exact (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)) h1.symm

/-- For `0 ≤ k ≤ n`, `C(n, k)_q = C(n, n - k)_q` and `q^{k(n-k)} C(n, k)_{1/q} = C(n, k)_q`.

In Lean: the second identity for each nonzero value `q` of a field `F`, for example the field of
rational functions in `q`. -/
@[book "prop:qan-symmetry"]
theorem symmetry_book (n k : ℕ) (hk : k ≤ n) :
    gaussBook n k = gaussBook n (n - k) ∧
      ∀ {F : Type*} [Field F] (q : F), q ≠ 0 →
        q ^ (k * (n - k)) * aeval q⁻¹ (gaussBook n k) = aeval q (gaussBook n k) := by
  refine ⟨?_, fun {F} _ q hq => ?_⟩
  · have h1 := qFactBook_mul_gaussBook n k hk
    have h2 := qFactBook_mul_gaussBook n (n - k) (Nat.sub_le n k)
    rw [Nat.sub_sub_self hk, mul_comm (qFactBook (n - k))] at h2
    exact mul_left_cancel₀ (mul_ne_zero (qFactBook_ne_zero k) (qFactBook_ne_zero (n - k)))
      (h1.trans h2.symm)
  · induction n generalizing k with
    | zero =>
      obtain rfl : k = 0 := by omega
      simp [gaussBook_zero_right]
    | succ n ih =>
      cases k with
      | zero => simp [gaussBook_zero_right]
      | succ j =>
        rcases Nat.lt_or_ge j n with hj | hj
        · obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
          have e1 := ih j (by omega)
          have e2 := ih (j + 1) (by omega)
          rw [show j + 1 + m - j = m + 1 by omega] at e1
          rw [show j + 1 + m - (j + 1) = m by omega] at e2
          have p := (pascal_book (j + 1 + m) j (by omega)).2
          rw [show j + 1 + m - j = m + 1 by omega] at p
          rw [show j + 1 + m + 1 - (j + 1) = m + 1 by omega]
          conv_lhs => rw [gaussBook_succ_succ, map_add, map_mul, map_pow, aeval_X]
          conv_rhs => rw [p, map_add, map_mul, map_pow, aeval_X]
          have hp : q ^ (j + 1) * q⁻¹ ^ (j + 1) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
          have ex1 : (j + 1) * (m + 1) = (m + 1) + j * (m + 1) := by ring
          have ex2 : (j + 1) * (m + 1) = (j + 1) * m + (j + 1) := by ring
          calc q ^ ((j + 1) * (m + 1)) * (aeval q⁻¹ (gaussBook (j + 1 + m) j) +
                q⁻¹ ^ (j + 1) * aeval q⁻¹ (gaussBook (j + 1 + m) (j + 1)))
              = q ^ (m + 1) * (q ^ (j * (m + 1)) * aeval q⁻¹ (gaussBook (j + 1 + m) j)) +
                  (q ^ (j + 1) * q⁻¹ ^ (j + 1)) *
                    (q ^ ((j + 1) * m) * aeval q⁻¹ (gaussBook (j + 1 + m) (j + 1))) := by
                rw [mul_add]
                congr 1
                · rw [ex1, pow_add]; ring
                · rw [ex2, pow_add]; ring
            _ = _ := by rw [e1, e2, hp, one_mul]
        · obtain rfl : j = n := by omega
          have e1 := ih j le_rfl
          rw [Nat.sub_self, mul_zero, pow_zero, one_mul] at e1
          rw [Nat.sub_self, mul_zero, pow_zero, one_mul, gaussBook_succ_succ,
            gaussBook_eq_zero_of_lt j (j + 1) (by omega), mul_zero, add_zero, e1]

/-- The number of the letters `1` of a word `u = u_1 ⋯ u_n` of zeros and ones, with `u_i = 1`
written as `u i = true`. -/
def onesBook {n : ℕ} (u : Fin n → Bool) : ℕ :=
  ∑ i, if u i = true then 1 else 0

/-- The number of inversions of a word of zeros and ones: the pairs of places `i < j` with
`u_i > u_j`, that is `u_i = 1` and `u_j = 0`. -/
def wordInvBook {n : ℕ} (u : Fin n → Bool) : ℕ :=
  ∑ i, ∑ j, if i < j ∧ u i = true ∧ u j = false then 1 else 0

/-- The number of the letters `0` of a word. -/
theorem sum_false_eq {n : ℕ} (u : Fin n → Bool) :
    (∑ i, if u i = false then 1 else 0) = n - onesBook u := by
  have h : ∀ i, (if u i = false then 1 else 0) + (if u i = true then 1 else 0) = 1 := by
    intro i
    cases u i <;> rfl
  have h2 := Finset.sum_add_distrib (s := univ) (f := fun i => if u i = false then 1 else 0)
    (g := fun i => if u i = true then 1 else 0)
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  rw [onesBook]
  omega

theorem onesBook_cons {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    onesBook (Fin.cons b u : Fin (n + 1) → Bool) = (if b = true then 1 else 0) + onesBook u := by
  rw [onesBook, onesBook, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem wordInvBook_cons {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    wordInvBook (Fin.cons b u : Fin (n + 1) → Bool) =
      (if b = true then n - onesBook u else 0) + wordInvBook u := by
  simp only [wordInvBook, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.succ_pos,
    Fin.succ_lt_succ_iff, Fin.not_lt_zero, false_and, true_and, ite_false, zero_add]
  cases b
  · simp
  · simp only [true_and, ite_true]
    rw [sum_false_eq]

/-- The sum over all words with the condition on the number of ones in the summand. -/
theorem sum_words_eq_gaussBook (n k : ℕ) :
    (∑ u : Fin n → Bool, if onesBook u = k then (X : ℤ[X]) ^ wordInvBook u else 0) =
      gaussBook n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [onesBook, wordInvBook, gaussBook_zero_right, gaussBook_zero_succ]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [Fin.consEquiv_apply, onesBook_cons, wordInvBook_cons, ite_true,
      Bool.false_eq_true, ite_false, zero_add]
    cases k with
    | zero =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ite_false, Finset.sum_const_zero,
        zero_add]
      rw [ih 0, gaussBook_zero_right, gaussBook_zero_right]
    | succ j =>
      have h1 : (∑ u : Fin n → Bool, if 1 + onesBook u = j + 1 then
            (X : ℤ[X]) ^ (n - onesBook u + wordInvBook u) else 0) =
          X ^ (n - j) * ∑ u : Fin n → Bool, if onesBook u = j then
            (X : ℤ[X]) ^ wordInvBook u else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : onesBook u = j
        · rw [ite_eq_left (by omega), ite_eq_left hu, hu, pow_add]
        · rw [ite_eq_right (by omega), ite_eq_right hu, mul_zero]
      rw [h1, ih j, ih (j + 1)]
      rcases Nat.lt_or_ge n j with hj | hj
      · rw [gaussBook_eq_zero_of_lt n j hj, gaussBook_eq_zero_of_lt n (j + 1) (by omega),
          gaussBook_eq_zero_of_lt (n + 1) (j + 1) (by omega), mul_zero, add_zero]
      · rw [(pascal_book n j hj).2]

/-- Let `W(n, k)` be the set of the words with `k` letters 1 and `n - k` letters 0. For
`0 ≤ k ≤ n`, `∑_{u ∈ W(n, k)} q^{inv(u)} = C(n, k)_q`.

In Lean: a word is `u : Fin n → Bool`, with `true` for the letter 1. The identity holds for all
`k`, with both sides 0 for `k > n`. -/
@[book "thm:qan-inversions-of-words"]
theorem inversions_of_words_book (n k : ℕ) :
    ∑ u ∈ (univ.filter fun u : Fin n → Bool => onesBook u = k), (X : ℤ[X]) ^ wordInvBook u =
      gaussBook n k := by
  rw [Finset.sum_filter, sum_words_eq_gaussBook]

/-- The value of `C(n, k)_q` at `q = 0` is 1 for `k ≤ n`. -/
theorem gaussBook_eval_zero (n k : ℕ) (hk : k ≤ n) : (gaussBook n k).eval 0 = 1 := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [gaussBook_zero_right]
  | succ n ih =>
    cases k with
    | zero => simp [gaussBook_zero_right]
    | succ j => simp [gaussBook_succ_succ, ih j (by omega)]

/-- For `k ≤ n`, `C(n, k)_q` is monic of degree `k(n - k)`. -/
theorem gaussBook_monic_natDegree (n k : ℕ) (hk : k ≤ n) :
    (gaussBook n k).Monic ∧ (gaussBook n k).natDegree = k * (n - k) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [gaussBook_zero_right]
  | succ n ih =>
    cases k with
    | zero => simp [gaussBook_zero_right]
    | succ j =>
      rw [(pascal_book n j (by omega)).2]
      rcases Nat.lt_or_ge j n with hj | hj
      · obtain ⟨h1, d1⟩ := ih j (by omega)
        obtain ⟨h2, d2⟩ := ih (j + 1) (by omega)
        have hm : (X ^ (n - j) * gaussBook n j).Monic := (monic_X_pow _).mul h1
        have hd : (X ^ (n - j) * gaussBook n j).natDegree = (j + 1) * (n + 1 - (j + 1)) := by
          rw [(monic_X_pow _).natDegree_mul h1, natDegree_X_pow, d1]
          rw [show n + 1 - (j + 1) = n - j by omega]
          ring
        have hlt : (gaussBook n (j + 1)).degree < (X ^ (n - j) * gaussBook n j).degree := by
          apply Polynomial.degree_lt_degree
          rw [d2, hd, show n + 1 - (j + 1) = n - j by omega]
          apply Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        exact ⟨hm.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, hd]⟩
      · obtain rfl : j = n := by omega
        obtain ⟨h1, d1⟩ := ih j le_rfl
        rw [gaussBook_eq_zero_of_lt j (j + 1) (by omega), add_zero, Nat.sub_self, pow_zero,
          one_mul]
        exact ⟨h1, by rw [d1]; simp⟩

/-- For `0 ≤ k ≤ n`, `C(n, k)_q` is a polynomial in `q` of degree `k(n - k)`. Its coefficients are
nonnegative integers, its constant term and its leading coefficient are 1, and the coefficient of
`q^i` is the number of words in `W(n, k)` with `i` inversions.

In Lean: the coefficient of `X ^ i` is the number of the words with `i` inversions, which is a
nonnegative integer. -/
@[book "prop:qan-polynomial"]
theorem polynomial_book (n k : ℕ) (hk : k ≤ n) :
    (gaussBook n k).natDegree = k * (n - k) ∧ (gaussBook n k).coeff 0 = 1 ∧
      (gaussBook n k).leadingCoeff = 1 ∧
      ∀ i, (gaussBook n k).coeff i =
        #{u : Fin n → Bool | onesBook u = k ∧ wordInvBook u = i} := by
  obtain ⟨hm, hd⟩ := gaussBook_monic_natDegree n k hk
  refine ⟨hd, ?_, hm.leadingCoeff, fun i => ?_⟩
  · rw [coeff_zero_eq_eval_zero, gaussBook_eval_zero n k hk]
  · rw [← inversions_of_words_book, finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [Finset.sum_boole, Finset.filter_filter]
    congr 2
    ext u
    simp [eq_comm]

/-! ### q-multinomial coefficients -/

/-- Let `k_1, …, k_r ≥ 0` have the sum `n`. The q-multinomial coefficient is
`[n]_q! / ([k_1]_q! [k_2]_q! ⋯ [k_r]_q!)`.

In Lean: the list `k = [k_1, …, k_r]`, and the polynomial is the product of the Gaussian binomials
`C(k_j + ⋯ + k_r, k_j)_q`. Then `[k_1]_q! ⋯ [k_r]_q! · M = [n]_q!`
(`qFactBook_mul_qMultinomialBook`), which is the formula of the book. -/
@[book "def:qan-q-multinomial"]
noncomputable def qMultinomialBook : List ℕ → ℤ[X]
  | [] => 1
  | k :: ks => gaussBook (k + ks.sum) k * qMultinomialBook ks

/-- The formula of the book: `[k_1]_q! ⋯ [k_r]_q! · M = [k_1 + ⋯ + k_r]_q!`. -/
theorem qFactBook_mul_qMultinomialBook (ks : List ℕ) :
    (ks.map qFactBook).prod * qMultinomialBook ks = qFactBook ks.sum := by
  induction ks with
  | nil => simp [qMultinomialBook, qFactBook_zero]
  | cons k ks ih =>
    have h := qFactBook_mul_gaussBook (k + ks.sum) k (by omega)
    rw [Nat.add_sub_cancel_left] at h
    rw [List.map_cons, List.prod_cons, List.sum_cons, qMultinomialBook, ← h, ← ih]
    ring

/-! ### The q-Vandermonde identity -/

theorem onesBook_append {m n : ℕ} (v : Fin m → Bool) (w : Fin n → Bool) :
    onesBook (Fin.append v w) = onesBook v + onesBook w := by
  simp only [onesBook, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem wordInvBook_append {m n : ℕ} (v : Fin m → Bool) (w : Fin n → Bool) :
    wordInvBook (Fin.append v w) =
      wordInvBook v + wordInvBook w + onesBook v * (n - onesBook w) := by
  have h1 : ∀ (i : Fin m) (j : Fin n), (i : ℕ) < m + j := fun i j => by omega
  have h2 : ∀ (i : Fin n) (j : Fin m), ¬m + (i : ℕ) < j := fun i j => by omega
  rw [← sum_false_eq, onesBook, Finset.sum_mul_sum]
  simp only [wordInvBook, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, h1, h2, Nat.add_lt_add_iff_left,
    true_and, false_and, ite_false, Finset.sum_const_zero, ite_zero_mul_ite_zero,
    mul_one, Finset.sum_add_distrib]
  ring

/-- The q-Vandermonde identity: for integers `m, n, k ≥ 0`,
`C(m + n, k)_q = ∑_j q^{j(n - k + j)} C(m, j)_q C(n, k - j)_q`, over the `j` with `0 ≤ j ≤ m` and
`0 ≤ k - j ≤ n`.

In Lean: the sum runs over the pairs `(j, l)` with `j + l = k`, and `n - k + j = n - l`. The terms
with `j > m` or `l > n` are 0, since then a Gaussian binomial is 0. -/
@[book "thm:qan-q-vandermonde"]
theorem q_vandermonde_book (m n k : ℕ) :
    gaussBook (m + n) k = ∑ p ∈ antidiagonal k,
      X ^ (p.1 * (n - p.2)) * gaussBook m p.1 * gaussBook n p.2 := by
  have key : ∀ (v : Fin m → Bool) (w : Fin n → Bool),
      (∑ p ∈ antidiagonal k, X ^ (p.1 * (n - p.2)) *
        ((if onesBook v = p.1 then (X : ℤ[X]) ^ wordInvBook v else 0) *
          (if onesBook w = p.2 then (X : ℤ[X]) ^ wordInvBook w else 0))) =
        if onesBook v + onesBook w = k then
          (X : ℤ[X]) ^ (wordInvBook v + wordInvBook w + onesBook v * (n - onesBook w))
        else 0 := by
    intro v w
    by_cases h : onesBook v + onesBook w = k
    · rw [ite_eq_left h, Finset.sum_eq_single (onesBook v, onesBook w)]
      · simp only [ite_true]
        rw [pow_add, pow_add]
        ring
      · rintro ⟨a, b⟩ _ hab
        dsimp only
        by_cases ha : onesBook v = a
        · have hb : ¬onesBook w = b := fun hb => hab (by rw [ha, hb])
          rw [ite_eq_right hb, mul_zero, mul_zero]
        · rw [ite_eq_right ha, zero_mul, mul_zero]
      · intro hn
        exact absurd (mem_antidiagonal.2 h) hn
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [mem_antidiagonal] at hp
      by_cases ha : onesBook v = p.1
      · have hb : ¬onesBook w = p.2 := by omega
        rw [ite_eq_right hb, mul_zero, mul_zero]
      · rw [ite_eq_right ha, zero_mul, mul_zero]
  have lhs : gaussBook (m + n) k = ∑ v : Fin m → Bool, ∑ w : Fin n → Bool,
      if onesBook v + onesBook w = k then
        (X : ℤ[X]) ^ (wordInvBook v + wordInvBook w + onesBook v * (n - onesBook w)) else 0 := by
    rw [← sum_words_eq_gaussBook, ← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
    have e : ∀ (x : Fin m → Bool) (y : Fin n → Bool),
        Fin.appendEquiv m n (x, y) = Fin.append x y := fun _ _ => rfl
    simp only [e, onesBook_append, wordInvBook_append]
  have rhs : ∀ p ∈ antidiagonal k,
      X ^ (p.1 * (n - p.2)) * gaussBook m p.1 * gaussBook n p.2 =
        ∑ v : Fin m → Bool, ∑ w : Fin n → Bool, X ^ (p.1 * (n - p.2)) *
          ((if onesBook v = p.1 then (X : ℤ[X]) ^ wordInvBook v else 0) *
            (if onesBook w = p.2 then (X : ℤ[X]) ^ wordInvBook w else 0)) := by
    intro p _
    rw [← sum_words_eq_gaussBook m, ← sum_words_eq_gaussBook n, mul_assoc, Finset.sum_mul_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
  rw [lhs, Finset.sum_congr rfl rhs]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => key v w

end Math3.D2
