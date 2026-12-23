/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Computability.DFA
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.PowerSeries.Basic
import Math3.Core

/-!
# D2 Chapter 6: Transfer Matrices

The statements of Chapter 6 of D2 Combinatorics. A matrix whose entries are power series is the
same as a power series whose coefficients are matrices, so the series `∑ A^n x^n` is an element of
`PowerSeries (Matrix m m R)`. The polynomial `det(I - xA)` is `Matrix.charpolyRev`. A finite
automaton is a `DFA` with a finite type of states, and a regular language is
`Language.IsRegular`.

These statements are not stated here: `thm:tfm-quasipolynomial` and `prop:tfm-coin-problem` on
quasipolynomials, the formula of `thm:tfm-cycle-trace` for the closed walks (only the coefficient
of `x` in `det(I - xA)`, which is `-tr A`, is stated), the tilings of `prop:tfm-domino-3n` and
`thm:tfm-kasteleyn`, the generating functions of `thm:tfm-automaton-rational` and
`thm:tfm-pattern-avoid`, `prop:tfm-waiting-time` and `cor:tfm-penney` on patterns in random words,
and the theorem of Perron and Frobenius `thm:tfm-growth`.
-/

namespace Math3.D2

open Finset PowerSeries
open scoped Polynomial

/-! ### Quasipolynomials -/

/-- A function `f` from the integers `n ≥ 0` to the complex numbers is a quasipolynomial if there
are an integer `N ≥ 1` and polynomials `f_0, …, f_{N-1}` with `f(n) = f_i(n)` whenever
`n ≡ i (mod N)`.

In Lean: the polynomials are `g 0, …, g (N - 1)`, and `n ≡ i (mod N)` with `0 ≤ i < N` means
`i = n % N`.

Partial: The period and the degree are left out. -/
@[book "def:tfm-quasipolynomial"]
def IsQuasipolynomialBook (f : ℕ → ℂ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∃ g : ℕ → ℂ[X], ∀ n, f n = (g (n % N)).eval (n : ℂ)

/-! ### Walks and the determinant of `I - xA` -/

/-- Let `A` be an `m × m` matrix. Then `I - xA` has an inverse among the matrices of power series,
and `∑_{n ≥ 0} A^n x^n = (I - xA)^{-1}`.

In Lean: the series `∑ A^n x^n` is `PowerSeries.mk (fun n => A ^ n)`, a power series whose
coefficients are matrices, and it is a left and a right inverse of `1 - X * C A`. -/
@[book "thm:tfm-walk-gf"]
theorem walk_gf_book {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) :
    (1 - X * C A) * mk (fun n => A ^ n) = 1 ∧ mk (fun n => A ^ n) * (1 - X * C A) = 1 := by
  constructor
  · ext n
    rcases n with _ | n
    · simp [sub_mul, mul_assoc]
    · simp [sub_mul, mul_assoc, coeff_succ_X_mul, coeff_C_mul, pow_succ']
  · ext n
    rcases n with _ | n
    · simp [mul_sub, ← mul_assoc]
    · simp [mul_sub, ← mul_assoc, coeff_succ_mul_X, coeff_mul_C, pow_succ]

/-- Let `A` be an `m × m` matrix and `Q(x) = det(I - xA)`. Then
`∑_{n ≥ 0} (A^n)_{ij} x^n = (-1)^{i+j} det(I - xA)_{(j,i)} / Q(x)`. The denominator has the
constant term 1 and degree at most `m`, and the numerator has degree at most `m - 1`. The polynomial
`Q` is `x^m p_A(1/x)`, and `Q(x) = 1 - (tr A) x + ⋯ + (-1)^m (det A) x^m`.

In Lean: `Q` is `Matrix.charpolyRev A`. The statement gives the adjugate identity
`(I - xA) adj(I - xA) = Q(x) I`, the constant term 1, the coefficient `-tr A` of `x`, and `Q` as the
reverse of the characteristic polynomial.

Partial: The formula for the series `∑_{n ≥ 0} (A^n)_{ij} x^n` as a quotient of determinants, the
bounds on the degrees and the last coefficient are left out. -/
theorem cramer_entries_book {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) :
    A.charpolyRev = (1 - (Polynomial.X : R[X]) • A.map Polynomial.C).det ∧
      (1 - (Polynomial.X : R[X]) • A.map Polynomial.C) *
          (1 - (Polynomial.X : R[X]) • A.map Polynomial.C).adjugate = A.charpolyRev • 1 ∧
      A.charpolyRev.eval 0 = 1 ∧ A.charpolyRev.coeff 1 = -A.trace ∧
      A.charpoly.reverse = A.charpolyRev :=
  ⟨rfl, Matrix.mul_adjugate _, Matrix.eval_charpolyRev, Matrix.coeff_charpolyRev_eq_neg_trace A,
    Matrix.reverse_charpoly A⟩

/-! ### The transfer matrix method -/

/-- The transfer matrix of a weighted directed graph with the states `1, …, m` is the `m × m`
matrix `A` whose entry `a_{ij}` is the sum of the weights of the edges from `i` to `j`.

In Lean: the graph has a finite type `E` of edges, each edge `e` goes from `src e` to `tgt e`, and
it has the weight `w e`. The states form any type `V`. -/
@[book "def:tfm-transfer-matrix"]
def transferMatrixBook {E V R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    (src tgt : E → V) (w : E → R) : Matrix V V R :=
  fun i j => ∑ e ∈ univ.filter (fun e => src e = i ∧ tgt e = j), w e

/-- The sum `W_{ij}(n)` of the weights of the walks of length `n` from `i` to `j`. A walk of
length 0 at one state has the weight 1. A walk of length `n + 1` from `i` is an edge `e` from `i`
followed by a walk of length `n` from the end of `e`, and its weight is `w e` times the weight of
that walk. -/
def walkWeightBook {E V R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    (src tgt : E → V) (w : E → R) : ℕ → V → V → R
  | 0, i, j => if i = j then 1 else 0
  | n + 1, i, j =>
    ∑ e ∈ univ.filter (fun e => src e = i), w e * walkWeightBook src tgt w n (tgt e) j

/-- Let `A` be the transfer matrix of a weighted directed graph, let `W_{ij}(n)` be the sum of the
weights of the walks of length `n` from `i` to `j`, and let `Q(x) = det(I - xA)`. Then
`W_{ij}(n) = (A^n)_{ij}`, so `∑ W_{ij}(n) x^n = (-1)^{i+j} det(I - xA)_{(j,i)} / Q(x)`, and the
closed walks have the generating function `-x Q'(x)/Q(x)`.

In Lean: `W_{ij}(n) = (A^n)_{ij}`, with `W` given by `walkWeightBook`. The series of the powers
`A^n` is in `thm:tfm-walk-gf`.

Partial: The generating function of the numbers `W_{ij}(n)` as a quotient of determinants, and that
of the closed walks, `-x Q'(x)/Q(x)`, are left out. -/
@[book "thm:tfm-transfer"]
theorem transfer_book {E V R : Type*} [Fintype E] [Fintype V] [DecidableEq V] [CommRing R]
    (src tgt : E → V) (w : E → R) (n : ℕ) (i j : V) :
    walkWeightBook src tgt w n i j = (transferMatrixBook src tgt w ^ n) i j := by
  induction n generalizing i with
  | zero => simp [walkWeightBook, Matrix.one_apply]
  | succ n ih =>
    rw [walkWeightBook, pow_succ', Matrix.mul_apply]
    simp only [ih, transferMatrixBook, Finset.sum_mul]
    rw [← Finset.sum_fiberwise (univ.filter (fun e => src e = i)) tgt]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.1 he).2.2]

/-! ### Domino tilings -/

/-- A domino is a rectangle of `1 × 2` or `2 × 1` unit squares. A domino tiling of a board of `m`
rows and `n` columns of unit squares is a set of dominoes that covers each square of the board
once.

In Lean: a square is a pair `(r, c)` in `Fin m × Fin n`, and a domino is the set of two squares
that share a side. -/
@[book "def:tfm-domino-tiling"]
def dominoTilingsBook (m n : ℕ) : Set (Finset (Finset (Fin m × Fin n))) :=
  {T | (∀ d ∈ T, ∃ a b : Fin m × Fin n, d = {a, b} ∧
      ((a.1 = b.1 ∧ a.2.val + 1 = b.2.val) ∨ (a.2 = b.2 ∧ a.1.val + 1 = b.1.val))) ∧
    ∀ c : Fin m × Fin n, ∃! d, d ∈ T ∧ c ∈ d}

/-- Let `A` be the Fibonacci matrix `[[1, 1], [1, 0]]`. Then
`A^{n+1} = [[F_{n+2}, F_{n+1}], [F_{n+1}, F_n]]`. -/
theorem fib_matrix_pow_succ (n : ℕ) :
    (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) ^ (n + 1) =
      !![Nat.fib (n + 2), Nat.fib (n + 1); Nat.fib (n + 1), Nat.fib n] := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : Nat.fib (n + 1 + 2) = Nat.fib (n + 2) + Nat.fib (n + 1) := by
      rw [Nat.fib_add_two (n := n + 1), add_comm]
    have e2 : Nat.fib (n + 1 + 1) = Nat.fib (n + 2) := rfl
    have e3 : Nat.fib (n + 1) + Nat.fib n = Nat.fib (n + 2) := by
      rw [Nat.fib_add_two, add_comm]
    rw [pow_succ, ih, Matrix.mul_fin_two, e1, e2]
    simp only [mul_one, mul_zero, add_zero, e3]

/-- The number of domino tilings of a `2 × n` strip is the Fibonacci number `F_{n+1}`.

In Lean: the last step of the proof. On the states 0 and 3 the transfer matrix of the strip is
`[[1, 1], [1, 0]]`, and the entry `(0, 0)` of its `n`-th power is `F_{n+1}`.

Partial: The number of the tilings itself is left out, since the bijection between the tilings of
`dominoTilingsBook 2 n` and the walks is missing. -/
theorem domino_2n_book (n : ℕ) :
    ((!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) ^ n) 0 0 = Nat.fib (n + 1) := by
  rcases n with _ | n
  · simp
  · rw [fib_matrix_pow_succ]
    simp

/-! ### Automata and regular languages -/

/-- A finite automaton over `Σ` is a finite set `S` of states, a start state `s_0 ∈ S`, a set
`F ⊆ S` of accepting states, and a function `δ : S × Σ → S`, the transitions. The automaton reads a
word from `s_0` through the states `s_i = δ(s_{i-1}, a_i)`, and it accepts the word when `s_n ∈ F`.

In Lean: Mathlib's `DFA α σ`, with `step` for `δ`, `start` for `s_0` and `accept` for `F`. The
word is accepted when it is in `DFA.accepts`. The states are finite when `σ` has a `Fintype`
instance. -/
@[book "def:tfm-automaton"]
abbrev FiniteAutomatonBook (α σ : Type*) : Type _ := DFA α σ

/-- A language is a regular language when it is the set of words accepted by some finite
automaton.

In Lean: the same as Mathlib's `Language.IsRegular` (see `isRegularBook_iff`). -/
@[book "def:tfm-regular-language"]
def IsRegularBook {α : Type*} (L : Language α) : Prop :=
  ∃ σ : Type, ∃ _ : Fintype σ, ∃ M : DFA α σ, M.accepts = L

/-- The regular languages of the book are those of Mathlib. -/
theorem isRegularBook_iff {α : Type*} (L : Language α) : IsRegularBook L ↔ L.IsRegular :=
  Iff.rfl

/-! ### Patterns -/

/-- Let `w` be a word of length `k`. The correlation polynomial of `w` is
`c_w(x) = ∑_{i=0}^{k-1} c_i x^i`, where `c_i = 1` when the last `k - i` letters of `w` are its first
`k - i` letters, and `c_i = 0` otherwise.

In Lean: the word is a list, its last `k - i` letters are `w.drop i`, and its first `k - i` letters
are `w.take (k - i)`. -/
@[book "def:tfm-correlation-polynomial"]
noncomputable def correlationBook {α : Type*} [DecidableEq α] (w : List α) : ℕ[X] :=
  ∑ i ∈ range w.length, if w.drop i = w.take (w.length - i) then Polynomial.X ^ i else 0

end Math3.D2
