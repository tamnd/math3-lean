/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Math3.D1.Ch01Counting

/-!
# D1 Chapter 3: The binomial theorem and binomial coefficients

This module states and proves the results of Chapter 3 of the volume D1.

* The binomial coefficient of the book is Mathlib's `Nat.choose`, which is defined by Pascal's
  rule. It counts the `k`-subsets of a set with `n` elements, in the sense of Chapter 1.
* The identities of the chapter: the row sum, the symmetry, the hockey stick, Vandermonde's
  identity, the expansion of `(1 + X) ^ n` as a polynomial, partial alternating sums and the
  weighted row sums.
* The central binomial coefficient `binCentral n`, the shape of a row, and the bounds
  `4 ^ n / (2n + 1) ≤ binom(2n, n) ≤ 4 ^ n`.
* Lattice paths. A path is stored by its start and its word of steps (`true` for a step E,
  `false` for a step N). The reflection principle, the paths below the diagonal and the ballot
  theorem, with a proof by the reflection of the part before the first touch.
* Binomial coefficients modulo a prime: the row of a prime, Pascal's triangle modulo 2, the
  number of odd entries of a row, and Lucas's theorem from Mathlib's step
  `Choose.choose_modEq_choose_mod_mul_choose_div_nat`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D1

open Finset Polynomial

/-! ### The two meanings of a binomial coefficient -/

/-- Mathlib's `Nat.choose` obeys Pascal's rule: `binom(n, 0) = 1`,
`binom(0, k + 1) = 0`, and `binom(n + 1, k + 1) = binom(n, k) + binom(n, k + 1)`.
These three equations are its definition. -/
theorem bin_pascal_rule (n k : ℕ) :
    n.choose 0 = 1 ∧ (0 : ℕ).choose (k + 1) = 0 ∧
      (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
  ⟨Nat.choose_zero_right n, Nat.choose_zero_succ k, Nat.choose_succ_succ n k⟩

/-- Let `A` be a finite set with `n` elements, and let `k ≥ 0` be an integer. The number of
`k`-subsets of `A` is the binomial coefficient `binom(n, k)` of Pascal's rule.

In Lean: "`A` has `n` elements" is `CntHasSize A n` of Chapter 1, the number of a set of sets is
`Set.ncard`, and the binomial coefficient of Pascal's rule is `Nat.choose` (see
`bin_pascal_rule`). -/
@[book "thm:choose-counts-subsets"]
theorem bin_choose_counts_subsets {α : Type*} {A : Set α} {n : ℕ} (hA : CntHasSize A n)
    (k : ℕ) : {S : Set α | S ⊆ A ∧ CntHasSize S k}.ncard = n.choose k := by
  classical
  rw [cntHasSize_iff] at hA
  obtain ⟨hfin, hcard⟩ := hA
  have h : {S : Set α | S ⊆ A ∧ CntHasSize S k} =
      (fun s : Finset α => (s : Set α)) '' ↑(hfin.toFinset.powersetCard k) := by
    ext S
    simp only [Set.mem_ofPred_eq, cntHasSize_iff, Set.mem_image, Finset.mem_coe,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hSA, hSfin, hSk⟩
      refine ⟨hSfin.toFinset, ⟨fun x hx => ?_, ?_⟩, hSfin.coe_toFinset⟩
      · rw [Set.Finite.mem_toFinset] at hx ⊢
        exact hSA hx
      · rw [← Set.ncard_eq_toFinset_card S hSfin, hSk]
    · rintro ⟨s, ⟨hsA, hsk⟩, rfl⟩
      refine ⟨fun x hx => ?_, s.finite_toSet, by rw [Set.ncard_coe_finset, hsk]⟩
      have := hsA (Finset.mem_coe.mp hx)
      rwa [Set.Finite.mem_toFinset] at this
  rw [h, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
    Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card A hfin, hcard]

/-- For each `n ≥ 0`, `∑_{k=0}^{n} binom(n, k) = 2 ^ n`. -/
@[book "cor:bin-row-sum"]
theorem bin_row_sum (n : ℕ) : ∑ k ∈ range (n + 1), n.choose k = 2 ^ n :=
  Nat.sum_range_choose n

/-! ### Identities by counting -/

/-- For `0 ≤ k ≤ n`, `binom(n, k) = binom(n, n - k)`. -/
@[book "prop:bin-symmetry"]
theorem bin_symmetry {n k : ℕ} (hk : k ≤ n) : n.choose k = n.choose (n - k) :=
  (Nat.choose_symm hk).symm

/-- For integers `0 ≤ k ≤ n`, `∑_{j=k}^{n} binom(j, k) = binom(n + 1, k + 1)`.

In Lean: the sum runs over `Finset.Icc k n`. The identity holds for all `k` and `n`, so the
hypothesis `k ≤ n` is dropped (for `n < k` both sides are 0). -/
@[book "thm:hockey-stick"]
theorem bin_hockey_stick (n k : ℕ) :
    ∑ j ∈ Icc k n, j.choose k = (n + 1).choose (k + 1) :=
  Nat.sum_Icc_choose n k

/-- For integers `m, n, k ≥ 0`, `∑_{j=0}^{k} binom(m, j) binom(n, k - j) = binom(m + n, k)`.
Mathlib's form is `Nat.add_choose_eq`, a sum over the antidiagonal. -/
@[book "thm:vandermonde"]
theorem bin_vandermonde (m n k : ℕ) :
    ∑ j ∈ range (k + 1), m.choose j * n.choose (k - j) = (m + n).choose k := by
  rw [Nat.add_choose_eq]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * n.choose j)
    k).symm

/-- The sum of the squares of row `n` is the central coefficient: `∑_j binom(n, j) ^ 2 =
binom(2n, n)`. -/
theorem bin_sum_squares (n : ℕ) :
    ∑ j ∈ range (n + 1), n.choose j ^ 2 = (2 * n).choose n :=
  Nat.sum_range_choose_sq n

/-! ### Identities by the binomial theorem -/

/-- For each `n ≥ 0`, as polynomials in `x`, `(1 + x) ^ n = ∑_{k=0}^{n} binom(n, k) x ^ k`.

In Lean: the polynomials have coefficients in any commutative semiring `R`, and `x` is the
variable `X` of `R[X]`. -/
@[book "prop:bin-expansion"]
theorem bin_expansion (R : Type*) [CommSemiring R] (n : ℕ) :
    (1 + X : R[X]) ^ n = ∑ k ∈ range (n + 1), (n.choose k : R[X]) * X ^ k := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, mul_comm]

/-- The expansion holds for each `x` in a commutative semiring, such as `ℝ` or `ZMod p`. -/
theorem bin_expansion_eval {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    (1 + x) ^ n = ∑ k ∈ range (n + 1), (n.choose k : R) * x ^ k := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, mul_comm]

/-- For `n ≥ 1` and `m ≥ 0`, `∑_{k=0}^{m} (-1) ^ k binom(n, k) = (-1) ^ m binom(n - 1, m)`. -/
@[book "prop:bin-partial-alternating"]
theorem bin_partial_alternating {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * n.choose k = (-1) ^ m * (n - 1).choose m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  exact Int.alternating_sum_range_choose_eq_choose

/-- For `n ≥ 1`, `∑_{k=0}^{n} k binom(n, k) = n 2 ^ (n - 1)`, and for `n ≥ 2`,
`∑_{k=0}^{n} k (k - 1) binom(n, k) = n (n - 1) 2 ^ (n - 2)`.

In Lean: the sums are in `ℕ`. The subtractions `k - 1`, `n - 1` and `n - 2` are truncated, which
changes nothing here: the term with `k = 0` is 0 on both readings. -/
@[book "prop:bin-moments"]
theorem bin_moments :
    (∀ n : ℕ, 1 ≤ n → ∑ k ∈ range (n + 1), k * n.choose k = n * 2 ^ (n - 1)) ∧
    ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ range (n + 1), k * (k - 1) * n.choose k = n * (n - 1) * 2 ^ (n - 2) := by
  refine ⟨fun n _ => Nat.sum_range_mul_choose n, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have key : ∀ i, (i + 1 + 1) * (i + 1 + 1 - 1) * (m + 1 + 1).choose (i + 1 + 1) =
      (m + 1 + 1) * (m + 1) * m.choose i := by
    intro i
    have h1 := Nat.add_one_mul_choose_eq (m + 1) (i + 1)
    have h2 := Nat.add_one_mul_choose_eq m i
    rw [show i + 1 + 1 - 1 = i + 1 by omega]
    calc (i + 1 + 1) * (i + 1) * (m + 1 + 1).choose (i + 1 + 1)
        = ((m + 1 + 1).choose (i + 1 + 1) * (i + 1 + 1)) * (i + 1) := by ring
      _ = (m + 1 + 1) * ((m + 1).choose (i + 1) * (i + 1)) := by rw [← h1]; ring
      _ = (m + 1 + 1) * (m + 1) * m.choose i := by rw [← h2]; ring
  rw [show m + 2 = m + 1 + 1 from rfl, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [key, ← Finset.mul_sum, Nat.sum_range_choose]
  rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega]
  simp

/-! ### The central binomial coefficient -/

/-- For `n ≥ 0`, the central binomial coefficient is `binom(2n, n)`. -/
@[book "def:central-binomial"]
def binCentral (n : ℕ) : ℕ :=
  (2 * n).choose n

/-- The central binomial coefficient is Mathlib's `Nat.centralBinom`. -/
theorem binCentral_eq_centralBinom (n : ℕ) : binCentral n = n.centralBinom :=
  (Nat.centralBinom_eq_two_mul_choose n).symm

/-- Let `n ≥ 1`. For `0 ≤ k < n`, `binom(n, k + 1) / binom(n, k) = (n - k) / (k + 1)`. So
`binom(n, k) < binom(n, k + 1)` when `k < (n - 1) / 2`, the two are equal when `k = (n - 1) / 2`,
and `binom(n, k) > binom(n, k + 1)` when `k > (n - 1) / 2`.

In Lean: the ratio is in `ℚ`. The condition `k < (n - 1) / 2` is written `2 * k + 1 < n`, and so
on. The hypothesis `n ≥ 1` follows from `k < n`. -/
@[book "prop:bin-unimodal"]
theorem bin_unimodal {n k : ℕ} (hk : k < n) :
    (n.choose (k + 1) : ℚ) / n.choose k = ((n : ℚ) - k) / (k + 1) ∧
    (2 * k + 1 < n → n.choose k < n.choose (k + 1)) ∧
    (2 * k + 1 = n → n.choose k = n.choose (k + 1)) ∧
    (n < 2 * k + 1 → n.choose (k + 1) < n.choose k) := by
  have h := Nat.choose_succ_right_eq n k
  have hpos : 0 < n.choose k := Nat.choose_pos hk.le
  refine ⟨?_, fun h2 => ?_, fun h2 => ?_, fun h2 => ?_⟩
  · have hq : (n.choose (k + 1) : ℚ) * (k + 1) = n.choose k * ((n : ℚ) - k) := by
      rw [← Nat.cast_sub hk.le]
      exact_mod_cast h
    have hk0 : (n.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [div_eq_div_iff hk0 (by positivity)]
    linear_combination hq
  · apply Nat.lt_of_mul_lt_mul_right (a := k + 1)
    rw [h]
    have : k + 1 < n - k := by omega
    nlinarith
  · apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
    rw [h, show n - k = k + 1 by omega]
  · apply Nat.lt_of_mul_lt_mul_right (a := k + 1)
    rw [h]
    have : n - k < k + 1 := by omega
    nlinarith

/-- For each `n ≥ 0`, `4 ^ n / (2n + 1) ≤ binom(2n, n) ≤ 4 ^ n`. -/
@[book "prop:central-binomial-bounds"]
theorem bin_central_bounds (n : ℕ) :
    (4 : ℝ) ^ n / (2 * n + 1) ≤ (2 * n).choose n ∧ ((2 * n).choose n : ℝ) ≤ 4 ^ n := by
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    have h' : ((4 ^ n : ℕ) : ℝ) ≤ (((2 * n + 1) * (2 * n).choose n : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  · have h := Nat.centralBinom_le_four_pow n
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    exact_mod_cast h

/-! ### Lattice paths -/

/-- One step from the point `P`: a step E (`true`) adds `(1, 0)`, a step N (`false`) adds
`(0, 1)`. -/
def binMove (P : ℤ × ℤ) (b : Bool) : ℤ × ℤ :=
  if b then (P.1 + 1, P.2) else (P.1, P.2 + 1)

/-- The point reached from `P` by the steps of the word `w`. -/
def binEnd (P : ℤ × ℤ) (w : List Bool) : ℤ × ℤ :=
  w.foldl binMove P

@[simp]
theorem binEnd_nil (P : ℤ × ℤ) : binEnd P [] = P :=
  rfl

@[simp]
theorem binEnd_cons (P : ℤ × ℤ) (b : Bool) (w : List Bool) :
    binEnd P (b :: w) = binEnd (binMove P b) w :=
  rfl

/-- The end point adds the number of steps E to the first coordinate and the number of steps N
to the second. -/
theorem binEnd_eq (P : ℤ × ℤ) (w : List Bool) :
    binEnd P w = (P.1 + w.count true, P.2 + w.count false) := by
  induction w generalizing P with
  | nil => simp
  | cons b w ih =>
    rw [binEnd_cons, ih]
    cases b <;> simp only [binMove, List.count_cons] <;> ext <;> simp <;> ring

/-- Let `(a, b)` and `(c, d)` be points with integer coordinates. A lattice path from `(a, b)`
to `(c, d)` is a sequence of points `P₀ = (a, b), P₁, ..., P_r = (c, d)` in which each step
`P_i - P_{i-1}` is `(1, 0)`, a step E, or `(0, 1)`, a step N.

In Lean: a path from `A` is stored by its word of steps `w : List Bool`, with `true` for a step
E and `false` for a step N. Its points are `P_i = binEnd A (w.take i)` for `i ≤ w.length`
(see `binEnd_take_succ`), so `binLatticePaths A B` is the set of words whose path ends at `B`.
The book's hypothesis `a ≤ c`, `b ≤ d` is not needed: for other `B` the set is empty. -/
@[book "def:lattice-path"]
def binLatticePaths (A B : ℤ × ℤ) : Set (List Bool) :=
  {w | binEnd A w = B}

/-- The path touches a line `L` if some point `P_i` lies on `L`.

In Lean: the line `L` is `y = x + t`, the only lines the chapter needs. -/
@[book "def:lattice-path"]
def BinTouches (t : ℤ) (A : ℤ × ℤ) (w : List Bool) : Prop :=
  ∃ i ≤ w.length, (binEnd A (w.take i)).2 = (binEnd A (w.take i)).1 + t

/-- The points of the path of `w` from `A` start at `A`, end at `binEnd A w`, and each step is
`(1, 0)` or `(0, 1)`. -/
theorem binEnd_take_succ (A : ℤ × ℤ) (w : List Bool) {i : ℕ} (hi : i < w.length) :
    binEnd A (w.take 0) = A ∧ binEnd A (w.take w.length) = binEnd A w ∧
    (binEnd A (w.take (i + 1)) = binEnd A (w.take i) + (1, 0) ∨
      binEnd A (w.take (i + 1)) = binEnd A (w.take i) + (0, 1)) := by
  refine ⟨by simp, by simp, ?_⟩
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, binEnd, List.foldl_append]
  cases w[i] <;> simp [binEnd, binMove, Prod.ext_iff]

/-- The paths from `A` to `A + (e, f)` are the words with `e` steps E and `f` steps N. -/
theorem binLatticePaths_eq (A : ℤ × ℤ) (e f : ℕ) :
    binLatticePaths A (A.1 + e, A.2 + f) = {w | w.count true = e ∧ w.count false = f} := by
  ext w
  simp only [binLatticePaths, Set.mem_ofPred_eq, binEnd_eq, Prod.mk.injEq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

/-- A word over `Bool` has as many letters as its letters `true` and `false` together. -/
theorem bin_length_eq_count (w : List Bool) : w.length = w.count true + w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ih] <;> omega

/-- The words with `e` letters `true` and `f` letters `false` form a finite set. -/
theorem bin_words_finite (e f : ℕ) :
    {w : List Bool | w.count true = e ∧ w.count false = f}.Finite :=
  (List.finite_length_eq Bool (e + f)).subset fun w hw => by
    simp only [Set.mem_ofPred_eq] at hw ⊢
    rw [bin_length_eq_count, hw.1, hw.2]

/-- There are `binom(e + f, e)` words with `e` letters `true` and `f` letters `false`. -/
theorem bin_words_ncard :
    ∀ e f : ℕ, {w : List Bool | w.count true = e ∧ w.count false = f}.ncard = (e + f).choose e
  | 0, 0 => by
    have : {w : List Bool | w.count true = 0 ∧ w.count false = 0} = {[]} := by
      ext w
      rcases w with _ | ⟨b, w⟩
      · simp
      · cases b <;> simp
    rw [this, Set.ncard_singleton]
    rfl
  | e + 1, 0 => by
    have : {w : List Bool | w.count true = e + 1 ∧ w.count false = 0} =
        List.cons true '' {w | w.count true = e ∧ w.count false = 0} := by
      ext w
      rcases w with _ | ⟨b, w⟩
      · simp
      · cases b <;> simp
    rw [this, Set.ncard_image_of_injective _ List.cons_injective, bin_words_ncard e 0]
    simp
  | 0, f + 1 => by
    have : {w : List Bool | w.count true = 0 ∧ w.count false = f + 1} =
        List.cons false '' {w | w.count true = 0 ∧ w.count false = f} := by
      ext w
      rcases w with _ | ⟨b, w⟩
      · simp
      · cases b <;> simp
    rw [this, Set.ncard_image_of_injective _ List.cons_injective, bin_words_ncard 0 f]
    simp
  | e + 1, f + 1 => by
    have : {w : List Bool | w.count true = e + 1 ∧ w.count false = f + 1} =
        List.cons true '' {w | w.count true = e ∧ w.count false = f + 1} ∪
          List.cons false '' {w | w.count true = e + 1 ∧ w.count false = f} := by
      ext w
      rcases w with _ | ⟨b, w⟩
      · simp
      · cases b <;> simp
    have hdisj : Disjoint (List.cons true '' {w | w.count true = e ∧ w.count false = f + 1})
        (List.cons false '' {w | w.count true = e + 1 ∧ w.count false = f}) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, -, rfl⟩ ⟨y, -, hy⟩
      simp at hy
    rw [this, Set.ncard_union_eq hdisj ((bin_words_finite _ _).image _)
      ((bin_words_finite _ _).image _), Set.ncard_image_of_injective _ List.cons_injective,
      Set.ncard_image_of_injective _ List.cons_injective, bin_words_ncard e (f + 1),
      bin_words_ncard (e + 1) f, show e + 1 + (f + 1) = e + (f + 1) + 1 by omega,
      Nat.choose_succ_succ, show e + 1 + f = e + (f + 1) by omega]

/-- The number of lattice paths from `(a, b)` to `(c, d)` is `binom((c - a) + (d - b), c - a)`.

In Lean: the end point is written `A + (e, f)` with `e, f ≥ 0`. -/
theorem bin_paths_count (A : ℤ × ℤ) (e f : ℕ) :
    (binLatticePaths A (A.1 + e, A.2 + f)).ncard = (e + f).choose e := by
  rw [binLatticePaths_eq, bin_words_ncard]

/-- The count of the paths from `A` to `B`, when `B = A + (e, f)`. -/
theorem bin_paths_count' {A B : ℤ × ℤ} {e f : ℕ} (h1 : B.1 = A.1 + e) (h2 : B.2 = A.2 + f) :
    (binLatticePaths A B).ncard = (e + f).choose e := by
  obtain ⟨b1, b2⟩ := B
  simp only at h1 h2
  subst h1 h2
  exact bin_paths_count A e f

/-- No path goes down: when `B.2 < A.2` there is no path from `A` to `B`. -/
theorem binLatticePaths_eq_empty {A B : ℤ × ℤ} (h : B.2 < A.2) : binLatticePaths A B = ∅ := by
  ext w
  simp only [binLatticePaths, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hw
  rw [binEnd_eq] at hw
  subst hw
  simp at h
  omega

/-- The set of paths from `A` to `B` is finite. -/
theorem binLatticePaths_finite (A B : ℤ × ℤ) : (binLatticePaths A B).Finite :=
  (bin_words_finite (B.1 - A.1).toNat (B.2 - A.2).toNat).subset fun w hw => by
    obtain ⟨b1, b2⟩ := B
    simp only [binLatticePaths, Set.mem_ofPred_eq, binEnd_eq, Prod.mk.injEq] at hw ⊢
    omega

/-! ### The reflection principle -/

/-- The mirror image `σ(x, y) = (y - t, x + t)` of a point in the line `y = x + t`. -/
def binMirror (t : ℤ) (P : ℤ × ℤ) : ℤ × ℤ :=
  (P.2 - t, P.1 + t)

theorem binMirror_mirror (t : ℤ) (P : ℤ × ℤ) : binMirror t (binMirror t P) = P := by
  ext <;> simp [binMirror]

theorem binMirror_move (t : ℤ) (P : ℤ × ℤ) (b : Bool) :
    binMirror t (binMove P b) = binMove (binMirror t P) (!b) := by
  cases b <;> ext <;> simp [binMirror, binMove] <;> ring

theorem binMirror_of_on {t : ℤ} {P : ℤ × ℤ} (h : P.2 = P.1 + t) : binMirror t P = P := by
  ext <;> simp [binMirror] <;> omega

theorem binMirror_on_iff (t : ℤ) (P : ℤ × ℤ) :
    (binMirror t P).2 = (binMirror t P).1 + t ↔ P.2 = P.1 + t := by
  simp only [binMirror]
  constructor <;> intro h <;> omega

theorem binTouches_nil (t : ℤ) (A : ℤ × ℤ) : BinTouches t A [] ↔ A.2 = A.1 + t := by
  simp [BinTouches]

theorem binTouches_cons (t : ℤ) (A : ℤ × ℤ) (b : Bool) (w : List Bool) :
    BinTouches t A (b :: w) ↔ A.2 = A.1 + t ∨ BinTouches t (binMove A b) w := by
  unfold BinTouches
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | zero => exact Or.inl (by simpa using h)
    | succ i => exact Or.inr ⟨i, by simpa using hi, by simpa using h⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact ⟨0, Nat.zero_le _, by simpa using h⟩
    · exact ⟨i + 1, by simpa using hi, by simpa using h⟩

/-- Reflect the steps of `w` from `P` up to the first point on the line `y = x + t`. -/
def binReflect (t : ℤ) : ℤ × ℤ → List Bool → List Bool
  | _, [] => []
  | P, b :: w => if P.2 = P.1 + t then b :: w else (!b) :: binReflect t (binMove P b) w

/-- The reflected path starts at the mirror image of `A` and ends where the path ends. -/
theorem binEnd_reflect (t : ℤ) : ∀ (A : ℤ × ℤ) (w : List Bool), BinTouches t A w →
    binEnd (binMirror t A) (binReflect t A w) = binEnd A w
  | A, [], h => by
    rw [binTouches_nil] at h
    simp [binReflect, binMirror_of_on h]
  | A, b :: w, h => by
    by_cases hA : A.2 = A.1 + t
    · simp only [binReflect, ite_eq_left hA, binMirror_of_on hA]
    · rw [binTouches_cons] at h
      simp only [binReflect, ite_eq_right hA, binEnd_cons]
      rw [← binMirror_move]
      exact binEnd_reflect t (binMove A b) w (h.resolve_left hA)

/-- Reflecting twice gives the path back. -/
theorem binReflect_reflect (t : ℤ) : ∀ (A : ℤ × ℤ) (w : List Bool),
    binReflect t (binMirror t A) (binReflect t A w) = w
  | A, [] => by simp [binReflect]
  | A, b :: w => by
    by_cases hA : A.2 = A.1 + t
    · rw [binMirror_of_on hA]
      simp only [binReflect, ite_eq_left hA]
    · have hA' : ¬ (binMirror t A).2 = (binMirror t A).1 + t := by rwa [binMirror_on_iff]
      simp only [binReflect, ite_eq_right hA, ite_eq_right hA', Bool.not_not]
      rw [← binMirror_move, binReflect_reflect t (binMove A b) w]

/-- The reflected path touches the line too. -/
theorem binTouches_reflect (t : ℤ) : ∀ (A : ℤ × ℤ) (w : List Bool), BinTouches t A w →
    BinTouches t (binMirror t A) (binReflect t A w)
  | A, [], h => by
    rw [binTouches_nil] at h
    simp only [binReflect]
    rw [binTouches_nil, binMirror_on_iff]
    exact h
  | A, b :: w, h => by
    by_cases hA : A.2 = A.1 + t
    · simp only [binReflect, ite_eq_left hA, binMirror_of_on hA]
      exact h
    · rw [binTouches_cons] at h
      simp only [binReflect, ite_eq_right hA]
      rw [binTouches_cons, ← binMirror_move]
      exact Or.inr (binTouches_reflect t (binMove A b) w (h.resolve_left hA))

/-- A path that starts on or above the line `y = x + t` and ends on or below it touches it,
since each step changes `y - x` by 1. -/
theorem binTouches_of_cross (t : ℤ) : ∀ (A : ℤ × ℤ) (w : List Bool), A.1 + t ≤ A.2 →
    (binEnd A w).2 ≤ (binEnd A w).1 + t → BinTouches t A w
  | A, [], h1, h2 => by
    rw [binTouches_nil]
    simp only [binEnd_nil] at h2
    omega
  | A, b :: w, h1, h2 => by
    rw [binTouches_cons]
    by_cases hA : A.2 = A.1 + t
    · exact Or.inl hA
    · refine Or.inr (binTouches_of_cross t (binMove A b) w ?_ h2)
      cases b <;> simp only [binMove] <;> simp <;> omega

/-- A path from a point below the line `y = x + t` that does not touch the line stays below
it. -/
theorem bin_below_of_not_touches (t : ℤ) : ∀ (A : ℤ × ℤ) (w : List Bool), A.2 < A.1 + t →
    ¬ BinTouches t A w → ∀ i ≤ w.length,
      (binEnd A (w.take i)).2 < (binEnd A (w.take i)).1 + t
  | A, [], hA, _, i, hi => by
    simp only [List.length_nil, Nat.le_zero] at hi
    subst hi
    simpa using hA
  | A, b :: w, hA, hT, i, hi => by
    rw [binTouches_cons, not_or] at hT
    cases i with
    | zero => simpa using hA
    | succ i =>
      simp only [List.take_succ_cons, binEnd_cons]
      have h0 : ¬ (binMove A b).2 = (binMove A b).1 + t := fun h =>
        hT.2 ⟨0, Nat.zero_le _, by simpa using h⟩
      have hm : (binMove A b).2 < (binMove A b).1 + t := by
        cases b <;> simp only [binMove] at h0 ⊢ <;> simp at h0 ⊢ <;> omega
      exact bin_below_of_not_touches t (binMove A b) w hm hT.2 i (by simpa using hi)

/-- A path whose points all lie below the line does not touch it. -/
theorem bin_not_touches_of_below {t : ℤ} {A : ℤ × ℤ} {w : List Bool}
    (h : ∀ i ≤ w.length, (binEnd A (w.take i)).2 < (binEnd A (w.take i)).1 + t) :
    ¬ BinTouches t A w := by
  rintro ⟨i, hi, hi'⟩
  have := h i hi
  omega

/-- Let `L` be the line `y = x + t`, and let `A` and `B` be points with integer coordinates
below `L`. Let `A' = σ(A)` be the mirror image of `A` in `L`. The number of lattice paths from
`A` to `B` that touch `L` equals the number of all lattice paths from `A'` to `B`.

In Lean: `σ(x, y) = (y - t, x + t)` is `binMirror t`, and "below `L`" is `y < x + t`. The
bijection is `binReflect t A`, which reflects the part of a path before its first touch. -/
@[book "thm:reflection-principle"]
theorem bin_reflection_principle {t : ℤ} {A B : ℤ × ℤ} (hA : A.2 < A.1 + t)
    (hB : B.2 < B.1 + t) :
    {w | w ∈ binLatticePaths A B ∧ BinTouches t A w}.ncard =
      (binLatticePaths (binMirror t A) B).ncard := by
  apply Set.ncard_congr (fun w _ => binReflect t A w)
  · rintro w ⟨hw, hT⟩
    change binEnd (binMirror t A) (binReflect t A w) = B
    rw [binEnd_reflect t A w hT]
    exact hw
  · intro v w _ _ h
    have := congrArg (binReflect t (binMirror t A)) h
    rwa [binReflect_reflect, binReflect_reflect] at this
  · intro v hv
    have hv' : binEnd (binMirror t A) v = B := hv
    have hT : BinTouches t (binMirror t A) v := by
      apply binTouches_of_cross
      · simp only [binMirror]
        omega
      · rw [hv']
        omega
    refine ⟨binReflect t (binMirror t A) v, ⟨?_, ?_⟩, ?_⟩
    · change binEnd A _ = B
      have := binEnd_reflect t (binMirror t A) v hT
      rwa [binMirror_mirror, hv'] at this
    · have := binTouches_reflect t (binMirror t A) v hT
      rwa [binMirror_mirror] at this
    · have := binReflect_reflect t (binMirror t A) v
      rwa [binMirror_mirror] at this

/-- The paths from `A` to `B` that do not touch the line `y = x + t`, for `A` below it, are the
paths whose points all lie below it, and their number is the number of all paths minus the
number of those that touch it. -/
theorem bin_paths_not_touching {t : ℤ} {A B : ℤ × ℤ} (hA : A.2 < A.1 + t) :
    {w | w ∈ binLatticePaths A B ∧ ∀ i ≤ w.length,
        (binEnd A (w.take i)).2 < (binEnd A (w.take i)).1 + t}.ncard =
      (binLatticePaths A B).ncard - {w | w ∈ binLatticePaths A B ∧ BinTouches t A w}.ncard := by
  have hset : {w | w ∈ binLatticePaths A B ∧ ∀ i ≤ w.length,
      (binEnd A (w.take i)).2 < (binEnd A (w.take i)).1 + t} =
      binLatticePaths A B \ {w | w ∈ binLatticePaths A B ∧ BinTouches t A w} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_and]
    constructor
    · rintro ⟨hw, hb⟩
      exact ⟨hw, fun _ => bin_not_touches_of_below hb⟩
    · rintro ⟨hw, hT⟩
      exact ⟨hw, bin_below_of_not_touches t A w hA (hT hw)⟩
  have hsub : {w | w ∈ binLatticePaths A B ∧ BinTouches t A w} ⊆ binLatticePaths A B :=
    fun w hw => hw.1
  rw [hset, Set.ncard_sdiff' hsub (binLatticePaths_finite A B)]

/-- Let `m ≥ n ≥ 0`. The number of lattice paths from `(0, 0)` to `(m, n)` whose points all
satisfy `y ≤ x` is `binom(m + n, n) - binom(m + n, n - 1) = (m - n + 1) / (m + 1) binom(m + n, n)`.

In Lean: `binom(m + n, n - 1)` is written `binom(m + n, m + 1)`, its value by symmetry, which is
0 for `n = 0` as in the book. The second form is an equation in `ℚ`. -/
@[book "cor:bin-paths-below"]
theorem bin_paths_below {m n : ℕ} (hnm : n ≤ m) :
    {w | w ∈ binLatticePaths (0, 0) (m, n) ∧ ∀ i ≤ w.length,
        (binEnd (0, 0) (w.take i)).2 ≤ (binEnd (0, 0) (w.take i)).1}.ncard =
      (m + n).choose n - (m + n).choose (m + 1) ∧
    (((m + n).choose n - (m + n).choose (m + 1) : ℕ) : ℚ) =
      ((m : ℚ) - n + 1) / (m + 1) * (m + n).choose n := by
  have hA : ((0, 0) : ℤ × ℤ).2 < ((0, 0) : ℤ × ℤ).1 + 1 := by simp
  have hB : ((m, n) : ℤ × ℤ).2 < ((m, n) : ℤ × ℤ).1 + 1 := by simp; omega
  have hset : {w | w ∈ binLatticePaths (0, 0) (m, n) ∧ ∀ i ≤ w.length,
      (binEnd (0, 0) (w.take i)).2 ≤ (binEnd (0, 0) (w.take i)).1} =
      {w | w ∈ binLatticePaths (0, 0) (m, n) ∧ ∀ i ≤ w.length,
        (binEnd (0, 0) (w.take i)).2 < (binEnd (0, 0) (w.take i)).1 + 1} := by
    ext w
    simp only [Set.mem_ofPred_eq, Int.lt_add_one_iff]
  have hP : (binLatticePaths (0, 0) ((m : ℤ), (n : ℤ))).ncard = (m + n).choose n := by
    rw [bin_paths_count' (e := m) (f := n) (by simp) (by simp), Nat.choose_symm_add]
  have hT : {w | w ∈ binLatticePaths (0, 0) ((m : ℤ), (n : ℤ)) ∧ BinTouches 1 (0, 0) w}.ncard =
      (m + n).choose (m + 1) := by
    rw [bin_reflection_principle hA hB]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [binLatticePaths_eq_empty (by simp [binMirror]), Set.ncard_empty,
        Nat.choose_eq_zero_of_lt (by omega)]
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [bin_paths_count' (e := m + 1) (f := n') (by simp [binMirror])
        (by simp [binMirror]; ring), show m + 1 + n' = m + (n' + 1) by omega]
  have hcount := bin_paths_not_touching (B := ((m : ℤ), (n : ℤ))) hA
  rw [hP, hT] at hcount
  refine ⟨hset ▸ hcount, ?_⟩
  have hid := Nat.choose_succ_right_eq (m + n) m
  rw [show m + n - m = n by omega, Nat.choose_symm_add] at hid
  have hle : (m + n).choose (m + 1) ≤ (m + n).choose n := by
    apply Nat.le_of_mul_le_mul_right (c := m + 1) _ (Nat.succ_pos m)
    rw [hid]
    exact Nat.mul_le_mul_left _ (by omega)
  have hq : ((m + n).choose (m + 1) : ℚ) * (m + 1) = (m + n).choose n * n := by
    exact_mod_cast hid
  rw [Nat.cast_sub hle, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linear_combination (-1 : ℚ) * hq

/-! ### The ballot problem -/

/-- Let `a > b ≥ 0` be integers. In an election, candidate `A` gets `a` votes and candidate `B`
gets `b` votes. Of the `binom(a + b, a)` orders in which the votes can be counted, exactly
`(a - b) / (a + b) binom(a + b, a)` have `A` strictly ahead after each vote.

In Lean: an order of counting is a word `w : List Bool` with `a` letters `true` (votes for `A`)
and `b` letters `false` (votes for `B`). After `i` votes the counts are those of `w.take i`. The
second count is an equation in `ℚ`. -/
@[book "thm:ballot"]
theorem bin_ballot {a b : ℕ} (hab : b < a) :
    {w : List Bool | w.count true = a ∧ w.count false = b}.ncard = (a + b).choose a ∧
    ({w : List Bool | (w.count true = a ∧ w.count false = b) ∧ ∀ i, 1 ≤ i → i ≤ w.length →
        (w.take i).count false < (w.take i).count true}.ncard : ℚ) =
      ((a : ℚ) - b) / (a + b) * (a + b).choose a := by
  refine ⟨bin_words_ncard a b, ?_⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hab)
  have hA : ((1, 0) : ℤ × ℤ).2 < ((1, 0) : ℤ × ℤ).1 + 0 := by simp
  have hB : (((a + 1 : ℕ) : ℤ), (b : ℤ)).2 < (((a + 1 : ℕ) : ℤ), (b : ℤ)).1 + 0 := by
    simp only [add_zero]
    omega
  -- An order where `A` stays ahead begins with a vote for `A`; the rest is a path from `(1, 0)`.
  have hset : {w : List Bool | (w.count true = a + 1 ∧ w.count false = b) ∧ ∀ i, 1 ≤ i →
      i ≤ w.length → (w.take i).count false < (w.take i).count true} =
      List.cons true '' {w | w ∈ binLatticePaths (1, 0) (((a + 1 : ℕ) : ℤ), (b : ℤ)) ∧
        ∀ i ≤ w.length, (binEnd (1, 0) (w.take i)).2 < (binEnd (1, 0) (w.take i)).1 + 0} := by
    ext w
    rcases w with _ | ⟨c, w⟩
    · simp
    · cases c
      · simp only [Set.mem_ofPred_eq, Set.mem_image, List.cons.injEq, Bool.true_eq_false,
          false_and, and_false, exists_false, iff_false, not_and, not_forall, not_lt]
        intro _
        exact ⟨1, le_refl 1, by simp, by simp⟩
      · simp only [Set.mem_ofPred_eq, Set.mem_image, List.cons.injEq, true_and,
          exists_eq_right, binLatticePaths, binEnd_eq, Prod.mk.injEq, List.count_cons,
          List.length_cons]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨by simp at h1 ⊢; omega, by simp at h2 ⊢; omega⟩, fun j hj => ?_⟩
          have := h3 (j + 1) (by omega) (by omega)
          simp only [List.take_succ_cons, List.count_cons] at this
          simp at this ⊢
          omega
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨by simp at h1 ⊢; omega, by simp at h2 ⊢; omega⟩, fun i hi1 hi2 => ?_⟩
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          have := h3 j (by omega)
          simp only [List.take_succ_cons, List.count_cons]
          simp at this ⊢
          omega
  have hP : (binLatticePaths (1, 0) (((a + 1 : ℕ) : ℤ), (b : ℤ))).ncard = (a + b).choose a :=
    bin_paths_count' (e := a) (f := b) (by simp; ring) (by simp)
  have hT : {w | w ∈ binLatticePaths (1, 0) (((a + 1 : ℕ) : ℤ), (b : ℤ)) ∧
      BinTouches 0 (1, 0) w}.ncard = (a + b).choose (a + 1) := by
    rw [bin_reflection_principle hA hB]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [binLatticePaths_eq_empty (by simp [binMirror]), Set.ncard_empty,
        Nat.choose_eq_zero_of_lt (by omega)]
    · obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
      rw [bin_paths_count' (e := a + 1) (f := b') (by simp [binMirror]) (by simp [binMirror]; ring),
        show a + 1 + b' = a + (b' + 1) by omega]
  have hle : (a + b).choose (a + 1) ≤ (a + b).choose a := by
    rw [← hP, ← hT]
    exact Set.ncard_le_ncard (fun w hw => hw.1) (binLatticePaths_finite _ _)
  rw [hset, Set.ncard_image_of_injective _ List.cons_injective, bin_paths_not_touching hA, hP, hT,
    Nat.cast_sub hle]
  have h1 := Nat.add_one_mul_choose_eq (a + b) a
  have h2 := Nat.choose_mul_succ_eq (a + b) (a + 1)
  rw [show a + b + 1 - (a + 1) = b by omega] at h2
  have h1' : ((a + b + 1 : ℕ) : ℚ) * (a + b).choose a = (a + b + 1).choose (a + 1) * (a + 1) := by
    exact_mod_cast h1
  have h2' : ((a + b).choose (a + 1) : ℚ) * (a + b + 1) = (a + b + 1).choose (a + 1) * b := by
    exact_mod_cast h2
  rw [show a + 1 + b = a + b + 1 by omega, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  push_cast at h1' ⊢
  linear_combination h1' - h2'

/-! ### Binomial coefficients modulo a prime -/

/-- Let `p` be a prime. Then `p` divides `binom(p, k)` for `0 < k < p`, and so
`(1 + x) ^ p ≡ 1 + x ^ p (mod p)`. More generally, `(1 + x) ^ (p ^ j) ≡ 1 + x ^ (p ^ j) (mod p)`
for each `j ≥ 0`.

In Lean: two polynomials with integer coefficients are congruent modulo `p` when their images in
`(ZMod p)[X]` are equal, so the congruences are equations in `(ZMod p)[X]`. -/
@[book "prop:bin-prime-row"]
theorem bin_prime_row (p : ℕ) [hp : Fact p.Prime] :
    (∀ k, 0 < k → k < p → p ∣ p.choose k) ∧
    (1 + X : (ZMod p)[X]) ^ p = 1 + X ^ p ∧
    ∀ j : ℕ, (1 + X : (ZMod p)[X]) ^ p ^ j = 1 + X ^ p ^ j := by
  refine ⟨fun k hk hkp => Nat.Prime.dvd_choose_self hp.out hk.ne' hkp, ?_, fun j => ?_⟩
  · rw [add_pow_char, one_pow]
  · rw [add_pow_char_pow, one_pow]

/-- Let `j ≥ 0`.

1. The entries `binom(2 ^ j, k)` with `0 < k < 2 ^ j` are even.
2. All entries `binom(2 ^ j - 1, k)` with `0 ≤ k ≤ 2 ^ j - 1` are odd.
3. For `0 ≤ r < 2 ^ j` and all `k`, `binom(2 ^ j + r, k) ≡ binom(r, k) + binom(r, k - 2 ^ j)
   (mod 2)`.

In Lean: `k` is a natural number, and the term `binom(r, k - 2 ^ j)`, which is 0 for `k < 2 ^ j`,
is written with an `if`. -/
@[book "prop:pascal-mod-2"]
theorem bin_pascal_mod_two (j : ℕ) :
    (∀ k, 0 < k → k < 2 ^ j → Even ((2 ^ j).choose k)) ∧
    (∀ k ≤ 2 ^ j - 1, Odd ((2 ^ j - 1).choose k)) ∧
    ∀ r < 2 ^ j, ∀ k, (2 ^ j + r).choose k ≡
      r.choose k + (if 2 ^ j ≤ k then r.choose (k - 2 ^ j) else 0) [MOD 2] := by
  have h1 : ∀ k, 0 < k → k < 2 ^ j → Even ((2 ^ j).choose k) := fun k hk hkj =>
    even_iff_two_dvd.mpr (Nat.prime_two.dvd_choose_pow hk.ne' hkj.ne)
  have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  refine ⟨h1, fun k => ?_, fun r _ k => ?_⟩
  · induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hpas : (2 ^ j).choose (k + 1) =
          (2 ^ j - 1).choose k + (2 ^ j - 1).choose (k + 1) := by
        obtain ⟨q, hq⟩ : ∃ q, 2 ^ j = q + 1 := ⟨2 ^ j - 1, by omega⟩
        rw [hq, Nat.add_sub_cancel]
        exact Nat.choose_succ_succ q k
      have he := h1 (k + 1) (Nat.succ_pos k) (by omega)
      rw [hpas, Nat.even_add] at he
      have ho := ih (by omega)
      rw [← Nat.not_even_iff_odd] at ho ⊢
      exact fun h => ho (he.mpr h)
  · rw [← ZMod.natCast_eq_natCast_iff]
    have hpoly : (1 + X : (ZMod 2)[X]) ^ (2 ^ j + r) = (1 + X ^ 2 ^ j) * (1 + X) ^ r := by
      rw [pow_add, add_pow_char_pow, one_pow]
    have := congrArg (fun q => q.coeff k) hpoly
    simp only [coeff_one_add_X_pow, add_mul, one_mul, coeff_add, coeff_X_pow_mul'] at this
    rw [this, Nat.cast_add, Nat.cast_ite, Nat.cast_zero]

/-- Let `s(n)` be the number of digits 1 in the binary form of `n`. Row `n` of Pascal's triangle
has exactly `2 ^ s(n)` odd entries.

In Lean: the binary digits of `n` are `Nat.digits 2 n`, so `s(n)` is `(Nat.digits 2 n).count 1`.
The entries of row `n` are `binom(n, k)` for `k < n + 1`. -/
@[book "cor:bin-odd-entries"]
theorem bin_odd_entries (n : ℕ) :
    ((range (n + 1)).filter fun k => Odd (n.choose k)).card = 2 ^ (Nat.digits 2 n).count 1 := by
  have hA : ((range (n + 1)).filter fun k => Odd (n.choose k)).card =
      ∑ k ∈ range (n + 1), n.choose k % 2 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases Nat.mod_two_eq_zero_or_one (n.choose k) with h | h <;> simp [Nat.odd_iff, h]
  rw [hA]
  clear hA
  have htwo : ∀ (g : ℕ → ℕ) (N : ℕ),
      ∑ k ∈ range (2 * N), g k = ∑ k ∈ range N, (g (2 * k) + g (2 * k + 1)) := by
    intro g N
    induction N with
    | zero => simp
    | succ N ihN =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ihN, Finset.sum_range_succ]
      ring
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hm : n / 2 < n := Nat.div_lt_self hn (by norm_num)
  have hext : ∑ k ∈ range (n + 1), n.choose k % 2 =
      ∑ k ∈ range (2 * (n / 2 + 1)), n.choose k % 2 := by
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k hk hk'
      simp only [Finset.mem_range] at hk hk'
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.zero_mod]
  have hl : ∀ k, n.choose k % 2 = (n % 2).choose (k % 2) * (n / 2).choose (k / 2) % 2 :=
    fun k => Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
  have e1 : ∀ k : ℕ, 2 * k % 2 = 0 := fun k => by omega
  have e2 : ∀ k : ℕ, (2 * k + 1) % 2 = 1 := fun k => by omega
  have e3 : ∀ k : ℕ, 2 * k / 2 = k := fun k => by omega
  have e4 : ∀ k : ℕ, (2 * k + 1) / 2 = k := fun k => by omega
  rw [hext, htwo]
  simp only [hl, e1, e2, e3, e4]
  rw [Nat.digits_def' (by norm_num) hn, List.count_cons]
  have ih' := ih (n / 2) hm
  rcases Nat.mod_two_eq_zero_or_one n with hd | hd
  · simpa [hd] using ih'
  · simp only [hd, Nat.choose_self, Nat.choose_zero_right, one_mul, beq_self_eq_true,
      ↓reduceIte]
    rw [Finset.sum_add_distrib, ih', pow_succ]
    ring

/-- Let `p` be a prime, and write `n` and `k` in base `p`:
`n = n₀ + n₁ p + ... + n_r p ^ r` and `k = k₀ + k₁ p + ... + k_r p ^ r`, with all digits
`n_i, k_i` in `{0, 1, ..., p - 1}`. Then
`binom(n, k) ≡ binom(n₀, k₀) binom(n₁, k₁) ... binom(n_r, k_r) (mod p)`.

In Lean: the digits are maps `nd kd : ℕ → ℕ`. The proof is by induction on `r` from Mathlib's
step `Choose.choose_modEq_choose_mod_mul_choose_div_nat`. Mathlib's own form of the theorem is
`Choose.choose_modEq_prod_range_choose_nat`. -/
@[book "thm:lucas"]
theorem bin_lucas (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (nd kd : ℕ → ℕ)
    (hn : ∀ i ≤ r, nd i < p) (hk : ∀ i ≤ r, kd i < p) :
    (∑ i ∈ range (r + 1), nd i * p ^ i).choose (∑ i ∈ range (r + 1), kd i * p ^ i) ≡
      ∏ i ∈ range (r + 1), (nd i).choose (kd i) [MOD p] := by
  induction r generalizing nd kd with
  | zero => simp only [zero_add, Finset.sum_range_one, Finset.prod_range_one, pow_zero,
      mul_one]; rfl
  | succ r ih =>
    have hsplit : ∀ d : ℕ → ℕ, ∑ i ∈ range (r + 1 + 1), d i * p ^ i =
        d 0 + (∑ i ∈ range (r + 1), d (i + 1) * p ^ i) * p := by
      intro d
      rw [Finset.sum_range_succ', Finset.sum_mul, add_comm, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ]
      ring
    have hp0 : 0 < p := hp.out.pos
    have hmod : ∀ x y : ℕ, x < p → (x + y * p) % p = x := fun x y hx => by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    have hdiv : ∀ x y : ℕ, x < p → (x + y * p) / p = y := fun x y hx => by
      rw [Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hx, zero_add]
    have hn0 := hn 0 (Nat.zero_le _)
    have hk0 := hk 0 (Nat.zero_le _)
    rw [hsplit nd, hsplit kd, Finset.prod_range_succ']
    refine (Choose.choose_modEq_choose_mod_mul_choose_div_nat).trans ?_
    rw [hmod _ _ hn0, hmod _ _ hk0, hdiv _ _ hn0, hdiv _ _ hk0, mul_comm]
    exact Nat.ModEq.mul_right _ (ih (fun i => nd (i + 1)) (fun i => kd (i + 1))
      (fun i hi => hn (i + 1) (by omega)) (fun i hi => hk (i + 1) (by omega)))

end Math3.D1
