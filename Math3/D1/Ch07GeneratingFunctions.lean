/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Math3.D1.Ch05InclusionExclusion

/-!
# D1 Chapter 7: Generating functions

This module states and proves the results of Chapter 7 of the volume D1.

* A formal power series is Mathlib's `PowerSeries ℝ`, written `ℝ⟦X⟧`, with the coefficient
  `[x^n] A = coeff n A`. The ordinary generating function of a sequence is `dgfOgf a`. The product
  is the convolution of the coefficients, and the derivative is Mathlib's `d⁄dX`.
* The formal geometric series, the inverse of a series with a nonzero constant term, and the
  powers `1 / (1 - c x)^k`.
* A linear recurrence with constant coefficients holds exactly when `A(x) Q(x)` is a polynomial of
  degree less than `k`, and the number of ways to make change is a coefficient of a product.
* The Catalan numbers count binary trees (Mathlib's `BinaryTree Unit`), their series satisfies
  `C = 1 + x C^2`, and `C_n = binom(2n, n) / (n + 1)`. They also count Dyck paths and the
  triangulations of a convex polygon, here the maximal sets of non-crossing diagonals.
* Integer partitions as decreasing lists, Euler's product for `p(n)`, the theorem that odd parts
  and distinct parts give the same count (from Mathlib's `Nat.Partition`), and the algorithm that
  computes `p(0), ..., p(n)`.
* Exponential generating functions: the binomial convolution, `E(ax) E(bx) = E((a + b) x)` with
  Mathlib's `PowerSeries.exp`, and the series `(E(x) - 1)^k` of the surjections.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D1

open Finset hiding mk
open PowerSeries Nat
open scoped PowerSeries.WithPiTopology

/-! ### Formal power series -/

/-- **Formal power series.** A formal power series is a sequence `(a_0, a_1, a_2, ...)` of real
numbers, written as `A(x) = ∑_{n ≥ 0} a_n x^n = a_0 + a_1 x + a_2 x^2 + ...`. The number `a_n` is
the coefficient of `x^n` in `A(x)`, and we write it `[x^n] A(x)`. Two formal power series are
equal when they have the same coefficient of `x^n` for each `n ≥ 0`.

In Lean: Mathlib's `PowerSeries ℝ`. The coefficient `[x^n] A(x)` is `coeff n A`, and
`dgf_series_ext` is the rule for equality. -/
@[book "def:formal-power-series"]
abbrev DgfSeries : Type := PowerSeries ℝ

/-- Two formal power series are equal when they have the same coefficients. -/
theorem dgf_series_ext (A B : DgfSeries) : A = B ↔ ∀ n, coeff n A = coeff n B :=
  PowerSeries.ext_iff

/-- **Ordinary generating function.** The ordinary generating function of a sequence `(a_n)` is
the formal power series `∑_{n ≥ 0} a_n x^n`.

In Lean: this is Mathlib's `PowerSeries.mk a` (`dgfOgf_eq_mk`). -/
@[book "def:ordinary-generating-function"]
noncomputable def dgfOgf (a : ℕ → ℝ) : DgfSeries :=
  PowerSeries.mk a

theorem dgfOgf_eq_mk (a : ℕ → ℝ) : dgfOgf a = PowerSeries.mk a :=
  rfl

@[simp]
theorem coeff_dgfOgf (a : ℕ → ℝ) (n : ℕ) : coeff n (dgfOgf a) = a n :=
  coeff_mk n a

/-- **Product as a convolution.** The product of `A(x) = ∑ a_n x^n` and `B(x) = ∑ b_n x^n` is
the series `∑ c_n x^n` with `c_n = ∑_{k=0}^{n} a_k b_{n-k}`. This product agrees with the product
of polynomials, and it is commutative and associative. It distributes over the sum, and the series
`1` is its unit.

In Lean: Mathlib's product on `ℝ⟦X⟧`; the first part gives its coefficients, and the second part
says that the map from polynomials to series keeps products. -/
@[book "prop:convolution-product"]
theorem dgf_convolution_product :
    (∀ (A B : DgfSeries) (n : ℕ),
      coeff n (A * B) = ∑ k ∈ range (n + 1), coeff k A * coeff (n - k) B) ∧
    (∀ p q : Polynomial ℝ, ((p * q : Polynomial ℝ) : DgfSeries) = (p : DgfSeries) * q) ∧
    (∀ A B : DgfSeries, A * B = B * A) ∧
    (∀ A B C : DgfSeries, A * B * C = A * (B * C)) ∧
    (∀ A B C : DgfSeries, A * (B + C) = A * B + A * C) ∧
    (∀ A : DgfSeries, 1 * A = A ∧ A * 1 = A) := by
  refine ⟨fun A B n => ?_, fun p q => Polynomial.coe_mul p q, mul_comm, mul_assoc, mul_add,
    fun A => ⟨one_mul A, mul_one A⟩⟩
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j B)]

/-- The coefficients of the derivative: `A'(x) = ∑_{n ≥ 0} (n + 1) a_{n+1} x^n`. -/
theorem dgf_coeff_derivative (A : DgfSeries) (n : ℕ) :
    coeff n (d⁄dX A) = (n + 1) * coeff (n + 1) A := by
  rw [coeff_derivative, mul_comm]

/-- **Rules for the derivative.** For formal power series `A(x)` and `B(x)` and a number `c`,
`(A + B)' = A' + B'`, `(c A)' = c A'` and `(A B)' = A' B + A B'`. A series has the derivative 0
exactly when it is a constant `a_0`.

In Lean: the derivative is Mathlib's `d⁄dX` (see `dgf_coeff_derivative`), and the constant
series `a_0` is `C (coeff 0 A)`. -/
@[book "prop:gf-derivative"]
theorem dgf_derivative_rules :
    (∀ A B : DgfSeries, d⁄dX (A + B) = d⁄dX A + d⁄dX B) ∧
    (∀ (c : ℝ) (A : DgfSeries), d⁄dX (c • A) = c • d⁄dX A) ∧
    (∀ A B : DgfSeries, d⁄dX (A * B) = d⁄dX A * B + A * d⁄dX B) ∧
    (∀ A : DgfSeries, d⁄dX A = 0 ↔ A = C (coeff 0 A)) := by
  refine ⟨fun A B => map_add _ A B, fun c A => Derivation.map_smul _ c A, fun A B => ?_,
    fun A => ?_⟩
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  · constructor
    · intro h
      ext n
      rcases n with _ | n
      · simp
      · have h' := congrArg (coeff n) h
        rw [coeff_derivative, map_zero] at h'
        rw [coeff_C, ite_eq_right n.succ_ne_zero]
        have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
        exact (mul_eq_zero.1 h').resolve_right (by exact_mod_cast hn)
    · intro h
      rw [h, derivative_C]

/-! ### The geometric series and inverses -/

/-- **The formal geometric series.** For each number `c`, `(1 - c x) ∑_{n ≥ 0} c^n x^n = 1`. In
particular `(1 - x)(1 + x + x^2 + ...) = 1`.

In Lean: the series `c x` is `C c * X`. -/
@[book "thm:geometric-series-formal"]
theorem dgf_geometric_series (c : ℝ) :
    (1 - C c * X) * mk (fun n => c ^ n) = (1 : DgfSeries) ∧
      (1 - X) * mk (fun _ => (1 : ℝ)) = (1 : DgfSeries) := by
  have key : ∀ c : ℝ, (1 - C c * X) * mk (fun n => c ^ n) = (1 : DgfSeries) := by
    intro c
    ext n
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_one]
    rcases n with _ | n
    · simp
    · rw [coeff_succ_X_mul, coeff_mk, coeff_mk, pow_succ, ite_eq_right n.succ_ne_zero]
      ring
  refine ⟨key c, ?_⟩
  have h1 := key 1
  simp only [map_one, one_mul, one_pow] at h1
  exact h1

/-- A sum `∑_{k=1}^{n} f(k)` as a sum over `range n`. -/
theorem dgf_sum_Icc_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- A product `∏_{k=1}^{n} f(k)` as a product over `range n`. -/
theorem dgf_prod_Icc_one {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ k ∈ Icc 1 n, f k = ∏ k ∈ range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

/-- **Which series have an inverse.** A formal power series `A(x) = ∑ a_n x^n` has an inverse
exactly when `a_0 ≠ 0`. The inverse is then unique. Its coefficients are `b_0 = 1 / a_0` and, for
`n ≥ 1`, `b_n = -(1 / a_0) ∑_{k=1}^{n} a_k b_{n-k}`.

In Lean: an inverse of `A` is a series `B` with `A * B = 1`. Mathlib writes it `A⁻¹`. -/
@[book "prop:gf-inverse"]
theorem dgf_inverse (A : DgfSeries) :
    ((∃ B : DgfSeries, A * B = 1) ↔ coeff 0 A ≠ 0) ∧
    (∀ B B' : DgfSeries, A * B = 1 → A * B' = 1 → B = B') ∧
    (∀ B : DgfSeries, A * B = 1 → coeff 0 B = 1 / coeff 0 A ∧
      ∀ n, 1 ≤ n → coeff n B = -(1 / coeff 0 A) * ∑ k ∈ Icc 1 n, coeff k A * coeff (n - k) B) := by
  have h0 : ∀ B : DgfSeries, A * B = 1 → coeff 0 A * coeff 0 B = 1 := by
    intro B h
    simpa using congrArg (coeff 0) h
  refine ⟨⟨fun ⟨B, hB⟩ => left_ne_zero_of_mul_eq_one (h0 B hB), fun h => ⟨A⁻¹, ?_⟩⟩,
    fun B B' hB hB' => ?_, fun B hB => ⟨eq_one_div_of_mul_eq_one_right (h0 B hB), ?_⟩⟩
  · exact PowerSeries.mul_inv_cancel A (by simpa using h)
  · calc B = B * (A * B') := by rw [hB', mul_one]
      _ = (A * B) * B' := by ring
      _ = B' := by rw [hB, one_mul]
  · intro n hn
    have ha : coeff 0 A ≠ 0 := left_ne_zero_of_mul_eq_one (h0 B hB)
    have h := congrArg (coeff n) hB
    rw [coeff_one, ite_eq_right (by omega), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j B),
      Finset.sum_range_succ'] at h
    rw [dgf_sum_Icc_one (fun k => coeff k A * coeff (n - k) B)]
    simp only [Nat.sub_zero] at h
    field_simp
    linarith

/-- **Powers of `1 / (1 - x)`.** For each integer `k ≥ 1` and each number `c`,
`1 / (1 - c x)^k = ∑_{n ≥ 0} binom(n + k - 1, k - 1) c^n x^n`.

In Lean: `1 / Q` is Mathlib's inverse `Q⁻¹` on `ℝ⟦X⟧`. The proof uses Mathlib's
`PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one` and puts `c x` in for `x` with `rescale`. -/
@[book "prop:gf-negative-powers"]
theorem dgf_negative_powers {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    (((1 - C c * X) ^ k : DgfSeries))⁻¹ =
      mk (fun n => ((n + k - 1).choose (k - 1) : ℝ) * c ^ n) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have h := congrArg (rescale c) (mk_add_choose_mul_one_sub_pow_eq_one (S := ℝ) (d := d))
  rw [map_mul, map_pow, map_sub, map_one, rescale_X] at h
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  convert h using 2
  ext n
  rw [coeff_mk, coeff_rescale, coeff_mk, show n + (d + 1) - 1 = d + n by omega,
    Nat.add_sub_cancel, mul_comm]

/-! ### Recurrences and making change -/

/-- The series `Q(x) = 1 - c_1 x - c_2 x^2 - ... - c_k x^k` of a recurrence. -/
noncomputable def dgfRecQ (k : ℕ) (c : ℕ → ℝ) : DgfSeries :=
  1 - ∑ i ∈ Icc 1 k, C (c i) * X ^ i

theorem dgf_coeff_mul_recQ (k : ℕ) (c a : ℕ → ℝ) (n : ℕ) :
    coeff n (mk a * dgfRecQ k c) =
      a n - ∑ i ∈ Icc 1 k, if i ≤ n then c i * a (n - i) else 0 := by
  rw [dgfRecQ, mul_sub, mul_one, Finset.mul_sum, map_sub, map_sum, coeff_mk]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show mk a * (C (c i) * X ^ i) = C (c i) * (mk a * X ^ i) by ring, coeff_C_mul,
    coeff_mul_X_pow', coeff_mk, mul_ite, mul_zero]

theorem dgf_constantCoeff_recQ (k : ℕ) (c : ℕ → ℝ) : constantCoeff (dgfRecQ k c) = 1 := by
  rw [dgfRecQ, map_sub, map_one, map_sum, Finset.sum_eq_zero, sub_zero]
  intro i hi
  have hi : i ≠ 0 := by simp at hi; omega
  simp [hi]

/-- **Recurrences and fractions.** Let `k ≥ 1`, let `c_1, ..., c_k` be numbers, and let
`Q(x) = 1 - c_1 x - c_2 x^2 - ... - c_k x^k`. A sequence `(a_n)` satisfies
`a_n = c_1 a_{n-1} + c_2 a_{n-2} + ... + c_k a_{n-k}` for each `n ≥ k` exactly when `A(x) Q(x)` is
a polynomial `P(x)` of degree less than `k`. Then `A(x) = P(x) / Q(x)`, and the coefficients of `P`
come from `a_0, ..., a_{k-1}`.

In Lean: `Q` is `dgfRecQ k c` and `A` is `mk a`. The last part gives the coefficients of `P`:
`p_n = a_n - ∑_{i=1}^{n} c_i a_{n-i}` for `n < k`. The proof does not use `k ≥ 1`. -/
@[book "thm:gf-rational"]
theorem dgf_rational {k : ℕ} (_hk : 1 ≤ k) (c a : ℕ → ℝ) :
    ((∀ n, k ≤ n → a n = ∑ i ∈ Icc 1 k, c i * a (n - i)) ↔
      ∃ P : Polynomial ℝ, P.degree < k ∧ mk a * dgfRecQ k c = (P : DgfSeries)) ∧
    ∀ P : Polynomial ℝ, mk a * dgfRecQ k c = (P : DgfSeries) →
      mk a = P * (dgfRecQ k c)⁻¹ ∧
      ∀ n < k, P.coeff n = a n - ∑ i ∈ Icc 1 n, c i * a (n - i) := by
  have hall : ∀ n, k ≤ n → (∑ i ∈ Icc 1 k, if i ≤ n then c i * a (n - i) else 0) =
      ∑ i ∈ Icc 1 k, c i * a (n - i) := by
    intro n hn
    refine Finset.sum_congr rfl fun i hi => ite_eq_left ?_
    simp at hi
    omega
  refine ⟨⟨fun h => ⟨trunc k (mk a * dgfRecQ k c), degree_trunc_lt _ _, ?_⟩, ?_⟩, ?_⟩
  · ext n
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hn
    · rfl
    · rw [dgf_coeff_mul_recQ, hall n (by omega), ← h n (by omega), sub_self]
  · rintro ⟨P, hP, hAQ⟩ n hn
    have h := congrArg (coeff n) hAQ
    rw [dgf_coeff_mul_recQ, hall n hn, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_degree_lt (hP.trans_le (by exact_mod_cast hn))] at h
    linarith
  · intro P hP
    refine ⟨?_, fun n hn => ?_⟩
    · rw [← hP, mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [dgf_constantCoeff_recQ]; norm_num),
        mul_one]
    · have h := congrArg (coeff n) hP
      rw [dgf_coeff_mul_recQ, Polynomial.coeff_coe, ← Finset.sum_filter] at h
      rw [← h]
      congr 2
      ext i
      simp only [mem_filter, mem_Icc]
      omega

/-- The series `1 / (1 - x^v) = 1 + x^v + x^{2v} + ...` for `v ≥ 1`. -/
theorem dgf_inv_one_sub_X_pow {v : ℕ} (hv : 0 < v) :
    ((1 - X ^ v : DgfSeries))⁻¹ = mk (fun m => if v ∣ m then (1 : ℝ) else 0) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [hv.ne'])]
  ext m
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_one]
  rcases le_or_gt v m with hm | hm
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + v := ⟨m - v, by omega⟩
    rw [ite_eq_left hm, Nat.add_sub_cancel, coeff_mk, ite_eq_right (show j + v ≠ 0 by omega)]
    simp only [Nat.dvd_add_self_right, sub_self]
  · rw [ite_eq_right (show ¬ v ≤ m by omega), sub_zero]
    by_cases h0 : m = 0
    · subst h0
      simp
    · rw [ite_eq_right (fun h => h0 (Nat.eq_zero_of_dvd_of_lt h hm)), ite_eq_right h0]

/-- **Making change.** Let `v_1, ..., v_s` be distinct positive integers. The number of ways to
pay `n` with coins of the values `v_1, ..., v_s`, each used any number of times and the order
ignored, is `[x^n] 1 / ((1 - x^{v_1}) (1 - x^{v_2}) ... (1 - x^{v_s}))`.

In Lean: a way to pay is a tuple `e : Fin s → ℕ` of numbers of coins with `∑ e_i v_i = n`. The
proof does not use that the values are distinct. -/
@[book "prop:gf-change"]
theorem dgf_change {s : ℕ} (v : Fin s → ℕ) (_hv : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (n : ℕ) :
    (Nat.card {e : Fin s → ℕ // ∑ i, e i * v i = n} : ℝ) =
      coeff n (∏ i, ((1 - X ^ v i : DgfSeries))⁻¹) := by
  rw [coeff_prod]
  simp_rw [dgf_inv_one_sub_X_pow (hpos _), coeff_mk]
  rw [Finset.sum_congr rfl fun l _ => Finset.prod_boole]
  trans ((#((univ.finsuppAntidiag n).filter fun l => ∀ i, v i ∣ l i) : ℕ) : ℝ)
  swap
  · symm
    rw [Finset.card_filter, Nat.cast_sum]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with h1 h2 h2 <;> simp_all
  congr 1
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun e => ⟨Finsupp.equivFunOnFinite.symm fun i => e.1 i * v i, ?_⟩
      invFun := fun l => ⟨fun i => l.1 i / v i, ?_⟩
      left_inv := fun e => ?_
      right_inv := fun l => ?_ }
  · refine mem_filter.2 ⟨mem_finsuppAntidiag.2 ⟨?_, subset_univ _⟩, fun i => ?_⟩
    · simpa [Finsupp.coe_equivFunOnFinite_symm] using e.2
    · simp
  · obtain ⟨h1, h2⟩ := mem_filter.1 l.2
    exact (Finset.sum_congr rfl fun i _ => Nat.div_mul_cancel (h2 i)).trans
      (mem_finsuppAntidiag.1 h1).1
  · exact Subtype.ext (funext fun i => by
      simp [Nat.mul_div_cancel _ (hpos i)])
  · obtain ⟨_, h2⟩ := mem_filter.1 l.2
    exact Subtype.ext (Finsupp.ext fun i => by simp [Nat.div_mul_cancel (h2 i)])

/-! ### The Catalan numbers -/

/-- **Catalan number.** For `n ≥ 0`, the Catalan number `C_n` is the number of binary trees with
`n` nodes.

In Lean: a binary tree is Mathlib's `BinaryTree Unit`: it is empty (`nil`) or a root with a left
and a right subtree. Mathlib's `catalan n` is the same number (`dgfCatalan_eq_catalan`). -/
@[book "def:catalan-number"]
noncomputable def dgfCatalan (n : ℕ) : ℕ :=
  Nat.card {t : BinaryTree Unit // t.numNodes = n}

theorem dgfCatalan_eq_catalan (n : ℕ) : dgfCatalan n = catalan n := by
  rw [dgfCatalan, ← BinaryTree.treesOfNumNodesEq_card_eq_catalan, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => BinaryTree.mem_treesOfNumNodesEq.symm)

/-- **The equation of the Catalan series.** The generating function `C(x) = ∑_{n ≥ 0} C_n x^n`
satisfies `C(x) = 1 + x C(x)^2`. -/
@[book "prop:gf-catalan-equation"]
theorem dgf_catalan_equation :
    mk (fun n => (dgfCatalan n : ℝ)) = 1 + X * mk (fun n => (dgfCatalan n : ℝ)) ^ 2 := by
  ext n
  simp only [dgfCatalan_eq_catalan]
  rcases n with _ | n
  · simp
  · rw [map_add, coeff_succ_X_mul, sq, coeff_mul, coeff_one, ite_eq_right n.succ_ne_zero, zero_add,
      coeff_mk, catalan_succ']
    push_cast
    simp only [coeff_mk]

/-- **The Catalan formula.** For each `n ≥ 0`,
`C_n = binom(2n, n) / (n + 1) = (2n)! / (n! (n + 1)!)`.

In Lean: the two equations are in `ℝ`. The proof uses Mathlib's
`succ_mul_catalan_eq_centralBinom`. -/
@[book "thm:catalan-formula"]
theorem dgf_catalan_formula (n : ℕ) :
    (dgfCatalan n : ℝ) = 1 / (n + 1) * ((2 * n).choose n : ℝ) ∧
      (dgfCatalan n : ℝ) = (2 * n)! / (n ! * (n + 1)!) := by
  have h : ((n : ℝ) + 1) * dgfCatalan n = (2 * n).choose n := by
    rw [dgfCatalan_eq_catalan, ← Nat.centralBinom_eq_two_mul_choose,
      ← succ_mul_catalan_eq_centralBinom]
    push_cast
    ring
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [← h]
    field_simp
  · have hf : ((2 * n)! : ℝ) = (2 * n).choose n * n ! * n ! := by
      have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rw [show 2 * n - n = n by omega] at this
      exact_mod_cast this.symm
    rw [eq_div_iff (by positivity), hf, Nat.factorial_succ]
    push_cast
    linear_combination ((n ! : ℝ) * n !) * h

/-- **Counting Dyck paths.** For each `n ≥ 0`, the number of Dyck paths of length `2n` is `C_n`.

In Lean: a Dyck path is a word in the letters `U` and `D` (Mathlib's `DyckStep`) of length `2n`,
with as many letters `U` as letters `D`, such that each first part has at least as many letters
`U` as letters `D`. The proof uses Mathlib's `DyckWord.card_dyckWord_semilength_eq_catalan`. -/
@[book "prop:gf-dyck-count"]
theorem dgf_dyck_count (n : ℕ) :
    Nat.card {w : List DyckStep // w.length = 2 * n ∧ w.count .U = w.count .D ∧
      ∀ i, (w.take i).count .D ≤ (w.take i).count .U} = dgfCatalan n := by
  rw [dgfCatalan_eq_catalan, ← DyckWord.card_dyckWord_semilength_eq_catalan,
    ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun w => ⟨⟨w.1, w.2.2.1, w.2.2.2⟩, ?_⟩
      invFun := fun p => ⟨p.1.toList, ?_, p.1.count_U_eq_count_D, p.1.count_D_le_count_U⟩
      left_inv := fun w => rfl
      right_inv := fun p => rfl }
  · have h : 2 * _ = w.1.length :=
      @DyckWord.two_mul_semilength_eq_length ⟨w.1, w.2.2.1, w.2.2.2⟩
    have h2 := w.2.1
    omega
  · rw [← DyckWord.two_mul_semilength_eq_length, p.2]

/-! ### Triangulations of a convex polygon -/

/-- The diagonals of the convex polygon with the vertices `a, a + 1, ..., b` in this order: the
pairs `(i, j)` with `a ≤ i`, `i + 2 ≤ j ≤ b` and `(i, j) ≠ (a, b)`. -/
def dgfDiagonals (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Icc a b ×ˢ Icc a b).filter fun d => d.1 + 2 ≤ d.2 ∧ d ≠ (a, b)

/-- Two diagonals `(i, j)` and `(k, l)` cross when their ends alternate around the polygon. -/
def DgfCross (d e : ℕ × ℕ) : Prop :=
  (d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2) ∨ (e.1 < d.1 ∧ d.1 < e.2 ∧ e.2 < d.2)

instance : DecidableRel DgfCross := fun d e => by
  unfold DgfCross
  infer_instance

/-- The triangulations of the convex polygon with the vertices `a, ..., b`: the sets of pairwise
non-crossing diagonals such that each other diagonal crosses one of them. -/
def dgfTriangulations (a b : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (dgfDiagonals a b).powerset.filter fun D =>
    (∀ d ∈ D, ∀ e ∈ D, ¬ DgfCross d e) ∧ ∀ e ∈ dgfDiagonals a b, e ∉ D → ∃ d ∈ D, DgfCross d e

theorem mem_dgfDiagonals {a b p q : ℕ} :
    (p, q) ∈ dgfDiagonals a b ↔ a ≤ p ∧ p + 2 ≤ q ∧ q ≤ b ∧ ¬ (p = a ∧ q = b) := by
  simp only [dgfDiagonals, mem_filter, mem_product, mem_Icc, ne_eq, Prod.mk.injEq]
  constructor <;> intro h <;> omega

theorem dgfCross_iff {p q r s : ℕ} :
    DgfCross (p, q) (r, s) ↔ (p < r ∧ r < q ∧ q < s) ∨ (r < p ∧ p < s ∧ s < q) :=
  Iff.rfl

theorem mem_dgfTriangulations {a b : ℕ} {D : Finset (ℕ × ℕ)} :
    D ∈ dgfTriangulations a b ↔ (∀ d ∈ D, d ∈ dgfDiagonals a b) ∧
      (∀ d ∈ D, ∀ e ∈ D, ¬ DgfCross d e) ∧
      ∀ e ∈ dgfDiagonals a b, e ∉ D → ∃ d ∈ D, DgfCross d e := by
  simp only [dgfTriangulations, mem_filter, mem_powerset]
  exact ⟨fun h => ⟨fun d hd => h.1 hd, h.2⟩, fun h => ⟨fun d hd => h.1 d hd, h.2⟩⟩

/-- The sides `(a, k)` and `(k, b)` of the triangle on the side `(a, b)`, when they are
diagonals. -/
def dgfExtra (a k b : ℕ) : Finset (ℕ × ℕ) :=
  ({(a, k), (k, b)} : Finset (ℕ × ℕ)).filter fun d => d.1 + 2 ≤ d.2

/-- Glue triangulations of the polygons `a, ..., k` and `k, ..., b` along the triangle
`a, k, b`. -/
def dgfGlue (a k b : ℕ) (D₁ D₂ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  D₁ ∪ D₂ ∪ dgfExtra a k b

theorem mem_dgfExtra {a k b p q : ℕ} :
    (p, q) ∈ dgfExtra a k b ↔ (p = a ∧ q = k ∧ a + 2 ≤ k) ∨ (p = k ∧ q = b ∧ k + 2 ≤ b) := by
  simp only [dgfExtra, mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h⟩
    · exact Or.inl ⟨rfl, rfl, h⟩
    · exact Or.inr ⟨rfl, rfl, h⟩
  · rintro (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
    · exact ⟨Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨Or.inr ⟨rfl, rfl⟩, h⟩

theorem mem_dgfGlue {a k b : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)} {d : ℕ × ℕ} :
    d ∈ dgfGlue a k b D₁ D₂ ↔ d ∈ D₁ ∨ d ∈ D₂ ∨ d ∈ dgfExtra a k b := by
  simp only [dgfGlue, mem_union, or_assoc]

/-- A glued set is a triangulation. -/
theorem dgfGlue_mem {a k b : ℕ} (hak : a < k) (hkb : k < b) {D₁ D₂ : Finset (ℕ × ℕ)}
    (h₁ : D₁ ∈ dgfTriangulations a k) (h₂ : D₂ ∈ dgfTriangulations k b) :
    dgfGlue a k b D₁ D₂ ∈ dgfTriangulations a b := by
  rw [mem_dgfTriangulations] at h₁ h₂ ⊢
  obtain ⟨s₁, c₁, m₁⟩ := h₁
  obtain ⟨s₂, c₂, m₂⟩ := h₂
  have cls : ∀ p q, (p, q) ∈ dgfGlue a k b D₁ D₂ →
      ((p, q) ∈ D₁ ∧ a ≤ p ∧ p + 2 ≤ q ∧ q ≤ k ∧ ¬ (p = a ∧ q = k)) ∨
      ((p, q) ∈ D₂ ∧ k ≤ p ∧ p + 2 ≤ q ∧ q ≤ b ∧ ¬ (p = k ∧ q = b)) ∨
      (p = a ∧ q = k ∧ a + 2 ≤ k) ∨ (p = k ∧ q = b ∧ k + 2 ≤ b) := by
    intro p q hd
    rcases mem_dgfGlue.1 hd with hd | hd | hd
    · exact Or.inl ⟨hd, mem_dgfDiagonals.1 (s₁ _ hd)⟩
    · exact Or.inr (Or.inl ⟨hd, mem_dgfDiagonals.1 (s₂ _ hd)⟩)
    · exact Or.inr (Or.inr (mem_dgfExtra.1 hd))
  refine ⟨fun ⟨p, q⟩ hd => ?_, fun ⟨p, q⟩ hd ⟨r, s⟩ he => ?_, fun ⟨r, s⟩ he hne => ?_⟩
  · rw [mem_dgfDiagonals]
    rcases cls p q hd with ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> omega
  · rw [dgfCross_iff]
    rcases cls p q hd with ⟨hd₁, h⟩ | ⟨hd₂, h⟩ | h | h <;>
      rcases cls r s he with ⟨he₁, h'⟩ | ⟨he₂, h'⟩ | h' | h'
    all_goals first
      | exact c₁ _ hd₁ _ he₁
      | exact c₂ _ hd₂ _ he₂
      | omega
  · rw [mem_dgfDiagonals] at he
    have hn₁ : (r, s) ∉ D₁ := fun h => hne (mem_dgfGlue.2 (Or.inl h))
    have hn₂ : (r, s) ∉ D₂ := fun h => hne (mem_dgfGlue.2 (Or.inr (Or.inl h)))
    have hn₃ : ¬ ((r = a ∧ s = k ∧ a + 2 ≤ k) ∨ (r = k ∧ s = b ∧ k + 2 ≤ b)) :=
      fun h => hne (mem_dgfGlue.2 (Or.inr (Or.inr (mem_dgfExtra.2 h))))
    by_cases hek : s ≤ k
    · obtain ⟨d, hd, hc⟩ := m₁ (r, s) (mem_dgfDiagonals.2 ⟨he.1, he.2.1, hek, by omega⟩) hn₁
      exact ⟨d, mem_dgfGlue.2 (Or.inl hd), hc⟩
    by_cases hke : k ≤ r
    · obtain ⟨d, hd, hc⟩ := m₂ (r, s) (mem_dgfDiagonals.2 ⟨hke, he.2.1, he.2.2.1, by omega⟩) hn₂
      exact ⟨d, mem_dgfGlue.2 (Or.inr (Or.inl hd)), hc⟩
    by_cases hea : r = a
    · exact ⟨(k, b), mem_dgfGlue.2 (Or.inr (Or.inr (mem_dgfExtra.2 (Or.inr ⟨rfl, rfl, by omega⟩)))),
        dgfCross_iff.2 (by omega)⟩
    · exact ⟨(a, k), mem_dgfGlue.2 (Or.inr (Or.inr (mem_dgfExtra.2 (Or.inl ⟨rfl, rfl, by omega⟩)))),
        dgfCross_iff.2 (by omega)⟩

/-- The diagonals of a glued set that lie in the polygon `a, ..., k` are the first set. -/
theorem dgfGlue_filter_left {a k b : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)}
    (h₁ : D₁ ∈ dgfTriangulations a k) (h₂ : D₂ ∈ dgfTriangulations k b) :
    (dgfGlue a k b D₁ D₂).filter (· ∈ dgfDiagonals a k) = D₁ := by
  rw [mem_dgfTriangulations] at h₁ h₂
  ext ⟨p, q⟩
  rw [mem_filter, mem_dgfGlue]
  constructor
  · rintro ⟨hd | hd | hd, hdk⟩
    · exact hd
    · have h1 := mem_dgfDiagonals.1 (h₂.1 _ hd)
      have h2 := mem_dgfDiagonals.1 hdk
      omega
    · have h1 := mem_dgfExtra.1 hd
      have h2 := mem_dgfDiagonals.1 hdk
      omega
  · intro hd
    exact ⟨Or.inl hd, h₁.1 _ hd⟩

/-- The diagonals of a glued set that lie in the polygon `k, ..., b` are the second set. -/
theorem dgfGlue_filter_right {a k b : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)}
    (h₁ : D₁ ∈ dgfTriangulations a k) (h₂ : D₂ ∈ dgfTriangulations k b) :
    (dgfGlue a k b D₁ D₂).filter (· ∈ dgfDiagonals k b) = D₂ := by
  rw [mem_dgfTriangulations] at h₁ h₂
  ext ⟨p, q⟩
  rw [mem_filter, mem_dgfGlue]
  constructor
  · rintro ⟨hd | hd | hd, hdk⟩
    · have h1 := mem_dgfDiagonals.1 (h₁.1 _ hd)
      have h2 := mem_dgfDiagonals.1 hdk
      omega
    · exact hd
    · have h1 := mem_dgfExtra.1 hd
      have h2 := mem_dgfDiagonals.1 hdk
      omega
  · intro hd
    exact ⟨Or.inr (Or.inl hd), h₂.1 _ hd⟩

/-- The apex `k` of a glued set is fixed by the set. -/
theorem dgfGlue_apex_unique {a k k' b : ℕ} (hak : a < k) (hkb : k < b) (hak' : a < k')
    (hkb' : k' < b) {D₁ D₂ D₁' D₂' : Finset (ℕ × ℕ)}
    (hc : ∀ d ∈ dgfGlue a k b D₁ D₂, ∀ e ∈ dgfGlue a k b D₁ D₂, ¬ DgfCross d e)
    (h : dgfGlue a k b D₁ D₂ = dgfGlue a k' b D₁' D₂') : k = k' := by
  have m₁ : ∀ {k : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)}, k + 2 ≤ b → (k, b) ∈ dgfGlue a k b D₁ D₂ :=
    fun hk => mem_dgfGlue.2 (Or.inr (Or.inr (mem_dgfExtra.2 (Or.inr ⟨rfl, rfl, hk⟩))))
  have m₂ : ∀ {k : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)}, a + 2 ≤ k → (a, k) ∈ dgfGlue a k b D₁ D₂ :=
    fun hk => mem_dgfGlue.2 (Or.inr (Or.inr (mem_dgfExtra.2 (Or.inl ⟨rfl, rfl, hk⟩))))
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact (hc _ (m₁ (by omega)) _ (by rw [h]; exact m₂ (by omega))
      (dgfCross_iff.2 (by omega))).elim
  · exact heq
  · exact (hc _ (by rw [h]; exact m₁ (by omega)) _ (m₂ (by omega))
      (dgfCross_iff.2 (by omega))).elim

/-- Each triangulation of the polygon `a, ..., b` with `b ≥ a + 2` comes from the triangle on the
side `(a, b)` and triangulations of the two polygons on its other sides. -/
theorem dgf_triangulation_split {a b : ℕ} (hab : a + 2 ≤ b) {D : Finset (ℕ × ℕ)}
    (hD : D ∈ dgfTriangulations a b) :
    ∃ k, a < k ∧ k < b ∧ ∃ D₁ ∈ dgfTriangulations a k, ∃ D₂ ∈ dgfTriangulations k b,
      D = dgfGlue a k b D₁ D₂ := by
  rw [mem_dgfTriangulations] at hD
  obtain ⟨hs, hc, hm⟩ := hD
  have hS : ((Ioo a b).filter fun j => j = a + 1 ∨ (a, j) ∈ D).Nonempty :=
    ⟨a + 1, mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, by omega⟩, Or.inl rfl⟩⟩
  obtain ⟨k, hkS, hmax⟩ : ∃ k ∈ (Ioo a b).filter (fun j => j = a + 1 ∨ (a, j) ∈ D),
      ∀ j ∈ (Ioo a b).filter (fun j => j = a + 1 ∨ (a, j) ∈ D), j ≤ k :=
    ⟨_, max'_mem _ hS, fun j hj => le_max' _ j hj⟩
  obtain ⟨hk, hkD⟩ := mem_filter.1 hkS
  obtain ⟨hak, hkb⟩ := mem_Ioo.1 hk
  have hle : ∀ q, (a, q) ∈ D → q ≤ k := by
    intro q hq
    have h := mem_dgfDiagonals.1 (hs _ hq)
    exact hmax q (mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, by omega⟩, Or.inr hq⟩)
  have hcls : ∀ p q, (p, q) ∈ D → q ≤ k ∨ k ≤ p := by
    intro p q hpq
    by_contra hcon
    have h := mem_dgfDiagonals.1 (hs _ hpq)
    rcases Nat.eq_or_lt_of_le h.1 with hpa | hpa
    · subst hpa
      have := hle q hpq
      omega
    · have hak : (a, k) ∈ D := hkD.resolve_left (by omega)
      exact hc _ hak _ hpq (dgfCross_iff.2 (by omega))
  have hkb' : k + 2 ≤ b → (k, b) ∈ D := by
    intro hkb'
    by_contra hnot
    obtain ⟨⟨p, q⟩, hpq, hcr⟩ :=
      hm (k, b) (mem_dgfDiagonals.2 ⟨by omega, hkb', le_rfl, by omega⟩) hnot
    have h := mem_dgfDiagonals.1 (hs _ hpq)
    rw [dgfCross_iff] at hcr
    have := hcls p q hpq
    omega
  refine ⟨k, hak, hkb, D.filter (· ∈ dgfDiagonals a k), ?_, D.filter (· ∈ dgfDiagonals k b), ?_,
    ?_⟩
  · rw [mem_dgfTriangulations]
    refine ⟨fun d hd => (mem_filter.1 hd).2,
      fun d hd e he => hc d (mem_filter.1 hd).1 e (mem_filter.1 he).1, fun ⟨p, q⟩ he hne => ?_⟩
    have he' := mem_dgfDiagonals.1 he
    have heD : (p, q) ∉ D := fun h => hne (mem_filter.2 ⟨h, he⟩)
    obtain ⟨⟨p', q'⟩, hd, hcr⟩ :=
      hm (p, q) (mem_dgfDiagonals.2 ⟨he'.1, he'.2.1, by omega, by omega⟩) heD
    refine ⟨(p', q'), mem_filter.2 ⟨hd, mem_dgfDiagonals.2 ?_⟩, hcr⟩
    have hd' := mem_dgfDiagonals.1 (hs _ hd)
    have := hcls p' q' hd
    rw [dgfCross_iff] at hcr
    omega
  · rw [mem_dgfTriangulations]
    refine ⟨fun d hd => (mem_filter.1 hd).2,
      fun d hd e he => hc d (mem_filter.1 hd).1 e (mem_filter.1 he).1, fun ⟨p, q⟩ he hne => ?_⟩
    have he' := mem_dgfDiagonals.1 he
    have heD : (p, q) ∉ D := fun h => hne (mem_filter.2 ⟨h, he⟩)
    obtain ⟨⟨p', q'⟩, hd, hcr⟩ :=
      hm (p, q) (mem_dgfDiagonals.2 ⟨by omega, he'.2.1, he'.2.2.1, by omega⟩) heD
    refine ⟨(p', q'), mem_filter.2 ⟨hd, mem_dgfDiagonals.2 ?_⟩, hcr⟩
    have hd' := mem_dgfDiagonals.1 (hs _ hd)
    have := hcls p' q' hd
    rw [dgfCross_iff] at hcr
    omega
  · ext ⟨p, q⟩
    rw [mem_dgfGlue, mem_filter, mem_filter, mem_dgfExtra, mem_dgfDiagonals, mem_dgfDiagonals]
    constructor
    · intro hd
      have h := mem_dgfDiagonals.1 (hs _ hd)
      have := hcls p q hd
      simp only [hd, true_and]
      omega
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
      · exact hd
      · exact hd
      · exact hkD.resolve_left (by omega)
      · exact hkb' h

/-- The triangulations of the polygon `a, ..., a + n + 2` split by the apex of the triangle on
the side `(a, a + n + 2)`. -/
theorem dgf_triangulations_card_succ (a n : ℕ) :
    #(dgfTriangulations a (a + n + 2)) = ∑ i ∈ range (n + 1),
      #(dgfTriangulations a (a + 1 + i)) * #(dgfTriangulations (a + 1 + i) (a + n + 2)) := by
  have hT : dgfTriangulations a (a + n + 2) = (range (n + 1)).biUnion fun i =>
      (dgfTriangulations a (a + 1 + i) ×ˢ dgfTriangulations (a + 1 + i) (a + n + 2)).image
        fun D => dgfGlue a (a + 1 + i) (a + n + 2) D.1 D.2 := by
    ext G
    simp only [mem_biUnion, mem_image, mem_product, mem_range, Prod.exists]
    constructor
    · intro hG
      obtain ⟨k, hak, hkb, D₁, h₁, D₂, h₂, rfl⟩ := dgf_triangulation_split (by omega) hG
      obtain ⟨i, rfl⟩ : ∃ i, k = a + 1 + i := ⟨k - (a + 1), by omega⟩
      exact ⟨i, by omega, D₁, D₂, ⟨h₁, h₂⟩, rfl⟩
    · rintro ⟨i, hi, D₁, D₂, ⟨h₁, h₂⟩, rfl⟩
      exact dgfGlue_mem (by omega) (by omega) h₁ h₂
  rw [hT, card_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injOn, Finset.card_product]
    intro x hx y hy h
    simp only [coe_product, Set.mem_prod, mem_coe] at hx hy
    have h : dgfGlue a (a + 1 + i) (a + n + 2) x.1 x.2 =
        dgfGlue a (a + 1 + i) (a + n + 2) y.1 y.2 := h
    refine Prod.ext ?_ ?_
    · rw [← dgfGlue_filter_left hx.1 hx.2, h, dgfGlue_filter_left hy.1 hy.2]
    · rw [← dgfGlue_filter_right hx.1 hx.2, h, dgfGlue_filter_right hy.1 hy.2]
  · intro i hi j hj hij
    have hi : i < n + 1 := by simpa using hi
    have hj : j < n + 1 := by simpa using hj
    refine disjoint_left.2 fun G hGi hGj => ?_
    simp only [mem_image, mem_product] at hGi hGj
    obtain ⟨⟨D₁, D₂⟩, ⟨h₁, h₂⟩, rfl⟩ := hGi
    obtain ⟨⟨D₁', D₂'⟩, ⟨h₁', h₂'⟩, h⟩ := hGj
    have hc := (mem_dgfTriangulations.1 (dgfGlue_mem (by omega) (by omega) h₁ h₂)).2.1
    have := dgfGlue_apex_unique (by omega) (by omega) (by omega) (by omega) hc h.symm
    omega

/-- The polygon `a, ..., a + m + 1` has `C_m` triangulations. -/
theorem dgf_triangulations_card (m a : ℕ) : #(dgfTriangulations a (a + m + 1)) = catalan m := by
  induction m using Nat.strong_induction_on generalizing a with
  | _ m ih =>
    rcases m with _ | n
    · have h : dgfDiagonals a (a + 1) = ∅ := by
        ext ⟨p, q⟩
        rw [mem_dgfDiagonals]
        simp only [Finset.notMem_empty, iff_false]
        omega
      simp [dgfTriangulations, h, Finset.filter_singleton]
    · rw [show a + (n + 1) + 1 = a + n + 2 by omega, dgf_triangulations_card_succ, catalan_succ,
        Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n - i))]
      refine sum_congr rfl fun i hi => ?_
      have hi : i < n + 1 := mem_range.1 hi
      rw [show a + 1 + i = a + i + 1 by omega, ih i (by omega) a,
        show a + n + 2 = a + i + 1 + (n - i) + 1 by omega, ih (n - i) (by omega) (a + i + 1)]

/-- **Triangulations of a polygon.** For each `n ≥ 1`, a convex polygon with `n + 2` vertices can
be cut into triangles by diagonals that do not cross in exactly `C_n` ways.

In Lean: the polygon has the vertices `0, 1, ..., n + 1` in order, and a diagonal is a pair
`(i, j)` with `i + 2 ≤ j` other than the side `(0, n + 1)` (`dgfDiagonals`). A triangulation is a
set of pairwise non-crossing diagonals to which no other diagonal can be added without a crossing
(`dgfTriangulations`); these are the sets of diagonals that cut the polygon into triangles. The
proof does not use `n ≥ 1`: for `n = 0` both sides are 1. -/
@[book "prop:gf-triangulations"]
theorem dgf_triangulations {n : ℕ} (_hn : 1 ≤ n) :
    #(dgfTriangulations 0 (n + 1)) = dgfCatalan n := by
  rw [dgfCatalan_eq_catalan]
  simpa using dgf_triangulations_card n 0

/-! ### Integer partitions -/

/-- **Integer partition.** Let `n ≥ 0` be an integer. An integer partition of `n` is a finite list
`λ = (λ_1, λ_2, ..., λ_ℓ)` of positive integers with `λ_1 ≥ λ_2 ≥ ... ≥ λ_ℓ` and
`λ_1 + ... + λ_ℓ = n`. The `λ_i` are its parts. We write `p(n)` for the number of integer
partitions of `n`.

In Lean: `p(n)` is `dgfPartitionCount n`. Mathlib's `Nat.Partition n` keeps the parts in a
multiset, and `dgfIntPartitionEquiv` matches the two forms. -/
@[book "def:integer-partition"]
def DgfIntPartition (n : ℕ) : Type :=
  {l : List ℕ // l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n}

/-- The decreasing lists of the parts match Mathlib's partitions. -/
def dgfIntPartitionEquiv (n : ℕ) : DgfIntPartition n ≃ Nat.Partition n where
  toFun l := ⟨(l.1 : Multiset ℕ), fun hx => l.2.2.1 _ (Multiset.mem_coe.1 hx), by
    rw [Multiset.sum_coe, l.2.2.2]⟩
  invFun p := ⟨p.parts.sort (· ≥ ·), Multiset.pairwise_sort _ _,
    fun x hx => p.parts_pos ((Multiset.mem_sort _).1 hx), by
    rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]⟩
  left_inv l := Subtype.ext (by
    simp only
    rw [Multiset.coe_sort, List.mergeSort_eq_self]
    simpa using l.2.1)
  right_inv p := Nat.Partition.ext (by simp only [Multiset.sort_eq])

/-- **Integer partition.** The number `p(n)` of the integer partitions of `n`. -/
@[book "def:integer-partition"]
noncomputable def dgfPartitionCount (n : ℕ) : ℕ :=
  Nat.card (DgfIntPartition n)

theorem dgfPartitionCount_eq (n : ℕ) : dgfPartitionCount n = Fintype.card (Nat.Partition n) := by
  rw [dgfPartitionCount, Nat.card_congr (dgfIntPartitionEquiv n), Nat.card_eq_fintype_card]

/-- The series `1 / (1 - x^(k+1))` is the sum `∑_j x^((k+1) j)`. -/
theorem dgf_tsum_X_pow (k : ℕ) :
    ∑' j : ℕ, (X : DgfSeries) ^ ((k + 1) * j) = ((1 - X ^ (k + 1) : DgfSeries))⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  simp_rw [pow_mul]
  exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

/-- **Euler's product for partitions.** The generating function of the partition numbers is
`∑_{n ≥ 0} p(n) x^n = ∏_{k ≥ 1} 1 / (1 - x^k) = 1 / ((1 - x)(1 - x^2)(1 - x^3) ...)`.

In Lean: the infinite product converges in the topology of the coefficients (`HasProd`, with
`k + 1` for `k ≥ 1`). The second part says what this means for one coefficient: the coefficient
of `x^n` in `∏_{k=1}^{K} 1 / (1 - x^k)` is `p(n)` for each `K ≥ n`. The proof uses Mathlib's
`Nat.Partition.hasProd_powerSeriesMk_card_restricted`. -/
@[book "thm:euler-partition-product"]
theorem dgf_euler_partition_product :
    HasProd (fun k : ℕ => ((1 - X ^ (k + 1) : DgfSeries))⁻¹)
        (mk fun n => (dgfPartitionCount n : ℝ)) ∧
      ∀ n K : ℕ, n ≤ K →
        coeff n (∏ k ∈ Icc 1 K, ((1 - X ^ k : DgfSeries))⁻¹) = dgfPartitionCount n := by
  refine ⟨?_, fun n K hK => ?_⟩
  · have h := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℝ (fun _ => True)
    convert h using 1
    · funext k
      rw [ite_eq_left trivial, dgf_tsum_X_pow]
    · congr 1
      funext n
      rw [dgfPartitionCount_eq, Nat.Partition.restricted,
        filter_true_of_mem fun _ _ _ _ => trivial, Finset.card_univ]
  · have h := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℝ (· ≤ K)
    have h2 : (∏' i : ℕ, if i + 1 ≤ K then ∑' j : ℕ, (X : DgfSeries) ^ ((i + 1) * j) else 1) =
        ∏ k ∈ Icc 1 K, ((1 - X ^ k : DgfSeries))⁻¹ := by
      rw [tprod_eq_prod (s := range K) fun i hi => ite_eq_right (by simp at hi; omega),
        dgf_prod_Icc_one]
      refine prod_congr rfl fun i hi => ?_
      rw [ite_eq_left (by simp at hi; omega), dgf_tsum_X_pow]
    rw [← h2, h.tprod_eq, coeff_mk, dgfPartitionCount_eq, ← Finset.card_univ,
      Nat.Partition.restricted, filter_true_of_mem fun x _ i hi => (x.le_of_mem_parts hi).trans hK]

/-- **Odd parts and distinct parts.** For each `n ≥ 0`, the number of partitions of `n` into odd
parts equals the number of partitions of `n` into distinct parts.

In Lean: the proof uses Mathlib's `Nat.Partition.card_odds_eq_card_distincts`. -/
@[book "thm:odd-equals-distinct"]
theorem dgf_odd_equals_distinct (n : ℕ) :
    Nat.card {l : DgfIntPartition n // ∀ x ∈ l.1, Odd x} =
      Nat.card {l : DgfIntPartition n // l.1.Nodup} := by
  have h₁ : Nat.card {l : DgfIntPartition n // ∀ x ∈ l.1, Odd x} = #(Nat.Partition.odds n) := by
    rw [Nat.card_congr ((dgfIntPartitionEquiv n).subtypeEquiv (p := fun l => ∀ x ∈ l.1, Odd x)
      (q := fun p => ∀ i ∈ p.parts, ¬ Even i) fun l => by
        change _ ↔ ∀ i ∈ (l.1 : Multiset ℕ), ¬ Even i
        simp only [Multiset.mem_coe, Nat.not_even_iff_odd]),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have h₂ : Nat.card {l : DgfIntPartition n // l.1.Nodup} = #(Nat.Partition.distincts n) := by
    rw [Nat.card_congr ((dgfIntPartitionEquiv n).subtypeEquiv (p := fun l => l.1.Nodup)
      (q := fun p => p.parts.Nodup) fun l => by
        change _ ↔ (l.1 : Multiset ℕ).Nodup
        exact Multiset.coe_nodup.symm),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [h₁, h₂, Nat.Partition.card_odds_eq_card_distincts]

/-- **Partition numbers.**
1. given `n ≥ 0`
2. set `r_0 = 1` and `r_m = 0` for `1 ≤ m ≤ n`
3. for `k` from 1 to `n`
4. | for `m` from `k` to `n`
5. | | set `r_m = r_m + r_{m-k}`
6. return `r_0, ..., r_n`, which are `p(0), ..., p(n)`

In Lean: the list `[r_0, ..., r_n]`. The check `dgfPartitionNumbers_twelve` gives the values
`p(0), ..., p(12)` of the book. -/
@[book "alg:partition-numbers"]
def dgfPartitionNumbers (n : ℕ) : List ℕ :=
  (List.range' 1 n).foldl
    (fun r k => (List.range' k (n + 1 - k)).foldl (fun r m => r.set m (r[m]! + r[m - k]!)) r)
    (1 :: List.replicate n 0)

theorem dgfPartitionNumbers_twelve :
    dgfPartitionNumbers 12 = [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77] := by
  decide

/-! ### Exponential generating functions -/

/-- **Exponential generating function.** The exponential generating function of a sequence
`(a_n)_{n ≥ 0}` is the formal power series
`Â(x) = ∑_{n ≥ 0} a_n x^n / n! = a_0 + a_1 x + a_2 x^2 / 2 + a_3 x^3 / 6 + ...`. -/
@[book "def:exponential-generating-function"]
noncomputable def dgfEgf (a : ℕ → ℝ) : DgfSeries :=
  mk fun n => a n / n !

@[simp]
theorem coeff_dgfEgf (a : ℕ → ℝ) (n : ℕ) : coeff n (dgfEgf a) = a n / n ! :=
  coeff_mk n _

/-- The series `E(x) = ∑ x^n / n!` of the sequence `1, 1, 1, ...` is Mathlib's `exp ℝ`. -/
theorem dgfEgf_one : dgfEgf (fun _ => 1) = exp ℝ := by
  ext n
  rw [coeff_dgfEgf, coeff_exp, map_div₀, map_one, map_natCast]

/-- **Product of exponential generating functions.** Let `Â(x)` and `B̂(x)` be the exponential
generating functions of `(a_n)` and `(b_n)`. Then `Â(x) B̂(x)` is the exponential generating
function of the sequence `c_n = ∑_{k=0}^{n} binom(n, k) a_k b_{n-k}`. -/
@[book "prop:gf-binomial-convolution"]
theorem dgf_binomial_convolution (a b : ℕ → ℝ) :
    dgfEgf a * dgfEgf b =
      dgfEgf (fun n => ∑ k ∈ range (n + 1), (n.choose k : ℝ) * a k * b (n - k)) := by
  ext n
  rw [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (dgfEgf a) * coeff j (dgfEgf b)),
    coeff_dgfEgf, Finset.sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ n := by simp at hk; omega
  rw [coeff_dgfEgf, coeff_dgfEgf, Nat.cast_choose ℝ hk]
  field_simp

/-- **The series `E` turns sums into products.** For all numbers `a` and `b`,
`E(ax) E(bx) = E((a + b) x)`. In particular `E(x) E(-x) = 1`, and
`E(x)^j = E(jx) = ∑_{n ≥ 0} j^n x^n / n!` for each integer `j ≥ 0`.

In Lean: `E(x)` is Mathlib's `exp ℝ` (`dgfEgf_one`), and `E(ax)` is `rescale a (exp ℝ)`. -/
@[book "prop:gf-exp-add"]
theorem dgf_exp_add :
    (∀ a b : ℝ, rescale a (exp ℝ) * rescale b (exp ℝ) = rescale (a + b) (exp ℝ)) ∧
      exp ℝ * rescale (-1 : ℝ) (exp ℝ) = 1 ∧
      ∀ j : ℕ, exp ℝ ^ j = rescale (j : ℝ) (exp ℝ) ∧
        exp ℝ ^ j = dgfEgf (fun n => (j : ℝ) ^ n) := by
  refine ⟨fun a b => exp_mul_exp_eq_exp_add a b, exp_mul_exp_neg_eq_one, fun j => ?_⟩
  refine ⟨exp_pow_eq_rescale_exp j, ?_⟩
  rw [exp_pow_eq_rescale_exp]
  ext n
  rw [coeff_rescale, coeff_exp, coeff_dgfEgf, map_div₀, map_one, map_natCast, mul_one_div]

/-- **The series of the surjections.** For each `k ≥ 0`,
`∑_{n ≥ 0} Sur(n, k) x^n / n! = (E(x) - 1)^k`.

In Lean: `Sur(n, k)` is `ieSur n k` of Chapter 5. The proof uses the formula
`ie_surjection_count` of Chapter 5. -/
@[book "prop:gf-surjection-egf"]
theorem dgf_surjection_egf (k : ℕ) : dgfEgf (fun n => (ieSur n k : ℝ)) = (exp ℝ - 1) ^ k := by
  ext n
  have hs : (ieSur n k : ℝ) =
      ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * k.choose j * ((k - j : ℕ) : ℝ) ^ n := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (ie_surjection_count n k)
  have hterm : ∀ m ∈ range (k + 1),
      coeff n ((-1 : DgfSeries) ^ m * exp ℝ ^ (k - m) * (k.choose m : DgfSeries)) =
        (-1 : ℝ) ^ m * k.choose m * ((k - m : ℕ) : ℝ) ^ n / n ! := by
    intro m _
    rw [show (-1 : DgfSeries) ^ m * exp ℝ ^ (k - m) * (k.choose m : DgfSeries) =
        C ((-1 : ℝ) ^ m * k.choose m) * exp ℝ ^ (k - m) by
      rw [map_mul, map_pow, map_neg, map_one, map_natCast]
      ring]
    rw [coeff_C_mul, exp_pow_eq_rescale_exp, coeff_rescale, coeff_exp, map_div₀, map_one,
      map_natCast]
    ring
  rw [coeff_dgfEgf, show exp ℝ - 1 = (-1 : DgfSeries) + exp ℝ by ring, add_pow, map_sum,
    sum_congr rfl hterm, ← Finset.sum_div, hs]

end Math3.D1
