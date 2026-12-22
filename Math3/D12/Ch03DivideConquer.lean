/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Computability.AkraBazzi.GrowsPolynomially
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Math3.Core

/-!
# D12 Chapter 3: divide and conquer

This module states and proves results of Chapter 3 of the volume D12.

* The recursion tree of a recurrence, and its cost.
* The closest pair problem.
* Akra-Bazzi recurrences and functions of polynomial growth. The second notion agrees with
  Mathlib's `AkraBazziRecurrence.GrowsPolynomially`.
* Karatsuba's method on polynomials: it is correct and makes `3^k = n^{log₂ 3}` products.
* Interpolation, the transform at the roots of unity, the halving lemma, the fast Fourier
  transform, the inverse transform and products by the transform.

Not stated here: inversions by merge sort, the seven points in the strip, the closest pair in
`O(n log n)` steps, and the Akra-Bazzi theorem. Mathlib proves the Akra-Bazzi theorem for
recurrences on the natural numbers as `AkraBazziRecurrence.isTheta_asympBound`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D12

open Finset Polynomial

/-! ### The recursion tree -/

/-- A rooted tree whose nodes are labelled by sizes. -/
inductive DacRecTree
  | node (size : ℕ) (children : List DacRecTree)

/-- The size at the root. -/
def DacRecTree.size : DacRecTree → ℕ
  | .node m _ => m

/-- The **recursion tree** of the recurrence `T(n) = T(n_1) + ⋯ + T(n_a) + f(n)`, for the size
`n`, is a rooted tree whose nodes are labelled by sizes. The root has the size `n`. A node of
size `m` that is not small has one child of each size `m_1, …, m_a` of the calls on `m`, and a
node of a small size is a leaf. The cost of a node of size `m` is `f(m)`, and the cost of a leaf
is `T(m)`.

In Lean: `calls m` is the list of the sizes of the calls on `m`. -/
@[book "def:dac-recursion-tree"]
inductive DacIsRecTree (small : ℕ → Prop) (calls : ℕ → List ℕ) : DacRecTree → Prop
  | leaf (m : ℕ) : small m → DacIsRecTree small calls (.node m [])
  | node (m : ℕ) (cs : List DacRecTree) : ¬ small m → cs.map DacRecTree.size = calls m →
      (∀ c ∈ cs, DacIsRecTree small calls c) → DacIsRecTree small calls (.node m cs)

mutual
/-- The cost of a recursion tree: `T(m)` at a leaf of size `m`, and `f(m)` at another node of
size `m`, together with the costs of the subtrees. -/
@[book "def:dac-recursion-tree"]
def DacRecTree.cost (small : ℕ → Prop) [DecidablePred small] (f T : ℕ → ℝ) :
    DacRecTree → ℝ
  | .node m cs => if small m then T m else f m + DacRecTree.costList small f T cs

/-- The sum of the costs of a list of trees. -/
def DacRecTree.costList (small : ℕ → Prop) [DecidablePred small] (f T : ℕ → ℝ) :
    List DacRecTree → ℝ
  | [] => 0
  | c :: cs => DacRecTree.cost small f T c + DacRecTree.costList small f T cs
end

/-- The cost of the recursion tree of the size `n` is `T(n)`. -/
theorem dac_recursion_tree_cost (small : ℕ → Prop) [DecidablePred small]
    (calls : ℕ → List ℕ) (f T : ℕ → ℝ)
    (hT : ∀ m, ¬ small m → T m = ((calls m).map T).sum + f m) (t : DacRecTree)
    (ht : DacIsRecTree small calls t) : t.cost small f T = T t.size := by
  induction ht with
  | leaf m hm => simp [DacRecTree.cost, DacRecTree.size, hm]
  | node m cs hm hsz _ ih =>
    have hl : ∀ cs : List DacRecTree, (∀ c ∈ cs, c.cost small f T = T c.size) →
        DacRecTree.costList small f T cs = ((cs.map DacRecTree.size).map T).sum := by
      intro cs
      induction cs with
      | nil => intro _; rfl
      | cons c cs ihc =>
        intro h
        rw [DacRecTree.costList, h c (by simp), ihc fun d hd => h d (by simp [hd])]
        simp
    simp only [DacRecTree.cost, hm, ↓reduceIte, DacRecTree.size]
    rw [hl cs ih, hsz, hT m hm]
    ring

/-! ### The closest pair -/

/-- The **closest pair problem** is: given `n ≥ 2` points `p_1, …, p_n` in the plane, find the
smallest distance `δ = min_{i < j} |p_i - p_j|` and a pair that attains it.

In Lean: `DacIsClosestPair p δ i j` says that `δ` is the smallest distance and that the pair
`(i, j)` attains it. `dac_closest_pair_exists` says that a solution exists. -/
@[book "def:dac-closest-pair"]
def DacIsClosestPair {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) (δ : ℝ) (i j : Fin n) :
    Prop :=
  i ≠ j ∧ dist (p i) (p j) = δ ∧ ∀ k l, k ≠ l → δ ≤ dist (p k) (p l)

theorem dac_closest_pair_exists {n : ℕ} (hn : 2 ≤ n) (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∃ δ i j, DacIsClosestPair p δ i j := by
  let s := (univ : Finset (Fin n × Fin n)).filter fun q => q.1 ≠ q.2
  have hs : s.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [s]⟩
  obtain ⟨q, hq, hmin⟩ := s.exists_min_image (fun q => dist (p q.1) (p q.2)) hs
  refine ⟨dist (p q.1) (p q.2), q.1, q.2, (Finset.mem_filter.1 hq).2, rfl, fun k l hkl => ?_⟩
  exact hmin (k, l) (by simp [s, hkl])

/-! ### Akra-Bazzi recurrences -/

/-- Let `k ≥ 1`, let `a_1, …, a_k > 0` and `0 < b_1, …, b_k < 1` be constants, and let
`x_0 ≥ 1/b_i` for each `i`. Let `g` be a function from `[1, ∞)` to `[0, ∞)` that has a Riemann
integral on each interval `[1, x]`. A function `T` on `[1, ∞)` satisfies an Akra-Bazzi
recurrence if `T` lies between two positive constants on `[1, x_0]` and
`T(x) = ∑_{i=1}^{k} a_i T(b_i x) + g(x)` for `x > x_0`.

In Lean: the integral is the integral of Lebesgue, which agrees with the Riemann integral when
the latter exists. -/
@[book "def:dac-akra-bazzi-recurrence"]
def DacIsAkraBazzi (k : ℕ) (a b : Fin k → ℝ) (x₀ : ℝ) (g T : ℝ → ℝ) : Prop :=
  1 ≤ k ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < b i ∧ b i < 1) ∧ (∀ i, 1 / b i ≤ x₀) ∧
    (∀ x, 1 ≤ x → 0 ≤ g x) ∧ (∀ x, 1 ≤ x → IntervalIntegrable g MeasureTheory.volume 1 x) ∧
    (∃ c₁ c₂, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x, 1 ≤ x → x ≤ x₀ → c₁ ≤ T x ∧ T x ≤ c₂) ∧
    ∀ x, x₀ < x → T x = ∑ i, a i * T (b i * x) + g x

/-- A function `g` from `[1, ∞)` to `[0, ∞)` has polynomial growth if for each `b` with
`0 < b < 1` there are constants `c_1, c_2 > 0` and `x_1 ≥ 1/b` with
`c_1 g(x) ≤ g(u) ≤ c_2 g(x)` whenever `x ≥ x_1` and `bx ≤ u ≤ x`.

In Lean: `dacPolyGrowth_iff` shows that this is Mathlib's
`AkraBazziRecurrence.GrowsPolynomially`. -/
@[book "def:dac-polynomial-growth"]
def DacPolyGrowth (g : ℝ → ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∃ c₁ c₂ x₁ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 / b ≤ x₁ ∧
    ∀ x u, x₁ ≤ x → b * x ≤ u → u ≤ x → c₁ * g x ≤ g u ∧ g u ≤ c₂ * g x

theorem dacPolyGrowth_iff (g : ℝ → ℝ) :
    DacPolyGrowth g ↔ AkraBazziRecurrence.GrowsPolynomially g := by
  constructor
  · intro h b hb
    obtain ⟨c₁, c₂, x₁, h1, h2, _, H⟩ := h b hb.1 hb.2
    exact ⟨c₁, h1, c₂, h2, Filter.eventually_atTop.2
      ⟨x₁, fun x hx u hu => H x u hx hu.1 hu.2⟩⟩
  · intro h b hb0 hb1
    obtain ⟨c₁, h1, c₂, h2, hev⟩ := h b ⟨hb0, hb1⟩
    obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 hev
    exact ⟨c₁, c₂, max x₁ (1 / b), h1, h2, le_max_right _ _, fun x u hx hu1 hu2 =>
      hx₁ x (le_trans (le_max_left _ _) hx) u ⟨hu1, hu2⟩⟩

/-! ### Karatsuba's method -/

/-- Karatsuba's method on polynomials, with the parts split at `X ^ 2^k`. It returns the product
and the number of products of single coefficients. -/
noncomputable def dacKara {R : Type*} [CommRing R] : ℕ → R[X] → R[X] → R[X] × ℕ
  | 0, A, B => (A * B, 1)
  | k + 1, A, B =>
    let h := 2 ^ k
    let P₀ := dacKara k (A %ₘ X ^ h) (B %ₘ X ^ h)
    let P₂ := dacKara k (A /ₘ X ^ h) (B /ₘ X ^ h)
    let P₁ := dacKara k (A %ₘ X ^ h + A /ₘ X ^ h) (B %ₘ X ^ h + B /ₘ X ^ h)
    (P₀.1 + (P₁.1 - P₀.1 - P₂.1) * X ^ h + P₂.1 * X ^ (2 * h), P₀.2 + P₁.2 + P₂.2)

/-- With `s = 1`, Karatsuba's method makes exactly `3^k = n^{log₂ 3}` digit products for
`n = 2^k`. For every `n` it takes `Θ(n^{log₂ 3})` steps, and `log₂ 3 ≈ 1.585`.

In Lean: `dacKara k A B` multiplies two polynomials, as the method multiplies the polynomials
before it carries. It is correct and makes `3^k` products of coefficients. The bound for
every `n` is not stated here. -/
@[book "thm:dac-karatsuba"]
theorem dac_karatsuba {R : Type*} [CommRing R] (k : ℕ) (A B : R[X]) :
    (dacKara k A B).1 = A * B ∧ (dacKara k A B).2 = 3 ^ k ∧
      (3 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ Real.logb 2 3 := by
  refine ⟨?_, ?_, ?_⟩
  · induction k generalizing A B with
    | zero => rfl
    | succ k ih =>
      simp only [dacKara, ih]
      have hA := modByMonic_add_div A (monic_X_pow (R := R) (2 ^ k))
      have hB := modByMonic_add_div B (monic_X_pow (R := R) (2 ^ k))
      conv_rhs => rw [← hA, ← hB]
      ring
  · induction k generalizing A B with
    | zero => rfl
    | succ k ih =>
      simp only [dacKara, ih]
      ring
  · rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
      Real.rpow_natCast]

/-! ### Interpolation -/

/-- Let `x_0, …, x_{n-1}` be distinct and `y_0, …, y_{n-1}` be any numbers. There is exactly one
polynomial `A` of degree less than `n` with `A(x_i) = y_i` for each `i`.

In Lean: the numbers lie in a field, and the polynomial is `Lagrange.interpolate`. -/
@[book "prop:dac-interpolation"]
theorem dac_interpolation {F : Type*} [Field F] {n : ℕ} (x : Fin n → F)
    (hx : Function.Injective x) (y : Fin n → F) :
    ∃! A : F[X], A.degree < n ∧ ∀ i, A.eval (x i) = y i := by
  refine ⟨Lagrange.interpolate univ x y, ⟨?_, fun i => ?_⟩, fun A ⟨hA, hAe⟩ => ?_⟩
  · simpa using Lagrange.degree_interpolate_lt (s := univ) (r := y) hx.injOn
  · exact Lagrange.eval_interpolate_at_node (s := univ) y hx.injOn (mem_univ i)
  · exact Lagrange.eq_interpolate_of_eval_eq (s := univ) (r := y) hx.injOn (by simpa using hA)
      fun i _ => hAe i

/-! ### The transform -/

/-- The transform of `a_0, …, a_{n-1}` with the root `ω`: `y_k = ∑_{j<n} a_j ω^{jk}`. -/
@[book "def:dac-transform"]
def dacDFT {R : Type*} [CommSemiring R] (n : ℕ) (ω : R) (a : ℕ → R) (k : ℕ) : R :=
  ∑ j ∈ range n, a j * ω ^ (j * k)

/-- Let `a = (a_0, …, a_{n-1})` be a vector of complex numbers and `ω = e^{2πi/n}`. The transform
of `a` is the vector `y = (y_0, …, y_{n-1})` with `y_k = ∑_{j=0}^{n-1} a_j ω^{jk} = A(ω^k)` for
`0 ≤ k < n`, where `A(x) = ∑_j a_j x^j`. It is also called the discrete Fourier transform of
`a`.

In Lean: `dacDFT_eq_eval` gives `y_k = A(ω^k)`, and `ω` is a primitive `n`-th root of unity by
`Complex.isPrimitiveRoot_exp`. -/
@[book "def:dac-transform"]
noncomputable def dacTransform (n : ℕ) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  dacDFT n (Complex.exp (2 * Real.pi * Complex.I / n)) a k

theorem dacDFT_eq_eval {R : Type*} [CommSemiring R] (n : ℕ) (ω : R) (a : ℕ → R) (k : ℕ) :
    dacDFT n ω a k = (∑ j ∈ range n, C (a j) * X ^ j).eval (ω ^ k) := by
  simp only [dacDFT, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine sum_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_comm k j]

/-- Let `n` be even and `ω` a primitive `n`-th root of unity. Then `ω^{n/2} = -1`, and `ω^2` is a
primitive `(n/2)`-th root of unity. So the squares of the `n` powers `ω^k` are the `n/2` powers of
`ω^2`, and `ω^k` and `ω^{k + n/2} = -ω^k` have the same square. -/
@[book "lem:dac-halving"]
theorem dac_halving {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {ω : R}
    (hω : IsPrimitiveRoot ω n) (hn : 0 < n) (he : Even n) :
    ω ^ (n / 2) = -1 ∧ IsPrimitiveRoot (ω ^ 2) (n / 2) ∧
      (∀ k, (ω ^ k) ^ 2 = (ω ^ 2) ^ (k % (n / 2))) ∧
      ∀ k, ω ^ (k + n / 2) = -ω ^ k ∧ (ω ^ (k + n / 2)) ^ 2 = (ω ^ k) ^ 2 := by
  obtain ⟨m, rfl⟩ := he
  have hm : (m + m) / 2 = m := by omega
  have hm0 : 0 < m := by omega
  rw [hm]
  have h1 : ω ^ m = -1 := by
    have h := hω.pow_of_dvd (p := m) (by omega) ⟨2, by ring⟩
    rw [← two_mul, Nat.mul_div_cancel _ hm0] at h
    exact h.eq_neg_one_of_two_right
  have h2 : IsPrimitiveRoot (ω ^ 2) m := by
    have h := hω.pow_of_dvd two_ne_zero ⟨m, by ring⟩
    rwa [hm] at h
  refine ⟨h1, h2, fun k => ?_, fun k => ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul]
    conv_lhs => rw [← Nat.mod_add_div k m]
    rw [pow_add, pow_mul, h2.pow_eq_one, one_pow, mul_one]
  · have e : ω ^ (k + m) = -ω ^ k := by rw [pow_add, h1, mul_neg_one]
    exact ⟨e, by rw [e, neg_sq]⟩

/-! ### The fast Fourier transform -/

/-- The FFT on the `2^k` coefficients `a_0, …, a_{2^k - 1}`: the value at `m` is
`E(ω^{2m}) + ω^m O(ω^{2m})`, where `E` and `O` have the even and the odd coefficients. -/
def dacFFT {R : Type*} [CommSemiring R] : ℕ → R → (ℕ → R) → ℕ → R
  | 0, _, a => fun _ => a 0
  | k + 1, ω, a => fun m =>
    dacFFT k (ω ^ 2) (fun j => a (2 * j)) (m % 2 ^ k) +
      ω ^ m * dacFFT k (ω ^ 2) (fun j => a (2 * j + 1)) (m % 2 ^ k)

/-- The multiplications by powers of `ω`: two calls, and `n/2` products `ω^m O_m`. -/
def dacFFTMul : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * dacFFTMul k + 2 ^ k

/-- The additions and subtractions: two calls, and `E_m + t` and `E_m - t` for each `m < n/2`. -/
def dacFFTAdd : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * dacFFTAdd k + 2 ^ (k + 1)

theorem dac_sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (h : ℕ) :
    ∑ j ∈ range (2 * h), f j = ∑ j ∈ range h, f (2 * j) + ∑ j ∈ range h, f (2 * j + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    abel

theorem dacFFT_eq {R : Type*} [CommSemiring R] (k : ℕ) (ω : R) (a : ℕ → R)
    (hω : ω ^ 2 ^ k = 1) (m : ℕ) : dacFFT k ω a m = dacDFT (2 ^ k) ω a m := by
  induction k generalizing ω a m with
  | zero =>
    simp [dacFFT, dacDFT]
  | succ k ih =>
    have hω2 : (ω ^ 2) ^ 2 ^ k = 1 := by
      rw [← pow_mul, ← pow_succ']
      exact hω
    have hper : ∀ j, (ω ^ 2) ^ (j * (m % 2 ^ k)) = (ω ^ 2) ^ (j * m) := by
      intro j
      conv_rhs => rw [← Nat.mod_add_div m (2 ^ k)]
      rw [mul_add, pow_add, show j * (2 ^ k * (m / 2 ^ k)) = 2 ^ k * (j * (m / 2 ^ k)) by ring,
        pow_mul (ω ^ 2) (2 ^ k), hω2, one_pow, mul_one]
    simp only [dacFFT, ih (ω ^ 2) (fun j => a (2 * j)) hω2,
      ih (ω ^ 2) (fun j => a (2 * j + 1)) hω2, dacDFT, hper]
    rw [show 2 ^ (k + 1) = 2 * 2 ^ k by ring, dac_sum_range_two_mul, Finset.mul_sum]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      have e : (ω ^ 2) ^ (j * m) = ω ^ (2 * j * m) := by rw [← pow_mul, ← mul_assoc]
      rw [e]
    · refine sum_congr rfl fun j _ => ?_
      have e : ω ^ m * (a (2 * j + 1) * (ω ^ 2) ^ (j * m)) =
          a (2 * j + 1) * ω ^ ((2 * j + 1) * m) := by
        rw [← pow_mul, add_mul, one_mul, pow_add, ← mul_assoc 2 j m]
        ring
      exact e

theorem dacFFTMul_eq (k : ℕ) : 2 * dacFFTMul k = k * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dacFFTMul, pow_succ]
    nlinarith [ih]

theorem dacFFTAdd_eq (k : ℕ) : dacFFTAdd k = k * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dacFFTAdd, pow_succ, ih]
    ring

/-- For `n = 2^k`, the FFT computes the transform of `a` with `(n/2) log₂ n` multiplications by
powers of `ω` and `n log₂ n` additions and subtractions. So it takes `O(n log n)` operations.

In Lean: `dacFFT` computes the transform for each root `ω` with `ω^n = 1`, and the counts
`dacFFTMul` and `dacFFTAdd` follow the recursion of the algorithm. -/
@[book "thm:dac-fft"]
theorem dac_fft {R : Type*} [CommSemiring R] (k : ℕ) (ω : R) (hω : ω ^ 2 ^ k = 1)
    (a : ℕ → R) :
    (∀ m, dacFFT k ω a m = dacDFT (2 ^ k) ω a m) ∧ 2 * dacFFTMul k = k * 2 ^ k ∧
      dacFFTAdd k = k * 2 ^ k := by
  exact ⟨dacFFT_eq k ω a hω, dacFFTMul_eq k, dacFFTAdd_eq k⟩

/-! ### The inverse transform -/

theorem dacDFT_inv {F : Type*} [Field F] {n : ℕ} {ω : F} (hω : IsPrimitiveRoot ω n)
    (a : ℕ → F) (j : ℕ) (hj : j < n) : dacDFT n ω⁻¹ (dacDFT n ω a) j = n * a j := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  unfold dacDFT
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hin : ∀ i ∈ range n, ∑ k ∈ range n, a i * ω ^ (i * k) * ω⁻¹ ^ (k * j) =
      if i = j then n * a j else 0 := by
    intro i hi
    have e : ∀ k, a i * ω ^ (i * k) * ω⁻¹ ^ (k * j) = a i * (ω ^ i * ω⁻¹ ^ j) ^ k := by
      intro k
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k j, mul_assoc]
    rw [sum_congr rfl fun k _ => e k, ← mul_sum]
    split_ifs with hij
    · subst hij
      rw [← mul_pow, mul_inv_cancel₀ hω0, one_pow]
      simp [mul_comm]
    · have hζn : (ω ^ i * ω⁻¹ ^ j) ^ n = 1 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i n, mul_comm j n, pow_mul, pow_mul,
          inv_pow, hω.pow_eq_one, inv_one, one_pow, one_pow, mul_one]
      have hζ1 : ω ^ i * ω⁻¹ ^ j ≠ 1 := by
        intro h1
        have h := eq_inv_of_mul_eq_one_left h1
        rw [inv_pow, inv_inv] at h
        exact hij (hω.pow_inj (mem_range.1 hi) hj h)
      rw [geom_sum_eq hζ1, hζn, sub_self, zero_div, mul_zero]
  rw [sum_congr rfl hin]
  simp [hj]

/-- Let `y` be the transform of `a` with the root `ω`. Then
`a_j = (1/n) ∑_{k=0}^{n-1} y_k ω^{-jk}` for `0 ≤ j < n`. So `a` is `1/n` times the transform of
`y` with the root `ω^{-1}`, which is also a primitive `n`-th root of unity.

In Lean: `ω` is a primitive `n`-th root of unity in a field of characteristic zero. -/
@[book "prop:dac-inverse-transform"]
theorem dac_inverse_transform {F : Type*} [Field F] [CharZero F] {n : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω n) (a : ℕ → F) :
    (∀ j, j < n → a j = (1 / n) * dacDFT n ω⁻¹ (dacDFT n ω a) j) ∧
      IsPrimitiveRoot ω⁻¹ n := by
  refine ⟨fun j hj => ?_, hω.inv⟩
  have hn : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [dacDFT_inv hω a j hj, ← mul_assoc, one_div, inv_mul_cancel₀ hn, one_mul]

/-- Let `A` and `B` be polynomials of degree less than `n`, and let `N` be the least power of 2
with `N ≥ 2n - 1`. Pad `a` and `b` with zeros to length `N`, and let `â` and `b̂` be their
transforms of length `N`. Then the coefficients of `C = AB` are `1/N` times the transform of the
vector `(â_k b̂_k)_{k<N}` with the root `ω^{-1}`. They take `O(n log n)` operations.

In Lean: `N` is any length with `N ≥ 2n - 1` and a primitive `N`-th root `ω` in a field of
characteristic zero. The count of operations follows from `dac_fft` and is not stated here. -/
@[book "thm:dac-convolution"]
theorem dac_convolution {F : Type*} [Field F] [CharZero F] {n N : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω N) (hN : 2 * n - 1 ≤ N) (A B : F[X]) (hA : A.natDegree < n)
    (hB : B.natDegree < n) (j : ℕ) (hj : j < N) :
    (A * B).coeff j =
      (1 / N) * dacDFT N ω⁻¹ (fun k => dacDFT N ω A.coeff k * dacDFT N ω B.coeff k) j := by
  have hAB : (A * B).natDegree < N := lt_of_le_of_lt natDegree_mul_le (by omega)
  have hev : ∀ P : F[X], P.natDegree < N → ∀ k, dacDFT N ω P.coeff k = P.eval (ω ^ k) := by
    intro P hP k
    rw [eval_eq_sum_range' hP]
    unfold dacDFT
    refine sum_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm k i]
  have e : (fun k => dacDFT N ω A.coeff k * dacDFT N ω B.coeff k) =
      dacDFT N ω (A * B).coeff := by
    funext k
    rw [hev A (by omega) k, hev B (by omega) k, hev _ hAB k, eval_mul]
  rw [e]
  exact (dac_inverse_transform hω _).1 j hj

end Math3.D12
