/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Math3.Core

/-!
# C1 Chapter 3: Interpolation

The statements of Chapter 3 of C1 Numerical Analysis. The nodes are a map `x : Fin (n + 1) → ℝ`,
and the interpolant of the values `fv` is Mathlib's `Lagrange.interpolate univ x fv`. The
Vandermonde matrix is `Matrix.vandermonde`, the node polynomial is `Lagrange.nodal`, and the
barycentric weights are `Lagrange.nodalWeight`. The divided difference `itpDivDiff` is the top
coefficient of the interpolant.

These statements are not stated here: Newton's form `prop:itp-newton`, the mean value form of
a divided difference `thm:itp-divided-mean`, the error of interpolation `thm:itp-error`, the
node polynomial of equispaced nodes `prop:itp-ell-equispaced`, the weights of the Chebyshev
points `prop:itp-weights-chebyshev`, the logarithmic bound `prop:itp-chebyshev-log`, the
Hermite theorem `thm:itp-hermite`, the spline system `prop:itp-spline-system`, and Holladay's
theorem `thm:itp-holladay`.
-/

namespace Math3.C1

open Polynomial Finset

/-! ### The Vandermonde system -/

/-- The Vandermonde matrix of the nodes `x 0, ..., x n`, with the entries `x i ^ j`. -/
@[book "def:itp-vandermonde"]
abbrev itpVandermonde {n : ℕ} (x : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.vandermonde x

theorem itp_card_univ (n : ℕ) :
    ((#(univ : Finset (Fin (n + 1))) : ℕ) : WithBot ℕ) = ↑(n + 1) := by
  rw [card_univ, Fintype.card_fin]

/-- The interpolant at distinct nodes has degree at most `n`. -/
theorem itp_degree_lt {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (fv : Fin (n + 1) → ℝ) : (Lagrange.interpolate univ x fv).degree < ↑(n + 1) := by
  rw [← itp_card_univ n]
  exact Lagrange.degree_interpolate_lt fv hx.injOn

/-- A polynomial of degree at most `n` is the interpolant of its own values. -/
theorem itp_eq_interpolate {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    {p : ℝ[X]} (hp : p.degree < ↑(n + 1)) {fv : Fin (n + 1) → ℝ}
    (hv : ∀ i, p.eval (x i) = fv i) : p = Lagrange.interpolate univ x fv :=
  Lagrange.eq_interpolate_of_eval_eq fv hx.injOn (by rw [itp_card_univ n]; exact hp)
    fun i _ => hv i

/-- At distinct nodes there is exactly one polynomial of degree at most `n` with given values. -/
theorem itp_exists_unique {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (fv : Fin (n + 1) → ℝ) :
    ∃! p : ℝ[X], p.degree < ↑(n + 1) ∧ ∀ i, p.eval (x i) = fv i :=
  ⟨Lagrange.interpolate univ x fv,
    ⟨itp_degree_lt hx fv, fun i => Lagrange.eval_interpolate_at_node fv hx.injOn (mem_univ i)⟩,
    fun _ hp => itp_eq_interpolate hx hp.1 hp.2⟩

/-- The Vandermonde determinant is the product of the differences `x j - x i` with `i < j`. It is
not zero exactly when the nodes are distinct, and then the interpolation problem has exactly
one solution of degree at most `n`. -/
@[book "prop:itp-vandermonde-det"]
theorem itp_vandermonde_det {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (itpVandermonde x).det = ∏ i : Fin (n + 1), ∏ j ∈ Ioi i, (x j - x i) ∧
      ((itpVandermonde x).det ≠ 0 ↔ Function.Injective x) ∧
      (Function.Injective x → ∀ fv : Fin (n + 1) → ℝ,
        ∃! p : ℝ[X], p.degree < ↑(n + 1) ∧ ∀ i, p.eval (x i) = fv i) :=
  ⟨Matrix.det_vandermonde x, Matrix.det_vandermonde_ne_zero_iff,
    fun hx fv => itp_exists_unique hx fv⟩

/-! ### The barycentric formula -/

/-- The node polynomial `(X - x 0) ... (X - x n)`. -/
@[book "def:itp-node-polynomial"]
noncomputable def itpNodePoly {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ[X] :=
  Lagrange.nodal univ x

/-- The barycentric weight `w j = 1 / ∏ (x j - x k)`, the product over `k ≠ j`. -/
noncomputable def itpWeight {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  Lagrange.nodalWeight univ x j

/-- The two forms of the weight: the inverse of the product, and `1 / ℓ'(x j)`. -/
theorem itpWeight_eq {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    itpWeight x j = (∏ k ∈ univ.erase j, (x j - x k))⁻¹ ∧
      itpWeight x j = ((derivative (itpNodePoly x)).eval (x j))⁻¹ :=
  ⟨by rw [itpWeight, Lagrange.nodalWeight, prod_inv_distrib],
    Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ j)⟩

open scoped Nat in
/-- The product `∏ (j - i)` over `i = 0, ..., n` with `i ≠ j` is `(-1) ^ (n - j) j! (n - j)!`. -/
theorem itp_prod_equispaced {n j : ℕ} (hj : j ≤ n) :
    ∏ i ∈ range (n + 1), (if i = j then (1 : ℝ) else (j - i : ℝ)) =
      (-1) ^ (n - j) * (j ! : ℝ) * ((n - j) ! : ℝ) := by
  have hsplit : n + 1 = j + 1 + (n - j) := by omega
  rw [hsplit, prod_range_add, prod_range_succ, ite_eq_left rfl, mul_one]
  have h1 : ∏ i ∈ range j, (if i = j then (1 : ℝ) else (j - i : ℝ)) = (j ! : ℝ) := by
    calc ∏ i ∈ range j, (if i = j then (1 : ℝ) else (j - i : ℝ))
        = ∏ i ∈ range j, (((j - 1 - i : ℕ) : ℝ) + 1) := prod_congr rfl fun i hi => by
          have := mem_range.mp hi
          rw [ite_eq_right (show i ≠ j by omega), Nat.cast_sub (show i ≤ j - 1 by omega),
            Nat.cast_sub (show 1 ≤ j by omega), Nat.cast_one]
          ring
      _ = ∏ i ∈ range j, ((i : ℝ) + 1) := prod_range_reflect (fun i => ((i : ℝ) + 1)) j
      _ = (j ! : ℝ) := by exact_mod_cast prod_range_add_one_eq_factorial j
  have h2 : ∏ m ∈ range (n - j), (if j + 1 + m = j then (1 : ℝ) else (j - (j + 1 + m : ℕ) : ℝ)) =
      (-1) ^ (n - j) * ((n - j) ! : ℝ) := by
    calc ∏ m ∈ range (n - j), (if j + 1 + m = j then (1 : ℝ) else (j - (j + 1 + m : ℕ) : ℝ))
        = ∏ m ∈ range (n - j), ((-1 : ℝ) * ((m : ℝ) + 1)) := prod_congr rfl fun m _ => by
          rw [ite_eq_right (show j + 1 + m ≠ j by omega)]
          push_cast
          ring
      _ = (-1) ^ (n - j) * ((n - j) ! : ℝ) := by
        rw [prod_mul_distrib, prod_const, card_range]
        congr 1
        exact_mod_cast prod_range_add_one_eq_factorial (n - j)
  rw [h1, h2]
  ring

open scoped Nat in
/-- The barycentric weights of the equispaced nodes `x j = a + j h`:
`w j = (-1) ^ (n - j) C(n, j) / (h ^ n n!)`. -/
@[book "prop:itp-weights-equispaced"]
theorem itp_weights_equispaced {n : ℕ} (a : ℝ) {h : ℝ} (hh : h ≠ 0) (j : Fin (n + 1)) :
    itpWeight (fun i : Fin (n + 1) => a + (i : ℕ) * h) j =
      (-1) ^ (n - (j : ℕ)) * (n.choose j : ℝ) / (h ^ n * (n ! : ℝ)) := by
  have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  have hprod : ∏ k ∈ univ.erase j, ((a + (j : ℕ) * h) - (a + (k : ℕ) * h)) =
      (-1) ^ (n - (j : ℕ)) * ((j : ℕ) ! : ℝ) * ((n - (j : ℕ)) ! : ℝ) * h ^ n := by
    calc ∏ k ∈ univ.erase j, ((a + (j : ℕ) * h) - (a + (k : ℕ) * h))
        = ∏ k ∈ univ.erase j, ((((j : ℕ) : ℝ) - (k : ℕ)) * h) :=
          prod_congr rfl fun k _ => by ring
      _ = (∏ k ∈ univ.erase j, (((j : ℕ) : ℝ) - (k : ℕ))) * h ^ n := by
        rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ j), card_univ,
          Fintype.card_fin, Nat.add_sub_cancel]
      _ = (∏ k : Fin (n + 1),
            (if (k : ℕ) = j then (1 : ℝ) else (((j : ℕ) : ℝ) - (k : ℕ)))) * h ^ n := by
        congr 1
        rw [← prod_erase univ (f := fun k : Fin (n + 1) =>
          if (k : ℕ) = j then (1 : ℝ) else (((j : ℕ) : ℝ) - (k : ℕ))) (a := j) (ite_eq_left rfl)]
        exact prod_congr rfl fun k hk => (ite_eq_right (Fin.val_ne_of_ne (ne_of_mem_erase hk))).symm
      _ = _ := by
        rw [Fin.prod_univ_eq_prod_range
          (fun i => if i = (j : ℕ) then (1 : ℝ) else (((j : ℕ) : ℝ) - i)) (n + 1),
          itp_prod_equispaced hj]
  rw [(itpWeight_eq _ j).1]
  change (∏ k ∈ univ.erase j, ((a + (j : ℕ) * h) - (a + (k : ℕ) * h)))⁻¹ = _
  rw [hprod]
  have hc : (n.choose j : ℝ) * ((j : ℕ) ! : ℝ) * ((n - (j : ℕ)) ! : ℝ) = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hs2 : ((-1 : ℝ) ^ (n - (j : ℕ))) * (-1) ^ (n - (j : ℕ)) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hden : h ^ n * (n ! : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hh) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mul_div_assoc', div_eq_one_iff_eq hden, ← hc]
  linear_combination
    (h ^ n * (n.choose j : ℝ) * ((j : ℕ) ! : ℝ) * ((n - (j : ℕ)) ! : ℝ)) * hs2

/-- The modified Lagrange formula and the barycentric formula, at a point that is not a node. -/
@[book "prop:itp-barycentric"]
theorem itp_barycentric {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (fv : Fin (n + 1) → ℝ) {t : ℝ} (ht : ∀ i, t ≠ x i) :
    (Lagrange.interpolate univ x fv).eval t =
        (itpNodePoly x).eval t * ∑ j, itpWeight x j * (t - x j)⁻¹ * fv j ∧
      (Lagrange.interpolate univ x fv).eval t =
        (∑ j, itpWeight x j * (t - x j)⁻¹ * fv j) / ∑ j, itpWeight x j * (t - x j)⁻¹ :=
  ⟨Lagrange.eval_interpolate_not_at_node fv fun i _ => ht i,
    Lagrange.eval_interpolate_not_at_node' fv hx.injOn fun i _ => ht i⟩

/-! ### Divided differences -/

/-- The divided difference `f[x 0, ..., x k]`: the coefficient of `X ^ k` in the interpolant of
`f` at the nodes. -/
@[book "def:itp-divided-difference"]
noncomputable def itpDivDiff {k : ℕ} (f : ℝ → ℝ) (x : Fin (k + 1) → ℝ) : ℝ :=
  (Lagrange.interpolate univ x fun i => f (x i)).coeff k

/-- The divided difference does not depend on the order of the nodes. -/
theorem itpDivDiff_perm {k : ℕ} (f : ℝ → ℝ) {x : Fin (k + 1) → ℝ} (hx : Function.Injective x)
    (σ : Equiv.Perm (Fin (k + 1))) : itpDivDiff f (x ∘ σ) = itpDivDiff f x := by
  have hv : ∀ i, (Lagrange.interpolate univ x fun i => f (x i)).eval (x (σ i)) = f (x (σ i)) :=
    fun i => Lagrange.eval_interpolate_at_node (v := x) (fun i => f (x i)) hx.injOn (mem_univ (σ i))
  have h : Lagrange.interpolate univ x (fun i => f (x i)) =
      Lagrange.interpolate univ (x ∘ σ) fun i => f ((x ∘ σ) i) :=
    itp_eq_interpolate (hx.comp σ.injective) (itp_degree_lt hx _) hv
  unfold itpDivDiff
  rw [h]

/-- The divided difference is symmetric in the nodes, and it satisfies the recurrence
`f[x 0, ..., x (k + 1)] = (f[x 1, ..., x (k + 1)] - f[x 0, ..., x k]) / (x (k + 1) - x 0)`. -/
@[book "prop:itp-divided-symmetric"]
theorem itp_divided_symmetric {k : ℕ} (f : ℝ → ℝ) {x : Fin (k + 2) → ℝ}
    (hx : Function.Injective x) :
    (∀ σ : Equiv.Perm (Fin (k + 2)), itpDivDiff f (x ∘ σ) = itpDivDiff f x) ∧
      itpDivDiff f x = (itpDivDiff f (Fin.tail x) - itpDivDiff f (Fin.init x)) /
        (x (Fin.last (k + 1)) - x 0) := by
  refine ⟨itpDivDiff_perm f hx, ?_⟩
  unfold itpDivDiff
  set q0 := Lagrange.interpolate univ (Fin.init x) fun i => f (Fin.init x i) with hq0
  set q1 := Lagrange.interpolate univ (Fin.tail x) fun i => f (Fin.tail x i) with hq1
  have h0 : x (Fin.last (k + 1)) - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne Fin.last_pos.ne')
  have hx0 : Function.Injective (Fin.init x) := hx.comp (Fin.castSucc_injective _)
  have hx1 : Function.Injective (Fin.tail x) := hx.comp (Fin.succ_injective _)
  have hd0 : q0.degree < ↑(k + 1) := itp_degree_lt hx0 _
  have hd1 : q1.degree < ↑(k + 1) := itp_degree_lt hx1 _
  set q := C (x (Fin.last (k + 1)) - x 0)⁻¹ *
    ((X - C (x 0)) * q1 - (X - C (x (Fin.last (k + 1)))) * q0) with hq
  have hdq : q.degree < ↑(k + 1 + 1) := by
    have c0 := (degree_lt_iff_coeff_zero _ _).mp hd0
    have c1 := (degree_lt_iff_coeff_zero _ _).mp hd1
    refine (degree_lt_iff_coeff_zero _ _).mpr fun m hm => ?_
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hq, coeff_C_mul, coeff_sub, coeff_X_sub_C_mul, coeff_X_sub_C_mul, c0 m' (by omega),
      c0 (m' + 1) (by omega), c1 m' (by omega), c1 (m' + 1) (by omega)]
    ring
  have hval : ∀ i, q.eval (x i) = f (x i) := by
    intro i
    have e0 : i ≠ Fin.last (k + 1) → q0.eval (x i) = f (x i) := fun hi => by
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      exact Lagrange.eval_interpolate_at_node _ hx0.injOn (mem_univ j)
    have e1 : i ≠ 0 → q1.eval (x i) = f (x i) := fun hi => by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      exact Lagrange.eval_interpolate_at_node _ hx1.injOn (mem_univ j)
    rw [hq, eval_mul, eval_C, inv_mul_eq_iff_eq_mul₀ h0]
    simp only [eval_sub, eval_mul, eval_X, eval_C]
    by_cases hi0 : i = 0
    · subst hi0
      rw [e0 Fin.last_pos.ne]
      ring
    · by_cases hil : i = Fin.last (k + 1)
      · subst hil
        rw [e1 hi0]
        ring
      · rw [e0 hil, e1 hi0]
        ring
  have hqI : q = Lagrange.interpolate univ x fun i => f (x i) := itp_eq_interpolate hx hdq hval
  rw [← hqI, hq, coeff_C_mul, coeff_sub, coeff_X_sub_C_mul, coeff_X_sub_C_mul,
    coeff_eq_zero_of_degree_lt hd0, coeff_eq_zero_of_degree_lt hd1]
  ring

/-! ### The Lebesgue constant -/

/-- The Lebesgue function `λ t = ∑ |ℓ j t|` of the nodes. -/
noncomputable def itpLebesgueFun {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ j, |(Lagrange.basis univ x j).eval t|

/-- The Lebesgue constant: the largest value of the Lebesgue function on `[a, b]`. -/
@[book "def:itp-lebesgue-constant"]
noncomputable def itpLebesgueConst {n : ℕ} (x : Fin (n + 1) → ℝ) (a b : ℝ) : ℝ :=
  sSup (itpLebesgueFun x '' Set.Icc a b)

theorem itpLebesgueFun_continuous {n : ℕ} (x : Fin (n + 1) → ℝ) :
    Continuous (itpLebesgueFun x) :=
  continuous_finsetSum _ fun j _ => (Lagrange.basis univ x j).continuous.abs

/-- The pointwise form of Lebesgue's inequality: if `p` has degree at most `n` and differs from
`f` by at most `E` on `[a, b]`, then the interpolant differs from `f` by at most
`(1 + λ t) E` at a point `t` of `[a, b]`. -/
theorem itp_lebesgue_pointwise {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    {a b : ℝ} (hxab : ∀ i, x i ∈ Set.Icc a b) (f : ℝ → ℝ) {p : ℝ[X]} (hp : p.degree < ↑(n + 1))
    {E : ℝ} (hE : ∀ t ∈ Set.Icc a b, |f t - p.eval t| ≤ E) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |f t - (Lagrange.interpolate univ x fun i => f (x i)).eval t| ≤
      (1 + itpLebesgueFun x t) * E := by
  have hpI : p.eval t = (Lagrange.interpolate univ x fun i => p.eval (x i)).eval t :=
    congrArg (eval t) (itp_eq_interpolate hx hp fun _ => rfl)
  have hI : (Lagrange.interpolate univ x fun i => f (x i)).eval t - p.eval t =
      ∑ j, (f (x j) - p.eval (x j)) * (Lagrange.basis univ x j).eval t := by
    rw [hpI, ← eval_sub, ← map_sub (Lagrange.interpolate univ x), Lagrange.interpolate_apply,
      eval_finsetSum]
    simp only [eval_mul, eval_C, Pi.sub_apply]
  have hb : |(Lagrange.interpolate univ x fun i => f (x i)).eval t - p.eval t| ≤
      itpLebesgueFun x t * E := by
    rw [hI, itpLebesgueFun, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hE _ (hxab j)) (abs_nonneg _)
  have h1 := abs_le.mp (hE t ht)
  have h2 := abs_le.mp hb
  rw [abs_le]
  constructor <;> linarith

/-- Lebesgue's inequality: if `p` has degree at most `n` and differs from `f` by at most `E` on
`[a, b]`, then the interpolant at nodes in `[a, b]` differs from `f` by at most `(1 + Λ) E` on
`[a, b]`. With `p` a best approximation this is the inequality of the book. -/
@[book "thm:itp-lebesgue"]
theorem itp_lebesgue {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    {a b : ℝ} (hxab : ∀ i, x i ∈ Set.Icc a b) (f : ℝ → ℝ) {p : ℝ[X]} (hp : p.degree < ↑(n + 1))
    {E : ℝ} (hE : ∀ t ∈ Set.Icc a b, |f t - p.eval t| ≤ E) :
    ∀ t ∈ Set.Icc a b, |f t - (Lagrange.interpolate univ x fun i => f (x i)).eval t| ≤
      (1 + itpLebesgueConst x a b) * E := by
  intro t ht
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE _ (hxab 0))
  have hbdd : BddAbove (itpLebesgueFun x '' Set.Icc a b) :=
    isCompact_Icc.bddAbove_image (itpLebesgueFun_continuous x).continuousOn
  have hle : itpLebesgueFun x t ≤ itpLebesgueConst x a b := le_csSup hbdd ⟨t, ht, rfl⟩
  refine (itp_lebesgue_pointwise hx hxab f hp hE ht).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) hE0

/-! ### Chebyshev points -/

/-- The Chebyshev points `cos (j π / n)` of degree `n` on `[-1, 1]`. -/
@[book "def:itp-chebyshev-points"]
noncomputable def itpChebyshevPoint (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  Real.cos (j * Real.pi / n)

/-- The Chebyshev points of degree `n` on `[a, b]`. -/
noncomputable def itpChebyshevPointOn (a b : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (a + b) / 2 + (b - a) / 2 * itpChebyshevPoint n j

theorem itpChebyshevPoint_mem (n : ℕ) (j : Fin (n + 1)) :
    itpChebyshevPoint n j ∈ Set.Icc (-1) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- For `n ≥ 1` the Chebyshev points are distinct. -/
theorem itpChebyshevPoint_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (itpChebyshevPoint n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmem : ∀ j : Fin (n + 1), (j : ℝ) * Real.pi / n ∈ Set.Icc 0 Real.pi := fun j => by
    have hj : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn']
    nlinarith [Real.pi_pos]
  intro i j h
  have h2 := Real.injOn_cos (hmem i) (hmem j) h
  rw [div_left_inj₀ hn'.ne', mul_left_inj' Real.pi_pos.ne'] at h2
  exact Fin.ext (by exact_mod_cast h2)

/-! ### Hermite interpolation and splines -/

/-- The Hermite problem: `p` has degree at most `2 n + 1`, and at each node it takes the value
`fv j` and its derivative takes the value `dv j`. -/
@[book "def:itp-hermite"]
def ItpHermite {n : ℕ} (x fv dv : Fin (n + 1) → ℝ) (p : ℝ[X]) : Prop :=
  p.degree < ↑(2 * n + 2) ∧ ∀ j, p.eval (x j) = fv j ∧ (derivative p).eval (x j) = dv j

/-- A cubic spline on the knots `x 0 < ... < x n`: a function of class `C²` on `[x 0, x n]`
that is a polynomial of degree at most 3 on each interval `[x i, x (i + 1)]`. -/
@[book "def:itp-spline"]
def ItpCubicSpline {n : ℕ} (x : Fin (n + 1) → ℝ) (s : ℝ → ℝ) : Prop :=
  StrictMono x ∧ ContDiffOn ℝ 2 s (Set.Icc (x 0) (x (Fin.last n))) ∧
    ∀ i : Fin n, ∃ q : ℝ[X], q.degree ≤ 3 ∧
      ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ), s t = q.eval t

/-- A natural cubic spline: a cubic spline whose second derivative is zero at both ends. -/
def ItpNaturalSpline {n : ℕ} (x : Fin (n + 1) → ℝ) (s : ℝ → ℝ) : Prop :=
  ItpCubicSpline x s ∧
    iteratedDerivWithin 2 s (Set.Icc (x 0) (x (Fin.last n))) (x 0) = 0 ∧
    iteratedDerivWithin 2 s (Set.Icc (x 0) (x (Fin.last n))) (x (Fin.last n)) = 0

end Math3.C1
