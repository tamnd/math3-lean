/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Polynomial
import Math3.N1.Ch05Continuity

/-!
# N1 Chapter 9: Taylor's theorem

This module states and proves the results of Chapter 9 of the volume N1.

* The derivative of order `k` of `f` is Mathlib's `iteratedDeriv k f`. "`f` is `n + 1` times
  differentiable on an open interval `I`" is the hypothesis that `iteratedDeriv k f` is
  differentiable on `I` for each `k ≤ n`, with `I` an open set with `Set.OrdConnected`.
* The Taylor polynomial `tayPoly f n a`, as a function and as the polynomial
  `tayPolynomial f n a`, and the remainder `tayRemainder f n a`. The function agrees with
  Mathlib's `taylorWithinEval f n Set.univ a`.
* Taylor's theorem with the Lagrange and the Cauchy remainder, proved as in the book with the
  Cauchy mean value theorem, and the error bound.
* The second derivative test, with strict local extrema.
* Little o and big O at a point (`TayLittleO`, `TayBigO`), with the domain `D` of the book.
  They agree with Mathlib's `=o[𝓝[D \ {a}] a]` and `=O[𝓝[D \ {a}] a]`. The rules for little o,
  Taylor's theorem with the Peano remainder and the uniqueness of the Taylor polynomial.
* The bound `exp(-1/x²) < m! x^(2m)` behind the flat function.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Set Filter Topology Asymptotics
open scoped Nat Polynomial

/-! ### Taylor polynomials -/

/-- The derivative of order `k` of `∑ c_j (x - a)^j` is
`∑ c_j j (j - 1) ⋯ (j - k + 1) (x - a)^(j - k)`. -/
theorem tay_iteratedDeriv_sum (n : ℕ) (c : ℕ → ℝ) (a : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x => ∑ j ∈ Finset.range (n + 1), c j * (x - a) ^ j) =
      fun x => ∑ j ∈ Finset.range (n + 1), c j * (j.descFactorial k : ℝ) * (x - a) ^ (j - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h : HasDerivAt (fun x => ∑ j ∈ Finset.range (n + 1),
        c j * (j.descFactorial k : ℝ) * (x - a) ^ (j - k))
        (∑ j ∈ Finset.range (n + 1),
          c j * (j.descFactorial k : ℝ) * (((j - k : ℕ) : ℝ) * (x - a) ^ (j - k - 1) * 1)) x :=
      HasDerivAt.fun_sum fun j _ => (((hasDerivAt_id' x).sub_const a).fun_pow (j - k)).const_mul _
    rw [h.deriv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.descFactorial_succ, ← Nat.sub_sub]
    push_cast
    ring

/-- Coefficients from derivatives: let `p(x) = ∑_{k=0}^{n} c_k (x - a)^k`. Then
`p^(k)(a) = k! c_k` for `0 ≤ k ≤ n`, and `p^(k) = 0` for `k > n`. -/
@[book "lem:tay-coefficients"]
theorem tay_coefficients (n : ℕ) (c : ℕ → ℝ) (a : ℝ) :
    (∀ k ≤ n, iteratedDeriv k (fun x => ∑ j ∈ Finset.range (n + 1), c j * (x - a) ^ j) a =
      k ! * c k) ∧
    (∀ k, n < k →
      iteratedDeriv k (fun x => ∑ j ∈ Finset.range (n + 1), c j * (x - a) ^ j) = 0) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [tay_iteratedDeriv_sum]
    dsimp only
    rw [Finset.sum_eq_single k]
    · simp [Nat.descFactorial_self, mul_comm]
    · intro j _ hjk
      rcases lt_or_gt_of_ne hjk with h | h
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
      · rw [sub_self, zero_pow (by omega), mul_zero]
    · intro hk'
      exact absurd (Finset.mem_range.mpr (by omega)) hk'
  · rw [tay_iteratedDeriv_sum]
    funext x
    refine Finset.sum_eq_zero fun j hj => ?_
    have : j < k := by rw [Finset.mem_range] at hj; omega
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr this]

/-- Taylor polynomial: let `f` have derivatives up to the order `n` at `a`. The Taylor polynomial
of degree `n` of `f` at `a` is
`T_n(x) = ∑_{k=0}^{n} f^(k)(a)/k! (x - a)^k
  = f(a) + f'(a)(x - a) + f''(a)/2 (x - a)^2 + ⋯ + f^(n)(a)/n! (x - a)^n`.

In Lean: `tayPoly f n a` is the function `x ↦ T_n(x)`, with Mathlib's `iteratedDeriv`. The
existence of the derivatives is not part of the definition; the theorems assume it. -/
@[book "def:taylor-polynomial"]
noncomputable def tayPoly (f : ℝ → ℝ) (n : ℕ) (a x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f a / k ! * (x - a) ^ k

/-- The Taylor polynomial of the book is Mathlib's `taylorWithinEval` on the whole line. -/
theorem tayPoly_eq_taylorWithinEval (f : ℝ → ℝ) (n : ℕ) (a x : ℝ) :
    tayPoly f n a x = taylorWithinEval f n univ a x := by
  rw [taylor_within_apply, tayPoly]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDerivWithin_univ, smul_eq_mul]
  ring

/-- Taylor polynomial, as a polynomial: `T_n = ∑_{k=0}^{n} f^(k)(a)/k! (X - a)^k`. -/
@[book "def:taylor-polynomial"]
noncomputable def tayPolynomial (f : ℝ → ℝ) (n : ℕ) (a : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (iteratedDeriv k f a / k !) * (Polynomial.X - Polynomial.C a) ^ k

theorem tayPolynomial_eval (f : ℝ → ℝ) (n : ℕ) (a x : ℝ) :
    (tayPolynomial f n a).eval x = tayPoly f n a x := by
  simp [tayPolynomial, tayPoly, Polynomial.eval_finsetSum]

theorem tayPolynomial_natDegree_le (f : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    (tayPolynomial f n a).natDegree ≤ n := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
  rw [Polynomial.natDegree_X_sub_C, mul_one]
  rw [Finset.mem_range] at hk
  omega

/-- The Taylor polynomial `T_n` has the same derivatives at `a` as `f`, up to the order `n`. -/
theorem tayPoly_iteratedDeriv (f : ℝ → ℝ) {n k : ℕ} (a : ℝ) (hk : k ≤ n) :
    iteratedDeriv k (tayPoly f n a) a = iteratedDeriv k f a := by
  have h := (tay_coefficients n (fun j => iteratedDeriv j f a / j !) a).1 k hk
  change iteratedDeriv k
    (fun x => ∑ j ∈ Finset.range (n + 1), iteratedDeriv j f a / j ! * (x - a) ^ j) a = _
  rw [h]
  field_simp

/-- A sum `∑ c_k / k! ⋅ 0^k` is its term `c_0`. -/
theorem tay_sum_zero_pow (c : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), c k / k ! * (0 : ℝ) ^ k = c 0 := by
  rw [Finset.sum_range_succ']
  simp

theorem tayPoly_self (f : ℝ → ℝ) (n : ℕ) (a : ℝ) : tayPoly f n a a = f a := by
  rw [tayPoly]
  simp_rw [sub_self]
  rw [tay_sum_zero_pow (fun k => iteratedDeriv k f a), iteratedDeriv_zero]

/-- Taylor remainder: the Taylor remainder of order `n` of `f` at `a` is the error
`R_n(x) = f(x) - T_n(x)`. -/
@[book "def:taylor-remainder"]
noncomputable def tayRemainder (f : ℝ → ℝ) (n : ℕ) (a x : ℝ) : ℝ :=
  f x - tayPoly f n a x

/-! ### The remainder -/

/-- The derivative in `t` of the Taylor polynomial at the moving point `t`, evaluated at `x`:
`d/dt ∑_{k ≤ n} f^(k)(t)/k! (x - t)^k = f^(n+1)(t)/n! (x - t)^n`. -/
theorem tay_hasDerivAt_moving {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {n : ℕ}
    (hf : ∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) I) (x : ℝ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f s / k ! * (x - s) ^ k)
      (iteratedDeriv (n + 1) f t / n ! * (x - t) ^ n) t := by
  have hd : ∀ k ≤ n, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
    intro k hk
    rw [iteratedDeriv_succ]
    exact ((hf k hk).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  clear hf
  induction n with
  | zero =>
    simpa using hd 0 le_rfl
  | succ n ih =>
    have ih' := ih (fun k hk => hd k (by omega))
    have h2 := ((hd (n + 1) le_rfl).div_const ((n + 1)! : ℝ)).mul
      (((hasDerivAt_id' t).const_sub x).fun_pow (n + 1))
    have h3 := ih'.add h2
    convert h3 using 1
    · funext s
      exact Finset.sum_range_succ _ _
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The Cauchy mean value theorem between two points in either order. -/
theorem tay_cauchy_mvt {F G F' G' : ℝ → ℝ} {a x : ℝ} (hax : x ≠ a)
    (hF : ∀ t ∈ uIcc a x, HasDerivAt F (F' t) t) (hG : ∀ t ∈ uIcc a x, HasDerivAt G (G' t) t) :
    ∃ ξ ∈ uIoo a x, (G x - G a) * F' ξ = (F x - F a) * G' ξ := by
  have hcF : ContinuousOn F (uIcc a x) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hcG : ContinuousOn G (uIcc a x) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hax with h | h
  · obtain ⟨ξ, hξ, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' h
      (hcF.mono Icc_subset_uIcc') (fun t ht => hF t (Icc_subset_uIcc' (Ioo_subset_Icc_self ht)))
      G G' (hcG.mono Icc_subset_uIcc')
      (fun t ht => hG t (Icc_subset_uIcc' (Ioo_subset_Icc_self ht)))
    refine ⟨ξ, by rwa [uIoo_of_gt h], ?_⟩
    linear_combination -e
  · obtain ⟨ξ, hξ, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' h
      (hcF.mono Icc_subset_uIcc) (fun t ht => hF t (Icc_subset_uIcc (Ioo_subset_Icc_self ht)))
      G G' (hcG.mono Icc_subset_uIcc)
      (fun t ht => hG t (Icc_subset_uIcc (Ioo_subset_Icc_self ht)))
    exact ⟨ξ, by rwa [uIoo_of_lt h], e⟩

/-- The common step of the proofs of the Lagrange and the Cauchy forms: for each `G` with a
derivative between `a` and `x` there is a `ξ` strictly between with
`R_n(x) G'(ξ) = (G(x) - G(a)) f^(n+1)(ξ)/n! (x - ξ)^n`. -/
theorem tay_remainder_mvt {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hI' : I.OrdConnected)
    {n : ℕ} (hf : ∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) I) {a x : ℝ} (ha : a ∈ I)
    (hx : x ∈ I) (hax : x ≠ a) {G G' : ℝ → ℝ} (hG : ∀ t ∈ uIcc a x, HasDerivAt G (G' t) t) :
    ∃ ξ ∈ uIoo a x, tayRemainder f n a x * G' ξ =
      (G x - G a) * (iteratedDeriv (n + 1) f ξ / n ! * (x - ξ) ^ n) := by
  have hsub : uIcc a x ⊆ I := hI'.uIcc_subset ha hx
  have hF : ∀ t ∈ uIcc a x, HasDerivAt
      (fun s => f x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f s / k ! * (x - s) ^ k)
      (-(iteratedDeriv (n + 1) f t / n ! * (x - t) ^ n)) t :=
    fun t ht => (tay_hasDerivAt_moving hI hf x (hsub ht)).const_sub (f x)
  obtain ⟨ξ, hξ, e⟩ := tay_cauchy_mvt hax hF hG
  refine ⟨ξ, hξ, ?_⟩
  have hSx : ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x / k ! * (x - x) ^ k = f x := by
    rw [sub_self, tay_sum_zero_pow (fun k => iteratedDeriv k f x), iteratedDeriv_zero]
  rw [hSx] at e
  rw [tayRemainder, tayPoly]
  linear_combination e

/-- Taylor's theorem with the Lagrange remainder: let `f` be `n + 1` times differentiable on an
open interval `I`, and let `a, x ∈ I` with `x ≠ a`. Then there is a `ξ` strictly between `a`
and `x` with `f(x) = T_n(x) + f^(n+1)(ξ)/(n+1)! (x - a)^(n+1)`.

In Lean: an open interval is an open set `I` with `Set.OrdConnected`, and "`f` is `n + 1` times
differentiable on `I`" says that `f^(k)` is differentiable on `I` for each `k ≤ n`. The point
`ξ` lies in `Set.uIoo a x`, the open interval between `a` and `x`. -/
@[book "thm:taylor-lagrange"]
theorem tay_lagrange {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hI' : I.OrdConnected) {n : ℕ}
    (hf : ∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) I) {a x : ℝ} (ha : a ∈ I) (hx : x ∈ I)
    (hax : x ≠ a) :
    ∃ ξ ∈ uIoo a x,
      f x = tayPoly f n a x + iteratedDeriv (n + 1) f ξ / (n + 1)! * (x - a) ^ (n + 1) := by
  obtain ⟨ξ, hξ, e⟩ := tay_remainder_mvt hI hI' hf ha hx hax
    (G := fun t => (x - t) ^ (n + 1)) (G' := fun t => -((n + 1 : ℝ) * (x - t) ^ n))
    (fun t _ => by simpa using ((hasDerivAt_id' t).const_sub x).fun_pow (n + 1))
  refine ⟨ξ, hξ, ?_⟩
  have hξx : x - ξ ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    subst h
    rcases lt_or_gt_of_ne hax with h | h
    · rw [uIoo_of_gt h] at hξ
      exact lt_irrefl _ hξ.1
    · rw [uIoo_of_lt h] at hξ
      exact lt_irrefl _ hξ.2
  have hp : (x - ξ) ^ n ≠ 0 := pow_ne_zero _ hξx
  simp only [sub_self, zero_pow (Nat.succ_ne_zero n), zero_sub] at e
  have e2 : tayRemainder f n a x * (n + 1) =
      (x - a) ^ (n + 1) * (iteratedDeriv (n + 1) f ξ / n !) := by
    refine mul_right_cancel₀ hp ?_
    linear_combination -e
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have e3 : tayRemainder f n a x =
      (x - a) ^ (n + 1) * (iteratedDeriv (n + 1) f ξ / n !) / (n + 1) := by
    rw [eq_div_iff hn1]
    exact e2
  rw [tayRemainder] at e3
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm ((n : ℝ) + 1), ← div_div]
  linear_combination e3

/-- Taylor's theorem with the Cauchy remainder: under the hypotheses of the Lagrange form there
is a `ξ` strictly between `a` and `x` with `R_n(x) = f^(n+1)(ξ)/n! (x - ξ)^n (x - a)`. -/
@[book "thm:taylor-cauchy"]
theorem tay_cauchy {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hI' : I.OrdConnected) {n : ℕ}
    (hf : ∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) I) {a x : ℝ} (ha : a ∈ I) (hx : x ∈ I)
    (hax : x ≠ a) :
    ∃ ξ ∈ uIoo a x,
      tayRemainder f n a x = iteratedDeriv (n + 1) f ξ / n ! * (x - ξ) ^ n * (x - a) := by
  obtain ⟨ξ, hξ, e⟩ := tay_remainder_mvt hI hI' hf ha hx hax (G := id) (G' := fun _ => 1)
    (fun t _ => hasDerivAt_id t)
  refine ⟨ξ, hξ, ?_⟩
  simp only [id] at e
  linear_combination e

/-- The error bound: under the hypotheses of the Lagrange form, let `|f^(n+1)(t)| ≤ M` for all
`t` between `a` and `x`. Then `|f(x) - T_n(x)| ≤ M/(n+1)! |x - a|^(n+1)`. -/
@[book "cor:tay-bound"]
theorem tay_bound {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hI' : I.OrdConnected) {n : ℕ}
    (hf : ∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) I) {a x : ℝ} (ha : a ∈ I) (hx : x ∈ I)
    (hax : x ≠ a) {M : ℝ} (hM : ∀ t ∈ uIcc a x, |iteratedDeriv (n + 1) f t| ≤ M) :
    |f x - tayPoly f n a x| ≤ M / (n + 1)! * |x - a| ^ (n + 1) := by
  obtain ⟨ξ, hξ, e⟩ := tay_lagrange hI hI' hf ha hx hax
  rw [e, add_sub_cancel_left, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  gcongr
  exact hM ξ (uIoo_subset_uIcc_self hξ)

/-! ### Extrema -/

/-- The first part of the second derivative test, with the derivative `L` of `f'` at `c`. -/
theorem tay_strict_min_of_deriv {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {c L : ℝ} (hc : c ∈ I)
    (hf : DifferentiableOn ℝ f I) (h1 : deriv f c = 0) (h2 : HasDerivAt (deriv f) L c)
    (hL : 0 < L) : ∃ δ > 0, ∀ x, 0 < |x - c| → |x - c| < δ → f c < f x := by
  have hs := (hasDerivAt_iff_tendsto_slope.mp h2).eventually (lt_mem_nhds hL)
  rw [eventually_nhdsWithin_iff] at hs
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hs.and (hI.mem_nhds hc))
  have hy : ∀ y, |y - c| < δ → y ∈ I ∧ (y ≠ c → 0 < deriv f y / (y - c)) := by
    intro y hy
    have h := hball (by rwa [Real.dist_eq])
    refine ⟨h.2, fun hyc => ?_⟩
    have h' := h.1 hyc
    rwa [slope_def_field, h1, sub_zero] at h'
  have hdiff : ∀ y, |y - c| < δ → DifferentiableAt ℝ f y :=
    fun y hy' => hf.differentiableAt (hI.mem_nhds (hy y hy').1)
  refine ⟨δ, hδ, fun x hx0 hxδ => ?_⟩
  have hxc : x ≠ c := fun h => by rw [h, sub_self, abs_zero] at hx0; exact lt_irrefl _ hx0
  obtain ⟨hxδ1, hxδ2⟩ := abs_sub_lt_iff.mp hxδ
  rcases lt_or_gt_of_ne hxc with h | h
  · have hin : ∀ t ∈ Icc x c, |t - c| < δ := fun t ht =>
      abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope f h
      (fun t ht => (hdiff t (hin t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hdiff t (hin t (Ioo_subset_Icc_self ht))).differentiableWithinAt)
    have hpos := (hy ξ (hin ξ (Ioo_subset_Icc_self hξ))).2 (ne_of_lt hξ.2)
    have hneg : deriv f ξ < 0 := by
      have h3 : deriv f ξ = deriv f ξ / (ξ - c) * (ξ - c) := by
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_lt hξ.2))]
      rw [h3]
      exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr hξ.2)
    rw [hd, div_neg_iff] at hneg
    rcases hneg with ⟨_, h4⟩ | ⟨h4, _⟩
    · linarith
    · linarith
  · have hin : ∀ t ∈ Icc c x, |t - c| < δ := fun t ht =>
      abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope f h
      (fun t ht => (hdiff t (hin t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hdiff t (hin t (Ioo_subset_Icc_self ht))).differentiableWithinAt)
    have hpos := (hy ξ (hin ξ (Ioo_subset_Icc_self hξ))).2 (ne_of_gt hξ.1)
    have hpos' : 0 < deriv f ξ := by
      have h3 : deriv f ξ = deriv f ξ / (ξ - c) * (ξ - c) := by
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hξ.1))]
      rw [h3]
      exact mul_pos hpos (sub_pos.mpr hξ.1)
    rw [hd, div_pos_iff] at hpos'
    rcases hpos' with ⟨h4, _⟩ | ⟨_, h4⟩
    · linarith
    · linarith

/-- The second derivative test: let `f` be differentiable on an open interval `I` that
contains `c`, let `f'(c) = 0`, and let `f''(c)` exist.
1. If `f''(c) > 0`, then `f` has a strict local minimum at `c`.
2. If `f''(c) < 0`, then `f` has a strict local maximum at `c`.

In Lean: `I` is an open set (the proof does not need that it is an interval), `f''(c)` is
`deriv (deriv f) c` with `deriv f` differentiable at `c`, and a strict local minimum at `c` is a
`δ > 0` with `f(c) < f(x)` for `0 < |x - c| < δ`. -/
@[book "thm:second-derivative-test"]
theorem tay_second_derivative_test {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {c : ℝ} (hc : c ∈ I)
    (hf : DifferentiableOn ℝ f I) (h1 : deriv f c = 0) (h2 : DifferentiableAt ℝ (deriv f) c) :
    (0 < deriv (deriv f) c → ∃ δ > 0, ∀ x, 0 < |x - c| → |x - c| < δ → f c < f x) ∧
    (deriv (deriv f) c < 0 → ∃ δ > 0, ∀ x, 0 < |x - c| → |x - c| < δ → f x < f c) := by
  refine ⟨fun hpos => tay_strict_min_of_deriv hI hc hf h1 h2.hasDerivAt hpos, fun hneg => ?_⟩
  have hd : deriv (fun y => -f y) = fun y => -deriv f y := deriv.neg'
  obtain ⟨δ, hδ, h⟩ := tay_strict_min_of_deriv (f := fun y => -f y) hI hc hf.neg
    (by rw [hd]; simp [h1]) (by rw [hd]; exact h2.hasDerivAt.neg) (neg_pos.mpr hneg)
  exact ⟨δ, hδ, fun x hx0 hxδ => neg_lt_neg_iff.mp (h x hx0 hxδ)⟩

/-! ### Little o and the Peano remainder -/

/-- Little o and big O at a point (little o): let `f` and `g` be defined on a set `D`, and let
`a` be a point such that each interval `(a - r, a + r)` with `r > 0` contains a point of `D`
other than `a`. We say that `f` is little o of `g` as `x → a`, and write `f(x) = o(g(x))`, when
for each `ε > 0` there is a `δ > 0` with `|f(x)| ≤ ε |g(x)|` for all `x ∈ D` with
`0 < |x - a| < δ`.

In Lean: the condition on `a` is the separate predicate `ContLimitPoint D a` of Chapter 5. -/
@[book "def:little-o-at-point"]
def TayLittleO (D : Set ℝ) (f g : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ D, 0 < |x - a| → |x - a| < δ → |f x| ≤ ε * |g x|

/-- Little o and big O at a point (big O): we say that `f` is big O of `g` as `x → a`, and
write `f(x) = O(g(x))`, when there are `C > 0` and `δ > 0` with `|f(x)| ≤ C |g(x)|` for all
`x ∈ D` with `0 < |x - a| < δ`. -/
@[book "def:little-o-at-point"]
def TayBigO (D : Set ℝ) (f g : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ C > 0, ∃ δ > 0, ∀ x ∈ D, 0 < |x - a| → |x - a| < δ → |f x| ≤ C * |g x|

/-- A statement holds eventually along the punctured neighbourhoods of `a` in `D` if and only
if it holds for the `x ∈ D` with `0 < |x - a| < δ`, for some `δ > 0`. -/
theorem tay_eventually_iff (D : Set ℝ) (a : ℝ) (p : ℝ → Prop) :
    (∀ᶠ x in 𝓝[D \ {a}] a, p x) ↔ ∃ δ > 0, ∀ x ∈ D, 0 < |x - a| → |x - a| < δ → p x := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine exists_congr fun δ => and_congr_right fun _ => ⟨fun h x hx h0 hδ => ?_, ?_⟩
  · refine h (by rwa [Real.dist_eq]) ⟨hx, fun e => ?_⟩
    rw [mem_singleton_iff] at e
    rw [e, sub_self, abs_zero] at h0
    exact lt_irrefl _ h0
  · intro h x hd hx
    exact h x hx.1 (abs_pos.mpr (sub_ne_zero.mpr hx.2)) (by rwa [Real.dist_eq] at hd)

/-- Little o of the book is Mathlib's little o along the punctured neighbourhoods of `a`
in `D`. -/
theorem tayLittleO_iff (D : Set ℝ) (f g : ℝ → ℝ) (a : ℝ) :
    TayLittleO D f g a ↔ f =o[𝓝[D \ {a}] a] g := by
  rw [isLittleO_iff]
  simp only [Real.norm_eq_abs, tay_eventually_iff]
  rfl

/-- Big O of the book is Mathlib's big O along the punctured neighbourhoods of `a` in `D`. -/
theorem tayBigO_iff (D : Set ℝ) (f g : ℝ → ℝ) (a : ℝ) :
    TayBigO D f g a ↔ f =O[𝓝[D \ {a}] a] g := by
  rw [isBigO_iff']
  simp only [Real.norm_eq_abs, tay_eventually_iff]
  rfl

/-- `(x - a)^m = o((x - a)^n)` as `x → a` in Mathlib's form, for `m > n`. -/
theorem tay_pow_isLittleO (a : ℝ) {m n : ℕ} (h : n < m) :
    (fun x => (x - a) ^ m) =o[𝓝 a] fun x => (x - a) ^ n := by
  have ht : Tendsto (fun x : ℝ => x - a) (𝓝 a) (𝓝 0) := by
    exact tendsto_sub_nhds_zero_iff.mpr tendsto_id
  exact (isLittleO_pow_pow h).comp_tendsto ht

/-- Rules for little o: let `m` and `n` be natural numbers, and let all statements be for
`x → a`.
1. If `f(x) = o((x - a)^n)` and `g(x) = o((x - a)^n)`, then `f(x) + g(x) = o((x - a)^n)`.
2. If `f(x) = o((x - a)^n)` and `g(x) = O((x - a)^m)`, then `f(x) g(x) = o((x - a)^(m+n))`.
3. If `m > n`, then `(x - a)^m = o((x - a)^n)`, and `f(x) = o((x - a)^m)` implies
   `f(x) = o((x - a)^n)`. -/
@[book "prop:tay-o-rules"]
theorem tay_o_rules (D : Set ℝ) (a : ℝ) (m n : ℕ) :
    (∀ f g : ℝ → ℝ, TayLittleO D f (fun x => (x - a) ^ n) a →
      TayLittleO D g (fun x => (x - a) ^ n) a →
      TayLittleO D (fun x => f x + g x) (fun x => (x - a) ^ n) a) ∧
    (∀ f g : ℝ → ℝ, TayLittleO D f (fun x => (x - a) ^ n) a →
      TayBigO D g (fun x => (x - a) ^ m) a →
      TayLittleO D (fun x => f x * g x) (fun x => (x - a) ^ (m + n)) a) ∧
    (n < m → TayLittleO D (fun x => (x - a) ^ m) (fun x => (x - a) ^ n) a ∧
      ∀ f : ℝ → ℝ, TayLittleO D f (fun x => (x - a) ^ m) a →
        TayLittleO D f (fun x => (x - a) ^ n) a) := by
  simp only [tayLittleO_iff, tayBigO_iff]
  have hp : n < m → (fun x => (x - a) ^ m) =o[𝓝[D \ {a}] a] (fun x => (x - a) ^ n) :=
    fun h => (tay_pow_isLittleO a h).mono nhdsWithin_le_nhds
  refine ⟨fun f g hf hg => hf.add hg, fun f g hf hg => ?_,
    fun h => ⟨hp h, fun f hf => hf.trans (hp h)⟩⟩
  refine (hf.mul_isBigO hg).congr_right fun x => ?_
  rw [← pow_add, add_comm]

/-- The derivative of `T_{n+1}` of `f` is `T_n` of `f'`. -/
theorem tay_hasDerivAt_tayPoly (f : ℝ → ℝ) (n : ℕ) (a t : ℝ) :
    HasDerivAt (fun x => tayPoly f (n + 1) a x) (tayPoly (deriv f) n a t) t := by
  unfold tayPoly
  have h : HasDerivAt
      (fun x => ∑ k ∈ Finset.range (n + 1 + 1), iteratedDeriv k f a / k ! * (x - a) ^ k)
      (∑ k ∈ Finset.range (n + 1 + 1),
        iteratedDeriv k f a / k ! * ((k : ℝ) * (t - a) ^ (k - 1) * 1)) t :=
    HasDerivAt.fun_sum fun k _ => (((hasDerivAt_id' t).sub_const a).fun_pow k).const_mul _
  convert h using 1
  rw [Finset.sum_range_succ' _ (n + 1)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

/-- A function `g` with `g(a) = 0` and `g'(x) = o((x - a)^n)` is `o((x - a)^(n+1))`, by the
mean value theorem. -/
theorem tay_isLittleO_of_deriv {g : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {a : ℝ} (ha : a ∈ I)
    (n : ℕ) (hg : DifferentiableOn ℝ g I) (hga : g a = 0)
    (hd : (fun x => deriv g x) =o[𝓝 a] fun x => (x - a) ^ n) :
    g =o[𝓝 a] fun x => (x - a) ^ (n + 1) := by
  rw [isLittleO_iff] at hd ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hd hε).and (hI.mem_nhds ha))
  filter_upwards [Metric.ball_mem_nhds a hδ] with x hx
  have hsub : uIcc a x ⊆ Metric.ball a δ := by
    rw [Real.ball_eq_Ioo] at hx ⊢
    exact ordConnected_Ioo.uIcc_subset ⟨by linarith, by linarith⟩ hx
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := uIcc a x)
    (C := ε * |x - a| ^ n)
    (fun t ht => hg.differentiableAt (hI.mem_nhds (hball t (hsub ht)).2))
    (fun t ht => by
      have h := (hball t (hsub ht)).1
      simp only [Real.norm_eq_abs, abs_pow] at h ⊢
      exact h.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_left_of_mem_uIcc ht) n) hε.le))
    (convex_uIcc a x) left_mem_uIcc right_mem_uIcc
  rw [hga, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at key
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, pow_succ, ← mul_assoc]
  exact key

/-- The Peano form in Mathlib's language, with `n + 1` in place of the `n` of the book. -/
theorem tay_peano_aux (n : ℕ) : ∀ (f : ℝ → ℝ) {I : Set ℝ}, IsOpen I → ∀ {a : ℝ}, a ∈ I →
    (∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) I) →
    DifferentiableAt ℝ (iteratedDeriv n f) a →
    (fun x => f x - tayPoly f (n + 1) a x) =o[𝓝 a] fun x => (x - a) ^ (n + 1) := by
  induction n with
  | zero =>
    intro f I _ a _ _ hfa
    rw [iteratedDeriv_zero] at hfa
    refine (hasDerivAt_iff_isLittleO.mp hfa.hasDerivAt).congr (fun x => ?_) (fun x => by ring)
    simp [tayPoly, Finset.sum_range_succ]
    ring
  | succ n ih =>
    intro f I hI a ha hf hfa
    have hf' : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k (deriv f)) I := fun k hk => by
      rw [← iteratedDeriv_succ']
      exact hf (k + 1) (by omega)
    have hfa' : DifferentiableAt ℝ (iteratedDeriv n (deriv f)) a := by
      rw [← iteratedDeriv_succ']
      exact hfa
    have hR := ih (deriv f) hI ha hf' hfa'
    have hdiff : DifferentiableOn ℝ f I := by simpa using hf 0 (by omega)
    refine tay_isLittleO_of_deriv hI ha (n + 1) ?_ ?_ ?_
    · exact hdiff.sub fun t _ => (tay_hasDerivAt_tayPoly f (n + 1) a t).differentiableAt
        |>.differentiableWithinAt
    · simp only [tayPoly_self, sub_self]
    · refine hR.congr' ?_ EventuallyEq.rfl
      filter_upwards [hI.mem_nhds ha] with t ht
      exact (((hdiff.differentiableAt (hI.mem_nhds ht)).hasDerivAt).sub
        (tay_hasDerivAt_tayPoly f (n + 1) a t)).deriv.symm

/-- Taylor's theorem with the Peano remainder: let `n ≥ 1`, let `f` be `n - 1` times
differentiable on an open interval `I` that contains `a`, and let `f^(n)(a)` exist. Then
`f(x) = T_n(x) + o((x - a)^n)` as `x → a`.

In Lean: `I` is an open set that contains `a`. "`f` is `n - 1` times differentiable on `I`"
says that `f^(k)` is differentiable on `I` for each `k < n - 1`, and "`f^(n)(a)` exists" says
that `f^(n-1)` is differentiable at `a`. The conclusion is `f(x) - T_n(x) = o((x - a)^n)` on
the domain `I`. -/
@[book "thm:taylor-peano"]
theorem tay_peano {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {a : ℝ} (ha : a ∈ I) {n : ℕ}
    (hn : 1 ≤ n) (hf : ∀ k < n - 1, DifferentiableOn ℝ (iteratedDeriv k f) I)
    (hfa : DifferentiableAt ℝ (iteratedDeriv (n - 1) f) a) :
    TayLittleO I (fun x => f x - tayPoly f n a x) (fun x => (x - a) ^ n) a := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hf hfa
  rw [tayLittleO_iff]
  exact (tay_peano_aux m f hI ha hf hfa).mono nhdsWithin_le_nhds

/-- A polynomial `r` of degree at most `n` with `r(x) = o((x - a)^n)` as `x → a` is 0. -/
theorem tay_poly_eq_zero {D : Set ℝ} {a : ℝ} {n : ℕ} {r : ℝ[X]} (hD : ContLimitPoint D a)
    (hr : r.natDegree ≤ n) (ho : (fun x => r.eval x) =o[𝓝[D \ {a}] a] fun x => (x - a) ^ n) :
    r = 0 := by
  by_contra h0
  have hfac := Polynomial.pow_mul_divByMonic_rootMultiplicity_eq r a
  have hs := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero a h0
  set m := r.rootMultiplicity a
  set s := r /ₘ (Polynomial.X - Polynomial.C a) ^ m
  have hm : m ≤ n := by
    have h := Polynomial.natDegree_le_of_dvd ⟨s, hfac.symm⟩ h0
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h
    omega
  have : (𝓝[D \ {a}] a).NeBot := (contLimitPoint_iff D a).mp hD
  have hc : Tendsto (fun x => (x - a) ^ (n - m)) (𝓝[D \ {a}] a) (𝓝 ((a - a) ^ (n - m))) :=
    (((continuous_id.sub continuous_const).pow _).tendsto a).mono_left nhdsWithin_le_nhds
  have h2 := ho.tendsto_div_nhds_zero.mul hc
  rw [zero_mul] at h2
  have h3 : Tendsto (fun x => s.eval x) (𝓝[D \ {a}] a) (𝓝 (s.eval a)) :=
    (s.continuous.tendsto a).mono_left nhdsWithin_le_nhds
  have h4 : (fun x => r.eval x / (x - a) ^ n * (x - a) ^ (n - m)) =ᶠ[𝓝[D \ {a}] a]
      fun x => s.eval x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr hx.2
    have hpow : (x - a) ^ n = (x - a) ^ (n - m) * (x - a) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [← hfac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, hpow]
    field_simp
  exact hs (tendsto_nhds_unique (h2.congr' h4) h3).symm

/-- Uniqueness of the Taylor polynomial: let `p` and `q` be polynomials of degree at most `n`
with `p(x) - q(x) = o((x - a)^n)` as `x → a`. Then `p = q`. In particular, if `f` satisfies the
hypotheses of the Peano form and `f(x) = p(x) + o((x - a)^n)`, then `p = T_n`.

In Lean: in the first part the little o is on a domain `D` with the condition
`ContLimitPoint D a`; in the second part it is on the open set `I` of the Peano form, and `T_n`
is the polynomial `tayPolynomial f n a`. -/
@[book "prop:taylor-uniqueness"]
theorem tay_uniqueness (n : ℕ) (a : ℝ) :
    (∀ (D : Set ℝ) (p q : ℝ[X]), ContLimitPoint D a → p.natDegree ≤ n → q.natDegree ≤ n →
      TayLittleO D (fun x => p.eval x - q.eval x) (fun x => (x - a) ^ n) a → p = q) ∧
    (∀ (f : ℝ → ℝ) (I : Set ℝ) (p : ℝ[X]), IsOpen I → a ∈ I → 1 ≤ n →
      (∀ k < n - 1, DifferentiableOn ℝ (iteratedDeriv k f) I) →
      DifferentiableAt ℝ (iteratedDeriv (n - 1) f) a → p.natDegree ≤ n →
      TayLittleO I (fun x => f x - p.eval x) (fun x => (x - a) ^ n) a →
      p = tayPolynomial f n a) := by
  have part1 : ∀ (D : Set ℝ) (p q : ℝ[X]), ContLimitPoint D a → p.natDegree ≤ n →
      q.natDegree ≤ n →
      TayLittleO D (fun x => p.eval x - q.eval x) (fun x => (x - a) ^ n) a → p = q := by
    intro D p q hD hp hq ho
    rw [tayLittleO_iff] at ho
    refine sub_eq_zero.mp (tay_poly_eq_zero (n := n) hD ?_ ?_)
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le hp hq)
    · simpa only [Polynomial.eval_sub] using ho
  refine ⟨part1, fun f I p hI ha hn hf hfa hp ho => ?_⟩
  have hT := tay_peano hI ha hn hf hfa
  have hD : ContLimitPoint I a := by
    rw [contLimitPoint_iff, sdiff_eq,
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hI.mem_nhds ha))]
    infer_instance
  refine part1 I p _ hD hp (tayPolynomial_natDegree_le f n a) ?_
  rw [tayLittleO_iff] at hT ho ⊢
  refine (hT.sub ho).congr_left fun x => ?_
  rw [tayPolynomial_eval]
  ring

/-! ### A flat function -/

/-- The exponential beats each power: for each `m ≥ 0` and each real `x ≠ 0`,
`exp(-1/x²) < m! x^(2m)`. -/
@[book "lem:tay-exp-small"]
theorem tay_exp_small (m : ℕ) {x : ℝ} (hx : x ≠ 0) : Real.exp (-1 / x ^ 2) < m ! * x ^ (2 * m) := by
  have hx2 : 0 < x ^ 2 := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / x ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have key : s ^ m / m ! < Real.exp s := by
    have h := Real.sum_le_exp_of_nonneg hs0.le (m + 2)
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
    have h0 : 0 ≤ ∑ i ∈ Finset.range m, s ^ i / i ! :=
      Finset.sum_nonneg fun i _ => by positivity
    have h1 : 0 < s ^ (m + 1) / (m + 1)! := by positivity
    linarith
  have hpos : 0 < s ^ m / m ! := by positivity
  have e1 : Real.exp (-1 / x ^ 2) = (Real.exp s)⁻¹ := by rw [← Real.exp_neg, hs, neg_div]
  have e2 : (m ! : ℝ) * x ^ (2 * m) = (s ^ m / m !)⁻¹ := by
    rw [hs, pow_mul]
    field_simp
    rw [← mul_pow, mul_one_div_cancel hx2.ne', one_pow]
  rw [e1, e2]
  exact inv_strictAnti₀ hpos key

end Math3.N1
