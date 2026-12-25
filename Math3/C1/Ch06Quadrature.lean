/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial
import Math3.Core
import Math3.C1.Ch03Interpolation

/-!
# C1 Chapter 6: Numerical Differentiation and Quadrature

The statements of Chapter 6 of C1 Numerical Analysis. A quadrature rule with nodes `x` and
weights `w` is `qdrRule x w f = ∑ j, w j * f (x j)`. The chapter states the finite difference
formulas and their truncation errors, the best step of the central difference, the complex step
derivative, the degree of exactness and the interpolatory rules, the Newton-Cotes formulas, the
Peano kernel, the Bernoulli polynomials (Mathlib's `Polynomial.bernoulli`), the Gauss rules with
their exactness and their positive weights, the Clenshaw-Curtis rule and adaptive Simpson
quadrature.

These statements are not stated here: the Peano kernel theorem `thm:qdr-peano`, the
Euler-Maclaurin formula `thm:qdr-euler-maclaurin`, the error of Gauss rules
`thm:qdr-gauss-error`, the convergence of Gauss rules `thm:qdr-gauss-convergence`, the
Golub-Welsch method `prop:qdr-golub-welsch`, and the Clenshaw-Curtis weights
`prop:qdr-clenshaw-curtis-weights`.
-/

namespace Math3.C1

open Polynomial Finset MeasureTheory Set Asymptotics

/-! ### Finite differences -/

/-- The finite difference formula (`def:qdr-finite-difference`) with the stencil `j` and the
coefficients `c` for the derivative of order `k`: `D_h f(x) = h^{-k} ∑ i, c_i f(x + j_i h)`. -/
@[book "def:qdr-finite-difference"]
noncomputable def qdrFiniteDiff {r : ℕ} (k : ℕ) (j : Fin (r + 1) → ℤ) (c : Fin (r + 1) → ℝ)
    (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (∑ i, c i * f (x + j i * h)) / h ^ k

/-- The formula has the order `p`: its error is `O(h ^ p)` as `h → 0` for every smooth `f`. -/
def QdrFiniteDiffOrder {r : ℕ} (k : ℕ) (j : Fin (r + 1) → ℤ) (c : Fin (r + 1) → ℝ) (p : ℕ) :
    Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ x : ℝ,
    (fun h => qdrFiniteDiff k j c f x h - iteratedDeriv k f x) =O[nhdsWithin 0 {0}ᶜ]
      fun h => h ^ p

/-- Taylor's theorem with the Lagrange remainder, with the derivatives of `f` on `ℝ`. -/
theorem qdr_taylor {f : ℝ → ℝ} (n : ℕ) (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f) {x₀ x : ℝ}
    (hx : x₀ ≠ x) :
    ∃ ξ ∈ uIoo x₀ x, f x = ∑ k ∈ range (n + 1), iteratedDeriv k f x₀ * (x - x₀) ^ k / k.factorial +
      iteratedDeriv (n + 1) f ξ * (x - x₀) ^ (n + 1) / (n + 1).factorial := by
  obtain ⟨ξ, hξ, h⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv hx (by exact_mod_cast hf.contDiffOn)
  refine ⟨ξ, hξ, ?_⟩
  rw [taylor_within_apply] at h
  have hs : ∑ k ∈ range (n + 1), ((k.factorial : ℝ)⁻¹ * (x - x₀) ^ k) •
      iteratedDerivWithin k f (uIcc x₀ x) x₀ =
      ∑ k ∈ range (n + 1), iteratedDeriv k f x₀ * (x - x₀) ^ k / k.factorial := by
    refine sum_congr rfl fun k hk => ?_
    have hk' : (k : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hk)).trans (Nat.le_succ n)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      (hf.of_le hk').contDiffAt left_mem_uIcc, smul_eq_mul]
    ring
  rw [hs] at h
  linarith

/-- The middle value of two values of a continuous function is a value between them. -/
theorem qdr_mid_value {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} :
    ∃ ξ ∈ uIcc a b, g ξ = (g a + g b) / 2 := by
  have hm : (g a + g b) / 2 ∈ uIcc (g a) (g b) := by
    rcases le_total (g a) (g b) with h | h
    · rw [uIcc_of_le h]; exact ⟨by linarith, by linarith⟩
    · rw [uIcc_of_ge h]; exact ⟨by linarith, by linarith⟩
  obtain ⟨ξ, hξ, h⟩ := intermediate_value_uIcc hg.continuousOn hm
  exact ⟨ξ, hξ, h⟩

/-- A point between a point of `(x - h, x)` and a point of `(x, x + h)` lies in
`(x - h, x + h)`. -/
theorem qdr_uIcc_sub {x h a b : ℝ} (ha : a ∈ Ioo x (x + h)) (hb : b ∈ Ioo (x - h) x) :
    uIcc a b ⊆ Ioo (x - h) (x + h) := by
  rw [Set.uIcc_of_ge (by linarith [ha.1, hb.2])]
  intro t ht
  exact ⟨by linarith [ht.1, ha.2, hb.1], by linarith [ht.2, ha.2, hb.1]⟩

/-- The truncation errors of the differences (`prop:qdr-central-error`): the forward difference
has the error `(h/2) f''(ξ)`, the central difference `(h²/6) f'''(ξ)`, and the second difference
`(h²/12) f''''(ξ)`.

In Lean `f` is `C^k` on all of `ℝ` and `h > 0`.

Partial: The case of a function that is `C^k` only on an interval that holds `[x - h, x + h]` is
left out. -/
@[book "prop:qdr-central-error"]
theorem qdr_central_error {f : ℝ → ℝ} {x h : ℝ} (hh : 0 < h) :
    (ContDiff ℝ 2 f → ∃ ξ ∈ Ioo x (x + h),
      (f (x + h) - f x) / h - deriv f x = h / 2 * iteratedDeriv 2 f ξ) ∧
    (ContDiff ℝ 3 f → ∃ ξ ∈ Ioo (x - h) (x + h),
      (f (x + h) - f (x - h)) / (2 * h) - deriv f x = h ^ 2 / 6 * iteratedDeriv 3 f ξ) ∧
    (ContDiff ℝ 4 f → ∃ ξ ∈ Ioo (x - h) (x + h),
      (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 - iteratedDeriv 2 f x =
        h ^ 2 / 12 * iteratedDeriv 4 f ξ) := by
  have hne1 : x ≠ x + h := by linarith
  have hne2 : x ≠ x - h := by linarith
  have hu1 : uIoo x (x + h) = Ioo x (x + h) := uIoo_of_le (by linarith)
  have hu2 : uIoo x (x - h) = Ioo (x - h) x := uIoo_of_ge (by linarith)
  have hh0 : h ≠ 0 := hh.ne'
  refine ⟨fun hf => ?_, fun hf => ?_, fun hf => ?_⟩
  · obtain ⟨ξ, hξ, e⟩ := qdr_taylor 1 hf hne1
    rw [hu1] at hξ
    refine ⟨ξ, hξ, ?_⟩
    have e' : f (x + h) = f x + deriv f x * h + iteratedDeriv 2 f ξ * h ^ 2 / 2 := by
      rw [e]; norm_num [sum_range_succ, Nat.factorial]
    rw [e']
    field_simp
    ring
  · obtain ⟨a, ha, ea⟩ := qdr_taylor 2 hf hne1
    obtain ⟨b, hb, eb⟩ := qdr_taylor 2 hf hne2
    rw [hu1] at ha
    rw [hu2] at hb
    obtain ⟨ξ, hξ, eξ⟩ := qdr_mid_value (g := iteratedDeriv 3 f)
      (hf.continuous_iteratedDeriv' 3) (a := a) (b := b)
    refine ⟨ξ, qdr_uIcc_sub ha hb hξ, ?_⟩
    have ea' : f (x + h) = f x + deriv f x * h + iteratedDeriv 2 f x * h ^ 2 / 2 +
        iteratedDeriv 3 f a * h ^ 3 / 6 := by
      rw [ea]; norm_num [sum_range_succ, Nat.factorial]
    have eb' : f (x - h) = f x - deriv f x * h + iteratedDeriv 2 f x * h ^ 2 / 2 -
        iteratedDeriv 3 f b * h ^ 3 / 6 := by
      rw [eb]; norm_num [sum_range_succ, Nat.factorial]
      ring
    rw [ea', eb', eξ]
    field_simp
    ring
  · obtain ⟨a, ha, ea⟩ := qdr_taylor 3 hf hne1
    obtain ⟨b, hb, eb⟩ := qdr_taylor 3 hf hne2
    rw [hu1] at ha
    rw [hu2] at hb
    obtain ⟨ξ, hξ, eξ⟩ := qdr_mid_value (g := iteratedDeriv 4 f)
      (hf.continuous_iteratedDeriv' 4) (a := a) (b := b)
    refine ⟨ξ, qdr_uIcc_sub ha hb hξ, ?_⟩
    have ea' : f (x + h) = f x + deriv f x * h + iteratedDeriv 2 f x * h ^ 2 / 2 +
        iteratedDeriv 3 f x * h ^ 3 / 6 + iteratedDeriv 4 f a * h ^ 4 / 24 := by
      rw [ea]; norm_num [sum_range_succ, Nat.factorial]
    have eb' : f (x - h) = f x - deriv f x * h + iteratedDeriv 2 f x * h ^ 2 / 2 -
        iteratedDeriv 3 f x * h ^ 3 / 6 + iteratedDeriv 4 f b * h ^ 4 / 24 := by
      rw [eb]; norm_num [sum_range_succ, Nat.factorial]
      ring
    rw [ea', eb', eξ]
    field_simp
    ring

/-- The error of the computed central difference: with `|f| ≤ M₀`, `|f'''| ≤ M₃` and relative
errors at most `ε` in the two values, the computed central difference is within
`M₃ h² / 6 + ε M₀ / h` of `f'(x)`. -/
theorem qdr_best_step {f : ℝ → ℝ} {x h M₀ M₃ ε δp δm : ℝ} (hh : 0 < h) (hf : ContDiff ℝ 3 f)
    (h3 : ∀ t ∈ Ioo (x - h) (x + h), |iteratedDeriv 3 f t| ≤ M₃)
    (h0p : |f (x + h)| ≤ M₀) (h0m : |f (x - h)| ≤ M₀) (hδp : |δp| ≤ ε) (hδm : |δm| ≤ ε) :
    |(f (x + h) * (1 + δp) - f (x - h) * (1 + δm)) / (2 * h) - deriv f x| ≤
      M₃ * h ^ 2 / 6 + ε * M₀ / h := by
  obtain ⟨ξ, hξ, e⟩ := (qdr_central_error (f := f) (x := x) hh).2.1 hf
  have ht : |(f (x + h) - f (x - h)) / (2 * h) - deriv f x| ≤ M₃ * h ^ 2 / 6 := by
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < h ^ 2 / 6)]
    have := h3 ξ hξ
    calc h ^ 2 / 6 * |iteratedDeriv 3 f ξ| ≤ h ^ 2 / 6 * M₃ := by gcongr
      _ = M₃ * h ^ 2 / 6 := by ring
  have hr : |(f (x + h) * δp - f (x - h) * δm) / (2 * h)| ≤ ε * M₀ / h := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * h), div_le_div_iff₀ (by positivity) hh]
    have e1 : |f (x + h) * δp| ≤ M₀ * ε := by
      rw [abs_mul]; exact mul_le_mul h0p hδp (abs_nonneg _) ((abs_nonneg _).trans h0p)
    have e2 : |f (x - h) * δm| ≤ M₀ * ε := by
      rw [abs_mul]; exact mul_le_mul h0m hδm (abs_nonneg _) ((abs_nonneg _).trans h0m)
    have e3 := abs_sub (f (x + h) * δp) (f (x - h) * δm)
    nlinarith
  have hsplit : (f (x + h) * (1 + δp) - f (x - h) * (1 + δm)) / (2 * h) - deriv f x =
      ((f (x + h) - f (x - h)) / (2 * h) - deriv f x) +
        (f (x + h) * δp - f (x - h) * δm) / (2 * h) := by
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add ht hr)

/-- The bound `M₃ h² / 6 + ε M₀ / h` of `prop:qdr-best-step` is least at
`h_* = (3 ε M₀ / M₃)^{1/3}`, where it equals `(3/2) ε M₀ / h_*`. -/
theorem qdr_best_step_min {M₀ M₃ ε : ℝ} (h0 : 0 < M₀) (h3 : 0 < M₃) (hε : 0 < ε) :
    let s := (3 * ε * M₀ / M₃) ^ (1 / 3 : ℝ)
    M₃ * s ^ 2 / 6 + ε * M₀ / s = 3 / 2 * (ε * M₀ / s) ∧
      ∀ h > 0, M₃ * s ^ 2 / 6 + ε * M₀ / s ≤ M₃ * h ^ 2 / 6 + ε * M₀ / h := by
  intro s
  have ha : 0 < 3 * ε * M₀ / M₃ := by positivity
  have hs : 0 < s := Real.rpow_pos_of_pos ha _
  have hs0 : s ≠ 0 := hs.ne'
  have hs3 : s ^ 3 = 3 * ε * M₀ / M₃ := by
    change ((3 * ε * M₀ / M₃) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
  have e : ε * M₀ = M₃ * s ^ 3 / 3 := by
    rw [hs3]; field_simp
  refine ⟨?_, fun h hh => ?_⟩
  · rw [e]; field_simp; ring
  · have hh0 : h ≠ 0 := hh.ne'
    have key : M₃ * h ^ 2 / 6 + ε * M₀ / h - (M₃ * s ^ 2 / 6 + ε * M₀ / s) =
        M₃ * (h - s) ^ 2 * (h + 2 * s) / (6 * h) := by
      rw [e]; field_simp; ring
    have : 0 ≤ M₃ * (h - s) ^ 2 * (h + 2 * s) / (6 * h) :=
      div_nonneg (mul_nonneg (mul_nonneg h3.le (sq_nonneg _)) (by linarith)) (by linarith)
    linarith

/-- **Proposition (the best step).** Let `|f| ≤ M₀` and `|f'''| ≤ M₃` near `x`, let `x ± h` be
floating point numbers, and let the computed values satisfy `f̂(x ± h) = f(x ± h)(1 + δ_±)` with
`|δ_±| ≤ ε`. If the subtraction and the division are done exactly, the computed central
difference `D̂` satisfies `|D̂ - f'(x)| ≤ M₃ h² / 6 + ε M₀ / h`. The bound is smallest for
`h_* = (3 ε M₀ / M₃)^{1/3}`, where it equals `(3/2) ε M₀ / h_*`, which is of the order `ε^{2/3}`.

In Lean: `f` is `C³` on all of `ℝ`, the bound on `f` holds at `x ± h`, and the bound on `f'''`
holds on `(x - h, x + h)`. The numbers `M₀`, `M₃` and `ε` are positive, and the computed central
difference is `(f(x + h)(1 + δ_+) - f(x - h)(1 + δ_-)) / (2h)`.

Partial: The case of a function that is `C³` only near `x` is left out, and so is the order
`ε^{2/3}` of the smallest value. -/
@[book "prop:qdr-best-step"]
theorem qdr_best_step_book {f : ℝ → ℝ} {x M₀ M₃ ε : ℝ} (hf : ContDiff ℝ 3 f) (h0 : 0 < M₀)
    (h3 : 0 < M₃) (hε : 0 < ε) :
    (∀ h δp δm : ℝ, 0 < h → (∀ t ∈ Ioo (x - h) (x + h), |iteratedDeriv 3 f t| ≤ M₃) →
      |f (x + h)| ≤ M₀ → |f (x - h)| ≤ M₀ → |δp| ≤ ε → |δm| ≤ ε →
      |(f (x + h) * (1 + δp) - f (x - h) * (1 + δm)) / (2 * h) - deriv f x| ≤
        M₃ * h ^ 2 / 6 + ε * M₀ / h) ∧
    let s := (3 * ε * M₀ / M₃) ^ (1 / 3 : ℝ)
    M₃ * s ^ 2 / 6 + ε * M₀ / s = 3 / 2 * (ε * M₀ / s) ∧
      ∀ h > 0, M₃ * s ^ 2 / 6 + ε * M₀ / s ≤ M₃ * h ^ 2 / 6 + ε * M₀ / h :=
  ⟨fun _ _ _ hh h3' h0p h0m hδp hδm => qdr_best_step hh hf h3' h0p h0m hδp hδm,
    qdr_best_step_min h0 h3 hε⟩

/-- The complex step derivative (`def:qdr-complex-step`): `Im f(x + ih) / h`. -/
@[book "def:qdr-complex-step"]
noncomputable def qdrComplexStep (f : ℂ → ℂ) (x h : ℝ) : ℝ :=
  (f (x + h * Complex.I)).im / h

/-! ### Interpolatory rules -/

/-- The quadrature rule with the nodes `x` and the weights `w`: `Q(f) = ∑ j, w_j f(x_j)`. -/
def qdrRule {n : ℕ} (x w : Fin n → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ j, w j * f (x j)

/-- The rule is exact for every polynomial of degree at most `d` on `[a, b]`. -/
def QdrExactUpTo (a b : ℝ) {n : ℕ} (x w : Fin n → ℝ) (d : ℕ) : Prop :=
  ∀ p : ℝ[X], p.natDegree ≤ d → qdrRule x w (fun t => p.eval t) = ∫ t in a..b, p.eval t

/-- The degree of exactness (`def:qdr-degree-exactness`) of the rule is `d`: it is exact for the
polynomials of degree at most `d`, but not for all of degree at most `d + 1`. -/
@[book "def:qdr-degree-exactness"]
def QdrDegreeOfExactness (a b : ℝ) {n : ℕ} (x w : Fin n → ℝ) (d : ℕ) : Prop :=
  QdrExactUpTo a b x w d ∧ ¬ QdrExactUpTo a b x w (d + 1)

/-- With the weights `w_j = ∫ ω ℓ_j`, the rule integrates `ω p` exactly for every polynomial `p`
of degree less than the number of nodes. -/
theorem qdr_rule_interp {a b : ℝ} (ω : ℝ → ℝ) (hω : IntervalIntegrable ω volume a b) {n : ℕ}
    {x : Fin n → ℝ} (hx : Function.Injective x) {w : Fin n → ℝ}
    (hw : ∀ j, w j = ∫ t in a..b, ω t * (Lagrange.basis univ x j).eval t) {p : ℝ[X]}
    (hp : p.degree < n) :
    qdrRule x w (fun t => p.eval t) = ∫ t in a..b, ω t * p.eval t := by
  have hcard : p.degree < #(univ : Finset (Fin n)) := by
    rw [card_univ, Fintype.card_fin]; exact hp
  have hp' := Lagrange.eq_interpolate (s := univ) hx.injOn hcard
  have hev : ∀ t, p.eval t = ∑ j, p.eval (x j) * (Lagrange.basis univ x j).eval t := by
    intro t
    conv_lhs => rw [hp']
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    simp only [eval_mul, eval_C]
  calc qdrRule x w (fun t => p.eval t)
      = ∑ j, p.eval (x j) * ∫ t in a..b, ω t * (Lagrange.basis univ x j).eval t := by
        unfold qdrRule
        refine sum_congr rfl fun j _ => ?_
        rw [hw j]
        ring
    _ = ∫ t in a..b, ∑ j, p.eval (x j) * (ω t * (Lagrange.basis univ x j).eval t) := by
        rw [intervalIntegral.integral_finsetSum]
        · refine sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_const_mul]
        · intro j _
          exact (hω.mul_continuousOn (Polynomial.continuousOn _)).const_mul _
    _ = ∫ t in a..b, ω t * p.eval t := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hev t, Finset.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        ring

/-- Interpolatory rules (`prop:qdr-interpolatory`): a rule with `n + 1` distinct nodes has degree
of exactness at least `n` exactly when its weights are `w_j = ∫_a^b ℓ_j`. -/
@[book "prop:qdr-interpolatory"]
theorem qdr_interpolatory (a b : ℝ) {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (w : Fin (n + 1) → ℝ) :
    QdrExactUpTo a b x w n ↔ ∀ j, w j = ∫ t in a..b, (Lagrange.basis univ x j).eval t := by
  constructor
  · intro h j
    have hd : (Lagrange.basis univ x j).natDegree ≤ n := by
      rw [Lagrange.natDegree_basis hx.injOn (mem_univ j), card_univ, Fintype.card_fin]
      omega
    rw [← h _ hd]
    unfold qdrRule
    beta_reduce
    rw [Finset.sum_eq_single j]
    · rw [Lagrange.eval_basis_self hx.injOn (mem_univ j), mul_one]
    · intro i _ hij
      rw [Lagrange.eval_basis_of_ne (Ne.symm hij) (mem_univ i), mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro hw p hp
    have hdeg : p.degree < ↑(n + 1) :=
      degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
    have := qdr_rule_interp (fun _ => 1) intervalIntegrable_const hx (w := w)
      (by simpa only [one_mul] using hw) hdeg
    simpa only [one_mul] using this

/-- The closed Newton-Cotes formula (`def:qdr-newton-cotes`) with the `n + 1` nodes
`a + j h`, `h = (b - a) / n`: the interpolatory rule with the weights `∫_a^b ℓ_j`. -/
@[book "def:qdr-newton-cotes"]
noncomputable def qdrNewtonCotes (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  let x : Fin (n + 1) → ℝ := fun j => a + j * ((b - a) / n)
  qdrRule x (fun j => ∫ t in a..b, (Lagrange.basis univ x j).eval t) f

/-- The open Newton-Cotes formula with the inner nodes `a + j h`, `j = 1, ..., n - 1`. -/
noncomputable def qdrNewtonCotesOpen (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  let x : Fin (n - 1) → ℝ := fun j => a + (j + 1 : ℕ) * ((b - a) / n)
  qdrRule x (fun j => ∫ t in a..b, (Lagrange.basis univ x j).eval t) f

/-! ### The Peano kernel and the Bernoulli polynomials -/

/-- The Peano kernel (`def:qdr-peano-kernel`) of order `m` of the error functional `E`:
`K(t) = E(x ↦ (x - t)₊^m) / m!`. -/
@[book "def:qdr-peano-kernel"]
noncomputable def qdrPeanoKernel (E : (ℝ → ℝ) → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  E (fun x => max (x - t) 0 ^ m) / m.factorial

/-- The Bernoulli polynomials (`def:qdr-bernoulli`) with real coefficients: Mathlib's
`Polynomial.bernoulli`. -/
@[book "def:qdr-bernoulli"]
noncomputable def qdrBernoulli (k : ℕ) : ℝ[X] :=
  (Polynomial.bernoulli k).map (algebraMap ℚ ℝ)

theorem qdrBernoulli_zero : qdrBernoulli 0 = 1 := by
  simp [qdrBernoulli]

/-- `B_{k+1}' = (k + 1) B_k`. -/
theorem qdrBernoulli_derivative (k : ℕ) :
    derivative (qdrBernoulli (k + 1)) = (k + 1 : ℝ[X]) * qdrBernoulli k := by
  rw [qdrBernoulli, derivative_map, derivative_bernoulli_add_one, Polynomial.map_mul,
    qdrBernoulli]
  simp

/-- The Bernoulli numbers are the values at `0`. -/
theorem qdrBernoulli_eval_zero (k : ℕ) : (qdrBernoulli k).eval 0 = (_root_.bernoulli k : ℝ) := by
  rw [qdrBernoulli, eval_zero_map, Polynomial.bernoulli_eval_zero]
  exact eq_ratCast _ _

/-- `∫_0^1 B_k = 0` for `k ≥ 1`. -/
theorem qdrBernoulli_integral (k : ℕ) (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..1, (qdrBernoulli k).eval t = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hd : ∀ t, HasDerivAt (fun t => (qdrBernoulli (j + 2)).eval t / (j + 2 : ℝ))
      ((qdrBernoulli (j + 1)).eval t) t := by
    intro t
    have h := (Polynomial.hasDerivAt (qdrBernoulli (j + 2)) t).div_const (j + 2 : ℝ)
    convert h using 1
    rw [show j + 2 = j + 1 + 1 by ring, qdrBernoulli_derivative, eval_mul]
    have : (j + 1 + 1 : ℝ) ≠ 0 := by positivity
    simp only [eval_add, eval_natCast, eval_one]
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((Polynomial.continuous (qdrBernoulli (j + 1))).intervalIntegrable _ _)]
  rw [qdrBernoulli, eval_one_map, eval_zero_map, Polynomial.bernoulli_eval_one,
    Polynomial.bernoulli_eval_zero, ←
    bernoulli_eq_bernoulli'_of_ne_one (n := j + 2) (by omega)]
  ring

/-! ### Gauss rules -/

/-- The Gauss rule (`def:qdr-gauss`) with `n` nodes for the weight `ω` on `[a, b]`: the nodes are
distinct, the nodal polynomial `∏ (X - x_j)` is orthogonal for `ω` to every polynomial of lower
degree (so it is the monic orthogonal polynomial `p_n` and the nodes are its zeros), and the
weights are those of the interpolatory rule, `w_j = ∫ ω ℓ_j`. -/
@[book "def:qdr-gauss"]
def QdrGauss (ω : ℝ → ℝ) (a b : ℝ) {n : ℕ} (x w : Fin n → ℝ) : Prop :=
  Function.Injective x ∧
  (∀ q : ℝ[X], q.degree < n →
    ∫ t in a..b, ω t * ((Lagrange.nodal univ x).eval t * q.eval t) = 0) ∧
  ∀ j, w j = ∫ t in a..b, ω t * (Lagrange.basis univ x j).eval t

/-- The exactness of Gauss rules (`thm:qdr-gauss-exact`): the Gauss rule with `n` nodes is exact
for every polynomial of degree at most `2 n - 1`. -/
@[book "thm:qdr-gauss-exact"]
theorem qdr_gauss_exact {ω : ℝ → ℝ} {a b : ℝ} {n : ℕ} {x w : Fin n → ℝ}
    (hω : IntervalIntegrable ω volume a b) (hG : QdrGauss ω a b x w) {p : ℝ[X]}
    (hp : p.degree < ↑(2 * n)) :
    qdrRule x w (fun t => p.eval t) = ∫ t in a..b, ω t * p.eval t := by
  obtain ⟨hx, horth, hw⟩ := hG
  have hPm : (Lagrange.nodal (univ : Finset (Fin n)) x).Monic := Lagrange.nodal_monic
  have hPd : (Lagrange.nodal (univ : Finset (Fin n)) x).natDegree = n := by
    rw [Lagrange.natDegree_nodal, card_univ, Fintype.card_fin]
  set P := Lagrange.nodal (univ : Finset (Fin n)) x with hPdef
  have hr : (p %ₘ P).degree < n := by
    have := degree_modByMonic_lt p hPm
    rwa [degree_eq_natDegree hPm.ne_zero, hPd] at this
  have hq : (p /ₘ P).degree < n := by
    rcases eq_or_ne p 0 with h0 | h0
    · rw [h0, zero_divByMonic, degree_zero]
      exact WithBot.bot_lt_coe n
    · have h1 : p.natDegree < 2 * n := (natDegree_lt_iff_degree_lt h0).mpr hp
      have h2 : (p /ₘ P).natDegree < n := by
        rw [natDegree_divByMonic p hPm, hPd]
        omega
      exact degree_le_natDegree.trans_lt (by exact_mod_cast h2)
  have hsplit : ∀ t, p.eval t = P.eval t * (p /ₘ P).eval t + (p %ₘ P).eval t := by
    intro t
    conv_lhs => rw [← modByMonic_add_div p P]
    rw [eval_add, eval_mul]
    ring
  have hP0 : ∀ j, P.eval (x j) = 0 := fun j => Lagrange.eval_nodal_at_node (mem_univ j)
  have hint1 : IntervalIntegrable (fun t => ω t * (P.eval t * (p /ₘ P).eval t)) volume a b :=
    hω.mul_continuousOn ((Polynomial.continuousOn P).mul (Polynomial.continuousOn (p /ₘ P)))
  have hint2 : IntervalIntegrable (fun t => ω t * (p %ₘ P).eval t) volume a b :=
    hω.mul_continuousOn (Polynomial.continuousOn (p %ₘ P))
  calc qdrRule x w (fun t => p.eval t) = qdrRule x w (fun t => (p %ₘ P).eval t) := by
        unfold qdrRule
        refine sum_congr rfl fun j _ => ?_
        beta_reduce
        rw [hsplit, hP0, zero_mul, zero_add]
    _ = ∫ t in a..b, ω t * (p %ₘ P).eval t := qdr_rule_interp ω hω hx hw hr
    _ = ∫ t in a..b, ω t * p.eval t := by
        have hI : ∫ t in a..b, ω t * p.eval t =
            (∫ t in a..b, ω t * (P.eval t * (p /ₘ P).eval t)) +
              ∫ t in a..b, ω t * (p %ₘ P).eval t := by
          rw [← intervalIntegral.integral_add hint1 hint2]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [hsplit t]
          ring
        rw [hI, horth _ hq, zero_add]

/-- Positive weights (`prop:qdr-gauss-weights-positive`): for a weight that is continuous and
nonnegative on `[a, b]` and positive on `(a, b)`, the weights of a Gauss rule are positive and
their sum is `∫_a^b ω`. -/
@[book "prop:qdr-gauss-weights-positive"]
theorem qdr_gauss_weights_positive {ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hωc : ContinuousOn ω (Icc a b)) (hω0 : ∀ t ∈ Icc a b, 0 ≤ ω t)
    (hωp : ∀ t ∈ Ioo a b, 0 < ω t) {n : ℕ} [NeZero n] {x w : Fin n → ℝ}
    (hG : QdrGauss ω a b x w) :
    (∀ j, 0 < w j) ∧ ∑ j, w j = ∫ t in a..b, ω t := by
  have hω : IntervalIntegrable ω volume a b := hωc.intervalIntegrable_of_Icc hab.le
  have hx := hG.1
  have hn := NeZero.pos n
  refine ⟨fun j => ?_, ?_⟩
  · set ℓ := Lagrange.basis (univ : Finset (Fin n)) x j with hℓ
    have hℓ0 : ℓ ≠ 0 := Lagrange.basis_ne_zero hx.injOn (mem_univ j)
    have hdeg : (ℓ ^ 2).degree < ↑(2 * n) := by
      have h1 : (ℓ ^ 2).natDegree < 2 * n := by
        have := natDegree_pow_le (p := ℓ) (n := 2)
        have hb : ℓ.natDegree = n - 1 := by
          rw [hℓ, Lagrange.natDegree_basis hx.injOn (mem_univ j), card_univ, Fintype.card_fin]
        omega
      exact degree_le_natDegree.trans_lt (by exact_mod_cast h1)
    have hex := qdr_gauss_exact hω hG hdeg
    have hQ : qdrRule x w (fun t => (ℓ ^ 2).eval t) = w j := by
      unfold qdrRule
      beta_reduce
      rw [Finset.sum_eq_single j]
      · rw [eval_pow, hℓ, Lagrange.eval_basis_self hx.injOn (mem_univ j)]
        ring
      · intro i _ hij
        rw [eval_pow, hℓ, Lagrange.eval_basis_of_ne (Ne.symm hij) (mem_univ i)]
        ring
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [← hQ, hex]
    obtain ⟨c, hc, hcr⟩ := (Set.Ioo_infinite hab).exists_notMem_finset ℓ.roots.toFinset
    refine intervalIntegral.integral_pos hab
      (hωc.mul (Polynomial.continuousOn (ℓ ^ 2))) (fun t ht => ?_) ⟨c, Ioo_subset_Icc_self hc, ?_⟩
    · exact mul_nonneg (hω0 t (Ioc_subset_Icc_self ht)) (by rw [eval_pow]; positivity)
    · have hne : ℓ.eval c ≠ 0 := by
        intro h
        exact hcr (Multiset.mem_toFinset.mpr ((mem_roots hℓ0).mpr h))
      rw [eval_pow]
      exact mul_pos (hωp c hc) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne)))
  · have hdeg : (1 : ℝ[X]).degree < ↑(2 * n) := by
      rw [degree_one]
      exact_mod_cast (by omega : 0 < 2 * n)
    have hex := qdr_gauss_exact hω hG hdeg
    simp only [eval_one, mul_one] at hex
    rw [← hex]
    unfold qdrRule
    simp only [mul_one]

/-! ### Clenshaw-Curtis and adaptive quadrature -/

/-- The Clenshaw-Curtis rule (`def:qdr-clenshaw-curtis`): the integral over `[-1, 1]` of the
interpolant of `f` in the `n + 1` Chebyshev points `cos (j π / n)`. -/
@[book "def:qdr-clenshaw-curtis"]
noncomputable def qdrClenshawCurtis (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1,
    (Lagrange.interpolate univ (itpChebyshevPoint n) fun j => f (itpChebyshevPoint n j)).eval t

/-- Simpson's rule on `[a, b]`. -/
noncomputable def qdrSimpson (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b)

/-- Adaptive quadrature (`def:qdr-adaptive`), in the form of adaptive Simpson with the depth limit
`d`: compare Simpson's rule `S₁` on `[a, b]` with the sum `S₂` on the two halves; if
`|S₂ - S₁| ≤ 15 tol` or the depth is used up, return `S₂ + (S₂ - S₁) / 15`, and otherwise divide
the interval and give each half the tolerance `tol / 2`. -/
@[book "def:qdr-adaptive"]
noncomputable def qdrAdaptive (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, a, b =>
    let m := (a + b) / 2
    let s₂ := qdrSimpson f a m + qdrSimpson f m b
    s₂ + (s₂ - qdrSimpson f a b) / 15
  | d + 1, tol, a, b =>
    let m := (a + b) / 2
    let s₂ := qdrSimpson f a m + qdrSimpson f m b
    if |s₂ - qdrSimpson f a b| ≤ 15 * tol then s₂ + (s₂ - qdrSimpson f a b) / 15
    else qdrAdaptive f d (tol / 2) a m + qdrAdaptive f d (tol / 2) m b

end Math3.C1
