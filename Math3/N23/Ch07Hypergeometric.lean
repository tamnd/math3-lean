/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Math3.Core

/-!
# N23 Chapter 7: Hypergeometric functions

The definitions of Chapter 7 of N23 Special Functions, Asymptotics and Approximation that have a
Lean form: the hypergeometric function, which is `ordinaryHypergeometric` of Mathlib, and the
generalized hypergeometric series. Both come with a theorem on the convergence of the series. The
convergence rests on the radius of the series of `Complex.regularizedHGFun`.

The other statements of the chapter with a Lean form are in the modules `Ch07Sums`,
`Ch07Continuation`, `Ch07Pfaff`, `Ch07Equation`, `Ch07Connection`, `Ch07Quadratic` and `Ch07Watson`
of this folder.

Not stated here: the logarithmic case, the integrals of Barnes, the asymptotic formulas of the
confluent functions, and the algorithm that selects a formula. The handbook gives the reasons.
-/

namespace Math3.N23

open Finset
open scoped Nat

/-- Let `a, b, c ∈ ℂ`, and let `c` not be in `{0, -1, -2, …}`. For `|z| < 1` the
*hypergeometric function* with the parameters `a`, `b`, `c` is
`F(a, b; c; z) = ∑_{n ≥ 0} (a)_n (b)_n / ((c)_n n!) z^n`. This is `ordinaryHypergeometric` of
Mathlib. The formula of the book is `hypergeometric_eq_tsum`, and the convergence of the series is
`hasSum_hypergeometric`. -/
@[book "def:hygf-gauss"]
noncomputable def hypergeometric (a b c z : ℂ) : ℂ := ordinaryHypergeometric a b c z

/-- The hypergeometric function as the sum of its series. -/
theorem hypergeometric_eq_tsum (a b c z : ℂ) :
    hypergeometric a b c z = ∑' n : ℕ, (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b /
      ((ascPochhammer ℂ n).eval c * n !) * z ^ n := by
  rw [hypergeometric, ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

/-- The term with the index `n` of the generalized hypergeometric series. -/
noncomputable def genHypergeometricTerm {p q : ℕ} (a : Fin p → ℂ) (c : Fin q → ℂ) (z : ℂ)
    (n : ℕ) : ℂ :=
  (∏ i, (ascPochhammer ℂ n).eval (a i)) / ((∏ j, (ascPochhammer ℂ n).eval (c j)) * n !) * z ^ n

/-- Let `p, q ≥ 0`, and let no `c_j` be in `{0, -1, -2, …}`. The *generalized hypergeometric
series* is `∑_{n ≥ 0} (a_1)_n ⋯ (a_p)_n / ((c_1)_n ⋯ (c_q)_n n!) z^n` for all `z` for which it
converges. The convergence for `p ≤ q`, and for `p = q + 1` and `|z| < 1`, is
`hasSum_genHypergeometric`. The definition uses the unconditional sum `∑'` of Mathlib, so its value
is the sum of the series at each `z` where the series converges absolutely.

Partial: The value is the sum of the series only at the points `z` where the series converges
absolutely. The points with `|z| = 1` where it converges but does not converge absolutely are left
out. -/
@[book "def:hygf-general"]
noncomputable def genHypergeometric {p q : ℕ} (a : Fin p → ℂ) (c : Fin q → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, genHypergeometricTerm a c z n

/-- The terms are the terms of the regularized series of Mathlib, up to a constant factor. -/
theorem genHypergeometricTerm_eq {p q : ℕ} (a : Fin p → ℂ) {c : Fin q → ℂ}
    (hc : ∀ j, ∀ k : ℕ, c j ≠ -k) (z : ℂ) (n : ℕ) :
    genHypergeometricTerm a c z n = (∏ j, Complex.Gamma (c j)) *
      (z ^ n * Complex.regularizedHGFunCoeff (univ.val.map a) (univ.val.map c) n) := by
  have h1 {r : ℕ} (u : Fin r → ℂ) (f : ℂ → ℂ) :
      ((univ.val.map u).map f).prod = ∏ i, f (u i) := by
    rw [Multiset.map_map]
    rfl
  have h2 (j : Fin q) : (ascPochhammer ℂ n).eval (c j) =
      Complex.Gamma (c j + n) / Complex.Gamma (c j) :=
    (Complex.Gamma_add_nat_div_Gamma_eq (c j) (hc j)).symm
  rw [genHypergeometricTerm, Complex.regularizedHGFunCoeff, h1, h1]
  simp only [h2, prod_div_distrib]
  generalize ∏ i, (ascPochhammer ℂ n).eval (a i) = A
  generalize ∏ j, Complex.Gamma (c j + n) = G'
  generalize ∏ j, Complex.Gamma (c j) = G
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- The generalized series converges for all `z` if `p ≤ q`, and for `|z| < 1` if `p = q + 1`. -/
theorem hasSum_genHypergeometric {p q : ℕ} (a : Fin p → ℂ) {c : Fin q → ℂ}
    (hc : ∀ j, ∀ k : ℕ, c j ≠ -k) {z : ℂ} (h : p ≤ q ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    HasSum (genHypergeometricTerm a c z) (genHypergeometric a c z) := by
  have hr : ‖z‖ₑ < (Complex.regularizedHGFunSeries (univ.val.map a) (univ.val.map c)).radius := by
    rcases h with h | ⟨h, hz⟩
    · rw [Complex.radius_regularizedHGFunSeries_eq_top (by simpa using h)]
      exact eNorm_lt_top
    · refine lt_of_lt_of_le ?_ (Complex.radius_regularizedHGFunSeries_ge_one (by simpa using h))
      rw [← ofReal_norm]
      exact ENNReal.ofReal_lt_one.2 hz
  have h1 := (Complex.regularizedHGFunSeries (univ.val.map a) (univ.val.map c)).summable
    (x := z) (by simpa using hr)
  refine Summable.hasSum ?_
  refine (h1.mul_left (∏ j, Complex.Gamma (c j))).congr fun n => ?_
  rw [genHypergeometricTerm_eq a hc]
  simp

/-- The hypergeometric function is the generalized series with two parameters above and one
below. -/
theorem genHypergeometric_two_one (a b c z : ℂ) :
    genHypergeometric ![a, b] ![c] z = hypergeometric a b c z := by
  rw [hypergeometric_eq_tsum, genHypergeometric]
  refine tsum_congr fun n => ?_
  simp [genHypergeometricTerm, Fin.prod_univ_two]

/-- The series of the hypergeometric function converges for `|z| < 1`. -/
theorem hasSum_hypergeometric {a b c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b /
      ((ascPochhammer ℂ n).eval c * n !) * z ^ n) (hypergeometric a b c z) := by
  have h1 := hasSum_genHypergeometric ![a, b] (c := ![c]) (by simpa using hc) (z := z)
    (Or.inr ⟨rfl, hz⟩)
  rw [genHypergeometric_two_one] at h1
  refine h1.congr_fun fun n => ?_
  simp [genHypergeometricTerm, Fin.prod_univ_two]

end Math3.N23
