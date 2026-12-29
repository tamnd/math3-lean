/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.AbsolutelyMonotone
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Math3.Core

/-!
# N23 Chapter 10: The Laplace transform

The definition of Chapter 10 of N23 Special Functions, Asymptotics and Approximation that has a Lean
form: completely monotone functions. The connection with `AbsolutelyMonotoneOn` of Mathlib is
`isCompletelyMonotone_iff_absolutelyMonotoneOn`.

The other statements of the chapter with a Lean form are in the modules `Ch10Transform`,
`Ch10Convolution`, `Ch10Heaviside`, `Ch10Heat` and `Ch10PostWidder` of this folder.

Not stated here: the inversion formulas of Bromwich and by residues, the theorem
of Bernstein, and the behaviour at large times. The handbook gives the reasons.
-/

namespace Math3.N23

open Set
open scoped ContDiff

/-- A *completely monotone function* is a function `F : (0, ∞) → ℝ` with derivatives of all orders
and `(-1)^n F^{(n)}(s) ≥ 0` for all `s > 0` and `n = 0, 1, 2, …`. The function is given on `ℝ`, and
only its values on `(0, ∞)` matter. -/
@[book "def:lopc-completely-monotone"]
def IsCompletelyMonotone (F : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ F (Ioi 0) ∧ ∀ n : ℕ, ∀ s : ℝ, 0 < s → 0 ≤ (-1) ^ n * iteratedDeriv n F s

/-- `F` is completely monotone if and only if `s ↦ F(-s)` is absolutely monotone on `(-∞, 0)`, that
is, all its derivatives are nonnegative there. -/
theorem isCompletelyMonotone_iff_absolutelyMonotoneOn (F : ℝ → ℝ) :
    IsCompletelyMonotone F ↔ AbsolutelyMonotoneOn (fun s => F (-s)) (Iio 0) := by
  rw [AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg isOpen_Iio.uniqueDiffOn,
    IsCompletelyMonotone]
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h n s hs => ?_, fun h n s hs => ?_⟩
  · exact h.comp contDiff_neg.contDiffOn fun s hs => mem_Ioi.2 (neg_pos.2 (mem_Iio.1 hs))
  · have h1 := h.comp (s := Ioi 0) contDiff_neg.contDiffOn fun s hs =>
      mem_Iio.2 (neg_lt_zero.2 (mem_Ioi.1 hs))
    simpa only [Function.comp_def, neg_neg] using h1
  · rw [iteratedDerivWithin_of_isOpen isOpen_Iio hs, iteratedDeriv_comp_neg, smul_eq_mul]
    exact h n (-s) (neg_pos.2 (mem_Iio.1 hs))
  · have hs' : -s ∈ Iio (0 : ℝ) := mem_Iio.2 (neg_lt_zero.2 hs)
    have h1 := h n (-s) hs'
    rwa [iteratedDerivWithin_of_isOpen isOpen_Iio hs', iteratedDeriv_comp_neg,
      smul_eq_mul, neg_neg] at h1

/-- The function `e^{-s}` is completely monotone. -/
theorem isCompletelyMonotone_exp_neg : IsCompletelyMonotone fun s => Real.exp (-s) := by
  refine ⟨(Real.contDiff_exp.comp contDiff_neg).contDiffOn, fun n s _ => ?_⟩
  rw [iteratedDeriv_comp_neg, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, smul_eq_mul,
    ← mul_assoc, ← mul_pow]
  simpa using (Real.exp_pos (-s)).le

end Math3.N23
