/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of C3 Numerical Linear Algebra. Each exercise is
a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.C3.Ch12ConjugateGradients`.
-/

namespace Math3.Exercises.C3

/-- **Exercise (Chebyshev polynomials grow fastest).** In Lean with Mathlib, prove that a real
polynomial $P$ of degree at most $n$ with $\lvert P(x) \rvert \le 1$ on $[-1, 1]$ satisfies
$P(x) \le T_n(x)$ for $x \ge 1$. This is the inequality of the uniqueness proof of the min-max
property of the Chebyshev polynomials. -/
@[book "exr:cgm-lean"]
def CgmLean : Prop :=
  ∀ (n : ℕ) (P : Polynomial ℝ) (x : ℝ), P.degree ≤ n →
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, |P.eval y| ≤ 1) → 1 ≤ x →
      P.eval x ≤ (Polynomial.Chebyshev.T ℝ n).eval x

/-- Replace `sorry` by your proof. -/
theorem cgmLean : CgmLean := by
  sorry

end Math3.Exercises.C3
