/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Hadamard
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 2: Interpolation: the theorems of Riesz-Thorin and Marcinkiewicz

This file states the chapter on the interpolation of operators. It covers:

* the three lines theorem, from Mathlib.

Not stated here: the type of an operator, the three lines theorem with growth, the converse of
Hölder's inequality, the Riesz-Thorin theorem, the inequalities of Hausdorff-Young and of Young,
the Schur test on `Lᵖ`, the kernel `1 / (x + y)`, sublinear operators, the Marcinkiewicz
interpolation theorem, the decreasing rearrangement, Lorentz spaces and the second exponent, the
restricted weak type and its interpolation, Hedberg's inequality, the Hardy-Littlewood-Sobolev
inequality, analytic families and the Stein interpolation theorem, and the norms that the method
of Section 2.9 finds. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N13

open Complex.HadamardThreeLines

/-- **Three lines theorem.** Let $F$ be continuous and bounded on the strip
$S = \{0 \le \operatorname{Re} z \le 1\}$ and holomorphic inside $S$. For $0 \le x \le 1$ let
$M_x = \sup_{y \in \mathbb{R}} |F(x + iy)|$. Then $M_x \le M_0^{1 - x} M_1^{x}$ for $0 < x < 1$.

In Lean: Mathlib's
`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'`, with values in a
normed space and with bounds `a` and `b` of `‖F‖` on the two lines. -/
@[book "thm:hip-three-lines"]
theorem hip_three_lines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : ℂ → E) {z : ℂ}
    {a b : ℝ} (hz : z ∈ verticalClosedStrip 0 1) (hd : DiffContOnCl ℂ F (verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1))
    (ha : ∀ w ∈ Complex.re ⁻¹' {0}, ‖F w‖ ≤ a) (hb : ∀ w ∈ Complex.re ⁻¹' {1}, ‖F w‖ ≤ b) :
    ‖F z‖ ≤ a ^ (1 - z.re) * b ^ z.re :=
  norm_le_interp_of_mem_verticalClosedStrip₀₁' F hz hd hB ha hb

end Math3.N13
