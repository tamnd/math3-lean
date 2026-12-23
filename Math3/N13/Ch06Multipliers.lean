/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 6: Fourier multipliers and the Mikhlin theorem

This file is the place of the chapter on Fourier multipliers. It states nothing yet: each statement
of the chapter has a reason in the handbook.

Not stated here: the chirps that are not multipliers, the multipliers on `Lᵖ` and their rules, the
case `p = 1`, the half-spaces, intervals and polygons, the symbols of bounded variation, the
theorems of Marcinkiewicz, of Mikhlin and of Hörmander, the Bessel potential spaces, the spaces with
derivatives in `Lᵖ` and their equality, the theorem of Marcinkiewicz in `ℝⁿ`, the square functions
for rectangles, transference, the sums over squares and the lower bound. Mathlib has the multipliers
on Schwartz functions as `SchwartzMap.fourierMultiplierCLM`, but not on `Lᵖ`. The handbook gives the
reasons. The Lean exercise of the chapter, on the product of two multipliers on Schwartz functions,
is in `Math3.Exercises.N13.Ch06Multipliers`.
-/
