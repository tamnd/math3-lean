/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# G3 Curves and Surfaces, Chapter 10: exercises

The Lean form of the exercises of Chapter 10 of G3 Curves and Surfaces. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.G3.Ch10GlobalGaussBonnet`.
-/

namespace Math3.Exercises.G3

open Int

/-- **Exercise (the torus in Lean).** A triangulation of the torus has `3F = 2E` and `V - E + F =
0`, and each pair of vertices is joined by at most one edge. Prove that `E = 3V` and `V ≥ 7`. The
tactics `omega` and `nlinarith` help. -/
@[book "exr:ggb-lean"]
def GgbLean : Prop :=
  ∀ V E F : ℤ, 0 < V → 3 * F = 2 * E → V - E + F = 0 → 2 * E ≤ V * (V - 1) →
    E = 3 * V ∧ 7 ≤ V

/-- Replace `sorry` by your proof. -/
theorem ggbLean : GgbLean := by
  sorry

end Math3.Exercises.G3
