/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of N13 Harmonic Analysis. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.N13.Ch12Kakeya`.
-/

namespace Math3.Exercises.N13

open Filter Topology Real

/-- **Exercise (the bound of the tree in Lean).** Let $\alpha_k = 1 - \frac{\log k}{k}$. Prove in
Lean that $\alpha_k^{2k} + 2(1 - \alpha_k) \to 0$ for $k \to \infty$. -/
@[book "exr:hkk-lean"]
def HkkLean : Prop :=
  Tendsto (fun k : ℕ => (1 - log k / k) ^ (2 * k) + 2 * (1 - (1 - log k / k))) atTop (𝓝 0)

/-- Replace `sorry` by your proof. -/
theorem hkkLean : HkkLean := by
  sorry

end Math3.Exercises.N13
