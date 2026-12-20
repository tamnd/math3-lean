/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Dynamics.OmegaLimit
import Mathlib.Tactic.NormNum
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of N4 Ordinary Differential Equations. The exercise
is a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry`
for you to fill in. The solution is in `Math3.Solutions.N4.Ch12PoincareBendixson`.
-/

namespace Math3.Exercises.N4

open Filter Topology

/-- **Exercise (the theorem of Poincaré and Bendixson in Lean).** Prove in Lean that the constant
function `r(t) = 1` solves `r' = r(1 - r²)`, with `norm_num` for the value of the field and
`hasDerivAt_const`. Then prove that a fixed point `p` of a flow `ϕ : ℝ → α → α` on a topological
space lies in its own `ω`-limit set `omegaLimit atTop ϕ {p}` of Mathlib. -/
@[book "exr:pbt-lean"]
def PbtLean : Prop :=
  (∀ t : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℝ)) ((1 : ℝ) * (1 - 1 ^ 2)) t) ∧
    ∀ (α : Type) [TopologicalSpace α] (ϕ : ℝ → α → α) (p : α),
      (∀ t, ϕ t p = p) → p ∈ omegaLimit atTop ϕ {p}

/-- Replace `sorry` by your proof. -/
theorem pbtLean : PbtLean := by
  sorry

end Math3.Exercises.N4
