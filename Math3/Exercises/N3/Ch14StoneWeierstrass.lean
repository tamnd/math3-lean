/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Weierstrass
import Math3.Core

/-!
# N3 Real Analysis, Chapter 14: exercises

The Lean form of the Lean exercise of Chapter 14 of N3 Real Analysis. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.N3.Ch14StoneWeierstrass`.
-/

namespace Math3.Exercises.N3

open Set Polynomial
open scoped Polynomial

/-- **Exercise (the Weierstrass theorem in Lean).** Mathlib writes `polynomialFunctions s` for the
subalgebra of the continuous functions on a set `s` given by the polynomials. Prove in Lean that
some polynomial `p` satisfies `|p(x) - |x|| < 1/100` for all `x ∈ [-1, 1]`, and that the closure of
`polynomialFunctions (Set.Icc (0 : ℝ) 1)` is the whole space. -/
@[book "exr:sw-lean"]
def SwLean : Prop :=
  (∃ p : ℝ[X], ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x - abs x| < 1 / 100) ∧
    (polynomialFunctions (Icc (0 : ℝ) 1)).topologicalClosure = ⊤

/-- Replace `sorry` by your proof. -/
theorem swLean : SwLean := by
  sorry

end Math3.Exercises.N3
