/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Math3.Core

/-!
# A5 Galois Theory, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of A5 Galois Theory. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A5.Ch07Cyclotomic`.
-/

namespace Math3.Exercises.A5

/-- **Exercise (the degree of $\Phi_{12}$ in Lean).** Prove in Lean that $\Phi_{12}$ has degree
$\varphi(12) = 4$. -/
@[book "exr:cycl-lean-phi12"]
def CyclLeanPhi12 : Prop :=
  (Polynomial.cyclotomic 12 ℚ).natDegree = 4

/-- Replace `sorry` by your proof. -/
theorem cyclLeanPhi12 : CyclLeanPhi12 := by
  sorry

end Math3.Exercises.A5
