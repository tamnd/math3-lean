/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Computability.Partrec
import Math3.Core

/-!
# F5 Computability, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of F5 Computability. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F5.Ch04PartialRecursive`.
-/

namespace Math3.Exercises.F5

/-- **Exercise (a computable function in Lean).** Prove `Computable (fun n : ℕ => n * n + 1)` from
`Primrec.nat_mul`, `Primrec.succ`, `Primrec.id`, `Primrec.comp`, `Primrec₂.comp` and
`Primrec.to_comp`. -/
@[book "exr:murec-lean"]
def MurecLean : Prop :=
  Computable fun n : ℕ => n * n + 1

/-- Replace `sorry` by your proof. -/
theorem murecLean : MurecLean := by
  sorry

end Math3.Exercises.F5
