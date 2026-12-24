/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Young.YoungDiagram
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of A8 Representations of Finite Groups. Each
exercise is a `def` of type `Prop` that carries the label of the book, and next to it a stub with
`sorry` for you to fill in. The solution is in `Math3.Solutions.A8.Ch09YoungTableaux`.
-/

namespace Math3.Exercises.A8

/-- **Exercise (conjugate diagrams in Lean).** Mathlib has Young diagrams as `YoungDiagram`, with
the conjugate `μ.transpose`, and the lemma `YoungDiagram.transpose_transpose` says that
`μ.transpose.transpose = μ`. Use it to show that two diagrams with the same conjugate are
equal. -/
@[book "exr:ytab-lean-transpose"]
def YtabLeanTranspose : Prop :=
  ∀ μ ν : YoungDiagram, μ.transpose = ν.transpose → μ = ν

/-- Replace `sorry` by your proof. -/
theorem ytabLeanTranspose : YtabLeanTranspose := by
  sorry

end Math3.Exercises.A8
