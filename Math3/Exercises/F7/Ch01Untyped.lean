/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch01Untyped
import Math3.Core

/-!
# F7 Type Theory, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of F7 Type Theory. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.F7.Ch01Untyped`.
-/

namespace Math3.Exercises.F7

open Math3.F7

/-- **Exercise (the shift in Lean).** In Lean the terms with indices of the chapter are the type
`DbUlc`, with the constructors `idx`, `fv`, `lam` and `app`. In Lean the shift `shift^d_c` of the
chapter is `shiftUlc d c`. Check with `decide` that `shift^1_0` sends `3` to `4`, that `shift^1_1`
keeps `0`, and that `shift^1_0(M) = 1 (λ.0 2)` for `M = 0 (λ.0 1)`. Then prove that a shift does not
change the size `sizeUlc` of a term. -/
@[book "exr:ulc-lean-shift"]
def UlcLeanShift : Prop :=
  shiftUlc 1 0 (.idx 3) = .idx 4 ∧ shiftUlc 1 1 (.idx 0) = .idx 0 ∧
    shiftUlc 1 0 (.app (.idx 0) (.lam (.app (.idx 0) (.idx 1)))) =
      .app (.idx 1) (.lam (.app (.idx 0) (.idx 2))) ∧
    ∀ (c : ℕ) (M : DbUlc), sizeUlc (shiftUlc 1 c M) = sizeUlc M

/-- Replace `sorry` by your proof. -/
theorem ulcLeanShift : UlcLeanShift := by
  sorry

end Math3.Exercises.F7
