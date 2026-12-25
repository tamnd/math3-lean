/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Math3.Core

/-!
# N7 Functional Analysis, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of N7 Functional Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N7.Ch09CompactFredholm`.
-/

namespace Math3.Exercises.N7

open Module End

/-- **Exercise (the spectrum of a compact operator in Lean).** In Lean with Mathlib, let `X` be a
complex Banach space, let `T : X →L[ℂ] X` be compact, and let `c ≠ 0`. Prove that `c` is an
eigenvalue of `T` or lies in the resolvent set, as in `thm:fred-spectrum`. Use
`hT.hasEigenvalue_or_mem_resolventSet hc`. -/
@[book "exr:fred-lean"]
def FredLean : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {T : X →L[ℂ] X},
    IsCompactOperator T → ∀ {c : ℂ}, c ≠ 0 →
      HasEigenvalue (T : End ℂ X) c ∨ c ∈ resolventSet ℂ T

/-- Replace `sorry` by your proof. -/
theorem fredLean : FredLean := by
  sorry

end Math3.Exercises.N7
