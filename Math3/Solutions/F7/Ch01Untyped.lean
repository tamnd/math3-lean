/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F7.Ch01Untyped

/-!
# F7 Type Theory, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of F7 Type Theory, stated in
`Math3.Exercises.F7.Ch01Untyped`. The proof here is complete.
-/

namespace Math3.Solutions.F7

open Math3.Exercises.F7
open Math3.F7

/-- Solution of the exercise `exr:ulc-lean-shift`. The three computations are closed terms, checked
by `decide`. The size is proved by induction on the term, for all cutoffs at once, as in the proof
of the proposition on shifts. For an index, both branches of the `if` give a term of size `1`. -/
@[book "exr:ulc-lean-shift"]
theorem ulcLeanShift : UlcLeanShift :=
  by
    delta UlcLeanShift
    refine ⟨by decide, by decide, by decide, fun c M => ?_⟩
    induction M generalizing c with
    | idx i => by_cases h : c ≤ i <;> simp [shiftUlc, sizeUlc, h]
    | fv x => rfl
    | lam M ih => simp [shiftUlc, sizeUlc, ih]
    | app M N ihM ihN => simp [shiftUlc, sizeUlc, ihM, ihN]

end Math3.Solutions.F7
