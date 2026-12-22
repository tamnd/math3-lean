/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F7.Ch03CurryHoward

/-!
# F7 Type Theory, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of F7 Type Theory, stated in
`Math3.Exercises.F7.Ch03CurryHoward`. The proof here is complete.
-/

namespace Math3.Solutions.F7

open Math3.Exercises.F7
open Math3.F7

/-- Solution of the exercise `exr:cuho-lean-terms`. Each part is a term of the chapter: composition,
the case analysis that swaps the two injections, the two laws of De Morgan that hold
intuitionistically, and `abort`. For the first five parts `#print axioms` prints that they do not
depend on any axioms. The last part uses `Classical.byContradiction`, and `#print axioms` prints
`propext`, `Classical.choice` and `Quot.sound`: the type `¬¬p → p` has no closed term in the
λ-calculus of the chapter, so some axiom is needed, and Lean proves the excluded middle from
`Classical.choice`. -/
@[book "exr:cuho-lean-terms"]
theorem cuhoLeanTerms : CuhoLeanTerms :=
  by
    delta CuhoLeanTerms
    exact fun p q r =>
      ⟨fun h a => h.2 (h.1 a), fun h => h.elim Or.inr Or.inl,
        fun k => ⟨fun a => k (Or.inl a), fun b => k (Or.inr b)⟩,
        fun d c => d.elim (fun n => n c.1) (fun n => n c.2), fun a n => absurd a n,
        fun h => Classical.byContradiction h⟩

end Math3.Solutions.F7
