/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F7.Ch05SystemF

/-!
# F7 Type Theory, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of F7 Type Theory, stated in
`Math3.Exercises.F7.Ch05SystemF`. The proof here is complete.
-/

namespace Math3.Solutions.F7

open Math3.Exercises.F7
open Math3.F7

/-- Solution of the exercise `exr:sysf-lean-connectives`. For `∨`, apply the impredicative
disjunction to `C = A ∨ B` and the two injections; the other way, a case analysis on `A ∨ B` calls
one of the two functions. For `∃`, apply it to `C = ∃ a, P a` and the function that packs a witness;
the other way, unpack the witness and pass it to the function. Both proofs are terms, and `#print
axioms` prints that they do not depend on any axioms. -/
@[book "exr:sysf-lean-connectives"]
theorem sysfLeanConnectives : SysfLeanConnectives :=
  by
    delta SysfLeanConnectives
    exact ⟨fun A B => Iff.intro (fun h => h (A ∨ B) Or.inl Or.inr) (fun h _ f g => h.elim f g),
      fun P => Iff.intro (fun h => h (∃ a, P a) (fun a p => ⟨a, p⟩)) (fun ⟨a, p⟩ _ k => k a p)⟩

end Math3.Solutions.F7
