/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F7.Ch08Inductive

/-!
# F7 Type Theory, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of F7 Type Theory, stated in
`Math3.Exercises.F7.Ch08Inductive`. The proof here is complete.
-/

namespace Math3.Solutions.F7

open Math3.Exercises.F7
open Math3.F7

/-- Solution of the exercise `exr:indt-lean-wtype`. The case of `WType.elim` receives a label and
the values of the branches, as a dependent pair: `0` at a leaf, and the sum of the two values plus
one at a node. The equation for `node` holds by `rfl`, since `WType.elim` is defined by structural
recursion and the ι-steps reduce both sides, and so does the size `2` of the tree with two nodes.
The equivalence `WType.equivSigma β` goes from a tree to its label and its branches, and back by
`WType.mk`; both directions are ι-steps, so the inverse is `WType.mk` by `rfl`. -/
@[book "exr:indt-lean-wtype"]
theorem indtLeanWtype : IndtLeanWtype :=
  by
    delta IndtLeanWtype
    rintro size rfl
    exact ⟨fun _ _ _ _ => rfl, rfl, fun _ _ => rfl⟩

end Math3.Solutions.F7
