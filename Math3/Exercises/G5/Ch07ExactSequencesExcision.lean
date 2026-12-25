/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.ZMod.Basic
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of G5 Algebraic Topology. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you
to fill in. The solution is in `Math3.Solutions.G5.Ch07ExactSequencesExcision`.
-/

namespace Math3.Exercises.G5

/-- **Exercise (an exact sequence in Lean).** Prove in Lean that the sequence
$\mathbb{Z} \to \mathbb{Z} \to \mathbb{Z}/2$, multiplication by $2$ and then reduction mod $2$,
is exact at the middle term. In Mathlib, `Function.Exact f g` says that the image of `f` is the
kernel of `g`, in the form `∀ y, g y = 0 ↔ y ∈ Set.range f`. The lemma
`ZMod.intCast_zmod_eq_zero_iff_dvd` turns the reduction mod $2$ into divisibility. -/
@[book "exr:exc-lean-exact"]
def ExcLeanExact : Prop :=
  Function.Exact (fun n : ℤ => 2 * n) (fun n : ℤ => (n : ZMod 2))

/-- Replace `sorry` by your proof. -/
theorem excLeanExact : ExcLeanExact := by
  sorry

end Math3.Exercises.G5
