/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.List.Basic
import Math3.Core

/-!
# D2 Combinatorics, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of D2 Combinatorics. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.D2.Ch02LGV`.
-/

namespace Math3.Exercises.D2

/-- **Exercise (another involution for the lemma of Lindström, Gessel and Viennot).** In a family
where two paths meet, let `v` be the first vertex in a topological order that lies on two or more
paths, and swap the tails of the two paths with the least indices through `v`. Show that this map is
an involution that keeps the weight and reverses the sign.

In Lean: the core step. Two paths `p` and `q` through `v` are lists of vertices. The swap at the
first visit to `v` gives `p.takeWhile (· ≠ v) ++ q.dropWhile (· ≠ v)` and
`q.takeWhile (· ≠ v) ++ p.dropWhile (· ≠ v)`, and the swap of these two lists at `v` gives `p` and `q`
back. The choice of `v`, the weights and the signs are not stated. -/
@[book "exr:lgv-other-involution"]
def LgvOtherInvolution : Prop :=
  ∀ (V : Type) [DecidableEq V] (v : V) (p q : List V), v ∈ p → v ∈ q →
    (p.takeWhile (· ≠ v) ++ q.dropWhile (· ≠ v)).takeWhile (· ≠ v) ++
          (q.takeWhile (· ≠ v) ++ p.dropWhile (· ≠ v)).dropWhile (· ≠ v) = p ∧
      (q.takeWhile (· ≠ v) ++ p.dropWhile (· ≠ v)).takeWhile (· ≠ v) ++
          (p.takeWhile (· ≠ v) ++ q.dropWhile (· ≠ v)).dropWhile (· ≠ v) = q

/-- Replace `sorry` by your proof. -/
theorem lgvOtherInvolution : LgvOtherInvolution := by
  sorry

end Math3.Exercises.D2
