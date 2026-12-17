/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Math3.Core

/-!
# D1 Discrete Mathematics, Chapter 13: exercises

The Lean form of the exercises of Chapter 13 of D1 Discrete Mathematics. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.D1.Ch13ColoringsPlanar`.
-/

namespace Math3.Exercises.D1

open SimpleGraph

/-- **Exercise (cycles and complete graphs in Lean).** In Lean with Mathlib,
`SimpleGraph.cycleGraph n` is the cycle on `Fin n`, and `G.chromaticNumber` is the chromatic
number in `ℕ∞`. The theorem `SimpleGraph.chromaticNumber_cycleGraph_of_odd` says that
`(cycleGraph n).chromaticNumber = 3` when `2 ≤ n` and `Odd n`.

1. State and prove in Lean that `(SimpleGraph.cycleGraph 7).chromaticNumber = 3`.
2. The theorem `SimpleGraph.Colorable.mono_left` says that a subgraph `G ≤ G'` of an
   `n`-colorable graph `G'` is `n`-colorable. Use it to prove that a graph
   `G ≤ completeGraph (Fin 5)` on `Fin 5` is 5-colorable.
3. Explain how part 2 matches the remark after the example of the wheel.

In Lean: parts 1 and 2 are the two halves of the statement. Part 3 is a question in words. -/
@[book "exr:col-lean-cycle"]
def ColLeanCycle : Prop :=
  (cycleGraph 7).chromaticNumber = 3 ∧ ∀ G : SimpleGraph (Fin 5), G ≤ completeGraph (Fin 5) →
    G.Colorable 5

/-- Replace `sorry` by your proof. -/
theorem colLeanCycle : ColLeanCycle := by
  sorry

/-- **Exercise (odd closed walks in Lean).** The theorem
`SimpleGraph.Walk.three_le_chromaticNumber_of_odd_loop` says that a graph with a closed walk of
odd length has chromatic number at least 3.

1. Find this theorem and the definition of `SimpleGraph.Walk` in Mathlib, and write in words what
   a closed walk of odd length is.
2. Prove in Lean that the complete graph on `Fin 3` has chromatic number at least 3, with a closed
   walk of length 3.
3. A closed walk of odd length need not be a cycle. Prove on paper that every closed walk of odd
   length contains a cycle of odd length.

In Lean: the statement is part 2. Parts 1 and 3 are in words; part 3 is
`Math3.D1.conn_odd_closed_walk` of Chapter 10. -/
@[book "exr:col-lean-bipartite"]
def ColLeanBipartite : Prop :=
  3 ≤ (completeGraph (Fin 3)).chromaticNumber

/-- Replace `sorry` by your proof. -/
theorem colLeanBipartite : ColLeanBipartite := by
  sorry

end Math3.Exercises.D1
