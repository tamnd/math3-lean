/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D1.Ch13ColoringsPlanar

/-!
# D1 Discrete Mathematics, Chapter 13: solutions

The solutions of the Lean exercises of Chapter 13 of D1 Discrete Mathematics, stated in
`Math3.Exercises.D1.Ch13ColoringsPlanar`. Each proof here is complete.
-/

namespace Math3.Solutions.D1

open SimpleGraph Math3.Exercises.D1

/-- Solution of the exercise `exr:col-lean-cycle`: the theorem of Mathlib for odd cycles, and a
subgraph of `K_5`, which has a coloring with its 5 vertices. -/
@[book "exr:col-lean-cycle"]
theorem colLeanCycle : ColLeanCycle :=
  ⟨chromaticNumber_cycleGraph_of_odd 7 (by omega) ⟨3, rfl⟩, fun G h =>
    Colorable.mono_left h (by simpa using (completeGraph (Fin 5)).colorable_of_fintype)⟩

/-- The closed walk `0, 1, 2, 0` of length 3 in the complete graph on `Fin 3`. -/
def colTriangle : (completeGraph (Fin 3)).Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (by decide) .nil))

/-- Solution of the exercise `exr:col-lean-bipartite`, with the closed walk `colTriangle` of
length 3. -/
@[book "exr:col-lean-bipartite"]
theorem colLeanBipartite : ColLeanBipartite :=
  colTriangle.three_le_chromaticNumber_of_odd_loop ⟨1, rfl⟩

end Math3.Solutions.D1
