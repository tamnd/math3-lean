/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N3.Ch04Compactness

/-!
# N3 Real Analysis, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of N3 Real Analysis, stated in
`Math3.Exercises.N3.Ch04Compactness`. The proof here is complete.
-/

namespace Math3.Solutions.N3

open Math3.Exercises.N3

/-- Solution of the exercise `exr:cpt-compact-lean`. Each part is one lemma of Mathlib, as the
exercise says. -/
@[book "exr:cpt-compact-lean"]
theorem cptCompactLean : CptCompactLean :=
  ⟨isCompact_Icc, fun _ _ _ hs => ⟨hs.isClosed, hs.isBounded⟩,
    fun _ hc hb => Metric.isCompact_of_isClosed_isBounded hc hb⟩

end Math3.Solutions.N3
