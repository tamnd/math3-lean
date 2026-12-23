/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A10.Ch08SpectralSequences

/-!
# A10 Homological Algebra, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of A10 Homological Algebra, stated in
`Math3.Exercises.A10.Ch08SpectralSequences`. The proof here is complete.
-/

universe u v

open CategoryTheory Limits

namespace Math3.Solutions.A10

open Math3.Exercises.A10

/-- Solution of the exercise `exr:spsq-lean-row`.
If the source or the target is not in the row $0$, it is a zero object. If both are in
the row $0$, then $(p', q') = (p, q) + (2, -1)$ is false, and the differential is $0$ because
the shape of the complex has no arrow there. -/
@[book "exr:spsq-lean-row"]
theorem spsqLeanRow : SpsqLeanRow.{u, v} := by
  delta SpsqLeanRow
  intro C _ _ E h pq pq'
  by_cases h1 : pq.2 = 0
  · by_cases h2 : pq'.2 = 0
    · refine (E.page 2).shape _ _ fun hr => ?_
      have h3 := congrArg Prod.snd (show pq + (2, 1 - 2) = pq' from hr)
      simp [h1, h2] at h3
    · exact (h _ h2).eq_of_tgt _ _
  · exact (h _ h1).eq_of_src _ _

end Math3.Solutions.A10
