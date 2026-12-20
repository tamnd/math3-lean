/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G1.Ch08FiltersNets

/-!
# G1 Topology, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of G1 Topology, stated in
`Math3.Exercises.G1.Ch08FiltersNets`. The proof here is complete.
-/

namespace Math3.Solutions.G1

open Math3.Exercises.G1

/-- Solution of the exercise `exr:fil-lean`.
The two parts are `tendsto_nhds_unique` and `isCompact_iff_ultrafilter_le_nhds`. -/
@[book "exr:fil-lean"]
theorem filLean : FilLean :=
  ⟨fun _ _ _ _ _ _ ha hb => tendsto_nhds_unique ha hb, fun _ _ _ h =>
    isCompact_iff_ultrafilter_le_nhds.mpr fun U hU => h U (Filter.le_principal_iff.mp hU)⟩

end Math3.Solutions.G1
