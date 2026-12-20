/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G1.Ch05Compact

/-!
# G1 Topology, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of G1 Topology, stated in
`Math3.Exercises.G1.Ch05Compact`. The proof here is complete.
-/

namespace Math3.Solutions.G1

open Math3.Exercises.G1

/-- Solution of the exercise `exr:tcpt-lean`.
The two parts are `IsClosed.isCompact` and `IsCompact.isClosed`. -/
@[book "exr:tcpt-lean"]
theorem tcptLean : TcptLean :=
  ⟨fun _ _ _ _ h => h.isCompact, fun _ _ _ _ h => h.isClosed⟩

end Math3.Solutions.G1
