/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G1.Ch07UrysohnTietze

/-!
# G1 Topology, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of G1 Topology, stated in
`Math3.Exercises.G1.Ch07UrysohnTietze`. The proof here is complete.
-/

namespace Math3.Solutions.G1

open Math3.Exercises.G1

/-- Solution of the exercise `exr:ury-lean`.
The statement is `normal_separation`. -/
@[book "exr:ury-lean"]
theorem uryLean : UryLean :=
  fun _ _ _ _ _ hs ht hd => normal_separation hs ht hd

end Math3.Solutions.G1
