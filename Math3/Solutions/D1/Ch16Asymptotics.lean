/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D1.Ch16Asymptotics

/-!
# D1 Discrete Mathematics, Chapter 16: solutions

The solutions of the Lean exercises of Chapter 16 of D1 Discrete Mathematics, stated in
`Math3.Exercises.D1.Ch16Asymptotics`. Each proof here is complete.
-/

namespace Math3.Solutions.D1

open Math3.Exercises.D1

/-- Solution of the exercise `exr:asy-lean`, from the two library facts. -/
@[book "exr:asy-lean"]
theorem asyLean : AsyLean := fun l =>
  ⟨List.sortedLE_mergeSort, List.mergeSort_perm l _⟩

end Math3.Solutions.D1
