/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G1.Ch12FunctionSpaces

/-!
# G1 Topology, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of G1 Topology, stated in
`Math3.Exercises.G1.Ch12FunctionSpaces`. The proof here is complete.
-/

namespace Math3.Solutions.G1

open Math3.Exercises.G1

/-- Solution of the exercise `exr:fsp-lean`.
The parts use `continuous_eval` and `ContinuousMap.curry`. -/
@[book "exr:fsp-lean"]
theorem fspLean : FspLean :=
  ⟨fun _ _ _ _ _ => continuous_eval, fun _ _ _ _ _ _ f hf =>
    ⟨_, (ContinuousMap.curry ⟨f, hf⟩).continuous, fun _ _ => rfl⟩, fun _ _ _ _ _ _ _ _ hg =>
    continuous_eval.comp ((hg.comp continuous_fst).prodMk continuous_snd)⟩

end Math3.Solutions.G1
