/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F5.Ch01RegisterMachines

/-!
# F5 Computability, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of F5 Computability, stated in
`Math3.Exercises.F5.Ch01RegisterMachines`. The proof here is complete.
-/

namespace Math3.Solutions.F5

open Math3.Exercises.F5

/-- Solution of the exercise `exr:rgm-lean`. `Nat.unpair` undoes `Nat.pair`, which gives the first
part and injectivity, and `Nat.pair_unpair` gives surjectivity. -/
@[book "exr:rgm-lean"]
theorem rgmLean : RgmLean := by
  delta RgmLean
  refine ⟨Nat.unpair_pair 3 5, by decide, ?_, fun n => ⟨n.unpair, Nat.pair_unpair n⟩⟩
  intro a b h
  have h' := congrArg Nat.unpair h
  simp only [Nat.unpair_pair] at h'
  exact h'

end Math3.Solutions.F5
