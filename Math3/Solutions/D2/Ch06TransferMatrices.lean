/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D2.Ch06TransferMatrices

/-!
# D2 Combinatorics, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of D2 Combinatorics, stated in
`Math3.Exercises.D2.Ch06TransferMatrices`. The proof here is complete.
-/

namespace Math3.Solutions.D2

open Math3.Exercises.D2

/-- Solution of the exercise `exr:tfm-multiples-of-three`. The state after a word is its value
modulo 3, since a letter `b` takes the value `k` to `2k + b`. The only accepting state is 0. -/
@[book "exr:tfm-multiples-of-three"]
theorem tfmMultiplesOfThree : TfmMultiplesOfThree :=
  let M : DFA Bool (Fin 3) :=
    ⟨fun s b => ⟨(2 * s.val + b.toNat) % 3, Nat.mod_lt _ (by norm_num)⟩, 0, {0}⟩
  Exists.intro M fun w => by
    have key : ∀ (w : List Bool) (s : Fin 3) (k : ℕ), s.val = k % 3 →
        (M.evalFrom s w).val = w.foldl (fun k b => 2 * k + b.toNat) k % 3 := by
      intro w
      induction w with
      | nil =>
        intro s k h
        rw [DFA.evalFrom_nil, List.foldl_nil]
        exact h
      | cons a w ih =>
        intro s k h
        rw [DFA.evalFrom_cons, List.foldl_cons]
        apply ih
        change (2 * s.val + a.toNat) % 3 = (2 * k + a.toNat) % 3
        omega
    have h := key w 0 0 rfl
    change M.evalFrom 0 w ∈ ({0} : Set (Fin 3)) ↔ _
    rw [Set.mem_singleton_iff, Fin.ext_iff, h, Fin.val_zero]
    omega

end Math3.Solutions.D2
