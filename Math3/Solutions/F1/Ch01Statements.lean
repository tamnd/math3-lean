/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F1.Ch01Statements

/-!
# F1 Proofs, Chapter 1: solutions

The solutions of the Lean exercises of Chapter 1 of F1 Proofs. Each proof here is complete.
-/

namespace Math3.Solutions.F1

/-- Solution of the exercise `exr:stmt-lean-read`. The pair `⟨hp, hq⟩` proves `p ∧ q`. A proof
`h` of `p ∧ (q ∧ r)` has a second part `h.2`, a proof of `q ∧ r`, and its second part `h.2.2`
proves `r`. -/
@[book "exr:stmt-lean-read"]
theorem stmtLeanRead : Math3.Exercises.F1.StmtLeanRead :=
  ⟨fun _ _ hp hq => ⟨hp, hq⟩, fun _ _ _ h => h.2.2⟩

/-- Solution of the exercise `exr:stmt-lean-change`. Each line takes the proofs it is given and
puts them together: `h.1` for the first part, `hqr (hpq hp)` for the chain rule, and the pair
`⟨hpq hp, hpr hp⟩` for the third. -/
@[book "exr:stmt-lean-change"]
theorem stmtLeanChange : Math3.Exercises.F1.StmtLeanChange :=
  ⟨fun _ _ h => h.1, fun _ _ _ hpq hqr hp => hqr (hpq hp),
    fun _ _ _ hpq hpr hp => ⟨hpq hp, hpr hp⟩⟩

end Math3.Solutions.F1
