/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F5.Ch07Reductions

/-!
# F5 Computability, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of F5 Computability, stated in
`Math3.Exercises.F5.Ch07Reductions`. The proof here is complete.
-/

namespace Math3.Solutions.F5

open Math3.Exercises.F5

/-- Solution of the exercise `exr:rice-lean`. The property only depends on `eval c`, so by
`ComputablePred.rice₂` its set is empty or everything. It is neither: `Code.zero` returns `0` on `0`
and `Code.succ` returns `1`. -/
@[book "exr:rice-lean"]
theorem riceLean : RiceLean := by
  delta RiceLean
  intro h
  rcases (ComputablePred.rice₂ {c : Nat.Partrec.Code | (0 : ℕ) ∈ c.eval 0}
    (fun cf cg hfg => by simp [hfg])).1 h with h0 | h1
  · have hz : Nat.Partrec.Code.zero ∈ {c : Nat.Partrec.Code | (0 : ℕ) ∈ c.eval 0} :=
      (Part.mem_some 0 : (0 : ℕ) ∈ Part.some 0)
    rw [h0] at hz
    exact hz
  · have hs : Nat.Partrec.Code.succ ∈ {c : Nat.Partrec.Code | (0 : ℕ) ∈ c.eval 0} := by
      rw [h1]
      trivial
    have hs' : (0 : ℕ) ∈ (Part.some 1 : Part ℕ) := hs
    exact absurd (Part.mem_some_iff.1 hs') (by decide)

end Math3.Solutions.F5
