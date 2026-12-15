/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Math3.Exercises.F1.Ch03Proofs

/-!
# F1 Proofs, Chapter 3: solutions

The solutions of the Lean exercises of Chapter 3 of F1 Proofs. Each proof here is complete.
-/

namespace Math3.Solutions.F1

/-- Solution of the exercise `exr:sum-of-two-evens`. Write $m = r + r$ and $n = s + s$; then
$m + n = (r + s) + (r + s)$. -/
@[book "exr:sum-of-two-evens"]
theorem sumOfTwoEvens : Math3.Exercises.F1.SumOfTwoEvens := by
  rintro m n ⟨r, rfl⟩ ⟨s, rfl⟩
  exact ⟨r + s, by omega⟩

/-- Solution of the exercise `exr:pf-lean-change-line`. For `m - n` the witness is `k - l`, and
for `m + n + 4` it is `k + l + 3`. The other lines stay the same. -/
@[book "exr:pf-lean-change-line"]
theorem pfLeanChangeLine : Math3.Exercises.F1.PfLeanChangeLine := by
  refine ⟨?_, ?_⟩
  · intro m n hm hn
    rcases hm with ⟨k, hk⟩
    rcases hn with ⟨l, hl⟩
    exact ⟨k - l, by omega⟩
  · intro m n hm hn
    rcases hm with ⟨k, hk⟩
    rcases hn with ⟨l, hl⟩
    exact ⟨k + l + 3, by omega⟩

/-- Solution of the exercise `exr:pf-lean-parity`. If `n = 2k + 1`, then `n + 2 = 2(k + 1) + 1`.
If `n = r + r`, then `n * n = r(r + r) + r(r + r)`. And `2n + 7 = 2(n + 3) + 1`. -/
@[book "exr:pf-lean-parity"]
theorem pfLeanParity : Math3.Exercises.F1.PfLeanParity := by
  refine ⟨?_, ?_, ?_⟩
  · intro n h
    rcases h with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  · intro n h
    rcases h with ⟨r, hr⟩
    exact ⟨r * (r + r), by rw [hr]; ring⟩
  · intro n
    exact ⟨n + 3, by ring⟩

end Math3.Solutions.F1
