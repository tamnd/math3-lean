/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Math3.Exercises.P1.Ch13Simulation

/-!
# P1 Probability, Chapter 13: solutions

The solutions of the Lean exercises of Chapter 13 of P1 Probability. Each proof here is
complete.
-/

open MeasureTheory Set

namespace Math3.Solutions.P1

/-- Solution of the exercise `exr:sim-lean`. By the switching rule the set is
`(0, 1] ∩ (-∞, F(x)]`. If `F(x) ≤ 0` it is empty, and otherwise it is the interval
`(0, F(x)]`, of the length `F(x)`, since `F(x) ≤ 1`. -/
@[book "exr:sim-lean"]
theorem simLean : Math3.Exercises.P1.SimLean := by
  intro F G hF hG x
  have hset : {u : ℝ | u ∈ Ioc 0 1 ∧ G u ≤ x} = Ioc 0 (F x) := by
    ext u
    simp only [mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨hu, h⟩
      exact ⟨hu.1, (hG u hu x).1 h⟩
    · rintro ⟨h0, h1⟩
      have hu : u ∈ Ioc (0 : ℝ) 1 := ⟨h0, h1.trans (hF x)⟩
      exact ⟨hu, (hG u hu x).2 h1⟩
  rw [hset, Real.volume_Ioc, sub_zero]

end Math3.Solutions.P1
