/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.P1.Ch12MarkovChains

/-!
# P1 Probability, Chapter 12: solutions

The solutions of the Lean exercises of Chapter 12 of P1 Probability. Each proof here is
complete.
-/

open Matrix

universe u

namespace Math3.Solutions.P1

/-- Solution of the exercise `exr:markov-lean`. The set `rowStochastic ℝ n` is a submonoid, so
it is closed under products and powers. The second part is the statement `P^n` is a transition
matrix of Section 2, and the product is the step of its induction on `k`. -/
@[book "exr:markov-lean"]
theorem markovLean : Math3.Exercises.P1.MarkovLean.{u} :=
  ⟨fun _ _ _ _ _ hP hQ => mul_mem hP hQ, fun _ _ _ _ hP k => pow_mem hP k⟩

end Math3.Solutions.P1
