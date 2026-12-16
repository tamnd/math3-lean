/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Math3.Core

/-!
# P1 Probability, Chapter 12: exercises

The Lean form of the exercises of Chapter 12 of P1 Probability. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.P1.Ch12MarkovChains`.
-/

open Matrix

universe u

namespace Math3.Exercises.P1

/-- **Exercise (transition matrices in Mathlib).** In Mathlib, `Matrix.rowStochastic R n` is the
set of the square matrices with nonnegative entries whose rows add up to 1, the transition
matrices of `def:transition-matrix` on a finite set. It is a submonoid of the matrices under
multiplication. Complete the proofs: the product of two transition matrices is a transition
matrix, and each power `P ^ k` of a transition matrix is a transition matrix. -/
@[book "exr:markov-lean"]
def MarkovLean : Prop :=
  (∀ (n : Type u) [Fintype n] [DecidableEq n] (P Q : Matrix n n ℝ),
    P ∈ rowStochastic ℝ n → Q ∈ rowStochastic ℝ n → P * Q ∈ rowStochastic ℝ n) ∧
  ∀ (n : Type u) [Fintype n] [DecidableEq n] (P : Matrix n n ℝ),
    P ∈ rowStochastic ℝ n → ∀ k : ℕ, P ^ k ∈ rowStochastic ℝ n

/-- Replace `sorry` by your proof. -/
theorem markovLean : MarkovLean.{u} := by
  sorry

end Math3.Exercises.P1
