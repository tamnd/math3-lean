/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Combinatorics.Derangements.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Math3.Core

/-!
# D2 Chapter 11: Coefficient Asymptotics

The statements of Chapter 11 of D2 Combinatorics. A sequence is a function `ℕ → ℝ` or `ℕ → ℂ`,
and the generating function `A(z) = ∑ a_n z^n` is the sum `∑' n, a n * z ^ n`. Stirling's formula
comes from Mathlib's `Stirling.tendsto_stirlingSeq_sqrt_pi`, and the derangements from
`numDerangements_tendsto_inv_e`.

These statements are not stated here: the ratio test `lem:acf-ratio`, the rational functions
`prop:acf-rational-growth` and `thm:acf-rational-asymptotics`, the radius of convergence
`thm:acf-growth-radius`, the theorem of Vivanti and Pringsheim `thm:acf-pringsheim`, one simple pole
`thm:acf-meromorphic`, the ordered set partitions `prop:acf-surjections`, the error term and the
nearest integer in `prop:acf-derangements`, the saddle point `def:acf-saddle-point`, the bounds
`prop:acf-bell-bound`, `prop:acf-partition-bound` and `prop:acf-partition-lower`, Hayman's theorem
`thm:acf-saddle-point`, the standard scale `thm:acf-standard-scale`, the Catalan numbers
`prop:acf-catalan`, the transfer theorem `thm:acf-transfer`, and the partition asymptotics
`thm:acf-partition-log` and `thm:acf-hardy-ramanujan`.
-/

namespace Math3.D2

open Filter Topology
open scoped Nat

/-! ### Growth rates and singularities -/

/-- A sequence `(a_n)` has the exponential growth rate `K ≥ 0` when for each `ε > 0`:
`|a_n| ≤ (K + ε)^n` for all large `n`, and `|a_n| ≥ (K - ε)^n` for infinitely many `n`.

In Lean: the finite case only. The growth rate `∞` is not stated. -/
@[book "def:acf-growth-rate"]
def HasGrowthRateBook (a : ℕ → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ ε > 0, (∀ᶠ n in atTop, |a n| ≤ (K + ε) ^ n) ∧ ∃ᶠ n in atTop, (K - ε) ^ n ≤ |a n|

/-- Let `A(z) = ∑ a_n z^n` have the radius of convergence `R` with `0 < R < ∞`. A dominant
singularity of `A` is a point `ζ` with `|ζ| = R` such that `A` cannot be extended to an analytic
function on any disc around `ζ`.

In Lean: no function `F` that is analytic on a disc around `ζ` agrees with `∑' n, a n * z ^ n` on
the part of the disc inside `|z| < R`. -/
@[book "def:acf-dominant-singularity"]
def IsDominantSingularityBook (a : ℕ → ℂ) (R : ℝ) (ζ : ℂ) : Prop :=
  ‖ζ‖ = R ∧ ¬∃ r > 0, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball ζ r) ∧
    ∀ z ∈ Metric.ball ζ r ∩ Metric.ball 0 R, F z = ∑' n, a n * z ^ n

/-! ### Derangements -/

/-- The numbers `D_n` of derangements of `[n]` satisfy `D_n / n! = e^{-1} + O(r^{-n})` for each
`r > 1`, and `D_n` is the nearest integer to `n!/e` for `n ≥ 1`.

In Lean: only the limit `D_n / n! → e^{-1}`. The error term and the nearest integer are not
stated. -/
@[book "prop:acf-derangements"]
theorem derangements_limit_book :
    Tendsto (fun n => (numDerangements n : ℝ) / n !) atTop (𝓝 (Real.exp (-1))) :=
  numDerangements_tendsto_inv_e

/-! ### Saddle points -/

/-- The saddle point bound: let `a_n ≥ 0` for all `n`, and let `A(r) = ∑ a_k r^k` converge for
`0 < r < R`. Then `a_n ≤ A(r) / r^n` for each `n` and each such `r`.

In Lean: the bound for each `r > 0` at which the series converges. -/
@[book "thm:acf-saddle-bound"]
theorem saddle_bound_book (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (r : ℝ) (hr : 0 < r)
    (hs : Summable fun k => a k * r ^ k) (n : ℕ) :
    a n ≤ (∑' k, a k * r ^ k) / r ^ n := by
  rw [le_div_iff₀ (pow_pos hr n)]
  exact hs.le_tsum n fun j _ => mul_nonneg (ha j) (pow_nonneg hr.le j)

/-- Stirling's formula: `n! ∼ √(2πn) (n/e)^n`.

In Lean: the ratio `n! / (√(2πn) (n/e)^n)` tends to 1. -/
@[book "cor:acf-stirling"]
theorem stirling_book :
    Tendsto (fun n : ℕ => (n ! : ℝ) / (√(2 * Real.pi * n) * (n / Real.exp 1) ^ n)) atTop (𝓝 1) := by
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi.div_const √Real.pi
  rw [div_self hπ] at h
  refine h.congr fun n => ?_
  unfold Stirling.stirlingSeq
  rw [show (2 * Real.pi * n : ℝ) = 2 * n * Real.pi by ring,
    Real.sqrt_mul (x := 2 * n) (by positivity) Real.pi]
  ring

end Math3.D2
