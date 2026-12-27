/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.StrongLaw
import Math3.Core

/-!
# P3 Chapter 4: The strong law of large numbers

This module states and proves results of Chapter 4 of the volume P3.

* The truncation of a random variable at a level `c`, and its bound.
* The strong law for i.i.d. integrable random variables, by Mathlib's `strong_law_ae`.

Not stated here: Kolmogorov's maximal inequality and its lower form, Lévy's inequality, the
convergence of random series and the three series theorem, Kronecker's lemma, Kolmogorov's strong
law for variables that need not have the same law, the converse of the strong law, infinite means,
the renewal and Glivenko-Cantelli results, the law of the iterated logarithm, and the algorithms of
the chapter.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Definition (truncation).** Let `X` be a random variable and `c > 0`. The truncation of `X`
at the level `c` is `Y = X 1{|X| ≤ c}`. It is bounded by `c`, so it has all moments, and `Y = X`
on the event `{|X| ≤ c}`.

In Lean: the indicator of the event `{|X| ≤ c}` times `X`. The three facts are
`slawTruncation_abs_le`, `slawTruncation_memLp` and `slawTruncation_eq`. -/
@[book "def:slaw-truncation"]
noncomputable def slawTruncation (X : Ω → ℝ) (c : ℝ) : Ω → ℝ := {ω | |X ω| ≤ c}.indicator X

omit [MeasurableSpace Ω] in
theorem slawTruncation_abs_le (X : Ω → ℝ) {c : ℝ} (hc : 0 < c) (ω : Ω) :
    |slawTruncation X c ω| ≤ c := by
  unfold slawTruncation
  by_cases h : |X ω| ≤ c
  · rw [Set.indicator_of_mem h]
    exact h
  · rw [Set.indicator_of_notMem h, abs_zero]
    exact hc.le

omit [MeasurableSpace Ω] in
theorem slawTruncation_eq (X : Ω → ℝ) (c : ℝ) {ω : Ω} (h : |X ω| ≤ c) :
    slawTruncation X c ω = X ω :=
  Set.indicator_of_mem h _

theorem slawTruncation_memLp [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) {c : ℝ}
    (hc : 0 < c) (p : ℝ≥0∞) : MemLp (slawTruncation X c) p P :=
  MemLp.of_bound
    ((hX.indicator (measurableSet_le (continuous_abs.measurable.comp hX)
      measurable_const)).aestronglyMeasurable) c
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact slawTruncation_abs_le X hc ω)

/-- **Proposition (the strong law by truncation).** Let `X_1, X_2, …` be i.i.d. with
`E[|X_1|] < ∞` and the mean `μ`. Then `S_n / n → μ` almost surely.

In Lean: the sequence is indexed from `0`, so `S_n = X_0 + ⋯ + X_{n-1}`; i.i.d. is `iIndepFun`
with `IdentDistrib (X i) (X 0)`. The proof is Mathlib's `strong_law_ae`, which needs only
pairwise independence. -/
@[book "prop:slaw-iid-truncation"]
theorem slaw_iid_truncation [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hint : Integrable (X 0) P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop (𝓝 P[X 0]) := by
  have h := strong_law_ae X hint (fun _ _ hij ↦ hindep.indepFun hij) hident
  filter_upwards [h] with ω hω
  simpa [div_eq_inv_mul, smul_eq_mul] using hω

end Math3.P3
