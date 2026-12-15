/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance
import Math3.Core

/-!
# P1 Chapter 4: Expectation

This module states and proves the results of Chapter 4 of the volume P1. A probability space is a
measurable space `Ω` with a measure `P` and `[IsProbabilityMeasure P]`, and a random variable is a
measurable function `X : Ω → ℝ`.

* `ExHasDiscreteExpectation` and `exDiscreteExpectation` are the expectation of a discrete random
  variable (`ExIsDiscrete`), as a sum over its values. `ExHasDensityExpectation` and
  `exDensityExpectation` are the expectation of a random variable with a density (`ExHasDensity`),
  as an integral over the line.
* The general expectation: `exPsi n` rounds down to the grid of step `2⁻ⁿ`, `exPosExpectation` is
  the limit of the means of `exPsi n X`, and `ExIntegrable` and `exExpectation` give the
  expectation of a random variable of any sign. They agree with Mathlib's lower integral `∫⁻`,
  `Integrable` and integral `P[X]`, and from then on the module uses the Mathlib notions.
* The general expectation extends the two cases, and the law of the unconscious statistician
  holds for discrete laws and for densities.
* Linearity and monotonicity, the variance `exVariance` and the standard deviation `exStdDev`
  with their rules, the moments `exMoment` and `exCentralMoment`, and the lower moments.
* The inequalities of Markov, Chebyshev and Jensen, the supporting line of a convex function, the
  zero variance, and the tail formula.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Math3.P1

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Discrete random variables -/

/-- A random variable `X` is discrete with values in the countable set `S` when it is measurable
and `P(X ∈ S) = 1`. -/
def ExIsDiscrete (P : Measure Ω) (X : Ω → ℝ) (S : Set ℝ) : Prop :=
  Measurable X ∧ S.Countable ∧ ∀ᵐ ω ∂P, X ω ∈ S

/-- **Expectation of a discrete random variable.** Let `X` be a discrete random variable with
values in a countable set `S` and the probability mass function `p_X`. If
`∑_{x ∈ S} |x| p_X(x) < ∞`, then `X` has an expectation, also called its mean, and it is the number
`E[X] = ∑_{x ∈ S} x p_X(x)`. If the sum of `|x| p_X(x)` is infinite, then `X` has no expectation.

In Lean: `p_X(x)` is `P (X ⁻¹' {x})`, and the sum of `|x| p_X(x)` is taken in `[0, ∞]`. -/
@[book "def:expectation-discrete"]
def ExHasDiscreteExpectation (P : Measure Ω) (X : Ω → ℝ) (S : Set ℝ) : Prop :=
  ∑' x : S, ENNReal.ofReal |(x : ℝ)| * P (X ⁻¹' {(x : ℝ)}) < ∞

/-- **Expectation of a discrete random variable.** The expectation `E[X] = ∑_{x ∈ S} x p_X(x)` of
a discrete random variable with values in `S`.

In Lean: `p_X(x)` is `P.real (X ⁻¹' {x})`. The number has the meaning of the book only when
`ExHasDiscreteExpectation P X S` holds. -/
@[book "def:expectation-discrete"]
noncomputable def exDiscreteExpectation (P : Measure Ω) (X : Ω → ℝ) (S : Set ℝ) : ℝ :=
  ∑' x : S, (x : ℝ) * P.real (X ⁻¹' {(x : ℝ)})

section Discrete

variable {P : Measure Ω} {X : Ω → ℝ} {S : Set ℝ}

omit [MeasurableSpace Ω] in
theorem exIsDiscrete_iUnion (X : Ω → ℝ) (S : Set ℝ) :
    (⋃ x : S, X ⁻¹' {(x : ℝ)}) = X ⁻¹' S := by
  ext ω
  simp

theorem exIsDiscrete_restrict (hX : ExIsDiscrete P X S) :
    P.restrict (⋃ x : S, X ⁻¹' {(x : ℝ)}) = P := by
  rw [exIsDiscrete_iUnion X S]
  exact Measure.restrict_eq_self_of_ae_mem hX.2.2

omit [MeasurableSpace Ω] in
theorem exIsDiscrete_disjoint (X : Ω → ℝ) (S : Set ℝ) :
    Pairwise (Function.onFun Disjoint fun x : S => X ⁻¹' {(x : ℝ)}) :=
  fun _ _ hxy => (Set.disjoint_singleton.2 fun h => hxy (Subtype.ext h)).preimage X

/-- The lower integral of `g(X)` for a discrete `X` is a sum over the values of `X`. -/
theorem ex_lintegral_discrete (hX : ExIsDiscrete P X S) (g : ℝ → ℝ≥0∞) :
    ∫⁻ ω, g (X ω) ∂P = ∑' x : S, g x * P (X ⁻¹' {(x : ℝ)}) := by
  have : Countable S := hX.2.1.to_subtype
  calc ∫⁻ ω, g (X ω) ∂P = ∫⁻ ω in ⋃ x : S, X ⁻¹' {(x : ℝ)}, g (X ω) ∂P := by
        rw [exIsDiscrete_restrict hX]
    _ = ∑' x : S, ∫⁻ ω in X ⁻¹' {(x : ℝ)}, g (X ω) ∂P :=
        lintegral_iUnion (fun _ => hX.1 (measurableSet_singleton _))
          (exIsDiscrete_disjoint X S) _
    _ = ∑' x : S, g x * P (X ⁻¹' {(x : ℝ)}) := by
        congr 1
        ext x
        rw [setLIntegral_congr_fun (g := fun _ => g x) (hX.1 (measurableSet_singleton _))
          (fun ω hω => by simp only [mem_preimage, mem_singleton_iff] at hω; rw [hω]),
          setLIntegral_const]

/-- The integral of `g(X)` for a discrete `X` is a sum over the values of `X`. -/
theorem ex_integral_discrete (hX : ExIsDiscrete P X S) (g : ℝ → ℝ)
    (hg : Integrable (fun ω => g (X ω)) P) :
    ∫ ω, g (X ω) ∂P = ∑' x : S, g x * P.real (X ⁻¹' {(x : ℝ)}) := by
  have : Countable S := hX.2.1.to_subtype
  calc ∫ ω, g (X ω) ∂P = ∫ ω in ⋃ x : S, X ⁻¹' {(x : ℝ)}, g (X ω) ∂P := by
        rw [exIsDiscrete_restrict hX]
    _ = ∑' x : S, ∫ ω in X ⁻¹' {(x : ℝ)}, g (X ω) ∂P :=
        integral_iUnion (fun _ => hX.1 (measurableSet_singleton _))
          (exIsDiscrete_disjoint X S) hg.integrableOn
    _ = ∑' x : S, g x * P.real (X ⁻¹' {(x : ℝ)}) := by
        congr 1
        ext x
        rw [setIntegral_congr_fun (g := fun _ => g x) (hX.1 (measurableSet_singleton _))
          (fun ω hω => by simp only [mem_preimage, mem_singleton_iff] at hω; rw [hω]),
          setIntegral_const, smul_eq_mul, mul_comm]

end Discrete

/-- **Sum over outcomes.** Let `(Ω, 𝒫(Ω), P)` be a discrete probability space with the weights
`p`, and let `X : Ω → ℝ`. Then `X` has an expectation exactly when
`∑_{ω ∈ Ω} |X(ω)| p(ω) < ∞`, and then `E[X] = ∑_{ω ∈ Ω} X(ω) p(ω)`.

In Lean: `Ω` is countable and each singleton is measurable, so that each set is an event, and the
weight of `ω` is `P {ω}`. To have an expectation is Mathlib's `Integrable`, and `E[X]` is the
integral `P[X]` (see `exIntegrable_iff` and `exExpectation_eq_integral`). -/
@[book "prop:exp-outcome-sum"]
theorem ex_outcome_sum [Countable Ω] [MeasurableSingletonClass Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) :
    (Integrable X P ↔ ∑' ω, ENNReal.ofReal |X ω| * P {ω} < ∞) ∧
      (Integrable X P → P[X] = ∑' ω, X ω * P.real {ω}) := by
  refine ⟨?_, fun hX => ?_⟩
  · rw [Integrable, hasFiniteIntegral_iff_norm, lintegral_countable']
    simp only [Real.norm_eq_abs, (measurable_of_countable X).aestronglyMeasurable, true_and]
  · rw [integral_countable hX]
    simp only [smul_eq_mul, mul_comm]

/-! ### Random variables with a density -/

/-- A random variable `X` has the density `f` when `f ≥ 0` is measurable and the law of `X` is
the Lebesgue measure with the density `f`. -/
def ExHasDensity (P : Measure Ω) (X : Ω → ℝ) (f : ℝ → ℝ) : Prop :=
  Measurable X ∧ Measurable f ∧ (∀ x, 0 ≤ f x) ∧
    P.map X = volume.withDensity fun x => ENNReal.ofReal (f x)

/-- **Expectation of a random variable with a density.** Let `X` be a random variable with the
density `f_X`. If `∫ |x| f_X(x) dx < ∞`, then `X` has an expectation, and it is the number
`E[X] = ∫ x f_X(x) dx`. If the integral of `|x| f_X(x)` is infinite, then `X` has no expectation.

In Lean: the integral of `|x| f(x)` is the lower Lebesgue integral over `ℝ`, in `[0, ∞]`. -/
@[book "def:expectation-density"]
def ExHasDensityExpectation (f : ℝ → ℝ) : Prop :=
  ∫⁻ x, ENNReal.ofReal (|x| * f x) < ∞

/-- **Expectation of a random variable with a density.** The expectation `E[X] = ∫ x f_X(x) dx` of
a random variable with the density `f`.

In Lean: the integral is the Lebesgue integral over `ℝ`. The number has the meaning of the book
only when `ExHasDensityExpectation f` holds. -/
@[book "def:expectation-density"]
noncomputable def exDensityExpectation (f : ℝ → ℝ) : ℝ :=
  ∫ x, x * f x

/-! ### The general definition -/

/-- The rounding `ψ_n(x) = min(n, 2⁻ⁿ ⌊2ⁿ x⌋)` to the grid of step `2⁻ⁿ`, cut off at `n`. -/
noncomputable def exPsi (n : ℕ) (x : ℝ) : ℝ :=
  min (n : ℝ) ((2 : ℝ)⁻¹ ^ n * ⌊(2 : ℝ) ^ n * x⌋)

theorem ex_floor_le (n : ℕ) (x : ℝ) : (2 : ℝ)⁻¹ ^ n * ⌊(2 : ℝ) ^ n * x⌋ ≤ x := by
  have hp : (0 : ℝ) ≤ 2⁻¹ ^ n := by positivity
  calc (2 : ℝ)⁻¹ ^ n * ⌊(2 : ℝ) ^ n * x⌋ ≤ 2⁻¹ ^ n * (2 ^ n * x) :=
        mul_le_mul_of_nonneg_left (Int.floor_le _) hp
    _ = x := by rw [← mul_assoc, ← mul_pow]; norm_num

/-- `ψ_n(x) ≤ x`. -/
theorem exPsi_le (n : ℕ) (x : ℝ) : exPsi n x ≤ x :=
  min_le_of_right_le (ex_floor_le n x)

/-- `ψ_n(x) ≤ ψ_{n+1}(x)`, since `⌊2^{n+1} x⌋ ≥ 2 ⌊2ⁿ x⌋`. -/
theorem exPsi_mono (x : ℝ) : Monotone fun n => exPsi n x := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold exPsi
  refine min_le_min (by push_cast; linarith) ?_
  have h2 : (2 * ⌊(2 : ℝ) ^ n * x⌋ : ℤ) ≤ ⌊(2 : ℝ) ^ (n + 1) * x⌋ := by
    rw [Int.le_floor, pow_succ]
    push_cast
    nlinarith [Int.floor_le ((2 : ℝ) ^ n * x)]
  have h3 : ((2 * ⌊(2 : ℝ) ^ n * x⌋ : ℤ) : ℝ) ≤ ⌊(2 : ℝ) ^ (n + 1) * x⌋ := by exact_mod_cast h2
  push_cast at h3
  have hp : (0 : ℝ) ≤ 2⁻¹ ^ (n + 1) := by positivity
  calc (2 : ℝ)⁻¹ ^ n * ⌊(2 : ℝ) ^ n * x⌋ = 2⁻¹ ^ (n + 1) * (2 * ⌊(2 : ℝ) ^ n * x⌋) := by ring
    _ ≤ 2⁻¹ ^ (n + 1) * ⌊(2 : ℝ) ^ (n + 1) * x⌋ := mul_le_mul_of_nonneg_left h3 hp

/-- `ψ_n(x) → x`. -/
theorem exPsi_tendsto (x : ℝ) : Tendsto (fun n => exPsi n x) atTop (𝓝 x) := by
  have hev : (fun n : ℕ => (2 : ℝ)⁻¹ ^ n * ⌊(2 : ℝ) ^ n * x⌋) =ᶠ[atTop] fun n => exPsi n x := by
    obtain ⟨N, hN⟩ := exists_nat_ge x
    filter_upwards [eventually_ge_atTop N] with n hn
    unfold exPsi
    refine (min_eq_right ?_).symm
    calc (2 : ℝ)⁻¹ ^ n * ⌊(2 : ℝ) ^ n * x⌋ ≤ x := ex_floor_le n x
      _ ≤ N := hN
      _ ≤ n := by exact_mod_cast hn
  refine Tendsto.congr' hev ?_
  have h0 : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlo : Tendsto (fun n : ℕ => x - (2 : ℝ)⁻¹ ^ n) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n => ?_)
    (fun n => ex_floor_le n x)
  have h := Int.lt_floor_add_one ((2 : ℝ) ^ n * x)
  have hp : (0 : ℝ) < 2⁻¹ ^ n := by positivity
  have h1 := mul_lt_mul_of_pos_left h hp
  have hinv : (2 : ℝ)⁻¹ ^ n * (2 ^ n * x) = x := by rw [← mul_assoc, ← mul_pow]; norm_num
  rw [hinv, mul_add, mul_one] at h1
  change x - 2⁻¹ ^ n ≤ 2⁻¹ ^ n * ⌊(2 : ℝ) ^ n * x⌋
  linarith

theorem exPsi_measurable (n : ℕ) : Measurable (exPsi n) := by
  unfold exPsi
  exact measurable_const.min (measurable_const.mul
    ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (measurable_const.mul measurable_id).floor))

/-- **Expectation of a random variable.** Let `X ≥ 0` be a random variable on a probability
space. Its expectation is the limit `E[X] = lim_{n → ∞} E[ψ_n(X)] ∈ [0, ∞]` of an increasing
sequence.

In Lean: `E[ψ_n(X)]` is the lower integral of a function with finitely many values, and the limit
of the increasing sequence is its supremum. The index `n` starts at 0, which adds the term 0. -/
@[book "def:expectation-general"]
noncomputable def exPosExpectation (P : Measure Ω) (X : Ω → ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (exPsi n (X ω)) ∂P

/-- **Expectation of a random variable.** A random variable `X` is integrable when
`E[|X|] < ∞`. -/
@[book "def:expectation-general"]
def ExIntegrable (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  Measurable X ∧ exPosExpectation P (fun ω => |X ω|) < ∞

/-- **Expectation of a random variable.** Put `X⁺ = max(X, 0)` and `X⁻ = max(-X, 0)`. For an
integrable `X`, the numbers `E[X⁺]` and `E[X⁻]` are finite, and the expectation of `X` is
`E[X] = E[X⁺] - E[X⁻]`.

In Lean: the number has the meaning of the book only when `ExIntegrable P X` holds. -/
@[book "def:expectation-general"]
noncomputable def exExpectation (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  (exPosExpectation P fun ω => max (X ω) 0).toReal -
    (exPosExpectation P fun ω => max (-X ω) 0).toReal

section General

variable {P : Measure Ω}

/-- The expectation of the book is Mathlib's lower integral `∫⁻ ω, ENNReal.ofReal (X ω) ∂P`. For
`X ≥ 0` this is the integral of `X`, and in general it is the integral of `X⁺`. -/
theorem exPosExpectation_eq_lintegral {X : Ω → ℝ} (hX : Measurable X) :
    exPosExpectation P X = ∫⁻ ω, ENNReal.ofReal (X ω) ∂P := by
  have hf : ∀ n, Measurable fun ω => ENNReal.ofReal (exPsi n (X ω)) :=
    fun n => ((exPsi_measurable n).comp hX).ennreal_ofReal
  have hmono : Monotone fun n ω => ENNReal.ofReal (exPsi n (X ω)) :=
    fun _ _ hmk _ => ENNReal.ofReal_le_ofReal (exPsi_mono _ hmk)
  unfold exPosExpectation
  rw [← lintegral_iSup hf hmono]
  refine lintegral_congr fun ω => ?_
  exact iSup_eq_of_tendsto (fun _ _ hmk => ENNReal.ofReal_le_ofReal (exPsi_mono _ hmk))
    ((ENNReal.continuous_ofReal.tendsto _).comp (exPsi_tendsto (X ω)))

/-- A random variable is integrable in the sense of the book exactly when it is integrable in
Mathlib's sense. -/
theorem exIntegrable_iff {X : Ω → ℝ} (hX : Measurable X) : ExIntegrable P X ↔ Integrable X P := by
  have habs : Measurable fun ω => |X ω| := continuous_abs.measurable.comp hX
  unfold ExIntegrable
  rw [exPosExpectation_eq_lintegral habs, Integrable,
    hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, hX, hX.aestronglyMeasurable, true_and]

theorem ex_ofReal_max_zero (y : ℝ) : ENNReal.ofReal (max y 0) = ENNReal.ofReal y := by
  rcases le_total y 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- The expectation of the book is Mathlib's integral `P[X]`. -/
theorem exExpectation_eq_integral {X : Ω → ℝ} (hX : Measurable X) (hXi : Integrable X P) :
    exExpectation P X = P[X] := by
  have hp : Measurable fun ω => max (X ω) 0 := hX.max measurable_const
  have hn : Measurable fun ω => max (-X ω) 0 := hX.neg.max measurable_const
  unfold exExpectation
  rw [exPosExpectation_eq_lintegral hp, exPosExpectation_eq_lintegral hn,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hXi]
  simp only [ex_ofReal_max_zero]

end General

/-! ### The general expectation extends the two cases -/

section Agree

variable {P : Measure Ω}

/-- **The general expectation extends the two cases, part 1.** Let `X ≥ 0` be a random variable,
and let `Y₁ ≤ Y₂ ≤ ⋯` be random variables with finitely many values that tend to `X` at each
outcome, with `Yₙ ≥ 0`. Then `E[Yₙ] → E[X]`. -/
@[book "thm:exp-general-agrees"]
theorem ex_general_agrees_limit [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : ℕ → Ω → ℝ}
    (hX : Measurable X) (_hX0 : ∀ ω, 0 ≤ X ω) (hY : ∀ n, Measurable (Y n))
    (_hYfin : ∀ n, (range (Y n)).Finite) (_hY0 : ∀ n ω, 0 ≤ Y n ω)
    (hmono : ∀ n ω, Y n ω ≤ Y (n + 1) ω)
    (hlim : ∀ ω, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω))) :
    Tendsto (fun n => exPosExpectation P (Y n)) atTop (𝓝 (exPosExpectation P X)) := by
  simp only [exPosExpectation_eq_lintegral (hY _), exPosExpectation_eq_lintegral hX]
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n => (hY n).ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · exact monotone_nat_of_le_succ fun n => ENNReal.ofReal_le_ofReal (hmono n ω)
  · exact (ENNReal.continuous_ofReal.tendsto _).comp (hlim ω)

/-- **Law of the unconscious statistician, part 1.** Let `X` be a discrete random variable with
the values `x ∈ S`, and `g : ℝ → ℝ` a function such that `g(X)` is a random variable. Then `g(X)`
is integrable exactly when `∑_{x ∈ S} |g(x)| p_X(x) < ∞`, and then
`E[g(X)] = ∑_{x ∈ S} g(x) p_X(x)`.

In Lean: the sum of `|g(x)| p_X(x)` is taken in `[0, ∞]`; integrable is Mathlib's `Integrable`
and `E` is the integral (see `exIntegrable_iff` and `exExpectation_eq_integral`). -/
@[book "thm:lotus"]
theorem ex_lotus_discrete [IsProbabilityMeasure P] {X : Ω → ℝ} {S : Set ℝ}
    (hX : ExIsDiscrete P X S) (g : ℝ → ℝ) (hg : Measurable fun ω => g (X ω)) :
    (Integrable (fun ω => g (X ω)) P ↔
        ∑' x : S, ENNReal.ofReal |g x| * P (X ⁻¹' {(x : ℝ)}) < ∞) ∧
      (Integrable (fun ω => g (X ω)) P →
        ∫ ω, g (X ω) ∂P = ∑' x : S, g x * P.real (X ⁻¹' {(x : ℝ)})) := by
  refine ⟨?_, ex_integral_discrete hX g⟩
  have hlin : ∫⁻ ω, ENNReal.ofReal |g (X ω)| ∂P =
      ∑' x : S, ENNReal.ofReal |g x| * P (X ⁻¹' {(x : ℝ)}) :=
    ex_lintegral_discrete hX fun y => ENNReal.ofReal |g y|
  rw [← hlin, Integrable, hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, hg.aestronglyMeasurable, true_and]

/-- **Law of the unconscious statistician, part 2.** Let `X` have the density `f_X`, and let `g`
be piecewise continuous. Then `g(X)` is integrable exactly when `∫ |g(x)| f_X(x) dx < ∞`, and then
`E[g(X)] = ∫ g(x) f_X(x) dx`.

In Lean: `g` is any measurable function, which covers the piecewise continuous ones. The integral
of `|g(x)| f_X(x)` is taken in `[0, ∞]`. -/
@[book "thm:lotus"]
theorem ex_lotus_density [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ}
    (hX : ExHasDensity P X f) (g : ℝ → ℝ) (hg : Measurable g) :
    (Integrable (fun ω => g (X ω)) P ↔ ∫⁻ x, ENNReal.ofReal (|g x| * f x) < ∞) ∧
      (Integrable (fun ω => g (X ω)) P → ∫ ω, g (X ω) ∂P = ∫ x, g x * f x) := by
  obtain ⟨hXm, hfm, hf0, hmap⟩ := hX
  have hgX : Measurable fun ω => g (X ω) := hg.comp hXm
  refine ⟨?_, fun _ => ?_⟩
  · have hlin : ∫⁻ ω, ENNReal.ofReal |g (X ω)| ∂P = ∫⁻ x, ENNReal.ofReal (|g x| * f x) := by
      have hm : Measurable fun y => ENNReal.ofReal |g y| :=
        (continuous_abs.measurable.comp hg).ennreal_ofReal
      rw [← lintegral_map hm hXm, hmap,
        lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal hm]
      refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (hf0 x), mul_comm]
    rw [← hlin, Integrable, hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs, hgX.aestronglyMeasurable, true_and]
  · rw [← integral_map hXm.aemeasurable hg.aestronglyMeasurable, hmap,
      integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (hf0 x), smul_eq_mul, mul_comm]

/-- **The general expectation extends the two cases, part 2.** A discrete random variable is
integrable exactly when it has an expectation in the sense of `def:expectation-discrete`, and the
two expectations are equal. -/
@[book "thm:exp-general-agrees"]
theorem ex_general_agrees_discrete [IsProbabilityMeasure P] {X : Ω → ℝ} {S : Set ℝ}
    (hX : ExIsDiscrete P X S) :
    (ExIntegrable P X ↔ ExHasDiscreteExpectation P X S) ∧
      (ExIntegrable P X → exExpectation P X = exDiscreteExpectation P X S) := by
  have h := ex_lotus_discrete hX (fun y => y) hX.1
  rw [exIntegrable_iff hX.1]
  exact ⟨h.1, fun hi => (exExpectation_eq_integral hX.1 hi).trans (h.2 hi)⟩

/-- **The general expectation extends the two cases, part 3.** A random variable with a density
is integrable exactly when it has an expectation in the sense of `def:expectation-density`, and
the two expectations are equal. -/
@[book "thm:exp-general-agrees"]
theorem ex_general_agrees_density [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ}
    (hX : ExHasDensity P X f) :
    (ExIntegrable P X ↔ ExHasDensityExpectation f) ∧
      (ExIntegrable P X → exExpectation P X = exDensityExpectation f) := by
  have h := ex_lotus_density hX (fun y => y) measurable_id
  rw [exIntegrable_iff hX.1]
  exact ⟨h.1, fun hi => (exExpectation_eq_integral hX.1 hi).trans (h.2 hi)⟩

end Agree

/-! ### Linearity -/

/-- **Linearity and monotonicity.** Let `X` and `Y` be integrable random variables on one
probability space, and let `a, b ∈ ℝ`. Then `aX + bY` is integrable, and
`E[aX + bY] = a E[X] + b E[Y]`. If `X ≤ Y` at each outcome, then `E[X] ≤ E[Y]`.

In Lean: integrable is Mathlib's `Integrable` and `E` is the integral `P[X]`. -/
@[book "thm:linearity-expectation"]
theorem ex_linearity {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (a b : ℝ) :
    Integrable (fun ω => a * X ω + b * Y ω) P ∧
      ∫ ω, (a * X ω + b * Y ω) ∂P = a * P[X] + b * P[Y] ∧
      ((∀ ω, X ω ≤ Y ω) → P[X] ≤ P[Y]) := by
  refine ⟨(hX.const_mul a).add (hY.const_mul b), ?_, fun h => integral_mono hX hY h⟩
  rw [integral_add (hX.const_mul a) (hY.const_mul b), integral_const_mul, integral_const_mul]

/-! ### Variance and moments -/

/-- **Variance and standard deviation.** Let `X` be a random variable with `E[X²] < ∞`, and let
`μ = E[X]`. The variance of `X` is `Var(X) = E[(X - μ)²]`.

In Lean: the number has the meaning of the book when `MemLp X 2 P`. -/
@[book "def:variance"]
noncomputable def exVariance (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - P[X]) ^ 2 ∂P

/-- **Variance and standard deviation.** The standard deviation of `X` is
`σ = √Var(X)`. -/
@[book "def:variance"]
noncomputable def exStdDev (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  Real.sqrt (exVariance P X)

/-- The variance of the book is Mathlib's `variance`. -/
theorem exVariance_eq_variance {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P) :
    exVariance P X = variance X P :=
  (variance_eq_integral hX).symm

/-- **Rules for the variance.** Let `E[X²] < ∞`, and let `a, b ∈ ℝ`. Then
`Var(X) = E[X²] - E[X]²` and `Var(aX + b) = a² Var(X)`. In particular `E[X]² ≤ E[X²]`, and the
standard deviation of `aX + b` is `|a| σ_X`.

In Lean: `E[X²] < ∞` is `MemLp X 2 P`. -/
@[book "prop:variance-formula"]
theorem ex_variance_rules {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (a b : ℝ) :
    exVariance P X = ∫ ω, X ω ^ 2 ∂P - P[X] ^ 2 ∧
      exVariance P (fun ω => a * X ω + b) = a ^ 2 * exVariance P X ∧
      P[X] ^ 2 ≤ ∫ ω, X ω ^ 2 ∂P ∧
      exStdDev P (fun ω => a * X ω + b) = |a| * exStdDev P X := by
  have h1 : exVariance P X = ∫ ω, X ω ^ 2 ∂P - P[X] ^ 2 := by
    rw [exVariance_eq_variance hX.aemeasurable, variance_eq_sub hX]
    rfl
  have h2 : exVariance P (fun ω => a * X ω + b) = a ^ 2 * exVariance P X := by
    rw [exVariance_eq_variance ((hX.aemeasurable.const_mul a).add_const b),
      exVariance_eq_variance hX.aemeasurable,
      variance_add_const (hX.aestronglyMeasurable.const_mul a), variance_const_mul]
  have h0 : 0 ≤ exVariance P X := by
    rw [exVariance_eq_variance hX.aemeasurable]
    exact variance_nonneg X P
  refine ⟨h1, h2, by linarith, ?_⟩
  unfold exStdDev
  rw [h2, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

/-- **Moments.** Let `k ≥ 1` be an integer, and let `X` be a random variable with
`E[|X|^k] < ∞`. The moment of order `k` of `X` is `E[X^k]`.

In Lean: the number has the meaning of the book when `X ^ k` is integrable. -/
@[book "def:moment"]
noncomputable def exMoment (P : Measure Ω) (X : Ω → ℝ) (k : ℕ) : ℝ :=
  ∫ ω, X ω ^ k ∂P

/-- **Moments.** The central moment of order `k` of `X` is `E[(X - E[X])^k]`. -/
@[book "def:moment"]
noncomputable def exCentralMoment (P : Measure Ω) (X : Ω → ℝ) (k : ℕ) : ℝ :=
  ∫ ω, (X ω - P[X]) ^ k ∂P

/-- The moments of the book are Mathlib's `moment`. -/
theorem exMoment_eq_moment (P : Measure Ω) (X : Ω → ℝ) (k : ℕ) :
    exMoment P X k = moment X k P :=
  rfl

/-- The central moments of the book are Mathlib's `centralMoment`. -/
theorem exCentralMoment_eq_centralMoment (P : Measure Ω) (X : Ω → ℝ) (k : ℕ) :
    exCentralMoment P X k = centralMoment X k P :=
  rfl

/-- **Lower moments exist.** If `E[|X|^k] < ∞` and `1 ≤ j ≤ k`, then `E[|X|^j] < ∞`.

In Lean: `E[|X|^k]` is the lower integral, in `[0, ∞]`. -/
@[book "prop:exp-lower-moments"]
theorem ex_lower_moments {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {j k : ℕ}
    (_hj : 1 ≤ j) (hjk : j ≤ k) (hk : ∫⁻ ω, ENNReal.ofReal (|X ω| ^ k) ∂P < ∞) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ j) ∂P < ∞ := by
  have hle : ∀ ω, ENNReal.ofReal (|X ω| ^ j) ≤ 1 + ENNReal.ofReal (|X ω| ^ k) := by
    intro ω
    rcases le_total |X ω| 1 with h | h
    · calc ENNReal.ofReal (|X ω| ^ j) ≤ 1 :=
            ENNReal.ofReal_le_one.2 (pow_le_one₀ (abs_nonneg _) h)
        _ ≤ _ := le_self_add
    · calc ENNReal.ofReal (|X ω| ^ j) ≤ ENNReal.ofReal (|X ω| ^ k) :=
            ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ h hjk)
        _ ≤ _ := le_add_self
  calc ∫⁻ ω, ENNReal.ofReal (|X ω| ^ j) ∂P ≤ ∫⁻ ω, (1 + ENNReal.ofReal (|X ω| ^ k)) ∂P :=
        lintegral_mono hle
    _ = 1 + ∫⁻ ω, ENNReal.ofReal (|X ω| ^ k) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hk⟩

/-! ### The inequalities of Markov and Chebyshev -/

/-- **Markov's inequality.** Let `X ≥ 0` be a random variable, and let `a > 0`. Then
`P(X ≥ a) ≤ E[X] / a`.

In Lean: `E[X]` is the lower integral, in `[0, ∞]` (see `exPosExpectation_eq_lintegral`), so
`X` need not be integrable. -/
@[book "thm:markov-inequality"]
theorem ex_markov {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (_hX0 : ∀ ω, 0 ≤ X ω) {a : ℝ} (ha : 0 < a) :
    P {ω | a ≤ X ω} ≤ (∫⁻ ω, ENNReal.ofReal (X ω) ∂P) / ENNReal.ofReal a := by
  refine le_trans (measure_mono fun ω hω => ?_)
    (meas_ge_le_lintegral_div hX.ennreal_ofReal.aemeasurable
      (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top)
  exact ENNReal.ofReal_le_ofReal hω

/-- Markov's inequality for an integrable `X ≥ 0`, with real numbers. -/
theorem ex_markov_real {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hXi : Integrable X P) (hX0 : ∀ ω, 0 ≤ X ω) {a : ℝ} (ha : 0 < a) :
    P.real {ω | a ≤ X ω} ≤ P[X] / a := by
  rw [le_div_iff₀ ha, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hX0) hXi a

/-- **Chebyshev's inequality.** Let `X` be a random variable with `E[X²] < ∞`, with the mean `μ`
and the standard deviation `σ`. For each `t > 0`, `P(|X - μ| ≥ t) ≤ Var(X) / t²`. With `t = kσ`
for `k > 0` and `σ > 0`, this reads `P(|X - μ| ≥ kσ) ≤ 1 / k²`.

In Lean: `E[X²] < ∞` is `MemLp X 2 P`. -/
@[book "thm:chebyshev-inequality"]
theorem ex_chebyshev {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    (∀ t : ℝ, 0 < t → P {ω | t ≤ |X ω - P[X]|} ≤ ENNReal.ofReal (exVariance P X / t ^ 2)) ∧
      ∀ k : ℝ, 0 < k → 0 < exStdDev P X →
        P {ω | k * exStdDev P X ≤ |X ω - P[X]|} ≤ ENNReal.ofReal (1 / k ^ 2) := by
  have h1 : ∀ t : ℝ, 0 < t →
      P {ω | t ≤ |X ω - P[X]|} ≤ ENNReal.ofReal (exVariance P X / t ^ 2) := by
    intro t ht
    rw [exVariance_eq_variance hX.aemeasurable]
    exact meas_ge_le_variance_div_sq hX ht
  refine ⟨h1, fun k hk hσ => ?_⟩
  have h := h1 (k * exStdDev P X) (mul_pos hk hσ)
  have h0 : 0 ≤ exVariance P X := by
    rw [exVariance_eq_variance hX.aemeasurable]
    exact variance_nonneg X P
  have hV : exVariance P X = exStdDev P X ^ 2 := (Real.sq_sqrt h0).symm
  have hq : exStdDev P X ^ 2 / (k * exStdDev P X) ^ 2 = 1 / k ^ 2 := by
    field_simp
  rw [hV, hq] at h
  exact h

/-- **Zero variance.** Let `E[X²] < ∞`. Then `Var(X) = 0` exactly when `P(X = μ) = 1`, where
`μ = E[X]`.

In Lean: `E[X²] < ∞` is `MemLp X 2 P`. -/
@[book "prop:exp-variance-zero"]
theorem ex_variance_eq_zero_iff {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) : exVariance P X = 0 ↔ P {ω | X ω = P[X]} = 1 := by
  have hnull : NullMeasurableSet {ω | X ω = P[X]} P :=
    hX.aemeasurable.nullMeasurable (measurableSet_singleton _)
  rw [exVariance_eq_variance hX.aemeasurable]
  constructor
  · intro h
    have hae := ae_eq_integral_of_variance_eq_zero hX h
    rw [ae_iff_measure_eq hnull, measure_univ] at hae
    exact hae
  · intro h
    have hae : ∀ᵐ ω ∂P, X ω = P[X] := (ae_iff_measure_eq hnull).2 (by rw [measure_univ]; exact h)
    rw [variance_eq_integral hX.aemeasurable]
    exact integral_eq_zero_of_ae (hae.mono fun ω hω => by simp [hω])

/-! ### Jensen's inequality -/

/-- **Supporting line.** Let `φ` be convex on an open interval `I`, and let `m ∈ I`. There is a
number `c` such that `φ(x) ≥ φ(m) + c (x - m)` for all `x ∈ I`.

In Lean: an open interval is an open set `I` on which `φ` is convex, so `I` is convex. -/
@[book "lem:exp-supporting-line"]
theorem ex_supporting_line {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I) (hφ : ConvexOn ℝ I φ)
    {m : ℝ} (hm : m ∈ I) : ∃ c : ℝ, ∀ x ∈ I, φ m + c * (x - m) ≤ φ x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI m hm
  rw [Real.ball_eq_Ioo] at hball
  have hlo : m - ε / 2 ∈ I := hball ⟨by linarith, by linarith⟩
  have hhi : m + ε / 2 ∈ I := hball ⟨by linarith, by linarith⟩
  set L := (fun y => (φ m - φ y) / (m - y)) '' {y | y ∈ I ∧ y < m} with hL
  have hbdd : BddAbove L := by
    refine ⟨(φ (m + ε / 2) - φ m) / (m + ε / 2 - m), ?_⟩
    rintro _ ⟨y, ⟨hyI, hym⟩, rfl⟩
    exact hφ.slope_mono_adjacent hyI hhi hym (by linarith)
  have hne : L.Nonempty := ⟨_, m - ε / 2, ⟨hlo, by linarith⟩, rfl⟩
  refine ⟨sSup L, fun x hx => ?_⟩
  rcases lt_trichotomy x m with hxm | rfl | hxm
  · have h1 : (φ m - φ x) / (m - x) ≤ sSup L := le_csSup hbdd ⟨x, ⟨hx, hxm⟩, rfl⟩
    rw [div_le_iff₀ (by linarith)] at h1
    linarith
  · simp
  · have h1 : sSup L ≤ (φ x - φ m) / (x - m) := by
      refine csSup_le hne ?_
      rintro _ ⟨y, ⟨hyI, hym⟩, rfl⟩
      exact hφ.slope_mono_adjacent hyI hx hym hxm
    rw [le_div_iff₀ (by linarith)] at h1
    linarith

/-- The mean of an integrable random variable with values in an interval lies in the
interval. -/
theorem ex_integral_mem {P : Measure Ω} [IsProbabilityMeasure P] {I : Set ℝ} (hIc : Convex ℝ I)
    {X : Ω → ℝ} (hX : Integrable X P) (hXI : ∀ ω, X ω ∈ I) : P[X] ∈ I := by
  by_contra hnot
  have key : (∀ y ∈ I, P[X] < y) ∨ (∀ y ∈ I, y < P[X]) := by
    by_contra h
    push Not at h
    obtain ⟨⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩⟩ := h
    exact hnot ((convex_iff_ordConnected.1 hIc).out hy hz ⟨hy', hz'⟩)
  rcases key with h | h
  · have hi : Integrable (fun ω => X ω - P[X]) P := hX.sub (integrable_const _)
    have hint : ∫ ω, (X ω - P[X]) ∂P = 0 := by
      rw [integral_sub hX (integrable_const _)]
      simp
    have h0 := (integral_eq_zero_iff_of_nonneg
      (fun ω => show (0 : ℝ) ≤ X ω - P[X] by linarith [h _ (hXI ω)]) hi).1 hint
    obtain ⟨ω, hω⟩ := h0.exists
    have hlt := h _ (hXI ω)
    simp only [Pi.zero_apply] at hω
    linarith
  · have hi : Integrable (fun ω => P[X] - X ω) P := (integrable_const _).sub hX
    have hint : ∫ ω, (P[X] - X ω) ∂P = 0 := by
      rw [integral_sub (integrable_const _) hX]
      simp
    have h0 := (integral_eq_zero_iff_of_nonneg
      (fun ω => show (0 : ℝ) ≤ P[X] - X ω by linarith [h _ (hXI ω)]) hi).1 hint
    obtain ⟨ω, hω⟩ := h0.exists
    have hlt := h _ (hXI ω)
    simp only [Pi.zero_apply] at hω
    linarith

/-- **Jensen's inequality.** Let `φ` be convex on an open interval `I`. Let `X` be an integrable
random variable with values in `I`, such that `φ(X)` is integrable. Then `E[X] ∈ I`, and
`φ(E[X]) ≤ E[φ(X)]`.

In Lean: an open interval is an open set `I` on which `φ` is convex. -/
@[book "thm:jensen"]
theorem ex_jensen {P : Measure Ω} [IsProbabilityMeasure P] {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsOpen I) (hφ : ConvexOn ℝ I φ) {X : Ω → ℝ} (hX : Integrable X P)
    (hXI : ∀ ω, X ω ∈ I) (hφX : Integrable (fun ω => φ (X ω)) P) :
    P[X] ∈ I ∧ φ (P[X]) ≤ ∫ ω, φ (X ω) ∂P := by
  have hmem : P[X] ∈ I := ex_integral_mem hφ.1 hX hXI
  refine ⟨hmem, ?_⟩
  obtain ⟨c, hc⟩ := ex_supporting_line hI hφ hmem
  have hi : Integrable (fun ω => c * (X ω - P[X])) P :=
    (hX.sub (integrable_const _)).const_mul c
  have hle : ∫ ω, (φ (P[X]) + c * (X ω - P[X])) ∂P ≤ ∫ ω, φ (X ω) ∂P :=
    integral_mono ((integrable_const _).add hi) hφX fun ω => hc _ (hXI ω)
  have heq : ∫ ω, (φ (P[X]) + c * (X ω - P[X])) ∂P = φ (P[X]) := by
    rw [integral_add (integrable_const _) hi, integral_const_mul,
      integral_sub hX (integrable_const _)]
    simp
  linarith

/-- **Jensen's inequality, concave case.** For a concave `φ` the inequality turns:
`φ(E[X]) ≥ E[φ(X)]`. -/
@[book "thm:jensen"]
theorem ex_jensen_concave {P : Measure Ω} [IsProbabilityMeasure P] {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsOpen I) (hφ : ConcaveOn ℝ I φ) {X : Ω → ℝ} (hX : Integrable X P)
    (hXI : ∀ ω, X ω ∈ I) (hφX : Integrable (fun ω => φ (X ω)) P) :
    P[X] ∈ I ∧ ∫ ω, φ (X ω) ∂P ≤ φ (P[X]) := by
  obtain ⟨h1, h2⟩ := ex_jensen hI hφ.neg hX hXI hφX.neg
  refine ⟨h1, ?_⟩
  simp only [Pi.neg_apply, integral_neg] at h2
  linarith

/-! ### The tail formula -/

/-- **The tail formula.** (1) Let `N` be a random variable with values in `{0, 1, 2, …}`. Then,
in `[0, ∞]`, `E[N] = ∑_{n=1}^∞ P(N ≥ n)`. (2) Let `X ≥ 0` have a piecewise continuous density `f`
and the distribution function `F`. Then, in `[0, ∞]`,
`E[X] = ∫_0^∞ (1 - F(x)) dx = ∫_0^∞ P(X > x) dx`.

In Lean: `N` is a measurable function to `ℕ`, and the sum runs over `n + 1` for `n = 0, 1, 2, …`.
In part 2, `F(x)` is `P(X ≤ x)`, and `X ≥ 0` is any random variable: the density is not
needed. The expectations are lower integrals, in `[0, ∞]`. -/
@[book "prop:tail-formula"]
theorem ex_tail_formula {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ} (hN : Measurable N)
    {X : Ω → ℝ} (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) :
    ∫⁻ ω, (N ω : ℝ≥0∞) ∂P = ∑' n : ℕ, P {ω | n + 1 ≤ N ω} ∧
      ∫⁻ ω, ENNReal.ofReal (X ω) ∂P = ∫⁻ x in Ioi 0, (1 - P {ω | X ω ≤ x}) ∧
      ∫⁻ ω, ENNReal.ofReal (X ω) ∂P = ∫⁻ x in Ioi 0, P {ω | x < X ω} := by
  have hmeas : ∀ n : ℕ, MeasurableSet {ω | n + 1 ≤ N ω} :=
    fun n => hN (Set.to_countable {k : ℕ | n + 1 ≤ k}).measurableSet
  have hsum : ∀ ω, (N ω : ℝ≥0∞) = ∑' n : ℕ, {ω | n + 1 ≤ N ω}.indicator 1 ω := by
    intro ω
    have hz : ∀ n ∉ Finset.range (N ω), {ω | n + 1 ≤ N ω}.indicator (1 : Ω → ℝ≥0∞) ω = 0 := by
      intro n hn
      have : ¬ (n + 1 ≤ N ω) := by simp only [Finset.mem_range] at hn; omega
      exact Set.indicator_of_notMem this _
    rw [tsum_eq_sum hz]
    have hone : ∀ n ∈ Finset.range (N ω),
        {ω | n + 1 ≤ N ω}.indicator (1 : Ω → ℝ≥0∞) ω = 1 := by
      intro n hn
      have : n + 1 ≤ N ω := by simp only [Finset.mem_range] at hn; omega
      exact Set.indicator_of_mem this _
    rw [Finset.sum_congr rfl hone]
    simp
  have h2 := lintegral_eq_lintegral_meas_lt P (ae_of_all _ hX0) hX.aemeasurable
  refine ⟨?_, ?_, h2⟩
  · rw [lintegral_congr hsum,
      lintegral_tsum fun n => (measurable_one.indicator (hmeas n)).aemeasurable]
    congr 1
    ext n
    exact lintegral_indicator_one (hmeas n)
  · rw [h2]
    refine lintegral_congr fun x => ?_
    rw [← prob_compl_eq_one_sub (measurableSet_le hX measurable_const)]
    congr 1
    ext ω
    simp [not_le]

end Math3.P1
