/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.CDF
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Math3.Core

/-!
# P1 Chapter 3: Random variables

This module states and proves the results of Chapter 3 of the volume P1. A probability space is a
measurable space `Ω` with a measure `P` and the instance `IsProbabilityMeasure P`, and a random
variable is a measurable function `X : Ω → ℝ`.

* Random variables: `RvMeasurableFunction` and `RvRandomVariable`, the half-line test
  `rv_measurable_iff_halflines`, and sums, multiples, maxima and minima.
* Distributions: `rvDistribution P X` is the image measure `P.map X`. It is a probability on the
  line, and each probability on the line is the distribution of the identity.
* Distribution functions: `rvCdf P X x = P(X ≤ x)`, equal to Mathlib's `ProbabilityTheory.cdf` of
  the distribution. Its four properties, and the fact that it determines the distribution.
* Discrete random variables: `RvDiscrete` and the mass function `rvPmf`, with the sum formulas.
* Densities: `RvIsDensity`, the probabilities of intervals, the derivative of the distribution
  function, and the density of a monotone function of a random variable.
* Quantiles: `rvQuantile F u = sInf {x | u ≤ F x}`, the switching rule, the median, and the
  quantile transform.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace Math3.P1

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Random variables -/

/-- **Measurable function.** Let `(Ω, F)` be a measurable space. A function `X : Ω → ℝ` is a
measurable function when `X⁻¹(B) ∈ F` for each Borel set `B`. -/
@[book "def:rv-measurable-function"]
def RvMeasurableFunction (X : Ω → ℝ) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B → MeasurableSet (X ⁻¹' B)

/-- A measurable function of the book is a measurable function of Mathlib. -/
theorem rvMeasurableFunction_iff (X : Ω → ℝ) : RvMeasurableFunction X ↔ Measurable X :=
  ⟨fun h _ hB => h _ hB, fun h _ hB => h hB⟩

/-- **Random variable.** Let `(Ω, F, P)` be a probability space. A random variable is a
measurable function `X : Ω → ℝ`.

In Lean: the predicate also records that `P` is a probability measure. -/
@[book "def:random-variable"]
def RvRandomVariable (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ RvMeasurableFunction X

/-- **Half-lines are enough.** Let `(Ω, F)` be a measurable space and `X : Ω → ℝ` a function.
Then `X` is measurable if and only if `{X ≤ x} ∈ F` for each `x ∈ ℝ`. -/
@[book "prop:rv-halflines"]
theorem rv_measurable_iff_halflines (X : Ω → ℝ) :
    Measurable X ↔ ∀ x : ℝ, MeasurableSet {ω | X ω ≤ x} :=
  ⟨fun h _ => h measurableSet_Iic, fun h => measurable_of_Iic h⟩

/-- **Sums, multiples and maxima.** Let `X` and `Y` be random variables and `c ∈ ℝ`. Then `cX`,
`X + Y`, `max(X, Y)` and `min(X, Y)` are random variables.

In Lean: measurability does not involve the probability `P`, so none appears. -/
@[book "prop:rv-sums"]
theorem rv_measurable_mul_add_max_min {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (c : ℝ) :
    Measurable (fun ω => c * X ω) ∧ Measurable (fun ω => X ω + Y ω) ∧
      Measurable (fun ω => max (X ω) (Y ω)) ∧ Measurable (fun ω => min (X ω) (Y ω)) :=
  ⟨hX.const_mul c, hX.add hY, hX.max hY, hX.min hY⟩

/-! ### Distributions -/

/-- **Distribution.** The distribution, or law, of a random variable `X` is the function `μ_X`
on the Borel sets with `μ_X(B) = P(X ∈ B) = P(X⁻¹(B))`.

In Lean: it is the image measure `P.map X`. -/
@[book "def:distribution"]
noncomputable def rvDistribution (P : Measure Ω) (X : Ω → ℝ) : Measure ℝ :=
  P.map X

/-- `X` has the distribution `μ`, written `X ∼ μ`, when `μ_X = μ`. -/
@[book "def:distribution"]
def RvHasDistribution (P : Measure Ω) (X : Ω → ℝ) (μ : Measure ℝ) : Prop :=
  rvDistribution P X = μ

/-- The value of the distribution on a Borel set `B` is `P(X⁻¹(B))`. -/
theorem rvDistribution_apply (P : Measure Ω) {X : Ω → ℝ} (hX : Measurable X) {B : Set ℝ}
    (hB : MeasurableSet B) : rvDistribution P X B = P (X ⁻¹' B) :=
  Measure.map_apply hX hB

/-- **A distribution is a probability on the line.** The distribution `μ_X` of a random variable
`X` is a probability measure on `(ℝ, B(ℝ))`.

In Lean: Mathlib's image measure of a probability is a probability for every `X`, so the
statement needs no hypothesis on `X`. It is an instance. -/
@[book "prop:rv-distribution-is-probability"]
theorem rvDistribution_isProbabilityMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) : IsProbabilityMeasure (rvDistribution P X) := by
  unfold rvDistribution
  infer_instance

attribute [instance] rvDistribution_isProbabilityMeasure

/-- **The canonical random variable.** Let `μ` be a probability measure on `(ℝ, B(ℝ))`. On the
probability space `(ℝ, B(ℝ), μ)`, the identity function `X(ω) = ω` is a random variable with
`X ∼ μ`. -/
@[book "prop:rv-canonical"]
theorem rv_canonical (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    RvRandomVariable μ id ∧ RvHasDistribution μ id μ :=
  ⟨⟨inferInstance, (rvMeasurableFunction_iff _).2 measurable_id⟩, Measure.map_id⟩

/-! ### Distribution functions -/

/-- **Distribution function.** The distribution function of a random variable `X` is the function
`F_X : ℝ → [0, 1]` with `F_X(x) = P(X ≤ x) = μ_X((-∞, x])`.

In Lean: the values are real numbers, given by `P.real`. -/
@[book "def:distribution-function"]
noncomputable def rvCdf (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  P.real {ω | X ω ≤ x}

section Cdf

variable (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}

/-- The distribution function of the book is Mathlib's `ProbabilityTheory.cdf` of the
distribution. -/
theorem rvCdf_eq_cdf (hX : Measurable X) : rvCdf P X = cdf (rvDistribution P X) := by
  funext x
  rw [cdf_eq_real, rvDistribution, map_measureReal_apply hX measurableSet_Iic]
  rfl

theorem rvCdf_mono (hX : Measurable X) : Monotone (rvCdf P X) := by
  rw [rvCdf_eq_cdf P hX]
  exact (cdf _).mono

theorem rvCdf_tendsto_right (hX : Measurable X) (x : ℝ) :
    Tendsto (rvCdf P X) (𝓝[>] x) (𝓝 (rvCdf P X x)) := by
  rw [rvCdf_eq_cdf P hX]
  exact ((cdf _).right_continuous x).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

theorem rvCdf_tendsto_atBot (hX : Measurable X) : Tendsto (rvCdf P X) atBot (𝓝 0) := by
  rw [rvCdf_eq_cdf P hX]
  exact tendsto_cdf_atBot _

theorem rvCdf_tendsto_atTop (hX : Measurable X) : Tendsto (rvCdf P X) atTop (𝓝 1) := by
  rw [rvCdf_eq_cdf P hX]
  exact tendsto_cdf_atTop _

omit [IsProbabilityMeasure P] in
theorem rvCdf_nonneg (x : ℝ) : 0 ≤ rvCdf P X x := measureReal_nonneg

theorem rvCdf_le_one (x : ℝ) : rvCdf P X x ≤ 1 := measureReal_le_one

/-- The left limit of `F_X` at `x` is `P(X < x)`. -/
theorem rvCdf_leftLim (hX : Measurable X) (x : ℝ) :
    Function.leftLim (rvCdf P X) x = P.real {ω | X ω < x} := by
  have h1 := (cdf (rvDistribution P X)).measure_Iio (tendsto_cdf_atBot _) x
  rw [measure_cdf, sub_zero] at h1
  have h2 : P.real {ω | X ω < x} = (rvDistribution P X).real (Iio x) := by
    rw [rvDistribution, map_measureReal_apply hX measurableSet_Iio]
    rfl
  rw [h2, measureReal_def, h1, ENNReal.toReal_ofReal, rvCdf_eq_cdf P hX]
  exact (cdf_nonneg _ (x - 1)).trans ((cdf _).mono.le_leftLim (by linarith))

/-- The jump of `F_X` at `x` is `P(X = x)`. -/
theorem rvCdf_sub_leftLim (hX : Measurable X) (x : ℝ) :
    rvCdf P X x - Function.leftLim (rvCdf P X) x = P.real {ω | X ω = x} := by
  have h1 := (cdf (rvDistribution P X)).measure_singleton x
  rw [measure_cdf] at h1
  have h2 : P.real {ω | X ω = x} = (rvDistribution P X).real {x} := by
    rw [rvDistribution, map_measureReal_apply hX (measurableSet_singleton x)]
    rfl
  rw [h2, measureReal_def, h1, ENNReal.toReal_ofReal, rvCdf_eq_cdf P hX]
  exact sub_nonneg.2 ((cdf _).mono.leftLim_le le_rfl)

/-- **Properties of a distribution function.** Let `F` be the distribution function of a random
variable `X`. Then:

1. `F` is nondecreasing;
2. `F` is continuous from the right: `F(y) → F(x)` as `y ↓ x`;
3. `F(x) → 0` as `x → -∞` and `F(x) → 1` as `x → +∞`;
4. `F(x-) = P(X < x)`, so the jump of `F` at `x` is `F(x) - F(x-) = P(X = x)`. -/
@[book "thm:cdf-properties"]
theorem rvCdf_properties (hX : Measurable X) :
    Monotone (rvCdf P X) ∧
      (∀ x, Tendsto (rvCdf P X) (𝓝[>] x) (𝓝 (rvCdf P X x))) ∧
      (Tendsto (rvCdf P X) atBot (𝓝 0) ∧ Tendsto (rvCdf P X) atTop (𝓝 1)) ∧
      ∀ x, Tendsto (rvCdf P X) (𝓝[<] x) (𝓝 (P.real {ω | X ω < x})) ∧
        rvCdf P X x - P.real {ω | X ω < x} = P.real {ω | X ω = x} := by
  refine ⟨rvCdf_mono P hX, rvCdf_tendsto_right P hX,
    ⟨rvCdf_tendsto_atBot P hX, rvCdf_tendsto_atTop P hX⟩, fun x => ⟨?_, ?_⟩⟩
  · rw [← rvCdf_leftLim P hX]
    exact (rvCdf_mono P hX).tendsto_leftLim x
  · rw [← rvCdf_leftLim P hX]
    exact rvCdf_sub_leftLim P hX x

end Cdf

/-- **Uniqueness of a probability on the line.** Let `μ` and `ν` be probability measures on
`(ℝ, B(ℝ))` with `μ((-∞, x]) = ν((-∞, x])` for each `x`. Then `μ(B) = ν(B)` for each Borel set
`B`. -/
@[book "thm:rv-uniqueness"]
theorem rv_measure_eq_of_Iic (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x, μ (Iic x) = ν (Iic x)) : ∀ B : Set ℝ, MeasurableSet B → μ B = ν B := by
  intro B _
  rw [Measure.ext_of_Iic μ ν h]

/-- **A distribution function determines the distribution.** Let `X` and `Y` be random
variables, possibly on different probability spaces. If `F_X(x) = F_Y(x)` for each `x`, then
`μ_X = μ_Y`: that is, `P(X ∈ B) = P(Y ∈ B)` for each Borel set `B`. -/
@[book "thm:cdf-determines-distribution"]
theorem rv_cdf_determines_distribution {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω)
    [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q] {X : Ω → ℝ}
    {Y : Ω' → ℝ} (hX : Measurable X) (hY : Measurable Y) (h : ∀ x, rvCdf P X x = rvCdf Q Y x) :
    ∀ B : Set ℝ, MeasurableSet B → P (X ⁻¹' B) = Q (Y ⁻¹' B) := by
  intro B hB
  rw [← rvDistribution_apply P hX hB, ← rvDistribution_apply Q hY hB]
  refine rv_measure_eq_of_Iic _ _ (fun x => ?_) B hB
  rw [rvDistribution_apply P hX measurableSet_Iic, rvDistribution_apply Q hY measurableSet_Iic]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 (h x)

/-! ### Discrete random variables -/

/-- **Discrete random variable.** A random variable `X` is discrete when there is a countable set
`S ⊆ ℝ` with `P(X ∈ S) = 1`. -/
@[book "def:rv-discrete"]
def RvDiscrete (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∃ S : Set ℝ, S.Countable ∧ P (X ⁻¹' S) = 1

/-- **Probability mass function.** The probability mass function of a random variable `X` is the
function `p_X : ℝ → [0, 1]` with `p_X(x) = P(X = x)`.

In Lean: the values are real numbers, given by `P.real`. -/
@[book "def:pmf"]
noncomputable def rvPmf (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  P.real {ω | X ω = x}

/-- The mass `p_X(x)` is the jump of `F_X` at `x`. -/
theorem rvPmf_eq_jump (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (x : ℝ) : rvPmf P X x = rvCdf P X x - Function.leftLim (rvCdf P X) x :=
  (rvCdf_sub_leftLim P hX x).symm

/-- Countable additivity for the masses: the masses of the points of a countable set `T` add up
to `P(X ∈ T)`. -/
theorem rvPmf_hasSum_countable (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) {T : Set ℝ} (hT : T.Countable) :
    HasSum (fun x : T => rvPmf P X x) (P.real (X ⁻¹' T)) := by
  have hs : ∑' b : T, P (X ⁻¹' {(b : ℝ)}) = P (X ⁻¹' T) :=
    tsum_measure_preimage_singleton hT (fun y _ => hX (measurableSet_singleton y))
  have := ENNReal.hasSum_toReal (hs ▸ measure_ne_top P _)
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), hs] at this
  exact this

/-- **A pmf sums to one.** Let `X` be a discrete random variable with `P(X ∈ S) = 1` for the
countable set `S`. Then `p_X(x) = 0` for `x ∉ S`, the sum of `p_X(x)` over `x ∈ S` is 1, and
`P(X ∈ B)` is the sum of `p_X(x)` over `x ∈ B ∩ S` for each Borel set `B`. -/
@[book "prop:pmf-sums-to-one"]
theorem rvPmf_hasSum (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {S : Set ℝ} (hS : S.Countable) (h1 : P (X ⁻¹' S) = 1) :
    (∀ x ∉ S, rvPmf P X x = 0) ∧ HasSum (fun x : S => rvPmf P X x) 1 ∧
      ∀ B : Set ℝ, MeasurableSet B →
        HasSum (fun x : ↥(B ∩ S) => rvPmf P X x) (P.real (X ⁻¹' B)) := by
  have hSm : MeasurableSet (X ⁻¹' S) := hX hS.measurableSet
  have h0 : P (X ⁻¹' S)ᶜ = 0 := (prob_compl_eq_zero_iff hSm).2 h1
  refine ⟨fun x hx => ?_, ?_, fun B hB => ?_⟩
  · have hsub : {ω | X ω = x} ⊆ (X ⁻¹' S)ᶜ := fun ω hω hS' => hx (hω ▸ hS')
    rw [rvPmf, measureReal_def, measure_mono_null hsub h0, ENNReal.toReal_zero]
  · have := rvPmf_hasSum_countable P hX hS
    rwa [measureReal_def, h1, ENNReal.toReal_one] at this
  · have := rvPmf_hasSum_countable P hX (T := B ∩ S) (hS.mono inter_subset_right)
    convert this using 1
    rw [measureReal_def, measureReal_def, preimage_inter]
    congr 1
    rw [← measure_inter_add_sdiff (X ⁻¹' B) hSm,
      measure_mono_null (fun ω (hω : ω ∈ X ⁻¹' B \ X ⁻¹' S) => hω.2) h0, add_zero]

/-- **A pmf sums to one, the converse.** Let `S` be a countable set and `p : S → [0, 1]` a
function whose values add up to 1. Then there is a discrete random variable `X` with
`p_X(x) = p(x)` for each `x ∈ S`.

In Lean: the probability space is `S` itself with the probability `Q` of mass `p(x)` at `x`, and
`X` is the inclusion of `S` in `ℝ`. -/
@[book "prop:pmf-sums-to-one"]
theorem rvPmf_exists {S : Set ℝ} (hS : S.Countable) (p : S → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hsum : HasSum p 1) :
    ∃ Q : Measure S, IsProbabilityMeasure Q ∧ Measurable (fun x : S => (x : ℝ)) ∧
      RvDiscrete Q (fun x : S => (x : ℝ)) ∧ ∀ x : S, rvPmf Q (fun y : S => (y : ℝ)) x = p x := by
  have hsum' : HasSum (fun x => ENNReal.ofReal (p x)) 1 := by
    have h := ENNReal.ofReal_tsum_of_nonneg hp hsum.summable
    rw [hsum.tsum_eq, ENNReal.ofReal_one] at h
    rw [h]
    exact CompleteLattice.summable.hasSum
  let q : PMF S := ⟨fun x => ENNReal.ofReal (p x), hsum'⟩
  refine ⟨q.toMeasure, inferInstance, measurable_subtype_coe, ⟨S, hS, ?_⟩, fun x => ?_⟩
  · have : (fun x : S => (x : ℝ)) ⁻¹' S = univ := by ext x; simp
    rw [this, measure_univ]
  · have hset : {y : S | (y : ℝ) = (x : ℝ)} = {x} := by
      ext y
      simp [Subtype.ext_iff]
    rw [rvPmf, hset, measureReal_def, q.toMeasure_apply_singleton x (measurableSet_singleton x)]
    exact ENNReal.toReal_ofReal (hp x)

/-! ### Densities -/

/-- **Density.** A density of a random variable `X` is a function `f : ℝ → [0, ∞)` with
`F_X(x) = ∫_{-∞}^x f(t) dt` for each `x`.

In Lean: the integral is the Lebesgue integral on the half-line `(-∞, x]`, and the condition of
Riemann integrability on bounded intervals is replaced by integrability on each half-line. -/
@[book "def:density"]
def RvIsDensity (P : Measure Ω) (X : Ω → ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x, IntegrableOn f (Iic x) ∧ rvCdf P X x = ∫ t in Iic x, f t

/-- A measurable `f ≥ 0` is a density of `X` if and only if the distribution of `X` has the
density `f` with respect to the Lebesgue measure, in the sense of `Measure.withDensity`. -/
theorem rvIsDensity_iff (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfm : Measurable f) :
    RvIsDensity P X f ↔
      P.map X = volume.withDensity (fun t => ENNReal.ofReal (f t)) := by
  have hcdf : ∀ x, P (X ⁻¹' Iic x) = P.map X (Iic x) := fun x =>
    (Measure.map_apply_of_aemeasurable hX measurableSet_Iic).symm
  constructor
  · rintro ⟨-, hf⟩
    refine Measure.ext_of_Iic _ _ (fun x => ?_)
    rw [withDensity_apply _ measurableSet_Iic, ← hcdf,
      ← ofReal_integral_eq_lintegral_ofReal (hf x).1 (ae_of_all _ (fun t => hf0 t)),
      ← (hf x).2, rvCdf, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  · intro h
    refine ⟨hf0, fun x => ?_⟩
    have hlt : ∫⁻ t in Iic x, ENNReal.ofReal (f t) < ⊤ := by
      rw [← withDensity_apply _ measurableSet_Iic, ← h]
      exact measure_lt_top _ _
    have hint : IntegrableOn f (Iic x) :=
      ⟨hfm.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun t => hf0 t))).2 hlt⟩
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun t => hf0 t))
      hfm.aestronglyMeasurable, ← withDensity_apply _ measurableSet_Iic, ← h, ← hcdf]
    rfl

section Density

variable (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- A density is integrable on each bounded interval. -/
theorem RvIsDensity.intervalIntegrable {f : ℝ → ℝ} (hf : RvIsDensity P X f) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine (hf.2 (max a b)).1.mono_set (fun t ht => ?_)
  rw [mem_uIoc] at ht
  simp only [mem_Iic]
  rcases ht with ht | ht
  · exact ht.2.trans (le_max_right a b)
  · exact ht.2.trans (le_max_left a b)

omit [IsProbabilityMeasure P] in
/-- With a density `f`, `F_X(b) - F_X(a)` is the integral of `f` from `a` to `b`. -/
theorem RvIsDensity.cdf_sub {f : ℝ → ℝ} (hf : RvIsDensity P X f) (a b : ℝ) :
    rvCdf P X b - rvCdf P X a = ∫ t in a..b, f t := by
  rw [(hf.2 b).2, (hf.2 a).2]
  exact intervalIntegral.integral_Iic_sub_Iic (hf.2 a).1 (hf.2 b).1

omit [IsProbabilityMeasure P] in
/-- With a density `f`, `F_X(x) = F_X(0) + ∫_0^x f`. -/
theorem RvIsDensity.cdf_eq {f : ℝ → ℝ} (hf : RvIsDensity P X f) :
    rvCdf P X = fun x => rvCdf P X 0 + ∫ t in (0 : ℝ)..x, f t := by
  funext x
  rw [← hf.cdf_sub P 0 x]
  ring

theorem rv_prob_Ioc_eq (hX : Measurable X) (a b : ℝ) (hab : a ≤ b) :
    P.real {ω | a < X ω ∧ X ω ≤ b} = rvCdf P X b - rvCdf P X a := by
  have : {ω | a < X ω ∧ X ω ≤ b} = {ω | X ω ≤ b} \ {ω | X ω ≤ a} := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_sdiff, not_le]
    tauto
  rw [this, measureReal_sdiff (s₁ := {ω | X ω ≤ b}) (s₂ := {ω | X ω ≤ a})
    (fun ω (hω : X ω ≤ a) => hω.trans hab) (hX measurableSet_Iic)]
  rfl

/-- **Probabilities from a density.** Let `X` have the density `f`. Then:

1. `P(a < X ≤ b) = ∫_a^b f(t) dt` for all `a < b`;
2. `F_X` is continuous, so `P(X = x) = 0` for each `x`, and the four intervals with the ends `a`
   and `b` all have the probability `∫_a^b f(t) dt`;
3. at each point `x` where `f` is continuous, `F_X` is differentiable and `F_X'(x) = f(x)`. -/
@[book "prop:rv-density-facts"]
theorem rv_density_facts (hX : Measurable X) {f : ℝ → ℝ} (hf : RvIsDensity P X f) :
    (∀ a b, a < b → P.real {ω | a < X ω ∧ X ω ≤ b} = ∫ t in a..b, f t) ∧
      (Continuous (rvCdf P X) ∧ (∀ x, P.real {ω | X ω = x} = 0) ∧
        ∀ a b, a < b → P.real {ω | a ≤ X ω ∧ X ω ≤ b} = ∫ t in a..b, f t ∧
          P.real {ω | a < X ω ∧ X ω < b} = ∫ t in a..b, f t ∧
          P.real {ω | a ≤ X ω ∧ X ω < b} = ∫ t in a..b, f t) ∧
      ∀ x, ContinuousAt f x → HasDerivAt (rvCdf P X) (f x) x := by
  have h1 : ∀ a b, a < b → P.real {ω | a < X ω ∧ X ω ≤ b} = ∫ t in a..b, f t := fun a b hab => by
    rw [rv_prob_Ioc_eq P hX a b hab.le, hf.cdf_sub P]
  have hcont : Continuous (rvCdf P X) := by
    rw [hf.cdf_eq P]
    exact continuous_const.add
      (intervalIntegral.continuous_primitive (hf.intervalIntegrable P) 0)
  have hpt : ∀ x, P.real {ω | X ω = x} = 0 := fun x => by
    obtain ⟨hlim, hjump⟩ := (rvCdf_properties P hX).2.2.2 x
    have := tendsto_nhds_unique hlim
      ((hcont.tendsto x).mono_left nhdsWithin_le_nhds)
    rw [← hjump, this, sub_self]
  have hms : ∀ y, MeasurableSet {ω | X ω = y} := fun y => hX (measurableSet_singleton y)
  refine ⟨h1, ⟨hcont, hpt, fun a b hab => ?_⟩, fun x hx => ?_⟩
  · have e1 : {ω | a ≤ X ω ∧ X ω ≤ b} = {ω | a < X ω ∧ X ω ≤ b} ∪ {ω | X ω = a} := by
      ext ω
      simp only [mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨h, h'⟩
        rcases h.lt_or_eq with h | h
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr h.symm
      · rintro (⟨h, h'⟩ | h)
        · exact ⟨h.le, h'⟩
        · exact ⟨h.ge, h ▸ hab.le⟩
    have e2 : {ω | a < X ω ∧ X ω ≤ b} = {ω | a < X ω ∧ X ω < b} ∪ {ω | X ω = b} := by
      ext ω
      simp only [mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨h, h'⟩
        rcases h'.lt_or_eq with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr h'
      · rintro (⟨h, h'⟩ | h)
        · exact ⟨h, h'.le⟩
        · exact ⟨h ▸ hab, h.le⟩
    have e3 : {ω | a ≤ X ω ∧ X ω ≤ b} = {ω | a ≤ X ω ∧ X ω < b} ∪ {ω | X ω = b} := by
      ext ω
      simp only [mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨h, h'⟩
        rcases h'.lt_or_eq with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr h'
      · rintro (⟨h, h'⟩ | h)
        · exact ⟨h, h'.le⟩
        · exact ⟨h ▸ hab.le, h.le⟩
    have d1 : Disjoint {ω | a < X ω ∧ X ω ≤ b} {ω | X ω = a} :=
      disjoint_left.2 fun ω h h' => (lt_irrefl a) (h' ▸ h.1)
    have d2 : Disjoint {ω | a < X ω ∧ X ω < b} {ω | X ω = b} :=
      disjoint_left.2 fun ω h h' => (lt_irrefl b) (h' ▸ h.2)
    have d3 : Disjoint {ω | a ≤ X ω ∧ X ω < b} {ω | X ω = b} :=
      disjoint_left.2 fun ω h h' => (lt_irrefl b) (h' ▸ h.2)
    have v1 := measureReal_union (μ := P) d1 (hms a)
    have v2 := measureReal_union (μ := P) d2 (hms b)
    have v3 := measureReal_union (μ := P) d3 (hms b)
    rw [← e1] at v1
    rw [← e2] at v2
    rw [← e3] at v3
    rw [hpt, add_zero] at v1 v2 v3
    refine ⟨?_, ?_, ?_⟩
    · rw [v1, h1 a b hab]
    · rw [← v2, h1 a b hab]
    · rw [← v3, v1, h1 a b hab]
  · have hsm : StronglyMeasurableAtFilter f (𝓝 x) volume :=
      ⟨Iic (x + 1), Iic_mem_nhds (by linarith), (hf.2 (x + 1)).1.aestronglyMeasurable⟩
    rw [hf.cdf_eq P]
    exact
      (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable P 0 x) hsm hx).const_add _

/-- **Probabilities from a density, the converse.** Let `F` be the distribution function of `X`.
If `F` is continuous, and differentiable except at finitely many points, then `f = F'`, with any
values `≥ 0` at those points, is a density of `X`.

In Lean: the finitely many points form a `Finset` `T`. The book also asks the derivative to be
continuous off `T`; the proof does not need it. -/
@[book "prop:rv-density-facts"]
theorem rv_isDensity_of_deriv (hX : Measurable X) (T : Finset ℝ) (hcont : Continuous (rvCdf P X))
    (hdiff : ∀ x ∉ T, DifferentiableAt ℝ (rvCdf P X) x) {f : ℝ → ℝ}
    (hfT : ∀ x ∈ T, 0 ≤ f x) (hf : ∀ x ∉ T, f x = deriv (rvCdf P X) x) :
    RvIsDensity P X f := by
  set F := rvCdf P X with hFdef
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    by_cases hx : x ∈ T
    · exact hfT x hx
    · rw [hf x hx]
      exact (rvCdf_mono P hX).deriv_nonneg
  have base : ∀ a b, a ≤ b → (∀ x ∈ Ioo a b, x ∉ T) →
      IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = F b - F a := by
    intro a b hab hno
    have hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x := fun x hx => by
      rw [hf x (hno x hx)]
      exact (hdiff x (hno x hx)).hasDerivAt
    have hint : IntervalIntegrable f volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
        (intervalIntegral.integrableOn_deriv_of_nonneg hcont.continuousOn hd (fun x _ => hf0 x))
    exact ⟨hint, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont.continuousOn hd
      hint⟩
  have key : ∀ n : ℕ, ∀ a b, a ≤ b → (T.filter (· ∈ Ioo a b)).card ≤ n →
      IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = F b - F a := by
    intro n
    induction n with
    | zero =>
      intro a b hab hc
      refine base a b hab (fun x hx hxT => ?_)
      have : 0 < (T.filter (· ∈ Ioo a b)).card :=
        Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hxT, hx⟩⟩
      omega
    | succ n ih =>
      intro a b hab hc
      by_cases hex : ∃ t ∈ T, t ∈ Ioo a b
      · obtain ⟨t, htT, ht⟩ := hex
        have hmem : t ∈ T.filter (· ∈ Ioo a b) := Finset.mem_filter.2 ⟨htT, ht⟩
        have c1 : (T.filter (· ∈ Ioo a t)).card ≤ n := by
          have hss : T.filter (· ∈ Ioo a t) ⊂ T.filter (· ∈ Ioo a b) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨t, hmem, fun h => lt_irrefl t (Finset.mem_filter.1 h).2.2⟩
            · intro y hy
              simp only [Finset.mem_filter, mem_Ioo] at hy ⊢
              exact ⟨hy.1, hy.2.1, hy.2.2.trans ht.2⟩
          have := Finset.card_lt_card hss
          omega
        have c2 : (T.filter (· ∈ Ioo t b)).card ≤ n := by
          have hss : T.filter (· ∈ Ioo t b) ⊂ T.filter (· ∈ Ioo a b) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨t, hmem, fun h => lt_irrefl t (Finset.mem_filter.1 h).2.1⟩
            · intro y hy
              simp only [Finset.mem_filter, mem_Ioo] at hy ⊢
              exact ⟨hy.1, ht.1.trans hy.2.1, hy.2.2⟩
          have := Finset.card_lt_card hss
          omega
        obtain ⟨i1, e1⟩ := ih a t ht.1.le c1
        obtain ⟨i2, e2⟩ := ih t b ht.2.le c2
        refine ⟨i1.trans i2, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2]
        ring
      · exact base a b hab (fun x hx hxT => hex ⟨x, hxT, hx⟩)
  have hFTC : ∀ a b, a ≤ b → IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = F b - F a :=
    fun a b hab => key _ a b hab le_rfl
  have hbot : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  refine ⟨hf0, fun x => ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, -(n : ℝ) ≤ x := hbot.eventually (eventually_le_atBot x)
  have hint : IntegrableOn f (Iic x) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded 1 x (fun n => ?_) hbot ?_
    · by_cases hn : -(n : ℝ) ≤ x
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).1 (hFTC _ x hn).1
      · rw [Ioc_eq_empty (by linarith)]
        exact integrableOn_empty
    · filter_upwards [hev] with n hn
      have : ∫ t in -(n : ℝ)..x, ‖f t‖ = ∫ t in -(n : ℝ)..x, f t :=
        intervalIntegral.integral_congr (fun t _ => Real.norm_of_nonneg (hf0 t))
      rw [this, (hFTC _ x hn).2]
      linarith [rvCdf_le_one P (X := X) x, rvCdf_nonneg P (X := X) (-(n : ℝ))]
  refine ⟨hint, ?_⟩
  have hlim : Tendsto (fun n : ℕ => F x - F (-(n : ℝ))) atTop (𝓝 (F x - 0)) :=
    tendsto_const_nhds.sub ((rvCdf_tendsto_atBot P hX).comp hbot)
  rw [sub_zero] at hlim
  refine tendsto_nhds_unique hlim
    ((intervalIntegral_tendsto_integral_Iic x hint hbot).congr' ?_)
  filter_upwards [hev] with n hn
  exact (hFTC _ x hn).2

end Density

/-! ### Functions of a random variable -/

/-- **Functions of a random variable.** Let `X` be a random variable and `g : ℝ → ℝ`. If `g` is
continuous, or monotone, then `g(X)` is a random variable.

In Lean: monotone means nondecreasing or nonincreasing. -/
@[book "prop:rv-function-of-rv"]
theorem rv_measurable_comp {X : Ω → ℝ} (hX : Measurable X) {g : ℝ → ℝ}
    (hg : Continuous g ∨ Monotone g ∨ Antitone g) : Measurable (fun ω => g (X ω)) := by
  rcases hg with hg | hg | hg
  · exact hg.measurable.comp hX
  · exact hg.measurable.comp hX
  · exact hg.measurable.comp hX

/-- If `f = 0` off a Borel set `K`, the integral of `f` on `t` is its integral on `t ∩ K`. -/
theorem rv_setLIntegral_inter_of_zero {f : ℝ → ℝ} {K : Set ℝ} (hK : MeasurableSet K)
    (hf : ∀ x ∉ K, f x = 0) (t : Set ℝ) :
    ∫⁻ x in t, ENNReal.ofReal (f x) = ∫⁻ x in t ∩ K, ENNReal.ofReal (f x) := by
  have : (fun x => ENNReal.ofReal (f x)) = K.indicator (fun x => ENNReal.ofReal (f x)) := by
    funext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hf x hx, ENNReal.ofReal_zero]
  conv_lhs => rw [this]
  rw [lintegral_indicator hK, Measure.restrict_restrict hK, inter_comm]

/-- **Density of a monotone function.** Let `X` have a density `f_X` that is 0 outside an open
interval `I` and continuous on `I`. Let `g : I → ℝ` have a continuous derivative with `g'(x) ≠ 0`
for all `x ∈ I`. Let `J = g(I)` and let `h : J → I` be the inverse function of `g`. Then
`Y = g(X)` has the density `f_Y(y) = f_X(h(y)) |h'(y)|` for `y ∈ J`, and `f_Y(y) = 0` for
`y ∉ J`.

In Lean: `I` may be any open set; the proof does not use that it is an interval. The function
`g` is defined on all of `ℝ`, with values off `I` that play no role, and `h` is any function with
`h(g(x)) = x` for `x ∈ I`. The density `f_Y` is the indicator of `J`, and `h'` is `deriv h`. -/
@[book "thm:density-transform"]
theorem rv_density_transform (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) {fX : ℝ → ℝ} (hfX : RvIsDensity P X fX) {I : Set ℝ} (hIo : IsOpen I)
    (hfI : ∀ x ∉ I, fX x = 0) (hfc : ContinuousOn fX I)
    {g g' : ℝ → ℝ} (hg : ∀ x ∈ I, HasDerivAt g (g' x) x) (hg'c : ContinuousOn g' I)
    (hg'0 : ∀ x ∈ I, g' x ≠ 0) {h : ℝ → ℝ} (hh : ∀ x ∈ I, h (g x) = x) :
    RvIsDensity P (fun ω => g (X ω)) ((g '' I).indicator (fun y => fX (h y) * |deriv h y|)) := by
  classical
  set J := g '' I with hJdef
  have hIm : MeasurableSet I := hIo.measurableSet
  -- `h` is differentiable on `J`, with `h'(g(x)) = 1 / g'(x)`.
  have hstrict : ∀ x ∈ I, HasStrictDerivAt g (g' x) x := fun x hx =>
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Filter.eventually_of_mem (hIo.mem_nhds hx) hg) (hg'c.continuousAt (hIo.mem_nhds hx))
  have hhd : ∀ x ∈ I, HasDerivAt h (g' x)⁻¹ (g x) := fun x hx =>
    ((hstrict x hx).to_local_left_inverse (hg'0 x hx)
      (Filter.eventually_of_mem (hIo.mem_nhds hx) hh)).hasDerivAt
  have hJo : IsOpen J := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    rw [← (hstrict x hx).map_nhds_eq (hg'0 x hx)]
    exact image_mem_map (hIo.mem_nhds hx)
  have hhJ : ∀ y ∈ J, h y ∈ I ∧ g (h y) = y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hh x hx]
    exact ⟨hx, rfl⟩
  have hderivh : ∀ y ∈ J, deriv h y = (g' (h y))⁻¹ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hh x hx]
    exact (hhd x hx).deriv
  have hhc : ContinuousOn h J := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hhd x hx).continuousAt.continuousWithinAt
  have hmaps : MapsTo h J I := fun y hy => (hhJ y hy).1
  -- The candidate density.
  set fY := J.indicator (fun y => fX (h y) * |deriv h y|) with hfYdef
  have hfX0 := hfX.1
  have hfY0 : ∀ y, 0 ≤ fY y := fun y =>
    indicator_nonneg (fun y _ => mul_nonneg (hfX0 _) (abs_nonneg _)) y
  have hfYc : ContinuousOn (fun y => fX (h y) * |deriv h y|) J := by
    refine (hfc.comp hhc hmaps).mul (ContinuousOn.abs ?_)
    refine ((hg'c.comp hhc hmaps).inv₀ (fun y hy => hg'0 _ (hhJ y hy).1)).congr ?_
    intro y hy
    exact hderivh y hy
  have hfYm : Measurable fY := by
    rw [hfYdef, ← piecewise_eq_indicator]
    exact hfYc.measurable_piecewise continuousOn_const hJo.measurableSet
  have hfXm : Measurable fX := by
    have : fX = I.piecewise fX 0 := by
      funext x
      by_cases hx : x ∈ I
      · rw [piecewise_eq_of_mem _ _ _ hx]
      · rw [piecewise_eq_of_notMem _ _ _ hx, hfI x hx, Pi.zero_apply]
    rw [this]
    exact hfc.measurable_piecewise continuousOn_const hIm
  -- The law of `X` has the density `f_X`, and `X ∈ I` almost surely.
  have hlawX := (rvIsDensity_iff P hX.aemeasurable hfX0 hfXm).1 hfX
  have hXI : ∀ᵐ ω ∂P, X ω ∈ I := by
    have : P (X ⁻¹' Iᶜ) = 0 := by
      rw [← Measure.map_apply hX hIm.compl, hlawX, withDensity_apply _ hIm.compl,
        rv_setLIntegral_inter_of_zero hIm hfI, compl_inter_self, Measure.restrict_empty,
        lintegral_zero_measure]
    exact measure_eq_zero_iff_ae_notMem.1 this |>.mono fun ω hω => by simpa using hω
  -- A measurable version of `g`.
  set gt := I.piecewise g 0 with hgtdef
  have hgtm : Measurable gt :=
    ContinuousOn.measurable_piecewise (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      continuousOn_const hIm
  have hae : (fun ω => g (X ω)) =ᵐ[P] fun ω => gt (X ω) := by
    filter_upwards [hXI] with ω hω
    rw [hgtdef, piecewise_eq_of_mem _ _ _ hω]
  have hYm : AEMeasurable (fun ω => g (X ω)) P :=
    (hgtm.comp hX).aemeasurable.congr hae.symm
  refine (rvIsDensity_iff P hYm hfY0 hfYm).2 ?_
  rw [Measure.map_congr hae, show (fun ω => gt (X ω)) = gt ∘ X from rfl,
    ← Measure.map_map hgtm hX, hlawX]
  ext B hB
  rw [Measure.map_apply hgtm hB, withDensity_apply _ (hgtm hB), withDensity_apply _ hB,
    rv_setLIntegral_inter_of_zero hIm hfI, rv_setLIntegral_inter_of_zero hJo.measurableSet
      (fun y hy => indicator_of_notMem hy _)]
  have hs : gt ⁻¹' B ∩ I = g ⁻¹' B ∩ I := by
    ext x
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      rw [hgtdef, piecewise_eq_of_mem _ _ _ h2] at h1
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [hgtdef, piecewise_eq_of_mem _ _ _ h2]
      exact ⟨h1, h2⟩
  have hsm : MeasurableSet (g ⁻¹' B ∩ I) := hs ▸ (hgtm hB).inter hIm
  have hinj : InjOn g I := fun x hx y hy hxy => by rw [← hh x hx, hxy, hh y hy]
  rw [hs, ← image_preimage_inter g I B,
    lintegral_image_eq_lintegral_abs_deriv_mul hsm
      (fun x hx => (hg x hx.2).hasDerivWithinAt) (hinj.mono inter_subset_right)]
  refine setLIntegral_congr_fun hsm (fun x hx => ?_)
  have hxI : x ∈ I := hx.2
  have hgx : g x ∈ J := mem_image_of_mem g hxI
  simp only [indicator_of_mem hgx, hh x hxI, hderivh (g x) hgx]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have : |g' x| ≠ 0 := abs_ne_zero.2 (hg'0 x hxI)
  rw [abs_inv]
  field_simp

/-! ### Quantiles -/

/-- A function with the properties 1 to 3 of `thm:cdf-properties`: nondecreasing, continuous from
the right, with the limit 0 at `-∞` and 1 at `+∞`. -/
def RvCdfLike (F : ℝ → ℝ) : Prop :=
  Monotone F ∧ (∀ x, Tendsto F (𝓝[>] x) (𝓝 (F x))) ∧ Tendsto F atBot (𝓝 0) ∧
    Tendsto F atTop (𝓝 1)

/-- Each distribution function has the properties 1 to 3. -/
theorem rvCdf_cdfLike (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) : RvCdfLike (rvCdf P X) :=
  ⟨rvCdf_mono P hX, rvCdf_tendsto_right P hX, rvCdf_tendsto_atBot P hX,
    rvCdf_tendsto_atTop P hX⟩

/-- **Quantile function.** Let `F` be a distribution function. Its quantile function is the
function `F⁻¹ : (0, 1) → ℝ` with `F⁻¹(u) = inf {x ∈ ℝ : F(x) ≥ u}`.

In Lean: the function is defined on all of `ℝ`; off `(0, 1)` its values play no role. -/
@[book "def:quantile-function"]
noncomputable def rvQuantile (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf {x | u ≤ F x}

/-- A number `m` with `P(X ≤ m) ≥ 1/2` and `P(X ≥ m) ≥ 1/2` is a median of `X`. -/
@[book "def:quantile-function"]
def RvIsMedian (P : Measure Ω) (X : Ω → ℝ) (m : ℝ) : Prop :=
  1 / 2 ≤ P.real {ω | X ω ≤ m} ∧ 1 / 2 ≤ P.real {ω | m ≤ X ω}

theorem RvCdfLike.nonneg {F : ℝ → ℝ} (hF : RvCdfLike F) (x : ℝ) : 0 ≤ F x :=
  hF.1.le_of_tendsto hF.2.2.1 x

theorem RvCdfLike.le_one {F : ℝ → ℝ} (hF : RvCdfLike F) (x : ℝ) : F x ≤ 1 :=
  hF.1.ge_of_tendsto hF.2.2.2 x

theorem RvCdfLike.bddBelow {F : ℝ → ℝ} (hF : RvCdfLike F) {u : ℝ} (hu : 0 < u) :
    BddBelow {x | u ≤ F x} := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hF.2.2.1.eventually (gt_mem_nhds hu))
  exact ⟨a, fun y hy => le_of_not_gt fun hya => absurd hy (not_le.2 (ha y hya.le))⟩

theorem RvCdfLike.nonempty {F : ℝ → ℝ} (hF : RvCdfLike F) {u : ℝ} (hu : u < 1) :
    {x | u ≤ F x}.Nonempty :=
  ((hF.2.2.2.eventually (lt_mem_nhds hu)).exists).imp fun _ h => h.le

theorem RvCdfLike.le_quantile {F : ℝ → ℝ} (hF : RvCdfLike F) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    u ≤ F (rvQuantile F u) := by
  by_contra hlt
  rw [not_le] at hlt
  set q := rvQuantile F u
  have hev : ∀ᶠ y in 𝓝[≥] q, F y < u :=
    (continuousWithinAt_Ioi_iff_Ici.1 (hF.2.1 q)).eventually (gt_mem_nhds hlt)
  obtain ⟨b, hqb, hb⟩ := (mem_nhdsGE_iff_exists_Ico_subset.1 hev)
  obtain ⟨a, ha, hab⟩ := exists_lt_of_csInf_lt (hF.nonempty hu.2) hqb
  have hqa : q ≤ a := csInf_le (hF.bddBelow hu.1) ha
  exact absurd (show u ≤ F a from ha) (not_le.2 (show F a < u from hb ⟨hqa, hab⟩))

/-- **The switching rule.** Let `F` be a distribution function, `u ∈ (0, 1)` and `x ∈ ℝ`. Then
`F⁻¹(u) ≤ x` if and only if `u ≤ F(x)`.

In Lean: `F` is any function with the properties 1 to 3 of `thm:cdf-properties`, which covers
every distribution function by `rvCdf_cdfLike`. -/
@[book "prop:rv-quantile-switch"]
theorem rvQuantile_le_iff {F : ℝ → ℝ} (hF : RvCdfLike F) {u : ℝ} (hu : u ∈ Ioo 0 1) (x : ℝ) :
    rvQuantile F u ≤ x ↔ u ≤ F x :=
  ⟨fun h => (hF.le_quantile hu).trans (hF.1 h), fun h => csInf_le (hF.bddBelow hu.1) h⟩

/-- `F_X⁻¹(1/2)` is the smallest median of `X`. -/
theorem rvQuantile_half_isMedian (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) :
    RvIsMedian P X (rvQuantile (rvCdf P X) (1 / 2)) ∧
      ∀ m, RvIsMedian P X m → rvQuantile (rvCdf P X) (1 / 2) ≤ m := by
  have hF := rvCdf_cdfLike P hX
  have hu : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  set q := rvQuantile (rvCdf P X) (1 / 2)
  refine ⟨⟨hF.le_quantile hu, ?_⟩, fun m hm => (rvQuantile_le_iff hF hu m).2 hm.1⟩
  have hlt : P.real {ω | X ω < q} ≤ 1 / 2 := by
    refine le_of_tendsto ((rvCdf_properties P hX).2.2.2 q).1 ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < q)
    by_contra hy'
    exact absurd ((rvQuantile_le_iff hF hu y).2 (not_le.1 hy').le) (not_le.2 hy)
  have hc : {ω | q ≤ X ω} = {ω | X ω < q}ᶜ := by
    ext ω
    simp
  rw [hc, probReal_compl_eq_one_sub (s := {ω | X ω < q}) (hX measurableSet_Iio)]
  linarith

/-- The quantile function of a function with the properties 1 to 3 is measurable. -/
theorem rvQuantile_measurable {F : ℝ → ℝ} (hF : RvCdfLike F) : Measurable (rvQuantile F) := by
  have hlow : ∀ u ≤ 0, rvQuantile F u = 0 := fun u hu => by
    have : {x | u ≤ F x} = univ := eq_univ_of_forall fun x => hu.trans (hF.nonneg x)
    rw [rvQuantile, this]
    exact Real.sInf_of_not_bddBelow not_bddBelow_univ
  have hhigh : ∀ u, 1 < u → rvQuantile F u = 0 := fun u hu => by
    have : {x | u ≤ F x} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => absurd (hF.le_one x) (not_le.2 (hu.trans_le hx))
    rw [rvQuantile, this, Real.sInf_empty]
  refine measurable_of_Iic fun x => ?_
  have : rvQuantile F ⁻¹' Iic x = (Ioo 0 1 ∩ {u | u ≤ F x}) ∪
      ((Iic 0 ∪ Ioi 1) ∩ {_u | (0 : ℝ) ≤ x}) ∪ ({1} ∩ {_u | rvQuantile F 1 ≤ x}) := by
    ext u
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq, mem_Ioo,
      mem_Ioi, mem_singleton_iff]
    by_cases h0 : u ≤ 0
    · rw [hlow u h0]
      constructor
      · intro h
        exact Or.inl (Or.inr ⟨Or.inl h0, h⟩)
      · rintro ((⟨⟨h1, -⟩, -⟩ | ⟨-, h⟩) | ⟨rfl, -⟩)
        · linarith
        · exact h
        · norm_num at h0
    by_cases h1 : 1 < u
    · rw [hhigh u h1]
      constructor
      · intro h
        exact Or.inl (Or.inr ⟨Or.inr h1, h⟩)
      · rintro ((⟨⟨-, h2⟩, -⟩ | ⟨-, h⟩) | ⟨rfl, -⟩)
        · linarith
        · exact h
        · norm_num at h1
    by_cases h2 : u = 1
    · subst h2
      constructor
      · intro h
        exact Or.inr ⟨rfl, h⟩
      · rintro ((⟨⟨-, h3⟩, -⟩ | ⟨h3 | h3, -⟩) | ⟨-, h⟩)
        · norm_num at h3
        · norm_num at h3
        · norm_num at h3
        · exact h
    have hu : u ∈ Ioo 0 1 := ⟨not_le.1 h0, lt_of_le_of_ne (not_lt.1 h1) h2⟩
    rw [rvQuantile_le_iff hF hu x]
    constructor
    · intro h
      exact Or.inl (Or.inl ⟨hu, h⟩)
    · rintro ((⟨-, h⟩ | ⟨h3 | h3, -⟩) | ⟨h3, -⟩)
      · exact h
      · exact absurd h3 h0
      · exact absurd h3 h1
      · exact absurd h3 h2
  rw [this]
  exact ((measurableSet_Ioo.inter measurableSet_Iic).union
    ((measurableSet_Iic.union measurableSet_Ioi).inter (MeasurableSet.const _))).union
    ((measurableSet_singleton 1).inter (MeasurableSet.const _))

/-- **The quantile transform.** Let `F` be a function with the properties in parts 1 to 3 of
`thm:cdf-properties`. Let `U` be uniform on `(0, 1)`. Then `X = F⁻¹(U)` is a random variable with
the distribution function `F`.

In Lean: `U` uniform on `(0, 1)` means that the distribution of `U` is the Lebesgue measure on
`(0, 1)`. -/
@[book "thm:quantile-transform"]
theorem rv_quantile_transform (P : Measure Ω) [IsProbabilityMeasure P] {F : ℝ → ℝ}
    (hF : RvCdfLike F) {U : Ω → ℝ} (hU : Measurable U)
    (hUnif : rvDistribution P U = volume.restrict (Ioo 0 1)) :
    Measurable (fun ω => rvQuantile F (U ω)) ∧ rvCdf P (fun ω => rvQuantile F (U ω)) = F := by
  have hq := rvQuantile_measurable hF
  refine ⟨hq.comp hU, funext fun x => ?_⟩
  have hset : {ω | rvQuantile F (U ω) ≤ x} = U ⁻¹' (rvQuantile F ⁻¹' Iic x) := rfl
  rw [rvCdf, hset, ← map_measureReal_apply hU (hq measurableSet_Iic)]
  change (rvDistribution P U).real _ = F x
  rw [hUnif, measureReal_restrict_apply (hq measurableSet_Iic)]
  have hinter : rvQuantile F ⁻¹' Iic x ∩ Ioo 0 1 = Ioo 0 1 ∩ Iic (F x) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic]
    constructor
    · rintro ⟨h, hu⟩
      exact ⟨hu, (rvQuantile_le_iff hF hu x).1 h⟩
    · rintro ⟨hu, h⟩
      exact ⟨(rvQuantile_le_iff hF hu x).2 h, hu⟩
  rw [hinter]
  have h0 := hF.nonneg x
  rcases (hF.le_one x).lt_or_eq with h1 | h1
  · have : Ioo 0 1 ∩ Iic (F x) = Ioc 0 (F x) := by
      ext u
      simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨⟨h2, -⟩, h3⟩
        exact ⟨h2, h3⟩
      · rintro ⟨h2, h3⟩
        exact ⟨⟨h2, h3.trans_lt h1⟩, h3⟩
    rw [this, Real.volume_real_Ioc_of_le h0, sub_zero]
  · have : Ioo 0 1 ∩ Iic (F x) = Ioo 0 1 := by
      rw [h1]
      exact inter_eq_left.2 fun u hu => hu.2.le
    rw [this, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, h1]

end Math3.P1
