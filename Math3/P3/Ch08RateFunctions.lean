/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted
import Math3.P1.Ch05DiscreteDistributions
import Math3.P1.Ch09GeneratingFunctions

/-!
# P3 Chapter 8: Cumulant generating functions and rate functions

This module states and proves results of Chapter 8 of the volume P3.

* The cumulant generating function `Λ` of a real random variable, with values in `(-∞, ∞]`, and its
  convexity.
* The Legendre transform of `Λ`, which is the rate function of the variable, and its properties.
* The rate functions of the Bernoulli, Poisson, normal and exponential laws.

The module `Math3.P3.Ch08Cramer` has the tilted law and Cramér's theorem.

Not stated here: `alg:ldev-rate` and `alg:ldev-tilted`, which are programs. The Go tests of the
handbook check them.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

section Cumulant

/-- **Definition (cumulant generating function).** Let `X` be a real random variable. Its cumulant
generating function is `Λ(θ) = log E[e^{θX}]` for real `θ`, with values in `(-∞, ∞]`. In Lean: the
mean is a Lebesgue integral with values in `[0, ∞]`, and the logarithm has values in `[-∞, ∞]`. -/
@[book "def:ldev-cumulant"]
noncomputable def ldevCumulant (X : Ω → ℝ) (P : Measure Ω) (θ : ℝ) : EReal :=
  ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X ω)) ∂P)

/-- **Definition (cumulant generating function).** The domain of `Λ` is
`D_Λ = {θ : Λ(θ) < ∞}`. -/
@[book "def:ldev-cumulant"]
def ldevDomain (X : Ω → ℝ) (P : Measure Ω) : Set ℝ :=
  {θ | ldevCumulant X P θ < ⊤}

/-- The domain of `Λ` is the set of all `θ` for which `e^{θX}` is integrable. -/
theorem ldevDomain_eq (hX : AEMeasurable X P) : ldevDomain X P = integrableExpSet X P := by
  ext θ
  have hm : AEStronglyMeasurable (fun ω => Real.exp (θ * X ω)) P :=
    (Real.measurable_exp.comp_aemeasurable (hX.const_mul θ)).aestronglyMeasurable
  have h := lintegral_ofReal_ne_top_iff_integrable hm
    (Eventually.of_forall fun ω => (Real.exp_pos _).le)
  change ENNReal.log _ < ⊤ ↔ _
  rw [ENNReal.log_lt_top_iff, lt_top_iff_ne_top]
  exact h

/-- On its domain, `Λ` is the real function `log E[e^{θX}]`. -/
theorem ldevCumulant_of_mem [IsProbabilityMeasure P] {θ : ℝ} (h : θ ∈ integrableExpSet X P) :
    ldevCumulant X P θ = (cgf X P θ : ℝ) := by
  have h' : Integrable (fun ω => Real.exp (θ * X ω)) P := h
  rw [ldevCumulant, ← ofReal_integral_eq_lintegral_ofReal h'
    (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
  exact ENNReal.log_ofReal_of_pos (mgf_pos h')

/-- Outside its domain, `Λ` is `∞`. -/
theorem ldevCumulant_of_notMem (hX : AEMeasurable X P) {θ : ℝ} (h : θ ∉ integrableExpSet X P) :
    ldevCumulant X P θ = ⊤ := by
  by_contra h1
  rw [← ldevDomain_eq hX] at h
  exact h (lt_top_iff_ne_top.2 h1)

theorem ldevCumulant_ne_bot [IsProbabilityMeasure P] (hX : AEMeasurable X P) (θ : ℝ) :
    ldevCumulant X P θ ≠ ⊥ := by
  by_cases h : θ ∈ integrableExpSet X P
  · rw [ldevCumulant_of_mem h]
    exact EReal.coe_ne_bot _
  · rw [ldevCumulant_of_notMem hX h]
    exact top_ne_bot

theorem ldevCumulant_zero [IsProbabilityMeasure P] : ldevCumulant X P 0 = 0 := by
  simp [ldevCumulant]

theorem ldev_zero_mem [IsProbabilityMeasure P] : (0 : ℝ) ∈ integrableExpSet X P := by
  simp [integrableExpSet]

/-- `Λ` is convex: `Λ(as + (1 - a)t) ≤ aΛ(s) + (1 - a)Λ(t)`, by Hölder's inequality. -/
theorem ldevCumulant_convex (hX : AEMeasurable X P) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (s t : ℝ) : ldevCumulant X P (a * s + (1 - a) * t) ≤
      (a : EReal) * ldevCumulant X P s + ((1 - a : ℝ) : EReal) * ldevCumulant X P t := by
  have hm : ∀ u : ℝ, AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (u * X ω))) P := fun u =>
    (Real.measurable_exp.comp_aemeasurable (hX.const_mul u)).ennreal_ofReal
  have h := ENNReal.lintegral_mul_norm_pow_le (hm s) (hm t) ha.le (sub_nonneg.2 ha1.le)
    (add_sub_cancel a 1)
  unfold ldevCumulant
  rw [← ENNReal.log_rpow, ← ENNReal.log_rpow, ← ENNReal.log_mul_add]
  refine ENNReal.log_monotone (le_trans (le_of_eq ?_) h)
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _), ← Real.exp_mul,
    ← Real.exp_mul, ← Real.exp_add]
  congr 2
  ring

/-- The tangent inequality. If the law with the density proportional to `e^{sX}` has the mean `x`,
then `Λ(t) ≥ Λ(s) + (t - s)x`. -/
theorem ldev_tangent [IsProbabilityMeasure P] {s t x : ℝ} (hs : s ∈ integrableExpSet X P)
    (h1 : Integrable (fun ω => X ω * Real.exp (s * X ω)) P)
    (hx : ∫ ω, X ω * Real.exp (s * X ω) ∂P = x * mgf X P s) (ht : t ∈ integrableExpSet X P) :
    cgf X P s + (t - s) * x ≤ cgf X P t := by
  have hs' : Integrable (fun ω => Real.exp (s * X ω)) P := hs
  have ht' : Integrable (fun ω => Real.exp (t * X ω)) P := ht
  have hi : Integrable (fun ω => Real.exp ((t - s) * x) * ((1 - (t - s) * x) *
      Real.exp (s * X ω) + (t - s) * (X ω * Real.exp (s * X ω)))) P :=
    ((hs'.const_mul _).add (h1.const_mul _)).const_mul _
  have hle : ∫ ω, Real.exp ((t - s) * x) * ((1 - (t - s) * x) *
      Real.exp (s * X ω) + (t - s) * (X ω * Real.exp (s * X ω))) ∂P ≤ mgf X P t := by
    refine integral_mono hi ht' fun ω => ?_
    have h2 : Real.exp (t * X ω) =
        Real.exp ((t - s) * x) * (Real.exp (s * X ω) * Real.exp ((t - s) * (X ω - x))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h3 := Real.add_one_le_exp ((t - s) * (X ω - x))
    have h4 : (1 - (t - s) * x) * Real.exp (s * X ω) + (t - s) * (X ω * Real.exp (s * X ω)) =
        Real.exp (s * X ω) * ((t - s) * (X ω - x) + 1) := by ring
    change Real.exp ((t - s) * x) * ((1 - (t - s) * x) * Real.exp (s * X ω) +
      (t - s) * (X ω * Real.exp (s * X ω))) ≤ Real.exp (t * X ω)
    rw [h2, h4]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
      (Real.exp_pos _).le
  rw [integral_const_mul, integral_add (hs'.const_mul _) (h1.const_mul _), integral_const_mul,
    integral_const_mul, hx] at hle
  change _ * ((1 - (t - s) * x) * mgf X P s + _) ≤ _ at hle
  have h5 : (1 - (t - s) * x) * mgf X P s + (t - s) * (x * mgf X P s) = mgf X P s := by ring
  rw [h5] at hle
  have h6 : 0 < mgf X P s := mgf_pos hs'
  have h7 := Real.log_le_log (mul_pos (Real.exp_pos _) h6) hle
  rw [Real.log_mul (Real.exp_pos _).ne' h6.ne', Real.log_exp] at h7
  change Real.log (mgf X P s) + _ ≤ Real.log (mgf X P t)
  linarith

/-- `Λ(θ) ≥ θ E[X]` for an integrable `X`, for real values of `Λ`. -/
theorem ldev_mean_le_cgf [IsProbabilityMeasure P] (hX : Integrable X P) {θ : ℝ}
    (hθ : θ ∈ integrableExpSet X P) : θ * ∫ ω, X ω ∂P ≤ cgf X P θ := by
  have h := ldev_tangent (s := 0) (x := ∫ ω, X ω ∂P) ldev_zero_mem (by simpa using hX)
    (by simp) hθ
  simpa using h

/-- **Proposition (convexity of the cumulant generating function).** Let `Λ` be the cumulant
generating function of `X`. 1. `Λ(0) = 0` and `Λ(θ) > -∞` for each `θ`. 2. `Λ` is convex. So `D_Λ`
is an interval that contains `0`. 3. If `0` is an interior point of `D_Λ`, then `X` has moments of
all orders, `Λ` has derivatives of all orders in the interior of `D_Λ`, `Λ'(0) = E X` and
`Λ''(0) = Var X`. 4. If `X` is integrable, then `Λ(θ) ≥ θ E X` for each `θ`. In Lean: the
derivatives are those of the real function `θ ↦ (Λ(θ)).toReal`, which is `Λ` on `D_Λ`. -/
@[book "prop:ldev-convex"]
theorem ldev_convex [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    (ldevCumulant X P 0 = 0 ∧ ∀ θ, ⊥ < ldevCumulant X P θ) ∧
    ((∀ a s t : ℝ, 0 < a → a < 1 → ldevCumulant X P (a * s + (1 - a) * t) ≤
        (a : EReal) * ldevCumulant X P s + ((1 - a : ℝ) : EReal) * ldevCumulant X P t) ∧
      (ldevDomain X P).OrdConnected ∧ 0 ∈ ldevDomain X P) ∧
    (0 ∈ interior (ldevDomain X P) →
      (∀ n : ℕ, Integrable (fun ω => |X ω| ^ n) P) ∧
      (∀ θ ∈ ldevDomain X P, ldevCumulant X P θ = ((ldevCumulant X P θ).toReal : EReal)) ∧
      ContDiffOn ℝ ⊤ (fun θ => (ldevCumulant X P θ).toReal) (interior (ldevDomain X P)) ∧
      deriv (fun θ => (ldevCumulant X P θ).toReal) 0 = ∫ ω, X ω ∂P ∧
      iteratedDeriv 2 (fun θ => (ldevCumulant X P θ).toReal) 0 = variance X P) ∧
    (Integrable X P → ∀ θ : ℝ, ((θ * ∫ ω, X ω ∂P : ℝ) : EReal) ≤ ldevCumulant X P θ) := by
  refine ⟨⟨ldevCumulant_zero, fun θ => bot_lt_iff_ne_bot.2 (ldevCumulant_ne_bot hX θ)⟩,
    ⟨fun a s t ha ha1 => ldevCumulant_convex hX ha ha1 s t, ?_, ?_⟩, fun h0 => ?_,
    fun hi θ => ?_⟩
  · rw [ldevDomain_eq hX]
    exact convex_integrableExpSet.ordConnected
  · rw [ldevDomain_eq hX]
    exact ldev_zero_mem
  · rw [ldevDomain_eq hX] at h0 ⊢
    have heq : EqOn (fun θ => (ldevCumulant X P θ).toReal) (cgf X P)
        (interior (integrableExpSet X P)) := fun θ hθ => by
      change (ldevCumulant X P θ).toReal = cgf X P θ
      rw [ldevCumulant_of_mem (interior_subset hθ), EReal.toReal_coe]
    have hev : (fun θ => (ldevCumulant X P θ).toReal) =ᶠ[𝓝 0] cgf X P :=
      heq.eventuallyEq_of_mem (isOpen_interior.mem_nhds h0)
    have hd : deriv (cgf X P) 0 = ∫ ω, X ω ∂P := by simp [deriv_cgf_zero h0]
    refine ⟨integrable_pow_abs_of_mem_interior_integrableExpSet h0, fun θ hθ => ?_, ?_, ?_, ?_⟩
    · rw [ldevCumulant_of_mem hθ, EReal.toReal_coe]
    · have ha : AnalyticOnNhd ℝ (cgf X P) (interior (integrableExpSet X P)) := analyticOnNhd_cgf
      exact (ha.contDiffOn isOpen_interior.uniqueDiffOn).congr heq
    · rw [hev.deriv_eq, hd]
    · rw [hev.iteratedDeriv_eq, iteratedDeriv_two_cgf_eq_integral h0, hd,
        variance_eq_integral hX]
      simp
  · by_cases hθ : θ ∈ integrableExpSet X P
    · rw [ldevCumulant_of_mem hθ]
      exact EReal.coe_le_coe_iff.2 (ldev_mean_le_cgf hi hθ)
    · rw [ldevCumulant_of_notMem hX hθ]
      exact le_top

end Cumulant

section Rate

/-- **Definition (Legendre transform and rate function).** Let `Λ` be the cumulant generating
function of `X`. Its Legendre transform is `I(x) = sup_θ (θx - Λ(θ))` for real `x`, with values in
`[0, ∞]`. We call `I` the rate function of `X`, or of its law. In Lean: the supremum is taken in
`[-∞, ∞]`, and `ldevRate_nonneg` says that it is not negative. -/
@[book "def:ldev-rate"]
noncomputable def ldevRate (X : Ω → ℝ) (P : Measure Ω) (x : ℝ) : EReal :=
  ⨆ θ : ℝ, (((θ * x : ℝ) : EReal) - ldevCumulant X P θ)

theorem ldev_term_of_mem [IsProbabilityMeasure P] {θ : ℝ} (h : θ ∈ integrableExpSet X P) (x : ℝ) :
    ((θ * x : ℝ) : EReal) - ldevCumulant X P θ = ((θ * x - cgf X P θ : ℝ) : EReal) := by
  rw [ldevCumulant_of_mem h, EReal.coe_sub]

theorem ldev_term_of_notMem (hX : AEMeasurable X P) {θ : ℝ} (h : θ ∉ integrableExpSet X P)
    (x : ℝ) : ((θ * x : ℝ) : EReal) - ldevCumulant X P θ = ⊥ := by
  rw [ldevCumulant_of_notMem hX h, EReal.sub_top]

theorem ldev_term_le_rate (θ x : ℝ) :
    ((θ * x : ℝ) : EReal) - ldevCumulant X P θ ≤ ldevRate X P x :=
  le_iSup (fun θ : ℝ => ((θ * x : ℝ) : EReal) - ldevCumulant X P θ) θ

theorem ldev_le_rate [IsProbabilityMeasure P] {θ : ℝ} (h : θ ∈ integrableExpSet X P) (x : ℝ) :
    ((θ * x - cgf X P θ : ℝ) : EReal) ≤ ldevRate X P x := by
  rw [← ldev_term_of_mem h]
  exact ldev_term_le_rate θ x

theorem ldevRate_le_iff [IsProbabilityMeasure P] (hX : AEMeasurable X P) {x : ℝ} {c : EReal} :
    ldevRate X P x ≤ c ↔
      ∀ θ ∈ integrableExpSet X P, ((θ * x - cgf X P θ : ℝ) : EReal) ≤ c := by
  rw [ldevRate, iSup_le_iff]
  constructor
  · intro h θ hθ
    have h1 := h θ
    rwa [ldev_term_of_mem hθ] at h1
  · intro h θ
    by_cases hθ : θ ∈ integrableExpSet X P
    · rw [ldev_term_of_mem hθ]
      exact h θ hθ
    · rw [ldev_term_of_notMem hX hθ]
      exact bot_le

/-- The rate function has its values in `[0, ∞]`. -/
@[book "def:ldev-rate"]
theorem ldevRate_nonneg [IsProbabilityMeasure P] (x : ℝ) : 0 ≤ ldevRate X P x := by
  have h := ldev_term_le_rate (X := X) (P := P) 0 x
  simpa [ldevCumulant_zero] using h

/-- If `Λ'(θ) = x` at an interior point `θ`, then `I(x) = θx - Λ(θ)`, for the real function
`Λ`. -/
theorem ldevRate_eq_of_deriv [IsProbabilityMeasure P] {θ x : ℝ}
    (hθ : θ ∈ interior (integrableExpSet X P)) (hx : deriv (cgf X P) θ = x) :
    ldevRate X P x = ((θ * x - cgf X P θ : ℝ) : EReal) := by
  have hX : AEMeasurable X P := aemeasurable_of_mem_interior_integrableExpSet hθ
  have hθ' := interior_subset hθ
  have hpos : 0 < mgf X P θ := mgf_pos hθ'
  refine le_antisymm ((ldevRate_le_iff hX).2 fun t ht => ?_) (ldev_le_rate hθ' x)
  have h1 : Integrable (fun ω => X ω * Real.exp (θ * X ω)) P := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hθ 1
  have h2 : ∫ ω, X ω * Real.exp (θ * X ω) ∂P = x * mgf X P θ := by
    rw [← hx, deriv_cgf hθ, div_mul_cancel₀ _ hpos.ne']
  have h3 := ldev_tangent hθ' h1 h2 ht
  refine EReal.coe_le_coe_iff.2 ?_
  linarith

theorem ldevRate_mean [IsProbabilityMeasure P] (hX : Integrable X P) :
    ldevRate X P (∫ ω, X ω ∂P) = 0 := by
  refine le_antisymm ((ldevRate_le_iff hX.aemeasurable).2 fun θ hθ => ?_) (ldevRate_nonneg _)
  rw [← EReal.coe_zero]
  exact EReal.coe_le_coe_iff.2 (sub_nonpos.2 (ldev_mean_le_cgf hX hθ))

theorem ldevRate_pos [IsProbabilityMeasure P] (h0 : 0 ∈ interior (integrableExpSet X P)) {x : ℝ}
    (hx : x ≠ ∫ ω, X ω ∂P) : 0 < ldevRate X P x := by
  by_contra hcon
  have hle : ldevRate X P x ≤ 0 := not_lt.1 hcon
  have hX : AEMeasurable X P := aemeasurable_of_mem_interior_integrableExpSet h0
  have h1 := (ldevRate_le_iff hX).1 hle
  have hd : HasDerivAt (fun θ => θ * x - cgf X P θ) (x - ∫ ω, X ω ∂P) 0 := by
    have h2 : HasDerivAt (cgf X P) (∫ ω, X ω ∂P) 0 := by
      have h3 := (analyticAt_cgf h0).differentiableAt.hasDerivAt
      rwa [deriv_cgf_zero h0, probReal_univ, div_one] at h3
    exact (((hasDerivAt_id (0 : ℝ)).mul_const x).sub h2).congr_deriv (by rw [one_mul])
  have hmax : IsLocalMax (fun θ => θ * x - cgf X P θ) 0 := by
    filter_upwards [isOpen_interior.mem_nhds h0] with θ hθ
    have h4 := h1 θ (interior_subset hθ)
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h4
    simpa using h4
  exact hx (sub_eq_zero.1 (hmax.hasDerivAt_eq_zero hd))

/-- For `x ≥ E[X]`, only the terms with `θ ≥ 0` count in the supremum. -/
theorem ldevRate_eq_iSup_nonneg [IsProbabilityMeasure P] (hX : Integrable X P) {x : ℝ}
    (hx : ∫ ω, X ω ∂P ≤ x) :
    ldevRate X P x = ⨆ θ : ℝ, ⨆ _ : 0 ≤ θ, (((θ * x : ℝ) : EReal) - ldevCumulant X P θ) := by
  refine le_antisymm (iSup_le fun θ => ?_) (iSup_le fun θ => iSup_le fun _ => ldev_term_le_rate θ x)
  rcases le_total 0 θ with h | h
  · exact le_iSup₂_of_le θ h le_rfl
  · refine le_trans ?_ (le_iSup₂_of_le (0 : ℝ) le_rfl le_rfl)
    rw [ldevCumulant_zero, zero_mul, EReal.coe_zero, sub_zero]
    by_cases hθ : θ ∈ integrableExpSet X P
    · rw [ldev_term_of_mem hθ, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      have h1 := ldev_mean_le_cgf hX hθ
      have h2 := mul_le_mul_of_nonpos_left hx h
      linarith
    · rw [ldev_term_of_notMem hX.aemeasurable hθ]
      exact bot_le

/-- For `x ≤ E[X]`, only the terms with `θ ≤ 0` count in the supremum. -/
theorem ldevRate_eq_iSup_nonpos [IsProbabilityMeasure P] (hX : Integrable X P) {x : ℝ}
    (hx : x ≤ ∫ ω, X ω ∂P) :
    ldevRate X P x = ⨆ θ : ℝ, ⨆ _ : θ ≤ 0, (((θ * x : ℝ) : EReal) - ldevCumulant X P θ) := by
  refine le_antisymm (iSup_le fun θ => ?_) (iSup_le fun θ => iSup_le fun _ => ldev_term_le_rate θ x)
  rcases le_total θ 0 with h | h
  · exact le_iSup₂_of_le θ h le_rfl
  · refine le_trans ?_ (le_iSup₂_of_le (0 : ℝ) le_rfl le_rfl)
    rw [ldevCumulant_zero, zero_mul, EReal.coe_zero, sub_zero]
    by_cases hθ : θ ∈ integrableExpSet X P
    · rw [ldev_term_of_mem hθ, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      have h1 := ldev_mean_le_cgf hX hθ
      have h2 := mul_le_mul_of_nonneg_left hx h
      linarith
    · rw [ldev_term_of_notMem hX.aemeasurable hθ]
      exact bot_le

theorem ldevRate_monotoneOn [IsProbabilityMeasure P] (hX : Integrable X P) :
    MonotoneOn (ldevRate X P) (Ici (∫ ω, X ω ∂P)) := by
  intro x hx y _ hxy
  rw [ldevRate_eq_iSup_nonneg hX hx]
  refine iSup_le fun θ => iSup_le fun h => le_trans ?_ (ldev_term_le_rate θ y)
  exact EReal.sub_le_sub (EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left hxy h)) le_rfl

theorem ldevRate_antitoneOn [IsProbabilityMeasure P] (hX : Integrable X P) :
    AntitoneOn (ldevRate X P) (Iic (∫ ω, X ω ∂P)) := by
  intro x _ y hy hxy
  rw [ldevRate_eq_iSup_nonpos hX hy]
  refine iSup_le fun θ => iSup_le fun h => le_trans ?_ (ldev_term_le_rate θ x)
  exact EReal.sub_le_sub (EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonpos_left hxy h)) le_rfl

theorem ldevRate_convex [IsProbabilityMeasure P] (hX : AEMeasurable X P) {a : ℝ} (ha : 0 < a)
    (ha1 : a < 1) (x y : ℝ) : ldevRate X P (a * x + (1 - a) * y) ≤
      (a : EReal) * ldevRate X P x + ((1 - a : ℝ) : EReal) * ldevRate X P y := by
  refine (ldevRate_le_iff hX).2 fun θ hθ => ?_
  have h1 : ((θ * (a * x + (1 - a) * y) - cgf X P θ : ℝ) : EReal) =
      (a : EReal) * ((θ * x - cgf X P θ : ℝ) : EReal) +
        ((1 - a : ℝ) : EReal) * ((θ * y - cgf X P θ : ℝ) : EReal) := by
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1
    ring
  rw [h1]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (ldev_le_rate hθ x) (EReal.coe_nonneg.2 ha.le))
    (mul_le_mul_of_nonneg_left (ldev_le_rate hθ y) (EReal.coe_nonneg.2 (sub_nonneg.2 ha1.le)))

theorem ldevRate_lowerSemicontinuous [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    LowerSemicontinuous (ldevRate X P) := by
  refine lowerSemicontinuous_iSup fun θ => Continuous.lowerSemicontinuous ?_
  by_cases hθ : θ ∈ integrableExpSet X P
  · simp_rw [ldev_term_of_mem hθ]
    exact continuous_coe_real_ereal.comp (by fun_prop)
  · simp_rw [ldev_term_of_notMem hX hθ]
    exact continuous_const

/-- **Proposition (properties of the rate function).** Let `X` have the cumulant generating function
`Λ`, with `0` in the interior of `D_Λ`, and let `m = E X`. 1. `I` is convex and lower
semicontinuous. Also `I ≥ 0`. 2. `I(m) = 0`, and `I(x) > 0` for `x ≠ m`. 3. For `x ≥ m`,
`I(x) = sup_{θ ≥ 0} (θx - Λ(θ))`, and `I` is nondecreasing on `[m, ∞)`. For `x ≤ m`,
`I(x) = sup_{θ ≤ 0} (θx - Λ(θ))`, and `I` is nonincreasing on `(-∞, m]`. 4. If `θ` is an interior
point of `D_Λ` and `Λ'(θ) = x`, then `I(x) = θx - Λ(θ)`. -/
@[book "prop:ldev-rate-properties"]
theorem ldev_rate_properties [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (h0 : 0 ∈ interior (ldevDomain X P)) :
    ((∀ a x y : ℝ, 0 < a → a < 1 → ldevRate X P (a * x + (1 - a) * y) ≤
        (a : EReal) * ldevRate X P x + ((1 - a : ℝ) : EReal) * ldevRate X P y) ∧
      LowerSemicontinuous (ldevRate X P) ∧ ∀ x, 0 ≤ ldevRate X P x) ∧
    (ldevRate X P (∫ ω, X ω ∂P) = 0 ∧ ∀ x, x ≠ ∫ ω, X ω ∂P → 0 < ldevRate X P x) ∧
    (((∀ x, ∫ ω, X ω ∂P ≤ x → ldevRate X P x =
          ⨆ θ : ℝ, ⨆ _ : 0 ≤ θ, (((θ * x : ℝ) : EReal) - ldevCumulant X P θ)) ∧
        MonotoneOn (ldevRate X P) (Ici (∫ ω, X ω ∂P))) ∧
      (∀ x, x ≤ ∫ ω, X ω ∂P → ldevRate X P x =
          ⨆ θ : ℝ, ⨆ _ : θ ≤ 0, (((θ * x : ℝ) : EReal) - ldevCumulant X P θ)) ∧
        AntitoneOn (ldevRate X P) (Iic (∫ ω, X ω ∂P))) ∧
    ∀ θ ∈ interior (ldevDomain X P), ∀ x,
      deriv (fun t => (ldevCumulant X P t).toReal) θ = x →
        ldevRate X P x = ((θ * x : ℝ) : EReal) - ldevCumulant X P θ := by
  rw [ldevDomain_eq hX] at h0 ⊢
  have hi : Integrable X P := integrable_of_mem_interior_integrableExpSet h0
  refine ⟨⟨fun a x y ha ha1 => ldevRate_convex hX ha ha1 x y, ldevRate_lowerSemicontinuous hX,
    ldevRate_nonneg⟩, ⟨ldevRate_mean hi, fun x hx => ldevRate_pos h0 hx⟩,
    ⟨⟨fun x hx => ldevRate_eq_iSup_nonneg hi hx, ldevRate_monotoneOn hi⟩,
      fun x hx => ldevRate_eq_iSup_nonpos hi hx, ldevRate_antitoneOn hi⟩, fun θ hθ x hx => ?_⟩
  have hev : (fun t => (ldevCumulant X P t).toReal) =ᶠ[𝓝 θ] cgf X P := by
    filter_upwards [isOpen_interior.mem_nhds hθ] with t ht
    rw [ldevCumulant_of_mem (interior_subset ht), EReal.toReal_coe]
  rw [hev.deriv_eq] at hx
  rw [ldevRate_eq_of_deriv hθ hx, ldev_term_of_mem (interior_subset hθ)]

/-- `Λ` and `I` depend only on the law of `X`. -/
theorem ldevCumulant_map (hX : AEMeasurable X P) :
    ldevCumulant id (P.map X) = ldevCumulant X P := by
  funext θ
  rw [ldevCumulant, ldevCumulant, lintegral_map' (by fun_prop) hX]
  rfl

theorem ldevRate_map (hX : AEMeasurable X P) : ldevRate id (P.map X) = ldevRate X P := by
  funext x
  rw [ldevRate, ldevRate, ldevCumulant_map hX]

end Rate

section Table

/-- A supremum of real numbers `θx - L(θ)` that is `c`: `c` is an upper bound, and the numbers tend
to `c` along some filter. -/
theorem ldev_sup_eq {L : ℝ → ℝ} {x c : ℝ} {l : Filter ℝ} [l.NeBot]
    (hle : ∀ θ, θ * x - L θ ≤ c) (hl : Tendsto (fun θ => θ * x - L θ) l (𝓝 c)) :
    ⨆ θ : ℝ, (((θ * x : ℝ) : EReal) - (L θ : ℝ)) = (c : EReal) := by
  refine le_antisymm (iSup_le fun θ => ?_) ?_
  · rw [← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.2 (hle θ)
  · refine le_of_tendsto (EReal.tendsto_coe.2 hl) (Eventually.of_forall fun θ => ?_)
    rw [EReal.coe_sub]
    exact le_iSup (fun θ : ℝ => ((θ * x : ℝ) : EReal) - (L θ : ℝ)) θ

/-- A supremum of real numbers `θx - L(θ)` that is `∞`. -/
theorem ldev_sup_eq_top {L : ℝ → ℝ} {x : ℝ} {l : Filter ℝ} [l.NeBot]
    (hl : Tendsto (fun θ => θ * x - L θ) l atTop) :
    ⨆ θ : ℝ, (((θ * x : ℝ) : EReal) - (L θ : ℝ)) = ⊤ := by
  refine top_le_iff.1 (le_of_tendsto (EReal.tendsto_coe_nhds_top_iff.2 hl)
    (Eventually.of_forall fun θ => ?_))
  rw [EReal.coe_sub]
  exact le_iSup (fun θ : ℝ => ((θ * x : ℝ) : EReal) - (L θ : ℝ)) θ

/-- A supremum of the numbers `θx - θa`: it is `0` for `x = a` and `∞` for `x ≠ a`. -/
theorem ldev_sup_linear {L : ℝ → ℝ} {x a : ℝ} (hL : ∀ θ, L θ = θ * a) :
    (x = a → ⨆ θ : ℝ, (((θ * x : ℝ) : EReal) - (L θ : ℝ)) = ((0 : ℝ) : EReal)) ∧
      (x ≠ a → ⨆ θ : ℝ, (((θ * x : ℝ) : EReal) - (L θ : ℝ)) = ⊤) := by
  have e : (fun θ => θ * x - L θ) = fun θ => θ * (x - a) := by
    funext θ
    rw [hL]
    ring
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · refine ldev_sup_eq (l := pure 0) (fun θ => ?_) ?_
    · rw [hL, hx, sub_self]
    · rw [e, hx]
      simp only [sub_self, mul_zero]
      exact tendsto_const_nhds
  · rcases lt_or_gt_of_ne hx with h | h
    · refine ldev_sup_eq_top (l := atBot) ?_
      rw [e]
      exact tendsto_id.atBot_mul_const_of_neg (sub_neg.2 h)
    · refine ldev_sup_eq_top (l := atTop) ?_
      rw [e]
      exact tendsto_id.atTop_mul_const (sub_pos.2 h)

theorem ldevCumulant_bernoulli [IsProbabilityMeasure P] {Y : Ω → ℕ} (hY : Measurable Y) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : P1.DlBernoulli P Y p) (θ : ℝ) :
    ldevCumulant (fun ω => (Y ω : ℝ)) P θ = (Real.log (1 - p + p * Real.exp θ) : ℝ) := by
  have hq : 0 ≤ 1 - p := sub_nonneg.2 hp1
  have h1 : 0 < 1 - p + p * Real.exp θ := by
    rcases hp0.eq_or_lt with h0 | h0
    · rw [← h0]
      norm_num
    · exact add_pos_of_nonneg_of_pos hq (mul_pos h0 (Real.exp_pos _))
  have hae : ∀ᵐ ω ∂P, Y ω = 1 ∨ Y ω = 0 := by
    have hd : Disjoint {ω | Y ω = 1} {ω | Y ω = 0} := by
      refine Set.disjoint_left.2 fun ω h1 h0 => ?_
      have h1' : Y ω = 1 := h1
      have h0' : Y ω = 0 := h0
      omega
    have hu : P.real ({ω | Y ω = 1} ∪ {ω | Y ω = 0}) = 1 := by
      rw [measureReal_union hd (hY (measurableSet_singleton 0)), h.1, h.2]
      ring
    have hu' : P ({ω | Y ω = 1} ∪ {ω | Y ω = 0}) = 1 := by
      rw [← ofReal_measureReal (measure_ne_top _ _), hu, ENNReal.ofReal_one]
    exact (prob_compl_eq_zero_iff ((hY (measurableSet_singleton 1)).union
      (hY (measurableSet_singleton 0)))).2 hu'
  have hint : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (Y ω : ℝ))) ∂P =
      ENNReal.ofReal (1 - p + p * Real.exp θ) := by
    have h2 : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (θ * (Y ω : ℝ))) =
        ({ω | Y ω = 0}.indicator (fun _ => (1 : ℝ≥0∞)) ω +
          {ω | Y ω = 1}.indicator (fun _ => ENNReal.ofReal (Real.exp θ)) ω) := by
      filter_upwards [hae] with ω hω
      rcases hω with hω | hω <;> simp [hω, Set.indicator]
    have hm0 : MeasurableSet {ω | Y ω = 0} := hY (measurableSet_singleton 0)
    have hm1 : MeasurableSet {ω | Y ω = 1} := hY (measurableSet_singleton 1)
    rw [lintegral_congr_ae h2, lintegral_add_left (measurable_const.indicator hm0),
      lintegral_indicator_const hm0, lintegral_indicator_const hm1,
      ← ofReal_measureReal (measure_ne_top P {ω | Y ω = 0}),
      ← ofReal_measureReal (measure_ne_top P {ω | Y ω = 1}), h.1, h.2, one_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add hq (mul_nonneg (Real.exp_pos _).le hp0), mul_comm p]
  rw [ldevCumulant, hint, ENNReal.log_ofReal_of_pos h1]

/-- The rate function of the Bernoulli law for `0 < p < 1`. -/
theorem ldev_rate_bernoulli_inner [IsProbabilityMeasure P] {Y : Ω → ℕ} (hY : Measurable Y) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (h : P1.DlBernoulli P Y p) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ldevRate (fun ω => (Y ω : ℝ)) P x =
      ((x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) : ℝ) : EReal)) ∧
    ∀ x : ℝ, x < 0 ∨ 1 < x → ldevRate (fun ω => (Y ω : ℝ)) P x = ⊤ := by
  have hΛ := ldevCumulant_bernoulli hY hp0.le hp1.le h
  have hq : 0 < 1 - p := sub_pos.2 hp1
  have hM : ∀ θ : ℝ, 0 < 1 - p + p * Real.exp θ := fun θ =>
    add_pos hq (mul_pos hp0 (Real.exp_pos _))
  refine ⟨fun x hx0 hx1 => ?_, fun x hx => ?_⟩
  · unfold ldevRate
    simp_rw [hΛ]
    rcases hx0.eq_or_lt with rfl | hx0
    · refine ldev_sup_eq (l := atBot) (fun θ => ?_) ?_
      · have h1 : Real.log (1 - p) ≤ Real.log (1 - p + p * Real.exp θ) :=
          Real.log_le_log hq (le_add_of_nonneg_right (mul_pos hp0 (Real.exp_pos _)).le)
        rw [sub_zero, one_div, Real.log_inv]
        linarith
      · have h1 : Tendsto (fun θ => Real.log (1 - p + p * Real.exp θ)) atBot
            (𝓝 (Real.log (1 - p + p * 0))) :=
          ((Real.tendsto_exp_atBot.const_mul p).const_add (1 - p)).log (by simpa using hq.ne')
        have h2 := h1.neg
        rw [mul_zero, add_zero] at h2
        refine (h2.congr fun θ => by ring).trans_eq ?_
        rw [sub_zero, one_div, Real.log_inv]
        congr 1
        ring
    rcases hx1.eq_or_lt with rfl | hx1
    · refine ldev_sup_eq (l := atTop) (fun θ => ?_) ?_
      · have h1 : Real.log (p * Real.exp θ) ≤ Real.log (1 - p + p * Real.exp θ) :=
          Real.log_le_log (mul_pos hp0 (Real.exp_pos _)) (le_add_of_nonneg_left hq.le)
        rw [Real.log_mul hp0.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
        rw [one_div, Real.log_inv]
        linarith
      · have h1 : Tendsto (fun θ => Real.log ((1 - p) * Real.exp (-θ) + p)) atTop
            (𝓝 (Real.log ((1 - p) * 0 + p))) :=
          ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 - p)).add_const p).log
            (by simpa using hp0.ne')
        have h2 := h1.neg
        rw [mul_zero, zero_add] at h2
        refine (h2.congr fun θ => ?_).trans_eq ?_
        · have h3 : 1 - p + p * Real.exp θ =
              Real.exp θ * ((1 - p) * Real.exp (-θ) + p) := by
            rw [mul_add, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
            ring
          rw [h3, Real.log_mul (Real.exp_pos _).ne'
            (add_pos (mul_pos hq (Real.exp_pos _)) hp0).ne', Real.log_exp]
          ring
        · rw [one_div, Real.log_inv]
          congr 1
          ring
    have hx1' : 0 < 1 - x := sub_pos.2 hx1
    have e1 : Real.log (x / p) = Real.log x - Real.log p := Real.log_div hx0.ne' hp0.ne'
    have e2 : Real.log ((1 - x) / (1 - p)) = Real.log (1 - x) - Real.log (1 - p) :=
      Real.log_div hx1'.ne' hq.ne'
    refine ldev_sup_eq
      (l := pure (Real.log x + Real.log (1 - p) - Real.log p - Real.log (1 - x)))
      (fun θ => ?_) ?_
    · set M := 1 - p + p * Real.exp θ with hMdef
      have hM0 : 0 < M := hM θ
      have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hp0 (Real.exp_pos θ))
        (mul_pos hx0 hM0))
      have h2 := Real.log_le_sub_one_of_pos (div_pos hq (mul_pos hx1' hM0))
      rw [Real.log_div (mul_pos hp0 (Real.exp_pos θ)).ne' (mul_pos hx0 hM0).ne',
        Real.log_mul hp0.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul hx0.ne' hM0.ne'] at h1
      rw [Real.log_div hq.ne' (mul_pos hx1' hM0).ne', Real.log_mul hx1'.ne' hM0.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h1 hx0.le
      have h4 := mul_le_mul_of_nonneg_left h2 hx1'.le
      have h5 : x * (p * Real.exp θ / (x * M) - 1) + (1 - x) * ((1 - p) / ((1 - x) * M) - 1)
          = 0 := by
        field_simp
        rw [hMdef]
        ring
      rw [e1, e2]
      nlinarith [h3, h4, h5]
    · refine tendsto_pure_left.2 fun s hs => ?_
      have h1 : Real.exp (Real.log x + Real.log (1 - p) - Real.log p - Real.log (1 - x)) =
          x * (1 - p) / p / (1 - x) := by
        rw [Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_log hx0, Real.exp_log hq,
          Real.exp_log hp0, Real.exp_log hx1']
      have h2 : 1 - p + p * (x * (1 - p) / p / (1 - x)) = (1 - p) / (1 - x) := by
        field_simp
        ring
      have h3 : (Real.log x + Real.log (1 - p) - Real.log p - Real.log (1 - x)) * x -
          Real.log (1 - p + p * Real.exp (Real.log x + Real.log (1 - p) - Real.log p -
            Real.log (1 - x))) =
          x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) := by
        rw [h1, h2, Real.log_div hq.ne' hx1'.ne', e1, e2]
        ring
      change _ ∈ s
      rw [h3]
      exact mem_of_mem_nhds hs
  · unfold ldevRate
    simp_rw [hΛ]
    rcases hx with hx | hx
    · refine ldev_sup_eq_top (l := atBot) ?_
      refine tendsto_atTop_mono' _ ?_ (tendsto_id.atBot_mul_const_of_neg hx)
      filter_upwards [eventually_le_atBot (0 : ℝ)] with θ hθ
      have h1 : Real.log (1 - p + p * Real.exp θ) ≤ 0 := by
        refine Real.log_nonpos (hM θ).le ?_
        have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 hθ) hp0.le
        linarith
      simp only [id]
      linarith
    · refine ldev_sup_eq_top (l := atTop) ?_
      refine tendsto_atTop_mono' _ ?_ (tendsto_id.atTop_mul_const (sub_pos.2 hx))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with θ hθ
      have h1 : Real.log (1 - p + p * Real.exp θ) ≤ θ := by
        rw [← Real.log_exp θ, Real.log_exp θ]
        refine (Real.log_le_iff_le_exp (hM θ)).2 ?_
        have h2 := mul_le_mul_of_nonneg_left (Real.one_le_exp hθ) hq.le
        linarith
      simp only [id]
      linarith

/-- **Proposition (rate functions of common laws), Bernoulli.** The Bernoulli law with
`P(X = 1) = p` has `Λ(θ) = log(1 - p + pe^θ)` and `I(x) = x log(x/p) + (1 - x) log((1 - x)/(1 - p))`
for `0 ≤ x ≤ 1`, with `0 log 0 = 0`. Outside this range, `I = ∞`. In Lean: `0 ≤ p ≤ 1`. The formula
of `I` is stated for `0 < p < 1`. For `p = 0` and `p = 1` the formula has a division by zero with
the value `∞`, except where its factor is `0`; so these two cases have their own clauses: `I(p) = 0`
and `I(x) = ∞` for `x ≠ p`. -/
@[book "prop:ldev-rate-table"]
theorem ldev_rate_bernoulli [IsProbabilityMeasure P] {Y : Ω → ℕ} (hY : Measurable Y) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : P1.DlBernoulli P Y p) :
    (∀ θ, ldevCumulant (fun ω => (Y ω : ℝ)) P θ = (Real.log (1 - p + p * Real.exp θ) : ℝ)) ∧
    (0 < p → p < 1 → ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ldevRate (fun ω => (Y ω : ℝ)) P x =
      ((x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) : ℝ) : EReal)) ∧
    (p = 0 ∨ p = 1 → ldevRate (fun ω => (Y ω : ℝ)) P p = 0 ∧
      ∀ x : ℝ, x ≠ p → ldevRate (fun ω => (Y ω : ℝ)) P x = ⊤) ∧
    ∀ x : ℝ, x < 0 ∨ 1 < x → ldevRate (fun ω => (Y ω : ℝ)) P x = ⊤ := by
  have hΛ := ldevCumulant_bernoulli hY hp0 hp1 h
  have hend : p = 0 ∨ p = 1 → ldevRate (fun ω => (Y ω : ℝ)) P p = 0 ∧
      ∀ x : ℝ, x ≠ p → ldevRate (fun ω => (Y ω : ℝ)) P x = ⊤ := by
    intro hp
    have hL : ∀ θ : ℝ, Real.log (1 - p + p * Real.exp θ) = θ * p := by
      intro θ
      rcases hp with rfl | rfl
      · simp
      · simp
    unfold ldevRate
    simp_rw [hΛ]
    exact ⟨(ldev_sup_linear hL).1 rfl, fun x hx => (ldev_sup_linear hL).2 hx⟩
  refine ⟨hΛ, fun h0 h1 => (ldev_rate_bernoulli_inner hY h0 h1 h).1, hend, fun x hx => ?_⟩
  rcases hp0.eq_or_lt with h0 | h0
  · refine (hend (Or.inl h0.symm)).2 x fun hxp => ?_
    rcases hx with hx | hx <;> linarith
  rcases hp1.eq_or_lt with h1 | h1
  · refine (hend (Or.inr h1)).2 x fun hxp => ?_
    rcases hx with hx | hx <;> linarith
  exact (ldev_rate_bernoulli_inner hY h0 h1 h).2 x hx

theorem ldevCumulant_poisson [IsProbabilityMeasure P] {Y : Ω → ℕ} (hY : Measurable Y) {r : ℝ}
    (h : P1.DlPoisson P Y r) (θ : ℝ) :
    ldevCumulant (fun ω => (Y ω : ℝ)) P θ = (r * (Real.exp θ - 1) : ℝ) := by
  have h1 : HasSum (fun k : ℕ => Real.exp (θ * k) * P1.gfProb P Y k)
      (Real.exp (r * (Real.exp θ - 1))) := by
    have h2 := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (r * Real.exp θ)).mul_left
      (Real.exp (-r))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h2
    have h3 : -r + r * Real.exp θ = r * (Real.exp θ - 1) := by ring
    rw [h3] at h2
    refine h2.congr_fun fun k => ?_
    have h4 : P1.gfProb P Y k = Real.exp (-r) * r ^ k / k.factorial := h k
    rw [h4, mul_pow, ← Real.exp_nat_mul, mul_comm θ]
    ring
  have hint : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (Y ω : ℝ))) ∂P =
      ENNReal.ofReal (Real.exp (r * (Real.exp θ - 1))) := by
    rw [P1.gf_lintegral_nat P hY fun k => ENNReal.ofReal (Real.exp (θ * k)), ← h1.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg
        (fun k => mul_nonneg (Real.exp_pos _).le (P1.gfProb_nonneg P Y k)) h1.summable]
    exact tsum_congr fun k => (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  rw [ldevCumulant, hint, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]

/-- **Proposition (rate functions of common laws), Poisson.** The Poisson law with the mean `λ > 0`
has `Λ(θ) = λ(e^θ - 1)` and `I(x) = x log(x/λ) - x + λ` for `x ≥ 0`, with `0 log 0 = 0`. Outside
this range, `I = ∞`. In Lean: the mean is called `r`. -/
@[book "prop:ldev-rate-table"]
theorem ldev_rate_poisson [IsProbabilityMeasure P] {Y : Ω → ℕ} (hY : Measurable Y) {r : ℝ}
    (hr : 0 < r) (h : P1.DlPoisson P Y r) :
    (∀ θ, ldevCumulant (fun ω => (Y ω : ℝ)) P θ = (r * (Real.exp θ - 1) : ℝ)) ∧
    (∀ x : ℝ, 0 ≤ x → ldevRate (fun ω => (Y ω : ℝ)) P x =
      ((x * Real.log (x / r) - x + r : ℝ) : EReal)) ∧
    ∀ x : ℝ, x < 0 → ldevRate (fun ω => (Y ω : ℝ)) P x = ⊤ := by
  have hΛ := ldevCumulant_poisson hY h
  refine ⟨hΛ, fun x hx0 => ?_, fun x hx => ?_⟩
  · unfold ldevRate
    simp_rw [hΛ]
    rcases hx0.eq_or_lt with rfl | hx0
    · refine ldev_sup_eq (l := atBot) (fun θ => ?_) ?_
      · have h1 := mul_pos hr (Real.exp_pos θ)
        linarith
      · have h1 := (Real.tendsto_exp_atBot.const_mul r).const_sub r
        refine (h1.congr fun θ => by ring).trans_eq ?_
        congr 1
        ring
    refine ldev_sup_eq (l := pure (Real.log (x / r))) (fun θ => ?_) ?_
    · have h1 := Real.add_one_le_exp (θ - Real.log (x / r))
      rw [Real.exp_sub, Real.exp_log (div_pos hx0 hr)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
      have h3 : x * (Real.exp θ / (x / r)) = r * Real.exp θ := by
        field_simp
      rw [h3] at h2
      nlinarith [h2]
    · refine tendsto_pure_left.2 fun s hs => ?_
      have h1 : Real.log (x / r) * x - r * (Real.exp (Real.log (x / r)) - 1) =
          x * Real.log (x / r) - x + r := by
        rw [Real.exp_log (div_pos hx0 hr)]
        field_simp
        ring
      change _ ∈ s
      rw [h1]
      exact mem_of_mem_nhds hs
  · unfold ldevRate
    simp_rw [hΛ]
    refine ldev_sup_eq_top (l := atBot) ?_
    refine tendsto_atTop_mono' _ ?_ (tendsto_id.atBot_mul_const_of_neg hx)
    filter_upwards [eventually_le_atBot (0 : ℝ)] with θ hθ
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 hθ) hr.le
    simp only [id]
    linarith

/-- **Proposition (rate functions of common laws), normal.** The normal law with the mean `m` and
the variance `σ² > 0` has `Λ(θ) = mθ + σ²θ²/2` and `I(x) = (x - m)²/(2σ²)` for each real `x`. In
Lean: the variance is called `v`. -/
@[book "prop:ldev-rate-table"]
theorem ldev_rate_normal [IsProbabilityMeasure P] {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (h : HasLaw X (gaussianReal m v) P) :
    (∀ θ, ldevCumulant X P θ = (m * θ + v * θ ^ 2 / 2 : ℝ)) ∧
    ∀ x : ℝ, ldevRate X P x = (((x - m) ^ 2 / (2 * v) : ℝ) : EReal) := by
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hΛ : ∀ θ, ldevCumulant X P θ = (m * θ + v * θ ^ 2 / 2 : ℝ) := fun θ => by
    have h1 : θ ∈ integrableExpSet X P := by
      have h2 : Integrable (fun y : ℝ => Real.exp (θ * y)) (gaussianReal m v) :=
        integrable_exp_mul_gaussianReal θ
      rw [← h.map_eq] at h2
      exact h2.comp_aemeasurable h.aemeasurable
    rw [ldevCumulant_of_mem h1, cgf, mgf_gaussianReal h, Real.log_exp]
  refine ⟨hΛ, fun x => ?_⟩
  unfold ldevRate
  simp_rw [hΛ]
  refine ldev_sup_eq (l := pure ((x - m) / v)) (fun θ => ?_) ?_
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (v * θ - (x - m))]
  · refine tendsto_pure_left.2 fun s hs => ?_
    have h1 : (x - m) / v * x - (m * ((x - m) / v) + v * ((x - m) / v) ^ 2 / 2) =
        (x - m) ^ 2 / (2 * v) := by
      field_simp
      ring
    change _ ∈ s
    rw [h1]
    exact mem_of_mem_nhds hs

theorem ldev_lintegral_exp {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) ∂(expMeasure r) =
      if θ < r then ENNReal.ofReal (r / (r - θ)) else ⊤ := by
  have hm : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have h0 : ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) ∂(expMeasure r) =
      ∫⁻ y, exponentialPDF r y * ENNReal.ofReal (Real.exp (θ * y)) :=
    lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)
  rw [h0]
  split_ifs with h
  · have hd : 0 < r - θ := sub_pos.2 h
    have h1 : ∀ y, exponentialPDF r y * ENNReal.ofReal (Real.exp (θ * y)) =
        ENNReal.ofReal (r / (r - θ)) * exponentialPDF (r - θ) y := fun y => by
      rw [exponentialPDF_eq, exponentialPDF_eq, ← ENNReal.ofReal_mul (div_pos hr hd).le,
        ← ENNReal.ofReal_mul' (Real.exp_pos _).le]
      congr 1
      split_ifs with hy
      · rw [mul_assoc, ← Real.exp_add, ← mul_assoc, div_mul_cancel₀ _ hd.ne']
        congr 2
        ring
      · simp
    simp_rw [h1]
    have hm' : Measurable (exponentialPDF (r - θ)) :=
      (measurable_exponentialPDFReal _).ennreal_ofReal
    rw [lintegral_const_mul _ hm',
      lintegral_exponentialPDF_eq_one hd, mul_one]
  · refine top_le_iff.1 ?_
    calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Ioi (0 : ℝ), ENNReal.ofReal r := by
          rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top]
          exact (ENNReal.ofReal_pos.2 hr).ne'
      _ ≤ ∫⁻ y in Ioi (0 : ℝ), exponentialPDF r y * ENNReal.ofReal (Real.exp (θ * y)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
          have hy0 : (0 : ℝ) < y := hy
          rw [exponentialPDF_eq, ite_eq_left hy0.le, ← ENNReal.ofReal_mul' (Real.exp_pos _).le,
            mul_assoc, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hr.le (Real.one_le_exp ?_))
          have h2 := mul_le_mul_of_nonneg_right (not_lt.1 h) hy0.le
          linarith
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **Proposition (rate functions of common laws), exponential.** The exponential law with the rate
`λ > 0` has `Λ(θ) = -log(1 - θ/λ)` for `θ < λ` and `Λ(θ) = ∞` for `θ ≥ λ`, and
`I(x) = λx - 1 - log(λx)` for `x > 0`. Outside this range, `I = ∞`. In Lean: the rate is called
`r`. -/
@[book "prop:ldev-rate-table"]
theorem ldev_rate_exponential [IsProbabilityMeasure P] {r : ℝ} (hr : 0 < r)
    (h : HasLaw X (expMeasure r) P) :
    (∀ θ < r, ldevCumulant X P θ = (-Real.log (1 - θ / r) : ℝ)) ∧
    (∀ θ, r ≤ θ → ldevCumulant X P θ = ⊤) ∧
    (∀ x : ℝ, 0 < x → ldevRate X P x = ((r * x - 1 - Real.log (r * x) : ℝ) : EReal)) ∧
    ∀ x : ℝ, x ≤ 0 → ldevRate X P x = ⊤ := by
  have hint : ∀ θ : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X ω)) ∂P =
      if θ < r then ENNReal.ofReal (r / (r - θ)) else ⊤ := fun θ => by
    rw [← ldev_lintegral_exp hr θ, ← h.map_eq, lintegral_map' (by fun_prop) h.aemeasurable]
  have h1 : ∀ θ < r, ldevCumulant X P θ = (-Real.log (1 - θ / r) : ℝ) := fun θ hθ => by
    have hd : 0 < r - θ := sub_pos.2 hθ
    rw [ldevCumulant, hint, ite_eq_left hθ, ENNReal.log_ofReal_of_pos (div_pos hr hd),
      ← Real.log_inv]
    congr 2
    field_simp
  have h2 : ∀ θ, r ≤ θ → ldevCumulant X P θ = ⊤ := fun θ hθ => by
    rw [ldevCumulant, hint, ite_eq_right (not_lt.2 hθ), ENNReal.log_top]
  refine ⟨h1, h2, fun x hx => le_antisymm (iSup_le fun θ => ?_) ?_, fun x hx => ?_⟩
  · rcases lt_or_ge θ r with hθ | hθ
    · have hd : 0 < r - θ := sub_pos.2 hθ
      rw [h1 θ hθ, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have h3 := Real.log_le_sub_one_of_pos (mul_pos hd hx)
      have h4 : 1 - θ / r = (r - θ) * x / (r * x) := by
        field_simp
      rw [h4, Real.log_div (mul_pos hd hx).ne' (mul_pos hr hx).ne']
      linarith
    · rw [h2 θ hθ, EReal.sub_top]
      exact bot_le
  · have hθ : r - 1 / x < r := sub_lt_self _ (one_div_pos.2 hx)
    refine le_trans (le_of_eq ?_) (ldev_term_le_rate (r - 1 / x) x)
    rw [h1 _ hθ, ← EReal.coe_sub]
    have h3 : 1 - (r - 1 / x) / r = (r * x)⁻¹ := by
      field_simp
      ring
    rw [h3, Real.log_inv]
    congr 1
    field_simp
  · have h3 : Tendsto (fun θ : ℝ => Real.log (1 - θ / r)) atBot atTop := by
      refine Real.tendsto_log_atTop.comp ?_
      have h4 : Tendsto (fun θ : ℝ => -(θ / r)) atBot atTop :=
        tendsto_neg_atBot_atTop.comp (tendsto_id.atBot_div_const hr)
      exact (tendsto_atTop_add_const_left _ (1 : ℝ) h4).congr fun θ => by ring
    refine top_le_iff.1 (le_of_tendsto (EReal.tendsto_coe_nhds_top_iff.2 h3) ?_)
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with θ hθ
    refine le_trans ?_ (ldev_term_le_rate θ x)
    rw [h1 θ (hθ.trans hr), ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have h5 := mul_nonneg_of_nonpos_of_nonpos hθ.le hx
    linarith

end Table

end Math3.P3
