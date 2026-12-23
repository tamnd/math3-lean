/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.EMetricSpace.Diam
import Math3.Core

/-!
# N3 Chapter 13: Measure Zero and the Lebesgue Integral

The statements of Chapter 13 of N3 Real Analysis. Mathlib writes `volume` for the Lebesgue measure
on `ℝ`, `∀ᵐ x ∂μ, P x` for a property that holds almost everywhere, and `∫ x in s, f x` for the
Lebesgue integral on a set `s`. A function on `[a, b]` is here a function on `ℝ`: the statements
only use its values on `[a, b]`. Mathlib builds the Lebesgue integral from simple functions and not
from upper functions, so the statements on the integral are stated for the integral of Mathlib.

These statements are not stated here: `prop:leb-oscillation-closed`, the criterion of Lebesgue
`thm:leb-criterion` and `prop:leb-bad-length`, `prop:leb-compositions`, the fat Cantor set
(`prop:leb-fat-cantor`, `prop:leb-l1-not-complete`), the construction by upper functions
(`thm:leb-monotone-lemmas`, `def:leb-upper-function`, `thm:leb-well-defined`, `def:leb-integrable`,
`def:leb-integral`, `thm:leb-riemann-agree`), and `thm:leb-monotone-convergence`.
-/

namespace Math3.N3

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Sets of measure zero -/

/-- A set `A ⊆ ℝ` has measure zero if for each `ε > 0` there are open intervals `I_1, I_2, ...`
with `A ⊆ ⋃ I_k` and `∑ |I_k| < ε`.

In Lean: the interval `I_k` is `Ioo (c k) (d k)`, and the sum is taken in `[0, ∞]`. -/
@[book "def:leb-measure-zero"]
def HasMeasureZeroBook (A : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ c d : ℕ → ℝ, A ⊆ ⋃ k, Ioo (c k) (d k) ∧
    ∑' k, ENNReal.ofReal (d k - c k) < ENNReal.ofReal ε

/-- A set has measure zero in the sense of the book exactly when its Lebesgue measure is `0`. -/
theorem hasMeasureZeroBook_iff (A : Set ℝ) : HasMeasureZeroBook A ↔ volume A = 0 := by
  constructor
  · intro h
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    obtain ⟨c, d, hA, hs⟩ := h ε (NNReal.coe_pos.2 hε)
    rw [zero_add]
    calc volume A ≤ volume (⋃ k, Ioo (c k) (d k)) := measure_mono hA
      _ ≤ ∑' k, volume (Ioo (c k) (d k)) := measure_iUnion_le _
      _ = ∑' k, ENNReal.ofReal (d k - c k) := by simp only [Real.volume_Ioo]
      _ ≤ ENNReal.ofReal ε := hs.le
      _ = ε := ENNReal.ofReal_coe_nnreal
  · intro h ε hε
    set e := ENNReal.ofReal ε
    have he : e ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
    obtain ⟨η, hη0, hη⟩ :=
      ENNReal.exists_pos_sum_of_countable (ENNReal.half_pos (ENNReal.half_pos he).ne').ne' ℕ
    have hA : StieltjesFunction.id.outer A < e / 2 := by
      have h0 : volume A = StieltjesFunction.id.outer A := by
        rw [Real.volume_eq_stieltjes_id, StieltjesFunction.measure]
        rfl
      rw [← h0, h]
      exact ENNReal.half_pos he
    rw [StieltjesFunction.outer, OuterMeasure.ofFunction_apply] at hA
    obtain ⟨t, ht⟩ := iInf_lt_iff.1 hA
    obtain ⟨hAt, hts⟩ := iInf_lt_iff.1 ht
    have hlen : ∀ n, ∃ a b : ℝ, t n ⊆ Ioc a b ∧
        ENNReal.ofReal (b - a) < StieltjesFunction.id.length (t n) + η n := by
      intro n
      have hfin : StieltjesFunction.id.length (t n) ≠ ∞ :=
        ne_top_of_le_ne_top (ne_top_of_lt hts)
          (le_tsum (fun i => StieltjesFunction.id.length (t i)) n)
      have hlt : StieltjesFunction.id.length (t n) < StieltjesFunction.id.length (t n) + η n :=
        ENNReal.lt_add_right hfin (by exact_mod_cast (hη0 n).ne')
      have hlt' : (⨅ (a) (b) (_ : t n \ botSet ⊆ Ioc a b),
          ENNReal.ofReal (StieltjesFunction.id b - StieltjesFunction.id a)) <
            StieltjesFunction.id.length (t n) + η n := by
        rw [← StieltjesFunction.length_eq]
        exact hlt
      obtain ⟨a, ha⟩ := iInf_lt_iff.1 hlt'
      obtain ⟨b, hb⟩ := iInf_lt_iff.1 ha
      obtain ⟨hab, hb'⟩ := iInf_lt_iff.1 hb
      exact ⟨a, b, fun x hx => hab ⟨hx, not_isBot x⟩, hb'⟩
    choose a b hab hb using hlen
    refine ⟨a, fun n => b n + η n, fun x hx => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 (hAt hx)
      have hx' := hab n hn
      exact mem_iUnion.2 ⟨n, hx'.1, by linarith [hx'.2, NNReal.coe_pos.2 (hη0 n)]⟩
    · calc ∑' n, ENNReal.ofReal (b n + η n - a n)
          ≤ ∑' n, (StieltjesFunction.id.length (t n) + ((η n : ℝ≥0∞) + η n)) :=
            tsum_le_tsum fun n => by
              calc ENNReal.ofReal (b n + η n - a n) = ENNReal.ofReal ((b n - a n) + η n) := by
                    congr 1
                    ring
                _ ≤ ENNReal.ofReal (b n - a n) + ENNReal.ofReal (η n) := ENNReal.ofReal_add_le
                _ = ENNReal.ofReal (b n - a n) + η n := by rw [ENNReal.ofReal_coe_nnreal]
                _ ≤ StieltjesFunction.id.length (t n) + η n + η n := by
                    gcongr
                    exact (hb n).le
                _ = _ := add_assoc _ _ _
        _ = ∑' n, StieltjesFunction.id.length (t n) +
              (∑' n, (η n : ℝ≥0∞) + ∑' n, (η n : ℝ≥0∞)) := by
            rw [tsum_add, tsum_add]
        _ < e / 2 + (e / 2 / 2 + e / 2 / 2) := ENNReal.add_lt_add hts (ENNReal.add_lt_add hη hη)
        _ = e := by rw [ENNReal.add_halves, ENNReal.add_halves]

/-- If each of the sets `A_1, A_2, ...` has measure zero, then their union has measure zero. In
particular every countable set has measure zero. -/
@[book "prop:leb-countable-union"]
theorem countable_union {A : ℕ → Set ℝ} (hA : ∀ n, HasMeasureZeroBook (A n)) :
    HasMeasureZeroBook (⋃ n, A n) ∧ ∀ B : Set ℝ, B.Countable → HasMeasureZeroBook B := by
  simp only [hasMeasureZeroBook_iff] at hA ⊢
  exact ⟨measure_iUnion_null hA, fun B hB => hB.measure_zero volume⟩

/-- Let `a < b`. If open intervals `I_1, I_2, ...` cover `[a, b]`, then `∑ |I_k| ≥ b - a`. In
particular `[a, b]` does not have measure zero. -/
@[book "thm:leb-interval-not-null"]
theorem interval_not_null {a b : ℝ} (hab : a < b) :
    (∀ c d : ℕ → ℝ, Icc a b ⊆ ⋃ k, Ioo (c k) (d k) →
      ENNReal.ofReal (b - a) ≤ ∑' k, ENNReal.ofReal (d k - c k)) ∧
    ¬ HasMeasureZeroBook (Icc a b) := by
  refine ⟨fun c d hc => ?_, ?_⟩
  · calc ENNReal.ofReal (b - a) = volume (Icc a b) := (Real.volume_Icc).symm
      _ ≤ volume (⋃ k, Ioo (c k) (d k)) := measure_mono hc
      _ ≤ ∑' k, volume (Ioo (c k) (d k)) := measure_iUnion_le _
      _ = ∑' k, ENNReal.ofReal (d k - c k) := by simp only [Real.volume_Ioo]
  · rw [hasMeasureZeroBook_iff, Real.volume_Icc, ENNReal.ofReal_eq_zero, not_le, sub_pos]
    exact hab

/-! ### The oscillation -/

/-- Let `f` be bounded on `[a, b]`, let `x ∈ [a, b]`, and let `J_δ = [a, b] ∩ (x - δ, x + δ)`. The
oscillation of `f` at `x` is `ω_f(x) = inf_{δ > 0} osc(f, J_δ)`.

In Lean: `osc(f, J) = sup_J f - inf_J f` is the diameter of the image `f(J)`, with values in
`[0, ∞]`, so `f` need not be bounded. -/
@[book "def:leb-oscillation"]
noncomputable def oscillationBook (f : ℝ → ℝ) (a b x : ℝ) : ℝ≥0∞ :=
  ⨅ δ > 0, Metric.ediam (f '' (Icc a b ∩ Ioo (x - δ) (x + δ)))

/-- A function `f` on `[a, b]` is continuous at `x` if and only if `ω_f(x) = 0`.

In Lean: continuity at `x` is continuity within `[a, b]`. -/
@[book "prop:leb-oscillation-continuity"]
theorem oscillation_continuity {f : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Icc a b) :
    ContinuousWithinAt f (Icc a b) x ↔ oscillationBook f a b x = 0 := by
  rw [Metric.continuousWithinAt_iff]
  constructor
  · intro h
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    rw [zero_add]
    obtain ⟨δ, hδ, hf⟩ := h (ε / 2) (half_pos (NNReal.coe_pos.2 hε))
    refine (iInf₂_le δ hδ).trans (Metric.ediam_le ?_)
    rintro _ ⟨y, ⟨hy, hyx⟩, rfl⟩ _ ⟨z, ⟨hz, hzx⟩, rfl⟩
    have hy' : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hyx.1, hyx.2]
    have hz' : dist z x < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hzx.1, hzx.2]
    have h1 := hf hy hy'
    have h2 := hf hz hz'
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith [dist_triangle_right (f y) (f z) (f x)])
  · intro h ε hε
    have hlt : oscillationBook f a b x < ENNReal.ofReal ε := by
      rw [h]
      exact ENNReal.ofReal_pos.2 hε
    obtain ⟨δ, hδ⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hδ0, hd⟩ := iInf_lt_iff.1 hδ
    refine ⟨δ, hδ0, @fun y hy hyx => ?_⟩
    rw [Real.dist_eq, abs_lt] at hyx
    have hy' : y ∈ Icc a b ∩ Ioo (x - δ) (x + δ) :=
      ⟨hy, by constructor <;> linarith [hyx.1, hyx.2]⟩
    have hx' : x ∈ Icc a b ∩ Ioo (x - δ) (x + δ) := ⟨hx, by constructor <;> linarith⟩
    exact edist_lt_ofReal.1
      ((Metric.edist_le_ediam_of_mem (mem_image_of_mem f hy') (mem_image_of_mem f hx')).trans_lt hd)

/-! ### Almost everywhere -/

/-- A property of the points `x` of `[a, b]` holds almost everywhere if the set of the points where
it does not hold has measure zero. -/
@[book "def:leb-almost-everywhere"]
def AEOnBook (P : ℝ → Prop) (a b : ℝ) : Prop :=
  HasMeasureZeroBook {x | x ∈ Icc a b ∧ ¬ P x}

/-- Almost everywhere in the sense of the book is `∀ᵐ` of Mathlib for the measure `volume` on
`[a, b]`. -/
theorem aeOnBook_iff (P : ℝ → Prop) (a b : ℝ) :
    AEOnBook P a b ↔ ∀ᵐ x ∂(volume.restrict (Icc a b)), P x := by
  rw [AEOnBook, hasMeasureZeroBook_iff, ae_restrict_iff' measurableSet_Icc, ae_iff]
  simp only [not_imp]

/-- Let `f = 0` almost everywhere on `[a, b]`. Then `∫_a^b f = 0`. So two functions that are equal
almost everywhere have the same integral.

In Lean: the integral is the integral of Mathlib, so `f` need not be Riemann integrable. -/
@[book "prop:leb-ae-zero-integral"]
theorem ae_zero_integral {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} :
    ((∀ᵐ x ∂(volume.restrict (Icc a b)), f x = 0) → ∫ x in a..b, f x = 0) ∧
    ((∀ᵐ x ∂(volume.restrict (Icc a b)), f x = g x) → ∫ x in a..b, f x = ∫ x in a..b, g x) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [intervalIntegral.integral_of_le hab]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h)
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h)

/-- A step function on `[a, b]` is a function `φ` with a partition `a = x_0 < ... < x_m = b` and
numbers `c_1, ..., c_m` such that `φ(x) = c_i` on each open piece `(x_{i-1}, x_i)`.

In Lean: the indices start at `0`, so `φ = c i` on `(x i, x (i + 1))`. -/
@[book "def:leb-step-function"]
def IsStepFunctionBook (φ : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ (m : ℕ) (x c : ℕ → ℝ), x 0 = a ∧ x m = b ∧ (∀ i < m, x i < x (i + 1)) ∧
    ∀ i < m, ∀ y ∈ Ioo (x i) (x (i + 1)), φ y = c i

/-! ### The convergence theorems -/

/-- Let `f_n` be Lebesgue integrable on `[a, b]` with `f_n → f` almost everywhere, and let `g` be
Lebesgue integrable with `|f_n| ≤ g` almost everywhere for all `n`. Then `f` is Lebesgue integrable
and `∫_a^b f = lim ∫_a^b f_n`.

In Lean: `|f_n|` is the norm `‖f_n‖`. -/
@[book "thm:leb-dominated-convergence"]
theorem dominated_convergence {F : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ n, IntegrableOn (F n) (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hb : ∀ n, ∀ᵐ x ∂(volume.restrict (Icc a b)), ‖F n x‖ ≤ g x)
    (hlim : ∀ᵐ x ∂(volume.restrict (Icc a b)), Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    IntegrableOn f (Icc a b) ∧
      Tendsto (fun n => ∫ x in Icc a b, F n x) atTop (𝓝 (∫ x in Icc a b, f x)) := by
  have hm := fun n => (hF n).aestronglyMeasurable
  refine ⟨hg.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hlim) ?_,
    tendsto_integral_of_dominated_convergence g hm hg hb hlim⟩
  filter_upwards [ae_all_iff.2 hb, hlim] with x hx hl
  exact le_of_tendsto' hl.norm hx

/-- The space `L^1[a, b]` with the metric `d_1` is complete.

In Lean: `L^1[a, b]` is `Lp ℝ 1` for the measure `volume` on `[a, b]`.

Partial: That the classes of the step functions are dense in `L^1[a, b]`, so that it is a completion
of them, is left out. -/
@[book "thm:leb-l1-complete"]
theorem l1_complete (a b : ℝ) : CompleteSpace (Lp ℝ 1 (volume.restrict (Icc a b))) :=
  inferInstance

end Math3.N3
