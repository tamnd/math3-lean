/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Order.LeftRightLim
import Math3.Core

/-!
# Selection, density of the polynomials, and an indeterminate moment problem

The selection theorem of Helly for bounded nondecreasing functions, the density of the polynomials
in `L^2(μ)` for a measure with compact support, and the example of Stieltjes of different weights
with the same moments.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology

namespace Math3.N23

/-! ## Selection -/

/-- On a countable set of points some subsequence of a bounded sequence of functions converges. -/
theorem exists_subseq_tendsto_of_countable {C : ℝ} {F : ℕ → ℝ → ℝ} (hF : ∀ n x, F n x ∈ Icc (-C) C)
    {S : Set ℝ} (hS : S.Countable) :
    ∃ η : ℕ → ℕ, StrictMono η ∧ ∀ x ∈ S, ∃ l : ℝ, Tendsto (fun n => F (η n) x) atTop (𝓝 l) := by
  have : Countable S := hS.to_subtype
  have h1 : IsCompact (Set.pi univ fun _ : S => Icc (-C) C) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨a, -, η, hη, h2⟩ := h1.tendsto_subseq (x := fun n (s : S) => F n s)
    fun n s _ => hF n s
  exact ⟨η, hη, fun x hx => ⟨a ⟨x, hx⟩, tendsto_pi_nhds.1 h2 ⟨x, hx⟩⟩⟩

/-- **Selection.** Let `C ≥ 0`, and let `F_1, F_2, …` be nondecreasing functions from `ℝ` to
`[-C, C]`. Then some subsequence converges at each point of `ℝ`. The limit is a nondecreasing
function from `ℝ` to `[-C, C]`. -/
@[book "lem:opol-selection"]
theorem opol_selection {C : ℝ} {F : ℕ → ℝ → ℝ} (hm : ∀ n, Monotone (F n))
    (hF : ∀ n x, F n x ∈ Icc (-C) C) :
    ∃ η : ℕ → ℕ, StrictMono η ∧ ∃ G : ℝ → ℝ,
      (∀ x, Tendsto (fun n => F (η n) x) atTop (𝓝 (G x))) ∧
      Monotone G ∧ ∀ x, G x ∈ Icc (-C) C := by
  obtain ⟨η₁, hη₁, h1⟩ := exists_subseq_tendsto_of_countable hF
    (countable_range fun q : ℚ => (q : ℝ))
  set U : ℝ → ℝ := fun x => limsup (fun n => F (η₁ n) x) atTop with hU
  have hb : ∀ x, IsBoundedUnder (· ≤ ·) atTop fun n => F (η₁ n) x := fun x =>
    isBoundedUnder_of ⟨C, fun n => (hF _ x).2⟩
  have hb' : ∀ x, IsBoundedUnder (· ≥ ·) atTop fun n => F (η₁ n) x := fun x =>
    isBoundedUnder_of ⟨-C, fun n => (hF _ x).1⟩
  have hUm : Monotone U := fun x y hxy =>
    limsup_le_limsup (Eventually.of_forall fun n => hm _ hxy) (hb' x).isCoboundedUnder_le (hb y)
  have hUq : ∀ q : ℚ, Tendsto (fun n => F (η₁ n) q) atTop (𝓝 (U q)) := by
    intro q
    obtain ⟨l, hl⟩ := h1 q ⟨q, rfl⟩
    have h2 : U q = l := hl.limsup_eq
    rwa [h2]
  -- at a point of continuity of `U` the first subsequence converges
  have hcont : ∀ x, ContinuousAt U x → Tendsto (fun n => F (η₁ n) x) atTop (𝓝 (U x)) := by
    intro x hx
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨l, hl, h2⟩ := exists_Ioc_subset_of_mem_nhds (hx.eventually (lt_mem_nhds ha))
        ⟨x - 1, by linarith⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hl
      have h3 : a < U q := h2 ⟨hq1, hq2.le⟩
      filter_upwards [(hUq q).eventually (lt_mem_nhds h3)] with n hn
      exact hn.trans_le (hm _ hq2.le)
    · obtain ⟨u, hu, h2⟩ := exists_Ico_subset_of_mem_nhds (hx.eventually (gt_mem_nhds ha))
        ⟨x + 1, by linarith⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hu
      have h3 : U q < a := h2 ⟨hq1.le, hq2⟩
      filter_upwards [(hUq q).eventually (gt_mem_nhds h3)] with n hn
      exact (hm _ hq1.le).trans_lt hn
  obtain ⟨η₂, hη₂, h2⟩ := exists_subseq_tendsto_of_countable (F := fun n => F (η₁ n))
    (fun n x => hF _ x) hUm.countable_not_continuousAt
  have h3 : ∀ x, ∃ l, Tendsto (fun n => F (η₁ (η₂ n)) x) atTop (𝓝 l) := by
    intro x
    by_cases hx : ContinuousAt U x
    · exact ⟨U x, (hcont x hx).comp hη₂.tendsto_atTop⟩
    · exact h2 x hx
  choose G hG using h3
  refine ⟨fun n => η₁ (η₂ n), hη₁.comp hη₂, G, hG, fun x y hxy => ?_, fun x => ?_⟩
  · exact le_of_tendsto_of_tendsto' (hG x) (hG y) fun n => hm _ hxy
  · exact isClosed_Icc.mem_of_tendsto (hG x) (Eventually.of_forall fun n => hF _ x)

/-! ## Density of the polynomials -/

theorem eval_map_ofRealHom (p : Polynomial ℝ) (x : ℝ) :
    (p.map Complex.ofRealHom).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom x

/-- **Compact support.** If `μ` has a compact support, then the polynomials are dense in
`L^2(μ)`: for each `f` in `L^2(μ)` with complex values and each `ε > 0` there is a polynomial `p`
with `‖f - p‖ ≤ ε`. -/
@[book "prop:opol-complete-compact"]
theorem opol_complete_compact {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : IsCompact μ.support)
    {f : ℝ → ℂ} (hf : MemLp f 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, MemLp (fun x : ℝ => p.eval (x : ℂ)) 2 μ ∧
      eLpNorm (fun x : ℝ => f x - p.eval (x : ℂ)) 2 μ ≤ ENNReal.ofReal ε := by
  obtain ⟨g, hg, hg2⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
    (ε := ENNReal.ofReal (ε / 2)) (by simpa using hε)
  set A : ℝ≥0∞ := μ univ ^ (2 : ℝ≥0∞).toReal⁻¹ with hA
  have hAtop : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ univ)
  set δ : ℝ := ε / (4 * (A.toReal + 1)) with hδ
  have hA0 : 0 ≤ A.toReal := ENNReal.toReal_nonneg
  have hδ0 : 0 < δ := by positivity
  obtain ⟨R, hR⟩ := hμ.isBounded.subset_closedBall 0
  rw [Real.closedBall_eq_Icc] at hR
  have hgc : Continuous fun x => g x := g.continuous
  obtain ⟨p₁, hp₁⟩ := exists_polynomial_near_of_continuousOn (0 - R) (0 + R) (fun x => (g x).re)
    (Complex.continuous_re.comp hgc).continuousOn δ hδ0
  obtain ⟨p₂, hp₂⟩ := exists_polynomial_near_of_continuousOn (0 - R) (0 + R) (fun x => (g x).im)
    (Complex.continuous_im.comp hgc).continuousOn δ hδ0
  set p : Polynomial ℂ := p₁.map Complex.ofRealHom +
    Polynomial.C Complex.I * p₂.map Complex.ofRealHom with hp
  have hpe : ∀ x : ℝ, p.eval (x : ℂ) = (p₁.eval x : ℝ) + Complex.I * (p₂.eval x : ℝ) := by
    intro x
    rw [hp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_map_ofRealHom,
      eval_map_ofRealHom]
  have hbound : ∀ᵐ x ∂μ, ‖(g x - p.eval (x : ℂ) : ℂ)‖ ≤ 2 * δ := by
    filter_upwards [μ.support_mem_ae] with x hx
    have h1 := (hp₁ x (hR hx)).le
    have h2 := (hp₂ x (hR hx)).le
    rw [abs_sub_comm] at h1 h2
    have h3 := Complex.norm_le_abs_re_add_abs_im (g x - p.eval (x : ℂ))
    have h4 : (g x - p.eval (x : ℂ)).re = (g x).re - p₁.eval x := by simp [hpe]
    have h5 : (g x - p.eval (x : ℂ)).im = (g x).im - p₂.eval x := by simp [hpe]
    rw [h4, h5] at h3
    linarith
  have hpc : Continuous fun x : ℝ => p.eval (x : ℂ) :=
    p.continuous.comp Complex.continuous_ofReal
  have hdiff : MemLp (fun x : ℝ => g x - p.eval (x : ℂ)) 2 μ :=
    MemLp.of_bound (hgc.sub hpc).aestronglyMeasurable (2 * δ) hbound
  have hpm : MemLp (fun x : ℝ => p.eval (x : ℂ)) 2 μ := by
    have h1 := hg2.sub hdiff
    refine h1.ae_eq (Eventually.of_forall fun x => ?_)
    simp
  refine ⟨p, hpm, ?_⟩
  have h1 : (fun x : ℝ => f x - p.eval (x : ℂ)) =
      (f - (g : ℝ → ℂ)) + fun x : ℝ => g x - p.eval (x : ℂ) := by
    ext x
    simp
  have h2 : eLpNorm (fun x : ℝ => g x - p.eval (x : ℂ)) 2 μ ≤ ENNReal.ofReal (ε / 2) := by
    refine (eLpNorm_le_of_ae_bound hdiff.aestronglyMeasurable hbound).trans ?_
    rw [← hA, ← ENNReal.ofReal_toReal hAtop, ← ENNReal.ofReal_mul hA0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : A.toReal * (2 * δ) = ε / 2 * (A.toReal / (A.toReal + 1)) := by
      rw [hδ]
      field_simp
      ring
    rw [h3]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  rw [h1]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  refine (add_le_add hg h2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-! ## The example of Stieltjes -/

/-- The weight `w_ε(x) = x^(-ln x) (1 + ε sin(2π ln x))` of Stieltjes. -/
noncomputable def stieltjesWeight (ε x : ℝ) : ℝ :=
  x ^ (-Real.log x) * (1 + ε * Real.sin (2 * π * Real.log x))

theorem integral_exp_neg_sq_mul_sin :
    ∫ v : ℝ, Real.exp (-1 * v ^ 2) * Real.sin (2 * π * v) = 0 := by
  have h1 := integral_neg_eq_self (fun v : ℝ => Real.exp (-1 * v ^ 2) * Real.sin (2 * π * v)) volume
  have h2 : (fun v : ℝ => Real.exp (-1 * (-v) ^ 2) * Real.sin (2 * π * -v)) =
      fun v : ℝ => -(Real.exp (-1 * v ^ 2) * Real.sin (2 * π * v)) := by
    ext v
    rw [neg_sq, mul_neg, Real.sin_neg, mul_neg]
  rw [h2, integral_neg] at h1
  linarith

theorem integral_stieltjes_shift (ε : ℝ) (n : ℕ) :
    ∫ v : ℝ, Real.exp (-1 * v ^ 2) * (1 + ε * Real.sin (2 * π * (v + ((n : ℝ) + 1) / 2))) =
      √π := by
  have h1 : (fun v : ℝ => Real.exp (-1 * v ^ 2) *
      (1 + ε * Real.sin (2 * π * (v + ((n : ℝ) + 1) / 2)))) =
      fun v : ℝ => Real.exp (-1 * v ^ 2) +
        ε * (-1) ^ (n + 1) * (Real.exp (-1 * v ^ 2) * Real.sin (2 * π * v)) := by
    ext v
    have h2 : 2 * π * (v + ((n : ℝ) + 1) / 2) = 2 * π * v + (n + 1 : ℕ) * π := by
      push_cast
      ring
    rw [h2, Real.sin_add_nat_mul_pi]
    ring
  have h3 : Integrable fun v : ℝ => Real.exp (-1 * v ^ 2) := integrable_exp_neg_mul_sq one_pos
  have h4 : Integrable fun v : ℝ => Real.exp (-1 * v ^ 2) * Real.sin (2 * π * v) := by
    refine h3.mono' (by fun_prop : Continuous fun v : ℝ =>
      Real.exp (-1 * v ^ 2) * Real.sin (2 * π * v)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  rw [h1, integral_add h3 (h4.const_mul _), integral_const_mul, integral_exp_neg_sq_mul_sin,
    mul_zero, add_zero, integral_gaussian, div_one]

/-- **The example of Stieltjes.** For `-1 ≤ ε ≤ 1` let `w_ε(x) = x^(-ln x) (1 + ε sin(2π ln x))`
for `x > 0`. Then `w_ε ≥ 0`, and for each integer `n ≥ 0` and each `ε`
`∫_0^∞ x^n w_ε(x) dx = √π e^((n+1)²/4)`. -/
@[book "prop:opol-stieltjes"]
theorem opol_stieltjes {ε : ℝ} (h₁ : -1 ≤ ε) (h₂ : ε ≤ 1) :
    (∀ x : ℝ, 0 < x → 0 ≤ stieltjesWeight ε x) ∧
      ∀ n : ℕ, IntegrableOn (fun x : ℝ => x ^ n * stieltjesWeight ε x) (Ioi 0) ∧
        ∫ x in Ioi (0 : ℝ), x ^ n * stieltjesWeight ε x =
          √π * Real.exp (((n : ℝ) + 1) ^ 2 / 4) := by
  refine ⟨fun x hx => ?_, fun n => ?_⟩
  · refine mul_nonneg (Real.rpow_nonneg hx.le _) ?_
    have h1 := Real.abs_sin_le_one (2 * π * Real.log x)
    have h2 : |ε * Real.sin (2 * π * Real.log x)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_le.2 ⟨h₁, h₂⟩) h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    linarith [(abs_le.1 h2).1]
  · have key : ∫ x in Ioi (0 : ℝ), x ^ n * stieltjesWeight ε x =
        √π * Real.exp (((n : ℝ) + 1) ^ 2 / 4) := by
      have h1 := integral_image_eq_integral_abs_deriv_smul (s := univ) MeasurableSet.univ
        (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
        (fun x : ℝ => x ^ n * stieltjesWeight ε x)
      rw [image_univ, Real.range_exp, setIntegral_univ] at h1
      rw [h1]
      have h2 : (fun u : ℝ => |Real.exp u| • (Real.exp u ^ n * stieltjesWeight ε (Real.exp u))) =
          fun u : ℝ => Real.exp (((n : ℝ) + 1) ^ 2 / 4) *
            (fun v : ℝ => Real.exp (-1 * v ^ 2) *
              (1 + ε * Real.sin (2 * π * (v + ((n : ℝ) + 1) / 2)))) (u - ((n : ℝ) + 1) / 2) := by
        ext u
        have h3 : Real.exp u * (Real.exp u ^ n * Real.exp (u * -u)) =
            Real.exp (((n : ℝ) + 1) ^ 2 / 4) * Real.exp (-1 * (u - ((n : ℝ) + 1) / 2) ^ 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [Real.abs_exp, stieltjesWeight, Real.log_exp, ← Real.exp_mul, smul_eq_mul]
        simp only [sub_add_cancel]
        rw [← mul_assoc (Real.exp (((n : ℝ) + 1) ^ 2 / 4)), ← h3]
        ring
      rw [h2, integral_const_mul]
      refine (congrArg (Real.exp (((n : ℝ) + 1) ^ 2 / 4) * ·) (integral_sub_right_eq_self
        (μ := volume) (fun v : ℝ => Real.exp (-1 * v ^ 2) *
          (1 + ε * Real.sin (2 * π * (v + ((n : ℝ) + 1) / 2)))) (((n : ℝ) + 1) / 2))).trans ?_
      simp only [integral_stieltjes_shift]
      exact mul_comm _ _
    refine ⟨?_, key⟩
    refine Integrable.of_integral_ne_zero ?_
    rw [key]
    positivity

end Math3.N23
