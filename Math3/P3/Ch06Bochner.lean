/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Order
import Mathlib.Probability.Independence.Basic
import Math3.P3.Ch06CommonLaws
import Mathlib.Probability.HasLawExists

/-!
# P3 Chapter 6: Bochner's theorem

This module states and proves Bochner's theorem of Chapter 6 of the volume P3: a function on `ℝ` is
the characteristic function of a law if and only if it is continuous, has the value `1` at `0` and
is positive definite.

The proof of the second half has three steps. A sample of `n` points of a law and the positive
definite sum over the sample show that the mean of a positive definite function against a normal law
is not negative. So the product of the function with a normal density has a transform which is not
negative, and this transform is integrable: thus the product is a characteristic function. Lévy's
continuity theorem gives the function itself as the variance tends to `∞`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate ComplexOrder

/-- A function `g : ℝ → ℂ` is positive definite if `∑ⱼ ∑ₖ g(tⱼ - tₖ) zⱼ conj(zₖ) ≥ 0` for all `n`,
all real `t₁, …, tₙ` and all complex `z₁, …, zₙ`. -/
def chfPositiveDefinite (g : ℝ → ℂ) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ) (z : Fin n → ℂ), 0 ≤ ∑ j, ∑ k, g (t j - t k) * z j * conj (z k)

/-- A characteristic function is positive definite. -/
theorem chfLaw_positiveDefinite (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    chfPositiveDefinite (chfLaw μ) := by
  intro n t z
  have hint : ∀ j k, Integrable
      (fun x : ℝ => Complex.exp (Complex.I * ((t j - t k : ℝ) : ℂ) * x) * (z j * conj (z k))) μ :=
    fun j k => (chf_integrable (P := μ) (X := id) measurable_id (t j - t k)).mul_const _
  have h1 : ∑ j, ∑ k, chfLaw μ (t j - t k) * z j * conj (z k) =
      ∫ x : ℝ, ∑ j, ∑ k,
        Complex.exp (Complex.I * ((t j - t k : ℝ) : ℂ) * x) * (z j * conj (z k)) ∂μ := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hint j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const, mul_assoc, chfLaw]
  have h2 : ∀ x : ℝ, ∑ j, ∑ k,
      Complex.exp (Complex.I * ((t j - t k : ℝ) : ℂ) * x) * (z j * conj (z k)) =
        ((Complex.normSq (∑ j, z j * Complex.exp (Complex.I * t j * x)) : ℝ) : ℂ) := fun x => by
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have h3 : Complex.exp (Complex.I * ((t j - t k : ℝ) : ℂ) * x) =
        Complex.exp (Complex.I * t j * x) * conj (Complex.exp (Complex.I * t k * x)) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    rw [h3, map_mul]
    ring
  rw [h1]
  simp only [h2]
  rw [integral_complex_ofReal]
  exact Complex.zero_le_real.2 (integral_nonneg fun x => Complex.normSq_nonneg _)

section PositiveDefinite

variable {g : ℝ → ℂ}

/-- The sum of a positive definite function over the two points `u` and `0`. -/
theorem chf_pd_two (hg : chfPositiveDefinite g) (h0 : g 0 = 1) (u : ℝ) (z w : ℂ) :
    0 ≤ z * conj z + w * conj w + g u * z * conj w + g (-u) * w * conj z := by
  have h := hg 2 ![u, 0] ![z, w]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h
  change 0 ≤ g (u - u) * z * conj z + g (u - 0) * z * conj w +
    (g (0 - u) * w * conj z + g (0 - 0) * w * conj w) at h
  simp only [sub_self, sub_zero, zero_sub, h0] at h
  refine h.trans_eq ?_
  ring

/-- A positive definite function `g` with `g(0) = 1` has `g(-u) = conj g(u)`. -/
theorem chf_pd_neg (hg : chfPositiveDefinite g) (h0 : g 0 = 1) (u : ℝ) :
    g (-u) = conj (g u) := by
  have h1 := (Complex.nonneg_iff.1 (chf_pd_two hg h0 u 1 1)).2
  have h2 := (Complex.nonneg_iff.1 (chf_pd_two hg h0 u 1 Complex.I)).2
  simp only [map_one, mul_one, Complex.conj_I, Complex.add_im, Complex.one_im, Complex.mul_im,
    Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, neg_zero,
    mul_neg] at h1 h2
  refine Complex.ext ?_ ?_
  · rw [Complex.conj_re]
    linarith
  · rw [Complex.conj_im]
    linarith

/-- A positive definite function `g` with `g(0) = 1` is at most `1` in modulus. -/
theorem chf_pd_norm_le (hg : chfPositiveDefinite g) (h0 : g 0 = 1) (u : ℝ) : ‖g u‖ ≤ 1 := by
  have hc : g u * conj (g u) = (‖g u‖ : ℂ) ^ 2 := Complex.mul_conj' (g u)
  have h1 := chf_pd_two hg h0 u (‖g u‖ : ℂ) (-g u)
  have h2 : (‖g u‖ : ℂ) * conj (‖g u‖ : ℂ) + -g u * conj (-g u) +
      g u * (‖g u‖ : ℂ) * conj (-g u) + g (-u) * -g u * conj (‖g u‖ : ℂ) =
        ((2 * ‖g u‖ ^ 2 * (1 - ‖g u‖) : ℝ) : ℂ) := by
    rw [chf_pd_neg hg h0, Complex.conj_ofReal, map_neg]
    push_cast
    linear_combination (1 - 2 * (‖g u‖ : ℂ)) * hc
  rw [h2, Complex.zero_le_real] at h1
  by_contra h
  rw [not_le] at h
  have h3 : 0 < ‖g u‖ := by linarith
  have h4 : 2 * ‖g u‖ ^ 2 * (1 - ‖g u‖) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

/-- The product of a positive definite function with `e^{-iux}` is positive definite. -/
theorem chf_pd_twist (hg : chfPositiveDefinite g) (x : ℝ) :
    chfPositiveDefinite fun u => Complex.exp (-(Complex.I * u * x)) * g u := by
  intro n t z
  refine (hg n t fun j => Complex.exp (-(Complex.I * t j * x)) * z j).trans_eq ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have h3 : Complex.exp (-(Complex.I * ((t j - t k : ℝ) : ℂ) * x)) =
      Complex.exp (-(Complex.I * t j * x)) * conj (Complex.exp (-(Complex.I * t k * x))) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  change _ = Complex.exp (-(Complex.I * ((t j - t k : ℝ) : ℂ) * x)) * g (t j - t k) * z j *
    conj (z k)
  rw [h3, map_mul]
  ring

/-- The mean of `g(X_j - X_k)` for independent `X_j` with the same law. -/
theorem chf_pd_pair (hc : Continuous g) (h0 : g 0 = 1)
    {ν : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Y : Fin n → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (hi : iIndepFun Y P)
    (hmap : ∀ j, P.map (Y j) = ν) {J : ℂ} (hJ : ∫ p : ℝ × ℝ, g (p.1 - p.2) ∂ν.prod ν = J)
    (j k : Fin n) : ∫ ω, g (Y j ω - Y k ω) ∂P = J + if j = k then 1 - J else 0 := by
  by_cases hjk : j = k
  · subst hjk
    have h1 : ∀ ω, g (Y j ω - Y j ω) = 1 := fun ω => by rw [sub_self, h0]
    simp only [h1, ite_true]
    rw [integral_const, probReal_univ, one_smul]
    ring
  · have h1 := (indepFun_iff_map_prod_eq_prod_map_map (hY j).aemeasurable
      (hY k).aemeasurable).1 (hi.indepFun hjk)
    rw [hmap, hmap] at h1
    have hc2 : Continuous fun p : ℝ × ℝ => g (p.1 - p.2) := hc.comp (by fun_prop)
    have h2 := integral_map (μ := P) ((hY j).prodMk (hY k)).aemeasurable
      (f := fun p : ℝ × ℝ => g (p.1 - p.2)) hc2.aestronglyMeasurable
    rw [h1, hJ] at h2
    rw [ite_eq_right hjk, add_zero]
    exact h2.symm

theorem chf_pd_pair_integrable (hc : Continuous g) (hb : ∀ u, ‖g u‖ ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Y : Fin n → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (j k : Fin n) :
    Integrable (fun ω => g (Y j ω - Y k ω)) P :=
  Integrable.of_bound (hc.measurable.comp ((hY j).sub (hY k))).aestronglyMeasurable 1
    (ae_of_all _ fun _ => hb _)

theorem chf_pd_pair_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {f : Fin n → Fin n → Ω → ℂ} {J : ℂ} (hint : ∀ j k, Integrable (f j k) P)
    (hf : ∀ j k, ∫ ω, f j k ω ∂P = J + if j = k then 1 - J else 0) :
    ∫ ω, ∑ j, ∑ k, f j k ω ∂P = n * (n * J + (1 - J)) := by
  have h1 : ∀ j, ∫ ω, ∑ k, f j k ω ∂P = n * J + (1 - J) := fun j => by
    rw [integral_finsetSum _ fun k _ => hint j k, Finset.sum_congr rfl fun k _ => hf j k,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq]
    simp
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k,
    Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem chf_pd_sum_re_nonneg (hg : chfPositiveDefinite g) {n : ℕ} (y : Fin n → ℝ) :
    0 ≤ (∑ j, ∑ k, g (y j - y k)).re := by
  have h1 := (Complex.nonneg_iff.1 (hg n y fun _ => 1)).1
  have h2 : ∑ j, ∑ k, g (y j - y k) * 1 * conj (1 : ℂ) = ∑ j, ∑ k, g (y j - y k) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [map_one, mul_one, mul_one]
  rw [← h2]
  exact h1

/-- The double sum of the means of `g(X_j - X_k)` for independent `X_j` with the same law is not
negative. -/
theorem chf_pd_iid (hc : Continuous g) (hg : chfPositiveDefinite g) (h0 : g 0 = 1)
    {ν : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Y : Fin n → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (hi : iIndepFun Y P)
    (hmap : ∀ j, P.map (Y j) = ν) {J : ℂ} (hJ : ∫ p : ℝ × ℝ, g (p.1 - p.2) ∂ν.prod ν = J) :
    0 ≤ (n : ℝ) * (n * J.re + (1 - J.re)) := by
  have hint := chf_pd_pair_integrable (P := P) hc (chf_pd_norm_le hg h0) hY
  have hsum := chf_pd_pair_sum (f := fun j k ω => g (Y j ω - Y k ω)) hint
    (chf_pd_pair hc h0 hY hi hmap hJ)
  have hS : Integrable (fun ω => ∑ j, ∑ k, g (Y j ω - Y k ω)) P :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k
  have hnn : 0 ≤ ∫ ω, (∑ j, ∑ k, g (Y j ω - Y k ω)).re ∂P :=
    integral_nonneg fun ω => chf_pd_sum_re_nonneg hg fun j => Y j ω
  have hre : ∫ ω, (∑ j, ∑ k, g (Y j ω - Y k ω)).re ∂P =
      (∫ ω, ∑ j, ∑ k, g (Y j ω - Y k ω) ∂P).re := integral_re hS
  rw [hre, hsum] at hnn
  have h2 : ((n : ℂ) * (n * J + (1 - J))).re = n * (n * J.re + (1 - J.re)) := by
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul,
      Complex.sub_re, Complex.one_re]
  rwa [h2] at hnn

/-- The mean of `g(X - Y)` for independent `X` and `Y` with the same law is not negative, if `g` is
positive definite. -/
theorem chf_pd_integral_nonneg (hc : Continuous g) (hg : chfPositiveDefinite g) (h0 : g 0 = 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    0 ≤ (∫ p : ℝ × ℝ, g (p.1 - p.2) ∂ν.prod ν).re := by
  generalize hJ : ∫ p : ℝ × ℝ, g (p.1 - p.2) ∂ν.prod ν = J
  have key : ∀ n : ℕ, 0 ≤ (n : ℝ) * (n * J.re + (1 - J.re)) := by
    intro n
    obtain ⟨Ω, _, P, Y, hY, hlaw, hi, hP⟩ := exists_iid (Fin n) ν
    exact chf_pd_iid hc hg h0 hY hi (fun j => (hlaw j).map_eq) hJ
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 - J.re) / -J.re)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (by linarith) (by linarith)) hn
  rw [div_lt_iff₀ (by linarith)] at hn
  have h1 : (n : ℝ) * (n * J.re + (1 - J.re)) < 0 :=
    mul_neg_of_pos_of_neg hn0 (by linarith)
  exact absurd (key n) (not_le.2 h1)

/-- The difference of two independent normal variables with the variance `v / 2` is normal with the
variance `v`. -/
theorem chf_gaussian_sub (v : ℝ≥0) :
    ((gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2))).map (fun p => p.1 - p.2) =
      gaussianReal 0 v := by
  have hm : Measurable fun p : ℝ × ℝ => p.1 - p.2 := measurable_fst.sub measurable_snd
  have hν : IsProbabilityMeasure
      (((gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2))).map fun p => p.1 - p.2) :=
    inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [← chfLaw_eq_charFun, chfLaw, integral_map hm.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  have h1 : ∀ p : ℝ × ℝ, Complex.exp (Complex.I * t * ((p.1 - p.2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * t * p.1) * Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * p.2) :=
    fun p => by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  simp only [h1]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp (Complex.I * t * x))
    (fun x : ℝ => Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * x))]
  change chfLaw (gaussianReal 0 (v / 2)) t * chfLaw (gaussianReal 0 (v / 2)) (-t) = _
  rw [chfLaw_eq_charFun, charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The mean of a positive definite function against a normal law is not negative. -/
theorem chf_pd_gaussian_nonneg (hc : Continuous g) (hg : chfPositiveDefinite g) (h0 : g 0 = 1)
    (v : ℝ≥0) : 0 ≤ (∫ u, g u ∂gaussianReal 0 v).re := by
  have h := chf_pd_integral_nonneg hc hg h0 (gaussianReal 0 (v / 2))
  have hm : Measurable fun p : ℝ × ℝ => p.1 - p.2 := measurable_fst.sub measurable_snd
  rwa [← chf_gaussian_sub v, integral_map hm.aemeasurable hc.aestronglyMeasurable]

end PositiveDefinite

/-- The mean of a transform against the normal law with the variance `w`. -/
theorem chf_transform_gaussian_le {f : ℝ → ℂ} (hf : Integrable f) (hfb : ∀ u, ‖f u‖ ≤ 1) {w : ℝ≥0}
    (hw : 0 < (w : ℝ)) :
    ‖∫ x, chfTransform f x ∂gaussianReal 0 w‖ ≤ √(Real.pi / (w / 2)) := by
  have hint : Integrable (fun p : ℝ × ℝ => Complex.exp (-(Complex.I * p.2 * p.1)) * f p.2)
      ((gaussianReal 0 w).prod volume) :=
    (hf.comp_snd (gaussianReal 0 w)).bdd_mul (c := 1)
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun p => (chf_norm_exp_neg p.2 p.1).le)
  have h1 : ∫ x, chfTransform f x ∂gaussianReal 0 w =
      ∫ t : ℝ, chfLaw (gaussianReal 0 w) (-t) * f t := by
    refine (integral_integral_swap
      (f := fun x t : ℝ => Complex.exp (-(Complex.I * t * x)) * f t) hint).trans ?_
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [integral_mul_const]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => congrArg Complex.exp ?_)
    push_cast
    ring
  have h2 : ∀ t : ℝ, chfLaw (gaussianReal 0 w) (-t) =
      ((Real.exp (-((w : ℝ) / 2) * t ^ 2) : ℝ) : ℂ) := fun t => by
    rw [chfLaw_eq_charFun, charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hw2 : 0 < (w : ℝ) / 2 := by positivity
  rw [h1, ← integral_gaussian]
  refine norm_integral_le_of_norm_le (integrable_exp_neg_mul_sq hw2) (ae_of_all _ fun t => ?_)
  rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hfb t)

/-- If the transform `F` of an integrable function `f` with `|f| ≤ 1` is real and not negative, then
`F` is integrable. -/
theorem chf_transform_integrable_of_nonneg {f : ℝ → ℂ} (hf : Integrable f) (hfb : ∀ u, ‖f u‖ ≤ 1)
    {F : ℝ → ℝ} (hF : ∀ x, (F x : ℂ) = chfTransform f x) (hF0 : ∀ x, 0 ≤ F x) : Integrable F := by
  have hpi := Real.pi_pos
  have hFc : Continuous F := by
    have h : F = fun x => (chfTransform f x).re := funext fun x => by rw [← hF, Complex.ofReal_re]
    rw [h]
    exact Complex.continuous_re.comp (chfTransform_continuous hf)
  have hFb : ∀ x, ‖F x‖ ≤ ∫ t, ‖f t‖ := fun x => by
    rw [← Complex.norm_real, hF]
    exact chfTransform_norm_le f x
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine integrable_of_intervalIntegral_norm_bounded (2 * Real.pi * Real.exp (1 / 2))
    (a := fun n : ℕ => -((n : ℝ) + 1)) (b := fun n : ℕ => (n : ℝ) + 1) (l := atTop)
    (fun n => hFc.integrableOn_Ioc) (tendsto_neg_atTop_atBot.comp ht) ht
    (Eventually.of_forall fun n => ?_)
  simp only [Real.norm_of_nonneg (hF0 _)]
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let w : ℝ≥0 := ((n : ℝ≥0) + 1) ^ 2
  have hwe : (w : ℝ) = ((n : ℝ) + 1) ^ 2 := by simp [w]
  have hw : 0 < (w : ℝ) := by rw [hwe]; positivity
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; exact lt_irrefl _ hw
  have h1 : ∫ x, F x ∂gaussianReal 0 w ≤ √(Real.pi / (w / 2)) := by
    have h2 := chf_transform_gaussian_le hf hfb hw
    simp only [← hF] at h2
    rw [integral_complex_ofReal, Complex.norm_real] at h2
    exact (le_abs_self _).trans h2
  let c : ℝ := (√(2 * Real.pi * w))⁻¹ * Real.exp (-(1 / 2))
  have hs : 0 < √(2 * Real.pi * w) := Real.sqrt_pos.2 (by positivity)
  have hc : 0 < c := mul_pos (inv_pos.2 hs) (Real.exp_pos _)
  have h2 : c * ∫ x in Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1), F x ≤ ∫ x, F x ∂gaussianReal 0 w := by
    have hi : Integrable (fun x => gaussianPDFReal 0 w x • F x) := by
      have h3 := (integrable_gaussianPDFReal 0 w).bdd_mul (f := F) hFc.aestronglyMeasurable
        (ae_of_all _ hFb)
      exact h3.congr (ae_of_all _ fun x => mul_comm _ _)
    rw [integral_gaussianReal_eq_integral_smul hw0, ← integral_const_mul]
    have hnn : ∀ x, 0 ≤ gaussianPDFReal 0 w x • F x := fun x =>
      mul_nonneg (gaussianPDFReal_nonneg 0 w x) (hF0 x)
    refine le_trans (setIntegral_mono_on (hFc.integrableOn_Ioc.const_mul c) hi.integrableOn
      measurableSet_Ioc fun x hx => ?_) (setIntegral_le_integral hi (ae_of_all _ hnn))
    rw [smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hF0 x)
    rw [gaussianPDFReal_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_nonneg.2 hs.le)
    have h3 : x ^ 2 ≤ w := by
      rw [hwe]
      exact sq_le_sq' hx.1.le hx.2
    rw [sub_zero, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h3 : √(2 * Real.pi * w) * √(Real.pi / (w / 2)) = 2 * Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    have h4 : 2 * Real.pi * w * (Real.pi / (w / 2)) = (2 * Real.pi) ^ 2 := by
      have := hw.ne'
      field_simp
    rw [h4, Real.sqrt_sq (by positivity)]
  have h4 : c * (2 * Real.pi * Real.exp (1 / 2)) = √(Real.pi / (w / 2)) := by
    have h5 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc c * (2 * Real.pi * Real.exp (1 / 2))
        = (√(2 * Real.pi * w))⁻¹ * (2 * Real.pi) * (Real.exp (-(1 / 2)) * Real.exp (1 / 2)) := by
          simp only [c]
          ring
      _ = √(Real.pi / (w / 2)) := by
          rw [h5, mul_one, inv_mul_eq_iff_eq_mul₀ hs.ne', h3]
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine le_of_mul_le_mul_left ?_ hc
  rw [h4]
  exact h2.trans h1

/-- The product of a continuous positive definite function `g`, `g(0) = 1`, with `e^{-u²/(2v)}` is a
characteristic function. -/
theorem chf_bochner_gaussian {g : ℝ → ℂ} (hc : Continuous g) (hg : chfPositiveDefinite g)
    (h0 : g 0 = 1) {v : ℝ≥0} (hv : 0 < (v : ℝ)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      chfLaw μ = fun u => g u * ((Real.exp (-u ^ 2 / (2 * v)) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have hv0 : v ≠ 0 := fun h => by rw [h] at hv; exact lt_irrefl _ hv
  have hb := chf_pd_norm_le hg h0
  let f : ℝ → ℂ := fun u => g u * ((Real.exp (-u ^ 2 / (2 * v)) : ℝ) : ℂ)
  have hfc : Continuous f := hc.mul (Complex.continuous_ofReal.comp (by fun_prop))
  have hfe : ∀ u, ‖f u‖ ≤ Real.exp (-u ^ 2 / (2 * v)) := fun u => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hb u)
  have hfb : ∀ u, ‖f u‖ ≤ 1 := fun u => by
    refine (hfe u).trans (Real.exp_le_one_iff.2 ?_)
    rw [neg_div, neg_nonpos]
    positivity
  have hf : Integrable f := by
    refine Integrable.mono' (integrable_exp_neg_mul_sq (inv_pos.2 (mul_pos two_pos hv)))
      hfc.aestronglyMeasurable (ae_of_all _ fun u => (hfe u).trans_eq ?_)
    congr 1
    ring
  have hneg : ∀ u, f (-u) = conj (f u) := fun u => by
    simp only [f, map_mul, Complex.conj_ofReal, neg_sq, chf_pd_neg hg h0]
  let F : ℝ → ℝ := fun x => (chfTransform f x).re
  have hF : ∀ x, (F x : ℂ) = chfTransform f x := chfTransform_real hneg
  have hF0 : ∀ x, 0 ≤ F x := by
    intro x
    have h1 := chf_pd_gaussian_nonneg
      (g := fun u => Complex.exp (-(Complex.I * u * x)) * g u)
      ((Continuous.cexp (by fun_prop)).mul hc) (chf_pd_twist hg x) (by simp [h0]) v
    have hs : 0 < √(2 * Real.pi * v) := Real.sqrt_pos.2 (by positivity)
    have h2 : chfTransform f x = (√(2 * Real.pi * v) : ℂ) *
        ∫ u, Complex.exp (-(Complex.I * u * x)) * g u ∂gaussianReal 0 v := by
      rw [integral_gaussianReal_eq_integral_smul hv0, ← integral_const_mul, chfTransform]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      have hsc : (√(2 * Real.pi * v) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      simp only [f, gaussianPDFReal_def, sub_zero, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_inv]
      field_simp
    simp only [F]
    rw [h2, Complex.re_ofReal_mul]
    exact mul_nonneg hs.le h1
  have hFi := chf_transform_integrable_of_nonneg hf hfb hF hF0
  have hFc : Continuous F := Complex.continuous_re.comp (chfTransform_continuous hf)
  obtain ⟨h1, h2⟩ := chf_density_inversion (r := fun x => (2 * Real.pi)⁻¹ * F x) hfc hf
    (by simp [f, h0]) (continuous_const.mul hFc).measurable (hFi.const_mul _)
    (fun x => mul_nonneg (by positivity) (hF0 x)) (ae_of_all _ fun x => by
      have hpc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      rw [← hF]
      push_cast
      field_simp)
  exact ⟨_, h1, h2⟩

/-- **Proposition (Bochner's theorem).** A function `g : ℝ → ℂ` is the characteristic function of a
law if and only if `g` is continuous, `g(0) = 1` and `g` is positive definite: for all `n`, all real
`t_1, …, t_n` and all complex `z_1, …, z_n`, the sum `∑ⱼ ∑ₖ g(tⱼ - tₖ) zⱼ conj(zₖ)` is real and at
least `0`.

In Lean: `0 ≤ z` for a complex number `z` says that `z` is real and `z ≥ 0`. -/
@[book "prop:chf-bochner"]
theorem chf_bochner (g : ℝ → ℂ) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ chfLaw μ = g) ↔
      Continuous g ∧ g 0 = 1 ∧ ∀ (n : ℕ) (t : Fin n → ℝ) (z : Fin n → ℂ),
        0 ≤ ∑ j, ∑ k, g (t j - t k) * z j * conj (z k) := by
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    refine ⟨chfLaw_continuous μ, ?_, chfLaw_positiveDefinite μ⟩
    exact (chf_basic (P := μ) (X := id) measurable_id).1.1
  · rintro ⟨hc, h0, hg⟩
    have hv : ∀ n : ℕ, 0 < (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ) := fun n => by positivity
    choose μs hμ he using fun n : ℕ => chf_bochner_gaussian hc hg h0 (hv n)
    have hlim : ∀ t, Tendsto (fun n => chfLaw (μs n) t) atTop (𝓝 (g t)) := by
      intro t
      have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun n : ℕ => Real.exp (-t ^ 2 / (2 * ((n : ℝ) + 1)))) atTop
          (𝓝 (Real.exp 0)) :=
        (Real.continuous_exp.tendsto 0).comp
          (tendsto_const_nhds.div_atTop (ht.const_mul_atTop two_pos))
      rw [Real.exp_zero] at h1
      have h2 := ((Complex.continuous_ofReal.tendsto 1).comp h1).const_mul (g t)
      rw [Complex.ofReal_one, mul_one] at h2
      refine h2.congr fun n => ?_
      rw [he n, Function.comp_apply]
      push_cast
      rfl
    obtain ⟨μ, h1, h2, -⟩ := (chf_levy_continuity μs).2 g hlim hc.continuousAt
    exact ⟨μ, h1, h2⟩

end Math3.P3
