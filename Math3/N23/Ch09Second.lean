/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Math3.N23.Ch09Bessel
import Math3.Core

/-!
# N23 Chapter 9: Bessel functions of the second kind

The function `Y_ν` as a quotient, and as a limit for an integer order, with the theorem on the
second solution: `Y_ν(z)` is entire in `ν` and holomorphic in `z`, it solves Bessel's equation, its
Wronskian with `J_ν` is `2/(πz)`, and `Y_0` has the series with the harmonic numbers. The file also
has the definitions of the Hankel functions, of the modified functions and of the spherical Bessel
functions.

A quotient of an entire function of `ν` by `sin νπ` occurs for `Y_ν` and for `K_ν`, and
`differentiable_div_sin` treats both. For an integer order the derivative in `z` comes from a
locally uniform limit in the order, by the maximum principle and the lemma of Schwarz.
-/

namespace Math3.N23

open Complex Filter Metric Set Topology
open scoped Nat Real

/-! ### The dependence on the order -/

/-- The numbers `1/Γ(u + n)` have one bound for `u` in a disc of radius 1 and all `n`. -/
theorem exists_norm_inv_Gamma_le (u₀ : ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ closedBall u₀ 1, ∀ n : ℕ, ‖(Gamma (u + n))⁻¹‖ ≤ B := by
  have h1 : ∀ n : ℕ, ∃ C : ℝ, ∀ u ∈ closedBall u₀ 1, ‖(Gamma (u + n))⁻¹‖ ≤ C := fun n =>
    (isCompact_closedBall u₀ 1).exists_bound_of_continuousOn
      (differentiable_one_div_Gamma.continuous.comp
        (continuous_id.add continuous_const)).continuousOn
  choose C hC using h1
  have hC0 : ∀ n, 0 ≤ C n := fun n =>
    (norm_nonneg _).trans (hC n u₀ (mem_closedBall_self zero_le_one))
  obtain ⟨N, hN⟩ := exists_nat_ge (‖u₀‖ + 2)
  refine ⟨∑ i ∈ Finset.range (N + 1), C i, Finset.sum_nonneg fun i _ => hC0 i, fun u hu n => ?_⟩
  have hsmall : ∀ m ≤ N, ‖(Gamma (u + m))⁻¹‖ ≤ ∑ i ∈ Finset.range (N + 1), C i := fun m hm =>
    (hC m u hu).trans (Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_range.2 (by lia)))
  rcases le_total n N with hn | hn
  · exact hsmall n hn
  · induction n, hn using Nat.le_induction with
    | base => exact hsmall N le_rfl
    | succ m hm ih =>
      have hmN : (N : ℝ) ≤ m := Nat.cast_le.2 hm
      have hu1 : ‖u‖ ≤ ‖u₀‖ + 1 := by
        have h2 := norm_add_le u₀ (u - u₀)
        have h3 := mem_closedBall_iff_norm.1 hu
        rw [add_sub_cancel] at h2
        linarith
      have h4 : 1 ≤ ‖u + m‖ := by
        have h5 := norm_sub_norm_le (m : ℂ) (-u)
        rw [norm_neg, sub_neg_eq_add, add_comm (m : ℂ), Complex.norm_natCast] at h5
        linarith
      have h6 : u + m ≠ 0 := norm_pos_iff.1 (by linarith)
      rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ h6, mul_inv, norm_mul, norm_inv]
      calc ‖u + m‖⁻¹ * ‖(Gamma (u + m))⁻¹‖ ≤ 1 * ‖(Gamma (u + m))⁻¹‖ := by
            gcongr
            exact inv_le_one_of_one_le₀ h4
        _ ≤ _ := by rw [one_mul]; exact ih

private theorem hgSeries_eq (u w : ℂ) :
    regularizedHGFun 0 {u} w = ∑' n : ℕ, w ^ n * ((n ! : ℂ)⁻¹ * (Gamma (u + n))⁻¹) := by
  rw [regularizedHGFun, FormalMultilinearSeries.sum]
  refine tsum_congr fun n => ?_
  simp [regularizedHGFunCoeff, mul_comm]

private theorem norm_hgTerm_le {B R : ℝ} {u₀ u w : ℂ}
    (hB : ∀ u ∈ closedBall u₀ 1, ∀ n : ℕ, ‖(Gamma (u + n))⁻¹‖ ≤ B) (hu : u ∈ closedBall u₀ 1)
    (hw : ‖w‖ ≤ R) (n : ℕ) :
    ‖w ^ n * ((n ! : ℂ)⁻¹ * (Gamma (u + n))⁻¹)‖ ≤ R ^ n / n ! * B := by
  have hR : 0 ≤ R := (norm_nonneg w).trans hw
  rw [norm_mul, norm_mul, norm_pow, norm_inv (n ! : ℂ), Complex.norm_natCast, div_eq_mul_inv,
    mul_assoc]
  have h1 := hB u hu n
  gcongr

private theorem summable_hgBound (R B : ℝ) : Summable fun n : ℕ => R ^ n / n ! * B :=
  (Real.summable_pow_div_factorial R).mul_right B

private theorem differentiable_hgTerm (w : ℂ) (n : ℕ) :
    Differentiable ℂ fun u : ℂ => w ^ n * ((n ! : ℂ)⁻¹ * (Gamma (u + n))⁻¹) :=
  ((differentiable_one_div_Gamma.comp (differentiable_id.add_const (n : ℂ))).const_mul
    _).const_mul _

private theorem differentiable_hgSeries (w : ℂ) :
    Differentiable ℂ fun u : ℂ => regularizedHGFun 0 {u} w := by
  intro u₀
  obtain ⟨B, -, hB⟩ := exists_norm_inv_Gamma_le u₀
  have h1 := differentiableOn_tsum_of_summable_norm (summable_hgBound ‖w‖ B)
    (fun n => (differentiable_hgTerm w n).differentiableOn) (isOpen_ball (x := u₀) (ε := 1))
    (fun n u hu => norm_hgTerm_le hB (ball_subset_closedBall hu) le_rfl n)
  refine (h1.congr fun u _ => hgSeries_eq u w).differentiableAt (ball_mem_nhds u₀ one_pos)

private theorem continuous_hgSeries :
    Continuous fun p : ℂ × ℂ => regularizedHGFun 0 {p.1} p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, w₀⟩
  obtain ⟨B, -, hB⟩ := exists_norm_inv_Gamma_le u₀
  have h1 : ContinuousOn
      (fun p : ℂ × ℂ => ∑' n : ℕ, p.2 ^ n * ((n ! : ℂ)⁻¹ * (Gamma (p.1 + n))⁻¹))
      (ball u₀ 1 ×ˢ ball w₀ 1) := by
    refine continuousOn_tsum (fun n => ?_) (summable_hgBound (‖w₀‖ + 1) B) fun n p hp => ?_
    · have h2 : Continuous fun p : ℂ × ℂ => (Gamma (p.1 + n))⁻¹ :=
        differentiable_one_div_Gamma.continuous.comp (continuous_fst.add continuous_const)
      exact ((continuous_snd.pow n).mul (continuous_const.mul h2)).continuousOn
    · refine norm_hgTerm_le hB (ball_subset_closedBall hp.1) ?_ n
      have h3 := norm_add_le w₀ (p.2 - w₀)
      have h4 := mem_ball_iff_norm.1 hp.2
      rw [add_sub_cancel] at h3
      linarith
  refine (h1.congr fun p _ => hgSeries_eq p.1 p.2).continuousAt ?_
  exact prod_mem_nhds (ball_mem_nhds u₀ one_pos) (ball_mem_nhds w₀ one_pos)

/-- For `z ≠ 0` the function `ν ↦ J_ν(z)` is entire. -/
theorem differentiable_besselJ_order {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => besselJ ν z := by
  have h1 : Differentiable ℂ fun ν : ℂ => (z / 2) ^ ν := fun ν =>
    differentiableAt_id.const_cpow (Or.inl (div_ne_zero hz two_ne_zero))
  have h2 : Differentiable ℂ fun ν : ℂ => regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2) :=
    (differentiable_hgSeries (-(z / 2) ^ 2)).comp (differentiable_id.add_const 1)
  exact h1.mul h2

private theorem half_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : z / 2 ∈ slitPlane := by
  simpa [slitPlane] using hz

/-- `J_ν(z)` is continuous in the pair `(ν, z)` for `z` in the slit plane. -/
theorem continuousOn_besselJ_prod :
    ContinuousOn (fun p : ℂ × ℂ => besselJ p.1 p.2) (univ ×ˢ slitPlane) := by
  intro p hp
  have h1 : ContinuousAt (fun p : ℂ × ℂ => (p.2 / 2) ^ p.1) p :=
    ContinuousAt.cpow (by fun_prop) continuousAt_fst (half_mem_slitPlane hp.2)
  have h2 : Continuous fun p : ℂ × ℂ => regularizedHGFun 0 {p.1 + 1} (-(p.2 / 2) ^ 2) :=
    continuous_hgSeries.comp (f := fun p : ℂ × ℂ => (p.1 + 1, -(p.2 / 2) ^ 2)) (by fun_prop)
  exact (h1.mul h2.continuousAt).continuousWithinAt

/-! ### Quotients by the sine -/

private theorem hasDerivAt_sin_mul_pi (ν : ℂ) :
    HasDerivAt (fun μ : ℂ => sin (μ * π)) (cos (ν * π) * π) ν := by
  have h1 : HasDerivAt (fun μ : ℂ => μ * π) (π : ℂ) ν := by
    simpa using (hasDerivAt_id ν).mul_const (π : ℂ)
  exact h1.csin

private theorem ccos_int_mul_pi (n : ℤ) : cos ((n : ℂ) * π) = (-1) ^ n := by
  rw [show (n : ℂ) * π = ((n * Real.pi : ℝ) : ℂ) by simp, ← Complex.ofReal_cos,
    Real.cos_int_mul_pi]
  simp

private theorem cos_int_mul_pi_mul_pi_ne_zero (n : ℤ) : cos ((n : ℂ) * π) * π ≠ 0 := by
  rw [ccos_int_mul_pi]
  exact mul_ne_zero (zpow_ne_zero _ (by simp)) (ofReal_ne_zero.2 Real.pi_ne_zero)

private theorem sin_mul_pi_ne_zero {ν : ℂ} (hν : ν ∉ range ((↑) : ℤ → ℂ)) :
    sin (ν * π) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  exact hν ⟨k, (mul_right_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) hk).symm⟩

private theorem eventually_notMem_int (n : ℤ) :
    ∀ᶠ μ in 𝓝[≠] (n : ℂ), μ ∉ range ((↑) : ℤ → ℂ) := by
  filter_upwards [(hasDerivAt_sin_mul_pi n).eventually_ne (c := 0)
    (cos_int_mul_pi_mul_pi_ne_zero n)] with μ hμ
  rintro ⟨k, rfl⟩
  exact hμ (Complex.sin_int_mul_pi k)

/-- If `N(n) = 0`, then `N(μ)/sin(μπ)` has the limit `N'(n)/(π cos nπ)` for `μ → n`. -/
theorem tendsto_div_sin {N : ℂ → ℂ} {d : ℂ} {n : ℤ} (hN : HasDerivAt N d n) (h0 : N n = 0) :
    Tendsto (fun μ => N μ / sin (μ * π)) (𝓝[≠] (n : ℂ)) (𝓝 (d / (cos (n * π) * π))) := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hN).div
    (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_sin_mul_pi n)) (cos_int_mul_pi_mul_pi_ne_zero n)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have h2 : (μ - n)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 hμ)
  simp only [Pi.div_apply, slope_def_module, h0, Complex.sin_int_mul_pi, sub_zero, smul_eq_mul]
  exact mul_div_mul_left _ _ h2

/-- Let `N` be entire with `N(n) = 0` for all integers `n`. If `Q = N/sin(νπ)` off the integers and
`Q(n)` is the limit of this quotient, then the limits exist and `Q` is entire. -/
theorem differentiable_div_sin {N Q : ℂ → ℂ} (hN : Differentiable ℂ N) (h0 : ∀ n : ℤ, N n = 0)
    (hQ : ∀ ν ∉ range ((↑) : ℤ → ℂ), Q ν = N ν / sin (ν * π))
    (hQn : ∀ n : ℤ, Q n = limUnder (𝓝[≠] (n : ℂ)) fun μ => N μ / sin (μ * π)) :
    (∀ n : ℤ, Tendsto (fun μ => N μ / sin (μ * π)) (𝓝[≠] (n : ℂ)) (𝓝 (Q n))) ∧
      Differentiable ℂ Q := by
  have h1 : ∀ n : ℤ, Tendsto (fun μ => N μ / sin (μ * π)) (𝓝[≠] (n : ℂ)) (𝓝 (Q n)) := by
    intro n
    have h2 := tendsto_div_sin (hN n).hasDerivAt (h0 n)
    rw [hQn n, h2.limUnder_eq]
    exact h2
  refine ⟨h1, fun ν => ?_⟩
  by_cases hν : ν ∈ range ((↑) : ℤ → ℂ)
  · obtain ⟨n, rfl⟩ := hν
    have hd : ∀ f : ℂ → ℂ, Differentiable ℂ f → DifferentiableAt ℂ (dslope f n) n := fun f hf =>
      ((Complex.differentiableOn_dslope (s := univ) univ_mem).2
        hf.differentiableOn).differentiableAt univ_mem
    have hs : Differentiable ℂ fun μ : ℂ => sin (μ * π) := fun μ =>
      (hasDerivAt_sin_mul_pi μ).differentiableAt
    have hs0 : dslope (fun μ : ℂ => sin (μ * π)) n n ≠ 0 := by
      rw [dslope_same, (hasDerivAt_sin_mul_pi n).deriv]
      exact cos_int_mul_pi_mul_pi_ne_zero n
    have hG := (hd N hN).div (hd _ hs) hs0
    set G : ℂ → ℂ := dslope N n / dslope (fun μ : ℂ => sin (μ * π)) n with hGdef
    have h3 : ∀ᶠ μ in 𝓝[≠] (n : ℂ), N μ / sin (μ * π) = G μ := by
      filter_upwards [self_mem_nhdsWithin] with μ hμ
      have h4 := sub_smul_dslope N (n : ℂ) μ
      have h5 := sub_smul_dslope (fun μ : ℂ => sin (μ * π)) (n : ℂ) μ
      simp only [h0, Complex.sin_int_mul_pi, sub_zero, smul_eq_mul] at h4 h5
      rw [← h4, ← h5, mul_div_mul_left _ _ (sub_ne_zero.2 hμ)]
      rfl
    have h6 : Q n = G n := tendsto_nhds_unique (h1 n)
      ((hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (h3.mono fun _ h => h.symm))
    refine hG.congr_of_eventuallyEq ?_
    have h7 := h3.and (eventually_notMem_int n)
    rw [eventually_nhdsWithin_iff] at h7
    filter_upwards [h7] with μ hμ
    by_cases hμn : μ = n
    · rw [hμn, h6]
    · rw [hQ μ (hμ hμn).2, (hμ hμn).1]
  · have h2 : DifferentiableAt ℂ (fun μ => N μ / sin (μ * π)) ν :=
      (hN ν).fun_div (hasDerivAt_sin_mul_pi ν).differentiableAt (sin_mul_pi_ne_zero hν)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Complex.isOpen_compl_range_intCast.mem_nhds hν] with μ hμ
    exact hQ μ hμ

/-! ### The functions of the second kind -/

open Classical in
/-- **Bessel function of the second kind.** If `ν` is no integer, then
`Y_ν(z) = (J_ν(z) cos νπ - J_{-ν}(z)) / sin νπ`. For an integer `n`, `Y_n(z)` is the limit of
`Y_ν(z)` for `ν → n`. -/
@[book "def:bsfn-second"]
noncomputable def besselY (ν z : ℂ) : ℂ :=
  if ν ∈ range ((↑) : ℤ → ℂ) then
    limUnder (𝓝[≠] ν) fun μ => (besselJ μ z * cos (μ * π) - besselJ (-μ) z) / sin (μ * π)
  else (besselJ ν z * cos (ν * π) - besselJ (-ν) z) / sin (ν * π)

theorem besselY_of_notMem {ν : ℂ} (hν : ν ∉ range ((↑) : ℤ → ℂ)) (z : ℂ) :
    besselY ν z = (besselJ ν z * cos (ν * π) - besselJ (-ν) z) / sin (ν * π) := ite_eq_right hν

theorem besselY_int (n : ℤ) (z : ℂ) :
    besselY n z = limUnder (𝓝[≠] (n : ℂ))
      fun μ => (besselJ μ z * cos (μ * π) - besselJ (-μ) z) / sin (μ * π) := ite_eq_left ⟨n, rfl⟩

private theorem hasDerivAt_cos_mul_pi (ν : ℂ) :
    HasDerivAt (fun μ : ℂ => cos (μ * π)) (-sin (ν * π) * π) ν := by
  have h1 : HasDerivAt (fun μ : ℂ => μ * π) (π : ℂ) ν := by
    simpa using (hasDerivAt_id ν).mul_const (π : ℂ)
  exact h1.ccos

private theorem numerator_int (n : ℤ) (z : ℂ) :
    besselJ n z * cos ((n : ℂ) * π) - besselJ (-(n : ℂ)) z = 0 := by
  rw [ccos_int_mul_pi, besselJ_neg_int, mul_comm, sub_self]

private theorem besselY_order {z : ℂ} (hz : z ≠ 0) :
    (∀ n : ℤ, Tendsto (fun μ => (besselJ μ z * cos (μ * π) - besselJ (-μ) z) / sin (μ * π))
      (𝓝[≠] (n : ℂ)) (𝓝 (besselY n z))) ∧ Differentiable ℂ fun ν => besselY ν z := by
  have hJ := differentiable_besselJ_order hz
  have hc : Differentiable ℂ fun μ : ℂ => cos (μ * π) := fun μ =>
    (hasDerivAt_cos_mul_pi μ).differentiableAt
  have hJn : Differentiable ℂ fun μ : ℂ => besselJ (-μ) z := hJ.comp differentiable_neg
  exact differentiable_div_sin (N := fun μ => besselJ μ z * cos (μ * π) - besselJ (-μ) z)
    (Q := fun ν => besselY ν z) ((hJ.mul hc).sub hJn) (fun n => numerator_int n z)
    (fun ν hν => besselY_of_notMem hν z) (fun n => besselY_int n z)

/-- The derivative of `J_ν` is also `J_{ν-1}(z) - (ν / z) J_ν(z)`. -/
theorem hasDerivAt_besselJ_sub_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselJ ν) (besselJ (ν - 1) z - ν / z * besselJ ν z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  refine (hasDerivAt_besselJ ν hz).congr_deriv ?_
  have h1 := two_mul_self_mul_besselJ ν z
  field_simp
  linear_combination h1

private theorem besselY_add_one {ν : ℂ} (hν : ν ∉ range ((↑) : ℤ → ℂ)) (z : ℂ) :
    besselY (ν + 1) z =
      (besselJ (ν + 1) z * cos (ν * π) + besselJ (-ν - 1) z) / sin (ν * π) := by
  have h1 : ν + 1 ∉ range ((↑) : ℤ → ℂ) := by
    rintro ⟨k, hk⟩
    exact hν ⟨k - 1, by push_cast; rw [hk]; ring⟩
  rw [besselY_of_notMem h1, add_mul, one_mul, Complex.cos_add_pi, Complex.sin_add_pi,
    show -(ν + 1) = -ν - 1 by ring, div_neg, ← neg_div]
  ring

private theorem besselY_sub_one {ν : ℂ} (hν : ν ∉ range ((↑) : ℤ → ℂ)) (z : ℂ) :
    besselY (ν - 1) z =
      (besselJ (ν - 1) z * cos (ν * π) + besselJ (-ν + 1) z) / sin (ν * π) := by
  have h1 : ν - 1 ∉ range ((↑) : ℤ → ℂ) := by
    rintro ⟨k, hk⟩
    exact hν ⟨k + 1, by push_cast; rw [hk]; ring⟩
  rw [besselY_of_notMem h1, sub_mul, one_mul, Complex.cos_sub_pi, Complex.sin_sub_pi,
    show -(ν - 1) = -ν + 1 by ring, div_neg, ← neg_div]
  ring

private theorem hasDerivAt_besselY_aux {ν z : ℂ} (hν : ν ∉ range ((↑) : ℤ → ℂ))
    (hz : z ∈ slitPlane) {a b : ℂ} (ha : HasDerivAt (besselJ ν) a z)
    (hb : HasDerivAt (besselJ (-ν)) b z) :
    HasDerivAt (besselY ν) ((a * cos (ν * π) - b) / sin (ν * π)) z := by
  have h1 := ((ha.mul_const (cos (ν * π))).sub hb).div_const (sin (ν * π))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_slitPlane.mem_nhds hz] with x _
  exact besselY_of_notMem hν x

private theorem hasDerivAt_besselY_notMem {ν z : ℂ} (hν : ν ∉ range ((↑) : ℤ → ℂ))
    (hz : z ∈ slitPlane) :
    HasDerivAt (besselY ν) (ν / z * besselY ν z - besselY (ν + 1) z) z := by
  refine (hasDerivAt_besselY_aux hν hz (hasDerivAt_besselJ ν hz)
    (hasDerivAt_besselJ_sub_one (-ν) hz)).congr_deriv ?_
  rw [besselY_add_one hν, besselY_of_notMem hν]
  ring

private theorem hasDerivAt_besselY_notMem' {ν z : ℂ} (hν : ν ∉ range ((↑) : ℤ → ℂ))
    (hz : z ∈ slitPlane) :
    HasDerivAt (besselY ν) (besselY (ν - 1) z - ν / z * besselY ν z) z := by
  refine (hasDerivAt_besselY_aux hν hz (hasDerivAt_besselJ_sub_one ν hz)
    (hasDerivAt_besselJ (-ν) hz)).congr_deriv ?_
  rw [besselY_sub_one hν, besselY_of_notMem hν]
  ring

/-! ### The limit in the order -/

/-- Let `G(ν, z)` be entire in `ν` for each `z ∈ U`, and continuous for `|ν - c| = 1/2` and
`z ∈ U`. Then `G(ν, ·) → G(c, ·)` locally uniformly on `U` for `ν → c`. -/
theorem tendstoLocallyUniformlyOn_of_sphere {G : ℂ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {c : ℂ}
    (h1 : ∀ z ∈ U, Differentiable ℂ fun ν => G ν z)
    (h2 : ContinuousOn (fun p : ℂ × ℂ => G p.1 p.2) (sphere c (1 / 2) ×ˢ U)) :
    TendstoLocallyUniformlyOn G (G c) (𝓝 c) U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  obtain ⟨M, hM⟩ := ((isCompact_sphere c (1 / 2)).prod hK).exists_bound_of_continuousOn
    (h2.mono (prod_mono Subset.rfl hKU))
  have h3 : ∀ z ∈ K, ∀ ν ∈ ball c (1 / 2), ‖G ν z‖ ≤ |M| := by
    intro z hz ν hν
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball (h1 z (hKU hz)).diffContOnCl
      (fun μ hμ => ?_) (subset_closure hν)
    rw [frontier_ball c (by norm_num)] at hμ
    exact (hM (μ, z) ⟨hμ, hz⟩).trans (le_abs_self M)
  have h4 : ∀ z ∈ K, ∀ ν ∈ ball c (1 / 2), dist (G ν z) (G c z) ≤ 4 * |M| * dist ν c := by
    intro z hz ν hν
    have h5 := dist_le_div_mul_dist_of_mapsTo_ball (f := fun ν => G ν z) (R₂ := 2 * |M|)
      (h1 z (hKU hz)).differentiableOn (fun μ hμ => ?_) hν
    · refine h5.trans_eq ?_
      ring
    · rw [mem_closedBall, dist_eq_norm]
      have h6 := norm_sub_le (G μ z) (G c z)
      have h7 := h3 z hz μ hμ
      have h8 := h3 z hz c (mem_ball_self (by norm_num))
      linarith
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hM0 : 0 < 4 * |M| + 1 := by positivity
  filter_upwards [ball_mem_nhds c (show (0 : ℝ) < 1 / 2 by norm_num),
    ball_mem_nhds c (div_pos hε hM0)] with ν hν hν' z hz
  rw [dist_comm]
  have h5 := h4 z hz ν hν
  have h6 := (lt_div_iff₀ hM0).1 (mem_ball.1 hν')
  have h7 : (0 : ℝ) ≤ dist ν c := dist_nonneg
  linarith

private theorem notMem_int_of_mem_sphere {n : ℤ} {μ : ℂ} (hμ : μ ∈ sphere (n : ℂ) (1 / 2)) :
    μ ∉ range ((↑) : ℤ → ℂ) := by
  rintro ⟨k, rfl⟩
  rw [mem_sphere_iff_norm, ← Int.cast_sub, Complex.norm_intCast] at hμ
  have h1 : |((k - n : ℤ) : ℝ)| * 2 = 1 := by rw [hμ]; norm_num
  have h2 : |k - n| * 2 = 1 := by exact_mod_cast h1
  lia

private theorem tendstoLocallyUniformlyOn_besselY (n : ℤ) :
    TendstoLocallyUniformlyOn besselY (besselY n) (𝓝[≠] (n : ℂ)) slitPlane := by
  have h1 : TendstoLocallyUniformlyOn besselY (besselY n) (𝓝 (n : ℂ)) slitPlane := by
    refine tendstoLocallyUniformlyOn_of_sphere isOpen_slitPlane
      (fun z hz => (besselY_order (slitPlane_ne_zero hz)).2) ?_
    have hJ : ContinuousOn (fun p : ℂ × ℂ => besselJ p.1 p.2)
        (sphere (n : ℂ) (1 / 2) ×ˢ slitPlane) :=
      continuousOn_besselJ_prod.mono (prod_mono (subset_univ _) Subset.rfl)
    have hJn : ContinuousOn (fun p : ℂ × ℂ => besselJ (-p.1) p.2)
        (sphere (n : ℂ) (1 / 2) ×ˢ slitPlane) :=
      ContinuousOn.comp (g := fun p : ℂ × ℂ => besselJ p.1 p.2)
        (f := fun p : ℂ × ℂ => (-p.1, p.2)) continuousOn_besselJ_prod (by fun_prop)
        fun p hp => ⟨mem_univ _, hp.2⟩
    have hc : ContinuousOn (fun p : ℂ × ℂ => cos (p.1 * π)) (sphere (n : ℂ) (1 / 2) ×ˢ slitPlane) :=
      by fun_prop
    have hs : ContinuousOn (fun p : ℂ × ℂ => sin (p.1 * π)) (sphere (n : ℂ) (1 / 2) ×ˢ slitPlane) :=
      by fun_prop
    refine (((hJ.mul hc).sub hJn).div hs fun p hp =>
      sin_mul_pi_ne_zero (notMem_int_of_mem_sphere hp.1)).congr fun p hp => ?_
    exact besselY_of_notMem (notMem_int_of_mem_sphere hp.1) p.2
  intro u hu x hx
  obtain ⟨t, ht, h⟩ := h1 u hu x hx
  exact ⟨t, ht, h.filter_mono nhdsWithin_le_nhds⟩

private theorem hasDerivAt_besselY_int (n : ℤ) {z : ℂ} (hz : z ∈ slitPlane) {D : ℂ → ℂ}
    (hD : ContinuousAt D n)
    (h : ∀ μ ∉ range ((↑) : ℤ → ℂ), HasDerivAt (besselY μ) (D μ) z) :
    HasDerivAt (besselY n) (D n) z := by
  have h1 := tendstoLocallyUniformlyOn_besselY n
  have h2 : ∀ᶠ μ in 𝓝[≠] (n : ℂ), DifferentiableOn ℂ (besselY μ) slitPlane := by
    filter_upwards [eventually_notMem_int n] with μ hμ x hx
    exact (hasDerivAt_besselY_notMem hμ hx).differentiableAt.differentiableWithinAt
  have h3 := h1.differentiableOn h2 isOpen_slitPlane
  have h4 := (h1.deriv h2 isOpen_slitPlane).tendsto_at hz
  have h5 : Tendsto (fun μ => (deriv ∘ besselY) μ z) (𝓝[≠] (n : ℂ)) (𝓝 (D n)) := by
    refine (hD.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [eventually_notMem_int n] with μ hμ
    exact (h μ hμ).deriv.symm
  rw [← tendsto_nhds_unique h4 h5]
  exact (h3.differentiableAt (isOpen_slitPlane.mem_nhds hz)).hasDerivAt

/-- The derivative of `Y_ν` on the slit plane is `(ν / z) Y_ν(z) - Y_{ν+1}(z)`. -/
theorem hasDerivAt_besselY (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselY ν) (ν / z * besselY ν z - besselY (ν + 1) z) z := by
  by_cases hν : ν ∈ range ((↑) : ℤ → ℂ)
  · obtain ⟨n, rfl⟩ := hν
    have hY := (besselY_order (slitPlane_ne_zero hz)).2
    have h1 : Differentiable ℂ fun μ : ℂ => besselY (μ + 1) z :=
      hY.comp (differentiable_id.add_const 1)
    exact hasDerivAt_besselY_int n hz (D := fun μ => μ / z * besselY μ z - besselY (μ + 1) z)
      (((differentiable_id.div_const z).mul hY).sub h1).continuous.continuousAt
      fun μ hμ => hasDerivAt_besselY_notMem hμ hz
  · exact hasDerivAt_besselY_notMem hν hz

/-- The derivative of `Y_ν` is also `Y_{ν-1}(z) - (ν / z) Y_ν(z)`. -/
theorem hasDerivAt_besselY_sub_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselY ν) (besselY (ν - 1) z - ν / z * besselY ν z) z := by
  by_cases hν : ν ∈ range ((↑) : ℤ → ℂ)
  · obtain ⟨n, rfl⟩ := hν
    have hY := (besselY_order (slitPlane_ne_zero hz)).2
    have h1 : Differentiable ℂ fun μ : ℂ => besselY (μ - 1) z :=
      hY.comp (differentiable_id.sub_const 1)
    exact hasDerivAt_besselY_int n hz (D := fun μ => besselY (μ - 1) z - μ / z * besselY μ z)
      (h1.sub ((differentiable_id.div_const z).mul hY)).continuous.continuousAt
      fun μ hμ => hasDerivAt_besselY_notMem' hμ hz
  · exact hasDerivAt_besselY_notMem' hν hz

private theorem besselY_equation (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (besselY ν)) z + z * deriv (besselY ν) z +
      (z ^ 2 - ν ^ 2) * besselY ν z = 0 := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have h1 : deriv (besselY ν) =ᶠ[𝓝 z] fun x => ν * x⁻¹ * besselY ν x - besselY (ν + 1) x := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with x hx
    rw [(hasDerivAt_besselY ν hx).deriv, div_eq_mul_inv]
  have h2 : HasDerivAt (fun x => ν * x⁻¹ * besselY ν x - besselY (ν + 1) x)
      (ν * -(z ^ 2)⁻¹ * besselY ν z +
        ν * z⁻¹ * (ν / z * besselY ν z - besselY (ν + 1) z) -
        (besselY (ν + 1 - 1) z - (ν + 1) / z * besselY (ν + 1) z)) z :=
    (((hasDerivAt_inv hz0).const_mul ν).mul (hasDerivAt_besselY ν hz)).sub
      (hasDerivAt_besselY_sub_one (ν + 1) hz)
  rw [h1.deriv_eq, h2.deriv, (hasDerivAt_besselY ν hz).deriv, add_sub_cancel_right]
  field_simp
  ring

private theorem besselJ_mul_besselY (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ (ν + 1) z * besselY ν z - besselJ ν z * besselY (ν + 1) z = 2 / (π * z) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hmain : ∀ μ ∉ range ((↑) : ℤ → ℂ),
      besselJ (μ + 1) z * besselY μ z - besselJ μ z * besselY (μ + 1) z = 2 / (π * z) := by
    intro μ hμ
    have hs := sin_mul_pi_ne_zero hμ
    have h1 := bsfn_wronskian μ hz
    rw [(hasDerivAt_besselJ μ hz).deriv, (hasDerivAt_besselJ_sub_one (-μ) hz).deriv] at h1
    have h2 : besselJ (μ + 1) z * besselY μ z - besselJ μ z * besselY (μ + 1) z =
        -(besselJ μ z * (besselJ (-μ - 1) z - -μ / z * besselJ (-μ) z) -
          (μ / z * besselJ μ z - besselJ (μ + 1) z) * besselJ (-μ) z) / sin (μ * π) := by
      rw [besselY_add_one hμ, besselY_of_notMem hμ]
      ring
    rw [h2, h1, neg_neg, div_right_comm, mul_div_assoc, div_self hs, mul_one]
  by_cases hν : ν ∈ range ((↑) : ℤ → ℂ)
  · obtain ⟨n, rfl⟩ := hν
    have hY := (besselY_order hz0).2
    have hJ := differentiable_besselJ_order hz0
    have hY1 : Differentiable ℂ fun μ : ℂ => besselY (μ + 1) z :=
      hY.comp (differentiable_id.add_const 1)
    have hJ1 : Differentiable ℂ fun μ : ℂ => besselJ (μ + 1) z :=
      hJ.comp (differentiable_id.add_const 1)
    have hc : Continuous fun μ : ℂ =>
        besselJ (μ + 1) z * besselY μ z - besselJ μ z * besselY (μ + 1) z :=
      ((hJ1.mul hY).sub (hJ.mul hY1)).continuous
    refine tendsto_nhds_unique (l := 𝓝[≠] (n : ℂ))
      (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_notMem_int n] with μ hμ
    exact (hmain μ hμ).symm
  · exact hmain ν hν

/-! ### The function of order zero -/

private theorem hasDerivAt_inv_Gamma_nat (m : ℕ) :
    HasDerivAt (fun u : ℂ => (Gamma (u + m))⁻¹)
      ((Real.eulerMascheroniConstant - (harmonic m : ℚ)) / (m ! : ℂ)) 1 := by
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have h1 : HasDerivAt Gamma ((m ! : ℂ) * (-Real.eulerMascheroniConstant + (harmonic m : ℚ)))
      (1 + (m : ℂ)) := by
    have h0 := Complex.hasDerivAt_Gamma_nat m
    rwa [add_comm (m : ℂ) 1] at h0
  have h2 : Gamma (1 + (m : ℂ)) = m ! := by rw [add_comm]; exact Complex.Gamma_nat_eq_factorial m
  have h3 := (h1.comp_add_const (1 : ℂ) (m : ℂ)).fun_inv (by rw [h2]; exact hm)
  refine h3.congr_deriv ?_
  rw [h2]
  field_simp
  ring

private theorem hasSum_deriv_hgSeries (w : ℂ) :
    HasSum (fun m : ℕ => w ^ m * ((m ! : ℂ)⁻¹ *
      ((Real.eulerMascheroniConstant - (harmonic m : ℚ)) / (m ! : ℂ))))
      (deriv (fun u : ℂ => regularizedHGFun 0 {u} w) 1) := by
  obtain ⟨B, -, hB⟩ := exists_norm_inv_Gamma_le 1
  have h1 := hasSum_deriv_of_summable_norm (summable_hgBound ‖w‖ B)
    (fun n => (differentiable_hgTerm w n).differentiableOn) (isOpen_ball (x := (1 : ℂ)) (ε := 1))
    (fun n u hu => norm_hgTerm_le hB (ball_subset_closedBall hu) le_rfl n)
    (mem_ball_self one_pos)
  have h2 : (fun u : ℂ => regularizedHGFun 0 {u} w) =
      fun u : ℂ => ∑' n : ℕ, w ^ n * ((n ! : ℂ)⁻¹ * (Gamma (u + n))⁻¹) :=
    funext fun u => hgSeries_eq u w
  rw [h2]
  refine h1.congr_fun fun m => ?_
  exact (((hasDerivAt_inv_Gamma_nat m).const_mul _).const_mul _).deriv.symm

private theorem hasSum_hgSeries_one (w : ℂ) :
    HasSum (fun m : ℕ => w ^ m * ((m ! : ℂ)⁻¹ * (m ! : ℂ)⁻¹)) (regularizedHGFun 0 {1} w) := by
  obtain ⟨B, -, hB⟩ := exists_norm_inv_Gamma_le 1
  have h1 : Summable fun m : ℕ => w ^ m * ((m ! : ℂ)⁻¹ * (Gamma (1 + m))⁻¹) :=
    Summable.of_norm_bounded (summable_hgBound ‖w‖ B) fun m =>
      norm_hgTerm_le hB (mem_closedBall_self zero_le_one) le_rfl m
  have h2 := h1.hasSum
  rw [← hgSeries_eq] at h2
  refine h2.congr_fun fun m => ?_
  rw [add_comm (1 : ℂ), Complex.Gamma_nat_eq_factorial]

private theorem hasDerivAt_besselJ_order_zero {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun ν => besselJ ν z) (log (z / 2) * besselJ 0 z +
      deriv (fun u : ℂ => regularizedHGFun 0 {u} (-(z / 2) ^ 2)) 1) 0 := by
  have h1 : HasDerivAt (fun ν : ℂ => (z / 2) ^ ν) ((z / 2) ^ (0 : ℂ) * log (z / 2) * 1) 0 :=
    (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl (div_ne_zero hz two_ne_zero))
  have h2 : HasDerivAt (fun u : ℂ => regularizedHGFun 0 {u} (-(z / 2) ^ 2))
      (deriv (fun u : ℂ => regularizedHGFun 0 {u} (-(z / 2) ^ 2)) 1) (0 + 1) := by
    rw [zero_add]
    exact (differentiable_hgSeries (-(z / 2) ^ 2) 1).hasDerivAt
  have h3 := h2.comp_add_const (0 : ℂ) (1 : ℂ)
  refine (h1.mul h3).congr_deriv ?_
  rw [besselJ]
  simp only [cpow_zero, one_mul, mul_one, zero_add]

private theorem besselY_zero_eq {z : ℂ} (hz : z ≠ 0) :
    besselY 0 z = 2 / π * (log (z / 2) * besselJ 0 z +
      deriv (fun u : ℂ => regularizedHGFun 0 {u} (-(z / 2) ^ 2)) 1) := by
  set d := log (z / 2) * besselJ 0 z +
    deriv (fun u : ℂ => regularizedHGFun 0 {u} (-(z / 2) ^ 2)) 1
  have h1 : HasDerivAt (fun ν => besselJ ν z) d 0 := hasDerivAt_besselJ_order_zero hz
  have h2 : HasDerivAt (fun ν => besselJ (-ν) z) (d * -1) 0 := by
    have h3 : HasDerivAt (fun ν => besselJ ν z) d (-0) := by rwa [neg_zero]
    exact h3.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
  have h4 : HasDerivAt (fun ν => besselJ ν z * cos (ν * π) - besselJ (-ν) z) (2 * d)
      ((0 : ℤ) : ℂ) := by
    rw [Int.cast_zero]
    refine ((h1.mul (hasDerivAt_cos_mul_pi 0)).sub h2).congr_deriv ?_
    simp
    ring
  have h5 := tendsto_div_sin h4 (numerator_int 0 z)
  have h6 := tendsto_nhds_unique ((besselY_order hz).1 0) h5
  rw [Int.cast_zero, zero_mul, Complex.cos_zero, one_mul] at h6
  rw [h6]
  ring

private theorem hasSum_besselY_zero {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun m : ℕ => (-1) ^ m * ((harmonic (m + 1) : ℚ) : ℂ) / ((m + 1) ! : ℂ) ^ 2 *
      (z / 2) ^ (2 * (m + 1)))
      (π / 2 * besselY 0 z - (log (z / 2) + Real.eulerMascheroniConstant) * besselJ 0 z) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 := ((hasSum_hgSeries_one (-(z / 2) ^ 2)).mul_left
    (Real.eulerMascheroniConstant : ℂ)).sub (hasSum_deriv_hgSeries (-(z / 2) ^ 2))
  have h2 := (hasSum_nat_add_iff' 1).2 h1
  have h3 := h2.neg
  have hJ : besselJ 0 z = regularizedHGFun 0 {1} (-(z / 2) ^ 2) := by
    rw [besselJ, cpow_zero, one_mul, zero_add]
  have h4 : π / 2 * besselY 0 z - (log (z / 2) + Real.eulerMascheroniConstant) * besselJ 0 z =
      -(Real.eulerMascheroniConstant * regularizedHGFun 0 {1} (-(z / 2) ^ 2) -
        deriv (fun u : ℂ => regularizedHGFun 0 {u} (-(z / 2) ^ 2)) 1 - 0) := by
    rw [besselY_zero_eq hz, ← hJ]
    field_simp
    ring
  rw [h4]
  have h5 : ∑ i ∈ Finset.range 1, ((Real.eulerMascheroniConstant : ℂ) *
      ((-(z / 2) ^ 2) ^ i * ((i ! : ℂ)⁻¹ * (i ! : ℂ)⁻¹)) - (-(z / 2) ^ 2) ^ i * ((i ! : ℂ)⁻¹ *
      ((Real.eulerMascheroniConstant - (harmonic i : ℚ)) / (i ! : ℂ)))) = 0 := by
    simp
  rw [h5] at h3
  refine h3.congr_fun fun m => ?_
  rw [neg_pow ((z / 2) ^ 2), ← pow_mul, pow_succ (-1 : ℂ)]
  field_simp
  ring

/-- **The second solution.**

1. The limit in the definition of `Y_n` exists, and for each `z` in the slit plane `ν ↦ Y_ν(z)` is
   entire.
2. For each `ν ∈ ℂ` the function `Y_ν` is holomorphic on the slit plane and solves Bessel's equation
   `z² y'' + z y' + (z² - ν²) y = 0`, and `W(J_ν, Y_ν)(z) = J_ν Y_ν' - J_ν' Y_ν = 2/(πz)`.
3. For `x > 0`, `Y_0(x) = (2/π) [(ln(x/2) + γ) J_0(x) + ∑_{m ≥ 1} (-1)^{m+1} H_m/(m!)² (x/2)^{2m}]`.
   In the Lean form the sum runs over `m + 1` with `m ≥ 0`. -/
@[book "thm:bsfn-second-solution"]
theorem bsfn_second_solution :
    (∀ z ∈ slitPlane,
      (∀ n : ℤ, Tendsto (fun μ => (besselJ μ z * cos (μ * π) - besselJ (-μ) z) / sin (μ * π))
        (𝓝[≠] (n : ℂ)) (𝓝 (besselY n z))) ∧
      Differentiable ℂ fun ν => besselY ν z) ∧
    (∀ ν : ℂ, DifferentiableOn ℂ (besselY ν) slitPlane ∧ ∀ z ∈ slitPlane,
      z ^ 2 * deriv (deriv (besselY ν)) z + z * deriv (besselY ν) z +
        (z ^ 2 - ν ^ 2) * besselY ν z = 0 ∧
      besselJ ν z * deriv (besselY ν) z - deriv (besselJ ν) z * besselY ν z = 2 / (π * z)) ∧
    ∀ x : ℝ, 0 < x →
      (Summable fun m : ℕ => (-1) ^ m * ((harmonic (m + 1) : ℚ) : ℂ) / ((m + 1) ! : ℂ) ^ 2 *
        ((x : ℂ) / 2) ^ (2 * (m + 1))) ∧
      besselY 0 x = 2 / π * ((Real.log (x / 2) + Real.eulerMascheroniConstant) * besselJ 0 x +
        ∑' m : ℕ, (-1) ^ m * ((harmonic (m + 1) : ℚ) : ℂ) / ((m + 1) ! : ℂ) ^ 2 *
          ((x : ℂ) / 2) ^ (2 * (m + 1))) := by
  refine ⟨fun z hz => besselY_order (slitPlane_ne_zero hz), fun ν => ⟨fun z hz =>
    (hasDerivAt_besselY ν hz).differentiableAt.differentiableWithinAt, fun z hz =>
    ⟨besselY_equation ν hz, ?_⟩⟩, fun x hx => ?_⟩
  · rw [(hasDerivAt_besselY ν hz).deriv, (hasDerivAt_besselJ ν hz).deriv,
      ← besselJ_mul_besselY ν hz]
    ring
  · have h1 := hasSum_besselY_zero (z := x) (ofReal_ne_zero.2 hx.ne')
    have h2 : log ((x : ℂ) / 2) = (Real.log (x / 2) : ℝ) := by
      rw [ofReal_log (by positivity)]
      push_cast
      rfl
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    refine ⟨h1.summable, ?_⟩
    rw [h1.tsum_eq, h2]
    field_simp
    ring

/-! ### Hankel functions, modified functions, spherical functions -/

/-- **Hankel function of the first kind.** `H_ν^{(1)}(z) = J_ν(z) + i Y_ν(z)`.

Partial: This is the function of the first kind. The one of the second kind is left out here, it is
`hankelH2`. -/
@[book "def:bsfn-hankel-function"]
noncomputable def hankelH1 (ν z : ℂ) : ℂ := besselJ ν z + I * besselY ν z

/-- **Hankel function of the second kind.** `H_ν^{(2)}(z) = J_ν(z) - i Y_ν(z)`.

Partial: This is the function of the second kind. The one of the first kind is left out here, it is
`hankelH1`. -/
@[book "def:bsfn-hankel-function"]
noncomputable def hankelH2 (ν z : ℂ) : ℂ := besselJ ν z - I * besselY ν z

/-- **Modified Bessel function of the first kind.**
`I_ν(z) = ∑_m (z/2)^{ν + 2m} / (m! Γ(ν + m + 1))`.

Partial: This is the function of the first kind. The one of the second kind is left out here, it is
`besselK`. -/
@[book "def:bsfn-modified"]
noncomputable def besselI (ν z : ℂ) : ℂ :=
  ∑' m : ℕ, 1 / ((m ! : ℂ) * Gamma (ν + m + 1)) * (z / 2) ^ (ν + 2 * m)

open Classical in
/-- **Modified Bessel function of the second kind.** If `ν` is no integer, then
`K_ν(z) = (π/2) (I_{-ν}(z) - I_ν(z)) / sin νπ`. For an integer `n`, `K_n(z)` is the limit of
`K_ν(z)` for `ν → n`; `tendsto_besselK` says that it exists.

Partial: This is the function of the second kind. The one of the first kind is left out here, it is
`besselI`. -/
@[book "def:bsfn-modified"]
noncomputable def besselK (ν z : ℂ) : ℂ :=
  if ν ∈ range ((↑) : ℤ → ℂ) then
    limUnder (𝓝[≠] ν) fun μ => π / 2 * ((besselI (-μ) z - besselI μ z) / sin (μ * π))
  else π / 2 * ((besselI (-ν) z - besselI ν z) / sin (ν * π))

theorem besselI_eq (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselI ν z = (z / 2) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  rw [besselI, hgSeries_eq, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have h1 : (z / 2) ^ (2 * (m : ℂ)) = ((z / 2) ^ 2) ^ m := by
    rw [← pow_mul, ← cpow_natCast]
    push_cast
    rfl
  rw [cpow_add _ _ hz2, h1, show ν + m + 1 = ν + 1 + m by ring, one_div, mul_inv]
  ring

private theorem besselI_neg_int (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    besselI (-(n : ℂ)) z = besselI n z := by
  have key : ∀ k : ℕ, besselI (-(k : ℂ)) z = besselI k z := by
    intro k
    have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
    rw [besselI_eq _ hz, besselI_eq _ hz, regularizedHGFun_zero_singleton_neg_nat_add_one,
      cpow_neg, cpow_natCast, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero k hz2), ← pow_mul, ← mul_assoc,
      ← pow_add, two_mul]
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact_mod_cast key k
  · have h := (key k).symm
    push_cast
    rwa [neg_neg]

/-- The limit in the definition of `K_n` exists, and `ν ↦ K_ν(z)` is entire for `z ≠ 0`. -/
theorem tendsto_besselK {z : ℂ} (hz : z ≠ 0) :
    (∀ n : ℤ, Tendsto (fun μ => π / 2 * ((besselI (-μ) z - besselI μ z) / sin (μ * π)))
      (𝓝[≠] (n : ℂ)) (𝓝 (besselK n z))) ∧ Differentiable ℂ fun ν => besselK ν z := by
  have hI : Differentiable ℂ fun ν => besselI ν z := by
    have h1 : Differentiable ℂ fun ν : ℂ => (z / 2) ^ ν := fun ν =>
      differentiableAt_id.const_cpow (Or.inl (div_ne_zero hz two_ne_zero))
    have h2 : Differentiable ℂ fun ν : ℂ => regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) :=
      (differentiable_hgSeries ((z / 2) ^ 2)).comp (differentiable_id.add_const 1)
    have h3 : (fun ν => besselI ν z) =
        fun ν : ℂ => (z / 2) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) :=
      funext fun ν => besselI_eq ν hz
    rw [h3]
    exact h1.mul h2
  have hIn : Differentiable ℂ fun ν : ℂ => besselI (-ν) z := hI.comp differentiable_neg
  have h4 : (fun μ : ℂ => (π : ℂ) / 2 * ((besselI (-μ) z - besselI μ z) / sin (μ * π))) =
      fun μ : ℂ => π / 2 * (besselI (-μ) z - besselI μ z) / sin (μ * π) :=
    funext fun μ => (mul_div_assoc _ _ _).symm
  rw [h4]
  refine differentiable_div_sin (N := fun μ : ℂ => π / 2 * (besselI (-μ) z - besselI μ z))
    (Q := fun ν => besselK ν z) ((hIn.sub hI).const_mul _) (fun n => ?_) (fun ν hν => ?_)
    fun n => ?_
  · simp only [besselI_neg_int n hz, sub_self, mul_zero]
  · simp only [besselK]
    rw [ite_eq_right hν, mul_div_assoc]
  · simp only [besselK]
    rw [ite_eq_left ⟨n, rfl⟩, h4]

/-- **Spherical Bessel functions.** For an integer `n ≥ 0`,
`j_n(z) = (√π/2) ∑_m (-1)^m / (m! Γ(n + m + 3/2)) (z/2)^{n + 2m}`. By
`differentiable_sphericalBessel` this is an entire function, and by `sphericalBessel_eq` it is
`√(π/(2z)) J_{n+1/2}(z)` in the slit plane. -/
@[book "def:bsfn-spherical"]
noncomputable def sphericalBessel (n : ℕ) (z : ℂ) : ℂ :=
  (√π : ℝ) / 2 * ∑' m : ℕ, (-1) ^ m / ((m ! : ℂ) * Gamma (n + m + 3 / 2)) * (z / 2) ^ (n + 2 * m)

private theorem sphericalBessel_eq_series (n : ℕ) (z : ℂ) :
    sphericalBessel n z =
      (√π : ℝ) / 2 * ((z / 2) ^ n * regularizedHGFun 0 {(n : ℂ) + 1 / 2 + 1} (-(z / 2) ^ 2)) := by
  rw [sphericalBessel, hgSeries_eq, ← tsum_mul_left (a := (z / 2) ^ n)]
  refine congrArg (fun s => ((√π : ℝ) : ℂ) / 2 * s) (tsum_congr fun m => ?_)
  rw [show (n : ℂ) + m + 3 / 2 = n + 1 / 2 + 1 + m by ring, neg_pow ((z / 2) ^ 2), pow_add,
    pow_mul, div_eq_mul_inv ((-1 : ℂ) ^ m), mul_inv]
  ring

/-- The spherical Bessel functions are entire. -/
theorem differentiable_sphericalBessel (n : ℕ) : Differentiable ℂ (sphericalBessel n) := by
  have h1 : sphericalBessel n = fun z : ℂ =>
      (√π : ℝ) / 2 * ((z / 2) ^ n * regularizedHGFun 0 {(n : ℂ) + 1 / 2 + 1} (-(z / 2) ^ 2)) :=
    funext fun z => sphericalBessel_eq_series n z
  have h2 : Differentiable ℂ fun z : ℂ =>
      regularizedHGFun 0 {(n : ℂ) + 1 / 2 + 1} (-(z / 2) ^ 2) := by
    intro z
    have h3 : AnalyticAt ℂ (fun z : ℂ =>
        regularizedHGFun 0 {(n : ℂ) + 1 / 2 + 1} (-(z / 2) ^ 2)) z := by fun_prop
    exact h3.differentiableAt
  rw [h1]
  exact (((differentiable_id.div_const 2).pow n).mul h2).const_mul _

/-- In the slit plane `j_n(z) = √(π/(2z)) J_{n+1/2}(z)`. -/
theorem sphericalBessel_eq (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sphericalBessel n z = (π / (2 * z)) ^ (1 / 2 : ℂ) * besselJ (n + 1 / 2) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hz2 := half_mem_slitPlane hz
  have hz20 : z / 2 ≠ 0 := slitPlane_ne_zero hz2
  have h1 : (π : ℂ) / (2 * z) = ((π / 4 : ℝ) : ℂ) * (z / 2)⁻¹ := by
    push_cast
    field_simp
    norm_num
  have h2 : ((π : ℂ) / (2 * z)) ^ (1 / 2 : ℂ) = (√π : ℝ) / 2 * ((z / 2) ^ (1 / 2 : ℂ))⁻¹ := by
    have hpos : (0 : ℝ) < π / 4 := by positivity
    have h3 : ((π / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (√π : ℝ) / 2 := by
      have h4 : √(π / 4) = √π / 2 := by
        rw [Real.sqrt_div Real.pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq zero_le_two]
      have h5 : ((π / 4 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = ((√(π / 4) : ℝ) : ℂ) := by
        rw [← ofReal_cpow hpos.le, Real.sqrt_eq_rpow]
      rw [h4] at h5
      push_cast at h5 ⊢
      exact h5
    have h6 : (((π / 4 : ℝ) : ℂ) * (z / 2)⁻¹) ^ (1 / 2 : ℂ) =
        ((π / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((z / 2)⁻¹) ^ (1 / 2 : ℂ) := by
      rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hpos.ne') (inv_ne_zero hz20)),
        cpow_def_of_ne_zero (ofReal_ne_zero.2 hpos.ne'), cpow_def_of_ne_zero (inv_ne_zero hz20),
        Complex.log_ofReal_mul hpos (inv_ne_zero hz20), add_mul, Complex.exp_add,
        ofReal_log hpos.le]
    rw [h1, h6, h3, inv_cpow _ _ (slitPlane_arg_ne_pi hz2)]
  have h7 : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => hz20 h.1
  rw [h2, sphericalBessel_eq_series, besselJ, cpow_add _ _ hz20, cpow_natCast]
  field_simp

end Math3.N23
