/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.AddCircle
import Math3.N23.Ch13JacksonInterval

/-!
# N23 Chapter 13: Holomorphic functions

The errors `E_n(f)` of a function on `[-1, 1]` fall like `ρ ^ (-n)` if `f` is holomorphic inside the
ellipse with the foci `±1` and the sum `ρ` of the half axes, and only then.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory Polynomial

/-! ## Fourier coefficients -/

/-- The Fourier coefficient `1/(2π) ∫₀^{2π} F(t) e^{-ikt} dt` of a function with the period `2π`. -/
noncomputable def waveCoeff (F : ℝ → ℂ) (k : ℤ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, wave (-k) t * F t

/-- A continuous periodic function with summable Fourier coefficients is the sum of its Fourier
series. -/
theorem hasSum_waveCoeff {F : ℝ → ℂ} (hF : Continuous F) (hp : Function.Periodic F (2 * Real.pi))
    (hs : Summable (waveCoeff F)) (t : ℝ) :
    HasSum (fun k : ℤ => waveCoeff F k * wave k t) (F t) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let G : C(AddCircle (2 * Real.pi), ℂ) := ⟨hp.lift, hF.quotient_liftOn' _⟩
  have hG (s : ℝ) : G (s : AddCircle (2 * Real.pi)) = F s := rfl
  have hw (k : ℤ) (s : ℝ) : fourier k (s : AddCircle (2 * Real.pi)) = wave k s := by
    rw [fourier_coe_apply, wave]
    congr 1
    push_cast
    field_simp
  have hc (k : ℤ) : fourierCoeff G k = waveCoeff F k := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, waveCoeff, zero_add, Complex.real_smul]
    refine congrArg₂ (· * ·) ?_ ?_
    · push_cast
      rw [one_div]
    · refine intervalIntegral.integral_congr fun s _ => ?_
      rw [hw, hG, smul_eq_mul]
  have h1 := has_pointwise_sum_fourier_series_of_summable (f := G)
    (by rw [funext hc]; exact hs) (t : AddCircle (2 * Real.pi))
  simpa only [hc, hw, hG, smul_eq_mul] using h1

/-! ## The ellipse -/

/-- The open set `D_ρ` inside the ellipse with the foci `±1` and the half axes `(ρ + 1/ρ)/2` and
`(ρ - 1/ρ)/2`: the points whose distances from the foci have a sum below `ρ + 1/ρ`. -/
def ellipseRegion (ρ : ℝ) : Set ℂ := {z | ‖z - 1‖ + ‖z + 1‖ < ρ + ρ⁻¹}

theorem isOpen_ellipseRegion (ρ : ℝ) : IsOpen (ellipseRegion ρ) :=
  isOpen_lt (by fun_prop) continuous_const

/-- The map `w ↦ (w + 1/w) / 2`. -/
noncomputable def joukowski (w : ℂ) : ℂ := (w + w⁻¹) / 2

theorem joukowski_inv (w : ℂ) : joukowski w⁻¹ = joukowski w := by
  rw [joukowski, joukowski, inv_inv, add_comm]

/-- The sum of the distances from the foci. -/
theorem norm_joukowski_add {w : ℂ} (hw : w ≠ 0) :
    ‖joukowski w - 1‖ + ‖joukowski w + 1‖ = ‖w‖ + ‖w‖⁻¹ := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : joukowski w - 1 = (w - 1) ^ 2 / (2 * w) := by
    rw [joukowski]
    field_simp
    ring
  have h2 : joukowski w + 1 = (w + 1) ^ 2 / (2 * w) := by
    rw [joukowski]
    field_simp
    ring
  have h3 := parallelogram_law_with_norm ℝ w 1
  rw [norm_one] at h3
  rw [h1, h2, norm_div, norm_div, norm_pow, norm_pow, norm_mul, Complex.norm_ofNat, ← add_div]
  rw [div_eq_iff (by positivity)]
  field_simp
  linarith

theorem add_inv_lt_add_inv {r ρ : ℝ} (hr : 0 < r) (h1 : 1 < r * ρ) (h2 : r < ρ) :
    r + r⁻¹ < ρ + ρ⁻¹ := by
  have hρ : 0 < ρ := hr.trans h2
  have h3 : ρ + ρ⁻¹ - (r + r⁻¹) = (ρ - r) * (r * ρ - 1) / (r * ρ) := by
    field_simp
    ring
  have h4 : 0 < (ρ - r) * (r * ρ - 1) / (r * ρ) :=
    div_pos (mul_pos (sub_pos.2 h2) (sub_pos.2 h1)) (mul_pos hr hρ)
  linarith

theorem joukowski_mem_ellipseRegion {ρ : ℝ} {w : ℂ} (h1 : ρ⁻¹ < ‖w‖) (h2 : ‖w‖ < ρ) :
    joukowski w ∈ ellipseRegion ρ := by
  have hρ : 0 < ρ := (norm_nonneg w).trans_lt h2
  have h0 : 0 < ‖w‖ := (inv_pos.2 hρ).trans h1
  change ‖joukowski w - 1‖ + ‖joukowski w + 1‖ < ρ + ρ⁻¹
  rw [norm_joukowski_add (norm_pos_iff.1 h0)]
  refine add_inv_lt_add_inv h0 ?_ h2
  rwa [inv_lt_iff_one_lt_mul₀ hρ] at h1

theorem exists_joukowski (z : ℂ) : ∃ w, 1 ≤ ‖w‖ ∧ joukowski w = z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ) (z ^ 2 - 1) two_pos
  have h1 : (z + s) * (z - s) = 1 := by linear_combination -hs
  have h2 : (z + s)⁻¹ = z - s := inv_eq_of_mul_eq_one_right h1
  have h3 : joukowski (z + s) = z := by
    rw [joukowski, h2]
    ring
  have h4 : z + s ≠ 0 := left_ne_zero_of_mul_eq_one h1
  rcases le_total 1 ‖z + s‖ with h | h
  · exact ⟨_, h, h3⟩
  · refine ⟨(z + s)⁻¹, ?_, by rw [joukowski_inv, h3]⟩
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.2 h4)).2 h

/-- A point of the ellipse region comes from a `w` with `1 ≤ |w| < ρ`. -/
theorem exists_joukowski_of_mem {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ} (hz : z ∈ ellipseRegion ρ) :
    ∃ w, 1 ≤ ‖w‖ ∧ ‖w‖ < ρ ∧ joukowski w = z := by
  obtain ⟨w, h1, rfl⟩ := exists_joukowski z
  refine ⟨w, h1, ?_, rfl⟩
  have h2 : ‖w‖ + ‖w‖⁻¹ < ρ + ρ⁻¹ := by
    rw [← norm_joukowski_add (norm_pos_iff.1 (one_pos.trans_le h1))]
    exact hz
  by_contra! h3
  rcases h3.eq_or_lt with h4 | h4
  · rw [h4] at h2
    exact lt_irrefl _ h2
  · exact lt_asymm h2 (add_inv_lt_add_inv (one_pos.trans hρ) (one_lt_mul_of_lt_of_le hρ h1) h4)

theorem joukowski_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    joukowski w = (w.re : ℂ) ∧ w.re ∈ Icc (-1 : ℝ) 1 := by
  refine ⟨?_, abs_le.1 ((Complex.abs_re_le_norm w).trans_eq hw)⟩
  rw [joukowski, Complex.inv_eq_conj hw, Complex.add_conj]
  push_cast
  ring

theorem joukowski_wave (θ : ℝ) : joukowski (wave 1 θ) = Complex.cos θ := by
  rw [joukowski, wave, ← Complex.exp_neg, Complex.cos, Int.cast_one, one_mul, neg_mul]

theorem cos_mem_ellipseRegion {ρ : ℝ} (hρ : 1 < ρ) (θ : ℝ) : Complex.cos θ ∈ ellipseRegion ρ := by
  rw [← joukowski_wave]
  refine joukowski_mem_ellipseRegion ?_ ?_
  · rw [norm_wave]
    exact inv_lt_one_of_one_lt₀ hρ
  · rwa [norm_wave]

/-! ## Bernstein's bound -/

/-- The distance `E_n(f)` of a complex function on `[-1, 1]` from the complex polynomials of degree
at most `n` in the maximum norm. -/
noncomputable def complexPolyError (n : ℕ) (f : ℝ → ℂ) : ℝ :=
  sInf {M | ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ‖f x - p.eval (x : ℂ)‖ ≤ M}

theorem complexPolyError_bddBelow (n : ℕ) (f : ℝ → ℂ) : BddBelow
    {M | ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ‖f x - p.eval (x : ℂ)‖ ≤ M} := by
  refine ⟨0, ?_⟩
  rintro M ⟨p, -, h⟩
  exact (norm_nonneg _).trans (h 0 ⟨by norm_num, by norm_num⟩)

theorem complexPolyError_le {n : ℕ} {f : ℝ → ℂ} {p : ℂ[X]} {M : ℝ} (hp : p.natDegree ≤ n)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, ‖f x - p.eval (x : ℂ)‖ ≤ M) : complexPolyError n f ≤ M :=
  csInf_le (complexPolyError_bddBelow n f) ⟨p, hp, h⟩

theorem complexPolyError_nonneg (n : ℕ) (f : ℝ → ℂ) : 0 ≤ complexPolyError n f := by
  refine Real.sInf_nonneg ?_
  rintro M ⟨p, -, h⟩
  exact (norm_nonneg _).trans (h 0 ⟨by norm_num, by norm_num⟩)

/-- The integrals over the circles of the ring agree, so a Fourier coefficient of `f(cos θ)` is an
integral over each of these circles. -/
theorem norm_waveCoeff_le {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ellipseRegion ρ)) {M : ℝ}
    (hM : ∀ z ∈ ellipseRegion ρ, ‖f z‖ ≤ M) (k : ℤ) {R : ℝ} (h1 : ρ⁻¹ < R) (h2 : R < ρ) :
    ‖waveCoeff (fun θ : ℝ => f (Complex.cos θ)) k‖ ≤ M * R ^ (-k) := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hR0 : 0 < R := (inv_pos.2 hρ0).trans h1
  set H : ℂ → ℂ := fun w => w ^ (-k) * f (joukowski w) with hH
  have hd {w : ℂ} (hw1 : ρ⁻¹ < ‖w‖) (hw2 : ‖w‖ < ρ) : DifferentiableAt ℂ H w := by
    have hw0 : w ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hρ0).trans hw1)
    have h3 : DifferentiableAt ℂ f (joukowski w) :=
      hf.differentiableAt ((isOpen_ellipseRegion ρ).mem_nhds (joukowski_mem_ellipseRegion hw1 hw2))
    have h4 : DifferentiableAt ℂ joukowski w :=
      (differentiableAt_id.add (differentiableAt_inv hw0)).div_const 2
    exact (differentiableAt_zpow.2 (Or.inl hw0)).mul (h3.comp w h4)
  have key {a b : ℝ} (ha : ρ⁻¹ < a) (hab : a ≤ b) (hb : b < ρ) :
      (∮ z in C(0, b), (z - 0)⁻¹ • H z) = ∮ z in C(0, a), (z - 0)⁻¹ • H z := by
    have hin {z : ℂ} (hz1 : a ≤ ‖z‖) (hz2 : ‖z‖ ≤ b) : DifferentiableAt ℂ H z :=
      hd (ha.trans_le hz1) (hz2.trans_lt hb)
    refine Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
      ((inv_pos.2 hρ0).trans ha) hab countable_empty (fun z hz => ?_) fun z hz => ?_
    · rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
      exact (hin hz.2 hz.1).continuousAt.continuousWithinAt
    · rw [sdiff_empty, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hz
      exact hin hz.2.le hz.1.le
  have h1' : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hR1 : (∮ z in C(0, 1), (z - 0)⁻¹ • H z) = ∮ z in C(0, R), (z - 0)⁻¹ • H z := by
    rcases le_total 1 R with h | h
    · exact (key h1' h h2).symm
    · exact key h1 h hρ
  have hone : (∮ z in C(0, 1), (z - 0)⁻¹ • H z) =
      (2 * Real.pi * Complex.I : ℂ) * waveCoeff (fun θ : ℝ => f (Complex.cos θ)) k := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h3 : (∮ z in C(0, 1), (z - 0)⁻¹ • H z) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.I * (wave (-k) θ * f (Complex.cos θ)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have h4 : circleMap 0 1 θ = wave 1 θ := by
        rw [circleMap, wave, zero_add, Complex.ofReal_one, one_mul, Int.cast_one, one_mul]
      have h5 : wave 1 θ ≠ 0 := wave_one_ne_zero θ
      have h6 : wave 1 θ ^ (-k) = wave (-k) θ := by
        rw [wave, wave, ← Complex.exp_int_mul]
        congr 1
        push_cast
        ring
      change deriv (circleMap 0 1) θ • ((circleMap 0 1 θ - 0)⁻¹ • H (circleMap 0 1 θ)) = _
      rw [deriv_circleMap, h4, sub_zero, smul_eq_mul, smul_eq_mul, hH]
      dsimp only
      rw [h6, joukowski_wave]
      field_simp
    rw [h3, intervalIntegral.integral_const_mul, waveCoeff]
    field_simp
  have hbd : ‖∮ z in C(0, R), (z - 0)⁻¹ • H z‖ ≤ 2 * Real.pi * R * (R⁻¹ * (R ^ (-k) * M)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR0.le fun z hz => ?_
    have hz' : ‖z‖ = R := mem_sphere_zero_iff_norm.1 hz
    rw [sub_zero, norm_smul, norm_inv, hz', hH, norm_mul, norm_zpow, hz']
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM _ ?_) (by positivity))
      (by positivity)
    exact joukowski_mem_ellipseRegion (by rwa [hz']) (by rwa [hz'])
  rw [← hR1, hone, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hbd
  have h4 : 2 * Real.pi * R * (R⁻¹ * (R ^ (-k) * M)) = 2 * Real.pi * (M * R ^ (-k)) := by
    field_simp
  rw [h4] at hbd
  exact le_of_mul_le_mul_left hbd Real.two_pi_pos

theorem norm_waveCoeff_le_pow {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ellipseRegion ρ)) {M : ℝ}
    (hM : ∀ z ∈ ellipseRegion ρ, ‖f z‖ ≤ M) (k : ℤ) :
    ‖waveCoeff (fun θ : ℝ => f (Complex.cos θ)) k‖ ≤ M * ρ⁻¹ ^ k.natAbs := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have h1 (R : ℝ) (hR : R ∈ Ioo 1 ρ) :
      ‖waveCoeff (fun θ : ℝ => f (Complex.cos θ)) k‖ ≤ M * R⁻¹ ^ k.natAbs := by
    have hR0 : 0 < R := one_pos.trans hR.1
    rcases le_total 0 k with hk | hk
    · refine (norm_waveCoeff_le hρ hf hM k ((inv_lt_one_of_one_lt₀ hρ).trans hR.1)
        hR.2).trans_eq ?_
      rw [zpow_neg, inv_pow, ← zpow_natCast, Int.natAbs_of_nonneg hk]
    · refine (norm_waveCoeff_le hρ hf hM k (inv_strictAnti₀ hR0 hR.2)
        ((inv_lt_one_of_one_lt₀ hR.1).trans hρ)).trans_eq ?_
      rw [← zpow_natCast, Int.ofNat_natAbs_of_nonpos hk]
  have h2 : Tendsto (fun R : ℝ => M * R⁻¹ ^ k.natAbs) (𝓝[<] ρ) (𝓝 (M * ρ⁻¹ ^ k.natAbs)) := by
    have h3 : ContinuousAt (fun R : ℝ => M * R⁻¹ ^ k.natAbs) ρ :=
      ((continuousAt_inv₀ hρ0.ne').pow _).const_mul M
    exact h3.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsLT hρ] with R hR using h1 R hR

/-- The tail of a geometric series, over the numbers above `n`. -/
theorem hasSum_tail {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    HasSum (fun j : ℕ => if j ≤ n then 0 else q ^ j) (q ^ (n + 1) / (1 - q)) := by
  rw [← hasSum_nat_add_iff' (n + 1)]
  have h2 : ∑ j ∈ Finset.range (n + 1), (if j ≤ n then (0 : ℝ) else q ^ j) = 0 :=
    Finset.sum_eq_zero fun j hj => ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  rw [h2, sub_zero, div_eq_mul_inv]
  convert (hasSum_geometric_of_lt_one h0 h1).mul_left (q ^ (n + 1)) using 2 with j
  rw [ite_eq_right (by lia), pow_add, mul_comm]

theorem hasSum_int_tail {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    HasSum (fun k : ℤ => if k.natAbs ≤ n then 0 else q ^ k.natAbs)
      (q ^ (n + 1) / (1 - q) + q ^ (n + 1) / (1 - q)) := by
  have h2 := hasSum_tail h0 h1 n
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · simpa only [Int.natAbs_natCast] using h2
  · have h3 := (hasSum_nat_add_iff' 1).2 h2
    rw [Finset.sum_range_one, ite_eq_left n.zero_le, sub_zero] at h3
    refine h3.congr_fun fun j => ?_
    have h4 : (-((j : ℤ) + 1)).natAbs = j + 1 := by lia
    rw [h4]

/-- **Bernstein's bound for holomorphic functions.** Let `ρ > 1`, and let `f` be holomorphic in
`D_ρ` with `|f| ≤ M` there. Then for all `n ≥ 0` `E_n(f) ≤ 2M / (ρ - 1) ρ ^ (-n)`. -/
@[book "thm:jkbn-analytic"]
theorem bernstein_analytic {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ellipseRegion ρ)) {M : ℝ}
    (hM : ∀ z ∈ ellipseRegion ρ, ‖f z‖ ≤ M) (n : ℕ) :
    complexPolyError n (fun x => f x) ≤ 2 * M / (ρ - 1) * ρ⁻¹ ^ n := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hq0 : 0 ≤ ρ⁻¹ := (inv_pos.2 hρ0).le
  have hq1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  set F : ℝ → ℂ := fun θ => f (Complex.cos θ) with hF
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (cos_mem_ellipseRegion hρ 0))
  have hFc : Continuous F := hf.continuousOn.comp_continuous (by fun_prop)
    fun θ => cos_mem_ellipseRegion hρ θ
  have hFp : Function.Periodic F (2 * Real.pi) := fun θ => by
    simp only [hF]
    push_cast
    rw [Complex.cos_add_two_pi]
  have hc := norm_waveCoeff_le_pow hρ hf hM
  have hS1 : Summable fun k : ℤ => M * ρ⁻¹ ^ k.natAbs := by
    have h1 := (hasSum_int_tail hq0 hq1 0).summable
    have h2 : Summable fun k : ℤ => if k = 0 then (1 : ℝ) else 0 :=
      (hasSum_ite_eq 0 (1 : ℝ)).summable
    refine ((h1.add h2).congr fun k => ?_).mul_left M
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [ite_eq_right (by lia), ite_eq_right hk, add_zero]
  have hS := hasSum_waveCoeff hFc hFp (Summable.of_norm_bounded hS1 hc)
  set T : ℝ → ℂ := fun θ => ∑ k ∈ Finset.Icc (-(n : ℤ)) n, waveCoeff F k * wave k θ with hT
  have hTmem : T ∈ trigPoly n := by
    have h1 : T = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, waveCoeff F k • wave k := by
      funext θ
      simp only [hT, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h1]
    exact Submodule.sum_mem _ fun k hk =>
      Submodule.smul_mem _ _ (wave_mem (abs_le.2 (Finset.mem_Icc.1 hk)))
  set B := M * (ρ⁻¹ ^ (n + 1) / (1 - ρ⁻¹) + ρ⁻¹ ^ (n + 1) / (1 - ρ⁻¹)) with hB
  have hFT (θ : ℝ) : ‖F θ - T θ‖ ≤ B := by
    have h1 : HasSum (fun k : ℤ => if k ∈ Finset.Icc (-(n : ℤ)) n then
        waveCoeff F k * wave k θ else 0) (T θ) := by
      have h2 : T θ = ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          if k ∈ Finset.Icc (-(n : ℤ)) n then waveCoeff F k * wave k θ else 0 :=
        Finset.sum_congr rfl fun k hk => (ite_eq_left hk).symm
      rw [h2]
      exact hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right hk
    have h3 := (hS θ).sub h1
    rw [← h3.tsum_eq]
    refine tsum_of_norm_bounded ((hasSum_int_tail hq0 hq1 n).mul_left M) fun k => ?_
    by_cases hk : k.natAbs ≤ n
    · have hk' : k ∈ Finset.Icc (-(n : ℤ)) n := Finset.mem_Icc.2 (by lia)
      rw [ite_eq_left hk', ite_eq_left hk, sub_self, norm_zero, mul_zero]
    · have hk' : k ∉ Finset.Icc (-(n : ℤ)) n := fun h => hk (by have := Finset.mem_Icc.1 h; lia)
      rw [ite_eq_right hk', ite_eq_right hk, sub_zero, norm_mul, norm_wave, mul_one]
      exact hc k
  obtain ⟨p, hp, hp'⟩ := exists_even_part hTmem
  have hBe : B = 2 * M / (ρ - 1) * ρ⁻¹ ^ n := by
    have h1 : ρ - 1 ≠ 0 := (sub_pos.2 hρ).ne'
    have h2 : (1 - ρ⁻¹) = (ρ - 1) / ρ := by field_simp
    rw [hB, h2, pow_succ]
    field_simp
    ring
  rw [← hBe]
  refine complexPolyError_le hp fun x hx => ?_
  have h1 : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  set θ := Real.arccos x
  have h2 : (x : ℂ) = Complex.cos θ := by rw [← Complex.ofReal_cos, h1]
  have h3 : F (-θ) = F θ := by
    simp only [hF]
    rw [Complex.ofReal_neg, Complex.cos_neg]
  have h4 : f x - p.eval (x : ℂ) = ((F θ - T θ) + (F (-θ) - T (-θ))) / 2 := by
    rw [h2, h3]
    linear_combination (1 / 2 : ℂ) * hp' θ
  rw [h4, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  exact (norm_add_le _ _).trans (by linarith [hFT θ, hFT (-θ)])

/-! ## The converse -/

theorem norm_eval_joukowski_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) {c : ℝ}
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ c) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖p.eval (joukowski w)‖ ≤ c * ‖w‖ ^ n := by
  set G : ℂ → ℂ := fun u => ∑ k ∈ Finset.range (n + 1),
    p.coeff k * ((1 / 2) ^ k * (u ^ (n - k) * (u ^ 2 + 1) ^ k)) with hG
  have hGe {u : ℂ} (hu : u ≠ 0) : G u = u ^ n * p.eval (joukowski u) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 : u ^ 2 + 1 = u * (u + u⁻¹) := by
      field_simp
    have h2 : u ^ n = u ^ (n - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel hk']
    rw [h1, joukowski, h2, mul_pow, div_eq_mul_one_div (u + u⁻¹), mul_pow]
    ring
  have hGd : Differentiable ℂ G := by
    simp only [hG]
    fun_prop
  have h1 (z : ℂ) (hz : z ∈ frontier (Metric.ball (0 : ℂ) 1)) : ‖G z‖ ≤ c := by
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ one_pos)
    obtain ⟨h2, h3⟩ := joukowski_of_norm_eq_one hz
    rw [hGe hz0, norm_mul, norm_pow, hz, one_pow, one_mul, h2]
    exact h _ h3
  have hw0 : 0 < ‖w‖ := one_pos.trans_le hw
  have hw' : w⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.1 hw0)
  have h2 : w⁻¹ ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ hw
  have h3 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    hGd.diffContOnCl h1 h2
  rw [hGe hw', joukowski_inv, norm_mul, norm_pow, norm_inv, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h3
  rwa [mul_comm]

/-- **Growth on an ellipse.** Let `p` be a complex polynomial of degree at most `n` with `|p| ≤ 1`
on `[-1, 1]`. If `z = (w + 1/w) / 2` with `|w| ≥ 1`, then `|p(z)| ≤ |w| ^ n`. -/
@[book "lem:jkbn-walsh"]
theorem walsh_lemma {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ 1) {w z : ℂ} (hw : 1 ≤ ‖w‖)
    (hz : z = (w + 1 / w) / 2) : ‖p.eval z‖ ≤ ‖w‖ ^ n := by
  have h1 := norm_eval_joukowski_le hp h hw
  rwa [one_mul, joukowski, ← one_div, ← hz] at h1

/-- **Bernstein's converse.** Let `f` be continuous on `[-1, 1]` and `ρ > 1` with
`limsup E_n(f) ^ (1/n) ≤ 1/ρ`. Then `f` is the restriction of a holomorphic function on `D_ρ`. -/
@[book "thm:jkbn-analytic-converse"]
theorem bernstein_converse {f : ℝ → ℂ} (hf : ContinuousOn f (Icc (-1) 1)) {ρ : ℝ} (hρ : 1 < ρ)
    (h : limsup (fun n : ℕ => complexPolyError n f ^ (1 / (n : ℝ))) atTop ≤ 1 / ρ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ellipseRegion ρ) ∧ ∀ x ∈ Icc (-1 : ℝ) 1, g x = f x := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  set E := fun n => complexPolyError n f with hE
  have hE0 (n : ℕ) : 0 ≤ E n := complexPolyError_nonneg n f
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hEB (n : ℕ) : E n ≤ max B 1 :=
    complexPolyError_le (p := 0) (by simp) fun x hx => by
      simpa using Or.inl (hB x hx)
  have hroot (n : ℕ) : E n ^ (1 / (n : ℝ)) ≤ max B 1 := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have h1 : (1 : ℝ) / n ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hn)]
      exact_mod_cast hn
    calc E n ^ (1 / (n : ℝ)) ≤ max B 1 ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (hE0 n) (hEB n) (by positivity)
      _ ≤ max B 1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) h1
      _ = max B 1 := Real.rpow_one _
  -- For each `R < ρ` the errors are at last below `R ^ (-n)`.
  have hev (R : ℝ) (hR1 : 1 < R) (hR2 : R < ρ) : ∀ᶠ n in atTop, E n ≤ R⁻¹ ^ n := by
    have hR0 : 0 < R := one_pos.trans hR1
    have h1 : limsup (fun n : ℕ => E n ^ (1 / (n : ℝ))) atTop < R⁻¹ := by
      refine h.trans_lt ?_
      rw [one_div]
      exact inv_strictAnti₀ hR0 hR2
    have h2 := eventually_lt_of_limsup_lt h1
      (isBoundedUnder_of ⟨max B 1, hroot⟩)
    filter_upwards [h2, eventually_ge_atTop 1] with n h3 hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
    calc E n = (E n ^ (1 / (n : ℝ))) ^ n := by
          rw [← Real.rpow_mul_natCast (hE0 n), one_div_mul_cancel hn0, Real.rpow_one]
      _ ≤ R⁻¹ ^ n := pow_le_pow_left₀ (Real.rpow_nonneg (hE0 n) _) h3.le n
  set e : ℕ → ℝ := fun n => E n + ρ⁻¹ ^ n with he
  have he0 (n : ℕ) : 0 ≤ e n := by
    have := hE0 n
    positivity
  have hbest (n : ℕ) : ∃ p : ℂ[X], p.natDegree ≤ n ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, ‖f x - p.eval (x : ℂ)‖ ≤ e n := by
    have h1 : E n < e n := lt_add_of_pos_right _ (by positivity)
    obtain ⟨M, ⟨p, hp, hp'⟩, hM⟩ := exists_lt_of_csInf_lt (s := {M | ∃ p : ℂ[X],
        p.natDegree ≤ n ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ‖f x - p.eval (x : ℂ)‖ ≤ M})
      ⟨B, 0, by simp, fun x hx => by simpa using hB x hx⟩ h1
    exact ⟨p, hp, fun x hx => (hp' x hx).trans hM.le⟩
  choose p hp hp' using hbest
  have hsum (R : ℝ) (hR1 : 1 < R) (hR2 : R < ρ) :
      Summable fun n : ℕ => (e (n + 1) + e n) * R ^ (n + 1) := by
    obtain ⟨R', h1, h2⟩ := exists_between hR2
    have hR0 : 0 < R := one_pos.trans hR1
    have hR'1 : 1 < R' := hR1.trans h1
    have hR'0 : 0 < R' := hR0.trans h1
    have h3 : Summable fun n : ℕ => 4 * R * (R / R') ^ n :=
      (summable_geometric_of_lt_one (by positivity) ((div_lt_one hR'0).2 h1)).mul_left _
    refine Summable.of_norm_bounded_eventually_nat h3 ?_
    have h4 := hev R' hR'1 h2
    filter_upwards [h4, (tendsto_add_atTop_nat 1).eventually h4] with n h5 h6
    have h7 : ρ⁻¹ ≤ R'⁻¹ := inv_anti₀ hR'0 h2.le
    have h8 : R'⁻¹ ^ (n + 1) ≤ R'⁻¹ ^ n :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hR'1.le) n.le_succ
    have h9 : ρ⁻¹ ^ n ≤ R'⁻¹ ^ n := pow_le_pow_left₀ (by positivity) h7 n
    have h10 : ρ⁻¹ ^ (n + 1) ≤ R'⁻¹ ^ (n + 1) := pow_le_pow_left₀ (by positivity) h7 _
    have h11 : e (n + 1) + e n ≤ 4 * R'⁻¹ ^ n := by
      simp only [he]
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (he0 _) (he0 _)) (by positivity))]
    refine (mul_le_mul_of_nonneg_right h11 (by positivity)).trans_eq ?_
    rw [div_pow, inv_pow, pow_succ]
    ring
  have hterm (R : ℝ) (hR1 : 1 < R) (n : ℕ) (z : ℂ) (hz : z ∈ ellipseRegion R) :
      ‖(p (n + 1)).eval z - (p n).eval z‖ ≤ (e (n + 1) + e n) * R ^ (n + 1) := by
    obtain ⟨w, hw1, hw2, rfl⟩ := exists_joukowski_of_mem hR1 hz
    have h1 : (p (n + 1) - p n).natDegree ≤ n + 1 :=
      (natDegree_sub_le _ _).trans (max_le (hp _) ((hp n).trans n.le_succ))
    have h2 (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
        ‖(p (n + 1) - p n).eval (x : ℂ)‖ ≤ e (n + 1) + e n := by
      rw [eval_sub, ← norm_neg, neg_sub]
      calc ‖(p n).eval (x : ℂ) - (p (n + 1)).eval (x : ℂ)‖
          = ‖f x - (p (n + 1)).eval (x : ℂ) - (f x - (p n).eval (x : ℂ))‖ := by
            congr 1
            ring
        _ ≤ e (n + 1) + e n :=
            (norm_sub_le _ _).trans (add_le_add (hp' _ x hx) (hp' n x hx))
    have h3 := norm_eval_joukowski_le h1 h2 hw1
    rw [eval_sub] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw2.le _)
      (add_nonneg (he0 _) (he0 _)))
  refine ⟨fun z => (p 0).eval z + ∑' n, ((p (n + 1)).eval z - (p n).eval z), fun z hz => ?_,
    fun x hx => ?_⟩
  · obtain ⟨w, hw1, hw2, rfl⟩ := exists_joukowski_of_mem hρ hz
    obtain ⟨R, hR1, hR2⟩ := exists_between hw2
    have hR : 1 < R := hw1.trans_lt hR1
    have h1 : DifferentiableOn ℂ (fun z => ∑' n, ((p (n + 1)).eval z - (p n).eval z))
        (ellipseRegion R) :=
      Complex.differentiableOn_tsum_of_summable_norm (hsum R hR hR2)
        (fun n => (by fun_prop : Differentiable ℂ fun z =>
          (p (n + 1)).eval z - (p n).eval z).differentiableOn)
        (isOpen_ellipseRegion R) (hterm R hR)
    have h2 : joukowski w ∈ ellipseRegion R := by
      refine joukowski_mem_ellipseRegion ?_ hR1
      exact (inv_lt_one_of_one_lt₀ hR).trans_le hw1
    exact ((p 0).differentiableAt.add
      (h1.differentiableAt ((isOpen_ellipseRegion R).mem_nhds h2))).differentiableWithinAt
  · obtain ⟨R, hR1, hR2⟩ := exists_between hρ
    have hxR : (x : ℂ) ∈ ellipseRegion R := by
      have h1 := cos_mem_ellipseRegion hR1 (Real.arccos x)
      rwa [← Complex.ofReal_cos, Real.cos_arccos hx.1 hx.2] at h1
    have h1 : Summable fun n => (p (n + 1)).eval (x : ℂ) - (p n).eval (x : ℂ) :=
      Summable.of_norm_bounded (hsum R hR1 hR2) fun n => hterm R hR1 n x hxR
    have h2 := h1.hasSum.tendsto_sum_nat
    simp_rw [Finset.sum_range_sub (fun n => (p n).eval (x : ℂ))] at h2
    have h3 : Tendsto e atTop (𝓝 0) := by
      have h4 : Tendsto (fun n : ℕ => R⁻¹ ^ n + ρ⁻¹ ^ n) atTop (𝓝 (0 + 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hR1)).add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ))
      rw [add_zero] at h4
      refine squeeze_zero' (Eventually.of_forall he0) ?_ h4
      filter_upwards [hev R hR1 hR2] with n hn
      exact add_le_add_left hn _
    have h5 : Tendsto (fun n => (p n).eval (x : ℂ)) atTop (𝓝 (f x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h3
      rw [norm_sub_rev]
      exact hp' n x hx
    have h6 := tendsto_nhds_unique h2 (h5.sub_const _)
    change (p 0).eval (x : ℂ) + ∑' n, ((p (n + 1)).eval (x : ℂ) - (p n).eval (x : ℂ)) = f x
    rw [h6, add_sub_cancel]

end Math3.N23
