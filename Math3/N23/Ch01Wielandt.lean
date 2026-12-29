/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Core
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# N23 Chapter 1: Wielandt's theorem

A holomorphic function on the half-plane `Re z > 0` with `F(z + 1) = z F(z)` that is bounded for
`1 ≤ Re z < 2` is `F(1) Γ(z)`.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory

theorem isOpen_halfPlane_re_gt (a : ℝ) : IsOpen {z : ℂ | a < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- `|Γ(z)| ≤ Γ(Re z)` for `Re z > 0`. -/
theorem norm_cGamma_le {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  change ‖((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (z - 1)‖ = Real.exp (-t) * t ^ (z.re - 1)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]

/-- One step of the extension to the left. -/
theorem wielandt_extension {v : ℂ → ℂ} (hd : DifferentiableOn ℂ v {z : ℂ | 0 < z.re})
    (hrec : ∀ z : ℂ, 0 < z.re → v (z + 1) = z * v z) (h1 : v 1 = 0) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {z : ℂ | -1 < z.re} ∧
      (∀ z : ℂ, 0 < z.re → u z = v z) ∧ ∀ z : ℂ, -1 < z.re → v (z + 1) = z * u z := by
  refine ⟨dslope (fun z => v (z + 1)) 0, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine (Complex.differentiableOn_dslope ((isOpen_halfPlane_re_gt (-1)).mem_nhds
      (show (-1 : ℝ) < (0 : ℂ).re by norm_num))).2 ?_
    refine DifferentiableOn.comp (t := {z : ℂ | 0 < z.re}) (g := v) (f := fun z : ℂ => z + 1) hd
      (Differentiable.differentiableOn (by fun_prop)) fun z hz => ?_
    have hz' : -1 < z.re := hz
    change 0 < (z + 1).re
    rw [Complex.add_re, Complex.one_re]
    linarith
  · have hz0 : z ≠ 0 := by
      rintro rfl
      exact absurd hz (by simp)
    rw [dslope_of_ne _ hz0, slope_def_module, sub_zero, zero_add, h1, sub_zero, hrec z hz,
      smul_eq_mul, inv_mul_cancel_left₀ hz0]
  · by_cases hz0 : z = 0
    · rw [hz0, zero_add, zero_mul, h1]
    · rw [dslope_of_ne _ hz0, slope_def_module, sub_zero, zero_add, h1, sub_zero, smul_eq_mul,
        mul_inv_cancel_left₀ hz0]

/-- A function on the strip `-1 < Re z < 2` with `S(z + 1) = -S(z)` that is bounded for
`0 ≤ Re z < 1` is zero for `0 < Re z < 1`. -/
theorem eq_zero_of_antiperiodic_strip {S : ℂ → ℂ}
    (hS : ∀ z : ℂ, -1 < z.re → z.re < 2 → DifferentiableAt ℂ S z)
    (hper : ∀ z : ℂ, -1 < z.re → z.re < 1 → S (z + 1) = -S z) {B : ℝ}
    (hB : ∀ z : ℂ, 0 ≤ z.re → z.re < 1 → ‖S z‖ ≤ B) {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    S z = 0 := by
  have hre : ∀ (z : ℂ) (n : ℤ), (z - n).re = z.re - n := fun z n => by
    rw [Complex.sub_re, Complex.intCast_re]
  have hloc : ∀ z₀ : ℂ, ∀ᶠ z in 𝓝 z₀, (-1 : ℂ) ^ ⌊z.re⌋ * S (z - ⌊z.re⌋) =
      (-1 : ℂ) ^ ⌊z₀.re⌋ * S (z - ⌊z₀.re⌋) := by
    intro z₀
    generalize hn : ⌊z₀.re⌋ = n
    have hn' := Int.floor_eq_iff.1 hn
    have e1 : ∀ᶠ z : ℂ in 𝓝 z₀, (n : ℝ) - 1 < z.re :=
      (isOpen_halfPlane_re_gt _).mem_nhds (show (n : ℝ) - 1 < z₀.re by linarith)
    have e2 : ∀ᶠ z : ℂ in 𝓝 z₀, z.re < (n : ℝ) + 1 :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hn'.2
    filter_upwards [e1, e2] with z hz1 hz2
    rcases le_or_gt (n : ℝ) z.re with h | h
    · rw [Int.floor_eq_iff.2 ⟨h, hz2⟩]
    · have h3 : ⌊z.re⌋ = n - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      have h4 : z - ((n - 1 : ℤ) : ℂ) = z - n + 1 := by push_cast; ring
      rw [h3, h4, hper (z - n) (by rw [hre]; linarith) (by rw [hre]; linarith),
        zpow_sub_one₀ (neg_ne_zero.2 one_ne_zero)]
      rw [inv_neg, inv_one]
      ring
  have hW : Differentiable ℂ fun z : ℂ => (-1 : ℂ) ^ ⌊z.re⌋ * S (z - ⌊z.re⌋) := by
    intro z₀
    refine DifferentiableAt.congr_of_eventuallyEq ?_ (hloc z₀)
    have h2 := Int.floor_le z₀.re
    have h3 := Int.lt_floor_add_one z₀.re
    have h4 : DifferentiableAt ℂ S (z₀ - ⌊z₀.re⌋) :=
      hS _ (by rw [hre]; linarith) (by rw [hre]; linarith)
    exact (DifferentiableAt.comp z₀ h4 (by fun_prop)).const_mul _
  have hbd : Bornology.IsBounded (range fun z : ℂ => (-1 : ℂ) ^ ⌊z.re⌋ * S (z - ⌊z.re⌋)) := by
    refine isBounded_iff_forall_norm_le.2 ⟨B, ?_⟩
    rintro _ ⟨z, rfl⟩
    have h2 := Int.floor_le z.re
    have h3 := Int.lt_floor_add_one z.re
    change ‖(-1 : ℂ) ^ ⌊z.re⌋ * S (z - ⌊z.re⌋)‖ ≤ B
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    exact hB _ (by rw [hre]; linarith) (by rw [hre]; linarith)
  have key : (-1 : ℂ) ^ ⌊z.re⌋ * S (z - ⌊z.re⌋) =
      (-1 : ℂ) ^ ⌊(z + 1).re⌋ * S (z + 1 - ⌊(z + 1).re⌋) :=
    hW.apply_eq_apply_of_bounded hbd z (z + 1)
  have f0 : ⌊z.re⌋ = 0 := Int.floor_eq_iff.2 ⟨by rw [Int.cast_zero]; exact h0.le, by
    rw [Int.cast_zero, zero_add]; exact h1⟩
  have f1 : ⌊(z + 1).re⌋ = 1 := by
    rw [Complex.add_re, Complex.one_re, Int.floor_add_one, f0, zero_add]
  rw [f0, f1, zpow_zero, zpow_one, one_mul, Int.cast_zero, sub_zero, Int.cast_one,
    add_sub_cancel_right, neg_one_mul] at key
  have h2 : 2 * S z = 0 := by linear_combination key
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- A holomorphic function on `Re z > 0` with `v(z + 1) = z v(z)` and `v(1) = 0` that is bounded
for `1 ≤ Re z < 2` is zero. -/
theorem wielandt_zero {v : ℂ → ℂ} (hd : DifferentiableOn ℂ v {z : ℂ | 0 < z.re})
    (hrec : ∀ z : ℂ, 0 < z.re → v (z + 1) = z * v z) (h1 : v 1 = 0) {M : ℝ}
    (hb : ∀ z : ℂ, 1 ≤ z.re → z.re < 2 → ‖v z‖ ≤ M) {z : ℂ} (hz : 0 < z.re) : v z = 0 := by
  obtain ⟨u, hu, huv, hrec'⟩ := wielandt_extension hd hrec h1
  have hsub : ∀ z : ℂ, (1 - z).re = 1 - z.re := fun z => by rw [Complex.sub_re, Complex.one_re]
  have hadd : ∀ z : ℂ, (z + 1).re = z.re + 1 := fun z => by rw [Complex.add_re, Complex.one_re]
  have hu' : ∀ z : ℂ, -1 < z.re → DifferentiableAt ℂ u z := fun z hz =>
    hu.differentiableAt ((isOpen_halfPlane_re_gt (-1)).mem_nhds hz)
  -- a bound in the closed strip
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖u z‖ ≤ B := by
    have hK : IsCompact (Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.re}) :=
      (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const Complex.continuous_re)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := u) (hu.continuousOn.mono
      fun w hw => by
        have h2 : 0 ≤ w.re := hw.2
        change -1 < w.re
        linarith)
    refine ⟨max M C, fun z h0 h2 => ?_⟩
    rcases le_or_gt ‖z‖ 1 with h3 | h3
    · exact (hC z ⟨mem_closedBall_zero_iff.2 h3, h0⟩).trans (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    rcases h2.lt_or_eq with h4 | h4
    · have h5 := hb (z + 1) (by rw [hadd]; linarith) (by rw [hadd]; linarith)
      rw [hrec' z (by linarith), norm_mul] at h5
      exact (le_mul_of_one_le_left (norm_nonneg _) h3.le).trans h5
    · rw [huv z (by linarith)]
      exact hb z h4.ge (by linarith)
  -- the product is zero
  have hS : ∀ z : ℂ, 0 < z.re → z.re < 1 → u z * u (1 - z) = 0 := by
    intro z h0 h2
    refine eq_zero_of_antiperiodic_strip (S := fun z => u z * u (1 - z)) (B := B * B)
      (fun w hw1 hw2 => ?_) (fun w hw1 hw2 => ?_) (fun w hw1 hw2 => ?_) h0 h2
    · have h3 : DifferentiableAt ℂ u (1 - w) := hu' _ (by rw [hsub]; linarith)
      exact (hu' w hw1).mul (DifferentiableAt.comp w h3 (by fun_prop))
    · have e1 : u (w + 1) = w * u w := by
        rw [huv _ (by rw [hadd]; linarith), hrec' w hw1]
      have e2 : u (1 - w) = -w * u (-w) := by
        rw [huv _ (by rw [hsub]; linarith), ← hrec' (-w) (by rw [Complex.neg_re]; linarith)]
        congr 1
        ring
      have e3 : 1 - (w + 1) = -w := by ring
      rw [e1, e2, e3]
      ring
    · have h3 := hB w hw1 hw2.le
      rw [norm_mul]
      exact mul_le_mul h3 (hB _ (by rw [hsub]; linarith) (by rw [hsub]; linarith))
        (norm_nonneg _) ((norm_nonneg _).trans h3)
  -- one of the two factors is zero
  have hUo : IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}) :=
    (isOpen_halfPlane_re_gt 0).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hUp : IsPreconnected ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hf : DifferentiableOn ℂ u ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}) := fun w hw => by
    have h2 : 0 < w.re := hw.1
    exact (hu' w (by linarith)).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun w : ℂ => u (1 - w))
      ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}) := fun w hw => by
    have h2 : w.re < 1 := hw.2
    have h3 : DifferentiableAt ℂ u (1 - w) := hu' _ (by rw [hsub]; linarith)
    exact (DifferentiableAt.comp w h3 (by fun_prop)).differentiableWithinAt
  have hzero : ∀ w : ℂ, 0 < w.re → w.re < 1 → u w = 0 := by
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (hf.analyticOnNhd hUo)
      (hg.analyticOnNhd hUo) (fun w hw => hS w hw.1 hw.2) hUp with h | h
    · exact fun w hw1 hw2 => h w ⟨hw1, hw2⟩
    · intro w hw1 hw2
      have h2 : u (1 - (1 - w)) = 0 := h (1 - w)
        ⟨show 0 < (1 - w).re by rw [hsub]; linarith, show (1 - w).re < 1 by rw [hsub]; linarith⟩
      rwa [sub_sub_cancel] at h2
  have hhalf : (((1 / 2 : ℝ) : ℂ)).re = 1 / 2 := Complex.ofReal_re _
  have hev : v =ᶠ[𝓝 (((1 / 2 : ℝ) : ℂ))] 0 := by
    filter_upwards [hUo.mem_nhds (show ((1 / 2 : ℝ) : ℂ) ∈
      ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}) from
        ⟨show 0 < (((1 / 2 : ℝ) : ℂ)).re by rw [hhalf]; norm_num,
          show (((1 / 2 : ℝ) : ℂ)).re < 1 by rw [hhalf]; norm_num⟩)] with w hw
    exact (huv w hw.1).symm.trans (hzero w hw.1 hw.2)
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (hd.analyticOnNhd (isOpen_halfPlane_re_gt 0)) (convex_halfSpace_re_gt 0).isPreconnected
    (show 0 < (((1 / 2 : ℝ) : ℂ)).re by rw [hhalf]; norm_num) hev hz

/-- Let `F` be holomorphic on the half-plane `Re z > 0` with `F(z + 1) = z F(z)` there, and let
`F` be bounded on the strip `1 ≤ Re z < 2`. Then `F(z) = F(1) Γ(z)` for `Re z > 0`
(Wielandt's theorem). -/
@[book "thm:gmfn-wielandt"]
theorem gmfn_wielandt {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hrec : ∀ z : ℂ, 0 < z.re → F (z + 1) = z * F z)
    (hb : ∃ M : ℝ, ∀ z : ℂ, 1 ≤ z.re → z.re < 2 → ‖F z‖ ≤ M) {z : ℂ} (hz : 0 < z.re) :
    F z = F 1 * Complex.Gamma z := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun x hx =>
      (zero_lt_one.trans_le hx.1 : (0 : ℝ) < x))
  have hne : ∀ {w : ℂ}, 0 < w.re → ∀ n : ℕ, w ≠ -n := by
    rintro w hw n rfl
    rw [Complex.neg_re, Complex.natCast_re] at hw
    linarith [n.cast_nonneg (α := ℝ)]
  refine sub_eq_zero.1 (wielandt_zero (v := fun w => F w - F 1 * Complex.Gamma w)
    (M := M + ‖F 1‖ * C)
    (hd.sub fun w hw => ((Complex.differentiableAt_Gamma w (hne hw)).const_mul
      _).differentiableWithinAt)
    (fun w hw => ?_) ?_ (fun w hw1 hw2 => ?_) hz)
  · have hw0 : w ≠ 0 := by simpa using hne hw 0
    change F (w + 1) - F 1 * Complex.Gamma (w + 1) = w * (F w - F 1 * Complex.Gamma w)
    rw [hrec w hw, Complex.Gamma_add_one w hw0]
    ring
  · rw [Complex.Gamma_one, mul_one, sub_self]
  · have h2 : ‖Complex.Gamma w‖ ≤ C := (norm_cGamma_le (by linarith)).trans
      ((Real.le_norm_self _).trans (hC w.re ⟨hw1, hw2.le⟩))
    refine (norm_sub_le _ _).trans (add_le_add (hM w hw1 hw2) ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

end Math3.N23
