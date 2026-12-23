/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Math3.N5.Ch05Laurent

/-!
# N5 Chapter 6: The Residue Theorem

The statements of Chapter 6 of N5 Complex Analysis. The residue is the Laurent coefficient
`c₋₁` of Chapter 5, that is the circle integral of `f` divided by `2πi`. The upper half circle
`S_R` is the curve `circleMap 0 R` on `[0, π]`.

These statements are not stated here: the residues at poles of higher order `prop:res-higher-pole`,
the residue theorem `thm:res-residue-theorem`, the sum of all residues `thm:res-sphere-sum`, the
trigonometric integrals `prop:res-trigonometric`, the integrals of rational functions
`prop:res-rational`, the Dirichlet integral `prop:res-dirichlet-integral`, the beta integral
`prop:res-keyhole`, the sums by residues `thm:res-series-sum`, and the Fresnel integrals
`prop:res-fresnel`.
-/

namespace Math3.N5

open Set Filter Topology MeasureTheory

/-! ### Residues -/

/-- The residue `Res(f, a)` is the Laurent coefficient `c₋₁` of `f` at `a`. For each `ρ` with
`0 < ρ < r` it is `(2πi)⁻¹ ∮_{C(a, ρ)} f(z) dz`, see `residueBook_eq`. -/
@[book "def:res-residue"]
noncomputable def residueBook (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) : ℂ :=
  laurentCoeffBook f a ρ (-1)

/-- The residue is the circle integral of `f` divided by `2πi`. -/
theorem residueBook_eq (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) :
    residueBook f a ρ = (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(a, ρ), f z := by
  rw [residueBook, laurentCoeffBook, neg_add_cancel]
  simp only [zpow_zero, div_one]

/-- The residue at `∞` of a function `f` holomorphic on `|z| > R` is
`Res(f, ∞) = -(2πi)⁻¹ ∮_{C(0, ρ)} f(z) dz` for `ρ > R`. -/
@[book "def:res-residue-infinity"]
noncomputable def residueInftyBook (f : ℂ → ℂ) (ρ : ℝ) : ℂ :=
  -((2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, ρ), f z)

/-! ### Real integrals -/

/-- **Proposition (the integral over a large half circle).** Let `|f| ≤ M(R)` on the upper half
circle `S_R` for all large `R`, and let `R M(R) → 0` as `R → ∞`. Then `∫_{S_R} f(z) dz → 0`.

In Lean: the bound `|∫_{S_R} f| ≤ π R M(R)` with Mathlib's
`intervalIntegral.norm_integral_le_of_norm_le_const`. -/
@[book "prop:res-arc-estimate"]
theorem arc_estimate {f : ℂ → ℂ} {M : ℝ → ℝ}
    (hM : ∀ᶠ R in atTop, ∀ t ∈ Icc 0 Real.pi, ‖f (circleMap 0 R t)‖ ≤ M R)
    (hlim : Tendsto (fun R => R * M R) atTop (𝓝 0)) :
    Tendsto (fun R => contourIntegralBook f (circleMap 0 R) 0 Real.pi) atTop (𝓝 0) := by
  have hb : ∀ᶠ R in atTop,
      ‖contourIntegralBook f (circleMap 0 R) 0 Real.pi‖ ≤ Real.pi * (R * M R) := by
    filter_upwards [hM, eventually_ge_atTop 0] with R hR hR0
    unfold contourIntegralBook
    calc ‖∫ t in (0 : ℝ)..Real.pi, deriv (circleMap 0 R) t • f (circleMap 0 R t)‖
        ≤ R * M R * |Real.pi - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
          rw [uIoc_of_le Real.pi_pos.le] at ht
          rw [deriv_circleMap, norm_smul, norm_mul, norm_circleMap_zero, Complex.norm_I,
            mul_one, abs_of_nonneg hR0]
          exact mul_le_mul_of_nonneg_left (hR t (Ioc_subset_Icc_self ht)) hR0
      _ = Real.pi * (R * M R) := by
          rw [sub_zero, abs_of_pos Real.pi_pos]
          ring
  have hl : Tendsto (fun R => Real.pi * (R * M R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul Real.pi
  exact squeeze_zero_norm' hb hl

/-- A function `f` on `ℝ` has the principal value `I` on `ℝ` when `∫_{-R}^{R} f(x) dx → I` as
`R → ∞`. The principal value at a point `c` is `HasPrincipalValueAtBook`. -/
@[book "def:res-principal-value"]
def HasPrincipalValueBook (f : ℝ → ℂ) (I : ℂ) : Prop :=
  Tendsto (fun R => ∫ x in -R..R, f x) atTop (𝓝 I)

/-- A function `f` on `[a, b]` has the principal value `I` at `c ∈ (a, b)` when
`∫_a^{c - ε} f + ∫_{c + ε}^b f → I` as `ε → 0⁺`. -/
def HasPrincipalValueAtBook (f : ℝ → ℂ) (a b c : ℝ) (I : ℂ) : Prop :=
  Tendsto (fun ε => (∫ x in a..c - ε, f x) + ∫ x in c + ε..b, f x) (𝓝[>] 0) (𝓝 I)

/-- **Proposition (the Fourier transform of the Gaussian).** For each real `ξ`,
`∫ e^{-x²} e^{-iξx} dx = √π e^{-ξ²/4}`.

In Lean: Mathlib's `fourierIntegral_gaussian` with `b = 1` and `t = -ξ`. -/
@[book "prop:res-gaussian-fourier"]
theorem gaussian_fourier (ξ : ℝ) :
    ∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2) * Complex.exp (-Complex.I * ξ * x) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (-(ξ : ℂ) ^ 2 / 4) := by
  have h := fourierIntegral_gaussian (b := 1) (by simp) (-(ξ : ℂ))
  have hs : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  have hf : (fun x : ℝ => Complex.exp (-(x : ℂ) ^ 2) * Complex.exp (-Complex.I * ξ * x)) =
      fun x : ℝ => Complex.exp (Complex.I * -(ξ : ℂ) * x) * Complex.exp (-1 * (x : ℂ) ^ 2) := by
    funext x
    rw [mul_comm]
    congr 2 <;> ring
  rw [hf, h, hs, neg_sq, mul_one]

/-- **Proposition (the sum of the reciprocal squares).** `∑_{n ≥ 1} 1 / n² = π² / 6`.

In Lean: Mathlib's `hasSum_zeta_two`. The sum runs over all `n : ℕ`, and the term `n = 0` is
`1 / 0 = 0` in Lean. -/
@[book "prop:res-basel"]
theorem basel : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) :=
  hasSum_zeta_two

/-! ### Simple poles, small arcs and Jordan's lemma -/

section SimplePoles

open Metric

/-- If `f(z) = G(z)/(z - a)` on the circle `C(a, ρ)`, with `G` holomorphic on the closed disc
`D̄(a, ρ)`, then the residue of `f` on that circle is `G(a)`. -/
theorem residueBook_eq_of_sphere {f G : ℂ → ℂ} {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hG : DifferentiableOn ℂ G (closedBall a ρ)) (hfG : ∀ z ∈ sphere a ρ, f z = G z / (z - a)) :
    residueBook f a ρ = G a := by
  have hc : (∮ z in C(a, ρ), f z) = ∮ z in C(a, ρ), (z - a)⁻¹ • G z :=
    circleIntegral.integral_congr hρ.le fun z hz => by
      rw [hfG z hz, smul_eq_mul, div_eq_inv_mul]
  rw [residueBook_eq, hc, hG.circleIntegral_sub_inv_smul (mem_ball_self hρ), smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

/-- At a pole of order `1`, `f(z) = g(z)/(z - a)` near `a` with `g` analytic at `a`, and the
residue on each circle `C(a, ρ)` with `0 < ρ < r` is `g(a)`. -/
theorem exists_eq_residue_simple_pole {f : ℂ → ℂ} {a : ℂ} {r ρ : ℝ}
    (hd : DifferentiableOn ℂ f (ball a r \ {a})) (hm : MeromorphicAt f a)
    (ho : meromorphicOrderAt f a = -1) (hρ : 0 < ρ) (hρr : ρ < r) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ (∀ᶠ z in 𝓝[≠] a, f z = g z / (z - a)) ∧
      residueBook f a ρ = g a := by
  obtain ⟨g, hga, -, hfg⟩ := (meromorphicOrderAt_eq_int_iff hm).1 ho
  have hfg' : ∀ᶠ z in 𝓝[≠] a, f z = g z / (z - a) := by
    filter_upwards [hfg] with z hz
    rw [hz, zpow_neg_one, smul_eq_mul, div_eq_inv_mul]
  refine ⟨g, hga, hfg', ?_⟩
  set G : ℂ → ℂ := Function.update (fun z => (z - a) * f z) a (g a) with hG
  have hGg : G =ᶠ[𝓝 a] g := by
    filter_upwards [eventually_nhdsWithin_iff.1 hfg'] with z hz
    by_cases hza : z = a
    · subst hza
      simp [hG]
    · have hza' : z - a ≠ 0 := sub_ne_zero.2 hza
      rw [hG, Function.update_of_ne hza, hz hza]
      field_simp
  have hGd : DifferentiableOn ℂ G (closedBall a ρ) := by
    intro z hz
    by_cases hza : z = a
    · subst hza
      exact (hga.differentiableAt.congr_of_eventuallyEq hGg).differentiableWithinAt
    · have hzr : z ∈ ball a r \ {a} := ⟨closedBall_subset_ball hρr hz, hza⟩
      have hfz : DifferentiableAt ℂ f z :=
        hd.differentiableAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hzr)
      have hev : G =ᶠ[𝓝 z] fun w => (w - a) * f w := by
        filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hza] with w hw
        rw [hG, Function.update_of_ne hw]
      have hd' : DifferentiableAt ℂ (fun w => (w - a) * f w) z := by fun_prop
      exact (hd'.congr_of_eventuallyEq hev).differentiableWithinAt
  refine (residueBook_eq_of_sphere hρ hGd fun z hz => ?_).trans (by simp [hG])
  have hza : z ≠ a := ne_of_mem_sphere hz hρ.ne'
  have hza' : z - a ≠ 0 := sub_ne_zero.2 hza
  rw [hG, Function.update_of_ne hza]
  field_simp

/-- **Proposition (residues at simple poles).**
1. If `f` has a pole of order `1` at `a`, then `Res(f, a) = lim_{z → a} (z - a) f(z)`.
2. Let `g` and `h` be holomorphic near `a`, with `h(a) = 0` and `h'(a) ≠ 0`. Then
   `Res(g/h, a) = g(a)/h'(a)`.

In Lean: part 1. The function `f` is holomorphic on `D'(a, r)`, the pole of order `1` is the
order `-1` of Mathlib's `meromorphicOrderAt`, and the residue is taken on a circle `C(a, ρ)`
with `0 < ρ < r`. Part 2 is `residue_quotient`. -/
@[book "prop:res-simple-pole"]
theorem residue_simple_pole {f : ℂ → ℂ} {a : ℂ} {r ρ : ℝ}
    (hd : DifferentiableOn ℂ f (ball a r \ {a})) (hm : MeromorphicAt f a)
    (ho : meromorphicOrderAt f a = -1) (hρ : 0 < ρ) (hρr : ρ < r) :
    Tendsto (fun z => (z - a) * f z) (𝓝[≠] a) (𝓝 (residueBook f a ρ)) := by
  obtain ⟨g, hga, hfg, hres⟩ := exists_eq_residue_simple_pole hd hm ho hρ hρr
  rw [hres]
  refine (hga.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hfg, self_mem_nhdsWithin] with z hz hza
  have hza' : z - a ≠ 0 := sub_ne_zero.2 hza
  rw [hz]
  field_simp

/-- **Proposition (residues at simple poles), part 2.** Let `g` and `h` be holomorphic near `a`,
with `h(a) = 0` and `h'(a) ≠ 0`. Then `Res(g/h, a) = g(a)/h'(a)`.

In Lean: the residue is taken on the circles `C(a, ρ)` for all small `ρ > 0`. -/
@[book "prop:res-simple-pole"]
theorem residue_quotient {g h : ℂ → ℂ} {a : ℂ} (hg : AnalyticAt ℂ g a) (hh : AnalyticAt ℂ h a)
    (h0 : h a = 0) (h1 : deriv h a ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] 0, residueBook (fun z => g z / h z) a ρ = g a / deriv h a := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hg.eventually_analyticAt.and hh.eventually_analyticAt)
  set k := dslope h a with hk
  have hkd : DifferentiableOn ℂ k (ball a r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds a hr)).2
      fun z hz => (hball z hz).2.differentiableAt.differentiableWithinAt
  have hka : k a = deriv h a := dslope_same h a
  have hkc : ContinuousAt k a := hkd.continuousOn.continuousAt (ball_mem_nhds a hr)
  obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff_ball.1
    ((show ∀ᶠ z in 𝓝 a, z ∈ ball a r from ball_mem_nhds a hr).and
      (hkc.eventually_ne (hka ▸ h1)))
  filter_upwards [Ioo_mem_nhdsGT hr'] with ρ hρ
  have hsub : closedBall a ρ ⊆ ball a r' := closedBall_subset_ball hρ.2
  have hGd : DifferentiableOn ℂ (fun z => g z / k z) (closedBall a ρ) := by
    intro z hz
    obtain ⟨hzr, hkz⟩ := hball' z (hsub hz)
    exact ((hball z hzr).1.differentiableAt.div
      (hkd.differentiableAt (isOpen_ball.mem_nhds hzr)) hkz).differentiableWithinAt
  rw [residueBook_eq_of_sphere hρ.1 hGd fun z hz => ?_, hka]
  have hza : z - a ≠ 0 := sub_ne_zero.2 (ne_of_mem_sphere hz hρ.1.ne')
  have hkz : k z ≠ 0 := (hball' z (hsub (sphere_subset_closedBall hz))).2
  have hhz : h z = (z - a) * k z := by
    rw [hk, ← smul_eq_mul, sub_smul_dslope, h0, sub_zero]
  rw [hhz]
  field_simp

/-- **Lemma (a half circle around a simple pole).** Let `f` have a simple pole at `c` with the
residue `b`, and let `T_ε(t) = c + εe^{it}`, `0 ≤ t ≤ π`. Then `∫_{T_ε} f(z) dz → πib` as
`ε → 0`.

In Lean: `f` is holomorphic on `D'(c, r)`, the simple pole is the order `-1` of Mathlib's
`meromorphicOrderAt`, the residue `b` is taken on a circle `C(c, ρ)` with `0 < ρ < r`, and
`ε → 0` from the right. -/
@[book "lem:res-small-arc"]
theorem small_arc {f : ℂ → ℂ} {c : ℂ} {r ρ : ℝ} (hd : DifferentiableOn ℂ f (ball c r \ {c}))
    (hm : MeromorphicAt f c) (ho : meromorphicOrderAt f c = -1) (hρ : 0 < ρ) (hρr : ρ < r) :
    Tendsto (fun ε => contourIntegralBook f (circleMap c ε) 0 Real.pi) (𝓝[>] 0)
      (𝓝 (Real.pi * Complex.I * residueBook f c ρ)) := by
  obtain ⟨g, hga, hfg, hres⟩ := exists_eq_residue_simple_pole hd hm ho hρ hρr
  rw [hres]
  set k := dslope g c with hk
  set K := ‖k c‖ + 1 with hK
  have hkc : ContinuousAt k c := continuousAt_dslope_same.2 hga.differentiableAt
  have hev : ∀ᶠ z in 𝓝 c, (z ≠ c → f z = g c / (z - c) + k z) ∧ ‖k z‖ < K ∧ z ∈ ball c r := by
    refine ((eventually_nhdsWithin_iff.1 hfg).and
      ((hkc.norm.eventually (gt_mem_nhds (lt_add_one ‖k c‖))).and (ball_mem_nhds c
        (hρ.trans hρr)))).mono fun z ⟨hz1, hz2, hz3⟩ => ⟨fun hzc => ?_, hz2, hz3⟩
    have hzc' : z - c ≠ 0 := sub_ne_zero.2 hzc
    have hgz : g z = g c + (z - c) * k z := by
      rw [hk, ← smul_eq_mul, sub_smul_dslope]
      ring
    rw [hz1 hzc, hgz]
    field_simp
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hbound : ∀ ε ∈ Ioo 0 δ, ‖contourIntegralBook f (circleMap c ε) 0 Real.pi -
      Real.pi * Complex.I * g c‖ ≤ Real.pi * K * ε := by
    rintro ε ⟨hε, hεδ⟩
    have hz : ∀ t, circleMap c ε t ∈ ball c δ ∧ circleMap c ε t ≠ c := fun t =>
      ⟨sphere_subset_ball hεδ (circleMap_mem_sphere c hε.le t), circleMap_ne_center hε.ne'⟩
    have hΦ : ∀ t, deriv (circleMap c ε) t • f (circleMap c ε t) =
        Complex.I * g c + circleMap 0 ε t * Complex.I * k (circleMap c ε t) := by
      intro t
      have h0 : circleMap 0 ε t ≠ 0 := circleMap_ne_center hε.ne'
      rw [deriv_circleMap, smul_eq_mul, (hball _ (hz t).1).1 (hz t).2, circleMap_sub_center]
      field_simp
    have hfc : ContinuousOn f (ball c r \ {c}) := hd.continuousOn
    have hcont : Continuous fun t => deriv (circleMap c ε) t • f (circleMap c ε t) := by
      simp only [deriv_circleMap, smul_eq_mul]
      exact ((continuous_circleMap 0 ε).mul continuous_const).mul
        (hfc.comp_continuous (continuous_circleMap c ε) fun t => ⟨(hball _ (hz t).1).2.2, (hz t).2⟩)
    have hsub : contourIntegralBook f (circleMap c ε) 0 Real.pi - Real.pi * Complex.I * g c =
        ∫ t in (0 : ℝ)..Real.pi,
          (deriv (circleMap c ε) t • f (circleMap c ε t) - Complex.I * g c) := by
      rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, contourIntegralBook]
      simp only [sub_zero, Complex.real_smul]
      ring
    rw [hsub]
    calc ‖∫ t in (0 : ℝ)..Real.pi,
          (deriv (circleMap c ε) t • f (circleMap c ε t) - Complex.I * g c)‖
        ≤ ε * K * |Real.pi - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_
          rw [hΦ, add_sub_cancel_left, norm_mul, norm_mul, norm_circleMap_zero, Complex.norm_I,
            mul_one, abs_of_pos hε]
          exact mul_le_mul_of_nonneg_left (hball _ (hz t).1).2.1.le hε.le
      _ = Real.pi * K * ε := by
          rw [sub_zero, abs_of_pos Real.pi_pos]
          ring
  have hlim : Tendsto (fun ε : ℝ => Real.pi * K * ε) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := Real.pi * K)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  exact hbound ε hε

end SimplePoles

/-- Jordan's bound on one half circle: if `|f| ≤ M` on `S_R`, then
`|∫_{S_R} f(z) e^{iaz} dz| ≤ π M / a`. -/
theorem jordan_bound {f : ℂ → ℂ} {a R M : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hM : ∀ t ∈ Icc 0 Real.pi, ‖f (circleMap 0 R t)‖ ≤ M) :
    ‖contourIntegralBook (fun z => f z * Complex.exp (Complex.I * a * z)) (circleMap 0 R) 0
      Real.pi‖ ≤ Real.pi / a * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, Real.pi_pos.le⟩)
  set c := 2 * a * R / Real.pi with hc
  have hc0 : 0 < c := by positivity
  set B : ℝ → ℝ := fun t => R * M * (Real.exp (-c * t) + Real.exp (-c * (Real.pi - t))) with hB
  have hexp : ∀ t ∈ Icc 0 Real.pi, Real.exp (-(a * R * Real.sin t)) ≤
      Real.exp (-c * t) + Real.exp (-c * (Real.pi - t)) := by
    rintro t ⟨ht0, htπ⟩
    have hp := Real.pi_pos
    rcases le_total t (Real.pi / 2) with h | h
    · have hs := Real.mul_le_sin ht0 h
      have : -(a * R * Real.sin t) ≤ -c * t := by
        rw [hc]
        have : 2 * a * R / Real.pi * t = a * R * (2 / Real.pi * t) := by ring
        nlinarith [mul_pos ha hR]
      exact (Real.exp_le_exp.2 this).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hs := Real.mul_le_sin (sub_nonneg.2 htπ) (by linarith)
      rw [Real.sin_pi_sub] at hs
      have : -(a * R * Real.sin t) ≤ -c * (Real.pi - t) := by
        rw [hc]
        have : 2 * a * R / Real.pi * (Real.pi - t) = a * R * (2 / Real.pi * (Real.pi - t)) := by
          ring
        nlinarith [mul_pos ha hR]
      exact (Real.exp_le_exp.2 this).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hpt : ∀ t ∈ Icc 0 Real.pi, ‖deriv (circleMap 0 R) t •
      (f (circleMap 0 R t) * Complex.exp (Complex.I * a * circleMap 0 R t))‖ ≤ B t := by
    intro t ht
    have hre : (Complex.I * a * circleMap 0 R t).re = -(a * R * Real.sin t) := by
      simp [circleMap, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    rw [deriv_circleMap, norm_smul, norm_mul, norm_mul, norm_circleMap_zero, Complex.norm_I,
      Complex.norm_exp, hre, mul_one, abs_of_pos hR]
    simp only [hB]
    rw [mul_assoc R M]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hM t ht) (hexp t ht) (Real.exp_pos _).le hM0)
      hR.le
  have hF : ∀ t, HasDerivAt (fun t => R * M * ((Real.exp (-c * (Real.pi - t)) -
      Real.exp (-c * t)) / c)) (B t) t := by
    intro t
    have h1 : HasDerivAt (fun t => Real.exp (-c * t)) (Real.exp (-c * t) * (-c * 1)) t :=
      ((hasDerivAt_id t).const_mul (-c)).exp
    have h2 : HasDerivAt (fun t => Real.exp (-c * (Real.pi - t)))
        (Real.exp (-c * (Real.pi - t)) * (-c * (0 - 1))) t :=
      (((hasDerivAt_const t Real.pi).sub (hasDerivAt_id t)).const_mul (-c)).exp
    convert ((h2.sub h1).div_const c).const_mul (R * M) using 1
    rw [hB]
    field_simp
    ring
  have hBc : Continuous B := by
    rw [hB]
    fun_prop
  calc _ ≤ ∫ t in (0 : ℝ)..Real.pi, B t := by
        refine intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le
          (Eventually.of_forall fun t ht => hpt t (Ioc_subset_Icc_self ht))
          (hBc.intervalIntegrable _ _)
    _ = R * M * (2 * (1 - Real.exp (-c * Real.pi)) / c) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
          (hBc.intervalIntegrable _ _)]
        simp only [sub_self, mul_zero, sub_zero, Real.exp_zero]
        ring
    _ ≤ R * M * (2 / c) := by
        gcongr
        linarith [Real.exp_pos (-c * Real.pi)]
    _ = Real.pi / a * M := by
        rw [hc]
        field_simp

/-- **Theorem (Jordan's lemma).** Let `a > 0`, and let `f` be continuous on `S_R` with
`M(R) = max_{S_R} |f|`. Then `|∫_{S_R} f(z) e^{iaz} dz| ≤ (π/a) M(R)`. In particular, if
`M(R) → 0` as `R → ∞`, the integral tends to `0`.

In Lean: `M(R)` is any bound for `|f|` on `S_R`, for each `R > 0`, and `f` need not be
continuous. -/
@[book "thm:res-jordan-lemma"]
theorem jordan_lemma {f : ℂ → ℂ} {a : ℝ} {M : ℝ → ℝ} (ha : 0 < a)
    (hM : ∀ R > 0, ∀ t ∈ Icc 0 Real.pi, ‖f (circleMap 0 R t)‖ ≤ M R) :
    (∀ R > 0, ‖contourIntegralBook (fun z => f z * Complex.exp (Complex.I * a * z))
      (circleMap 0 R) 0 Real.pi‖ ≤ Real.pi / a * M R) ∧
    (Tendsto M atTop (𝓝 0) → Tendsto (fun R => contourIntegralBook
      (fun z => f z * Complex.exp (Complex.I * a * z)) (circleMap 0 R) 0 Real.pi) atTop
        (𝓝 0)) := by
  refine ⟨fun R hR => jordan_bound ha hR (hM R hR), fun hlim => ?_⟩
  have hl : Tendsto (fun R => Real.pi / a * M R) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (Real.pi / a)
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact jordan_bound ha hR (hM R hR)

theorem sq_norm_cos_book (x y : ℝ) :
    ‖Complex.cos (x + y * Complex.I)‖ ^ 2 = Real.cos x ^ 2 + Real.sinh y ^ 2 := by
  have h : Complex.cos (x + y * Complex.I) =
      ⟨Real.cos x * Real.cosh y, -(Real.sin x * Real.sinh y)⟩ := by
    rw [Complex.cos_add_mul_I]
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  rw [h, Complex.sq_norm, Complex.normSq_mk]
  linear_combination (Real.cos x) ^ 2 * Real.cosh_sq y + Real.sinh y ^ 2 * Real.sin_sq_add_cos_sq x

theorem sq_norm_sin_book (x y : ℝ) :
    ‖Complex.sin (x + y * Complex.I)‖ ^ 2 = Real.sin x ^ 2 + Real.sinh y ^ 2 := by
  have h : Complex.sin (x + y * Complex.I) =
      ⟨Real.sin x * Real.cosh y, Real.cos x * Real.sinh y⟩ := by
    rw [Complex.sin_add_mul_I]
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  rw [h, Complex.sq_norm, Complex.normSq_mk]
  linear_combination (Real.sin x) ^ 2 * Real.cosh_sq y + Real.sinh y ^ 2 * Real.sin_sq_add_cos_sq x

/-- The boundary `C_N^*` of the square with the vertices `(N + 1/2)(± 1 ± i)`. -/
def cotSquareBook (N : ℕ) : Set ℂ :=
  {z | (|z.re| = N + 1 / 2 ∧ |z.im| ≤ N + 1 / 2) ∨ (|z.im| = N + 1 / 2 ∧ |z.re| ≤ N + 1 / 2)}

/-- **Lemma (the cotangent on the squares).** For each `N ≥ 1` and `z ∈ C_N^*`,
`|cot πz| ≤ coth (π/2) < 2`.

In Lean: `coth` is written as the quotient of `Real.cosh` and `Real.sinh`, and `C_N^*` is the
boundary of the square with the vertices `(N + 1/2)(± 1 ± i)`. -/
@[book "lem:res-cot-bound"]
theorem cot_bound_book {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∈ cotSquareBook N) :
    ‖Complex.cot (Real.pi * z)‖ ≤ Real.cosh (Real.pi / 2) / Real.sinh (Real.pi / 2) ∧
      Real.cosh (Real.pi / 2) / Real.sinh (Real.pi / 2) < 2 := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sinh (Real.pi / 2) := Real.sinh_pos_iff.2 (by positivity)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · set x := Real.pi * z.re with hx
    set y := Real.pi * z.im with hy
    have hw : (Real.pi : ℂ) * z = x + y * Complex.I := by
      rw [hx, hy]
      push_cast
      linear_combination (Real.pi : ℂ) * (Complex.re_add_im z).symm
    have h1 := sq_norm_cos_book x y
    have h2 := sq_norm_sin_book x y
    have h3 : Real.cos x ^ 2 = 0 ∨ Real.sinh (Real.pi / 2) ^ 2 ≤ Real.sinh y ^ 2 := by
      rcases hz with ⟨hz, -⟩ | ⟨hz, -⟩
      · left
        have h4 : Real.cos |x| = 0 := by
          rw [hx, abs_mul, abs_of_pos hpi, hz, Real.cos_eq_zero_iff]
          exact ⟨N, by push_cast; ring⟩
        rw [← Real.cos_abs, h4]
        ring
      · right
        rw [sq_le_sq, Real.abs_sinh, Real.abs_sinh, Real.sinh_le_sinh, abs_of_pos (by positivity),
          hy, abs_mul, abs_of_pos hpi, hz]
        nlinarith
    have h5 := Real.cos_sq_add_sin_sq x
    have h6 := Real.cosh_sq (Real.pi / 2)
    have hs2 : 0 < Real.sinh (Real.pi / 2) ^ 2 := by positivity
    have hsin : 0 < ‖Complex.sin (x + y * Complex.I)‖ := by
      refine norm_pos_iff.2 fun h0 => ?_
      rw [h0, norm_zero] at h2
      rcases h3 with h3 | h3 <;> nlinarith [sq_nonneg (Real.sinh y), sq_nonneg (Real.sin x)]
    rw [hw, Complex.cot, norm_div, div_le_div_iff₀ hsin hs]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, h1, h2, h6]
    rcases h3 with h3 | h3
    · rw [h3] at h5 ⊢
      nlinarith [sq_nonneg (Real.sinh y), sq_nonneg (Real.sin x)]
    · nlinarith [sq_nonneg (Real.sin x), sq_nonneg (Real.cos x),
        mul_nonneg hs2.le (sq_nonneg (Real.sin x))]
  · rw [div_lt_iff₀ hs, Real.cosh_eq, Real.sinh_eq]
    have h1 : 3 * Real.exp (-(Real.pi / 2)) < Real.exp (Real.pi / 2) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), ← Real.exp_add,
        add_halves]
      linarith [Real.add_one_le_exp Real.pi, Real.pi_gt_three]
    linarith

end Math3.N5
