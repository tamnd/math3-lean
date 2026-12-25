/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Math3.N5.Ch07ArgumentPrinciple

/-!
# N5 Chapter 8: Harmonic Functions

The statements of Chapter 8 of N5 Complex Analysis. A harmonic function on an open set `U` is a
function `u : ℂ → ℝ` with Mathlib's `InnerProductSpace.HarmonicOnNhd u U`: it is `C²` near each
point of `U`, and its Laplacian is `0` there. The circle average `(2π)⁻¹ ∫_0^{2π} u(a + re^{it}) dt`
is Mathlib's `Real.circleAverage u a r`.

These statements are not stated here: parts 2 and 3 of `prop:harm-kernel-properties`, the
Dirichlet problem in the disc `thm:harm-dirichlet-disc`, Harnack's principle
`thm:harm-harnack-principle`, the converse of the mean value theorem
`thm:harm-mean-value-converse`, the reflection principle `thm:harm-schwarz-reflection`, and the
Dirichlet problem in the half plane `prop:harm-half-plane`.
-/

namespace Math3.N5

open Set Metric InnerProductSpace

/-! ### Harmonic functions and holomorphic functions -/

/-- A harmonic function `v` on an open set `U` is a harmonic conjugate of the harmonic function
`u` when `u + iv` is holomorphic on `U`. -/
@[book "def:harm-conjugate"]
def IsHarmonicConjugateBook (u v : ℂ → ℝ) (U : Set ℂ) : Prop :=
  HarmonicOnNhd u U ∧ HarmonicOnNhd v U ∧
    DifferentiableOn ℂ (fun z => (u z : ℂ) + v z * Complex.I) U

/-- **Theorem (real and imaginary parts).** Let `f = u + iv` be holomorphic on an open set `U`.
Then `u` and `v` are harmonic on `U`, and `v` is a harmonic conjugate of `u`.

In Lean: Mathlib's `AnalyticAt.harmonicAt_re` and `AnalyticAt.harmonicAt_im`. The statement that
`-u` is a harmonic conjugate of `v` is the same theorem for `-if`. -/
@[book "thm:harm-real-part"]
theorem harmonic_re_im {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    IsHarmonicConjugateBook (fun z => (f z).re) (fun z => (f z).im) U :=
  ⟨fun z hz => (hf.analyticOnNhd hU z hz).harmonicAt_re,
    fun z hz => (hf.analyticOnNhd hU z hz).harmonicAt_im,
    hf.congr fun z _ => Complex.re_add_im (f z)⟩

/-- **Theorem (existence of a harmonic conjugate).** Let `u` be harmonic on a disc `D(a, R)`.
Then `u = Re f` on the disc for a holomorphic function `f`.

In Lean: Mathlib's `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`. The set is a
disc, which is the case that Mathlib proves.

Partial: The case of a general simply connected region, and the uniqueness of `f` up to an imaginary
constant, are left out. -/
theorem harmonic_conjugate_exists {u : ℂ → ℝ} {a : ℂ} {R : ℝ}
    (hu : HarmonicOnNhd u (ball a R)) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball a R) ∧ EqOn (fun z => (f z).re) u (ball a R) :=
  hu.exists_analyticOnNhd_ball_re_eq

/-! ### The mean value property -/

/-- A continuous function `u` on an open set `U` has the mean value property when each `a ∈ U`
has a radius `ρ > 0` with `u(a) = (2π)⁻¹ ∫_0^{2π} u(a + re^{it}) dt` for `0 < r < ρ`. -/
@[book "def:harm-mean-value-property"]
def HasMeanValuePropertyBook (u : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ContinuousOn u U ∧ ∀ a ∈ U, ∃ ρ > 0, ∀ r, 0 < r → r < ρ → u a = Real.circleAverage u a r

/-- **Theorem (mean value theorem for harmonic functions).** Let `u` be harmonic on a
neighbourhood of the closed disc `D̄(a, r)`. Then `u(a) = (2π)⁻¹ ∫_0^{2π} u(a + re^{it}) dt`.

In Lean: Mathlib's `InnerProductSpace.HarmonicOnNhd.circleAverage_eq`. -/
@[book "thm:harm-mean-value"]
theorem harmonic_mean_value {u : ℂ → ℝ} {a : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hu : HarmonicOnNhd u (closedBall a r)) : u a = Real.circleAverage u a r := by
  rw [← abs_of_nonneg hr] at hu
  exact hu.circleAverage_eq.symm

/-- The Dirichlet problem for a bounded region `U` and a function `g` on `∂U` asks for a
function `u` that is continuous on `Ū`, harmonic on `U`, and equal to `g` on `∂U`. -/
@[book "def:harm-dirichlet-problem"]
def IsDirichletSolutionBook (U : Set ℂ) (g u : ℂ → ℝ) : Prop :=
  ContinuousOn u (closure U) ∧ HarmonicOnNhd u U ∧ EqOn u g (frontier U)

/-! ### The Poisson kernel -/

/-- The Poisson kernel `P_r(t) = (1 - r²) / (1 - 2r cos t + r²)` for `0 ≤ r < 1`. -/
@[book "def:harm-poisson-kernel"]
noncomputable def poissonKernelBook (r t : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos t + r ^ 2)

/-- **Proposition (properties of the kernel), part 1.** For `0 ≤ r < 1`, `P_r(t) > 0`,
`P_r(-t) = P_r(t)`, and `(1 - r)/(1 + r) ≤ P_r(t) ≤ (1 + r)/(1 - r)`.

Partial: Part 2, that the mean of `P_r` is `1`, and part 3, that `P_r(t) → 0` uniformly for
`δ ≤ |t| ≤ π` as `r → 1`, are left out. -/
theorem poissonKernel_properties {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    0 < poissonKernelBook r t ∧ poissonKernelBook r (-t) = poissonKernelBook r t ∧
      (1 - r) / (1 + r) ≤ poissonKernelBook r t ∧ poissonKernelBook r t ≤ (1 + r) / (1 - r) := by
  have hc1 := Real.neg_one_le_cos t
  have hc2 := Real.cos_le_one t
  have h1r : 0 < 1 - r := by linarith
  have hD : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos t + r ^ 2 := by
    nlinarith [mul_nonneg hr0 (sub_nonneg.2 hc2)]
  have hD' : 1 - 2 * r * Real.cos t + r ^ 2 ≤ (1 + r) ^ 2 := by
    nlinarith [mul_nonneg hr0 (by linarith : 0 ≤ 1 + Real.cos t)]
  have hDpos : 0 < 1 - 2 * r * Real.cos t + r ^ 2 := lt_of_lt_of_le (by positivity) hD
  have hN : 0 < 1 - r ^ 2 := by nlinarith
  refine ⟨div_pos hN hDpos, by rw [poissonKernelBook, poissonKernelBook, Real.cos_neg], ?_, ?_⟩
  · rw [poissonKernelBook, div_le_div_iff₀ (by linarith) hDpos]
    nlinarith [mul_le_mul_of_nonneg_left hD' h1r.le]
  · rw [poissonKernelBook, div_le_div_iff₀ hDpos h1r]
    nlinarith [mul_le_mul_of_nonneg_left hD (by linarith : (0 : ℝ) ≤ 1 + r)]

/-- **Theorem (Poisson formula).** Let `u` be harmonic on a neighbourhood of the closed disc
`D̄(c, R)`. Then `u(w)` is the circle average of `P · u` over `C(c, R)` for each `w` in the disc,
with the Poisson kernel `P`.

In Lean: Mathlib's `InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul`, with
Mathlib's kernel `poissonKernel c w z = (|z - c|² - |w - c|²) / |z - w|²`. For `c = 0`, `R = 1`,
`w = re^{iθ}` and `z = e^{it}` this is `P_r(θ - t)`. -/
@[book "thm:harm-poisson-formula"]
theorem poisson_formula {u : ℂ → ℝ} {c w : ℂ} {R : ℝ}
    (hu : HarmonicOnNhd u (closedBall c R)) (hw : w ∈ ball c R) :
    Real.circleAverage (poissonKernel c w • u) c R = u w :=
  hu.circleAverage_poissonKernel_smul hw

/-- The Poisson integral `P[g](re^{iθ}) = (2π)⁻¹ ∫_0^{2π} P_r(θ - t) g(t) dt` of a function `g`
with the period `2π`, as a function of `r` and `θ`. -/
@[book "def:harm-poisson-integral"]
noncomputable def poissonIntegralBook (g : ℝ → ℝ) (r θ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t in 0..2 * Real.pi, poissonKernelBook r (θ - t) * g t

/-- The complex potential `Φ = φ + iψ` of a flow with the velocity potential `φ` and the stream
function `ψ`, a harmonic conjugate of `φ`. -/
@[book "def:harm-complex-potential"]
noncomputable def complexPotentialBook (φ ψ : ℂ → ℝ) : ℂ → ℂ :=
  fun z => φ z + ψ z * Complex.I

/-! ### The maximum principle -/

section MaximumPrinciple

open Filter Topology

/-- A harmonic function on a disc `D(b, ε)` with a local maximum at `b` is constant near `b`. -/
theorem harmonic_eventually_eq_of_isLocalMax {u : ℂ → ℝ} {b : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hu : HarmonicOnNhd u (ball b ε)) (hb : IsLocalMax u b) : ∀ᶠ z in 𝓝 b, u z = u b := by
  obtain ⟨F, hF, hFu⟩ := hu.exists_analyticOnNhd_ball_re_eq
  have hball : ∀ᶠ z in 𝓝 b, z ∈ ball b ε := ball_mem_nhds b hε
  have hd : ∀ᶠ z in 𝓝 b, DifferentiableAt ℂ (fun z => Complex.exp (F z)) z :=
    hball.mono fun z hz => (hF z hz).differentiableAt.cexp
  have hmax : IsLocalMax (norm ∘ fun z => Complex.exp (F z)) b := by
    refine Filter.Eventually.mono (Filter.Eventually.and hb hball) fun z hz => ?_
    have e1 : (F z).re = u z := hFu hz.2
    have e2 : (F b).re = u b := hFu (mem_ball_self hε)
    simp only [Function.comp_apply, Complex.norm_exp]
    rw [e1, e2]
    exact Real.exp_le_exp.2 hz.1
  filter_upwards [Complex.eventually_eq_of_isLocalMax_norm hd hmax, hball] with z hz hzb
  have h1 : Real.exp (F z).re = Real.exp (F b).re := by
    rw [← Complex.norm_exp, ← Complex.norm_exp, hz]
  rw [← hFu hzb, ← hFu (mem_ball_self hε)]
  exact Real.exp_injective h1

/-- A harmonic function on a region `U` with a local maximum at a point `a ∈ U` is constant on
`U`. -/
theorem harmonic_constant_of_isLocalMax {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hu : HarmonicOnNhd u U) {a : ℂ} (ha : a ∈ U)
    (hmax : IsLocalMax u a) : ∀ z ∈ U, u z = u a := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU a ha
  have hloc := harmonic_eventually_eq_of_isLocalMax hε (fun z hz => hu z (hεU hz)) hmax
  have han : AnalyticOnNhd ℝ u U := fun z hz => HarmonicAt.analyticAt (hu z hz)
  exact fun z hz => han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc ha hloc hz

/-- A harmonic function on a bounded region `U` that is continuous on `Ū` takes its maximum over
`Ū` at a point of `∂U`. -/
theorem exists_isMaxOn_frontier_of_harmonic {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hc : IsConnected U) (hu : HarmonicOnNhd u U) (hb : Bornology.IsBounded U)
    (hcont : ContinuousOn u (closure U)) : ∃ b ∈ frontier U, IsMaxOn u (closure U) b := by
  obtain ⟨b, hb', hmax⟩ := hb.isCompact_closure.exists_isMaxOn hc.nonempty.closure hcont
  by_cases hbf : b ∈ frontier U
  · exact ⟨b, hbf, hmax⟩
  have hbU : b ∈ U := by
    rw [hU.frontier_eq] at hbf
    by_contra h
    exact hbf ⟨hb', h⟩
  have hloc : IsLocalMax u b :=
    Filter.mem_of_superset (hU.mem_nhds hbU) fun z hz => isMaxOn_iff.1 hmax z (subset_closure hz)
  have hconst := harmonic_constant_of_isLocalMax hU hc.isPreconnected hu hbU hloc
  have hcl : EqOn u (fun _ => u b) (closure U) :=
    Set.EqOn.of_subset_closure hconst hcont continuousOn_const subset_closure subset_rfl
  have hne : U ≠ univ := fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)
  obtain ⟨z, hz⟩ := nonempty_frontier_iff.2 ⟨hc.nonempty, hne⟩
  refine ⟨z, hz, isMaxOn_iff.2 fun w hw => ?_⟩
  rw [hcl (frontier_subset_closure hz)]
  exact isMaxOn_iff.1 hmax w hw

/-- **Theorem (maximum principle).** Let `U` be a region and `u` harmonic on `U`.
1. If `u` has a local maximum or a local minimum at a point of `U`, then `u` is constant on `U`.
2. If `U` is bounded and `u` extends to a continuous function on `Ū`, then `u` takes its maximum
   and its minimum over `Ū` at points of the boundary `∂U`.

In Lean: a region is an open connected set, and in part 2 `u` is continuous on `Ū`. -/
@[book "thm:harm-maximum"]
theorem harmonic_maximum {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hc : IsConnected U)
    (hu : HarmonicOnNhd u U) :
    (∀ a ∈ U, IsLocalMax u a ∨ IsLocalMin u a → ∀ z ∈ U, u z = u a) ∧
      (Bornology.IsBounded U → ContinuousOn u (closure U) →
        (∃ b ∈ frontier U, IsMaxOn u (closure U) b) ∧
          ∃ b ∈ frontier U, IsMinOn u (closure U) b) := by
  refine ⟨fun a ha h => ?_, fun hb hcont => ⟨exists_isMaxOn_frontier_of_harmonic hU hc hu hb hcont,
    ?_⟩⟩
  · rcases h with h | h
    · exact harmonic_constant_of_isLocalMax hU hc.isPreconnected hu ha h
    · intro z hz
      have := harmonic_constant_of_isLocalMax hU hc.isPreconnected hu.neg ha h.neg z hz
      simpa using this
  · obtain ⟨b, hbf, hmax⟩ := exists_isMaxOn_frontier_of_harmonic hU hc hu.neg hb hcont.neg
    refine ⟨b, hbf, isMinOn_iff.2 fun w hw => ?_⟩
    have := isMaxOn_iff.1 hmax w hw
    simp only [Pi.neg_apply, neg_le_neg_iff] at this
    exact this

/-- **Corollary (uniqueness for the Dirichlet problem).** The Dirichlet problem for a bounded
region has at most one solution.

In Lean: two solutions agree on `Ū`. -/
@[book "cor:harm-uniqueness"]
theorem dirichlet_unique {U : Set ℂ} {g u₁ u₂ : ℂ → ℝ} (hU : IsOpen U) (hc : IsConnected U)
    (hb : Bornology.IsBounded U) (h₁ : IsDirichletSolutionBook U g u₁)
    (h₂ : IsDirichletSolutionBook U g u₂) : EqOn u₁ u₂ (closure U) := by
  obtain ⟨b, hbf, hmax⟩ :=
    exists_isMaxOn_frontier_of_harmonic hU hc (h₁.2.1.sub h₂.2.1) hb (h₁.1.sub h₂.1)
  obtain ⟨b', hbf', hmax'⟩ :=
    exists_isMaxOn_frontier_of_harmonic hU hc (h₂.2.1.sub h₁.2.1) hb (h₂.1.sub h₁.1)
  intro z hz
  have e1 := isMaxOn_iff.1 hmax z hz
  have e2 := isMaxOn_iff.1 hmax' z hz
  have f1 := h₁.2.2 hbf
  have f2 := h₂.2.2 hbf
  have f3 := h₁.2.2 hbf'
  have f4 := h₂.2.2 hbf'
  simp only [Pi.sub_apply] at e1 e2
  linarith

end MaximumPrinciple

/-! ### Harnack's inequality -/

section Harnack

open Filter Topology

/-- **Theorem (Harnack's inequality).** Let `u` be harmonic on `D(a, R)` with `u ≥ 0`. Then for
`|z - a| = r < R`, `(R - r)/(R + r) u(a) ≤ u(z) ≤ (R + r)/(R - r) u(a)`. -/
@[book "thm:harm-harnack"]
theorem harnack_inequality {u : ℂ → ℝ} {a z : ℂ} {R : ℝ} (hu : HarmonicOnNhd u (ball a R))
    (hpos : ∀ w ∈ ball a R, 0 ≤ u w) (hz : z ∈ ball a R) :
    (R - ‖z - a‖) / (R + ‖z - a‖) * u a ≤ u z ∧
      u z ≤ (R + ‖z - a‖) / (R - ‖z - a‖) * u a := by
  set r := ‖z - a‖ with hr
  have hrR : r < R := mem_ball_iff_norm.1 hz
  have hr0 : 0 ≤ r := norm_nonneg _
  have key : ∀ ρ ∈ Ioo r R,
      (ρ - r) / (ρ + r) * u a ≤ u z ∧ u z ≤ (ρ + r) / (ρ - r) * u a := by
    rintro ρ ⟨hrρ, hρR⟩
    have hρ0 : 0 < ρ := hr0.trans_lt hrρ
    have hcb : closedBall a ρ ⊆ ball a R := closedBall_subset_ball hρR
    have hh : HarmonicOnNhd u (closedBall a ρ) := fun x hx => hu x (hcb hx)
    have hzρ : z ∈ ball a ρ := mem_ball_iff_norm.2 hrρ
    have hP := hh.circleAverage_re_herglotzRieszKernel_smul hzρ
    have hM : Real.circleAverage u a ρ = u a := (harmonic_mean_value hρ0.le hh).symm
    have hsρ : sphere a |ρ| = sphere a ρ := by rw [abs_of_pos hρ0]
    have hsph : sphere a |ρ| ⊆ ball a R := hsρ ▸ sphere_subset_closedBall.trans hcb
    have hcu : ContinuousOn u (sphere a |ρ|) := fun x hx =>
      (hu x (hsph hx)).1.continuousAt.continuousWithinAt
    have hzs : z ∉ sphere a |ρ| := by
      rw [hsρ, mem_sphere_iff_norm]
      exact hrρ.ne
    have hcK : ContinuousOn (Complex.re ∘ herglotzRieszKernel a z) (sphere a |ρ|) :=
      Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hzs)
    have hi1 : CircleIntegrable ((Complex.re ∘ herglotzRieszKernel a z) • u) a ρ :=
      (hcK.smul hcu).circleIntegrable'
    constructor
    · have hle : Real.circleAverage (fun x => ((ρ - r) / (ρ + r)) • u x) a ρ ≤
          Real.circleAverage ((Complex.re ∘ herglotzRieszKernel a z) • u) a ρ := by
        refine Real.circleAverage_mono ?_ hi1 fun x hx => ?_
        · exact (hcu.const_smul ((ρ - r) / (ρ + r))).circleIntegrable'
        have hk := le_re_herglotzRieszKernel (hsρ ▸ hx) hzρ
        rw [← herglotzRieszKernel_def] at hk
        exact mul_le_mul_of_nonneg_right hk (hpos x (hsph hx))
      rwa [Real.circleAverage_fun_smul, hM, hP, smul_eq_mul] at hle
    · have hle : Real.circleAverage ((Complex.re ∘ herglotzRieszKernel a z) • u) a ρ ≤
          Real.circleAverage (fun x => ((ρ + r) / (ρ - r)) • u x) a ρ := by
        refine Real.circleAverage_mono hi1 ?_ fun x hx => ?_
        · exact (hcu.const_smul ((ρ + r) / (ρ - r))).circleIntegrable'
        have hk := re_herglotzRieszKernel_le (hsρ ▸ hx) hzρ
        rw [← herglotzRieszKernel_def] at hk
        exact mul_le_mul_of_nonneg_right hk (hpos x (hsph hx))
      rwa [Real.circleAverage_fun_smul, hM, hP, smul_eq_mul] at hle
  have hT : Tendsto (fun ρ : ℝ => ρ) (𝓝[<] R) (𝓝 R) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ρ in 𝓝[<] R, ρ ∈ Ioo r R := Ioo_mem_nhdsLT hrR
  have hRr : R - r ≠ 0 := (sub_pos.2 hrR).ne'
  have hRr' : R + r ≠ 0 := (by linarith : 0 < R + r).ne'
  constructor
  · refine le_of_tendsto
      (((hT.sub tendsto_const_nhds).div (hT.add tendsto_const_nhds) hRr').mul_const (u a)) ?_
    filter_upwards [hev] with ρ hρ using (key ρ hρ).1
  · refine ge_of_tendsto
      (((hT.add tendsto_const_nhds).div (hT.sub tendsto_const_nhds) hRr).mul_const (u a)) ?_
    filter_upwards [hev] with ρ hρ using (key ρ hρ).2

end Harnack

/-! ### Liouville's theorem for harmonic functions -/

/-- A harmonic function on `ℂ` that is bounded below is constant. -/
theorem harmonic_liouville_of_bddBelow {u : ℂ → ℝ} (hu : HarmonicOnNhd u univ)
    (hb : BddBelow (range u)) (z w : ℂ) : u z = u w := by
  obtain ⟨c, hc⟩ := hb
  obtain ⟨F, hF, hFu⟩ := hu.exists_analyticOnNhd_univ_re_eq
  have hd : Differentiable ℂ fun z => Complex.exp (-F z) :=
    fun z => (hF z (mem_univ z)).differentiableAt.neg.cexp
  have hre : ∀ z, (F z).re = u z := fun z => congrFun hFu z
  have hbd : ∀ z, ‖Complex.exp (-F z)‖ ≤ Real.exp (-c) := fun z => by
    rw [Complex.norm_exp, Complex.neg_re, hre]
    exact Real.exp_le_exp.2 (neg_le_neg (hc ⟨z, rfl⟩))
  have h := congrArg norm (liouville hd hbd z w)
  simp only [Complex.norm_exp, Complex.neg_re, hre] at h
  linarith [Real.exp_injective h]

/-- **Corollary (Liouville's theorem for harmonic functions).** A harmonic function on `ℂ` that
is bounded below is constant. So is a harmonic function on `ℂ` that is bounded above. -/
@[book "cor:harm-liouville"]
theorem harmonic_liouville {u : ℂ → ℝ} (hu : HarmonicOnNhd u univ)
    (hb : BddBelow (range u) ∨ BddAbove (range u)) (z w : ℂ) : u z = u w := by
  rcases hb with hb | ⟨c, hc⟩
  · exact harmonic_liouville_of_bddBelow hu hb z w
  · have hb' : BddBelow (range (-u)) := ⟨-c, by
      rintro _ ⟨y, rfl⟩
      exact neg_le_neg (hc ⟨y, rfl⟩)⟩
    have := harmonic_liouville_of_bddBelow hu.neg hb' z w
    simpa using this

/-! ### Schwarz's formula -/

/-- **Proposition (Schwarz's formula).** Let `f` be holomorphic on an open set that contains
`𝔻̄`, and let `u = Re f`. Then for `z ∈ 𝔻`
`f(z) = (2π)⁻¹ ∫_0^{2π} (e^{it} + z)/(e^{it} - z) u(e^{it}) dt + i Im f(0)`.

In Lean: the integral is Mathlib's circle average over `C(0, 1)`, and the kernel is Mathlib's
`herglotzRieszKernel 0 z ζ = (ζ + z)/(ζ - z)`. -/
@[book "prop:harm-schwarz-formula"]
theorem schwarz_formula {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : closedBall (0 : ℂ) 1 ⊆ U) (hf : DifferentiableOn ℂ f U) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    f z = Real.circleAverage (fun ζ => herglotzRieszKernel 0 z ζ • ((f ζ).re : ℂ)) 0 1 +
      (f 0).im * Complex.I := by
  set u : ℂ → ℝ := fun ζ => (f ζ).re with hu
  set H : ℂ → ℂ := fun w =>
    Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • (u ζ : ℂ)) 0 1 with hH
  have hfa : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hharm : HarmonicOnNhd u (closedBall 0 1) := fun x hx => (hfa x (hsub hx)).harmonicAt_re
  have hs1 : sphere (0 : ℂ) |1| ⊆ U := by
    rw [abs_one]
    exact sphere_subset_closedBall.trans hsub
  have hcu : ContinuousOn u (sphere 0 |1|) :=
    Complex.continuous_re.comp_continuousOn (hf.continuousOn.mono hs1)
  have hiu : CircleIntegrable u 0 1 := hcu.circleIntegrable'
  have hiu' : CircleIntegrable (fun ζ => (u ζ : ℂ)) 0 1 :=
    (Complex.continuous_ofReal.comp_continuousOn hcu).circleIntegrable'
  have hball : ball (0 : ℂ) 1 ⊆ (sphere 0 |1|)ᶜ := by
    intro w hw hws
    rw [abs_one, mem_sphere] at hws
    rw [mem_ball] at hw
    linarith
  have hHd : DifferentiableOn ℂ H (ball 0 1) :=
    (differentiableOn_circleAverage_herglotzRieszKernel_smul hiu').mono hball
  have hre : ∀ w ∈ ball (0 : ℂ) 1, (H w).re = u w := fun w hw =>
    (re_circleAverage_herglotzRieszKernel_smul hiu (hball hw)).trans
      (hharm.circleAverage_re_herglotzRieszKernel_smul hw)
  set g : ℂ → ℂ := fun w => f w - H w with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (hf.mono (ball_subset_closedBall.trans hsub)).sub hHd
  have hgre : ∀ w ∈ ball (0 : ℂ) 1, (g w).re = 0 := fun w hw => by
    simp only [hg, Complex.sub_re, hre w hw, hu, sub_self]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨c, hc⟩ : ∃ c, ∀ w ∈ ball (0 : ℂ) 1, g w = c := by
    by_contra hne
    have ho := open_mapping isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hgd hne
      subset_rfl isOpen_ball
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 ho (g 0) ⟨0, h0, rfl⟩
    obtain ⟨w, hw, hgw⟩ := hεs (show g 0 + ((ε / 2 : ℝ) : ℂ) ∈ ball (g 0) ε by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε)
    have := congrArg Complex.re hgw
    rw [hgre w hw, Complex.add_re, hgre 0 h0, Complex.ofReal_re] at this
    linarith
  have heq : EqOn (fun ζ => herglotzRieszKernel 0 0 ζ • (u ζ : ℂ)) (Complex.ofRealCLM ∘ u)
      (sphere 0 |1|) := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := ne_of_mem_sphere hζ (by norm_num)
    simp [herglotzRieszKernel_def, hζ0]
  have hH0' : H 0 = Complex.ofRealCLM (Real.circleAverage u 0 1) :=
    (Real.circleAverage_congr_sphere heq).trans (Complex.ofRealCLM.circleAverage_comp_comm hiu)
  have hH0 : (H 0).im = 0 := by
    rw [hH0', Complex.ofRealCLM_apply, Complex.ofReal_im]
  have hg0 : g 0 = (f 0).im * Complex.I := by
    apply Complex.ext
    · simp [hgre 0 h0]
    · simp [hg, hH0]
  calc f z = H z + g z := by
        simp only [hg]
        ring
    _ = H z + (f 0).im * Complex.I := by rw [hc z hz, ← hc 0 h0, hg0]

end Math3.N5
