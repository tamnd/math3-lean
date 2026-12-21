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

These statements are not stated here: the maximum principle `thm:harm-maximum`, the uniqueness for
the Dirichlet problem `cor:harm-uniqueness`, parts 2 and 3 of `prop:harm-kernel-properties`, the
Dirichlet problem in the disc `thm:harm-dirichlet-disc`, Schwarz's formula
`prop:harm-schwarz-formula`, Harnack's inequality `thm:harm-harnack` and principle
`thm:harm-harnack-principle`, Liouville's theorem for harmonic functions `cor:harm-liouville`,
the converse of the mean value theorem `thm:harm-mean-value-converse`, the reflection principle
`thm:harm-schwarz-reflection`, and the Dirichlet problem in the half plane `prop:harm-half-plane`.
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

In Lean: Mathlib's `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`. The book
states it on a simply connected region, and the disc is the case that Mathlib proves. The
uniqueness of `f` up to an imaginary constant is not stated here. -/
@[book "thm:harm-conjugate-exists"]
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

The integral and the limit of parts 2 and 3 are not stated here. -/
@[book "prop:harm-kernel-properties"]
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

end Math3.N5
