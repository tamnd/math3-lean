/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Math3.N5.Ch01Holomorphic

/-!
# N5 Chapter 2: Complex Power Series

The statements of Chapter 2 of N5 Complex Analysis. A power series `∑ aₙ (z - c)^n` with the
coefficients `a : ℕ → ℂ` is Mathlib's formal series `FormalMultilinearSeries.ofScalars ℂ a`, with
its radius of convergence `radius`. The exponential, the sine, the cosine, the principal logarithm
and the principal power are the functions `Complex.exp`, `Complex.sin`, `Complex.cos`,
`Complex.log` and `x ^ y` of Mathlib. A function analytic at a point is `AnalyticAt ℂ`.

These statements are not stated here: the formula of Cauchy and Hadamard
`thm:cps-cauchy-hadamard`, the radius of the derived series `lem:cps-derived-radius`, the formula
for the derivatives `cor:cps-smooth`, the second part of `thm:cps-branches` on two branches, the
circle without a logarithm `prop:cps-no-global-log`, the square root `prop:cps-sqrt`, and the
binomial series `prop:cps-binomial`.
-/

namespace Math3.N5

open Set Filter Topology

/-! ### Series of functions and power series -/

/-- **Proposition (Weierstrass M-test).** If `|fₙ(z)| ≤ Mₙ` on `E` and `∑ Mₙ < ∞`, then `∑ fₙ`
converges absolutely at each point of `E` and uniformly on `E`, and its sum is continuous on `E`
when each `fₙ` is.

In Lean: the uniform convergence is the one of the partial sums `∑_{n < N} fₙ` to the sum. The
bound of the remainder is not stated. -/
@[book "prop:cps-m-test"]
theorem weierstrass_m_test {f : ℕ → ℂ → ℂ} {M : ℕ → ℝ} {E : Set ℂ} (hM : Summable M)
    (hf : ∀ n, ∀ z ∈ E, ‖f n z‖ ≤ M n) :
    (∀ z ∈ E, Summable fun n => ‖f n z‖) ∧
      TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, f n z) (fun z => ∑' n, f n z) atTop E ∧
      ((∀ n, ContinuousOn (f n) E) → ContinuousOn (fun z => ∑' n, f n z) E) :=
  ⟨fun z hz => hM.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => hf n z hz,
    tendstoUniformlyOn_tsum_nat hM fun n z hz => hf n z hz,
    fun hc => continuousOn_tsum hc hM fun n z hz => hf n z hz⟩

/-- The disc of convergence of `∑ aₙ (z - c)^n` is the open disc `D(c, R)` with the radius of
convergence `R ∈ [0, ∞]`.

In Lean: the ball for the extended distance, with the radius of Mathlib's formal series. -/
@[book "def:cps-disc-of-convergence"]
noncomputable def discOfConvergenceBook (a : ℕ → ℂ) (c : ℂ) : Set ℂ :=
  Metric.eball c (FormalMultilinearSeries.ofScalars ℂ a).radius

/-- **Theorem (power series are holomorphic).** The sum of a power series with the radius `R > 0`
is holomorphic on `D(c, R)`.

In Lean: the formula for the derivative is not stated. -/
@[book "thm:cps-holomorphic"]
theorem powerSeries_differentiableOn (a : ℕ → ℂ) (c : ℂ)
    (h : 0 < (FormalMultilinearSeries.ofScalars ℂ a).radius) :
    DifferentiableOn ℂ (fun z => ∑' n, a n * (z - c) ^ n) (discOfConvergenceBook a c) := by
  have hp := ((FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall h).comp_sub c
  rw [zero_add] at hp
  exact hp.differentiableOn.congr fun z _ =>
    (FormalMultilinearSeries.ofScalars_sum_eq a (z - c)).symm

/-- **Proposition (the coefficients).** Two power series with the same sum near `c` have the same
coefficients.

In Lean: two formal series of the same function at `c` are equal. The formula
`aₙ = f^{(n)}(c) / n!` and the condition on a sequence `zₖ → c` are not stated. -/
@[book "prop:cps-coefficients"]
theorem powerSeries_unique {f : ℂ → ℂ} {p q : FormalMultilinearSeries ℂ ℂ ℂ} {c : ℂ}
    (hp : HasFPowerSeriesAt f p c) (hq : HasFPowerSeriesAt f q c) : p = q :=
  hp.eq_formalMultilinearSeries hq

/-! ### The exponential and the trigonometric functions -/

/-- The complex exponential `exp z = ∑ z^n / n!`.

In Lean: Mathlib's `Complex.exp`. -/
@[book "def:cps-exp"]
noncomputable abbrev expBook (z : ℂ) : ℂ := Complex.exp z

/-- **Theorem (addition rule).** `e^{z + w} = e^z e^w`, `e^z ≠ 0` and `e^{-z} = 1/e^z`. -/
@[book "thm:cps-exp-add"]
theorem exp_add_rule (z w : ℂ) :
    Complex.exp (z + w) = Complex.exp z * Complex.exp w ∧ Complex.exp z ≠ 0 ∧
      Complex.exp (-z) = (Complex.exp z)⁻¹ :=
  ⟨Complex.exp_add z w, Complex.exp_ne_zero z, Complex.exp_neg z⟩

/-- **Proposition (Euler's formula).** `e^{iy} = cos y + i sin y`,
`e^{x + iy} = e^x (cos y + i sin y)`, `|e^z| = e^{Re z}`, and `Im z` is an argument of `e^z`.

In Lean: the first two formulas hold for all complex `x` and `y`. -/
@[book "prop:cps-euler-formula"]
theorem euler_formula (y x : ℂ) (z : ℂ) :
    Complex.exp (y * Complex.I) = Complex.cos y + Complex.sin y * Complex.I ∧
      Complex.exp (x + y * Complex.I) =
        Complex.exp x * (Complex.cos y + Complex.sin y * Complex.I) ∧
      ‖Complex.exp z‖ = Real.exp z.re ∧ IsArgumentBook (Complex.exp z) z.im := by
  refine ⟨Complex.exp_mul_I y, Complex.exp_add_mul_I x y, Complex.norm_exp z, ?_⟩
  have h := Complex.exp_add_mul_I (z.re : ℂ) (z.im : ℂ)
  rw [Complex.re_add_im] at h
  rw [IsArgumentBook, Complex.norm_exp, Complex.ofReal_exp]
  exact h

/-- **Theorem (the periods of the exponential).** `e^{z + 2πi} = e^z`, `e^z = 1` exactly when
`z = 2πik` for an integer `k`, and `e^z = e^w` exactly when `z - w ∈ 2πiℤ`. -/
@[book "thm:cps-exp-periodic"]
theorem exp_periods :
    Function.Periodic Complex.exp (2 * Real.pi * Complex.I) ∧
      (∀ z : ℂ, Complex.exp z = 1 ↔ ∃ k : ℤ, z = k * (2 * Real.pi * Complex.I)) ∧
      ∀ z w : ℂ, Complex.exp z = Complex.exp w ↔ ∃ k : ℤ, z = w + k * (2 * Real.pi * Complex.I) :=
  ⟨Complex.exp_periodic, fun _ => Complex.exp_eq_one_iff,
    fun _ _ => Complex.exp_eq_exp_iff_exists_int⟩

/-- **Proposition (the fundamental strip).** The exponential maps the strip
`S = {z : -π < Im z ≤ π}` one to one onto `ℂ \ {0}`.

In Lean: the first part. The open strip is not stated. -/
@[book "prop:cps-exp-strip"]
theorem exp_bijOn_strip :
    BijOn Complex.exp {z : ℂ | -Real.pi < z.im ∧ z.im ≤ Real.pi} {z : ℂ | z ≠ 0} := by
  refine ⟨fun z _ => Complex.exp_ne_zero z, fun z hz w hw h => ?_, fun z hz => ?_⟩
  · rw [← Complex.log_exp hz.1 hz.2, h, Complex.log_exp hw.1 hw.2]
  · refine ⟨Complex.log z, ⟨?_, ?_⟩, Complex.exp_log hz⟩
    · rw [Complex.log_im]
      exact Complex.neg_pi_lt_arg z
    · rw [Complex.log_im]
      exact Complex.arg_le_pi z

/-- The complex sine, the sum of its series.

In Lean: Mathlib's `Complex.sin`. -/
@[book "def:cps-sin-cos"]
noncomputable abbrev sinBook (z : ℂ) : ℂ := Complex.sin z

/-- The complex cosine, the sum of its series.

In Lean: Mathlib's `Complex.cos`. -/
@[book "def:cps-sin-cos"]
noncomputable abbrev cosBook (z : ℂ) : ℂ := Complex.cos z

/-- **Proposition (the zeros of the sine and the cosine are real).** The zeros of `sin` are the
numbers `kπ` and the zeros of `cos` are the numbers `π/2 + kπ`, for integers `k`.

In Lean: the zeros of `cos` are written `(2k + 1)π / 2`. -/
@[book "prop:cps-trig-zeros"]
theorem trig_zeros (z : ℂ) :
    (Complex.sin z = 0 ↔ ∃ k : ℤ, z = k * Real.pi) ∧
      (Complex.cos z = 0 ↔ ∃ k : ℤ, z = (2 * k + 1) * Real.pi / 2) :=
  ⟨Complex.sin_eq_zero_iff, Complex.cos_eq_zero_iff⟩

/-! ### Logarithms and powers -/

/-- A branch of the logarithm on an open set `U` is a continuous function `L` on `U` with
`e^{L(z)} = z` for `z ∈ U`.

In Lean: a function on `ℂ` with the two conditions on `U`. -/
@[book "def:cps-branch-log"]
def IsBranchLogBook (L : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ContinuousOn L U ∧ ∀ z ∈ U, Complex.exp (L z) = z

/-- **Theorem (branches of the logarithm).** A branch `L` of the logarithm on an open set is
holomorphic, with `L'(z) = 1/z`.

In Lean: the first part. The second part, on two branches on a region, is not stated. -/
@[book "thm:cps-branches"]
theorem branchLog_hasDerivAt {L : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hL : IsBranchLogBook L U)
    {z : ℂ} (hz : z ∈ U) : HasDerivAt L z⁻¹ z := by
  have h := HasDerivAt.of_local_left_inverse ((hL.1 z hz).continuousAt (hU.mem_nhds hz))
    (Complex.hasDerivAt_exp (L z)) (Complex.exp_ne_zero _)
    (mem_of_superset (hU.mem_nhds hz) fun y hy => hL.2 y hy)
  rwa [hL.2 z hz] at h

/-- The principal logarithm `Log z = ln |z| + i Arg z` of `z ≠ 0`.

In Lean: Mathlib's `Complex.log`, which has the value `0` at `0`. -/
@[book "def:cps-principal-log"]
noncomputable abbrev principalLogBook (z : ℂ) : ℂ := Complex.log z

/-- The principal logarithm has the real part `ln |z|`, the imaginary part `Arg z`, and is a
branch of the logarithm on the slit plane. -/
theorem principalLogBook_spec (z : ℂ) :
    (principalLogBook z).re = Real.log ‖z‖ ∧ (principalLogBook z).im = Complex.arg z ∧
      IsBranchLogBook Complex.log Complex.slitPlane :=
  ⟨Complex.log_re z, Complex.log_im z,
    fun _ hw => (continuousAt_clog hw).continuousWithinAt,
    fun _ hw => Complex.exp_log (Complex.slitPlane_ne_zero hw)⟩

/-- **Proposition (the series of the logarithm).** For `|z| < 1`,
`Log(1 + z) = ∑_{n ≥ 1} (-1)^{n+1} z^n / n`.

In Lean: the term of index `0` is `0`. -/
@[book "prop:cps-log-series"]
theorem log_series {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (-1) ^ (n + 1) * z ^ n / n) (Complex.log (1 + z)) :=
  Complex.hasSum_taylorSeries_log hz

/-- A branch of the power `z^a` is `e^{a L(z)}` for a branch `L` of the logarithm. -/
@[book "def:cps-power"]
noncomputable def powerBranchBook (L : ℂ → ℂ) (a z : ℂ) : ℂ := Complex.exp (a * L z)

/-- The principal power `z^a = e^{a Log z}` for `z ≠ 0`.

In Lean: Mathlib's `z ^ a`, see `principalPowerBook_eq`. -/
@[book "def:cps-power"]
noncomputable abbrev principalPowerBook (z a : ℂ) : ℂ := z ^ a

/-- The principal power is the branch of the principal logarithm. -/
theorem principalPowerBook_eq {z : ℂ} (hz : z ≠ 0) (a : ℂ) :
    principalPowerBook z a = powerBranchBook Complex.log a z := by
  rw [principalPowerBook, Complex.cpow_def_of_ne_zero hz, powerBranchBook, mul_comm]

/-! ### Analytic functions -/

/-- A function is analytic at `c` when it is the sum of a power series on a disc about `c`.

In Lean: Mathlib's `AnalyticAt ℂ f c`, with a formal series in place of the coefficients. -/
@[book "def:cps-analytic"]
abbrev IsAnalyticAtBook (f : ℂ → ℂ) (c : ℂ) : Prop := AnalyticAt ℂ f c

/-- A function is analytic on `U` when it is analytic at each point of `U`.

In Lean: Mathlib's `AnalyticOnNhd ℂ f U`. -/
@[book "def:cps-analytic"]
abbrev IsAnalyticOnBook (f : ℂ → ℂ) (U : Set ℂ) : Prop := AnalyticOnNhd ℂ f U

/-- **Lemma (double series).** If `∑ |u_{n,k}| < ∞`, the two iterated sums are equal.

In Lean: the condition is the summability of `|u_{n,k}|` on the pairs `(n, k)`. -/
@[book "lem:cps-double-series"]
theorem double_series {u : ℕ → ℕ → ℂ} (h : Summable fun p : ℕ × ℕ => ‖u p.1 p.2‖) :
    ∑' n, ∑' k, u n k = ∑' k, ∑' n, u n k :=
  ((Summable.of_norm h).tsum_comm).symm

/-- **Theorem (a power series is analytic in its disc).** A function with a power series on a
disc is analytic at each point of the disc.

In Lean: the formula for the new coefficients is not stated. -/
@[book "thm:cps-recentering"]
theorem analyticAt_of_mem_disc {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {c b : ℂ}
    {r : ENNReal} (hf : HasFPowerSeriesOnBall f p c r) (hb : b ∈ Metric.eball c r) :
    AnalyticAt ℂ f b :=
  hf.analyticAt_of_mem hb

/-- **Proposition (operations on analytic functions).** `f + g`, `fg`, and when `g(c) ≠ 0` also
`1/g` and `f/g`, are analytic at `c`. -/
@[book "prop:cps-analytic-operations"]
theorem analytic_operations {f g : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c)
    (hg : AnalyticAt ℂ g c) :
    AnalyticAt ℂ (fun z => f z + g z) c ∧ AnalyticAt ℂ (fun z => f z * g z) c ∧
      (g c ≠ 0 → AnalyticAt ℂ (fun z => (g z)⁻¹) c ∧ AnalyticAt ℂ (fun z => f z / g z) c) :=
  ⟨hf.add hg, hf.mul hg, fun h => ⟨hg.inv h, hf.div hg h⟩⟩

/-- **Corollary (analytic functions are holomorphic).** An analytic function on an open set `U`
is holomorphic on `U`, and its derivative is analytic on `U`.

In Lean: the Taylor series is not stated. -/
@[book "cor:cps-analytic-holomorphic"]
theorem analytic_holomorphic {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) :
    DifferentiableOn ℂ f U ∧ AnalyticOnNhd ℂ (deriv f) U :=
  ⟨hf.differentiableOn, hf.deriv⟩

end Math3.N5
