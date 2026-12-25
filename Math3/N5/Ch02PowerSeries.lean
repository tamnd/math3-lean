/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Math3.N5.Ch01Holomorphic

/-!
# N5 Chapter 2: Complex Power Series

The statements of Chapter 2 of N5 Complex Analysis. A power series `∑ aₙ (z - c)^n` with the
coefficients `a : ℕ → ℂ` is Mathlib's formal series `FormalMultilinearSeries.ofScalars ℂ a`, with
its radius of convergence `radius`. The exponential, the sine, the cosine, the principal logarithm
and the principal power are the functions `Complex.exp`, `Complex.sin`, `Complex.cos`,
`Complex.log` and `x ^ y` of Mathlib. A function analytic at a point is `AnalyticAt ℂ`.
-/

namespace Math3.N5

open Set Filter Topology

/-! ### Series of functions and power series -/

/-- **Proposition (Weierstrass M-test).** If `|fₙ(z)| ≤ Mₙ` on `E` and `∑ Mₙ < ∞`, then `∑ fₙ`
converges absolutely at each point of `E` and uniformly on `E`, and its sum is continuous on `E`
when each `fₙ` is.

In Lean: the uniform convergence is the one of the partial sums `∑_{n < N} fₙ` to the sum.

Partial: The bound of the remainder `|f(z) - ∑_{k ≤ n} f_k(z)| ≤ ∑_{k > n} M_k` is left out. -/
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

In Lean: the sum is holomorphic on the disc of convergence.

Partial: The formula `f'(z) = ∑ n aₙ (z - c)^{n-1}` for the derivative is left out. -/
@[book "thm:cps-holomorphic"]
theorem powerSeries_differentiableOn (a : ℕ → ℂ) (c : ℂ)
    (h : 0 < (FormalMultilinearSeries.ofScalars ℂ a).radius) :
    DifferentiableOn ℂ (fun z => ∑' n, a n * (z - c) ^ n) (discOfConvergenceBook a c) := by
  have hp := ((FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall h).comp_sub c
  rw [zero_add] at hp
  exact hp.differentiableOn.congr fun z _ =>
    (FormalMultilinearSeries.ofScalars_sum_eq a (z - c)).symm

/-- Two power series with the same sum near `c` have the same coefficients: two formal series of
the same function at `c` are equal. -/
theorem powerSeries_unique {f : ℂ → ℂ} {p q : FormalMultilinearSeries ℂ ℂ ℂ} {c : ℂ}
    (hp : HasFPowerSeriesAt f p c) (hq : HasFPowerSeriesAt f q c) : p = q :=
  hp.eq_formalMultilinearSeries hq

/-- **Proposition (the coefficients).** Let `f(z) = ∑ aₙ (z - c)^n` have the radius `R > 0`. For
each `n`, `aₙ = f^{(n)}(c) / n!`.

In Lean: part 1 of the proposition, for a function `f` with this power series at `c`. Part 2 is
`powerSeries_coeff_unique`. -/
@[book "prop:cps-coefficients"]
theorem powerSeries_coeff {f : ℂ → ℂ} {a : ℕ → ℂ} {c : ℂ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) c) (n : ℕ) :
    a n = iteratedDeriv n f c / n.factorial := by
  obtain ⟨r, hr⟩ := hf
  have h := hr.factorial_smul 1 n
  rw [← iteratedDeriv_eq_iteratedFDeriv, FormalMultilinearSeries.ofScalars_apply_eq] at h
  rw [← h, eq_div_iff (Nat.cast_ne_zero.2 n.factorial_ne_zero)]
  simp [mul_comm]

/-- **Proposition (the coefficients).** Let `f(z) = ∑ aₙ (z - c)^n` and `g(z) = ∑ bₙ (z - c)^n` have
positive radii. If `f(zₖ) = g(zₖ)` for a sequence of points `zₖ ≠ c` with `zₖ → c`, then `aₙ = bₙ`
for all `n`.

In Lean: part 2 of the proposition. -/
@[book "prop:cps-coefficients"]
theorem powerSeries_coeff_unique {f g : ℂ → ℂ} {a b : ℕ → ℂ} {c : ℂ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) c)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ b) c) {z : ℕ → ℂ}
    (hz : ∀ k, z k ≠ c) (hzc : Tendsto z atTop (𝓝 c)) (h : ∀ k, f (z k) = g (z k)) : a = b := by
  have h1 : ∃ᶠ w in 𝓝[≠] c, f w = g w :=
    (tendsto_nhdsWithin_iff.2 ⟨hzc, Eventually.of_forall hz⟩).frequently
      (Frequently.of_forall h)
  have h2 : f =ᶠ[𝓝 c] g := (hf.analyticAt.frequently_eq_iff_eventually_eq hg.analyticAt).1 h1
  funext n
  rw [powerSeries_coeff hf, powerSeries_coeff hg, h2.iteratedDeriv_eq]

/-- **Theorem (Cauchy-Hadamard formula).** Let `ρ = limsup |aₙ|^{1/n}`, and let `R = 1/ρ`, with
`1/0 = ∞` and `1/∞ = 0`. (1) If `|z - c| < R`, the series `∑ aₙ (z - c)^n` converges absolutely.
(2) If `|z - c| > R`, the terms of the series do not tend to `0`, and the series diverges. (3)
For each `r` with `0 ≤ r < R` the series converges uniformly on the closed disc `|z - c| ≤ r`.

In Lean: `R` is the radius of Mathlib's formal series, and the first part is the formula `R =
liminf 1/|aₙ|^{1/n}`, which is `1/ρ`. The condition `|z - c| > R` is `R < edist z c`. -/
@[book "thm:cps-cauchy-hadamard"]
theorem cauchy_hadamard (a : ℕ → ℂ) (c : ℂ) :
    (FormalMultilinearSeries.ofScalars ℂ a).radius =
        liminf (fun n => (1 / (‖a n‖₊ ^ (1 / (n : ℝ)) : NNReal) : ENNReal)) atTop ∧
      (∀ z ∈ discOfConvergenceBook a c, Summable fun n => ‖a n * (z - c) ^ n‖) ∧
      (∀ z, (FormalMultilinearSeries.ofScalars ℂ a).radius < edist z c →
        ¬ Tendsto (fun n => a n * (z - c) ^ n) atTop (𝓝 0) ∧
          ¬ Summable fun n => a n * (z - c) ^ n) ∧
      ∀ r : NNReal, (r : ENNReal) < (FormalMultilinearSeries.ofScalars ℂ a).radius →
        TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, a n * (z - c) ^ n)
          (fun z => ∑' n, a n * (z - c) ^ n) atTop (Metric.closedBall c r) := by
  set p := FormalMultilinearSeries.ofScalars ℂ a
  have hn : ∀ n, ‖p n‖₊ = ‖a n‖₊ := fun n =>
    NNReal.eq (FormalMultilinearSeries.ofScalars_norm ℂ a n)
  have ht : ∀ (z : ℂ) n, ‖a n * (z - c) ^ n‖ = ‖p n‖ * (‖z - c‖₊ : ℝ) ^ n := fun z n => by
    rw [norm_mul, norm_pow, FormalMultilinearSeries.ofScalars_norm, coe_nnNorm]
  have he : ∀ z : ℂ, edist z c = (‖z - c‖₊ : ENNReal) := fun z => by
    rw [edist_nndist, nnDist_eq_nnNorm]
  refine ⟨?_, fun z hz => ?_, fun z hz => ?_, fun r hr => ?_⟩
  · rw [FormalMultilinearSeries.radius_eq_liminf]
    simp only [hn]
  · rw [discOfConvergenceBook, Metric.mem_eball, he] at hz
    simpa only [ht] using p.summable_norm_mul_pow hz
  · rw [he] at hz
    have h1 : ¬ Tendsto (fun n => a n * (z - c) ^ n) atTop (𝓝 0) := by
      intro h
      have h2 := h.norm
      rw [norm_zero] at h2
      simp only [ht] at h2
      exact absurd (p.le_radius_of_tendsto h2) (not_le.mpr hz)
    exact ⟨h1, fun hs => h1 hs.tendsto_atTop_zero⟩
  · refine (weierstrass_m_test (M := fun n => ‖p n‖ * (r : ℝ) ^ n)
      (p.summable_norm_mul_pow hr) fun n z hz => ?_).2.1
    rw [ht]
    rw [Metric.mem_closedBall, dist_eq_norm, ← coe_nnNorm] at hz
    gcongr

/-- The derived series has at least the radius of the series. -/
theorem derived_radius_le (a : ℕ → ℂ) :
    (FormalMultilinearSeries.ofScalars ℂ a).radius ≤
      (FormalMultilinearSeries.ofScalars ℂ fun n => ((n : ℂ) + 1) * a (n + 1)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  obtain ⟨r', hrr', hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  obtain ⟨C, hC, hb⟩ := (FormalMultilinearSeries.ofScalars ℂ a).norm_mul_pow_le_of_lt_radius hr'
  have hlt : (r : ℝ) < r' := by exact_mod_cast ENNReal.coe_lt_coe.mp hrr'
  have hr'0 : (0 : ℝ) < r' := lt_of_le_of_lt r.coe_nonneg hlt
  set q : ℝ := r / r' with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hr'0).mpr hlt
  have hs : Summable fun n : ℕ => C / r' * ((n : ℝ) ^ 1 * q ^ n + q ^ n) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hq0])).add
      (summable_geometric_of_lt_one hq0 hq1)).mul_left _
  refine FormalMultilinearSeries.le_radius_of_summable _
    (hs.of_nonneg_of_le (fun n => by positivity) fun n => ?_)
  have h1 : ‖(n : ℂ) + 1‖ = n + 1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
  have hb' := hb (n + 1)
  rw [FormalMultilinearSeries.ofScalars_norm] at hb'
  rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, h1]
  have hr : (r : ℝ) = q * r' := by
    rw [hqdef]
    field_simp
  have h2 : ‖a (n + 1)‖ * (r' : ℝ) ^ n ≤ C / r' := by
    rw [le_div_iff₀ hr'0]
    calc ‖a (n + 1)‖ * (r' : ℝ) ^ n * r' = ‖a (n + 1)‖ * (r' : ℝ) ^ (n + 1) := by ring
      _ ≤ C := hb'
  calc ((n : ℝ) + 1) * ‖a (n + 1)‖ * (r : ℝ) ^ n
      = ((n : ℝ) + 1) * q ^ n * (‖a (n + 1)‖ * (r' : ℝ) ^ n) := by rw [hr]; ring
    _ ≤ ((n : ℝ) + 1) * q ^ n * (C / r') := by gcongr
    _ = C / r' * ((n : ℝ) ^ 1 * q ^ n + q ^ n) := by ring

/-- The series has at least the radius of the derived series. -/
theorem derived_radius_ge (a : ℕ → ℂ) :
    (FormalMultilinearSeries.ofScalars ℂ fun n => ((n : ℂ) + 1) * a (n + 1)).radius ≤
      (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  obtain ⟨C, hC, hb⟩ := FormalMultilinearSeries.norm_mul_pow_le_of_lt_radius _ hr
  refine FormalMultilinearSeries.le_radius_of_bound _ (‖a 0‖ + r * C) fun n => ?_
  have hrC : 0 ≤ (r : ℝ) * C := by positivity
  rw [FormalMultilinearSeries.ofScalars_norm]
  cases n with
  | zero =>
    rw [pow_zero, mul_one]
    linarith
  | succ n =>
    have hb' := hb n
    have h1 : ‖(n : ℂ) + 1‖ = n + 1 := by
      rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, h1] at hb'
    have h0 : 0 ≤ ‖a (n + 1)‖ * (r : ℝ) ^ n := by positivity
    calc ‖a (n + 1)‖ * (r : ℝ) ^ (n + 1) = r * (‖a (n + 1)‖ * (r : ℝ) ^ n) := by ring
      _ ≤ r * (((n : ℝ) + 1) * ‖a (n + 1)‖ * (r : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) h0]) r.coe_nonneg
      _ ≤ r * C := mul_le_mul_of_nonneg_left hb' r.coe_nonneg
      _ ≤ ‖a 0‖ + r * C := by linarith [norm_nonneg (a 0)]

/-- **Lemma (the derived series has the same radius).** The series `∑ aₙ (z - c)^n`, `∑_{n ≥ 1}
n aₙ (z - c)^{n-1}` and `∑_{n ≥ 2} n(n - 1) aₙ (z - c)^{n-2}` have the same radius of
convergence.

In Lean: the derived series are written with the coefficients `(n + 1) a_{n+1}` and `(n + 2)(n +
1) a_{n+2}` of `(z - c)^n`. -/
@[book "lem:cps-derived-radius"]
theorem derived_radius (a : ℕ → ℂ) :
    (FormalMultilinearSeries.ofScalars ℂ fun n => ((n : ℂ) + 1) * a (n + 1)).radius =
        (FormalMultilinearSeries.ofScalars ℂ a).radius ∧
      (FormalMultilinearSeries.ofScalars ℂ
          fun n => ((n : ℂ) + 2) * ((n : ℂ) + 1) * a (n + 2)).radius =
        (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  have key : ∀ b : ℕ → ℂ,
      (FormalMultilinearSeries.ofScalars ℂ fun n => ((n : ℂ) + 1) * b (n + 1)).radius =
        (FormalMultilinearSeries.ofScalars ℂ b).radius := fun b =>
    le_antisymm (derived_radius_ge b) (derived_radius_le b)
  refine ⟨key a, ?_⟩
  have e : (fun n : ℕ => ((n : ℂ) + 2) * ((n : ℂ) + 1) * a (n + 2)) =
      fun n : ℕ => ((n : ℂ) + 1) * ((((n + 1 : ℕ) : ℂ) + 1) * a (n + 1 + 1)) := by
    funext n
    push_cast
    ring
  rw [e]
  exact (key fun n => ((n : ℂ) + 1) * a (n + 1)).trans (key a)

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

In Lean: the first part.

Partial: The image of the open strip `-π < Im z < π` is left out. -/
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

In Lean: part 1 of the theorem. Part 2 is `branchLog_unique`. -/
@[book "thm:cps-branches"]
theorem branchLog_hasDerivAt {L : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hL : IsBranchLogBook L U)
    {z : ℂ} (hz : z ∈ U) : HasDerivAt L z⁻¹ z := by
  have h := HasDerivAt.of_local_left_inverse ((hL.1 z hz).continuousAt (hU.mem_nhds hz))
    (Complex.hasDerivAt_exp (L z)) (Complex.exp_ne_zero _)
    (mem_of_superset (hU.mem_nhds hz) fun y hy => hL.2 y hy)
  rwa [hL.2 z hz] at h

/-- **Theorem (branches of the logarithm).** If `L` and `L₁` are branches of the logarithm on a
region `U`, then `L₁ = L + 2πik` for one integer `k`.

In Lean: part 2 of the theorem, for an open and preconnected set `U`. -/
@[book "thm:cps-branches"]
theorem branchLog_unique {L L₁ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hL : IsBranchLogBook L U) (hL₁ : IsBranchLogBook L₁ U) :
    ∃ k : ℤ, ∀ z ∈ U, L₁ z = L z + 2 * Real.pi * Complex.I * k := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, fun z hz => hz.elim⟩
  have hd : ∀ z ∈ U, HasDerivAt (fun z => L₁ z - L z) 0 z := fun z hz => by
    have h := (branchLog_hasDerivAt hU hL₁ hz).sub (branchLog_hasDerivAt hU hL hz)
    rw [sub_self] at h
    exact h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hL₁.2 a ha).trans (hL.2 a ha).symm)
  refine ⟨k, fun z hz => ?_⟩
  have h : L₁ z - L z = L₁ a - L a := hU.is_const_of_deriv_eq_zero hc
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz ha
  linear_combination h + hk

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

/-- **Proposition (no logarithm on the punctured plane).** There is no continuous function `L`
on the unit circle `|z| = 1` with `e^{L(z)} = z`. In particular there is no branch of the
logarithm on `ℂ \ {0}`, and none on any open set that contains the unit circle.

In Lean: the statement is for each set `U` that contains the unit circle. With `U` the circle
itself it is the first claim, and with `U = ℂ \ {0}` the second. -/
@[book "prop:cps-no-global-log"]
theorem no_global_log {U : Set ℂ} (hU : Metric.sphere (0 : ℂ) 1 ⊆ U) :
    ¬ ∃ L : ℂ → ℂ, IsBranchLogBook L U := by
  rintro ⟨L, hLc, hLe⟩
  have hw : ∀ t : ℝ, circleMap 0 1 t ∈ U := fun t => hU (circleMap_mem_sphere 0 zero_le_one t)
  have hcont : Continuous fun t : ℝ => L (circleMap 0 1 t) :=
    hLc.comp_continuous (continuous_circleMap 0 1) hw
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, ∀ t, G t =
      (L (circleMap 0 1 t) - t * Complex.I) / (2 * Real.pi * Complex.I) := ⟨_, fun _ => rfl⟩
  have hint : ∀ t, ∃ n : ℤ, (G t).re = n := by
    intro t
    have h1 : Complex.exp (L (circleMap 0 1 t) - t * Complex.I) = 1 := by
      rw [Complex.exp_sub, hLe _ (hw t)]
      simp [circleMap, Complex.exp_ne_zero]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    refine ⟨n, ?_⟩
    rw [hG, hn, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero]
    simp
  have hGc : Continuous fun t => (G t).re := by
    simp only [hG]
    exact Complex.continuous_re.comp
      ((hcont.sub (Complex.continuous_ofReal.mul continuous_const)).div_const _)
  have hper : circleMap (0 : ℂ) 1 (2 * Real.pi) = circleMap 0 1 0 := by
    have := periodic_circleMap (0 : ℂ) 1 0
    rwa [zero_add] at this
  have h2pi : (G (2 * Real.pi)).re = (G 0).re - 1 := by
    rw [hG, hG, hper]
    have e : (L (circleMap 0 1 0) - ((2 * Real.pi : ℝ) : ℂ) * Complex.I) /
        (2 * Real.pi * Complex.I) =
        (L (circleMap 0 1 0) - ((0 : ℝ) : ℂ) * Complex.I) / (2 * Real.pi * Complex.I) - 1 := by
      field_simp [Complex.two_pi_I_ne_zero]
      push_cast
      ring
    rw [e, Complex.sub_re, Complex.one_re]
  obtain ⟨n, hn⟩ := hint 0
  have hmem : (n : ℝ) - 1 / 2 ∈ Icc (G (2 * Real.pi)).re (G 0).re := by
    rw [h2pi, hn]
    constructor <;> linarith
  obtain ⟨t, -, ht⟩ :=
    intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hGc.continuousOn hmem
  obtain ⟨m, hm⟩ := hint t
  have e : ((2 * m : ℤ) : ℝ) = ((2 * n - 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have e' : 2 * m = 2 * n - 1 := Int.cast_injective e
  omega

/-- **Proposition (the binomial series).** For `a ∈ ℂ` and `|z| < 1`, with the principal power,
`(1 + z)^a = ∑_{n ≥ 0} (a choose n) z^n`.

In Lean: the binomial coefficient is `Ring.choose a n`. -/
@[book "prop:cps-binomial"]
theorem binomial_series {a z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => Ring.choose a n * z ^ n) ((1 + z) ^ a) := by
  have hz' : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr hz
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hz'
  have e : (fun n => Ring.choose a n * z ^ n) = fun n => binomialSeries ℂ a n (fun _ => z) := by
    funext n
    rw [binomialSeries_apply]
    simp [smul_eq_mul]
  rw [e]
  simpa using h

/-- **Proposition (the square root maps the slit plane onto a half plane).** The principal
square root maps the slit plane `ℂ⁻` one to one onto the half plane `H = {w : Re w > 0}`, and
its inverse is `w ↦ w²`. Its derivative is `1/(2√z)`.

In Lean: the principal square root is Mathlib's `Complex.sqrt z = z ^ (1/2)`, and the inverse is
stated as `√(w²) = w` for `Re w > 0`. -/
@[book "prop:cps-sqrt"]
theorem sqrt_slitPlane :
    BijOn Complex.sqrt Complex.slitPlane {w | 0 < w.re} ∧
      (∀ w : ℂ, 0 < w.re → Complex.sqrt (w ^ 2) = w) ∧
      ∀ z ∈ Complex.slitPlane, HasDerivAt Complex.sqrt (1 / (2 * Complex.sqrt z)) z := by
  have hsq : ∀ z : ℂ, Complex.sqrt z ^ 2 = z := fun z => by
    have h := Complex.cpow_nat_inv_pow z (n := 2) two_ne_zero
    unfold Complex.sqrt
    simpa only [Nat.cast_ofNat] using h
  have hre : ∀ z : ℂ, (Complex.sqrt z).re = √((‖z‖ + z.re) / 2) :=
    fun z => Complex.cpow_inv_two_re z
  have hpos : ∀ z ∈ Complex.slitPlane, 0 < (Complex.sqrt z).re := by
    intro z hz
    rw [hre, Real.sqrt_pos]
    rcases Complex.mem_slitPlane_iff.mp hz with h | h
    · have := norm_nonneg z
      linarith
    · have := Complex.abs_re_lt_norm.mpr h
      have := neg_abs_le z.re
      linarith
  have hinv : ∀ w : ℂ, 0 < w.re → Complex.sqrt (w ^ 2) = w := by
    intro w hw
    have h0 : 0 ≤ (Complex.sqrt (w ^ 2)).re := by rw [hre]; exact Real.sqrt_nonneg _
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq (w ^ 2)) with h | h
    · exact h
    · rw [h, Complex.neg_re] at h0
      linarith
  have hslit : ∀ w : ℂ, 0 < w.re → w ^ 2 ∈ Complex.slitPlane := by
    intro w hw
    rw [Complex.mem_slitPlane_iff, sq, Complex.mul_re, Complex.mul_im]
    by_cases him : w.im = 0
    · left
      rw [him]
      nlinarith
    · right
      have : w.re * w.im + w.im * w.re = 2 * w.re * w.im := by ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hw.ne') him
  refine ⟨⟨fun z hz => hpos z hz, fun z _ z' _ h => ?_, fun w hw => ⟨w ^ 2, hslit w hw,
    hinv w hw⟩⟩, hinv, fun z hz => ?_⟩
  · rw [← hsq z, ← hsq z', h]
  · have h := Complex.hasDerivAt_sqrt hz
    have e : z ^ (-1 / 2 : ℂ) / 2 = 1 / (2 * Complex.sqrt z) := by
      rw [show (-1 / 2 : ℂ) = -(2⁻¹ : ℂ) by norm_num, Complex.cpow_neg]
      unfold Complex.sqrt
      ring
    rwa [e] at h

/-! ### Analytic functions -/

/-- A function is analytic at `c` when it is the sum of a power series on a disc about `c`.

In Lean: Mathlib's `AnalyticAt ℂ f c`, with a formal series in place of the coefficients. -/
@[book "def:cps-analytic"]
abbrev IsAnalyticAtBook (f : ℂ → ℂ) (c : ℂ) : Prop := AnalyticAt ℂ f c

/-- A function is analytic on `U` when it is analytic at each point of `U`.

In Lean: Mathlib's `AnalyticOnNhd ℂ f U`. -/
@[book "def:cps-analytic"]
abbrev IsAnalyticOnBook (f : ℂ → ℂ) (U : Set ℂ) : Prop := AnalyticOnNhd ℂ f U

/-- **Lemma (double series).** If `∑ |u_{n,k}| < ∞`, then all the inner sums converge
absolutely, and the two iterated sums are equal.

In Lean: the condition is the summability of `|u_{n,k}|` on the pairs `(n, k)`. -/
@[book "lem:cps-double-series"]
theorem double_series {u : ℕ → ℕ → ℂ} (h : Summable fun p : ℕ × ℕ => ‖u p.1 p.2‖) :
    (∀ n, Summable fun k => ‖u n k‖) ∧ (∀ k, Summable fun n => ‖u n k‖) ∧
      ∑' n, ∑' k, u n k = ∑' k, ∑' n, u n k :=
  ⟨fun n => h.prod_factor n, fun k => h.prod_symm.prod_factor k,
    ((Summable.of_norm h).tsum_comm).symm⟩

/-- **Theorem (a power series is analytic in its disc).** A function with a power series on a
disc is analytic at each point of the disc.

In Lean: the conclusion is that `f` is analytic at each point `b` of the disc.

Partial: The formula for the new coefficients `bₖ`, and the disc `|z - b| < R - r` on which the new
series converges to `f`, are left out. -/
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

In Lean: the statement for all the derivatives follows by using this one again for `f'`.

Partial: That the power series of `f` at `c` is its Taylor series is left out. -/
@[book "cor:cps-analytic-holomorphic"]
theorem analytic_holomorphic {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) :
    DifferentiableOn ℂ f U ∧ AnalyticOnNhd ℂ (deriv f) U :=
  ⟨hf.differentiableOn, hf.deriv⟩

/-- The derivative of the sum of a power series is the sum of the derived series. -/
theorem hasDerivAt_powerSeries (a : ℕ → ℂ) (c : ℂ) {z : ℂ}
    (hz : z ∈ discOfConvergenceBook a c) :
    HasDerivAt (fun z => ∑' n, a n * (z - c) ^ n)
      (∑' n : ℕ, ((n : ℂ) + 1) * a (n + 1) * (z - c) ^ n) z := by
  have h0 : 0 < (FormalMultilinearSeries.ofScalars ℂ a).radius :=
    lt_of_le_of_lt zero_le (Metric.mem_eball.1 hz)
  have hd := (powerSeries_differentiableOn a c h0).differentiableAt
    (Metric.isOpen_eball.mem_nhds hz)
  obtain ⟨r, hzr, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (Metric.mem_eball.1 hz)
  have hsum : Summable fun n => ‖a n‖ * (r : ℝ) ^ n := by
    simpa only [FormalMultilinearSeries.ofScalars_norm] using
      (FormalMultilinearSeries.ofScalars ℂ a).summable_norm_mul_pow hr
  have hzr' : z ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_nndist]
    rw [edist_nndist] at hzr
    exact_mod_cast hzr
  have h1 := Complex.hasSum_deriv_of_summable_norm hsum
    (F := fun n w => a n * (w - c) ^ n) (U := Metric.ball c r)
    (fun n => by fun_prop) Metric.isOpen_ball (fun n w hw => by
      rw [norm_mul, norm_pow]
      rw [Metric.mem_ball, dist_eq_norm] at hw
      gcongr) hzr'
  have h2 : ∀ n, deriv (fun w => a n * (w - c) ^ n) z = a n * (n * (z - c) ^ (n - 1)) := by
    intro n
    simp
  simp only [h2] at h1
  have h4 := (hasSum_nat_add_iff' 1).2 h1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, mul_zero, sub_zero,
    Nat.add_sub_cancel] at h4
  have h5 : HasSum (fun n : ℕ => ((n : ℂ) + 1) * a (n + 1) * (z - c) ^ n)
      (deriv (fun w => ∑' n, a n * (w - c) ^ n) z) := by
    refine h4.congr_fun fun n => ?_
    push_cast
    ring
  rw [h5.tsum_eq]
  exact hd.hasDerivAt

/-- **Corollary (all derivatives).** The sum `f` of a power series with radius `R > 0` has
complex derivatives of all orders on `D(c, R)`, and
`f^{(k)}(z) = ∑_{n ≥ k} n(n - 1) ⋯ (n - k + 1) aₙ (z - c)^{n-k}`.

In Lean: the series is written with `n + k` in place of `n`, so its coefficient is the falling
product `(n + k)(n + k - 1) ⋯ (n + 1)` times `a_{n+k}`. Each derivative is `iteratedDeriv`, and
it has a complex derivative at each point of the disc. -/
@[book "cor:cps-smooth"]
theorem powerSeries_iteratedDeriv (a : ℕ → ℂ) (c : ℂ) (k : ℕ) :
    ∀ z ∈ discOfConvergenceBook a c,
      DifferentiableAt ℂ (iteratedDeriv k fun z => ∑' n, a n * (z - c) ^ n) z ∧
        HasSum (fun n => ((n + k).descFactorial k : ℂ) * a (n + k) * (z - c) ^ n)
          (iteratedDeriv k (fun z => ∑' n, a n * (z - c) ^ n) z) := by
  -- the k-th derived series has the same disc, and its sum is the k-th derivative
  have key : ∀ k : ℕ,
      (FormalMultilinearSeries.ofScalars ℂ fun n =>
          ((n + k).descFactorial k : ℂ) * a (n + k)).radius =
        (FormalMultilinearSeries.ofScalars ℂ a).radius ∧
      ∀ z ∈ discOfConvergenceBook a c, iteratedDeriv k (fun z => ∑' n, a n * (z - c) ^ n) z =
        ∑' n, ((n + k).descFactorial k : ℂ) * a (n + k) * (z - c) ^ n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hc : (fun n : ℕ => ((n + (k + 1)).descFactorial (k + 1) : ℂ) * a (n + (k + 1))) =
          fun n : ℕ => ((n : ℂ) + 1) *
            (((n + 1 + k).descFactorial k : ℂ) * a (n + 1 + k)) := by
        funext n
        rw [show n + (k + 1) = n + 1 + k by ring, Nat.descFactorial_succ, Nat.add_sub_cancel]
        push_cast
        ring
      refine ⟨?_, fun z hz => ?_⟩
      · rw [hc]
        exact (derived_radius fun n => ((n + k).descFactorial k : ℂ) * a (n + k)).1.trans ih.1
      · have hev : iteratedDeriv k (fun z => ∑' n, a n * (z - c) ^ n) =ᶠ[𝓝 z]
            fun z => ∑' n, ((n + k).descFactorial k : ℂ) * a (n + k) * (z - c) ^ n :=
          eventually_of_mem (Metric.isOpen_eball.mem_nhds hz) ih.2
        have hd := hasDerivAt_powerSeries (fun n => ((n + k).descFactorial k : ℂ) * a (n + k)) c
          (z := z) (by rw [discOfConvergenceBook, ih.1]; exact hz)
        rw [iteratedDeriv_succ, hev.deriv_eq]
        exact hd.deriv.trans (tsum_congr fun n => congrArg (· * (z - c) ^ n) (congrFun hc n).symm)
  intro z hz
  have hz' : z ∈ discOfConvergenceBook (fun n => ((n + k).descFactorial k : ℂ) * a (n + k)) c := by
    rw [discOfConvergenceBook, (key k).1]
    exact hz
  constructor
  · have hev : iteratedDeriv k (fun z => ∑' n, a n * (z - c) ^ n) =ᶠ[𝓝 z]
        fun z => ∑' n, ((n + k).descFactorial k : ℂ) * a (n + k) * (z - c) ^ n :=
      eventually_of_mem (Metric.isOpen_eball.mem_nhds hz) (key k).2
    exact (hasDerivAt_powerSeries _ c hz').differentiableAt.congr_of_eventuallyEq hev
  · rw [(key k).2 z hz]
    exact ((cauchy_hadamard _ c).2.1 z hz').of_norm.hasSum

end Math3.N5
