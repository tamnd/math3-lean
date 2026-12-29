/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch05Asymptotic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# N23 Chapter 5: Expansions of holomorphic functions, and a differential equation

An expansion in all directions converges, an expansion in a sector can be differentiated in each
smaller sector, and the partial sums of the formal solution of `w'' = q w` satisfy the equation up
to a small error.
-/

namespace Math3.N23

open Asymptotics Bornology Filter Finset Topology

/-! ## All directions -/

/-- *All directions.* Let `f` be holomorphic for `|z| > R`, with `R ≥ 0`, and let
`f(z) ∼ ∑ a_n z^{-n}` as `z → ∞`, uniformly in all directions. Then the series converges to `f(z)`
for each `z` with `|z| > R`. -/
@[book "prop:asxp-convergent"]
theorem asxp_convergent {R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | R < ‖z‖}) {a : ℕ → ℂ}
    (h : HasAsymptoticExpansion (cobounded ℂ) (fun n z => z⁻¹ ^ n) f a) {z : ℂ} (hz : R < ‖z‖) :
    HasSum (fun n => a n * z⁻¹ ^ n) (f z) := by
  obtain ⟨ρ, hρ, hρz⟩ := exists_between hz
  have hρ0 : 0 < ρ := hR.trans_lt hρ
  set g : ℂ → ℂ := Function.update (fun w => f w⁻¹) 0 (a 0) with hg
  have hg1 (w : ℂ) (hw : w ≠ 0) : g w = f w⁻¹ := by rw [hg, Function.update_of_ne hw]
  let r : NNReal := ⟨ρ⁻¹, (inv_pos.2 hρ0).le⟩
  have hr : 0 < r := NNReal.coe_pos.1 (inv_pos.2 hρ0)
  have hr' : (r : ℝ) = ρ⁻¹ := rfl
  have hcont : ContinuousAt g 0 := by
    rw [hg, continuousAt_update_same]
    have h1 : Tendsto f (cobounded ℂ) (𝓝 (a 0)) := by simpa using h.tendsto_div 0
    exact h1.comp tendsto_inv₀_nhdsNE_zero
  have hdiff : DifferentiableOn ℂ g (Metric.closedBall 0 (r : ℝ)) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.closedBall_mem_nhds 0 (NNReal.coe_pos.2 hr))).1 ⟨?_, hcont⟩
    have h1 : DifferentiableOn ℂ (fun w : ℂ => f w⁻¹) (Metric.closedBall 0 (r : ℝ) \ {0}) := by
      refine hf.comp (fun w hw => (differentiableAt_inv hw.2).differentiableWithinAt)
        fun w hw => ?_
      have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw.2
      have hw1 : ‖w‖ ≤ ρ⁻¹ := by simpa [hr'] using hw.1
      have h2 : ρ ≤ ‖w⁻¹‖ := by
        rw [norm_inv]
        exact (le_inv_comm₀ hρ0 hw0).2 hw1
      exact hρ.trans_le h2
    exact h1.congr fun w hw => hg1 w hw.2
  have hps := hdiff.hasFPowerSeriesOnBall hr
  set p := cauchyPowerSeries g 0 r with hp
  -- the power series is an expansion of `f`
  have hexp : HasAsymptoticExpansion (cobounded ℂ) (fun n z => z⁻¹ ^ n) f fun n => p.coeff n := by
    refine ⟨h.isAsymptoticScale, fun N => ?_⟩
    have h1 := (hps.hasFPowerSeriesAt.isBigO_sub_partialSum_pow N).comp_tendsto
      (tendsto_inv₀_cobounded (α := ℂ))
    refine (h1.congr' ?_ (Eventually.of_forall fun z => ?_)).of_norm_right
    · filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz0
      rw [Function.comp_apply, zero_add, hg1 _ (inv_ne_zero hz0), inv_inv,
        FormalMultilinearSeries.partialSum]
      refine congrArg (fun s => f z - s) (sum_congr rfl fun n _ => ?_)
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
    · rw [Function.comp_apply, norm_pow]
  have ha : a = fun n => p.coeff n := h.unique hexp
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hR.trans_lt hz)
  have hmem : z⁻¹ ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.eball_coe, mem_ball_zero_iff, norm_inv, hr']
    exact inv_strictAnti₀ hρ0 hρz
  have h2 := hps.hasSum hmem
  rw [zero_add, hg1 _ (inv_ne_zero hz0), inv_inv] at h2
  refine h2.congr_fun fun n => ?_
  rw [ha, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]

/-! ## Differentiation in a sector -/

/-- The open sector `|z| > R`, `α < arg z < β`. The condition says that `z` has an argument between
`α` and `β`, so the sector can be of any opening. -/
def openSector (α β R : ℝ) : Set ℂ :=
  {z | R < ‖z‖ ∧ ∃ θ : ℝ, α < θ ∧ θ < β ∧ z = ‖z‖ * Complex.exp (θ * Complex.I)}

/-- The closed sector `α ≤ arg z ≤ β`. -/
def closedSector (α β : ℝ) : Set ℂ :=
  {z | ∃ θ : ℝ, α ≤ θ ∧ θ ≤ β ∧ z = ‖z‖ * Complex.exp (θ * Complex.I)}

/-- For `z` in a smaller closed sector the disc with the radius `δ |z|` lies in the sector. -/
theorem exists_closedBall_subset_openSector {α β α' β' : ℝ} (hα : α < α') (hβ : β' < β) :
    ∃ δ > 0, ∀ R : ℝ, 0 ≤ R → ∀ z ∈ closedSector α' β', 2 * R < ‖z‖ →
      Metric.closedBall z (δ * ‖z‖) ⊆ openSector α β R ∧
        ∀ ζ ∈ Metric.closedBall z (δ * ‖z‖), ‖z‖ / 2 ≤ ‖ζ‖ := by
  have hε : 0 < min (α' - α) (β - β') := lt_min (sub_pos.2 hα) (sub_pos.2 hβ)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1
    (Complex.continuousAt_arg Complex.one_mem_slitPlane) _ hε
  refine ⟨min (δ / 2) (1 / 2), by positivity, fun R hR z hz hRz => ?_⟩
  obtain ⟨θ, hθ1, hθ2, hθ⟩ := hz
  have hz0 : 0 < ‖z‖ := by linarith
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  have hhalf (ζ : ℂ) (hζ : ζ ∈ Metric.closedBall z (min (δ / 2) (1 / 2) * ‖z‖)) :
      ‖z‖ / 2 ≤ ‖ζ‖ := by
    rw [mem_closedBall_iff_norm] at hζ
    have h1 : min (δ / 2) (1 / 2) * ‖z‖ ≤ 1 / 2 * ‖z‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hz0.le
    have h2 := norm_sub_norm_le z ζ
    rw [norm_sub_rev] at h2
    linarith
  refine ⟨fun ζ hζ => ?_, hhalf⟩
  have hζ1 := hhalf ζ hζ
  refine ⟨by linarith, θ + Complex.arg (ζ / z), ?_⟩
  have h1 : dist (ζ / z) 1 < δ := by
    rw [mem_closedBall_iff_norm] at hζ
    have h2 : ζ / z - 1 = (ζ - z) / z := by
      field_simp
    rw [dist_eq_norm, h2, norm_div, div_lt_iff₀ hz0]
    refine hζ.trans_lt (mul_lt_mul_of_pos_right ?_ hz0)
    exact (min_le_left _ _).trans_lt (by linarith)
  have h3 := hδ' h1
  rw [Complex.arg_one, dist_zero_right, Real.norm_eq_abs, lt_min_iff, abs_lt, abs_lt] at h3
  refine ⟨by linarith [h3.1.1], by linarith [h3.2.2], ?_⟩
  have h4 := Complex.norm_mul_exp_arg_mul_I (ζ / z)
  have h5 : ((‖ζ / z‖ : ℝ) : ℂ) = ‖ζ‖ / ‖z‖ := by rw [norm_div, Complex.ofReal_div]
  have h6 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  calc ζ = z * (ζ / z) := by field_simp
    _ = (‖z‖ * Complex.exp (θ * Complex.I)) *
        (‖ζ / z‖ * Complex.exp (Complex.arg (ζ / z) * Complex.I)) := by rw [h4, ← hθ]
    _ = ‖ζ‖ * (Complex.exp (θ * Complex.I) *
        Complex.exp (Complex.arg (ζ / z) * Complex.I)) := by
        rw [h5]
        field_simp
    _ = ‖ζ‖ * Complex.exp (((θ + Complex.arg (ζ / z) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← add_mul, Complex.ofReal_add]

/-- The powers `z^{-(n + m)}` are a scale as `z → ∞` in `D`. -/
theorem isAsymptoticScale_inv_pow_add (D : Set ℂ) (m : ℕ) :
    IsAsymptoticScale (cobounded ℂ ⊓ 𝓟 D) fun n z => z⁻¹ ^ (n + m) := by
  have h := isAsymptoticScale_inv_pow D
  refine ⟨fun n => h.eventually_ne_zero (n + m), fun n => ?_⟩
  have h1 := h.isLittleO_succ (n + m)
  rwa [show n + m + 1 = n + 1 + m by lia] at h1

private theorem hasDerivAt_inv_pow_mul (c : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun z : ℂ => c * z⁻¹ ^ n) (-(n : ℂ) * c * z⁻¹ ^ (n + 1)) z := by
  refine (((hasDerivAt_inv hz).fun_pow n).const_mul c).congr_deriv ?_
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, ← inv_pow]
    ring

/-- *Differentiation in a sector.* Let `R ≥ 0`, and let `f` be holomorphic for `|z| > R`,
`α < arg z < β`. Suppose that `f(z) ∼ ∑ a_n z^{-n}` as `z → ∞`, uniformly in this sector. Then
`f'(z) ∼ -∑_{n ≥ 1} n a_n z^{-n-1}`, uniformly in each smaller closed sector
`α' ≤ arg z ≤ β'` with `α < α'` and `β' < β`. In Lean the sum starts at `0`, with `n + 1` in place
of `n`. The condition `β ≤ α + 2π` of the book is not needed. -/
@[book "thm:asxp-differentiation"]
theorem asxp_differentiation {α β R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openSector α β R)) {a : ℕ → ℂ}
    (h : HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 (openSector α β R)) (fun n z => z⁻¹ ^ n) f a)
    {α' β' : ℝ} (hα : α < α') (hβ : β' < β) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 (closedSector α' β')) (fun n z => z⁻¹ ^ (n + 2))
      (deriv f) fun n => -((n + 1 : ℕ) : ℂ) * a (n + 1) := by
  refine ⟨isAsymptoticScale_inv_pow_add _ 2, fun N => ?_⟩
  obtain ⟨δ, hδ, hδ'⟩ := exists_closedBall_subset_openSector hα hβ
  obtain ⟨C, hC, hC'⟩ := (h.isBigO (N + 1)).exists_pos
  obtain ⟨ρ, -, hρ⟩ := (hasBasis_cobounded_norm.eventually_iff).1
    (eventually_inf_principal.1 hC'.bound)
  set r : ℂ → ℂ := fun z => f z - ∑ n ∈ range (N + 1), a n * z⁻¹ ^ n with hr
  have hr1 : DifferentiableOn ℂ r (openSector α β R) := by
    refine hf.sub (DifferentiableOn.fun_sum fun n _ => fun z hz => ?_)
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hR.trans_lt hz.1)
    exact (hasDerivAt_inv_pow_mul (a n) n hz0).differentiableAt.differentiableWithinAt
  refine IsBigO.of_bound (C * 2 ^ (N + 1) / δ) (eventually_inf_principal.2 ?_)
  refine (hasBasis_cobounded_norm.eventually_iff).2 ⟨2 * R + 2 * |ρ| + 1, trivial, ?_⟩
  intro z hz hzs
  have hz' : 2 * R + 2 * |ρ| + 1 ≤ ‖z‖ := hz
  have hρ0 := abs_nonneg ρ
  have hz0 : 0 < ‖z‖ := by linarith
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  obtain ⟨hsub, hhalf⟩ := hδ' R hR z hzs (by linarith)
  have hδz : 0 < δ * ‖z‖ := mul_pos hδ hz0
  have hzS : z ∈ openSector α β R := hsub (Metric.mem_closedBall_self hδz.le)
  have hnhds : openSector α β R ∈ 𝓝 z :=
    mem_of_superset (Metric.closedBall_mem_nhds z hδz) hsub
  -- Cauchy's estimate for the error
  have h1 : ‖deriv r z‖ ≤ C * (2 / ‖z‖) ^ (N + 1) / (δ * ‖z‖) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδz (hr1.diffContOnCl_ball hsub)
      fun ζ hζ => ?_
    have hζ' : ζ ∈ Metric.closedBall z (δ * ‖z‖) := Metric.sphere_subset_closedBall hζ
    have h2 := hhalf ζ hζ'
    have h3 : ρ ≤ ‖ζ‖ := by linarith [le_abs_self ρ]
    have h4 := hρ h3 (hsub hζ')
    refine h4.trans ?_
    have h5 : ‖ζ‖⁻¹ ≤ 2 / ‖z‖ := by
      rw [← inv_div]
      exact inv_anti₀ (by positivity) h2
    rw [norm_pow, norm_inv]
    gcongr
  -- the derivative of the error
  have h2 : deriv r z = deriv f z - ∑ n ∈ range N,
      -((n + 1 : ℕ) : ℂ) * a (n + 1) * z⁻¹ ^ (n + 2) := by
    have h3 : HasDerivAt r (deriv f z - ∑ n ∈ range (N + 1),
        -(n : ℂ) * a n * z⁻¹ ^ (n + 1)) z :=
      (hf.differentiableAt hnhds).hasDerivAt.sub
        (HasDerivAt.fun_sum fun n _ => hasDerivAt_inv_pow_mul (a n) n hzne)
    rw [h3.deriv, sum_range_succ']
    simp
  rw [← h2]
  refine h1.trans (le_of_eq ?_)
  rw [norm_pow, norm_inv, div_pow, inv_pow]
  field_simp
  rw [← pow_succ]

/-! ## The formal solution of a differential equation -/

section PartialSums

theorem coeff_cutPoly_of_le (a : ℕ → ℂ) {N d : ℕ} (hd : N ≤ d) : (cutPoly a N).coeff d = 0 := by
  rw [cutPoly, Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun n hn => ?_
  have h1 := mem_range.1 hn
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by lia), mul_zero]

variable (κ ρ : ℂ)

/-- The function `e^{κx} x^{ρ - k}`. -/
private noncomputable def expPow (k : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (κ * x) * (x : ℂ) ^ (ρ - k)

private theorem expPow_eq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    expPow κ ρ k x = Complex.exp (κ * x) * (x : ℂ) ^ ρ * (x : ℂ)⁻¹ ^ k := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [expPow, Complex.cpow_sub _ _ hx0, Complex.cpow_natCast, inv_pow]
  ring

private theorem hasDerivAt_expPow (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (expPow κ ρ k) (κ * expPow κ ρ k x + (ρ - k) * expPow κ ρ (k + 1) x) x := by
  have hs : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 hx
  have h1 : HasDerivAt (fun z : ℂ => Complex.exp (κ * z)) (Complex.exp (κ * x) * (κ * 1)) (x : ℂ) :=
    ((hasDerivAt_id' (x : ℂ)).const_mul κ).cexp
  have h2 : HasDerivAt (fun z : ℂ => z ^ (ρ - k)) ((ρ - k) * (x : ℂ) ^ (ρ - k - 1)) (x : ℂ) :=
    (Complex.hasStrictDerivAt_cpow_const hs).hasDerivAt
  refine (h1.mul h2).comp_ofReal.congr_deriv ?_
  have h3 : ρ - ((k + 1 : ℕ) : ℂ) = ρ - k - 1 := by
    push_cast
    ring
  rw [expPow, expPow, h3]
  ring

/-- *Partial sums in the equation.* Let `κ ≠ 0`, let `q` be a function with the expansion
`q(x) ∼ κ² + ∑_{j ≥ 1} q_j x^{-j}` as `x → ∞`, let `ρ = q₁ / (2κ)`, `a₀ = 1` and, for `k ≥ 1`,
`a_k = 1 / (2κk) ((ρ - k + 1)(ρ - k) a_{k-1} - ∑_{2 ≤ j ≤ k+1} q_j a_{k+1-j})`. For
`W_N(x) = e^{κx} x^ρ ∑_{k < N} a_k x^{-k}` we have `W_N'' - q W_N = e^{κx} x^ρ g_N(x)` with
`g_N(x) = O(x^{-N-1})`. In Lean `Q 0 = κ²` and `Q j = q_j`, and the recursion has `k + 1` in place
of `k`. The number `a₀` can be any number. -/
@[book "lem:asxp-partial-sums"]
theorem asxp_partial_sums {κ ρ : ℂ} (hκ : κ ≠ 0) {q : ℝ → ℂ} {Q a : ℕ → ℂ}
    (hq : HasAsymptoticExpansion atTop (fun n (x : ℝ) => (x : ℂ)⁻¹ ^ n) q Q) (hQ : Q 0 = κ ^ 2)
    (hρ : ρ = Q 1 / (2 * κ))
    (ha : ∀ k : ℕ, a (k + 1) = 1 / (2 * κ * ((k + 1 : ℕ) : ℂ)) *
      ((ρ - (k + 1 : ℕ) + 1) * (ρ - (k + 1 : ℕ)) * a k -
        ∑ j ∈ Icc 2 (k + 2), Q j * a (k + 2 - j))) (N : ℕ) {W : ℝ → ℂ}
    (hW : ∀ x : ℝ, W x = Complex.exp (κ * x) * (x : ℂ) ^ ρ *
      ∑ k ∈ range N, a k * (x : ℂ)⁻¹ ^ k) :
    ∃ g : ℝ → ℂ, (∀ x : ℝ, 0 < x →
      deriv (deriv W) x - q x * W x = Complex.exp (κ * x) * (x : ℂ) ^ ρ * g x) ∧
      g =O[atTop] fun x : ℝ => (x : ℂ)⁻¹ ^ (N + 1) := by
  -- the polynomial in `1/x` from the second derivative
  set P : Polynomial ℂ := cutPoly (fun k => κ ^ 2 * a k) N +
    Polynomial.X * cutPoly (fun k => 2 * κ * (ρ - k) * a k) N +
    Polynomial.X ^ 2 * cutPoly (fun k => (ρ - k) * (ρ - k - 1) * a k) N with hP
  have hw : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := tendsto_of_scale hq.isAsymptoticScale
  refine ⟨fun x => P.eval (x : ℂ)⁻¹ - q x * (cutPoly a N).eval (x : ℂ)⁻¹, fun x hx => ?_, ?_⟩
  · -- the second derivative
    have hW1 (y : ℝ) (hy : 0 < y) : W y = ∑ k ∈ range N, a k * expPow κ ρ k y := by
      rw [hW, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [expPow_eq κ ρ k hy]
      ring
    have hd1 (y : ℝ) (hy : 0 < y) : deriv W y = ∑ k ∈ range N,
        a k * (κ * expPow κ ρ k y + (ρ - k) * expPow κ ρ (k + 1) y) := by
      have h1 : HasDerivAt (fun y => ∑ k ∈ range N, a k * expPow κ ρ k y) (∑ k ∈ range N,
          a k * (κ * expPow κ ρ k y + (ρ - k) * expPow κ ρ (k + 1) y)) y :=
        HasDerivAt.fun_sum fun k _ => (hasDerivAt_expPow κ ρ k hy).const_mul (a k)
      refine (h1.congr_of_eventuallyEq ?_).deriv
      filter_upwards [Ioi_mem_nhds hy] with t ht using hW1 t ht
    have hd2 : deriv (deriv W) x = ∑ k ∈ range N,
        a k * (κ * (κ * expPow κ ρ k x + (ρ - k) * expPow κ ρ (k + 1) x) +
          (ρ - k) * (κ * expPow κ ρ (k + 1) x +
            (ρ - (k + 1 : ℕ)) * expPow κ ρ (k + 1 + 1) x)) := by
      have h1 : HasDerivAt (fun y => ∑ k ∈ range N,
          a k * (κ * expPow κ ρ k y + (ρ - k) * expPow κ ρ (k + 1) y)) (∑ k ∈ range N,
          a k * (κ * (κ * expPow κ ρ k x + (ρ - k) * expPow κ ρ (k + 1) x) +
            (ρ - k) * (κ * expPow κ ρ (k + 1) x +
              (ρ - (k + 1 : ℕ)) * expPow κ ρ (k + 1 + 1) x))) x :=
        HasDerivAt.fun_sum fun k _ => (((hasDerivAt_expPow κ ρ k hx).const_mul κ).add
          ((hasDerivAt_expPow κ ρ (k + 1) hx).const_mul (ρ - k))).const_mul (a k)
      refine (h1.congr_of_eventuallyEq ?_).deriv
      filter_upwards [Ioi_mem_nhds hx] with t ht using hd1 t ht
    have h3 : deriv (deriv W) x =
        Complex.exp (κ * x) * (x : ℂ) ^ ρ * P.eval (x : ℂ)⁻¹ := by
      rw [hd2, hP]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow,
        eval_cutPoly]
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [expPow_eq κ ρ k hx, expPow_eq κ ρ (k + 1) hx, expPow_eq κ ρ (k + 1 + 1) hx]
      push_cast
      ring
    beta_reduce
    rw [h3, hW, eval_cutPoly]
    ring
  · -- the size of the error
    have hrec (k : ℕ) : 2 * κ * ((k + 1 : ℕ) : ℂ) * a (k + 1) =
        (ρ - (k + 1 : ℕ) + 1) * (ρ - (k + 1 : ℕ)) * a k -
          ∑ j ∈ Icc 2 (k + 2), Q j * a (k + 2 - j) := by
      have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
      rw [ha k]
      field_simp
    have hQ1 : Q 1 = 2 * κ * ρ := by
      rw [hρ]
      field_simp
    have hcoeff : ∀ d < N + 1, (P - cutPoly Q (N + 1) * cutPoly a N).coeff d = 0 := by
      intro d hd
      have hb (k : ℕ) (c : ℕ → ℂ) :
          (cutPoly (fun k => c k * a k) N).coeff k = c k * (cutPoly a N).coeff k := by
        rcases lt_or_ge k N with h | h
        · rw [coeff_cutPoly _ h, coeff_cutPoly _ h]
        · rw [coeff_cutPoly_of_le _ h, coeff_cutPoly_of_le _ h, mul_zero]
      have hprod : (cutPoly Q (N + 1) * cutPoly a N).coeff d =
          ∑ k ∈ range (d + 1), Q k * (cutPoly a N).coeff (d - k) := by
        rw [Polynomial.coeff_mul,
          ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Q i * (cutPoly a N).coeff j)]
        refine sum_congr rfl fun x hx => ?_
        have h1 := mem_antidiagonal.1 hx
        rw [coeff_cutPoly Q (by lia)]
      rw [Polynomial.coeff_sub, hprod, hP, Polynomial.coeff_add, Polynomial.coeff_add]
      rcases d with _ | _ | m
      · rw [hb 0 fun _ => κ ^ 2, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero]
        simp [hQ]
      · rw [hb 1 fun _ => κ ^ 2, Polynomial.coeff_X_mul, hb 0 fun k => 2 * κ * (ρ - k)]
        have h1 : (Polynomial.X ^ 2 *
            cutPoly (fun k => (ρ - k) * (ρ - k - 1) * a k) N).coeff (0 + 1) = 0 := by
          rw [pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.mul_coeff_zero,
            Polynomial.coeff_X_zero, zero_mul]
        rw [h1, sum_range_succ, sum_range_one, zero_add, Nat.sub_self, Nat.sub_zero, hQ, hQ1]
        push_cast
        ring
      · have hm : m + 1 < N := by lia
        have h1 : (Polynomial.X ^ 2 *
            cutPoly (fun k => (ρ - k) * (ρ - k - 1) * a k) N).coeff (m + 1 + 1) =
              (ρ - m) * (ρ - m - 1) * a m := by
          rw [show m + 1 + 1 = m + 2 by lia, Polynomial.coeff_X_pow_mul,
            coeff_cutPoly _ (by lia)]
        have h2 : ∑ k ∈ range (m + 1), Q (k + 1 + 1) *
            (cutPoly a N).coeff (m + 1 + 1 - (k + 1 + 1)) =
              ∑ j ∈ Icc 2 (m + 2), Q j * a (m + 2 - j) := by
          rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
            show m + 2 + 1 - 2 = m + 1 by lia]
          refine sum_congr rfl fun k _ => ?_
          rw [coeff_cutPoly a (by lia), show k + 1 + 1 = 2 + k by lia]
        rw [hb (m + 1 + 1) fun _ => κ ^ 2, Polynomial.coeff_X_mul, h1,
          hb (m + 1) fun k => 2 * κ * (ρ - k), sum_range_succ', sum_range_succ', h2, Nat.sub_zero,
          show m + 1 + 1 - (0 + 1) = m + 1 by lia, coeff_cutPoly a hm, zero_add, hQ, hQ1]
        have h3 := hrec m
        push_cast at h3 ⊢
        linear_combination -h3
    have h1 := isBigO_eval_pow hw hcoeff
    have h2 := (hq.isBigO (N + 1)).mul (isBigO_eval_one hw (cutPoly a N))
    simp only [mul_one] at h2
    refine (h1.sub h2).congr_left fun x => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, eval_cutPoly]
    ring

end PartialSums

end Math3.N23
