/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Math3.N23.Ch01Gamma

/-!
# N23 Chapter 1: holomorphic integrals and the series of the digamma function

The lemma on holomorphic integrals over a half-line, the series of the digamma function and of the
polygamma functions, and the sums of rational functions.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory
open scoped Real Nat

/-! ## Holomorphic integrals over a half-line -/

/-- The hypothesis of the lemma on holomorphic integrals: `f t` is holomorphic on `D` for each
`t > 0`, `f` is measurable in `t`, and on each compact subset of `D` there is an integrable
bound. -/
structure IsDominatedFamily (D : Set ℂ) (f : ℝ → ℂ → ℂ) : Prop where
  /-- The functions of `t` are measurable. -/
  meas : ∀ z ∈ D, AEStronglyMeasurable (fun t => f t z) (volume.restrict (Ioi 0))
  /-- The functions of `z` are holomorphic. -/
  diff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableOn ℂ (f t) D
  /-- There is an integrable bound for each compact subset. -/
  bound : ∀ K ⊆ D, IsCompact K → ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
    ∀ t ∈ Ioi (0 : ℝ), ∀ z ∈ K, ‖f t z‖ ≤ g t

theorem IsDominatedFamily.integrableOn {D : Set ℂ} {f : ℝ → ℂ → ℂ} (h : IsDominatedFamily D f)
    {z : ℂ} (hz : z ∈ D) : IntegrableOn (fun t => f t z) (Ioi 0) := by
  obtain ⟨g, hg, hb⟩ := h.bound {z} (singleton_subset_iff.2 hz) isCompact_singleton
  exact Integrable.mono' hg (h.meas z hz)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => hb t ht z rfl))

/-- The derivatives in `z` satisfy the same hypothesis, by the inequality of Cauchy. -/
theorem IsDominatedFamily.deriv {D : Set ℂ} (hD : IsOpen D) {f : ℝ → ℂ → ℂ}
    (h : IsDominatedFamily D f) : IsDominatedFamily D fun t => deriv (f t) := by
  refine ⟨fun z hz => ?_, fun t ht => (h.diff t ht).deriv hD, fun K hKD hK => ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hD z hz
    set c : ℕ → ℂ := fun n => ((δ / 2 / ((n : ℝ) + 1) : ℝ) : ℂ) with hc
    have hc0 : Tendsto c atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 : Tendsto (fun n : ℕ => δ / 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
        rwa [Complex.ofReal_zero] at h2
      · have : δ / 2 / ((n : ℝ) + 1) ≠ 0 := by positivity
        simpa only [hc, mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero] using this
    have hcm (n : ℕ) : z + c n ∈ D := by
      refine hball ?_
      have h1 : δ / 2 / ((n : ℝ) + 1) ≤ δ / 2 :=
        div_le_self (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])
      have h2 : 0 ≤ δ / 2 / ((n : ℝ) + 1) := by positivity
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hc, Complex.norm_of_nonneg h2]
      linarith
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => (c n)⁻¹ • (f t (z + c n) - f t z))
      (fun n => ((h.meas _ (hcm n)).sub (h.meas z hz)).const_smul (c n)⁻¹)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
    have h1 := ((h.diff t ht).differentiableAt (hD.mem_nhds hz)).hasDerivAt
    exact h1.tendsto_slope_zero.comp hc0
  · obtain ⟨δ, hδ, hδD⟩ := hK.exists_cthickening_subset_open hD hKD
    obtain ⟨g, hg, hb⟩ := h.bound _ hδD hK.cthickening
    refine ⟨fun t => g t / δ, hg.div_const _, fun t ht z hz => ?_⟩
    have h1 : Metric.closedBall z δ ⊆ Metric.cthickening δ K :=
      Metric.closedBall_subset_cthickening hz δ
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
      ((h.diff t ht).diffContOnCl_ball (h1.trans hδD))
      fun w hw => hb t ht w (h1 (Metric.sphere_subset_closedBall hw))

/-- The integral has the integral of the derivatives as its derivative. -/
theorem IsDominatedFamily.hasDerivAt {D : Set ℂ} (hD : IsOpen D) {f : ℝ → ℂ → ℂ}
    (h : IsDominatedFamily D f) {z : ℂ} (hz : z ∈ D) :
    HasDerivAt (fun z => ∫ t in Ioi (0 : ℝ), f t z)
      (∫ t in Ioi (0 : ℝ), _root_.deriv (f t) z) z := by
  have h' := h.deriv hD
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hz)
  obtain ⟨g, hg, hb⟩ := h'.bound _ hball (isCompact_closedBall z δ)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => f t z) (F' := fun z t => _root_.deriv (f t) z) (bound := g)
    (Metric.closedBall_mem_nhds z hδ) ?_ (h.integrableOn hz) (h'.meas z hz) ?_ hg ?_).2
  · filter_upwards [hD.mem_nhds hz] with w hw using h.meas w hw
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht w hw => hb t ht w hw)
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht w hw =>
      ((h.diff t ht).differentiableAt (hD.mem_nhds (hball hw))).hasDerivAt)

theorem IsDominatedFamily.iteratedDeriv {D : Set ℂ} (hD : IsOpen D) (n : ℕ) :
    ∀ {f : ℝ → ℂ → ℂ}, IsDominatedFamily D f → ∀ z ∈ D,
      IntegrableOn (fun t => iteratedDeriv n (f t) z) (Ioi 0) ∧
      _root_.iteratedDeriv n (fun z => ∫ t in Ioi (0 : ℝ), f t z) z =
        ∫ t in Ioi (0 : ℝ), _root_.iteratedDeriv n (f t) z := by
  induction n with
  | zero =>
    intro f h z hz
    simp only [iteratedDeriv_zero]
    exact ⟨h.integrableOn hz, trivial⟩
  | succ n ih =>
    intro f h z hz
    have h1 := ih (h.deriv hD) z hz
    simp only [iteratedDeriv_succ']
    refine ⟨h1.1, ?_⟩
    rw [← h1.2]
    refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
    filter_upwards [hD.mem_nhds hz] with w hw using (h.hasDerivAt hD hw).deriv

/-- *Holomorphic integrals over a half-line.* Let `D ⊆ ℂ` be open, let `f(t, z)` be measurable in
`t > 0` for each `z ∈ D` (a measurable function on `(0, ∞) × D` has this property), and
let `z ↦ f(t, z)` be holomorphic on `D` for each `t > 0`. Suppose that for each compact set `K ⊆ D`
there is an integrable `g_K` with `|f(t, z)| ≤ g_K(t)` for all `t > 0` and `z ∈ K`. Then
`F(z) = ∫_0^∞ f(t, z) dt` is holomorphic on `D`, and for each `n`
`F^{(n)}(z) = ∫_0^∞ ∂^n f / ∂z^n (t, z) dt`, where the integral converges absolutely. -/
@[book "lem:gmfn-parameter"]
theorem gmfn_parameter {D : Set ℂ} (hD : IsOpen D) {f : ℝ → ℂ → ℂ}
    (hm : ∀ z ∈ D, AEStronglyMeasurable (fun t => f t z) (volume.restrict (Ioi 0)))
    (hf : ∀ t ∈ Ioi (0 : ℝ), DifferentiableOn ℂ (f t) D)
    (hb : ∀ K ⊆ D, IsCompact K → ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ t ∈ Ioi (0 : ℝ), ∀ z ∈ K, ‖f t z‖ ≤ g t) :
    DifferentiableOn ℂ (fun z => ∫ t in Ioi (0 : ℝ), f t z) D ∧
    ∀ n : ℕ, ∀ z ∈ D, IntegrableOn (fun t => iteratedDeriv n (f t) z) (Ioi 0) ∧
      iteratedDeriv n (fun z => ∫ t in Ioi (0 : ℝ), f t z) z =
        ∫ t in Ioi (0 : ℝ), iteratedDeriv n (f t) z :=
  have h : IsDominatedFamily D f := ⟨hm, hf, hb⟩
  ⟨fun _ hz => (h.hasDerivAt hD hz).differentiableAt.differentiableWithinAt,
    fun n z hz => h.iteratedDeriv hD n z hz⟩

/-! ## The domain of the digamma function -/

/-- The set `ℂ \ {0, -1, -2, …}`. -/
def digammaDomain : Set ℂ := {z | ∀ m : ℕ, z ≠ -(m : ℂ)}

theorem digammaDomain_eq : digammaDomain = (range fun m : ℕ => -(m : ℂ))ᶜ := by
  ext z
  simp only [digammaDomain, mem_ofPred_eq, mem_compl_iff, mem_range, not_exists]
  exact forall_congr' fun m => ne_comm

theorem isOpen_digammaDomain : IsOpen digammaDomain := by
  have h := ((Homeomorph.neg ℂ).isClosedEmbedding.comp
    (Complex.isUniformEmbedding_ofReal.isClosedEmbedding.comp
      Nat.isClosedEmbedding_coe_real)).isClosed_range
  have e : (⇑(Homeomorph.neg ℂ) ∘ ((↑) : ℝ → ℂ) ∘ ((↑) : ℕ → ℝ)) = fun m : ℕ => -(m : ℂ) := by
    ext m
    simp
  rw [e] at h
  rw [digammaDomain_eq]
  exact h.isOpen_compl

theorem isPreconnected_digammaDomain : IsPreconnected digammaDomain := by
  rw [digammaDomain_eq]
  refine ((countable_range _).isPathConnected_compl_of_one_lt_rank ?_).isConnected.isPreconnected
  rw [Complex.rank_real_complex]
  exact Cardinal.one_lt_two

theorem mem_digammaDomain_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ digammaDomain := by
  intro m h
  rw [h, Complex.neg_re, Complex.natCast_re] at hz
  linarith [m.cast_nonneg (α := ℝ)]

theorem add_natCast_mem_digammaDomain {z : ℂ} (hz : z ∈ digammaDomain) (n : ℕ) :
    z + n ∈ digammaDomain := by
  intro m h
  refine hz (m + n) ?_
  push_cast
  linear_combination h

theorem add_natCast_ne_zero {z : ℂ} (hz : z ∈ digammaDomain) (n : ℕ) : z + n ≠ 0 := fun h =>
  hz n (by linear_combination h)

/-- On a compact subset of `ℂ \ {0, -1, -2, …}` the numbers `|z + n|` are at least `c (n + 1)`, for
some `c > 0`. -/
theorem exists_mul_le_norm_add {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ digammaDomain) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), ∀ z ∈ K, c * ((n : ℝ) + 1) ≤ ‖z + n‖ := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have h1 (N : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n < N, ∀ z ∈ K, c * ((n : ℝ) + 1) ≤ ‖z + n‖ := by
    induction N with
    | zero => exact ⟨1, one_pos, fun n hn => absurd hn n.not_lt_zero⟩
    | succ N ih =>
      obtain ⟨c, hc, hc'⟩ := ih
      obtain ⟨d, hd, hd'⟩ := hK.exists_forall_le' (f := fun z : ℂ => ‖z + N‖) (a := 0)
        (by fun_prop) (fun z hz => norm_pos_iff.2 (add_natCast_ne_zero (hKD hz) N))
      have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      refine ⟨min c (d / ((N : ℝ) + 1)), lt_min hc (by positivity), fun n hn z hz => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hc' n h z hz)
      · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hN.le).trans ?_
        rw [div_mul_cancel₀ _ hN.ne']
        exact hd' z hz
  obtain ⟨c, hc, hc'⟩ := h1 ⌈2 * R + 1⌉₊
  refine ⟨min c (1 / 2), lt_min hc one_half_pos, fun n z hz => ?_⟩
  rcases lt_or_ge n ⌈2 * R + 1⌉₊ with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hc' n h z hz)
  · have h2 : 2 * R + 1 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast h)
    have h3 : (n : ℝ) ≤ ‖z + n‖ + ‖z‖ := by
      have := norm_sub_le (z + n) z
      rwa [add_sub_cancel_left, Complex.norm_natCast] at this
    have h4 := hR z hz
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    linarith

/-! ## Series of holomorphic functions with bounds on compact sets -/

/-- A series of holomorphic functions on an open set, with a summable bound on each compact subset,
has a holomorphic sum, and it can be differentiated term by term. -/
theorem hasDerivAt_tsum_of_compact_bound {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hb : ∀ K ⊆ U, IsCompact K → ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ u n)
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun z => ∑' n, F n z) (∑' n, deriv (F n) z) z := by
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  obtain ⟨u, hu, hu'⟩ := hb _ hball (isCompact_closedBall z δ)
  have hsub : Metric.ball z δ ⊆ U := Metric.ball_subset_closedBall.trans hball
  have h1 := Complex.hasSum_deriv_of_summable_norm hu (fun n => (hF n).mono hsub)
    Metric.isOpen_ball (fun n w hw => hu' n w (Metric.ball_subset_closedBall hw))
    (Metric.mem_ball_self hδ)
  have h2 := Complex.differentiableOn_tsum_of_summable_norm hu (fun n => (hF n).mono hsub)
    Metric.isOpen_ball (fun n w hw => hu' n w (Metric.ball_subset_closedBall hw))
  rw [h1.tsum_eq]
  exact (h2.differentiableAt (Metric.ball_mem_nhds z hδ)).hasDerivAt

/-! ## The digamma function on the positive real line -/

/-- On the positive real line `ψ` is the derivative of the real function `log Γ`. -/
theorem digamma_ofReal {x : ℝ} (hx : 0 < x) :
    digamma x = ((deriv (Real.log ∘ Real.Gamma) x : ℝ) : ℂ) := by
  have hne : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m h => by
    linarith [m.cast_nonneg (α := ℝ)]
  have h1 : HasDerivAt Real.Gamma (deriv Real.Gamma x) x :=
    (Real.differentiableAt_Gamma hne).hasDerivAt
  have h2 : HasDerivAt Complex.Gamma (deriv Complex.Gamma x) (x : ℂ) :=
    (Complex.differentiableAt_Gamma _ (mem_digammaDomain_of_re_pos (by simpa))).hasDerivAt
  have h3 : deriv Complex.Gamma x = ((deriv Real.Gamma x : ℝ) : ℂ) := by
    have h4 := h2.comp_ofReal
    simp only [Complex.Gamma_ofReal] at h4
    exact h4.unique h1.ofReal_comp
  have h5 : deriv (Real.log ∘ Real.Gamma) x = deriv Real.Gamma x / Real.Gamma x :=
    (h1.log (Real.Gamma_pos_of_pos hx).ne').deriv
  rw [digamma_apply, h3, h5, Complex.Gamma_ofReal, Complex.ofReal_div]

theorem monotoneOn_deriv_log_Gamma : MonotoneOn (deriv (Real.log ∘ Real.Gamma)) (Ioi 0) := by
  refine Real.convexOn_log_Gamma.monotoneOn_deriv fun x hx => ?_
  have hne : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m h => by
    have : (0 : ℝ) < x := hx
    linarith [m.cast_nonneg (α := ℝ)]
  exact (Real.differentiableAt_Gamma hne).log (Real.Gamma_pos_of_pos hx).ne'

/-- `ψ(x + n) - ψ(1 + n)` tends to `0`, for `0 < x ≤ 1`. -/
theorem tendsto_digamma_add_sub {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    Tendsto (fun n : ℕ => digamma (x + n) - digamma (1 + n)) atTop (𝓝 0) := by
  set g := deriv (Real.log ∘ Real.Gamma) with hg
  refine squeeze_zero_norm' ?_ (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : g (n + 1) = g n + 1 / n := by
    have h2 := Complex.digamma_apply_add_one (n : ℂ)
      (mem_digammaDomain_of_re_pos (by simpa using hn'))
    have h3 := digamma_ofReal hn'
    have h4 := digamma_ofReal (x := (n : ℝ) + 1) (by positivity)
    rw [digamma] at h3 h4
    push_cast at h3 h4
    rw [h3, h4, ← hg] at h2
    rw [one_div]
    refine Complex.ofReal_injective ?_
    push_cast
    exact h2
  have m1 : (n : ℝ) ∈ Ioi (0 : ℝ) := hn'
  have m2 : x + (n : ℝ) ∈ Ioi (0 : ℝ) := add_pos hx hn'
  have m3 : (n : ℝ) + 1 ∈ Ioi (0 : ℝ) := add_pos hn' one_pos
  have l1 : (n : ℝ) ≤ x + n := by linarith
  have l2 : x + (n : ℝ) ≤ n + 1 := by linarith
  have h5 : g n ≤ g (x + n) := monotoneOn_deriv_log_Gamma m1 m2 l1
  have h6 : g (x + n) ≤ g (n + 1) := monotoneOn_deriv_log_Gamma m2 m3 l2
  have h7 : digamma (x + n) - digamma (1 + n) = ((g (x + n) - g (n + 1) : ℝ) : ℂ) := by
    have h8 := digamma_ofReal (add_pos hx hn')
    have h9 := digamma_ofReal (add_pos hn' one_pos)
    push_cast at h8 h9 ⊢
    rw [h8, add_comm (1 : ℂ), h9]
  rw [h7, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-! ## The series of the digamma function -/

/-- The terms `1 / (n + 1) - 1 / (z + n)`. -/
noncomputable def digammaTerm (n : ℕ) (z : ℂ) : ℂ := 1 / ((n : ℂ) + 1) - 1 / (z + n)

theorem digammaTerm_bound {K : Set ℂ} (hKD : K ⊆ digammaDomain) (hK : IsCompact K) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ z ∈ K, ‖digammaTerm n z‖ ≤ u n := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨c, hc, hc'⟩ := exists_mul_le_norm_add hK hKD
  refine ⟨fun n => (|R| + 1) / c * (1 / ((n + 1 : ℕ) : ℝ) ^ 2),
    (((summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _), fun n z hz => ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn' : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hz' := add_natCast_ne_zero (hKD hz) n
  have h1 : digammaTerm n z = (z - 1) / (((n : ℂ) + 1) * (z + n)) := by
    rw [digammaTerm]
    field_simp
    ring
  have h2 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    have := Complex.norm_natCast (n + 1)
    push_cast at this
    exact this
  have h3 : ‖z - 1‖ ≤ |R| + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [hR z hz, le_abs_self R]
  rw [h1, norm_div, norm_mul, h2]
  calc ‖z - 1‖ / (((n : ℝ) + 1) * ‖z + n‖)
      ≤ (|R| + 1) / (((n : ℝ) + 1) * (c * ((n : ℝ) + 1))) := by
        gcongr
        exact hc' n z hz
    _ = (|R| + 1) / c * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
        push_cast
        field_simp

theorem differentiableOn_digammaTerm (n : ℕ) :
    DifferentiableOn ℂ (digammaTerm n) digammaDomain := by
  have h (z : ℂ) (hz : z ∈ digammaDomain) :
      DifferentiableAt ℂ (fun z : ℂ => 1 / ((n : ℂ) + 1) - 1 / (z + (n : ℂ))) z := by
    have h1 : z + (n : ℂ) ≠ 0 := add_natCast_ne_zero hz n
    have h2 : DifferentiableAt ℂ (fun z : ℂ => z + (n : ℂ)) z := by fun_prop
    have h3 : DifferentiableAt ℂ (fun z : ℂ => 1 / (z + (n : ℂ))) z :=
      (differentiableAt_const (1 : ℂ)).div h2 h1
    exact h3.const_sub _
  exact fun z hz => (h z hz).differentiableWithinAt

theorem summable_norm_digammaTerm {z : ℂ} (hz : z ∈ digammaDomain) :
    Summable fun n => ‖digammaTerm n z‖ := by
  obtain ⟨u, hu, hu'⟩ := digammaTerm_bound (singleton_subset_iff.2 hz) isCompact_singleton
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hu' n z rfl) hu

/-- The partial sums of the series, in terms of the values of `ψ`. -/
theorem digamma_eq_sum_digammaTerm {z : ℂ} (hz : z ∈ digammaDomain) (n : ℕ) :
    digamma z = -Real.eulerMascheroniConstant + ∑ k ∈ Finset.range n, digammaTerm k z +
      (digamma (z + n) - digamma (1 + n)) := by
  have h1 := Complex.digamma_apply_add_nat hz n
  have h2 := Complex.digamma_apply_add_nat (s := 1)
    (mem_digammaDomain_of_re_pos (by simp)) n
  rw [Complex.digamma_one] at h2
  rw [digamma, h1, h2]
  simp only [digammaTerm, Finset.sum_sub_distrib, one_div, add_comm (1 : ℂ)]
  ring

/-- `ψ(z) = -γ + ∑_{n ≥ 0} (1 / (n + 1) - 1 / (z + n))`. -/
theorem digamma_eq_tsum {z : ℂ} (hz : z ∈ digammaDomain) :
    digamma z = -Real.eulerMascheroniConstant + ∑' n, digammaTerm n z := by
  have hd1 : DifferentiableOn ℂ digamma digammaDomain := by
    have h1 : DifferentiableOn ℂ Complex.Gamma digammaDomain := fun z hz =>
      (Complex.differentiableAt_Gamma z hz).differentiableWithinAt
    refine ((h1.deriv isOpen_digammaDomain).div h1 fun z hz => Complex.Gamma_ne_zero hz).congr ?_
    intro z _
    exact digamma_apply z
  have hd2 : DifferentiableOn ℂ
      (fun z => -(Real.eulerMascheroniConstant : ℂ) + ∑' n, digammaTerm n z) digammaDomain :=
    fun z hz => ((hasDerivAt_tsum_of_compact_bound isOpen_digammaDomain
      differentiableOn_digammaTerm (fun K hKD hK => digammaTerm_bound hKD hK)
      hz).differentiableAt.const_add _).differentiableWithinAt
  have hreal (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) : digamma x =
      -Real.eulerMascheroniConstant + ∑' n, digammaTerm n x := by
    have hxD : (x : ℂ) ∈ digammaDomain := mem_digammaDomain_of_re_pos (by simpa)
    have h1 := ((summable_norm_digammaTerm hxD).of_norm.hasSum.tendsto_sum_nat.const_add
      (-(Real.eulerMascheroniConstant : ℂ))).add (tendsto_digamma_add_sub hx hx1)
    rw [add_zero] at h1
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) h1
    exact digamma_eq_sum_digammaTerm hxD n
  have h1D : (1 : ℂ) ∈ digammaDomain := mem_digammaDomain_of_re_pos (by simp)
  refine (hd1.analyticOnNhd isOpen_digammaDomain).eqOn_of_preconnected_of_frequently_eq
    (hd2.analyticOnNhd isOpen_digammaDomain) isPreconnected_digammaDomain h1D ?_ hz
  have hc : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_sub 1
      have h2 := (Complex.continuous_ofReal.tendsto (1 - 0)).comp h1
      rwa [sub_zero, Complex.ofReal_one] at h2
    · have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      rw [mem_compl_iff, mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj]
      linarith
  refine hc.frequently (Eventually.of_forall fun n => ?_).frequently
  have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have h4 : 1 / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  exact hreal _ (by linarith) (by linarith)

/-- `∑_{n ≥ 0} (1 / (n + 1) - 1 / (z + n)) = ψ(z) + γ`, as an absolutely convergent series. -/
theorem hasSum_digammaTerm {z : ℂ} (hz : z ∈ digammaDomain) :
    HasSum (fun n => digammaTerm n z) (digamma z + Real.eulerMascheroniConstant) := by
  have h := (summable_norm_digammaTerm hz).of_norm.hasSum
  rwa [show ∑' n, digammaTerm n z = digamma z + Real.eulerMascheroniConstant by
    rw [digamma_eq_tsum hz]; ring] at h

/-! ## The series of the polygamma functions -/

theorem polygamma_bound {m : ℕ} (hm : 1 ≤ m) {K : Set ℂ} (hKD : K ⊆ digammaDomain)
    (hK : IsCompact K) : ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n : ℕ, ∀ z ∈ K, ‖1 / ((n : ℂ) + z) ^ (m + 1)‖ ≤ u n := by
  obtain ⟨c, hc, hc'⟩ := exists_mul_le_norm_add hK hKD
  refine ⟨fun n => (1 / c) ^ (m + 1) * (1 / ((n + 1 : ℕ) : ℝ) ^ (m + 1)),
    (((summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.2 (by lia : 1 < m + 1))).mul_left _), fun n z hz => ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [norm_div, norm_one, norm_pow, add_comm (n : ℂ)]
  have h1 : (1 / c) ^ (m + 1) * (1 / ((n + 1 : ℕ) : ℝ) ^ (m + 1)) =
      1 / (c * ((n : ℝ) + 1)) ^ (m + 1) := by
    push_cast
    rw [mul_pow, one_div_pow, one_div_mul_one_div]
  refine le_of_le_of_eq ?_ h1.symm
  rw [← one_div_pow, ← one_div_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  exact one_div_le_one_div_of_le (by positivity) (hc' n z hz)

theorem hasDerivAt_one_div_pow {z : ℂ} (hz : z ∈ digammaDomain) (n m : ℕ) :
    HasDerivAt (fun z : ℂ => 1 / ((n : ℂ) + z) ^ (m + 1))
      (-((m : ℂ) + 1) * (1 / ((n : ℂ) + z) ^ (m + 2))) z := by
  have hne : (n : ℂ) + z ≠ 0 := by
    rw [add_comm]
    exact add_natCast_ne_zero hz n
  have h1 : HasDerivAt (fun z : ℂ => ((n : ℂ) + z) ^ (m + 1))
      (((m + 1 : ℕ) : ℂ) * ((n : ℂ) + z) ^ m * 1) z :=
    ((hasDerivAt_id' z).const_add (n : ℂ)).fun_pow (m + 1)
  have h2 : HasDerivAt (fun z : ℂ => (((n : ℂ) + z) ^ (m + 1))⁻¹)
      (-(((m + 1 : ℕ) : ℂ) * ((n : ℂ) + z) ^ m * 1) / (((n : ℂ) + z) ^ (m + 1)) ^ 2) z :=
    h1.inv (pow_ne_zero _ hne)
  simp only [one_div]
  refine h2.congr_deriv ?_
  push_cast
  field_simp
  ring

theorem iteratedDeriv_digamma {m : ℕ} (hm : 1 ≤ m) : ∀ z ∈ digammaDomain,
    iteratedDeriv m digamma z =
      (-1) ^ (m + 1) * (m ! : ℂ) * ∑' n : ℕ, 1 / ((n : ℂ) + z) ^ (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro z hz
    have h1 := (hasDerivAt_tsum_of_compact_bound isOpen_digammaDomain
      differentiableOn_digammaTerm (fun K hKD hK => digammaTerm_bound hKD hK) hz).const_add
        (-(Real.eulerMascheroniConstant : ℂ))
    have h2 : deriv digamma z = ∑' n, deriv (digammaTerm n) z := by
      rw [← h1.deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [isOpen_digammaDomain.mem_nhds hz] with w hw using digamma_eq_tsum hw
    rw [iteratedDeriv_one, h2]
    norm_num
    refine tsum_congr fun n => ?_
    have h3 := (hasDerivAt_one_div_pow hz n 0).const_sub (1 / ((n : ℂ) + 1))
    have h4 : digammaTerm n = fun z => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z) ^ (0 + 1) := by
      ext w
      rw [digammaTerm, zero_add, pow_one, add_comm w]
    rw [h4, h3.deriv]
    simp
  | succ m hm ih =>
    intro z hz
    have h1 := (hasDerivAt_tsum_of_compact_bound isOpen_digammaDomain
      (F := fun (n : ℕ) (z : ℂ) => 1 / ((n : ℂ) + z) ^ (m + 1))
      (fun n z hz => (hasDerivAt_one_div_pow hz n m).differentiableAt.differentiableWithinAt)
      (fun K hKD hK => polygamma_bound hm hKD hK) hz).const_mul ((-1) ^ (m + 1) * (m ! : ℂ))
    have h2 : deriv (iteratedDeriv m digamma) z = (-1) ^ (m + 1) * (m ! : ℂ) *
        ∑' n : ℕ, deriv (fun z : ℂ => 1 / ((n : ℂ) + z) ^ (m + 1)) z := by
      rw [← h1.deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [isOpen_digammaDomain.mem_nhds hz] with w hw using ih w hw
    rw [iteratedDeriv_succ, h2, tsum_congr fun n => (hasDerivAt_one_div_pow hz n m).deriv,
      tsum_mul_left, Nat.factorial_succ]
    push_cast
    ring

/-- *The series of the digamma function.* Let `z ∈ ℂ \ {0, -1, -2, …}`.

1. `ψ(z) = -γ - 1 / z + ∑_{n ≥ 1} (1 / n - 1 / (n + z))`.
2. `ψ^{(m)}(z) = (-1) ^ (m + 1) m! ∑_{n ≥ 0} 1 / (n + z) ^ (m + 1)` for each integer `m ≥ 1`.
3. `ψ(z + 1) = ψ(z) + 1 / z`.

The series in 1 and 2 converge absolutely, and uniformly on each compact subset `K` of the domain.
In Lean the index of the series in 1 is `n + 1` with `n ≥ 0`. -/
@[book "thm:gmfn-digamma-series"]
theorem gmfn_digamma_series :
    (∀ z ∈ digammaDomain,
      (Summable fun n : ℕ => ‖1 / ((n + 1 : ℕ) : ℂ) - 1 / (((n + 1 : ℕ) : ℂ) + z)‖) ∧
      digamma z = -Real.eulerMascheroniConstant - 1 / z +
        ∑' n : ℕ, (1 / ((n + 1 : ℕ) : ℂ) - 1 / (((n + 1 : ℕ) : ℂ) + z))) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ z ∈ digammaDomain,
      (Summable fun n : ℕ => ‖1 / ((n : ℂ) + z) ^ (m + 1)‖) ∧
      iteratedDeriv m digamma z =
        (-1) ^ (m + 1) * (m ! : ℂ) * ∑' n : ℕ, 1 / ((n : ℂ) + z) ^ (m + 1)) ∧
    (∀ z ∈ digammaDomain, digamma (z + 1) = digamma z + 1 / z) ∧
    ∀ K ⊆ digammaDomain, IsCompact K →
      TendstoUniformlyOn
        (fun (N : ℕ) (z : ℂ) =>
          ∑ n ∈ Finset.range N, (1 / ((n + 1 : ℕ) : ℂ) - 1 / (((n + 1 : ℕ) : ℂ) + z)))
        (fun z => ∑' n : ℕ, (1 / ((n + 1 : ℕ) : ℂ) - 1 / (((n + 1 : ℕ) : ℂ) + z))) atTop K ∧
      ∀ m : ℕ, 1 ≤ m → TendstoUniformlyOn
        (fun (N : ℕ) (z : ℂ) => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + z) ^ (m + 1))
        (fun z => ∑' n : ℕ, 1 / ((n : ℂ) + z) ^ (m + 1)) atTop K := by
  have key (n : ℕ) (z : ℂ) :
      1 / ((n + 1 : ℕ) : ℂ) - 1 / (((n + 1 : ℕ) : ℂ) + z) = digammaTerm n (z + 1) := by
    rw [digammaTerm]
    push_cast
    rw [show (n : ℂ) + 1 + z = z + 1 + n by ring]
  have hadd (z : ℂ) (hz : z ∈ digammaDomain) : z + 1 ∈ digammaDomain := by
    have := add_natCast_mem_digammaDomain hz 1
    rwa [Nat.cast_one] at this
  have hrec (z : ℂ) (hz : z ∈ digammaDomain) : digamma (z + 1) = digamma z + 1 / z := by
    rw [digamma, Complex.digamma_apply_add_one z hz, one_div]
  refine ⟨fun z hz => ⟨?_, ?_⟩, fun m hm z hz => ⟨?_, iteratedDeriv_digamma hm z hz⟩, hrec,
    fun K hKD hK => ⟨?_, fun m hm => ?_⟩⟩
  · simp only [key]
    exact summable_norm_digammaTerm (hadd z hz)
  · simp only [key]
    have h1 := digamma_eq_tsum (hadd z hz)
    rw [hrec z hz] at h1
    linear_combination h1
  · obtain ⟨u, hu, hu'⟩ := polygamma_bound hm (singleton_subset_iff.2 hz) isCompact_singleton
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hu' n z rfl) hu
  · simp only [key]
    obtain ⟨u, hu, hu'⟩ := digammaTerm_bound (K := (fun z => z + 1) '' K)
      (by rintro _ ⟨z, hz, rfl⟩; exact hadd z (hKD hz))
      (hK.image (continuous_id.add continuous_const))
    exact tendstoUniformlyOn_tsum_nat hu fun n z hz => hu' n _ ⟨z, hz, rfl⟩
  · obtain ⟨u, hu, hu'⟩ := polygamma_bound hm hKD hK
    exact tendstoUniformlyOn_tsum_nat hu hu'

/-- *Sums of rational functions.* Let `b_1, …, b_r` be complex numbers that are not in
`{0, -1, -2, …}`, and let `c_1, …, c_r` be complex numbers with `∑_i c_i = 0`. Then
`∑_{n ≥ 0} ∑_i c_i / (n + b_i) = -∑_i c_i ψ(b_i)`, and the series over `n` converges absolutely. The
book asks also that the `b_i` are different from each other, which is not needed. -/
@[book "cor:gmfn-rational-series"]
theorem gmfn_rational_series {r : ℕ} (b c : Fin r → ℂ) (hb : ∀ i, ∀ m : ℕ, b i ≠ -(m : ℂ))
    (hc : ∑ i, c i = 0) :
    (Summable fun n : ℕ => ‖∑ i, c i / ((n : ℂ) + b i)‖) ∧
    ∑' n : ℕ, ∑ i, c i / ((n : ℂ) + b i) = -∑ i, c i * digamma (b i) := by
  have h1 (n : ℕ) : ∑ i, c i / ((n : ℂ) + b i) = ∑ i, -(c i * digammaTerm n (b i)) := by
    have h2 (i : Fin r) : -(c i * digammaTerm n (b i)) =
        c i / ((n : ℂ) + b i) - c i * (1 / ((n : ℂ) + 1)) := by
      rw [digammaTerm, add_comm (b i)]
      ring
    simp only [h2, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hc, zero_mul, sub_zero]
  simp only [h1]
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sum_le _ _)
      (summable_sum fun i _ => ?_)
    simp only [norm_neg, norm_mul]
    exact (summable_norm_digammaTerm (hb i)).mul_left _
  · have h3 : HasSum (fun n => ∑ i, -(c i * digammaTerm n (b i)))
        (∑ i, -(c i * (digamma (b i) + Real.eulerMascheroniConstant))) :=
      hasSum_sum fun i _ => ((hasSum_digammaTerm (hb i)).mul_left _).neg
    rw [h3.tsum_eq, Finset.sum_neg_distrib]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hc, zero_mul, add_zero]

end Math3.N23
