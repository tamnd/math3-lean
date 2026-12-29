/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch01Digamma
import Math3.N23.Ch05Asymptotic
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# N23 Chapter 5: Integration of an expansion, and Watson's lemma

Integration of an expansion in powers of `1/x` term by term, Watson's lemma for Laplace integrals,
and the bound for the error after `N` terms.
-/

namespace Math3.N23

open Asymptotics Bornology Filter Finset Topology MeasureTheory
open scoped Real

/-! ## Integration term by term -/

theorem tendsto_ofReal_inv_atTop : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  simpa [Function.comp_def] using h

/-- The powers `x^{-(n + m)}` are a scale as `x → ∞`. -/
theorem isAsymptoticScale_ofReal_inv_pow (m : ℕ) :
    IsAsymptoticScale atTop fun (n : ℕ) (x : ℝ) => (x : ℂ)⁻¹ ^ (n + m) := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact pow_ne_zero _ (inv_ne_zero (by exact_mod_cast hx.ne'))
  · have h1 := ((isLittleO_one_iff ℂ).2 tendsto_ofReal_inv_atTop).mul_isBigO
      (isBigO_refl (fun x : ℝ => (x : ℂ)⁻¹ ^ (n + m)) atTop)
    refine h1.congr (fun x => ?_) fun x => one_mul _
    rw [← pow_succ', show n + 1 + m = n + m + 1 by lia]

theorem inv_pow_eq_rpow {t : ℝ} (ht : 0 < t) (m : ℕ) : t ^ (-(m : ℝ)) = t⁻¹ ^ m := by
  rw [Real.rpow_neg ht.le, Real.rpow_natCast, inv_pow]

theorem integrableOn_inv_pow {x : ℝ} (hx : 0 < x) (m : ℕ) :
    IntegrableOn (fun t : ℝ => t⁻¹ ^ (m + 2)) (Set.Ioi x) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -((m + 2 : ℕ) : ℝ)) ?_ hx).congr_fun
    (fun t ht => inv_pow_eq_rpow (hx.trans ht) _) measurableSet_Ioi
  push_cast
  linarith [m.cast_nonneg (α := ℝ)]

theorem integral_inv_pow {x : ℝ} (hx : 0 < x) (m : ℕ) :
    ∫ t in Set.Ioi x, t⁻¹ ^ (m + 2) = x⁻¹ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  have h1 : ∫ t in Set.Ioi x, t⁻¹ ^ (m + 2) = ∫ t in Set.Ioi x, t ^ (-((m + 2 : ℕ) : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => (inv_pow_eq_rpow (hx.trans ht) _).symm
  have h2 : -((m + 2 : ℕ) : ℝ) < -1 := by
    push_cast
    linarith [m.cast_nonneg (α := ℝ)]
  have h3 : -((m + 2 : ℕ) : ℝ) + 1 = -((m + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [h1, integral_Ioi_rpow_of_lt h2 hx, h3, neg_div_neg_eq, inv_pow_eq_rpow hx]

theorem integrableOn_ofReal_inv_pow {x : ℝ} (hx : 0 < x) (m : ℕ) :
    IntegrableOn (fun t : ℝ => (t : ℂ)⁻¹ ^ (m + 2)) (Set.Ioi x) := by
  have h := (integrableOn_inv_pow hx m).ofReal (𝕜 := ℂ)
  simpa using h

theorem integral_ofReal_inv_pow {x : ℝ} (hx : 0 < x) (m : ℕ) :
    ∫ t in Set.Ioi x, (t : ℂ)⁻¹ ^ (m + 2) = (x : ℂ)⁻¹ ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) (integral_inv_pow hx m)
  beta_reduce at h
  rw [← integral_complex_ofReal] at h
  push_cast at h ⊢
  exact h

/-- *Integration term by term.* Let `f : [x₀, ∞) → ℂ` be continuous, with `x₀ > 0`, and let
`f(x) ∼ ∑_{n ≥ 2} a_n x^{-n}` as `x → ∞`. Then `∫_x^∞ f(t) dt` converges absolutely for `x ≥ x₀`,
and `∫_x^∞ f(t) dt ∼ ∑_{n ≥ 2} a_n / (n - 1) x^{1-n}` as `x → ∞`. In Lean the sums start at `0`,
with `n + 2` in place of `n`. -/
@[book "prop:asxp-integration"]
theorem asxp_integration {x₀ : ℝ} (hx₀ : 0 < x₀) {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Ici x₀))
    {a : ℕ → ℂ} (h : HasAsymptoticExpansion atTop (fun n (x : ℝ) => (x : ℂ)⁻¹ ^ (n + 2)) f
      fun n => a (n + 2)) :
    (∀ x, x₀ ≤ x → IntegrableOn f (Set.Ioi x)) ∧
    HasAsymptoticExpansion atTop (fun n (x : ℝ) => (x : ℂ)⁻¹ ^ (n + 1))
      (fun x => ∫ t in Set.Ioi x, f t) fun n => a (n + 2) / ((n + 1 : ℕ) : ℂ) := by
  have h0 : f =O[atTop] fun x : ℝ => (x : ℂ)⁻¹ ^ (0 + 2) := by simpa using h.isBigO 0
  have hint : IntegrableOn f (Set.Ici x₀) :=
    (hf.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop h0
      ⟨Set.Ioi 1, Ioi_mem_atTop 1, integrableOn_ofReal_inv_pow one_pos 0⟩
  have hint' (x : ℝ) (hx : x₀ ≤ x) : IntegrableOn f (Set.Ioi x) :=
    hint.mono_set fun t ht => hx.trans (le_of_lt ht)
  refine ⟨hint', isAsymptoticScale_ofReal_inv_pow 1, fun N => ?_⟩
  obtain ⟨K, hK0, hK⟩ := (h.isBigO N).exists_pos
  obtain ⟨X, hX⟩ := eventually_atTop.1 hK.bound
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop x₀] with x hx1 hx2
  have hx : 0 < x := hx₀.trans_le hx2
  have h1 (n : ℕ) : IntegrableOn (fun t : ℝ => a (n + 2) * (t : ℂ)⁻¹ ^ (n + 2)) (Set.Ioi x) :=
    (integrableOn_ofReal_inv_pow hx n).const_mul _
  have h2 : (∫ t in Set.Ioi x, f t) -
      ∑ n ∈ range N, a (n + 2) / ((n + 1 : ℕ) : ℂ) * (x : ℂ)⁻¹ ^ (n + 1) =
      ∫ t in Set.Ioi x, (f t - ∑ n ∈ range N, a (n + 2) * (t : ℂ)⁻¹ ^ (n + 2)) := by
    rw [integral_sub (hint' x hx2) (integrable_finsetSum _ fun n _ => h1 n),
      integral_finsetSum _ fun n _ => h1 n]
    refine congrArg (fun s => (∫ t in Set.Ioi x, f t) - s) (sum_congr rfl fun n _ => ?_)
    rw [integral_const_mul, integral_ofReal_inv_pow hx]
    ring
  have h3 : ‖∫ t in Set.Ioi x, (f t - ∑ n ∈ range N, a (n + 2) * (t : ℂ)⁻¹ ^ (n + 2))‖ ≤
      ∫ t in Set.Ioi x, K * t⁻¹ ^ (N + 2) := by
    refine norm_integral_le_of_norm_le ((integrableOn_inv_pow hx N).const_mul K) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : x < t := ht
    have h4 := hX t (hx1.trans ht0.le)
    rwa [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hx.trans ht0).le] at h4
  rw [h2]
  refine h3.trans ?_
  rw [integral_const_mul, integral_inv_pow hx, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hx.le]
  refine mul_le_mul_of_nonneg_left (div_le_self (by positivity) ?_) hK0.le
  exact_mod_cast Nat.succ_pos N

/-! ## The Laplace integral of a power -/

/-- Two holomorphic functions on a connected open set that agree at the real points near one real
point are equal. -/
theorem eqOn_of_eventually_ofReal {D : Set ℂ} (hD : IsOpen D) (hp : IsPreconnected D)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hg : DifferentiableOn ℂ g D) {x : ℝ}
    (hx : (x : ℂ) ∈ D) (h : ∀ᶠ r : ℝ in 𝓝 x, f r = g r) : Set.EqOn f g D := by
  refine (hf.analyticOnNhd hD).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hD) hp hx ?_
  have h1 : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact fun h2 => hr (Complex.ofReal_injective h2)
  exact h1.frequently (h.filter_mono nhdsWithin_le_nhds).frequently

theorem integrableOn_rpow_mul_exp {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t ^ (p - 1) * Real.exp (-(x * t))) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := p - 1) (p := 1) (b := x) (by linarith)
    one_pos hx
  simpa only [Real.rpow_one, neg_mul] using h

theorem norm_cexp_neg_mul (z : ℂ) (t : ℝ) :
    ‖Complex.exp (-(z * t))‖ = Real.exp (-(z.re * t)) := by
  rw [Complex.norm_exp]
  simp

theorem aestronglyMeasurable_cexp_mul_rpow (p : ℝ) (z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => Complex.exp (-(z * t)) * ((t ^ (p - 1) : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  have ht0 : (0 : ℝ) < t := ht
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul (by fun_prop) ?_)
  exact Complex.continuous_ofReal.continuousAt.comp
    (Real.continuousAt_rpow_const t _ (Or.inl ht0.ne'))

theorem norm_cexp_mul_rpow (p : ℝ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖Complex.exp (-(z * t)) * ((t ^ (p - 1) : ℝ) : ℂ)‖ =
      t ^ (p - 1) * Real.exp (-(z.re * t)) := by
  rw [norm_mul, norm_cexp_neg_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg ht.le _), mul_comm]

theorem integrableOn_cexp_mul_rpow {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(z * t)) * ((t ^ (p - 1) : ℝ) : ℂ)) (Set.Ioi 0) := by
  refine Integrable.mono' (integrableOn_rpow_mul_exp hp hz)
    (aestronglyMeasurable_cexp_mul_rpow p z) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
    (norm_cexp_mul_rpow p z ht).le)

/-- `∫_0^∞ e^{-zt} t^{p-1} dt = Γ(p) z^{-p}` for `p > 0` and `Re z > 0`. -/
theorem integral_cexp_mul_rpow {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) * ((t ^ (p - 1) : ℝ) : ℂ) =
      Complex.Gamma p * z ^ (-(p : ℂ)) := by
  have hD : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine eqOn_of_eventually_ofReal (D := {z : ℂ | 0 < z.re}) (x := 1) hD
    (convex_halfSpace_re_gt 0).isPreconnected
    (f := fun z : ℂ =>
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) * ((t ^ (p - 1) : ℝ) : ℂ))
    (g := fun z => Complex.Gamma p * z ^ (-(p : ℂ)))
    ?_ ?_ (by simp) ?_ hz
  · refine (gmfn_parameter hD
      (f := fun t z => Complex.exp (-(z * t)) * ((t ^ (p - 1) : ℝ) : ℂ))
      (fun z _ => aestronglyMeasurable_cexp_mul_rpow p z) (fun t _ => ?_) ?_).1
    · exact Differentiable.differentiableOn (by fun_prop)
    · intro K hKD hK
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ => 0, integrableOn_zero, fun t _ s hs => (Set.notMem_empty s hs).elim⟩
      obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
      have hw0 : 0 < w.re := hKD hw
      refine ⟨_, integrableOn_rpow_mul_exp hp hw0, fun t ht s hs => ?_⟩
      have ht0 : (0 : ℝ) < t := ht
      rw [norm_cexp_mul_rpow p s ht0]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
        (Real.rpow_nonneg ht0.le _)
      exact mul_le_mul_of_nonneg_right (hmin hs) ht0.le
  · refine DifferentiableOn.const_mul (fun w hw => ?_) _
    have hw0 : 0 < w.re := hw
    exact (differentiableAt_id.cpow_const (Or.inl hw0)).differentiableWithinAt
  · filter_upwards [lt_mem_nhds (one_pos : (0 : ℝ) < 1)] with r hr
    have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := p) (by simpa using hp) hr
    have hr' : (r : ℂ).arg ≠ π := by
      rw [Complex.arg_ofReal_of_nonneg hr.le]
      exact Real.pi_pos.ne
    rw [one_div, Complex.inv_cpow _ _ hr', ← Complex.cpow_neg, mul_comm] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    rw [Complex.ofReal_cpow ht0.le, mul_comm]
    push_cast
    rfl

/-! ## Watson's lemma -/

theorem integrableOn_cexp_mul {f : ℝ → ℂ} {c : ℝ}
    (hf : IntegrableOn (fun t : ℝ => (Real.exp (-(c * t)) : ℂ) * f t) (Set.Ioi 0)) {z : ℂ}
    (hz : c ≤ z.re) : IntegrableOn (fun t : ℝ => Complex.exp (-(z * t)) * f t) (Set.Ioi 0) := by
  have h1 : (fun t : ℝ => Complex.exp (-(z * t)) * f t) = fun t : ℝ =>
      Complex.exp (-((z - c) * t)) * ((Real.exp (-(c * t)) : ℂ) * f t) := by
    funext t
    rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1]
  refine Integrable.mono hf ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (-((z - c) * t))).aestronglyMeasurable.mul hf.1
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [norm_cexp_neg_mul, Real.exp_le_one_iff, Complex.sub_re, Complex.ofReal_re]
    exact neg_nonpos.2 (mul_nonneg (by linarith) ht0.le)

/-- The Laplace integral of the error after `N` terms. -/
theorem laplace_sub_sum {f : ℝ → ℂ} {c : ℝ}
    (hf : IntegrableOn (fun t : ℝ => (Real.exp (-(c * t)) : ℂ) * f t) (Set.Ioi 0)) {lam : ℕ → ℝ}
    (hl : ∀ n, 0 < lam n) (a : ℕ → ℂ) (N : ℕ) {z : ℂ} (hz0 : 0 < z.re) (hz : c ≤ z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(z * t)) *
      (f t - ∑ n ∈ range N, a n * ((t ^ (lam n - 1) : ℝ) : ℂ))) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) * f t) -
      ∑ n ∈ range N, a n * Complex.Gamma (lam n) * z ^ (-(lam n : ℂ)) =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) *
        (f t - ∑ n ∈ range N, a n * ((t ^ (lam n - 1) : ℝ) : ℂ)) := by
  have h1 := integrableOn_cexp_mul hf hz
  have h2 (n : ℕ) : IntegrableOn (fun t : ℝ =>
      a n * (Complex.exp (-(z * t)) * ((t ^ (lam n - 1) : ℝ) : ℂ))) (Set.Ioi 0) :=
    (integrableOn_cexp_mul_rpow (hl n) hz0).const_mul _
  have h3 : (fun t : ℝ => Complex.exp (-(z * t)) *
      (f t - ∑ n ∈ range N, a n * ((t ^ (lam n - 1) : ℝ) : ℂ))) = fun t : ℝ =>
      Complex.exp (-(z * t)) * f t -
        ∑ n ∈ range N, a n * (Complex.exp (-(z * t)) * ((t ^ (lam n - 1) : ℝ) : ℂ)) := by
    funext t
    rw [mul_sub, mul_sum]
    refine congrArg (fun s => Complex.exp (-(z * t)) * f t - s) (sum_congr rfl fun n _ => ?_)
    ring
  rw [h3]
  refine ⟨h1.sub (integrable_finsetSum _ fun n _ => h2 n), ?_⟩
  rw [integral_sub h1 (integrable_finsetSum _ fun n _ => h2 n),
    integral_finsetSum _ fun n _ => h2 n]
  refine congrArg (fun s => (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) * f t) - s)
    (sum_congr rfl fun n _ => ?_)
  rw [integral_const_mul, integral_cexp_mul_rpow (hl n) hz0, mul_assoc]

/-- *An error bound for Watson's lemma.* Let `f`, `c`, `a_n` and `λ_n` be as in Watson's lemma, let
`N ≥ 0`, and suppose that there is a constant `K` with
`|f(t) - ∑_{n < N} a_n t^{λ_n - 1}| ≤ K t^{λ_N - 1} e^{ct}` for all `t > 0`. Then for `Re z > c`
`|∫_0^∞ e^{-zt} f(t) dt - ∑_{n < N} a_n Γ(λ_n) z^{-λ_n}| ≤ K Γ(λ_N) / (Re z - c)^{λ_N}`. -/
@[book "prop:asxp-watson-bound"]
theorem asxp_watson_bound {f : ℝ → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hf : IntegrableOn (fun t : ℝ => (Real.exp (-(c * t)) : ℂ) * f t) (Set.Ioi 0)) {lam : ℕ → ℝ}
    (hl : ∀ n, 0 < lam n) {a : ℕ → ℂ} {N : ℕ} {K : ℝ}
    (hK : ∀ t : ℝ, 0 < t → ‖f t - ∑ n ∈ range N, a n * ((t ^ (lam n - 1) : ℝ) : ℂ)‖ ≤
      K * t ^ (lam N - 1) * Real.exp (c * t)) {z : ℂ} (hz : c < z.re) :
    ‖(∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) * f t) -
      ∑ n ∈ range N, a n * Complex.Gamma (lam n) * z ^ (-(lam n : ℂ))‖ ≤
        K * Real.Gamma (lam N) / (z.re - c) ^ lam N := by
  have hx : 0 < z.re - c := sub_pos.2 hz
  rw [(laplace_sub_sum hf hl a N (hc.trans_lt hz) hz.le).2]
  have h1 : ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) *
      (f t - ∑ n ∈ range N, a n * ((t ^ (lam n - 1) : ℝ) : ℂ))‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), K * (t ^ (lam N - 1) * Real.exp (-((z.re - c) * t))) := by
    refine norm_integral_le_of_norm_le ((integrableOn_rpow_mul_exp (hl N) hx).const_mul K) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_mul, norm_cexp_neg_mul]
    refine (mul_le_mul_of_nonneg_left (hK t ht) (Real.exp_pos _).le).trans_eq ?_
    rw [show -((z.re - c) * t) = -(z.re * t) + c * t by ring, Real.exp_add]
    ring
  refine h1.trans_eq ?_
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (hl N) hx, one_div,
    Real.inv_rpow hx.le]
  ring

theorem norm_cpow_neg_ofReal (z : ℂ) (p : ℝ) : ‖z ^ (-(p : ℂ))‖ = ‖z‖ ^ (-p) := by
  rw [← Complex.ofReal_neg, Complex.norm_cpow_real]

theorem isLittleO_rpow_neg {p q : ℝ} (h : p < q) :
    (fun r : ℝ => r ^ (-q)) =o[atTop] fun r : ℝ => r ^ (-p) := by
  have h1 := ((isLittleO_one_iff ℝ).2 (tendsto_rpow_neg_atTop (sub_pos.2 h))).mul_isBigO
    (isBigO_refl (fun r : ℝ => r ^ (-p)) atTop)
  refine h1.congr' ?_ (Eventually.of_forall fun r => one_mul _)
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [← Real.rpow_add hr]
  congr 1
  ring

/-- The powers `z^{-λ_n}` are a scale as `z → ∞` in a set `D`, for increasing `λ_n`. -/
theorem isAsymptoticScale_cpow_neg {lam : ℕ → ℝ} (hl : StrictMono lam) (D : Set ℂ) :
    IsAsymptoticScale (cobounded ℂ ⊓ 𝓟 D) fun n z => z ^ (-(lam n : ℂ)) := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz
    rw [Complex.cpow_def_of_ne_zero hz]
    exact Complex.exp_ne_zero _
  · have h1 : (fun r : ℝ => r ^ (-lam (n + 1))) =o[atTop] fun r : ℝ => r ^ (-lam n) :=
      isLittleO_rpow_neg (hl n.lt_succ_self)
    have h2 := h1.comp_tendsto
      ((tendsto_norm_cobounded_atTop (E := ℂ)).mono_left (inf_le_left (b := 𝓟 D)))
    refine isLittleO_norm_norm.1 (h2.congr (fun z => ?_) fun z => ?_)
    · exact (norm_cpow_neg_ofReal z _).symm
    · exact (norm_cpow_neg_ofReal z _).symm

/-- *Watson's lemma.* Let `f : (0, ∞) → ℂ` be locally integrable, with
`∫_0^∞ |f(t)| e^{-ct} dt < ∞` for some `c ≥ 0`. Suppose that `f(t) ∼ ∑ a_n t^{λ_n - 1}` as
`t → 0+`, where `0 < λ_0 < λ_1 < ⋯`. Then for each `δ ∈ (0, π/2)`
`∫_0^∞ e^{-zt} f(t) dt ∼ ∑ a_n Γ(λ_n) z^{-λ_n}` as `z → ∞`, uniformly for
`|Arg z| ≤ π/2 - δ`. The book also assumes `λ_n → ∞`, which the proof does not need. The filter
`cobounded ℂ ⊓ 𝓟 D` stands for `z → ∞` in `D`, uniformly in `D`. -/
@[book "thm:asxp-watson"]
theorem asxp_watson {f : ℝ → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hf : IntegrableOn (fun t : ℝ => (Real.exp (-(c * t)) : ℂ) * f t) (Set.Ioi 0)) {lam : ℕ → ℝ}
    (h0 : 0 < lam 0) (hl : StrictMono lam) {a : ℕ → ℂ}
    (h : HasAsymptoticExpansion (𝓝[>] (0 : ℝ)) (fun n t => ((t ^ (lam n - 1) : ℝ) : ℂ)) f a)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ π / 2 - δ})
      (fun n z => z ^ (-(lam n : ℂ)))
      (fun z => ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) * f t)
      fun n => a n * Complex.Gamma (lam n) := by
  have hpos (n : ℕ) : 0 < lam n := h0.trans_le (hl.monotone n.zero_le)
  refine ⟨isAsymptoticScale_cpow_neg hl _, fun N => ?_⟩
  obtain ⟨K, hK0, hK⟩ := (h.isBigO N).exists_pos
  obtain ⟨ε, hε, hKε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hK.bound
  have hε0 : (0 : ℝ) < ε := hε
  set g : ℝ → ℂ := fun t => f t - ∑ n ∈ range N, a n * ((t ^ (lam n - 1) : ℝ) : ℂ) with hg
  set d : ℝ := c + 1 with hd
  have hd0 : 0 < d := by linarith
  have hgint : IntegrableOn (fun t : ℝ => Complex.exp (-((d : ℂ) * t)) * g t) (Set.Ioi 0) :=
    (laplace_sub_sum hf hpos a N (z := d) (by simpa using hd0)
      (by simp only [Complex.ofReal_re]; linarith)).1
  set M : ℝ := ∫ t in Set.Ioi (0 : ℝ), ‖Complex.exp (-((d : ℂ) * t)) * g t‖ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun t => norm_nonneg _
  -- The bound for one value of `z`.
  have key (z : ℂ) (hz : d ≤ z.re) :
      ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) * g t‖ ≤
        K * ((z.re) ^ (-lam N) * Real.Gamma (lam N)) + Real.exp (-((z.re - d) * ε)) * M := by
    have hx : 0 < z.re := hd0.trans_le hz
    have i1 := (integrableOn_rpow_mul_exp (hpos N) hx).const_mul K
    have i2 := hgint.norm.const_mul (Real.exp (-((z.re - d) * ε)))
    have h1 : ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) * g t‖ ≤
        ∫ t in Set.Ioi (0 : ℝ), (K * (t ^ (lam N - 1) * Real.exp (-(z.re * t))) +
          Real.exp (-((z.re - d) * ε)) * ‖Complex.exp (-((d : ℂ) * t)) * g t‖) := by
      refine norm_integral_le_of_norm_le (i1.add i2) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht0 : (0 : ℝ) < t := ht
      have p1 : 0 ≤ K * (t ^ (lam N - 1) * Real.exp (-(z.re * t))) :=
        mul_nonneg hK0.le (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)
      have p2 : 0 ≤ Real.exp (-((z.re - d) * ε)) * ‖Complex.exp (-((d : ℂ) * t)) * g t‖ :=
        mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
      rcases lt_or_ge t ε with hlt | hge
      · refine le_add_of_le_of_nonneg ?_ p2
        have h2 := hKε ⟨ht0, hlt⟩
        simp only [Set.mem_ofPred_eq] at h2
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)] at h2
        rw [norm_mul, norm_cexp_neg_mul]
        refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq ?_
        ring
      · refine le_add_of_nonneg_of_le p1 ?_
        rw [norm_mul, norm_mul, norm_cexp_neg_mul, norm_cexp_neg_mul, ← mul_assoc,
          ← Real.exp_add, Complex.ofReal_re]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_left hge (sub_nonneg.2 hz)]
    refine h1.trans_eq ?_
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (hpos N) hx, one_div, Real.inv_rpow hx.le,
      Real.rpow_neg hx.le]
  -- The bound for large `z`.
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hnorm := (tendsto_norm_cobounded_atTop (E := ℂ)).mono_left
    (inf_le_left (b := 𝓟 {z : ℂ | |z.arg| ≤ π / 2 - δ}))
  have hexp := hnorm.eventually ((isLittleO_exp_neg_mul_rpow_atTop (mul_pos hs hε0)
    (-lam N)).bound one_pos)
  refine IsBigO.of_bound (K * ((Real.sin δ) ^ (-lam N) * Real.Gamma (lam N)) +
    Real.exp (d * ε) * M) ?_
  filter_upwards [hexp, hnorm.eventually_ge_atTop (d / Real.sin δ),
    mem_inf_of_right (mem_principal_self _)] with z hz1 hz2 hz3
  have hz3' : |z.arg| ≤ π / 2 - δ := hz3
  have hzpos : 0 < ‖z‖ := (div_pos hd0 hs).trans_le hz2
  have hre : Real.sin δ * ‖z‖ ≤ z.re := by
    rw [← Complex.norm_mul_cos_arg z, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← Real.cos_abs z.arg, ← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hz3'
  have hdz : d ≤ z.re := by
    refine le_trans ?_ hre
    rwa [mul_comm, ← div_le_iff₀ hs]
  rw [(laplace_sub_sum hf hpos a N (hd0.trans_le hdz) (by linarith)).2, norm_cpow_neg_ofReal]
  refine (key z hdz).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK0.le
    have h1 : z.re ^ (-lam N) ≤ Real.sin δ ^ (-lam N) * ‖z‖ ^ (-lam N) := by
      rw [← Real.mul_rpow hs.le (norm_nonneg _)]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hs hzpos) hre (neg_nonpos.2 (hpos N).le)
    refine (mul_le_mul_of_nonneg_right h1 (Real.Gamma_pos_of_pos (hpos N)).le).trans ?_
    exact le_of_eq (by ring)
  · rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ hM0
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hz1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz1 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right hre hε0.le]

end Math3.N23
