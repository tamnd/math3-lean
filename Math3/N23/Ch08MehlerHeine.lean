/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch07Sums
import Math3.N23.Ch08Classical
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Bessel

/-!
# N23 Chapter 8: the formula of Mehler and Heine

The Jacobi polynomials at `cos (z / n)` converge to a Bessel function. The proof takes the limit in
each term of the hypergeometric sum. One bound holds for all terms, so the theorem of Tannery gives
the limit of the sum. All limits are along `n → ∞` and `z' → z` together, and this gives the uniform
convergence on compact sets.
-/

namespace Math3.N23

open Filter Topology
open scoped Nat

/-- The rising factorial `(x)_n` as a complex number. -/
local notation "⟪" x "⟫_" n:max => Polynomial.eval x (ascPochhammer ℂ n)

/-- The polynomial `(α + 1)_n / n! F(-n, n + α + β + 1; α + 1; (1 - x) / 2)`. For `α, β > -1` it is
the Jacobi polynomial by `opol_classical_ode`. -/
noncomputable def jacobiSum (α β : ℝ) (n : ℕ) (x : ℂ) : ℂ :=
  ⟪(α : ℂ) + 1⟫_n / n ! * hypergeometric (-n) (n + α + β + 1) (α + 1) ((1 - x) / 2)

private theorem norm_poch_le_pow {x : ℂ} {M : ℝ} (hM : 0 ≤ M) :
    ∀ k : ℕ, (∀ j : ℕ, j < k → ‖x + j‖ ≤ M) → ‖⟪x⟫_k‖ ≤ M ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    rw [poch_succ, norm_mul, pow_succ]
    exact mul_le_mul (ih fun j hj => h j (hj.trans k.lt_succ_self)) (h k k.lt_succ_self)
      (norm_nonneg _) (pow_nonneg hM k)

private theorem tendsto_linear_div (c s : ℂ) :
    Tendsto (fun n : ℕ => (c * n + s) / n) atTop (𝓝 c) := by
  have h1 : Tendsto (fun n : ℕ => c + s / (n : ℂ)) atTop (𝓝 (c + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat s)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  rw [add_div, mul_div_cancel_right₀ _ hn0]

private theorem tendsto_poch_div_pow (c s : ℂ) (k : ℕ) :
    Tendsto (fun n : ℕ => ⟪c * n + s⟫_k / (n : ℂ) ^ k) atTop (𝓝 (c ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih.mul (tendsto_linear_div c (s + k))
    rw [← pow_succ] at h
    refine h.congr fun n => ?_
    rw [poch_succ, pow_succ, div_mul_div_comm, add_assoc]

private theorem norm_poch_neg_div_le (n k : ℕ) : ‖⟪-(n : ℂ)⟫_k / (n : ℂ) ^ k‖ ≤ 1 := by
  rw [norm_div, norm_pow, Complex.norm_natCast]
  refine div_le_one_of_le₀ ?_ (by positivity)
  rcases lt_or_ge n k with h | h
  · rw [ascPochhammer_eval_neg_natCast_of_lt h, norm_zero]
    positivity
  · refine norm_poch_le_pow n.cast_nonneg k fun j hj => ?_
    have h1 : -(n : ℂ) + j = -((n - j : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by lia)]
      ring
    rw [h1, norm_neg, Complex.norm_natCast]
    exact_mod_cast n.sub_le j

private theorem norm_poch_add_div_le (s : ℂ) {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ‖⟪(n : ℂ) + s⟫_k / (n : ℂ) ^ k‖ ≤ (2 + ‖s‖) ^ k := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity), ← mul_pow]
  refine norm_poch_le_pow (by positivity) k fun j hj => ?_
  have hj1 : (j : ℝ) ≤ n := by exact_mod_cast (hj.le.trans hk)
  have h1 : ‖(n : ℂ) + s + j‖ ≤ n + ‖s‖ + j := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_natCast]
    refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
    rw [Complex.norm_natCast]
  nlinarith [mul_nonneg (norm_nonneg s) (sub_nonneg.2 hn1)]

/-- `n² (1 - cos (z' / n)) / 2 → (z / 2)²` as `n → ∞` and `z' → z`. -/
private theorem tendsto_sq_mul_sin (z : ℂ) :
    Tendsto (fun y : ℕ × ℂ => (y.1 : ℂ) ^ 2 * ((1 - Complex.cos (y.2 / y.1)) / 2))
      (atTop ×ˢ 𝓝 z) (𝓝 ((z / 2) ^ 2)) := by
  have hz : Tendsto (fun y : ℕ × ℂ => y.2 / 2) (atTop ×ˢ 𝓝 z) (𝓝 (z / 2)) :=
    (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 z)).div_const 2
  have hn : Tendsto (fun y : ℕ × ℂ => ((y.1 : ℂ))⁻¹) (atTop ×ˢ 𝓝 z) (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp tendsto_fst
  have h1 : Tendsto (fun y : ℕ × ℂ => y.2 / 2 * ((y.1 : ℂ))⁻¹) (atTop ×ˢ 𝓝 z) (𝓝 0) := by
    simpa using hz.mul hn
  have h2 : ContinuousAt (dslope Complex.sin 0) 0 :=
    continuousAt_dslope_same.2 Complex.differentiableAt_sin
  have h3 : Tendsto (fun y : ℕ × ℂ => dslope Complex.sin 0 (y.2 / 2 * ((y.1 : ℂ))⁻¹))
      (atTop ×ˢ 𝓝 z) (𝓝 1) := by
    have h4 : dslope Complex.sin 0 0 = 1 := by
      rw [dslope_same, (Complex.hasDerivAt_sin 0).deriv, Complex.cos_zero]
    rw [← h4]
    exact h2.tendsto.comp h1
  have h5 := (hz.mul h3).pow 2
  rw [mul_one] at h5
  refine h5.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop 1)] with y hy
  have hy0 : (y.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  set w : ℂ := y.2 / 2 * ((y.1 : ℂ))⁻¹ with hw
  have e1 : w * dslope Complex.sin 0 w = Complex.sin w := by
    have h := sub_smul_dslope Complex.sin 0 w
    rwa [Complex.sin_zero, sub_zero, sub_zero, smul_eq_mul] at h
  have e2 : y.2 / y.1 = 2 * w := by
    rw [hw]
    ring
  have e3 : y.2 / 2 = y.1 * w := by
    rw [hw]
    field_simp
  have e4 := Complex.sin_sq_add_cos_sq w
  rw [e3, mul_assoc, e1, e2, Complex.cos_two_mul]
  linear_combination (y.1 : ℂ) ^ 2 * e4

private theorem Gamma_add_eq {u : ℂ} (hu : ∀ k : ℕ, u ≠ -k) (k : ℕ) :
    Complex.Gamma (u + k) = Complex.Gamma u * ⟪u⟫_k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (add_natCast_ne_zero_of_forall hu k),
      ih, poch_succ]
    ring

private theorem coeff_eq {u : ℂ} (hu : ∀ k : ℕ, u ≠ -k) (k : ℕ) :
    (⟪u⟫_k * k !)⁻¹ = Complex.Gamma u * Complex.regularizedHGFunCoeff 0 {u} k := by
  have h1 : Complex.Gamma u ≠ 0 := Complex.Gamma_ne_zero hu
  have h2 := poch_ne_zero' hu k
  have h3 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton]
  rw [Gamma_add_eq hu]
  field_simp

/-- `Γ(u) n^{1-u} (u)_n / n! → 1`. -/
private theorem tendsto_prefactor {u : ℂ} (hu : ∀ k : ℕ, u ≠ -k) :
    Tendsto (fun n : ℕ => Complex.Gamma u * ((n : ℂ) ^ (-(u - 1)) * (⟪u⟫_n / n !))) atTop
      (𝓝 1) := by
  have hG : Complex.Gamma u ≠ 0 := Complex.Gamma_ne_zero hu
  have h1 : Tendsto (fun n : ℕ => (1 * (n : ℂ) + u) / n) atTop (𝓝 1) := tendsto_linear_div 1 u
  have h2 := ((tendsto_poch_div u).div h1 one_ne_zero).const_mul (Complex.Gamma u)
  rw [div_one, mul_inv_cancel₀ hG] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  have h3 : u + n ≠ 0 := add_natCast_ne_zero_of_forall hu n
  have h4 : (n : ℂ) ^ u ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]
    exact Or.inl hn0
  have h5 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h6 : (n : ℂ) ^ (-(u - 1)) = n / (n : ℂ) ^ u := by
    rw [neg_sub, Complex.cpow_sub _ _ hn0, Complex.cpow_one]
  simp only [Pi.div_apply]
  rw [h6, poch_succ, one_mul, add_comm (n : ℂ) u]
  field_simp

/-- The term of the sum after the scaling. -/
private noncomputable def heineTerm (u s : ℂ) (n : ℕ) (q : ℂ) (k : ℕ) : ℂ :=
  ⟪-(n : ℂ)⟫_k / (n : ℂ) ^ k * (⟪(n : ℂ) + s⟫_k / (n : ℂ) ^ k) *
    (q ^ k * Complex.regularizedHGFunCoeff 0 {u} k)

private theorem hypergeometric_eq_heine {u : ℂ} (hu : ∀ k : ℕ, u ≠ -k) (s w : ℂ) {n : ℕ}
    (hn : 1 ≤ n) :
    hypergeometric (-n) (n + s) u w =
      Complex.Gamma u * ∑' k : ℕ, heineTerm u s n ((n : ℂ) ^ 2 * w) k := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  rw [hypergeometric_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h1 := coeff_eq hu k
  have h2 : (n : ℂ) ^ k ≠ 0 := pow_ne_zero _ hn0
  rw [div_eq_mul_inv, h1, heineTerm, mul_pow, ← pow_mul, mul_comm 2 k, pow_mul]
  field_simp

private theorem tendsto_heine (u s z : ℂ) :
    Tendsto (fun y : ℕ × ℂ => ∑' k : ℕ,
        heineTerm u s y.1 ((y.1 : ℂ) ^ 2 * ((1 - Complex.cos (y.2 / y.1)) / 2)) k)
      (atTop ×ˢ 𝓝 z) (𝓝 (Complex.regularizedHGFun 0 {u} (-(z / 2) ^ 2))) := by
  have hq := tendsto_sq_mul_sin z
  set Q : ℝ := ‖(z / 2) ^ 2‖ + 1 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hsum : Complex.regularizedHGFun 0 {u} (-(z / 2) ^ 2) =
      ∑' k : ℕ, (-(z / 2) ^ 2) ^ k * Complex.regularizedHGFunCoeff 0 {u} k := by
    rw [Complex.regularizedHGFun, FormalMultilinearSeries.sum]
    exact tsum_congr fun k => by simp
  have hb := (Complex.summable_pow_mul_regularizedHGFunCoeff_zero (b := {u})
    (((2 + ‖s‖) * Q : ℝ) : ℂ)).norm
  rw [hsum]
  refine tendsto_tsum_of_dominated_convergence hb (fun k => ?_) ?_
  · have h1 := (tendsto_poch_div_pow (-1) 0 k).comp
      (tendsto_fst (f := (atTop : Filter ℕ)) (g := 𝓝 z))
    have h2 := (tendsto_poch_div_pow 1 s k).comp
      (tendsto_fst (f := (atTop : Filter ℕ)) (g := 𝓝 z))
    have h3 := (h1.mul h2).mul
      ((hq.pow k).mul_const (Complex.regularizedHGFunCoeff 0 {u} k))
    have h4 : (-1 : ℂ) ^ k * 1 ^ k * (((z / 2) ^ 2) ^ k * Complex.regularizedHGFunCoeff 0 {u} k) =
        (-(z / 2) ^ 2) ^ k * Complex.regularizedHGFunCoeff 0 {u} k := by
      rw [one_pow, mul_one, ← mul_assoc, ← mul_pow, neg_one_mul]
    rw [h4] at h3
    refine h3.congr fun y => ?_
    simp only [Function.comp_apply, heineTerm, neg_one_mul, one_mul, add_zero]
  · have hq1 : ∀ᶠ y : ℕ × ℂ in atTop ×ˢ 𝓝 z,
        ‖(y.1 : ℂ) ^ 2 * ((1 - Complex.cos (y.2 / y.1)) / 2)‖ < Q :=
      hq.norm.eventually_lt_const (lt_add_one _)
    filter_upwards [hq1, tendsto_fst.eventually (eventually_ge_atTop 1)] with y hy hn k
    rw [heineTerm]
    rcases lt_or_ge y.1 k with h | h
    · rw [ascPochhammer_eval_neg_natCast_of_lt h, zero_div, zero_mul, zero_mul, norm_zero]
      exact norm_nonneg _
    · rw [norm_mul, norm_mul, norm_mul, norm_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
      refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) hy.le k) (by positivity)
        (by positivity)
      have h1 := mul_le_mul (norm_poch_neg_div_le y.1 k) (norm_poch_add_div_le s hn h)
        (norm_nonneg _) zero_le_one
      rwa [one_mul] at h1

/-- Let `α > -1` and `β ∈ ℝ`. For `β ≤ -1` let `P_n^{(α, β)}` be the polynomial
`(α + 1)_n / n! F(-n, n + α + β + 1; α + 1; (1 - x) / 2)`. Then as `n → ∞`
`n^{-α} P_n^{(α, β)}(cos (z / n)) → (z / 2)^{-α} J_α(z)` uniformly on each compact subset of `ℂ`.
Here `(z / 2)^{-α} J_α(z)` is the entire function `∑ (-1)^k (z / 2)^{2k} / (k! Γ(α + k + 1))`, which
Mathlib has as `Complex.regularizedHGFun`. The second part says that this is the product of the two
functions for `z ≠ 0`, and the third part says that the polynomial of the formula is the Jacobi
polynomial for `β > -1`. -/
@[book "thm:opol-mehler-heine"]
theorem opol_mehler_heine {α : ℝ} (hα : -1 < α) (β : ℝ) :
    (∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) => (n : ℂ) ^ (-(α : ℂ)) * jacobiSum α β n (Complex.cos (z / n)))
      (fun z : ℂ => Complex.regularizedHGFun 0 {(α : ℂ) + 1} (-(z / 2) ^ 2)) atTop K) ∧
    (∀ z : ℂ, z ≠ 0 → Complex.regularizedHGFun 0 {(α : ℂ) + 1} (-(z / 2) ^ 2) =
      (z / 2) ^ (-(α : ℂ)) * Complex.besselJ α z) ∧
    (-1 < β → ∀ (n : ℕ) (P : Polynomial ℝ), IsJacobi α β n P →
      ∀ x : ℂ, Polynomial.aeval x P = jacobiSum α β n x) := by
  refine ⟨?_, fun z hz => ?_, fun hβ n P hP x => (opol_classical_ode n P).2.2.2 α β hα hβ hP x⟩
  · have hu : ∀ k : ℕ, (α : ℂ) + 1 ≠ -k := by
      intro k h
      have h1 := congrArg Complex.re h
      rw [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.neg_re,
        Complex.natCast_re] at h1
      have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    have hcont : Continuous fun z : ℂ =>
        Complex.regularizedHGFun 0 {(α : ℂ) + 1} (-(z / 2) ^ 2) := by
      have h1 : Continuous (Complex.regularizedHGFun 0 {(α : ℂ) + 1}) :=
        continuous_iff_continuousAt.2 fun w =>
          (Complex.analyticAt_regularizedHGFun_zero w).continuousAt
      exact h1.comp ((continuous_id.div_const 2).pow 2).neg
    have hloc : TendstoLocallyUniformly
        (fun (n : ℕ) (z : ℂ) => (n : ℂ) ^ (-(α : ℂ)) * jacobiSum α β n (Complex.cos (z / n)))
        (fun z : ℂ => Complex.regularizedHGFun 0 {(α : ℂ) + 1} (-(z / 2) ^ 2)) atTop := by
      refine tendstoLocallyUniformly_iff_forall_tendsto.2 fun z => ?_
      refine Tendsto.mono_right ?_
        (nhds_le_uniformity (Complex.regularizedHGFun 0 {(α : ℂ) + 1} (-(z / 2) ^ 2)))
      rw [nhds_prod_eq]
      refine Tendsto.prodMk ((hcont.tendsto z).comp tendsto_snd) ?_
      have h1 := ((tendsto_prefactor hu).comp
        (tendsto_fst (f := (atTop : Filter ℕ)) (g := 𝓝 z))).mul
          (tendsto_heine ((α : ℂ) + 1) ((α : ℂ) + β + 1) z)
      rw [one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [tendsto_fst.eventually (eventually_ge_atTop 1)] with y hy
      have h2 := hypergeometric_eq_heine hu ((α : ℂ) + β + 1)
        ((1 - Complex.cos (y.2 / y.1)) / 2) hy
      have h3 : (y.1 : ℂ) + α + β + 1 = y.1 + ((α : ℂ) + β + 1) := by ring
      rw [jacobiSum, h3, h2]
      simp only [Function.comp_apply, add_sub_cancel_right]
      ring
    exact fun K hK => (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      hloc.tendstoLocallyUniformlyOn
  · have h1 : (z / 2) ^ (α : ℂ) ≠ 0 := by
      rw [Complex.cpow_ne_zero_iff]
      exact Or.inl (div_ne_zero hz two_ne_zero)
    rw [Complex.besselJ, ← mul_assoc, Complex.cpow_neg, inv_mul_cancel₀ h1, one_mul]

end Math3.N23
