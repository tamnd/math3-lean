/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Math3.N23.Ch05Watson
import Math3.N23.Ch10Transform
import Math3.Core

/-!
# N23 Chapter 10: The two expansions of Heaviside

The transform of an exponential series term by term, and the function with a given rational
transform with simple poles.
-/

namespace Math3.N23

open Filter MeasureTheory Set Topology
open scoped Nat

/-! ## The expansion in powers of `1 / s` -/

theorem integral_cexp_mul_pow (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(s * t)) * (t : ℂ) ^ n) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) * (t : ℂ) ^ n = n ! / s ^ (n + 1) := by
  have hp : (0 : ℝ) < n + 1 := by positivity
  have e : ∀ t ∈ Ioi (0 : ℝ), Complex.exp (-(s * t)) * ((t ^ ((n : ℝ) + 1 - 1) : ℝ) : ℂ) =
      Complex.exp (-(s * t)) * (t : ℂ) ^ n := by
    intro t _
    rw [add_sub_cancel_right, Real.rpow_natCast, Complex.ofReal_pow]
  refine ⟨(integrableOn_cexp_mul_rpow hp hs).congr_fun e measurableSet_Ioi, ?_⟩
  have e1 : (((n : ℝ) + 1 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  have e2 : Complex.Gamma ((n + 1 : ℕ) : ℂ) = n ! := by
    rw [Nat.cast_add_one, Complex.Gamma_nat_eq_factorial]
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_cexp_mul_rpow hp hs, e1, e2,
    Complex.cpow_neg, Complex.cpow_natCast, div_eq_mul_inv]

theorem hasSum_exp_bound (C R t : ℝ) :
    HasSum (fun n : ℕ => C * ((R * t) ^ n / n !)) (C * Real.exp (R * t)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (R * t)).mul_left C
  rwa [← Real.exp_eq_exp_ℝ] at h

theorem norm_heaviside_term_le {a : ℕ → ℂ} {C R : ℝ} (ha : ∀ n, ‖a n‖ ≤ C * R ^ n) {t : ℝ}
    (ht : 0 ≤ t) (n : ℕ) : ‖a n * (t : ℂ) ^ n / (n !)‖ ≤ C * ((R * t) ^ n / n !) := by
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht,
    Complex.norm_natCast]
  calc ‖a n‖ * t ^ n / n ! ≤ C * R ^ n * t ^ n / n ! := by
        gcongr
        exact ha n
    _ = C * ((R * t) ^ n / n !) := by rw [mul_pow]; ring

theorem heaviside_series {a : ℕ → ℂ} {C R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ n, ‖a n‖ ≤ C * R ^ n) {s : ℂ} (hs : R < s.re) :
    ConvergesAbsolutely (fun t => ∑' n : ℕ, a n * (t : ℂ) ^ n / n !) s ∧
      HasSum (fun n : ℕ => a n / s ^ (n + 1))
        (laplaceTransform (fun t => ∑' n : ℕ, a n * (t : ℂ) ^ n / n !) s) := by
  have hs0 : 0 < s.re := hR.trans_lt hs
  set f : ℝ → ℂ := fun t => ∑' n : ℕ, a n * (t : ℂ) ^ n / n ! with hf
  set F : ℕ → ℝ → ℂ := fun n t => Complex.exp (-(s * t)) * (a n * (t : ℂ) ^ n / n !) with hF
  set B : ℕ → ℝ → ℝ := fun n t => Real.exp (-(s.re * t)) * (C * ((R * t) ^ n / n !)) with hB
  have hsum (t : ℝ) (ht : 0 ≤ t) : HasSum (fun n : ℕ => a n * (t : ℂ) ^ n / n !) (f t) :=
    ((hasSum_exp_bound C R t).summable.of_norm_bounded
      (norm_heaviside_term_le ha ht)).hasSum
  have hFs (t : ℝ) (ht : 0 ≤ t) : HasSum (fun n => F n t) (Complex.exp (-(s * t)) * f t) :=
    (hsum t ht).mul_left _
  have hBs (t : ℝ) : HasSum (fun n => B n t) (C * Real.exp (-((s.re - R) * t))) := by
    have h := (hasSum_exp_bound C R t).mul_left (Real.exp (-(s.re * t)))
    have e : Real.exp (-(s.re * t)) * (C * Real.exp (R * t)) =
        C * Real.exp (-((s.re - R) * t)) := by
      rw [mul_left_comm, ← Real.exp_add]
      ring_nf
    rwa [e] at h
  have hFB (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : ‖F n t‖ ≤ B n t := by
    change ‖Complex.exp (-(s * t)) * (a n * (t : ℂ) ^ n / n !)‖ ≤ _
    rw [norm_mul, norm_cexp_neg_mul_ofReal]
    exact mul_le_mul_of_nonneg_left (norm_heaviside_term_le ha ht n) (Real.exp_pos _).le
  have hFc (n : ℕ) : Continuous (F n) := by
    refine (continuous_cexp_neg_mul s).mul ?_
    fun_prop
  have hE : IntegrableOn (fun t => C * Real.exp (-((s.re - R) * t))) (Ioi 0) :=
    Integrable.const_mul (integrableOn_cexp_neg_mul_ofReal (sub_pos.2 hs)) C
  have ae {p : ℝ → Prop} (h : ∀ t : ℝ, 0 ≤ t → p t) : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), p t :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => h t (le_of_lt ht))
  have hm : AEStronglyMeasurable (fun t : ℝ => Complex.exp (-(s * t)) * f t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N t => ∑ n ∈ Finset.range N, F n t)
      (fun N => (continuous_finsetSum _ fun n _ => hFc n).aestronglyMeasurable)
      (ae fun t ht => (hFs t ht).tendsto_sum_nat)
  have hc : ConvergesAbsolutely f s := by
    refine Integrable.mono' hE hm (ae fun t ht => ?_)
    rw [← (hFs t ht).tsum_eq]
    exact tsum_of_norm_bounded (hBs t) fun n => hFB n t ht
  refine ⟨hc, ?_⟩
  have h := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := F) (f := fun t : ℝ => Complex.exp (-(s * t)) * f t) B
    (fun n => (hFc n).aestronglyMeasurable) (fun n => ae (hFB n))
    (Eventually.of_forall fun t => (hBs t).summable)
    (by simp only [(hBs _).tsum_eq]; exact hE) (ae hFs)
  rw [hc.hasLaplaceTransform.eq]
  refine h.congr_fun fun n => ?_
  have e : ∀ t : ℝ, F n t = Complex.exp (-(s * t)) * (t : ℂ) ^ n * (a n / n !) := fun t => by
    change Complex.exp (-(s * t)) * (a n * (t : ℂ) ^ n / n !) = _
    ring
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  simp only [e]
  rw [integral_mul_const, (integral_cexp_mul_pow n hs0).2]
  field_simp

/-! ## The expansion in partial fractions -/

section PartialFractions

open Polynomial

theorem eval_divByMonic_self {Q : ℂ[X]} {α : ℂ} (h : Q.IsRoot α) :
    (Q /ₘ (X - C α)).eval α = Q.derivative.eval α := by
  have h1 := congrArg (fun p => (derivative p).eval α) (mul_divByMonic_eq_iff_isRoot.2 h)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at h1
  exact h1

theorem eval_divByMonic_of_ne {Q : ℂ[X]} {α β : ℂ} (h : Q.IsRoot α) (hβ : Q.IsRoot β)
    (hne : β ≠ α) : (Q /ₘ (X - C α)).eval β = 0 := by
  have h1 := congrArg (eval β) (mul_divByMonic_eq_iff_isRoot.2 h)
  rw [eval_mul, eval_sub, eval_X, eval_C, hβ.eq_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hne)

/-- Partial fractions for a denominator with simple zeros, as an equation of polynomials. -/
theorem eq_sum_partial_fractions {P Q : ℂ[X]} (hdeg : P.degree < Q.degree)
    (hQ : ∀ α, Q.IsRoot α → Q.derivative.eval α ≠ 0) :
    P = ∑ α ∈ Q.roots.toFinset, C (P.eval α / Q.derivative.eval α) * (Q /ₘ (X - C α)) := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact not_lt_bot hdeg
  have hmem {α : ℂ} : α ∈ Q.roots.toFinset ↔ Q.IsRoot α := by
    rw [Multiset.mem_toFinset, mem_roots hQ0]
  have hnd : Q.roots.Nodup := by
    refine Multiset.nodup_iff_count_le_one.2 fun α => ?_
    rw [count_roots]
    by_contra h
    have h1 := (one_lt_rootMultiplicity_iff_isRoot hQ0).1 (not_le.1 h)
    exact hQ α h1.1 h1.2
  have hcard : Q.degree = (Q.roots.toFinset.card : WithBot ℕ) := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree,
      degree_eq_natDegree hQ0]
  refine eq_of_degrees_lt_of_eval_finset_eq Q.roots.toFinset (hcard ▸ hdeg) ?_ fun β hβ => ?_
  · rw [← hcard]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (bot_le.trans_lt hdeg)).2 ?_)
    intro α _
    refine lt_of_le_of_lt ?_ (degree_divByMonic_lt Q (X - C α) hQ0 (by
      rw [degree_X_sub_C]
      exact zero_lt_one))
    rw [degree_mul]
    exact (add_le_add_left degree_C_le _).trans_eq (zero_add _)
  · rw [eval_finsetSum, Finset.sum_eq_single β]
    · rw [eval_mul, eval_C, eval_divByMonic_self (hmem.1 hβ),
        div_mul_cancel₀ _ (hQ β (hmem.1 hβ))]
    · intro α hα hne
      rw [eval_mul, eval_divByMonic_of_ne (hmem.1 hα) (hmem.1 hβ) hne.symm, mul_zero]
    · exact fun h => absurd hβ h

theorem eval_div_eval_eq_sum {P Q : ℂ[X]} (hdeg : P.degree < Q.degree)
    (hQ : ∀ α, Q.IsRoot α → Q.derivative.eval α ≠ 0) {s : ℂ} (hs : ¬Q.IsRoot s) :
    P.eval s / Q.eval s =
      ∑ α ∈ Q.roots.toFinset, P.eval α / Q.derivative.eval α * (1 / (s - α)) := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact not_lt_bot hdeg
  have hs' : Q.eval s ≠ 0 := hs
  have h := congrArg (eval s) (eq_sum_partial_fractions hdeg hQ)
  rw [eval_finsetSum] at h
  rw [h, Finset.sum_div]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [Multiset.mem_toFinset, mem_roots hQ0] at hα
  have h1 := congrArg (eval s) (mul_divByMonic_eq_iff_isRoot.2 hα)
  rw [eval_mul, eval_sub, eval_X, eval_C] at h1
  have h2 : s - α ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact hs' h1.symm
  rw [eval_mul, eval_C, mul_div_assoc]
  congr 1
  rw [div_eq_div_iff hs' h2, one_mul, ← h1, mul_comm]

theorem laplace_cexp {α s : ℂ} (h : α.re < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(s * t)) * Complex.exp (α * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) * Complex.exp (α * t) = 1 / (s - α) := by
  have h1 : (α - s).re < 0 := by
    rw [Complex.sub_re]
    exact sub_neg.2 h
  have e (t : ℝ) : Complex.exp ((α - s) * t) =
      Complex.exp (-(s * t)) * Complex.exp (α * t) := by
    rw [← Complex.exp_add]
    ring_nf
  have h2 := integrableOn_exp_mul_complex_Ioi h1 0
  have h3 := integral_exp_mul_complex_Ioi h1 0
  simp only [e] at h2 h3
  refine ⟨h2, h3.trans ?_⟩
  rw [Complex.ofReal_zero, mul_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul, neg_div,
    ← div_neg, neg_sub]

theorem heaviside_expansion {P Q : ℂ[X]} (hdeg : P.degree < Q.degree)
    (hQ : ∀ α, Q.IsRoot α → Q.derivative.eval α ≠ 0) {s : ℂ} (hs : ∀ α, Q.IsRoot α → α.re < s.re) :
    ConvergesAbsolutely (fun t : ℝ => ∑ α ∈ Q.roots.toFinset,
        P.eval α / Q.derivative.eval α * Complex.exp (α * t)) s ∧
      laplaceTransform (fun t : ℝ => ∑ α ∈ Q.roots.toFinset,
        P.eval α / Q.derivative.eval α * Complex.exp (α * t)) s = P.eval s / Q.eval s := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact not_lt_bot hdeg
  have hr : ∀ α ∈ Q.roots.toFinset, α.re < s.re := fun α hα =>
    hs α ((mem_roots hQ0).1 (Multiset.mem_toFinset.1 hα))
  have e : (fun t : ℝ => Complex.exp (-(s * t)) * ∑ α ∈ Q.roots.toFinset,
      P.eval α / Q.derivative.eval α * Complex.exp (α * t)) = fun t : ℝ =>
      ∑ α ∈ Q.roots.toFinset, P.eval α / Q.derivative.eval α *
        (Complex.exp (-(s * t)) * Complex.exp (α * t)) := by
    funext t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => mul_left_comm _ _ _
  have hi : ∀ α ∈ Q.roots.toFinset, Integrable (fun t : ℝ => P.eval α / Q.derivative.eval α *
      (Complex.exp (-(s * t)) * Complex.exp (α * t))) (volume.restrict (Ioi 0)) :=
    fun α hα => Integrable.const_mul (laplace_cexp (hr α hα)).1 _
  have hc : ConvergesAbsolutely (fun t : ℝ => ∑ α ∈ Q.roots.toFinset,
      P.eval α / Q.derivative.eval α * Complex.exp (α * t)) s := by
    rw [ConvergesAbsolutely, e]
    exact integrable_finsetSum _ hi
  refine ⟨hc, ?_⟩
  rw [hc.hasLaplaceTransform.eq, e, integral_finsetSum _ hi,
    eval_div_eval_eq_sum hdeg hQ fun h => lt_irrefl _ (hs s h)]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [integral_const_mul, (laplace_cexp (hr α hα)).2]

end PartialFractions

/-- *Two expansions.*

1. Let `|a_n| ≤ C R^n` for `n = 0, 1, 2, …`, with constants `C, R ≥ 0`. Then
`f(t) = ∑_{n ≥ 0} a_n t^n / n!` converges for all `t ≥ 0`. For `Re s > R` its transform converges
absolutely, and `F(s) = ∑_{n ≥ 0} a_n / s^(n + 1)`. (The condition `C ≥ 0` follows from the bound
for `a_0`.)
2. Let `P` and `Q` be polynomials with `deg P < deg Q`, and let `Q` have only simple zeros. Let
`Re s > Re α` for each zero `α` of `Q`. Then the transform of
`f(t) = ∑_α P(α) / Q'(α) e^(α t)`, with the sum over the zeros `α` of `Q`, converges absolutely at
`s`, and it is `P(s) / Q(s)`. -/
@[book "prop:lopc-heaviside"]
theorem lopc_heaviside :
    (∀ (a : ℕ → ℂ) (C R : ℝ), 0 ≤ R → (∀ n, ‖a n‖ ≤ C * R ^ n) →
      (∀ t : ℝ, 0 ≤ t → Summable fun n : ℕ => a n * (t : ℂ) ^ n / n !) ∧
      ∀ s : ℂ, R < s.re →
        ConvergesAbsolutely (fun t => ∑' n : ℕ, a n * (t : ℂ) ^ n / n !) s ∧
        HasSum (fun n : ℕ => a n / s ^ (n + 1))
          (laplaceTransform (fun t => ∑' n : ℕ, a n * (t : ℂ) ^ n / n !) s)) ∧
    ∀ P Q : Polynomial ℂ, P.degree < Q.degree →
      (∀ α, Q.IsRoot α → Q.derivative.eval α ≠ 0) →
      ∀ s : ℂ, (∀ α, Q.IsRoot α → α.re < s.re) →
        ConvergesAbsolutely (fun t : ℝ => ∑ α ∈ Q.roots.toFinset,
          P.eval α / Q.derivative.eval α * Complex.exp (α * t)) s ∧
        laplaceTransform (fun t : ℝ => ∑ α ∈ Q.roots.toFinset,
          P.eval α / Q.derivative.eval α * Complex.exp (α * t)) s = P.eval s / Q.eval s :=
  ⟨fun _ C R hR ha => ⟨fun t ht => (hasSum_exp_bound C R t).summable.of_norm_bounded
      (norm_heaviside_term_le ha ht), fun _ hs => heaviside_series hR ha hs⟩,
    fun _ _ hdeg hQ _ hs => heaviside_expansion hdeg hQ hs⟩

end Math3.N23
