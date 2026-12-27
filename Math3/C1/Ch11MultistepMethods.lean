/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Topology.UniformSpace.HeineCantor
import Math3.Core

/-!
# C1 Chapter 11: Linear Multistep Methods

The statements of Chapter 11 of C1 Numerical Analysis: linear multistep methods and their
operator `L[y, h]`, the characteristic polynomials, the constants `C_q` and the error constant,
the root condition and zero-stability, an unstable method of order 3, and convergent methods.

These statements are not stated here: the error of the Adams methods
`prop:lmm-adams-coefficients`, the order conditions `thm:lmm-order-conditions`, the solutions
of a linear difference equation `thm:lmm-difference-equation`, the companion matrix and the root
condition `lem:lmm-companion-norm`, Dahlquist's equivalence theorem `thm:lmm-equivalence`, the
order of convergence `thm:lmm-order-convergence`, the first Dahlquist barrier
`thm:lmm-first-barrier`, and the zero-stability of BDF `prop:lmm-bdf-zero-stable`.
-/

namespace Math3.C1

open Finset Filter Topology Polynomial Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Multistep methods and their constants -/

/-- A linear multistep method (`def:lmm-method`) with `k` steps: the coefficients `α_0, ..., α_k`
and `β_0, ..., β_k`, with `α_k = 1` and `|α_0| + |β_0| > 0`. -/
@[book "def:lmm-method"]
structure LmmMethod (k : ℕ) where
  /-- The coefficients `α_j`. -/
  α : ℕ → ℝ
  /-- The coefficients `β_j`. -/
  β : ℕ → ℝ
  /-- The leading coefficient is `α_k = 1`. -/
  hα : α k = 1
  /-- Not both `α_0` and `β_0` are zero. -/
  h0 : 0 < |α 0| + |β 0|

/-- The step `∑_j α_j y_{n+j} = h ∑_j β_j f(t_{n+j}, y_{n+j})` of a multistep method. -/
def LmmStep {k : ℕ} (M : LmmMethod k) (f : ℝ → E → E) (t₀ h : ℝ) (y : ℕ → E) (n : ℕ) : Prop :=
  ∑ j ∈ range (k + 1), M.α j • y (n + j) =
    h • ∑ j ∈ range (k + 1), M.β j • f (t₀ + (n + j) * h) (y (n + j))

/-- The operator `L[y, h](t) = ∑_j (α_j y(t + j h) - h β_j y'(t + j h))`. The local truncation
error at step `n + k` is `L[y, h](t_n)`. -/
noncomputable def lmmOperator {k : ℕ} (M : LmmMethod k) (y : ℝ → E) (h t : ℝ) : E :=
  ∑ j ∈ range (k + 1), (M.α j • y (t + j * h) - (h * M.β j) • deriv y (t + j * h))

/-- The first characteristic polynomial (`def:lmm-characteristic`) `ρ(ζ) = ∑_j α_j ζ^j`. The
second characteristic polynomial is `lmmSigma`. -/
@[book "def:lmm-characteristic"]
noncomputable def lmmRho {k : ℕ} (M : LmmMethod k) : ℝ[X] :=
  ∑ j ∈ range (k + 1), C (M.α j) * X ^ j

/-- The second characteristic polynomial `σ(ζ) = ∑_j β_j ζ^j`. -/
noncomputable def lmmSigma {k : ℕ} (M : LmmMethod k) : ℝ[X] :=
  ∑ j ∈ range (k + 1), C (M.β j) * X ^ j

/-- The constants of a multistep method: `C_0 = ∑_j α_j` and
`C_q = ∑_j (j^q / q! α_j - j^{q-1} / (q-1)! β_j)` for `q ≥ 1`. -/
noncomputable def lmmConst {k : ℕ} (M : LmmMethod k) (q : ℕ) : ℝ :=
  if q = 0 then ∑ j ∈ range (k + 1), M.α j
  else ∑ j ∈ range (k + 1), ((j : ℝ) ^ q / (q.factorial : ℝ) * M.α j -
    (j : ℝ) ^ (q - 1) / ((q - 1).factorial : ℝ) * M.β j)

/-- The error constant (`def:lmm-error-constant`) of a method of order `p`: `C_{p+1} / σ(1)`. -/
@[book "def:lmm-error-constant"]
noncomputable def lmmErrorConst {k : ℕ} (M : LmmMethod k) (p : ℕ) : ℝ :=
  lmmConst M (p + 1) / (lmmSigma M).eval 1

/-- The constants `C_0` and `C_1` through the characteristic polynomials: `C_0 = ρ(1)` and
`C_1 = ρ'(1) - σ(1)`. -/
theorem lmmConst_zero_one {k : ℕ} (M : LmmMethod k) :
    lmmConst M 0 = (lmmRho M).eval 1 ∧
      lmmConst M 1 = (derivative (lmmRho M)).eval 1 - (lmmSigma M).eval 1 := by
  constructor
  · simp [lmmConst, lmmRho, eval_finsetSum]
  · rw [lmmConst, ite_eq_right one_ne_zero, sum_sub_distrib]
    simp only [lmmRho, lmmSigma, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum,
      eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, pow_one, pow_zero,
      Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, div_one, Nat.sub_self, one_mul]
    congr 1
    exact sum_congr rfl fun j _ => by ring

/-- The conditions `ρ(1) = 0` and `ρ'(1) = σ(1)` hold if and only if `C_0 = C_1 = 0`. -/
theorem lmm_consistent_iff_const {k : ℕ} (M : LmmMethod k) :
    ((lmmRho M).eval 1 = 0 ∧ (derivative (lmmRho M)).eval 1 = (lmmSigma M).eval 1) ↔
      lmmConst M 0 = 0 ∧ lmmConst M 1 = 0 := by
  rw [(lmmConst_zero_one M).1, (lmmConst_zero_one M).2, sub_eq_zero]

/-- A method has order `p`: for every `y : ℝ → ℝ` with `p + 1` continuous derivatives and every
`t`, the local error `L[y, h](t)` is `O(h^{p+1})` as `h → 0⁺`. -/
def LmmHasOrder {k : ℕ} (M : LmmMethod k) (p : ℕ) : Prop :=
  ∀ y : ℝ → ℝ, ContDiff ℝ (p + 1) y → ∀ t : ℝ,
    (fun h => lmmOperator M y h t) =O[𝓝[>] 0] fun h => h ^ (p + 1)

/-- The modulus of continuity `ω(δ)` of `g` on `[t₀, T]`: the largest value of `‖g s - g u‖` for
`s, u ∈ [t₀, T]` with `|s - u| ≤ δ`. -/
noncomputable def lmmModulus (g : ℝ → E) (t₀ T δ : ℝ) : ℝ :=
  sSup {r | ∃ s ∈ Set.Icc t₀ T, ∃ u ∈ Set.Icc t₀ T, |s - u| ≤ δ ∧ r = ‖g s - g u‖}

/-- The local error of a method with `C_0 = C_1 = 0`, through a bound `w` of `‖y' s - y' t‖` on
`[t, t + k h]`: `‖L[y, h](t)‖ ≤ c h w` with `c = ∑_j (j |α_j| + |β_j|)`. -/
theorem lmmOperator_norm_le {k : ℕ} (M : LmmMethod k) (hC0 : lmmConst M 0 = 0)
    (hC1 : lmmConst M 1 = 0) {y y' : ℝ → E} {t h w : ℝ} (hh : 0 ≤ h)
    (hy : ∀ s ∈ Set.Icc t (t + k * h), HasDerivAt y (y' s) s)
    (hw : ∀ s ∈ Set.Icc t (t + k * h), ‖y' s - y' t‖ ≤ w) :
    ‖lmmOperator M y h t‖ ≤ (∑ j ∈ range (k + 1), (j * |M.α j| + |M.β j|)) * h * w := by
  have h0 : ∑ j ∈ range (k + 1), M.α j = 0 := by simpa [lmmConst] using hC0
  have h1 : ∑ j ∈ range (k + 1), ((j : ℝ) * M.α j - M.β j) = 0 := by simpa [lmmConst] using hC1
  have hmem : ∀ j ∈ range (k + 1), ∀ s ∈ Set.Icc t (t + j * h), s ∈ Set.Icc t (t + k * h) := by
    intro j hj s hs
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact ⟨hs.1, hs.2.trans (by nlinarith)⟩
  have hsplit : lmmOperator M y h t =
      ∑ j ∈ range (k + 1), (M.α j • (y (t + j * h) - y t - (j * h) • y' t) -
        (h * M.β j) • (y' (t + j * h) - y' t)) +
      ((∑ j ∈ range (k + 1), M.α j) • y t +
        (h * ∑ j ∈ range (k + 1), ((j : ℝ) * M.α j - M.β j)) • y' t) := by
    rw [lmmOperator, sum_smul, mul_sum, sum_smul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hjm : t + j * h ∈ Set.Icc t (t + j * h) :=
      ⟨by nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)], le_rfl⟩
    rw [(hy _ (hmem j hj _ hjm)).deriv]
    module
  rw [hsplit, h0, h1, mul_zero, zero_smul, zero_smul, add_zero, add_zero, sum_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  have hjt : t ≤ t + j * h := le_add_of_nonneg_right (mul_nonneg j.cast_nonneg hh)
  have hmv : ‖y (t + j * h) - y t - (j * h) • y' t‖ ≤ w * (j * h) := by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => y s - (s - t) • y' t)
      (f' := fun s => y' s - y' t) (C := w)
      (fun s hs => by
        have hs' := (hy s (hmem j hj s hs)).sub
          (((hasDerivAt_id s).sub_const t).smul_const (y' t))
        rw [one_smul] at hs'
        exact hs'.hasDerivWithinAt)
      (fun s hs => hw s (hmem j hj s (Set.Ico_subset_Icc_self hs))) (t + j * h) ⟨hjt, le_rfl⟩
    simp only [sub_self, zero_smul, sub_zero, add_sub_cancel_left] at this
    rwa [sub_right_comm] at this
  have hd : ‖y' (t + j * h) - y' t‖ ≤ w := hw _ (hmem j hj _ ⟨hjt, le_rfl⟩)
  calc ‖M.α j • (y (t + j * h) - y t - (j * h) • y' t) - (h * M.β j) • (y' (t + j * h) - y' t)‖
      ≤ |M.α j| * (w * (j * h)) + (h * |M.β j|) * w := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hmv (abs_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh]
          exact mul_le_mul_of_nonneg_left hd (mul_nonneg hh (abs_nonneg _))
    _ = (j * |M.α j| + |M.β j|) * h * w := by ring

/-- A method with `C_0 = C_1 = 0` has order at least `1`. -/
theorem lmm_hasOrder_one_of_const {k : ℕ} (M : LmmMethod k) (hC0 : lmmConst M 0 = 0)
    (hC1 : lmmConst M 1 = 0) : LmmHasOrder M 1 := by
  intro y hy t
  have hy' : ContDiff ℝ 1 (deriv y) := by simpa using (contDiff_succ_iff_deriv.mp hy).2.2
  have hd : Differentiable ℝ y := (contDiff_succ_iff_deriv.mp hy).1
  obtain ⟨K, U, hU, hK⟩ := hy'.contDiffAt.exists_lipschitzOnWith (x := t)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  set c := ∑ j ∈ range (k + 1), ((j : ℝ) * |M.α j| + |M.β j|)
  refine IsBigO.of_bound (c * (K * k)) ?_
  have hk : (0 : ℝ) < k + 1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos hε hk)] with h hh
  have hkh : k * h < ε := by
    have := (lt_div_iff₀ hk).mp hh.2
    nlinarith [hh.1]
  have hin : ∀ s ∈ Set.Icc t (t + k * h), s ∈ U := fun s hs => hεU (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
    linarith [hs.2])
  have hb := lmmOperator_norm_le M hC0 hC1 hh.1.le (y' := deriv y) (w := K * (k * h))
    (fun s _ => (hd s).hasDerivAt) (fun s hs => by
      rw [← dist_eq_norm]
      refine (hK.dist_le_mul _ (hin s hs) _ (hin t ⟨le_rfl, ?_⟩)).trans ?_
      · nlinarith [hh.1, (k.cast_nonneg : (0 : ℝ) ≤ k)]
      · rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
        exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) K.coe_nonneg)
  rw [Real.norm_eq_abs (h ^ (1 + 1)), abs_of_nonneg (pow_nonneg hh.1.le _)]
  calc ‖lmmOperator M y h t‖ ≤ c * h * (K * (k * h)) := hb
    _ = c * (K * k) * h ^ (1 + 1) := by ring

/-- A method of order at least `1` has `C_0 = C_1 = 0`. -/
theorem lmm_const_of_hasOrder_one {k : ℕ} (M : LmmMethod k) (hM : LmmHasOrder M 1) :
    lmmConst M 0 = 0 ∧ lmmConst M 1 = 0 := by
  have hsq : Tendsto (fun h : ℝ => h ^ (1 + 1)) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_pow 2).tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds
  constructor
  · have h1 := hM (fun _ => 1) contDiff_const 0
    have he : (fun h => lmmOperator M (fun _ => (1 : ℝ)) h 0) = fun _ => lmmConst M 0 := by
      funext h
      simp [lmmOperator, lmmConst]
    rw [he] at h1
    exact tendsto_nhds_unique tendsto_const_nhds (h1.trans_tendsto hsq)
  · have h1 := hM id contDiff_id 0
    have he : (fun h => lmmOperator M id h 0) = fun h => h * lmmConst M 1 := by
      funext h
      simp only [lmmOperator, lmmConst, one_ne_zero, ite_false, id, zero_add, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp
      ring
    rw [he] at h1
    obtain ⟨K, hK⟩ := h1.bound
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), |lmmConst M 1| ≤ K * h := by
      filter_upwards [hK, self_mem_nhdsWithin] with h hb (hh : 0 < h)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hh,
        abs_of_nonneg (pow_nonneg hh.le _)] at hb
      rw [pow_succ, pow_one] at hb
      have : |lmmConst M 1| * h ≤ K * h * h := by linarith
      exact le_of_mul_le_mul_right this hh
    have hlim : Tendsto (fun h : ℝ => K * h) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul K).tendsto 0).mono_left nhdsWithin_le_nhds
    exact abs_nonpos_iff.mp (ge_of_tendsto hlim hev)

/-- Consistency (`prop:lmm-consistency`). Part 1: the conditions `ρ(1) = 0` and `ρ'(1) = σ(1)`
hold if and only if `C_0 = C_1 = 0`, and if and only if the method has order at least `1`.
Part 2: if the method is consistent and `y` has a continuous derivative on `[t₀, T]`, then
`‖L[y, h](t)‖ ≤ c h ω(k h)` with `c = ∑_j (j |α_j| + |β_j|)` for `t₀ ≤ t` and `t + k h ≤ T`,
where `ω` is the modulus of continuity of `y'` on `[t₀, T]`, and `ω(k h) → 0` as `h → 0⁺`.

In Lean: the order of `LmmHasOrder` asks `L[y, h](t) = O(h^{p+1})` as `h → 0⁺` of every `C^{p+1}`
function `y : ℝ → ℝ` at every `t`. In part 2, `y` has a derivative at each point of `[t₀, T]`,
and the bound holds at every `t` with `[t, t + k h] ⊆ [t₀, T]`, not only at the grid points. -/
@[book "prop:lmm-consistency"]
theorem lmm_consistency {k : ℕ} (M : LmmMethod k) :
    (((lmmRho M).eval 1 = 0 ∧ (derivative (lmmRho M)).eval 1 = (lmmSigma M).eval 1) ↔
      lmmConst M 0 = 0 ∧ lmmConst M 1 = 0) ∧
    (lmmConst M 0 = 0 ∧ lmmConst M 1 = 0 ↔ LmmHasOrder M 1) ∧
    (lmmConst M 0 = 0 ∧ lmmConst M 1 = 0 → ∀ (y : ℝ → E) (t₀ T : ℝ),
      (∀ s ∈ Set.Icc t₀ T, DifferentiableAt ℝ y s) → ContinuousOn (deriv y) (Set.Icc t₀ T) →
      (∀ h t, 0 < h → t₀ ≤ t → t + k * h ≤ T →
        ‖lmmOperator M y h t‖ ≤ (∑ j ∈ range (k + 1), (j * |M.α j| + |M.β j|)) * h *
          lmmModulus (deriv y) t₀ T (k * h)) ∧
      Tendsto (fun h => lmmModulus (deriv y) t₀ T (k * h)) (𝓝[>] 0) (𝓝 0)) := by
  refine ⟨lmm_consistent_iff_const M, ⟨fun h => lmm_hasOrder_one_of_const M h.1 h.2,
    lmm_const_of_hasOrder_one M⟩, fun hC y t₀ T hd hc => ⟨fun h t hh ht htT => ?_, ?_⟩⟩
  · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have hbdd : BddAbove {r | ∃ s ∈ Set.Icc t₀ T, ∃ u ∈ Set.Icc t₀ T, |s - u| ≤ k * h ∧
        r = ‖deriv y s - deriv y u‖} := by
      refine ⟨B + B, ?_⟩
      rintro r ⟨s, hs, u, hu, -, rfl⟩
      exact (norm_sub_le _ _).trans (add_le_add (hB s hs) (hB u hu))
    have hkh : 0 ≤ k * h := mul_nonneg k.cast_nonneg hh.le
    have hsub : ∀ s ∈ Set.Icc t (t + k * h), s ∈ Set.Icc t₀ T :=
      fun s hs => ⟨ht.trans hs.1, hs.2.trans htT⟩
    refine lmmOperator_norm_le M hC.1 hC.2 hh.le (fun s hs => (hd s (hsub s hs)).hasDerivAt)
      fun s hs => le_csSup hbdd ⟨s, hsub s hs, t, hsub t ⟨le_rfl, by linarith⟩, ?_, rfl⟩
    rw [abs_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  · have hu := isCompact_Icc.uniformContinuousOn_of_continuous hc
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff_le.mp hu (ε / 2) (half_pos hε)
    have hk : (0 : ℝ) < k + 1 := by positivity
    filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hk)] with h hh
    have hkh : k * h ≤ δ := by
      have := (lt_div_iff₀ hk).mp hh.2
      nlinarith [hh.1]
    have hle : lmmModulus (deriv y) t₀ T (k * h) ≤ ε / 2 := by
      refine Real.sSup_le ?_ (half_pos hε).le
      rintro r ⟨s, hs, u, hu', hsu, rfl⟩
      rw [← dist_eq_norm]
      exact hδu s hs u hu' (by rw [Real.dist_eq]; linarith)
    have hge : 0 ≤ lmmModulus (deriv y) t₀ T (k * h) :=
      Real.sSup_nonneg fun r ⟨_, _, _, _, _, hr⟩ => hr ▸ norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hge]
    linarith

/-! ### Zero-stability -/

/-- The root condition (`def:lmm-root-condition`): every root lies in the closed unit disc, and
the roots on the unit circle are simple. -/
@[book "def:lmm-root-condition"]
def LmmRootCondition (ρ : ℂ[X]) : Prop :=
  ∀ z, ρ.IsRoot z → ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → ρ.rootMultiplicity z = 1)

/-- A zero-stable method (`def:lmm-zero-stable`): its first characteristic polynomial, over `ℂ`,
satisfies the root condition. -/
@[book "def:lmm-zero-stable"]
def LmmZeroStable {k : ℕ} (M : LmmMethod k) : Prop :=
  LmmRootCondition (∑ j ∈ range (k + 1), C ((M.α j : ℝ) : ℂ) * X ^ j)

/-- The method `y_{n+2} + 4 y_{n+1} - 5 y_n = h (4 f_{n+1} + 2 f_n)`. -/
noncomputable def lmmUnstable : LmmMethod 2 where
  α j := if j = 0 then -5 else if j = 1 then 4 else if j = 2 then 1 else 0
  β j := if j = 0 then 2 else if j = 1 then 4 else 0
  hα := by norm_num
  h0 := by norm_num

/-- An unstable method of order 3 (`prop:lmm-unstable-example`): the method
`y_{n+2} + 4 y_{n+1} - 5 y_n = h (4 f_{n+1} + 2 f_n)` has `C_0 = ... = C_3 = 0`, so order 3, and
the error constant `1/36`, and it is not zero-stable. On `y' = 0` with `y_0 = 0` and
`y_1 = ε` it gives `y_n = (ε / 6) (1 - (-5)^n)`. -/
@[book "prop:lmm-unstable-example"]
theorem lmm_unstable_example (t₀ h ε : ℝ) :
    (∀ q ≤ 3, lmmConst lmmUnstable q = 0) ∧ lmmConst lmmUnstable 4 ≠ 0 ∧
    lmmErrorConst lmmUnstable 3 = 1 / 36 ∧ ¬ LmmZeroStable lmmUnstable ∧
    ∀ y : ℕ → ℝ, y 0 = 0 → y 1 = ε → (∀ n, LmmStep lmmUnstable (fun _ _ => 0) t₀ h y n) →
      ∀ n, y n = ε / 6 * (1 - (-5) ^ n) := by
  refine ⟨fun q hq => ?_, ?_, ?_, ?_, fun y h0 h1 hy n => ?_⟩
  · interval_cases q <;> norm_num [lmmConst, lmmUnstable, sum_range_succ, Nat.factorial_succ]
  · norm_num [lmmConst, lmmUnstable, sum_range_succ, Nat.factorial_succ]
  · norm_num [lmmErrorConst, lmmConst, lmmSigma, lmmUnstable, sum_range_succ, Nat.factorial_succ,
      eval_finsetSum]
  · intro hs
    have hr : (∑ j ∈ range (2 + 1), C ((lmmUnstable.α j : ℝ) : ℂ) * X ^ j).IsRoot (-5) := by
      rw [IsRoot.def]
      norm_num [eval_finsetSum, lmmUnstable, sum_range_succ]
    have h5 := (hs (-5) hr).1
    norm_num at h5
  · have hs : ∀ m, y (m + 2) = 5 * y m - 4 * y (m + 1) := by
      intro m
      have := hy m
      norm_num [LmmStep, lmmUnstable, sum_range_succ] at this
      linarith
    have key : ∀ m, y m = ε / 6 * (1 - (-5) ^ m) ∧ y (m + 1) = ε / 6 * (1 - (-5) ^ (m + 1)) := by
      intro m
      induction m with
      | zero =>
        simp only [zero_add, pow_zero, pow_one]
        rw [h0, h1]
        constructor <;> ring
      | succ m ih =>
        refine ⟨ih.2, ?_⟩
        have e2 : y (m + 1 + 1) = 5 * y m - 4 * y (m + 1) := hs m
        rw [e2, ih.1, ih.2]
        ring
    exact (key n).1

/-! ### Convergence -/

/-- A convergent multistep method (`def:lmm-convergent`): for every problem `y' = f(t, y)` on
`[t₀, T]` in `ℝ^d` with a continuous `f` that is Lipschitz in `y`, and for all computed values
`y_n(h)` whose starting errors `max_{j < k} ‖y(t_j) - y_j‖` tend to `0` as `h → 0⁺`, the errors
`max_{t_n ≤ T} ‖y(t_n) - y_n‖` tend to `0`. -/
@[book "def:lmm-convergent"]
def LmmConvergent {k : ℕ} (M : LmmMethod k) : Prop :=
  ∀ (d : ℕ) (f : ℝ → (Fin d → ℝ) → Fin d → ℝ) (y : ℝ → Fin d → ℝ) (t₀ T : ℝ),
    Continuous (Function.uncurry f) →
    (∃ L, ∀ t u w, ‖f t u - f t w‖ ≤ L * ‖u - w‖) →
    (∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt y (f t (y t)) (Set.Icc t₀ T) t) →
    ∀ ys : ℝ → ℕ → Fin d → ℝ,
      (∀ h, 0 < h → ∀ n : ℕ, t₀ + (n + k) * h ≤ T → LmmStep M f t₀ h (ys h) n) →
      (∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, ∀ j < k, ‖y (t₀ + j * h) - ys h j‖ ≤ ε) →
      ∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, ∀ n : ℕ, t₀ + n * h ≤ T → ‖y (t₀ + n * h) - ys h n‖ ≤ ε

end Math3.C1
