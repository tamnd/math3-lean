/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Sign
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.IntervalCases
import Math3.Core
import Math3.C8.Basic
import Math3.C8.Ch01NewtonTwoBody
import Math3.C8.Ch07HamiltonianMechanics
import Math3.C8.Ch10LiouvilleArnold
import Math3.C8.Flow

/-!
# C8 Chapter 11: Perturbation theory and KAM

The statements of Chapter 11 of C8 Classical Mechanics. The chapter studies a system near an
integrable one. It proves the averaging theorem with the pendulum whose pivot shakes, and it shows
that the action is an adiabatic invariant. Then it treats small divisors: the homological equation,
the Diophantine condition and the Lindstedt series. The last part is about the kicked rotor, the
section maps, which keep areas, and the width of a resonance.

In Lean a function on the torus `Tⁿ` is a function on `Fin n → ℝ` with the period `2π` in each
variable, and an average over the torus is an integral over the box `[0, 2π]ⁿ`.

Not stated here:

* `thm:kam-kam` (KAM theorem) and `thm:kam-twist` (twist theorem): the book quotes both theorems
  without a proof, and Mathlib does not have them.
-/

namespace Math3.C8

section

open Filter MeasureTheory Set Topology Metric
open scoped ContDiff NNReal

section Averaging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean `(2π)⁻¹ ∫₀^{2π} f(x, s) ds` over the time. -/
noncomputable def mean (f : E × ℝ → E) (x : E) : E :=
  (2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..2 * Real.pi, f (x, s)

/-- What the averaging theorem uses of `f` on `D`: it is continuous and periodic in the time, it is
bounded by `B`, and it has the Lipschitz constant `L` on the balls of radius `ρ` in `D`. -/
structure Averageable (f : E × ℝ → E) (D : Set E) (B L ρ : ℝ) : Prop where
  cont : ContinuousOn f (D ×ˢ univ)
  periodic : ∀ x ∈ D, ∀ t, f (x, t + 2 * Real.pi) = f (x, t)
  bound : ∀ x ∈ D, ∀ t, ‖f (x, t)‖ ≤ B
  lip : ∀ c, closedBall c ρ ⊆ D → ∀ x ∈ closedBall c ρ, ∀ t, ‖f (x, t) - f (c, t)‖ ≤ L * ‖x - c‖

variable {f : E × ℝ → E} {D : Set E} {B L ρ : ℝ}

omit [NormedSpace ℝ E] in
theorem Averageable.slice (h : Averageable f D B L ρ) {x : E} (hx : x ∈ D) :
    Continuous fun s => f (x, s) :=
  h.cont.comp_continuous (by fun_prop) fun _ => ⟨hx, mem_univ _⟩

theorem Averageable.norm_mean_le (h : Averageable f D B L ρ) {x : E} (hx : x ∈ D) :
    ‖mean f x‖ ≤ B := by
  have h1 : ‖∫ s in (0 : ℝ)..2 * Real.pi, f (x, s)‖ ≤ B * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => h.bound x hx s
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
  rw [mean, norm_smul, norm_inv, Real.norm_of_nonneg Real.two_pi_pos.le,
    inv_mul_le_iff₀ Real.two_pi_pos]
  linarith

theorem Averageable.norm_mean_sub_le (h : Averageable f D B L ρ) {c x : E}
    (hc : closedBall c ρ ⊆ D) (hx : x ∈ closedBall c ρ) (hcD : c ∈ D) :
    ‖mean f x - mean f c‖ ≤ L * ‖x - c‖ := by
  have h1 : ‖∫ s in (0 : ℝ)..2 * Real.pi, (f (x, s) - f (c, s))‖
      ≤ L * ‖x - c‖ * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => h.lip c hc x hx s
  rw [sub_zero, abs_of_pos Real.two_pi_pos, intervalIntegral.integral_sub
    ((h.slice (hc hx)).intervalIntegrable _ _) ((h.slice hcD).intervalIntegrable _ _)] at h1
  rw [mean, mean, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg Real.two_pi_pos.le,
    inv_mul_le_iff₀ Real.two_pi_pos]
  linarith

/-- For a fixed `x` the integral over a whole period is the integral of the mean. -/
theorem Averageable.integral_period (h : Averageable f D B L ρ) {x : E} (hx : x ∈ D) (a : ℝ) :
    ∫ s in a..a + 2 * Real.pi, f (x, s) = (2 * Real.pi) • mean f x := by
  have h1 : Function.Periodic (fun s => f (x, s)) (2 * Real.pi) := h.periodic x hx
  rw [h1.intervalIntegral_add_eq a 0, zero_add, mean, smul_smul,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]

/-- For a fixed `x` the integral of `f` minus its mean stays below `πB`. -/
theorem Averageable.norm_integral_sub_le (h : Averageable f D B L ρ) {x : E} (hx : x ∈ D)
    {a t : ℝ} (h1 : a ≤ t) (h2 : t ≤ a + 2 * Real.pi) :
    ‖(∫ s in a..t, f (x, s)) - (t - a) • mean f x‖ ≤ Real.pi * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h.bound x hx 0)
  have hi : ∀ u w, IntervalIntegrable (fun s => f (x, s)) volume u w := fun u w =>
    (h.slice hx).intervalIntegrable u w
  have h3 := (intervalIntegral.integral_add_adjacent_intervals (hi a t)
    (hi t (a + 2 * Real.pi))).trans (h.integral_period hx a)
  have h4 : ‖∫ s in a..t, f (x, s)‖ ≤ B * |t - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => h.bound x hx s
  have h5 : ‖∫ s in t..a + 2 * Real.pi, f (x, s)‖ ≤ B * |a + 2 * Real.pi - t| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => h.bound x hx s
  rw [abs_of_nonneg (by linarith)] at h4 h5
  have hp := Real.pi_pos
  have h6 : (2 * Real.pi) • ((∫ s in a..t, f (x, s)) - (t - a) • mean f x) =
      (a + 2 * Real.pi - t) • (∫ s in a..t, f (x, s))
        - (t - a) • ∫ s in t..a + 2 * Real.pi, f (x, s) := by
    rw [smul_sub, smul_comm (2 * Real.pi) (t - a), ← h3]
    module
  have h7 : 2 * Real.pi * ‖(∫ s in a..t, f (x, s)) - (t - a) • mean f x‖
      ≤ (a + 2 * Real.pi - t) * (B * (t - a)) + (t - a) * (B * (a + 2 * Real.pi - t)) := by
    have h9 : 2 * Real.pi * ‖(∫ s in a..t, f (x, s)) - (t - a) • mean f x‖
        = ‖(2 * Real.pi) • ((∫ s in a..t, f (x, s)) - (t - a) • mean f x)‖ := by
      rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le]
    rw [h9, h6]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ a + 2 * Real.pi - t),
      Real.norm_of_nonneg (by linarith : 0 ≤ t - a)]
    exact add_le_add (mul_le_mul_of_nonneg_left h4 (by linarith))
      (mul_le_mul_of_nonneg_left h5 (by linarith))
  have h8 : 0 ≤ B * (t - a - Real.pi) ^ 2 := by positivity
  refine le_of_mul_le_mul_left (h7.trans ?_) Real.two_pi_pos
  nlinarith

/-- The sum of the fast changes along a slow curve `y`. -/
noncomputable def fastSum (f : E × ℝ → E) (y : ℝ → E) (ε t : ℝ) : E :=
  ε • (∫ s in (0 : ℝ)..t, f (y s, s)) - (y t - y 0)

variable {y : ℝ → E} {ε S : ℝ}

omit [NormedSpace ℝ E] in
theorem Averageable.continuous_along (h : Averageable f D B L ρ) (hy : Continuous y)
    (hD : ∀ t, y t ∈ D) : Continuous fun s => f (y s, s) :=
  h.cont.comp_continuous (by fun_prop) fun s => ⟨hD s, mem_univ _⟩

theorem Averageable.hasDerivWithinAt_fastSum [CompleteSpace E] (h : Averageable f D B L ρ)
    (hy : Continuous y) (hD : ∀ t, y t ∈ D)
    (hy' : ∀ t ∈ Ico 0 S, HasDerivWithinAt y (ε • mean f (y t)) (Ici t) t) {t : ℝ}
    (ht : t ∈ Ico 0 S) :
    HasDerivWithinAt (fastSum f y ε) (ε • (f (y t, t) - mean f (y t))) (Ici t) t := by
  have h1 := h.continuous_along hy hD
  have h2 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, f (y s, s)) (f (y t, t)) t :=
    intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable _ _)
      (h1.stronglyMeasurableAtFilter _ _) h1.continuousAt
  refine ((h2.const_smul ε).hasDerivWithinAt.sub ((hy' t ht).sub_const (y 0))).congr_deriv ?_
  rw [smul_sub]

/-- In one period the sum changes by little: the frozen part is bounded, and the slow curve moves
only by the order `ε`. -/
theorem Averageable.fastSum_step [CompleteSpace E] (h : Averageable f D B L ρ) (hy : Continuous y)
    (hD : ∀ t, y t ∈ D) (hball : ∀ t, closedBall (y t) ρ ⊆ D) (hL : 0 ≤ L) (hε : 0 < ε)
    (hsmall : 2 * Real.pi * B * ε ≤ ρ)
    (hy' : ∀ t ∈ Ico 0 S, HasDerivWithinAt y (ε • mean f (y t)) (Ici t) t) {a t : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ a + 2 * Real.pi) (htS : t ≤ S) :
    ‖fastSum f y ε t - fastSum f y ε a
      - ε • ((∫ s in a..t, f (y a, s)) - (t - a) • mean f (y a))‖
      ≤ ε ^ 2 * L * B * (t - a) ^ 2 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h.bound (y 0) (hD 0) 0)
  have hyc := h.continuous_along hy hD
  have hdc : Continuous (fastSum f y ε) := by
    unfold fastSum
    exact ((intervalIntegral.continuous_primitive (fun u w => hyc.intervalIntegrable u w)
      0).const_smul ε).sub (hy.sub continuous_const)
  have hfc := h.slice (hD a)
  have hsub : ∀ s ∈ Ico a t, s ∈ Ico 0 S := fun s hs => ⟨ha.trans hs.1, hs.2.trans_le htS⟩
  -- the curve moves slowly
  have hmove : ∀ s ∈ Icc a t, ‖y s - y a‖ ≤ ε * B * (s - a) :=
    norm_image_sub_le_of_norm_deriv_right_le_segment hy.continuousOn
      (fun s hs => hy' s (hsub s hs)) fun s _ => by
        rw [norm_smul, Real.norm_of_nonneg hε.le]
        exact mul_le_mul_of_nonneg_left (h.norm_mean_le (hD s)) hε.le
  have hcont : ContinuousOn (fun t => fastSum f y ε t - fastSum f y ε a
      - ε • ((∫ s in a..t, f (y a, s)) - (t - a) • mean f (y a))) (Icc a t) := by
    refine ((hdc.sub continuous_const).sub (Continuous.const_smul (Continuous.sub ?_ ?_)
      ε)).continuousOn
    · exact intervalIntegral.continuous_primitive (fun u w => hfc.intervalIntegrable u w) a
    · exact (continuous_id.sub continuous_const).smul continuous_const
  have hderiv : ∀ s ∈ Ico a t, HasDerivWithinAt (fun t => fastSum f y ε t - fastSum f y ε a
      - ε • ((∫ s in a..t, f (y a, s)) - (t - a) • mean f (y a)))
      (ε • (f (y s, s) - mean f (y s)) - ε • (f (y a, s) - mean f (y a))) (Ici s) s := by
    intro s hs
    have h2 : HasDerivAt (fun t => ∫ s in a..t, f (y a, s)) (f (y a, s)) s :=
      intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable _ _)
        (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt
    have h3 : HasDerivAt (fun t : ℝ => (t - a) • mean f (y a)) (mean f (y a)) s := by
      have h4 := ((hasDerivAt_id s).sub_const a).smul_const (mean f (y a))
      rwa [one_smul] at h4
    exact ((h.hasDerivWithinAt_fastSum hy hD hy' (hsub s hs)).sub_const _).sub
      ((h2.sub h3).const_smul ε).hasDerivWithinAt
  have hbd : ∀ s ∈ Ico a t,
      ‖ε • (f (y s, s) - mean f (y s)) - ε • (f (y a, s) - mean f (y a))‖
        ≤ ε ^ 2 * L * B * (2 * (s - a)) := by
    intro s hs
    have h1 := hmove s (Ico_subset_Icc_self hs)
    have h2 : y s ∈ closedBall (y a) ρ := by
      rw [mem_closedBall, dist_eq_norm]
      refine h1.trans (le_trans ?_ hsmall)
      have h3 : s - a ≤ 2 * Real.pi := by linarith [hs.2]
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hε.le hB)
      linarith
    have h3 := h.lip (y a) (hball a) (y s) h2 s
    have h4 := h.norm_mean_sub_le (hball a) h2 (hD a)
    have h5 : ε • (f (y s, s) - mean f (y s)) - ε • (f (y a, s) - mean f (y a)) =
        ε • ((f (y s, s) - f (y a, s)) - (mean f (y s) - mean f (y a))) := by module
    rw [h5, norm_smul, Real.norm_of_nonneg hε.le]
    have h6 := norm_sub_le (f (y s, s) - f (y a, s)) (mean f (y s) - mean f (y a))
    have h7 := mul_le_mul_of_nonneg_left h1 hL
    calc ε * ‖f (y s, s) - f (y a, s) - (mean f (y s) - mean f (y a))‖
        ≤ ε * (2 * (L * (ε * B * (s - a)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = ε ^ 2 * L * B * (2 * (s - a)) := by ring
  have hsq : ∀ s : ℝ, HasDerivAt (fun s => ε ^ 2 * L * B * (s - a) ^ 2)
      (ε ^ 2 * L * B * (2 * (s - a))) s := by
    intro s
    refine ((((hasDerivAt_id s).sub_const a).pow 2).const_mul (ε ^ 2 * L * B)).congr_deriv ?_
    simp only [id_eq, mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont hderiv ?_ hsq hbd
    (right_mem_Icc.mpr hat)
  rw [intervalIntegral.integral_same, sub_self, sub_self, zero_smul, sub_zero, smul_zero, sub_zero,
    norm_zero]
  positivity

/-- The sum of the fast changes stays of the order `ε` up to times of the order `1/ε`. -/
theorem Averageable.norm_fastSum_le [CompleteSpace E] (h : Averageable f D B L ρ)
    (hy : Continuous y)
    (hD : ∀ t, y t ∈ D) (hball : ∀ t, closedBall (y t) ρ ⊆ D) (hL : 0 ≤ L) (hε : 0 < ε)
    (hsmall : 2 * Real.pi * B * ε ≤ ρ)
    (hy' : ∀ t ∈ Ico 0 S, HasDerivWithinAt y (ε • mean f (y t)) (Ici t) t) {t : ℝ}
    (ht : t ∈ Icc 0 S) :
    ‖fastSum f y ε t‖ ≤ ε * (Real.pi * B) + 2 * Real.pi * (ε ^ 2 * L * B) * t := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h.bound (y 0) (hD 0) 0)
  have hp := Real.pi_pos
  have hK : 0 ≤ ε ^ 2 * L * B := by positivity
  have hstep : ∀ {a t : ℝ}, 0 ≤ a → a ≤ t → t ≤ a + 2 * Real.pi → t ≤ S →
      ‖fastSum f y ε t - fastSum f y ε a
        - ε • ((∫ s in a..t, f (y a, s)) - (t - a) • mean f (y a))‖
        ≤ 2 * Real.pi * (ε ^ 2 * L * B) * (t - a) := by
    intro a t h1 h2 h3 h4
    refine (h.fastSum_step hy hD hball hL hε hsmall hy' h1 h2 h3 h4).trans ?_
    have h5 : (t - a) * (t - a) ≤ 2 * Real.pi * (t - a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h5 hK
    linarith
  -- the ends of the periods
  have hends : ∀ k : ℕ, 2 * Real.pi * k ≤ S →
      ‖fastSum f y ε (2 * Real.pi * k)‖ ≤ 2 * Real.pi * (ε ^ 2 * L * B) * (2 * Real.pi * k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, mul_zero, mul_zero, fastSum, intervalIntegral.integral_same, smul_zero,
        sub_self, sub_zero, norm_zero]
    | succ k ih =>
      intro hk
      have h0 : (0 : ℝ) ≤ 2 * Real.pi * k := by positivity
      have h1 : 2 * Real.pi * ((k + 1 : ℕ) : ℝ) = 2 * Real.pi * k + 2 * Real.pi := by
        push_cast
        ring
      rw [h1] at hk ⊢
      have h2 := ih (by linarith)
      have h3 := hstep h0 (by linarith : 2 * Real.pi * k ≤ 2 * Real.pi * k + 2 * Real.pi) le_rfl hk
      rw [h.integral_period (hD _), add_sub_cancel_left, sub_self, smul_zero, sub_zero] at h3
      have h4 := norm_add_le (fastSum f y ε (2 * Real.pi * k + 2 * Real.pi)
        - fastSum f y ε (2 * Real.pi * k)) (fastSum f y ε (2 * Real.pi * k))
      rw [sub_add_cancel] at h4
      linarith
  -- the last period
  have hk0 : 0 ≤ t / (2 * Real.pi) := div_nonneg ht.1 Real.two_pi_pos.le
  have h1 : 2 * Real.pi * (⌊t / (2 * Real.pi)⌋₊ : ℝ) ≤ t := by
    have h2 := (le_div_iff₀ Real.two_pi_pos).mp (Nat.floor_le hk0)
    linarith
  have h2 : t ≤ 2 * Real.pi * (⌊t / (2 * Real.pi)⌋₊ : ℝ) + 2 * Real.pi := by
    have h3 := (div_lt_iff₀ Real.two_pi_pos).mp (Nat.lt_floor_add_one (t / (2 * Real.pi)))
    linarith
  have h0 : (0 : ℝ) ≤ 2 * Real.pi * (⌊t / (2 * Real.pi)⌋₊ : ℝ) := by positivity
  have h3 := hends _ (h1.trans ht.2)
  have h4 := hstep h0 h1 h2 ht.2
  have h5 := mul_le_mul_of_nonneg_left
    (h.norm_integral_sub_le (hD (2 * Real.pi * (⌊t / (2 * Real.pi)⌋₊ : ℝ))) h1 h2) hε.le
  generalize 2 * Real.pi * (⌊t / (2 * Real.pi)⌋₊ : ℝ) = a at h0 h1 h2 h3 h4 h5
  rw [← Real.norm_of_nonneg hε.le, ← norm_smul, Real.norm_of_nonneg hε.le] at h5
  have h6 := norm_add₃_le (a := fastSum f y ε t - fastSum f y ε a
        - ε • ((∫ s in a..t, f (y a, s)) - (t - a) • mean f (y a)))
    (b := ε • ((∫ s in a..t, f (y a, s)) - (t - a) • mean f (y a))) (c := fastSum f y ε a)
  rw [sub_add_cancel, sub_add_cancel] at h6
  linarith

/-- The heart of the averaging theorem. A solution `x` stays near the slow curve `y`. The equation
for `x` is used only as long as `x` is in the ball of radius `ρ` about `y`. -/
theorem Averageable.near [CompleteSpace E] (h : Averageable f D B L ρ) (hy : Continuous y)
    (hD : ∀ t, y t ∈ D) (hball : ∀ t, closedBall (y t) ρ ⊆ D) (hL : 0 < L) (hε : 0 < ε)
    (hsmall : 2 * Real.pi * B * ε ≤ ρ)
    (hy' : ∀ t ∈ Ico 0 S, HasDerivWithinAt y (ε • mean f (y t)) (Ici t) t) {x : ℝ → E}
    (hx : ContinuousOn x (Icc 0 S)) (hx0 : x 0 = y 0)
    (hx' : ∀ t ∈ Ico 0 S, x t ∈ closedBall (y t) ρ →
      HasDerivWithinAt x (ε • f (x t, t)) (Ici t) t)
    (hρ : ε * (Real.pi * B + 2 * Real.pi * L * B * (ε * S)) * Real.exp (L * (ε * S)) < ρ) :
    ∀ t ∈ Icc 0 S, ‖x t - y t‖ ≤
      ε * (Real.pi * B + 2 * Real.pi * L * B * (ε * S)) * Real.exp (L * (ε * S)) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h.bound (y 0) (hD 0) 0)
  have hp := Real.pi_pos
  -- the bound as long as `x` is near `y`
  have key : ∀ S' ∈ Icc 0 S, (∀ t ∈ Ico 0 S', x t ∈ closedBall (y t) ρ) → ∀ t ∈ Icc 0 S',
      ‖x t - y t‖ ≤
        ε * (Real.pi * B + 2 * Real.pi * L * B * (ε * S)) * Real.exp (L * (ε * S)) := by
    intro S' hS' hnear t ht
    have hS0 : 0 ≤ S := hS'.1.trans hS'.2
    have hM : 0 ≤ ε * (Real.pi * B + 2 * Real.pi * L * B * (ε * S)) := by positivity
    have hdr : ∀ s ∈ Icc 0 S', ‖fastSum f y ε s‖ ≤
        ε * (Real.pi * B + 2 * Real.pi * L * B * (ε * S)) := by
      intro s hs
      have hs1 : s ≤ S := hs.2.trans hS'.2
      refine (h.norm_fastSum_le hy hD hball hL.le hε hsmall hy' ⟨hs.1, hs1⟩).trans ?_
      have h1 := mul_le_mul_of_nonneg_left hs1
        (by positivity : 0 ≤ 2 * Real.pi * (ε ^ 2 * L * B))
      linarith
    have hdc : Continuous (fastSum f y ε) := by
      unfold fastSum
      exact ((intervalIntegral.continuous_primitive
        (fun u w => (h.continuous_along hy hD).intervalIntegrable u w) 0).const_smul ε).sub
        (hy.sub continuous_const)
    have hvc : ContinuousOn (fun t => x t - y t - fastSum f y ε t) (Icc 0 S') :=
      ((hx.mono (Icc_subset_Icc_right hS'.2)).sub hy.continuousOn).sub hdc.continuousOn
    have hv' : ∀ s ∈ Ico 0 S', HasDerivWithinAt (fun t => x t - y t - fastSum f y ε t)
        (ε • (f (x s, s) - f (y s, s))) (Ici s) s := by
      intro s hs
      have hs1 : s ∈ Ico 0 S := ⟨hs.1, hs.2.trans_le hS'.2⟩
      refine (((hx' s hs1 (hnear s hs)).sub (hy' s hs1)).sub
        (h.hasDerivWithinAt_fastSum hy hD hy' hs1)).congr_deriv ?_
      module
    have hbd : ∀ s ∈ Ico 0 S', ‖ε • (f (x s, s) - f (y s, s))‖ ≤
        ε * L * ‖x s - y s - fastSum f y ε s‖
          + ε * L * (ε * (Real.pi * B + 2 * Real.pi * L * B * (ε * S))) := by
      intro s hs
      have h1 := h.lip (y s) (hball s) (x s) (hnear s hs) s
      have h2 := norm_add_le (x s - y s - fastSum f y ε s) (fastSum f y ε s)
      rw [sub_add_cancel] at h2
      have h3 := hdr s (Ico_subset_Icc_self hs)
      have h4 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl h3))
        (mul_nonneg hε.le hL.le)
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      have h5 := mul_le_mul_of_nonneg_left h1 hε.le
      linarith
    have h0 : ‖x 0 - y 0 - fastSum f y ε 0‖ ≤ 0 := by
      rw [hx0, fastSum, intervalIntegral.integral_same, smul_zero, sub_self, sub_self, sub_self,
        norm_zero]
    have h1 := norm_le_gronwallBound_of_norm_deriv_right_le hvc hv' h0 hbd t ht
    have hK : ε * L ≠ 0 := (mul_pos hε hL).ne'
    rw [gronwallBound_of_K_ne_0 hK] at h1
    simp only [zero_mul, zero_add, sub_zero] at h1
    rw [mul_div_cancel_left₀ _ hK] at h1
    have h2 := norm_add_le (x t - y t - fastSum f y ε t) (fastSum f y ε t)
    rw [sub_add_cancel] at h2
    have h3 := hdr t ht
    have h4 : Real.exp (ε * L * t) ≤ Real.exp (L * (ε * S)) := by
      refine Real.exp_le_exp.mpr ?_
      have h5 := mul_le_mul_of_nonneg_left (ht.2.trans hS'.2) (mul_nonneg hε.le hL.le)
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hM
    linarith
  -- `x` cannot reach the sphere of radius `ρ`
  have hall : ∀ t ∈ Icc 0 S, ‖x t - y t‖ < ρ := by
    by_contra! hcon
    obtain ⟨t₀, ht₀, h1⟩ := hcon
    have hZ : IsCompact (Icc 0 S ∩ {t | ρ ≤ ‖x t - y t‖}) := by
      have h2 : ContinuousOn (fun t => ‖x t - y t‖) (Icc 0 S) := (hx.sub hy.continuousOn).norm
      exact isCompact_Icc.of_isClosed_subset
        (h2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    have hne : (Icc 0 S ∩ {t | ρ ≤ ‖x t - y t‖}).Nonempty := ⟨t₀, ht₀, h1⟩
    have h2 := hZ.sInf_mem hne
    have h3 : ∀ t ∈ Ico 0 (sInf (Icc 0 S ∩ {t | ρ ≤ ‖x t - y t‖})),
        x t ∈ closedBall (y t) ρ := by
      intro t ht
      rw [mem_closedBall, dist_eq_norm]
      by_contra! h4
      exact (ht.2.trans_le (csInf_le hZ.bddBelow ⟨⟨ht.1, ht.2.le.trans h2.1.2⟩, h4.le⟩)).false
    have h4 := key _ h2.1 h3 _ (right_mem_Icc.mpr h2.1.1)
    exact ((h4.trans_lt hρ).trans_le h2.2).false
  intro t ht
  refine key S ⟨ht.1.trans ht.2, le_rfl⟩ (fun s hs => ?_) t ht
  rw [mem_closedBall, dist_eq_norm]
  exact (hall s (Ico_subset_Icc_self hs)).le

/-- The constant `C = 2πB(1 + LT)e^{LT}` of the averaging theorem. -/
noncomputable def averagingConstant (B L T : ℝ) : ℝ :=
  2 * Real.pi * B * (1 + L * T) * Real.exp (L * T)

/-- A solution on `[0, T]`, continued by constants, in the fast time. -/
theorem slow_curve [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) {Y : ℝ → E} {V : E → E}
    (hY : ∀ τ ∈ Icc 0 T, HasDerivWithinAt Y (V (Y τ)) (Icc 0 T) τ) :
    ∃ y : ℝ → E, Continuous y ∧ (∀ t, ∃ τ ∈ Icc 0 T, y t = Y τ) ∧
      (∀ t ∈ Icc 0 (T / ε), y t = Y (ε * t)) ∧
      ∀ t ∈ Ico 0 (T / ε), HasDerivWithinAt y (ε • V (y t)) (Ici t) t := by
  have hYc : ContinuousOn Y (Icc 0 T) := fun τ hτ => (hY τ hτ).continuousWithinAt
  have h1 : ∀ t ∈ Icc 0 (T / ε), ε * t ∈ Icc 0 T := fun t ht =>
    ⟨mul_nonneg hε.le ht.1, by
      have := (le_div_iff₀ hε).mp ht.2
      linarith⟩
  have h2 : ∀ t ∈ Icc 0 (T / ε), Y (projIcc 0 T hT (ε * t)) = Y (ε * t) := fun t ht => by
    rw [projIcc_of_mem hT (h1 t ht)]
  refine ⟨fun t => Y (projIcc 0 T hT (ε * t)), ?_, fun t => ⟨_, (projIcc 0 T hT (ε * t)).2, rfl⟩,
    h2, fun t ht => ?_⟩
  · exact hYc.comp_continuous (continuous_subtype_val.comp (continuous_projIcc.comp
      (continuous_const.mul continuous_id))) fun t => (projIcc 0 T hT (ε * t)).2
  · have ht' : t ∈ Icc 0 (T / ε) := Ico_subset_Icc_self ht
    have h3 : HasDerivWithinAt (fun t => Y (ε * t)) (ε • V (Y (ε * t))) (Icc 0 (T / ε)) t := by
      have h4 : HasDerivWithinAt (fun t : ℝ => ε * t) ε (Icc 0 (T / ε)) t := by
        have h5 := ((hasDerivAt_id t).const_mul ε).hasDerivWithinAt (s := Icc 0 (T / ε))
        rwa [mul_one] at h5
      exact HasDerivWithinAt.scomp t (hY (ε * t) (h1 t ht')) h4 h1
    have h4 : HasDerivWithinAt (fun t => Y (projIcc 0 T hT (ε * t))) (ε • V (Y (ε * t)))
        (Icc 0 (T / ε)) t := h3.congr h2 (h2 t ht')
    change HasDerivWithinAt _ (ε • V (Y (projIcc 0 T hT (ε * t)))) _ _
    rw [h2 t ht']
    exact hasDerivWithinAt_Ici h4 ht

/-- The averaging theorem for a solution `x` that is already given, in the slow time. The equation
for `x` is used only as long as `x` is in the ball of radius `ρ` about `Y`. -/
theorem Averageable.near_slow [CompleteSpace E] (h : Averageable f D B L ρ) (hB : 0 < B)
    (hL : 0 < L) {T : ℝ} (hT : 0 ≤ T) {Y : ℝ → E} (hρ0 : 0 < ρ)
    (hY : ∀ τ ∈ Icc 0 T, HasDerivWithinAt Y (mean f (Y τ)) (Icc 0 T) τ)
    (hball : ∀ τ ∈ Icc 0 T, closedBall (Y τ) ρ ⊆ D) (hε : 0 < ε)
    (hερ : ε < ρ / averagingConstant B L T) {x : ℝ → E} (hx : ContinuousOn x (Icc 0 (T / ε)))
    (hx0 : x 0 = Y 0)
    (hx' : ∀ t ∈ Ico 0 (T / ε), x t ∈ closedBall (Y (ε * t)) ρ →
      HasDerivWithinAt x (ε • f (x t, t)) (Ici t) t) :
    ∀ t ∈ Icc 0 (T / ε), ‖x t - Y (ε * t)‖ ≤ averagingConstant B L T * ε := by
  have hp := Real.pi_pos
  have hLT : 0 ≤ L * T := mul_nonneg hL.le hT
  have hC : 2 * Real.pi * B ≤ averagingConstant B L T := by
    have h1 : 1 ≤ (1 + L * T) * Real.exp (L * T) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp hLT)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi * B)
    rw [averagingConstant]
    linarith
  have hC0 : 0 < averagingConstant B L T := lt_of_lt_of_le (by positivity) hC
  have hερ' : averagingConstant B L T * ε < ρ := by
    have := (lt_div_iff₀ hC0).mp hερ
    linarith
  obtain ⟨y, hy, hyY, hyt, hy'⟩ := slow_curve hT hε hY
  have hS : ε * (T / ε) = T := mul_div_cancel₀ T hε.ne'
  have hball' : ∀ t, closedBall (y t) ρ ⊆ D := fun t => by
    obtain ⟨τ, hτ, h1⟩ := hyY t
    rw [h1]
    exact hball τ hτ
  have hle : ε * (Real.pi * B + 2 * Real.pi * L * B * (ε * (T / ε)))
      * Real.exp (L * (ε * (T / ε))) ≤ averagingConstant B L T * ε := by
    rw [hS, averagingConstant]
    have h1 : 0 ≤ ε * (Real.pi * B) * Real.exp (L * T) := by positivity
    linarith
  have h0 : (0 : ℝ) ∈ Icc 0 (T / ε) := left_mem_Icc.mpr (div_nonneg hT hε.le)
  have h1 := h.near hy (fun t => hball' t (mem_closedBall_self hρ0.le)) hball' hL hε
    ((mul_le_mul_of_nonneg_right hC hε.le).trans hερ'.le) hy' hx
    (by rw [hx0, hyt 0 h0, mul_zero])
    (fun t ht hxt => hx' t ht (by rwa [← hyt t (Ico_subset_Icc_self ht)])) (hle.trans_lt hερ')
  intro t ht
  rw [← hyt t ht]
  exact (h1 t ht).trans hle

/-- A function of class `C¹` on `D × ℝ` with these bounds satisfies `Averageable`. -/
theorem averageable_of_contDiffOn (hDo : IsOpen D) (hf : ContDiffOn ℝ 1 f (D ×ˢ univ))
    (hper : ∀ x ∈ D, ∀ t, f (x, t + 2 * Real.pi) = f (x, t)) (hfB : ∀ x ∈ D, ∀ t, ‖f (x, t)‖ ≤ B)
    (hfL : ∀ x ∈ D, ∀ t, ‖fderiv ℝ (fun x => f (x, t)) x‖ ≤ L) (hρ0 : 0 ≤ ρ) :
    Averageable f D B L ρ := by
  refine ⟨hf.continuousOn, hper, hfB, fun c hc x hx t => ?_⟩
  refine (convex_closedBall c ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => f (x, t)) (f' := fun x => fderiv ℝ (fun x => f (x, t)) x) (fun z hz => ?_)
    (fun z hz => hfL z (hc hz) t) (mem_closedBall_self hρ0) hx
  have h1 : ContDiffAt ℝ 1 f (z, t) :=
    hf.contDiffAt ((hDo.prod isOpen_univ).mem_nhds ⟨hc hz, mem_univ _⟩)
  have h2 : DifferentiableAt ℝ (fun x => f (x, t)) z :=
    DifferentiableAt.comp z (h1.differentiableAt one_ne_zero)
      (differentiableAt_id.prodMk (differentiableAt_const t))
  exact h2.hasFDerivAt.hasFDerivWithinAt

/-- An equation of class `C¹` on an open set, changed outside of a compact set `K`, has a solution
on all of `[0, S]`. -/
theorem exists_solution_cutoff [FiniteDimensional ℝ E] {U : Set (E × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {K : Set (E × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) (hS : 0 ≤ S)
    (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ContinuousOn x (Icc 0 S) ∧ ∀ t ∈ Icc 0 S, (x t, t) ∈ K →
      HasDerivWithinAt x (f (x t, t)) (Icc 0 S) t := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ, _, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 1)
    (isOpen_interior (s := K')).isClosed_compl hK.isClosed
    (disjoint_left.mpr fun z hz hzK => hz (hKK' hzK))
  have hsupp : tsupport (fun z => χ z • f z) ⊆ K' := by
    refine closure_minimal (fun z hz => ?_) hK'.isClosed
    by_contra h1
    refine hz ?_
    change χ z • f z = 0
    rw [(hχ0 z).mp fun h2 => h1 (interior_subset h2), zero_smul]
  have hcs : HasCompactSupport fun z => χ z • f z := hK'.of_isClosed_subset
    (isClosed_tsupport _) hsupp
  have hF : ContDiff ℝ 1 fun z => χ z • f z := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ tsupport fun z => χ z • f z
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hK'U (hsupp hz))))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  obtain ⟨Λ, hΛ⟩ := hF.lipschitzWith_of_hasCompactSupport hcs one_ne_zero
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hF.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (x₀, 0))
  have hPL : IsPicardLindelof (fun t x => χ (x, t) • f (x, t))
      (⟨0, left_mem_Icc.mpr hS⟩ : Icc (0 : ℝ) S) x₀ ⟨M * S, mul_nonneg hM0 hS⟩ 0 ⟨M, hM0⟩ Λ := by
    refine ⟨fun t _ => LipschitzWith.lipschitzOnWith ?_, fun x _ => ?_, fun t _ x _ => hM (x, t),
      ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun x z => (hΛ.dist_le_mul (x, t) (z, t)).trans ?_
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    · exact (hF.continuous.comp (by fun_prop : Continuous fun t : ℝ => (x, t))).continuousOn
    · change M * max (S - 0) (0 - 0) ≤ M * S - 0
      rw [sub_zero, sub_zero, sub_zero, max_eq_left hS]
  obtain ⟨x, hx0, hx⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨x, hx0, fun t ht => (hx t ht).continuousWithinAt, fun t ht hxt => ?_⟩
  have h1 := hx t ht
  rwa [(hχ1 (x t, t)).mp hxt, one_smul] at h1

/-- **Averaging.** Let `D ⊆ ℝᵐ` be open, let `f : D × ℝ → ℝᵐ` be of class `C¹` and of period `2π`
in `t`, with `|f| ≤ B` and `|∂f/∂x| ≤ L`. Let `Y` solve `Y' = f̄(Y)`, `Y(0) = x₀` on `[0, T]`, and
let `D` contain the closed balls of radius `ρ` about all points `Y(τ)`. Put
`C = 2πB(1 + LT)e^{LT}`. Then for `0 < ε < ρ/C` the solution of `x' = εf(x, t)`, `x(0) = x₀` exists
on `[0, T/ε]`, and `|x(t) - Y(εt)| ≤ Cε`.

In Lean `ℝᵐ` is a space of finite dimension with any norm. The solution is given in the first
statement, and the second statement gives the bound for each solution. -/
@[book "thm:kam-averaging"]
theorem averaging [FiniteDimensional ℝ E] (hDo : IsOpen D) (hf : ContDiffOn ℝ 1 f (D ×ˢ univ))
    (hper : ∀ x ∈ D, ∀ t, f (x, t + 2 * Real.pi) = f (x, t)) (hB : 0 < B) (hL : 0 < L)
    (hfB : ∀ x ∈ D, ∀ t, ‖f (x, t)‖ ≤ B)
    (hfL : ∀ x ∈ D, ∀ t, ‖fderiv ℝ (fun x => f (x, t)) x‖ ≤ L) {T : ℝ} (hT : 0 ≤ T) {x₀ : E}
    {Y : ℝ → E} (hY0 : Y 0 = x₀)
    (hY : ∀ τ ∈ Icc 0 T, HasDerivWithinAt Y (mean f (Y τ)) (Icc 0 T) τ) (hρ : 0 < ρ)
    (hball : ∀ τ ∈ Icc 0 T, closedBall (Y τ) ρ ⊆ D) (hε : 0 < ε)
    (hερ : ε < ρ / averagingConstant B L T) :
    (∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ∈ Icc 0 (T / ε), x t ∈ D ∧
      HasDerivWithinAt x (ε • f (x t, t)) (Icc 0 (T / ε)) t) ∧
    ∀ x : ℝ → E, x 0 = x₀ → (∀ t ∈ Icc 0 (T / ε), x t ∈ D ∧
      HasDerivWithinAt x (ε • f (x t, t)) (Icc 0 (T / ε)) t) →
        ∀ t ∈ Icc 0 (T / ε), ‖x t - Y (ε * t)‖ ≤ averagingConstant B L T * ε := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hA := averageable_of_contDiffOn hDo hf hper hfB hfL hρ.le
  refine ⟨?_, fun x hx0 hx => hA.near_slow hB hL hT hρ hY hball hε hερ
    (fun t ht => (hx t ht).2.continuousWithinAt) (hx0.trans hY0.symm)
    fun t ht _ => hasDerivWithinAt_Ici (hx t (Ico_subset_Icc_self ht)).2 ht⟩
  have hS : 0 ≤ T / ε := div_nonneg hT hε.le
  have hmap : ∀ t ∈ Icc 0 (T / ε), ε * t ∈ Icc 0 T := fun t ht =>
    ⟨mul_nonneg hε.le ht.1, by
      have := (le_div_iff₀ hε).mp ht.2
      linarith⟩
  have hYc : ContinuousOn (fun t => Y (ε * t)) (Icc 0 (T / ε)) :=
    ContinuousOn.comp (fun τ hτ => (hY τ hτ).continuousWithinAt)
      (continuous_const.mul continuous_id).continuousOn hmap
  -- the tube about the slow curve is compact
  have hK : IsCompact ((fun p : E × ℝ => (Y (ε * p.2) + p.1, p.2)) ''
      (closedBall 0 ρ ×ˢ Icc 0 (T / ε))) := by
    refine ((isCompact_closedBall 0 ρ).prod isCompact_Icc).image_of_continuousOn ?_
    exact ((hYc.comp continuousOn_snd mapsTo_snd_prod).add continuousOn_fst).prodMk
      continuousOn_snd
  have hmem : ∀ t ∈ Icc 0 (T / ε), ∀ x ∈ closedBall (Y (ε * t)) ρ,
      (x, t) ∈ (fun p : E × ℝ => (Y (ε * p.2) + p.1, p.2)) ''
        (closedBall 0 ρ ×ˢ Icc 0 (T / ε)) := by
    intro t ht x hx
    refine ⟨(x - Y (ε * t), t), ⟨?_, ht⟩, ?_⟩
    · rwa [mem_closedBall_zero_iff, ← dist_eq_norm]
    · change (Y (ε * t) + (x - Y (ε * t)), t) = (x, t)
      rw [add_sub_cancel]
  have hKU : (fun p : E × ℝ => (Y (ε * p.2) + p.1, p.2)) '' (closedBall 0 ρ ×ˢ Icc 0 (T / ε)) ⊆
      D ×ˢ univ := by
    rintro _ ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
    refine ⟨hball (ε * t) (hmap t ht) ?_, mem_univ _⟩
    change Y (ε * t) + b ∈ closedBall (Y (ε * t)) ρ
    rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left, ← mem_closedBall_zero_iff]
  have hf' : ContDiffOn ℝ 1 (fun z => ε • f z) (D ×ˢ univ) := hf.const_smul ε
  obtain ⟨x, hx0, hxc, hx⟩ := exists_solution_cutoff (hDo.prod isOpen_univ) hf' hK hKU hS x₀
  have hnear := hA.near_slow hB hL hT hρ hY hball hε hερ hxc (hx0.trans hY0.symm)
    fun t ht hxt => hasDerivWithinAt_Ici (hx t (Ico_subset_Icc_self ht)
      (hmem t (Ico_subset_Icc_self ht) _ hxt)) ht
  have hC0 : 0 < averagingConstant B L T := by
    have := Real.pi_pos
    have hLT : 0 ≤ L * T := mul_nonneg hL.le hT
    rw [averagingConstant]
    positivity
  have hin : ∀ t ∈ Icc 0 (T / ε), x t ∈ closedBall (Y (ε * t)) ρ := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm]
    have h1 := (lt_div_iff₀ hC0).mp hερ
    linarith [hnear t ht]
  exact ⟨x, hx0, fun t ht => ⟨hball _ (hmap t ht) (hin t ht), hx t ht (hmem t ht _ (hin t ht))⟩⟩

end Averaging

end

section

open Filter MeasureTheory Set Topology Metric
open scoped ContDiff NNReal

section Kapitza

/-- The right side of the system for the angle `φ` and the changed velocity
`w = φ' + c sin s sin φ` of the pendulum with a shaking pivot, for `k = g/ℓ` and `c = a/ℓ`. -/
noncomputable def kapitzaField (k c : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  (p.1.2 - c * Real.sin p.2 * Real.sin p.1.1,
    k * Real.sin p.1.1 + c * Real.sin p.2 *
      (Real.cos p.1.1 * (p.1.2 - c * Real.sin p.2 * Real.sin p.1.1)))

theorem continuous_kapitzaField (k c : ℝ) : Continuous (kapitzaField k c) := by
  unfold kapitzaField
  fun_prop

/-- The mean of the field is the field of the averaged potential. -/
theorem mean_kapitzaField (k c φ w : ℝ) :
    mean (kapitzaField k c) (φ, w) =
      (w, k * Real.sin φ - c ^ 2 / 2 * (Real.sin φ * Real.cos φ)) := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun s => w * s + c * Real.cos s * Real.sin φ)
      (w - c * Real.sin s * Real.sin φ) s := fun s => by
    refine (((hasDerivAt_id s).const_mul w).add
      (((Real.hasDerivAt_cos s).const_mul c).mul_const (Real.sin φ))).congr_deriv ?_
    ring
  have h2 : ∀ s : ℝ, HasDerivAt (fun s => k * Real.sin φ * s - c * Real.cos φ * w * Real.cos s
      - c ^ 2 * (Real.sin φ * Real.cos φ) * ((s - Real.sin s * Real.cos s) / 2))
      (k * Real.sin φ + c * Real.sin s *
        (Real.cos φ * (w - c * Real.sin s * Real.sin φ))) s := fun s => by
    refine ((((hasDerivAt_id s).const_mul (k * Real.sin φ)).sub
      ((Real.hasDerivAt_cos s).const_mul (c * Real.cos φ * w))).sub
      ((((hasDerivAt_id s).sub ((Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s))).div_const
        2).const_mul (c ^ 2 * (Real.sin φ * Real.cos φ)))).congr_deriv ?_
    linear_combination (c ^ 2 * (Real.sin φ * Real.cos φ) / 2) * Real.sin_sq_add_cos_sq s
  have h3 : ∫ s in (0 : ℝ)..2 * Real.pi, kapitzaField k c ((φ, w), s) =
      (w * (2 * Real.pi) + c * Real.cos (2 * Real.pi) * Real.sin φ,
        k * Real.sin φ * (2 * Real.pi) - c * Real.cos φ * w * Real.cos (2 * Real.pi)
          - c ^ 2 * (Real.sin φ * Real.cos φ) *
            ((2 * Real.pi - Real.sin (2 * Real.pi) * Real.cos (2 * Real.pi)) / 2))
      - (w * 0 + c * Real.cos 0 * Real.sin φ,
        k * Real.sin φ * 0 - c * Real.cos φ * w * Real.cos 0
          - c ^ 2 * (Real.sin φ * Real.cos φ) * ((0 - Real.sin 0 * Real.cos 0) / 2)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => (w * s + c * Real.cos s * Real.sin φ,
        k * Real.sin φ * s - c * Real.cos φ * w * Real.cos s
          - c ^ 2 * (Real.sin φ * Real.cos φ) * ((s - Real.sin s * Real.cos s) / 2)))
      (fun s _ => (h1 s).prodMk (h2 s)) ?_
    exact ((continuous_kapitzaField k c).comp (by fun_prop)).intervalIntegrable _ _
  have hp := Real.pi_ne_zero
  rw [mean, h3, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
  refine Prod.ext ?_ ?_
  · change (2 * Real.pi)⁻¹ * ((w * (2 * Real.pi) + c * 1 * Real.sin φ)
      - (w * 0 + c * 1 * Real.sin φ)) = w
    field_simp
    ring
  · change (2 * Real.pi)⁻¹ * ((k * Real.sin φ * (2 * Real.pi) - c * Real.cos φ * w * 1
      - c ^ 2 * (Real.sin φ * Real.cos φ) * ((2 * Real.pi - 0 * 1) / 2))
      - (k * Real.sin φ * 0 - c * Real.cos φ * w * 1
        - c ^ 2 * (Real.sin φ * Real.cos φ) * ((0 - 0 * 1) / 2))) =
      k * Real.sin φ - c ^ 2 / 2 * (Real.sin φ * Real.cos φ)
    field_simp
    ring

theorem abs_mul_mul_le {c s p b : ℝ} (hc : 0 ≤ c) (hs : |s| ≤ 1) (hp : |p| ≤ b) :
    |c * s * p| ≤ c * b := by
  rw [abs_mul, abs_mul, abs_of_nonneg hc]
  have h1 : c * |s| ≤ c * 1 := mul_le_mul_of_nonneg_left hs hc
  rw [mul_one] at h1
  exact mul_le_mul h1 hp (abs_nonneg _) hc

theorem averageable_kapitza {k c R : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c) (hR : 0 ≤ R) :
    Averageable (kapitzaField k c) {x : ℝ × ℝ | |x.2| < R} (R + c + k + c * (R + c))
      (1 + c + k + c * (R + 2 * c + 1)) 1 := by
  have hu : ∀ φ w s : ℝ, |w| < R → |w - c * Real.sin s * Real.sin φ| ≤ R + c := by
    intro φ w s hw
    have h1 : |w - c * Real.sin s * Real.sin φ| ≤ |w| + |c * Real.sin s * Real.sin φ| :=
      norm_sub_le w (c * Real.sin s * Real.sin φ)
    have h2 := abs_mul_mul_le hc (Real.abs_sin_le_one s) (Real.abs_sin_le_one φ)
    linarith
  refine ⟨(continuous_kapitzaField k c).continuousOn, fun x _ t => ?_, fun x hx t => ?_,
    fun z hz x hx t => ?_⟩
  · simp only [kapitzaField, Real.sin_add_two_pi]
  · obtain ⟨φ, w⟩ := x
    have hw : |w| < R := hx
    have h1 := hu φ w t hw
    refine max_le ?_ ?_
    · change |w - c * Real.sin t * Real.sin φ| ≤ _
      have : 0 ≤ c * (R + c) := by positivity
      linarith
    · change |k * Real.sin φ + c * Real.sin t *
        (Real.cos φ * (w - c * Real.sin t * Real.sin φ))| ≤ _
      have h2 : |k * Real.sin φ| ≤ k := by
        rw [abs_mul, abs_of_nonneg hk]
        have := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) hk
        linarith
      have h3 : |Real.cos φ * (w - c * Real.sin t * Real.sin φ)| ≤ R + c := by
        rw [abs_mul]
        have := mul_le_mul (Real.abs_cos_le_one φ) h1 (abs_nonneg _) zero_le_one
        linarith
      have h4 := abs_mul_mul_le hc (Real.abs_sin_le_one t) h3
      have h5 := abs_add_le (k * Real.sin φ)
        (c * Real.sin t * (Real.cos φ * (w - c * Real.sin t * Real.sin φ)))
      linarith
  · have hxD : |x.2| < R := hz hx
    have h1 : |x.1 - z.1| ≤ ‖x - z‖ := norm_fst_le (x - z)
    have h2 : |x.2 - z.2| ≤ ‖x - z‖ := norm_snd_le (x - z)
    obtain ⟨φ, w⟩ := x
    obtain ⟨φ', w'⟩ := z
    generalize ‖(φ, w) - (φ', w')‖ = d at h1 h2 ⊢
    change |φ - φ'| ≤ d at h1
    change |w - w'| ≤ d at h2
    have hd : 0 ≤ d := (abs_nonneg _).trans h1
    have h3 : |Real.sin φ - Real.sin φ'| ≤ d := (Real.abs_sin_sub_sin_le φ φ').trans h1
    have h4 : |Real.cos φ - Real.cos φ'| ≤ d := (Real.abs_cos_sub_cos_le φ φ').trans h1
    have h5 := hu φ w t hxD
    have h6 : |(w - c * Real.sin t * Real.sin φ) - (w' - c * Real.sin t * Real.sin φ')| ≤
        d + c * d := by
      have e : (w - c * Real.sin t * Real.sin φ) - (w' - c * Real.sin t * Real.sin φ') =
          (w - w') - c * Real.sin t * (Real.sin φ - Real.sin φ') := by ring
      rw [e]
      have e1 : |(w - w') - c * Real.sin t * (Real.sin φ - Real.sin φ')| ≤
          |w - w'| + |c * Real.sin t * (Real.sin φ - Real.sin φ')| := by
        simpa only [Real.norm_eq_abs] using
          norm_sub_le (w - w') (c * Real.sin t * (Real.sin φ - Real.sin φ'))
      have e2 := abs_mul_mul_le hc (Real.abs_sin_le_one t) h3
      linarith
    have hK : 0 ≤ c * (R + 2 * c + 1) * d := by positivity
    have hK1 : 0 ≤ k * d := mul_nonneg hk hd
    have hK2 : 0 ≤ c * d := mul_nonneg hc hd
    refine max_le ?_ ?_
    · change |(w - c * Real.sin t * Real.sin φ) - (w' - c * Real.sin t * Real.sin φ')| ≤ _
      linarith
    · change |(k * Real.sin φ + c * Real.sin t *
        (Real.cos φ * (w - c * Real.sin t * Real.sin φ))) - (k * Real.sin φ' + c * Real.sin t *
        (Real.cos φ' * (w' - c * Real.sin t * Real.sin φ')))| ≤ _
      generalize w - c * Real.sin t * Real.sin φ = u at h5 h6 ⊢
      generalize w' - c * Real.sin t * Real.sin φ' = u' at h6 ⊢
      have e : (k * Real.sin φ + c * Real.sin t * (Real.cos φ * u))
          - (k * Real.sin φ' + c * Real.sin t * (Real.cos φ' * u')) =
          k * (Real.sin φ - Real.sin φ')
            + c * Real.sin t * ((Real.cos φ - Real.cos φ') * u + Real.cos φ' * (u - u')) := by
        ring
      have e1 : |k * (Real.sin φ - Real.sin φ')| ≤ k * d := by
        rw [abs_mul, abs_of_nonneg hk]
        exact mul_le_mul_of_nonneg_left h3 hk
      have e2 : |(Real.cos φ - Real.cos φ') * u| ≤ d * (R + c) := by
        rw [abs_mul]
        exact mul_le_mul h4 h5 (abs_nonneg _) hd
      have e3 : |Real.cos φ' * (u - u')| ≤ 1 * (d + c * d) := by
        rw [abs_mul]
        exact mul_le_mul (Real.abs_cos_le_one φ') h6 (abs_nonneg _) zero_le_one
      have e4 := (abs_add_le ((Real.cos φ - Real.cos φ') * u) (Real.cos φ' * (u - u'))).trans
        (add_le_add e2 e3)
      have e5 := abs_mul_mul_le hc (Real.abs_sin_le_one t) e4
      have e6 := abs_add_le (k * (Real.sin φ - Real.sin φ'))
        (c * Real.sin t * ((Real.cos φ - Real.cos φ') * u + Real.cos φ' * (u - u')))
      rw [e]
      linarith

/-- The averaged potential `V(ψ) = (g/ℓ) cos ψ + (a²/(4ℓ²)) sin² ψ` of the pendulum with a shaking
pivot. -/
noncomputable def kapitzaPotential (g l a ψ : ℝ) : ℝ :=
  g / l * Real.cos ψ + a ^ 2 / (4 * l ^ 2) * Real.sin ψ ^ 2

theorem hasDerivAt_kapitzaPotential (g l a ψ : ℝ) :
    HasDerivAt (kapitzaPotential g l a)
      (-(g / l * Real.sin ψ - (a / l) ^ 2 / 2 * (Real.sin ψ * Real.cos ψ))) ψ := by
  refine (((Real.hasDerivAt_cos ψ).const_mul (g / l)).add
    (((Real.hasDerivAt_sin ψ).pow 2).const_mul (a ^ 2 / (4 * l ^ 2)))).congr_deriv ?_
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  · field_simp
    ring

/-- Claim 1 of the proposition on Kapitza's pendulum. -/
theorem kapitza_near {g l a T : ℝ} (hg : 0 < g) (hl : 0 < l) (ha : 0 < a) (hT : 0 < T)
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (ψ' t) (Icc 0 T) t)
    (hψ' : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt ψ' (-deriv (kapitzaPotential g l a) (ψ t)) (Icc 0 T) t) :
    ∃ C Ω₀ : ℝ, 0 < Ω₀ ∧ ∀ Ω d : ℝ, Ω₀ ≤ Ω → d * Ω = a → ∀ φ φ' : ℝ → ℝ,
      (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt φ'
        ((g - d * Ω ^ 2 * Real.cos (Ω * t)) / l * Real.sin (φ t)) (Icc 0 T) t) →
      φ 0 = ψ 0 → φ' 0 = ψ' 0 → ∀ t ∈ Icc 0 T, |φ t - ψ t| ≤ C / Ω := by
  have hk : 0 < g / l := div_pos hg hl
  have hc : 0 < a / l := div_pos ha hl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun t ht => (hψ' t ht).continuousWithinAt : ContinuousOn ψ' (Icc 0 T))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr hT.le))
  have hR : 0 < M + 2 := by linarith
  have hA := averageable_kapitza hk.le hc.le hR.le
  have hB : 0 < (M + 2) + a / l + g / l + a / l * ((M + 2) + a / l) := by positivity
  have hL : 0 < 1 + a / l + g / l + a / l * ((M + 2) + 2 * (a / l) + 1) := by positivity
  generalize (M + 2) + a / l + g / l + a / l * ((M + 2) + a / l) = B at hA hB
  generalize 1 + a / l + g / l + a / l * ((M + 2) + 2 * (a / l) + 1) = L at hA hL
  have hC0 : 0 < averagingConstant B L T := by
    have := Real.pi_pos
    have hLT : 0 ≤ L * T := mul_nonneg hL.le hT.le
    rw [averagingConstant]
    positivity
  refine ⟨averagingConstant B L T, averagingConstant B L T + 1, by linarith,
    fun Ω d hΩ hd φ φ' hφ hφ' h0 h0' t ht => ?_⟩
  have hΩ0 : 0 < Ω := by linarith
  have hε : 0 < Ω⁻¹ := inv_pos.mpr hΩ0
  have hερ : Ω⁻¹ < 1 / averagingConstant B L T := by
    rw [one_div]
    exact (inv_lt_inv₀ hΩ0 hC0).mpr (by linarith)
  have hS : T / Ω⁻¹ = T * Ω := by rw [div_inv_eq_mul]
  have hmap : ∀ s ∈ Icc 0 (T / Ω⁻¹), Ω⁻¹ * s ∈ Icc 0 T := fun s hs =>
    ⟨mul_nonneg hε.le hs.1, by
      have := (le_div_iff₀ hε).mp hs.2
      linarith⟩
  have hY : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun τ => (ψ τ, ψ' τ))
      (mean (kapitzaField (g / l) (a / l)) (ψ τ, ψ' τ)) (Icc 0 T) τ := by
    intro τ hτ
    have h1 := hψ' τ hτ
    rw [(hasDerivAt_kapitzaPotential g l a (ψ τ)).deriv, neg_neg] at h1
    rw [mean_kapitzaField]
    exact (hψ τ hτ).prodMk h1
  have hball : ∀ τ ∈ Icc 0 T, closedBall (ψ τ, ψ' τ) 1 ⊆ {x : ℝ × ℝ | |x.2| < M + 2} := by
    intro τ hτ x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    have h1 : |x.2 - ψ' τ| ≤ 1 := (norm_snd_le (x - (ψ τ, ψ' τ))).trans hx
    have h2 : |ψ' τ| ≤ M := hM τ hτ
    have h3 := abs_add_le (x.2 - ψ' τ) (ψ' τ)
    rw [sub_add_cancel] at h3
    change |x.2| < M + 2
    linarith
  have hx : ∀ s ∈ Icc 0 (T / Ω⁻¹), HasDerivWithinAt
      (fun s => (φ (Ω⁻¹ * s), φ' (Ω⁻¹ * s) + a / l * Real.sin s * Real.sin (φ (Ω⁻¹ * s))))
      (Ω⁻¹ • kapitzaField (g / l) (a / l)
        ((φ (Ω⁻¹ * s), φ' (Ω⁻¹ * s) + a / l * Real.sin s * Real.sin (φ (Ω⁻¹ * s))), s))
      (Icc 0 (T / Ω⁻¹)) s := by
    intro s hs
    have h4 : HasDerivWithinAt (fun s : ℝ => Ω⁻¹ * s) Ω⁻¹ (Icc 0 (T / Ω⁻¹)) s := by
      have h5 := ((hasDerivAt_id s).const_mul Ω⁻¹).hasDerivWithinAt (s := Icc 0 (T / Ω⁻¹))
      rwa [mul_one] at h5
    have h5 : HasDerivWithinAt (fun s => φ (Ω⁻¹ * s)) (Ω⁻¹ * φ' (Ω⁻¹ * s))
        (Icc 0 (T / Ω⁻¹)) s :=
      HasDerivWithinAt.scomp s (hφ (Ω⁻¹ * s) (hmap s hs)) h4 hmap
    have h6 : HasDerivWithinAt (fun s => φ' (Ω⁻¹ * s))
        (Ω⁻¹ * ((g - d * Ω ^ 2 * Real.cos (Ω * (Ω⁻¹ * s))) / l * Real.sin (φ (Ω⁻¹ * s))))
        (Icc 0 (T / Ω⁻¹)) s :=
      HasDerivWithinAt.scomp s (hφ' (Ω⁻¹ * s) (hmap s hs)) h4 hmap
    rw [mul_inv_cancel_left₀ hΩ0.ne'] at h6
    have h7 := h6.add ((((Real.hasDerivAt_sin s).const_mul (a / l)).hasDerivWithinAt
      (s := Icc 0 (T / Ω⁻¹))).mul h5.sin)
    refine (h5.prodMk h7).congr_deriv ?_
    refine Prod.ext ?_ ?_
    · change Ω⁻¹ * φ' (Ω⁻¹ * s) = Ω⁻¹ * (φ' (Ω⁻¹ * s)
        + a / l * Real.sin s * Real.sin (φ (Ω⁻¹ * s))
        - a / l * Real.sin s * Real.sin (φ (Ω⁻¹ * s)))
      rw [add_sub_cancel_right]
    · change Ω⁻¹ * ((g - d * Ω ^ 2 * Real.cos s) / l * Real.sin (φ (Ω⁻¹ * s)))
          + (a / l * Real.cos s * Real.sin (φ (Ω⁻¹ * s)) + a / l * Real.sin s *
            (Real.cos (φ (Ω⁻¹ * s)) * (Ω⁻¹ * φ' (Ω⁻¹ * s)))) =
        Ω⁻¹ * (g / l * Real.sin (φ (Ω⁻¹ * s)) + a / l * Real.sin s * (Real.cos (φ (Ω⁻¹ * s)) *
          (φ' (Ω⁻¹ * s) + a / l * Real.sin s * Real.sin (φ (Ω⁻¹ * s))
            - a / l * Real.sin s * Real.sin (φ (Ω⁻¹ * s)))))
      rw [add_sub_cancel_right, ← hd]
      generalize Real.sin (φ (Ω⁻¹ * s)) = u
      generalize Real.cos (φ (Ω⁻¹ * s)) = v
      generalize φ' (Ω⁻¹ * s) = w
      field_simp
      ring
  have hx0 : (φ (Ω⁻¹ * 0), φ' (Ω⁻¹ * 0) + a / l * Real.sin 0 * Real.sin (φ (Ω⁻¹ * 0))) =
      (ψ 0, ψ' 0) := by
    rw [mul_zero, Real.sin_zero, mul_zero, zero_mul, add_zero, h0, h0']
  have hts : Ω * t ∈ Icc 0 (T / Ω⁻¹) := by
    rw [hS]
    refine ⟨mul_nonneg hΩ0.le ht.1, ?_⟩
    have := mul_le_mul_of_nonneg_left ht.2 hΩ0.le
    linarith
  have h1 := hA.near_slow hB hL hT.le one_pos hY hball hε hερ
    (fun s hs => (hx s hs).continuousWithinAt) hx0
    (fun s hs _ => hasDerivWithinAt_Ici (hx s (Ico_subset_Icc_self hs)) hs) (Ω * t) hts
  have h2 := (norm_fst_le _).trans h1
  change |φ (Ω⁻¹ * (Ω * t)) - ψ (Ω⁻¹ * (Ω * t))| ≤ _ at h2
  rwa [inv_mul_cancel_left₀ hΩ0.ne', ← div_eq_mul_inv] at h2

theorem kapitzaPotential_sub (g l a ψ : ℝ) :
    kapitzaPotential g l a ψ - kapitzaPotential g l a 0 =
      (1 - Real.cos ψ) * (a ^ 2 / (4 * l ^ 2) * (1 + Real.cos ψ) - g / l) := by
  rw [kapitzaPotential, kapitzaPotential, Real.cos_zero, Real.sin_zero, Real.sin_sq]
  ring

theorem eventually_cos_lt_one : ∀ᶠ ψ in 𝓝[≠] (0 : ℝ), Real.cos ψ < 1 := by
  have h1 : Ioo (-(2 * Real.pi)) (2 * Real.pi) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with ψ h2 h3
  refine lt_of_le_of_ne (Real.cos_le_one ψ) fun h4 => h3 ?_
  exact (Real.cos_eq_one_iff_of_lt_of_lt h2.1 h2.2).mp h4

/-- **Proposition (the averaged potential).** Fix `g, ℓ, a > 0`, `T > 0`, and let `ψ` solve
`ψ'' = -V'(ψ)` for `V(ψ) = (g/ℓ) cos ψ + (a²/(4ℓ²)) sin² ψ`. Let `φ` be the angle of the pendulum
whose pivot shakes with the amplitude `d` and the frequency `Ω`, where `dΩ = a`, with
`φ(0) = ψ(0)` and `φ'(0) = ψ'(0)`.

1. There are `C` and `Ω₀` such that `|φ(t) - ψ(t)| ≤ C/Ω` for `0 ≤ t ≤ T` and `Ω ≥ Ω₀`.
2. If `d²Ω² > 2gℓ`, then `V` has a strict local minimum at `0`, and the nearest maxima are at
   `cos ψ = 2gℓ/(d²Ω²)`.
3. If `d²Ω² ≤ 2gℓ`, then `V` has a strict local maximum at `0`.

In Lean claims 2 and 3 use `a` for `dΩ`. In claim 2 each `ψ` with this cosine is even a maximum of
`V` on all of `ℝ`, and `V` has no local maximum between `0` and the first of them. -/
@[book "prop:kam-kapitza"]
theorem kapitza_averaged {g l a T : ℝ} (hg : 0 < g) (hl : 0 < l) (ha : 0 < a) (hT : 0 < T)
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (ψ' t) (Icc 0 T) t)
    (hψ' : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt ψ' (-deriv (kapitzaPotential g l a) (ψ t)) (Icc 0 T) t) :
    (∃ C Ω₀ : ℝ, 0 < Ω₀ ∧ ∀ Ω d : ℝ, Ω₀ ≤ Ω → d * Ω = a → ∀ φ φ' : ℝ → ℝ,
      (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt φ'
        ((g - d * Ω ^ 2 * Real.cos (Ω * t)) / l * Real.sin (φ t)) (Icc 0 T) t) →
      φ 0 = ψ 0 → φ' 0 = ψ' 0 → ∀ t ∈ Icc 0 T, |φ t - ψ t| ≤ C / Ω) ∧
    (2 * g * l < a ^ 2 →
      (∀ᶠ x in 𝓝[≠] (0 : ℝ), kapitzaPotential g l a 0 < kapitzaPotential g l a x) ∧
      (∀ x, Real.cos x = 2 * g * l / a ^ 2 →
        ∀ y, kapitzaPotential g l a y ≤ kapitzaPotential g l a x) ∧
      ∀ x, x ≠ 0 → |x| < Real.arccos (2 * g * l / a ^ 2) →
        ¬IsLocalMax (kapitzaPotential g l a) x) ∧
    (a ^ 2 ≤ 2 * g * l →
      ∀ᶠ x in 𝓝[≠] (0 : ℝ), kapitzaPotential g l a x < kapitzaPotential g l a 0) := by
  have hb : 0 < a ^ 2 / (4 * l ^ 2) := by positivity
  have hgl : g / l = a ^ 2 / (4 * l ^ 2) * (2 * (2 * g * l / a ^ 2)) := by
    field_simp
    ring
  refine ⟨kapitza_near hg hl ha hT hψ hψ', fun h => ⟨?_, fun x hx y => ?_, fun x hx0 hx hmax => ?_⟩,
    fun h => ?_⟩
  · have hu : 2 * g * l / a ^ 2 < 1 := (div_lt_one (by positivity)).mpr h
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), 2 * (2 * g * l / a ^ 2) - 1 < Real.cos x := by
      refine Real.continuous_cos.continuousAt.eventually_const_lt ?_
      rw [Real.cos_zero]
      linarith
    filter_upwards [eventually_cos_lt_one, mem_nhdsWithin_of_mem_nhds h1] with x h2 h3
    have h4 := kapitzaPotential_sub g l a x
    have h5 : 0 < (1 - Real.cos x) *
        (a ^ 2 / (4 * l ^ 2) * (1 + Real.cos x) - g / l) := by
      refine mul_pos (by linarith) ?_
      rw [hgl, ← mul_sub]
      refine mul_pos hb ?_
      change 2 * (2 * g * l / a ^ 2) - 1 < Real.cos x at h3
      linarith
    linarith
  · have h1 : kapitzaPotential g l a x - kapitzaPotential g l a y =
        a ^ 2 / (4 * l ^ 2) * (Real.cos y - Real.cos x) ^ 2 := by
      rw [kapitzaPotential, kapitzaPotential, Real.sin_sq, Real.sin_sq, hgl, ← hx]
      ring
    have h2 := mul_nonneg hb.le (sq_nonneg (Real.cos y - Real.cos x))
    linarith
  · have h1 := hmax.hasDerivAt_eq_zero (hasDerivAt_kapitzaPotential g l a x)
    have hu0 : 0 ≤ 2 * g * l / a ^ 2 := by positivity
    have hu : 2 * g * l / a ^ 2 < 1 := (div_lt_one (by positivity)).mpr h
    have h2 : Real.arccos (2 * g * l / a ^ 2) ≤ Real.pi := Real.arccos_le_pi _
    have h3 : 2 * g * l / a ^ 2 < Real.cos x := by
      have h4 := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg x) h2 hx
      rwa [Real.cos_abs, Real.cos_arccos (by linarith) hu.le] at h4
    have h4 : Real.sin x ≠ 0 := by
      intro h5
      have h6 := abs_lt.mp (hx.trans_le h2)
      exact hx0 ((Real.sin_eq_zero_iff_of_lt_of_lt h6.1 h6.2).mp h5)
    have h5 : a ^ 2 / (4 * l ^ 2) * (2 * (Real.sin x * (Real.cos x - 2 * g * l / a ^ 2))) = 0 := by
      refine Eq.trans ?_ h1
      rw [hgl, div_pow]
      field_simp
      ring
    have h6 : Real.cos x - 2 * g * l / a ^ 2 ≠ 0 := (sub_pos.mpr h3).ne'
    exact mul_ne_zero hb.ne' (mul_ne_zero two_ne_zero (mul_ne_zero h4 h6)) h5
  · have hu : 1 ≤ 2 * g * l / a ^ 2 := (one_le_div (by positivity)).mpr h
    filter_upwards [eventually_cos_lt_one] with x h2
    have h4 := kapitzaPotential_sub g l a x
    have h5 : (1 - Real.cos x) *
        (a ^ 2 / (4 * l ^ 2) * (1 + Real.cos x) - g / l) < 0 := by
      refine mul_neg_of_pos_of_neg (by linarith) ?_
      rw [hgl, ← mul_sub]
      exact mul_neg_of_pos_of_neg hb (by linarith)
    linarith

end Kapitza

end

section

open Filter MeasureTheory Set Topology Metric
open scoped NNReal

section SmallDivisors

variable {n : ℕ}

/-- **Definition (Diophantine condition).** A vector `ν ∈ ℝⁿ` satisfies the Diophantine condition
with the constants `γ > 0` and `τ > 0` if `|⟨z, ν⟩| ≥ γ/|z|^τ` for all `z ∈ ℤⁿ` with `z ≠ 0`, where
`|z| = max |z_j|`. In Lean `|z|` is the norm of `z`, and the signs of `γ` and `τ` are hypotheses of
the statements that use the condition. -/
@[book "def:kam-diophantine"]
def IsDiophantine (ν : Fin n → ℝ) (γ τ : ℝ) : Prop :=
  ∀ z : Fin n → ℤ, z ≠ 0 → γ / ‖z‖ ^ τ ≤ |∑ j, (z j : ℝ) * ν j|

theorem box_term {w N v : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ N) :
    0 ≤ w * v - N * min v 0 ∧ w * v - N * min v 0 ≤ N * |v| := by
  rcases le_total 0 v with h | h
  · rw [min_eq_right h, abs_of_nonneg h, mul_zero, sub_zero]
    exact ⟨mul_nonneg h0 h, mul_le_mul_of_nonneg_right h1 h⟩
  · rw [min_eq_left h, abs_of_nonpos h]
    have h2 := mul_le_mul_of_nonpos_right h1 h
    have h3 := mul_nonpos_of_nonneg_of_nonpos h0 h
    constructor <;> linarith

/-- Two numbers in the same one of `m` boxes of length `1` that fill `[0, m]`. -/
theorem abs_sub_le_one_of_floor {m : ℕ} (hm : 1 ≤ m) {y y' : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ m)
    (h0' : 0 ≤ y') (h1' : y' ≤ m) (h : min ⌊y⌋₊ (m - 1) = min ⌊y'⌋₊ (m - 1)) : |y - y'| ≤ 1 := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ m → ((min ⌊y⌋₊ (m - 1) : ℕ) : ℝ) ≤ y ∧
      y ≤ ((min ⌊y⌋₊ (m - 1) : ℕ) : ℝ) + 1 := by
    intro y h0 h1
    refine ⟨(Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le h0), ?_⟩
    rcases le_total ⌊y⌋₊ (m - 1) with h2 | h2
    · rw [min_eq_left h2]
      exact (Nat.lt_floor_add_one y).le
    · rw [min_eq_right h2]
      have h3 : ((m - 1 : ℕ) : ℝ) + 1 = m := by exact_mod_cast Nat.sub_add_cancel hm
      rwa [h3]
  have h2 := key y h0 h1
  have h3 := key y' h0' h1'
  rw [← h] at h3
  rw [abs_sub_le_iff]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- Claim 1 of Dirichlet's proposition. -/
theorem exists_small_divisor (hn : 1 ≤ n) (ν : Fin n → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ ‖z‖ ≤ N ∧
      |∑ j, (z j : ℝ) * ν j| ≤ (∑ j, |ν j|) / (N : ℝ) ^ (n - 1) := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  obtain ⟨m, hm⟩ : ∃ m, (N + 1) ^ n = m + 1 :=
    ⟨(N + 1) ^ n - 1, (Nat.sub_add_cancel (Nat.one_le_pow n (N + 1) N.succ_pos)).symm⟩
  have hmN : N ^ n ≤ m := by
    have h1 := Nat.pow_lt_pow_left (Nat.lt_succ_self N) hn0
    rw [Nat.succ_eq_add_one, hm] at h1
    exact Nat.lt_succ_iff.mp h1
  have hm1 : 1 ≤ m := (Nat.one_le_pow n N hN).trans hmN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hA : 0 ≤ ∑ j, |ν j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  let x : (Fin n → Fin (N + 1)) → ℝ := fun w =>
    ∑ j, (((w j : ℕ) : ℝ) * ν j - N * min (ν j) 0)
  have hw : ∀ (w : Fin n → Fin (N + 1)) j, ((w j : ℕ) : ℝ) ≤ N := fun w j => by
    exact_mod_cast Nat.lt_succ_iff.mp (w j).2
  have hx0 : ∀ w, 0 ≤ x w := fun w =>
    Finset.sum_nonneg fun j _ => (box_term (Nat.cast_nonneg _) (hw w j)).1
  have hx1 : ∀ w, x w ≤ N * ∑ j, |ν j| := fun w => by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (box_term (Nat.cast_nonneg _) (hw w j)).2
  obtain ⟨w, w', hne, hd⟩ : ∃ w w', w ≠ w' ∧ |x w - x w'| ≤ N * (∑ j, |ν j|) / m := by
    rcases hA.eq_or_lt with h | h
    · have h1 : ∀ w, x w = 0 := fun w => le_antisymm (by
        have := hx1 w
        rwa [← h, mul_zero] at this) (hx0 w)
      refine ⟨fun _ => 0, fun _ => Fin.last N, fun h2 => ?_, ?_⟩
      · have h3 := congrArg Fin.val (congrFun h2 ⟨0, hn⟩)
        change 0 = N at h3
        omega
      · rw [h1, h1, sub_self, abs_zero]
        positivity
    · have hNA : 0 < N * ∑ j, |ν j| := mul_pos hN0 h
      let y : (Fin n → Fin (N + 1)) → ℝ := fun w => x w * m / (N * ∑ j, |ν j|)
      have hy0 : ∀ w, 0 ≤ y w := fun w => div_nonneg (mul_nonneg (hx0 w) hm0.le) hNA.le
      have hy1 : ∀ w, y w ≤ m := fun w => by
        refine (div_le_iff₀ hNA).mpr ?_
        have := mul_le_mul_of_nonneg_right (hx1 w) hm0.le
        linarith
      have hcard : (Finset.range m).card <
          (Finset.univ : Finset (Fin n → Fin (N + 1))).card := by
        rw [Finset.card_range, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, hm]
        exact Nat.lt_succ_self m
      obtain ⟨w, _, w', _, hne, hww⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
        (f := fun w => min ⌊y w⌋₊ (m - 1)) fun w _ => by
          rw [Finset.mem_coe, Finset.mem_range]
          exact lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm1 one_pos)
      refine ⟨w, w', hne, ?_⟩
      have h1 := abs_sub_le_one_of_floor hm1 (hy0 w) (hy1 w) (hy0 w') (hy1 w') hww
      have h2 : x w - x w' = (y w - y w') * (N * (∑ j, |ν j|) / m) := by
        change x w - x w' = (x w * m / (N * ∑ j, |ν j|) - x w' * m / (N * ∑ j, |ν j|)) *
          (N * (∑ j, |ν j|) / m)
        have h3 := h.ne'
        field_simp
      rw [h2, abs_mul, abs_of_pos (div_pos hNA hm0)]
      exact mul_le_of_le_one_left (div_pos hNA hm0).le h1
  refine ⟨fun j => ((w j : ℕ) : ℤ) - ((w' j : ℕ) : ℤ), fun h => hne ?_, ?_, ?_⟩
  · funext j
    have h1 : ((w j : ℕ) : ℤ) - ((w' j : ℕ) : ℤ) = 0 := congrFun h j
    exact Fin.ext (by omega)
  · refine (pi_norm_le_iff_of_nonneg hN0.le).mpr fun j => ?_
    rw [Int.norm_eq_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_sub_le_iff]
    have h1 := hw w j
    have h2 := hw w' j
    have h3 : (0 : ℝ) ≤ ((w j : ℕ) : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ ((w' j : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  · have h1 : ∑ j, ((((w j : ℕ) : ℤ) - ((w' j : ℕ) : ℤ) : ℤ) : ℝ) * ν j = x w - x w' := by
      change _ = ∑ j, (((w j : ℕ) : ℝ) * ν j - N * min (ν j) 0)
        - ∑ j, (((w' j : ℕ) : ℝ) * ν j - N * min (ν j) 0)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [h1]
    refine hd.trans ((div_le_div_iff₀ hm0 (pow_pos hN0 _)).mpr ?_)
    have h2 : (N : ℝ) * (N : ℝ) ^ (n - 1) = (N : ℝ) ^ n := mul_pow_sub_one hn0 _
    have h3 : (N : ℝ) ^ n ≤ m := by exact_mod_cast hmN
    have h4 := mul_le_mul_of_nonneg_left h3 hA
    calc (N : ℝ) * (∑ j, |ν j|) * (N : ℝ) ^ (n - 1)
        = (∑ j, |ν j|) * ((N : ℝ) * (N : ℝ) ^ (n - 1)) := by ring
      _ ≤ (∑ j, |ν j|) * m := by rwa [h2]

/-- **Proposition (Dirichlet: small divisors always exist).** Let `n ≥ 2`, `ν ∈ ℝⁿ` and
`|ν|₁ = |ν₁| + ⋯ + |νₙ|`. For each integer `N ≥ 1` there is a `z ∈ ℤⁿ` with `0 < |z| ≤ N` and
`|⟨z, ν⟩| ≤ |ν|₁/N^{n-1}`. So no vector satisfies the Diophantine condition with `τ < n - 1`. In
Lean `n ≥ 1` is enough, since the claims are clear for `n = 1`. -/
@[book "prop:kam-dirichlet"]
theorem dirichlet_small_divisors (hn : 1 ≤ n) (ν : Fin n → ℝ) :
    (∀ N : ℕ, 1 ≤ N → ∃ z : Fin n → ℤ, 0 < ‖z‖ ∧ ‖z‖ ≤ N ∧
      |∑ j, (z j : ℝ) * ν j| ≤ (∑ j, |ν j|) / (N : ℝ) ^ (n - 1)) ∧
    ∀ γ τ : ℝ, 0 < γ → 0 < τ → τ < n - 1 → ¬IsDiophantine ν γ τ := by
  refine ⟨fun N hN => ?_, fun γ τ hγ hτ hτn h => ?_⟩
  · obtain ⟨z, h1, h2⟩ := exists_small_divisor hn ν hN
    exact ⟨z, norm_pos_iff.mpr h1, h2⟩
  · have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ ((n : ℝ) - 1 - τ)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    obtain ⟨N, h2, hN⟩ := ((h1.eventually_gt_atTop ((∑ j, |ν j|) / γ)).and
      (eventually_ge_atTop 1)).exists
    obtain ⟨z, hz, hzN, h3⟩ := exists_small_divisor hn ν hN
    have h4 := (h z hz).trans h3
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hQ : 0 < (N : ℝ) ^ τ := Real.rpow_pos_of_pos hN0 _
    have hP : 0 < (N : ℝ) ^ (n - 1) := pow_pos hN0 _
    have h5 : γ / (N : ℝ) ^ τ ≤ γ / ‖z‖ ^ τ :=
      div_le_div_of_nonneg_left hγ.le (Real.rpow_pos_of_pos hz0 _)
        (Real.rpow_le_rpow hz0.le hzN hτ.le)
    have h6 : (N : ℝ) ^ ((n : ℝ) - 1 - τ) = (N : ℝ) ^ (n - 1) / (N : ℝ) ^ τ := by
      have h7 : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn, Nat.cast_one]
      rw [Real.rpow_sub hN0, h7, Real.rpow_natCast]
    rw [h6] at h2
    have h7 := (div_lt_div_iff₀ hγ hQ).mp h2
    have h8 := (div_le_div_iff₀ hQ hP).mp (h5.trans h4)
    linarith

theorem norm_intCast (z : Fin n → ℤ) : ‖fun i => (z i : ℝ)‖ = ‖z‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
  · rw [Int.norm_cast_real]
    exact norm_le_pi_norm z i
  · rw [← Int.norm_cast_real]
    exact norm_le_pi_norm (fun i => (z i : ℝ)) i

/-- The sum of `|z|^r` over all `z ∈ ℤⁿ` converges for `r < -n`. -/
theorem summable_norm_int_rpow {r : ℝ} (hr : r < -n) :
    Summable fun z : Fin n → ℤ => ‖z‖ ^ r := by
  have hmem : ∀ z : Fin n → ℤ, (fun i => (z i : ℝ)) ∈
      Submodule.span ℤ (range (Pi.basisFun ℝ (Fin n))) := fun z =>
    (Module.Basis.mem_span_iff_repr_mem ℤ (Pi.basisFun ℝ (Fin n)) _).mpr fun i => ⟨z i, by simp⟩
  have hfin : Module.finrank ℤ (Submodule.span ℤ (range (Pi.basisFun ℝ (Fin n)))) = n := by
    rw [ZLattice.rank ℝ, Module.finrank_fin_fun]
  have h1 := ZLattice.summable_norm_rpow (Submodule.span ℤ (range (Pi.basisFun ℝ (Fin n)))) r
    (by rwa [hfin])
  have hinj : Function.Injective fun z : Fin n → ℤ =>
      (⟨fun i => (z i : ℝ), hmem z⟩ : Submodule.span ℤ (range (Pi.basisFun ℝ (Fin n)))) := by
    intro z z' h
    funext i
    have h2 := congrFun (congrArg Subtype.val h) i
    exact Int.cast_injective h2
  refine (h1.comp_injective hinj).congr fun z => ?_
  change ‖fun i => (z i : ℝ)‖ ^ r = ‖z‖ ^ r
  rw [norm_intCast]

/-- The volume of a slab about the hyperplane `⟨z, ν⟩ = 0` in a cube. -/
theorem volume_slab_le {z : Fin n → ℤ} (hz : z ≠ 0) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) :
    volume {ν : Fin n → ℝ | ‖ν‖ ≤ R ∧ |∑ j, (z j : ℝ) * ν j| ≤ δ} ≤
      ENNReal.ofReal (2 * δ * (2 * R) ^ (n - 1) / ‖z‖) := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hz
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖z j‖
  have hj' : |(z j : ℝ)| = ‖z‖ := by
    rw [← Int.norm_eq_abs]
    exact le_antisymm (norm_le_pi_norm z j) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hj)
  let A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    Matrix.toLin' ((1 : Matrix (Fin n) (Fin n) ℝ).updateRow j fun i => (z i : ℝ))
  have hdet : LinearMap.det A = z j := by
    have hA : A = Matrix.toLin'
        ((1 : Matrix (Fin n) (Fin n) ℝ).updateRow j fun i => (z i : ℝ)) := rfl
    rw [hA, LinearMap.det_toLin', ← Matrix.cramer_transpose_apply, Matrix.transpose_one,
      Matrix.cramer_one]
    rfl
  have hAv : ∀ ν, A ν = Function.update ν j (∑ i, (z i : ℝ) * ν i) := by
    intro ν
    change Matrix.toLin' _ ν = _
    rw [Matrix.toLin'_apply, Matrix.updateRow_mulVec, Matrix.one_mulVec]
    rfl
  let b : Fin n → ℝ := Function.update (fun _ => R) j δ
  have hsub : A '' {ν : Fin n → ℝ | ‖ν‖ ≤ R ∧ |∑ j, (z j : ℝ) * ν j| ≤ δ} ⊆
      univ.pi fun i => Icc (-b i) (b i) := by
    rintro _ ⟨ν, ⟨h1, h2⟩, rfl⟩ i _
    rw [hAv]
    rcases eq_or_ne i j with rfl | hij
    · change Function.update ν i _ i ∈ Icc (-Function.update (fun _ => R) i δ i)
        (Function.update (fun _ => R) i δ i)
      rw [Function.update_self, Function.update_self]
      exact abs_le.mp h2
    · change Function.update ν j _ i ∈ Icc (-Function.update (fun _ => R) j δ i)
        (Function.update (fun _ => R) j δ i)
      rw [Function.update_of_ne hij, Function.update_of_ne hij]
      exact abs_le.mp ((norm_le_pi_norm ν i).trans h1)
  have hb : ∀ i, 0 ≤ b i - -b i := by
    intro i
    have h1 : 0 ≤ b i := by
      change 0 ≤ Function.update (fun _ => R) j δ i
      rcases eq_or_ne i j with rfl | hij
      · rwa [Function.update_self]
      · rwa [Function.update_of_ne hij]
    linarith
  have hprod : ∏ i, (b i - -b i) = 2 * δ * (2 * R) ^ (n - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have h1 : b j - -b j = 2 * δ := by
      change Function.update (fun _ => R) j δ j - -Function.update (fun _ => R) j δ j = _
      rw [Function.update_self]
      ring
    have h2 : ∀ i ∈ Finset.univ.erase j, b i - -b i = 2 * R := by
      intro i hi
      change Function.update (fun _ => R) j δ i - -Function.update (fun _ => R) j δ i = _
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      ring
    rw [h1, Finset.prod_congr rfl h2, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hvol := measure_mono (μ := volume) hsub
  rw [Measure.addHaar_image_linearMap, hdet, hj', volume_pi_pi] at hvol
  simp only [Real.volume_Icc] at hvol
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => hb i, hprod] at hvol
  rw [ENNReal.ofReal_div_of_pos hz0, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hz0).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hvol

/-- **Proposition (most vectors are Diophantine).** Let `τ > n - 1`. The set of all `ν ∈ ℝⁿ` that
satisfy the Diophantine condition for no `γ > 0` has measure zero. -/
@[book "prop:kam-diophantine-measure"]
theorem volume_not_diophantine {τ : ℝ} (hτ : (n : ℝ) - 1 < τ) :
    volume {ν : Fin n → ℝ | ∀ γ > 0, ¬IsDiophantine ν γ τ} = 0 := by
  have hcover : {ν : Fin n → ℝ | ∀ γ > 0, ¬IsDiophantine ν γ τ} ⊆
      ⋃ R : ℕ, {ν : Fin n → ℝ | ‖ν‖ ≤ R ∧ ∀ γ > 0, ¬IsDiophantine ν γ τ} := by
    intro ν hν
    obtain ⟨R, hR⟩ := exists_nat_ge ‖ν‖
    exact mem_iUnion.mpr ⟨R, hR, hν⟩
  refine measure_mono_null hcover (measure_iUnion_null fun R => ?_)
  let a : (Fin n → ℤ) → ℝ := fun z => 2 * (2 * (R : ℝ)) ^ (n - 1) * ‖z‖ ^ (-(τ + 1))
  have ha0 : ∀ z, 0 ≤ a z := fun z =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
  have ha : Summable a := (summable_norm_int_rpow (by linarith)).mul_left _
  have hK : 0 ≤ ∑' z, a z := tsum_nonneg ha0
  have key : ∀ γ > 0, volume {ν : Fin n → ℝ | ‖ν‖ ≤ R ∧ ∀ γ > 0, ¬IsDiophantine ν γ τ} ≤
      ENNReal.ofReal (γ * ∑' z, a z) := by
    intro γ hγ
    have hsub : {ν : Fin n → ℝ | ‖ν‖ ≤ R ∧ ∀ γ > 0, ¬IsDiophantine ν γ τ} ⊆
        ⋃ z : Fin n → ℤ, {ν : Fin n → ℝ | z ≠ 0 ∧ ‖ν‖ ≤ R ∧
          |∑ j, (z j : ℝ) * ν j| ≤ γ / ‖z‖ ^ τ} := by
      rintro ν ⟨h1, h2⟩
      have h3 := h2 γ hγ
      rw [IsDiophantine] at h3
      push Not at h3
      obtain ⟨z, hz, h4⟩ := h3
      exact mem_iUnion.mpr ⟨z, hz, h1, h4.le⟩
    have hz : ∀ z : Fin n → ℤ, volume {ν : Fin n → ℝ | z ≠ 0 ∧ ‖ν‖ ≤ R ∧
        |∑ j, (z j : ℝ) * ν j| ≤ γ / ‖z‖ ^ τ} ≤ ENNReal.ofReal (γ * a z) := by
      intro z
      rcases eq_or_ne z 0 with rfl | hz
      · have h1 : {ν : Fin n → ℝ | (0 : Fin n → ℤ) ≠ 0 ∧ ‖ν‖ ≤ R ∧
            |∑ j, ((0 : Fin n → ℤ) j : ℝ) * ν j| ≤ γ / ‖(0 : Fin n → ℤ)‖ ^ τ} = ∅ :=
          eq_empty_of_forall_notMem fun ν h => h.1 rfl
        rw [h1, measure_empty]
        exact bot_le
      · have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hzτ : 0 < ‖z‖ ^ τ := Real.rpow_pos_of_pos hz0 _
        have h1 := measure_mono (μ := volume) (s := {ν : Fin n → ℝ | z ≠ 0 ∧ ‖ν‖ ≤ R ∧
          |∑ j, (z j : ℝ) * ν j| ≤ γ / ‖z‖ ^ τ}) (t := {ν : Fin n → ℝ | ‖ν‖ ≤ R ∧
          |∑ j, (z j : ℝ) * ν j| ≤ γ / ‖z‖ ^ τ}) fun ν h => h.2
        refine (h1.trans (volume_slab_le hz (Nat.cast_nonneg R)
          (div_nonneg hγ.le hzτ.le))).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
        change _ = γ * (2 * (2 * (R : ℝ)) ^ (n - 1) * ‖z‖ ^ (-(τ + 1)))
        rw [Real.rpow_neg hz0.le, Real.rpow_add_one hz0.ne']
        field_simp
    calc volume {ν : Fin n → ℝ | ‖ν‖ ≤ R ∧ ∀ γ > 0, ¬IsDiophantine ν γ τ}
        ≤ ∑' z : Fin n → ℤ, volume {ν : Fin n → ℝ | z ≠ 0 ∧ ‖ν‖ ≤ R ∧
          |∑ j, (z j : ℝ) * ν j| ≤ γ / ‖z‖ ^ τ} :=
          (measure_mono hsub).trans (measure_iUnion_le _)
      _ ≤ ∑' z, ENNReal.ofReal (γ * a z) := tsum_le_tsum hz
      _ = ENNReal.ofReal (γ * ∑' z, a z) := by
          rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
            (fun z => mul_nonneg hγ.le (ha0 z)) (ha.mul_left γ)]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hK1 : 0 < (∑' z, a z) + 1 := by linarith
  refine (key ((ε : ℝ) / ((∑' z, a z) + 1)) (div_pos hε' hK1)).trans ?_
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hK1]
  exact mul_le_mul_of_nonneg_left (by linarith) hε'.le

end SmallDivisors

end

section

open Filter MeasureTheory Set Topology Metric
open scoped Pointwise

section Homological

variable {n : ℕ}

/-- A function on `Tⁿ`, as a function on `ℝⁿ` with the period `2π` in each variable. -/
def IsTorusFunction (h : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ (φ : Fin n → ℝ) (m : Fin n → ℤ), h (φ + fun j => 2 * Real.pi * m j) = h φ

/-- The Fourier coefficient `h_z = (2π)⁻ⁿ ∫ e^{-i⟨z, φ⟩} h(φ) dφ` over the box `[0, 2π]ⁿ`. -/
noncomputable def torusCoeff (h : (Fin n → ℝ) → ℂ) (z : Fin n → ℤ) : ℂ :=
  spaceMean fun φ => character (-z) φ * h φ

/-- The linear form `v ↦ ⟨z, v⟩`. -/
noncomputable def pairing (z : Fin n → ℤ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j, (z j : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j

theorem pairing_apply (z : Fin n → ℤ) (v : Fin n → ℝ) : pairing z v = ∑ j, (z j : ℝ) * v j := by
  rw [pairing, sum_apply]
  rfl

theorem pairing_neg (z : Fin n → ℤ) (v : Fin n → ℝ) : pairing (-z) v = -pairing z v := by
  rw [pairing_apply, pairing_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.neg_apply, Int.cast_neg, neg_mul]

theorem abs_pairing_le (z : Fin n → ℤ) (v : Fin n → ℝ) : |pairing z v| ≤ n * ‖z‖ * ‖v‖ := by
  rw [pairing_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ j ∈ Finset.univ, |(z j : ℝ) * v j| ≤ ‖z‖ * ‖v‖ := fun j _ => by
    rw [abs_mul]
    refine mul_le_mul ?_ (norm_le_pi_norm v j) (abs_nonneg _) (norm_nonneg _)
    rw [← Int.norm_eq_abs]
    exact norm_le_pi_norm z j
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem character_eq (z : Fin n → ℤ) :
    character z = fun φ => Complex.exp (Complex.I * ((pairing z φ : ℝ) : ℂ)) :=
  funext fun φ => by rw [character, pairing_apply]

theorem character_add (z : Fin n → ℤ) (φ ψ : Fin n → ℝ) :
    character z (φ + ψ) = character z φ * character z ψ := by
  simp only [character_eq]
  rw [map_add, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem character_mul (z w : Fin n → ℤ) (φ : Fin n → ℝ) :
    character z φ * character w φ = character (z + w) φ := by
  simp only [character_eq]
  have h1 : pairing (z + w) φ = pairing z φ + pairing w φ := by
    rw [pairing_apply, pairing_apply, pairing_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, Int.cast_add, add_mul]
  rw [h1, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem isTorusFunction_character (z : Fin n → ℤ) : IsTorusFunction (character z) := by
  intro φ m
  have h1 : character z (fun j => 2 * Real.pi * m j) = 1 := by
    rw [character]
    have h2 : Complex.I * ((∑ j, (z j : ℝ) * (2 * Real.pi * m j) : ℝ) : ℂ)
        = ((∑ j, z j * m j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, Complex.exp_int_mul_two_pi_mul_I]
  rw [character_add, h1, mul_one]

/-- The derivative of a character. -/
noncomputable def characterDeriv (z : Fin n → ℤ) (φ : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  (character z φ * Complex.I) • Complex.ofRealCLM.comp (pairing z)

theorem characterDeriv_apply (z : Fin n → ℤ) (φ v : Fin n → ℝ) :
    characterDeriv z φ v = character z φ * Complex.I * ((pairing z v : ℝ) : ℂ) := rfl

theorem hasFDerivAt_character (z : Fin n → ℤ) (φ : Fin n → ℝ) :
    HasFDerivAt (character z) (characterDeriv z φ) φ := by
  have h1 : HasFDerivAt (fun φ => ((pairing z φ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (pairing z)) φ := (Complex.ofRealCLM.comp (pairing z)).hasFDerivAt
  have h2 := (h1.const_mul Complex.I).cexp
  rw [smul_smul] at h2
  have h3 := character_eq z
  rw [characterDeriv, h3]
  exact h2

theorem contDiff_character (z : Fin n → ℤ) : ContDiff ℝ 1 (character z) := by
  rw [character_eq]
  exact (contDiff_const.mul (Complex.ofRealCLM.comp (pairing z)).contDiff).cexp

theorem continuous_characterDeriv (z : Fin n → ℤ) : Continuous (characterDeriv z) :=
  ((continuous_character z).mul continuous_const).smul continuous_const

theorem norm_characterDeriv_le (z : Fin n → ℤ) (φ : Fin n → ℝ) :
    ‖characterDeriv z φ‖ ≤ n * ‖z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [characterDeriv_apply, norm_mul, norm_mul, norm_character, Complex.norm_I, one_mul, one_mul,
    Complex.norm_real]
  exact abs_pairing_le z v

/-- A continuous function with the period `2π` in each variable comes from the torus. -/
theorem IsTorusFunction.exists_lift {h : (Fin n → ℝ) → ℂ} (hp : IsTorusFunction h)
    (hc : Continuous h) :
    ∃ u : (Fin n → Real.Angle) → ℂ, Continuous u ∧ ∀ φ, h φ = u (toAngle φ) := by
  have hs : Function.Surjective (toAngle (n := n)) := isOpenQuotientMap_toAngle.surjective
  have h1 : ∀ φ, h φ = h (Function.surjInv hs (toAngle φ)) := fun φ => by
    obtain ⟨m, hm⟩ := toAngle_eq_iff.mp (Function.surjInv_eq hs (toAngle φ))
    have h2 := hp φ m
    rw [← hm, add_sub_cancel] at h2
    exact h2.symm
  refine ⟨fun θ => h (Function.surjInv hs θ), ?_, h1⟩
  refine isOpenQuotientMap_toAngle.isQuotientMap.continuous_iff.mpr ?_
  have h2 : (fun θ => h (Function.surjInv hs θ)) ∘ toAngle = h := funext fun φ => (h1 φ).symm
  rwa [h2]

theorem IsTorusFunction.meansAgree {h : (Fin n → ℝ) → ℂ} (hp : IsTorusFunction h)
    (hc : Continuous h) {ν : Fin n → ℝ} (hν : IsNonresonant ν) : MeansAgree ν h := by
  obtain ⟨u, hu, hU⟩ := hp.exists_lift hc
  have h1 := meansAgree_of_continuous hν hu
  rwa [← funext hU] at h1

theorem IsTorusFunction.exists_bound {h : (Fin n → ℝ) → ℂ} (hp : IsTorusFunction h)
    (hc : Continuous h) : ∃ C, ∀ φ, ‖h φ‖ ≤ C := by
  obtain ⟨u, hu, hU⟩ := hp.exists_lift hc
  have : CompactSpace Real.Angle := compactSpace_angle
  obtain ⟨C, hC⟩ := (isCompact_univ (X := Fin n → Real.Angle)).exists_bound_of_continuousOn
    hu.continuousOn
  exact ⟨C, fun φ => by
    rw [hU]
    exact hC _ (mem_univ _)⟩

/-- The integral over the box with the side `1` is the space average. -/
theorem integral_unitBox (w : UnitAddTorus (Fin n) → ℂ) :
    ∫ x in {x : Fin n → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)},
      w (fun i => ((x i : ℝ) : UnitAddCircle)) =
      spaceMean fun φ => w fun j => ((φ j / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
  have h1 : {x : Fin n → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)}
      =ᵐ[volume] Icc (0 : Fin n → ℝ) 1 := by
    have h2 : {x : Fin n → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)}
        = univ.pi fun i => Ioc ((0 : Fin n → ℝ) i) ((1 : Fin n → ℝ) i) := by
      ext x
      simp only [mem_ofPred_eq, mem_univ_pi, Pi.zero_apply, Pi.one_apply, zero_add]
    rw [h2]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  have hpi := Real.two_pi_pos
  have h3 : (2 * Real.pi) • Icc (0 : Fin n → ℝ) 1 = angleBox n := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hpi.ne', angleBox, mem_Icc, mem_Icc, Pi.le_def, Pi.le_def,
      Pi.le_def, Pi.le_def]
    refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
    · change 0 ≤ (2 * Real.pi)⁻¹ * x i ↔ 0 ≤ x i
      exact mul_nonneg_iff_of_pos_left (inv_pos.mpr hpi)
    · change (2 * Real.pi)⁻¹ * x i ≤ 1 ↔ x i ≤ 2 * Real.pi
      rw [inv_mul_le_iff₀ hpi, mul_one]
  have h4 := Measure.setIntegral_comp_smul_of_pos volume
    (fun φ : Fin n → ℝ => w fun j => ((φ j / (2 * Real.pi) : ℝ) : UnitAddCircle))
    (Icc (0 : Fin n → ℝ) 1) hpi
  rw [h3, Module.finrank_fin_fun] at h4
  rw [setIntegral_congr_set h1, spaceMean, ← h4]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (w fun i => ((x i : ℝ) : UnitAddCircle))
    = w fun j => ((2 * Real.pi * x j / (2 * Real.pi) : ℝ) : UnitAddCircle)
  congr 1
  funext j
  rw [mul_div_cancel_left₀ _ hpi.ne']

/-- A continuous function on the torus with an absolutely convergent Fourier series is the sum of
this series. -/
theorem IsTorusFunction.hasSum_series {h : (Fin n → ℝ) → ℂ} (hp : IsTorusFunction h)
    (hc : Continuous h) (hs : Summable (torusCoeff h)) (φ : Fin n → ℝ) :
    HasSum (fun z => torusCoeff h z * character z φ) (h φ) := by
  obtain ⟨u, hu, hU⟩ := hp.exists_lift hc
  obtain ⟨w, hw⟩ := exists_unitTorus hu
  have h1 : UnitAddTorus.mFourierCoeff w = torusCoeff h := funext fun z => by
    rw [UnitAddTorus.mFourierCoeff_eq_integral w z 0,
      integral_unitBox fun x => UnitAddTorus.mFourier (-z) x • w x, torusCoeff]
    refine congrArg spaceMean (funext fun φ => ?_)
    rw [mFourier_eq_character, ← hw, ← hU, smul_eq_mul]
  have h3 := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := w) (by rwa [h1])
    fun j => ((φ j / (2 * Real.pi) : ℝ) : UnitAddCircle)
  rw [← hw, ← hU, h1] at h3
  simp only [mFourier_eq_character, smul_eq_mul] at h3
  exact h3

/-! ### The mean of a derivative -/

theorem IsDiophantine.isNonresonant {ν : Fin n → ℝ} {γ τ : ℝ} (hγ : 0 < γ)
    (h : IsDiophantine ν γ τ) : IsNonresonant ν := fun z hz h0 => by
  have h1 := h z hz
  rw [h0, abs_zero] at h1
  exact (div_pos hγ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _)).not_ge h1

/-- Almost every vector is nonresonant. -/
theorem ae_isNonresonant : ∀ᵐ ν : Fin n → ℝ, IsNonresonant ν := by
  refine measure_mono_null ?_ (volume_not_diophantine (n := n) (τ := n) (by linarith))
  intro ν hν γ hγ hD
  exact hν (IsDiophantine.isNonresonant hγ hD)

theorem IsTorusFunction.fderiv_apply {S : (Fin n → ℝ) → ℂ} (hp : IsTorusFunction S)
    (v : Fin n → ℝ) : IsTorusFunction fun φ => fderiv ℝ S φ v := by
  intro φ m
  have h1 : (fun φ => S (φ + fun j => 2 * Real.pi * m j)) = S := funext fun φ => hp φ m
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := S) (x := φ) fun j => 2 * Real.pi * m j
  rw [h1] at h2
  change fderiv ℝ S (φ + fun j => 2 * Real.pi * m j) v = fderiv ℝ S φ v
  rw [← h2]

theorem hasDerivAt_line {S : (Fin n → ℝ) → ℂ} (hS : ContDiff ℝ 1 S) (φ ν : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => S (φ + t • ν)) (fderiv ℝ S (φ + t • ν) ν) t := by
  have h1 : HasDerivAt (fun t : ℝ => φ + t • ν) ν t := by
    simpa using ((hasDerivAt_id t).smul_const ν).const_add φ
  exact HasFDerivAt.comp_hasDerivAt t (l := S) (f := fun t : ℝ => φ + t • ν)
    ((hS.differentiable one_ne_zero) _).hasFDerivAt h1

theorem spaceMean_fderiv_of_nonresonant {S : (Fin n → ℝ) → ℂ} (hS : ContDiff ℝ 1 S)
    (hp : IsTorusFunction S) {ν : Fin n → ℝ} (hν : IsNonresonant ν) :
    spaceMean (fun φ => fderiv ℝ S φ ν) = 0 := by
  have hc : Continuous fun φ => fderiv ℝ S φ ν :=
    (hS.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ := hp.exists_bound hS.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have key : ∀ ε > 0, ‖spaceMean fun φ => fderiv ℝ S φ ν‖ ≤ 0 + ε := by
    intro ε hε
    obtain ⟨T₀, hT₀, h1⟩ := (hp.fderiv_apply ν).meansAgree hc hν (ε / 2) (half_pos hε)
    obtain ⟨T, hT⟩ : ∃ T, T = max T₀ (4 * C / ε) := ⟨_, rfl⟩
    have hT1 : T₀ ≤ T := hT ▸ le_max_left _ _
    have hT2 : 4 * C / ε ≤ T := hT ▸ le_max_right _ _
    have hTpos : 0 < T := hT₀.trans_le hT1
    have h2 := h1 T hT1 0
    have h3 : timeMean ν (fun φ => fderiv ℝ S φ ν) T 0
        = T⁻¹ • (S (0 + T • ν) - S (0 + (0 : ℝ) • ν)) := by
      rw [timeMean, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_line hS 0 ν t)
        ((continuous_line hc ν 0).intervalIntegrable _ _)]
    have h4 : ‖timeMean ν (fun φ => fderiv ℝ S φ ν) T 0‖ ≤ ε / 2 := by
      rw [h3, norm_smul, norm_inv, Real.norm_of_nonneg hTpos.le, inv_mul_le_iff₀ hTpos]
      have h5 := norm_sub_le (S (0 + T • ν)) (S (0 + (0 : ℝ) • ν))
      have h6 := (div_le_iff₀ hε).mp hT2
      have h7 := hC (0 + T • ν)
      have h8 := hC (0 + (0 : ℝ) • ν)
      linarith
    have h5 := norm_sub_norm_le (spaceMean fun φ => fderiv ℝ S φ ν)
      (timeMean ν (fun φ => fderiv ℝ S φ ν) T 0)
    rw [norm_sub_rev] at h5
    linarith
  exact norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add key) (norm_nonneg _))

/-- The mean of a directional derivative of a function on the torus is `0`. -/
theorem spaceMean_fderiv {S : (Fin n → ℝ) → ℂ} (hS : ContDiff ℝ 1 S) (hp : IsTorusFunction S)
    (v : Fin n → ℝ) : spaceMean (fun φ => fderiv ℝ S φ v) = 0 := by
  have h1 : ∀ᵐ μ : Fin n → ℝ, IsNonresonant (v + μ) :=
    (measurePreserving_add_left volume v).quasiMeasurePreserving.ae ae_isNonresonant
  obtain ⟨μ, hμ, hvμ⟩ := (ae_isNonresonant.and h1).exists
  have hc : ∀ w, Continuous fun φ => fderiv ℝ S φ w := fun w =>
    (hS.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 := spaceMean_fderiv_of_nonresonant hS hp hvμ
  have h3 : (fun φ => fderiv ℝ S φ (v + μ)) = fun φ => fderiv ℝ S φ v + fderiv ℝ S φ μ :=
    funext fun φ => map_add _ _ _
  rwa [h3, spaceMean_add (hc v) (hc μ), spaceMean_fderiv_of_nonresonant hS hp hμ,
    add_zero] at h2

/-! ### The homological equation -/

/-- `S` is a solution of class `C¹` on the torus of `⟨ν, ∂S/∂φ⟩ = -(h - h₀)`. -/
def IsHomologicalSolution (ν : Fin n → ℝ) (h S : (Fin n → ℝ) → ℂ) : Prop :=
  ContDiff ℝ 1 S ∧ IsTorusFunction S ∧
    ∀ φ, fderiv ℝ S φ ν = -(h φ - torusCoeff h 0)

/-- The terms of the series of the solution. If `h_z = 0` or `z = 0` the term is `0`, since in Lean
`x/0 = 0`. -/
noncomputable def homologicalTerm (ν : Fin n → ℝ) (h : (Fin n → ℝ) → ℂ) (z : Fin n → ℤ) : ℂ :=
  torusCoeff h z / (Complex.I * ((∑ j, (z j : ℝ) * ν j : ℝ) : ℂ))

/-- The series `S(φ) = -∑ h_z/(i⟨z, ν⟩) e^{i⟨z, φ⟩}` over the `z ≠ 0` with `h_z ≠ 0`. -/
noncomputable def homologicalSeries (ν : Fin n → ℝ) (h : (Fin n → ℝ) → ℂ) (φ : Fin n → ℝ) : ℂ :=
  -∑' z, homologicalTerm ν h z * character z φ

theorem homologicalTerm_zero (ν : Fin n → ℝ) (h : (Fin n → ℝ) → ℂ) :
    homologicalTerm ν h 0 = 0 := by
  rw [homologicalTerm]
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero,
    mul_zero, div_zero]

theorem one_le_norm_int {z : Fin n → ℤ} (hz : z ≠ 0) : 1 ≤ ‖z‖ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  refine le_trans ?_ (norm_le_pi_norm z j)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hj

theorem norm_homologicalTerm_le (ν : Fin n → ℝ) (h : (Fin n → ℝ) → ℂ) (z : Fin n → ℤ)
    (φ : Fin n → ℝ) :
    ‖homologicalTerm ν h z * character z φ‖ ≤ ‖homologicalTerm ν h z‖ * ‖z‖ := by
  rw [norm_mul, norm_character]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [homologicalTerm_zero, norm_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (one_le_norm_int hz) (norm_nonneg _)

/-- If a solution exists, a coefficient with the divisor `0` is `0`. -/
theorem IsHomologicalSolution.coeff_eq_zero {ν : Fin n → ℝ} {h S : (Fin n → ℝ) → ℂ}
    (hS : IsHomologicalSolution ν h S) (hc : Continuous h) {z : Fin n → ℤ} (hz : z ≠ 0)
    (h0 : ∑ j, (z j : ℝ) * ν j = 0) : torusCoeff h z = 0 := by
  obtain ⟨hS1, hp, hS2⟩ := hS
  obtain ⟨W, hW⟩ : ∃ W : (Fin n → ℝ) → ℂ, W = character (-z) * S := ⟨_, rfl⟩
  have hW1 : ContDiff ℝ 1 W := by
    rw [hW]
    exact (contDiff_character (-z)).mul hS1
  have hWp : IsTorusFunction W := fun φ m => by
    rw [hW, Pi.mul_apply, Pi.mul_apply, isTorusFunction_character (-z) φ m, hp φ m]
  have h1 := spaceMean_fderiv hW1 hWp ν
  have h2 : ∀ φ, fderiv ℝ W φ ν
      = -1 * (character (-z) φ * h φ) + torusCoeff h 0 * character (-z) φ := fun φ => by
    have h3 := (hasFDerivAt_character (-z) φ).mul
      ((hS1.differentiable one_ne_zero) φ).hasFDerivAt
    rw [← hW] at h3
    rw [h3.fderiv]
    change character (-z) φ * fderiv ℝ S φ ν + S φ * characterDeriv (-z) φ ν = _
    rw [hS2, characterDeriv_apply, pairing_neg, pairing_apply, h0, neg_zero, Complex.ofReal_zero]
    ring
  have hc1 : Continuous fun φ => character (-z) φ * h φ := (continuous_character (-z)).mul hc
  have hc2 : Continuous fun φ => -1 * (character (-z) φ * h φ) := continuous_const.mul hc1
  have hc3 : Continuous fun φ => torusCoeff h 0 * character (-z) φ :=
    continuous_const.mul (continuous_character (-z))
  rw [funext h2, spaceMean_add hc2 hc3, spaceMean_smul, spaceMean_smul,
    spaceMean_character (neg_ne_zero.mpr hz), mul_zero, add_zero] at h1
  have h4 : torusCoeff h z = -(-1 * torusCoeff h z) := by ring
  rw [h4]
  exact neg_eq_zero.mpr h1

/-- The series is a solution as soon as it and the series of its derivatives converge. -/
theorem isHomologicalSolution_series {ν : Fin n → ℝ} {h : (Fin n → ℝ) → ℂ} (hc : Continuous h)
    (hp : IsTorusFunction h)
    (hd : ∀ z : Fin n → ℤ, z ≠ 0 → torusCoeff h z ≠ 0 → ∑ j, (z j : ℝ) * ν j ≠ 0)
    (h1 : Summable fun z => ‖homologicalTerm ν h z‖ * ‖z‖) (h2 : Summable (torusCoeff h)) :
    IsHomologicalSolution ν h (homologicalSeries ν h) := by
  have hu : Summable fun z : Fin n → ℤ => n * (‖homologicalTerm ν h z‖ * ‖z‖) := h1.mul_left _
  have hbd : ∀ (z : Fin n → ℤ) (φ : Fin n → ℝ),
      ‖homologicalTerm ν h z • characterDeriv z φ‖ ≤ n * (‖homologicalTerm ν h z‖ * ‖z‖) := by
    intro z φ
    rw [norm_smul]
    have h3 := mul_le_mul_of_nonneg_left (norm_characterDeriv_le z φ)
      (norm_nonneg (homologicalTerm ν h z))
    linarith
  have hder : ∀ φ, HasFDerivAt (fun φ => ∑' z, homologicalTerm ν h z * character z φ)
      (∑' z, homologicalTerm ν h z • characterDeriv z φ) φ :=
    hasFDerivAt_tsum (x₀ := 0) hu (fun z φ => (hasFDerivAt_character z φ).const_mul _) hbd
      (h1.of_norm_bounded fun z => norm_homologicalTerm_le ν h z 0)
  have hterm : ∀ z, Continuous fun φ => homologicalTerm ν h z • characterDeriv z φ := fun z =>
    (continuous_characterDeriv z).const_smul (homologicalTerm ν h z)
  have hcont : Continuous fun φ => ∑' z, homologicalTerm ν h z • characterDeriv z φ :=
    continuous_tsum hterm hu hbd
  have hneg : homologicalSeries ν h
      = fun φ => -∑' z, homologicalTerm ν h z * character z φ := rfl
  refine ⟨?_, fun φ m => ?_, fun φ => ?_⟩
  · rw [hneg]
    exact (contDiff_one_iff_hasFDerivAt.mpr ⟨_, hcont, hder⟩).neg
  · rw [homologicalSeries, homologicalSeries]
    simp only [isTorusFunction_character _ φ m]
  · have hd1 : HasFDerivAt (fun φ => -∑' z, homologicalTerm ν h z * character z φ)
        (-∑' z, homologicalTerm ν h z • characterDeriv z φ) φ := (hder φ).neg
    rw [hneg, hd1.fderiv]
    change -((∑' z, homologicalTerm ν h z • characterDeriv z φ) ν) = _
    congr 1
    have h3 := (hu.of_norm_bounded fun z => hbd z φ).hasSum
    have h4 := (ContinuousLinearMap.apply ℝ ℂ ν).hasSum h3
    refine h4.unique ?_
    classical
    have h5 := (hp.hasSum_series hc h2 φ).update 0 0
    rw [character_zero, mul_one, zero_sub, neg_add_eq_sub] at h5
    convert h5 using 1
    funext z
    change homologicalTerm ν h z * (character z φ * Complex.I * ((pairing z ν : ℝ) : ℂ)) = _
    rcases eq_or_ne z 0 with rfl | hz
    · rw [Function.update_self, homologicalTerm_zero, zero_mul]
    · rw [Function.update_of_ne hz, homologicalTerm, pairing_apply]
      by_cases h6 : torusCoeff h z = 0
      · rw [h6, zero_div, zero_mul, zero_mul]
      · have h7 : ((∑ j, (z j : ℝ) * ν j : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (hd z hz h6)
        have h8 : Complex.I * ((∑ j, (z j : ℝ) * ν j : ℝ) : ℂ) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero h7
        calc torusCoeff h z / (Complex.I * ((∑ j, (z j : ℝ) * ν j : ℝ) : ℂ))
              * (character z φ * Complex.I * ((∑ j, (z j : ℝ) * ν j : ℝ) : ℂ))
            = torusCoeff h z / (Complex.I * ((∑ j, (z j : ℝ) * ν j : ℝ) : ℂ))
              * (Complex.I * ((∑ j, (z j : ℝ) * ν j : ℝ) : ℂ)) * character z φ := by ring
          _ = torusCoeff h z * character z φ := by rw [div_mul_cancel₀ _ h8]

theorem spaceMean_sum {ι : Type*} (Z : Finset ι) {F : ι → (Fin n → ℝ) → ℂ}
    (hF : ∀ z, Continuous (F z)) :
    spaceMean (fun φ => ∑ z ∈ Z, F z φ) = ∑ z ∈ Z, spaceMean (F z) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, spaceMean, integral_zero, smul_zero]
  | insert z Z hz ih =>
    simp only [Finset.sum_insert hz]
    rw [spaceMean_add (hF z) (continuous_finsetSum Z fun z _ => hF z), ih]

/-- A trigonometric polynomial has finitely many coefficients that are not `0`. -/
theorem torusCoeff_eq_zero_of_notMem {h : (Fin n → ℝ) → ℂ} {Z : Finset (Fin n → ℤ)}
    {a : (Fin n → ℤ) → ℂ} (hZ : ∀ φ, h φ = ∑ z ∈ Z, a z * character z φ) {w : Fin n → ℤ}
    (hw : w ∉ Z) : torusCoeff h w = 0 := by
  have h1 : (fun φ => character (-w) φ * h φ)
      = fun φ => ∑ z ∈ Z, a z * character (-w + z) φ := funext fun φ => by
    rw [hZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← character_mul]
    ring
  have h3 : ∀ z, Continuous fun φ => a z * character (-w + z) φ := fun z =>
    continuous_const.mul (continuous_character (-w + z))
  rw [torusCoeff, h1, spaceMean_sum Z h3]
  refine Finset.sum_eq_zero fun z hz => ?_
  have h2 : -w + z ≠ 0 := fun h3 => hw ((neg_add_eq_zero.mp h3) ▸ hz)
  rw [spaceMean_smul, spaceMean_character h2, mul_zero]

/-- Two solutions for a nonresonant `ν` differ by a constant. -/
theorem IsHomologicalSolution.unique {ν : Fin n → ℝ} {h S S' : (Fin n → ℝ) → ℂ}
    (hν : IsNonresonant ν) (hS : IsHomologicalSolution ν h S)
    (hS' : IsHomologicalSolution ν h S') : ∃ c, ∀ φ, S φ = S' φ + c := by
  obtain ⟨u, hu⟩ : ∃ u : (Fin n → ℝ) → ℂ, ∀ φ, u φ = S φ - S' φ := ⟨_, fun _ => rfl⟩
  have huc : Continuous u := by
    rw [funext hu]
    exact hS.1.continuous.sub hS'.1.continuous
  have hup : IsTorusFunction u := fun φ m => by rw [hu, hu, hS.2.1, hS'.2.1]
  have hline : ∀ (φ : Fin n → ℝ) (t : ℝ), u (φ + t • ν) = u φ := by
    intro φ t
    have h1 : ∀ t, HasDerivAt (fun t : ℝ => u (φ + t • ν)) 0 t := fun t => by
      have h2 := (hasDerivAt_line hS.1 φ ν t).sub (hasDerivAt_line hS'.1 φ ν t)
      rw [hS.2.2, hS'.2.2, sub_self] at h2
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun s => hu _)
    have h3 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
      (fun t => (h1 t).deriv) t 0
    change u (φ + t • ν) = u (φ + (0 : ℝ) • ν) at h3
    rwa [zero_smul, add_zero] at h3
  refine ⟨spaceMean u, fun φ => ?_⟩
  have key : ∀ ε > 0, ‖u φ - spaceMean u‖ ≤ 0 + ε := by
    intro ε hε
    obtain ⟨T, hT, h1⟩ := hup.meansAgree huc hν ε hε
    have h2 := h1 T le_rfl φ
    have h3 : timeMean ν u T φ = u φ := by
      rw [timeMean]
      simp only [hline]
      rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hT.ne', one_smul]
    rw [h3] at h2
    linarith
  have h1 := norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add key) (norm_nonneg _))
  rw [← sub_eq_zero.mp h1, hu, add_sub_cancel]

/-- **Proposition (solution of the homological equation).** Let `ν ∈ ℝⁿ` and let `h` be a
continuous function on `Tⁿ`. 1. Let `h` be a trigonometric polynomial. There is a solution `S` of
class `C¹` of `⟨ν, ∂S/∂φ⟩ = -(h - h₀)` if and only if `⟨z, ν⟩ ≠ 0` for each `z ≠ 0` with `h_z ≠ 0`.
Then one solution is `S(φ) = -∑ h_z/(i⟨z, ν⟩) e^{i⟨z, φ⟩}`, the sum over the `z ≠ 0` with
`h_z ≠ 0`. 2. Suppose that `|⟨z, ν⟩| ≥ γ|z|^{-τ}` for all `z ≠ 0`, with `γ > 0` and `τ > 0`. Suppose
also that `|h_z| ≤ M(1 + |z|)^{-r}` with `r > τ + n + 1`. Then the series converges to a solution of
class `C¹`, and this solution is unique up to a constant. In Lean the functions on `Tⁿ` are
functions on `ℝⁿ` with the period `2π` in each variable. -/
@[book "prop:kam-homological"]
theorem homological_equation (ν : Fin n → ℝ) {h : (Fin n → ℝ) → ℂ} (hc : Continuous h)
    (hp : IsTorusFunction h) :
    ((∃ (Z : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ), ∀ φ, h φ = ∑ z ∈ Z, a z * character z φ) →
      ((∃ S, IsHomologicalSolution ν h S) ↔
        ∀ z : Fin n → ℤ, z ≠ 0 → torusCoeff h z ≠ 0 → ∑ j, (z j : ℝ) * ν j ≠ 0) ∧
      ((∀ z : Fin n → ℤ, z ≠ 0 → torusCoeff h z ≠ 0 → ∑ j, (z j : ℝ) * ν j ≠ 0) →
        IsHomologicalSolution ν h (homologicalSeries ν h))) ∧
    ∀ γ τ M r : ℝ, 0 < γ → 0 < τ → τ + n + 1 < r → IsDiophantine ν γ τ →
      (∀ z, ‖torusCoeff h z‖ ≤ M * (1 + ‖z‖) ^ (-r)) →
      (∀ φ, Summable fun z => homologicalTerm ν h z * character z φ) ∧
        IsHomologicalSolution ν h (homologicalSeries ν h) ∧
        ∀ S S', IsHomologicalSolution ν h S → IsHomologicalSolution ν h S' →
          ∃ c, ∀ φ, S φ = S' φ + c := by
  constructor
  · rintro ⟨Z, a, hZ⟩
    have h1 : (∀ z : Fin n → ℤ, z ≠ 0 → torusCoeff h z ≠ 0 → ∑ j, (z j : ℝ) * ν j ≠ 0) →
        IsHomologicalSolution ν h (homologicalSeries ν h) := fun hd => by
      refine isHomologicalSolution_series hc hp hd ?_ ?_
      · refine summable_of_ne_finset_zero (s := Z) fun z hz => ?_
        rw [homologicalTerm, torusCoeff_eq_zero_of_notMem hZ hz, zero_div, norm_zero, zero_mul]
      · exact summable_of_ne_finset_zero (s := Z) fun z hz => torusCoeff_eq_zero_of_notMem hZ hz
    exact ⟨⟨fun ⟨S, hS⟩ z hz hzc h0 => hzc (hS.coeff_eq_zero hc hz h0), fun hd => ⟨_, h1 hd⟩⟩, h1⟩
  · intro γ τ M r hγ hτ hr hD hM
    have hM0 : 0 ≤ M := by
      have h1 := (norm_nonneg _).trans (hM 0)
      rwa [norm_zero, add_zero, Real.one_rpow, mul_one] at h1
    have hs : Summable fun z : Fin n → ℤ => ‖z‖ ^ (τ + 1 - r) :=
      summable_norm_int_rpow (by linarith)
    have hrz : ∀ z : Fin n → ℤ, z ≠ 0 → (1 + ‖z‖) ^ (-r) ≤ ‖z‖ ^ (-r) := fun z hz =>
      Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz) (by linarith) (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
    have h1 : Summable fun z => ‖homologicalTerm ν h z‖ * ‖z‖ := by
      refine (hs.mul_left (M / γ)).of_nonneg_of_le (fun z => by positivity) fun z => ?_
      rcases eq_or_ne z 0 with rfl | hz
      · rw [homologicalTerm_zero, norm_zero, zero_mul]
        exact mul_nonneg (div_nonneg hM0 hγ.le) (Real.rpow_nonneg (norm_nonneg _) _)
      · have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have h2 := hD z hz
        have hzτ : 0 < ‖z‖ ^ τ := Real.rpow_pos_of_pos hz0 _
        have h3 : 0 < γ / ‖z‖ ^ τ := div_pos hγ hzτ
        have h4 : ‖homologicalTerm ν h z‖ ≤ M * ‖z‖ ^ (-r) / (γ / ‖z‖ ^ τ) := by
          rw [homologicalTerm, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
          exact div_le_div₀ (mul_nonneg hM0 (Real.rpow_nonneg hz0.le _))
            ((hM z).trans (mul_le_mul_of_nonneg_left (hrz z hz) hM0)) h3 h2
        refine (mul_le_mul_of_nonneg_right h4 hz0.le).trans (le_of_eq ?_)
        have h5 : ‖z‖ ^ (τ + 1 - r) = ‖z‖ ^ τ * ‖z‖ * ‖z‖ ^ (-r) := by
          rw [sub_eq_add_neg, Real.rpow_add hz0, Real.rpow_add_one hz0.ne']
        rw [h5]
        field_simp
    have h2 : Summable (torusCoeff h) := by
      refine (hs.mul_left M).of_norm_bounded_eventually ?_
      have h3 : ({0}ᶜ : Set (Fin n → ℤ)) ∈ (cofinite : Filter (Fin n → ℤ)) :=
        (finite_singleton (0 : Fin n → ℤ)).compl_mem_cofinite
      filter_upwards [h3] with z hz
      refine (hM z).trans (mul_le_mul_of_nonneg_left ((hrz z hz).trans ?_) hM0)
      exact Real.rpow_le_rpow_of_exponent_le (one_le_norm_int hz) (by linarith)
    refine ⟨fun φ => h1.of_norm_bounded fun z => norm_homologicalTerm_le ν h z φ, ?_,
      fun S S' hS hS' => hS.unique (hD.isNonresonant hγ) hS'⟩
    exact isHomologicalSolution_series hc hp (fun z hz _ => hD.isNonresonant hγ z hz) h1 h2

end Homological

end

section

open Filter Set Topology Asymptotics
open scoped ContDiff

section Lindstedt

/-- What the partial sums up to `ε^N` of `x = ∑ ε^k x_k(s)` and `ν = ∑ ε^k ν_k` leave over in the
equation `ν² x_ss + x = ε f(x, ν x_s)`. -/
noncomputable def lindstedtResidual (f : ℝ → ℝ → ℝ) (x : ℕ → ℝ → ℝ) (ν : ℕ → ℝ) (N : ℕ)
    (ε s : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (N + 1), ε ^ k * ν k) ^ 2 *
      (∑ k ∈ Finset.range (N + 1), ε ^ k * deriv (deriv (x k)) s)
    + ∑ k ∈ Finset.range (N + 1), ε ^ k * x k s
    - ε * f (∑ k ∈ Finset.range (N + 1), ε ^ k * x k s)
        ((∑ k ∈ Finset.range (N + 1), ε ^ k * ν k) *
          ∑ k ∈ Finset.range (N + 1), ε ^ k * deriv (x k) s)

/-- **Definition (Lindstedt series), up to the order `N`.** The terms `x_0, …, x_N` and
`ν_0 = 1, ν_1, …, ν_N` of a Lindstedt series of `x'' + x = ε f(x, x')` with `x(0) = A` and
`x'(0) = 0`: smooth functions of the period `2π` that solve the equation in each order up to `N`.
In Lean "in each order" says that for each `M ≤ N` the partial sums up to `ε^M` solve the equation
up to a rest `O(ε^(M + 1))`. -/
@[book "def:kam-lindstedt-series"]
structure IsLindstedtUpTo (f : ℝ → ℝ → ℝ) (A : ℝ) (N : ℕ) (x : ℕ → ℝ → ℝ) (ν : ℕ → ℝ) :
    Prop where
  /-- The terms are smooth. -/
  smooth : ∀ k ≤ N, ContDiff ℝ ∞ (x k)
  /-- The terms have the period `2π`. -/
  periodic : ∀ k ≤ N, Function.Periodic (x k) (2 * Real.pi)
  /-- The series of the frequency starts with `1`. -/
  freq : ν 0 = 1
  /-- The start `x(0) = A`, in each order. -/
  start : ∀ k ≤ N, x k 0 = if k = 0 then A else 0
  /-- The start `x'(0) = 0`, in each order. -/
  start' : ∀ k ≤ N, deriv (x k) 0 = 0
  /-- The equation holds in each order. -/
  solves : ∀ M ≤ N, ∀ s, (fun ε => lindstedtResidual f x ν M ε s) =O[𝓝 0] fun ε => ε ^ (M + 1)

/-- **Definition (Lindstedt series).** A pair of power series `x = x_0(s) + ε x_1(s) + ⋯` and
`ν = 1 + ε ν_1 + ⋯` with `s = ν t` that solves `x'' + x = ε f(x, x')`, `x(0) = A`, `x'(0) = 0` in
each order of `ε`, where all `x_k` have the period `2π` in `s`. -/
@[book "def:kam-lindstedt-series"]
def IsLindstedtSeries (f : ℝ → ℝ → ℝ) (A : ℝ) (x : ℕ → ℝ → ℝ) (ν : ℕ → ℝ) : Prop :=
  ∀ N, IsLindstedtUpTo f A N x ν

theorem isBigO_pow_mul {g : ℝ → ℝ} (hg : Continuous g) (m : ℕ) :
    (fun ε => ε ^ m * g ε) =O[𝓝 0] fun ε : ℝ => ε ^ m := by
  have h1 : g =O[𝓝 0] fun _ : ℝ => (1 : ℝ) := (hg.tendsto 0).isBigO_one ℝ
  have h2 := (isBigO_refl (fun ε : ℝ => ε ^ m) (𝓝 0)).mul h1
  simpa only [mul_one] using h2

/-- If `εⁿ g(ε) = O(εⁿ⁺¹)` with `g` continuous, then `g(0) = 0`. -/
theorem eq_zero_of_isBigO_pow {g : ℝ → ℝ} (hg : Continuous g) {n : ℕ}
    (h : (fun ε => ε ^ n * g ε) =O[𝓝 0] fun ε : ℝ => ε ^ (n + 1)) : g 0 = 0 := by
  obtain ⟨C, hC⟩ := h.bound
  have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |g ε| ≤ C * |ε| := by
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε h2 h3
    have h4 : 0 < |ε| ^ n := pow_pos (abs_pos.mpr h3) n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, pow_succ] at h2
    refine le_of_mul_le_mul_left ?_ h4
    linarith
  have h5 : Tendsto (fun ε : ℝ => |g ε|) (𝓝[≠] 0) (𝓝 |g 0|) :=
    (hg.abs.tendsto 0).mono_left nhdsWithin_le_nhds
  have h6 : Tendsto (fun ε : ℝ => C * |ε|) (𝓝[≠] 0) (𝓝 0) := by
    have h7 : Continuous fun ε : ℝ => C * |ε| := by fun_prop
    have h8 := h7.tendsto 0
    simp only [abs_zero, mul_zero] at h8
    exact h8.mono_left nhdsWithin_le_nhds
  exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto h5 h6 h1)

/-- A solution of `x'' + x = r` is determined by `x(0)` and `x'(0)`. -/
theorem oscillator_unique {x x₁ x₂ y y₁ y₂ : ℝ → ℝ} (hx : ∀ s, HasDerivAt x (x₁ s) s)
    (hx₁ : ∀ s, HasDerivAt x₁ (x₂ s) s) (hy : ∀ s, HasDerivAt y (y₁ s) s)
    (hy₁ : ∀ s, HasDerivAt y₁ (y₂ s) s) (h : ∀ s, x₂ s + x s = y₂ s + y s) (h0 : x 0 = y 0)
    (h0' : x₁ 0 = y₁ 0) : x = y := by
  have hd : ∀ s, HasDerivAt
      (fun s => (x s - y s) * (x s - y s) + (x₁ s - y₁ s) * (x₁ s - y₁ s)) 0 s := fun s => by
    have h1 : HasDerivAt (fun s => x s - y s) (x₁ s - y₁ s) s := (hx s).sub (hy s)
    have h2 : HasDerivAt (fun s => x₁ s - y₁ s) (x₂ s - y₂ s) s := (hx₁ s).sub (hy₁ s)
    refine ((h1.mul h1).add (h2.mul h2)).congr_deriv ?_
    linear_combination 2 * (x₁ s - y₁ s) * h s
  funext s
  have h1 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) s 0
  simp only [h0, h0', sub_self, mul_zero, add_zero] at h1
  have h2 : (x s - y s) ^ 2 ≤ 0 := by nlinarith [mul_self_nonneg (x₁ s - y₁ s)]
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg _)))

/-- The function `a cos 3s + b cos s + c s sin s`, the general form of the next term. -/
theorem hasDerivAt_secular (a b c s : ℝ) :
    HasDerivAt (fun s => a * Real.cos (3 * s) + b * Real.cos s + c * (s * Real.sin s))
      (-(3 * a * Real.sin (3 * s)) - b * Real.sin s + c * (Real.sin s + s * Real.cos s)) s := by
  have h1 : HasDerivAt (fun s : ℝ => 3 * s) 3 s := by simpa using (hasDerivAt_id s).const_mul 3
  have h2 : HasDerivAt (fun s => Real.cos (3 * s)) (-Real.sin (3 * s) * 3) s :=
    (Real.hasDerivAt_cos (3 * s)).comp s h1
  have h3 : HasDerivAt (fun s => s * Real.sin s) (1 * Real.sin s + s * Real.cos s) s :=
    (hasDerivAt_id s).mul (Real.hasDerivAt_sin s)
  refine (((h2.const_mul a).add ((Real.hasDerivAt_cos s).const_mul b)).add
    (h3.const_mul c)).congr_deriv ?_
  ring

theorem hasDerivAt_secular' (a b c s : ℝ) :
    HasDerivAt
      (fun s => -(3 * a * Real.sin (3 * s)) - b * Real.sin s + c * (Real.sin s + s * Real.cos s))
      (-(9 * a * Real.cos (3 * s)) - b * Real.cos s + c * (2 * Real.cos s - s * Real.sin s)) s := by
  have h1 : HasDerivAt (fun s : ℝ => 3 * s) 3 s := by simpa using (hasDerivAt_id s).const_mul 3
  have h2 : HasDerivAt (fun s => Real.sin (3 * s)) (Real.cos (3 * s) * 3) s :=
    (Real.hasDerivAt_sin (3 * s)).comp s h1
  have h3 : HasDerivAt (fun s => Real.sin s + s * Real.cos s)
      (Real.cos s + (1 * Real.cos s + s * -Real.sin s)) s :=
    (Real.hasDerivAt_sin s).add ((hasDerivAt_id s).mul (Real.hasDerivAt_cos s))
  refine (((h2.const_mul (3 * a)).neg.sub ((Real.hasDerivAt_sin s).const_mul b)).add
    (h3.const_mul c)).congr_deriv ?_
  ring

theorem contDiff_secular (a b c : ℝ) :
    ContDiff ℝ ∞ fun s => a * Real.cos (3 * s) + b * Real.cos s + c * (s * Real.sin s) := by
  fun_prop

/-- The derivatives of `a cos 3s + b cos s`. -/
theorem deriv_cos_sum (a b : ℝ) :
    deriv (fun s => a * Real.cos (3 * s) + b * Real.cos s)
        = (fun s => -(3 * a * Real.sin (3 * s)) - b * Real.sin s) ∧
      deriv (deriv fun s => a * Real.cos (3 * s) + b * Real.cos s)
        = fun s => -(9 * a * Real.cos (3 * s)) - b * Real.cos s := by
  have h1 : deriv (fun s => a * Real.cos (3 * s) + b * Real.cos s)
      = fun s => -(3 * a * Real.sin (3 * s)) - b * Real.sin s := by
    funext s
    have h := hasDerivAt_secular a b 0 s
    simp only [zero_mul, add_zero] at h
    exact h.deriv
  refine ⟨h1, ?_⟩
  rw [h1]
  funext s
  have h := hasDerivAt_secular' a b 0 s
  simp only [zero_mul, add_zero] at h
  exact h.deriv

/-- The cubic force of the Duffing oscillator `x'' + x + ε x³ = 0`. -/
def duffingForce (x _v : ℝ) : ℝ := -x ^ 3

theorem residual_zero {x : ℕ → ℝ → ℝ} {ν : ℕ → ℝ} (hν : ν 0 = 1) (ε s : ℝ) :
    lindstedtResidual duffingForce x ν 0 ε s
      = ε ^ 0 * (deriv (deriv (x 0)) s + x 0 s + ε * x 0 s ^ 3) := by
  simp only [lindstedtResidual, duffingForce, zero_add, Finset.sum_range_one, hν, pow_zero]
  ring

theorem residual_one {x : ℕ → ℝ → ℝ} {ν : ℕ → ℝ} (hν : ν 0 = 1)
    (h0 : ∀ s, deriv (deriv (x 0)) s = -x 0 s) (ε s : ℝ) :
    lindstedtResidual duffingForce x ν 1 ε s
      = ε ^ 1 * ((2 * ν 1 + ε * ν 1 ^ 2) * (-x 0 s + ε * deriv (deriv (x 1)) s)
        + deriv (deriv (x 1)) s + x 1 s + (x 0 s + ε * x 1 s) ^ 3) := by
  simp only [lindstedtResidual, duffingForce, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, hν, pow_zero, pow_one, h0]
  ring

/-- **Proposition (the frequency of the Duffing oscillator), the series.** The Lindstedt series of
`x'' + x + ε x³ = 0` with `x(0) = A ≠ 0`, `x'(0) = 0` begins with `ν = 1 + 3/8 ε A² + ⋯` and
`x = A cos s + ε (A³/32) (cos 3s - cos s) + ⋯`. In Lean the terms up to the first order are exactly
these: they form a Lindstedt series up to the order `1`, and there is no other one. -/
@[book "prop:kam-lindstedt-duffing"]
theorem lindstedt_duffing_series {A : ℝ} (hA : A ≠ 0) (x : ℕ → ℝ → ℝ) (ν : ℕ → ℝ) :
    IsLindstedtUpTo duffingForce A 1 x ν ↔ ν 0 = 1 ∧ ν 1 = 3 / 8 * A ^ 2 ∧
      (x 0 = fun s => A * Real.cos s) ∧
      x 1 = fun s => A ^ 3 / 32 * (Real.cos (3 * s) - Real.cos s) := by
  constructor
  · intro h
    have hd : ∀ k ≤ 1, ∀ s, HasDerivAt (x k) (deriv (x k) s) s := fun k hk s =>
      ((h.smooth k hk).differentiable (by simp) s).hasDerivAt
    have hd' : ∀ k ≤ 1, ∀ s, HasDerivAt (deriv (x k)) (deriv (deriv (x k)) s) s := fun k hk s =>
      ((contDiff_infty_iff_deriv.mp (h.smooth k hk)).2.differentiable (by simp) s).hasDerivAt
    -- order zero
    have h0 : ∀ s, deriv (deriv (x 0)) s = -x 0 s := fun s => by
      have h1 := h.solves 0 zero_le_one s
      simp only [residual_zero h.freq] at h1
      have h2 := eq_zero_of_isBigO_pow
        (g := fun ε => deriv (deriv (x 0)) s + x 0 s + ε * x 0 s ^ 3) (by fun_prop) h1
      simp only [zero_mul, add_zero] at h2
      linarith
    have hx0 : x 0 = fun s => A * Real.cos s := by
      refine oscillator_unique (hd 0 zero_le_one) (hd' 0 zero_le_one)
        (fun s => (Real.hasDerivAt_cos s).const_mul A)
        (fun s => ((Real.hasDerivAt_sin s).neg).const_mul A) (fun s => ?_) ?_ ?_
      · rw [h0 s]
        ring
      · rw [h.start 0 zero_le_one, ite_eq_left rfl, Real.cos_zero, mul_one]
      · rw [h.start' 0 zero_le_one, Real.sin_zero, neg_zero, mul_zero]
    -- order one
    have h1 : ∀ s, deriv (deriv (x 1)) s + x 1 s
        = 2 * ν 1 * (A * Real.cos s) - (A * Real.cos s) ^ 3 := fun s => by
      have h1 := h.solves 1 le_rfl s
      simp only [residual_one h.freq h0] at h1
      have h2 := eq_zero_of_isBigO_pow
        (g := fun ε => (2 * ν 1 + ε * ν 1 ^ 2) * (-x 0 s + ε * deriv (deriv (x 1)) s)
          + deriv (deriv (x 1)) s + x 1 s + (x 0 s + ε * x 1 s) ^ 3) (by fun_prop) h1
      simp only [zero_mul, add_zero, hx0] at h2
      linarith
    obtain ⟨c, hc⟩ : ∃ c, c = (2 * ν 1 * A - 3 / 4 * A ^ 3) / 2 := ⟨_, rfl⟩
    have hx1 : x 1 = fun s => A ^ 3 / 32 * Real.cos (3 * s) + -(A ^ 3 / 32) * Real.cos s
        + c * (s * Real.sin s) := by
      refine oscillator_unique (hd 1 le_rfl) (hd' 1 le_rfl) (hasDerivAt_secular _ _ _)
        (hasDerivAt_secular' _ _ _) (fun s => ?_) ?_ ?_
      · rw [h1 s, hc, Real.cos_three_mul]
        ring
      · rw [h.start 1 le_rfl, ite_eq_right one_ne_zero]
        simp
      · rw [h.start' 1 le_rfl]
        simp
    have hc0 : c = 0 := by
      have h2 := h.periodic 1 le_rfl (Real.pi / 2)
      have h3 : Real.cos (3 * (Real.pi / 2 + 2 * Real.pi)) = Real.cos (3 * (Real.pi / 2)) := by
        rw [show 3 * (Real.pi / 2 + 2 * Real.pi) = 3 * (Real.pi / 2) + (3 : ℕ) * (2 * Real.pi) by
          push_cast; ring, Real.cos_add_nat_mul_two_pi]
      simp only [hx1] at h2
      rw [h3, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.sin_pi_div_two] at h2
      have h4 : c * (2 * Real.pi) = 0 := by linarith
      exact (mul_eq_zero.mp h4).resolve_right (by positivity)
    refine ⟨h.freq, ?_, hx0, ?_⟩
    · rw [hc0] at hc
      have h2 : A * (ν 1 - 3 / 8 * A ^ 2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hA)
    · rw [hx1, hc0]
      funext s
      ring
  · rintro ⟨hν0, hν1, hx0, hx1⟩
    have e0 : x 0 = fun s => 0 * Real.cos (3 * s) + A * Real.cos s := by
      rw [hx0]
      funext s
      ring
    have e1 : x 1 = fun s => A ^ 3 / 32 * Real.cos (3 * s) + -(A ^ 3 / 32) * Real.cos s := by
      rw [hx1]
      funext s
      ring
    have hform : ∀ k ≤ 1, ∃ a b, x k = fun s => a * Real.cos (3 * s) + b * Real.cos s := by
      intro k hk
      interval_cases k
      exacts [⟨_, _, e0⟩, ⟨_, _, e1⟩]
    have d0 : ∀ s, deriv (deriv (x 0)) s = -x 0 s := fun s => by
      rw [e0, (deriv_cos_sum _ _).2]
      ring
    have d1 : ∀ s, deriv (deriv (x 1)) s
        = -(9 * (A ^ 3 / 32) * Real.cos (3 * s)) - -(A ^ 3 / 32) * Real.cos s := fun s => by
      rw [e1, (deriv_cos_sum _ _).2]
    refine ⟨fun k hk => ?_, fun k hk s => ?_, hν0, fun k hk => ?_, fun k hk => ?_, fun M hM s => ?_⟩
    · obtain ⟨a, b, h⟩ := hform k hk
      rw [h]
      fun_prop
    · obtain ⟨a, b, h⟩ := hform k hk
      rw [h]
      change a * Real.cos (3 * (s + 2 * Real.pi)) + b * Real.cos (s + 2 * Real.pi) = _
      rw [show 3 * (s + 2 * Real.pi) = 3 * s + (3 : ℕ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_add_two_pi]
    · interval_cases k
      · simp [hx0]
      · simp [hx1]
    · obtain ⟨a, b, h⟩ := hform k hk
      rw [h, (deriv_cos_sum _ _).1]
      simp
    · interval_cases M
      · have h1 : (fun ε => lindstedtResidual duffingForce x ν 0 ε s)
            = fun ε => ε ^ (0 + 1) * x 0 s ^ 3 := by
          funext ε
          rw [residual_zero hν0, d0]
          ring
        rw [h1]
        exact isBigO_pow_mul continuous_const _
      · have h1 : (fun ε => lindstedtResidual duffingForce x ν 1 ε s)
            = fun ε => ε ^ (1 + 1) * (2 * ν 1 * deriv (deriv (x 1)) s
              + ν 1 ^ 2 * (-x 0 s + ε * deriv (deriv (x 1)) s)
              + 3 * x 0 s ^ 2 * x 1 s + 3 * ε * x 0 s * x 1 s ^ 2 + ε ^ 2 * x 1 s ^ 3) := by
          funext ε
          have h2 : 2 * ν 1 * -x 0 s + deriv (deriv (x 1)) s + x 1 s + x 0 s ^ 3 = 0 := by
            rw [d1, hν1, hx0, hx1]
            simp only [Real.cos_three_mul]
            ring
          rw [residual_one hν0 d0]
          linear_combination ε * h2
        rw [h1]
        exact isBigO_pow_mul (by fun_prop) _

end Lindstedt

end

section

open Set MeasureTheory

section DuffingPeriod

theorem integral_sin_even (α β γ : ℝ) :
    ∫ φ in (-(Real.pi / 2))..(Real.pi / 2), (α + β * Real.sin φ ^ 2 + γ * Real.sin φ ^ 4)
      = Real.pi * (α + β / 2 + 3 / 8 * γ) := by
  have h2 : ∫ φ in (-(Real.pi / 2))..(Real.pi / 2), Real.sin φ ^ 2 = Real.pi / 2 := by
    rw [integral_sin_sq, Real.cos_neg, Real.cos_pi_div_two]
    ring
  have h4 : ∫ φ in (-(Real.pi / 2))..(Real.pi / 2), Real.sin φ ^ 4 = 3 / 8 * Real.pi := by
    have h := integral_sin_pow (a := -(Real.pi / 2)) (b := Real.pi / 2) 2
    rw [h2, Real.cos_neg, Real.cos_pi_div_two] at h
    norm_num at h
    rw [h]
    ring
  have i1 : IntervalIntegrable (fun _ : ℝ => α) volume (-(Real.pi / 2)) (Real.pi / 2) :=
    continuous_const.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun φ => β * Real.sin φ ^ 2) volume (-(Real.pi / 2))
      (Real.pi / 2) := (by fun_prop : Continuous fun φ => β * Real.sin φ ^ 2).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun φ => γ * Real.sin φ ^ 4) volume (-(Real.pi / 2))
      (Real.pi / 2) := (by fun_prop : Continuous fun φ => γ * Real.sin φ ^ 4).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (i1.add i2) i4, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h2, h4, smul_eq_mul]
  ring

/-- `1/√(1 + u) ≤ 1 - u/2 + 3u²/8` for `u ≥ 0`. -/
theorem one_div_sqrt_le {u : ℝ} (hu : 0 ≤ u) : 1 / √(1 + u) ≤ 1 - u / 2 + 3 / 8 * u ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 + u) := ⟨_, rfl⟩
  have h1 : 1 ≤ r := by
    rw [hr]
    exact Real.one_le_sqrt.mpr (by linarith)
  have h2 : r ^ 2 = 1 + u := by rw [hr, Real.sq_sqrt (by linarith)]
  have h3 : u = r ^ 2 - 1 := by linarith
  rw [← hr, div_le_iff₀ (by linarith), h3]
  have h4 : 0 ≤ (r - 1) ^ 3 * (3 * r ^ 2 + 9 * r + 8) := by
    have h5 : 0 ≤ r - 1 := by linarith
    positivity
  linarith

/-- `1/√(1 + u) ≥ 2/c - (1 + u/2)/c²` for `u ≥ 0` and `c > 0`. -/
theorem le_one_div_sqrt {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) :
    2 / c - (1 + u / 2) / c ^ 2 ≤ 1 / √(1 + u) := by
  have h0 : √(1 + u) ≤ 1 + u / 2 := Real.sqrt_one_add_le (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 + u) := ⟨_, rfl⟩
  have h1 : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.mpr (by linarith)
  rw [← hr] at h0 ⊢
  have h2 : 2 / c - (1 + u / 2) / c ^ 2 ≤ 2 / c - r / c ^ 2 :=
    sub_le_sub_left (div_le_div_of_nonneg_right h0 (by positivity)) _
  refine h2.trans ?_
  have h3 : 1 / r - (2 / c - r / c ^ 2) = (r - c) ^ 2 / (r * c ^ 2) := by
    field_simp
    ring
  have h4 : 0 ≤ (r - c) ^ 2 / (r * c ^ 2) := by positivity
  linarith

/-- The bounds for the period integral of the Duffing oscillator. -/
theorem duffing_integral_bounds {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.pi / (1 + 3 / 8 * δ) ≤ (∫ φ in (-(Real.pi / 2))..(Real.pi / 2),
        1 / √(1 + δ * (1 + Real.sin φ ^ 2) / 2)) ∧
      (∫ φ in (-(Real.pi / 2))..(Real.pi / 2), 1 / √(1 + δ * (1 + Real.sin φ ^ 2) / 2))
        ≤ Real.pi * (1 - (3 / 8 * δ - 57 / 256 * δ ^ 2)) := by
  have hu : ∀ φ, 0 ≤ δ * (1 + Real.sin φ ^ 2) / 2 := fun φ => by positivity
  have hpi : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hi : IntervalIntegrable (fun φ => 1 / √(1 + δ * (1 + Real.sin φ ^ 2) / 2)) volume
      (-(Real.pi / 2)) (Real.pi / 2) := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.div (by fun_prop) fun φ =>
      (Real.sqrt_pos.mpr (by linarith [hu φ])).ne'
  have hj : ∀ α β γ : ℝ, IntervalIntegrable
      (fun φ => α + β * Real.sin φ ^ 2 + γ * Real.sin φ ^ 4) volume
      (-(Real.pi / 2)) (Real.pi / 2) := fun α β γ =>
    (by fun_prop : Continuous fun φ => α + β * Real.sin φ ^ 2 + γ * Real.sin φ ^ 4)
      |>.intervalIntegrable _ _
  have hc : 0 < 1 + 3 / 8 * δ := by positivity
  constructor
  · obtain ⟨c, hc'⟩ : ∃ c, c = 1 + 3 / 8 * δ := ⟨_, rfl⟩
    rw [← hc'] at hc ⊢
    have h1 := intervalIntegral.integral_mono_on hpi
      (hj (2 / c - (1 + δ / 4) / c ^ 2) (-(δ / 4 / c ^ 2)) 0) hi fun φ _ => by
        refine le_trans (le_of_eq ?_) (le_one_div_sqrt (hu φ) hc)
        ring
    rw [integral_sin_even] at h1
    refine le_trans (le_of_eq ?_) h1
    have h2 : 2 / c - (1 + δ / 4) / c ^ 2 + -(δ / 4 / c ^ 2) / 2 + 3 / 8 * 0 = 1 / c := by
      field_simp
      rw [hc']
      ring
    rw [h2, mul_one_div]
  · have h1 := intervalIntegral.integral_mono_on hpi hi
      (hj (1 - δ / 4 + 3 / 32 * δ ^ 2) (-(δ / 4) + 3 / 16 * δ ^ 2) (3 / 32 * δ ^ 2)) fun φ _ => by
        refine (one_div_sqrt_le (hu φ)).trans (le_of_eq ?_)
        ring
    rw [integral_sin_even] at h1
    refine h1.trans (le_of_eq ?_)
    ring

/-- The Duffing oscillator as a motion in a potential well. -/
theorem duffing_wellMotion {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 < a) {x v : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (-x t - ε * x t ^ 3) t)
    (h0 : |x 0| = a) (h0' : v 0 = 0) :
    WellMotion 1 univ (fun y => y ^ 2 / 2 + ε * y ^ 4 / 4) (fun y => y + ε * y ^ 3) (-a) a
      (a ^ 2 / 2 + ε * a ^ 4 / 4) x v where
  hm := one_pos
  hab := by linarith
  hJ := isOpen_univ
  sub := subset_univ _
  dU y _ := by
    refine (((hasDerivAt_pow 2 y).div_const 2).add
      (((hasDerivAt_pow 4 y).const_mul ε).div_const 4)).congr_deriv ?_
    norm_num
    ring
  dU' := by fun_prop
  Ua := by ring
  Ub := rfl
  lt y hy := by
    have h1 : y ^ 2 < a ^ 2 := sq_lt_sq' hy.1 hy.2
    have h2 : y ^ 4 ≤ a ^ 4 := by
      have h3 : (y ^ 2) ^ 2 ≤ (a ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg y) h1.le 2
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 hε
    linarith
  da := by
    have h1 : 0 ≤ ε * a ^ 3 := by positivity
    linarith
  db := by positivity
  mem _ := mem_univ _
  dx := hx
  dv t := by
    simp only [one_mul]
    refine (hv t).congr_deriv ?_
    ring
  start := by
    rw [← h0]
    exact ⟨neg_abs_le _, le_abs_self _⟩
  energy := by
    have h1 : x 0 ^ 2 = a ^ 2 := by rw [← h0, sq_abs]
    have h2 : x 0 ^ 4 = a ^ 4 := by
      calc x 0 ^ 4 = (x 0 ^ 2) ^ 2 := by ring
        _ = a ^ 4 := by
          rw [h1]
          ring
    simp only [h0', h1, h2]
    ring

theorem duffing_period_integral {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 < a) :
    ∫ y in (-a)..a, 1 / √(a ^ 2 / 2 + ε * a ^ 4 / 4 - (y ^ 2 / 2 + ε * y ^ 4 / 4))
      = √2 * ∫ φ in (-(Real.pi / 2))..(Real.pi / 2),
          1 / √(1 + ε * a ^ 2 * (1 + Real.sin φ ^ 2) / 2) := by
  have hpi := Real.pi_pos
  have hd : ∀ φ, HasDerivAt (fun φ => a * Real.sin φ) (a * Real.cos φ) φ := fun φ =>
    (Real.hasDerivAt_sin φ).const_mul a
  obtain ⟨-, -, hint⟩ := image_of_deriv_pos (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (by linarith) (fun φ _ => (hd φ).continuousAt.continuousWithinAt) (fun φ _ => hd φ)
    fun φ hφ => mul_pos ha (Real.cos_pos_of_mem_Ioo hφ)
  have hI := hint fun y => 1 / √(a ^ 2 / 2 + ε * a ^ 4 / 4 - (y ^ 2 / 2 + ε * y ^ 4 / 4))
  simp only [Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one] at hI
  rw [hI, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  have h1 := Real.cos_pos_of_mem_Ioo hφ
  have h2 : 0 < 1 + ε * a ^ 2 * (1 + Real.sin φ ^ 2) / 2 := by positivity
  have h3 : a ^ 2 / 2 + ε * a ^ 4 / 4 - ((a * Real.sin φ) ^ 2 / 2 + ε * (a * Real.sin φ) ^ 4 / 4)
      = (a * Real.cos φ) ^ 2 * ((1 + ε * a ^ 2 * (1 + Real.sin φ ^ 2) / 2) / 2) := by
    rw [mul_pow a (Real.cos φ), Real.cos_sq']
    ring
  change a * Real.cos φ * (1 / √(a ^ 2 / 2 + ε * a ^ 4 / 4 -
    ((a * Real.sin φ) ^ 2 / 2 + ε * (a * Real.sin φ) ^ 4 / 4)))
      = √2 * (1 / √(1 + ε * a ^ 2 * (1 + Real.sin φ ^ 2) / 2))
  rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_div h2.le]
  have h4 := Real.sqrt_pos.mpr h2
  have h5 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 + ε * a ^ 2 * (1 + Real.sin φ ^ 2) / 2) := ⟨_, rfl⟩
  rw [← hr] at h4 ⊢
  field_simp

/-- **Proposition (the frequency of the Duffing oscillator), the bounds.** Let `x` solve
`x'' + x + ε x³ = 0` with `x(0) = A`, `x'(0) = 0`, and let `δ = ε A² ≥ 0`. The true frequency `ν`
satisfies `1 + 3/8 δ - 57/256 δ² ≤ ν ≤ 1 + 3/8 δ`. In Lean `ν = 2π/T` with the least positive period
`T` of the solution, and `A ≠ 0`. -/
@[book "prop:kam-lindstedt-duffing"]
theorem lindstedt_duffing_frequency {ε A : ℝ} (hε : 0 ≤ ε) (hA : A ≠ 0) {x v : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (-x t - ε * x t ^ 3) t)
    (h0 : x 0 = A) (h0' : v 0 = 0) :
    ∃ T, 0 < T ∧ Function.Periodic x T ∧ (∀ P, 0 < P → Function.Periodic x P → T ≤ P) ∧
      1 + 3 / 8 * (ε * A ^ 2) - 57 / 256 * (ε * A ^ 2) ^ 2 ≤ 2 * Real.pi / T ∧
      2 * Real.pi / T ≤ 1 + 3 / 8 * (ε * A ^ 2) := by
  have ha : 0 < |A| := abs_pos.mpr hA
  have hw := duffing_wellMotion hε ha hx hv (by rw [h0]) h0'
  have hp := period_closed_orbit hw
  rw [duffing_period_integral hε ha, sq_abs] at hp
  have hδ : 0 ≤ ε * A ^ 2 := by positivity
  obtain ⟨hl, hu⟩ := duffing_integral_bounds hδ
  obtain ⟨δ, hδ'⟩ : ∃ δ, δ = ε * A ^ 2 := ⟨_, rfl⟩
  rw [← hδ'] at hδ hl hu hp ⊢
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ φ in (-(Real.pi / 2))..(Real.pi / 2),
    1 / √(1 + δ * (1 + Real.sin φ ^ 2) / 2) := ⟨_, rfl⟩
  rw [← hJ] at hl hu hp
  have hT : √(2 * 1) * (√2 * J) = 2 * J := by
    rw [mul_one, ← mul_assoc, Real.mul_self_sqrt two_pos.le]
  rw [hT] at hp
  have hJ0 : 0 < J := by linarith [hp.1]
  have hpi := Real.pi_pos
  have hc : 0 < 1 + 3 / 8 * δ := by positivity
  refine ⟨2 * J, hp.1, hp.2.1, hp.2.2, ?_, ?_⟩
  · rw [mul_div_mul_left _ _ two_ne_zero, le_div_iff₀ hJ0]
    obtain ⟨q, hq⟩ : ∃ q, q = 3 / 8 * δ - 57 / 256 * δ ^ 2 := ⟨_, rfl⟩
    rw [add_sub_assoc, ← hq]
    rw [← hq] at hu
    rcases le_total 0 (1 + q) with h1 | h1
    · calc (1 + q) * J ≤ (1 + q) * (Real.pi * (1 - q)) := mul_le_mul_of_nonneg_left hu h1
        _ = Real.pi - Real.pi * q ^ 2 := by ring
        _ ≤ Real.pi := sub_le_self _ (by positivity)
    · exact (mul_nonpos_of_nonpos_of_nonneg h1 hJ0.le).trans hpi.le
  · rw [mul_div_mul_left _ _ two_ne_zero, div_le_iff₀ hJ0, mul_comm]
    exact (div_le_iff₀ hc).mp hl

end DuffingPeriod

end

section

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### Definitions -/

section Definitions

variable {n : ℕ}

/-- The mean `(2π)⁻ⁿ ∫ g(φ, J) dφ` of `g` over the torus, taken on the box `[0, 2π]ⁿ`. -/
@[book "def:kam-averaging-principle"]
noncomputable def torusMean {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (Fin n → ℝ) × F → F) (J : F) : F :=
  ((2 * Real.pi) ^ n)⁻¹ • ∫ φ in angleBox n, g (φ, J)

/-- **Definition (averaging principle).** The motion of the system `φ' = ν(I) + ε f(φ, I)`,
`I' = ε g(φ, I)` on `Tⁿ × D` on a set `S` of times. In Lean a function of the angles is a function
on `ℝⁿ`. -/
@[book "def:kam-averaging-principle"]
def IsPerturbedMotion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ν : F → Fin n → ℝ) (f : (Fin n → ℝ) × F → Fin n → ℝ) (g : (Fin n → ℝ) × F → F) (D : Set F)
    (ε : ℝ) (S : Set ℝ) (φ : ℝ → Fin n → ℝ) (I : ℝ → F) : Prop :=
  ∀ t ∈ S, I t ∈ D ∧ HasDerivAt φ (ν (I t) + ε • f (φ t, I t)) t ∧
    HasDerivAt I (ε • g (φ t, I t)) t

/-- **Definition (averaging principle).** The averaged equation `J' = ε ḡ(J)`, by which the
principle replaces the equation `I' = ε g(φ, I)`. -/
@[book "def:kam-averaging-principle"]
def IsAveragedMotion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (Fin n → ℝ) × F → F) (D : Set F) (ε : ℝ) (S : Set ℝ) (J : ℝ → F) : Prop :=
  ∀ t ∈ S, J t ∈ D ∧ HasDerivAt J (ε • torusMean g (J t)) t

/-- **Definition (Kolmogorov nondegeneracy condition).** The determinant of the matrix of the second
derivatives of `H₀(I)` is not zero at each point of `D`. -/
@[book "def:kam-nondegenerate"]
def IsKolmogorovNondegenerate (H₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ I ∈ D, (Matrix.of fun i j => fderiv ℝ (fderiv ℝ H₀) I (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)).det ≠ 0

end Definitions

/-! ### The kicked rotor -/

section Rotor

/-- **Definition (kicked rotor).** A motion `(q, p)` of the kicked rotor with the kick strength
`K`. The Hamiltonian function `p²/2 + K cos q ∑ δ(t - m)` stands for the rule that the book gives
in words: between the kicks, which are at the integers, `p` is constant and `q` grows at the rate
`p`, and at each kick `p` jumps by `K sin q`. In Lean `q` is a real number and not an angle, and the
jump is the difference of the limits of `p` from the right and from the left. -/
@[book "def:kam-kicked-rotor"]
structure IsKickedRotor (K : ℝ) (q p : ℝ → ℝ) : Prop where
  /-- The angle does not jump. -/
  cont : Continuous q
  /-- Between the kicks `q' = p`. -/
  deriv_q : ∀ m : ℤ, ∀ t ∈ Ioo (m : ℝ) (m + 1), HasDerivAt q (p t) t
  /-- Between the kicks `p' = 0`. -/
  deriv_p : ∀ m : ℤ, ∀ t ∈ Ioo (m : ℝ) (m + 1), HasDerivAt p 0 t
  /-- At a kick `p` jumps by `K sin q`. -/
  kick : ∀ m : ℤ, ∃ a, Tendsto p (𝓝[<] (m : ℝ)) (𝓝 a) ∧
    Tendsto p (𝓝[>] (m : ℝ)) (𝓝 (a + K * Real.sin (q m)))

/-- The map of the kicked rotor `p' = p + K sin q`, `q' = q + p'` from the state immediately before
a kick to the state immediately before the next one. -/
@[book "def:kam-kicked-rotor"]
noncomputable def rotorMap (K : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 + (x.2 + K * Real.sin x.1), x.2 + K * Real.sin x.1)

/-- The states of the kicked rotor immediately before the kicks follow the rotor map. -/
theorem IsKickedRotor.map_eq {K : ℝ} {q p : ℝ → ℝ} (h : IsKickedRotor K q p) (m : ℤ) {a a' : ℝ}
    (ha : Tendsto p (𝓝[<] (m : ℝ)) (𝓝 a)) (ha' : Tendsto p (𝓝[<] ((m : ℝ) + 1)) (𝓝 a')) :
    (q (m + 1), a') = rotorMap K (q m, a) := by
  have hlt : (m : ℝ) < m + 1 := lt_add_one _
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope q p hlt h.cont.continuousOn (h.deriv_q m)
  have hp : ∀ t ∈ Ioo (m : ℝ) (m + 1), p t = p c := fun t ht =>
    eq_of_hasDerivAt_zero isOpen_Ioo isPreconnected_Ioo (h.deriv_p m) ht hc
  obtain ⟨b, hb, hb'⟩ := h.kick m
  have h1 : b = a := tendsto_nhds_unique hb ha
  have h2 : Tendsto p (𝓝[>] (m : ℝ)) (𝓝 (p c)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with t ht using (hp t ht).symm
  have h3 : Tendsto p (𝓝[<] ((m : ℝ) + 1)) (𝓝 (p c)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hlt] with t ht using (hp t ht).symm
  have h4 : p c = a + K * Real.sin (q m) := by
    rw [← h1]
    exact tendsto_nhds_unique h2 hb'
  have h5 : a' = p c := tendsto_nhds_unique ha' h3
  rw [add_sub_cancel_left, div_one] at hc'
  refine Prod.ext ?_ ?_
  · change q (m + 1) = q m + (a + K * Real.sin (q m))
    linarith
  · change a' = a + K * Real.sin (q m)
    rw [h5, h4]

theorem hasFDerivAt_rotorMap (K : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (rotorMap K)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + (ContinuousLinearMap.snd ℝ ℝ ℝ +
          (K * Real.cos x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ +
          (K * Real.cos x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) x := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => K * Real.sin x.1)
      ((K * Real.cos x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
    have h2 : HasDerivAt (fun s => K * Real.sin s) (K * Real.cos x.1) x.1 :=
      (Real.hasDerivAt_sin x.1).const_mul K
    exact h2.comp_hasFDerivAt x hasFDerivAt_fst
  have h3 := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).add h1
  exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).add h3).prodMk h3

/-- **Proposition (area is preserved), claim 1.** The map of the kicked rotor has the determinant
`1` at each point. -/
@[book "prop:kam-section-area"]
theorem det_rotorMap (K : ℝ) (x : ℝ × ℝ) :
    DifferentiableAt ℝ (rotorMap K) x ∧
      LinearMap.det (fderiv ℝ (rotorMap K) x : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 1 := by
  have h := hasFDerivAt_rotorMap K x
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

end Rotor

/-! ### Return maps -/

section Return

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem IsFlowOn.restrict {X : ℝ × Z → Z} {P W : Set Z} {s t : ℝ} {Φ : ℝ → Z → Z}
    (h : IsFlowOn X P s t W Φ) {r : ℝ} (hr : r ∈ uIcc s t) : IsFlowOn X P s r W Φ := by
  have hsub : uIcc s r ⊆ uIcc s t := uIcc_subset_uIcc left_mem_uIcc hr
  exact ⟨h.isOpen, h.start, fun z hz τ hτ => h.mem z hz τ (hsub hτ),
    fun z hz τ hτ => (h.deriv z hz τ (hsub hτ)).mono hsub⟩

/-- The flow of an autonomous field is differentiable in the start and the time together. -/
theorem IsFlowOn.differentiableAt_joint [CompleteSpace Z] {X : Z → Z} {P W : Set Z} {T₁ : ℝ}
    {Φ : ℝ → Z → Z} (hP : IsOpen P) (hX : ContDiffOn ℝ 1 X P)
    (h : IsFlowOn (fun p : ℝ × Z => X p.2) P 0 T₁ W Φ) {r : ℝ} (hr : r ∈ Ioo 0 T₁) {z : Z}
    (hz : z ∈ W) : DifferentiableAt ℝ (fun p : Z × ℝ => Φ p.2 p.1) (z, r) := by
  have hT : uIcc 0 T₁ = Icc 0 T₁ := uIcc_of_le (hr.1.trans hr.2).le
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hmap : ∀ T ∈ Ioo 0 T₁, ∀ τ ∈ uIcc (0 : ℝ) 1, τ * T ∈ uIcc 0 T₁ := fun T hT' τ hτ => by
    rw [h01] at hτ
    rw [hT]
    exact ⟨mul_nonneg hτ.1 hT'.1.le,
      (mul_le_of_le_one_left hT'.1.le hτ.2).trans hT'.2.le⟩
  have hO : IsOpen (univ ×ˢ (P ×ˢ univ) : Set (ℝ × (Z × ℝ))) :=
    isOpen_univ.prod (hP.prod isOpen_univ)
  have hV : ContDiffOn ℝ 1 (fun p : ℝ × (Z × ℝ) => (p.2.2 • X p.2.1, (0 : ℝ)))
      (univ ×ˢ (P ×ˢ univ)) := by
    have h1 : ContDiffOn ℝ 1 (fun p : ℝ × (Z × ℝ) => p.2.2) (univ ×ˢ (P ×ˢ univ)) :=
      (contDiff_snd.comp contDiff_snd).contDiffOn
    have h2 : ContDiffOn ℝ 1 (fun p : ℝ × (Z × ℝ) => X p.2.1) (univ ×ˢ (P ×ˢ univ)) :=
      hX.comp (g := X) (f := fun p : ℝ × (Z × ℝ) => p.2.1)
        (contDiff_fst.comp contDiff_snd).contDiffOn fun p hp => hp.2.1
    exact (h1.smul h2).prodMk contDiffOn_const
  have hW : W ×ˢ Ioo 0 T₁ ∈ 𝓝 (z, r) := (h.isOpen.prod isOpen_Ioo).mem_nhds ⟨hz, hr⟩
  have hstart : ∀ p ∈ W ×ˢ Ioo 0 T₁, (Φ ((0 : ℝ) * p.2) p.1, p.2) = p := fun p hp => by
    refine Prod.ext ?_ rfl
    change Φ (0 * p.2) p.1 = p.1
    rw [zero_mul]
    exact h.start _ hp.1
  have hder : ∀ p ∈ W ×ˢ Ioo 0 T₁, ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivWithinAt
      (fun s => (Φ (s * p.2) p.1, p.2)) (p.2 • X (Φ (τ * p.2) p.1), (0 : ℝ)) (uIcc 0 1) τ :=
    fun p hp τ hτ => by
      have h1 : HasDerivWithinAt (fun s => s * p.2) p.2 (uIcc 0 1) τ := by
        simpa using (hasDerivWithinAt_id τ (uIcc (0 : ℝ) 1)).mul_const p.2
      have h2 : HasDerivWithinAt (fun s => Φ (s * p.2) p.1) (p.2 • X (Φ (τ * p.2) p.1))
          (uIcc 0 1) τ :=
        HasDerivWithinAt.scomp τ (h.deriv p.1 hp.1 _ (hmap p.2 hp.2 τ hτ)) h1
          fun s hs => hmap p.2 hp.2 s hs
      exact h2.prodMk (hasDerivWithinAt_const τ _ p.2)
  obtain ⟨Y, -, -, hY⟩ := hasFDerivAt_flow (E := Z × ℝ) (s := 0) (t := 1) hO hV
    (Φ := fun τ p => (Φ (τ * p.2) p.1, p.2)) hW hstart
    (fun τ hτ => ⟨mem_univ _, h.mem z hz _ (hmap r hr τ hτ), mem_univ _⟩) hder
  have h1 := (hY 1 right_mem_uIcc).differentiableAt.fst
  simp only [one_mul] at h1
  exact h1

variable [FiniteDimensional ℝ Z] {P W : Set Z} (σ : SymplecticForm P) {H : Z → ℝ} {T₁ : ℝ}
  {Φ : ℝ → Z → Z}

omit [FiniteDimensional ℝ Z] in
theorem SymplecticForm.form_field_self {z : Z} (hz : z ∈ P) (H : Z → ℝ) :
    σ.form z (σ.field H z) (σ.field H z) = 0 := by
  linarith [σ.skew z hz (σ.field H z) (σ.field H z)]

/-- The energy is constant along the flow. -/
theorem SymplecticForm.energy_flow (hH : ContDiffOn ℝ ∞ H P)
    (h : IsFlowOn (fun p : ℝ × Z => σ.field H p.2) P 0 T₁ W Φ) {r : ℝ} (hr : r ∈ Icc 0 T₁)
    {z : Z} (hz : z ∈ W) : H (Φ r z) = H z := by
  have hT : uIcc 0 T₁ = Icc 0 T₁ := uIcc_of_le (hr.1.trans hr.2)
  have hd : ∀ τ ∈ Icc 0 T₁, HasDerivWithinAt (fun s => H (Φ s z)) 0 (Icc 0 T₁) τ := fun τ hτ => by
    have hτ' : τ ∈ uIcc 0 T₁ := by rwa [hT]
    have h1 := h.deriv z hz τ hτ'
    rw [hT] at h1
    have h2 := ((hH.differentiableOn (by simp)).differentiableAt
      (σ.isOpen.mem_nhds (h.mem z hz τ hτ'))).hasFDerivAt.comp_hasDerivWithinAt τ h1
    rw [← σ.form_field (h.mem z hz τ hτ'), σ.form_field_self (h.mem z hz τ hτ')] at h2
    exact h2
  have h3 := constant_of_has_deriv_right_zero (fun τ hτ => (hd τ hτ).continuousWithinAt)
    (fun τ hτ => (hd τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hτ)) r hr
  rw [h3, h.start z hz]

/-- Let `x ↦ s(x)` be a family of states of the same energy, and let `T(x)` be a time. The map from
`s(x)` to the state at the time `T(x)` preserves the form on the family. -/
theorem SymplecticForm.form_return {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hH : ContDiffOn ℝ ∞ H P) (h : IsFlowOn (fun p : ℝ × Z => σ.field H p.2) P 0 T₁ W Φ)
    {s : U → Z} {T : U → ℝ} {x : U} (hs : DifferentiableAt ℝ s x) (hT : DifferentiableAt ℝ T x)
    (hsW : s x ∈ W) (hTx : T x ∈ Ioo 0 T₁) {E : ℝ} (hE : ∀ᶠ y in 𝓝 x, H (s y) = E) :
    DifferentiableAt ℝ (fun y => Φ (T y) (s y)) x ∧ ∀ u v,
      σ.form (Φ (T x) (s x)) (fderiv ℝ (fun y => Φ (T y) (s y)) x u)
          (fderiv ℝ (fun y => Φ (T y) (s y)) x v)
        = σ.form (s x) (fderiv ℝ s x u) (fderiv ℝ s x v) := by
  have : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  obtain ⟨z, hz⟩ : ∃ z, z = s x := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = T x := ⟨_, rfl⟩
  have hsW' : z ∈ W := hz ▸ hsW
  have hr' : r ∈ Ioo 0 T₁ := hr ▸ hTx
  have huT : uIcc 0 T₁ = Icc 0 T₁ := uIcc_of_le (hr'.1.trans hr'.2).le
  have hru : r ∈ uIcc 0 T₁ := by
    rw [huT]
    exact ⟨hr'.1.le, hr'.2.le⟩
  have hzP : z ∈ P := by
    have h1 := h.mem z hsW' 0 left_mem_uIcc
    rwa [h.start z hsW'] at h1
  have hyP : Φ r z ∈ P := h.mem z hsW' r hru
  have hX : ContDiffOn ℝ 1 (σ.field H) P := (σ.contDiffOn_field_slice hH).of_le (by simp)
  have hG := (h.differentiableAt_joint σ.isOpen hX hr' hsW').hasFDerivAt
  obtain ⟨L, hL⟩ : ∃ L, L = fderiv ℝ (fun p : Z × ℝ => Φ p.2 p.1) (z, r) := ⟨_, rfl⟩
  rw [← hL] at hG
  -- the two partial derivatives
  have hD : HasFDerivAt (Φ r) (L.comp (ContinuousLinearMap.inl ℝ Z ℝ)) z :=
    HasFDerivAt.comp (g := fun p : Z × ℝ => Φ p.2 p.1) (f := fun w => (w, r)) z hG
      (hasFDerivAt_prodMk_left z r)
  have hL2 : L (0, 1) = σ.field H (Φ r z) := by
    have h1 : HasDerivAt (fun t => (z, t)) ((0 : Z), (1 : ℝ)) r :=
      (hasDerivAt_const r z).prodMk (hasDerivAt_id r)
    have h2 : HasDerivAt (fun t => Φ t z) (L (0, 1)) r := HasFDerivAt.comp_hasDerivAt
      (l := fun p : Z × ℝ => Φ p.2 p.1) (f := fun t => (z, t)) r hG h1
    have h3 := h.deriv z hsW' r hru
    rw [huT] at h3
    exact h2.unique (h3.hasDerivAt (Icc_mem_nhds hr'.1 hr'.2))
  -- the flow at the fixed time `r` preserves the form
  have hflow : ∀ a b, σ.form (Φ r z) (L (a, 0)) (L (b, 0)) = σ.form z a b := fun a b => by
    have h1 := (liouville_form σ (H := fun p => H p.2)
      (hH.comp contDiffOn_snd fun p hp => hp.2) (h.restrict hru) hsW').2 a b
    rw [hD.fderiv] at h1
    exact h1
  -- the energy
  have hdH : ∀ w ∈ P, HasFDerivAt H (fderiv ℝ H w) w := fun w hw =>
    ((hH.differentiableOn (by simp)).differentiableAt (σ.isOpen.mem_nhds hw)).hasFDerivAt
  have hE1 : ∀ a, fderiv ℝ H (Φ r z) (L (a, 0)) = fderiv ℝ H z a := fun a => by
    have h1 : HasFDerivAt (fun w => H (Φ r w))
        ((fderiv ℝ H (Φ r z)).comp (L.comp (ContinuousLinearMap.inl ℝ Z ℝ))) z :=
      HasFDerivAt.comp (g := H) z (hdH _ hyP) hD
    have h2 : (fun w => H (Φ r w)) =ᶠ[𝓝 z] H := by
      filter_upwards [h.isOpen.mem_nhds hsW'] with w hw
      exact σ.energy_flow hH h ⟨hr'.1.le, hr'.2.le⟩ hw
    have h3 := h1.unique ((hdH z hzP).congr_of_eventuallyEq h2)
    exact congrArg (fun l : Z →L[ℝ] ℝ => l a) h3
  have hs' : HasFDerivAt s (fderiv ℝ s x) x := hs.hasFDerivAt
  have hE2 : ∀ u, fderiv ℝ H z (fderiv ℝ s x u) = 0 := fun u => by
    have h1 : HasFDerivAt (fun y => H (s y)) ((fderiv ℝ H z).comp (fderiv ℝ s x)) x :=
      HasFDerivAt.comp (g := H) x (hz ▸ hdH z hzP) hs'
    have h2 : HasFDerivAt (fun y => H (s y)) (0 : U →L[ℝ] ℝ) x :=
      (hasFDerivAt_const E x).congr_of_eventuallyEq hE
    exact congrArg (fun l : U →L[ℝ] ℝ => l u) (h1.unique h2)
  -- the derivative of the map
  have hF : HasFDerivAt (fun y => Φ (T y) (s y))
      (L.comp ((fderiv ℝ s x).prod (fderiv ℝ T x))) x := by
    have h1 : HasFDerivAt (fun y => (s y, T y)) ((fderiv ℝ s x).prod (fderiv ℝ T x)) x :=
      hs'.prodMk hT.hasFDerivAt
    rw [hz, hr] at hG
    exact HasFDerivAt.comp (g := fun p : Z × ℝ => Φ p.2 p.1) (f := fun y => (s y, T y)) x hG h1
  refine ⟨hF.differentiableAt, fun u v => ?_⟩
  have hF' : ∀ u, fderiv ℝ (fun y => Φ (T y) (s y)) x u
      = L (fderiv ℝ s x u, 0) + fderiv ℝ T x u • σ.field H (Φ r z) := fun u => by
    rw [hF.fderiv, ← hL2, ← map_smul, ← map_add]
    change L (fderiv ℝ s x u, fderiv ℝ T x u) = _
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  have hc1 : ∀ v, σ.form (Φ r z) (σ.field H (Φ r z)) (L (fderiv ℝ s x v, 0)) = 0 := fun v => by
    rw [σ.form_field hyP, hE1, hE2]
  have hc2 : ∀ u, σ.form (Φ r z) (L (fderiv ℝ s x u, 0)) (σ.field H (Φ r z)) = 0 := fun u => by
    rw [σ.skew _ hyP, hc1, neg_zero]
  rw [hF' u, hF' v, ← hz, ← hr]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hc1, hc2, hflow,
    σ.form_field_self hyP, mul_zero, add_zero]

end Return

section Section

variable {n : ℕ}

/-- **Proposition (area is preserved), claim 2.** Let `H(q, p, t)` have the period `T` in `t`. The
map that sends the state at the time `0` to the state at the time `T` preserves `∑ dq^k ∧ dp_k`.
In Lean this is stated for any number `n` of degrees of freedom, and the period is not needed for
the claim: it only makes the map the same from each period to the next. The flow is given on an open
set `W` of starts. That the map is differentiable is a part of the claim. -/
@[book "prop:kam-section-area"]
theorem period_map_form {P W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hP : IsOpen P) {H : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ}
    (hH : ContDiffOn ℝ ∞ H (univ ×ˢ P)) {T : ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (h : IsFlowOn (fun p => (euclidSpace P hP).field (fun w => H (p.1, w)) p.2) P 0 T W Φ)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ∈ W) :
    DifferentiableAt ℝ (Φ T) z ∧ ∀ a b,
      euclidForm n (fderiv ℝ (Φ T) z a) (fderiv ℝ (Φ T) z b) = euclidForm n a b :=
  liouville_form (euclidSpace P hP) hH h hz

/-- On a surface `q² = c` with the coordinates `x = (q¹, p₁)` the form is `dq¹ ∧ dp₁`. -/
theorem euclidForm_section {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    {R : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ} {c : ℝ} (hf : DifferentiableAt ℝ f x)
    (h : ∀ᶠ y in 𝓝 x, ((f y).1 0, (f y).2 0) = R y ∧ (f y).1 1 = c) :
    DifferentiableAt ℝ R x ∧ ∀ u v, euclidForm 2 (fderiv ℝ f x u) (fderiv ℝ f x v)
      = (fderiv ℝ R x u).1 * (fderiv ℝ R x v).2 - (fderiv ℝ R x u).2 * (fderiv ℝ R x v).1 := by
  have hf' := hf.hasFDerivAt
  have h1 : ∀ i, HasFDerivAt (fun y => (f y).1 i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ f x))) x := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt.comp x hf'
  have h2 : ∀ i, HasFDerivAt (fun y => (f y).2 i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ f x))) x := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt.comp x hf'
  have h3 : ∀ u, (fderiv ℝ f x u).1 1 = 0 := fun u => by
    have h4 : HasFDerivAt (fun y => (f y).1 1) (0 : ℝ × ℝ →L[ℝ] ℝ) x :=
      (hasFDerivAt_const c x).congr_of_eventuallyEq (h.mono fun y hy => hy.2)
    exact congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l u) ((h1 1).unique h4)
  have h5 := ((h1 0).prodMk (h2 0)).congr_of_eventuallyEq
    (h.mono fun y hy => hy.1.symm : R =ᶠ[𝓝 x] fun y => ((f y).1 0, (f y).2 0))
  refine ⟨h5.differentiableAt, fun u v => ?_⟩
  have h6 : ∀ u, fderiv ℝ R x u = ((fderiv ℝ f x u).1 0, (fderiv ℝ f x u).2 0) := fun u => by
    rw [h5.fderiv]
    rfl
  rw [h6 u, h6 v, euclidForm_apply]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, h3, RCLike.inner_apply, conj_trivial]
  ring

/-- **Proposition (area is preserved), claim 3.** Let `H(q, p)` have two degrees of freedom. On the
surface `q² = c`, `H = E` use the coordinates `x = (q¹, p₁)`. The return map `R` of the flow to this
surface preserves `dq¹ ∧ dp₁`, where it is defined.

In Lean: `s(x)` is the point of the surface with the coordinates `x`, and `T(x)` is the time of the
return. Both are given near a point and differentiable there. By the implicit function theorem this
is so at points with `∂H/∂p₂ > 0`. The equation `Φ(T(x), s(x)) = s(R(x))` for the return enters only
through the coordinates `q¹`, `p₁` and `q²`. That `R` is differentiable is a part of the claim, and
the last claim says that its determinant is `1`.

Partial: That the coordinates `s(x)` on the surface and the return time `T(x)` exist and are
differentiable at points with `∂H/∂p₂ > 0` is left out. -/
@[book "prop:kam-section-area"]
theorem return_map_area {P W : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hP : IsOpen P) {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContDiffOn ℝ ∞ H P) {T₁ : ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (h : IsFlowOn (fun p : ℝ × _ => (euclidSpace P hP).field H p.2) P 0 T₁ W Φ) {c E : ℝ}
    {s : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {T : ℝ × ℝ → ℝ}
    {R : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ} (hs : DifferentiableAt ℝ s x) (hT : DifferentiableAt ℝ T x)
    (hsW : s x ∈ W) (hTx : T x ∈ Ioo 0 T₁)
    (hsurf : ∀ᶠ y in 𝓝 x, ((s y).1 0, (s y).2 0) = y ∧ (s y).1 1 = c ∧ H (s y) = E)
    (hret : ∀ᶠ y in 𝓝 x, ((Φ (T y) (s y)).1 0, (Φ (T y) (s y)).2 0) = R y ∧
      (Φ (T y) (s y)).1 1 = c) :
    DifferentiableAt ℝ R x ∧ (∀ u v,
      (fderiv ℝ R x u).1 * (fderiv ℝ R x v).2 - (fderiv ℝ R x u).2 * (fderiv ℝ R x v).1
        = u.1 * v.2 - u.2 * v.1) ∧
      LinearMap.det (fderiv ℝ R x : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 1 := by
  obtain ⟨h1, h2⟩ := (euclidSpace P hP).form_return hH h hs hT hsW hTx
    (hsurf.mono fun y hy => hy.2.2)
  obtain ⟨h3, h4⟩ := euclidForm_section h1 hret
  obtain ⟨-, h5⟩ := euclidForm_section (R := fun y => y) hs
    (hsurf.mono fun y hy => ⟨hy.1, hy.2.1⟩)
  have h6 : ∀ u v : ℝ × ℝ,
      (fderiv ℝ R x u).1 * (fderiv ℝ R x v).2 - (fderiv ℝ R x u).2 * (fderiv ℝ R x v).1
        = u.1 * v.2 - u.2 * v.1 := fun u v => by
    have h7 : euclidForm 2 (fderiv ℝ (fun y => Φ (T y) (s y)) x u)
        (fderiv ℝ (fun y => Φ (T y) (s y)) x v) = euclidForm 2 (fderiv ℝ s x u) (fderiv ℝ s x v) :=
      h2 u v
    rw [← h4, h7, h5, fderiv_fun_id]
    rfl
  refine ⟨h3, h6, ?_⟩
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  have h7 := h6 (1, 0) (0, 1)
  simp only [mul_one, mul_zero, sub_zero] at h7
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, ContinuousLinearMap.coe_coe, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linarith

end Section

end

section

open Filter MeasureTheory Set Topology
open scoped ContDiff

section Adiabatic

/-- The motions of `H(q, p, ε t)` for `0 ≤ t ≤ s`, in Lean with the parameter as the first
variable: `q' = ∂H/∂p`, `p' = -∂H/∂q` at `τ = ε t`. -/
def IsSlowMotion (H : ℝ × (ℝ × ℝ) → ℝ) (ε s : ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  ∀ t ∈ Icc 0 s, HasDerivWithinAt z (fderiv ℝ (fun w => H (ε * t, w)) (z t) (0, 1),
    -fderiv ℝ (fun w => H (ε * t, w)) (z t) (1, 0)) (Icc 0 s) t

/-- **Definition (adiabatic invariant).** The function `A(q, p, τ)` is an adiabatic invariant of
`H(q, p, ε t)` if for each `κ > 0` there is an `ε₀ > 0` such that for `0 < ε < ε₀` the solutions
considered satisfy `|A(q(t), p(t), ε t) - A(q(0), p(0), 0)| < κ` for `0 ≤ t ≤ 1/ε`. In Lean the
solutions considered are those with a start in the set `K`. -/
@[book "def:kam-adiabatic-invariant"]
def IsAdiabaticInvariant (H A : ℝ × (ℝ × ℝ) → ℝ) (K : Set (ℝ × ℝ)) : Prop :=
  ∀ κ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ z, IsSlowMotion H ε (1 / ε) z → z 0 ∈ K →
    ∀ t ∈ Icc 0 (1 / ε), |A (ε * t, z t) - A (0, z 0)| < κ

/-- The form `dq ∧ dp` on the plane. -/
def areaForm (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The values `(τ, φ, I)` with `τ ∈ S` and `a < I < b`. -/
def angleRegion (S : Set ℝ) (a b : ℝ) : Set (ℝ × (ℝ × ℝ)) := S ×ˢ (univ ×ˢ Ioo a b)

/-- Action-angle variables `(φ, I)` of the systems `H(q, p, τ)` with one degree of freedom, for `τ`
in the open set `S ⊇ [0, 1]` and `a < I < b`: the map `Ψ(τ, φ, I) = (q, p)` is smooth and has the
period `2π` in `φ`, it preserves areas for each `τ`, the integral `∮ p dq` over the closed orbit is
`2π I`, the energy is a function `h(τ, I)`, and the frequency `ν = ∂h/∂I` is positive. -/
structure SlowActionAngle (H : ℝ × (ℝ × ℝ) → ℝ) (S : Set ℝ) (a b : ℝ) (Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ)
    (h ν : ℝ × ℝ → ℝ) : Prop where
  isOpen : IsOpen S
  sub : Icc 0 1 ⊆ S
  smooth : ContDiffOn ℝ ∞ Ψ (angleRegion S a b)
  periodic : ∀ p ∈ angleRegion S a b, Ψ (p + (0, (2 * Real.pi, 0))) = Ψ p
  canonical : ∀ p ∈ angleRegion S a b,
    areaForm (fderiv ℝ Ψ p (0, (1, 0))) (fderiv ℝ Ψ p (0, (0, 1))) = 1
  area : ∀ τ ∈ S, ∀ I ∈ Ioo a b, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    (Ψ (τ, (φ, I))).2 * (fderiv ℝ Ψ (τ, (φ, I)) (0, (1, 0))).1 = 2 * Real.pi * I
  diff : ∀ p ∈ angleRegion S a b, DifferentiableAt ℝ (fun w => H (p.1, w)) (Ψ p)
  energy : ∀ p ∈ angleRegion S a b, H (p.1, Ψ p) = h (p.1, p.2.2)
  freq : ∀ τ ∈ S, ∀ I ∈ Ioo a b, HasDerivAt (fun J => h (τ, J)) (ν (τ, I)) I
  freq_smooth : ContDiffOn ℝ ∞ ν (S ×ˢ Ioo a b)
  freq_pos : ∀ τ ∈ S, ∀ I ∈ Ioo a b, 0 < ν (τ, I)

variable {H : ℝ × (ℝ × ℝ) → ℝ} {S : Set ℝ} {a b : ℝ} {Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ} {h ν : ℝ × ℝ → ℝ}

theorem isOpen_angleRegion (hS : IsOpen S) : IsOpen (angleRegion S a b) :=
  hS.prod (isOpen_univ.prod isOpen_Ioo)

theorem add_mem_angleRegion {p : ℝ × (ℝ × ℝ)} (hp : p ∈ angleRegion S a b) (c : ℝ) :
    p + (0, (c, 0)) ∈ angleRegion S a b := by
  refine ⟨?_, mem_univ _, ?_⟩
  · change p.1 + 0 ∈ S
    rw [add_zero]
    exact hp.1
  · change p.2.2 + 0 ∈ Ioo a b
    rw [add_zero]
    exact hp.2.2

/-- The derivative of a function with a period on an open set has the same period. -/
theorem fderiv_add_period {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hS : IsOpen S)
    {f : ℝ × (ℝ × ℝ) → F} {c : ℝ}
    (hf : ∀ p ∈ angleRegion S a b, f (p + (0, (c, 0))) = f p) {p : ℝ × (ℝ × ℝ)}
    (hp : p ∈ angleRegion S a b) : fderiv ℝ f (p + (0, (c, 0))) = fderiv ℝ f p := by
  rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := f) (0, (c, 0))]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(isOpen_angleRegion hS).mem_nhds hp] with x hx using hf x hx

/-- A continuous function with the period `2π` in the angle is bounded on `[0, 1] × ℝ × [c, d]`. -/
theorem exists_bound_of_period (hsub : Icc 0 1 ⊆ S) {f : ℝ × (ℝ × ℝ) → ℝ}
    (hc : ContinuousOn f (angleRegion S a b))
    (hf : ∀ p ∈ angleRegion S a b, f (p + (0, (2 * Real.pi, 0))) = f p) {c d : ℝ} (hac : a < c)
    (hdb : d < b) : ∃ B > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ φ, ∀ I ∈ Icc c d, |f (τ, (φ, I))| ≤ B := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc c d)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hI : ∀ I ∈ Icc c d, I ∈ Ioo a b := fun I hI => ⟨hac.trans_le hI.1, hI.2.trans_lt hdb⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (hc.mono fun p hp => ⟨hsub hp.1, mem_univ _, hI _ hp.2.2⟩)
  refine ⟨max B 1, lt_max_of_lt_right one_pos, fun τ hτ φ I hIc => ?_⟩
  have hper : Function.Periodic (fun θ => f (τ, (θ, I))) (2 * Real.pi) := fun θ => by
    have h1 := hf (τ, (θ, I)) ⟨hsub hτ, mem_univ _, hI I hIc⟩
    rw [show ((τ, (θ, I)) : ℝ × (ℝ × ℝ)) + (0, (2 * Real.pi, 0)) = (τ, (θ + 2 * Real.pi, I)) by
      simp] at h1
    exact h1
  obtain ⟨θ, hθ, hθ'⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos φ
  have h1 : f (τ, (φ, I)) = f (τ, (θ, I)) := hθ'
  rw [h1]
  exact (hB (τ, (θ, I)) ⟨hτ, Ico_subset_Icc_self hθ, hIc⟩).trans (le_max_left _ _)

/-- The function `g` in the equation `I' = ε g(τ, φ, I)` of the action. -/
noncomputable def actionRate (Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ :=
  -areaForm (fderiv ℝ Ψ p (0, (1, 0))) (fderiv ℝ Ψ p (1, (0, 0)))

/-- The function `f` in the equation `φ' = ν(τ, I) + ε f(τ, φ, I)` of the angle. -/
noncomputable def angleRate (Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ :=
  -areaForm (fderiv ℝ Ψ p (1, (0, 0))) (fderiv ℝ Ψ p (0, (0, 1)))

theorem contDiffOn_areaForm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {O : Set X}
    {u v : X → ℝ × ℝ} (hu : ContDiffOn ℝ ∞ u O) (hv : ContDiffOn ℝ ∞ v O) :
    ContDiffOn ℝ ∞ (fun x => -areaForm (u x) (v x)) O := by
  have h1 : ContDiffOn ℝ ∞ (fun x => (u x).1) O := contDiff_fst.comp_contDiffOn hu
  have h2 : ContDiffOn ℝ ∞ (fun x => (u x).2) O := contDiff_snd.comp_contDiffOn hu
  have h3 : ContDiffOn ℝ ∞ (fun x => (v x).1) O := contDiff_fst.comp_contDiffOn hv
  have h4 : ContDiffOn ℝ ∞ (fun x => (v x).2) O := contDiff_snd.comp_contDiffOn hv
  exact ((h1.mul h4).sub (h2.mul h3)).neg

namespace SlowActionAngle

theorem contDiffOn_dir (A : SlowActionAngle H S a b Ψ h ν) (e : ℝ × (ℝ × ℝ)) :
    ContDiffOn ℝ ∞ (fun p => fderiv ℝ Ψ p e) (angleRegion S a b) :=
  (A.smooth.fderiv_of_isOpen (isOpen_angleRegion A.isOpen) (m := ∞) (by simp)).clm_apply
    contDiffOn_const

theorem contDiffOn_actionRate (A : SlowActionAngle H S a b Ψ h ν) :
    ContDiffOn ℝ ∞ (actionRate Ψ) (angleRegion S a b) :=
  contDiffOn_areaForm (A.contDiffOn_dir _) (A.contDiffOn_dir _)

theorem contDiffOn_angleRate (A : SlowActionAngle H S a b Ψ h ν) :
    ContDiffOn ℝ ∞ (angleRate Ψ) (angleRegion S a b) :=
  contDiffOn_areaForm (A.contDiffOn_dir _) (A.contDiffOn_dir _)

theorem contDiffOn_freq (A : SlowActionAngle H S a b Ψ h ν) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => ν (p.1, p.2.2)) (angleRegion S a b) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (p.1, p.2.2)) (angleRegion S a b) :=
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
  exact A.freq_smooth.comp h1 fun p hp => ⟨hp.1, hp.2.2⟩

/-- **The mean of `g` over the angle is zero**, since the area inside the orbit with the action `I`
is the same for each `τ`. -/
theorem integral_actionRate (A : SlowActionAngle H S a b Ψ h ν) {τ I : ℝ} (hτ : τ ∈ S)
    (hI : I ∈ Ioo a b) : ∫ φ in (0 : ℝ)..(2 * Real.pi), actionRate Ψ (τ, (φ, I)) = 0 := by
  have hO := isOpen_angleRegion (a := a) (b := b) A.isOpen
  have hmem : ∀ σ ∈ S, ∀ φ, (σ, (φ, I)) ∈ angleRegion S a b := fun σ hσ φ => ⟨hσ, mem_univ _, hI⟩
  -- the functions `p ∂Ψ(e).1` and their derivatives
  obtain ⟨U, hU⟩ : ∃ U : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) → ℝ,
      U = fun e p => (Ψ p).2 * (fderiv ℝ Ψ p e).1 := ⟨_, rfl⟩
  have hUs : ∀ e, ContDiffOn ℝ ∞ (U e) (angleRegion S a b) := fun e => by
    rw [hU]
    have h1 : ContDiffOn ℝ ∞ (fun p => (Ψ p).2) (angleRegion S a b) :=
      contDiff_snd.comp_contDiffOn A.smooth
    have h2 : ContDiffOn ℝ ∞ (fun p => (fderiv ℝ Ψ p e).1) (angleRegion S a b) :=
      contDiff_fst.comp_contDiffOn (A.contDiffOn_dir e)
    exact h1.mul h2
  have hUd : ∀ p ∈ angleRegion S a b, ∀ e v, fderiv ℝ (U e) p v
      = (Ψ p).2 * (fderiv ℝ (fderiv ℝ Ψ) p v e).1
        + (fderiv ℝ Ψ p e).1 * (fderiv ℝ Ψ p v).2 := fun p hp e v => by
    have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ p) p :=
      ((A.smooth.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hp)).hasFDerivAt
    have h2 : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) p) p :=
      (((A.smooth.fderiv_of_isOpen hO (m := ∞) (by simp)).differentiableOn
        (by simp)).differentiableAt (hO.mem_nhds hp)).hasFDerivAt
    have h3 := h2.clm_apply (hasFDerivAt_const e p)
    have h4 : fderiv ℝ (fun p => (Ψ p).2 * (fderiv ℝ Ψ p e).1) p = _ :=
      (h1.snd.mul h3.fst).fderiv
    rw [hU]
    beta_reduce
    rw [h4]
    simp
  have hsymm : ∀ p ∈ angleRegion S a b, ∀ u v,
      fderiv ℝ (fderiv ℝ Ψ) p u v = fderiv ℝ (fderiv ℝ Ψ) p v u := fun p hp u v =>
    ((A.smooth.contDiffAt (hO.mem_nhds hp)).isSymmSndFDerivAt (by simp)) u v
  have hrate : ∀ p ∈ angleRegion S a b, actionRate Ψ p
      = fderiv ℝ (U (1, (0, 0))) p (0, (1, 0)) - fderiv ℝ (U (0, (1, 0))) p (1, (0, 0)) :=
    fun p hp => by
      rw [hUd p hp, hUd p hp, hsymm p hp (0, (1, 0)) (1, (0, 0)), actionRate, areaForm]
      ring
  -- the integral of `∂_τ (p q_φ)`
  have hline : ∀ φ, HasDerivAt (fun σ => ((σ, (φ, I)) : ℝ × (ℝ × ℝ))) (1, (0, 0)) τ := fun φ =>
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ (φ, I))
  have hcont : ContinuousOn (fun x : ℝ × ℝ => ((x.1, (x.2, I)) : ℝ × (ℝ × ℝ)))
      (S ×ˢ uIcc 0 (2 * Real.pi)) := by fun_prop
  have hmaps : MapsTo (fun x : ℝ × ℝ => ((x.1, (x.2, I)) : ℝ × (ℝ × ℝ)))
      (S ×ˢ uIcc 0 (2 * Real.pi)) (angleRegion S a b) := fun x hx => hmem x.1 hx.1 x.2
  have hdσ : ∀ σ ∈ S, ∀ φ, HasFDerivAt (fun σ => U (0, (1, 0)) (σ, (φ, I)))
      ((fderiv ℝ (U (0, (1, 0))) (σ, (φ, I))).comp (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))) σ :=
    fun σ hσ φ => HasFDerivAt.comp (g := U (0, (1, 0))) (f := fun σ => (σ, (φ, I))) σ
      (((hUs _).differentiableOn (by simp)).differentiableAt
        (hO.mem_nhds (hmem σ hσ φ))).hasFDerivAt (hasFDerivAt_prodMk_left σ (φ, I))
  have hUc : ContinuousOn (fderiv ℝ (U (0, (1, 0)))) (angleRegion S a b) :=
    (hUs _).continuousOn_fderiv_of_isOpen hO (by simp)
  have h1 := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := volume)
    (f := fun σ φ => U (0, (1, 0)) (σ, (φ, I))) (a := 0) (b := 2 * Real.pi)
    (A.isOpen.mem_nhds hτ) ((hUs _).continuousOn.comp hcont hmaps)
    (fun φ _ σ hσ => (hdσ σ hσ φ).differentiableAt.differentiableWithinAt)
    (ContinuousOn.congr (f := fun x : ℝ × ℝ => (fderiv ℝ (U (0, (1, 0))) (x.1, (x.2, I))).comp
      (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)))
      ((hUc.comp hcont hmaps).clm_comp continuousOn_const)
      fun x hx => (hdσ x.1 hx.1 x.2).fderiv)
  have hslice : ∀ φ, HasDerivAt (fun σ => U (0, (1, 0)) (σ, (φ, I)))
      (fderiv ℝ (U (0, (1, 0))) (τ, (φ, I)) (1, (0, 0))) τ := fun φ =>
    HasFDerivAt.comp_hasDerivAt (l := U (0, (1, 0))) (f := fun σ => (σ, (φ, I))) τ
      (((hUs _).differentiableOn (by simp)).differentiableAt
        (hO.mem_nhds (hmem τ hτ φ))).hasFDerivAt (hline φ)
  have hcφ : Continuous fun φ => ((τ, (φ, I)) : ℝ × (ℝ × ℝ)) := by fun_prop
  have hcU : ∀ e v, Continuous fun φ => fderiv ℝ (U e) (τ, (φ, I)) v := fun e v => by
    have h2 : ContinuousOn (fun p => fderiv ℝ (U e) p v) (angleRegion S a b) :=
      ((hUs e).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
    exact h2.comp_continuous hcφ (hmem τ hτ)
  have hI1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ (U (0, (1, 0))) (τ, (φ, I)) (1, (0, 0))
      = 0 := by
    have h2 : HasDerivAt (fun σ => ∫ φ in (0 : ℝ)..(2 * Real.pi), U (0, (1, 0)) (σ, (φ, I))) 0 τ :=
      by
        refine (hasDerivAt_const τ (2 * Real.pi * I)).congr_of_eventuallyEq ?_
        filter_upwards [A.isOpen.mem_nhds hτ] with σ hσ
        rw [hU]
        exact A.area σ hσ I hI
    have h3 := h1.hasDerivAt.unique h2
    have hint : IntervalIntegrable
        (fun φ => fderiv ℝ (fun σ => U (0, (1, 0)) (σ, (φ, I))) τ) volume 0 (2 * Real.pi) := by
      have h4 : (fun φ => fderiv ℝ (fun σ => U (0, (1, 0)) (σ, (φ, I))) τ)
          = fun φ => (fderiv ℝ (U (0, (1, 0))) (τ, (φ, I))).comp
            (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) := funext fun φ => (hdσ τ hτ φ).fderiv
      rw [h4]
      exact ((hUc.comp_continuous hcφ (hmem τ hτ)).clm_comp continuous_const).intervalIntegrable _ _
    rw [ContinuousLinearMap.intervalIntegral_apply hint] at h3
    refine Eq.trans (intervalIntegral.integral_congr fun φ _ => ?_) h3
    exact (hslice φ).deriv.symm.trans fderiv_apply_one_eq_deriv.symm
  -- the integral of `∂_φ (p q_τ)`
  have hI2 : ∫ φ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ (U (1, (0, 0))) (τ, (φ, I)) (0, (1, 0))
      = 0 := by
    have h2 : ∀ φ, HasDerivAt (fun φ => U (1, (0, 0)) (τ, (φ, I)))
        (fderiv ℝ (U (1, (0, 0))) (τ, (φ, I)) (0, (1, 0))) φ := fun φ => by
      have h3 : HasDerivAt (fun φ => ((τ, (φ, I)) : ℝ × (ℝ × ℝ))) (0, (1, 0)) φ :=
        (hasDerivAt_const φ τ).prodMk ((hasDerivAt_id φ).prodMk (hasDerivAt_const φ I))
      exact HasFDerivAt.comp_hasDerivAt (l := U (1, (0, 0))) (f := fun φ => (τ, (φ, I))) φ
        (((hUs _).differentiableOn (by simp)).differentiableAt
          (hO.mem_nhds (hmem τ hτ φ))).hasFDerivAt h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => h2 φ)
      ((hcU _ _).intervalIntegrable _ _), sub_eq_zero]
    have h4 := hmem τ hτ 0
    have h5 : ((τ, ((0 : ℝ), I)) : ℝ × (ℝ × ℝ)) + (0, (2 * Real.pi, 0))
        = (τ, (2 * Real.pi, I)) := by simp
    have h6 := A.periodic _ h4
    have h7 := fderiv_add_period A.isOpen A.periodic h4
    rw [h5] at h6 h7
    rw [hU]
    beta_reduce
    rw [h6, h7]
  rw [intervalIntegral.integral_congr (g := fun φ =>
      fderiv ℝ (U (1, (0, 0))) (τ, (φ, I)) (0, (1, 0))
        - fderiv ℝ (U (0, (1, 0))) (τ, (φ, I)) (1, (0, 0)))
      fun φ _ => hrate _ (hmem τ hτ φ),
    intervalIntegral.integral_sub ((hcU _ _).intervalIntegrable _ _)
      ((hcU _ _).intervalIntegrable _ _), hI1, hI2, sub_zero]

/-- There is a function `Q` on the region with the period `2π` in `φ` and `ν ∂Q/∂φ = g`. -/
theorem exists_corrector (A : SlowActionAngle H S a b Ψ h ν) : ∃ Q : ℝ × (ℝ × ℝ) → ℝ,
    ContDiffOn ℝ ∞ Q (angleRegion S a b) ∧
    (∀ p ∈ angleRegion S a b, Q (p + (0, (2 * Real.pi, 0))) = Q p) ∧
    ∀ p ∈ angleRegion S a b, ν (p.1, p.2.2) * fderiv ℝ Q p (0, (1, 0)) = actionRate Ψ p := by
  have hO := isOpen_angleRegion (a := a) (b := b) A.isOpen
  have hgc : ∀ p ∈ angleRegion S a b, Continuous fun θ => actionRate Ψ (p.1, (θ, p.2.2)) :=
    fun p hp => A.contDiffOn_actionRate.continuousOn.comp_continuous (by fun_prop)
      fun θ => ⟨hp.1, mem_univ _, hp.2.2⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ × (ℝ × ℝ) → ℝ, G = fun p =>
    ∫ θ in (0 : ℝ)..p.2.1, actionRate Ψ (p.1, (θ, p.2.2)) := ⟨_, rfl⟩
  have hGs : ContDiffOn ℝ ∞ G (angleRegion S a b) := by
    have h1 : ContDiffOn ℝ ∞ (Function.uncurry fun (p : ℝ × (ℝ × ℝ)) (r : ℝ) =>
        actionRate Ψ (p.1, (r * p.2.1, p.2.2))) (angleRegion S a b ×ˢ uIcc 0 1) := by
      have h2 : ContDiff ℝ ∞ fun x : (ℝ × (ℝ × ℝ)) × ℝ =>
          ((x.1.1, (x.2 * x.1.2.1, x.1.2.2)) : ℝ × (ℝ × ℝ)) := by fun_prop
      exact A.contDiffOn_actionRate.comp h2.contDiffOn
        fun x hx => ⟨hx.1.1, mem_univ _, hx.1.2.2⟩
    have h3 := ContDiffOn.parametric_intervalIntegral (μ := volume) hO h1
    have h4 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => p.2.1 := by fun_prop
    refine (h4.contDiffOn.mul h3).congr fun p _ => ?_
    have h5 := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
      (fun θ => actionRate Ψ (p.1, (θ, p.2.2))) p.2.1
    rw [zero_mul, one_mul] at h5
    rw [hG]
    exact h5.symm
  have hGper : ∀ p ∈ angleRegion S a b, G (p + (0, (2 * Real.pi, 0))) = G p := fun p hp => by
    have h1 : Function.Periodic (fun θ => actionRate Ψ (p.1, (θ, p.2.2))) (2 * Real.pi) :=
      fun θ => by
        have h2 := fderiv_add_period A.isOpen A.periodic
          (p := (p.1, (θ, p.2.2))) ⟨hp.1, mem_univ _, hp.2.2⟩
        rw [show ((p.1, (θ, p.2.2)) : ℝ × (ℝ × ℝ)) + (0, (2 * Real.pi, 0))
          = (p.1, (θ + 2 * Real.pi, p.2.2)) by simp] at h2
        change actionRate Ψ (p.1, (θ + 2 * Real.pi, p.2.2)) = actionRate Ψ (p.1, (θ, p.2.2))
        rw [actionRate, actionRate, h2]
    have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hgc p hp).intervalIntegrable 0 p.2.1)
      ((hgc p hp).intervalIntegrable p.2.1 (p.2.1 + 2 * Real.pi))
    have h4 := h1.intervalIntegral_add_eq p.2.1 0
    rw [zero_add, A.integral_actionRate hp.1 hp.2.2] at h4
    rw [h4, add_zero] at h3
    rw [hG]
    beta_reduce
    rw [show p + (0, (2 * Real.pi, 0)) = (p.1, (p.2.1 + 2 * Real.pi, p.2.2)) by
      refine Prod.ext (add_zero _) (Prod.ext rfl (add_zero _))]
    exact h3.symm
  have hGd : ∀ p ∈ angleRegion S a b, fderiv ℝ G p (0, (1, 0)) = actionRate Ψ p := fun p hp => by
    have h1 : HasDerivAt (fun φ => ((p.1, (φ, p.2.2)) : ℝ × (ℝ × ℝ))) (0, (1, 0)) p.2.1 :=
      (hasDerivAt_const _ p.1).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ p.2.2))
    have h2 : HasDerivAt (fun φ => G (p.1, (φ, p.2.2))) (fderiv ℝ G p (0, (1, 0))) p.2.1 :=
      HasFDerivAt.comp_hasDerivAt (l := G) (f := fun φ => (p.1, (φ, p.2.2))) p.2.1
        ((hGs.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hp)).hasFDerivAt h1
    have h3 : HasDerivAt (fun φ => G (p.1, (φ, p.2.2))) (actionRate Ψ p) p.2.1 := by
      rw [hG]
      exact (hgc p hp).deriv_integral _ 0 p.2.1 ▸
        ((hgc p hp).integral_hasStrictDerivAt 0 p.2.1).hasDerivAt
    exact h2.unique h3
  have hνpos : ∀ p ∈ angleRegion S a b, 0 < ν (p.1, p.2.2) := fun p hp =>
    A.freq_pos p.1 hp.1 p.2.2 hp.2.2
  refine ⟨fun p => G p / ν (p.1, p.2.2), hGs.div A.contDiffOn_freq fun p hp => (hνpos p hp).ne',
    fun p hp => ?_, fun p hp => ?_⟩
  · beta_reduce
    rw [hGper p hp]
    congr 2
    exact Prod.ext (add_zero _) (add_zero _)
  · have hQ : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => G p / ν (p.1, p.2.2)) (angleRegion S a b) :=
      hGs.div A.contDiffOn_freq fun p hp => (hνpos p hp).ne'
    have h1 : HasDerivAt (fun φ => ((p.1, (φ, p.2.2)) : ℝ × (ℝ × ℝ))) (0, (1, 0)) p.2.1 :=
      (hasDerivAt_const _ p.1).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ p.2.2))
    have h2 : HasDerivAt (fun φ => G (p.1, (φ, p.2.2)) / ν (p.1, p.2.2))
        (fderiv ℝ (fun p : ℝ × (ℝ × ℝ) => G p / ν (p.1, p.2.2)) p (0, (1, 0))) p.2.1 :=
      HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × (ℝ × ℝ) => G p / ν (p.1, p.2.2))
        (f := fun φ => (p.1, (φ, p.2.2))) p.2.1
        ((hQ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hp)).hasFDerivAt h1
    have h3 : HasDerivAt (fun φ => G (p.1, (φ, p.2.2))) (fderiv ℝ G p (0, (1, 0))) p.2.1 :=
      HasFDerivAt.comp_hasDerivAt (l := G) (f := fun φ => (p.1, (φ, p.2.2))) p.2.1
        ((hGs.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hp)).hasFDerivAt h1
    rw [h2.unique (h3.div_const _), hGd p hp, mul_div_cancel₀ _ (hνpos p hp).ne']

/-- **The equations of the action and the angle.** Along a motion with `τ = ε t` one has
`φ' = ν(τ, I) + ε f(τ, φ, I)` and `I' = ε g(τ, φ, I)`. -/
theorem deriv_eq (A : SlowActionAngle H S a b Ψ h ν) {ε s : ℝ} (hs : 0 < s) {z : ℝ → ℝ × ℝ}
    (hz : IsSlowMotion H ε s z) {φ I : ℝ → ℝ}
    (hmem : ∀ t ∈ Icc 0 s, (ε * t, (φ t, I t)) ∈ angleRegion S a b)
    (hzΨ : ∀ t ∈ Icc 0 s, z t = Ψ (ε * t, (φ t, I t))) {t φ' I' : ℝ} (ht : t ∈ Icc 0 s)
    (hφ : HasDerivWithinAt φ φ' (Icc 0 s) t) (hI : HasDerivWithinAt I I' (Icc 0 s) t) :
    φ' = ν (ε * t, I t) + ε * angleRate Ψ (ε * t, (φ t, I t)) ∧
      I' = ε * actionRate Ψ (ε * t, (φ t, I t)) := by
  have hO := isOpen_angleRegion (a := a) (b := b) A.isOpen
  have hp := hmem t ht
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ Ψ (ε * t, (φ t, I t)) := ⟨_, rfl⟩
  have hΨ : HasFDerivAt Ψ D (ε * t, (φ t, I t)) := by
    rw [hD]
    exact ((A.smooth.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hp)).hasFDerivAt
  -- the derivative of the motion, in two ways
  have h1 : HasDerivWithinAt (fun r => ε * r) ε (Icc 0 s) t := by
    simpa using (hasDerivWithinAt_id t (Icc 0 s)).const_mul ε
  have h2 : HasDerivWithinAt (fun r => Ψ (ε * r, (φ r, I r))) (D (ε, (φ', I'))) (Icc 0 s) t :=
    HasFDerivAt.comp_hasDerivWithinAt (l := Ψ) (f := fun r => (ε * r, (φ r, I r))) t hΨ
      (h1.prodMk (hφ.prodMk hI))
  have h3 := (uniqueDiffOn_Icc hs t ht).eq_deriv _ (h2.congr hzΨ (hzΨ t ht)) (hz t ht)
  rw [hzΨ t ht] at h3
  -- the derivative of the energy in the angle and in the action
  obtain ⟨L, hL⟩ : ∃ L, L = fderiv ℝ (fun w => H (ε * t, w)) (Ψ (ε * t, (φ t, I t))) := ⟨_, rfl⟩
  have hHd : HasFDerivAt (fun w => H (ε * t, w)) L (Ψ (ε * t, (φ t, I t))) := by
    rw [hL]
    exact (A.diff _ hp).hasFDerivAt
  rw [← hL] at h3
  have h4 : L (D (0, (1, 0))) = 0 := by
    have h5 : HasDerivAt (fun θ => ((ε * t, (θ, I t)) : ℝ × (ℝ × ℝ))) (0, (1, 0)) (φ t) :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    have h6 : HasDerivAt (fun θ => Ψ (ε * t, (θ, I t))) (D (0, (1, 0))) (φ t) :=
      HasFDerivAt.comp_hasDerivAt (l := Ψ) (f := fun θ => (ε * t, (θ, I t))) (φ t) hΨ h5
    have h7 : HasDerivAt (fun θ => H (ε * t, Ψ (ε * t, (θ, I t)))) (L (D (0, (1, 0)))) (φ t) :=
      HasFDerivAt.comp_hasDerivAt (l := fun w => H (ε * t, w))
        (f := fun θ => Ψ (ε * t, (θ, I t))) (φ t) hHd h6
    have h8 : (fun θ => H (ε * t, Ψ (ε * t, (θ, I t)))) = fun _ => h (ε * t, I t) :=
      funext fun θ => A.energy (ε * t, (θ, I t)) ⟨hp.1, mem_univ _, hp.2.2⟩
    rw [h8] at h7
    exact h7.unique (hasDerivAt_const _ _)
  have h9 : L (D (0, (0, 1))) = ν (ε * t, I t) := by
    have h5 : HasDerivAt (fun J => ((ε * t, (φ t, J)) : ℝ × (ℝ × ℝ))) (0, (0, 1)) (I t) :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    have h6 : HasDerivAt (fun J => Ψ (ε * t, (φ t, J))) (D (0, (0, 1))) (I t) :=
      HasFDerivAt.comp_hasDerivAt (l := Ψ) (f := fun J => (ε * t, (φ t, J))) (I t) hΨ h5
    have h7 : HasDerivAt (fun J => H (ε * t, Ψ (ε * t, (φ t, J)))) (L (D (0, (0, 1)))) (I t) :=
      HasFDerivAt.comp_hasDerivAt (l := fun w => H (ε * t, w))
        (f := fun J => Ψ (ε * t, (φ t, J))) (I t) hHd h6
    have h8 : (fun J => H (ε * t, Ψ (ε * t, (φ t, J)))) =ᶠ[𝓝 (I t)] fun J => h (ε * t, J) := by
      filter_upwards [isOpen_Ioo.mem_nhds hp.2.2] with J hJ
      exact A.energy (ε * t, (φ t, J)) ⟨hp.1, mem_univ _, hJ⟩
    exact (h7.congr_of_eventuallyEq h8.symm).unique (A.freq _ hp.1 _ hp.2.2)
  -- linear algebra
  have hLe : ∀ w : ℝ × ℝ, L w = w.1 * L (1, 0) + w.2 * L (0, 1) := fun w => by
    have h5 : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
      refine Prod.ext ?_ ?_ <;> simp
    conv_lhs => rw [h5]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hDe : D (ε, (φ', I')) = ε • D (1, (0, 0)) + φ' • D (0, (1, 0)) + I' • D (0, (0, 1)) := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  have hcan : areaForm (D (0, (1, 0))) (D (0, (0, 1))) = 1 := by
    rw [hD]
    exact A.canonical _ hp
  rw [hDe] at h3
  have e1 := congrArg Prod.fst h3
  have e2 := congrArg Prod.snd h3
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  rw [hLe] at h4 h9
  rw [areaForm] at hcan
  simp only [angleRate, actionRate, areaForm, ← hD]
  constructor
  · linear_combination (-φ') * hcan + h9 + (D (0, (0, 1))).2 * e1 - (D (0, (0, 1))).1 * e2
  · linear_combination (-I') * hcan - h4 + (D (0, (1, 0))).1 * e2 - (D (0, (1, 0))).2 * e1

end SlowActionAngle

/-- **Proposition (the action is an adiabatic invariant).** Suppose that for each `τ` in an open set
that contains `[0, 1]` the system `H(q, p, τ)` has action-angle variables `(φ, I)` on a region with
`a < I < b`, where `I` is the area inside the closed orbit divided by `2π`, that they depend
smoothly on `τ`, and that the frequency `ν(I, τ)` is positive. Let `a < a' ≤ b' < b`. Then there are
`C` and `ε₀ > 0` such that for `0 < ε < ε₀` each solution with `a' ≤ I(0) ≤ b'` satisfies
`|I(t) - I(0)| ≤ C ε` for `0 ≤ t ≤ 1/ε`.

In Lean the solution is given for `0 ≤ t ≤ s` with any `s ≤ 1/ε`, together with its angle `φ(t)` and
its action `I(t)`, two differentiable functions with `a < I(t) < b`. The bound does not depend on
`s`, so for small `ε` the action stays away from `a` and `b`, and the solution cannot leave the
region before the time `1/ε`. The area is the integral `∮ p dq`.

Partial: That a solution with `a' ≤ I(0) ≤ b'` stays in the region `a < I < b` with its
action-angle form up to the time `1/ε` is left out. -/
@[book "prop:kam-adiabatic"]
theorem adiabatic_action (A : SlowActionAngle H S a b Ψ h ν) {a' b' : ℝ} (ha : a < a')
    (hb : b' < b) : ∃ C, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ s ∈ Icc 0 (1 / ε), ∀ (z : ℝ → ℝ × ℝ)
      (φ I : ℝ → ℝ), IsSlowMotion H ε s z → DifferentiableOn ℝ φ (Icc 0 s) →
      DifferentiableOn ℝ I (Icc 0 s) →
      (∀ t ∈ Icc 0 s, I t ∈ Ioo a b ∧ z t = Ψ (ε * t, (φ t, I t))) → I 0 ∈ Icc a' b' →
      ∀ t ∈ Icc 0 s, |I t - I 0| ≤ C * ε := by
  have hO := isOpen_angleRegion (a := a) (b := b) A.isOpen
  obtain ⟨Q, hQs, hQper, hQd⟩ := A.exists_corrector
  obtain ⟨c, hc⟩ : ∃ c, c = (a + a') / 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (b' + b) / 2 := ⟨_, rfl⟩
  have hac : a < c := by linarith
  have hca : c < a' := by linarith
  have hbd : b' < d := by linarith
  have hdb : d < b := by linarith
  -- the rest of the derivative of `I - ε Q`
  obtain ⟨M, hM⟩ : ∃ M : ℝ × (ℝ × ℝ) → ℝ, M = fun p =>
    fderiv ℝ Q p (1, (angleRate Ψ p, actionRate Ψ p)) := ⟨_, rfl⟩
  have hMc : ContinuousOn M (angleRegion S a b) := by
    rw [hM]
    exact (hQs.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply (continuousOn_const.prodMk
      (A.contDiffOn_angleRate.continuousOn.prodMk A.contDiffOn_actionRate.continuousOn))
  have hMper : ∀ p ∈ angleRegion S a b, M (p + (0, (2 * Real.pi, 0))) = M p := fun p hp => by
    rw [hM]
    beta_reduce
    rw [fderiv_add_period A.isOpen hQper hp, angleRate, actionRate, angleRate, actionRate,
      fderiv_add_period A.isOpen A.periodic hp]
  obtain ⟨B₁, hB₁, hQB⟩ := exists_bound_of_period A.sub hQs.continuousOn hQper hac hdb
  obtain ⟨B₂, hB₂, hMB⟩ := exists_bound_of_period A.sub hMc hMper hac hdb
  obtain ⟨C, hC⟩ : ∃ C, C = B₂ + 2 * B₁ := ⟨_, rfl⟩
  have hC0 : 0 < C := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = min (a' - c) (d - b') := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact lt_min (by linarith) (by linarith)
  refine ⟨C, r / C, div_pos hr0 hC0, fun ε hε s hs z φ I hz hφ hI hmem h0 => ?_⟩
  have hCε : C * ε < r := by
    have h1 := (lt_div_iff₀ hC0).mp hε.2
    linarith
  rcases hs.1.eq_or_lt with hs0 | hs0
  · intro t ht
    rw [← hs0] at ht
    rw [le_antisymm ht.2 ht.1, sub_self, abs_zero]
    exact (mul_pos hC0 hε.1).le
  have hετ : ∀ t ∈ Icc 0 s, ε * t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    refine ⟨mul_nonneg hε.1.le ht.1, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (ht.2.trans hs.2) hε.1.le
    rwa [mul_one_div_cancel hε.1.ne'] at h1
  have hreg : ∀ t ∈ Icc 0 s, (ε * t, (φ t, I t)) ∈ angleRegion S a b := fun t ht =>
    ⟨A.sub (hετ t ht), mem_univ _, (hmem t ht).1⟩
  -- the derivative of `I - ε Q`
  have hJ : ∀ t ∈ Icc 0 s, HasDerivWithinAt (fun r => I r - ε * Q (ε * r, (φ r, I r)))
      (-(ε ^ 2 * M (ε * t, (φ t, I t)))) (Icc 0 s) t := fun t ht => by
    have h1 := (hφ t ht).hasDerivWithinAt
    have h2 := (hI t ht).hasDerivWithinAt
    obtain ⟨e1, e2⟩ := A.deriv_eq hs0 hz hreg (fun t ht => (hmem t ht).2) ht h1 h2
    rw [e1] at h1
    rw [e2] at h2
    have h3 : HasDerivWithinAt (fun r => ε * r) ε (Icc 0 s) t := by
      simpa using (hasDerivWithinAt_id t (Icc 0 s)).const_mul ε
    have h4 := HasFDerivAt.comp_hasDerivWithinAt (l := Q) (f := fun r => (ε * r, (φ r, I r))) t
      ((hQs.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hreg t ht))).hasFDerivAt
      (h3.prodMk (h1.prodMk h2))
    refine (h2.sub (h4.const_mul ε)).congr_deriv ?_
    obtain ⟨p, hp⟩ : ∃ p, p = (ε * t, (φ t, I t)) := ⟨_, rfl⟩
    have h5 := hQd _ (hreg t ht)
    rw [← hp] at h5 ⊢
    have h6 : ((ε, (ν (ε * t, I t) + ε * angleRate Ψ p, ε * actionRate Ψ p)) : ℝ × (ℝ × ℝ))
        = ν (ε * t, I t) • (0, (1, 0)) + ε • (1, (angleRate Ψ p, actionRate Ψ p)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    rw [h6, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hM]
    rw [hp] at h5 ⊢
    linear_combination (-ε) * h5
  -- the bound as long as the action stays in `[c, d]`
  have hbound : ∀ t ∈ Icc 0 s, (∀ r ∈ Icc 0 t, I r ∈ Icc c d) → |I t - I 0| ≤ C * ε := by
    intro t ht hcd
    have hts : Icc 0 t ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
    have h1 := norm_image_sub_le_of_norm_deriv_right_le_segment (C := ε ^ 2 * B₂)
      (fun r hr' => ((hJ r (hts hr')).continuousWithinAt.mono hts))
      (fun r hr' => (hJ r (hts (Ico_subset_Icc_self hr'))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hr'.1, hr'.2.trans_le ht.2⟩))
      (fun r hr' => by
        have hr'' := Ico_subset_Icc_self hr'
        rw [norm_neg, norm_mul, Real.norm_of_nonneg (sq_nonneg ε), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hMB _ (hετ r (hts hr'')) _ _ (hcd r hr''))
          (sq_nonneg ε)) t (right_mem_Icc.mpr ht.1)
    rw [Real.norm_eq_abs, sub_zero] at h1
    have h2 := hQB _ (hετ t ht) (φ t) _ (hcd t (right_mem_Icc.mpr ht.1))
    have h3 := hQB _ (hετ 0 (left_mem_Icc.mpr hs0.le)) (φ 0) _ (hcd 0 (left_mem_Icc.mpr ht.1))
    have h4 : ε ^ 2 * B₂ * t ≤ ε * B₂ := by
      have h5 := mul_le_mul_of_nonneg_left (hετ t ht).2 (mul_pos hε.1 hB₂).le
      linarith
    have h6 := mul_le_mul_of_nonneg_left h2 hε.1.le
    have h7 := mul_le_mul_of_nonneg_left h3 hε.1.le
    have h8 : I t - I 0 = (I t - ε * Q (ε * t, (φ t, I t)) - (I 0 - ε * Q (ε * 0, (φ 0, I 0))))
        + (ε * Q (ε * t, (φ t, I t)) - ε * Q (ε * 0, (φ 0, I 0))) := by ring
    rw [h8, hC]
    refine (abs_add_le _ _).trans ?_
    have h9 := abs_sub (ε * Q (ε * t, (φ t, I t))) (ε * Q (ε * 0, (φ 0, I 0)))
    rw [abs_mul, abs_mul, abs_of_pos hε.1] at h9
    linarith
  -- the action stays in `[c, d]`
  have hIc : ContinuousOn I (Icc 0 s) := hI.continuousOn
  have hrc : r ≤ a' - c := hr ▸ min_le_left _ _
  have hrd : r ≤ d - b' := hr ▸ min_le_right _ _
  have hstay : ∀ t ∈ Icc 0 s, I t ∈ Ioo c d := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t₁, ht₁, hI₁⟩ := hcon
    have hcl : IsClosed (Icc 0 s ∩ I ⁻¹' (Ioo c d)ᶜ) :=
      hIc.preimage_isClosed_of_isClosed isClosed_Icc isOpen_Ioo.isClosed_compl
    have hcomp : IsCompact (Icc 0 s ∩ I ⁻¹' (Ioo c d)ᶜ) :=
      isCompact_Icc.of_isClosed_subset hcl inter_subset_left
    obtain ⟨t₀, ⟨ht₀, hI₀⟩, hleast⟩ := hcomp.exists_isLeast ⟨t₁, ht₁, hI₁⟩
    have hbefore : ∀ r ∈ Ico 0 t₀, I r ∈ Ioo c d := fun r hr' => by
      by_contra hn
      have h1 := hleast ⟨⟨hr'.1, hr'.2.le.trans ht₀.2⟩, hn⟩
      exact absurd hr'.2 (not_lt.mpr h1)
    have hstart : I 0 ∈ Ioo c d := ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have ht₀pos : 0 < t₀ := by
      rcases ht₀.1.eq_or_lt with h1 | h1
      · rw [← h1] at hI₀
        exact absurd hstart hI₀
      · exact h1
    have hat : I t₀ ∈ Icc c d := by
      have h1 : t₀ ∈ closure (Ico 0 t₀) := by
        rw [closure_Ico ht₀pos.ne]
        exact right_mem_Icc.mpr ht₀pos.le
      have h2 : ContinuousWithinAt I (Ico 0 t₀) t₀ := (hIc t₀ ht₀).mono fun r hr' =>
        ⟨hr'.1, hr'.2.le.trans ht₀.2⟩
      have h3 := h2.mem_closure h1 fun r hr' => hbefore r hr'
      exact closure_minimal Ioo_subset_Icc_self isClosed_Icc h3
    have h1 := hbound t₀ ht₀ fun r hr' => by
      rcases hr'.2.eq_or_lt with h2 | h2
      · rw [h2]
        exact hat
      · exact Ioo_subset_Icc_self (hbefore r ⟨hr'.1, h2⟩)
    have h2 := abs_le.mp h1
    exact hI₀ ⟨by linarith [h2.1, h0.1], by linarith [h2.2, h0.2]⟩
  exact fun t ht => hbound t ht fun r hr' =>
    Ioo_subset_Icc_self (hstay r ⟨hr'.1, hr'.2.trans ht.2⟩)

end Adiabatic

end

section

open Filter Set Topology
open scoped ContDiff

section Resonance

/-- If `f(0) = 0` and `|f'(x)| ≤ K |x|^k` for `|x| ≤ r`, then `|f(x)| ≤ K |x|^(k+1)` there. -/
theorem abs_le_of_abs_deriv_le {f : ℝ → ℝ} {K r : ℝ} {k : ℕ} (hK : 0 ≤ K) (h0 : f 0 = 0)
    (hf : ∀ x, |x| ≤ r → DifferentiableAt ℝ f x) (hb : ∀ x, |x| ≤ r → |deriv f x| ≤ K * |x| ^ k)
    {x : ℝ} (hx : |x| ≤ r) : |f x| ≤ K * |x| ^ (k + 1) := by
  have hmem : ∀ y ∈ Icc (-|x|) |x|, |y| ≤ |x| := fun y hy => abs_le.mpr hy
  have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (C := K * |x| ^ k)
    (s := Icc (-|x|) |x|) (x := 0) (y := x) (fun y hy => hf y ((hmem y hy).trans hx))
    (fun y hy => (hb y ((hmem y hy).trans hx)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (hmem y hy) k) hK))
    (convex_Icc _ _) ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩ ⟨neg_abs_le x, le_abs_self x⟩
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  rw [pow_succ, ← mul_assoc]
  exact h1

/-- The expansion of a smooth function near a critical point `0`, with a bound for the rest that
also holds for the first derivative. -/
theorem exists_expansion {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U)
    (hg : ContDiffOn ℝ ∞ g U) (hg0 : deriv g 0 = 0) : ∃ r > 0, ∃ M > 0,
    (∀ x, |x| ≤ r → x ∈ U) ∧
    (∀ x, |x| ≤ r → |deriv g x - deriv (deriv g) 0 * x| ≤ M * |x| ^ 2) ∧
    ∀ x, |x| ≤ r → |g x - g 0 - deriv (deriv g) 0 / 2 * x ^ 2| ≤ M * |x| ^ 3 := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds h0)
  have hsub : ∀ x, |x| ≤ r → x ∈ U := fun x hx =>
    hrU (by rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero])
  have hg1 : ContDiffOn ℝ ∞ (deriv g) U := hg.deriv_of_isOpen hU (by simp)
  have hg2 : ContDiffOn ℝ ∞ (deriv (deriv g)) U := hg1.deriv_of_isOpen hU (by simp)
  have hg3 : ContinuousOn (deriv (deriv (deriv g))) U :=
    hg2.continuousOn_deriv_of_isOpen hU (by simp)
  have hd : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f U → ∀ x, |x| ≤ r → HasDerivAt f (deriv f x) x :=
    fun f hf x hx => ((hf.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hsub x hx))).hasDerivAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ) r).exists_bound_of_continuousOn (hg3.mono hrU)
  obtain ⟨a, ha⟩ : ∃ a, a = deriv (deriv g) 0 := ⟨_, rfl⟩
  have hM : 0 < max B 1 := lt_max_of_lt_right one_pos
  have e2 : ∀ x, |x| ≤ r → |deriv (deriv g) x - a| ≤ max B 1 * |x| ^ (0 + 1) := fun x hx => by
    have h1 : ∀ y, |y| ≤ r →
        HasDerivAt (fun y => deriv (deriv g) y - a) (deriv (deriv (deriv g)) y) y :=
      fun y hy => (hd _ hg2 y hy).sub_const a
    refine abs_le_of_abs_deriv_le (f := fun y => deriv (deriv g) y - a) (r := r) hM.le
      (by rw [ha, sub_self]) (fun y hy => (h1 y hy).differentiableAt) (fun y hy => ?_) hx
    rw [(h1 y hy).deriv, pow_zero, mul_one]
    exact (hB y (by rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero])).trans (le_max_left _ _)
  have e1 : ∀ x, |x| ≤ r → |deriv g x - a * x| ≤ max B 1 * |x| ^ (0 + 1 + 1) := fun x hx => by
    have h1 : ∀ y, |y| ≤ r →
        HasDerivAt (fun y => deriv g y - a * y) (deriv (deriv g) y - a) y := fun y hy => by
      have h2 := (hasDerivAt_id y).const_mul a
      rw [mul_one] at h2
      exact (hd _ hg1 y hy).sub h2
    refine abs_le_of_abs_deriv_le (f := fun y => deriv g y - a * y) (r := r) hM.le
      (by rw [hg0, mul_zero, sub_zero]) (fun y hy => (h1 y hy).differentiableAt)
      (fun y hy => ?_) hx
    rw [(h1 y hy).deriv]
    exact e2 y hy
  refine ⟨r, hr, max B 1, hM, hsub, by rw [← ha]; exact e1, fun x hx => ?_⟩
  rw [← ha]
  have h1 : ∀ y, |y| ≤ r →
      HasDerivAt (fun y => g y - g 0 - a / 2 * y ^ 2) (deriv g y - a * y) y := fun y hy => by
    have h2 : HasDerivAt (fun y : ℝ => a / 2 * y ^ 2) (a / 2 * (2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_mul (a / 2)
    refine (((hd _ hg y hy).sub_const (g 0)).sub h2).congr_deriv ?_
    ring
  refine abs_le_of_abs_deriv_le (f := fun y => g y - g 0 - a / 2 * y ^ 2) (r := r) hM.le
    (by ring) (fun y hy => (h1 y hy).differentiableAt) (fun y hy => ?_) hx
  rw [(h1 y hy).deriv]
  exact e1 y hy

/-- The inverse of a function `G` on `[0, r]` that is near to `α J² / 2`. -/
theorem exists_branch {G : ℝ → ℝ} {α M r : ℝ} (hα : 0 < α) (hM : 0 < M) (hr : 0 < r)
    (hMr : M * r ≤ α / 4) (hc : ContinuousOn G (Icc 0 r))
    (hG : ∀ J ∈ Icc 0 r, |G J - α / 2 * J ^ 2| ≤ M * J ^ 3) :
    ∃ β : ℝ → ℝ, ∀ m ∈ Icc 0 (α * r ^ 2 / 4), β m ∈ Icc 0 r ∧ G (β m) = m ∧
      |β m - √(2 * m / α)| ≤ 8 * M * m / α ^ 2 := by
  have h0 : G 0 = 0 := by
    have h1 := hG 0 (left_mem_Icc.mpr hr.le)
    norm_num at h1
    exact h1
  have hlow : ∀ J ∈ Icc 0 r, α / 4 * J ^ 2 ≤ G J := fun J hJ => by
    have h1 := (abs_le.mp (hG J hJ)).1
    have h2 : M * J ≤ α / 4 := (mul_le_mul_of_nonneg_left hJ.2 hM.le).trans hMr
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg J)
    linarith [show M * J * J ^ 2 = M * J ^ 3 by ring]
  have hex : ∀ m ∈ Icc 0 (α * r ^ 2 / 4), ∃ J ∈ Icc 0 r, G J = m := fun m hm => by
    have h1 := intermediate_value_Icc hr.le hc
    have h2 := hlow r (right_mem_Icc.mpr hr.le)
    exact h1 ⟨h0.trans_le hm.1, hm.2.trans (by linarith)⟩
  choose! β hβ hβ' using hex
  refine ⟨β, fun m hm => ⟨hβ m hm, hβ' m hm, ?_⟩⟩
  have hJ := hβ m hm
  have h1 := hG _ hJ
  have h2 := hlow _ hJ
  rw [hβ' m hm] at h1 h2
  obtain ⟨J, hJe⟩ : ∃ J, J = β m := ⟨_, rfl⟩
  rw [← hJe] at hJ h1 h2 ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = √(2 * m / α) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hs2 : α * s ^ 2 = 2 * m := by
    rw [hs, Real.sq_sqrt (div_nonneg (mul_nonneg two_pos.le hm.1) hα.le)]
    field_simp
  rw [← hs]
  have h8 : 8 * M * m / α ^ 2 = 2 * M / α * (4 * m / α) := by
    field_simp
    ring
  have h9 : J ^ 2 ≤ 4 * m / α := by
    rw [le_div_iff₀ hα]
    linarith
  rcases hJ.1.eq_or_lt with hJ0 | hJ0
  · rw [← hJ0] at h1 ⊢
    have h3 : m = 0 := by
      norm_num at h1
      exact h1
    have h4 : s = 0 := by
      rw [h3, mul_zero] at hs2
      exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp hs2).resolve_left hα.ne')
    rw [h4, h3]
    simp
  · have h3 : |J - s| * J ≤ 2 * M / α * J ^ 2 * J := by
      have h4 : |J - s| * J ≤ |J - s| * (J + s) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have h5 : |J - s| * (J + s) = |J ^ 2 - s ^ 2| := by
        rw [← abs_of_nonneg (show 0 ≤ J + s by linarith), ← abs_mul]
        congr 1
        ring
      have h6 : m - α / 2 * J ^ 2 = α / 2 * (s ^ 2 - J ^ 2) := by linarith
      rw [h6, abs_mul, abs_of_pos (half_pos hα), abs_sub_comm] at h1
      have h7 : |J ^ 2 - s ^ 2| ≤ 2 * M / α * J ^ 2 * J := by
        have h10 : 2 * M / α * J ^ 2 * J = M * J ^ 3 / (α / 2) := by
          field_simp
        rw [h10, le_div_iff₀ (half_pos hα)]
        linarith
      linarith
    rw [h8]
    exact (le_of_mul_le_mul_right h3 hJ0).trans
      (mul_le_mul_of_nonneg_left h9 (div_nonneg (by linarith) hα.le))

/-- The sign `σ` of a number `a ≠ 0`. -/
theorem sign_facts {a : ℝ} (ha : a ≠ 0) :
    Real.sign a * a = |a| ∧ Real.sign a * Real.sign a = 1 ∧ |Real.sign a| = 1 := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    norm_num
  · rw [Real.sign_of_pos h, abs_of_pos h]
    norm_num

theorem sign_mul_abs {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    Real.sign a * c * Real.sign (a * c) = |c| := by
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hc with h' | h'
  · rw [Real.sign_of_neg h, Real.sign_of_pos (mul_pos_of_neg_of_neg h h'), abs_of_neg h']
    ring
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_neg_of_pos h h'), abs_of_pos h']
    ring
  · rw [Real.sign_of_pos h, Real.sign_of_neg (mul_neg_of_pos_of_neg h h'), abs_of_neg h']
    ring
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos h h'), abs_of_pos h']
    ring

/-- The island of `g(J) + ε c cos ψ` for a function `g` of one variable with a critical point at
`0`. -/
theorem exists_island {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U)
    (hg : ContDiffOn ℝ ∞ g U) (hg0 : deriv g 0 = 0) {a c : ℝ} (ha : a = deriv (deriv g) 0)
    (ha0 : a ≠ 0) (hc : c ≠ 0) : ∃ r > 0, ∃ C, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ Jm Jp : ℝ → ℝ,
    (∀ ψ, Jm ψ ∈ Icc (-r) 0 ∧ Jp ψ ∈ Icc 0 r) ∧
    (∀ ψ, ∀ J ∈ Icc (-r) r, (g J + ε * c * Real.cos ψ = g 0 + ε * c * Real.sign (a * c) ↔
      J = Jm ψ ∨ J = Jp ψ)) ∧
    (∀ ψ, Real.cos ψ ≠ Real.sign (a * c) → Jm ψ < 0 ∧ 0 < Jp ψ) ∧
    ∀ ψ₀, Real.cos ψ₀ = -Real.sign (a * c) → (∀ ψ, Jp ψ - Jm ψ ≤ Jp ψ₀ - Jm ψ₀) ∧
      |Jp ψ₀ - Jm ψ₀ - 4 * √(ε * |c / a|)| ≤ C * ε := by
  obtain ⟨r₁, hr₁, M, hM, hsub, he1, he0⟩ := exists_expansion hU h0 hg hg0
  rw [← ha] at he1 he0
  obtain ⟨hσa, hσσ, hσ1⟩ := sign_facts ha0
  have hσc := sign_mul_abs ha0 hc
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sign a := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Real.sign (a * c) := ⟨_, rfl⟩
  have hκκ : κ * κ = 1 := hκ ▸ (sign_facts (mul_ne_zero ha0 hc)).2.1
  rw [← hσ] at hσa hσσ hσ1 hσc
  rw [← hκ] at hσc ⊢
  have hα : 0 < |a| := abs_pos.mpr ha0
  have hc0 : 0 < |c| := abs_pos.mpr hc
  obtain ⟨r, hr⟩ : ∃ r, r = min r₁ (|a| / (4 * M)) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ lt_min hr₁ (div_pos hα (by linarith))
  have hrr : r ≤ r₁ := hr ▸ min_le_left _ _
  have hMr : M * r ≤ |a| / 4 := by
    have h1 : r ≤ |a| / (4 * M) := hr ▸ min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  -- the two halves `J ≥ 0` and `J ≤ 0`, with `e = 1` and `e = -1`
  have hhalf : ∀ e : ℝ, |e| = 1 → StrictMonoOn (fun J => σ * (g (e * J) - g 0)) (Icc 0 r) ∧
      ∃ β : ℝ → ℝ, ∀ m ∈ Icc 0 (|a| * r ^ 2 / 4), β m ∈ Icc 0 r ∧
        σ * (g (e * β m) - g 0) = m ∧ |β m - √(2 * m / |a|)| ≤ 8 * M * m / |a| ^ 2 := by
    intro e he
    have hee : e * e = 1 := by
      rw [← abs_mul_abs_self, he, one_mul]
    have habs : ∀ J ∈ Icc 0 r, |e * J| = J := fun J hJ => by
      rw [abs_mul, he, one_mul, abs_of_nonneg hJ.1]
    have hle : ∀ J ∈ Icc 0 r, |e * J| ≤ r₁ := fun J hJ => (habs J hJ).trans_le (hJ.2.trans hrr)
    have hder : ∀ J ∈ Icc 0 r, HasDerivAt (fun J => σ * (g (e * J) - g 0))
        (σ * (deriv g (e * J) * e)) J := fun J hJ => by
      have h1 : HasDerivAt g (deriv g (e * J)) (e * J) :=
        ((hg.differentiableOn (by simp)).differentiableAt
          (hU.mem_nhds (hsub _ (hle J hJ)))).hasDerivAt
      have h2 : HasDerivAt (fun J => e * J) e J := by
        simpa using (hasDerivAt_id J).const_mul e
      exact ((h1.comp J h2).sub_const (g 0)).const_mul σ
    have hcont : ContinuousOn (fun J => σ * (g (e * J) - g 0)) (Icc 0 r) := fun J hJ =>
      (hder J hJ).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn (fun J => σ * (g (e * J) - g 0)) (Icc 0 r) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 r) hcont fun J hJ => ?_
      rw [interior_Icc] at hJ
      have hJ' := Ioo_subset_Icc_self hJ
      rw [(hder J hJ').deriv]
      have h1 := he1 _ (hle J hJ')
      rw [habs J hJ'] at h1
      have h2 : |σ * e * (deriv g (e * J) - a * (e * J))| ≤ M * J ^ 2 := by
        rw [abs_mul, abs_mul, hσ1, he, one_mul, one_mul]
        exact h1
      have h3 : σ * e * (deriv g (e * J) - a * (e * J))
          = σ * (deriv g (e * J) * e) - |a| * J := by
        linear_combination (-(σ * a * J)) * hee - J * hσa
      rw [h3] at h2
      have h4 := (abs_le.mp h2).1
      have h5 : M * J * J ≤ |a| / 4 * J :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hJ'.2 hM.le).trans hMr) hJ.1.le
      have h6 := mul_pos hα hJ.1
      linarith [show M * J * J = M * J ^ 2 by ring]
    refine ⟨hmono, exists_branch hα hM hr0 hMr hcont fun J hJ => ?_⟩
    have h1 := he0 _ (hle J hJ)
    rw [habs J hJ] at h1
    have h2 : σ * (g (e * J) - g 0) - |a| / 2 * J ^ 2
        = σ * (g (e * J) - g 0 - a / 2 * (e * J) ^ 2) := by
      linear_combination (J ^ 2 / 2 * σ * a) * hee + J ^ 2 / 2 * hσa
    rw [h2, abs_mul, hσ1, one_mul]
    exact h1
  obtain ⟨hmp, βp, hβp⟩ := hhalf 1 abs_one
  obtain ⟨hmm, βm, hβm⟩ := hhalf (-1) (by rw [abs_neg, abs_one])
  refine ⟨r, hr0, 32 * M * |c| / |a| ^ 2, |a| * r ^ 2 / (8 * |c|), by positivity,
    fun ε hε => ?_⟩
  have hε2 : 2 * ε * |c| ≤ |a| * r ^ 2 / 4 := by
    have h1 := (lt_div_iff₀ (show 0 < 8 * |c| by linarith)).mp hε.2
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun ψ => ε * (|c| - σ * c * Real.cos ψ) := ⟨_, rfl⟩
  have hσκ : |σ * c| = |c| := by rw [abs_mul, hσ1, one_mul]
  have hle : ∀ ψ, |σ * c * Real.cos ψ| ≤ |c| := fun ψ => by
    rw [abs_mul, hσκ]
    exact mul_le_of_le_one_right hc0.le (Real.abs_cos_le_one ψ)
  have hm0 : ∀ ψ, 0 ≤ m ψ := fun ψ => by
    rw [hm]
    exact mul_nonneg hε.1.le (by linarith [(abs_le.mp (hle ψ)).2])
  have hm2 : ∀ ψ, m ψ ≤ 2 * ε * |c| := fun ψ => by
    have h1 : |c| - σ * c * Real.cos ψ ≤ 2 * |c| := by linarith [(abs_le.mp (hle ψ)).1]
    have h2 := mul_le_mul_of_nonneg_left h1 hε.1.le
    rw [hm]
    beta_reduce
    linarith
  have hmI : ∀ ψ, m ψ ∈ Icc 0 (|a| * r ^ 2 / 4) := fun ψ => ⟨hm0 ψ, (hm2 ψ).trans hε2⟩
  -- the equation of the level
  have hlev : ∀ ψ J, g J + ε * c * Real.cos ψ = g 0 + ε * c * κ ↔ σ * (g J - g 0) = m ψ :=
    fun ψ J => by
      rw [hm]
      constructor
      · intro h
        linear_combination σ * h + ε * hσc
      · intro h
        linear_combination σ * h - (g J - g 0 + ε * c * Real.cos ψ - ε * c * κ) * hσσ
          - σ * ε * hσc
  have hzero : ∀ ψ, m ψ = 0 → Real.cos ψ = κ := fun ψ h => by
    rw [hm] at h
    have h1 := (mul_eq_zero.mp h).resolve_left hε.1.ne'
    have h2 : σ * c * (κ - Real.cos ψ) = 0 := by linear_combination h1 + hσc
    have h3 : σ * c ≠ 0 := by
      rw [← abs_pos, hσκ]
      exact hc0
    linarith [(mul_eq_zero.mp h2).resolve_left h3]
  have hin0 : (0 : ℝ) ∈ Icc 0 r := left_mem_Icc.mpr hr0.le
  refine ⟨fun ψ => -βm (m ψ), fun ψ => βp (m ψ), fun ψ => ?_, fun ψ J hJ => ?_, fun ψ hψ => ?_,
    fun ψ₀ hψ₀ => ⟨fun ψ => ?_, ?_⟩⟩
  · have h1 := (hβm _ (hmI ψ)).1
    exact ⟨⟨neg_le_neg h1.2, neg_nonpos.mpr h1.1⟩, (hβp _ (hmI ψ)).1⟩
  · rw [hlev]
    constructor
    · intro h
      rcases le_total 0 J with hJ0 | hJ0
      · refine Or.inr (hmp.injOn ⟨hJ0, hJ.2⟩ (hβp _ (hmI ψ)).1 ?_)
        beta_reduce
        rw [(hβp _ (hmI ψ)).2.1, one_mul]
        exact h
      · refine Or.inl ?_
        beta_reduce
        rw [← hmm.injOn ⟨neg_nonneg.mpr hJ0, by linarith [hJ.1]⟩ (hβm _ (hmI ψ)).1 ?_, neg_neg]
        rw [(hβm _ (hmI ψ)).2.1, neg_one_mul, neg_neg]
        exact h
    · rintro (h | h) <;> beta_reduce at h
      · have h1 := (hβm _ (hmI ψ)).2.1
        rw [neg_one_mul, ← h] at h1
        exact h1
      · have h1 := (hβp _ (hmI ψ)).2.1
        rw [one_mul, ← h] at h1
        exact h1
  · have hne : m ψ ≠ 0 := fun h => hψ (hzero ψ h)
    obtain ⟨h1, h2, -⟩ := hβm _ (hmI ψ)
    obtain ⟨h3, h4, -⟩ := hβp _ (hmI ψ)
    refine ⟨neg_neg_of_pos (h1.1.lt_of_ne fun h => hne ?_),
      h3.1.lt_of_ne fun h => hne ?_⟩
    · rw [← h2, ← h, mul_zero, sub_self, mul_zero]
    · rw [← h4, ← h, mul_zero, sub_self, mul_zero]
  · have hmψ : m ψ ≤ m ψ₀ := by
      refine (hm2 ψ).trans_eq ?_
      rw [hm]
      beta_reduce
      rw [hψ₀]
      linear_combination (-ε) * hσc
    have h1 : βp (m ψ) ≤ βp (m ψ₀) := by
      refine (hmp.le_iff_le (hβp _ (hmI ψ)).1 (hβp _ (hmI ψ₀)).1).mp ?_
      rw [(hβp _ (hmI ψ)).2.1, (hβp _ (hmI ψ₀)).2.1]
      exact hmψ
    have h2 : βm (m ψ) ≤ βm (m ψ₀) := by
      refine (hmm.le_iff_le (hβm _ (hmI ψ)).1 (hβm _ (hmI ψ₀)).1).mp ?_
      rw [(hβm _ (hmI ψ)).2.1, (hβm _ (hmI ψ₀)).2.1]
      exact hmψ
    linarith
  · have hmψ : m ψ₀ = 2 * ε * |c| := by
      rw [hm]
      beta_reduce
      rw [hψ₀]
      linear_combination ε * hσc
    have h1 := (hβp _ (hmI ψ₀)).2.2
    have h2 := (hβm _ (hmI ψ₀)).2.2
    have h3 : √(2 * m ψ₀ / |a|) = 2 * √(ε * |c / a|) := by
      rw [hmψ, abs_div, show 2 * (2 * ε * |c|) / |a| = 2 ^ 2 * (ε * (|c| / |a|)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq two_pos.le]
    have h4 : 8 * M * m ψ₀ / |a| ^ 2 = 16 * M * |c| / |a| ^ 2 * ε := by
      rw [hmψ]
      ring
    rw [h3, h4] at h1 h2
    have h5 : 32 * M * |c| / |a| ^ 2 * ε = 2 * (16 * M * |c| / |a| ^ 2 * ε) := by ring
    rw [h5]
    beta_reduce
    have h6 := abs_le.mp h1
    have h7 := abs_le.mp h2
    exact abs_le.mpr ⟨by linarith [h6.1, h7.1], by linarith [h6.2, h7.2]⟩

variable {n : ℕ}

/-- The motions of a function `H(φ, I)` on the time set `T`: `φ' = ∂H/∂I`, `I' = -∂H/∂φ`. -/
def IsAngleActionMotion (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (T : Set ℝ)
    (φ I : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t ∈ T, HasDerivAt φ (gradient (fun J => H (φ t) J) (I t)) t ∧
    HasDerivAt I (-gradient (fun θ => H θ (I t)) (φ t)) t

/-- The function `K(ψ, J) = H₀(I_* + J z) + ε c cos ψ` of a resonance. -/
noncomputable def resonanceHam (H₀ : EuclideanSpace ℝ (Fin n) → ℝ) (I₀ z : EuclideanSpace ℝ (Fin n))
    (ε c ψ J : ℝ) : ℝ :=
  H₀ (I₀ + J • z) + ε * c * Real.cos ψ

/-- The Hessian form `⟨z, H₀''(I_*) z⟩`. -/
noncomputable def resonanceCurvature (H₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (I₀ z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (fderiv ℝ H₀) I₀ z z

variable {H₀ : EuclideanSpace ℝ (Fin n) → ℝ} {I₀ z : EuclideanSpace ℝ (Fin n)}
  {P : Set (EuclideanSpace ℝ (Fin n))}

theorem hasDerivAt_add_smul (I₀ z : EuclideanSpace ℝ (Fin n)) (J : ℝ) :
    HasDerivAt (fun J : ℝ => I₀ + J • z) z J := by
  simpa using ((hasDerivAt_id J).smul_const z).const_add I₀

/-- The energy on the line `I = I_* + J z`: domain, smoothness and the first derivatives. -/
theorem line_facts (hP : IsOpen P) (hI₀ : I₀ ∈ P) (hH : ContDiffOn ℝ ∞ H₀ P) :
    IsOpen ((fun J : ℝ => I₀ + J • z) ⁻¹' P) ∧ (0 : ℝ) ∈ (fun J : ℝ => I₀ + J • z) ⁻¹' P ∧
    ContDiffOn ℝ ∞ (fun J : ℝ => H₀ (I₀ + J • z)) ((fun J : ℝ => I₀ + J • z) ⁻¹' P) ∧
    (∀ J : ℝ, I₀ + J • z ∈ P →
      HasDerivAt (fun J : ℝ => H₀ (I₀ + J • z)) (fderiv ℝ H₀ (I₀ + J • z) z) J) ∧
    deriv (deriv fun J : ℝ => H₀ (I₀ + J • z)) 0 = resonanceCurvature H₀ I₀ z := by
  have hs : ContDiff ℝ ∞ fun J : ℝ => I₀ + J • z :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have ho : IsOpen ((fun J : ℝ => I₀ + J • z) ⁻¹' P) := hP.preimage hs.continuous
  have hd : ∀ J : ℝ, I₀ + J • z ∈ P →
      HasDerivAt (fun J : ℝ => H₀ (I₀ + J • z)) (fderiv ℝ H₀ (I₀ + J • z) z) J := fun J hJ =>
    HasFDerivAt.comp_hasDerivAt (l := H₀) (f := fun J : ℝ => I₀ + J • z) J
      ((hH.differentiableOn (by simp)).differentiableAt (hP.mem_nhds hJ)).hasFDerivAt
      (hasDerivAt_add_smul I₀ z J)
  have h0 : I₀ + (0 : ℝ) • z = I₀ := by rw [zero_smul, add_zero]
  have h0' : I₀ + (0 : ℝ) • z ∈ P := by rwa [h0]
  refine ⟨ho, h0', hH.comp hs.contDiffOn fun J hJ => hJ, hd, ?_⟩
  have h1 : (deriv fun J : ℝ => H₀ (I₀ + J • z)) =ᶠ[𝓝 0] fun J => fderiv ℝ H₀ (I₀ + J • z) z := by
    filter_upwards [ho.mem_nhds h0'] with J hJ using (hd J hJ).deriv
  have h2 : HasFDerivAt (fderiv ℝ H₀) (fderiv ℝ (fderiv ℝ H₀) (I₀ + (0 : ℝ) • z))
      (I₀ + (0 : ℝ) • z) :=
    (((hH.fderiv_of_isOpen hP (m := ∞) (by simp)).differentiableOn (by simp)).differentiableAt
      (hP.mem_nhds h0')).hasFDerivAt
  have h3 : HasDerivAt (fun J : ℝ => fderiv ℝ H₀ (I₀ + J • z))
      (fderiv ℝ (fderiv ℝ H₀) (I₀ + (0 : ℝ) • z) z) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ H₀) (f := fun J : ℝ => I₀ + J • z) 0 h2
      (hasDerivAt_add_smul I₀ z 0)
  have h4 : HasDerivAt (fun J : ℝ => fderiv ℝ H₀ (I₀ + J • z) z)
      (fderiv ℝ (fderiv ℝ H₀) (I₀ + (0 : ℝ) • z) z z) 0 := by
    simpa using h3.clm_apply (hasDerivAt_const 0 z)
  rw [h1.deriv_eq, h4.deriv, h0, resonanceCurvature]

theorem hasDerivAt_mul_cos (b ψ : ℝ) :
    HasDerivAt (fun ψ => b * Real.cos ψ) (-(b * Real.sin ψ)) ψ := by
  simpa using (Real.hasDerivAt_cos ψ).const_mul b

theorem deriv_resonanceHam_angle (ε c ψ J : ℝ) :
    deriv (fun x => resonanceHam H₀ I₀ z ε c x J) ψ = -(ε * c * Real.sin ψ) :=
  ((hasDerivAt_mul_cos (ε * c) ψ).const_add _).deriv

theorem deriv_resonanceHam_action (ε c ψ J : ℝ) :
    deriv (fun x => resonanceHam H₀ I₀ z ε c ψ x) J
      = deriv (fun x : ℝ => H₀ (I₀ + x • z)) J :=
  deriv_add_const _

/-- **Proposition (near a resonance), claim 1.** Let `z ≠ 0`, and let `(φ, I)` be a motion of
`H₀(I) + ε c cos⟨z, φ⟩` on an open interval that starts on the line `I = I_* + J z`. Then it stays
on this line, and `ψ = ⟨z, φ⟩` and `J` satisfy Hamilton's equations with the function
`K(ψ, J) = H₀(I_* + J z) + ε c cos ψ`. The components of `z` need not be integers here, and the
angles are real numbers. -/
@[book "prop:kam-resonance-pendulum"]
theorem resonance_line (hP : IsOpen P) (hH : ContDiffOn ℝ ∞ H₀ P) (hz : z ≠ 0) {ε c : ℝ}
    {T : Set ℝ} (hT : IsOpen T) (hTc : IsPreconnected T) {φ I : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsAngleActionMotion (fun θ J => H₀ J + ε * c * Real.cos (inner ℝ z θ)) T φ I)
    (hmem : ∀ t ∈ T, I t ∈ P) {t₀ J₀ : ℝ} (ht₀ : t₀ ∈ T) (h0 : I t₀ = I₀ + J₀ • z) :
    ∃ J : ℝ → ℝ, J t₀ = J₀ ∧ ∀ t ∈ T, I t = I₀ + J t • z ∧
      HasDerivAt (fun s => inner ℝ z (φ s))
        (deriv (fun x => resonanceHam H₀ I₀ z ε c (inner ℝ z (φ t)) x) (J t)) t ∧
      HasDerivAt J (-deriv (fun x => resonanceHam H₀ I₀ z ε c x (J t)) (inner ℝ z (φ t))) t := by
  have hzz : inner ℝ z z ≠ (0 : ℝ) := inner_self_ne_zero.mpr hz
  -- the equation of the actions
  have hI : ∀ t ∈ T, HasDerivAt I ((ε * c * Real.sin (inner ℝ z (φ t))) • z) t := fun t ht => by
    have h1 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin n) => inner ℝ z θ) (innerSL ℝ z) (φ t) :=
      (innerSL ℝ z).hasFDerivAt
    have h2 : HasFDerivAt
        (fun θ : EuclideanSpace ℝ (Fin n) => H₀ (I t) + ε * c * Real.cos (inner ℝ z θ))
        (-(ε * c * Real.sin (inner ℝ z (φ t))) • innerSL ℝ z) (φ t) :=
      ((hasDerivAt_mul_cos (ε * c) _).comp_hasFDerivAt (φ t) h1).const_add _
    have h3 : HasGradientAt
        (fun θ : EuclideanSpace ℝ (Fin n) => H₀ (I t) + ε * c * Real.cos (inner ℝ z θ))
        (-(ε * c * Real.sin (inner ℝ z (φ t))) • z) (φ t) := by
      refine hasGradientAt_iff_hasFDerivAt.mpr (h2.congr_fderiv ?_)
      ext v
      simp
    have h4 := (hsol t ht).2
    beta_reduce at h4
    rw [h3.gradient, neg_smul, neg_neg] at h4
    exact h4
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ, J = fun t => J₀ + inner ℝ z (I t - I t₀) / inner ℝ z z :=
    ⟨_, rfl⟩
  have hJd : ∀ t ∈ T, HasDerivAt J (ε * c * Real.sin (inner ℝ z (φ t))) t := fun t ht => by
    have h1 := (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt t ((hI t ht).sub_const (I t₀))
    have h2 := (h1.div_const (inner ℝ z z)).const_add J₀
    rw [hJ]
    refine h2.congr_deriv ?_
    rw [innerSL_apply_apply, inner_smul_right, mul_div_cancel_right₀ _ hzz]
  have hJ0 : J t₀ = J₀ := by
    rw [hJ]
    simp
  have hline : ∀ t ∈ T, I t = I₀ + J t • z := fun t ht => by
    have h1 : ∀ s ∈ T, HasDerivAt (fun s => I s - J s • z) 0 s := fun s hs => by
      refine ((hI s hs).sub ((hJd s hs).smul_const z)).congr_deriv ?_
      rw [sub_self]
    have h2 := eq_of_hasDerivAt_zero hT hTc h1 ht ht₀
    beta_reduce at h2
    rw [hJ0, h0, add_sub_cancel_right] at h2
    rw [← h2, sub_add_cancel]
  refine ⟨J, hJ0, fun t ht => ⟨hline t ht, ?_, ?_⟩⟩
  · have h1 : HasDerivAt (fun s => inner ℝ z (φ s)) (inner ℝ z (gradient
        (fun J => H₀ J + ε * c * Real.cos (inner ℝ z (φ t))) (I t))) t :=
      (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt t (hsol t ht).1
    refine h1.congr_deriv ?_
    have h2 : I₀ + J t • z ∈ P := hline t ht ▸ hmem t ht
    have h3 : HasDerivAt (fun x : ℝ => H₀ (I₀ + x • z)) (fderiv ℝ H₀ (I₀ + J t • z) z) (J t) :=
      HasFDerivAt.comp_hasDerivAt (l := H₀) (f := fun x : ℝ => I₀ + x • z) (J t)
        ((hH.differentiableOn (by simp)).differentiableAt (hP.mem_nhds h2)).hasFDerivAt
        (hasDerivAt_add_smul I₀ z (J t))
    rw [deriv_resonanceHam_action, h3.deriv, real_inner_comm, inner_gradient_left,
      fderiv_add_const, hline t ht]
  · rw [deriv_resonanceHam_angle, neg_neg]
    exact hJd t ht

/-- **Proposition (near a resonance), the expansion in claim 1.** If `⟨z, ν(I_*)⟩ = 0`, where
`ν = ∂H₀/∂I`, then `K(ψ, J) = H₀(I_*) + a J² / 2 + ε c cos ψ + O(J³)` with
`a = ⟨z, H₀''(I_*) z⟩`. -/
@[book "prop:kam-resonance-pendulum"]
theorem resonance_expansion (hP : IsOpen P) (hI₀ : I₀ ∈ P) (hH : ContDiffOn ℝ ∞ H₀ P)
    (hres : inner ℝ z (gradient H₀ I₀) = 0) : ∃ r > 0, ∃ M, ∀ ε c ψ J, |J| ≤ r →
    |resonanceHam H₀ I₀ z ε c ψ J
      - (H₀ I₀ + resonanceCurvature H₀ I₀ z / 2 * J ^ 2 + ε * c * Real.cos ψ)| ≤ M * |J| ^ 3 := by
  obtain ⟨ho, h0, hs, hd, h2⟩ := line_facts (z := z) hP hI₀ hH
  have hg0 : deriv (fun J : ℝ => H₀ (I₀ + J • z)) 0 = 0 := by
    rw [(hd 0 h0).deriv, zero_smul, add_zero, ← inner_gradient_left, real_inner_comm]
    exact hres
  obtain ⟨r, hr, M, -, -, -, h3⟩ := exists_expansion ho h0 hs hg0
  refine ⟨r, hr, M, fun ε c ψ J hJ => ?_⟩
  have h4 := h3 J hJ
  rw [h2, zero_smul, add_zero] at h4
  rw [resonanceHam]
  refine Eq.trans_le (congrArg abs ?_) h4
  ring

/-- **Proposition (near a resonance), claim 2.** Let `⟨z, ν(I_*)⟩ = 0`, `a ≠ 0`, `c ≠ 0` and
`ε > 0`, and let `cos ψ₀ = -sign(a c)`. Then the field of `K` vanishes at `(ψ₀, 0)`, and its
linear part `L` there satisfies `L² = -ε |a c|`. So the solutions of the linear equation `w' = L w`
satisfy `w'' = -ε |a c| w`, and the small oscillations have the frequency `√(ε |a c|)`. The point is
a strict local minimum of `sign(a) K`, and `K` is constant along the motions. This is what Lean says
for the word center.

Partial: That the orbits near the point are closed curves is left out. -/
@[book "prop:kam-resonance-pendulum"]
theorem resonance_center (hP : IsOpen P) (hI₀ : I₀ ∈ P) (hH : ContDiffOn ℝ ∞ H₀ P)
    (hres : inner ℝ z (gradient H₀ I₀) = 0) {a c ε : ℝ} (ha : a = resonanceCurvature H₀ I₀ z)
    (ha0 : a ≠ 0) (hc : c ≠ 0) (hε : 0 < ε) {ψ₀ : ℝ} (hψ₀ : Real.cos ψ₀ = -Real.sign (a * c)) :
    (∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivAt (fun w : ℝ × ℝ => (deriv (fun x => resonanceHam H₀ I₀ z ε c w.1 x) w.2,
        -deriv (fun x => resonanceHam H₀ I₀ z ε c x w.2) w.1)) L (ψ₀, 0) ∧
      ∀ w, L (L w) = -(√(ε * |a * c|) ^ 2) • w) ∧
    deriv (fun x => resonanceHam H₀ I₀ z ε c ψ₀ x) 0 = 0 ∧
    deriv (fun x => resonanceHam H₀ I₀ z ε c x 0) ψ₀ = 0 ∧
    ∃ δ > 0, ∀ ψ J, |ψ - ψ₀| < δ → |J| < δ → (ψ, J) ≠ (ψ₀, 0) →
      0 < Real.sign a * (resonanceHam H₀ I₀ z ε c ψ J - resonanceHam H₀ I₀ z ε c ψ₀ 0) := by
  obtain ⟨ho, h0, hs, hd, h2⟩ := line_facts (z := z) hP hI₀ hH
  have hg0 : deriv (fun J : ℝ => H₀ (I₀ + J • z)) 0 = 0 := by
    rw [(hd 0 h0).deriv, zero_smul, add_zero, ← inner_gradient_left, real_inner_comm]
    exact hres
  rw [← ha] at h2
  obtain ⟨hσa, hσσ, hσ1⟩ := sign_facts ha0
  obtain ⟨hκa, hκκ, -⟩ := sign_facts (mul_ne_zero ha0 hc)
  have hσc := sign_mul_abs ha0 hc
  have hsin : Real.sin ψ₀ = 0 := by
    have h3 := Real.sin_sq_add_cos_sq ψ₀
    rw [hψ₀] at h3
    refine pow_eq_zero_iff two_ne_zero |>.mp ?_
    linear_combination h3 - hκκ
  refine ⟨⟨(a • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((ε * c * Real.cos ψ₀) • ContinuousLinearMap.fst ℝ ℝ ℝ), ?_, fun w => ?_⟩, ?_, ?_, ?_⟩
  · have h3 : (fun w : ℝ × ℝ => (deriv (fun x => resonanceHam H₀ I₀ z ε c w.1 x) w.2,
        -deriv (fun x => resonanceHam H₀ I₀ z ε c x w.2) w.1))
        = fun w => (deriv (fun J : ℝ => H₀ (I₀ + J • z)) w.2, ε * c * Real.sin w.1) :=
      funext fun w => by
        rw [deriv_resonanceHam_action, deriv_resonanceHam_angle, neg_neg]
    rw [h3]
    have h4 : HasDerivAt (deriv fun J : ℝ => H₀ (I₀ + J • z)) a 0 := by
      rw [← h2]
      exact (((hs.deriv_of_isOpen ho (m := ∞) (by simp)).differentiableOn
        (by simp)).differentiableAt (ho.mem_nhds h0)).hasDerivAt
    have h5 : HasDerivAt (fun x => ε * c * Real.sin x) (ε * c * Real.cos ψ₀) ψ₀ :=
      (Real.hasDerivAt_sin ψ₀).const_mul (ε * c)
    exact (HasDerivAt.comp_hasFDerivAt (h₂ := deriv fun J : ℝ => H₀ (I₀ + J • z))
        (f := Prod.snd) ((ψ₀, 0) : ℝ × ℝ) h4 hasFDerivAt_snd).prodMk
      (HasDerivAt.comp_hasFDerivAt (h₂ := fun x => ε * c * Real.sin x)
        (f := Prod.fst) ((ψ₀, 0) : ℝ × ℝ) h5 hasFDerivAt_fst)
  · rw [Real.sq_sqrt (mul_nonneg hε.le (abs_nonneg _)), hψ₀, ← hκa]
    refine Prod.ext ?_ ?_
    · simp
      ring
    · simp
      ring
  · rw [deriv_resonanceHam_action]
    exact hg0
  · rw [deriv_resonanceHam_angle, hsin, mul_zero, neg_zero]
  · obtain ⟨r, hr, M, hM, -, -, h3⟩ := exists_expansion ho h0 hs hg0
    rw [h2] at h3
    have hα : 0 < |a| := abs_pos.mpr ha0
    refine ⟨min (min r (|a| / (4 * M))) Real.pi, lt_min (lt_min hr (div_pos hα (by linarith)))
      Real.pi_pos, fun ψ J hψ hJ hne => ?_⟩
    have hJr : |J| ≤ r := (hJ.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
    have hJM : M * |J| ≤ |a| / 4 := by
      have h4 := (hJ.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
      rw [le_div_iff₀ (by linarith)] at h4
      linarith
    have hψπ : |ψ - ψ₀| < Real.pi := hψ.trans_le (min_le_right _ _)
    -- the part of the action
    have h5 : |a| / 4 * J ^ 2 ≤
        Real.sign a * (H₀ (I₀ + J • z) - H₀ (I₀ + (0 : ℝ) • z)) := by
      have h6 := h3 J hJr
      have h7 : |Real.sign a * (H₀ (I₀ + J • z) - H₀ (I₀ + (0 : ℝ) • z) - a / 2 * J ^ 2)|
          ≤ M * |J| ^ 3 := by
        rw [abs_mul, hσ1, one_mul]
        exact h6
      have h8 := (abs_le.mp h7).1
      have h9 := mul_le_mul_of_nonneg_right hJM (sq_nonneg J)
      have h10 : M * |J| * J ^ 2 = M * |J| ^ 3 := by
        rw [← sq_abs J]
        ring
      have h11 : Real.sign a * (H₀ (I₀ + J • z) - H₀ (I₀ + (0 : ℝ) • z) - a / 2 * J ^ 2)
          = Real.sign a * (H₀ (I₀ + J • z) - H₀ (I₀ + (0 : ℝ) • z)) - |a| / 2 * J ^ 2 := by
        linear_combination (-(J ^ 2 / 2)) * hσa
      linarith
    -- the part of the angle
    have h12 : Real.cos ψ = Real.cos ψ₀ * Real.cos (ψ - ψ₀) := by
      have h13 := Real.cos_add ψ₀ (ψ - ψ₀)
      rw [hsin, zero_mul, sub_zero, add_sub_cancel] at h13
      exact h13
    have h14 : Real.sign a * (resonanceHam H₀ I₀ z ε c ψ J - resonanceHam H₀ I₀ z ε c ψ₀ 0)
        = Real.sign a * (H₀ (I₀ + J • z) - H₀ (I₀ + (0 : ℝ) • z))
          + ε * |c| * (1 - Real.cos (ψ - ψ₀)) := by
      rw [resonanceHam, resonanceHam, h12, hψ₀]
      linear_combination (ε * (1 - Real.cos (ψ - ψ₀))) * hσc
    rw [h14]
    have h15 : 0 < ε * |c| := mul_pos hε (abs_pos.mpr hc)
    have h16 : 0 ≤ 1 - Real.cos (ψ - ψ₀) := sub_nonneg.mpr (Real.cos_le_one _)
    have h17 : 0 ≤ |a| / 4 * J ^ 2 := by positivity
    have h18 := mul_nonneg h15.le h16
    rcases eq_or_ne J 0 with hJ0 | hJ0
    · have h19 : ψ - ψ₀ ≠ 0 := fun h => hne (by rw [hJ0, sub_eq_zero.mp h])
      have h20 : Real.cos (ψ - ψ₀) ≠ 1 := fun h => h19
        ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [(abs_lt.mp hψπ).1, Real.pi_pos])
          (by linarith [(abs_lt.mp hψπ).2, Real.pi_pos])).mp h)
      have h21 := mul_pos h15 (h16.lt_of_ne fun h => h20 (by linarith))
      linarith
    · have h22 : 0 < |a| / 4 * J ^ 2 := by positivity
      linarith

/-- **Proposition (near a resonance), claim 3.** Let `⟨z, ν(I_*)⟩ = 0`, `a ≠ 0` and `c ≠ 0`. There
are `r > 0`, `C` and `ε₀ > 0` such that for `0 < ε < ε₀` the level of `K` through the saddle points
`J = 0`, `cos ψ = sign(a c)` consists for `|J| ≤ r` of the two graphs `J₋(ψ) ≤ 0 ≤ J₊(ψ)`. They
meet only at the saddle points, so they enclose the centers `J = 0`, `cos ψ₀ = -sign(a c)`. The
width `J₊ - J₋` is greatest at the centers, and there it differs from `4 √(ε |c / a|)` by at most
`C ε`. -/
@[book "prop:kam-resonance-pendulum"]
theorem resonance_width (hP : IsOpen P) (hI₀ : I₀ ∈ P) (hH : ContDiffOn ℝ ∞ H₀ P)
    (hres : inner ℝ z (gradient H₀ I₀) = 0) {a c : ℝ} (ha : a = resonanceCurvature H₀ I₀ z)
    (ha0 : a ≠ 0) (hc : c ≠ 0) :
    ∃ r > 0, ∃ C, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ Jm Jp : ℝ → ℝ,
      (∀ ψ, Jm ψ ∈ Icc (-r) 0 ∧ Jp ψ ∈ Icc 0 r) ∧
      (∀ ψₛ, Real.cos ψₛ = Real.sign (a * c) → ∀ ψ, ∀ J ∈ Icc (-r) r,
        (resonanceHam H₀ I₀ z ε c ψ J = resonanceHam H₀ I₀ z ε c ψₛ 0 ↔ J = Jm ψ ∨ J = Jp ψ)) ∧
      (∀ ψ, Real.cos ψ ≠ Real.sign (a * c) → Jm ψ < 0 ∧ 0 < Jp ψ) ∧
      ∀ ψ₀, Real.cos ψ₀ = -Real.sign (a * c) → (∀ ψ, Jp ψ - Jm ψ ≤ Jp ψ₀ - Jm ψ₀) ∧
        |Jp ψ₀ - Jm ψ₀ - 4 * √(ε * |c / a|)| ≤ C * ε := by
  obtain ⟨ho, h0, hs, hd, h2⟩ := line_facts (z := z) hP hI₀ hH
  have hg0 : deriv (fun J : ℝ => H₀ (I₀ + J • z)) 0 = 0 := by
    rw [(hd 0 h0).deriv, zero_smul, add_zero, ← inner_gradient_left, real_inner_comm]
    exact hres
  obtain ⟨r, hr, C, ε₀, hε₀, h3⟩ := exists_island ho h0 hs hg0 (ha.trans h2.symm) ha0 hc
  refine ⟨r, hr, C, ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨Jm, Jp, h4, h5, h6, h7⟩ := h3 ε hε
  refine ⟨Jm, Jp, h4, fun ψₛ hψₛ ψ J hJ => ?_, h6, h7⟩
  rw [resonanceHam, resonanceHam, hψₛ]
  exact h5 ψ J hJ

end Resonance

end

end Math3.C8
