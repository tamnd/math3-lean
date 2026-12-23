/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# C8 Classical Mechanics: the derivative of a flow

Tools for Chapters 7 to 11. For an equation `x' = V(t, x)` with a field `V` of class `C¹` on an open
set, the state at a later time depends on the state at the start in a differentiable way, and the
derivative solves the variational equation. Mathlib has the existence and the uniqueness of the
solutions, but not this theorem. We also prove that a linear equation has a solution on the whole
interval where its coefficients are continuous.
-/

namespace Math3.C8

open Set Filter Metric
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Linear equations -/

/-- The map that keeps the ball of radius `R` about `0` and draws all other points to its
boundary. -/
noncomputable def retract (R : ℝ) (y : E) : E := (R / max R ‖y‖) • y

theorem norm_retract_le_left {R : ℝ} (hR : 0 < R) (y : E) : ‖retract R y‖ ≤ R := by
  have h1 : 0 < max R ‖y‖ := lt_max_of_lt_left hR
  rw [retract, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le h1.le), div_mul_eq_mul_div,
    div_le_iff₀ h1]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

theorem norm_retract_le_right {R : ℝ} (hR : 0 < R) (y : E) : ‖retract R y‖ ≤ ‖y‖ := by
  have h1 : 0 < max R ‖y‖ := lt_max_of_lt_left hR
  rw [retract, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le h1.le)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one h1).mpr (le_max_left _ _))

theorem retract_of_le {R : ℝ} (hR : 0 < R) {y : E} (hy : ‖y‖ ≤ R) : retract R y = y := by
  rw [retract, max_eq_left hy, div_self hR.ne', one_smul]

theorem norm_retract_sub_le {R : ℝ} (hR : 0 < R) (x y : E) :
    ‖retract R x - retract R y‖ ≤ 2 * ‖x - y‖ := by
  have h1 : 0 < max R ‖x‖ := lt_max_of_lt_left hR
  have h2 : 0 < max R ‖y‖ := lt_max_of_lt_left hR
  have e1 : retract R x - retract R y =
      (R / max R ‖x‖) • (x - y) + (R / max R ‖x‖ - R / max R ‖y‖) • y := by
    rw [retract, retract, smul_sub, sub_smul]
    abel
  have b1 : ‖(R / max R ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le h1.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one h1).mpr (le_max_left _ _))
  have b2 : ‖(R / max R ‖x‖ - R / max R ‖y‖) • y‖ ≤ ‖x - y‖ := by
    have e2 : R / max R ‖x‖ - R / max R ‖y‖ =
        R / max R ‖x‖ * ((max R ‖y‖ - max R ‖x‖) / max R ‖y‖) := by
      field_simp
    have b3 : |max R ‖y‖ - max R ‖x‖| ≤ ‖x - y‖ := by
      have b6 : |max R ‖y‖ - max R ‖x‖| ≤ |‖y‖ - ‖x‖| := by
        rw [max_comm R, max_comm R]
        exact abs_max_sub_max_le_abs ‖y‖ ‖x‖ R
      refine b6.trans ?_
      rw [norm_sub_rev]
      exact abs_norm_sub_norm_le y x
    have n1 : ‖R / max R ‖x‖‖ = R / max R ‖x‖ := Real.norm_of_nonneg (div_nonneg hR.le h1.le)
    have n2 : ‖(max R ‖y‖ - max R ‖x‖) / max R ‖y‖‖ = |max R ‖y‖ - max R ‖x‖| / max R ‖y‖ := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos h2]
    rw [norm_smul, e2, norm_mul, n1, n2]
    have b4 : R / max R ‖x‖ ≤ 1 := (div_le_one h1).mpr (le_max_left _ _)
    have b5 : |max R ‖y‖ - max R ‖x‖| / max R ‖y‖ * ‖y‖ ≤ ‖x - y‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h2]
      exact mul_le_mul b3 (le_max_right _ _) (norm_nonneg _) (norm_nonneg _)
    calc R / max R ‖x‖ * (|max R ‖y‖ - max R ‖x‖| / max R ‖y‖) * ‖y‖
        = R / max R ‖x‖ * (|max R ‖y‖ - max R ‖x‖| / max R ‖y‖ * ‖y‖) := by ring
      _ ≤ 1 * ‖x - y‖ := mul_le_mul b4 b5 (by positivity) zero_le_one
      _ = ‖x - y‖ := one_mul _
  rw [e1]
  linarith [norm_add_le ((R / max R ‖x‖) • (x - y)) ((R / max R ‖x‖ - R / max R ‖y‖) • y)]

/-- The exponential comparison function and its derivative. -/
theorem hasDerivAt_exp_bound (c N a t : ℝ) :
    HasDerivAt (fun t => c * Real.exp (N * (t - a))) (N * (c * Real.exp (N * (t - a)))) t := by
  have h1 : HasDerivAt (fun t => N * (t - a)) (N * 1) t :=
    ((hasDerivAt_id t).sub_const a).const_mul N
  exact (h1.exp.const_mul c).congr_deriv (by ring)

theorem hasDerivWithinAt_Ici {f : ℝ → E} {f' : E} {a b t : ℝ}
    (h : HasDerivWithinAt f f' (Icc a b) t) (ht : t ∈ Ico a b) :
    HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- A linear equation `y' = A(t) y` with a continuous coefficient on `[a, b]` has a solution on all
of `[a, b]` for each value at `a`. -/
theorem exists_linear_solution [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (y₀ : E) :
    ∃ y : ℝ → E, y a = y₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt y (A t (y t)) (Icc a b) t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ‖A t‖ ≤ M :=
    ⟨max C 0, le_max_right _ _, fun t ht => (hC t ht).trans (le_max_left _ _)⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (‖y₀‖ + 1) * Real.exp ((M + 1) * (b - a)) := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; positivity
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hP : IsPicardLindelof (fun t y => A t (retract R y)) (tmin := a) (tmax := b)
      ⟨a, left_mem_Icc.mpr hab⟩ y₀ (Real.toNNReal (M * R * (b - a))) 0 (Real.toNNReal (M * R))
      (Real.toNNReal (M * 2)) := by
    refine ⟨fun t ht => ?_, fun y _ => ?_, fun t ht y _ => ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (by positivity)]
      calc ‖A t (retract R x - retract R y)‖ ≤ ‖A t‖ * ‖retract R x - retract R y‖ :=
            (A t).le_opNorm _
        _ ≤ M * (2 * ‖x - y‖) :=
            mul_le_mul (hM t ht) (norm_retract_sub_le hR x y) (norm_nonneg _) hM0
        _ = M * 2 * ‖x - y‖ := by ring
    · exact hA.clm_apply continuousOn_const
    · rw [Real.coe_toNNReal _ (by positivity)]
      exact ((A t).le_opNorm _).trans
        (mul_le_mul (hM t ht) (norm_retract_le_left hR y) (norm_nonneg _) hM0)
    · rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), sub_self,
        max_eq_left hba, NNReal.coe_zero, sub_zero]
  obtain ⟨y, hy0, hy⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hbound : ∀ ⦃t⦄, t ∈ Icc a b →
      ‖y t‖ ≤ (‖y₀‖ + 1) * Real.exp ((M + 1) * (t - a)) := by
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      (fun t ht => (hy t ht).continuousWithinAt)
      (fun t ht => hasDerivWithinAt_Ici (hy t (Ico_subset_Icc_self ht)) ht) ?_
      (hasDerivAt_exp_bound _ _ _) fun t ht h => ?_
    · have h1 : y a = y₀ := hy0
      rw [h1, sub_self, mul_zero, Real.exp_zero, mul_one]
      linarith
    · have hpos : 0 < (‖y₀‖ + 1) * Real.exp ((M + 1) * (t - a)) := by positivity
      rw [← h] at hpos ⊢
      calc ‖A t (retract R (y t))‖ ≤ M * ‖y t‖ := ((A t).le_opNorm _).trans
            (mul_le_mul (hM t (Ico_subset_Icc_self ht)) (norm_retract_le_right hR _)
              (norm_nonneg _) hM0)
        _ < (M + 1) * ‖y t‖ := by linarith
  refine ⟨y, hy0, fun t ht => ?_⟩
  have h1 : ‖y t‖ ≤ R := by
    refine (hbound ht).trans ?_
    rw [hRdef]
    have h2 : (M + 1) * (t - a) ≤ (M + 1) * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity)
  have h2 := hy t ht
  rwa [retract_of_le hR h1] at h2

/-! ### Solutions near a solution -/

section Near

variable {V : ℝ × E → E} {Ω : Set (ℝ × E)} {a b : ℝ} {x : ℝ → E}

/-- Near a compact piece of a curve the field is close to its linear part along the curve, uniformly
in the time. -/
theorem exists_tube (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ 1 V Ω) (hx : ContinuousOn x (Icc a b))
    (hm : ∀ t ∈ Icc a b, (t, x t) ∈ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ y, ‖y - x t‖ < δ →
      ‖V (t, y) - V (t, x t) - fderiv ℝ V (t, x t) (0, y - x t)‖ ≤ ε * ‖y - x t‖ := by
  have hD : ContinuousOn (fderiv ℝ V) Ω := hV.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hloc : ∀ p : Ω, ∃ ρ > 0, ball (p : ℝ × E) ρ ⊆ Ω ∧
      ∀ q ∈ ball (p : ℝ × E) ρ, ‖fderiv ℝ V q - fderiv ℝ V p‖ < ε / 2 := by
    intro p
    have h1 : ∀ᶠ q in 𝓝 (p : ℝ × E), q ∈ Ω ∧ ‖fderiv ℝ V q - fderiv ℝ V p‖ < ε / 2 := by
      have h2 := (hD.continuousAt (hΩ.mem_nhds p.2)).eventually
        (ball_mem_nhds (fderiv ℝ V p) (half_pos hε))
      filter_upwards [hΩ.mem_nhds p.2, h2] with q hq1 hq2
      exact ⟨hq1, by rwa [dist_eq_norm] at hq2⟩
    obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.mp h1
    exact ⟨ρ, hρ, fun q hq => (h3 q hq).1, fun q hq => (h3 q hq).2⟩
  choose ρ hρ hρ1 hρ2 using hloc
  have hK : IsCompact ((fun t => (t, x t)) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hx)
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (c := fun p : Ω => ball (p : ℝ × E) (ρ p))
    hK (fun _ => isOpen_ball) (by
      rintro _ ⟨t, ht, rfl⟩
      exact mem_iUnion.mpr ⟨⟨_, hm t ht⟩, mem_ball_self (hρ _)⟩)
  refine ⟨δ, hδ, fun t ht y hy => ?_⟩
  obtain ⟨p, hp⟩ := hL _ (mem_image_of_mem _ ht)
  have e1 : ((t, y) : ℝ × E) - (t, x t) = (0, y - x t) := by rw [Prod.mk_sub_mk, sub_self]
  have e2 : ‖((0 : ℝ), y - x t)‖ = ‖y - x t‖ := by
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  have m1 : ((t, x t) : ℝ × E) ∈ ball (p : ℝ × E) (ρ p) := hp (mem_ball_self hδ)
  have m2 : ((t, y) : ℝ × E) ∈ ball (p : ℝ × E) (ρ p) := by
    refine hp ?_
    rw [mem_ball, dist_eq_norm, e1, e2]
    exact hy
  have h1 := (convex_ball (p : ℝ × E) (ρ p)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := V) (f' := fderiv ℝ V) (φ := fderiv ℝ V (t, x t)) (C := ε)
    (fun q hq => (((hV.differentiableOn one_ne_zero).differentiableAt
      (hΩ.mem_nhds (hρ1 p hq))).hasFDerivAt).hasFDerivWithinAt)
    (fun q hq => by
      have h2 := hρ2 p q hq
      have h3 := hρ2 p _ m1
      have h4 : fderiv ℝ V q - fderiv ℝ V (t, x t) =
          (fderiv ℝ V q - fderiv ℝ V p) - (fderiv ℝ V (t, x t) - fderiv ℝ V p) := by abel
      rw [h4]
      linarith [norm_sub_le (fderiv ℝ V q - fderiv ℝ V p) (fderiv ℝ V (t, x t) - fderiv ℝ V p)])
    m1 m2
  rwa [e1, e2] at h1

/-- The linear part of the field along the curve `x`, in the variable of space. -/
noncomputable def linPart (V : ℝ × E → E) (x : ℝ → E) (t : ℝ) : E →L[ℝ] E :=
  (fderiv ℝ V (t, x t)).comp (ContinuousLinearMap.inr ℝ ℝ E)

theorem linPart_apply (V : ℝ × E → E) (x : ℝ → E) (t : ℝ) (w : E) :
    linPart V x t w = fderiv ℝ V (t, x t) (0, w) := rfl

theorem continuousOn_linPart (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ 1 V Ω)
    (hx : ContinuousOn x (Icc a b)) (hm : ∀ t ∈ Icc a b, (t, x t) ∈ Ω) :
    ContinuousOn (linPart V x) (Icc a b) := by
  have hD : ContinuousOn (fderiv ℝ V) Ω := hV.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have h1 : ContinuousOn (fun t => fderiv ℝ V (t, x t)) (Icc a b) :=
    hD.comp (continuousOn_id.prodMk hx) hm
  exact h1.clm_comp continuousOn_const

/-- The distance between two solutions grows at most exponentially, and as long as the solutions are
close, the difference of the velocities is the linear part up to a small error. -/
theorem exists_growth_bound (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ 1 V Ω)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (V (t, x t)) (Icc a b) t)
    (hm : ∀ t ∈ Icc a b, (t, x t) ∈ Ω) :
    ∃ N : ℝ, (∀ t ∈ Icc a b, ‖linPart V x t‖ + 2 ≤ N) ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∃ δ > 0,
      ∀ y : ℝ → E, (∀ t ∈ Icc a b, HasDerivWithinAt y (V (t, y t)) (Icc a b) t) →
      ∀ η, 0 < η → ‖y a - x a‖ ≤ η → η * Real.exp (N * (b - a)) < δ → ∀ t ∈ Icc a b,
        ‖y t - x t‖ ≤ η * Real.exp (N * (t - a)) ∧
        ‖V (t, y t) - V (t, x t) - linPart V x t (y t - x t)‖ ≤ ε * ‖y t - x t‖ := by
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hx t ht).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_linPart hΩ hV hxc hm)
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ‖linPart V x t‖ ≤ M :=
    ⟨max C 0, le_max_right _ _, fun t ht => (hC t ht).trans (le_max_left _ _)⟩
  refine ⟨M + 2, fun t ht => by linarith [hM t ht], fun ε hε hε1 => ?_⟩
  obtain ⟨δ, hδ, htube⟩ := exists_tube hΩ hV hxc hm hε
  refine ⟨δ, hδ, fun y hy η hη h0 hsmall => ?_⟩
  have hle : ∀ t ∈ Icc a b, η * Real.exp ((M + 2) * (t - a)) < δ := fun t ht => by
    refine lt_of_le_of_lt ?_ hsmall
    have h2 : (M + 2) * (t - a) ≤ (M + 2) * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hη.le
  have hbound : ∀ ⦃t⦄, t ∈ Icc a b →
      ‖y t - x t‖ ≤ η * Real.exp ((M + 2) * (t - a)) := by
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := fun t => y t - x t)
      (f' := fun t => V (t, y t) - V (t, x t))
      (fun t ht => ((hy t ht).sub (hx t ht)).continuousWithinAt)
      (fun t ht => hasDerivWithinAt_Ici ((hy t (Ico_subset_Icc_self ht)).sub
        (hx t (Ico_subset_Icc_self ht))) ht) ?_ (hasDerivAt_exp_bound _ _ _) fun t ht h => ?_
    · rwa [sub_self, mul_zero, Real.exp_zero, mul_one]
    · have ht' := Ico_subset_Icc_self ht
      have hpos : 0 < η * Real.exp ((M + 2) * (t - a)) := by positivity
      have h1 : ‖y t - x t‖ = η * Real.exp ((M + 2) * (t - a)) := h
      have h2 := htube t ht' (y t) (h1.trans_lt (hle t ht'))
      rw [← linPart_apply] at h2
      rw [← h1] at hpos ⊢
      have h3 : ‖linPart V x t (y t - x t)‖ ≤ M * ‖y t - x t‖ :=
        ((linPart V x t).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hM t ht') (norm_nonneg _))
      have h4 : ε * ‖y t - x t‖ ≤ 1 * ‖y t - x t‖ :=
        mul_le_mul_of_nonneg_right hε1 (norm_nonneg _)
      have h5 : V (t, y t) - V (t, x t) = (V (t, y t) - V (t, x t) - linPart V x t (y t - x t)) +
          linPart V x t (y t - x t) := by abel
      have h6 := norm_add_le (V (t, y t) - V (t, x t) - linPart V x t (y t - x t))
        (linPart V x t (y t - x t))
      rw [← h5] at h6
      nlinarith
  refine fun t ht => ⟨hbound ht, ?_⟩
  have h2 := htube t ht (y t) ((hbound ht).trans_lt (hle t ht))
  rwa [← linPart_apply] at h2

/-- Two solutions on `[a, b]` that agree at the time `a` agree at all times. -/
theorem solution_unique_forward (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ 1 V Ω)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (V (t, x t)) (Icc a b) t)
    (hm : ∀ t ∈ Icc a b, (t, x t) ∈ Ω) {y : ℝ → E}
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (V (t, y t)) (Icc a b) t) (h : y a = x a) :
    ∀ t ∈ Icc a b, y t = x t := by
  obtain ⟨N, -, hN⟩ := exists_growth_bound hΩ hV hx hm
  obtain ⟨δ, hδ, hδ'⟩ := hN 1 one_pos le_rfl
  intro t ht
  have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ‖y t - x t‖ ≤ η * Real.exp (N * (t - a)) := by
    have h2 : Tendsto (fun η : ℝ => η * Real.exp (N * (b - a))) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun η : ℝ => η * Real.exp (N * (b - a)) := by fun_prop
      have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [zero_mul] at h4
    filter_upwards [h2.eventually_lt_const hδ, self_mem_nhdsWithin] with η h3 h4
    exact (hδ' y hy η h4 (by rw [h, sub_self, norm_zero]; exact (mem_Ioi.mp h4).le) h3 t ht).1
  have h2 : Tendsto (fun η : ℝ => η * Real.exp (N * (t - a))) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Continuous fun η : ℝ => η * Real.exp (N * (t - a)) := by fun_prop
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [zero_mul] at h4
  have h3 : ‖y t - x t‖ ≤ 0 := ge_of_tendsto h2 h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h3)

/-! ### The variational equation -/

/-- **Differentiable dependence on the start.** Let `Φ(t, z)`, for `z` near `z₀`, be the solution of
`x' = V(t, x)` on `[a, b]` with the value `z` at the time `a`. Then `Φ(t, ·)` is differentiable at
`z₀`, and the derivative `Y(t)` is the solution of the variational equation
`Y' = D_x V(t, Φ(t, z₀)) Y` with `Y(a) = 1`. -/
theorem hasFDerivAt_flow_forward [CompleteSpace E] (hab : a ≤ b) (hΩ : IsOpen Ω)
    (hV : ContDiffOn ℝ 1 V Ω) {Φ : ℝ → E → E} {W : Set E} {z₀ : E} (hW : W ∈ 𝓝 z₀)
    (h0 : ∀ z ∈ W, Φ a z = z) (hm : ∀ t ∈ Icc a b, (t, Φ t z₀) ∈ Ω)
    (hΦ : ∀ z ∈ W, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => Φ s z) (V (t, Φ t z)) (Icc a b) t) :
    ∃ Y : ℝ → E →L[ℝ] E, Y a = ContinuousLinearMap.id ℝ E ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt Y ((linPart V (fun s => Φ s z₀) t).comp (Y t))
        (Icc a b) t) ∧
      ∀ t ∈ Icc a b, HasFDerivAt (Φ t) (Y t) z₀ := by
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ → E, x = fun s => Φ s z₀ := ⟨_, rfl⟩
  have hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (V (t, x t)) (Icc a b) t := by
    rw [hxdef]
    exact hΦ z₀ (mem_of_mem_nhds hW)
  have hm' : ∀ t ∈ Icc a b, (t, x t) ∈ Ω := by
    rw [hxdef]
    exact hm
  rw [← hxdef]
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hx t ht).continuousWithinAt
  have hAc := continuousOn_linPart hΩ hV hxc hm'
  obtain ⟨Y, hY0, hY⟩ := exists_linear_solution (E := E →L[ℝ] E)
    (A := fun t => ContinuousLinearMap.compL ℝ E E E (linPart V x t)) hab
    ((ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn hAc)
    (ContinuousLinearMap.id ℝ E)
  refine ⟨Y, hY0, hY, fun t₁ ht₁ => ?_⟩
  obtain ⟨N, hN, hgrow⟩ := exists_growth_bound hΩ hV hx hm'
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, ε ≤ 1 ∧ ε * Real.exp (N * (b - a)) ≤ c := by
    refine ⟨min 1 (c / Real.exp (N * (b - a))), lt_min one_pos (by positivity),
      min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ (Real.exp_pos _)]
    exact min_le_right _ _
  obtain ⟨δ, hδ, hδ'⟩ := hgrow ε hε hε1
  have hnear : ∀ᶠ z in 𝓝 z₀, ‖z - z₀‖ * Real.exp (N * (b - a)) < δ := by
    have h3 : Continuous fun z : E => ‖z - z₀‖ * Real.exp (N * (b - a)) := by fun_prop
    have h4 := h3.tendsto z₀
    rw [sub_self, norm_zero, zero_mul] at h4
    exact h4.eventually_lt_const hδ
  filter_upwards [hW, hnear] with z hz hzδ
  rcases eq_or_ne z z₀ with rfl | hne
  · simp
  have hη : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hxa : x a = z₀ := by rw [hxdef]; exact h0 z₀ (mem_of_mem_nhds hW)
  have hest := hδ' (fun s => Φ s z) (hΦ z hz) ‖z - z₀‖ hη
    (by rw [h0 z hz, hxa]) hzδ
  have hw : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => Φ t z - x t - Y t (z - z₀))
      (V (t, Φ t z) - V (t, x t) - linPart V x t (Y t (z - z₀))) (Icc a b) t := fun t ht => by
    have h1 := (hY t ht).clm_apply (hasDerivWithinAt_const t (Icc a b) (z - z₀))
    refine (((hΦ z hz t ht).sub (hx t ht)).sub h1).congr_deriv ?_
    simp
  have hbound : ∀ ⦃t⦄, t ∈ Icc a b → ‖Φ t z - x t - Y t (z - z₀)‖ ≤
      ε * ‖z - z₀‖ * Real.exp (N * (t - a)) := by
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      (f := fun t => Φ t z - x t - Y t (z - z₀))
      (fun t ht => (hw t ht).continuousWithinAt)
      (fun t ht => hasDerivWithinAt_Ici (hw t (Ico_subset_Icc_self ht)) ht) ?_
      (hasDerivAt_exp_bound _ _ _) fun t ht h => ?_
    · have h1 : Y a = ContinuousLinearMap.id ℝ E := hY0
      rw [h0 z hz, hxa, h1, ContinuousLinearMap.id_apply, sub_self, norm_zero]
      positivity
    · have ht' := Ico_subset_Icc_self ht
      obtain ⟨g1, g2⟩ := hest t ht'
      have g1' : ‖Φ t z - x t‖ ≤ ‖z - z₀‖ * Real.exp (N * (t - a)) := g1
      have g2' : ‖V (t, Φ t z) - V (t, x t) - linPart V x t (Φ t z - x t)‖ ≤
        ε * ‖Φ t z - x t‖ := g2
      have h1 : ‖Φ t z - x t - Y t (z - z₀)‖ = ε * ‖z - z₀‖ * Real.exp (N * (t - a)) := h
      have hpos : 0 < ε * ‖z - z₀‖ * Real.exp (N * (t - a)) := by positivity
      have h3 : ‖linPart V x t (Φ t z - x t - Y t (z - z₀))‖ ≤
          (N - 2) * (ε * ‖z - z₀‖ * Real.exp (N * (t - a))) := by
        rw [← h1]
        exact ((linPart V x t).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (by linarith [hN t ht']) (norm_nonneg _))
      have h4 : ε * ‖Φ t z - x t‖ ≤ ε * ‖z - z₀‖ * Real.exp (N * (t - a)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left g1' hε.le
      have h5 : V (t, Φ t z) - V (t, x t) - linPart V x t (Y t (z - z₀)) =
          (V (t, Φ t z) - V (t, x t) - linPart V x t (Φ t z - x t)) +
            linPart V x t (Φ t z - x t - Y t (z - z₀)) := by
        rw [map_sub (linPart V x t) (Φ t z - x t)]
        abel
      have h6 := norm_add_le (V (t, Φ t z) - V (t, x t) - linPart V x t (Φ t z - x t))
        (linPart V x t (Φ t z - x t - Y t (z - z₀)))
      rw [← h5] at h6
      nlinarith
  have h1 := hbound ht₁
  have h2 : x t₁ = Φ t₁ z₀ := by rw [hxdef]
  rw [h2] at h1
  refine h1.trans ?_
  have hN0 : 0 ≤ N := by linarith [hN a (left_mem_Icc.mpr hab), norm_nonneg (linPart V x a)]
  have h3 : N * (t₁ - a) ≤ N * (b - a) :=
    mul_le_mul_of_nonneg_left (by linarith [ht₁.2]) hN0
  calc ε * ‖z - z₀‖ * Real.exp (N * (t₁ - a))
      ≤ ε * ‖z - z₀‖ * Real.exp (N * (b - a)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (by positivity)
    _ = ε * Real.exp (N * (b - a)) * ‖z - z₀‖ := by ring
    _ ≤ c * ‖z - z₀‖ := mul_le_mul_of_nonneg_right hε2 (norm_nonneg _)

end Near

/-! ### Both directions of the time -/

/-- A curve that solves `x' = V(t, x)` on `[t, s]`, run backwards, solves the equation of the
reversed field on `[-s, -t]`. -/
theorem hasDerivWithinAt_reverse {x : ℝ → E} {x' : E} {s t τ : ℝ}
    (h : HasDerivWithinAt x x' (Icc t s) (-τ)) :
    HasDerivWithinAt (fun r => x (-r)) (-x') (Icc (-s) (-t)) τ := by
  have h1 := h.scomp τ ((hasDerivAt_neg τ).hasDerivWithinAt (s := Icc (-s) (-t)))
    (fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  rwa [neg_one_smul] at h1

theorem contDiffOn_reverse {V : ℝ × E → E} {Ω : Set (ℝ × E)} (hV : ContDiffOn ℝ 1 V Ω) :
    ContDiffOn ℝ 1 (fun p : ℝ × E => -V (-p.1, p.2)) ((fun p : ℝ × E => (-p.1, p.2)) ⁻¹' Ω) := by
  have h1 : ContDiff ℝ 1 fun p : ℝ × E => (-p.1, p.2) := by fun_prop
  exact (hV.comp h1.contDiffOn (mapsTo_preimage _ _)).neg

theorem linPart_reverse {V : ℝ × E → E} {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (hV : ContDiffOn ℝ 1 V Ω) {x : ℝ → E} {τ : ℝ} (hm : (-τ, x (-τ)) ∈ Ω) :
    linPart (fun p : ℝ × E => -V (-p.1, p.2)) (fun r => x (-r)) τ = -linPart V x (-τ) := by
  ext w
  have h1 : HasFDerivAt V (fderiv ℝ V (-τ, x (-τ))) (-τ, x (-τ)) :=
    ((hV.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hm)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × E => (-p.1, p.2))
      ((-ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)) (τ, x (-τ)) :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.neg.prodMk
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
  have h3 := (HasFDerivAt.comp (g := V) (τ, x (-τ)) h1 h2).neg
  have h4 : fderiv ℝ (fun p : ℝ × E => -V (-p.1, p.2)) (τ, x (-τ)) = _ := h3.fderiv
  rw [linPart_apply, h4]
  simp [linPart_apply]

/-- **The derivative of a flow.** Let `Φ(τ, z)`, for `z` near `z₀`, be the solution of
`x' = V(τ, x)` on the interval between `s` and `t` with the value `z` at the time `s`. Then the
map `Φ(t, ·)` is differentiable at `z₀`, and there is a curve `Y` of linear maps from the identity
at the time `s` to this derivative that solves the variational equation. Here `t` may be before or
after `s`. -/
theorem hasFDerivAt_flow [CompleteSpace E] {V : ℝ × E → E} {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (hV : ContDiffOn ℝ 1 V Ω) {s t : ℝ} {Φ : ℝ → E → E} {W : Set E} {z₀ : E} (hW : W ∈ 𝓝 z₀)
    (h0 : ∀ z ∈ W, Φ s z = z) (hm : ∀ τ ∈ uIcc s t, (τ, Φ τ z₀) ∈ Ω)
    (hΦ : ∀ z ∈ W, ∀ τ ∈ uIcc s t,
      HasDerivWithinAt (fun r => Φ r z) (V (τ, Φ τ z)) (uIcc s t) τ) :
    ∃ Y : ℝ → E →L[ℝ] E, Y s = ContinuousLinearMap.id ℝ E ∧
      (∀ τ ∈ uIcc s t, HasDerivWithinAt Y ((linPart V (fun r => Φ r z₀) τ).comp (Y τ))
        (uIcc s t) τ) ∧
      ∀ τ ∈ uIcc s t, HasFDerivAt (Φ τ) (Y τ) z₀ := by
  rcases le_total s t with hst | hts
  · rw [uIcc_of_le hst] at *
    exact hasFDerivAt_flow_forward hst hΩ hV hW h0 hm hΦ
  · rw [uIcc_of_ge hts] at *
    have hneg : ∀ τ ∈ Icc (-s) (-t), -τ ∈ Icc t s := fun τ hτ =>
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hΩ' : IsOpen ((fun p : ℝ × E => (-p.1, p.2)) ⁻¹' Ω) :=
      hΩ.preimage (by fun_prop)
    obtain ⟨Y, hY0, hY, hYΦ⟩ := hasFDerivAt_flow_forward (Φ := fun τ z => Φ (-τ) z)
      (neg_le_neg hts) hΩ' (contDiffOn_reverse hV) hW
      (fun z hz => by change Φ (- -s) z = z; rw [neg_neg]; exact h0 z hz)
      (fun τ hτ => hm _ (hneg τ hτ))
      (fun z hz τ hτ => hasDerivWithinAt_reverse (x := fun r => Φ r z) (hΦ z hz _ (hneg τ hτ)))
    refine ⟨fun τ => Y (-τ), hY0, fun τ hτ => ?_, fun τ hτ => ?_⟩
    · have hτ' : -τ ∈ Icc (-s) (-t) := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have h1 := hY (-τ) hτ'
      rw [linPart_reverse (x := fun r => Φ r z₀) hΩ hV (hm _ (hneg _ hτ')), neg_neg] at h1
      have h2 := hasDerivWithinAt_reverse (x := Y) h1
      rw [neg_neg, neg_neg] at h2
      refine h2.congr_deriv ?_
      ext w
      simp
    · have hτ' : -τ ∈ Icc (-s) (-t) := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have h1 := hYΦ (-τ) hτ'
      rwa [neg_neg] at h1

/-- Two solutions between the times `s` and `t` that agree at the time `t` agree at the time
`s`. -/
theorem solution_unique {V : ℝ × E → E} {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (hV : ContDiffOn ℝ 1 V Ω) {s t : ℝ} {x y : ℝ → E}
    (hx : ∀ τ ∈ uIcc s t, HasDerivWithinAt x (V (τ, x τ)) (uIcc s t) τ)
    (hm : ∀ τ ∈ uIcc s t, (τ, x τ) ∈ Ω)
    (hy : ∀ τ ∈ uIcc s t, HasDerivWithinAt y (V (τ, y τ)) (uIcc s t) τ) (h : y t = x t) :
    y s = x s := by
  rcases le_total s t with hst | hts
  · rw [uIcc_of_le hst] at *
    have hneg : ∀ τ ∈ Icc (-t) (-s), -τ ∈ Icc s t := fun τ hτ =>
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hΩ' : IsOpen ((fun p : ℝ × E => (-p.1, p.2)) ⁻¹' Ω) :=
      hΩ.preimage (by fun_prop)
    have h1 := solution_unique_forward (x := fun r => x (-r)) (y := fun r => y (-r)) hΩ'
      (contDiffOn_reverse hV) (fun τ hτ => hasDerivWithinAt_reverse (hx _ (hneg τ hτ)))
      (fun τ hτ => hm _ (hneg τ hτ)) (fun τ hτ => hasDerivWithinAt_reverse (hy _ (hneg τ hτ)))
      (by rw [neg_neg]; exact h) (-s)
      (right_mem_Icc.mpr (neg_le_neg hst))
    change y (- -s) = x (- -s) at h1
    rwa [neg_neg] at h1
  · rw [uIcc_of_ge hts] at *
    exact solution_unique_forward hΩ hV hx hm hy h s (right_mem_Icc.mpr hts)

end Math3.C8
