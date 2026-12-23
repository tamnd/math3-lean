/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# C8: Tools for curves

This file has no statement of the book. It holds the tools that several chapters of C8 Classical
Mechanics use.

* `E3` is the space `ℝ³` with its Euclidean length, and `cross` is the cross product on it.
* `eq_of_hasDerivAt_zero`: a curve with the derivative `0` on an open interval is constant.
* `ode_unique`: two solutions of an autonomous equation of class `C¹` that meet are equal.
* `exists_angle`: a curve on the unit circle has an angle.
-/

namespace Math3.C8

open Filter Set Topology
open scoped InnerProductSpace Matrix

/-! ### The space and the cross product -/

/-- The space `ℝ³` with its Euclidean length. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The cross product on `ℝ³`, the cross product of Mathlib on the coordinates. -/
def cross (x y : E3) : E3 := WithLp.toLp 2 (x.ofLp ⨯₃ y.ofLp)

theorem cross_zero_apply (x y : E3) : cross x y 0 = x 1 * y 2 - x 2 * y 1 := rfl

theorem cross_one_apply (x y : E3) : cross x y 1 = x 2 * y 0 - x 0 * y 2 := rfl

theorem cross_two_apply (x y : E3) : cross x y 2 = x 0 * y 1 - x 1 * y 0 := rfl

theorem ext3 {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem inner3 (x y : E3) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem norm_sq3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner3]
  ring

/-- Closes an equation of vectors of `ℝ³` by comparing the coordinates. -/
macro "vec3" : tactic => `(tactic|
  (refine ext3 ?_ ?_ ?_ <;>
    simp only [cross_zero_apply, cross_one_apply, cross_two_apply, PiLp.add_apply,
      PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, inner3] <;>
    ring))

theorem cross_self (x : E3) : cross x x = 0 := by vec3

theorem cross_comm (x y : E3) : cross x y = -cross y x := by vec3

theorem cross_smul (c : ℝ) (x y : E3) : cross x (c • y) = c • cross x y := by vec3

theorem smul_cross (c : ℝ) (x y : E3) : cross (c • x) y = c • cross x y := by vec3

theorem cross_add (x y z : E3) : cross x (y + z) = cross x y + cross x z := by vec3

theorem add_cross (x y z : E3) : cross (x + y) z = cross x z + cross y z := by vec3

theorem inner_cross_left (x y : E3) : ⟪x, cross x y⟫_ℝ = 0 := by
  rw [inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
  ring

theorem inner_cross_right (x y : E3) : ⟪y, cross x y⟫_ℝ = 0 := by
  rw [inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
  ring

/-- The rule `x × (x × v) = ⟨x, v⟩ x - |x|² v`. -/
theorem cross_cross_self (x v : E3) :
    cross x (cross x v) = ⟪x, v⟫_ℝ • x - (‖x‖ ^ 2) • v := by
  rw [← real_inner_self_eq_norm_sq]
  vec3

/-- The rule of Lagrange `|x × v|² = |x|² |v|² - ⟨x, v⟩²`. -/
theorem norm_sq_cross (x v : E3) :
    ‖cross x v‖ ^ 2 = ‖x‖ ^ 2 * ‖v‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2 := by
  rw [norm_sq3, norm_sq3, norm_sq3, inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
  ring

/-- A curve in `ℝ³` has a derivative exactly when its coordinates have. -/
theorem hasDerivAt3 {x : ℝ → E3} {v : E3} {t : ℝ} :
    HasDerivAt x v t ↔ ∀ i, HasDerivAt (fun s => x s i) (v i) t := by
  constructor
  · intro h i
    exact (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h
  · intro h
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] E3).hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_pi.mpr h)

/-- The product rule for the cross product. -/
theorem hasDerivAt_cross {x y : ℝ → E3} {x' y' : E3} {t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => cross (x s) (y s)) (cross (x t) y' + cross x' (y t)) t := by
  rw [hasDerivAt3] at hx hy ⊢
  intro i
  fin_cases i
  · refine (((hx 1).mul (hy 2)).sub ((hx 2).mul (hy 1))).congr_deriv ?_
    change _ = (cross (x t) y') 0 + (cross x' (y t)) 0
    rw [cross_zero_apply, cross_zero_apply]
    ring
  · refine (((hx 2).mul (hy 0)).sub ((hx 0).mul (hy 2))).congr_deriv ?_
    change _ = (cross (x t) y') 1 + (cross x' (y t)) 1
    rw [cross_one_apply, cross_one_apply]
    ring
  · refine (((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))).congr_deriv ?_
    change _ = (cross (x t) y') 2 + (cross x' (y t)) 2
    rw [cross_two_apply, cross_two_apply]
    ring

/-! ### Curves on an open interval -/

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve with the derivative `0` on an open interval is constant there. -/
theorem eq_of_hasDerivAt_zero {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I) {f : ℝ → E}
    (h : ∀ t ∈ I, HasDerivAt f 0 t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : f s = f t :=
  hI.is_const_of_deriv_eq_zero hc
    (fun r hr => (h r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (h r hr).deriv) hs ht

/-- A curve with a constant derivative `c` on an open interval is `f(s) + (t - s) c`. -/
theorem eq_add_of_hasDerivAt_const {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I)
    {f : ℝ → E} {c : E} (h : ∀ t ∈ I, HasDerivAt f c t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f t = f s + (t - s) • c := by
  have h1 : ∀ r ∈ I, HasDerivAt (fun r => f r - (r - s) • c) 0 r := fun r hr => by
    refine ((h r hr).sub (((hasDerivAt_id r).sub_const s).smul_const c)).congr_deriv ?_
    rw [one_smul, sub_self]
  have h2 := eq_of_hasDerivAt_zero hI hc h1 ht hs
  rw [sub_self, zero_smul, sub_zero] at h2
  rw [← h2, sub_add_cancel]

/-- A continuous function on an open interval has a primitive with a given value at a point. -/
theorem exists_primitive [CompleteSpace E] {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I)
    {g : ℝ → E} (hg : ContinuousOn g I) {t₀ : ℝ} (h₀ : t₀ ∈ I) (c : E) :
    ∃ f : ℝ → E, f t₀ = c ∧ ∀ t ∈ I, HasDerivAt f (g t) t := by
  refine ⟨fun t => c + ∫ s in t₀..t, g s, by simp, fun t ht => ?_⟩
  have hsub : uIcc t₀ t ⊆ I := hc.ordConnected.uIcc_subset h₀ ht
  exact (intervalIntegral.integral_hasDerivAt_right (hg.mono hsub).intervalIntegrable
    (hg.stronglyMeasurableAtFilter hI t ht) (hg.continuousAt (hI.mem_nhds ht))).const_add c

/-- Two solutions of an autonomous equation `x' = V(x)` on an open interval that agree at one time
are equal, when `V` is of class `C¹` near each point of the first one. -/
theorem ode_unique {I : Set ℝ} (hc : IsPreconnected I) {V : E → E} {x y : ℝ → E}
    (hV : ∀ t ∈ I, ContDiffAt ℝ 1 V (x t)) (hI : IsOpen I)
    (hx : ∀ t ∈ I, HasDerivAt x (V (x t)) t) (hy : ∀ t ∈ I, HasDerivAt y (V (y t)) t)
    {t₀ : ℝ} (h₀ : t₀ ∈ I) (h : x t₀ = y t₀) : ∀ t ∈ I, x t = y t := by
  have hopen : ∀ t ∈ I, x t = y t → ∀ᶠ s in 𝓝 t, x s = y s := by
    intro t ht hxy
    obtain ⟨K, s, hs, hL⟩ := (hV t ht).exists_lipschitzOnWith
    have h1 : ∀ᶠ r in 𝓝 t, r ∈ I := hI.mem_nhds ht
    have h2 : ∀ᶠ r in 𝓝 t, x r ∈ s := (hx t ht).continuousAt hs
    have h3 : ∀ᶠ r in 𝓝 t, y r ∈ s := (hy t ht).continuousAt (by rw [← hxy]; exact hs)
    exact ODE_solution_unique_of_eventually (v := fun _ => V) (s := fun _ => s) (K := K)
      (Eventually.of_forall fun _ => hL) ((h1.and h2).mono fun r hr => ⟨hx r hr.1, hr.2⟩)
      ((h1.and h3).mono fun r hr => ⟨hy r hr.1, hr.2⟩) hxy
  have hcx : ContinuousOn x I := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hcy : ContinuousOn y I := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hU : IsOpen (I ∩ {t | x t = y t}) := isOpen_iff_mem_nhds.mpr fun t ht => by
    filter_upwards [hI.mem_nhds ht.1, hopen t ht.1 ht.2] with r h1 h2 using ⟨h1, h2⟩
  have hW : IsOpen (I ∩ {t | x t ≠ y t}) := by
    have h1 := (hcx.sub hcy).isOpen_inter_preimage hI (isOpen_compl_singleton (x := (0 : E)))
    have h2 : I ∩ {t | x t ≠ y t} = I ∩ (x - y) ⁻¹' {0}ᶜ :=
      Set.ext fun t => and_congr_right fun _ => (not_congr sub_eq_zero).symm
    rw [h2]
    exact h1
  intro t ht
  by_contra hne
  obtain ⟨r, -, hr1, hr2⟩ := hc _ _ hU hW (fun r hr => (em (x r = y r)).imp (⟨hr, ·⟩) (⟨hr, ·⟩))
    ⟨t₀, h₀, h₀, h⟩ ⟨t, ht, ht, hne⟩
  exact hr2.2 hr1.2

end Curve

/-- A continuous function without a zero on an interval is positive there or negative there. -/
theorem pos_or_neg {s : Set ℝ} (hs : IsPreconnected s) {f : ℝ → ℝ} (hf : ContinuousOn f s)
    (h : ∀ t ∈ s, f t ≠ 0) : (∀ t ∈ s, 0 < f t) ∨ ∀ t ∈ s, f t < 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨⟨a, ha, h1⟩, b, hb, h2⟩ := hno
  obtain ⟨c, hc, h3⟩ := hs.intermediate_value ha hb hf ⟨h1, h2⟩
  exact h c hc h3

/-! ### Angles -/

/-- A curve `(c, s)` that turns at the rate `ω` and is on the unit circle at one time has an angle
`u` with `c = cos u` and `s = sin u`, and `u' = ω`. -/
theorem exists_angle {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I) {c s ω : ℝ → ℝ}
    (hω : ContinuousOn ω I) (hc' : ∀ t ∈ I, HasDerivAt c (-(ω t * s t)) t)
    (hs' : ∀ t ∈ I, HasDerivAt s (ω t * c t) t) {t₀ : ℝ} (h₀ : t₀ ∈ I) {u₀ : ℝ}
    (h1 : c t₀ = Real.cos u₀) (h2 : s t₀ = Real.sin u₀) :
    ∃ u : ℝ → ℝ, u t₀ = u₀ ∧ ∀ t ∈ I, HasDerivAt u (ω t) t ∧ c t = Real.cos (u t) ∧
      s t = Real.sin (u t) := by
  obtain ⟨u, hu0, hu⟩ := exists_primitive hI hc hω h₀ u₀
  refine ⟨u, hu0, fun t ht => ⟨hu t ht, ?_⟩⟩
  have hA : ∀ r ∈ I, HasDerivAt (fun r => c r * Real.cos (u r) + s r * Real.sin (u r)) 0 r := by
    intro r hr
    refine (((hc' r hr).mul (hu r hr).cos).add ((hs' r hr).mul (hu r hr).sin)).congr_deriv ?_
    ring
  have hB : ∀ r ∈ I, HasDerivAt (fun r => s r * Real.cos (u r) - c r * Real.sin (u r)) 0 r := by
    intro r hr
    refine (((hs' r hr).mul (hu r hr).cos).sub ((hc' r hr).mul (hu r hr).sin)).congr_deriv ?_
    ring
  have eA := eq_of_hasDerivAt_zero hI hc hA ht h₀
  have eB := eq_of_hasDerivAt_zero hI hc hB ht h₀
  simp only [hu0, h1, h2] at eA eB
  have hcs := Real.sin_sq_add_cos_sq (u t)
  have hcs0 := Real.sin_sq_add_cos_sq u₀
  have eA' : c t * Real.cos (u t) + s t * Real.sin (u t) = 1 := by rw [eA]; linarith
  have eB' : s t * Real.cos (u t) - c t * Real.sin (u t) = 0 := by rw [eB]; ring
  constructor
  · linear_combination Real.cos (u t) * eA' - Real.sin (u t) * eB' - c t * hcs
  · linear_combination Real.sin (u t) * eA' + Real.cos (u t) * eB' - s t * hcs

/-- A point of the unit circle has an angle. -/
theorem exists_cos_sin {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ u : ℝ, c = Real.cos u ∧ s = Real.sin u := by
  have h1 : ‖(⟨c, s⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_one]
  have h0 : (⟨c, s⟩ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨Complex.arg ⟨c, s⟩, ?_, ?_⟩
  · rw [Complex.cos_arg h0, h1, div_one]
  · rw [Complex.sin_arg, h1, div_one]

/-- Polar coordinates in the plane: `a = r cos θ`, `b = r sin θ` with `r = √(a² + b²)`. -/
theorem exists_polar (a b : ℝ) :
    ∃ θ : ℝ, a = √(a ^ 2 + b ^ 2) * Real.cos θ ∧ b = √(a ^ 2 + b ^ 2) * Real.sin θ := by
  have hsq : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  by_cases h : √(a ^ 2 + b ^ 2) = 0
  · rw [h] at hsq
    refine ⟨0, ?_, ?_⟩
    · rw [h, zero_mul]
      nlinarith [sq_nonneg a, sq_nonneg b]
    · rw [h, zero_mul]
      nlinarith [sq_nonneg a, sq_nonneg b]
  · obtain ⟨θ, h1, h2⟩ := exists_cos_sin (c := a / √(a ^ 2 + b ^ 2)) (s := b / √(a ^ 2 + b ^ 2))
      (by rw [div_pow, div_pow, ← add_div, hsq, div_self (by rw [← hsq]; positivity)])
    exact ⟨θ, by rw [← h1, mul_div_cancel₀ _ h], by rw [← h2, mul_div_cancel₀ _ h]⟩

/-! ### The length of a curve -/

/-- The derivative of `|x|` away from the origin is `⟨x, x'⟩ / |x|`. -/
theorem hasDerivAt_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ℝ → E}
    {v : E} {t : ℝ} (hx : HasDerivAt x v t) (h0 : x t ≠ 0) :
    HasDerivAt (fun s => ‖x s‖) (⟪x t, v⟫_ℝ / ‖x t‖) t := by
  have hp : 0 < ‖x t‖ := norm_pos_iff.mpr h0
  have h1 := (hx.norm_sq).sqrt (by positivity)
  rw [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ two_ne_zero] at h1
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => (Real.sqrt_sq (norm_nonneg _)).symm)

end Math3.C8
