/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Math3.N23.Ch13Kernel
import Math3.N23.Ch13Moduli

/-!
# N23 Chapter 13: The inequality of Favard and the theorem of Jackson

The direct theorems for trigonometric approximation: Favard's inequality with the best constant and
the triangle wave, and Jackson's theorem with the modulus of continuity.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory

/-! ## The error of the best approximation -/

/-- The distance `E_n^*(f)` of `f` from the trigonometric polynomials of degree at most `n` in the
norm of the maximum: the greatest lower bound of the numbers `M` with `|f - T| ≤ M` for a `T` of
this kind. -/
noncomputable def trigError (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  sInf {M | ∃ T ∈ realTrigPoly n, ∀ t, |f t - T t| ≤ M}

theorem bddBelow_trigError (n : ℕ) (f : ℝ → ℝ) :
    BddBelow {M | ∃ T ∈ realTrigPoly n, ∀ t, |f t - T t| ≤ M} := by
  refine ⟨0, ?_⟩
  rintro M ⟨T, -, h⟩
  exact (abs_nonneg _).trans (h 0)

theorem trigError_le {n : ℕ} {f T : ℝ → ℝ} {M : ℝ} (hT : T ∈ realTrigPoly n)
    (h : ∀ t, |f t - T t| ≤ M) : trigError n f ≤ M :=
  csInf_le (bddBelow_trigError n f) ⟨T, hT, h⟩

theorem trigError_nonneg (n : ℕ) (f : ℝ → ℝ) : 0 ≤ trigError n f := by
  refine Real.sInf_nonneg ?_
  rintro M ⟨T, -, h⟩
  exact (abs_nonneg _).trans (h 0)

theorem le_trigError {n : ℕ} {f : ℝ → ℝ} {C : ℝ} (hb : IsBoundedFun univ f)
    (h : ∀ T ∈ realTrigPoly n, ∀ M, (∀ t, |f t - T t| ≤ M) → C ≤ M) : C ≤ trigError n f := by
  obtain ⟨M, hM⟩ := hb
  refine le_csInf ⟨M, 0, zero_mem _, fun t => by simpa using hM t (mem_univ t)⟩ ?_
  rintro M ⟨T, hT, h1⟩
  exact h T hT M h1

/-- There are trigonometric polynomials with an error as near to the distance as we want. -/
theorem exists_lt_of_trigError_lt {n : ℕ} {f : ℝ → ℝ} {C : ℝ} (hb : IsBoundedFun univ f)
    (h : trigError n f < C) : ∃ T ∈ realTrigPoly n, ∀ t, |f t - T t| < C := by
  obtain ⟨M, hM⟩ := hb
  have hne : {M | ∃ T ∈ realTrigPoly n, ∀ t, |f t - T t| ≤ M}.Nonempty :=
    ⟨M, 0, zero_mem _, fun t => by simpa using hM t (mem_univ t)⟩
  obtain ⟨M, ⟨T, hT, h1⟩, h2⟩ := exists_lt_of_csInf_lt hne h
  exact ⟨T, hT, fun t => (h1 t).trans_lt h2⟩

/-! ## Convolutions -/

/-- The convolution of an integrable function with a trigonometric polynomial is a trigonometric
polynomial. -/
theorem conv_mem_trigPoly {n : ℕ} {h : ℝ → ℂ} (hh : IntervalIntegrable h volume 0 (2 * Real.pi))
    {T : ℝ → ℂ} (hT : T ∈ trigPoly n) :
    (fun x => ∫ t in (0 : ℝ)..2 * Real.pi, h t * T (x - t)) ∈ trigPoly n := by
  have hi {S : ℝ → ℂ} (hS : Continuous S) (x : ℝ) :
      IntervalIntegrable (fun t => h t * S (x - t)) volume 0 (2 * Real.pi) :=
    hh.mul_continuousOn (hS.comp (by fun_prop)).continuousOn
  have key : Continuous T ∧
      (fun x => ∫ t in (0 : ℝ)..2 * Real.pi, h t * T (x - t)) ∈ trigPoly n := by
    refine trigPoly_induction (P := fun T => Continuous T ∧
      (fun x => ∫ t in (0 : ℝ)..2 * Real.pi, h t * T (x - t)) ∈ trigPoly n) (fun k hk => ?_)
      ⟨continuous_zero, ?_⟩ ?_ ?_ hT
    · refine ⟨continuous_of_mem_trigPoly (wave_mem hk), ?_⟩
      have e : (fun x => ∫ t in (0 : ℝ)..2 * Real.pi, h t * wave k (x - t)) =
          (∫ t in (0 : ℝ)..2 * Real.pi, h t * wave k (-t)) • wave k := by
        funext x
        rw [Pi.smul_apply, smul_eq_mul, ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [sub_eq_add_neg, wave_add]
        ring
      rw [e]
      exact Submodule.smul_mem _ _ (wave_mem hk)
    · simp only [Pi.zero_apply, mul_zero, intervalIntegral.integral_zero]
      exact zero_mem _
    · rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
      refine ⟨hA.add hB, ?_⟩
      have e : (fun x => ∫ t in (0 : ℝ)..2 * Real.pi, h t * (A + B) (x - t)) =
          (fun x => ∫ t in (0 : ℝ)..2 * Real.pi, h t * A (x - t)) +
            fun x => ∫ t in (0 : ℝ)..2 * Real.pi, h t * B (x - t) := by
        funext x
        rw [Pi.add_apply, ← intervalIntegral.integral_add (hi hA x) (hi hB x)]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [Pi.add_apply, mul_add]
      rw [e]
      exact add_mem hA' hB'
    · rintro c A ⟨hA, hA'⟩
      refine ⟨hA.const_smul c, ?_⟩
      have e : (fun x => ∫ t in (0 : ℝ)..2 * Real.pi, h t * (c • A) (x - t)) =
          c • fun x => ∫ t in (0 : ℝ)..2 * Real.pi, h t * A (x - t) := by
        funext x
        rw [Pi.smul_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact Submodule.smul_mem _ _ hA'
  exact key.2

theorem conv_mem_realTrigPoly {n : ℕ} {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) {T : ℝ → ℝ} (hT : T ∈ realTrigPoly n) :
    (fun x => ∫ t in (0 : ℝ)..2 * Real.pi, h t * T (x - t)) ∈ realTrigPoly n := by
  have hh' : IntervalIntegrable (fun t => (h t : ℂ)) volume 0 (2 * Real.pi) :=
    ⟨hh.1.ofReal, hh.2.ofReal⟩
  have h1 := conv_mem_trigPoly hh' (mem_realTrigPoly.1 hT)
  rw [mem_realTrigPoly]
  convert h1 using 1
  funext x
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t _ => ?_
  push_cast
  rfl

/-- An integral over a period. -/
theorem integral_period_eq {F : ℝ → ℝ} (hF : Function.Periodic F (2 * Real.pi)) (x : ℝ) :
    ∫ u in (x - 2 * Real.pi)..x, F u = ∫ u in (0 : ℝ)..2 * Real.pi, F u := by
  have := hF.intervalIntegral_add_eq (x - 2 * Real.pi) 0
  rwa [sub_add_cancel, zero_add] at this

/-! ## Favard's inequality -/

theorem periodic_deriv {f : ℝ → ℝ} {c : ℝ} (hp : Function.Periodic f c) :
    Function.Periodic (deriv f) c := fun t => by
  rw [← deriv_comp_add_const]
  congr 1
  exact funext hp

/-- The function `f` as its mean plus a convolution of `f'` with the kernel. -/
theorem favard_representation {f : ℝ → ℝ} (hp : Function.Periodic f (2 * Real.pi))
    (hac : ∀ a b, AbsolutelyContinuousOnInterval f a b) (x : ℝ) :
    ∫ u in (x - 2 * Real.pi)..x, deriv f u * ((Real.pi - (x - u)) / 2) =
      Real.pi * f x - 1 / 2 * ∫ u in (0 : ℝ)..2 * Real.pi, f u := by
  set G : ℝ → ℝ := fun u => (Real.pi - (x - u)) / 2 with hG
  have hGd (u : ℝ) : HasDerivAt G (1 / 2) u := by
    refine ((((hasDerivAt_id u).const_sub x).const_sub Real.pi).div_const 2).congr_deriv ?_
    norm_num
  have hGc : Continuous G := by fun_prop
  have hGac : AbsolutelyContinuousOnInterval G (x - 2 * Real.pi) x := by
    refine ContDiffOn.absolutelyContinuousOnInterval (ContDiff.contDiffOn ?_)
    simp only [hG]
    fun_prop
  have hf := hac (x - 2 * Real.pi) x
  have h1 := hf.integral_mul_deriv_eq_deriv_mul hGac
  have h2 : ∫ u in (x - 2 * Real.pi)..x, f u * deriv G u =
      1 / 2 * ∫ u in (0 : ℝ)..2 * Real.pi, f u := by
    rw [← integral_period_eq hp x, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [(hGd u).deriv]
    ring
  have h3 : f (x - 2 * Real.pi) = f x := by
    have := hp (x - 2 * Real.pi)
    rw [sub_add_cancel] at this
    exact this.symm
  rw [h2, h3] at h1
  have h4 : G x = Real.pi / 2 := by simp [hG]
  have h5 : G (x - 2 * Real.pi) = -(Real.pi / 2) := by
    simp only [hG]
    ring
  rw [h4, h5] at h1
  linarith

/-- The main step of Favard's inequality: if `|f' - T| ≤ M` almost everywhere, then there is a
trigonometric polynomial with the error `π / (2 (n + 1)) M` for `f`. -/
theorem exists_favard {n : ℕ} {f : ℝ → ℝ} (hp : Function.Periodic f (2 * Real.pi))
    (hac : ∀ a b, AbsolutelyContinuousOnInterval f a b) {T : ℝ → ℝ} (hT : T ∈ realTrigPoly n)
    {M : ℝ} (hM : ∀ᵐ u, |deriv f u - T u| ≤ M) :
    ∃ S ∈ realTrigPoly n, ∀ x, |f x - S x| ≤ Real.pi / (2 * ((n : ℝ) + 1)) * M := by
  obtain ⟨τ, hτ, hτi⟩ := exists_kernel_approximation n
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun t => (Real.pi - t) / 2 - τ t with hg
  have hτc := continuous_of_mem_realTrigPoly hτ
  have hTc := continuous_of_mem_realTrigPoly hT
  have hgc : Continuous g := by fun_prop
  have hfi (a b : ℝ) : IntervalIntegrable (deriv f) volume a b := (hac a b).intervalIntegrable_deriv
  let S₁ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..2 * Real.pi, deriv f t * τ (x - t)
  let S₂ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..2 * Real.pi, g t * T (x - t)
  let m : ℝ := 1 / 2 * ∫ u in (0 : ℝ)..2 * Real.pi, f u
  refine ⟨Real.pi⁻¹ • ((fun _ => m) + S₁ + S₂), Submodule.smul_mem _ _ (add_mem (add_mem
    (const_mem_realTrigPoly n m) (conv_mem_realTrigPoly (hfi _ _) hτ))
    (conv_mem_realTrigPoly (hgc.intervalIntegrable _ _) hT)), fun x => ?_⟩
  have e1 : S₁ x = ∫ u in (x - 2 * Real.pi)..x, deriv f u * τ (x - u) := by
    refine (integral_period_eq (F := fun u => deriv f u * τ (x - u)) (fun u => ?_) x).symm
    simp only
    have h1 := periodic_of_mem_realTrigPoly hτ (x - (u + 2 * Real.pi))
    rw [show x - (u + 2 * Real.pi) + 2 * Real.pi = x - u by ring] at h1
    rw [periodic_deriv hp u, h1]
  have e2 : S₂ x = ∫ u in (x - 2 * Real.pi)..x, T u * g (x - u) := by
    have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
      (fun u => T u * g (x - u)) x
    rw [sub_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [sub_sub_cancel]
    ring
  have hi1 : IntervalIntegrable (fun u => deriv f u * ((Real.pi - (x - u)) / 2)) volume
      (x - 2 * Real.pi) x := (hfi _ _).mul_continuousOn (by fun_prop)
  have hi2 : IntervalIntegrable (fun u => deriv f u * τ (x - u)) volume (x - 2 * Real.pi) x :=
    (hfi _ _).mul_continuousOn (by fun_prop)
  have hi3 : IntervalIntegrable (fun u => T u * g (x - u)) volume (x - 2 * Real.pi) x :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have e3 : Real.pi * f x - (m + S₁ x + S₂ x) =
      ∫ u in (x - 2 * Real.pi)..x, (deriv f u - T u) * g (x - u) := by
    have h1 := favard_representation hp hac x
    have h2 : (fun u => (deriv f u - T u) * g (x - u)) = fun u =>
        (deriv f u * ((Real.pi - (x - u)) / 2) - deriv f u * τ (x - u)) - T u * g (x - u) := by
      funext u
      simp only [hg]
      ring
    rw [h2, intervalIntegral.integral_sub (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2, h1, ← e1, ← e2]
    ring
  have e4 : |∫ u in (x - 2 * Real.pi)..x, (deriv f u - T u) * g (x - u)| ≤
      M * (Real.pi ^ 2 / (2 * ((n : ℝ) + 1))) := by
    have h1 := intervalIntegral.integral_comp_sub_left (a := x - 2 * Real.pi) (b := x)
      (fun t => |g t|) x
    rw [sub_self, sub_sub_cancel] at h1
    have h2 : ∫ u in (x - 2 * Real.pi)..x, M * |g (x - u)| =
        M * (Real.pi ^ 2 / (2 * ((n : ℝ) + 1))) := by
      rw [intervalIntegral.integral_const_mul, h1, hτi]
    rw [← h2, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    filter_upwards [hM] with u hu _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have e5 : f x - (Real.pi⁻¹ • ((fun _ => m) + S₁ + S₂) : ℝ → ℝ) x =
      Real.pi⁻¹ * (Real.pi * f x - (m + S₁ x + S₂ x)) := by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
  rw [e5, e3, abs_mul, abs_of_pos (inv_pos.2 hpi)]
  refine (mul_le_mul_of_nonneg_left e4 (inv_pos.2 hpi).le).trans_eq ?_
  field_simp

/-- **Favard's inequality, part 1.** Let `f` be absolutely continuous of period `2π` with
`|f'| ≤ M` almost everywhere, and let `n ≥ 0`. Then `E_n^*(f) ≤ π / (2 (n + 1)) M`.

Partial: This is part 1 of the theorem. Part 2 is `favard_step`, and part 3 is
`favard_triangleWave`. -/
@[book "thm:jkbn-favard"]
theorem favard {n : ℕ} {f : ℝ → ℝ} (hp : Function.Periodic f (2 * Real.pi))
    (hac : ∀ a b, AbsolutelyContinuousOnInterval f a b) {M : ℝ} (hM : ∀ᵐ u, |deriv f u| ≤ M) :
    trigError n f ≤ Real.pi / (2 * ((n : ℝ) + 1)) * M := by
  obtain ⟨S, hS, h⟩ := exists_favard (n := n) hp hac (zero_mem _) (M := M) (by simpa using hM)
  exact trigError_le hS h

/-- **Favard's inequality, part 2.** Let `f` be absolutely continuous of period `2π`. If `T` is a
trigonometric polynomial of degree at most `n` with `|f' - T| ≤ M` almost everywhere, then
`E_n^*(f) ≤ π / (2 (n + 1)) M`. If `f'` is continuous, then
`E_n^*(f) ≤ π / (2 (n + 1)) E_n^*(f')`.

Partial: This is part 2 of the theorem. Part 1 is `favard`, and part 3 is `favard_triangleWave`. -/
@[book "thm:jkbn-favard"]
theorem favard_step {n : ℕ} {f : ℝ → ℝ} (hp : Function.Periodic f (2 * Real.pi))
    (hac : ∀ a b, AbsolutelyContinuousOnInterval f a b) :
    (∀ T ∈ realTrigPoly n, ∀ M, (∀ᵐ u, |deriv f u - T u| ≤ M) →
      trigError n f ≤ Real.pi / (2 * ((n : ℝ) + 1)) * M) ∧
    (Continuous (deriv f) →
      trigError n f ≤ Real.pi / (2 * ((n : ℝ) + 1)) * trigError n (deriv f)) := by
  have h1 (T : ℝ → ℝ) (hT : T ∈ realTrigPoly n) (M : ℝ) (hM : ∀ᵐ u, |deriv f u - T u| ≤ M) :
      trigError n f ≤ Real.pi / (2 * ((n : ℝ) + 1)) * M := by
    obtain ⟨S, hS, h⟩ := exists_favard hp hac hT hM
    exact trigError_le hS h
  refine ⟨h1, fun hc => ?_⟩
  have hK : 0 < Real.pi / (2 * ((n : ℝ) + 1)) := by
    have := Real.pi_pos
    positivity
  rw [mul_comm, ← div_le_iff₀ hK]
  refine le_trigError (isBoundedFun_periodic hc Real.two_pi_pos (periodic_deriv hp))
    fun T hT M hM => ?_
  rw [div_le_iff₀ hK, mul_comm]
  exact h1 T hT M (Eventually.of_forall hM)

/-! ## The triangle wave -/

/-- The triangle wave of the period `2π / (n + 1)` with the slope `± 1`: it starts at
`-π / (2 (n + 1))` for `t = 0`, and it rises where `sin (n + 1) t > 0` and falls where
`sin (n + 1) t < 0`. -/
noncomputable def triangleWave (n : ℕ) (t : ℝ) : ℝ :=
  -(halfStep n / 2) + ∫ u in (0 : ℝ)..t, signWave n u

section Triangle

variable (n : ℕ)

theorem triangleWave_sub (s t : ℝ) :
    triangleWave n t - triangleWave n s = ∫ u in s..t, signWave n u := by
  rw [triangleWave, triangleWave, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_signWave n _ _)
      (intervalIntegrable_signWave n _ _)]

theorem lipschitzWith_triangleWave : LipschitzWith 1 (triangleWave n) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq, Real.dist_eq, triangleWave_sub, NNReal.coe_one]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (f := signWave n) (C := 1)
    fun u _ => abs_signWave_le n u

theorem triangleWave_add_halfStep (t : ℝ) :
    triangleWave n (t + 2 * halfStep n) = triangleWave n t := by
  have h1 := triangleWave_sub n t (t + 2 * halfStep n)
  have h2 := (signWave_periodic n).intervalIntegral_add_eq t 0
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_signWave n 0 (halfStep n))
    (intervalIntegrable_signWave n (halfStep n) (2 * halfStep n))
  have h4 : ∫ u in (0 : ℝ)..halfStep n, signWave n (u + halfStep n) = -halfStep n := by
    simp only [signWave_add_halfStep]
    rw [intervalIntegral.integral_neg, integral_signWave_halfStep]
  rw [intervalIntegral.integral_comp_add_right, zero_add, ← two_mul] at h4
  rw [integral_signWave_halfStep, h4] at h3
  rw [h2, zero_add, ← h3] at h1
  linarith

theorem periodic_triangleWave : Function.Periodic (triangleWave n) (2 * Real.pi / (n + 1)) := by
  have : 2 * Real.pi / ((n : ℝ) + 1) = 2 * halfStep n := by
    rw [halfStep, mul_div_assoc]
  rw [this]
  exact triangleWave_add_halfStep n

theorem periodic_triangleWave_two_pi : Function.Periodic (triangleWave n) (2 * Real.pi) := by
  have h1 := (periodic_triangleWave n).nat_mul (n + 1)
  have h2 : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi / (n + 1)) = 2 * Real.pi := by
    push_cast
    field_simp
  rwa [h2] at h1

theorem absolutelyContinuous_triangleWave (a b : ℝ) :
    AbsolutelyContinuousOnInterval (triangleWave n) a b :=
  ((lipschitzWith_triangleWave n).lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval

/-- The slope is `s(t) = sgn (sin (n + 1) t)` where `sin (n + 1) t` is not 0. -/
theorem hasDerivAt_triangleWave {t : ℝ} (ht : Real.sin ((n + 1) * t) ≠ 0) :
    HasDerivAt (triangleWave n) (signWave n t) t := by
  have hc : ContinuousAt (fun u : ℝ => Real.sin ((n + 1) * u)) t := by fun_prop
  have h1 : ContinuousAt (signWave n) t := by
    refine (continuousAt_const (y := signWave n t)).congr ?_
    rcases ht.lt_or_gt with h | h
    · filter_upwards [hc.eventually_lt_const h] with u hu
      rw [signWave, signWave, Real.sign_of_neg h, Real.sign_of_neg hu]
    · filter_upwards [hc.eventually_const_lt h] with u hu
      rw [signWave, signWave, Real.sign_of_pos h, Real.sign_of_pos hu]
  exact (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_signWave n 0 t)
    (measurable_signWave n).stronglyMeasurable.stronglyMeasurableAtFilter h1).const_add _

theorem ae_abs_deriv_triangleWave : ∀ᵐ t, |deriv (triangleWave n) t| = 1 := by
  have h1 : (range fun m : ℤ => (m : ℝ) * Real.pi / (n + 1)).Countable := countable_range _
  filter_upwards [h1.ae_notMem volume] with t ht
  have h2 : Real.sin ((n + 1) * t) ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h
    refine ht ⟨m, ?_⟩
    simp only
    rw [hm]
    field_simp
  rw [(hasDerivAt_triangleWave n h2).deriv, signWave]
  rcases Real.sign_apply_eq_of_ne_zero _ h2 with h | h <;> rw [h] <;> norm_num

/-- The wave has its extreme values with alternate signs at the points `jπ / (n + 1)`. -/
theorem triangleWave_node (j : ℕ) :
    triangleWave n (j * halfStep n) = -((-1) ^ j * (halfStep n / 2)) := by
  induction j with
  | zero => simp [triangleWave]
  | succ j ih =>
    have h1 := triangleWave_sub n (j * halfStep n) ((j + 1 : ℕ) * halfStep n)
    have h2 : ∫ u in (j * halfStep n : ℝ)..((j + 1 : ℕ) * halfStep n), signWave n u =
        ∫ _ in (j * halfStep n : ℝ)..((j + 1 : ℕ) * halfStep n), (-1 : ℝ) ^ j := by
      have h3 := halfStep_pos n
      refine intervalIntegral.integral_congr_Ioo_of_le ?_ fun t ht => signWave_eq ?_
      · push_cast
        linarith
      · rwa [Nat.cast_add_one] at ht
    rw [h2, intervalIntegral.integral_const, ih, smul_eq_mul] at h1
    push_cast at h1 ⊢
    rw [pow_succ]
    linear_combination h1

/-- The discrete form of the orthogonality: the alternate sum of a trigonometric polynomial of
degree at most `n` over the points `jπ / (n + 1)` of a period is 0. -/
theorem sum_neg_one_pow_mul {T : ℝ → ℂ} (hT : T ∈ trigPoly n) :
    ∑ j ∈ Finset.range (2 * (n + 1)), (-1) ^ j * T (j * halfStep n) = 0 := by
  refine trigPoly_induction (P := fun T =>
    ∑ j ∈ Finset.range (2 * (n + 1)), (-1) ^ j * T (j * halfStep n) = 0) (fun k hk => ?_)
    (by simp) (fun A B hA hB => ?_) (fun c A hA => ?_) hT
  · have h1 (j : ℕ) : (-1) ^ j * wave k (j * halfStep n) = (-wave k (halfStep n)) ^ j := by
      rw [neg_pow (wave k (halfStep n)), wave, wave, ← Complex.exp_nat_mul]
      congr 2
      push_cast
      ring
    have h2 : -wave k (halfStep n) ≠ 1 := fun h => wave_halfStep_ne hk (by rw [← h, neg_neg])
    have h3 : (-wave k (halfStep n)) ^ (2 * (n + 1)) = 1 := by
      rw [← h1, wave, pow_mul]
      have h4 : (k : ℂ) * (((2 * (n + 1) : ℕ) : ℝ) * halfStep n : ℝ) * Complex.I =
          k * (2 * Real.pi * Complex.I) := by
        have h5 : ((2 * (n + 1) : ℕ) : ℝ) * halfStep n = 2 * Real.pi := by
          rw [← mul_halfStep n]
          push_cast
          ring
        rw [h5]
        push_cast
        ring
      rw [h4, Complex.exp_int_mul_two_pi_mul_I]
      simp
    simp_rw [h1]
    rw [geom_sum_eq h2, h3, sub_self, zero_div]
  · have h1 (j : ℕ) : (-1) ^ j * (A + B) (j * halfStep n) =
        (-1) ^ j * A (j * halfStep n) + (-1) ^ j * B (j * halfStep n) := by
      rw [Pi.add_apply, mul_add]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, hA, hB, add_zero]
  · have h1 (j : ℕ) : (-1) ^ j * (c • A) (j * halfStep n) =
        c * ((-1) ^ j * A (j * halfStep n)) := by
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [h1]
    rw [← Finset.mul_sum, hA, mul_zero]

/-- **Favard's inequality, part 3.** The triangle wave of the period `2π / (n + 1)` with the slope
`± 1` has equality in part 1: its distance from the trigonometric polynomials of degree at most `n`
is `π / (2 (n + 1))`.

Partial: This is part 3 of the theorem. Part 1 is `favard`, and part 2 is `favard_step`. -/
@[book "thm:jkbn-favard"]
theorem favard_triangleWave :
    Function.Periodic (triangleWave n) (2 * Real.pi / (n + 1)) ∧
      (∀ a b, AbsolutelyContinuousOnInterval (triangleWave n) a b) ∧
      (∀ᵐ t, |deriv (triangleWave n) t| = 1) ∧
      trigError n (triangleWave n) = Real.pi / (2 * ((n : ℝ) + 1)) := by
  have hae := ae_abs_deriv_triangleWave n
  have hp := periodic_triangleWave_two_pi n
  refine ⟨periodic_triangleWave n, absolutelyContinuous_triangleWave n, hae, le_antisymm ?_ ?_⟩
  · have := favard (n := n) hp (absolutelyContinuous_triangleWave n) (M := 1)
      (hae.mono fun t ht => ht.le)
    rwa [mul_one] at this
  · refine le_trigError (isBoundedFun_periodic (lipschitzWith_triangleWave n).continuous
      Real.two_pi_pos hp) fun T hT M hM => ?_
    have h1 : ∑ j ∈ Finset.range (2 * (n + 1)), (-1) ^ j * T (j * halfStep n) = 0 := by
      have := sum_neg_one_pow_mul n (mem_realTrigPoly.1 hT)
      exact_mod_cast this
    have h2 : ∑ j ∈ Finset.range (2 * (n + 1)),
        (-1) ^ j * (T (j * halfStep n) - triangleWave n (j * halfStep n)) =
          (2 * (n + 1) : ℕ) * (halfStep n / 2) := by
      have h3 (j : ℕ) : (-1) ^ j * (T (j * halfStep n) - triangleWave n (j * halfStep n)) =
          (-1) ^ j * T (j * halfStep n) + halfStep n / 2 := by
        rw [triangleWave_node]
        have : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by
          rw [← mul_pow]
          simp
        linear_combination (halfStep n / 2) * this
      simp_rw [h3]
      rw [Finset.sum_add_distrib, h1, zero_add, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    have h3 : ∑ j ∈ Finset.range (2 * (n + 1)),
        (-1) ^ j * (T (j * halfStep n) - triangleWave n (j * halfStep n)) ≤
          (2 * (n + 1) : ℕ) * M := by
      have h4 := Finset.sum_le_card_nsmul (Finset.range (2 * (n + 1)))
        (fun j => (-1) ^ j * (T (j * halfStep n) - triangleWave n (j * halfStep n))) M
        fun j _ => ?_
      · rwa [Finset.card_range, nsmul_eq_mul] at h4
      · refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
        exact hM _
    rw [h2] at h3
    have h4 : (0 : ℝ) < (2 * (n + 1) : ℕ) := by positivity
    have h5 := le_of_mul_le_mul_left h3 h4
    refine le_trans (le_of_eq ?_) h5
    rw [halfStep]
    field_simp

end Triangle

/-! ## Jackson's theorem -/

theorem periodic_steklov {f : ℝ → ℝ} {c : ℝ} (hp : Function.Periodic f c) (h : ℝ) :
    Function.Periodic (steklov h f) c := fun x => by
  simp only [steklov]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [add_right_comm, hp]

/-- **Jackson's theorem.** Let `f` be continuous of period `2π`, and let `n ≥ 0`. Then
`E_n^*(f) ≤ 2 ω(f, π / (2 (n + 1)))`. -/
@[book "thm:jkbn-jackson"]
theorem jackson (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    trigError n f ≤ 2 * modulus univ f (Real.pi / (2 * ((n : ℝ) + 1))) := by
  set h := Real.pi / (2 * ((n : ℝ) + 1)) with hh
  have hh0 : 0 < h := by
    have := Real.pi_pos
    positivity
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := steklov_bounds hf hp hh0
  obtain ⟨S, hS, h4⟩ := exists_favard (n := n) (periodic_steklov hp h)
    (fun a b => (h1.contDiffOn (s := uIcc a b)).absolutelyContinuousOnInterval) (zero_mem _)
    (M := 1 / h * modulus univ f h) (Eventually.of_forall fun u => by simpa using h3 u)
  refine trigError_le hS fun t => ?_
  have hb := isBoundedFun_periodic hf Real.two_pi_pos hp
  have h5 : modulus univ f (h / 2) ≤ modulus univ f h := modulus_mono hb (by linarith)
  have h6 := h4 t
  rw [← hh, ← mul_assoc, mul_one_div_cancel hh0.ne', one_mul] at h6
  calc |f t - S t| ≤ |f t - steklov h f t| + |steklov h f t - S t| := abs_sub_le _ _ _
    _ ≤ modulus univ f h + modulus univ f h := add_le_add ((h2 t).trans h5) h6
    _ = 2 * modulus univ f h := by ring

end Math3.N23
