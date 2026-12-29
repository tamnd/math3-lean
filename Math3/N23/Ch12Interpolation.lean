/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Sign
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Polynomial
import Math3.Core

/-!
# N23 Chapter 12: Best approximation in the mean by interpolation

The corollary of Chapter 12 of N23 Special Functions, Asymptotics and Approximation on the
interpolation at the zeros of the Chebyshev polynomial `U_{n+1}`.

The integral of `q sgn U_{n+1}` becomes, with `x = cos θ`, an integral of
`sin (j θ) sgn (sin (N θ))` with `0 < j < N = n + 2`. A shift of `θ` by `π / N` changes the sign of
the second factor, and this shows that the integral is `0`. The third part counts zeros with
Rolle's theorem.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory Polynomial Real

/-! ## The sign function -/

theorem sign_mul_of_pos {a b : ℝ} (hb : 0 < b) : Real.sign (a * b) = Real.sign a := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_neg_of_pos h hb)]
  · rw [h, zero_mul]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos h hb)]

theorem abs_realSign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h
  · rw [h, abs_neg, abs_one]
  · rw [h, abs_zero]
    exact zero_le_one
  · rw [h, abs_one]

theorem measurable_realSign : Measurable Real.sign := by
  have h : Real.sign = fun r : ℝ => if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    funext r
    rcases lt_trichotomy r 0 with h | h | h
    · rw [Real.sign_of_neg h, ite_eq_left h]
    · rw [h, Real.sign_zero, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    · rw [Real.sign_of_pos h, ite_eq_right h.le.not_gt, ite_eq_left h]
  rw [h]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem intervalIntegrable_mul_sign {a b : ℝ} (hab : a ≤ b) {g u : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntervalIntegrable (fun x => g x * Real.sign (u x)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have h1 : IntegrableOn g (Ioc a b) := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : AEStronglyMeasurable (fun x => Real.sign (u x)) (volume.restrict (Ioc a b)) :=
    (measurable_realSign.comp_aemeasurable
      ((hu.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc)).aestronglyMeasurable
  have h3 : Integrable g (volume.restrict (Ioc a b)) := h1
  exact h3.mul_bdd (c := 1) h2 (Eventually.of_forall fun x => abs_realSign_le_one (u x))

/-! ## The integral of the sign of a sine -/

theorem integral_shift_periodic {g : ℝ → ℝ} (hg : Function.Periodic g (2 * π)) (d : ℝ) :
    ∫ θ in (-π)..π, g (θ + d) = ∫ θ in (-π)..π, g θ := by
  rw [intervalIntegral.integral_comp_add_right]
  have h := hg.intervalIntegral_add_eq (-π + d) (-π)
  rw [show -π + d + 2 * π = π + d by ring, show -π + 2 * π = π by ring] at h
  exact h

theorem integral_sin_mul_sign_period {j N : ℕ} (hj : 0 < j) (hjN : j < N) :
    ∫ θ in (-π)..π, Real.sin (j * θ) * Real.sign (Real.sin (N * θ)) = 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hj.trans hjN
  have hNne : (N : ℝ) ≠ 0 := hN.ne'
  have hsign (θ : ℝ) : Real.sign (Real.sin (N * (θ + π / N))) = -Real.sign (Real.sin (N * θ)) := by
    rw [show (N : ℝ) * (θ + π / N) = N * θ + π by field_simp, Real.sin_add_pi, Real.sign_neg]
  have hper (k : ℕ) (θ : ℝ) : (k : ℝ) * (θ + 2 * π) = k * θ + k * (2 * π) := by ring
  have hS : Function.Periodic
      (fun θ : ℝ => Real.sin (j * θ) * Real.sign (Real.sin (N * θ))) (2 * π) := by
    intro θ
    simp only [hper, Real.sin_add_nat_mul_two_pi]
  have hC : Function.Periodic
      (fun θ : ℝ => Real.cos (j * θ) * Real.sign (Real.sin (N * θ))) (2 * π) := by
    intro θ
    simp only [hper, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have hSi : IntervalIntegrable
      (fun θ : ℝ => Real.sin (j * θ) * Real.sign (Real.sin (N * θ))) volume (-π) π :=
    intervalIntegrable_mul_sign hpi (g := fun θ : ℝ => Real.sin (j * θ))
      (u := fun θ : ℝ => Real.sin (N * θ)) (by fun_prop) (by fun_prop)
  have hCi : IntervalIntegrable
      (fun θ : ℝ => Real.cos (j * θ) * Real.sign (Real.sin (N * θ))) volume (-π) π :=
    intervalIntegrable_mul_sign hpi (g := fun θ : ℝ => Real.cos (j * θ))
      (u := fun θ : ℝ => Real.sin (N * θ)) (by fun_prop) (by fun_prop)
  have h1 := integral_shift_periodic hS (π / N)
  have h2 := integral_shift_periodic hC (π / N)
  set S := ∫ θ in (-π)..π, Real.sin (j * θ) * Real.sign (Real.sin (N * θ)) with hSdef
  set C := ∫ θ in (-π)..π, Real.cos (j * θ) * Real.sign (Real.sin (N * θ)) with hCdef
  set c := Real.cos (j * (π / N)) with hc
  set s := Real.sin (j * (π / N)) with hs
  have e1 : ∫ θ in (-π)..π, Real.sin (j * (θ + π / N)) * Real.sign (Real.sin (N * (θ + π / N))) =
      -c * S + -s * C := by
    rw [hSdef, hCdef, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hSi.const_mul _) (hCi.const_mul _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hsign]
    rw [mul_add, Real.sin_add]
    ring
  have e2 : ∫ θ in (-π)..π, Real.cos (j * (θ + π / N)) * Real.sign (Real.sin (N * (θ + π / N))) =
      -c * C + s * S := by
    rw [hSdef, hCdef, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hCi.const_mul _) (hSi.const_mul _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hsign]
    rw [mul_add, Real.cos_add]
    ring
  rw [e1] at h1
  rw [e2] at h2
  have hcpos : 0 < 1 + c := by
    have h3 : (j : ℝ) * (π / N) < π := by
      rw [mul_div_assoc', div_lt_iff₀ hN, mul_comm]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hjN) Real.pi_pos
    have h4 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := j * (π / N)) (y := π) (by positivity)
      le_rfl h3
    rw [Real.cos_pi] at h4
    linarith
  have h5 : ((1 + c) ^ 2 + s ^ 2) * S = 0 := by
    linear_combination (-(1 + c)) * h1 + s * h2
  exact (mul_eq_zero.1 h5).resolve_left (by positivity)

theorem integral_sin_mul_sign {j N : ℕ} (hj : 0 < j) (hjN : j < N) :
    ∫ θ in (0 : ℝ)..π, Real.sin (j * θ) * Real.sign (Real.sin (N * θ)) = 0 := by
  have h := integral_sin_mul_sign_period hj hjN
  have hi (a b : ℝ) (hab : a ≤ b) : IntervalIntegrable
      (fun θ : ℝ => Real.sin (j * θ) * Real.sign (Real.sin (N * θ))) volume a b :=
    intervalIntegrable_mul_sign hab (g := fun θ : ℝ => Real.sin (j * θ))
      (u := fun θ : ℝ => Real.sin (N * θ)) (by fun_prop) (by fun_prop)
  have h1 : ∫ θ in (-π)..0, Real.sin (j * θ) * Real.sign (Real.sin (N * θ)) =
      ∫ θ in (0 : ℝ)..π, Real.sin (j * θ) * Real.sign (Real.sin (N * θ)) := by
    have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := π)
      fun θ : ℝ => Real.sin (j * θ) * Real.sign (Real.sin (N * θ))
    rw [neg_zero] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [mul_neg, Real.sin_neg, Real.sign_neg, neg_mul, neg_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-π) 0 (by linarith [Real.pi_pos]))
    (hi 0 π Real.pi_pos.le), h1] at h
  linarith

/-- The substitution `x = cos θ`, for each function. -/
theorem integral_eq_integral_cos (G : ℝ → ℝ) :
    ∫ x in (-1 : ℝ)..1, G x = ∫ θ in (0 : ℝ)..π, G (Real.cos θ) * Real.sin θ := by
  have himg : Real.cos '' Ioo 0 π = Ioo (-1) 1 := by
    ext x
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      constructor
      · rw [← Real.cos_pi]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
      · rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
    · intro hx
      exact ⟨Real.arccos x, ⟨Real.arccos_pos.2 hx.2, Real.arccos_lt_pi.2 hx.1⟩,
        Real.cos_arccos hx.1.le hx.2.le⟩
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.injOn_cos.mono Ioo_subset_Icc_self),
    intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  simp only [abs_neg, abs_of_pos (Real.sin_pos_of_mem_Ioo hθ), smul_eq_mul]
  ring

/-! ## Polynomials of a lower degree -/

theorem degree_lt_succ_of_natDegree_le {q : ℝ[X]} {n : ℕ} (hq : q.natDegree ≤ n) :
    q.degree < (n + 1 : ℕ) :=
  (degree_le_of_natDegree_le hq).trans_lt (by exact_mod_cast n.lt_succ_self)

theorem natDegree_le_of_degree_lt_succ {q : ℝ[X]} {n : ℕ} (hq : q.degree < (n + 1 : ℕ)) :
    q.natDegree ≤ n := by
  rcases eq_or_ne q 0 with rfl | h0
  · rw [natDegree_zero]
    exact Nat.zero_le n
  · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h0).2 hq)

theorem intervalIntegrable_eval_mul_sign (q u : ℝ[X]) :
    IntervalIntegrable (fun x => q.eval x * Real.sign (u.eval x)) volume (-1) 1 :=
  intervalIntegrable_mul_sign (by norm_num) (g := fun x => q.eval x) (u := fun x => u.eval x)
    q.continuous.continuousOn u.continuous.continuousOn

theorem integral_chebyshevU_mul_sign {k n : ℕ} (hk : k ≤ n) :
    ∫ x in (-1 : ℝ)..1, (Chebyshev.U ℝ k).eval x *
      Real.sign ((Chebyshev.U ℝ (n + 1 : ℕ)).eval x) = 0 := by
  refine (integral_eq_integral_cos _).trans (Eq.trans ?_
    (integral_sin_mul_sign (j := k + 1) (N := n + 2) (Nat.succ_pos k) (by lia)))
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have h1 := Chebyshev.U_real_cos θ (k : ℤ)
  have h2 := Chebyshev.U_real_cos θ ((n + 1 : ℕ) : ℤ)
  have h3 : Real.sign ((Chebyshev.U ℝ (n + 1 : ℕ)).eval (Real.cos θ)) =
      Real.sign (Real.sin ((n + 2 : ℕ) * θ)) := by
    rw [← sign_mul_of_pos (Real.sin_pos_of_mem_Ioo hθ), h2]
    congr 3
    push_cast
    ring
  have h4 : (Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ =
      Real.sin ((k + 1 : ℕ) * θ) := by
    rw [h1]
    push_cast
    ring_nf
  rw [h3, ← h4]
  ring

theorem integral_mul_sign_eq_zero_of_degree_lt {n : ℕ} (m : ℕ) (hm : m ≤ n + 1) (q : ℝ[X])
    (hq : q.degree < m) :
    ∫ x in (-1 : ℝ)..1, q.eval x * Real.sign ((Chebyshev.U ℝ (n + 1 : ℕ)).eval x) = 0 := by
  induction m generalizing q with
  | zero =>
    have h : q = 0 := by
      ext k
      rw [coeff_zero]
      exact (degree_lt_iff_coeff_zero q 0).1 hq k (Nat.zero_le k)
    simp only [h, eval_zero, zero_mul, intervalIntegral.integral_zero]
  | succ m ih =>
    set u : ℝ[X] := Chebyshev.U ℝ (m : ℤ) with hu
    have hlead : u.coeff m = 2 ^ m := by
      have h1 := Chebyshev.leadingCoeff_U_natCast (R := ℝ) m
      rwa [Polynomial.leadingCoeff, Chebyshev.natDegree_U_natCast] at h1
    set c : ℝ := q.coeff m / 2 ^ m with hc
    set r : ℝ[X] := q - C c * u with hr
    have hrdeg : r.degree < m := by
      rw [degree_lt_iff_coeff_zero]
      intro k hk
      rw [hr, coeff_sub, coeff_C_mul]
      rcases hk.eq_or_lt with h | h
      · rw [← h, hlead, hc, div_mul_cancel₀ _ (by positivity), sub_self]
      · rw [(degree_lt_iff_coeff_zero q (m + 1)).1 hq k h,
          coeff_eq_zero_of_natDegree_lt (by rwa [hu, Chebyshev.natDegree_U_natCast]), mul_zero,
          sub_zero]
    have h1 := ih (by lia) r hrdeg
    have h2 := integral_chebyshevU_mul_sign (k := m) (n := n) (by lia)
    have h3 (x : ℝ) : q.eval x * Real.sign ((Chebyshev.U ℝ (n + 1 : ℕ)).eval x) =
        r.eval x * Real.sign ((Chebyshev.U ℝ (n + 1 : ℕ)).eval x) +
          c * (u.eval x * Real.sign ((Chebyshev.U ℝ (n + 1 : ℕ)).eval x)) := by
      rw [hr, eval_sub, eval_mul, eval_C]
      ring
    simp only [h3]
    rw [intervalIntegral.integral_add (intervalIntegrable_eval_mul_sign r _)
      ((intervalIntegrable_eval_mul_sign u _).const_mul c), h1,
      intervalIntegral.integral_const_mul, h2, mul_zero, add_zero]

/-! ## A sign that does not change -/

/-- `e` *changes its sign* at `y`: the values close to `y` on the left and on the right have
different signs. -/
def ChangesSignAt (e : ℝ → ℝ) (y : ℝ) : Prop :=
  ∃ ε > 0, ∀ s ∈ Ioo (y - ε) y, ∀ t ∈ Ioo y (y + ε), e s * e t < 0

theorem isOpen_setOf_eventually_nhdsNE (p : ℝ → Prop) : IsOpen {x | ∀ᶠ y in 𝓝[≠] x, p y} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, hxU, hs⟩ := mem_nhdsWithin.1 hx
  filter_upwards [hU.mem_nhds hxU] with z hz
  by_cases hzx : z = x
  · rw [hzx]
    exact hx
  · have h : U ∩ {x}ᶜ ∈ 𝓝 z := (hU.inter isOpen_compl_singleton).mem_nhds ⟨hz, hzx⟩
    exact mem_nhdsWithin_of_mem_nhds (mem_of_superset h hs)

/-- A continuous function on an interval that has a constant sign in a punctured neighbourhood of
each point has a constant sign. -/
theorem nonneg_or_nonpos_of_eventually {a b : ℝ} {h : ℝ → ℝ} (hc : ContinuousOn h (Ioo a b))
    (hloc : ∀ y ∈ Ioo a b, (∀ᶠ x in 𝓝[≠] y, 0 < h x) ∨ ∀ᶠ x in 𝓝[≠] y, h x < 0) :
    (∀ x ∈ Ioo a b, 0 ≤ h x) ∨ ∀ x ∈ Ioo a b, h x ≤ 0 := by
  have hlim (x : ℝ) (hx : x ∈ Ioo a b) : Tendsto h (𝓝[≠] x) (𝓝 (h x)) :=
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  have hdisj : Disjoint {x | ∀ᶠ y in 𝓝[≠] x, 0 < h y} {x | ∀ᶠ y in 𝓝[≠] x, h y < 0} := by
    refine Set.disjoint_left.2 fun x h1 h2 => ?_
    have h3 : ∀ᶠ y in 𝓝[≠] x, 0 < h y := h1
    have h4 : ∀ᶠ y in 𝓝[≠] x, h y < 0 := h2
    obtain ⟨y, hy1, hy2⟩ := (h3.and h4).exists
    exact lt_asymm hy1 hy2
  rcases IsPreconnected.subset_or_subset (isOpen_setOf_eventually_nhdsNE fun y => 0 < h y)
    (isOpen_setOf_eventually_nhdsNE fun y => h y < 0) hdisj (fun y hy => hloc y hy)
    (isPreconnected_Ioo (a := a) (b := b)) with hs | hs
  · refine Or.inl fun x hx => ?_
    have h1 : ∀ᶠ y in 𝓝[≠] x, 0 < h y := hs hx
    exact ge_of_tendsto (hlim x hx) (h1.mono fun y hy => hy.le)
  · refine Or.inr fun x hx => ?_
    have h1 : ∀ᶠ y in 𝓝[≠] x, h y < 0 := hs hx
    exact le_of_tendsto (hlim x hx) (h1.mono fun y hy => hy.le)

/-- At a simple zero of a polynomial `u` where `e` changes its sign, the product `e u` has a
constant sign in a punctured neighbourhood. -/
theorem eventually_sign_of_simple_root {e : ℝ → ℝ} {R : ℝ[X]} {y : ℝ} (hR : R.eval y ≠ 0)
    (he : ChangesSignAt e y) :
    (∀ᶠ x in 𝓝[≠] y, 0 < e x * ((x - y) * R.eval x)) ∨
      ∀ᶠ x in 𝓝[≠] y, e x * ((x - y) * R.eval x) < 0 := by
  obtain ⟨ε, hε, hch⟩ := he
  have hRc : ∀ᶠ x in 𝓝 y, 0 < R.eval x * R.eval y := by
    have h1 : Continuous fun x => R.eval x * R.eval y := R.continuous.mul continuous_const
    exact h1.continuousAt.eventually_const_lt (mul_self_pos.2 hR)
  set s₀ := y - ε / 2 with hs₀
  set t₀ := y + ε / 2 with ht₀
  have hs0 : s₀ ∈ Ioo (y - ε) y := ⟨by linarith, by linarith⟩
  have ht0 : t₀ ∈ Ioo y (y + ε) := ⟨by linarith, by linarith⟩
  have hst := hch s₀ hs0 t₀ ht0
  have hv : e t₀ * R.eval y ≠ 0 := by
    refine mul_ne_zero (fun h => ?_) hR
    rw [h, mul_zero] at hst
    exact lt_irrefl _ hst
  have key : ∀ᶠ x in 𝓝[≠] y, 0 < e x * ((x - y) * R.eval x) * (e t₀ * R.eval y) := by
    have h1 : ∀ᶠ x in 𝓝 y, x ∈ Ioo (y - ε) (y + ε) :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds hRc, self_mem_nhdsWithin]
      with x hx hRx hxy
    have h2 : 0 < e x * e t₀ * (x - y) := by
      rcases lt_or_gt_of_ne (show x ≠ y from hxy) with h | h
      · exact mul_pos_of_neg_of_neg (hch x ⟨hx.1, h⟩ t₀ ht0) (sub_neg.2 h)
      · refine mul_pos ?_ (sub_pos.2 h)
        have h3 := mul_pos_of_neg_of_neg (hch s₀ hs0 x ⟨h, hx.2⟩) hst
        have h4 : e s₀ * e x * (e s₀ * e t₀) = e s₀ * e s₀ * (e x * e t₀) := by ring
        rw [h4] at h3
        exact pos_of_mul_pos_right h3 (mul_self_nonneg _)
    have h5 := mul_pos h2 hRx
    calc 0 < e x * e t₀ * (x - y) * (R.eval x * R.eval y) := h5
      _ = e x * ((x - y) * R.eval x) * (e t₀ * R.eval y) := by ring
  rcases lt_or_gt_of_ne hv with h | h
  · refine Or.inr (key.mono fun x hx => ?_)
    by_contra h1
    exact absurd hx (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h1) h.le).not_gt
  · refine Or.inl (key.mono fun x hx => ?_)
    exact pos_of_mul_pos_left hx h.le

/-! ## The zeros of `U_n` -/

theorem mem_rootsU_iff {n : ℕ} {x : ℝ} :
    x ∈ (Chebyshev.U ℝ (n : ℤ)).roots.toFinset ↔ (Chebyshev.U ℝ (n : ℤ)).eval x = 0 := by
  have h : Chebyshev.U ℝ (n : ℤ) ≠ 0 := Chebyshev.U_ne_zero ℝ n (by lia)
  rw [Multiset.mem_toFinset, mem_roots h, IsRoot.def]

theorem nodup_rootsU (n : ℕ) : (Chebyshev.U ℝ (n : ℤ)).roots.Nodup := by
  rw [Chebyshev.roots_U_real]
  exact Finset.nodup _

theorem card_rootsU (n : ℕ) : (Chebyshev.U ℝ (n : ℤ)).roots.toFinset.card = n := by
  rw [Chebyshev.roots_U_real, Finset.val_toFinset, Finset.card_image_of_injOn, Finset.card_range]
  exact (Finset.range n).nodup_map_iff_injOn.mp (Chebyshev.roots_U_real_nodup n)

theorem rootsU_mem_Ioo {n : ℕ} {x : ℝ} (hx : (Chebyshev.U ℝ (n : ℤ)).eval x = 0) :
    x ∈ Ioo (-1 : ℝ) 1 := by
  have h := mem_rootsU_iff.2 hx
  rw [Chebyshev.roots_U_real, Finset.val_toFinset, Finset.mem_image] at h
  obtain ⟨k, hk, rfl⟩ := h
  have hk' : (k : ℝ) + 1 < n + 1 := by
    exact_mod_cast Nat.succ_lt_succ (Finset.mem_range.1 hk)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : 0 < ((k : ℝ) + 1) * π / (n + 1) := by positivity
  have h2 : ((k : ℝ) + 1) * π / (n + 1) < π := by
    rw [div_lt_iff₀ hn, mul_comm]
    exact mul_lt_mul_of_pos_left hk' Real.pi_pos
  constructor
  · rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi h1.le le_rfl h2
  · have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h2.le h1
    rwa [Real.cos_zero] at h3

theorem exists_factor_of_rootU {n : ℕ} {y : ℝ} (hy : (Chebyshev.U ℝ (n : ℤ)).eval y = 0) :
    ∃ R : ℝ[X], Chebyshev.U ℝ (n : ℤ) = (X - C y) * R ∧ R.eval y ≠ 0 := by
  have hne : Chebyshev.U ℝ (n : ℤ) ≠ 0 := Chebyshev.U_ne_zero ℝ n (by lia)
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 (IsRoot.def.2 hy)
  refine ⟨R, hR, fun h => ?_⟩
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 (IsRoot.def.2 h)
  have h1 : (X - C y) ^ 2 ∣ Chebyshev.U ℝ (n : ℤ) := ⟨Q, by rw [hR, hQ]; ring⟩
  have h2 := (le_rootMultiplicity_iff hne).2 h1
  have h3 := Multiset.nodup_iff_count_le_one.1 (nodup_rootsU n) y
  rw [count_roots] at h3
  lia

/-! ## Rolle's theorem for many zeros -/

theorem rolle_finset_step {a b : ℝ} {g g' : ℝ → ℝ} (hg : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    {S : Finset ℝ} (hS : ∀ x ∈ S, x ∈ Ioo a b ∧ g x = 0) {m : ℕ} (hm : S.card = m + 1) :
    ∃ T : Finset ℝ, T.card = m ∧ ∀ x ∈ T, x ∉ S ∧ x ∈ Ioo a b ∧ g' x = 0 := by
  have h (i : Fin m) : ∃ c ∈ Ioo (S.orderEmbOfFin hm i.castSucc) (S.orderEmbOfFin hm i.succ),
      g' c = 0 := by
    have h1 := hS _ (S.orderEmbOfFin_mem hm i.castSucc)
    have h2 := hS _ (S.orderEmbOfFin_mem hm i.succ)
    have hsub : Icc (S.orderEmbOfFin hm i.castSucc) (S.orderEmbOfFin hm i.succ) ⊆ Ioo a b :=
      fun x hx => ⟨h1.1.1.trans_le hx.1, hx.2.trans_lt h2.1.2⟩
    have hlt : i.castSucc < i.succ := by
      rw [Fin.lt_def]
      exact Nat.lt_succ_self _
    exact exists_hasDerivAt_eq_zero ((S.orderEmbOfFin hm).strictMono hlt)
      (fun x hx => (hg x (hsub hx)).continuousAt.continuousWithinAt) (h1.2.trans h2.2.symm)
      fun x hx => hg x (hsub (Ioo_subset_Icc_self hx))
  choose c hc using h
  have hmono : StrictMono c := by
    intro i j hij
    have hle : i.succ ≤ j.castSucc := by
      rw [Fin.le_def]
      exact Nat.succ_le_of_lt hij
    exact ((hc i).1.2.trans_le ((S.orderEmbOfFin hm).monotone hle)).trans (hc j).1.1
  refine ⟨Finset.univ.map ⟨c, hmono.injective⟩, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
    have h1 := hS _ (S.orderEmbOfFin_mem hm i.castSucc)
    have h2 := hS _ (S.orderEmbOfFin_mem hm i.succ)
    refine ⟨fun hmem => ?_, ⟨h1.1.1.trans (hc i).1.1, (hc i).1.2.trans h2.1.2⟩, (hc i).2⟩
    have h3 : c i ∈ Set.range (S.orderEmbOfFin hm) := by
      rw [Finset.range_orderEmbOfFin]
      exact hmem
    obtain ⟨j, hj⟩ := h3
    have h4 : S.orderEmbOfFin hm i.castSucc < S.orderEmbOfFin hm j := by
      rw [hj]
      exact (hc i).1.1
    have h5 : S.orderEmbOfFin hm j < S.orderEmbOfFin hm i.succ := by
      rw [hj]
      exact (hc i).1.2
    have h6 : (i : ℕ) < j := (S.orderEmbOfFin hm).lt_iff_lt.1 h4
    have h7 : (j : ℕ) < i + 1 := (S.orderEmbOfFin hm).lt_iff_lt.1 h5
    lia

theorem rolle_finset {a b : ℝ} {G : ℕ → ℝ → ℝ} {N : ℕ}
    (hG : ∀ k < N, ∀ x ∈ Ioo a b, HasDerivAt (G k) (G (k + 1) x) x) (m : ℕ) (k : ℕ)
    (hk : k + m ≤ N) (S : Finset ℝ) (hm : S.card = m + 1)
    (hS : ∀ x ∈ S, x ∈ Ioo a b ∧ G k x = 0) : ∃ x ∈ Ioo a b, G (k + m) x = 0 := by
  induction m generalizing k S with
  | zero =>
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [hm]; exact Nat.succ_pos 0)
    exact ⟨x, (hS x hx).1, (hS x hx).2⟩
  | succ m ih =>
    obtain ⟨T, hT, hT0⟩ := rolle_finset_step (hG k (by lia)) hS hm
    obtain ⟨x, hx, hx0⟩ := ih (k + 1) (by lia) T hT fun x hx => (hT0 x hx).2
    refine ⟨x, hx, ?_⟩
    rw [show k + (m + 1) = k + 1 + m by lia]
    exact hx0

/-- A function changes its sign at a zero with a derivative that is not `0`. -/
theorem changesSignAt_of_hasDerivAt {e : ℝ → ℝ} {d y : ℝ} (h : HasDerivAt e d y) (hd : d ≠ 0)
    (hy : e y = 0) : ChangesSignAt e y := by
  have h1 : Tendsto (fun x => d * slope e y x) (𝓝[≠] y) (𝓝 (d * d)) :=
    (hasDerivAt_iff_tendsto_slope.1 h).const_mul d
  have h2 : ∀ᶠ x in 𝓝[≠] y, 0 < d * slope e y x := h1.eventually_const_lt (mul_self_pos.2 hd)
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhdsWithin_iff.1 h2
  have key (x : ℝ) (hx : |x - y| < ε) (hxy : x ≠ y) :
      ∃ r : ℝ, 0 < r ∧ d * e x = (x - y) * r := by
    have h3 : 0 < d * slope e y x := hs ⟨by rwa [Metric.mem_ball, Real.dist_eq], hxy⟩
    refine ⟨d * slope e y x, h3, ?_⟩
    rw [slope_def_field, hy, sub_zero]
    field_simp [sub_ne_zero.2 hxy]
  refine ⟨ε, hε, fun s hs' t ht => ?_⟩
  obtain ⟨r, hr, hr'⟩ := key s (by rw [abs_lt]; constructor <;> linarith [hs'.1, hs'.2]) hs'.2.ne
  obtain ⟨q, hq, hq'⟩ := key t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]) ht.1.ne'
  have h4 : (d * e s) * (d * e t) < 0 := by
    rw [hr', hq']
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.2 hs'.2) hr)
      (mul_pos (sub_pos.2 ht.1) hq)
  by_contra h5
  have h6 := mul_nonneg (not_lt.1 h5) (mul_self_nonneg d)
  linarith [show (d * e s) * (d * e t) = e s * e t * (d * d) by ring]

/-! ## The corollary -/

/-- The second part of the corollary. -/
theorem mean_of_sign_change {n : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) {p : ℝ[X]}
    (hp : p.natDegree ≤ n)
    (hz : ∀ x ∈ Ioo (-1 : ℝ) 1,
      f x - p.eval x = 0 ↔ (Chebyshev.U ℝ (n + 1 : ℕ)).eval x = 0)
    (hch : ∀ y, (Chebyshev.U ℝ (n + 1 : ℕ)).eval y = 0 →
      ChangesSignAt (fun x => f x - p.eval x) y) :
    (∀ q : ℝ[X], q.natDegree ≤ n →
      ∫ x in (-1 : ℝ)..1, |f x - p.eval x| ≤ ∫ x in (-1 : ℝ)..1, |f x - q.eval x|) ∧
    ∫ x in (-1 : ℝ)..1, |f x - p.eval x| =
      |∫ x in (-1 : ℝ)..1, f x * Real.sign ((Chebyshev.U ℝ (n + 1 : ℕ)).eval x)| := by
  set u : ℝ[X] := Chebyshev.U ℝ (n + 1 : ℕ) with hu
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hcont (q : ℝ[X]) : ContinuousOn (fun x => f x - q.eval x) (Icc (-1) 1) :=
    hf.sub q.continuous.continuousOn
  -- the integral against the sign does not see a polynomial of a lower degree
  have hF (q : ℝ[X]) (hq : q.natDegree ≤ n) :
      ∫ x in (-1 : ℝ)..1, (f x - q.eval x) * Real.sign (u.eval x) =
        ∫ x in (-1 : ℝ)..1, f x * Real.sign (u.eval x) := by
    have h1 := integral_mul_sign_eq_zero_of_degree_lt (n := n) (n + 1) le_rfl q
      (degree_lt_succ_of_natDegree_le hq)
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_mul_sign hle hf u.continuous.continuousOn)
      (intervalIntegrable_eval_mul_sign q u), h1, sub_zero]
  have hbound (q : ℝ[X]) (hq : q.natDegree ≤ n) :
      |∫ x in (-1 : ℝ)..1, f x * Real.sign (u.eval x)| ≤
        ∫ x in (-1 : ℝ)..1, |f x - q.eval x| := by
    rw [← hF q hq]
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
    refine intervalIntegral.integral_mono_on hle
      (intervalIntegrable_mul_sign hle (hcont q) u.continuous.continuousOn).abs
      ((hcont q).abs.intervalIntegrable_of_Icc hle) fun x _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_realSign_le_one _)
  -- the product `(f - p) U` has a constant sign
  have hsgn := nonneg_or_nonpos_of_eventually (a := -1) (b := 1)
    (h := fun x => (f x - p.eval x) * u.eval x)
    (((hcont p).mono Ioo_subset_Icc_self).mul u.continuous.continuousOn) (by
      intro y hy
      by_cases h0 : u.eval y = 0
      · obtain ⟨R, hR, hRy⟩ := exists_factor_of_rootU (n := n + 1) h0
        have h1 := eventually_sign_of_simple_root hRy (hch y h0)
        have h2 (x : ℝ) : u.eval x = (x - y) * R.eval x := by
          rw [hu, hR, eval_mul, eval_sub, eval_X, eval_C]
        simp only [h2]
        exact h1
      · have h1 : (f y - p.eval y) * u.eval y ≠ 0 :=
          mul_ne_zero (fun h => h0 ((hz y hy).1 h)) h0
        have h2 : ContinuousAt (fun x => (f x - p.eval x) * u.eval x) y :=
          ((hcont p).mul u.continuous.continuousOn).continuousAt (Icc_mem_nhds hy.1 hy.2)
        rcases lt_or_gt_of_ne h1 with h | h
        · exact Or.inr (nhdsWithin_le_nhds (h2.eventually_lt_const h))
        · exact Or.inl (nhdsWithin_le_nhds (h2.eventually_const_lt h)))
  have habs (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : (0 ≤ (f x - p.eval x) * u.eval x →
      (f x - p.eval x) * Real.sign (u.eval x) = |f x - p.eval x|) ∧
      ((f x - p.eval x) * u.eval x ≤ 0 →
      (f x - p.eval x) * Real.sign (u.eval x) = -|f x - p.eval x|) := by
    rcases lt_trichotomy (u.eval x) 0 with h | h | h
    · rw [Real.sign_of_neg h]
      constructor <;> intro h1
      · rw [abs_of_nonpos (nonpos_of_mul_nonneg_left h1 h)]
        ring
      · rw [abs_of_nonneg (nonneg_of_mul_nonpos_left h1 h)]
        ring
    · rw [(hz x hx).2 h]
      simp only [zero_mul, abs_zero, neg_zero, implies_true, and_self]
    · rw [Real.sign_of_pos h]
      constructor <;> intro h1
      · rw [abs_of_nonneg (nonneg_of_mul_nonneg_left h1 h)]
        ring
      · rw [abs_of_nonpos (nonpos_of_mul_nonpos_left h1 h)]
        ring
  have hcongr {A B : ℝ → ℝ} (hAB : ∀ x ∈ Ioo (-1 : ℝ) 1, A x = B x) :
      ∫ x in (-1 : ℝ)..1, A x = ∫ x in (-1 : ℝ)..1, B x := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hAB
  have hnonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, |f x - p.eval x| :=
    intervalIntegral.integral_nonneg hle fun x _ => abs_nonneg _
  have hmain : ∫ x in (-1 : ℝ)..1, |f x - p.eval x| =
      |∫ x in (-1 : ℝ)..1, f x * Real.sign (u.eval x)| := by
    rw [← hF p hp]
    rcases hsgn with h | h
    · rw [hcongr fun x hx => (habs x hx).1 (h x hx), abs_of_nonneg hnonneg]
    · rw [hcongr fun x hx => (habs x hx).2 (h x hx), intervalIntegral.integral_neg, abs_neg,
        abs_of_nonneg hnonneg]
  exact ⟨fun q hq => hmain.trans_le (hbound q hq), hmain⟩

/-- The third part of the corollary. -/
theorem interpolation_changesSign {n : ℕ} {f : ℝ → ℝ}
    (hd : ∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Ioo (-1) 1))
    (h0 : ∀ x ∈ Ioo (-1 : ℝ) 1, iteratedDeriv (n + 1) f x ≠ 0) {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (hi : ∀ x, (Chebyshev.U ℝ (n + 1 : ℕ)).eval x = 0 → p.eval x = f x) :
    (∀ x ∈ Ioo (-1 : ℝ) 1,
      f x - p.eval x = 0 ↔ (Chebyshev.U ℝ (n + 1 : ℕ)).eval x = 0) ∧
    ∀ y, (Chebyshev.U ℝ (n + 1 : ℕ)).eval y = 0 →
      ChangesSignAt (fun x => f x - p.eval x) y := by
  set S := (Chebyshev.U ℝ (n + 1 : ℕ)).roots.toFinset with hSdef
  have hcard : S.card = n + 1 := card_rootsU (n + 1)
  let G : ℕ → ℝ → ℝ := fun k x => iteratedDeriv k f x - (derivative^[k] p).eval x
  have hG : ∀ k < n + 1, ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (G k) (G (k + 1) x) x := by
    intro k hk x hx
    have h1 : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
      rw [iteratedDeriv_succ]
      exact ((hd k (by lia)).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    have h2 := (derivative^[k] p).hasDerivAt x
    rw [← Function.iterate_succ_apply' (⇑derivative) k p] at h2
    exact h1.sub h2
  have hGn (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : G (n + 1) x ≠ 0 := by
    have h1 : G (n + 1) x = iteratedDeriv (n + 1) f x := by
      change iteratedDeriv (n + 1) f x - (derivative^[n + 1] p).eval x = _
      rw [iterate_derivative_eq_zero (Nat.lt_succ_of_le hp), eval_zero, sub_zero]
    rw [h1]
    exact h0 x hx
  have hG0 (x : ℝ) : G 0 x = f x - p.eval x := by
    change iteratedDeriv 0 f x - (derivative^[0] p).eval x = _
    rw [iteratedDeriv_zero, Function.iterate_zero, id]
  have hS : ∀ x ∈ S, x ∈ Ioo (-1 : ℝ) 1 ∧ G 0 x = 0 := by
    intro x hx
    have h1 := mem_rootsU_iff.1 hx
    refine ⟨rootsU_mem_Ioo h1, ?_⟩
    rw [hG0, hi x h1, sub_self]
  constructor
  · intro x hx
    constructor
    · intro h
      by_contra hne
      have hxS : x ∉ S := fun h1 => hne (mem_rootsU_iff.1 h1)
      obtain ⟨z, hz, hz0⟩ := rolle_finset hG (n + 1) 0 (by lia) (insert x S)
        (by rw [Finset.card_insert_of_notMem hxS, hcard]) (by
          intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw
          · exact ⟨hx, (hG0 _).trans h⟩
          · exact hS w hw)
      rw [Nat.zero_add] at hz0
      exact hGn z hz hz0
    · intro h
      rw [hi x h, sub_self]
  · intro y hy
    have hyS : y ∈ S := mem_rootsU_iff.2 hy
    have hyI := (hS y hyS).1
    have hder : HasDerivAt (fun x => f x - p.eval x) (G 1 y) y := by
      have h1 := hG 0 n.succ_pos y hyI
      rw [show G 0 = fun x => f x - p.eval x from funext hG0] at h1
      exact h1
    refine changesSignAt_of_hasDerivAt hder (fun h1 => ?_) (by rw [hi y hy, sub_self])
    obtain ⟨T, hT, hT0⟩ := rolle_finset_step (hG 0 n.succ_pos) hS hcard
    have hyT : y ∉ T := fun h2 => (hT0 y h2).1 hyS
    obtain ⟨z, hz, hz0⟩ := rolle_finset hG n 1 (by lia) (insert y T)
      (by rw [Finset.card_insert_of_notMem hyT, hT]) (by
        intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact ⟨hyI, h1⟩
        · exact (hT0 w hw).2)
    rw [Nat.add_comm] at hz0
    exact hGn z hz hz0

/-- Let `n ≥ 0`.

1. For each polynomial `q` of degree at most `n`, `∫_{-1}^1 q sgn U_{n+1} dx = 0`.
2. Let `f` be continuous on `[-1, 1]` and let `p` be a polynomial of degree at most `n`. If `f - p`
   is `0` exactly at the zeros of `U_{n+1}` in `(-1, 1)` and changes its sign at each of them, then
   `p` is a best approximation of `f` in the mean, and
   `‖f - p‖_1 = |∫_{-1}^1 f sgn U_{n+1} dx|`.
3. If `f`, continuous on `[-1, 1]`, has `n + 1` derivatives in `(-1, 1)` and `f^{(n+1)}` has no zero
   there, then there is a polynomial `p` of degree at most `n` with `p(x_k) = f(x_k)` at the zeros
   `x_k` of `U_{n+1}`, and each such polynomial satisfies the condition in 2. -/
@[book "cor:chba-canonical"]
theorem chba_canonical (n : ℕ) :
    (∀ q : ℝ[X], q.natDegree ≤ n →
      ∫ x in (-1 : ℝ)..1, q.eval x * Real.sign ((Chebyshev.U ℝ (n + 1 : ℕ)).eval x) = 0) ∧
    ∀ f : ℝ → ℝ, ContinuousOn f (Icc (-1) 1) →
      (∀ p : ℝ[X], p.natDegree ≤ n →
        (∀ x ∈ Ioo (-1 : ℝ) 1,
          f x - p.eval x = 0 ↔ (Chebyshev.U ℝ (n + 1 : ℕ)).eval x = 0) →
        (∀ y, (Chebyshev.U ℝ (n + 1 : ℕ)).eval y = 0 →
          ChangesSignAt (fun x => f x - p.eval x) y) →
        (∀ q : ℝ[X], q.natDegree ≤ n →
          ∫ x in (-1 : ℝ)..1, |f x - p.eval x| ≤ ∫ x in (-1 : ℝ)..1, |f x - q.eval x|) ∧
        ∫ x in (-1 : ℝ)..1, |f x - p.eval x| =
          |∫ x in (-1 : ℝ)..1, f x * Real.sign ((Chebyshev.U ℝ (n + 1 : ℕ)).eval x)|) ∧
      ((∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Ioo (-1) 1)) →
        (∀ x ∈ Ioo (-1 : ℝ) 1, iteratedDeriv (n + 1) f x ≠ 0) →
        (∃ p : ℝ[X], p.natDegree ≤ n ∧
          ∀ x, (Chebyshev.U ℝ (n + 1 : ℕ)).eval x = 0 → p.eval x = f x) ∧
        ∀ p : ℝ[X], p.natDegree ≤ n →
          (∀ x, (Chebyshev.U ℝ (n + 1 : ℕ)).eval x = 0 → p.eval x = f x) →
          (∀ x ∈ Ioo (-1 : ℝ) 1,
            f x - p.eval x = 0 ↔ (Chebyshev.U ℝ (n + 1 : ℕ)).eval x = 0) ∧
          ∀ y, (Chebyshev.U ℝ (n + 1 : ℕ)).eval y = 0 →
            ChangesSignAt (fun x => f x - p.eval x) y) := by
  refine ⟨fun q hq => integral_mul_sign_eq_zero_of_degree_lt (n + 1) le_rfl q
    (degree_lt_succ_of_natDegree_le hq),
    fun f hf => ⟨fun p hp hz hch => mean_of_sign_change hf hp hz hch, fun hd h0 => ⟨?_, ?_⟩⟩⟩
  · have hinj : Set.InjOn (id : ℝ → ℝ) (Chebyshev.U ℝ (n + 1 : ℕ)).roots.toFinset :=
      Function.injective_id.injOn
    have hdeg := Lagrange.degree_interpolate_lt f hinj
    rw [card_rootsU] at hdeg
    refine ⟨Lagrange.interpolate (Chebyshev.U ℝ (n + 1 : ℕ)).roots.toFinset id f,
      natDegree_le_of_degree_lt_succ hdeg, fun x hx => ?_⟩
    exact Lagrange.eval_interpolate_at_node f hinj (mem_rootsU_iff.2 hx)
  · intro p hp hi
    exact interpolation_changesSign hd h0 hp hi

end Math3.N23
