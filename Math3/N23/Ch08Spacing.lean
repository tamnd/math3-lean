/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Math3.N23.Ch08Classical
import Math3.Core

/-!
# N23 Chapter 8: The spacing of the zeros of the Legendre polynomials

With `u(θ) = √(sin θ) P_n(cos θ)` the equation of Legendre has no term with the first derivative,
and the coefficient of `u` is larger than `(n + 1/2)²`. So the comparison with the function
`sin ((n + 1/2) (θ - a))` bounds the distance of two neighbouring zeros. The proof here uses the
Wronskian of the two functions and does not need a comparison theorem.
-/

namespace Math3.N23

open Filter Polynomial Set Topology

/-- The equation of the Legendre polynomials at a point `cos θ`. -/
private theorem legendre_eq {n : ℕ} {P : ℝ[X]} (hP : IsJacobi 0 0 n P) (x : ℝ) :
    (1 - x ^ 2) * P.derivative.derivative.eval x - 2 * x * P.derivative.eval x +
      n * (n + 1) * P.eval x = 0 := by
  have h := congrArg (Polynomial.eval x)
    (jacobi_ode (α := 0) (β := 0) (by norm_num) (by norm_num) hP.1)
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, eval_zero] at h
  linear_combination h

/-- The function `P_n(cos θ)`. -/
private noncomputable def legY (P : ℝ[X]) (θ : ℝ) : ℝ := P.eval (Real.cos θ)

/-- Its derivative. -/
private noncomputable def legY' (P : ℝ[X]) (θ : ℝ) : ℝ :=
  P.derivative.eval (Real.cos θ) * -Real.sin θ

private theorem hasDerivAt_legY (P : ℝ[X]) (θ : ℝ) : HasDerivAt (legY P) (legY' P θ) θ :=
  (P.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)

private theorem hasDerivAt_legY' (P : ℝ[X]) (θ : ℝ) :
    HasDerivAt (legY' P) (P.derivative.derivative.eval (Real.cos θ) * Real.sin θ ^ 2 -
      P.derivative.eval (Real.cos θ) * Real.cos θ) θ := by
  have h1 : HasDerivAt (fun θ => P.derivative.eval (Real.cos θ))
      (P.derivative.derivative.eval (Real.cos θ) * -Real.sin θ) θ :=
    (P.derivative.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  refine (h1.fun_mul (Real.hasDerivAt_sin θ).fun_neg).congr_deriv ?_
  ring

private theorem hasDerivAt_sqrt_sin {θ : ℝ} (h : 0 < Real.sin θ) :
    HasDerivAt (fun θ => √(Real.sin θ)) (Real.cos θ / (2 * √(Real.sin θ))) θ :=
  (Real.hasDerivAt_sin θ).sqrt h.ne'

/-- The Wronskian of `√(sin θ) P_n(cos θ)` and of `sin (N (θ - a))`. -/
private noncomputable def legD (P : ℝ[X]) (N a θ : ℝ) : ℝ :=
  (Real.cos θ / (2 * √(Real.sin θ)) * legY P θ + √(Real.sin θ) * legY' P θ) *
      Real.sin (N * (θ - a)) -
    √(Real.sin θ) * legY P θ * (Real.cos (N * (θ - a)) * N)

private theorem hasDerivAt_legD {n : ℕ} {P : ℝ[X]} (hP : IsJacobi 0 0 n P) (a : ℝ) {θ : ℝ}
    (h : 0 < Real.sin θ) :
    HasDerivAt (legD P (n + 1 / 2) a)
      (-(1 / (4 * Real.sin θ ^ 2)) * (√(Real.sin θ) * legY P θ) *
        Real.sin ((n + 1 / 2) * (θ - a))) θ := by
  have hs := hasDerivAt_sqrt_sin h
  have hs0 : 0 < √(Real.sin θ) := Real.sqrt_pos.2 h
  have hsq : √(Real.sin θ) ^ 2 = Real.sin θ := Real.sq_sqrt h.le
  have h1 : HasDerivAt (fun θ => Real.cos θ / (2 * √(Real.sin θ)))
      (-(Real.sin θ / (2 * √(Real.sin θ))) -
        Real.cos θ ^ 2 / (4 * Real.sin θ * √(Real.sin θ))) θ := by
    refine ((Real.hasDerivAt_cos θ).fun_div (hs.const_mul 2) (by positivity)).congr_deriv ?_
    generalize √(Real.sin θ) = s at hs0 hsq ⊢
    rw [← hsq]
    field_simp
    ring
  have h2 : HasDerivAt (fun θ : ℝ => ((n : ℝ) + 1 / 2) * (θ - a)) ((n : ℝ) + 1 / 2) θ := by
    simpa only [mul_one] using ((hasDerivAt_id' θ).sub_const a).const_mul ((n : ℝ) + 1 / 2)
  have h3 := ((h1.fun_mul (hasDerivAt_legY P θ)).fun_add
    (hs.fun_mul (hasDerivAt_legY' P θ))).fun_mul h2.sin
  have h4 := (hs.fun_mul (hasDerivAt_legY P θ)).fun_mul (h2.cos.mul_const ((n : ℝ) + 1 / 2))
  refine (h3.fun_sub h4).congr_deriv ?_
  have hode := legendre_eq hP (Real.cos θ)
  have hcs : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    linear_combination -Real.sin_sq_add_cos_sq θ
  rw [hcs] at hode
  have key : (-(Real.sin θ / (2 * √(Real.sin θ))) -
        Real.cos θ ^ 2 / (4 * Real.sin θ * √(Real.sin θ))) * legY P θ +
      Real.cos θ / (2 * √(Real.sin θ)) * legY' P θ +
      (Real.cos θ / (2 * √(Real.sin θ)) * legY' P θ + √(Real.sin θ) *
        (P.derivative.derivative.eval (Real.cos θ) * Real.sin θ ^ 2 -
          P.derivative.eval (Real.cos θ) * Real.cos θ)) =
      -(((n : ℝ) + 1 / 2) ^ 2 + 1 / (4 * Real.sin θ ^ 2)) * (√(Real.sin θ) * legY P θ) := by
    have h5 : P.derivative.derivative.eval (Real.cos θ) * Real.sin θ ^ 2 =
        2 * Real.cos θ * P.derivative.eval (Real.cos θ) - n * (n + 1) * legY P θ := by
      rw [legY]
      linear_combination hode
    have h6 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linear_combination -hcs
    rw [h5, h6, legY']
    set s := √(Real.sin θ)
    rw [← hsq]
    field_simp
    ring
  linear_combination Real.sin (((n : ℝ) + 1 / 2) * (θ - a)) * key

/-- Between a zero `a` and a zero `b` with `b - a ≥ π/N` the function cannot have one sign. -/
private theorem legendre_sturm {n : ℕ} {P : ℝ[X]} (hP : IsJacobi 0 0 n P) {a b : ℝ} (ha : 0 < a)
    (hb : b < Real.pi) (hab : Real.pi / (n + 1 / 2) ≤ b - a) (h0 : legY P a = 0) (σ : ℝ)
    (h : ∀ θ ∈ Ioo a b, 0 < σ * legY P θ) : False := by
  have hN : (0 : ℝ) < n + 1 / 2 := by positivity
  set c := a + Real.pi / (n + 1 / 2) with hc
  have hac : a < c := by
    have := div_pos Real.pi_pos hN
    linarith
  have hcb : c ≤ b := by linarith
  have hNc : ((n : ℝ) + 1 / 2) * (c - a) = Real.pi := by
    rw [hc, add_sub_cancel_left, mul_div_cancel₀ _ hN.ne']
  have hsin (θ : ℝ) (hθ : θ ∈ Icc a c) : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hθ.1) ((hθ.2.trans hcb).trans_lt hb)
  have hd (θ : ℝ) (hθ : θ ∈ Icc a c) :=
    (hasDerivAt_legD hP a (hsin θ hθ)).const_mul σ
  have hanti : StrictAntiOn (fun θ => σ * legD P (n + 1 / 2) a θ) (Icc a c) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt) fun θ hθ => ?_
    rw [interior_Icc] at hθ
    rw [(hd θ (Ioo_subset_Icc_self hθ)).deriv]
    have h1 := hsin θ (Ioo_subset_Icc_self hθ)
    have h2 : 0 < Real.sin ((n + 1 / 2) * (θ - a)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hN (sub_pos.2 hθ.1)) ?_
      rw [← hNc]
      exact mul_lt_mul_of_pos_left (by linarith [hθ.2]) hN
    have h3 := h θ ⟨hθ.1, hθ.2.trans_le hcb⟩
    have h4 : 0 < 1 / (4 * Real.sin θ ^ 2) * √(Real.sin θ) * (σ * legY P θ) *
        Real.sin ((n + 1 / 2) * (θ - a)) := by
      have := Real.sqrt_pos.2 h1
      positivity
    linarith
  have h1 := hanti (left_mem_Icc.2 hac.le) (right_mem_Icc.2 hac.le) hac
  have h2 : σ * legD P (n + 1 / 2) a a = 0 := by
    simp only [legD, h0, sub_self, mul_zero, Real.sin_zero, zero_mul]
  have h3 : σ * legD P (n + 1 / 2) a c = √(Real.sin c) * (n + 1 / 2) * (σ * legY P c) := by
    simp only [legD, hNc, Real.sin_pi, Real.cos_pi]
    ring
  have h4 : 0 ≤ σ * legY P c := by
    have hcont : Continuous fun θ => σ * legY P θ :=
      continuous_const.mul (P.continuous.comp Real.continuous_cos)
    refine ge_of_tendsto (x := 𝓝[<] c) ((hcont.tendsto c).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT hac] with θ hθ
    exact (h θ ⟨hθ.1, hθ.2.trans_le hcb⟩).le
  simp only [h2, h3] at h1
  have h5 := mul_nonneg (mul_nonneg (Real.sqrt_nonneg (Real.sin c)) hN.le) h4
  linarith

/-- Let `n ≥ 2`, and let `0 < θ_1 < ⋯ < θ_n < π` be the angles with `P_n(cos θ_k) = 0`. Then
`θ_{k+1} - θ_k < π / (n + 1/2)` for `1 ≤ k ≤ n - 1`. The Legendre polynomial `P_n` is the Jacobi
polynomial with `α = β = 0`. Here the index `k` starts at 0. The condition `n ≥ 2` is not needed,
because there is no `k` for smaller `n`. -/
@[book "prop:opol-legendre-spacing"]
theorem opol_legendre_spacing {n : ℕ} {P : ℝ[X]} (hP : IsJacobi 0 0 n P) {θ : Fin n → ℝ}
    (hθ : StrictMono θ) (hmem : ∀ k, θ k ∈ Ioo 0 Real.pi)
    (hzero : ∀ k, P.eval (Real.cos (θ k)) = 0) (k : ℕ) (hk : k + 1 < n) :
    θ ⟨k + 1, hk⟩ - θ ⟨k, (Nat.lt_succ_self k).trans hk⟩ < Real.pi / (n + 1 / 2) := by
  set i : Fin n := ⟨k, (Nat.lt_succ_self k).trans hk⟩ with hi
  set j : Fin n := ⟨k + 1, hk⟩ with hj
  by_contra hcon
  rw [not_lt] at hcon
  have hP0 : P ≠ 0 := by
    intro h0
    have h1 := hP.1.natDegree_eq
    rw [h0, natDegree_zero] at h1
    lia
  have hlt : θ i < θ j := hθ (by rw [hi, hj, Fin.mk_lt_mk]; lia)
  -- the angles are all zeros
  have hinj : Function.Injective fun k => Real.cos (θ k) := fun k l hkl =>
    hθ.injective (Real.injOn_cos (Ioo_subset_Icc_self (hmem k)) (Ioo_subset_Icc_self (hmem l)) hkl)
  have hroots : Finset.univ.image (fun k => Real.cos (θ k)) = P.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      exact Multiset.mem_toFinset.2 ((mem_roots hP0).2 (hzero k))
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' P
        _ = n := hP.1.natDegree_eq
  have hne (t : ℝ) (ht : t ∈ Ioo (θ i) (θ j)) : legY P t ≠ 0 := by
    intro h0
    have h1 : Real.cos t ∈ P.roots.toFinset :=
      Multiset.mem_toFinset.2 ((mem_roots hP0).2 h0)
    rw [← hroots] at h1
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h1
    have h2 : θ l = t := Real.injOn_cos (Ioo_subset_Icc_self (hmem l))
      ⟨((hmem i).1.trans ht.1).le, (ht.2.trans (hmem j).2).le⟩ hl
    rw [← h2] at ht
    have h3 := hθ.lt_iff_lt.1 ht.1
    have h4 := hθ.lt_iff_lt.1 ht.2
    rw [hi, Fin.lt_def] at h3
    rw [hj, Fin.lt_def] at h4
    simp only at h3 h4
    lia
  have hcont : Continuous (legY P) := P.continuous.comp Real.continuous_cos
  have hoc : (legY P '' Ioo (θ i) (θ j)).OrdConnected :=
    (isPreconnected_Ioo.image _ hcont.continuousOn).ordConnected
  have hm : (θ i + θ j) / 2 ∈ Ioo (θ i) (θ j) := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hne _ hm) with h3 | h3
  · refine legendre_sturm hP (hmem i).1 (hmem j).2 hcon (hzero i) (-1) fun x hx => ?_
    have h4 : legY P x < 0 := by
      by_contra h5
      obtain ⟨y, hy, hy0⟩ := hoc.out (mem_image_of_mem _ hm) (mem_image_of_mem _ hx)
        ⟨h3.le, not_lt.1 h5⟩
      exact hne y hy hy0
    linarith
  · refine legendre_sturm hP (hmem i).1 (hmem j).2 hcon (hzero i) 1 fun x hx => ?_
    have h4 : 0 < legY P x := by
      by_contra h5
      obtain ⟨y, hy, hy0⟩ := hoc.out (mem_image_of_mem _ hx) (mem_image_of_mem _ hm)
        ⟨not_lt.1 h5, h3.le⟩
      exact hne y hy hy0
    linarith

end Math3.N23
