/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.Algebra.Polynomial
import Math3.N23.Ch13JacksonInterval

/-!
# N23 Chapter 12: The best polynomials for a simple pole

The distance of the function `1/(x - a)` with `a > 1` from the polynomials of degree at most `n` on
`[-1, 1]`. The distance is `polyError` of the file on Jackson's theorem for the interval. The lower
bound is `le_polyError_of_alternation`, the direction of the alternation theorem that needs no
compactness.
-/

namespace Math3.N23

open Polynomial Set

/-! ## The lower bound from an alternation -/

/-- If the error of a polynomial of degree at most `n` has the values `D, -D, D, …` at `n + 2`
points of `[-1, 1]` in order, then `|D| ≤ E_n(f)`. -/
theorem le_polyError_of_alternation {n : ℕ} {f : ℝ → ℝ} (hb : IsBoundedFun (Icc (-1) 1) f)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) {x : ℕ → ℝ} (hx : ∀ k ≤ n + 1, x k ∈ Icc (-1 : ℝ) 1)
    (hlt : ∀ k ≤ n, x (k + 1) < x k) {D : ℝ}
    (h : ∀ k ≤ n + 1, f (x k) - p.eval (x k) = (-1) ^ k * D) : |D| ≤ polyError n f := by
  refine le_polyError hb fun q hq M hM => ?_
  by_contra hlt'
  rw [not_le] at hlt'
  set r : ℝ[X] := q - p with hr
  have hD : 0 < |D| := (abs_nonneg _).trans_lt ((hM _ (hx 0 (Nat.zero_le _))).trans_lt hlt')
  -- The sign of `r` at the points.
  have hsign (k : ℕ) (hk : k ≤ n + 1) : 0 < (-1) ^ k * D * r.eval (x k) := by
    have h1 : r.eval (x k) = (-1) ^ k * D - (f (x k) - q.eval (x k)) := by
      rw [← h k hk, hr, eval_sub]
      ring
    have h2 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by
      rw [← mul_pow]
      simp
    have h3 : (-1) ^ k * D * r.eval (x k) =
        |D| * |D| - (-1) ^ k * D * (f (x k) - q.eval (x k)) := by
      rw [h1, abs_mul_abs_self]
      linear_combination D * D * h2
    have h4 : (-1) ^ k * D * (f (x k) - q.eval (x k)) ≤ |D| * M := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (hM _ (hx k hk)) (abs_nonneg _)
    have h5 : |D| * M < |D| * |D| := mul_lt_mul_of_pos_left hlt' hD
    linarith
  -- A zero between two neighbors.
  have hzero (k : ℕ) (hk : k ≤ n) : ∃ z ∈ Ioo (x (k + 1)) (x k), r.eval z = 0 := by
    have h1 := hsign k (by omega)
    have h2 := hsign (k + 1) (by omega)
    have hc : ContinuousOn (fun y => (-1) ^ k * D * r.eval y) (Icc (x (k + 1)) (x k)) :=
      (continuous_const.mul r.continuous).continuousOn
    have h3 : (-1) ^ k * D * r.eval (x (k + 1)) < 0 := by
      rw [pow_succ] at h2
      linarith
    obtain ⟨z, hz, hz'⟩ := intermediate_value_Ioo (hlt k hk).le hc ⟨h3, h1⟩
    refine ⟨z, hz, ?_⟩
    have h4 : (-1) ^ k * D ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (abs_pos.1 hD)
    exact (mul_eq_zero.1 hz').resolve_left h4
  choose! z hz hz0 using hzero
  have hanti : StrictAnti fun i : Fin (n + 1) => z i := by
    refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    have h1 := hz i (by omega)
    have h2 := hz (i + 1) (by omega)
    simp only [Fin.val_succ, Fin.val_castSucc]
    exact h2.2.trans h1.1
  have h0 : r = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero r hanti.injective
      (fun i => hz0 i (by omega)) ?_
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le hq hp))
  have h1 := hsign 0 (Nat.zero_le _)
  rw [h0, eval_zero, mul_zero] at h1
  exact lt_irrefl _ h1

/-- A continuous function on `[0, b]` from `0` to `m c` takes the values `0, c, 2c, …, m c` at
points in this order. -/
theorem exists_ordered_values {g : ℝ → ℝ} {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hg : ContinuousOn g (Icc 0 b)) (h0 : g 0 = 0) {m : ℕ} (hm : g b = m * c) :
    ∀ j ≤ m, ∃ t : ℕ → ℝ, (∀ k ≤ j, t k ∈ Icc 0 b ∧ g (t k) = k * c) ∧
      ∀ k < j, t k < t (k + 1) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ => 0, fun k hk => ⟨left_mem_Icc.2 hb, ?_⟩, fun k hk => absurd hk (by omega)⟩
    rw [Nat.le_zero.1 hk, h0, Nat.cast_zero, zero_mul]
  | succ j ih =>
    intro hj
    obtain ⟨t, ht, ht'⟩ := ih (by omega)
    obtain ⟨h1, h2⟩ := ht j le_rfl
    have h3 : ((j + 1 : ℕ) : ℝ) * c ∈ Icc (g (t j)) (g b) := by
      rw [h2, hm]
      constructor
      · push_cast
        linarith
      · gcongr
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc h1.2 (hg.mono (Icc_subset_Icc_left h1.1)) h3
    have h4 : t j < s := by
      refine lt_of_le_of_ne hs.1 fun h => ?_
      rw [← h, h2] at hs'
      push_cast at hs'
      linarith
    refine ⟨fun k => if k ≤ j then t k else s, fun k hk => ?_, fun k hk => ?_⟩
    · rcases Nat.le_succ_iff.1 hk with hk | rfl
      · simpa only [hk, ite_true] using ht k hk
      · simp only [Nat.succ_eq_add_one, Nat.not_succ_le_self, ite_false]
        exact ⟨⟨h1.1.trans hs.1, hs.2⟩, hs'⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · simpa only [hk.le, Nat.succ_le_of_lt hk, ite_true] using ht' k hk
      · simpa only [le_refl, ite_true, Nat.not_succ_le_self, ite_false] using h4

/-! ## The angle -/

/-- The function `φ(θ) = (n + 1) θ + 2 α(θ)`, where `α(θ)` is the argument of `1 - ρ e^{-iθ}`. -/
private noncomputable def poleAngle (n : ℕ) (ρ θ : ℝ) : ℝ :=
  ((n : ℝ) + 1) * θ + 2 * Real.arctan (ρ * Real.sin θ / (1 - ρ * Real.cos θ))

private theorem one_sub_mul_cos_pos {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (θ : ℝ) :
    0 < 1 - ρ * Real.cos θ := by
  nlinarith [Real.cos_le_one θ]

private theorem cos_poleAngle (n : ℕ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (θ : ℝ) :
    Real.cos (poleAngle n ρ θ) * (1 - 2 * ρ * Real.cos θ + ρ ^ 2) =
      Real.cos (((n : ℝ) + 1) * θ) - 2 * ρ * Real.cos ((n : ℝ) * θ) +
        ρ ^ 2 * Real.cos (((n : ℝ) - 1) * θ) := by
  have hc := one_sub_mul_cos_pos h0 h1 θ
  set c := 1 - ρ * Real.cos θ with hcd
  set s := ρ * Real.sin θ with hsd
  set A := Real.arctan (s / c) with hA
  have hcs : 0 < c ^ 2 + s ^ 2 := by positivity
  have h2 : Real.cos A ^ 2 * (c ^ 2 + s ^ 2) = c ^ 2 := by
    rw [hA, Real.cos_sq_arctan]
    field_simp
  have h3 : Real.sin A * c = s * Real.cos A := by
    have h4 : Real.tan A = s / c := Real.tan_arctan _
    have h5 : Real.cos A ≠ 0 := (Real.cos_arctan_pos _).ne'
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff h5 hc.ne'] at h4
    exact h4
  have hsum : 1 - 2 * ρ * Real.cos θ + ρ ^ 2 = c ^ 2 + s ^ 2 := by
    rw [hcd, hsd]
    linear_combination (-ρ ^ 2) * Real.sin_sq_add_cos_sq θ
  have e1 : Real.cos (2 * A) * (c ^ 2 + s ^ 2) = c ^ 2 - s ^ 2 := by
    rw [Real.cos_two_mul]
    linear_combination 2 * h2
  have e2 : Real.sin (2 * A) * (c ^ 2 + s ^ 2) = 2 * c * s := by
    have h6 : c * (Real.sin (2 * A) * (c ^ 2 + s ^ 2)) = c * (2 * c * s) := by
      rw [Real.sin_two_mul]
      linear_combination 2 * Real.cos A * (c ^ 2 + s ^ 2) * h3 + 2 * s * h2
    exact mul_left_cancel₀ hc.ne' h6
  have e3 : (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ := by ring
  have e4 : ((n : ℝ) - 1) * θ = ((n : ℝ) + 1) * θ - 2 * θ := by ring
  rw [poleAngle, ← hsd, ← hcd, ← hA, hsum, e3, e4, Real.cos_add, Real.cos_sub, Real.cos_sub,
    Real.cos_two_mul, Real.sin_two_mul]
  have e5 : c ^ 2 - s ^ 2 = 1 - 2 * ρ * Real.cos θ + ρ ^ 2 * (2 * Real.cos θ ^ 2 - 1) := by
    rw [hcd, hsd]
    linear_combination (-ρ ^ 2) * Real.sin_sq_add_cos_sq θ
  have e6 : 2 * c * s = 2 * ρ * Real.sin θ - ρ ^ 2 * (2 * Real.sin θ * Real.cos θ) := by
    rw [hcd, hsd]
    ring
  rw [Real.cos_two_mul] at e1
  rw [Real.sin_two_mul] at e2
  linear_combination Real.cos (((n : ℝ) + 1) * θ) * (e1 + e5) -
    Real.sin (((n : ℝ) + 1) * θ) * (e2 + e6) -
    Real.cos (((n : ℝ) + 1) * θ) * ρ ^ 2 * Real.cos_two_mul θ -
    Real.sin (((n : ℝ) + 1) * θ) * ρ ^ 2 * Real.sin_two_mul θ

/-! ## The theorem -/

private theorem eval_T_half_add_inv {ρ : ℝ} (h : ρ ≠ 0) (k : ℤ) :
    (Chebyshev.T ℝ k).eval ((ρ + ρ⁻¹) / 2) = (ρ ^ k + ρ ^ (-k)) / 2 := by
  induction k using Chebyshev.induct' with
  | zero => simp
  | one => simp
  | add_two n h1 h2 =>
    rw [Chebyshev.T_add_two, eval_sub, eval_mul, eval_mul, h1, h2, eval_X, eval_ofNat,
      neg_add, neg_add, zpow_add₀ h, zpow_add₀ h, zpow_add₀ h, zpow_add₀ h, zpow_one, zpow_neg_one,
      zpow_ofNat, zpow_neg ρ 2, zpow_ofNat]
    field_simp
    ring
  | neg n h1 => rw [Chebyshev.T_neg, h1, neg_neg, add_comm]

/-- **A simple pole.** For `a > 1` and `n ≥ 0` and `f(x) = 1 / (x - a)` on `[-1, 1]`,
`E_n(f) = (a - √(a² - 1))^n / (a² - 1)`. -/
@[book "prop:chba-pole"]
theorem pole {a : ℝ} (ha : 1 < a) (n : ℕ) :
    polyError n (fun x => 1 / (x - a)) = (a - √(a ^ 2 - 1)) ^ n / (a ^ 2 - 1) := by
  have hr2 : √(a ^ 2 - 1) ^ 2 = a ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 < √(a ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
  set r := √(a ^ 2 - 1)
  set ρ := a - r with hρ
  have hρ0 : 0 < ρ := by nlinarith
  have hρ1 : ρ < 1 := by nlinarith
  have hquad : ρ ^ 2 - 2 * a * ρ + 1 = 0 := by
    rw [hρ]
    linear_combination hr2
  have haρ : a = (ρ + ρ⁻¹) / 2 := by
    field_simp
    linarith
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  have hP : 0 < ρ ^ n := pow_pos hρ0 n
  set d := ρ ^ n / (a ^ 2 - 1) with hd
  have hd0 : 0 < d := div_pos hP ha2
  -- The numerator and its division by `X - a`.
  set N : ℝ[X] := Chebyshev.T ℝ (n + 1) - C (2 * ρ) * Chebyshev.T ℝ n +
    C (ρ ^ 2) * Chebyshev.T ℝ (n - 1) with hN
  have hNdeg : N.natDegree ≤ n + 1 := by
    have h1 (c : ℝ) (k : ℤ) (hk : k.natAbs ≤ n + 1) :
        (C c * Chebyshev.T ℝ k).natDegree ≤ n + 1 :=
      (natDegree_C_mul_le _ _).trans (by rwa [Chebyshev.natDegree_T])
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · rw [Chebyshev.natDegree_T]
      omega
    · exact h1 _ _ (by omega)
    · exact h1 _ _ (by omega)
  have hNa : N.eval a = 2 * ρ * d⁻¹ := by
    have h1 : N.eval a = (ρ ^ ((n : ℤ) + 1) + ρ ^ (-((n : ℤ) + 1))) / 2 -
        2 * ρ * ((ρ ^ (n : ℤ) + ρ ^ (-(n : ℤ))) / 2) +
          ρ ^ 2 * ((ρ ^ ((n : ℤ) - 1) + ρ ^ (-((n : ℤ) - 1))) / 2) := by
      rw [hN, eval_add, eval_sub, eval_mul, eval_mul, eval_C, eval_C]
      rw [haρ]
      rw [eval_T_half_add_inv hρ0.ne', eval_T_half_add_inv hρ0.ne', eval_T_half_add_inv hρ0.ne']
    have h2 : ρ ^ (-((n : ℤ) - 1)) = (ρ ^ n)⁻¹ * ρ := by
      rw [neg_sub, zpow_sub₀ hρ0.ne', zpow_one, zpow_natCast, div_eq_mul_inv, mul_comm]
    have h3 : ρ ^ (-((n : ℤ) + 1)) = (ρ ^ n)⁻¹ * ρ⁻¹ := by
      rw [neg_add, zpow_add₀ hρ0.ne', zpow_neg_one, zpow_neg, zpow_natCast]
    rw [h1, h2, h3, zpow_add₀ hρ0.ne', zpow_sub₀ hρ0.ne', zpow_neg, zpow_one, zpow_natCast, hd,
      inv_div]
    have h4 : a ^ 2 - 1 = (1 - ρ ^ 2) ^ 2 / (4 * ρ ^ 2) := by
      rw [eq_div_iff (by positivity)]
      linear_combination (-(ρ ^ 2 + 2 * a * ρ + 1)) * hquad
    rw [h4]
    field_simp
    ring
  set Q : ℝ[X] := N /ₘ (X - C a) with hQ
  have hQdeg : Q.natDegree ≤ n := by
    rw [hQ, natDegree_divByMonic N (monic_X_sub_C a), natDegree_X_sub_C]
    omega
  have hNQ (x : ℝ) : N.eval x = N.eval a + (x - a) * Q.eval x := by
    have h1 := congrArg (eval x) (modByMonic_add_div N (X - C a))
    rw [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_C] at h1
    exact h1.symm
  -- The error of the polynomial.
  set p : ℝ[X] := C (-(d / (2 * ρ))) * Q with hp
  have hpdeg : p.natDegree ≤ n := (natDegree_C_mul_le _ _).trans hQdeg
  have herr (θ : ℝ) : 1 / (Real.cos θ - a) - p.eval (Real.cos θ) =
      Real.cos (poleAngle n ρ θ) * -d := by
    have h1 := cos_poleAngle n hρ0 hρ1 θ
    have h2 : N.eval (Real.cos θ) = Real.cos (((n : ℝ) + 1) * θ) -
        2 * ρ * Real.cos ((n : ℝ) * θ) + ρ ^ 2 * Real.cos (((n : ℝ) - 1) * θ) := by
      rw [hN, eval_add, eval_sub, eval_mul, eval_mul, eval_C, eval_C, Chebyshev.T_real_cos,
        Chebyshev.T_real_cos, Chebyshev.T_real_cos]
      push_cast
      rfl
    rw [← h2, hNQ, hNa] at h1
    have h3 : Real.cos θ - a ≠ 0 := by linarith [Real.cos_le_one θ]
    have h4 : 1 - 2 * ρ * Real.cos θ + ρ ^ 2 = -(2 * ρ) * (Real.cos θ - a) := by
      linear_combination hquad
    rw [h4] at h1
    rw [hp, eval_mul, eval_C]
    have h5 : d * d⁻¹ = 1 := mul_inv_cancel₀ hd0.ne'
    have h6 : (2 * ρ) * (Real.cos θ - a) * (1 / (Real.cos θ - a) -
        -(d / (2 * ρ)) * Q.eval (Real.cos θ)) =
          (2 * ρ) * (Real.cos θ - a) * (Real.cos (poleAngle n ρ θ) * -d) := by
      have h7 : (2 * ρ) * (Real.cos θ - a) * (1 / (Real.cos θ - a) -
          -(d / (2 * ρ)) * Q.eval (Real.cos θ)) =
            2 * ρ + d * ((Real.cos θ - a) * Q.eval (Real.cos θ)) := by
        field_simp
        ring
      rw [h7]
      linear_combination (-d) * h1 - 2 * ρ * h5
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hρ0.ne') h3) h6
  refine le_antisymm ?_ ?_
  · refine polyError_le hpdeg fun x hx => ?_
    have h1 := herr (Real.arccos x)
    rw [Real.cos_arccos hx.1 hx.2] at h1
    rw [h1, abs_mul, abs_neg, abs_of_pos hd0]
    exact mul_le_of_le_one_left hd0.le (Real.abs_cos_le_one _)
  · have hcont : Continuous (poleAngle n ρ) := by
      unfold poleAngle
      refine (by fun_prop : Continuous fun θ : ℝ => ((n : ℝ) + 1) * θ).add
        (continuous_const.mul (Real.continuous_arctan.comp ?_))
      have h1 : Continuous fun θ : ℝ => ρ * Real.sin θ := by fun_prop
      have h2 : Continuous fun θ : ℝ => 1 - ρ * Real.cos θ := by fun_prop
      exact h1.div h2 fun θ => (one_sub_mul_cos_pos hρ0 hρ1 θ).ne'
    obtain ⟨t, ht, ht'⟩ := exists_ordered_values (m := n + 1) Real.pi_pos.le Real.pi_pos
      hcont.continuousOn (by simp [poleAngle]) (by simp [poleAngle]) (n + 1) le_rfl
    have hb : IsBoundedFun (Icc (-1) 1) fun x : ℝ => 1 / (x - a) := by
      have h0 : ContinuousOn (fun x : ℝ => x - a) (Icc (-1) 1) := by fun_prop
      refine isBoundedFun_Icc (continuousOn_const.div h0 fun x hx => ?_)
      exact (sub_neg.2 (hx.2.trans_lt ha)).ne
    have h1 := le_polyError_of_alternation hb hpdeg (x := fun k => Real.cos (t k)) (D := -d)
      (fun k _ => Real.cos_mem_Icc _)
      (fun k hk => Real.strictAntiOn_cos (ht k (by omega)).1 (ht (k + 1) (by omega)).1
        (ht' k (by omega)))
      (fun k hk => by
        rw [herr, (ht k hk).2, Real.cos_nat_mul_pi])
    rwa [abs_neg, abs_of_pos hd0] at h1

end Math3.N23
