/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Polynomial
import Math3.Core
import Math3.C1.Ch10OneStepMethods
import Math3.C1.Ch11MultistepMethods

/-!
# C1 Chapter 12: Stiff Problems

The statements of Chapter 12 of C1 Numerical Analysis: the test equation of Dahlquist, the
stability function of a Runge-Kutta method and the step on the test equation, the region of
absolute stability for Runge-Kutta and multistep methods, A-stability, the regions of the
implicit Euler and trapezoidal methods, L-stability and A(α)-stability, and collocation methods.

These statements are not stated here: stability for a linear system `prop:stf-linear-system`,
the boundary locus `prop:stf-boundary-locus`, the test on the imaginary axis
`prop:stf-maximum-principle`, the second Dahlquist barrier `thm:stf-second-barrier`, the
stability function and order of a collocation method `thm:stf-collocation-order`, Gauss methods
are A-stable `thm:stf-gauss-a-stable`, and the Radau IIA methods `prop:stf-radau-l-stable`. Of
`thm:stf-stability-function` the step `y_1 = R(z) y_0` is stated, and of
`thm:stf-explicit-not-a-stable` the part on Runge-Kutta methods is stated.
-/

namespace Math3.C1

open Finset Filter Topology Matrix

/-! ### The test equation and the stability function -/

/-- The test equation of Dahlquist (`def:stf-test-equation`): `y' = λ y` and `y(0) = 1`, with
`λ ∈ ℂ`. -/
@[book "def:stf-test-equation"]
def StfTestEquation (lam : ℂ) (y : ℝ → ℂ) : Prop :=
  y 0 = 1 ∧ ∀ t : ℝ, HasDerivAt y (lam * y t) t

/-- The solution of the test equation is `y(t) = e^{λ t}`. -/
theorem stf_test_solution (lam : ℂ) :
    StfTestEquation lam fun t : ℝ => Complex.exp (lam * t) := by
  refine ⟨by simp, fun t => ?_⟩
  have h1 : HasDerivAt (fun x : ℂ => lam * x) (lam * 1) (t : ℂ) :=
    HasDerivAt.const_mul lam (hasDerivAt_id' (t : ℂ))
  have h2 := HasDerivAt.cexp (HasDerivAt.comp_ofReal h1)
  exact HasDerivAt.congr_deriv h2 (by ring)

/-- The stability function (`def:stf-stability-function`) of the Runge-Kutta method with the
tableau `A`, `b`: `R(z) = 1 + z bᵀ (I - z A)⁻¹ 𝟙`. -/
@[book "def:stf-stability-function"]
noncomputable def stfR {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (z : ℂ) : ℂ :=
  1 + z * ((fun i => (b i : ℂ)) ⬝ᵥ
    ((1 - z • A.map fun x : ℝ => (x : ℂ))⁻¹ *ᵥ fun _ => (1 : ℂ)))

/-- The stability function of a Runge-Kutta method (`thm:stf-stability-function`): one step on
the test equation `y' = λ y` from `y_0`, with the slopes `k_i = λ (y_0 + h ∑_j a_{ij} k_j)`, gives
`y_1 = y_0 + h ∑_i b_i k_i = R(z) y_0` with `z = h λ`, when `I - z A` is invertible.

Partial: The quotient of determinants `R(z) = det (I - z A + z 𝟙 bᵀ) / det (I - z A)` is left out,
and so are the consequences: the degrees of the numerator and the denominator, the polynomial
`R` of an explicit method, and `R(z) = e^z + O(z^{p+1})` for a method of order `p`. -/
@[book "thm:stf-stability-function"]
theorem stf_stability_function {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ)
    (lam : ℂ) (h : ℝ) (y₀ : ℂ) (k : Fin s → ℂ)
    (hk : ∀ i, k i = lam * (y₀ + h * ∑ j, (A i j : ℂ) * k j))
    (hdet : IsUnit (1 - ((h : ℂ) * lam) • A.map fun x : ℝ => (x : ℂ)).det) :
    y₀ + h * ∑ i, (b i : ℂ) * k i = stfR A b (h * lam) * y₀ := by
  unfold stfR
  set M : Matrix (Fin s) (Fin s) ℂ := 1 - ((h : ℂ) * lam) • A.map fun x : ℝ => (x : ℂ) with hM
  have hMk : M *ᵥ (fun i => (h : ℂ) * k i) = ((h : ℂ) * lam * y₀) • fun _ => (1 : ℂ) := by
    funext i
    rw [hM, sub_mulVec, one_mulVec, smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.map_apply,
      mul_one]
    have e : ∑ j, (A i j : ℂ) * ((h : ℂ) * k j) = (h : ℂ) * ∑ j, (A i j : ℂ) * k j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [e, hk i]
    ring
  have hv : (fun i => (h : ℂ) * k i) = M⁻¹ *ᵥ (((h : ℂ) * lam * y₀) • fun _ => (1 : ℂ)) := by
    rw [← hMk, mulVec_mulVec, nonsing_inv_mul M hdet, one_mulVec]
  have e2 : (h : ℂ) * ∑ i, (b i : ℂ) * k i = (fun i => (b i : ℂ)) ⬝ᵥ fun i => (h : ℂ) * k i := by
    rw [dotProduct, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e2, hv, mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

/-! ### Regions of absolute stability -/

/-- The region of absolute stability (`def:stf-region`) of a Runge-Kutta method: the `z` with
`I - z A` invertible and `|R(z)| ≤ 1`. For a multistep method the region is `lmmRegion`. -/
@[book "def:stf-region"]
def stfRegion {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) : Set ℂ :=
  {z | IsUnit (1 - z • A.map fun x : ℝ => (x : ℂ)).det ∧ ‖stfR A b z‖ ≤ 1}

/-- The region of absolute stability of a linear multistep method: the `z` with
`α_k - z β_k ≠ 0` for which `ρ(ζ) - z σ(ζ)` satisfies the root condition. -/
def lmmRegion {k : ℕ} (M : LmmMethod k) : Set ℂ :=
  {z | (M.α k : ℂ) - z * M.β k ≠ 0 ∧
    LmmRootCondition (∑ j ∈ range (k + 1),
      Polynomial.C ((M.α j : ℂ) - z * M.β j) * Polynomial.X ^ j)}

/-- An A-stable method (`def:stf-a-stable`): its region contains the closed left half plane. -/
@[book "def:stf-a-stable"]
def StfAStable (S : Set ℂ) : Prop :=
  {z : ℂ | z.re ≤ 0} ⊆ S

/-- The stability function `R(z) = (1 + (1 - θ) z) / (1 - θ z)` of the `θ`-method. -/
noncomputable def stfThetaR (θ : ℝ) (z : ℂ) : ℂ :=
  (1 + (1 - (θ : ℂ)) * z) / (1 - θ * z)

/-- The region of absolute stability of the `θ`-method. -/
def stfThetaRegion (θ : ℝ) : Set ℂ :=
  {z | 1 - (θ : ℂ) * z ≠ 0 ∧ ‖stfThetaR θ z‖ ≤ 1}

/-- One step of the `θ`-method on `y' = λ y` gives `y_1 = R(z) y_0` with `z = h λ`. -/
theorem stf_theta_step {θ h t : ℝ} {lam y₀ y₁ : ℂ}
    (hs : OsmThetaStep θ (fun _ y => lam * y) t h y₀ y₁) (hd : 1 - (θ : ℂ) * (h * lam) ≠ 0) :
    y₁ = stfThetaR θ (h * lam) * y₀ := by
  unfold OsmThetaStep at hs
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at hs
  rw [stfThetaR, div_mul_eq_mul_div, eq_div_iff hd]
  linear_combination hs

/-- Two A-stable methods (`prop:stf-trapezoid-a-stable`): the region of the trapezoidal method
(`θ = 1/2`) is exactly the closed left half plane, the region of the implicit Euler method
(`θ = 1`) is the outside of the disc `|z - 1| < 1`, and both methods are A-stable. -/
@[book "prop:stf-trapezoid-a-stable"]
theorem stf_trapezoid_a_stable :
    stfThetaRegion (1 / 2) = {z | z.re ≤ 0} ∧ stfThetaRegion 1 = {z | 1 ≤ ‖z - 1‖} ∧
    StfAStable (stfThetaRegion (1 / 2)) ∧ StfAStable (stfThetaRegion 1) := by
  have key : ∀ (θ : ℝ) (z : ℂ), 1 - (θ : ℂ) * z ≠ 0 → (‖stfThetaR θ z‖ ≤ 1 ↔
      Complex.normSq (1 + (1 - (θ : ℂ)) * z) ≤ Complex.normSq (1 - (θ : ℂ) * z)) := by
    intro θ z hz
    rw [stfThetaR, norm_div, div_le_one (norm_pos_iff.mpr hz), Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).symm
  have htrap : stfThetaRegion (1 / 2) = {z | z.re ≤ 0} := by
    unfold stfThetaRegion
    ext z
    constructor
    · rintro ⟨hz, h⟩
      have h2 := (key _ z hz).mp h
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im] at h2
      change z.re ≤ 0
      nlinarith
    · intro hre
      change z.re ≤ 0 at hre
      have hz : 1 - (((1 / 2 : ℝ)) : ℂ) * z ≠ 0 := by
        intro h0
        have h3 := congrArg Complex.re h0
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_re] at h3
        linarith
      refine ⟨hz, (key _ z hz).mpr ?_⟩
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im]
      nlinarith
  have hie : stfThetaRegion 1 = {z | 1 ≤ ‖z - 1‖} := by
    unfold stfThetaRegion
    ext z
    constructor
    · rintro ⟨hz, h⟩
      have h2 := (key _ z hz).mp h
      simp only [Complex.ofReal_one, sub_self, zero_mul, add_zero, one_mul,
        Complex.normSq_one] at h2
      rw [Complex.normSq_eq_norm_sq, norm_sub_rev] at h2
      change 1 ≤ ‖z - 1‖
      nlinarith [norm_nonneg (z - 1)]
    · intro h1
      change 1 ≤ ‖z - 1‖ at h1
      have hz : 1 - ((1 : ℝ) : ℂ) * z ≠ 0 := by
        intro h0
        rw [Complex.ofReal_one, one_mul, sub_eq_zero] at h0
        rw [← h0, sub_self, norm_zero] at h1
        linarith
      refine ⟨hz, (key _ z hz).mpr ?_⟩
      simp only [Complex.ofReal_one, sub_self, zero_mul, add_zero, one_mul, Complex.normSq_one]
      rw [Complex.normSq_eq_norm_sq, norm_sub_rev]
      nlinarith [norm_nonneg (z - 1)]
  refine ⟨htrap, hie, ?_, ?_⟩
  · unfold StfAStable
    exact htrap.symm.subset
  · unfold StfAStable
    rw [hie]
    intro z hz
    change z.re ≤ 0 at hz
    change 1 ≤ ‖z - 1‖
    have h3 := Complex.abs_re_le_norm (z - 1)
    rw [Complex.sub_re, Complex.one_re] at h3
    linarith [le_abs_self (1 - z.re), abs_sub_comm z.re 1]

/-! ### Explicit methods are not A-stable -/

/-- A strictly lower triangular matrix `B` has `(B ^ m) i j = 0` for `i < j + m`. -/
theorem stf_pow_strict_lower {s : ℕ} {B : Matrix (Fin s) (Fin s) ℂ}
    (hB : ∀ i j, i ≤ j → B i j = 0) (m : ℕ) :
    ∀ i j : Fin s, (i : ℕ) < j + m → (B ^ m) i j = 0 := by
  induction m with
  | zero =>
    intro i j h
    rw [pow_zero]
    exact Matrix.one_apply_ne fun hij => by rw [hij] at h; omega
  | succ m ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply]
    refine sum_eq_zero fun l _ => ?_
    by_cases hl : (j : ℕ) < l
    · rw [ih i l (by omega), zero_mul]
    · rw [hB l j (Fin.le_iff_val_le_val.mpr (by omega)), mul_zero]

/-- The stability function of an explicit Runge-Kutta method is the polynomial
`1 + ∑_{m < s} (bᵀ Aᵐ 𝟙) z ^ (m + 1)`. -/
theorem stfR_explicit {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ} (hA : OsmRkExplicit A)
    (b : Fin s → ℝ) (z : ℂ) :
    stfR A b z = (1 + ∑ m ∈ range s, Polynomial.C ((fun i => (b i : ℂ)) ⬝ᵥ
      (((A.map fun x : ℝ => (x : ℂ)) ^ m) *ᵥ fun _ => (1 : ℂ))) *
        Polynomial.X ^ (m + 1)).eval z := by
  set B : Matrix (Fin s) (Fin s) ℂ := A.map fun x : ℝ => (x : ℂ) with hBdef
  have hB : ∀ i j, i ≤ j → B i j = 0 := fun i j h => by
    rw [hBdef, Matrix.map_apply, hA i j h, Complex.ofReal_zero]
  have hBs : B ^ s = 0 := by
    ext i j
    rw [Matrix.zero_apply]
    exact stf_pow_strict_lower hB s i j (by have := i.isLt; omega)
  have hinv : (1 - z • B)⁻¹ = ∑ m ∈ range s, (z • B) ^ m :=
    Matrix.inv_eq_right_inv (by rw [mul_neg_geom_sum, smul_pow, hBs, smul_zero, sub_zero])
  rw [stfR, ← hBdef, hinv, sum_mulVec, dotProduct_sum, mul_sum]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [smul_pow, smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- Explicit methods are not A-stable: the region of absolute stability of a consistent explicit
Runge-Kutta method (`∑ b_i = 1`) is bounded, so the method is not A-stable.

In Lean: the statement for Runge-Kutta methods.

Partial: The same statement for a consistent zero-stable explicit linear multistep method is left
out. -/
@[book "thm:stf-explicit-not-a-stable"]
theorem stf_explicit_not_a_stable {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ} {b : Fin s → ℝ}
    (hA : OsmRkExplicit A) (hb : ∑ i, b i = 1) :
    Bornology.IsBounded (stfRegion A b) ∧ ¬ StfAStable (stfRegion A b) := by
  set P : Polynomial ℂ := 1 + ∑ m ∈ range s, Polynomial.C ((fun i => (b i : ℂ)) ⬝ᵥ
    (((A.map fun x : ℝ => (x : ℂ)) ^ m) *ᵥ fun _ => (1 : ℂ))) * Polynomial.X ^ (m + 1) with hP
  have hR : ∀ z, stfR A b z = P.eval z := stfR_explicit hA b
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at hb
    · exact h
  have h0 : (1 : Polynomial ℂ).coeff 1 = 0 := by rw [Polynomial.coeff_one, ite_eq_right one_ne_zero]
  have hc1 : P.coeff 1 = 1 := by
    rw [hP, Polynomial.coeff_add, h0, zero_add, Polynomial.finsetSum_coeff, sum_eq_single 0]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, pow_zero, Matrix.one_mulVec]
      simp only [dotProduct, mul_one]
      exact_mod_cast hb
    · intro m _ hm
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (show ¬(1 = m + 1) by omega)]
    · intro h
      exact absurd (mem_range.mpr hs) h
  have h1 : 1 ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hc1]; exact one_ne_zero)
  have hdeg : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp h1
  have ht := (P.tendsto_norm_atTop hdeg tendsto_norm_cocompact_atTop).eventually_gt_atTop 1
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp ht
  have hbdd : Bornology.IsBounded (stfRegion A b) := by
    refine hK.isBounded.subset fun z hz => ?_
    by_contra hzK
    have h1 : 1 < ‖P.eval z‖ := hKs hzK
    have h2 := hz.2
    rw [hR z] at h2
    linarith
  refine ⟨hbdd, fun hAs => ?_⟩
  obtain ⟨r, hr⟩ := (hbdd.subset hAs).subset_closedBall 0
  have hz : (((-(|r| + 1) : ℝ)) : ℂ) ∈ {z : ℂ | z.re ≤ 0} := by
    change (((-(|r| + 1) : ℝ)) : ℂ).re ≤ 0
    rw [Complex.ofReal_re]
    linarith [abs_nonneg r]
  have h3 := hr hz
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (show -(|r| + 1) < 0 by linarith [abs_nonneg r])] at h3
  linarith [le_abs_self r]

/-- An L-stable Runge-Kutta method (`def:stf-l-stable`): it is A-stable and `R(z) → 0` as
`z → ∞`. -/
@[book "def:stf-l-stable"]
def StfLStable {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) : Prop :=
  StfAStable (stfRegion A b) ∧ Tendsto (stfR A b) (Bornology.cobounded ℂ) (𝓝 0)

/-- An A(α)-stable method (`def:stf-a-alpha`), for `0 < α ≤ π/2`: its region contains the
sector `{z ≠ 0 : |arg(-z)| ≤ α}`. -/
@[book "def:stf-a-alpha"]
def StfAAlphaStable (α : ℝ) (S : Set ℂ) : Prop :=
  {z : ℂ | z ≠ 0 ∧ |Complex.arg (-z)| ≤ α} ⊆ S

/-! ### Collocation -/

/-- The collocation method (`def:stf-collocation`) with the distinct nodes `c_1, ..., c_s` in
`[0, 1]`: there is a polynomial `u` of degree at most `s` with `u(t₀) = y₀` and
`u'(t₀ + c_i h) = f(t₀ + c_i h, u(t₀ + c_i h))`, and `y₁ = u(t₀ + h)`. -/
@[book "def:stf-collocation"]
def StfCollocation {s : ℕ} (c : Fin s → ℝ) (f : ℝ → ℝ → ℝ) (t₀ h y₀ y₁ : ℝ) : Prop :=
  Function.Injective c ∧ (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∃ u : Polynomial ℝ, u.natDegree ≤ s ∧ u.eval t₀ = y₀ ∧
      (∀ i, u.derivative.eval (t₀ + c i * h) = f (t₀ + c i * h) (u.eval (t₀ + c i * h))) ∧
      y₁ = u.eval (t₀ + h)

end Math3.C1
