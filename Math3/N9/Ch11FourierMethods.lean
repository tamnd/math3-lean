/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Lagrange
import Math3.Core

/-!
# N9 Chapter 11: Fundamental solutions and Fourier methods

The statements of Chapter 11 of N9 Partial Differential Equations. The space `ℝⁿ` is
`EuclideanSpace ℝ (Fin n)`, and `∇ω(k)` is `gradient ω k`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N9

open Set Filter Polynomial Laplacian
open scoped Topology

/-! ### The weights of the Malgrange-Ehrenpreis formula -/

/-- The weight `a_j = ∏_{l ≠ j} 1 / (λ_j - λ_l)` of the numbers `λ_0, ..., λ_m`. -/
noncomputable def pfsWeight {m : ℕ} (lam : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : ℝ :=
  ∏ l ∈ Finset.univ.erase j, (lam j - lam l)⁻¹

/-- The sum `∑_j a_j λ_j^q` for `q ≤ m` is the coefficient of `X^m` in `X^q`. -/
theorem pfsWeight_sum {m : ℕ} {lam : Fin (m + 1) → ℝ} (hl : Function.Injective lam) {q : ℕ}
    (hq : q ≤ m) : ∑ j, pfsWeight lam j * lam j ^ q = if m = q then 1 else 0 := by
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := lam) hl.injOn
    (P := (X : ℝ[X]) ^ q) (by
      rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_of_le hq)
  rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, coeff_X_pow] at h
  refine (Finset.sum_congr rfl fun j _ => ?_).trans h.symm
  rw [eval_pow, eval_X, pfsWeight, Finset.prod_inv_distrib, div_eq_mul_inv, mul_comm]

/-- The weights: for different real numbers `λ_0, ..., λ_m`, `∑_j a_j λ_j^q = 0` for
`q = 0, ..., m - 1`, and `∑_j a_j λ_j^m = 1`. -/
@[book "lem:pfs-weights"]
theorem pfs_weights {m : ℕ} {lam : Fin (m + 1) → ℝ} (hl : Function.Injective lam) :
    (∀ q < m, ∑ j, pfsWeight lam j * lam j ^ q = 0) ∧ ∑ j, pfsWeight lam j * lam j ^ m = 1 :=
  ⟨fun q hq => by rw [pfsWeight_sum hl hq.le, ite_eq_right hq.ne'],
    by rw [pfsWeight_sum hl le_rfl, ite_eq_left rfl]⟩

/-! ### The Helmholtz equation -/

/-- The Helmholtz equation `-Δu - k²u = f` with the wave number `k` on the set `U ⊆ ℝ³`, for a
complex function `u`. Sommerfeld's radiation condition is `PfsSommerfeld`.

In Lean: the conditions `k > 0`, that `U` is open and that `u` is of class `C²` are hypotheses of
the results that use the definition. -/
@[book "def:pfs-helmholtz"]
def PfsHelmholtz (k : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (f u : EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  ∀ x ∈ U, -Δ u x - (k : ℂ) ^ 2 * u x = f x

/-- Sommerfeld's radiation condition: `r (∂u/∂r(x) - ik u(x)) → 0` as `r = |x| → ∞`, uniformly
in the direction `x / r`. The radial derivative is the derivative of `u` at `x` in the direction
`x / |x|`, and the uniform limit is the limit along the filter `cocompact` of the cocompact
sets. -/
def PfsSommerfeld (k : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  Tendsto (fun x => (‖x‖ : ℂ) * (fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * k * u x))
    (cocompact _) (𝓝 0)

/-! ### Dispersion -/

/-- The dispersion relation `P(ik, -iω) = 0` of the operator `P(∂_x, ∂_t)` with constant
coefficients on `ℝⁿ × ℝ`, between the wave vector `k` and the frequency `ω`. The polynomial `P`
has the variables `some i` for `∂_{x_i}` and `none` for `∂_t`. The phase speed and the group
velocity of a solution `ω(k)` are `pfsPhaseSpeed` and `pfsGroupVelocity`. -/
@[book "def:pfs-dispersion"]
def PfsDispersion {n : ℕ} (P : MvPolynomial (Option (Fin n)) ℂ) (k : EuclideanSpace ℝ (Fin n))
    (ω : ℝ) : Prop :=
  MvPolynomial.eval (fun o => o.elim (-Complex.I * ω) fun i => Complex.I * k i) P = 0

/-- The phase speed `ω(k) / |k|`. -/
noncomputable def pfsPhaseSpeed {n : ℕ} (ω : EuclideanSpace ℝ (Fin n) → ℝ)
    (k : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ω k / ‖k‖

/-- The group velocity `∇ω(k)`. -/
noncomputable def pfsGroupVelocity {n : ℕ} (ω : EuclideanSpace ℝ (Fin n) → ℝ)
    (k : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient ω k

/-- The dispersion relation `ω(k) = √(|k|² + μ²)` of the Klein-Gordon equation
`u_tt = Δu - μ²u`. -/
noncomputable def pfsKleinGordonOmega {n : ℕ} (μ : ℝ) (k : EuclideanSpace ℝ (Fin n)) : ℝ :=
  √(‖k‖ ^ 2 + μ ^ 2)

/-- The Klein-Gordon equation: for `k ≠ 0` the phase speed `ω(k) / |k|` is larger than `1`, the
gradient of `ω` at `k` is `k / ω(k)`, its length is less than `1`, and the product of the two
speeds is `1`.

In Lean: part 1 only; the solution formula of part 2 and the energy of part 3 are not
stated. -/
@[book "prop:pfs-klein-gordon"]
theorem pfs_klein_gordon {n : ℕ} {μ : ℝ} (hμ : 0 < μ) {k : EuclideanSpace ℝ (Fin n)}
    (hk : k ≠ 0) :
    1 < pfsPhaseSpeed (pfsKleinGordonOmega μ) k ∧
      HasGradientAt (pfsKleinGordonOmega μ) ((pfsKleinGordonOmega μ k)⁻¹ • k) k ∧
      ‖(pfsKleinGordonOmega μ k)⁻¹ • k‖ < 1 ∧
      pfsPhaseSpeed (pfsKleinGordonOmega μ) k * ‖(pfsKleinGordonOmega μ k)⁻¹ • k‖ = 1 := by
  have hk' : 0 < ‖k‖ := norm_pos_iff.2 hk
  have hpos : 0 < ‖k‖ ^ 2 + μ ^ 2 := by positivity
  have hω : ‖k‖ < pfsKleinGordonOmega μ k := by
    rw [pfsKleinGordonOmega, Real.lt_sqrt (norm_nonneg k)]
    nlinarith
  have hω0 : 0 < pfsKleinGordonOmega μ k := hk'.trans hω
  have hn : ‖(pfsKleinGordonOmega μ k)⁻¹ • k‖ = ‖k‖ / pfsKleinGordonOmega μ k := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hω0.le, inv_mul_eq_div]
  refine ⟨(one_lt_div hk').2 hω, ?_, by rw [hn]; exact (div_lt_one hω0).2 hω, ?_⟩
  · rw [hasGradientAt_iff_hasFDerivAt]
    have h := ((hasFDerivAt_id k).norm_sq.add_const (μ ^ 2)).sqrt hpos.ne'
    refine h.congr_fderiv ?_
    ext v
    simp only [id, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, pfsKleinGordonOmega]
    field_simp
  · rw [hn, pfsPhaseSpeed]
    field_simp

end Math3.N9
