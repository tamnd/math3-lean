/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Math3.Core

/-!
# N2 Chapter 11: change of variables

This module states and proves the results of Chapter 11 of the volume N2.

* The linear change of variables, with the factor `|det A|`.
* Diffeomorphisms `CovDiffeo` and the Jacobian determinant `covJacDet`.
* The change of variables theorem, and its form with a bad edge of measure zero.
* Integrals in polar coordinates and the Gaussian integral.
* The volume `covOmega n` of the unit ball of `ℝ^n` and its recursion, and the Gaussian integral
  in `ℝ^n`.

The space `ℝ^n` is `Fin n → ℝ` with the Lebesgue measure `volume`, and the integral is the
integral of Lebesgue, as in Chapter 10. For the unit ball we use `EuclideanSpace ℝ (Fin n)`,
because its norm is the Euclidean norm.

Not stated here: the images of sets of content zero (`lem:cov-lipschitz-content-zero`), small cubes
and near parallelograms (`lem:cov-near-parallelogram`), and integrals in spherical coordinates
(`thm:spherical-integral`).

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open MeasureTheory Set Filter Topology Real

variable {n : ℕ}

/-! ### The linear change of variables -/

/-- Linear change of variables: let `A` be an invertible `n × n` matrix and let `D ⊆ ℝ^n` be Jordan
measurable. Then `A(D)` is Jordan measurable, and `v(A(D)) = |det A| v(D)`. If `f` is bounded and
continuous on `A(D)`, then `∫_{A(D)} f = |det A| ∫_D f ∘ A`.

In Lean: the volume is the Lebesgue measure and `D` is a measurable set. The formula for the
volume holds for each matrix `A`. The formula for the integral holds for each function `f`.

Partial: The claim that `A(D)` is Jordan measurable is left out. -/
@[book "thm:linear-change-volume"]
theorem linear_change_volume (A : Matrix (Fin n) (Fin n) ℝ) (D : Set (Fin n → ℝ)) :
    volume (Matrix.toLin' A '' D) = ENNReal.ofReal |A.det| * volume D ∧
    (A.det ≠ 0 → MeasurableSet D → ∀ f : (Fin n → ℝ) → ℝ,
      ∫ x in Matrix.toLin' A '' D, f x = |A.det| * ∫ u in D, f (Matrix.toLin' A u)) := by
  refine ⟨by rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin'], fun hA hD f => ?_⟩
  have hdet : LinearMap.det (Matrix.toLin' A) ≠ 0 := by rwa [LinearMap.det_toLin']
  have hinj : Function.Injective (Matrix.toLin' A) :=
    (LinearMap.equivOfDetNeZero _ hdet).injective
  set L := LinearMap.toContinuousLinearMap (Matrix.toLin' A) with hL
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hD
    (fun x _ => L.hasFDerivAt.hasFDerivWithinAt) hinj.injOn f
  have hLd : L.det = A.det := by
    rw [ContinuousLinearMap.det, hL, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin']
  simp only [hLd, smul_eq_mul] at h
  rw [integral_const_mul] at h
  exact h

/-! ### Diffeomorphisms and the theorem -/

/-- Diffeomorphism: let `U` and `V` be open sets in `ℝ^n`. A diffeomorphism from `U` onto `V` is a
bijection `Φ : U → V` such that `Φ` is of class `C^1` on `U` and the inverse map `Φ^{-1}` is of
class `C^1` on `V`. -/
@[book "def:diffeomorphism"]
def CovDiffeo (U V : Set (Fin n → ℝ)) (Φ : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  IsOpen U ∧ IsOpen V ∧ BijOn Φ U V ∧ ContDiffOn ℝ 1 Φ U ∧
    ∃ Ψ : (Fin n → ℝ) → Fin n → ℝ, InvOn Ψ Φ U V ∧ ContDiffOn ℝ 1 Ψ V

/-- Jacobian determinant: let `Φ : U → ℝ^n` be differentiable at `u`. The Jacobian determinant of
`Φ` at `u` is `det J_Φ(u)`, the determinant of its Jacobian matrix.

In Lean: the determinant of the derivative `fderiv ℝ Φ u`; `covJacDet_eq_det_matrix` is the
determinant of its matrix. -/
@[book "def:jacobian-determinant"]
noncomputable def covJacDet (Φ : (Fin n → ℝ) → Fin n → ℝ) (u : Fin n → ℝ) : ℝ :=
  (fderiv ℝ Φ u).det

/-- The Jacobian determinant is the determinant of the Jacobian matrix. -/
theorem covJacDet_eq_det_matrix (Φ : (Fin n → ℝ) → Fin n → ℝ) (u : Fin n → ℝ) :
    covJacDet Φ u =
      (LinearMap.toMatrix' (fderiv ℝ Φ u : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)).det :=
  (LinearMap.det_toMatrix' _).symm

/-- A map of class `C^1` on an open set has its derivative at each point of the set. -/
theorem cov_hasFDerivWithinAt {U s : Set (Fin n → ℝ)} {Φ : (Fin n → ℝ) → Fin n → ℝ}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ 1 Φ U) (hsU : s ⊆ U) :
    ∀ x ∈ s, HasFDerivWithinAt Φ (fderiv ℝ Φ x) s x := fun x hx =>
  ((hΦ.differentiableOn one_ne_zero x (hsU hx)).differentiableAt
    (hU.mem_nhds (hsU hx))).hasFDerivAt.hasFDerivWithinAt

/-- Change of variables: let `U` and `V` be open sets in `ℝ^n`, let `Φ : U → V` be a
diffeomorphism, and let `D ⊆ U` be compact and Jordan measurable. Then `Φ(D)` is compact and
Jordan measurable, and for each function `f` that is continuous on `Φ(D)`,
`∫_{Φ(D)} f = ∫_D (f ∘ Φ) |det J_Φ|`.

In Lean: `Φ(D)` is compact, and the formula holds for each function `f`. The proof uses
`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul` of Mathlib.

Partial: The claim that `Φ(D)` is Jordan measurable is left out. -/
@[book "thm:change-of-variables"]
theorem change_of_variables {U V D : Set (Fin n → ℝ)} {Φ : (Fin n → ℝ) → Fin n → ℝ}
    (hΦ : CovDiffeo U V Φ) (hD : IsCompact D) (hDU : D ⊆ U) (f : (Fin n → ℝ) → ℝ) :
    IsCompact (Φ '' D) ∧ ∫ x in Φ '' D, f x = ∫ u in D, |covJacDet Φ u| * f (Φ u) := by
  obtain ⟨hU, -, hbij, hC, -⟩ := hΦ
  exact ⟨hD.image_of_continuousOn (hC.continuousOn.mono hDU),
    integral_image_eq_integral_abs_det_fderiv_smul volume hD.isClosed.measurableSet
      (cov_hasFDerivWithinAt hU hC hDU) (hbij.injOn.mono hDU) f⟩

/-- Change of variables with a bad edge: let `U ⊆ ℝ^n` be open, let `Φ : U → ℝ^n` be of class
`C^1`, and let `D ⊆ U` be compact and Jordan measurable. Suppose that `Φ` is one to one on the
interior of `D` and that `det J_Φ ≠ 0` there. Then `Φ(D)` is Jordan measurable, and the formula of
`thm:change-of-variables` holds for each `f` that is continuous on `Φ(D)`.

In Lean: Jordan measurable is replaced by its consequence that the boundary of `D` has measure
zero. The formula holds for each function `f`, and the condition `det J_Φ ≠ 0` is not needed.

Partial: The claim that `Φ(D)` is Jordan measurable is left out. -/
@[book "cor:cov-boundary"]
theorem cov_boundary {U D : Set (Fin n → ℝ)} {Φ : (Fin n → ℝ) → Fin n → ℝ} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ 1 Φ U) (hDU : D ⊆ U) (hfr : volume (frontier D) = 0)
    (hinj : InjOn Φ (interior D)) (f : (Fin n → ℝ) → ℝ) :
    ∫ x in Φ '' D, f x = ∫ u in D, |covJacDet Φ u| * f (Φ u) := by
  have hId : interior D ⊆ D := interior_subset
  have hB : volume (D \ interior D) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left subset_closure) hfr
  have hB' : volume (Φ '' (D \ interior D)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
      ((hΦ.differentiableOn one_ne_zero).mono (sdiff_subset.trans hDU)) hB
  have e : interior D ∪ (D \ interior D) = D := union_sdiff_cancel hId
  have h1 := union_ae_eq_left_of_ae_eq_empty (s := Φ '' interior D) (ae_eq_empty.2 hB')
  rw [← image_union, e] at h1
  have h2 := union_ae_eq_left_of_ae_eq_empty (s := interior D) (ae_eq_empty.2 hB)
  rw [e] at h2
  rw [setIntegral_congr_set h1, setIntegral_congr_set h2]
  exact integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_interior.measurableSet
    (cov_hasFDerivWithinAt hU hΦ (hId.trans hDU)) hinj f

/-! ### Polar coordinates and the Gaussian integral -/

/-- Integrals in polar coordinates: let `α < β ≤ α + 2π`, let `g, h : [α, β] → ℝ` be continuous with
`0 ≤ g ≤ h`, and let `E = {(r cos θ, r sin θ) : α ≤ θ ≤ β, g(θ) ≤ r ≤ h(θ)}`. Then for each
function `f` that is continuous on `E`,
`∬_E f dA = ∫_α^β (∫_{g(θ)}^{h(θ)} f(r cos θ, r sin θ) r dr) dθ`.

In Lean: only the formula over the whole plane, which is the image of `r > 0`, `-π < θ < π` up to
a set of measure zero. This is `integral_comp_polarCoord_symm` of Mathlib. A region `E` between two
polar graphs `r = g(θ)` and `r = h(θ)` is not covered. -/
theorem polar_integral (f : ℝ × ℝ → ℝ) :
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 * f (p.1 * cos p.2, p.1 * sin p.2) = ∫ x, f x := by
  rw [← integral_comp_polarCoord_symm f]
  rfl

/-- The Gaussian integral by polar coordinates: `∫_{-∞}^{∞} e^{-x^2} dx = √π`.

In Lean: this is `integral_gaussian` of Mathlib, whose proof uses polar coordinates. -/
@[book "prop:gaussian-integral-polar"]
theorem gaussian_integral_polar : ∫ x : ℝ, exp (-x ^ 2) = √π := by
  simpa using integral_gaussian 1

/-! ### The volume of the ball -/

/-- The volume `ω_n` of the unit ball of `ℝ^n`. -/
noncomputable def covOmega (n : ℕ) : ℝ :=
  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- The volume of the unit ball by the Gamma function, from `EuclideanSpace.volume_ball`. -/
theorem covOmega_eq {n : ℕ} (hn : 0 < n) : covOmega n = √π ^ n / Gamma (n / 2 + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [covOmega, Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal]
  exact div_nonneg (by positivity) (Gamma_pos_of_pos (by positivity)).le

/-- The volume of the ball: the volumes `ω_n` satisfy `ω_1 = 2`, `ω_2 = π`, and
`ω_n = (2π / n) ω_{n-2}` for `n ≥ 3`. Hence, for `k ≥ 1`, `ω_{2k} = π^k / k!` and
`ω_{2k+1} = 2^{k+1} π^k / (1 · 3 · 5 ⋯ (2k+1))`.

In Lean: the first two values and the recursion, written for `n + 2` with `n ≥ 1`.

Partial: The formulas for `ω_{2k}` and `ω_{2k+1}` that follow from the recursion are left out. -/
@[book "thm:volume-ball"]
theorem volume_ball_rec :
    covOmega 1 = 2 ∧ covOmega 2 = π ∧
      ∀ n : ℕ, 1 ≤ n → covOmega (n + 2) = 2 * π / (n + 2) * covOmega n := by
  have hs : 0 < √π := sqrt_pos.2 pi_pos
  refine ⟨?_, ?_, fun n hn => ?_⟩
  · rw [covOmega_eq one_pos, Nat.cast_one, Gamma_add_one (by norm_num), Gamma_one_half_eq, pow_one,
      div_eq_iff (by positivity)]
    ring
  · rw [covOmega_eq two_pos, show ((2 : ℕ) : ℝ) / 2 + 1 = 2 by norm_num, Gamma_two,
      sq_sqrt pi_pos.le, div_one]
  · have hg : 0 < Gamma (n / 2 + 1) := Gamma_pos_of_pos (by positivity)
    rw [covOmega_eq (by omega), covOmega_eq hn, Nat.cast_add, Nat.cast_two,
      show ((n : ℝ) + 2) / 2 + 1 = (n / 2 + 1) + 1 by ring, Gamma_add_one (by positivity),
      pow_add, sq_sqrt pi_pos.le, div_mul_div_comm,
      div_eq_div_iff (mul_pos (by positivity) hg).ne' (mul_pos (by positivity) hg).ne']
    ring

/-- The Gaussian integral in `ℝ^n`: let `A` be a symmetric positive definite `n × n` matrix. Then
`∫_{ℝ^n} e^{-x · Ax} dx = π^{n/2} / √(det A)`.

In Lean: the case `A = b I` with `b > 0`, where `x · Ax = b ‖x‖^2` and
`π^{n/2} / √(det A) = (π / b)^{n/2}`.

Partial: The integral for a symmetric positive definite matrix `A` that is not a multiple of `I` is
left out. -/
theorem gaussian_integral_rn {b : ℝ} (hb : 0 < b) :
    ∫ x : EuclideanSpace ℝ (Fin n), exp (-b * ‖x‖ ^ 2) = (π / b) ^ (n / 2 : ℝ) := by
  simpa [finrank_euclideanSpace_fin] using
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin n)) hb

end Math3.N2
