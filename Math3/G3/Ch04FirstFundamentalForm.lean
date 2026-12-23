/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Math3.G3.Ch03RegularSurfaces

/-!
# G3 Chapter 4: the first fundamental form

This module states and proves the results of Chapter 4 of the volume G3.

* The first fundamental form, the coefficients `E`, `F`, `G` of a chart with
  `I(a x_u + b x_v) = E a^2 + 2F ab + G b^2` and `EG - F^2 = ‖x_u × x_v‖^2`, and the coefficients
  of a surface of revolution.
* The length of a curve, the area of a region, and the algorithm of the coefficients and of
  lengths.
* Isometries and local isometries, and the family of surfaces between the catenoid and the
  helicoid with `E = G = cosh^2 v` and `F = 0`.
* Conformal maps, equiareal maps and isothermal coordinates.

The partial derivatives `x_u` and `x_v` of a chart `x` at `(u, v)` are the derivatives of the
coordinate curves, `ffmXu x u v` and `ffmXv x u v`.

Not stated here: the loxodrome (`prop:ffm-loxodrome`), the area in another chart
(`thm:ffm-area-invariant`), local isometries in charts (`thm:ffm-isometry-criterion`), conformal
maps in charts (`thm:ffm-conformal-criterion`), the stereographic projection
(`prop:ffm-stereographic-conformal`) and the projection of Mercator (`prop:ffm-mercator`) as
conformal maps, the projection of Archimedes (`thm:ffm-archimedes`), conformal and equiareal
maps as local isometries (`thm:ffm-conformal-equiareal`), the singular values of `dφ_p`
(`prop:ffm-tissot`), the existence of isothermal coordinates (`thm:ffm-isothermal-existence`),
and the regularity of the family in `prop:ffm-helicoid-catenoid`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G3

open Set Real MeasureTheory Matrix

/-! ### The first fundamental form and its coefficients -/

/-- First fundamental form: let `S` be a regular surface and `p ∈ S`. The first fundamental form
of `S` at `p` is the quadratic form `I_p(w) = ⟨w, w⟩ = ‖w‖^2` on `T_pS`. -/
@[book "def:ffm-first-fundamental-form"]
def ffmFirstForm (S : Set (Fin 3 → ℝ)) (p : Fin 3 → ℝ) (w : rsfTangentPlane S p) : ℝ :=
  (w : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ)

/-- The partial derivative `x_u` of a chart at `(u, v)`. -/
noncomputable def ffmXu (x : ℝ × ℝ → Fin 3 → ℝ) (u v : ℝ) : Fin 3 → ℝ :=
  deriv (fun u' => x (u', v)) u

/-- The partial derivative `x_v` of a chart at `(u, v)`. -/
noncomputable def ffmXv (x : ℝ × ℝ → Fin 3 → ℝ) (u v : ℝ) : Fin 3 → ℝ :=
  deriv (fun v' => x (u, v')) v

/-- The coefficient `E = ⟨x_u, x_u⟩`. -/
noncomputable def ffmE (x : ℝ × ℝ → Fin 3 → ℝ) (u v : ℝ) : ℝ := ffmXu x u v ⬝ᵥ ffmXu x u v

/-- The coefficient `F = ⟨x_u, x_v⟩`. -/
noncomputable def ffmF (x : ℝ × ℝ → Fin 3 → ℝ) (u v : ℝ) : ℝ := ffmXu x u v ⬝ᵥ ffmXv x u v

/-- The coefficient `G = ⟨x_v, x_v⟩`. -/
noncomputable def ffmG (x : ℝ × ℝ → Fin 3 → ℝ) (u v : ℝ) : ℝ := ffmXv x u v ⬝ᵥ ffmXv x u v

/-- The form in a chart: `I(a x_u + b x_v) = E a^2 + 2F ab + G b^2`. -/
theorem ffm_form_chart (x : ℝ × ℝ → Fin 3 → ℝ) (u v a b : ℝ) :
    (a • ffmXu x u v + b • ffmXv x u v) ⬝ᵥ (a • ffmXu x u v + b • ffmXv x u v) =
      ffmE x u v * a ^ 2 + 2 * ffmF x u v * a * b + ffmG x u v * b ^ 2 := by
  simp only [ffmE, ffmF, ffmG, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (ffmXv x u v) (ffmXu x u v)]
  ring

/-- The identity `EG - F^2 = ‖x_u × x_v‖^2`. -/
theorem ffm_gram (x : ℝ × ℝ → Fin 3 → ℝ) (u v : ℝ) :
    ffmE x u v * ffmG x u v - ffmF x u v ^ 2 =
      (ffmXu x u v ⨯₃ ffmXv x u v) ⬝ᵥ (ffmXu x u v ⨯₃ ffmXv x u v) := by
  rw [cross_dot_cross, ffmE, ffmF, ffmG, dotProduct_comm (ffmXv x u v) (ffmXu x u v)]
  ring

/-- The chart `x(u, v) = (f(v) cos u, f(v) sin u, g(v))` of a surface of revolution. -/
noncomputable def ffmRevolution (f g : ℝ → ℝ) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  ![f q.2 * cos q.1, f q.2 * sin q.1, g q.2]

/-- Surfaces of revolution: the chart of a surface of revolution with the profile curve
`(f(v), g(v))` has `E = f^2`, `F = 0` and `G = f'^2 + g'^2`. If the profile curve has unit speed,
then `G = 1`. -/
@[book "prop:ffm-revolution"]
theorem ffm_revolution {f g : ℝ → ℝ} {f' g' : ℝ} (u v : ℝ) (hf : HasDerivAt f f' v)
    (hg : HasDerivAt g g' v) :
    ffmE (ffmRevolution f g) u v = f v ^ 2 ∧ ffmF (ffmRevolution f g) u v = 0 ∧
      ffmG (ffmRevolution f g) u v = f' ^ 2 + g' ^ 2 := by
  have hu : HasDerivAt (fun u' => ffmRevolution f g (u', v))
      ![-(f v * sin u), f v * cos u, 0] u := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [ffmRevolution] using (hasDerivAt_cos u).const_mul (f v)
    · simpa [ffmRevolution] using (hasDerivAt_sin u).const_mul (f v)
    · simpa [ffmRevolution] using hasDerivAt_const u (g v)
  have hv : HasDerivAt (fun v' => ffmRevolution f g (u, v')) ![f' * cos u, f' * sin u, g'] v := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [ffmRevolution] using hf.mul_const (cos u)
    · simpa [ffmRevolution] using hf.mul_const (sin u)
    · simpa [ffmRevolution] using hg
  simp only [ffmE, ffmF, ffmG, ffmXu, ffmXv, hu.deriv, hv.deriv]
  refine ⟨?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_three]
    linear_combination f v ^ 2 * sin_sq_add_cos_sq u
  · simp [dotProduct, Fin.sum_univ_three]
    ring
  · simp [dotProduct, Fin.sum_univ_three]
    linear_combination f' ^ 2 * sin_sq_add_cos_sq u

/-! ### Lengths and areas -/

/-- Length of a curve on a surface: the length of the curve `α` on `S` is its arc length in
`ℝ^3`, `L(α) = ∫_a^b ‖α'(t)‖ dt = ∫_a^b √(E u'^2 + 2F u'v' + G v'^2) dt`, with `E`, `F`, `G`
taken at `(u(t), v(t))`.

In Lean: the first integral. The second is the first by `ffm_form_chart`. -/
@[book "def:ffm-length"]
noncomputable def ffmLength (α : ℝ → Fin 3 → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, scvLen (deriv α t)

/-- Step 1 of `alg:ffm-coefficients`: the coefficients `E`, `F`, `G` at `(u, v)` from central
differences with the step `h`. -/
noncomputable def ffmCoeffAlg (x : ℝ × ℝ → Fin 3 → ℝ) (u v h : ℝ) : ℝ × ℝ × ℝ :=
  let xu := (2 * h)⁻¹ • (x (u + h, v) - x (u - h, v))
  let xv := (2 * h)⁻¹ • (x (u, v + h) - x (u, v - h))
  (xu ⬝ᵥ xu, xu ⬝ᵥ xv, xv ⬝ᵥ xv)

/-- Coefficients and lengths: the input is a chart `x`, a curve `t ↦ (u(t), v(t))` on `[a, b]`, a
number `n` of steps and a step `h`. At a point `(u, v)`, compute `x_u` and `x_v` by central
differences as in `alg:rsf-surface`, and return `E = x_u · x_u`, `F = x_u · x_v`,
`G = x_v · x_v`. For the midpoints `tᵢ` of `n` equal steps of `[a, b]`, compute `u'(tᵢ)`,
`v'(tᵢ)` by central differences and the speed `√(E u'^2 + 2F u'v' + G v'^2)`. Return the sum of
the speeds times `(b - a)/n`.

In Lean: steps 2 and 3. Step 1 is `ffmCoeffAlg`. -/
@[book "alg:ffm-coefficients"]
noncomputable def ffmLengthAlg (x : ℝ × ℝ → Fin 3 → ℝ) (uc vc : ℝ → ℝ) (a b : ℝ) (n : ℕ)
    (h : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n,
    let t := a + (i + 1 / 2) * ((b - a) / n)
    let c := ffmCoeffAlg x (uc t) (vc t) h
    let u' := (uc (t + h) - uc (t - h)) / (2 * h)
    let v' := (vc (t + h) - vc (t - h)) / (2 * h)
    √(c.1 * u' ^ 2 + 2 * c.2.1 * u' * v' + c.2.2 * v' ^ 2) * ((b - a) / n)

/-- Area of a region: let `x : U → S` be a chart, and let `Q ⊆ U` be a closed and bounded region
on which double integrals are defined. The area of `R = x(Q)` is `A(R) = ∬_Q √(EG - F^2) du dv`.

In Lean: the integral for the Lebesgue measure on `ℝ × ℝ`. -/
@[book "def:ffm-area"]
noncomputable def ffmArea (x : ℝ × ℝ → Fin 3 → ℝ) (Q : Set (ℝ × ℝ)) : ℝ :=
  ∫ q in Q, √(ffmE x q.1 q.2 * ffmG x q.1 q.2 - ffmF x q.1 q.2 ^ 2)

/-! ### Isometries -/

/-- The differential of `φ` at `p` keeps the inner product of tangent vectors. -/
def FfmKeepsInner (S : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : Fin 3 → ℝ) :
    Prop :=
  ∀ w₁ w₂ v₁ v₂, RsfDifferential S φ p w₁ v₁ → RsfDifferential S φ p w₂ v₂ →
    v₁ ⬝ᵥ v₂ = w₁ ⬝ᵥ w₂

/-- Isometry: let `S` and `S̄` be regular surfaces. A diffeomorphism `φ : S → S̄` is an isometry if
`⟨dφ_p(w₁), dφ_p(w₂)⟩ = ⟨w₁, w₂⟩` for all `p ∈ S` and `w₁, w₂ ∈ T_pS`. Then `S` and `S̄` are
isometric.

In Lean: the differential is the relation `RsfDifferential` of Chapter 3. -/
@[book "def:ffm-isometry"]
def FfmIsometry (S S' : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  RsfDiffeo S S' S φ ∧ φ '' S = S' ∧ ∀ p ∈ S, FfmKeepsInner S φ p

/-- Local isometry: a smooth map `φ : V → S̄` of an open set `V ⊆ S` is a local isometry if
`⟨dφ_p(w₁), dφ_p(w₂)⟩ = ⟨w₁, w₂⟩` holds for all `p ∈ V`. The surface `S` is locally isometric to
`S̄` if each point of `S` has an open neighbourhood `V` with a local isometry `φ : V → S̄`.

In Lean: the local isometry. The relation of locally isometric surfaces is
`FfmLocallyIsometric`. -/
@[book "def:ffm-local-isometry"]
def FfmLocalIsometry (S S' V : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  RsfSmoothMap S S' V φ ∧ ∀ p ∈ V, FfmKeepsInner S φ p

/-- The surface `S` is locally isometric to `S'`. -/
def FfmLocallyIsometric (S S' : Set (Fin 3 → ℝ)) : Prop :=
  ∀ p ∈ S, ∃ O : Set (Fin 3 → ℝ), IsOpen O ∧ p ∈ O ∧ ∃ φ, FfmLocalIsometry S S' (O ∩ S) φ

/-- The catenoid `c(u, v) = (cosh v cos u, cosh v sin u, v)`. -/
noncomputable def ffmCatenoid (q : ℝ × ℝ) : Fin 3 → ℝ :=
  ![cosh q.2 * cos q.1, cosh q.2 * sin q.1, q.2]

/-- The helicoid `h(u, v) = (sinh v sin u, -sinh v cos u, u)`. -/
noncomputable def ffmHelicoid (q : ℝ × ℝ) : Fin 3 → ℝ :=
  ![sinh q.2 * sin q.1, -(sinh q.2 * cos q.1), q.1]

/-- The map `x_t = cos t c + sin t h` between the catenoid and the helicoid. -/
noncomputable def ffmFamily (t : ℝ) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  cos t • ffmCatenoid q + sin t • ffmHelicoid q

/-- The helicoid and the catenoid: for each `t ∈ [0, π/2]` the map `x_t(u, v) = cos t c(u, v) +
sin t h(u, v)` has `E = G = cosh^2 v` and `F = 0`. So it is regular, and on each open set where it
is a parametrization it is locally isometric to the catenoid `x_0`. The surface `x_{π/2}` is the
helicoid.

In Lean: the coefficients of `x_t` for each `t`, and `x_{π/2} = h`.

Partial: That `x_t` is locally isometric to the catenoid `x_0` is left out. -/
@[book "prop:ffm-helicoid-catenoid"]
theorem ffm_helicoid_catenoid (t u v : ℝ) :
    ffmE (ffmFamily t) u v = cosh v ^ 2 ∧ ffmF (ffmFamily t) u v = 0 ∧
      ffmG (ffmFamily t) u v = cosh v ^ 2 ∧ ffmFamily (π / 2) = ffmHelicoid := by
  have hcu : HasDerivAt (fun u' => ffmCatenoid (u', v)) ![-(cosh v * sin u), cosh v * cos u, 0]
      u := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [ffmCatenoid] using (hasDerivAt_cos u).const_mul (cosh v)
    · simpa [ffmCatenoid] using (hasDerivAt_sin u).const_mul (cosh v)
    · simpa [ffmCatenoid] using hasDerivAt_const u v
  have hhu : HasDerivAt (fun u' => ffmHelicoid (u', v)) ![sinh v * cos u, sinh v * sin u, 1]
      u := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [ffmHelicoid] using (hasDerivAt_sin u).const_mul (sinh v)
    · simpa [ffmHelicoid] using ((hasDerivAt_cos u).const_mul (sinh v)).fun_neg
    · simpa [ffmHelicoid] using hasDerivAt_id' (x := u)
  have hcv : HasDerivAt (fun v' => ffmCatenoid (u, v')) ![sinh v * cos u, sinh v * sin u, 1]
      v := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [ffmCatenoid] using (hasDerivAt_cosh v).mul_const (cos u)
    · simpa [ffmCatenoid] using (hasDerivAt_cosh v).mul_const (sin u)
    · simpa [ffmCatenoid] using hasDerivAt_id' (x := v)
  have hhv : HasDerivAt (fun v' => ffmHelicoid (u, v')) ![cosh v * sin u, -(cosh v * cos u), 0]
      v := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [ffmHelicoid] using (hasDerivAt_sinh v).mul_const (sin u)
    · simpa [ffmHelicoid] using ((hasDerivAt_sinh v).mul_const (cos u)).fun_neg
    · simpa [ffmHelicoid] using hasDerivAt_const v u
  have hu : HasDerivAt (fun u' => ffmFamily t (u', v))
      (cos t • ![-(cosh v * sin u), cosh v * cos u, 0] +
        sin t • ![sinh v * cos u, sinh v * sin u, 1]) u :=
    (hcu.const_smul (cos t)).add (hhu.const_smul (sin t))
  have hv : HasDerivAt (fun v' => ffmFamily t (u, v'))
      (cos t • ![sinh v * cos u, sinh v * sin u, 1] +
        sin t • ![cosh v * sin u, -(cosh v * cos u), 0]) v :=
    (hcv.const_smul (cos t)).add (hhv.const_smul (sin t))
  simp only [ffmE, ffmF, ffmG, ffmXu, ffmXv, hu.deriv, hv.deriv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_three]
    linear_combination (cos t ^ 2 * cosh v ^ 2 + sin t ^ 2 * sinh v ^ 2) * sin_sq_add_cos_sq u -
      sin t ^ 2 * cosh_sq (x := v) + cosh v ^ 2 * cos_sq_add_sin_sq t
  · simp [dotProduct, Fin.sum_univ_three]
    linear_combination cos t * sin t * (sinh v ^ 2 - cosh v ^ 2) * sin_sq_add_cos_sq u -
      cos t * sin t * cosh_sq (x := v)
  · simp [dotProduct, Fin.sum_univ_three]
    linear_combination (cos t ^ 2 * sinh v ^ 2 + sin t ^ 2 * cosh v ^ 2) * sin_sq_add_cos_sq u -
      cos t ^ 2 * cosh_sq (x := v) + cosh v ^ 2 * cos_sq_add_sin_sq t
  · funext q
    simp [ffmFamily]

/-! ### Conformal and equiareal maps -/

/-- Conformal map: let `V ⊆ S` be open. A local diffeomorphism `φ : V → S̄` is conformal if there
is a smooth function `λ > 0` on `V` such that `⟨dφ_p(w₁), dφ_p(w₂)⟩ = λ(p)^2 ⟨w₁, w₂⟩` for all
`p ∈ V` and `w₁, w₂ ∈ T_pS`. The number `λ(p)` is the scale factor at `p`.

In Lean: `φ` is a smooth map on `V`; it is not assumed to be a local diffeomorphism. -/
@[book "def:ffm-conformal"]
def FfmConformal (S S' V : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (lam : (Fin 3 → ℝ) → ℝ) : Prop :=
  RsfSmoothMap S S' V φ ∧ RsfSmoothFunction S V lam ∧ (∀ p ∈ V, 0 < lam p) ∧
    ∀ p ∈ V, ∀ w₁ w₂ v₁ v₂, RsfDifferential S φ p w₁ v₁ → RsfDifferential S φ p w₂ v₂ →
      v₁ ⬝ᵥ v₂ = lam p ^ 2 * (w₁ ⬝ᵥ w₂)

/-- Equiareal map: let `V ⊆ S` be open. A local diffeomorphism `φ : V → S̄` is equiareal if
`A(φ(R)) = A(R)` for each region `R` as in `def:ffm-area` that lies in an open set on which `φ` is
one to one.

In Lean: `φ` is a smooth map on `V`. The region is `R = x(Q)` with `Q` compact, `φ` is one to one
on `R`, and the area of `φ(R)` is computed with the map `φ ∘ x`. -/
@[book "def:ffm-equiareal"]
def FfmEquiareal (S S' V : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  RsfSmoothMap S S' V φ ∧ ∀ U x, RsfChart S U x → ∀ Q ⊆ U, IsCompact Q → x '' Q ⊆ V →
    InjOn φ (x '' Q) → ffmArea (φ ∘ x) Q = ffmArea x Q

/-- Isothermal coordinates: a parametrization `x : U → S` has isothermal coordinates if `E = G`
and `F = 0` on `U`. -/
@[book "def:ffm-isothermal"]
def FfmIsothermal (x : ℝ × ℝ → Fin 3 → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ q ∈ U, ffmE x q.1 q.2 = ffmG x q.1 q.2 ∧ ffmF x q.1 q.2 = 0

end Math3.G3
