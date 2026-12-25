/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Math3.Core

/-!
# N2 Chapter 15: the theorems of Stokes and Gauss

This module states and proves the results of Chapter 15 of the volume N2.

* The curl `sgCurl` and the divergence `sgDiv` of a vector field, and the curl as the
  antisymmetric part of the derivative.
* Gauss's theorem for a box, from the divergence theorem of Mathlib, and elementary solids.
* A continuous function with zero integrals over all boxes is zero.
* The curl of a gradient and the divergence of a curl are zero.

The space `ℝ^3` is `Fin 3 → ℝ` with the cross product `u ⨯₃ v` and the dot product `u ⬝ᵥ v` of
Mathlib. A vector field is a map `F : (Fin 3 → ℝ) → Fin 3 → ℝ`, and the partial derivative
`∂F_i/∂x_j` at `x` is `sgPartial F i j x = fderiv ℝ F x (Pi.single j 1) i`.

Not stated here: Stokes's theorem for a patch (`thm:stokes-patch`), the curl as a density of
circulation (`prop:sg-curl-circulation`), the induced orientation of the boundary
(`def:sg-induced-orientation`), Stokes's theorem for a surface (`thm:stokes-surface`), Gauss's
theorem for an elementary solid and in general (`thm:gauss-elementary`, `thm:gauss-general`),
Gauss's law (`prop:sg-gauss-law`) and the vector potential on a box (`prop:sg-vector-potential`).
They need line and surface integrals over pieces of curves and surfaces, which Mathlib does not
have in this form.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open MeasureTheory Set Matrix Metric

/-! ### Curl and divergence -/

/-- The partial derivative `∂F_i/∂x_j` of a vector field `F` on `ℝ^n` at the point `x`. -/
noncomputable def sgPartial {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ) (i j : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ F x (Pi.single j 1) i

/-- Curl: let `F = (P, Q, R)` be a vector field of class `C^1` on an open set `U ⊆ ℝ^3`. The curl
of `F` is the vector field `curl F = (R_y - Q_z, P_z - R_x, Q_x - P_y)` on `U`.

In Lean: the formula at each point, with the coordinates `0, 1, 2` for `x, y, z`. -/
@[book "def:curl"]
noncomputable def sgCurl (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![sgPartial F 2 1 x - sgPartial F 1 2 x, sgPartial F 0 2 x - sgPartial F 2 0 x,
    sgPartial F 1 0 x - sgPartial F 0 1 x]

/-- Divergence: let `F = (F_1, ..., F_n)` be a vector field of class `C^1` on an open set
`U ⊆ ℝ^n`. The divergence of `F` is the function `div F = ∂F_1/∂x_1 + ... + ∂F_n/∂x_n` on `U`. -/
@[book "def:divergence"]
noncomputable def sgDiv {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, sgPartial F i i x

/-- A vector of `ℝ^3` in the standard basis. -/
theorem sg_vec_eq (w : Fin 3 → ℝ) :
    w = w 0 • (Pi.single 0 1 : Fin 3 → ℝ) + w 1 • (Pi.single 1 1 : Fin 3 → ℝ) +
      w 2 • (Pi.single 2 1 : Fin 3 → ℝ) := by
  ext i
  fin_cases i <;> simp

/-- The derivative of a vector field applied to a vector, by the partial derivatives. -/
theorem sg_fderiv_apply (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x u : Fin 3 → ℝ) (i : Fin 3) :
    fderiv ℝ F x u i =
      u 0 * sgPartial F i 0 x + u 1 * sgPartial F i 1 x + u 2 * sgPartial F i 2 x := by
  conv_lhs => rw [sg_vec_eq u]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sgPartial]

/-- The curl and the derivative: let `F` be of class `C^1` on an open set `U ⊆ ℝ^3`, let
`J = DF(x)` be its Jacobian matrix at a point `x` of `U`, and let `c = curl F(x)`. Then for all
vectors `w`, `v` and `u` of `ℝ^3`, `(J - Jᵀ) w = c × w` and `v · J u - u · J v = c · (u × v)`.

In Lean: `J` is `fderiv ℝ F x`, and the entry of `Jᵀ w` with the index `i` is
`∑ j, ∂F_j/∂x_i w_j`. The formulas hold for each map `F`. -/
@[book "lem:sg-curl-antisymmetric"]
theorem sg_curl_antisymmetric (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x u v w : Fin 3 → ℝ) :
    (fun i => fderiv ℝ F x w i - ∑ j, sgPartial F j i x * w j) = sgCurl F x ⨯₃ w ∧
    v ⬝ᵥ fderiv ℝ F x u - u ⬝ᵥ fderiv ℝ F x v = sgCurl F x ⬝ᵥ (u ⨯₃ v) := by
  constructor
  · ext i
    fin_cases i <;>
    · simp only [sg_fderiv_apply F x, sgCurl, cross_apply, Fin.sum_univ_three]
      simp
      ring
  · simp only [vec3_dotProduct, sg_fderiv_apply F x, sgCurl, cross_apply, cons_val_zero,
      cons_val_one, cons_val_two, head_cons, tail_cons]
    ring

/-! ### Gauss's theorem for a box -/

/-- Gauss's theorem for a box: let `Q` be a box in `ℝ^3`, and let `F` be a vector field of class
`C^1` on an open set that contains `Q`. Then `∬_{∂Q} F · dS = ∭_Q div F dV`, where `∂Q` has the
outward normal.

In Lean: the box is `Icc a b` with `a ≤ b`. The flux through the two faces orthogonal to the axis
`i` is the difference of the integrals of `F_i` over the box `face i` of `ℝ^2`, where
`Fin.insertNth i (b i)` and `Fin.insertNth i (a i)` put the face in space. This is
`integral_divergence_of_hasFDerivAt_off_countable` of Mathlib. -/
@[book "thm:gauss-box"]
theorem gauss_box {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {F : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hF : ContDiffOn ℝ 1 F U) {a b : Fin 3 → ℝ} (hab : a ≤ b) (hQ : Icc a b ⊆ U) :
    ∫ x in Icc a b, sgDiv F x =
      ∑ i : Fin 3,
        ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (b i) y) i) -
          ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (a i) y) i) := by
  have hd : ∀ x ∈ U, HasFDerivAt F (fderiv ℝ F x) x := fun x hx =>
    ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hc : ContinuousOn (fun x => ∑ i, fderiv ℝ F x (Pi.single i 1) i) U :=
    continuousOn_finsetSum _ fun i _ =>
      (continuous_apply i).comp_continuousOn
        ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  simp only [sgDiv, sgPartial]
  exact integral_divergence_of_hasFDerivAt_off_countable a b hab F (fderiv ℝ F) ∅
    countable_empty (hF.continuousOn.mono hQ)
    (fun x hx => hd x (hQ ⟨fun i => (hx.1 i (mem_univ i)).1.le,
      fun i => (hx.1 i (mem_univ i)).2.le⟩))
    ((hc.mono hQ).integrableOn_compact isCompact_Icc)

/-- Elementary solid: a set `E ⊆ ℝ^3` is an elementary solid if, for each of the three coordinates,
it is the set of the points `(x, y, z)` with `(x, y) ∈ D` and `φ(x, y) ≤ z ≤ ψ(x, y)`, where `D`
is an elementary region of the plane of the other two coordinates and `φ ≤ ψ` are continuous on
`D`. Also, `φ` and `ψ` are of class `C^1` inside `D`, and the boundary of `E` is made of finitely
many regular surface patches.

In Lean: `Fin.removeNth k x` is the point of `ℝ^2` that remains when the coordinate `k` of `x` is
removed. The set `D` is asked to be compact.

Partial: That `D` is an elementary region, that `φ` and `ψ` are of class `C^1` in the interior of
`D`, and that the boundary of `E` is made of finitely many regular surface patches, are left out. -/
@[book "def:elementary-solid"]
def SgElementarySolid (E : Set (Fin 3 → ℝ)) : Prop :=
  ∀ k : Fin 3, ∃ (D : Set (Fin 2 → ℝ)) (φ ψ : (Fin 2 → ℝ) → ℝ), IsCompact D ∧
    ContinuousOn φ D ∧ ContinuousOn ψ D ∧ (∀ y ∈ D, φ y ≤ ψ y) ∧
    E = {x | (k.removeNth x : Fin 2 → ℝ) ∈ D ∧ φ (k.removeNth x) ≤ x k ∧ x k ≤ ψ (k.removeNth x)}

/-! ### Applications -/

/-- A function with zero integrals: let `g` be continuous on an open set `U ⊆ ℝ^3`, and suppose
that `∭_Q g dV = 0` for each box `Q` in `U`. Then `g = 0` on `U`. -/
@[book "lem:sg-zero-integral"]
theorem sg_zero_integral {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {g : (Fin 3 → ℝ) → ℝ}
    (hg : ContinuousOn g U) (h : ∀ a b, Icc a b ⊆ U → ∫ x in Icc a b, g x = 0) :
    ∀ x ∈ U, g x = 0 := by
  suffices key : ∀ g : (Fin 3 → ℝ) → ℝ, ContinuousOn g U →
      (∀ a b, Icc a b ⊆ U → ∫ x in Icc a b, g x = 0) → ∀ p ∈ U, ¬ 0 < g p by
    intro p hp
    rcases lt_trichotomy (g p) 0 with hlt | heq | hgt
    · refine absurd (neg_pos.2 hlt) (key (fun x => -g x) hg.neg (fun a b hab => ?_) p hp)
      rw [integral_neg, h a b hab, neg_zero]
    · exact heq
    · exact absurd hgt (key g hg h p hp)
  intro g hg h p hp hgp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hg.isOpen_inter_preimage hU isOpen_Ioi) p
    ⟨hp, show g p / 2 < g p by linarith⟩
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hle : (p - fun _ => δ) ≤ p + fun _ => δ := fun i => by
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith
  have hsub : Icc (p - fun _ => δ) (p + fun _ => δ) ⊆ U ∩ g ⁻¹' Ioi (g p / 2) := by
    intro x hx
    apply hball
    rw [mem_ball]
    refine lt_of_le_of_lt ((dist_pi_le_iff hδ0.le).2 fun i => ?_) (by linarith)
    have h1 := hx.1 i
    have h2 := hx.2 i
    simp only [Pi.sub_apply, Pi.add_apply] at h1 h2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hint := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Icc
    isCompact_Icc.measure_lt_top.ne
    (fun x hx => le_of_lt (show g p / 2 < g x from (hsub hx).2))
    ((hg.mono fun x hx => (hsub hx).1).integrableOn_compact isCompact_Icc)
  rw [h _ _ fun x hx => (hsub hx).1, Measure.real, Real.volume_Icc_pi_toReal hle] at hint
  have hprod :
      0 < ∏ i : Fin 3, ((p + fun _ => δ : Fin 3 → ℝ) i - (p - fun _ => δ : Fin 3 → ℝ) i) :=
    Finset.prod_pos fun i _ => by
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith
  nlinarith

/-! ### Identities -/

/-- The gradient of a function on `ℝ^3` as a vector field. -/
noncomputable def sgGrad (f : (Fin 3 → ℝ) → ℝ) : (Fin 3 → ℝ) → Fin 3 → ℝ :=
  fun x i => fderiv ℝ f x (Pi.single i 1)

/-- The partial derivatives of a gradient are the second derivatives. -/
theorem sg_partial_grad {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (i j : Fin 3) :
    sgPartial (sgGrad f) i j x = fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single i 1) := by
  have h : HasFDerivAt (fun y (i : Fin 3) => fderiv ℝ f y (Pi.single i 1))
      (ContinuousLinearMap.pi fun i => (fderiv ℝ (fderiv ℝ f) x).flip (Pi.single i 1)) x := by
    refine hasFDerivAt_pi.2 fun i => ?_
    have := hf.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i 1 : Fin 3 → ℝ) x)
    simpa using this
  unfold sgPartial sgGrad
  rw [h.fderiv]
  rfl

/-- The curl of a gradient is zero: let `f` be of class `C^2` on an open set `U ⊆ ℝ^3`. Then
`curl ∇f = 0` on `U`. -/
@[book "prop:curl-grad-zero"]
theorem curl_grad_zero {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 2 f U) : ∀ x ∈ U, sgCurl (sgGrad f) x = 0 := by
  intro x hx
  have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfx.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt one_ne_zero
  have hs : ∀ v w, fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
    hfx.isSymmSndFDerivAt (by simp)
  have h3 : ∀ i j, sgPartial (sgGrad f) i j x - sgPartial (sgGrad f) j i x = 0 := fun i j => by
    rw [sg_partial_grad hd, sg_partial_grad hd, hs (Pi.single j 1) (Pi.single i 1), sub_self]
  ext i
  fin_cases i <;> simp [sgCurl, h3]

/-- The partial derivative `∂F_i/∂x_j` has the derivative `v ↦ (D²F(x) v e_j)_i`. -/
theorem sg_partial_hasFDerivAt {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ (fderiv ℝ F) x) (i j : Fin 3) :
    HasFDerivAt (sgPartial F i j) ((ContinuousLinearMap.proj i).comp
      ((fderiv ℝ (fderiv ℝ F) x).flip (Pi.single j 1))) x := by
  have := hF.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j 1 : Fin 3 → ℝ) x)
  simp only [ContinuousLinearMap.comp_zero, zero_add] at this
  exact hasFDerivAt_pi'.1 this i

/-- A partial derivative of a vector field from the derivative of its coordinate. -/
theorem sg_partial_of_hasFDerivAt {G : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hG : DifferentiableAt ℝ G x) (k j : Fin 3) {c : (Fin 3 → ℝ) → ℝ}
    {L : (Fin 3 → ℝ) →L[ℝ] ℝ} (hc : ∀ y, G y k = c y) (hL : HasFDerivAt c L x) :
    sgPartial G k j x = L (Pi.single j 1) := by
  have h1 : (fun y => G y k) = c := funext hc
  rw [← h1] at hL
  rw [← (hasFDerivAt_pi'.1 hG.hasFDerivAt k).unique hL]
  rfl

/-- The divergence of a curl is zero: let `F = (P, Q, R)` be of class `C^2` on an open set
`U ⊆ ℝ^3`. Then `div curl F = 0` on `U`. -/
@[book "prop:div-curl-zero"]
theorem div_curl_zero {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {F : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hF : ContDiffOn ℝ 2 F U) : ∀ x ∈ U, sgDiv (sgCurl F) x = 0 := by
  intro x hx
  have hFx : ContDiffAt ℝ 2 F x := hF.contDiffAt (hU.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hFx.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt one_ne_zero
  have hs : ∀ v w, fderiv ℝ (fderiv ℝ F) x v w = fderiv ℝ (fderiv ℝ F) x w v :=
    hFx.isSymmSndFDerivAt (by simp)
  have p := sg_partial_hasFDerivAt hd
  have hcurl : sgCurl F = fun y =>
      (sgPartial F 2 1 y - sgPartial F 1 2 y) • (Pi.single 0 1 : Fin 3 → ℝ) +
      (sgPartial F 0 2 y - sgPartial F 2 0 y) • (Pi.single 1 1 : Fin 3 → ℝ) +
      (sgPartial F 1 0 y - sgPartial F 0 1 y) • (Pi.single 2 1 : Fin 3 → ℝ) := by
    funext y
    ext i
    fin_cases i <;> simp [sgCurl]
  have hG : DifferentiableAt ℝ (sgCurl F) x := by
    rw [hcurl]
    exact (((((p 2 1).sub (p 1 2)).smul_const _).add (((p 0 2).sub (p 2 0)).smul_const _)).add
      (((p 1 0).sub (p 0 1)).smul_const _)).differentiableAt
  simp only [sgDiv, Fin.sum_univ_three]
  rw [sg_partial_of_hasFDerivAt hG 0 0 (fun y => by simp [sgCurl]) ((p 2 1).sub (p 1 2)),
    sg_partial_of_hasFDerivAt hG 1 1 (fun y => by simp [sgCurl]) ((p 0 2).sub (p 2 0)),
    sg_partial_of_hasFDerivAt hG 2 2 (fun y => by simp [sgCurl]) ((p 1 0).sub (p 0 1))]
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.proj_apply]
  rw [hs (Pi.single 0 1) (Pi.single 1 1), hs (Pi.single 0 1) (Pi.single 2 1),
    hs (Pi.single 1 1) (Pi.single 2 1)]
  ring

end Math3.N2
