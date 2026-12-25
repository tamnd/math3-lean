/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.GroupTheory.CosetCover
import Math3.Core
import Math3.C8.Ch01NewtonTwoBody
import Math3.C8.Ch02LagrangianMechanics
import Math3.C8.Rotations

/-!
# C8 Chapter 5: Symmetry and Noether's theorem

The statements of Chapter 5 of C8 Classical Mechanics. A cyclic coordinate gives a momentum that
does not change. A family of symmetries of a Lagrangian gives a Noether integral, and a Lie group of
symmetries gives a momentum map. The energy, the center of mass of `N` points and Routh's function
come from the same idea. The chapter ends with the scaling of motions, the virial theorem, and the
Runge-Lenz vector, which is not a Noether integral of space.

A statement about the manifold `Q` stands in Lean on a smooth manifold `M` without boundary, with a
model space `E` of finite dimension. The tangent space at each point is `E`, through the chart that
Mathlib prefers there, and `der` is the derivative of a map in these terms. A statement about a
natural chart stands on `E × E × ℝ`, with the points `(q, v, t)`, as in Chapter 2.

The book makes some of these statements for every manifold `Q`. Where Lean has only the case of an
open set of a vector space, the docstring says so, and the declaration has no `book` attribute.
-/

namespace Math3.C8

open Filter Set Topology Metric
open scoped ContDiff Manifold InnerProductSpace

/-! ### Cyclic coordinates -/

section Cyclic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition (cyclic coordinate).** The coordinate `q¹` of a chart is a cyclic coordinate of `L`
if `∂L/∂q¹ = 0` in the natural chart. It is also called an ignorable coordinate. In Lean the chart
has the image `Ω`, and `e` is the basis vector of `q¹`. -/
@[book "def:symn-cyclic"]
def IsCyclicCoord (L : E × E × ℝ → ℝ) (Ω : Set E) (e : E) : Prop :=
  ∀ q ∈ Ω, ∀ (v : E) (t : ℝ), dq L (q, v, t) e = 0

theorem hasDerivAt_form {A : ℝ → E →L[ℝ] ℝ} {A' : E →L[ℝ] ℝ} {t : ℝ} (h : HasDerivAt A A' t)
    (e : E) : HasDerivAt (fun s => A s e) (A' e) t :=
  HasFDerivAt.comp_hasDerivAt t (l := fun B : E →L[ℝ] ℝ => B e)
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt h

/-- **Proposition (the momentum of a cyclic coordinate).** Let `q¹` be a cyclic coordinate of `L`.
Then `p₁ = ∂L/∂v¹` is constant along each motion, as long as the motion stays in the chart.
Conversely, let `L` not depend on `t`, let the matrix `W` be invertible, and let `p₁` be constant
along each motion in the chart. Then `q¹` is cyclic. -/
@[book "prop:symn-cyclic"]
theorem cyclic_momentum [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) (e : E) :
    (∀ L : E × E × ℝ → ℝ, IsCyclicCoord L Ω e → ∀ (I : Set ℝ) (q v : ℝ → E), IsOpen I →
      IsPreconnected I → (∀ t ∈ I, q t ∈ Ω) → IsMotion L I q v →
        ∀ s ∈ I, ∀ t ∈ I, dv L (q s, v s, s) e = dv L (q t, v t, t) e) ∧
    ∀ L : E × E → ℝ, ContDiffOn ℝ ∞ L (Ω ×ˢ univ) →
      (∀ q ∈ Ω, ∀ v, (hessV (auto L) (q, v, 0)).IsInvertible) →
      (∀ (I : Set ℝ) (q v : ℝ → E), IsOpen I → IsPreconnected I → (∀ t ∈ I, q t ∈ Ω) →
        IsMotion (auto L) I q v → ∀ s ∈ I, ∀ t ∈ I,
          dv (auto L) (q s, v s, s) e = dv (auto L) (q t, v t, t) e) →
        IsCyclicCoord (auto L) Ω e := by
  refine ⟨fun L hL I q v hI hc hq h s hs t ht => ?_, fun L hL hW h q hq v t => ?_⟩
  · refine eq_of_hasDerivAt_zero hI hc (f := fun r => dv L (q r, v r, r) e) (fun r hr => ?_) hs ht
    have h1 := hasDerivAt_form (h r hr).2.2 e
    rwa [hL _ (hq r hr)] at h1
  · obtain ⟨-, -, -, -, h5⟩ := second_order_field hΩ hL hW
    obtain ⟨I, y, w, hI, hIc, h0, hy, hw, hmem, hmot, -⟩ := h5 q hq v
    have h1 := hasDerivAt_form (hmot 0 h0).2.2 e
    have h2 : HasDerivAt (fun s => dv (auto L) (y s, w s, s) e) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (dv (auto L) (y 0, w 0, 0) e)).congr_of_eventuallyEq ?_
      filter_upwards [hI.mem_nhds h0] with s hs
      exact h I y w hI hIc.isPreconnected hmem hmot s hs 0 h0
    rw [dq_auto, ← hy, ← hw]
    exact h1.unique h2

end Cyclic

/-! ### Vector fields that keep the Lagrangian -/

section Infinitesimal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The infinitesimal condition `∑ Xⁱ ∂L/∂qⁱ + ∑ ∂Xⁱ/∂qʲ vʲ ∂L/∂vⁱ = 0` on the open set `Ω` of a
chart. -/
def KeepsL (L : E × E × ℝ → ℝ) (X : E → E) (Ω : Set E) : Prop :=
  ∀ q ∈ Ω, ∀ (v : E) (t : ℝ), dq L (q, v, t) (X q) + dv L (q, v, t) (fderiv ℝ X q v) = 0

theorem fderiv_slice {κ : ℝ × E → E} {s : ℝ} {q : E} (h : DifferentiableAt ℝ κ (s, q)) (v : E) :
    fderiv ℝ (fun y => κ (s, y)) q v = fderiv ℝ κ (s, q) (0, v) := by
  have h1 : HasFDerivAt (fun y => κ (s, y))
      ((fderiv ℝ κ (s, q)).comp (ContinuousLinearMap.inr ℝ ℝ E)) q :=
    HasFDerivAt.comp q (g := κ) h.hasFDerivAt (hasFDerivAt_prodMk_right s q)
  rw [h1.fderiv]
  rfl

theorem hasDerivAt_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : ℝ × E → F}
    {s : ℝ} {q : E} (h : DifferentiableAt ℝ κ (s, q)) :
    HasDerivAt (fun r => κ (r, q)) (fderiv ℝ κ (s, q) (1, 0)) s :=
  HasFDerivAt.comp_hasDerivAt s (l := κ) (f := fun r => (r, q)) h.hasFDerivAt
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s q))

/-- The derivative in `s` of `L` along the tangent lifts of the maps `κ(s, ·)`. -/
theorem hasDerivAt_lift {L : E × E × ℝ → ℝ} {κ : ℝ × E → E} {s : ℝ} {q v : E} {t : ℝ}
    (hκ : ContDiffAt ℝ 2 κ (s, q))
    (hL : DifferentiableAt ℝ L (κ (s, q), fderiv ℝ (fun y => κ (s, y)) q v, t)) :
    HasDerivAt (fun r => L (κ (r, q), fderiv ℝ (fun y => κ (r, y)) q v, t))
      (dq L (κ (s, q), fderiv ℝ (fun y => κ (s, y)) q v, t) (fderiv ℝ κ (s, q) (1, 0))
        + dv L (κ (s, q), fderiv ℝ (fun y => κ (s, y)) q v, t)
          (fderiv ℝ (fun y => fderiv ℝ κ (s, y) (1, 0)) q v)) s := by
  have hd : DifferentiableAt ℝ (fderiv ℝ κ) (s, q) :=
    (hκ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hev : ∀ᶠ r in 𝓝 s, DifferentiableAt ℝ κ (r, q) := by
    have h1 : ContinuousAt (fun r : ℝ => (r, q)) s := by fun_prop
    exact h1.eventually ((hκ.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp))
  have h1 := hasDerivAt_slice (hκ.differentiableAt (by simp))
  have h2 : HasDerivAt (fun r => fderiv ℝ κ (r, q) (0, v))
      (fderiv ℝ (fderiv ℝ κ) (s, q) (1, 0) (0, v)) s :=
    HasFDerivAt.comp_hasDerivAt s (l := fun B : ℝ × E →L[ℝ] E => B (0, v))
      (ContinuousLinearMap.apply ℝ E ((0 : ℝ), v)).hasFDerivAt (hasDerivAt_slice hd)
  have h3 : HasDerivAt (fun r => fderiv ℝ (fun y => κ (r, y)) q v)
      (fderiv ℝ (fderiv ℝ κ) (s, q) (1, 0) (0, v)) s :=
    h2.congr_of_eventuallyEq (hev.mono fun r hr => fderiv_slice hr v)
  have h4 : fderiv ℝ (fun y => fderiv ℝ κ (s, y) (1, 0)) q v
      = fderiv ℝ (fderiv ℝ κ) (s, q) (0, v) (1, 0) := by
    have h5 : HasFDerivAt (fun y => fderiv ℝ κ (s, y) (1, 0))
        ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).comp
          ((fderiv ℝ (fderiv ℝ κ) (s, q)).comp (ContinuousLinearMap.inr ℝ ℝ E))) q :=
      HasFDerivAt.comp q (g := fun B : ℝ × E →L[ℝ] E => B (1, 0))
        (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).hasFDerivAt
        (HasFDerivAt.comp q (g := fderiv ℝ κ) hd.hasFDerivAt (hasFDerivAt_prodMk_right s q))
    rw [h5.fderiv]
    rfl
  have h6 := HasFDerivAt.comp_hasDerivAt s (l := L)
    (f := fun r => (κ (r, q), fderiv ℝ (fun y => κ (r, y)) q v, t)) hL.hasFDerivAt
    (h1.prodMk (h3.prodMk (hasDerivAt_const s t)))
  refine h6.congr_deriv ?_
  rw [fderiv_split, zero_mul, add_zero, h4, (hκ.isSymmSndFDerivAt (by simp)) (0, v) (1, 0)]

/-- The map `h` is the flow of the vector field `X` on `Ω`, defined for the pairs `(s, q)` of the
open set `D`. For each `q` the times form an interval that contains `0`. -/
structure IsLocalFlow (X : E → E) (Ω : Set E) (D : Set (ℝ × E)) (h : ℝ × E → E) : Prop where
  isOpen : IsOpen D
  mem_right : ∀ z ∈ D, z.2 ∈ Ω
  zero_mem : ∀ q ∈ Ω, ((0 : ℝ), q) ∈ D
  slice : ∀ q, IsPreconnected {s : ℝ | (s, q) ∈ D}
  maps : ∀ z ∈ D, h z ∈ Ω
  smooth : ContDiffOn ℝ ∞ h D
  zero : ∀ q ∈ Ω, h (0, q) = q
  flow : ∀ z ∈ D, HasDerivAt (fun s => h (s, z.2)) (X (h z)) z.1

theorem fderiv_eq_of_id {κ : ℝ × E → E} {q : E} (h : ∀ᶠ y in 𝓝 q, κ (0, y) = y) (v : E) :
    fderiv ℝ (fun y => κ (0, y)) q v = v := by
  have h1 : (fun y => κ (0, y)) =ᶠ[𝓝 q] id := h
  rw [h1.fderiv_eq, fderiv_id]
  rfl

/-- **Lemma (the infinitesimal condition).** Let `h_s` be the flow of `X`, defined for the points
and times for which it exists. Then `L ∘ Th_s = L` wherever `h_s` is defined, exactly when in each
natural chart `∑ Xⁱ ∂L/∂qⁱ + ∑ ∂Xⁱ/∂qʲ vʲ ∂L/∂vⁱ = 0`. In Lean this is stated in one natural chart.

This is the case of a configuration space that is an open set of a vector space. -/
theorem infinitesimal_symmetry {Ω : Set E} (hΩ : IsOpen Ω) {L : E × E × ℝ → ℝ}
    (hL : ContDiffOn ℝ ∞ L (Ω ×ˢ univ)) {X : E → E} (hX : ContDiffOn ℝ ∞ X Ω) {D : Set (ℝ × E)}
    {h : ℝ × E → E} (hh : IsLocalFlow X Ω D h) :
    (∀ z ∈ D, ∀ (v : E) (t : ℝ),
      L (h z, fderiv ℝ (fun y => h (z.1, y)) z.2 v, t) = L (z.2, v, t)) ↔ KeepsL L X Ω := by
  have hLd : ∀ q ∈ Ω, ∀ (v : E) (t : ℝ), DifferentiableAt ℝ L (q, v, t) := fun q hq v t =>
    (hL.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hq, mem_univ _⟩)).differentiableAt (by simp)
  have hκ : ∀ z ∈ D, ContDiffAt ℝ 2 h z := fun z hz =>
    (hh.smooth.contDiffAt (hh.isOpen.mem_nhds hz)).of_le ENat.LEInfty.out
  have hXd : ∀ z ∈ D, fderiv ℝ h z (1, 0) = X (h z) := fun z hz =>
    (hasDerivAt_slice (s := z.1) (q := z.2) ((hκ z hz).differentiableAt (by simp))).unique
      (hh.flow z hz)
  have hD : ∀ (s : ℝ) (q : E), (s, q) ∈ D → ∀ (v : E) (t : ℝ),
      HasDerivAt (fun r => L (h (r, q), fderiv ℝ (fun y => h (r, y)) q v, t))
        (dq L (h (s, q), fderiv ℝ (fun y => h (s, y)) q v, t) (X (h (s, q)))
          + dv L (h (s, q), fderiv ℝ (fun y => h (s, y)) q v, t)
            (fderiv ℝ X (h (s, q)) (fderiv ℝ (fun y => h (s, y)) q v))) s := by
    intro s q hz v t
    have h1 := hasDerivAt_lift (L := L) (v := v) (t := t) (hκ _ hz) (hLd _ (hh.maps _ hz) _ _)
    have h2 : (fun y => fderiv ℝ h (s, y) (1, 0)) =ᶠ[𝓝 q] fun y => X (h (s, y)) := by
      have h3 : ContinuousAt (fun y : E => (s, y)) q := by fun_prop
      filter_upwards [h3.eventually (hh.isOpen.mem_nhds hz)] with y hy
      exact hXd _ hy
    have h4 : DifferentiableAt ℝ (fun y => h (s, y)) q :=
      DifferentiableAt.comp q (g := h) ((hκ _ hz).differentiableAt (by simp))
        (hasFDerivAt_prodMk_right s q).differentiableAt
    have h5 : DifferentiableAt ℝ X (h (s, q)) :=
      (hX.contDiffAt (hΩ.mem_nhds (hh.maps _ hz))).differentiableAt (by simp)
    have h6 : HasFDerivAt (fun y => X (h (s, y)))
        ((fderiv ℝ X (h (s, q))).comp (fderiv ℝ (fun y => h (s, y)) q)) q :=
      HasFDerivAt.comp q (g := X) h5.hasFDerivAt h4.hasFDerivAt
    rw [hXd _ hz, h2.fderiv_eq, h6.fderiv] at h1
    exact h1
  constructor
  · intro hk q hq v t
    have hz := hh.zero_mem q hq
    have h1 := hD 0 q hz v t
    rw [fderiv_eq_of_id (by filter_upwards [hΩ.mem_nhds hq] with y hy using hh.zero y hy) v,
      hh.zero q hq] at h1
    refine h1.unique ?_
    refine (hasDerivAt_const (0 : ℝ) (L (q, v, t))).congr_of_eventuallyEq ?_
    have h3 : ContinuousAt (fun s : ℝ => (s, q)) 0 := by fun_prop
    filter_upwards [h3.eventually (hh.isOpen.mem_nhds hz)] with s hs
    exact hk _ hs v t
  · intro hk z hz v t
    obtain ⟨s, q⟩ := z
    have hq : q ∈ Ω := hh.mem_right _ hz
    have hO : IsOpen {s : ℝ | (s, q) ∈ D} :=
      hh.isOpen.preimage (Continuous.prodMk continuous_id continuous_const)
    have h1 := eq_of_hasDerivAt_zero hO (hh.slice q)
      (f := fun r => L (h (r, q), fderiv ℝ (fun y => h (r, y)) q v, t))
      (fun r hr => by
        have h2 := hD r q hr v t
        rwa [hk _ (hh.maps _ hr)] at h2) hz (hh.zero_mem q hq)
    refine h1.trans ?_
    rw [fderiv_eq_of_id (by filter_upwards [hΩ.mem_nhds hq] with y hy using hh.zero y hy) v,
      hh.zero q hq]

/-! ### Noether's theorem in a chart -/

/-- **Definition (Noether integral).** A smooth vector field `X` on `Q` gives the function
`I_X(p, v) = ⟨∂L/∂v(p, v), X(p)⟩` on `TQ`. In Lean this is the function in a natural chart, for a
Lagrangian that may depend on the time. The function on `TQ` is
`Lagrangian.noetherIntegral`. -/
@[book "def:symn-noether-integral"]
noncomputable def noetherIntegral (L : E × E × ℝ → ℝ) (X : E → E) (z : E × E × ℝ) : ℝ :=
  dv L z (X z.1)

/-- The identity of the proof: along a motion the function `I_X` changes at the rate
`∑ Xⁱ ∂L/∂qⁱ + ∑ ∂Xⁱ/∂qʲ vʲ ∂L/∂vⁱ`. -/
theorem noether_deriv {L : E × E × ℝ → ℝ} {I : Set ℝ} {q v : ℝ → E} (h : IsMotion L I q v)
    {X : E → E} {t : ℝ} (ht : t ∈ I) (hX : DifferentiableAt ℝ X (q t)) :
    HasDerivAt (fun s => noetherIntegral L X (q s, v s, s))
      (dq L (q t, v t, t) (X (q t)) + dv L (q t, v t, t) (fderiv ℝ X (q t) (v t))) t :=
  (h t ht).2.2.clm_apply (HasFDerivAt.comp_hasDerivAt t (l := X) hX.hasFDerivAt (h t ht).1)

/-- A function on `Ω × E` that is constant along the motions is a first integral of the field `Z`
of the motions. -/
theorem fderiv_motionField_eq_zero [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {L : E × E → ℝ}
    (hL : ContDiffOn ℝ ∞ L (Ω ×ˢ univ))
    (hW : ∀ q ∈ Ω, ∀ v, (hessV (auto L) (q, v, 0)).IsInvertible) {f : E × E → ℝ} {x : E × E}
    (hx : x ∈ Ω ×ˢ (univ : Set E)) (hf : DifferentiableAt ℝ f x)
    (hc : ∀ (I : Set ℝ) (q v : ℝ → E), (∀ t ∈ I, q t ∈ Ω) → IsMotion (auto L) I q v →
      ∀ t ∈ I, HasDerivAt (fun s => f (q s, v s)) 0 t) :
    fderiv ℝ f x (motionField L x) = 0 := by
  obtain ⟨-, -, h3, -, h5⟩ := second_order_field hΩ hL hW
  obtain ⟨I, q, v, -, -, h0, hq, hv, hmem, hmot, -⟩ := h5 x.1 hx.1 x.2
  have h6 : (q 0, v 0) = x := Prod.ext hq hv
  have h7 := (h3 I q v hmem).mp hmot 0 h0
  have h8 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s => (q s, v s)) (l := f)
    (by rw [h6]; exact hf.hasFDerivAt) h7
  rw [h6] at h8
  exact h8.unique (hc I q v hmem hmot 0 h0)

theorem differentiableAt_noetherIntegral {L : E × E → ℝ} {X : E → E} {x : E × E}
    (hL : ContDiffAt ℝ 2 L x) (hX : DifferentiableAt ℝ X x.1) :
    DifferentiableAt ℝ (fun y : E × E => noetherIntegral (auto L) X (y.1, y.2, 0)) x := by
  have h1 : DifferentiableAt ℝ (fun y : E × E => dv (auto L) (y.1, y.2, 0)) x :=
    DifferentiableAt.comp x (g := dv (auto L)) (f := fun y : E × E => ((y.1, y.2, 0) : E × E × ℝ))
      (differentiableAt_dv (contDiffAt_auto (t := 0) hL))
      (differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const _)))
  exact h1.clm_apply (DifferentiableAt.comp x (g := X) hX differentiableAt_fst)

/-- **Theorem (Noether's theorem), in a natural chart.** 1. Let the vector field `X` keep `L`. Then
`I_X = ⟨∂L/∂v, X⟩` is constant along each motion. 2. The same is true if `L` is kept by the local
flow `h_s` of `X`. 3. If `L` does not depend on `t` and the matrix `W` is invertible, then `I_X` is
a first integral of the field `Z` of the motions, that is `DI_X · Z = 0`. The theorem on the
manifold is `Lagrangian.noether`. -/
@[book "thm:symn-noether"]
theorem noether [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {X : E → E}
    (hX : ContDiffOn ℝ ∞ X Ω) :
    (∀ L : E × E × ℝ → ℝ, KeepsL L X Ω → ∀ (I : Set ℝ) (q v : ℝ → E), IsOpen I →
      IsPreconnected I → (∀ t ∈ I, q t ∈ Ω) → IsMotion L I q v → ∀ s ∈ I, ∀ t ∈ I,
        noetherIntegral L X (q s, v s, s) = noetherIntegral L X (q t, v t, t)) ∧
    (∀ (L : E × E × ℝ → ℝ) (D : Set (ℝ × E)) (h : ℝ × E → E), ContDiffOn ℝ ∞ L (Ω ×ˢ univ) →
      IsLocalFlow X Ω D h → (∀ z ∈ D, ∀ (v : E) (t : ℝ),
        L (h z, fderiv ℝ (fun y => h (z.1, y)) z.2 v, t) = L (z.2, v, t)) →
      ∀ (I : Set ℝ) (q v : ℝ → E), IsOpen I → IsPreconnected I → (∀ t ∈ I, q t ∈ Ω) →
        IsMotion L I q v → ∀ s ∈ I, ∀ t ∈ I,
          noetherIntegral L X (q s, v s, s) = noetherIntegral L X (q t, v t, t)) ∧
    ∀ L : E × E → ℝ, ContDiffOn ℝ ∞ L (Ω ×ˢ univ) →
      (∀ q ∈ Ω, ∀ v, (hessV (auto L) (q, v, 0)).IsInvertible) → KeepsL (auto L) X Ω →
      ∀ x ∈ Ω ×ˢ (univ : Set E),
        fderiv ℝ (fun y : E × E => noetherIntegral (auto L) X (y.1, y.2, 0)) x (motionField L x)
          = 0 := by
  have hXd : ∀ q ∈ Ω, DifferentiableAt ℝ X q := fun q hq =>
    (hX.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
  have h1 : ∀ L : E × E × ℝ → ℝ, KeepsL L X Ω → ∀ (I : Set ℝ) (q v : ℝ → E),
      (∀ t ∈ I, q t ∈ Ω) → IsMotion L I q v → ∀ t ∈ I,
        HasDerivAt (fun s => noetherIntegral L X (q s, v s, s)) 0 t := by
    intro L hk I q v hq h t ht
    have h2 := noether_deriv h ht (hXd _ (hq t ht))
    rwa [hk _ (hq t ht)] at h2
  have h2 : ∀ L : E × E × ℝ → ℝ, KeepsL L X Ω → ∀ (I : Set ℝ) (q v : ℝ → E), IsOpen I →
      IsPreconnected I → (∀ t ∈ I, q t ∈ Ω) → IsMotion L I q v → ∀ s ∈ I, ∀ t ∈ I,
        noetherIntegral L X (q s, v s, s) = noetherIntegral L X (q t, v t, t) :=
    fun L hk I q v hI hc hq h s hs t ht => eq_of_hasDerivAt_zero hI hc
      (f := fun s => noetherIntegral L X (q s, v s, s)) (h1 L hk I q v hq h) hs ht
  refine ⟨h2, fun L D h hL hh hk => h2 L ((infinitesimal_symmetry hΩ hL hX hh).mp hk),
    fun L hL hW hk x hx => ?_⟩
  refine fderiv_motionField_eq_zero hΩ hL hW hx (differentiableAt_noetherIntegral
    ((hL.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds hx)).of_le ENat.LEInfty.out)
    (hXd _ hx.1)) fun I q v hq h t ht => ?_
  refine (h1 _ hk I q v hq h t ht).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change dv (auto L) (q s, v s, 0) _ = dv (auto L) (q s, v s, s) _
  rw [dv_auto L (q s) (v s) s]

end Infinitesimal

/-! ### Symmetries on a manifold -/

section Derivative

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace P] [ChartedSpace H P]

/-- The derivative `df_p` of a map of manifolds, as a linear map of the model spaces. The tangent
space at `p` is the model space, through the chart that Mathlib prefers at `p`. -/
noncomputable def der (f : M → N) (p : M) : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f p

theorem der_comp {g : N → P} {f : M → N} {p : M} (hg : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, H) g (f p))
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f p) (v : E) :
    der (E := E) (F := H) (fun x => g (f x)) p v
      = der (E := F) (F := H) g (f p) (der (E := E) (F := F) f p v) :=
  congrArg (fun A : E →L[ℝ] H => A v) (mfderiv_comp p hg hf)

theorem der_congr {f g : M → N} {p : M} (h : f =ᶠ[𝓝 p] g) (v : E) :
    der (F := F) f p v = der g p v :=
  congrArg (fun A : E →L[ℝ] F => A v) (h.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)))

theorem der_id (p : M) (v : E) : der (F := E) (fun x : M => x) p v = v :=
  congrArg (fun A : E →L[ℝ] E => A v) (mfderiv_id (I := 𝓘(ℝ, E)) (x := p))

theorem der_eq_fderiv (f : E → F) (x v : E) : der f x v = fderiv ℝ f x v :=
  congrArg (fun A : E →L[ℝ] F => A v) (mfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := x))

variable {φ : OpenPartialHomeomorph M E}

theorem mdifferentiableAt_chart (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M}
    (hp : p ∈ φ.source) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ p :=
  (contMDiffAt_of_mem_maximalAtlas hφ hp).mdifferentiableAt (by simp)

theorem mdifferentiableAt_symm (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {q : E}
    (hq : q ∈ φ.target) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm q :=
  (contMDiffAt_symm_of_mem_maximalAtlas hφ hq).mdifferentiableAt (by simp)

theorem der_symm_der (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M}
    (hp : p ∈ φ.source) (v : E) :
    der (E := E) (F := E) φ.symm (φ p) (der (E := E) (F := E) φ p v) = v := by
  have h1 : (fun x => φ.symm (φ x)) =ᶠ[𝓝 p] fun x => x := by
    filter_upwards [φ.open_source.mem_nhds hp] with y hy using φ.left_inv hy
  rw [← der_comp (mdifferentiableAt_symm hφ (φ.map_source hp)) (mdifferentiableAt_chart hφ hp),
    der_congr h1, der_id]

theorem der_der_symm (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {q : E}
    (hq : q ∈ φ.target) (v : E) :
    der (E := E) (F := E) φ (φ.symm q) (der (E := E) (F := E) φ.symm q v) = v := by
  have h1 : (fun x => φ (φ.symm x)) =ᶠ[𝓝 q] fun x => x := by
    filter_upwards [φ.open_target.mem_nhds hq] with y hy using φ.right_inv hy
  rw [← der_comp (mdifferentiableAt_chart hφ (φ.map_target hq)) (mdifferentiableAt_symm hφ hq),
    der_congr h1, der_id]

end Derivative

section OnManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Definition (tangent lift).** Let `h : Q → Q` be a smooth map. Its tangent lift is the map
`Th : TQ → TQ`, `Th(p, v) = (h(p), dh_p(v))`. -/
@[book "def:symn-tangent-lift"]
noncomputable def tangentLift (h : M → M) (x : TangentBundle 𝓘(ℝ, E) M) :
    TangentBundle 𝓘(ℝ, E) M := tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) h x

/-- The value `L(p, v)` of a Lagrangian. -/
def Lagrangian.val (L : Lagrangian E M) (p : M) (v : E) : ℝ := L.toFun ⟨p, v⟩

/-- The map `h` keeps `L`: `L(h(p), dh_p(v)) = L(p, v)` for all `(p, v)` in `TQ`. -/
def Lagrangian.Keeps (L : Lagrangian E M) (h : M → M) : Prop :=
  ∀ x, L.toFun (tangentLift h x) = L.toFun x

theorem Lagrangian.Keeps.val {L : Lagrangian E M} {h : M → M} (hk : L.Keeps h) (p : M) (v : E) :
    L.val (h p) (der h p v) = L.val p v := hk ⟨p, v⟩

/-- **Definition (symmetry of a Lagrangian system).** A symmetry of the Lagrangian system `(Q, L)`
is a diffeomorphism `h : Q → Q` whose tangent lift keeps `L`. -/
@[book "def:symn-symmetry"]
def Lagrangian.IsSymmetry (L : Lagrangian E M) (h : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) : Prop :=
  L.Keeps h

/-- If `L` depends on `t`, the tangent lift of a symmetry keeps `L` at each time `t`, with the same
map `h`. -/
@[book "def:symn-symmetry"]
def TimeLagrangian.IsSymmetry (L : TimeLagrangian E M) (h : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) : Prop :=
  ∀ t ∈ L.J, ∀ x, L.toFun (tangentLift h x, t) = L.toFun (x, t)

theorem Lagrangian.inChart_eq (L : Lagrangian E M) (φ : OpenPartialHomeomorph M E)
    (z : E × E × ℝ) : L.inChart φ z = L.val (φ.symm z.1) (der φ.symm z.1 z.2.1) := rfl

theorem Lagrangian.inChart_apply (L : Lagrangian E M) {φ : OpenPartialHomeomorph M E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M} (hp : p ∈ φ.source) (v : E) (t : ℝ) :
    L.inChart φ (φ p, der φ p v, t) = L.val p v := by
  rw [L.inChart_eq, φ.left_inv hp, der_symm_der hφ hp]

theorem Lagrangian.contDiffAt_inChart (L : Lagrangian E M) {φ : OpenPartialHomeomorph M E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {q : E} (hq : q ∈ φ.target) (v : E) (t : ℝ) :
    ContDiffAt ℝ ∞ (L.inChart φ) (q, v, t) := by
  have h1 : ContMDiffAt 𝓘(ℝ, E × E × ℝ) 𝓘(ℝ, E).tangent ∞
      (fun z : E × E × ℝ => (⟨z.1, z.2.1⟩ : TangentBundle 𝓘(ℝ, E) E)) (q, v, t) := by
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨contDiffAt_fst.contMDiffAt, ?_⟩
    have h2 : ContMDiffAt 𝓘(ℝ, E × E × ℝ) 𝓘(ℝ, E) ∞ (fun z : E × E × ℝ => z.2.1) (q, v, t) :=
      (contDiff_fst.comp contDiff_snd).contDiffAt.contMDiffAt
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    exact congrArg Prod.snd (trivializationAt_model_space_apply (I := 𝓘(ℝ, E))
      (⟨z.1, z.2.1⟩ : TangentBundle 𝓘(ℝ, E) E) q)
  have h2 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞ (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm)
      (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) E) :=
    ContMDiffAt.contMDiffAt_tangentMap (contMDiffAt_symm_of_mem_maximalAtlas hφ hq) (by simp)
  have h3 := ContMDiffAt.comp (q, v, t) (L.smooth _) (ContMDiffAt.comp (q, v, t) h2 h1)
  exact h3.contDiffAt

/-- The form `∂L/∂v` at the point `(p, v)` of `TQ`. -/
noncomputable def Lagrangian.momentum (L : Lagrangian E M) (p : M) (v : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (L.val p) v

theorem Lagrangian.hasFDerivAt_val (L : Lagrangian E M) {φ : OpenPartialHomeomorph M E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M} (hp : p ∈ φ.source) (v : E) (t : ℝ) :
    HasFDerivAt (L.val p) ((dv (L.inChart φ) (φ p, der φ p v, t)).comp (der φ p)) v := by
  have h1 : L.val p = fun w => L.inChart φ (φ p, der φ p w, t) := by
    funext w
    exact (L.inChart_apply hφ hp w t).symm
  have h2 : HasFDerivAt (fun w : E => (φ p, der (F := E) φ p w, t))
      ((0 : E →L[ℝ] E).prod ((der φ p).prod (0 : E →L[ℝ] ℝ))) v :=
    (hasFDerivAt_const _ _).prodMk ((der φ p).hasFDerivAt.prodMk (hasFDerivAt_const _ _))
  have h3 := HasFDerivAt.comp v (g := L.inChart φ) ((L.contDiffAt_inChart hφ (φ.map_source hp)
    (der φ p v) t).differentiableAt (by simp)).hasFDerivAt h2
  rw [h1]
  exact h3

theorem Lagrangian.momentum_eq (L : Lagrangian E M) {φ : OpenPartialHomeomorph M E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M} (hp : p ∈ φ.source) (v : E) (t : ℝ)
    (w : E) : L.momentum p v w = dv (L.inChart φ) (φ p, der φ p v, t) (der φ p w) := by
  rw [Lagrangian.momentum, (L.hasFDerivAt_val hφ hp v t).fderiv]
  rfl

theorem isMotion_congr {L L' : E × E × ℝ → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hL : ∀ z : E × E × ℝ, z.1 ∈ Ω → L z = L' z) {I : Set ℝ} {q v : ℝ → E} (hq : ∀ t ∈ I, q t ∈ Ω)
    (h : IsMotion L I q v) : IsMotion L' I q v := by
  have h1 : ∀ z : E × E × ℝ, z.1 ∈ Ω → fderiv ℝ L z = fderiv ℝ L' z := fun z hz =>
    Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [(hΩ.preimage continuous_fst).mem_nhds hz] with y hy using hL y hy)
  intro t ht
  obtain ⟨h2, h3, h4⟩ := h t ht
  refine ⟨h2, h3, ?_⟩
  have h5 : dq L' (q t, v t, t) = dq L (q t, v t, t) := by rw [dq, dq, h1 _ (hq t ht)]
  rw [h5]
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [h2.continuousAt.eventually (hΩ.mem_nhds (hq t ht))] with s hs
  rw [dv, dv, h1 _ hs]

/-- **Proposition (a symmetry maps motions to motions).** Let `h` be a symmetry of `(Q, L)` and `γ`
a motion. Then `h ∘ γ` is a motion. -/
@[book "prop:symn-maps-motions"]
theorem Lagrangian.IsSymmetry.isMotionOn {L : Lagrangian E M}
    {h : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} (hs : L.IsSymmetry h) {I : Set ℝ} {γ : ℝ → M}
    (hγ : L.IsMotionOn I γ) : L.IsMotionOn I (fun t => h (γ t)) := by
  refine ⟨h.contMDiff.comp_contMDiffOn hγ.1, fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = h.toHomeomorph.toOpenPartialHomeomorph ≫ₕ φ := ⟨_, rfl⟩
  have hsrc : ∀ p, p ∈ ψ.source ↔ h p ∈ φ.source := fun p => by
    rw [hψ]
    simp
  have htgt : ∀ q, q ∈ ψ.target ↔ q ∈ φ.target := fun q => by
    rw [hψ]
    simp
  have hfun : ∀ p, ψ p = φ (h p) := fun p => by
    rw [hψ]
    rfl
  have hsymm : (ψ.symm : E → M) = fun q => h.symm (φ.symm q) := by
    rw [hψ]
    rfl
  have hmem : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn ψ ?_ ?_
    · intro p hp
      have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun p => φ (h p)) p :=
        ContMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas hφ ((hsrc p).mp hp))
          h.contMDiff.contMDiffAt
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall hfun)).contMDiffWithinAt
    · intro q hq
      rw [hsymm]
      exact (ContMDiffAt.comp q h.symm.contMDiff.contMDiffAt
        (contMDiffAt_symm_of_mem_maximalAtlas hφ ((htgt q).mp hq))).contMDiffWithinAt
  have h1 := hγ.2 ψ hmem
  have hset : I ∩ (fun t => h (γ t)) ⁻¹' φ.source = I ∩ γ ⁻¹' ψ.source := by
    ext t
    exact and_congr_right fun _ => (hsrc (γ t)).symm
  rw [hset]
  simp only [hfun] at h1
  refine isMotion_congr φ.open_target (fun z hz => ?_) (fun t ht => ?_) h1
  · have h2 : ∀ (p : M) (v : E), L.val (h.symm p) (der h.symm p v) = L.val p v := fun p v => by
      have h3 : (fun x => h (h.symm x)) = fun x => x := funext h.apply_symm_apply
      have h4 : der (E := E) (F := E) h (h.symm p) (der (E := E) (F := E) h.symm p v) = v := by
        rw [← der_comp (h.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
          (h.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)), h3, der_id]
      have h5 := Lagrangian.Keeps.val hs (h.symm p) (der h.symm p v)
      rw [h4, h.apply_symm_apply] at h5
      exact h5.symm
    rw [L.inChart_eq, L.inChart_eq, hsymm, der_comp
      (h.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (mdifferentiableAt_symm hφ hz)]
    exact h2 _ _
  · exact φ.map_source ((hsrc _).mp ht.2)

/-- **Proposition (symmetries of a natural system).** Let `L(p, v) = ½ |v|² - U(p)` be a natural
mechanical system. A diffeomorphism `h` of `Q` is a symmetry exactly when it is an isometry of the
metric `g` and `U ∘ h = U`. -/
@[book "prop:symn-natural"]
theorem Lagrangian.isSymmetry_iff_of_isNatural {L : Lagrangian E M}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)}
    {U : M → ℝ} (hL : L.IsNatural g U) (h : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    L.IsSymmetry h ↔ (∀ (p : M) (v w : TangentSpace 𝓘(ℝ, E) p),
      g.inner (h p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h p v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h p w)
        = g.inner p v w) ∧ ∀ p, U (h p) = U p := by
  have hkey : ∀ (p : M) (v : TangentSpace 𝓘(ℝ, E) p), L.toFun (tangentLift h ⟨p, v⟩)
      = 1 / 2 * g.inner (h p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h p v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h p v)
        - U (h p) := fun p v => hL.2 (h p) _
  constructor
  · intro hs
    have hU : ∀ p, U (h p) = U p := fun p => by
      have h1 := hs ⟨p, 0⟩
      rw [hkey, hL.2, map_zero, map_zero, map_zero] at h1
      linarith
    have hq : ∀ (p : M) (v : TangentSpace 𝓘(ℝ, E) p), g.inner (h p)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h p v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h p v) = g.inner p v v :=
      fun p v => by
        have h1 := hs ⟨p, v⟩
        rw [hkey, hL.2, hU] at h1
        linarith
    refine ⟨fun p v w => ?_, hU⟩
    have h1 := hq p (v + w)
    rw [map_add, map_add, map_add, map_add, add_apply, add_apply, map_add, add_apply, add_apply,
      hq p v, hq p w, g.symm (h p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h p w), g.symm p w v] at h1
    linarith
  · rintro ⟨h1, h2⟩ ⟨p, v⟩
    rw [hkey, hL.2, h1, h2]

/-! ### Noether's theorem on a manifold -/

/-- The maps `k(s, ·)` start with the identity and keep `L` for small `s`. A one-parameter group of
symmetries is such a family, and so is the local flow of a vector field that keeps `L`. -/
structure Lagrangian.KeepsFamily (L : Lagrangian E M) (k : ℝ × M → M) : Prop where
  smooth : ∀ p, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ k (0, p)
  zero : ∀ p, k (0, p) = p
  keeps : ∀ (p : M) (v : E), ∀ᶠ s in 𝓝 (0 : ℝ),
    L.val (k (s, p)) (der (fun x => k (s, x)) p v) = L.val p v

/-- The generator `X(p) = d/ds h_s(p)` at `s = 0` of a family of maps. -/
noncomputable def generator (k : ℝ × M → M) (p : M) : E := der (E := ℝ) (fun s => k (s, p)) 0 1

/-- The family of maps in a chart. -/
def chartFamily (φ : OpenPartialHomeomorph M E) (k : ℝ × M → M) (z : ℝ × E) : E :=
  φ (k (z.1, φ.symm z.2))

/-- The generator in a chart. -/
noncomputable def chartField (φ : OpenPartialHomeomorph M E) (k : ℝ × M → M) (q : E) : E :=
  fderiv ℝ (chartFamily φ k) (0, q) (1, 0)

section Family

variable {L : Lagrangian E M} {k : ℝ × M → M} {φ : OpenPartialHomeomorph M E}

theorem contDiffAt_chartFamily (hk : L.KeepsFamily k)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {q : E} (hq : q ∈ φ.target) :
    ContDiffAt ℝ ∞ (chartFamily φ k) (0, q) := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (fun z : ℝ × E => φ.symm z.2) (0, q) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (0, q) (g := φ.symm) (f := fun z : ℝ × E => z.2)
      (contMDiffAt_symm_of_mem_maximalAtlas hφ hq) contDiffAt_snd.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun z : ℝ × E => (z.1, φ.symm z.2)) (0, q) :=
    ContMDiffAt.prodMk contDiffAt_fst.contMDiffAt h1
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (fun z : ℝ × E => k (z.1, φ.symm z.2)) (0, q) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (0, q) (g := k)
      (f := fun z : ℝ × E => (z.1, φ.symm z.2)) (hk.smooth _) h2
  have h4 : k (0, φ.symm q) ∈ φ.source := by
    rw [hk.zero]
    exact φ.map_target hq
  have h5 : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (chartFamily φ k) (0, q) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (0, q) (g := φ)
      (f := fun z : ℝ × E => k (z.1, φ.symm z.2)) (contMDiffAt_of_mem_maximalAtlas hφ h4) h3
  exact h5.contDiffAt

theorem contDiffOn_chartField (hk : L.KeepsFamily k)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) :
    ContDiffOn ℝ ∞ (chartField φ k) φ.target := fun q hq => by
  have h1 : ContDiffAt ℝ ∞ (fun y : E => fderiv ℝ (chartFamily φ k) (0, y)) q :=
    ContDiffAt.comp q (g := fderiv ℝ (chartFamily φ k)) (f := fun y : E => ((0 : ℝ), y))
      ((contDiffAt_chartFamily hk hφ hq).fderiv_right (m := ∞) (by simp))
      (contDiff_const.prodMk contDiff_id).contDiffAt
  exact (h1.clm_apply contDiffAt_const).contDiffWithinAt

theorem chartField_apply (hk : L.KeepsFamily k) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {p : M} (hp : p ∈ φ.source) : chartField φ k (φ p)
      = der (E := E) (F := E) φ p (generator (E := E) k p) := by
  have h1 := hasDerivAt_slice (κ := chartFamily φ k) (s := 0) (q := φ p)
    ((contDiffAt_chartFamily hk hφ (φ.map_source hp)).differentiableAt (by simp))
  have h2 : (fun r => chartFamily φ k (r, φ p)) = fun r => φ (k (r, p)) := by
    funext r
    rw [chartFamily, φ.left_inv hp]
  rw [h2] at h1
  have h3 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => k (s, p)) 0 := by
    have h4 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s : ℝ => k (s, p)) 0 :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (0 : ℝ) (g := k)
        (f := fun s : ℝ => (s, p)) (hk.smooth p) (contMDiffAt_id.prodMk contMDiffAt_const)
    exact h4.mdifferentiableAt (by simp)
  have h5 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (k (0, p)) := by
    rw [hk.zero]
    exact mdifferentiableAt_chart hφ hp
  have h6 := der_comp (H := E) (g := φ) (f := fun s : ℝ => k (s, p)) h5 h3 (1 : ℝ)
  rw [der_eq_fderiv, h1.hasFDerivAt.fderiv, hk.zero] at h6
  rw [generator, ← h6]
  change chartField φ k (φ p) = (1 : ℝ) • chartField φ k (φ p)
  rw [one_smul]

theorem keepsL_chart (hk : L.KeepsFamily k) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) :
    KeepsL (L.inChart φ) (chartField φ k) φ.target := by
  intro q hq v t
  have hκ := contDiffAt_chartFamily hk hφ hq
  have hid : ∀ᶠ y in 𝓝 q, chartFamily φ k (0, y) = y := by
    filter_upwards [φ.open_target.mem_nhds hq] with y hy
    rw [chartFamily, hk.zero, φ.right_inv hy]
  have hq0 : chartFamily φ k (0, q) = q := hid.self_of_nhds
  have h1 := hasDerivAt_lift (L := L.inChart φ) (κ := chartFamily φ k) (s := 0) (q := q) (v := v)
    (t := t) (hκ.of_le ENat.LEInfty.out) (by
      rw [hq0]
      exact (L.contDiffAt_inChart hφ hq _ t).differentiableAt (by simp))
  rw [fderiv_eq_of_id hid v, hq0] at h1
  refine h1.unique ((hasDerivAt_const (0 : ℝ) (L.inChart φ (q, v, t))).congr_of_eventuallyEq ?_)
  have hp : φ.symm q ∈ φ.source := φ.map_target hq
  have h2 : ∀ᶠ z in 𝓝 ((0 : ℝ), φ.symm q), k z ∈ φ.source :=
    (hk.smooth (φ.symm q)).continuousAt.eventually (φ.open_source.mem_nhds (by rwa [hk.zero]))
  have h3 : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ (chartFamily φ k) (r, q) := by
    have h4 : ContinuousAt (fun r : ℝ => (r, q)) 0 := by fun_prop
    exact h4.eventually (((hκ.of_le (m := 1) ENat.LEInfty.out).eventually (by simp)).mono
      fun y hy => hy.differentiableAt (by simp))
  filter_upwards [hk.keeps (φ.symm q) (der φ.symm q v), h2.curry_nhds, h3] with r h4 h5 h6
  have h7 : DifferentiableAt ℝ (fun y => chartFamily φ k (r, y)) q :=
    DifferentiableAt.comp q (g := chartFamily φ k) h6
      (hasFDerivAt_prodMk_right r q).differentiableAt
  have h8 : k (r, φ.symm q) ∈ φ.source := h5.self_of_nhds
  have h9 : (fun x => k (r, x)) =ᶠ[𝓝 (φ.symm q)]
      fun x => φ.symm (chartFamily φ k (r, φ x)) := by
    filter_upwards [h5, φ.open_source.mem_nhds hp] with x h10 h11
    rw [chartFamily, φ.left_inv h11, φ.left_inv h10]
  have h12 : chartFamily φ k (r, q) ∈ φ.target := φ.map_source h8
  have h13 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => chartFamily φ k (r, y))
      (φ (φ.symm q)) := by
    rw [φ.right_inv hq]
    exact h7.mdifferentiableAt
  have h14 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (chartFamily φ k (r, φ (φ.symm q))) := by
    rw [φ.right_inv hq]
    exact mdifferentiableAt_symm hφ h12
  have h15 : der (E := E) (F := E) (fun x => k (r, x)) (φ.symm q)
        (der (E := E) (F := E) φ.symm q v)
      = der (E := E) (F := E) φ.symm (chartFamily φ k (r, q))
        (fderiv ℝ (fun y => chartFamily φ k (r, y)) q v) := by
    rw [der_congr h9, der_comp (g := φ.symm) (f := fun x => chartFamily φ k (r, φ x)) h14
      (MDifferentiableAt.comp (φ.symm q) (g := fun y => chartFamily φ k (r, y)) (f := φ) h13
        (mdifferentiableAt_chart hφ hp)),
      der_comp (g := fun y => chartFamily φ k (r, y)) (f := φ) h13 (mdifferentiableAt_chart hφ hp),
      der_der_symm hφ hq, φ.right_inv hq, der_eq_fderiv]
  rw [h15] at h4
  change L.val (φ.symm (chartFamily φ k (r, q))) (der φ.symm (chartFamily φ k (r, q))
    (fderiv ℝ (fun y => chartFamily φ k (r, y)) q v)) = L.val (φ.symm q) (der φ.symm q v)
  rw [← h4, chartFamily, φ.left_inv h8]

end Family

/-- **Definition (Noether integral).** The function `I_X(p, v) = ⟨∂L/∂v(p, v), X(p)⟩` on `TQ`. -/
@[book "def:symn-noether-integral"]
noncomputable def Lagrangian.noetherIntegral (L : Lagrangian E M) (X : M → E) (p : M) (v : E) : ℝ :=
  L.momentum p v (X p)

/-- The velocity `γ'(t)` of a curve in the manifold. -/
noncomputable def velocity (γ : ℝ → M) (t : ℝ) : E := der (E := ℝ) γ t 1

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem der_velocity {φ : OpenPartialHomeomorph M E} {γ : ℝ → M} {t : ℝ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : γ t ∈ φ.source)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) :
    der (E := E) (F := E) φ (γ t) (velocity (E := E) γ t) = deriv (fun s => φ (γ s)) t := by
  rw [velocity, ← der_comp (mdifferentiableAt_chart hφ hp) hγ, der_eq_fderiv]
  rfl

theorem Lagrangian.noetherIntegral_eq {L : Lagrangian E M} {k : ℝ × M → M}
    {φ : OpenPartialHomeomorph M E} (hk : L.KeepsFamily k)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M} (hp : p ∈ φ.source) (v : E) (t : ℝ) :
    L.noetherIntegral (generator k) p v
      = Math3.C8.noetherIntegral (L.inChart φ) (chartField φ k) (φ p, der φ p v, t) := by
  rw [Lagrangian.noetherIntegral, L.momentum_eq hφ hp v t, ← chartField_apply hk hφ hp]
  rfl

/-- **Theorem (Noether's theorem), on the manifold.** Let `h_s` be a one-parameter group of
symmetries of `(Q, L)` with the generator `X`. Then `I_X` is constant along each motion. The same is
true if `h_s` is only the local flow of a field `X` that keeps `L`. If the matrix `W` is invertible,
then `I_X` is a first integral of the field `Z` of the motions, that is `DI_X · Z = 0` in each
chart. -/
@[book "thm:symn-noether"]
theorem Lagrangian.noether [CompleteSpace E] {L : Lagrangian E M} {k : ℝ × M → M}
    (hk : L.KeepsFamily k) :
    (∀ (I : Set ℝ) (γ : ℝ → M), IsOpen I → IsPreconnected I → L.IsMotionOn I γ →
      ∀ s ∈ I, ∀ t ∈ I, L.noetherIntegral (generator k) (γ s) (velocity γ s)
        = L.noetherIntegral (generator k) (γ t) (velocity γ t)) ∧
    ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M,
      (∀ q ∈ φ.target, ∀ v, (hessV (L.inChart φ) (q, v, 0)).IsInvertible) →
      ∀ y ∈ φ.target ×ˢ (univ : Set E), fderiv ℝ (fun y : E × E =>
        L.noetherIntegral (generator k) (φ.symm y.1) (der φ.symm y.1 y.2)) y
          (motionField (fun y => L.inChart φ (y.1, y.2, 0)) y) = 0 := by
  refine ⟨fun I γ hI hc hγ s hs t ht => ?_, fun φ hφ hW y hy => ?_⟩
  · refine eq_of_hasDerivAt_zero hI hc
      (f := fun r => L.noetherIntegral (generator k) (γ r) (velocity γ r)) (fun r hr => ?_) hs ht
    have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (γ r)
    have hp : γ r ∈ (chartAt E (γ r)).source := mem_chart_source E (γ r)
    have hd : ∀ s ∈ I, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ s := fun s hs =>
      hγ.1.contMDiffAt (hI.mem_nhds hs)
    have h1 := noether_deriv (hγ.2 _ hφ) (X := chartField (chartAt E (γ r)) k) ⟨hr, hp⟩
      (((contDiffOn_chartField hk hφ).contDiffAt ((chartAt E (γ r)).open_target.mem_nhds
        ((chartAt E (γ r)).map_source hp))).differentiableAt (by simp))
    rw [keepsL_chart hk hφ _ ((chartAt E (γ r)).map_source hp)] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hI.mem_nhds hr, (hd r hr).continuousAt.eventually
      ((chartAt E (γ r)).open_source.mem_nhds hp)] with s h2 h3
    rw [L.noetherIntegral_eq hk hφ h3 _ s,
      der_velocity hφ h3 ((hd s h2).mdifferentiableAt (by simp))]
  · have h1 : ContDiffOn ℝ ∞ (fun y : E × E => L.inChart φ (y.1, y.2, 0))
        (φ.target ×ˢ (univ : Set E)) := fun y hy =>
      (ContDiffAt.comp y (g := L.inChart φ) (f := fun y : E × E => ((y.1, y.2, 0) : E × E × ℝ))
        (L.contDiffAt_inChart hφ hy.1 y.2 0)
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt).contDiffWithinAt
    have h2 := (Math3.C8.noether φ.open_target (contDiffOn_chartField hk hφ)).2.2
      (fun y : E × E => L.inChart φ (y.1, y.2, 0)) h1 hW (keepsL_chart hk hφ) y hy
    refine Eq.trans (congrArg (fun A : E × E →L[ℝ] ℝ => A _) (Filter.EventuallyEq.fderiv_eq ?_)) h2
    filter_upwards [(φ.open_target.preimage continuous_fst).mem_nhds hy.1] with x hx
    rw [L.noetherIntegral_eq hk hφ (φ.map_target hx) _ 0, der_der_symm hφ hx, φ.right_inv hx]
    rfl

end OnManifold

/-! ### The momentum map -/

section MomentumMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {𝔤 : Type*} [NormedAddCommGroup 𝔤]
  [NormedSpace ℝ 𝔤] (G : Type*) [TopologicalSpace G] [ChartedSpace 𝔤 G] [Group G]
  [LieGroup 𝓘(ℝ, 𝔤) ∞ G] [MulAction G M] [ContMDiffSMul 𝓘(ℝ, 𝔤) 𝓘(ℝ, E) ∞ G M]

/-- The value `ξ_Q(p)` of the infinitesimal generator, as a linear map of `ξ`. It is the derivative
of `g ↦ g · p` at the unit element. -/
noncomputable def infGen (p : M) : 𝔤 →L[ℝ] E := der (fun g : G => g • p) 1

/-- **Definition (momentum map).** The momentum map of the action is the map `J : TQ → 𝔤*` with
`⟨J(p, v), ξ⟩ = ⟨∂L/∂v(p, v), ξ_Q(p)⟩`. In Lean `𝔤` is the model space of `G`, which is the tangent
space at the unit element. -/
@[book "def:symn-momentum-map"]
noncomputable def Lagrangian.momentumMap (L : Lagrangian E M) (p : M) (v : E) : 𝔤 →L[ℝ] ℝ :=
  (L.momentum p v).comp (infGen G p)

variable {G}

omit [MulAction G M] [ContMDiffSMul 𝓘(ℝ, 𝔤) 𝓘(ℝ, E) ∞ G M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [ChartedSpace E M] [TopologicalSpace M] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem exists_curve_one (ξ : 𝔤) : ∃ c : ℝ → G, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔤) ∞ c 0 ∧ c 0 = 1 ∧
    der (E := ℝ) c 0 1 = ξ := by
  have : IsManifold 𝓘(ℝ, 𝔤) ∞ G := LieGroup.toContMDiffMul.toIsManifold
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = chartAt 𝔤 (1 : G) := ⟨_, rfl⟩
  have hφ : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, 𝔤) ∞ G := hχ ▸ IsManifold.chart_mem_maximalAtlas 1
  have hp : (1 : G) ∈ χ.source := hχ ▸ mem_chart_source 𝔤 (1 : G)
  have h0 : χ 1 + (0 : ℝ) • der (F := 𝔤) χ (1 : G) ξ = χ 1 := by rw [zero_smul, add_zero]
  have hl : HasDerivAt (fun s : ℝ => χ 1 + s • der (F := 𝔤) χ (1 : G) ξ) (der χ (1 : G) ξ) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (der (F := 𝔤) χ (1 : G) ξ)).const_add (χ 1)
    rwa [one_smul] at h1
  have h2 : ContMDiffAt 𝓘(ℝ, 𝔤) 𝓘(ℝ, 𝔤) ∞ χ.symm
      (χ 1 + (0 : ℝ) • der (F := 𝔤) χ (1 : G) ξ) := by
    rw [h0]
    exact contMDiffAt_symm_of_mem_maximalAtlas hφ (χ.map_source hp)
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔤) ∞
      (fun s : ℝ => χ 1 + s • der (F := 𝔤) χ (1 : G) ξ) 0 :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt.contMDiffAt
  refine ⟨fun s => χ.symm (χ 1 + s • der (F := 𝔤) χ (1 : G) ξ),
    ContMDiffAt.comp (0 : ℝ) h2 h3, ?_, ?_⟩
  · change χ.symm (χ 1 + (0 : ℝ) • der (F := 𝔤) χ (1 : G) ξ) = 1
    rw [h0, χ.left_inv hp]
  · rw [der_comp (g := χ.symm) (f := fun s : ℝ => χ 1 + s • der (F := 𝔤) χ (1 : G) ξ)
      (h2.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp)), der_eq_fderiv,
      hl.hasFDerivAt.fderiv, h0]
    change der (E := 𝔤) (F := 𝔤) χ.symm (χ 1) ((1 : ℝ) • der (F := 𝔤) χ (1 : G) ξ) = ξ
    rw [one_smul, der_symm_der hφ hp]

/-- For each `ξ` in `𝔤` there is a family of maps `p ↦ c(s) · p` whose generator is `ξ_Q`. -/
theorem exists_family {L : Lagrangian E M} (hG : ∀ g : G, L.Keeps fun p => g • p) (ξ : 𝔤) :
    ∃ k : ℝ × M → M, L.KeepsFamily k ∧
      ∀ p, generator (E := E) k p = infGen (E := E) (𝔤 := 𝔤) G p ξ := by
  obtain ⟨c, hc, h0, hd⟩ := exists_curve_one (G := G) ξ
  have hsm : ∀ p : M, ContMDiffAt 𝓘(ℝ, 𝔤) 𝓘(ℝ, E) ∞ (fun g : G => g • p) (c 0) := fun p =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, 𝔤).prod 𝓘(ℝ, E)) (c 0) (g := fun z : G × M => z.1 • z.2)
      (f := fun g : G => (g, p)) (contMDiff_smul (I := 𝓘(ℝ, 𝔤)) (I' := 𝓘(ℝ, E))).contMDiffAt
      (contMDiffAt_id.prodMk contMDiffAt_const)
  refine ⟨fun z => c z.1 • z.2, ⟨fun p => ?_, fun p => ?_, fun p v => ?_⟩, fun p => ?_⟩
  · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, 𝔤) ∞ (fun z : ℝ × M => c z.1) (0, p) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) (0, p) (g := c) (f := fun z : ℝ × M => z.1) hc
        contMDiffAt_fst
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, 𝔤).prod 𝓘(ℝ, E)) (0, p) (g := fun z : G × M => z.1 • z.2)
      (f := fun z : ℝ × M => (c z.1, z.2))
      (contMDiff_smul (I := 𝓘(ℝ, 𝔤)) (I' := 𝓘(ℝ, E))).contMDiffAt (h1.prodMk contMDiffAt_snd)
  · change c 0 • p = p
    rw [h0, one_smul]
  · exact Eventually.of_forall fun s => (hG (c s)).val p v
  · have h1 := der_comp (H := E) (g := fun g : G => g • p) (f := c)
      ((hsm p).mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)) (1 : ℝ)
    rw [hd, h0] at h1
    exact h1

/-- **Theorem (the momentum map is constant on motions).** Let `G` act on `Q` and keep `L`. Then `J`
is constant along each motion of `(Q, L)`. If the matrix `W` is invertible, each component of `J` is
a first integral. In Lean the components are the functions `⟨J, ξ⟩`, and the second part is stated
in each chart. -/
@[book "thm:symn-momentum-map"]
theorem Lagrangian.momentumMap_constant [CompleteSpace E] {L : Lagrangian E M}
    (hG : ∀ g : G, L.Keeps fun p => g • p) :
    (∀ (I : Set ℝ) (γ : ℝ → M), IsOpen I → IsPreconnected I → L.IsMotionOn I γ →
      ∀ s ∈ I, ∀ t ∈ I,
        L.momentumMap (𝔤 := 𝔤) G (γ s) (velocity γ s)
          = L.momentumMap (𝔤 := 𝔤) G (γ t) (velocity γ t)) ∧
    ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M,
      (∀ q ∈ φ.target, ∀ v, (hessV (L.inChart φ) (q, v, 0)).IsInvertible) →
      ∀ ξ : 𝔤, ∀ y ∈ φ.target ×ˢ (univ : Set E), fderiv ℝ (fun y : E × E =>
        L.momentumMap (𝔤 := 𝔤) G (φ.symm y.1) (der φ.symm y.1 y.2) ξ) y
          (motionField (fun y => L.inChart φ (y.1, y.2, 0)) y) = 0 := by
  have hJ : ∀ (ξ : 𝔤) (k : ℝ × M → M),
      (∀ p, generator (E := E) k p = infGen (E := E) (𝔤 := 𝔤) G p ξ) → ∀ (p : M) (v : E),
      L.momentumMap (𝔤 := 𝔤) G p v ξ = L.noetherIntegral (generator k) p v := fun ξ k hk p v => by
    rw [Lagrangian.noetherIntegral, hk]
    rfl
  refine ⟨fun I γ hI hc hγ s hs t ht => ?_, fun φ hφ hW ξ y hy => ?_⟩
  · ext ξ
    obtain ⟨k, hk, hgen⟩ := exists_family hG ξ
    rw [hJ ξ k hgen, hJ ξ k hgen]
    exact (L.noether hk).1 I γ hI hc hγ s hs t ht
  · obtain ⟨k, hk, hgen⟩ := exists_family hG ξ
    simp only [hJ ξ k hgen]
    exact (L.noether hk).2 φ hφ hW y hy

/-- The adjoint map `Ad_g`, the derivative of `a ↦ g a g⁻¹` at the unit element. -/
noncomputable def adjointMap (g : G) : 𝔤 →L[ℝ] 𝔤 := der (fun a : G => g * a * g⁻¹) 1

omit [MulAction G M] [ContMDiffSMul 𝓘(ℝ, 𝔤) 𝓘(ℝ, E) ∞ G M] in
theorem Lagrangian.momentum_keeps {L : Lagrangian E M} {h : M → M} (hk : L.Keeps h) (p : M)
    (v w : E) : L.momentum (h p) (der h p v) (der h p w) = L.momentum p v w := by
  have h1 : L.val p = fun w => L.val (h p) (der h p w) := by
    funext w
    exact (hk.val p w).symm
  have h2 := HasFDerivAt.comp v (g := L.val (h p)) (L.hasFDerivAt_val
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (h p)) (mem_chart_source E (h p))
    (der h p v) 0).differentiableAt.hasFDerivAt (der (F := E) h p).hasFDerivAt
  have h3 : HasFDerivAt (L.val p) ((L.momentum (h p) (der h p v)).comp (der h p)) v := by
    rw [h1]
    exact h2
  rw [Lagrangian.momentum, Lagrangian.momentum, h3.fderiv]
  rfl

/-- **Proposition (the momentum map follows the action).** Let `G` act on `Q` and keep `L`, and let
`g · (p, v)` be the tangent lift of `p ↦ g · p`. Then `⟨J(g · (p, v)), ξ⟩ = ⟨J(p, v), Ad_{g⁻¹} ξ⟩`.
-/
@[book "prop:symn-equivariance"]
theorem Lagrangian.momentumMap_equivariant {L : Lagrangian E M}
    (hG : ∀ g : G, L.Keeps fun p => g • p) (g : G) (p : M) (v : E) (ξ : 𝔤) :
    L.momentumMap (𝔤 := 𝔤) G (g • p) (der (fun x : M => g • x) p v) ξ
      = L.momentumMap (𝔤 := 𝔤) G p v (adjointMap (𝔤 := 𝔤) g⁻¹ ξ) := by
  have hsm : ∀ (a : G) (p : M),
      MDifferentiableAt 𝓘(ℝ, 𝔤) 𝓘(ℝ, E) (fun g : G => g • p) a := fun a p => by
    have h : ContMDiffAt 𝓘(ℝ, 𝔤) 𝓘(ℝ, E) ∞ (fun g : G => g • p) a :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, 𝔤).prod 𝓘(ℝ, E)) a (g := fun z : G × M => z.1 • z.2)
        (f := fun g : G => (g, p)) (contMDiff_smul (I := 𝓘(ℝ, 𝔤)) (I' := 𝓘(ℝ, E))).contMDiffAt
        (contMDiffAt_id.prodMk contMDiffAt_const)
    exact h.mdifferentiableAt (by simp)
  have hsg : ∀ p : M, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : M => g • x) p := fun p => by
    have h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : M => g • x) p :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, 𝔤).prod 𝓘(ℝ, E)) p (g := fun z : G × M => z.1 • z.2)
        (f := fun x : M => (g, x)) (contMDiff_smul (I := 𝓘(ℝ, 𝔤)) (I' := 𝓘(ℝ, E))).contMDiffAt
        (contMDiffAt_const.prodMk contMDiffAt_id)
    exact h.mdifferentiableAt (by simp)
  have hcj : MDifferentiableAt 𝓘(ℝ, 𝔤) 𝓘(ℝ, 𝔤) (fun a : G => g⁻¹ * a * g⁻¹⁻¹) 1 :=
    ((contMDiffAt_const.mul contMDiffAt_id).mul contMDiffAt_const : ContMDiffAt 𝓘(ℝ, 𝔤) 𝓘(ℝ, 𝔤) ∞
      (fun a : G => g⁻¹ * a * g⁻¹⁻¹) 1).mdifferentiableAt (by simp)
  have h1 : (fun a : G => a • (g • p)) = fun a : G => g • ((g⁻¹ * a * g⁻¹⁻¹) • p) := by
    funext a
    rw [smul_smul, smul_smul]
    group
  have h2 : infGen (E := E) (𝔤 := 𝔤) G (g • p) ξ = der (E := E) (F := E) (fun x : M => g • x) p
      (infGen (E := E) (𝔤 := 𝔤) G p (adjointMap (𝔤 := 𝔤) g⁻¹ ξ)) := by
    rw [infGen, h1, der_comp (g := fun x : M => g • x)
      (f := fun a : G => (g⁻¹ * a * g⁻¹⁻¹) • p) (hsg _)
      (MDifferentiableAt.comp (1 : G) (g := fun a : G => a • p) (hsm _ p) hcj),
      der_comp (g := fun a : G => a • p) (f := fun a : G => g⁻¹ * a * g⁻¹⁻¹) (hsm _ p) hcj]
    have h3 : g⁻¹ * 1 * g⁻¹⁻¹ = 1 := by group
    rw [h3, one_smul]
    rfl
  change L.momentum (g • p) (der (fun x : M => g • x) p v)
      (infGen (E := E) (𝔤 := 𝔤) G (g • p) ξ)
    = L.momentum p v (infGen (E := E) (𝔤 := 𝔤) G p (adjointMap (𝔤 := 𝔤) g⁻¹ ξ))
  rw [h2]
  exact L.momentum_keeps (hG g) p v _

end MomentumMap

/-! ### The Lagrangian of `N` points -/

section Points

variable {ι : Type*} [Fintype ι]

/-- The mass form `(u, w) ↦ ∑ m_i u_i · w_i` of the space `(ℝ³)ᴺ`. -/
noncomputable def massForm (m : ι → ℝ) : (ι → E3) →L[ℝ] (ι → E3) →L[ℝ] ℝ :=
  ∑ i, m i • ((ContinuousLinearMap.compL ℝ (ι → E3) E3 ℝ).flip (ContinuousLinearMap.proj i)).comp
    (ip.comp (ContinuousLinearMap.proj i))

theorem massForm_apply (m : ι → ℝ) (u w : ι → E3) :
    massForm m u w = ∑ i, m i * ⟪u i, w i⟫_ℝ := by
  rw [massForm, sum_apply, sum_apply]
  rfl

theorem massForm_symm (m : ι → ℝ) (u w : ι → E3) : massForm m u w = massForm m w u := by
  rw [massForm_apply, massForm_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]

/-- The Lagrangian `L = ½ ∑ m_i |v_i|² - U(x)` of `N` points in space. -/
noncomputable def pointsL (m : ι → ℝ) (U : (ι → E3) → ℝ) (z : (ι → E3) × (ι → E3) × ℝ) : ℝ :=
  kineticEnergy m z.2.1 - U z.1

theorem kineticEnergy_eq (m : ι → ℝ) (v : ι → E3) :
    kineticEnergy m v = 1 / 2 * massForm m v v := by
  rw [massForm_apply, kineticEnergy]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_self_eq_norm_sq]

theorem pointsL_eq (m : ι → ℝ) (U : (ι → E3) → ℝ) :
    pointsL m U = mechL (fun _ => massForm m) (fun _ => 0) (fun p => U p.1) := by
  funext z
  change kineticEnergy m z.2.1 - U z.1 = 1 / 2 * massForm m z.2.1 z.2.1 + 0 - U z.1
  rw [kineticEnergy_eq, add_zero]

variable {m : ι → ℝ} {U : (ι → E3) → ℝ}

theorem dv_pointsL {x : ι → E3} (hU : DifferentiableAt ℝ U x) (v w : ι → E3) (t : ℝ) :
    dv (pointsL m U) (x, v, t) w = ∑ i, m i * ⟪v i, w i⟫_ℝ := by
  have h1 : DifferentiableAt ℝ (fun p : (ι → E3) × ℝ => U p.1) (x, t) :=
    DifferentiableAt.comp (x, t) (g := U) hU differentiableAt_fst
  rw [pointsL_eq, dv_mechL (fun _ => massForm_symm m) v (differentiableAt_const _)
    (differentiableAt_const _) h1, add_apply, massForm_apply, zero_apply, add_zero]

theorem dq_pointsL {x : ι → E3} (hU : DifferentiableAt ℝ U x) (v w : ι → E3) (t : ℝ) :
    dq (pointsL m U) (x, v, t) w = -fderiv ℝ U x w := by
  have h1 : DifferentiableAt ℝ (fun p : (ι → E3) × ℝ => U p.1) (x, t) :=
    DifferentiableAt.comp (x, t) (g := U) hU differentiableAt_fst
  rw [pointsL_eq, dq_mechL v (differentiableAt_const _) (differentiableAt_const _) h1,
    fderiv_comp_fst t hU, fderiv_const_apply, fderiv_const_apply]
  simp only [zero_apply]
  ring

theorem HasPotential.differentiableAt [DecidableEq ι] {G : (ι → E3) → ι → E3} {Q : Set (ι → E3)}
    (hU : HasPotential U G Q) {x : ι → E3} (hx : x ∈ Q) : DifferentiableAt ℝ U x := by
  obtain ⟨U', h1, -⟩ := hU x hx
  exact h1.differentiableAt

theorem HasPotential.fderiv_apply [DecidableEq ι] {G : (ι → E3) → ι → E3} {Q : Set (ι → E3)}
    (hU : HasPotential U G Q) {x : ι → E3} (hx : x ∈ Q) (w : ι → E3) :
    fderiv ℝ U x w = -∑ i, ⟪G x i, w i⟫_ℝ := by
  obtain ⟨U', h1, h2⟩ := hU x hx
  rw [h1.fderiv]
  exact potential_apply h2 w

/-- Each differentiable function `U` is the potential energy of the forces `F_i = -∂U/∂x_i`. -/
theorem exists_hasPotential [DecidableEq ι] {Q : Set (ι → E3)}
    (hU : ∀ x ∈ Q, DifferentiableAt ℝ U x) : ∃ G : (ι → E3) → ι → E3, HasPotential U G Q := by
  refine ⟨fun x i => -WithLp.toLp 2 fun j => fderiv ℝ U x (Pi.single i (e3 j)), fun x hx =>
    ⟨fderiv ℝ U x, (hU x hx).hasFDerivAt, fun i w => ?_⟩⟩
  have h1 : w = w 0 • e3 0 + w 1 • e3 1 + w 2 • e3 2 := by
    refine ext3 ?_ ?_ ?_ <;> simp
  have h2 : (Pi.single i w : ι → E3) = w 0 • (Pi.single i (e3 0) : ι → E3)
      + w 1 • (Pi.single i (e3 1) : ι → E3) + w 2 • (Pi.single i (e3 2) : ι → E3) := by
    rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add, ← Pi.single_add,
      ← h1]
  rw [h2, map_add, map_add, map_smul, map_smul, map_smul, inner_neg_left, neg_neg, inner3]
  simp only [smul_eq_mul]
  ring

/-- The motions of the Lagrangian of `N` points satisfy the law of Newton. -/
theorem newtonMotion_of_isMotion [DecidableEq ι] {G : (ι → E3) → ι → E3} {Q : Set (ι → E3)}
    (hQ : IsOpen Q) (hU : HasPotential U G Q) {I : Set ℝ} {x v : ℝ → ι → E3}
    (hx : ∀ t ∈ I, x t ∈ Q) (h : IsMotion (pointsL m U) I x v) :
    NewtonMotion m {p | p.1 ∈ Q} (fun p => G p.1) I x v where
  mem := hx
  dx t ht i := hasDerivAt_pi.mp (h t ht).1 i
  dv t ht i := by
    rw [hasDerivAt3]
    intro j
    have h1 := hasDerivAt_form (h t ht).2.2 (Pi.single i (e3 j))
    rw [dq_pointsL (hU.differentiableAt (hx t ht)), hU.fderiv_apply (hx t ht), neg_neg] at h1
    have h2 : ∀ u : ι → E3, ∑ k, ⟪u k, (Pi.single i (e3 j) : ι → E3) k⟫_ℝ = u i j := by
      intro u
      rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, inner_zero_right])
        (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same,
        EuclideanSpace.inner_single_right, one_mul]
      exact conj_trivial _
    rw [h2] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(h t ht).1.continuousAt.eventually (hQ.mem_nhds (hx t ht))] with s hs
    rw [dv_pointsL (hU.differentiableAt hs)]
    have h3 := h2 fun k => m k • v s k
    simp only [inner_smul_left, conj_trivial] at h3
    exact h3.symm

/-! ### Rotations and the angular momentum -/

/-- The angular momentum `M = ∑ m_i x_i × v_i` of `N` points. -/
noncomputable def totalAngularMomentum (m : ι → ℝ) (x v : ι → E3) : E3 :=
  ∑ i, angularMomentum (m i) (x i) (v i)

theorem inner_cross_cycle (w x v : E3) : ⟪w, cross x v⟫_ℝ = ⟪v, cross w x⟫_ℝ := by
  simp only [inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
  ring

theorem inner_totalAngularMomentum (m : ι → ℝ) (x v : ι → E3) (w : E3) :
    ⟪totalAngularMomentum m x v, w⟫_ℝ = ∑ i, m i * ⟪v i, cross w (x i)⟫_ℝ := by
  rw [totalAngularMomentum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [angularMomentum, inner_smul_left, conj_trivial, real_inner_comm, inner_cross_cycle]

omit [Fintype ι] in
/-- If `U` does not change under the rotations, then the torques add to `0`:
`DU(x) (w × x_i)_i = 0`. -/
theorem fderiv_cross_eq_zero [Finite ι] {Q : Set (ι → E3)}
    (hU : ∀ x ∈ Q, DifferentiableAt ℝ U x)
    (hinv : ∀ R, IsRotation R → ∀ x ∈ Q, U (fun i => R (x i)) = U x) {x : ι → E3} (hx : x ∈ Q)
    (w : E3) : fderiv ℝ U x (fun i => cross w (x i)) = 0 := by
  cases nonempty_fintype ι
  have h1 : HasDerivAt (fun s => fun i => turn w s (x i)) (fun i => cross w (x i)) 0 :=
    hasDerivAt_pi.mpr fun i => by
      have h2 := hasDerivAt_turn w (x i) 0
      rwa [turn_zero] at h2
  have h3 : (fun i => turn w 0 (x i)) = x := funext fun i => turn_zero w (x i)
  have h4 : HasFDerivAt U (fderiv ℝ U x) (fun i => turn w 0 (x i)) := by
    rw [h3]
    exact (hU x hx).hasFDerivAt
  have h5 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s => fun i => turn w s (x i)) h4 h1
  refine h5.unique ((hasDerivAt_const (0 : ℝ) (U x)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_))
  exact hinv _ (isRotation_turn w s) x hx

/-- **Proposition (the momentum map of the rotations is the angular momentum).** Let `Q` be an open
set of `(ℝ³)ᴺ` that is kept by the rotations, and let `L = ½ ∑ m_i |v_i|² - U(x)`. 1. The one-
parameter group `exp(s ŵ)` consists of rotations and has the generator `x ↦ (w × x_i)`, and
`J(x, v) = M = ∑ m_i x_i × v_i`, that is `⟨∂L/∂v, (w × x_i)⟩ = M · w`. 2. `M(R x, R v) = R M(x, v)`.
3. If `U(R x) = U(x)` for all `R`, then `M` is constant along each motion. In Lean `so(3)` is
identified with `ℝ³` from the start, and the momentum map is given by its values on the fields
`x ↦ (w × x_i)`. That `Q` is open is not needed. -/
@[book "prop:symn-so3"]
theorem so3_momentum {Q : Set (ι → E3)} (hU : ∀ x ∈ Q, DifferentiableAt ℝ U x) :
    (∀ (w : E3) (s : ℝ), IsRotation (turn w s) ∧ ∀ y : E3,
      HasDerivAt (fun r => turn w r y) (cross w (turn w s y)) s) ∧
    (∀ x ∈ Q, ∀ (v : ι → E3) (t : ℝ) (w : E3),
      noetherIntegral (pointsL m U) (fun y i => cross w (y i)) (x, v, t)
        = ⟪totalAngularMomentum m x v, w⟫_ℝ) ∧
    (∀ R, IsRotation R → ∀ x v : ι → E3,
      totalAngularMomentum m (fun i => R (x i)) (fun i => R (v i))
        = R (totalAngularMomentum m x v)) ∧
    ((∀ R, IsRotation R → ∀ x ∈ Q, U (fun i => R (x i)) = U x) →
      ∀ (I : Set ℝ) (x v : ℝ → ι → E3), IsOpen I → IsPreconnected I → (∀ t ∈ I, x t ∈ Q) →
        IsMotion (pointsL m U) I x v → ∀ s ∈ I, ∀ t ∈ I,
          totalAngularMomentum m (x s) (v s) = totalAngularMomentum m (x t) (v t)) := by
  have h1 : ∀ x ∈ Q, ∀ (v : ι → E3) (t : ℝ) (w : E3),
      noetherIntegral (pointsL m U) (fun y i => cross w (y i)) (x, v, t)
        = ⟪totalAngularMomentum m x v, w⟫_ℝ := by
    intro x hx v t w
    rw [noetherIntegral, dv_pointsL (hU x hx), inner_totalAngularMomentum]
  refine ⟨fun w s => ⟨isRotation_turn w s, fun y => hasDerivAt_turn w y s⟩, h1, ?_, ?_⟩
  · intro R hR x v
    rw [totalAngularMomentum, totalAngularMomentum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [angularMomentum, angularMomentum, map_smul, hR.map_cross]
  · intro hinv I x v hI hc hx h s hs t ht
    refine ext_inner_right ℝ fun w => ?_
    rw [← h1 _ (hx s hs) (v s) s w, ← h1 _ (hx t ht) (v t) t w]
    have hX : (fun y : ι → E3 => fun i => cross w (y i))
        = ContinuousLinearMap.pi fun i => (crossL w).comp (ContinuousLinearMap.proj i) := rfl
    have hd : ∀ y : ι → E3, HasFDerivAt (fun y : ι → E3 => fun i => cross w (y i))
        (ContinuousLinearMap.pi fun i => (crossL w).comp (ContinuousLinearMap.proj i)) y := by
      intro y
      rw [hX]
      exact ContinuousLinearMap.hasFDerivAt _
    refine eq_of_hasDerivAt_zero hI hc (f := fun r => noetherIntegral (pointsL m U)
      (fun y i => cross w (y i)) (x r, v r, r)) (fun r hr => ?_) hs ht
    refine (noether_deriv h hr (hd (x r)).differentiableAt).congr_deriv ?_
    rw [dq_pointsL (hU _ (hx r hr)), fderiv_cross_eq_zero hU hinv (hx r hr),
      dv_pointsL (hU _ (hx r hr)), (hd (x r)).fderiv, neg_zero, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    change m i * ⟪v r i, cross w (v r i)⟫_ℝ = 0
    rw [inner_cross_right, mul_zero]

/-! ### The ten integrals -/

/-- The positions of `N` points without collisions. -/
def CollisionFree (ι : Type*) : Set (ι → E3) := {x | Function.Injective x}

omit [Fintype ι] in
theorem isOpen_collisionFree [Finite ι] : IsOpen (CollisionFree ι) := by
  have h : CollisionFree ι = ⋂ i, ⋂ j, {x : ι → E3 | i ≠ j → x i ≠ x j} := by
    ext x
    simp only [CollisionFree, mem_ofPred_eq, mem_iInter]
    exact ⟨fun hx i j hij h => hij (hx h), fun hx i j h => by_contra fun hij => hx i j hij h⟩
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [ne_eq, hij, not_false_eq_true, forall_const]
    exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)

omit [Fintype ι] in
/-- The straight way from `x` to points on one line through the origin has no collision when the
direction of the line is not parallel to a difference `x_i - x_j`. -/
theorem segment_collisionFree {x : ι → E3} (hx : x ∈ CollisionFree ι) {e : E3}
    (he : ∀ i j, i ≠ j → e ∉ Submodule.span ℝ {x i - x j}) {τ : ι → ℝ}
    (hτ : Function.Injective τ) : segment ℝ x (fun i => τ i • e) ⊆ CollisionFree ι := by
  rintro y ⟨a, b, -, -, hab, rfl⟩ i j hij
  by_contra hne
  change a • x i + b • τ i • e = a • x j + b • τ j • e at hij
  have h1 : (b * (τ j - τ i)) • e = a • (x i - x j) := by
    rw [mul_smul, sub_smul, smul_sub, smul_sub, sub_eq_sub_iff_add_eq_add]
    rw [add_comm, ← hij, add_comm]
  by_cases hb : b = 0
  · rw [hb, add_zero] at hab
    rw [hb, zero_mul, zero_smul, hab, one_smul] at h1
    exact hne (hx (sub_eq_zero.mp h1.symm))
  · refine he i j hne (Submodule.mem_span_singleton.mpr ⟨(b * (τ j - τ i))⁻¹ * a, ?_⟩)
    have h2 : b * (τ j - τ i) ≠ 0 :=
      mul_ne_zero hb (sub_ne_zero.mpr fun h => hne (hτ h.symm))
    rw [mul_smul, ← h1, inv_smul_smul₀ h2]

/-- Finitely many lines through the origin do not fill the space. -/
theorem exists_notMem_span {κ : Type*} [Finite κ] (f : κ → E3) :
    ∃ e : E3, ∀ k, e ∉ Submodule.span ℝ {f k} := by
  cases nonempty_fintype κ
  classical
  have h1 := Subspace.biUnion_ne_univ_of_top_notMem (k := ℝ) (E := E3)
    (s := Finset.univ.image fun k => Submodule.span ℝ {f k}) (fun h => by
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
      have h2 : Module.finrank ℝ (Submodule.span ℝ {f k}) ≤ 1 := by
        rcases eq_or_ne (f k) 0 with h0 | h0
        · rw [h0, Submodule.span_zero_singleton, finrank_bot]
          exact zero_le_one
        · exact (finrank_span_singleton h0).le
      have h3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
      rw [hk, finrank_top, h3] at h2
      norm_num at h2)
  obtain ⟨e, he⟩ := (ne_univ_iff_exists_notMem _).mp h1
  exact ⟨e, fun k hk => he (mem_iUnion₂.mpr
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ k), hk⟩)⟩

omit [Fintype ι] in
/-- The set of the positions without collisions is connected. -/
theorem isPreconnected_collisionFree [Finite ι] : IsPreconnected (CollisionFree ι) := by
  cases nonempty_fintype ι
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨e, he⟩ : ∃ e : E3, ∀ i j, i ≠ j →
      e ∉ Submodule.span ℝ {x i - x j} ∧ e ∉ Submodule.span ℝ {y i - y j} := by
    obtain ⟨e, he⟩ := exists_notMem_span (Sum.elim (fun p : ι × ι => x p.1 - x p.2)
      fun p : ι × ι => y p.1 - y p.2)
    exact ⟨e, fun i j _ => ⟨he (Sum.inl (i, j)), he (Sum.inr (i, j))⟩⟩
  have hτ : Function.Injective fun i : ι => ((Fintype.equivFin ι i : ℕ) : ℝ) := fun i j h =>
    (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective h))
  refine ⟨segment ℝ x (fun i => ((Fintype.equivFin ι i : ℕ) : ℝ) • e)
    ∪ segment ℝ y (fun i => ((Fintype.equivFin ι i : ℕ) : ℝ) • e),
    union_subset (segment_collisionFree hx (fun i j h => (he i j h).1) hτ)
      (segment_collisionFree hy (fun i j h => (he i j h).2) hτ),
    Or.inl (left_mem_segment ℝ _ _), Or.inr (left_mem_segment ℝ _ _), ?_⟩
  exact IsPreconnected.union _ (right_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected

omit [Fintype ι] in
theorem map_mem_collisionFree (R : E3 ≃ₗᵢ[ℝ] E3) (b : E3) {x : ι → E3}
    (hx : x ∈ CollisionFree ι) : (fun i => R (x i) + b) ∈ CollisionFree ι :=
  fun _ _ h => hx (R.injective (add_right_cancel h))

/-- If the forces follow the map `x ↦ R x + b`, then this map changes `U` by a constant. -/
theorem exists_potential_shift [DecidableEq ι] {G : (ι → E3) → ι → E3}
    (hU : HasPotential U G (CollisionFree ι)) (R : E3 ≃ₗᵢ[ℝ] E3) (b : E3)
    (hG : ∀ x ∈ CollisionFree ι, ∀ i, G (fun i => R (x i) + b) i = R (G x i)) :
    ∃ c : ℝ, ∀ x ∈ CollisionFree ι, U (fun i => R (x i) + b) = U x + c := by
  have h1 : ∀ x ∈ CollisionFree ι,
      HasFDerivAt (fun x : ι → E3 => U (fun i => R (x i) + b) - U x)
        (0 : (ι → E3) →L[ℝ] ℝ) x := by
    intro x hx
    have h2 : HasFDerivAt (fun x : ι → E3 => fun i => R (x i) + b)
        (ContinuousLinearMap.pi fun i => (R.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp
          (ContinuousLinearMap.proj i)) x := by
      have h3 : HasFDerivAt (fun x : ι → E3 => fun i => R (x i))
          (ContinuousLinearMap.pi fun i => (R.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp
            (ContinuousLinearMap.proj i)) x :=
        ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.pi fun i =>
          (R.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp (ContinuousLinearMap.proj i))
      exact h3.add_const fun _ => b
    have hx' := map_mem_collisionFree R b hx
    have h4 := (HasFDerivAt.comp x (g := U) (hU.differentiableAt hx').hasFDerivAt h2).sub
      (hU.differentiableAt hx).hasFDerivAt
    refine h4.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    change fderiv ℝ U (fun i => R (x i) + b) (fun i => R (w i)) - fderiv ℝ U x w = 0
    rw [hU.fderiv_apply hx', hU.fderiv_apply hx, sub_eq_zero]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hG x hx i, R.inner_map_map]
  rcases (CollisionFree ι).eq_empty_or_nonempty with h0 | ⟨x₀, h0⟩
  · refine ⟨0, fun x hx => ?_⟩
    rw [h0] at hx
    exact absurd hx (notMem_empty x)
  · refine ⟨U (fun i => R (x₀ i) + b) - U x₀, fun x hx => ?_⟩
    have h2 := isOpen_collisionFree.is_const_of_fderiv_eq_zero isPreconnected_collisionFree
      (fun y hy => (h1 y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (h1 y hy).fderiv) hx h0
    linarith

omit [Fintype ι] in
/-- The positions with the distances of `x` from the origin and from each other form a compact set
without collisions, so a continuous `U` is bounded there. -/
theorem exists_bound_of_isometries [Finite ι] (hU : ContinuousOn U (CollisionFree ι))
    {x : ι → E3} (hx : x ∈ CollisionFree ι) : ∃ C, ∀ y : ι → E3, (∀ i, ‖y i‖ = ‖x i‖) →
      (∀ i j, ‖y i - y j‖ = ‖x i - x j‖) → |U y| ≤ C := by
  cases nonempty_fintype ι
  have hK : IsCompact {y : ι → E3 | (∀ i, ‖y i‖ = ‖x i‖) ∧ ∀ i j, ‖y i - y j‖ = ‖x i - x j‖} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h0 : {y : ι → E3 | (∀ i, ‖y i‖ = ‖x i‖) ∧ ∀ i j, ‖y i - y j‖ = ‖x i - x j‖}
          = (⋂ i, {y | ‖y i‖ = ‖x i‖}) ∩ ⋂ i, ⋂ j, {y | ‖y i - y j‖ = ‖x i - x j‖} := by
        ext y
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      rw [h0]
      refine (isClosed_iInter fun i => ?_).inter
        (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
      · exact isClosed_eq (continuous_apply i).norm continuous_const
      · exact isClosed_eq ((continuous_apply i).sub (continuous_apply j)).norm continuous_const
    · refine Metric.isBounded_closedBall (x := (0 : ι → E3)) (r := ‖x‖) |>.subset fun y hy => ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      exact fun i => (hy.1 i).trans_le (norm_le_pi_norm x i)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hU.mono fun y hy i j hij => hx (by
    have h1 := hy.2 i j
    rw [hij, sub_self, norm_zero] at h1
    exact sub_eq_zero.mp (norm_eq_zero.mp h1.symm)))
  exact ⟨C, fun y h1 h2 => hC y ⟨h1, h2⟩⟩

/-- A linear isometry that follows the forces keeps `U`: its powers are bounded. -/
theorem potential_isometry [DecidableEq ι] {G : (ι → E3) → ι → E3}
    (hU : HasPotential U G (CollisionFree ι)) (R : E3 ≃ₗᵢ[ℝ] E3)
    (hG : ∀ x ∈ CollisionFree ι, ∀ i, G (fun i => R (x i)) i = R (G x i)) {x : ι → E3}
    (hx : x ∈ CollisionFree ι) : U (fun i => R (x i)) = U x := by
  obtain ⟨c, hc⟩ := exists_potential_shift hU R 0 (by simpa only [add_zero] using hG)
  simp only [add_zero] at hc
  have hmem : ∀ n : ℕ, (fun i => R^[n] (x i)) ∈ CollisionFree ι := fun n _ _ h =>
    hx (R.injective.iterate n h)
  have hn : ∀ n : ℕ, U (fun i => R^[n] (x i)) = U x + n * c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hc _ (hmem n)
      simp only [← Function.iterate_succ_apply'] at h1
      rw [h1, ih]
      push_cast
      ring
  have hiso : ∀ (n : ℕ) (y z : E3), ‖R^[n] y - R^[n] z‖ = ‖y - z‖ := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro y z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← map_sub, R.norm_map, ih]
  have hzero : ∀ n : ℕ, R^[n] (0 : E3) = 0 := fun n => Function.iterate_fixed (map_zero R) n
  obtain ⟨C, hC⟩ := exists_bound_of_isometries
    (fun y hy => (hU.differentiableAt hy).continuousAt.continuousWithinAt) hx
  have hb : ∀ n : ℕ, |U x + n * c| ≤ C := fun n => by
    rw [← hn]
    refine hC _ (fun i => ?_) fun i j => hiso n _ _
    have h1 := hiso n (x i) 0
    rwa [hzero, sub_zero, sub_zero] at h1
  have hc0 : c = 0 := by
    by_contra hne
    obtain ⟨n, h1⟩ := exists_nat_gt (2 * C / |c|)
    rw [div_lt_iff₀ (abs_pos.mpr hne)] at h1
    have h2 := abs_sub (U x + n * c) (U x)
    have h3 := hb 0
    rw [Nat.cast_zero, zero_mul, add_zero] at h3
    rw [add_sub_cancel_left, abs_mul, Nat.abs_cast] at h2
    linarith [hb n]
  rw [hc x hx, hc0, add_zero]

/-- The vector `K = m X - t P`, where `m` is the total mass, `X` the center of mass and `P` the
momentum. -/
noncomputable def boostVector (m : ι → ℝ) (x v : ι → E3) (t : ℝ) : E3 :=
  (∑ i, m i) • centerOfMass m x - t • linearMomentum m v

theorem sum_smul_centerOfMass (hm : ∀ i, 0 < m i) (x : ι → E3) :
    (∑ i, m i) • centerOfMass m x = ∑ i, m i • x i := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · have h1 : (∑ i, m i) ≠ 0 := (Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty).ne'
    rw [centerOfMass, smul_inv_smul₀ h1]

theorem boostVector_constant [DecidableEq ι] (hm : ∀ i, 0 < m i) {G : (ι → E3) → ι → E3}
    {Q : Set (ι → E3)} (hU : HasPotential U G Q)
    (hinv : ∀ x ∈ Q, ∀ b, U (fun i => x i + b) = U x) {I : Set ℝ} (hI : IsOpen I)
    (hc : IsPreconnected I) {x v : ℝ → ι → E3}
    (h : NewtonMotion m {p | p.1 ∈ Q} (fun p => G p.1) I x v) {s t : ℝ} (hs : s ∈ I)
    (ht : t ∈ I) : linearMomentum m (v s) = linearMomentum m (v t) ∧
      boostVector m (x s) (v s) s = boostVector m (x t) (v t) t := by
  have hP : ∀ r ∈ I, HasDerivAt (fun r => linearMomentum m (v r)) 0 r := fun r hr => by
    refine (HasDerivAt.fun_sum fun i _ => h.dv r hr i).congr_deriv ?_
    exact sum_force_eq_zero_of_potential hU hinv (h.mem r hr)
  refine ⟨eq_of_hasDerivAt_zero hI hc hP hs ht, ?_⟩
  refine eq_of_hasDerivAt_zero hI hc (f := fun r => boostVector m (x r) (v r) r)
    (fun r hr => ?_) hs ht
  have h1 : HasDerivAt (fun r => ∑ i, m i • x r i) (linearMomentum m (v r)) r :=
    HasDerivAt.fun_sum fun i _ => (h.dx r hr i).const_smul (m i)
  refine ((h1.sub ((hasDerivAt_id r).smul (hP r hr))).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun q => ?_)
  · rw [smul_zero, one_smul, zero_add, sub_self]
  · exact congrArg (· - _) (sum_smul_centerOfMass hm (x q))

/-- **Proposition (ten integrals of `N` points).** Let `Q` be the set of the positions without
collisions, let `U` be smooth on `Q` and let the forces be `F_i = -∂U/∂x_i`. 1. If the law is
Galilean invariant, then `U(R x_1 + b, …, R x_N + b) = U(x_1, …, x_N)` for all `R ∈ SO(3)` and
`b ∈ ℝ³`. 2. If `U` has this property, then the components of `P` and `M` and the energy `E = T + U`
are constant along each motion. 3. The three components of `K = m X - t P` are also constant, and
`K = m X(0)`. In Lean the first part is proved for all linear isometries `R`. -/
@[book "prop:symn-ten-integrals"]
theorem ten_integrals [DecidableEq ι] (hm : ∀ i, 0 < m i) {G : (ι → E3) → ι → E3}
    (hUs : ContDiffOn ℝ ∞ U (CollisionFree ι)) (hU : HasPotential U G (CollisionFree ι)) :
    (GalileanInvariant m {p | p.1 ∈ CollisionFree ι} (fun p => G p.1) →
      ∀ (R : E3 ≃ₗᵢ[ℝ] E3) (b : E3), ∀ x ∈ CollisionFree ι,
        U (fun i => R (x i) + b) = U x) ∧
    ((∀ R, IsRotation R → ∀ b, ∀ x ∈ CollisionFree ι, U (fun i => R (x i) + b) = U x) →
      ∀ (I : Set ℝ) (x v : ℝ → ι → E3), IsOpen I → IsPreconnected I →
        NewtonMotion m {p | p.1 ∈ CollisionFree ι} (fun p => G p.1) I x v →
        ∀ s ∈ I, ∀ t ∈ I, linearMomentum m (v s) = linearMomentum m (v t) ∧
          totalAngularMomentum m (x s) (v s) = totalAngularMomentum m (x t) (v t) ∧
          kineticEnergy m (v s) + U (x s) = kineticEnergy m (v t) + U (x t) ∧
          boostVector m (x s) (v s) s = boostVector m (x t) (v t) t ∧
          ((0 : ℝ) ∈ I → boostVector m (x t) (v t) t = (∑ i, m i) • centerOfMass m (x 0))) := by
  constructor
  · intro H R b x hx
    have hD : IsOpen {p : (ι → E3) × (ι → E3) × ℝ | p.1 ∈ CollisionFree ι} :=
      isOpen_collisionFree.preimage continuous_fst
    have hGs : ContDiffOn ℝ 1 G (CollisionFree ι) := by
      refine contDiffOn_pi.mpr fun i => contDiffOn_euclidean.mpr fun j => ?_
      have h1 : ContDiffOn ℝ 1 (fun x => fderiv ℝ U x) (CollisionFree ι) :=
        (hUs.fderiv_of_isOpen (m := ∞) isOpen_collisionFree (by simp)).of_le ENat.LEInfty.out
      refine ((h1.clm_apply (contDiffOn_const (c := (Pi.single i (e3 j) : ι → E3)))).neg).congr
        fun y hy => ?_
      obtain ⟨U', h2, h3⟩ := hU y hy
      change G y i j = -fderiv ℝ U y (Pi.single i (e3 j))
      rw [h2.fderiv, h3, neg_neg, EuclideanSpace.inner_single_right, one_mul]
      exact (conj_trivial _).symm
    have hF : ContDiffOn ℝ 1 (fun p : (ι → E3) × (ι → E3) × ℝ => G p.1)
        {p | p.1 ∈ CollisionFree ι} := hGs.comp contDiffOn_fst fun _ hp => hp
    obtain ⟨-, h2, h3⟩ := galilean_invariance hm hD hF H
    have hrot : ∀ (S : E3 ≃ₗᵢ[ℝ] E3), ∀ y ∈ CollisionFree ι, U (fun i => S (y i)) = U y :=
      fun S y hy => potential_isometry hU S (fun z hz i => (h3 S z 0 0 hz).2 i) hy
    obtain ⟨c, hc⟩ := exists_potential_shift hU (LinearIsometryEquiv.refl ℝ E3) b
      fun y hy i => congrFun (h2 y 0 0 _ 0 hy (fun i j => add_sub_add_right_eq_sub _ _ _)
        fun _ _ => rfl).2 i
    have hc' : ∀ y ∈ CollisionFree ι, U (fun i => y i + b) = U y + c := hc
    have h4 : ∀ y ∈ CollisionFree ι, U (fun i => -y i) = U y := fun y hy =>
      hrot (LinearIsometryEquiv.neg ℝ) y hy
    have hxb : (fun i => x i + b) ∈ CollisionFree ι := fun i j h => hx (add_right_cancel h)
    have hxn : (fun i => -(x i + b)) ∈ CollisionFree ι := fun i j h => hxb (neg_injective h)
    have h5 := hc' _ hxn
    have h6 : (fun i => -(x i + b) + b) = fun i => -x i := funext fun i => by abel
    rw [h6, h4 x hx, h4 _ hxb, hc' x hx] at h5
    have hc0 : c = 0 := by linarith
    have hRx : (fun i => R (x i)) ∈ CollisionFree ι := fun i j h => hx (R.injective h)
    rw [hc' _ hRx, hc0, add_zero, hrot R x hx]
  · intro hinv I x v hI hc h s hs t ht
    have hrefl : IsRotation (LinearIsometryEquiv.refl ℝ E3) := by
      rw [IsRotation]
      exact LinearMap.det_id
    have hshift : ∀ y ∈ CollisionFree ι, ∀ b, U (fun i => y i + b) = U y := fun y hy b =>
      hinv _ hrefl b y hy
    have hrot : ∀ R, IsRotation R → ∀ y ∈ CollisionFree ι, U (fun i => R (y i)) = U y := by
      intro R hR y hy
      have h1 := hinv R hR 0 y hy
      simpa only [add_zero] using h1
    obtain ⟨h1, h2⟩ := boostVector_constant hm hU hshift hI hc h hs ht
    refine ⟨h1, ?_, energy_conserved hm hU hI hc h hs ht, h2, fun h0 => ?_⟩
    · refine eq_of_hasDerivAt_zero hI hc (f := fun r => totalAngularMomentum m (x r) (v r))
        (fun r hr => ?_) hs ht
      refine (HasDerivAt.fun_sum fun i _ => hasDerivAt_angularMomentum (h.dx r hr i)
        (h.dv r hr i)).congr_deriv ?_
      refine ext_inner_left ℝ fun w => ?_
      rw [inner_zero_right, inner_sum]
      have h3 := fderiv_cross_eq_zero (fun y hy => hU.differentiableAt hy) hrot (h.mem r hr) w
      rw [hU.fderiv_apply (h.mem r hr), neg_eq_zero] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by rw [torque, inner_cross_cycle]
    · rw [← (boostVector_constant hm hU hshift hI hc h h0 ht).2, boostVector, zero_smul, sub_zero]

/-! ### Symmetry up to a time derivative -/

end Points

section UpTo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Proposition (symmetry up to a time derivative).** Let `X(q, t)` be a vector field and
`f(q, t)` a function, both smooth. Suppose that for each smooth curve `q(t)` in a chart
`∑ (∂L/∂qⁱ Xⁱ + ∂L/∂vⁱ d/dt Xⁱ(q, t)) = d/dt f(q, t)`. Then `∑ ∂L/∂vⁱ Xⁱ - f` is constant along
each motion. In Lean `Ω` is the image of the chart.

This is the case of a configuration space that is an open set of a vector space. -/
theorem symmetry_up_to_derivative {Ω : Set E} (hΩ : IsOpen Ω) {L : E × E × ℝ → ℝ} {X : E × ℝ → E}
    {f : E × ℝ → ℝ} (hX : ContDiffOn ℝ ∞ X (Ω ×ˢ univ)) (hf : ContDiffOn ℝ ∞ f (Ω ×ˢ univ))
    (hsym : ∀ (I : Set ℝ) (q : ℝ → E), IsOpen I → ContDiffOn ℝ ∞ q I → (∀ t ∈ I, q t ∈ Ω) →
      ∀ t ∈ I, dq L (q t, deriv q t, t) (X (q t, t))
        + dv L (q t, deriv q t, t) (deriv (fun s => X (q s, s)) t)
          = deriv (fun s => f (q s, s)) t)
    {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I) {q v : ℝ → E} (hq : ∀ t ∈ I, q t ∈ Ω)
    (h : IsMotion L I q v) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    dv L (q s, v s, s) (X (q s, s)) - f (q s, s)
      = dv L (q t, v t, t) (X (q t, t)) - f (q t, t) := by
  refine eq_of_hasDerivAt_zero hI hc
    (f := fun r => dv L (q r, v r, r) (X (q r, r)) - f (q r, r)) (fun r hr => ?_) hs ht
  have hN : Ω ×ˢ (univ : Set ℝ) ∈ 𝓝 (q r, r) :=
    (hΩ.prod isOpen_univ).mem_nhds ⟨hq r hr, mem_univ _⟩
  have hXd : HasFDerivAt X (fderiv ℝ X (q r, r)) (q r, r) :=
    ((hX.contDiffAt hN).differentiableAt (by simp)).hasFDerivAt
  have hfd : HasFDerivAt f (fderiv ℝ f (q r, r)) (q r, r) :=
    ((hf.contDiffAt hN).differentiableAt (by simp)).hasFDerivAt
  -- a curve with the position `q r` and the velocity `v r` at the time `r`
  have hcurve : ∀ y : ℝ → E, y r = q r → HasDerivAt y (v r) r →
      HasDerivAt (fun s => X (y s, s)) (fderiv ℝ X (q r, r) (v r, 1)) r ∧
        HasDerivAt (fun s => f (y s, s)) (fderiv ℝ f (q r, r) (v r, 1)) r := by
    intro y h1 h2
    have h3 : HasDerivAt (fun s => (y s, s)) (v r, (1 : ℝ)) r := h2.prodMk (hasDerivAt_id r)
    rw [← h1] at hXd hfd ⊢
    exact ⟨HasFDerivAt.comp_hasDerivAt r (f := fun s => (y s, s)) hXd h3,
      HasFDerivAt.comp_hasDerivAt r (f := fun s => (y s, s)) hfd h3⟩
  obtain ⟨h1, h2⟩ := hcurve q rfl (h r hr).1
  -- the straight line through the state
  have hline : ∀ s, HasDerivAt (fun s => q r + (s - r) • v r) (v r) s := fun s => by
    have h3 := (((hasDerivAt_id s).sub_const r).smul_const (v r)).const_add (q r)
    rwa [one_smul] at h3
  have hline0 : (fun s => q r + (s - r) • v r) r = q r := by
    change q r + (r - r) • v r = q r
    rw [sub_self, zero_smul, add_zero]
  have hcont : Continuous fun s : ℝ => q r + (s - r) • v r :=
    continuous_iff_continuousAt.mpr fun s => (hline s).continuousAt
  have h3 := hsym ((fun s => q r + (s - r) • v r) ⁻¹' Ω) (fun s => q r + (s - r) • v r)
    (hΩ.preimage hcont) (by fun_prop) (fun _ ht => ht) r (by
      change q r + (r - r) • v r ∈ Ω
      rw [sub_self, zero_smul, add_zero]
      exact hq r hr)
  obtain ⟨h4, h5⟩ := hcurve _ hline0 (hline r)
  rw [h4.deriv, h5.deriv, (hline r).deriv, sub_self, zero_smul, add_zero] at h3
  refine (((h r hr).2.2.clm_apply h1).sub h2).congr_deriv ?_
  rw [h3, sub_self]

end UpTo

section Boost

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {U : (ι → E3) → ℝ}

/-- **Proposition (boosts give the motion of the center of mass).** Let
`L = ½ ∑ m_i |v_i|² - U(x)`, where `U` does not change when all points shift by the same vector, and
let `m = ∑ m_i`. For `u ∈ ℝ³` let `h_s(x_i) = x_i + s t u`. Along each curve `h_s` changes `L` by
`d/dt (s m X · u + ½ s² m |u|² t)`, and along each motion `K · u` is constant, where
`K = m X - t P`. -/
@[book "prop:symn-boost"]
theorem boost (hm : ∀ i, 0 < m i) {Q : Set (ι → E3)} (hQ : IsOpen Q)
    (hU : ∀ x ∈ Q, DifferentiableAt ℝ U x) (hinv : ∀ x ∈ Q, ∀ b, U (fun i => x i + b) = U x)
    (u : E3) :
    (∀ (x : ℝ → ι → E3) (v : ι → E3) (t s : ℝ), x t ∈ Q → HasDerivAt x v t →
      HasDerivAt (fun r => x r + fun _ => (s * r) • u) (v + fun _ => s • u) t ∧
      HasDerivAt (fun r => s * ⟪(∑ i, m i) • centerOfMass m (x r), u⟫_ℝ
          + 1 / 2 * s ^ 2 * (∑ i, m i) * ‖u‖ ^ 2 * r)
        (pointsL m U (x t + fun _ => (s * t) • u, v + fun _ => s • u, t)
          - pointsL m U (x t, v, t)) t) ∧
    ∀ (I : Set ℝ) (x v : ℝ → ι → E3), IsOpen I → IsPreconnected I → (∀ t ∈ I, x t ∈ Q) →
      IsMotion (pointsL m U) I x v → ∀ s ∈ I, ∀ t ∈ I,
        ⟪boostVector m (x s) (v s) s, u⟫_ℝ = ⟪boostVector m (x t) (v t) t, u⟫_ℝ := by
  classical
  constructor
  · intro x v t s hx hd
    constructor
    · have h1 : HasDerivAt (fun r : ℝ => fun _ : ι => (s * r) • u) (fun _ => s • u) t :=
        hasDerivAt_pi.mpr fun _ => by
          have h2 := ((hasDerivAt_id t).const_mul s).smul_const u
          rwa [mul_one] at h2
      exact hd.add h1
    · have h1 : HasDerivAt (fun r => ⟪(∑ i, m i) • centerOfMass m (x r), u⟫_ℝ)
          (∑ i, m i * ⟪v i, u⟫_ℝ) t := by
        have h2 : HasDerivAt (fun r => ∑ i, m i * ⟪x r i, u⟫_ℝ) (∑ i, m i * ⟪v i, u⟫_ℝ) t := by
          refine HasDerivAt.fun_sum fun i _ => ?_
          have h3 := ((hasDerivAt_pi.mp hd i).inner ℝ (hasDerivAt_const t u)).const_mul (m i)
          rwa [inner_zero_right, zero_add] at h3
        refine h2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
        change ⟪(∑ i, m i) • centerOfMass m (x r), u⟫_ℝ = _
        rw [sum_smul_centerOfMass hm, sum_inner]
        exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_left, conj_trivial]
      refine ((h1.const_mul s).add ((hasDerivAt_id t).const_mul
        (1 / 2 * s ^ 2 * (∑ i, m i) * ‖u‖ ^ 2))).congr_deriv ?_
      have h4 : kineticEnergy m (v + fun _ => s • u) = kineticEnergy m v
          + s * ∑ i, m i * ⟪v i, u⟫_ℝ + 1 / 2 * s ^ 2 * (∑ i, m i) * ‖u‖ ^ 2 := by
        have h5 : ∀ i, m i * ‖(v + fun _ => s • u : ι → E3) i‖ ^ 2 = m i * ‖v i‖ ^ 2
            + 2 * s * (m i * ⟪v i, u⟫_ℝ) + s ^ 2 * ‖u‖ ^ 2 * m i := by
          intro i
          change m i * ‖v i + s • u‖ ^ 2 = _
          rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          ring
        rw [kineticEnergy, kineticEnergy, Finset.sum_congr rfl fun i _ => h5 i,
          Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      have h6 : U (x t + fun _ => (s * t) • u) = U (x t) := hinv _ hx _
      change _ = kineticEnergy m (v + fun _ => s • u) - U (x t + fun _ => (s * t) • u)
        - (kineticEnergy m v - U (x t))
      rw [h4, h6]
      ring
  · intro I x v hI hc hx h s hs t ht
    obtain ⟨G, hG⟩ := exists_hasPotential hU
    rw [(boostVector_constant hm hG hinv hI hc (newtonMotion_of_isMotion hQ hG hx h) hs ht).2]

end Boost

/-! ### Energy and the shifts of time -/

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Lagrangian `L̂(q, t, w, u) = L(q, w/u, t) u` on the space with the coordinates `(q, t)`.
Here `w` and `u` are the velocities of `q` and `t` for a parameter `τ`. It does not depend on `τ`.
-/
noncomputable def extL (L : E × E × ℝ → ℝ) (z : (E × ℝ) × (E × ℝ) × ℝ) : ℝ :=
  L (z.1.1, z.2.1.2⁻¹ • z.2.1.1, z.1.2) * z.2.1.2

theorem hasFDerivAt_extL {L : E × E × ℝ → ℝ} {q w : E} {t u : ℝ} (hu : u ≠ 0)
    (hL : DifferentiableAt ℝ L (q, u⁻¹ • w, t)) (τ : ℝ) :
    ∃ D : (E × ℝ) × (E × ℝ) × ℝ →L[ℝ] ℝ, HasFDerivAt (extL L) D ((q, t), (w, u), τ) ∧
      ∀ y r w' u' ρ, D ((y, r), (w', u'), ρ)
        = u * (dq L (q, u⁻¹ • w, t) y + dv L (q, u⁻¹ • w, t) (u⁻¹ • w' - (u⁻¹ * u') • u⁻¹ • w)
          + r * dt L (q, u⁻¹ • w, t)) + L (q, u⁻¹ • w, t) * u' := by
  have hq : HasFDerivAt (fun z : (E × ℝ) × (E × ℝ) × ℝ => z.1.1)
      ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ (E × ℝ) ((E × ℝ) × ℝ)))
      ((q, t), (w, u), τ) := ContinuousLinearMap.hasFDerivAt
    ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ (E × ℝ) ((E × ℝ) × ℝ)))
  have ht : HasFDerivAt (fun z : (E × ℝ) × (E × ℝ) × ℝ => z.1.2)
      ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ (E × ℝ) ((E × ℝ) × ℝ)))
      ((q, t), (w, u), τ) := ContinuousLinearMap.hasFDerivAt
    ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ (E × ℝ) ((E × ℝ) × ℝ)))
  have hw : HasFDerivAt (fun z : (E × ℝ) × (E × ℝ) × ℝ => z.2.1.1)
      ((ContinuousLinearMap.fst ℝ E ℝ).comp ((ContinuousLinearMap.fst ℝ (E × ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (E × ℝ) ((E × ℝ) × ℝ)))) ((q, t), (w, u), τ) :=
    ContinuousLinearMap.hasFDerivAt ((ContinuousLinearMap.fst ℝ E ℝ).comp
      ((ContinuousLinearMap.fst ℝ (E × ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (E × ℝ) ((E × ℝ) × ℝ))))
  have hu' : HasFDerivAt (fun z : (E × ℝ) × (E × ℝ) × ℝ => z.2.1.2)
      ((ContinuousLinearMap.snd ℝ E ℝ).comp ((ContinuousLinearMap.fst ℝ (E × ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (E × ℝ) ((E × ℝ) × ℝ)))) ((q, t), (w, u), τ) :=
    ContinuousLinearMap.hasFDerivAt ((ContinuousLinearMap.snd ℝ E ℝ).comp
      ((ContinuousLinearMap.fst ℝ (E × ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (E × ℝ) ((E × ℝ) × ℝ))))
  have hinv := HasDerivAt.comp_hasFDerivAt (h₂ := fun r : ℝ => r⁻¹) ((q, t), (w, u), τ)
    (hasDerivAt_inv hu) hu'
  have hv := hinv.smul hw
  have hz := hq.prodMk (hv.prodMk ht)
  have h1 := (HasFDerivAt.comp ((q, t), (w, u), τ) (g := L)
    (f := fun z : (E × ℝ) × (E × ℝ) × ℝ => (z.1.1, z.2.1.2⁻¹ • z.2.1.1, z.1.2)) hL.hasFDerivAt
    hz).mul hu'
  refine ⟨_, h1, fun y r w' u' ρ => ?_⟩
  have h2 : u⁻¹ • w' - (u⁻¹ * u') • u⁻¹ • w = u⁻¹ • w' + (-(u ^ 2)⁻¹ * u') • w := by
    rw [sub_eq_add_neg, smul_smul, ← neg_smul]
    congr 2
    field_simp
  rw [h2, ← fderiv_split]
  change L (q, u⁻¹ • w, t) * u' + u * fderiv ℝ L (q, u⁻¹ • w, t)
    (y, u⁻¹ • w' + (-(u ^ 2)⁻¹ * u') • w, r) = _
  ring

/-- The momenta of `L̂`: `∂L̂/∂wⁱ = ∂L/∂vⁱ` and `∂L̂/∂u = -E(q, w/u, t)`. -/
theorem dv_extL {L : E × E × ℝ → ℝ} {q w : E} {t u : ℝ} (hu : u ≠ 0)
    (hL : DifferentiableAt ℝ L (q, u⁻¹ • w, t)) (τ : ℝ) (w' : E) (u' : ℝ) :
    dv (extL L) ((q, t), (w, u), τ) (w', u')
      = dv L (q, u⁻¹ • w, t) w' - energy L (q, u⁻¹ • w, t) * u' := by
  obtain ⟨D, h1, h2⟩ := hasFDerivAt_extL hu hL τ
  rw [dv_apply, h1.fderiv]
  refine (h2 0 0 w' u' 0).trans ?_
  rw [map_zero, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, energy]
  field_simp
  ring

theorem dq_extL {L : E × E × ℝ → ℝ} {q w : E} {t u : ℝ} (hu : u ≠ 0)
    (hL : DifferentiableAt ℝ L (q, u⁻¹ • w, t)) (τ : ℝ) (y : E) (r : ℝ) :
    dq (extL L) ((q, t), (w, u), τ) (y, r)
      = u * (dq L (q, u⁻¹ • w, t) y + r * dt L (q, u⁻¹ • w, t)) := by
  obtain ⟨D, h1, h2⟩ := hasFDerivAt_extL hu hL τ
  rw [dq_apply, h1.fderiv]
  refine (h2 y r 0 0 0).trans ?_
  rw [smul_zero, mul_zero, zero_smul, sub_zero, map_zero]
  ring

/-- The linear form `(w, u) ↦ A w - e u` on `E × ℝ`. -/
noncomputable def extForm (A : E →L[ℝ] ℝ) (e : ℝ) : E × ℝ →L[ℝ] ℝ :=
  A.comp (ContinuousLinearMap.fst ℝ E ℝ) - e • ContinuousLinearMap.snd ℝ E ℝ

theorem extForm_apply (A : E →L[ℝ] ℝ) (e : ℝ) (w : E) (u : ℝ) :
    extForm A e (w, u) = A w - e * u := rfl

theorem hasDerivAt_extForm {A : ℝ → E →L[ℝ] ℝ} {A' : E →L[ℝ] ℝ} {e : ℝ → ℝ} {e' s : ℝ}
    (hA : HasDerivAt A A' s) (he : HasDerivAt e e' s) :
    HasDerivAt (fun r => extForm (A r) (e r)) (extForm A' e') s := by
  have h1 : HasDerivAt (fun r => (A r).comp (ContinuousLinearMap.fst ℝ E ℝ))
      (A'.comp (ContinuousLinearMap.fst ℝ E ℝ)) s := by
    have h2 := hA.clm_comp (hasDerivAt_const s (ContinuousLinearMap.fst ℝ E ℝ))
    rwa [ContinuousLinearMap.comp_zero, add_zero] at h2
  exact h1.sub (he.smul_const (ContinuousLinearMap.snd ℝ E ℝ))

/-- The map `h_s(q, t) = (q, t + s)`. -/
def timeShift (s : ℝ) (p : E × ℝ) : E × ℝ := (p.1, p.2 + s)

theorem fderiv_timeShift (s : ℝ) (p η : E × ℝ) : fderiv ℝ (timeShift s) p η = η := by
  have h1 : (timeShift s : E × ℝ → E × ℝ) = fun p => p + (0, s) := by
    funext p
    exact Prod.ext (add_zero _).symm rfl
  rw [h1, fderiv_add_const, fderiv_fun_id]
  rfl

/-- **Proposition (energy is the integral of the shifts of time).** 1. The momentum of the
coordinate `t` is `∂L̂/∂u = -E(q, w/u, t)`, with the energy function `E` of `L`. 2. A curve `q(t)`
is a motion exactly when, for every parameter `τ` with `dt/dτ > 0`, the curve `(q(τ), t(τ))`
satisfies Lagrange's equations of `L̂`. 3. If `L` does not depend on `t`, the shifts `h_s(q, t) =
(q, t + s)` keep `L̂`, and their Noether integral is `-E`. In Lean the parameter is a function `T`
with `t = T(τ)` and the derivative `T' = u`.

This is the case of a configuration space that is an open set of a vector space. -/
theorem energy_of_time_shifts :
    (∀ (L : E × E × ℝ → ℝ) (q w : E) (t u τ : ℝ), u ≠ 0 → DifferentiableAt ℝ L (q, u⁻¹ • w, t) →
      dv (extL L) ((q, t), (w, u), τ) (0, 1) = -energy L (q, u⁻¹ • w, t)) ∧
    (∀ (L : E × E × ℝ → ℝ) (I : Set ℝ) (q v : ℝ → E),
      (∀ t ∈ I, ContDiffAt ℝ 2 L (q t, v t, t)) →
      (IsMotion L I q v ↔ (∀ t ∈ I, HasDerivAt q (v t) t) ∧ ∀ (J : Set ℝ) (T u : ℝ → ℝ),
        (∀ s ∈ J, T s ∈ I ∧ HasDerivAt T (u s) s ∧ DifferentiableAt ℝ u s ∧ 0 < u s) →
        IsMotion (extL L) J (fun s => (q (T s), T s)) (fun s => (u s • v (T s), u s)))) ∧
    ∀ (L : E × E → ℝ) (s : ℝ) (p η : E × ℝ) (τ : ℝ),
      extL (auto L) (timeShift s p, fderiv ℝ (timeShift s) p η, τ) = extL (auto L) (p, η, τ) ∧
      HasDerivAt (fun r => timeShift r p) (0, 1) 0 ∧
      (η.2 ≠ 0 → DifferentiableAt ℝ L (p.1, η.2⁻¹ • η.1) →
        noetherIntegral (extL (auto L)) (fun _ => (0, 1)) (p, η, τ)
          = -energy (auto L) (p.1, η.2⁻¹ • η.1, p.2)) := by
  have h1 : ∀ (L : E × E × ℝ → ℝ) (q w : E) (t u τ : ℝ), u ≠ 0 →
      DifferentiableAt ℝ L (q, u⁻¹ • w, t) →
        dv (extL L) ((q, t), (w, u), τ) (0, 1) = -energy L (q, u⁻¹ • w, t) := by
    intro L q w t u τ hu hL
    rw [dv_extL hu hL, map_zero, mul_one, zero_sub]
  refine ⟨h1, fun L I q v hL => ⟨fun h => ⟨fun t ht => (h t ht).1, ?_⟩, fun h => ?_⟩, ?_⟩
  · intro J T u hT s hs
    obtain ⟨hTI, hTd, hud, hu0⟩ := hT s hs
    obtain ⟨m1, m2, m3⟩ := h _ hTI
    have hv : HasDerivAt (fun r => v (T r)) (u s • deriv v (T s)) s :=
      m2.hasDerivAt.scomp s hTd
    refine ⟨(m1.scomp s hTd).prodMk hTd, (hud.smul hv.differentiableAt).prodMk hud, ?_⟩
    have hdiff := (hL _ hTI).differentiableAt (by simp)
    have h2 := energy_deriv h hTI hdiff
    have h3 := hasDerivAt_extForm (m3.scomp s hTd) (h2.scomp s hTd)
    have h4 : u s ≠ 0 := hu0.ne'
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
    · refine ContinuousLinearMap.ext fun p => ?_
      obtain ⟨y, r⟩ := p
      have h5 : (u s)⁻¹ • u s • v (T s) = v (T s) := inv_smul_smul₀ h4 _
      rw [dq_extL h4 (by rw [h5]; exact hdiff), h5, extForm_apply, smul_apply, smul_eq_mul,
        smul_eq_mul]
      ring
    · have hstate : ContinuousAt (fun r => (q (T r), v (T r), T r)) s :=
        ((m1.scomp s hTd).continuousAt).prodMk (hv.continuousAt.prodMk hTd.continuousAt)
      filter_upwards [hud.continuousAt.eventually_ne h4,
        hstate.eventually ((hL _ hTI).eventually (by simp))] with r h5 h6
      refine ContinuousLinearMap.ext fun p => ?_
      obtain ⟨w', u'⟩ := p
      have h7 : (u r)⁻¹ • u r • v (T r) = v (T r) := inv_smul_smul₀ h5 _
      rw [dv_extL h5 (by rw [h7]; exact h6.differentiableAt (by simp)), h7]
      rfl
  · obtain ⟨hq, h⟩ := h
    have h2 := h I (fun s => s) (fun _ => 1) fun s hs =>
      ⟨hs, hasDerivAt_id s, differentiableAt_const _, one_pos⟩
    intro t ht
    obtain ⟨-, m2, m3⟩ := h2 t ht
    have hv : DifferentiableAt ℝ v t := by
      have h3 : DifferentiableAt ℝ (fun s => (1 : ℝ) • v s) t := m2.fst
      simpa only [one_smul] using h3
    refine ⟨hq t ht, hv, ?_⟩
    have hdiff := (hL t ht).differentiableAt (by simp)
    have h3 := m3.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inl ℝ E ℝ))
    rw [ContinuousLinearMap.comp_zero, add_zero] at h3
    have h5 : ∀ s, (1 : ℝ)⁻¹ • (1 : ℝ) • v s = v s := fun s => by rw [inv_one, one_smul, one_smul]
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
    · refine ContinuousLinearMap.ext fun y => ?_
      change dq (extL L) ((q t, t), ((1 : ℝ) • v t, 1), t) (y, 0) = _
      rw [dq_extL one_ne_zero (by rw [h5]; exact hdiff), h5]
      ring
    · have hstate : ContinuousAt (fun r => (q r, v r, r)) t :=
        (hq t ht).continuousAt.prodMk (hv.continuousAt.prodMk continuousAt_id)
      filter_upwards [hstate.eventually ((hL t ht).eventually (by simp))] with r h6
      refine ContinuousLinearMap.ext fun y => ?_
      change _ = dv (extL L) ((q r, r), ((1 : ℝ) • v r, 1), r) (y, 0)
      rw [dv_extL one_ne_zero (by rw [h5]; exact h6.differentiableAt (by simp)), h5]
      ring
  · intro L s p η τ
    refine ⟨?_, ?_, fun h2 h3 => ?_⟩
    · rw [fderiv_timeShift]
      rfl
    · exact (hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add p.2)
    · obtain ⟨q, t⟩ := p
      obtain ⟨w, u⟩ := η
      refine h1 (auto L) q w t u τ h2 ?_
      exact DifferentiableAt.comp (q, u⁻¹ • w, t) (g := L)
        (f := fun z : E × E × ℝ => (z.1, z.2.1)) h3
        (differentiableAt_fst.prodMk (differentiableAt_fst.comp _ differentiableAt_snd))

end Time

/-! ### Routh's reduction -/

section Routh

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The state `(q¹, q̄, ψ(q̄, v̄, t), v̄, t)` over the state `(q̄, v̄, t)`. -/
def lift1 (ψ : F × F × ℝ → ℝ) (a : ℝ) (z : F × F × ℝ) : (ℝ × F) × (ℝ × F) × ℝ :=
  ((a, z.1), (ψ z, z.2.1), z.2.2)

/-- **Definition (Routh's function).** Let `q¹` be cyclic and let `v¹ = ψ(q̄, v̄, t)` solve the
equation `∂L/∂v¹ = c`. The function `R(q̄, v̄, t) = L(q̄, ψ, v̄, t) - c ψ` is Routh's function of
`L` on the level `p₁ = c`, also called the Routhian. In Lean the coordinates are `(q¹, q̄) ∈ ℝ × F`,
and `q¹`, which does not matter, is set to `0`. The conditions on `ψ` are in `IsLevelSolution`. -/
@[book "def:symn-routhian"]
def routhian (L : (ℝ × F) × (ℝ × F) × ℝ → ℝ) (ψ : F × F × ℝ → ℝ) (c : ℝ) (z : F × F × ℝ) : ℝ :=
  L (lift1 ψ 0 z) - c * ψ z

/-- On the open set `W` of states `(q̄, v̄, t)` the coordinate `q¹` is cyclic, and the function
`v¹ = ψ(q̄, v̄, t)` is smooth and solves `∂L/∂v¹ = c`. -/
structure IsLevelSolution (L : (ℝ × F) × (ℝ × F) × ℝ → ℝ) (W : Set (F × F × ℝ)) (c : ℝ)
    (ψ : F × F × ℝ → ℝ) : Prop where
  isOpen : IsOpen W
  smooth : ∀ z ∈ W, ∀ a, DifferentiableAt ℝ L (lift1 ψ a z)
  cyclic : ∀ (a b : ℝ) (q : F) (v : ℝ × F) (t : ℝ), L ((a, q), v, t) = L ((b, q), v, t)
  diff : ∀ z ∈ W, DifferentiableAt ℝ ψ z
  level : ∀ z ∈ W, ∀ a, dv L (lift1 ψ a z) (1, 0) = c

variable {L : (ℝ × F) × (ℝ × F) × ℝ → ℝ} {W : Set (F × F × ℝ)} {c : ℝ} {ψ : F × F × ℝ → ℝ}

theorem IsLevelSolution.dq_one (h : IsLevelSolution L W c ψ) {z : F × F × ℝ} (hz : z ∈ W)
    (a : ℝ) : dq L (lift1 ψ a z) (1, 0) = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => ((s, z.1), (ψ z, z.2.1), z.2.2))
      ((((1 : ℝ), (0 : F)), (0 : ℝ × F), (0 : ℝ))) a :=
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a z.1)).prodMk (hasDerivAt_const a _)
  have h2 := HasFDerivAt.comp_hasDerivAt a (l := L) (h.smooth z hz a).hasFDerivAt h1
  rw [dq_apply]
  refine h2.unique ((hasDerivAt_const a (L (lift1 ψ a z))).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_))
  exact h.cyclic s a z.1 (ψ z, z.2.1) z.2.2

theorem IsLevelSolution.routhian_eq (h : IsLevelSolution L W c ψ) (a : ℝ) :
    routhian L ψ c = fun z => L (lift1 ψ a z) - c * ψ z := by
  funext z
  rw [routhian]
  congr 1
  exact h.cyclic 0 a z.1 (ψ z, z.2.1) z.2.2

/-- The derivatives of Routh's function are those of `L`, since `∂L/∂v¹ - c = 0`. -/
theorem IsLevelSolution.fderiv_routhian (h : IsLevelSolution L W c ψ) {z : F × F × ℝ}
    (hz : z ∈ W) (a : ℝ) (y w : F) :
    dq (routhian L ψ c) z y = dq L (lift1 ψ a z) (0, y) ∧
      dv (routhian L ψ c) z w = dv L (lift1 ψ a z) (0, w) := by
  have hψ := (h.diff z hz).hasFDerivAt
  have h1 : HasFDerivAt (lift1 ψ a) (((0 : F × F × ℝ →L[ℝ] ℝ).prod
      (ContinuousLinearMap.fst ℝ F (F × ℝ))).prod (((fderiv ℝ ψ z).prod
        ((ContinuousLinearMap.fst ℝ F ℝ).comp (ContinuousLinearMap.snd ℝ F (F × ℝ)))).prod
          ((ContinuousLinearMap.snd ℝ F ℝ).comp (ContinuousLinearMap.snd ℝ F (F × ℝ))))) z :=
    ((hasFDerivAt_const a z).prodMk hasFDerivAt_fst).prodMk ((hψ.prodMk
      (ContinuousLinearMap.hasFDerivAt ((ContinuousLinearMap.fst ℝ F ℝ).comp
        (ContinuousLinearMap.snd ℝ F (F × ℝ))))).prodMk
      (ContinuousLinearMap.hasFDerivAt ((ContinuousLinearMap.snd ℝ F ℝ).comp
        (ContinuousLinearMap.snd ℝ F (F × ℝ)))))
  have h2 : fderiv ℝ (fun z => L (lift1 ψ a z) - c * ψ z) z = _ :=
    ((HasFDerivAt.comp z (g := L) (h.smooth z hz a).hasFDerivAt h1).sub
      (hψ.const_mul c)).fderiv
  rw [← h.routhian_eq a] at h2
  have h3 : ∀ y w : F, fderiv ℝ (routhian L ψ c) z (y, w, 0)
      = dq L (lift1 ψ a z) (0, y) + dv L (lift1 ψ a z) (0, w) := by
    intro y w
    rw [h2]
    change fderiv ℝ L (lift1 ψ a z) (((0 : ℝ), y), (fderiv ℝ ψ z (y, w, 0), w), (0 : ℝ))
      - c * fderiv ℝ ψ z (y, w, 0) = _
    rw [fderiv_split, zero_mul, add_zero]
    have h4 : ((fderiv ℝ ψ z (y, w, 0), w) : ℝ × F)
        = fderiv ℝ ψ z (y, w, 0) • ((1 : ℝ), (0 : F)) + (0, w) := by
      refine Prod.ext ?_ ?_
      · change _ = fderiv ℝ ψ z (y, w, 0) * 1 + 0
        rw [mul_one, add_zero]
      · change w = fderiv ℝ ψ z (y, w, 0) • (0 : F) + w
        rw [smul_zero, zero_add]
    rw [h4, map_add, map_smul, h.level z hz a, smul_eq_mul]
    ring
  constructor
  · have h4 : ((0 : ℝ), (0 : F)) = 0 := rfl
    rw [dq_apply]
    refine (h3 y 0).trans ?_
    rw [h4, map_zero, add_zero]
  · have h4 : ((0 : ℝ), (0 : F)) = 0 := rfl
    rw [dv_apply]
    refine (h3 0 w).trans ?_
    rw [h4, map_zero, zero_add]

/-- The linear form `(a, w) ↦ c a + A w` on `ℝ × F`. -/
theorem form_split (B : ℝ × F →L[ℝ] ℝ) (p : ℝ × F) :
    B p = p.1 * B (1, 0) + B (0, p.2) := by
  have h : p = p.1 • ((1 : ℝ), (0 : F)) + (0, p.2) := by
    refine Prod.ext ?_ ?_
    · change p.1 = p.1 * 1 + 0
      rw [mul_one, add_zero]
    · change p.2 = p.1 • (0 : F) + p.2
      rw [smul_zero, zero_add]
  conv_lhs => rw [h, map_add, map_smul, smul_eq_mul]

/-- **Proposition (Routh's reduction).** Let `q¹` be cyclic, and let `R` be Routh's function on the
level `p₁ = c`. 1. Along each motion with `p₁ = c` and `v¹ = ψ`, the coordinates `q̄(t)` satisfy
Lagrange's equations of `R`. 2. Conversely, let `q̄(t)` satisfy Lagrange's equations of `R`, and let
`q¹(t) = q¹₀ + ∫ ψ(q̄, q̄', τ) dτ`, the integral from `t₀` to `t`. Then `(q¹(t), q̄(t))` is a motion
of `L` with `p₁ = c`. In the book `∂²L/∂(v¹)² ≠ 0`, and this gives the smooth function `ψ`. In Lean
`ψ` is given. -/
@[book "prop:symn-routh"]
theorem routh (h : IsLevelSolution L W c ψ) {I : Set ℝ} (hI : IsOpen I) :
    (∀ q v : ℝ → ℝ × F, IsMotion L I q v → (∀ t ∈ I, ((q t).2, (v t).2, t) ∈ W) →
      (∀ t ∈ I, (v t).1 = ψ ((q t).2, (v t).2, t)) →
        (∀ t ∈ I, dv L (q t, v t, t) (1, 0) = c) ∧
          IsMotion (routhian L ψ c) I (fun t => (q t).2) fun t => (v t).2) ∧
    ∀ (q v : ℝ → F) (t₀ q₀ : ℝ), IsPreconnected I → t₀ ∈ I → IsMotion (routhian L ψ c) I q v →
      (∀ t ∈ I, (q t, v t, t) ∈ W) →
        IsMotion L I (fun t => (q₀ + ∫ τ in t₀..t, ψ (q τ, v τ, τ), q t))
            (fun t => (ψ (q t, v t, t), v t)) ∧
          ∀ t ∈ I, dv L ((q₀ + ∫ τ in t₀..t, ψ (q τ, v τ, τ), q t), (ψ (q t, v t, t), v t), t)
            (1, 0) = c := by
  constructor
  · intro q v hm hW hv
    have hst : ∀ t ∈ I, (q t, v t, t) = lift1 ψ (q t).1 ((q t).2, (v t).2, t) := fun t ht => by
      rw [lift1, ← hv t ht]
    refine ⟨fun t ht => by rw [hst t ht, h.level _ (hW t ht)], fun t ht => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hm t ht
    refine ⟨h1.snd, h2.snd, ?_⟩
    have h4 := h3.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ F))
    rw [ContinuousLinearMap.comp_zero, add_zero] at h4
    refine (h4.congr_deriv ?_).congr_of_eventuallyEq ?_
    · refine ContinuousLinearMap.ext fun y => ?_
      change dq L (q t, v t, t) (0, y) = _
      rw [hst t ht]
      exact ((h.fderiv_routhian (hW t ht) (q t).1 y 0).1).symm
    · filter_upwards [hI.mem_nhds ht] with s hs
      refine ContinuousLinearMap.ext fun w => ?_
      change _ = dv L (q s, v s, s) (0, w)
      rw [hst s hs]
      exact (h.fderiv_routhian (hW s hs) (q s).1 0 w).2
  · intro q v t₀ q₀ hc h₀ hm hW
    have hψd : ∀ t ∈ I, DifferentiableAt ℝ (fun s => ψ (q s, v s, s)) t := fun t ht =>
      DifferentiableAt.comp t (g := ψ) (f := fun s => (q s, v s, s)) (h.diff _ (hW t ht))
        ((hm t ht).1.differentiableAt.prodMk ((hm t ht).2.1.prodMk differentiableAt_id))
    have hψc : ContinuousOn (fun s => ψ (q s, v s, s)) I := fun t ht =>
      (hψd t ht).continuousAt.continuousWithinAt
    have hq1 : ∀ t ∈ I, HasDerivAt (fun t => q₀ + ∫ τ in t₀..t, ψ (q τ, v τ, τ))
        (ψ (q t, v t, t)) t := by
      intro t ht
      have hsub : uIcc t₀ t ⊆ I := hc.ordConnected.uIcc_subset h₀ ht
      exact (intervalIntegral.integral_hasDerivAt_right (hψc.mono hsub).intervalIntegrable
        (hψc.stronglyMeasurableAtFilter hI t ht)
        (hψc.continuousAt (hI.mem_nhds ht))).const_add q₀
    refine ⟨fun t ht => ⟨(hq1 t ht).prodMk (hm t ht).1, (hψd t ht).prodMk (hm t ht).2.1, ?_⟩,
      fun t ht => h.level _ (hW t ht) _⟩
    have h1 : HasDerivAt (fun s => c • ContinuousLinearMap.fst ℝ ℝ F
        + (dv (routhian L ψ c) (q s, v s, s)).comp (ContinuousLinearMap.snd ℝ ℝ F))
        ((dq (routhian L ψ c) (q t, v t, t)).comp (ContinuousLinearMap.snd ℝ ℝ F)) t := by
      have h2 := (hm t ht).2.2.clm_comp (hasDerivAt_const t (ContinuousLinearMap.snd ℝ ℝ F))
      rw [ContinuousLinearMap.comp_zero, add_zero] at h2
      exact h2.const_add _
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq ?_
    · refine ContinuousLinearMap.ext fun p => ?_
      change dq (routhian L ψ c) (q t, v t, t) p.2
        = dq L (lift1 ψ (q₀ + ∫ τ in t₀..t, ψ (q τ, v τ, τ)) (q t, v t, t)) p
      rw [form_split (dq L _) p, h.dq_one (hW t ht), mul_zero, zero_add]
      exact (h.fderiv_routhian (hW t ht) _ p.2 0).1
    · filter_upwards [hI.mem_nhds ht] with s hs
      refine ContinuousLinearMap.ext fun p => ?_
      change dv L (lift1 ψ (q₀ + ∫ τ in t₀..s, ψ (q τ, v τ, τ)) (q s, v s, s)) p
        = c * p.1 + dv (routhian L ψ c) (q s, v s, s) p.2
      rw [form_split (dv L _) p, h.level _ (hW s hs), mul_comm]
      congr 1
      exact ((h.fderiv_routhian (hW s hs) _ 0 p.2).2).symm

end Routh

/-! ### Similar motions and averages -/

section Homogeneous

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The function `U` is homogeneous of degree `k` on the set `Q`, which contains `c x` with each
`x`, for `c > 0`. -/
structure IsHomogeneousOn (U : (ι → E) → ℝ) (k : ℝ) (Q : Set (ι → E)) : Prop where
  isOpen : IsOpen Q
  smul_mem : ∀ c : ℝ, 0 < c → ∀ x ∈ Q, c • x ∈ Q
  eq : ∀ c : ℝ, 0 < c → ∀ x ∈ Q, U (c • x) = c ^ k * U x

variable {m : ι → ℝ} {U : (ι → E) → ℝ} {G : (ι → E) → ι → E} {Q : Set (ι → E)} {k : ℝ}

/-- The forces of a homogeneous potential of degree `k` are homogeneous of degree `k - 1`. -/
theorem IsHomogeneousOn.force (hQ : IsHomogeneousOn U k Q) (hU : HasPotential U G Q) {c : ℝ}
    (hc : 0 < c) {x : ι → E} (hx : x ∈ Q) (i : ι) : G (c • x) i = c ^ (k - 1) • G x i := by
  obtain ⟨A, hA, hA'⟩ := hU _ (hQ.smul_mem c hc x hx)
  obtain ⟨B, hB, hB'⟩ := hU x hx
  have h1 : HasFDerivAt (fun y : ι → E => c • y) (c • ContinuousLinearMap.id ℝ (ι → E)) x :=
    (hasFDerivAt_id x).const_smul c
  have h2 := HasFDerivAt.comp x (g := U) (f := fun y : ι → E => c • y) hA h1
  have h3 : HasFDerivAt (U ∘ fun y : ι → E => c • y) (c ^ k • B) x := by
    refine (hB.const_mul (c ^ k)).congr_of_eventuallyEq ?_
    filter_upwards [hQ.isOpen.mem_nhds hx] with y hy
    exact hQ.eq c hc y hy
  refine ext_inner_right ℝ fun w => ?_
  have h4 : A (c • Pi.single i w) = c ^ k * B (Pi.single i w) :=
    congrArg (fun D : (ι → E) →L[ℝ] ℝ => D (Pi.single i w)) (h2.unique h3)
  rw [map_smul, hA', hB', smul_eq_mul] at h4
  have h5 : c ^ k = c ^ (k - 1) * c := by
    rw [Real.rpow_sub_one hc.ne', div_mul_cancel₀ _ hc.ne']
  rw [h5] at h4
  rw [real_inner_smul_left]
  refine mul_left_cancel₀ hc.ne' ?_
  linear_combination -h4

/-- Euler's rule `∑ x_i · ∂U/∂x_i = k U`. -/
theorem IsHomogeneousOn.euler (hQ : IsHomogeneousOn U k Q) (hU : HasPotential U G Q)
    {x : ι → E} (hx : x ∈ Q) : ∑ i, ⟪x i, G x i⟫_ℝ = -(k * U x) := by
  obtain ⟨B, hB, hB'⟩ := hU x hx
  have h1 : HasDerivAt (fun c : ℝ => c • x) x 1 := by
    have h := (hasDerivAt_id (1 : ℝ)).smul_const x
    rwa [one_smul] at h
  have h0 : HasFDerivAt U B ((1 : ℝ) • x) := by rwa [one_smul]
  have h2 := HasFDerivAt.comp_hasDerivAt (1 : ℝ) (l := U) (f := fun c : ℝ => c • x) h0 h1
  have h3 : HasDerivAt (fun c : ℝ => c ^ k * U x) (k * U x) 1 := by
    have h := (Real.hasDerivAt_rpow_const (x := 1) (p := k) (Or.inl one_ne_zero)).mul_const (U x)
    rwa [Real.one_rpow, mul_one] at h
  have h4 : HasDerivAt (U ∘ fun c : ℝ => c • x) (k * U x) 1 := by
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with c hc
    exact hQ.eq c hc x hx
  have h5 := h2.unique h4
  rw [potential_apply hB'] at h5
  rw [← h5, neg_neg]
  exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

omit [DecidableEq ι] in
theorem kineticEnergy_smul (m : ι → ℝ) (c : ℝ) (v : ι → E) :
    kineticEnergy m (c • v) = c ^ 2 * kineticEnergy m v := by
  rw [kineticEnergy, kineticEnergy, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **Proposition (similar motions).** Let `U` be smooth on `Q` and homogeneous of degree `k`. Let
`x(t)`, `t ∈ (a, b)`, be a solution of `m_i x_i'' = -∂U/∂x_i`. For `c > 0` let `λ = c^{1 - k/2}`.
Then `y(t) = c x(t/λ)`, `t ∈ (λ a, λ b)`, is a solution too. Its velocities are `c^{k/2}` times the
old ones, its energy is `c^k` times and its angular momentum `c^{1 + k/2}` times the old one. In
Lean `U` is differentiable. -/
@[book "prop:symn-similarity"]
theorem similar_motions {G : (ι → E3) → ι → E3} {U : (ι → E3) → ℝ} {Q : Set (ι → E3)}
    (hQ : IsHomogeneousOn U k Q) (hU : HasPotential U G Q) {a b : ℝ} {x v : ℝ → ι → E3}
    (h : NewtonMotion m {p | p.1 ∈ Q} (fun p => G p.1) (Ioo a b) x v) {c l : ℝ} (hc : 0 < c)
    (hl : l = c ^ (1 - k / 2)) :
    NewtonMotion m {p | p.1 ∈ Q} (fun p => G p.1) (Ioo (l * a) (l * b)) (fun t => c • x (t / l))
      (fun t => c ^ (k / 2) • v (t / l)) ∧
    ∀ t ∈ Ioo (l * a) (l * b),
      kineticEnergy m (c ^ (k / 2) • v (t / l)) + U (c • x (t / l))
          = c ^ k * (kineticEnergy m (v (t / l)) + U (x (t / l))) ∧
        totalAngularMomentum m (c • x (t / l)) (c ^ (k / 2) • v (t / l))
          = c ^ (1 + k / 2) • totalAngularMomentum m (x (t / l)) (v (t / l)) := by
  have hl0 : 0 < l := hl ▸ Real.rpow_pos_of_pos hc _
  have h1 : c ^ (k / 2) * l = c := by
    rw [hl, ← Real.rpow_add hc, add_sub_cancel, Real.rpow_one]
  have h2 : (c ^ (k / 2)) ^ 2 = c ^ k := by
    rw [sq, ← Real.rpow_add hc, add_halves]
  have h3 : c ^ (k / 2) * l⁻¹ = c ^ (k - 1) := by
    rw [hl, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]
    congr 1
    ring
  have hmem : ∀ t ∈ Ioo (l * a) (l * b), t / l ∈ Ioo a b := fun t ht =>
    ⟨(lt_div_iff₀' hl0).mpr ht.1, (div_lt_iff₀' hl0).mpr ht.2⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s / l) l⁻¹ t := fun t => by
    have h := (hasDerivAt_id t).div_const l
    rwa [one_div] at h
  refine ⟨⟨fun t ht => hQ.smul_mem c hc _ (h.mem _ (hmem t ht)), fun t ht i => ?_,
    fun t ht i => ?_⟩, fun t ht => ⟨?_, ?_⟩⟩
  · have h4 := ((h.dx _ (hmem t ht) i).scomp t (hd t)).const_smul c
    refine h4.congr_deriv ?_
    rw [Pi.smul_apply, smul_smul]
    congr 1
    rw [← div_eq_mul_inv, div_eq_iff hl0.ne', h1]
  · have h4 := ((h.dv _ (hmem t ht) i).scomp t (hd t)).const_smul (c ^ (k / 2))
    refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · exact smul_comm (m i) (c ^ (k / 2)) (v (s / l) i)
    · rw [smul_smul, h3]
      exact (hQ.force hU hc (h.mem _ (hmem t ht)) i).symm
  · rw [kineticEnergy_smul, h2, hQ.eq c hc _ (h.mem _ (hmem t ht)), mul_add]
  · rw [totalAngularMomentum, totalAngularMomentum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, angularMomentum, angularMomentum, cross_smul, smul_cross,
      smul_smul, smul_smul, smul_smul, Real.rpow_add hc, Real.rpow_one]
    congr 1
    ring

/-- The average `⟨f⟩_τ = (1/τ) ∫ f dt` over the times from `0` to `τ`. -/
noncomputable def timeAverage (f : ℝ → ℝ) (τ : ℝ) : ℝ := τ⁻¹ * ∫ t in (0 : ℝ)..τ, f t

/-- **Proposition (virial theorem).** Let `U` be smooth on `Q` and homogeneous of degree `k`. Let
`x(t)` be a motion that exists for all `t ≥ 0`, and let all `|x_i(t)|` and `|x_i'(t)|` be bounded.
Then `2⟨T⟩_τ - k⟨U⟩_τ → 0` for `τ → ∞`, and the difference is at most `C/τ` for a constant `C`. If
`k ≠ -2`, both averages have limits, and `2⟨T⟩ = k⟨U⟩`, `⟨T⟩ = k E/(k + 2)`, `⟨U⟩ = 2 E/(k + 2)`. In
Lean the motion exists on an open interval `I` that contains all `t ≥ 0`. -/
@[book "prop:symn-virial"]
theorem virial (hm : ∀ i, 0 < m i) (hQ : IsHomogeneousOn U k Q) (hU : HasPotential U G Q)
    {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I) (hI0 : Ici 0 ⊆ I) {x v : ℝ → ι → E}
    (h : NewtonMotion m {p | p.1 ∈ Q} (fun p => G p.1) I x v) {B : ℝ}
    (hB : ∀ t, 0 ≤ t → ∀ i, ‖x t i‖ ≤ B ∧ ‖v t i‖ ≤ B) :
    (∃ C, ∀ τ, 0 < τ → |2 * timeAverage (fun t => kineticEnergy m (v t)) τ
        - k * timeAverage (fun t => U (x t)) τ| ≤ C / τ) ∧
      Tendsto (fun τ => 2 * timeAverage (fun t => kineticEnergy m (v t)) τ
        - k * timeAverage (fun t => U (x t)) τ) atTop (𝓝 0) ∧
      (k ≠ -2 → ∀ e, e = kineticEnergy m (v 0) + U (x 0) → ∃ T' U' : ℝ,
        Tendsto (timeAverage fun t => kineticEnergy m (v t)) atTop (𝓝 T') ∧
        Tendsto (timeAverage fun t => U (x t)) atTop (𝓝 U') ∧ 2 * T' = k * U' ∧
        T' = k / (k + 2) * e ∧ U' = 2 / (k + 2) * e) := by
  have hv : ∀ t ∈ I, ∀ i, ContinuousAt (fun s => v s i) t := fun t ht i => by
    have h1 := ((h.dv t ht i).continuousAt).const_smul (m i)⁻¹
    refine h1.congr (Eventually.of_forall fun s => ?_)
    exact inv_smul_smul₀ (hm i).ne' (v s i)
  have hTc : ContinuousOn (fun t => kineticEnergy m (v t)) I := fun t ht => by
    have h1 : ContinuousAt (fun s => 1 / 2 * ∑ i, m i * ‖v s i‖ ^ 2) t :=
      continuousAt_const.mul (tendsto_finsetSum _ fun i _ =>
        continuousAt_const.mul ((hv t ht i).norm.pow 2))
    exact h1.continuousWithinAt
  have hUc : ContinuousOn (fun t => U (x t)) I := fun t ht => by
    obtain ⟨A, hA, -⟩ := hU _ (h.mem t ht)
    exact (ContinuousAt.comp (f := x) hA.continuousAt
      (continuousAt_pi.mpr fun i => (h.dx t ht i).continuousAt)).continuousWithinAt
  have hsub : ∀ τ : ℝ, 0 < τ → uIcc 0 τ ⊆ I := fun τ hτ t ht => by
    rw [uIcc_of_le hτ.le] at ht
    exact hI0 ht.1
  have hTi : ∀ τ : ℝ, 0 < τ → IntervalIntegrable (fun t => kineticEnergy m (v t))
      MeasureTheory.volume 0 τ := fun τ hτ => (hTc.mono (hsub τ hτ)).intervalIntegrable
  have hUi : ∀ τ : ℝ, 0 < τ → IntervalIntegrable (fun t => U (x t)) MeasureTheory.volume 0 τ :=
    fun τ hτ => (hUc.mono (hsub τ hτ)).intervalIntegrable
  have hG : ∀ t ∈ I, HasDerivAt (fun s => ∑ i, ⟪x s i, m i • v s i⟫_ℝ)
      (2 * kineticEnergy m (v t) - k * U (x t)) t := by
    intro t ht
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (h.dx t ht i).inner ℝ (h.dv t ht i)
    refine h1.congr_deriv ?_
    rw [Finset.sum_add_distrib, hQ.euler hU (h.mem t ht), kineticEnergy, ← mul_assoc,
      Finset.mul_sum, neg_add_eq_sub]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hint : ∀ τ : ℝ, 0 < τ → 2 * timeAverage (fun t => kineticEnergy m (v t)) τ
      - k * timeAverage (fun t => U (x t)) τ
        = τ⁻¹ * ((∑ i, ⟪x τ i, m i • v τ i⟫_ℝ) - ∑ i, ⟪x 0 i, m i • v 0 i⟫_ℝ) := by
    intro τ hτ
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hG t (hsub τ hτ ht)) (((hTi τ hτ).const_mul 2).sub ((hUi τ hτ).const_mul k))
    rw [intervalIntegral.integral_sub ((hTi τ hτ).const_mul 2) ((hUi τ hτ).const_mul k),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    rw [← h1, timeAverage, timeAverage]
    ring
  have hbd : ∀ t : ℝ, 0 ≤ t → |∑ i, ⟪x t i, m i • v t i⟫_ℝ| ≤ ∑ i, B * (m i * B) := by
    intro t ht
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hm i)]
    have h1 := hB t ht i
    exact mul_le_mul h1.1 (mul_le_mul_of_nonneg_left h1.2 (hm i).le) (by have := hm i; positivity)
      ((norm_nonneg _).trans h1.1)
  have hC : ∀ τ : ℝ, 0 < τ → |2 * timeAverage (fun t => kineticEnergy m (v t)) τ
      - k * timeAverage (fun t => U (x t)) τ| ≤ (2 * ∑ i, B * (m i * B)) / τ := by
    intro τ hτ
    rw [hint τ hτ, abs_mul, abs_of_pos (inv_pos.mpr hτ), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hτ).le
    refine (abs_sub _ _).trans ?_
    linarith [hbd τ hτ.le, hbd 0 le_rfl]
  have hlim : Tendsto (fun τ => 2 * timeAverage (fun t => kineticEnergy m (v t)) τ
      - k * timeAverage (fun t => U (x t)) τ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun τ : ℝ => (2 * ∑ i, B * (m i * B)) / τ) atTop (𝓝 0) :=
      Tendsto.div_atTop (a := 2 * ∑ i, B * (m i * B)) tendsto_const_nhds tendsto_id
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    exact hC τ hτ
  refine ⟨⟨_, hC⟩, hlim, fun hk e he => ?_⟩
  have hk2 : k + 2 ≠ 0 := fun h0 => hk (by linarith)
  have hsum : ∀ τ : ℝ, 0 < τ → timeAverage (fun t => kineticEnergy m (v t)) τ
      + timeAverage (fun t => U (x t)) τ = e := by
    intro τ hτ
    rw [timeAverage, timeAverage, ← mul_add, ← intervalIntegral.integral_add (hTi τ hτ) (hUi τ hτ)]
    have h1 : ∫ t in (0 : ℝ)..τ, (kineticEnergy m (v t) + U (x t)) = ∫ _ in (0 : ℝ)..τ, e :=
      intervalIntegral.integral_congr fun t ht => by
        rw [he]
        exact energy_conserved hm hU hI hc h (hsub τ hτ ht) (hI0 (mem_Ici.mpr le_rfl))
    rw [h1, intervalIntegral.integral_const, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ hτ.ne']
  refine ⟨k / (k + 2) * e, 2 / (k + 2) * e, ?_, ?_, by ring, rfl, rfl⟩
  · have h1 : Tendsto (fun τ => k / (k + 2) * e + (k + 2)⁻¹
        * (2 * timeAverage (fun t => kineticEnergy m (v t)) τ
          - k * timeAverage (fun t => U (x t)) τ)) atTop (𝓝 (k / (k + 2) * e + (k + 2)⁻¹ * 0)) :=
      tendsto_const_nhds.add (hlim.const_mul _)
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [← hsum τ hτ]
    field_simp
    ring
  · have h1 : Tendsto (fun τ => 2 / (k + 2) * e - (k + 2)⁻¹
        * (2 * timeAverage (fun t => kineticEnergy m (v t)) τ
          - k * timeAverage (fun t => U (x t)) τ)) atTop (𝓝 (2 / (k + 2) * e - (k + 2)⁻¹ * 0)) :=
      tendsto_const_nhds.sub (hlim.const_mul _)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [← hsum τ hτ]
    field_simp
    ring

end Homogeneous

/-! ### The Kepler problem -/

/-- The Lagrangian `L = ½ m |v|² + k/|x|` of the Kepler problem. -/
noncomputable def keplerL (m k : ℝ) (z : E3 × E3 × ℝ) : ℝ := 1 / 2 * m * ‖z.2.1‖ ^ 2 + k / ‖z.1‖

theorem dv_keplerL (m k : ℝ) {x : E3} (hx : x ≠ 0) (v w : E3) (t : ℝ) :
    dv (keplerL m k) (x, v, t) w = m * ⟪v, w⟫_ℝ := by
  have h1 : DifferentiableAt ℝ (keplerL m k) (x, v, t) := by
    have h2 : DifferentiableAt ℝ (fun z : E3 × E3 × ℝ => z.2.1) (x, v, t) :=
      differentiableAt_fst.comp _ differentiableAt_snd
    have h3 : DifferentiableAt ℝ (fun z : E3 × E3 × ℝ => ‖z.1‖) (x, v, t) :=
      DifferentiableAt.norm ℝ differentiableAt_fst hx
    have h4 : DifferentiableAt ℝ (fun z : E3 × E3 × ℝ => ‖z.1‖⁻¹) (x, v, t) :=
      h3.inv (norm_pos_iff.mpr hx).ne'
    have h5 := ((h2.norm_sq ℝ).const_mul (1 / 2 * m)).add (h4.const_mul k)
    exact h5
  have h2 : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    rwa [one_smul] at h
  have h3 : HasDerivAt (fun s : ℝ => (x, v + s • w, t)) (0, w, 0) 0 :=
    (hasDerivAt_const _ _).prodMk (h2.prodMk (hasDerivAt_const _ _))
  have h0 : v + (0 : ℝ) • w = v := by rw [zero_smul, add_zero]
  have h4 : HasFDerivAt (keplerL m k) (fderiv ℝ (keplerL m k) (x, v, t))
      (x, v + (0 : ℝ) • w, t) := by
    rw [h0]
    exact h1.hasFDerivAt
  have h5 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := keplerL m k)
    (f := fun s : ℝ => (x, v + s • w, t)) h4 h3
  have h6 : HasDerivAt (keplerL m k ∘ fun s : ℝ => (x, v + s • w, t)) _ 0 :=
    (h2.norm_sq.const_mul (1 / 2 * m)).add_const (k / ‖x‖)
  rw [dv_apply]
  refine (h5.unique h6).trans ?_
  rw [h0]
  ring

/-- **Proposition (the Runge-Lenz vector is not a Noether integral of space).** Let `L = ½ m |v|² +
k/|x|` on `Q = ℝ³ \ {0}` with `k > 0`, and let `w ≠ 0`. There are no smooth vector field `X` and no
smooth function `f` on `Q` with `A · w = I_X - f` on `TQ`. In Lean there are no such maps at all,
smooth or not. -/
@[book "prop:symn-not-from-space"]
theorem rungeLenz_not_from_space {m k : ℝ} (hm : 0 < m) {w : E3} (hw : w ≠ 0) :
    ¬ ∃ (X : E3 → E3) (f : E3 → ℝ), ∀ x : E3, x ≠ 0 → ∀ v : E3,
      ⟪rungeLenz m k x v, w⟫_ℝ = noetherIntegral (keplerL m k) X (x, v, 0) - f x := by
  rintro ⟨X, f, h⟩
  have h1 : ∀ v : E3, m * ‖cross w v‖ ^ 2 - k * ‖w‖ = m * ⟪v, X w⟫_ℝ - f w := fun v => by
    have h2 := h w hw v
    rwa [inner_rungeLenz m k w v hw, noetherIntegral, dv_keplerL m k hw] at h2
  have h2 : ∀ v : E3, cross w v = 0 := fun v => by
    have h3 := h1 v
    have h4 := h1 (-v)
    have h5 := h1 0
    have h6 : cross w (-v) = -cross w v := by vec3
    have h7 : cross w 0 = 0 := by vec3
    rw [h6, norm_neg, inner_neg_left] at h4
    rw [h7, norm_zero, inner_zero_left] at h5
    have h8 : m * ‖cross w v‖ ^ 2 = 0 := by linear_combination (h3 + h4) / 2 - h5
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_zero.mp h8).resolve_left hm.ne'))
  apply hw
  have h3 : ∀ v : E3, ∀ i, cross w v i = 0 := fun v i => by
    rw [h2 v]
    rfl
  have a1 : w 2 * 1 - w 0 * 0 = 0 := h3 !₂[1, 0, 0] 1
  have a2 : w 0 * 0 - w 1 * 1 = 0 := h3 !₂[1, 0, 0] 2
  have a3 : w 0 * 1 - w 1 * 0 = 0 := h3 !₂[0, 1, 0] 2
  refine ext3 ?_ ?_ ?_
  · change w 0 = 0
    linarith
  · change w 1 = 0
    linarith
  · change w 2 = 0
    linarith

/-- The elliptic motion with the semi-major axis `a` and the eccentricity `e`, for all times. -/
theorem exists_elliptic_motion {m k a e : ℝ} (hm : 0 < m) (hk : 0 < k) (ha : 0 < a) (he : 0 ≤ e)
    (he' : e < 1) : ∃ x v : ℝ → E3, KeplerMotion m k univ x v ∧
      HasMoment m (√(m * k * a * (1 - e ^ 2))) univ x v ∧
        ∀ t, 1 / 2 * m * ‖v t‖ ^ 2 + -k / ‖x t‖ = -k / (2 * a) := by
  have hmono := strictMono_kepler he he'
  choose u hu using fun l => ((kepler_unique he he').1 l).exists
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = √(k / (m * a ^ 3)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = √(1 - e ^ 2) := ⟨_, rfl⟩
  have hn2 : n ^ 2 = k / (m * a ^ 3) := by
    rw [hn]
    exact Real.sq_sqrt (by positivity)
  have hn0 : 0 ≤ n := hn ▸ Real.sqrt_nonneg _
  have he1 : 0 ≤ 1 - e ^ 2 := by nlinarith
  have hb2 : b ^ 2 = 1 - e ^ 2 := by
    rw [hb]
    exact Real.sq_sqrt he1
  have hb0 : 0 ≤ b := hb ▸ Real.sqrt_nonneg _
  have hD : ∀ s : ℝ, 0 < 1 - e * Real.cos s := fun s => by
    nlinarith [Real.cos_le_one s, Real.neg_one_le_cos s]
  have hucont : Continuous u := by
    have h1 : StrictMono u := fun p q hpq => by
      refine hmono.lt_iff_lt.mp ?_
      simp only [hu]
      exact hpq
    refine h1.monotone.continuous_of_surjective fun s => ⟨s - e * Real.sin s, ?_⟩
    refine hmono.injective ?_
    simp only [hu]
  have hud : ∀ l, HasDerivAt u (1 - e * Real.cos (u l))⁻¹ l := fun l => by
    have h1 : HasDerivAt (fun s : ℝ => s - e * Real.sin s) (1 - e * Real.cos (u l)) (u l) :=
      (hasDerivAt_id _).sub ((Real.hasDerivAt_sin _).const_mul e)
    exact h1.of_local_left_inverse hucont.continuousAt (hD _).ne' (Eventually.of_forall hu)
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, ∀ t, w t = u (n * t) := ⟨_, fun _ => rfl⟩
  have hwd : ∀ t, HasDerivAt w (n / (1 - e * Real.cos (w t))) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => n * t) n t := by
      have h := (hasDerivAt_id t).const_mul n
      rwa [mul_one] at h
    have h2 := HasDerivAt.comp t (h₂ := u) (h := fun t : ℝ => n * t) (hud (n * t)) h1
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall hw)).congr_deriv ?_
    rw [hw t]
    ring
  have hsc : ∀ t, Real.sin (w t) ^ 2 = 1 - Real.cos (w t) ^ 2 := fun t => Real.sin_sq _
  have hnorm : ∀ t, ‖(!₂[a * (Real.cos (w t) - e), a * b * Real.sin (w t), 0] : E3)‖
      = a * (1 - e * Real.cos (w t)) := fun t => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_pos ha (hD _)).le, norm_sq3]
    change (a * (Real.cos (w t) - e)) ^ 2 + (a * b * Real.sin (w t)) ^ 2 + (0 : ℝ) ^ 2 = _
    linear_combination (a ^ 2 * Real.sin (w t) ^ 2) * hb2 + a ^ 2 * (1 - e ^ 2) * hsc t
  refine ⟨fun t => !₂[a * (Real.cos (w t) - e), a * b * Real.sin (w t), 0],
    fun t => !₂[-(a * n) * (Real.sin (w t) / (1 - e * Real.cos (w t))),
      a * b * n * (Real.cos (w t) / (1 - e * Real.cos (w t))), 0],
    ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩, fun t _ => ?_, fun t => ?_⟩
  · exact norm_pos_iff.mp ((hnorm t).symm ▸ mul_pos ha (hD _))
  · refine hasDerivAt3.mpr fun i => ?_
    fin_cases i
    · refine (((hwd t).cos.sub_const e).const_mul a).congr_deriv ?_
      change _ = -(a * n) * (Real.sin (w t) / (1 - e * Real.cos (w t)))
      ring
    · refine ((hwd t).sin.const_mul (a * b)).congr_deriv ?_
      change _ = a * b * n * (Real.cos (w t) / (1 - e * Real.cos (w t)))
      ring
    · exact hasDerivAt_const t (0 : ℝ)
  · obtain ⟨D, hd⟩ : ∃ D, D = 1 - e * Real.cos (w t) := ⟨_, rfl⟩
    have hD0 := (hD (w t)).ne'
    have hden : HasDerivAt (fun s => 1 - e * Real.cos (w s))
        (e * (Real.sin (w t) * (n / (1 - e * Real.cos (w t))))) t := by
      refine (((hwd t).cos.const_mul e).const_sub 1).congr_deriv ?_
      ring
    have hfac : m * n ^ 2 * a ^ 3 = k := by
      rw [hn2]
      field_simp
    have key : -(k / (a * (1 - e * Real.cos (w t))) ^ 2) / (a * (1 - e * Real.cos (w t)))
        = -(m * n ^ 2) / (1 - e * Real.cos (w t)) ^ 3 := by
      rw [← hfac]
      field_simp
    refine hasDerivAt3.mpr fun i => ?_
    rw [centralForce, hnorm t, key]
    fin_cases i
    · refine ((((hwd t).sin.div hden hD0).const_mul (-(a * n))).const_mul m).congr_deriv ?_
      change _ = -(m * n ^ 2) / (1 - e * Real.cos (w t)) ^ 3 * (a * (Real.cos (w t) - e))
      rw [← hd]
      linear_combination (m * a * n ^ 2 * D⁻¹ ^ 3) * (e * hsc t - Real.cos (w t) * hd)
    · refine ((((hwd t).cos.div hden hD0).const_mul (a * b * n)).const_mul m).congr_deriv ?_
      change _ = -(m * n ^ 2) / (1 - e * Real.cos (w t)) ^ 3 * (a * b * Real.sin (w t))
      rw [← hd]
      linear_combination -(m * a * b * n ^ 2 * D⁻¹ ^ 3 * Real.sin (w t)) * hd
    · refine ((hasDerivAt_const t (0 : ℝ)).const_mul m).congr_deriv ?_
      change m * 0 = -(m * n ^ 2) / (1 - e * Real.cos (w t)) ^ 3 * 0
      rw [mul_zero, mul_zero]
  · obtain ⟨D, hd⟩ : ∃ D, D = 1 - e * Real.cos (w t) := ⟨_, rfl⟩
    have hDi : D * D⁻¹ = 1 := mul_inv_cancel₀ (hd ▸ (hD (w t)).ne')
    have hM : √(m * k * a * (1 - e ^ 2)) = m * a ^ 2 * b * n := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      have h1 : m * n ^ 2 * a ^ 3 = k := by
        rw [hn2]
        field_simp
      linear_combination -(m * a * b ^ 2) * h1 - m * k * a * hb2
    rw [hM]
    refine ext3 ?_ ?_ ?_
    · change m * (a * b * Real.sin (w t) * 0 - 0 * _) = 0
      ring
    · change m * (0 * _ - a * (Real.cos (w t) - e) * 0) = 0
      ring
    · change m * (a * (Real.cos (w t) - e)
          * (a * b * n * (Real.cos (w t) / (1 - e * Real.cos (w t))))
        - a * b * Real.sin (w t) * (-(a * n) * (Real.sin (w t) / (1 - e * Real.cos (w t)))))
          = m * a ^ 2 * b * n
      rw [← hd]
      linear_combination (m * a ^ 2 * b * n) * (D⁻¹ * hsc t - D⁻¹ * hd + hDi)
  · obtain ⟨D, hd⟩ : ∃ D, D = 1 - e * Real.cos (w t) := ⟨_, rfl⟩
    have hDi : D * D⁻¹ = 1 := mul_inv_cancel₀ (hd ▸ (hD (w t)).ne')
    have haj : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    have h1 : k = m * n ^ 2 * a ^ 3 := by
      rw [hn2]
      field_simp
    rw [hnorm t, norm_sq3]
    change 1 / 2 * m * ((-(a * n) * (Real.sin (w t) / (1 - e * Real.cos (w t)))) ^ 2
      + (a * b * n * (Real.cos (w t) / (1 - e * Real.cos (w t)))) ^ 2 + (0 : ℝ) ^ 2) + _ = _
    rw [mul_pow (-(a * n)), mul_pow (a * b * n), div_pow, div_pow, hsc t, h1]
    rw [show (a * b * n) ^ 2 = a ^ 2 * n ^ 2 * (1 - e ^ 2) by rw [← hb2]; ring, ← hd]
    linear_combination (m * n ^ 2 * a ^ 2) * (-(1 / 2) * D⁻¹ ^ 2 * (1 - D + e * Real.cos (w t)) * hd
      + D⁻¹ * hDi - 1 / 2 * (D * D⁻¹ + 1) * hDi) + m * n ^ 2 * a ^ 2 * (1 / 2 - D⁻¹) * haj

/-- **Proposition (orbits of one energy).** Consider motions of the Kepler problem with `M ≠ 0` and
a fixed energy `E < 0`. 1. All their orbits have the same semi-major axis `a = -k/(2E)` and the same
period. 2. Every eccentricity `0 ≤ e < 1` occurs. 3. For `D = √(m/(-2E)) A` we have `M · D = 0` and
`|M|² + |D|² = m k²/(-2E)`. In Lean the axes are chosen with `M = |M| e_3`. The eccentricity is `e =
√(1 + 2 E M²/(m k²))`, the orbit is the ellipse with the axes `a` and `a √(1 - e²)` and with a focus
at the center, and the least period is `2π √(m a³/k)`. -/
@[book "prop:symn-same-axis"]
theorem orbits_of_one_energy {m k E a : ℝ} (hm : 0 < m) (hk : 0 < k) (hE0 : E < 0)
    (ha : a = -k / (2 * E)) :
    (∀ (M : ℝ) (x v : ℝ → E3), 0 < M → KeplerMotion m k univ x v → HasMoment m M univ x v →
      (∀ t, 1 / 2 * m * ‖v t‖ ^ 2 + -k / ‖x t‖ = E) →
      (∃ (e θ₀ : ℝ) (u : ℝ → ℝ), 0 ≤ e ∧ e < 1 ∧ e = √(1 + 2 * E * M ^ 2 / (m * k ^ 2)) ∧ ∀ t,
        x t 0 * Real.cos θ₀ + x t 1 * Real.sin θ₀ = a * (Real.cos (u t) - e) ∧
        x t 1 * Real.cos θ₀ - x t 0 * Real.sin θ₀ = a * √(1 - e ^ 2) * Real.sin (u t)) ∧
      Function.Periodic x (2 * Real.pi * √(m * a ^ 3 / k)) ∧
      ∀ P, 0 < P → Function.Periodic x P → 2 * Real.pi * √(m * a ^ 3 / k) ≤ P) ∧
    (∀ e, 0 ≤ e → e < 1 → ∃ (M : ℝ) (x v : ℝ → E3), 0 < M ∧ KeplerMotion m k univ x v ∧
      HasMoment m M univ x v ∧ (∀ t, 1 / 2 * m * ‖v t‖ ^ 2 + -k / ‖x t‖ = E) ∧
      e = √(1 + 2 * E * M ^ 2 / (m * k ^ 2))) ∧
    ∀ x v : E3, x ≠ 0 → 1 / 2 * m * ‖v‖ ^ 2 + -k / ‖x‖ = E →
      ⟪angularMomentum m x v, √(m / (-2 * E)) • rungeLenz m k x v⟫_ℝ = 0 ∧
      ‖angularMomentum m x v‖ ^ 2 + ‖√(m / (-2 * E)) • rungeLenz m k x v‖ ^ 2
        = m * k ^ 2 / (-2 * E) := by
  have ha0 : 0 < a := by
    rw [ha]
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hEa : -k / (2 * a) = E := by
    rw [ha]
    field_simp
  refine ⟨fun M x v hM h hmom hE => ?_, fun e he he' => ?_, fun x v hx hE => ?_⟩
  · have h1 := kepler_third_law hm hk hM hE0 ha h hmom hE
    refine ⟨?_, h1.1, h1.2.1⟩
    obtain ⟨⟨θ₀, t₀, u, -, -, h2⟩, -⟩ := kepler_equation hm hk hM hE0 ha rfl rfl h hmom hE
    refine ⟨_, θ₀, u, Real.sqrt_nonneg _, ?_, rfl, fun t => (h2 t).2.2⟩
    rw [Real.sqrt_lt' one_pos]
    have h3 : 2 * E * M ^ 2 / (m * k ^ 2) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by positivity)) (by positivity)
    linarith
  · have he1 : 0 < 1 - e ^ 2 := by nlinarith
    obtain ⟨x, v, h1, h2, h3⟩ := exists_elliptic_motion hm hk ha0 he he'
    have hpos : 0 < m * k * a * (1 - e ^ 2) := by positivity
    refine ⟨_, x, v, Real.sqrt_pos.mpr hpos, h1, h2, fun t => (h3 t).trans hEa, ?_⟩
    have h4 : 1 + 2 * E * √(m * k * a * (1 - e ^ 2)) ^ 2 / (m * k ^ 2) = e ^ 2 := by
      rw [Real.sq_sqrt hpos.le, ← hEa]
      field_simp
      ring
    rw [h4, Real.sqrt_sq he]
  · have h1 : ⟪angularMomentum m x v, rungeLenz m k x v⟫_ℝ = 0 := by
      have h2 : ⟪angularMomentum m x v, x⟫_ℝ = 0 := by
        rw [angularMomentum, real_inner_smul_left, real_inner_comm, inner_cross_left, mul_zero]
      rw [rungeLenz, inner_sub_right, inner_cross_right, inner_smul_right, inner_smul_right, h2,
        mul_zero, mul_zero, sub_zero]
    refine ⟨by rw [inner_smul_right, h1, mul_zero], ?_⟩
    have h2 : 0 < m / (-2 * E) := div_pos hm (by linarith)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h2.le,
      norm_sq_rungeLenz m k x v hx, hE, angularMomentum, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    have h3 := hE0.ne
    field_simp
    ring

end Math3.C8
