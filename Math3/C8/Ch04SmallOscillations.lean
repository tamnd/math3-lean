/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Math3.Core
import Math3.C8.Ch02LagrangianMechanics
import Math3.C8.Stability

/-!
# C8 Chapter 4: Small oscillations

The statements of Chapter 4 of C8 Classical Mechanics. The chapter studies a system near a point of
rest: when the point is stable, the linearized system, its normal modes and frequencies, and the
min-max values of the squared frequencies. Then it finds the response to a periodic force, and it
studies equations with a periodic coefficient, with the pendulum whose pivot shakes.

In Lean the coordinates are a point of a space `E` of finite dimension, and a symmetric matrix is a
symmetric bilinear form on `E`. The quadratic function of the form `A` is `quad A x = A x x / 2`. A
normal basis `s` of the forms `A` (kinetic) and `B` (potential) has `A (s i) (s j) = δᵢⱼ` and
`B (s i) (s j) = lam i δᵢⱼ`, so `lam i` is the square of the frequency of the mode `s i`.

The book makes some of these statements for every manifold `Q`. Where Lean has only the case of an
open set of a vector space, the docstring says so, and the declaration has no `book` attribute.
-/

namespace Math3.C8

open Filter Set Topology Metric
open scoped ContDiff

/-! ### Natural systems in a chart -/

section Natural

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous bilinear form as a bilinear form of linear algebra. -/
noncomputable def toForm (A : E →L[ℝ] E →L[ℝ] ℝ) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun x y => A x y) (fun x y z => by rw [map_add]; rfl)
    (fun c x y => by rw [map_smul]; rfl) (fun x y z => map_add (A x) y z)
    fun c x y => map_smul (A x) c y

theorem toForm_apply (A : E →L[ℝ] E →L[ℝ] ℝ) (x y : E) : toForm A x y = A x y := rfl

/-- A positive definite form is at least `c |v|²` with a constant `c > 0`. -/
theorem exists_pos_bound [FiniteDimensional ℝ E] (A : E →L[ℝ] E →L[ℝ] ℝ)
    (h : ∀ v, v ≠ 0 → 0 < A v v) : ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ A v v := by
  have hunit : ∀ v : E, v ≠ 0 → ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := fun v hv => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hscale : ∀ v : E, v ≠ 0 → A v v = ‖v‖ ^ 2 * A (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := fun v hv => by
    have h1 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
  rcases (sphere (0 : E) 1).eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun v => ?_⟩
    by_cases hv : v = 0
    · rw [hv, norm_zero, map_zero]
      norm_num
    · exact absurd (h0 ▸ hunit v hv) (notMem_empty _)
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn h0
      (f := fun v => A v v) (A.continuous.clm_apply continuous_id).continuousOn
    have hu0 : u ≠ 0 := fun h1 => by
      rw [h1, mem_sphere_zero_iff_norm, norm_zero] at hu
      exact zero_ne_one hu
    refine ⟨A u u, h u hu0, fun v => ?_⟩
    by_cases hv : v = 0
    · rw [hv, norm_zero, map_zero]
      norm_num
    · rw [hscale v hv, mul_comm]
      exact mul_le_mul_of_nonneg_left (hmin (hunit v hv)) (by positivity)

/-- The derivative of `½ A(q, q)` for a symmetric form `A` is `A(q, ·)`. -/
theorem hasFDerivAt_half (A : E →L[ℝ] E →L[ℝ] ℝ) (hA : ∀ u w, A u w = A w u) (q : E) :
    HasFDerivAt (fun q => 1 / 2 * A q q) (A q) q := by
  refine ((A.hasFDerivAt.clm_apply (hasFDerivAt_id q)).const_mul (1 / 2)).congr_fderiv ?_
  ext w
  change 1 / 2 * (A q w + A w q) = A q w
  rw [hA w q]
  ring

end Natural

/-- A natural mechanical system `L = T - U` in a chart: the chart has the open set `Ω` of the space
`E` as its image, `T = ½ G(q)(v, v)` is the kinetic energy, and `U` is the potential energy. -/
structure NaturalSystem (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The set of the coordinates. -/
  Ω : Set E
  isOpen_Ω : IsOpen Ω
  /-- The metric of the kinetic energy. -/
  G : E → E →L[ℝ] E →L[ℝ] ℝ
  /-- The potential energy. -/
  U : E → ℝ
  smooth_G : ContDiffOn ℝ ∞ G Ω
  smooth_U : ContDiffOn ℝ ∞ U Ω
  symm : ∀ q u w, G q u w = G q w u
  pos : ∀ q ∈ Ω, ∀ v, v ≠ 0 → 0 < G q v v

namespace NaturalSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : NaturalSystem E)

/-- The Lagrangian `L(q, v) = ½ G(q)(v, v) - U(q)`. -/
noncomputable def L (x : E × E) : ℝ := 1 / 2 * S.G x.1 x.2 x.2 - S.U x.1

/-- The field `Z(q, v) = (v, a(q, v))` of the motions. -/
noncomputable def Z : E × E → E × E := motionField S.L

theorem auto_L : auto S.L = naturalL S.G S.U := rfl

theorem contDiffAt_G {q : E} (hq : q ∈ S.Ω) : ContDiffAt ℝ ∞ S.G q :=
  S.smooth_G.contDiffAt (S.isOpen_Ω.mem_nhds hq)

theorem contDiffAt_U {q : E} (hq : q ∈ S.Ω) : ContDiffAt ℝ ∞ S.U q :=
  S.smooth_U.contDiffAt (S.isOpen_Ω.mem_nhds hq)

theorem hasFDerivAt_G {q : E} (hq : q ∈ S.Ω) : HasFDerivAt S.G (fderiv ℝ S.G q) q :=
  ((S.contDiffAt_G hq).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_U {q : E} (hq : q ∈ S.Ω) : HasFDerivAt S.U (fderiv ℝ S.U q) q :=
  ((S.contDiffAt_U hq).differentiableAt (by simp)).hasFDerivAt

theorem contDiffAt_L {q : E} (hq : q ∈ S.Ω) (v : E) : ContDiffAt ℝ ∞ S.L (q, v) := by
  have h1 : ContDiffAt ℝ ∞ (fun x : E × E => S.G x.1) (q, v) :=
    ContDiffAt.comp (q, v) (g := S.G) (S.contDiffAt_G hq) contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun x : E × E => S.U x.1) (q, v) :=
    ContDiffAt.comp (q, v) (g := S.U) (S.contDiffAt_U hq) contDiffAt_fst
  exact (contDiffAt_const.mul ((h1.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd)).sub h2

theorem nonneg {q : E} (hq : q ∈ S.Ω) (v : E) : 0 ≤ S.G q v v := by
  by_cases hv : v = 0
  · rw [hv, map_zero]
  · exact (S.pos q hq v hv).le

theorem dq_L {q : E} (hq : q ∈ S.Ω) (v : E) (t : ℝ) (w : E) :
    dq (auto S.L) (q, v, t) w = 1 / 2 * fderiv ℝ S.G q w v v - fderiv ℝ S.U q w := by
  have h1 := ((((S.hasFDerivAt_G hq).clm_apply (hasFDerivAt_const v q)).clm_apply
    (hasFDerivAt_const v q)).const_mul (1 / 2)).sub (S.hasFDerivAt_U hq)
  rw [dq_eq ((contDiffAt_auto (S.contDiffAt_L hq v)).differentiableAt (by simp)) h1]
  change 1 / 2 * (S.G q v 0 + (S.G q 0 v + fderiv ℝ S.G q w v v)) - fderiv ℝ S.U q w = _
  rw [map_zero, map_zero, zero_apply, zero_add, zero_add]

theorem dv_L {q : E} (hq : q ∈ S.Ω) (v : E) (t : ℝ) : dv (auto S.L) (q, v, t) = S.G q v := by
  refine dv_eq ((contDiffAt_auto (S.contDiffAt_L hq v)).differentiableAt (by simp)) ?_
  exact (hasFDerivAt_half (S.G q) (S.symm q) v).sub_const (S.U q)

theorem fderiv_dv {q : E} (hq : q ∈ S.Ω) (v : E) (t : ℝ) (y w : E) (r : ℝ) :
    fderiv ℝ (dv (auto S.L)) (q, v, t) (y, w, r) = S.G q w + fderiv ℝ S.G q y v := by
  have hev : dv (auto S.L) =ᶠ[𝓝 (q, v, t)] fun z => S.G z.1 z.2.1 := by
    filter_upwards [(S.isOpen_Ω.preimage continuous_fst).mem_nhds hq] with z hz
    exact S.dv_L hz z.2.1 z.2.2
  have h1 : HasFDerivAt (fun z : E × E × ℝ => S.G z.1)
      ((fderiv ℝ S.G q).comp (ContinuousLinearMap.fst ℝ E (E × ℝ))) (q, v, t) :=
    HasFDerivAt.comp (q, v, t) (g := S.G) (S.hasFDerivAt_G hq) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : E × E × ℝ => z.2.1)
      ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))) (q, v, t) :=
    ContinuousLinearMap.hasFDerivAt
      ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ)))
  rw [hev.fderiv_eq, (h1.clm_apply h2).fderiv]
  rfl

theorem hessV_L {q : E} (hq : q ∈ S.Ω) (v : E) (t : ℝ) :
    hessV (auto S.L) (q, v, t) = S.G q := by
  ext w u
  change fderiv ℝ (dv (auto S.L)) (q, v, t) (0, w, 0) u = _
  rw [S.fderiv_dv hq, map_zero, zero_apply, add_zero]

/-- The matrix `G(q)` is invertible, since it is positive definite. -/
theorem isInvertible [FiniteDimensional ℝ E] {q : E} (hq : q ∈ S.Ω) : (S.G q).IsInvertible := by
  have h1 : Function.Injective (S.G q : E →ₗ[ℝ] E →L[ℝ] ℝ) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    by_contra hne
    have h2 : S.G q v v = 0 := congrArg (fun A : E →L[ℝ] ℝ => A v) hv
    exact (S.pos q hq v hne).ne' h2
  have h2 : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm.trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq
  exact ⟨(LinearMap.linearEquivOfInjective _ h1 h2).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- The motions of a natural system are the solutions of its field, as long as they stay in the
chart. -/
theorem isMotion_iff [FiniteDimensional ℝ E] {I : Set ℝ} {q v : ℝ → E}
    (h : ∀ t ∈ I, q t ∈ S.Ω) : IsMotion (auto S.L) I q v
      ↔ ∀ t ∈ I, HasDerivAt (fun s => (q s, v s)) (S.Z (q t, v t)) t := by
  refine isMotion_auto_iff (fun t ht => (S.contDiffAt_L (h t ht) _).of_le
    ENat.LEInfty.out) fun t ht => ?_
  rw [S.hessV_L (h t ht)]
  exact S.isInvertible (h t ht)

/-- The equation of the acceleration:
`G(q)(a, w) = ½ D_w G(q)(v, v) - D_w U(q) - D_v G(q)(v, w)` for each `w`. -/
theorem Z_snd [FiniteDimensional ℝ E] {q : E} (hq : q ∈ S.Ω) (v w : E) :
    S.G q (S.Z (q, v)).2 w = 1 / 2 * fderiv ℝ S.G q w v v - fderiv ℝ S.U q w
      - fderiv ℝ S.G q v v w := by
  obtain ⟨e, he⟩ := S.isInvertible hq
  have h : S.G q (accel (auto S.L) (q, v, 0))
      = dq (auto S.L) (q, v, 0) - fderiv ℝ (dv (auto S.L)) (q, v, 0) (v, 0, 1) := by
    rw [accel, S.hessV_L hq, ← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply _
  change S.G q (accel (auto S.L) (q, v, 0)) w = _
  rw [h, sub_apply, S.dq_L hq, S.fderiv_dv hq, map_zero, zero_add]

theorem contDiffAt_Z [FiniteDimensional ℝ E] {q : E} (hq : q ∈ S.Ω) (v : E) :
    ContDiffAt ℝ ∞ S.Z (q, v) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine contDiffAt_motionField (S.contDiffAt_L hq v) ?_
  change (hessV (auto S.L) (q, v, 0)).IsInvertible
  rw [S.hessV_L hq]
  exact S.isInvertible hq

/-- Two vectors with the same products in the metric are equal. -/
theorem ext_G {q : E} (hq : q ∈ S.Ω) {a b : E} (h : ∀ w, S.G q a w = S.G q b w) : a = b := by
  by_contra hne
  have h1 := S.pos q hq (a - b) (sub_ne_zero.mpr hne)
  rw [(S.G q).map_sub a b, sub_apply, h, sub_self] at h1
  exact lt_irrefl _ h1

/-! ### Equilibria -/

/-- The zeros of the field `Z` are the points `(p, 0)` with `dU(p) = 0`. -/
theorem Z_eq_zero [FiniteDimensional ℝ E] {p : E} (hp : p ∈ S.Ω) (v : E) :
    S.Z (p, v) = 0 ↔ v = 0 ∧ fderiv ℝ S.U p = 0 := by
  constructor
  · intro h
    have hv : v = 0 := congrArg Prod.fst h
    refine ⟨hv, ?_⟩
    ext w
    have h1 := S.Z_snd hp v w
    rw [h, hv] at h1
    simp only [Prod.snd_zero, map_zero, zero_apply, mul_zero] at h1
    rw [zero_apply]
    linarith
  · rintro ⟨rfl, hU⟩
    refine Prod.ext rfl (S.ext_G hp fun w => ?_)
    rw [S.Z_snd hp, hU]
    simp only [Prod.snd_zero, map_zero, zero_apply, mul_zero, sub_zero]

/-- **Proposition (equilibria of a natural system).** The point `p ∈ Q` is an equilibrium of
`L = T - U` exactly when `p` is a critical point of `U`, that is `dU(p) = 0`. The zeros of the field
`Z` are the points `(p, 0)` with `dU(p) = 0`. In Lean this is stated in a chart, and `p` is an
equilibrium when the constant curve `p` is a motion.

This is the case of a configuration space that is an open set of a vector space. -/
theorem equilibria [FiniteDimensional ℝ E] {p : E} (hp : p ∈ S.Ω) :
    (IsMotion (naturalL S.G S.U) univ (fun _ => p) (fun _ => 0) ↔ fderiv ℝ S.U p = 0) ∧
      ∀ v, S.Z (p, v) = 0 ↔ v = 0 ∧ fderiv ℝ S.U p = 0 := by
  refine ⟨?_, S.Z_eq_zero hp⟩
  rw [← S.auto_L, S.isMotion_iff fun _ _ => hp]
  constructor
  · intro h
    exact ((S.Z_eq_zero hp 0).mp ((h 0 (mem_univ _)).unique (hasDerivAt_const 0 (p, (0 : E))))).2
  · intro h t _
    rw [(S.Z_eq_zero hp 0).mpr ⟨rfl, h⟩]
    exact hasDerivAt_const t (p, (0 : E))

/-- The energy `T + U`. -/
noncomputable def H (x : E × E) : ℝ := 1 / 2 * S.G x.1 x.2 x.2 + S.U x.1

/-- The energy does not change along the field. -/
theorem hasFDerivAt_H [FiniteDimensional ℝ E] {q : E} (hq : q ∈ S.Ω) (v : E) :
    ∃ D : E × E →L[ℝ] ℝ, HasFDerivAt S.H D (q, v) ∧ D (S.Z (q, v)) = 0 := by
  have h1 : HasFDerivAt (fun x : E × E => S.G x.1)
      ((fderiv ℝ S.G q).comp (ContinuousLinearMap.fst ℝ E E)) (q, v) :=
    HasFDerivAt.comp (q, v) (g := S.G) (S.hasFDerivAt_G hq) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : E × E => x.2) (ContinuousLinearMap.snd ℝ E E) (q, v) :=
    hasFDerivAt_snd
  have h3 : HasFDerivAt (fun x : E × E => S.U x.1)
      ((fderiv ℝ S.U q).comp (ContinuousLinearMap.fst ℝ E E)) (q, v) :=
    HasFDerivAt.comp (q, v) (g := S.U) (S.hasFDerivAt_U hq) hasFDerivAt_fst
  refine ⟨_, (((h1.clm_apply h2).clm_apply h2).const_mul (1 / 2)).add h3, ?_⟩
  change 1 / 2 * (S.G q v (S.Z (q, v)).2 + (S.G q (S.Z (q, v)).2 v + fderiv ℝ S.G q v v v))
    + fderiv ℝ S.U q v = 0
  rw [S.symm q v, S.Z_snd hq]
  ring

/-- **Theorem (Lagrange and Dirichlet).** If the potential energy `U` of a natural mechanical system
has a strict local minimum at `p`, then `p` is a stable equilibrium. In Lean this is stated in a
chart.

This is the case of a configuration space that is an open set of a vector space. -/
theorem lagrange_dirichlet [FiniteDimensional ℝ E] {p : E} (hp : p ∈ S.Ω)
    (hmin : ∀ᶠ q in 𝓝[≠] p, S.U p < S.U q) : IsStable S.Z (p, 0) := by
  have hmin' : ∀ᶠ q in 𝓝 p, q ≠ p → S.U p < S.U q := eventually_nhdsWithin_iff.mp hmin
  have hloc : IsLocalMin S.U p := by
    filter_upwards [hmin'] with q hq
    by_cases h : q = p
    · rw [h]
    · exact (hq h).le
  have hz : S.Z (p, 0) = 0 := (S.Z_eq_zero hp 0).mpr ⟨rfl, hloc.fderiv_eq_zero⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((continuousAt_fst (p := (p, (0 : E)))).eventually
      (((S.isOpen_Ω.eventually_mem hp)).and hmin'))
  refine isStable_of_lyapunov (F := S.H) hz hr (fun x hx => ?_) (fun x hx hne => ?_)
    fun T hT x hx hin => ?_
  · obtain ⟨D, hD, -⟩ := S.hasFDerivAt_H (hball hx).1 x.2
    exact hD.continuousAt.continuousWithinAt
  · have h0 : S.H (p, 0) = S.U p := by
      change 1 / 2 * S.G p 0 0 + S.U p = S.U p
      rw [map_zero, mul_zero, zero_add]
    rw [h0]
    change S.U p < 1 / 2 * S.G x.1 x.2 x.2 + S.U x.1
    by_cases h1 : x.1 = p
    · have h2 : x.2 ≠ 0 := fun h2 => hne (Prod.ext h1 h2)
      have h3 := S.pos x.1 (hball hx).1 x.2 h2
      rw [h1] at h3 ⊢
      linarith
    · have h2 := (hball hx).2 h1
      have h3 := S.nonneg (hball hx).1 x.2
      linarith
  · have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => S.H (x t)) 0 t := fun t ht => by
      obtain ⟨D, hD, h0⟩ := S.hasFDerivAt_H (hball (hin t ht)).1 (x t).2
      have h1 := HasFDerivAt.comp_hasDerivAt t (l := S.H) (f := x) hD (hx t ht)
      exact h1.congr_deriv h0
    exact (constant_of_has_deriv_right_zero (f := fun t => S.H (x t))
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) T ⟨hT, le_rfl⟩).le

/-- The function `W(q, v) = G(q)(v, q - p)`, the momentum along `q - p`, and its derivative along
the field. -/
theorem hasFDerivAt_W [FiniteDimensional ℝ E] (p : E) {q : E} (hq : q ∈ S.Ω) (v : E) :
    ∃ D : E × E →L[ℝ] ℝ, HasFDerivAt (fun x : E × E => S.G x.1 x.2 (x.1 - p)) D (q, v) ∧
      D (S.Z (q, v)) = S.G q v v + 1 / 2 * fderiv ℝ S.G q (q - p) v v
        - fderiv ℝ S.U q (q - p) := by
  have h1 : HasFDerivAt (fun x : E × E => S.G x.1)
      ((fderiv ℝ S.G q).comp (ContinuousLinearMap.fst ℝ E E)) (q, v) :=
    HasFDerivAt.comp (q, v) (g := S.G) (S.hasFDerivAt_G hq) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : E × E => x.2) (ContinuousLinearMap.snd ℝ E E) (q, v) :=
    hasFDerivAt_snd
  have h3 : HasFDerivAt (fun x : E × E => x.1 - p) (ContinuousLinearMap.fst ℝ E E) (q, v) :=
    hasFDerivAt_fst.sub_const p
  refine ⟨_, (h1.clm_apply h2).clm_apply h3, ?_⟩
  change S.G q v v + (S.G q (S.Z (q, v)).2 (q - p) + fderiv ℝ S.G q v v (q - p)) = _
  rw [S.Z_snd hq]
  ring

/-- Close to a critical point with a negative definite matrix of second derivatives, the derivative
of `W` along the field is positive, and it is at least a multiple of `W`. -/
theorem growth_bound [FiniteDimensional ℝ E] {p : E} (hp : p ∈ S.Ω) (hcrit : fderiv ℝ S.U p = 0)
    (hneg : ∀ w, w ≠ 0 → fderiv ℝ (fderiv ℝ S.U) p w w < 0) :
    ∃ m > 0, ∀ᶠ q in 𝓝 p, q ∈ S.Ω ∧ ∀ v,
      0 ≤ S.G q v v + 1 / 2 * fderiv ℝ S.G q (q - p) v v - fderiv ℝ S.U q (q - p) ∧
      m * S.G q v (q - p) ≤ S.G q v v + 1 / 2 * fderiv ℝ S.G q (q - p) v v
        - fderiv ℝ S.U q (q - p) := by
  obtain ⟨c, hc, hcb⟩ := exists_pos_bound (S.G p) (S.pos p hp)
  obtain ⟨c', hc', hcb'⟩ := exists_pos_bound (-fderiv ℝ (fderiv ℝ S.U) p) fun v hv => by
    rw [neg_apply, neg_apply]
    exact neg_pos.mpr (hneg v hv)
  have hG1 : ContinuousAt S.G p := (S.contDiffAt_G hp).continuousAt
  have hG2 : ContinuousAt (fderiv ℝ S.G) p :=
    ((S.contDiffAt_G hp).fderiv_right (m := ∞) (by simp)).continuousAt
  have hU2 : HasFDerivAt (fderiv ℝ S.U) (fderiv ℝ (fderiv ℝ S.U) p) p :=
    (((S.contDiffAt_U hp).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have e1 : ∀ᶠ q in 𝓝 p, ‖S.G q - S.G p‖ < c / 4 := by
    have h1 : ContinuousAt (fun q => ‖S.G q - S.G p‖) p := (hG1.sub continuousAt_const).norm
    refine h1.eventually_lt continuousAt_const ?_
    rw [sub_self, norm_zero]
    positivity
  have e2 : ∀ᶠ q in 𝓝 p, ‖fderiv ℝ S.G q‖ * ‖q - p‖ < c / 2 := by
    have h1 : ContinuousAt (fun q => ‖fderiv ℝ S.G q‖ * ‖q - p‖) p :=
      hG2.norm.mul (continuousAt_id.sub continuousAt_const).norm
    refine h1.eventually_lt continuousAt_const ?_
    rw [sub_self, norm_zero, mul_zero]
    positivity
  have e3 := hU2.isLittleO.def (show 0 < c' / 2 by positivity)
  set B := ‖S.G p‖ + c / 4 with hB
  have hB0 : 0 < B := by positivity
  set k := min c c' with hk
  have hk0 : 0 < k := lt_min hc hc'
  refine ⟨k / B, by positivity, ?_⟩
  filter_upwards [e1, e2, e3, S.isOpen_Ω.eventually_mem hp] with q h1 h2 h3 h4
  refine ⟨h4, fun v => ?_⟩
  rw [hcrit, sub_zero] at h3
  have a1 : |S.G q v v - S.G p v v| ≤ c / 4 * ‖v‖ ^ 2 := by
    have := (S.G q - S.G p).le_opNorm₂ v v
    rw [sub_apply, sub_apply, Real.norm_eq_abs] at this
    nlinarith [sq_nonneg ‖v‖]
  have a2 : |fderiv ℝ S.G q (q - p) v v| ≤ c / 2 * ‖v‖ ^ 2 := by
    have h5 := (fderiv ℝ S.G q (q - p)).le_opNorm₂ v v
    have h6 := (fderiv ℝ S.G q).le_opNorm (q - p)
    rw [Real.norm_eq_abs] at h5
    have h7 : ‖fderiv ℝ S.G q (q - p)‖ ≤ c / 2 := h6.trans h2.le
    nlinarith [sq_nonneg ‖v‖]
  have a3 : |fderiv ℝ S.U q (q - p) - fderiv ℝ (fderiv ℝ S.U) p (q - p) (q - p)|
      ≤ c' / 2 * ‖q - p‖ ^ 2 := by
    have h5 := (fderiv ℝ S.U q - fderiv ℝ (fderiv ℝ S.U) p (q - p)).le_opNorm (q - p)
    rw [sub_apply, Real.norm_eq_abs] at h5
    nlinarith [norm_nonneg (q - p)]
  have a4 : |S.G q v (q - p)| ≤ B * (‖v‖ * ‖q - p‖) := by
    have h5 := (S.G q).le_opNorm₂ v (q - p)
    rw [Real.norm_eq_abs] at h5
    have h6 : ‖S.G q‖ ≤ B := by
      have h7 := norm_add_le (S.G p) (S.G q - S.G p)
      rw [add_sub_cancel] at h7
      linarith
    have h8 : 0 ≤ ‖v‖ * ‖q - p‖ := by positivity
    nlinarith
  have b1 := hcb v
  have b2 := hcb' (q - p)
  rw [neg_apply, neg_apply] at b2
  have c1 := (abs_le.mp a1).1
  have c2 := (abs_le.mp a2).1
  have c3 := (abs_le.mp a3).2
  have c4 := (abs_le.mp a4).2
  have hkey : k / 2 * (‖v‖ ^ 2 + ‖q - p‖ ^ 2) ≤ S.G q v v
      + 1 / 2 * fderiv ℝ S.G q (q - p) v v - fderiv ℝ S.U q (q - p) := by
    have d1 : k * ‖v‖ ^ 2 ≤ c * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have d2 : k * ‖q - p‖ ^ 2 ≤ c' * ‖q - p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith
  refine ⟨le_trans (by positivity) hkey, le_trans ?_ hkey⟩
  calc k / B * S.G q v (q - p) ≤ k / B * (B * (‖v‖ * ‖q - p‖)) :=
        mul_le_mul_of_nonneg_left c4 (by positivity)
    _ = k * (‖v‖ * ‖q - p‖) := by
        field_simp
    _ ≤ k / 2 * (‖v‖ ^ 2 + ‖q - p‖ ^ 2) := by nlinarith [sq_nonneg (‖v‖ - ‖q - p‖)]

/-- **Proposition (instability at a maximum).** Let `p` be a critical point of `U` whose matrix of
second derivatives in a chart is negative definite. Then `p` is an unstable equilibrium. In Lean
the dimension of the chart is at least `1`, since the only point of a space of dimension `0` is
stable.

This is the case of a configuration space that is an open set of a vector space. -/
theorem maximum_unstable [FiniteDimensional ℝ E] [Nontrivial E] {p : E} (hp : p ∈ S.Ω)
    (hcrit : fderiv ℝ S.U p = 0) (hneg : ∀ w, w ≠ 0 → fderiv ℝ (fderiv ℝ S.U) p w w < 0) :
    S.Z (p, 0) = 0 ∧ ¬IsStable S.Z (p, 0) := by
  refine ⟨(S.Z_eq_zero hp 0).mpr ⟨rfl, hcrit⟩, ?_⟩
  obtain ⟨m, hm, hev⟩ := S.growth_bound hp hcrit hneg
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((continuousAt_fst (p := (p, (0 : E)))).eventually hev)
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  choose! D hD hDZ using fun (x : E × E) (hx : x ∈ closedBall (p, (0 : E)) r) =>
    S.hasFDerivAt_W p (hball hx).1 x.2
  refine not_isStable_of_growth hr (fun x hx => (S.contDiffAt_Z (hball hx).1 x.2).of_le
    ENat.LEInfty.out) (W' := D) hD fun δ hδ => ?_
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s > 0, s * ‖u‖ < δ ∧ s * ‖u‖ ≤ r := by
    refine ⟨min δ r / (2 * ‖u‖), by positivity, ?_, ?_⟩
    · have h1 : min δ r / (2 * ‖u‖) * ‖u‖ = min δ r / 2 := by field_simp
      rw [h1]
      linarith [min_le_left δ r]
    · have h1 : min δ r / (2 * ‖u‖) * ‖u‖ = min δ r / 2 := by field_simp
      rw [h1]
      linarith [min_le_right δ r, lt_min hδ hr]
  have hn : ‖((p + s • u, s • u) : E × E) - (p, 0)‖ = s * ‖u‖ := by
    rw [Prod.mk_sub_mk, add_sub_cancel_left, sub_zero, Prod.norm_mk, max_self, norm_smul,
      Real.norm_of_nonneg hs.le]
  have hmem : ((p + s • u, s • u) : E × E) ∈ closedBall (p, (0 : E)) r := by
    rw [mem_closedBall_iff_norm, hn]
    exact hs2
  have hW0 : 0 < S.G (p + s • u) (s • u) (p + s • u - p) := by
    rw [add_sub_cancel_left]
    exact S.pos _ (hball hmem).1 _ (smul_ne_zero hs.ne' hu)
  refine ⟨(p + s • u, s • u), by rw [hn]; exact hs1, _, mul_pos hm hW0, fun T hT x hx0 hx hin => ?_⟩
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => S.G (x t).1 (x t).2 ((x t).1 - p))
      (D (x t) (S.Z (x t))) t := fun t ht =>
    HasFDerivAt.comp_hasDerivAt t (l := fun x : E × E => S.G x.1 x.2 (x.1 - p)) (f := x)
      (hD _ (hin t ht)) (hx t ht)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => by
      have ht' := interior_subset ht
      rw [(hd t ht').deriv, hDZ _ (hin t ht')]
      exact ((hball (hin t ht')).2 (x t).2).1
  have h1 := hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [hx0] at h1
  have hT' : x T ∈ closedBall (p, (0 : E)) r := hin T ⟨hT, le_rfl⟩
  rw [hDZ _ hT']
  exact (mul_le_mul_of_nonneg_left h1 hm.le).trans ((hball hT').2 (x T).2).2

/-! ### The linearized system -/

/-- **Definition (quadratic parts).** The matrix `T₀` with the entries `gᵢⱼ` at the point `p`, as a
symmetric bilinear form on `E`: `T₀(x, y) = x · T₀ y`. -/
@[book "def:sosc-quadratic-parts"]
noncomputable def T₀ (p : E) : LinearMap.BilinForm ℝ E := toForm (S.G p)

/-- **Definition (quadratic parts).** The matrix `U₀` with the entries `∂²U/∂qⁱ∂qʲ` at the point
`p`, as a symmetric bilinear form on `E`: `U₀(x, y) = x · U₀ y`. -/
@[book "def:sosc-quadratic-parts"]
noncomputable def U₀ (p : E) : LinearMap.BilinForm ℝ E := toForm (fderiv ℝ (fderiv ℝ S.U) p)

end NaturalSystem

/-- **Definition (quadratic parts).** The quadratic function `½ x · A x` of a symmetric matrix `A`,
which is a bilinear form in Lean. The quadratic parts of the kinetic and the potential energy are
`T₂(v) = ½ v · T₀ v` and `U₂(q) = ½ q · U₀ q`. -/
@[book "def:sosc-quadratic-parts"]
noncomputable def quad {E : Type*} [AddCommGroup E] [Module ℝ E] (A : LinearMap.BilinForm ℝ E)
    (x : E) : ℝ := 1 / 2 * A x x

namespace NaturalSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : NaturalSystem E)

/-- **Definition (quadratic parts).** The linearized Lagrangian `L₂(q, v) = T₂(v) - U₂(q)` at `p`,
where `q` is the difference from `p` in the chart. -/
@[book "def:sosc-quadratic-parts"]
noncomputable def L₂ (p : E) (x : E × E) : ℝ := quad (S.T₀ p) x.2 - quad (S.U₀ p) x.1

theorem symm_U₀ {p : E} (hp : p ∈ S.Ω) (u w : E) :
    fderiv ℝ (fderiv ℝ S.U) p u w = fderiv ℝ (fderiv ℝ S.U) p w u :=
  (S.contDiffAt_U hp).isSymmSndFDerivAt (by simp) u w

/-- The natural system with the Lagrangian `L₂`. -/
noncomputable def lin {p : E} (hp : p ∈ S.Ω) : NaturalSystem E where
  Ω := univ
  isOpen_Ω := isOpen_univ
  G _ := S.G p
  U q := 1 / 2 * fderiv ℝ (fderiv ℝ S.U) p q q
  smooth_G := contDiffOn_const
  smooth_U := (contDiff_const.mul (((fderiv ℝ (fderiv ℝ S.U) p).contDiff.clm_apply
    contDiff_id))).contDiffOn
  symm _ := S.symm p
  pos _ _ := S.pos p hp

theorem lin_L {p : E} (hp : p ∈ S.Ω) : (S.lin hp).L = S.L₂ p := rfl

/-- The field of `L₂` is `(q, v) ↦ (v, a)` with `T₀ a = -U₀ q`. -/
theorem lin_Z [FiniteDimensional ℝ E] {p : E} (hp : p ∈ S.Ω) (q v w : E) :
    S.G p ((S.lin hp).Z (q, v)).2 w = -fderiv ℝ (fderiv ℝ S.U) p q w := by
  have h1 := (S.lin hp).Z_snd (mem_univ q) v w
  have h2 : fderiv ℝ (S.lin hp).G q = 0 := fderiv_const_apply (S.G p)
  have h3 : fderiv ℝ (S.lin hp).U q = fderiv ℝ (fderiv ℝ S.U) p q :=
    (hasFDerivAt_half _ (S.symm_U₀ hp) q).fderiv
  rw [h2, h3] at h1
  simp only [zero_apply, mul_zero, zero_sub, sub_zero] at h1
  exact h1

/-- The derivative of the field `Z` at an equilibrium is the field of `L₂`. -/
theorem fderiv_Z [FiniteDimensional ℝ E] {p : E} (hp : p ∈ S.Ω) (hcrit : fderiv ℝ S.U p = 0)
    (y w : E) : fderiv ℝ S.Z (p, 0) (y, w) = (S.lin hp).Z (y, w) := by
  have hZ0 : S.Z (p, 0) = 0 := (S.Z_eq_zero hp 0).mpr ⟨rfl, hcrit⟩
  have hD : HasFDerivAt S.Z (fderiv ℝ S.Z (p, 0)) (p, 0) :=
    ((S.contDiffAt_Z hp 0).differentiableAt (by simp)).hasFDerivAt
  generalize fderiv ℝ S.Z (p, 0) = D at hD
  have hZ : HasDerivAt (fun s : ℝ => S.Z (p + s • y, s • w)) (D (y, w)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => S.Z ((p, 0) + s • (y, w))) (D (y, w)) 0 :=
      hD.hasLineDerivAt (y, w)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change _ = S.Z (p + s • y, 0 + s • w)
    rw [zero_add]
  have h1 : HasDerivAt (fun s : ℝ => s • w) (D (y, w)).1 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := Prod.fst)
      (f := fun s : ℝ => S.Z (p + s • y, s • w)) (hasFDerivAt_fst (𝕜 := ℝ)
        (p := S.Z (p + (0 : ℝ) • y, (0 : ℝ) • w))) hZ
    exact h
  have h2 : HasDerivAt (fun s : ℝ => (S.Z (p + s • y, s • w)).2) (D (y, w)).2 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := Prod.snd)
      (f := fun s : ℝ => S.Z (p + s • y, s • w)) (hasFDerivAt_snd (𝕜 := ℝ)
        (p := S.Z (p + (0 : ℝ) • y, (0 : ℝ) • w))) hZ
    exact h
  have hfst : (D (y, w)).1 = w := by
    refine h1.unique (((hasDerivAt_id (0 : ℝ)).smul_const w).congr_deriv ?_)
    rw [one_smul]
  refine Prod.ext hfst (S.ext_G hp fun u => ?_)
  rw [S.lin_Z hp]
  have hG' : HasFDerivAt (fderiv ℝ S.G) (fderiv ℝ (fderiv ℝ S.G) p) p :=
    (((S.contDiffAt_G hp).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hU' : HasFDerivAt (fderiv ℝ S.U) (fderiv ℝ (fderiv ℝ S.U) p) p :=
    (((S.contDiffAt_U hp).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have g1 : HasDerivAt (fun s : ℝ => S.G (p + s • y)) (fderiv ℝ S.G p y) 0 :=
    (S.hasFDerivAt_G hp).hasLineDerivAt y
  have g2 : HasDerivAt (fun s : ℝ => fderiv ℝ S.G (p + s • y)) (fderiv ℝ (fderiv ℝ S.G) p y) 0 :=
    hG'.hasLineDerivAt y
  have g3 : HasDerivAt (fun s : ℝ => fderiv ℝ S.U (p + s • y)) (fderiv ℝ (fderiv ℝ S.U) p y) 0 :=
    hU'.hasLineDerivAt y
  have hbase : p + (0 : ℝ) • y = p := by rw [zero_smul, add_zero]
  have hl : HasDerivAt (fun s : ℝ => S.G (p + s • y) (S.Z (p + s • y, s • w)).2 u)
      (S.G p (D (y, w)).2 u) 0 := by
    refine ((g1.clm_apply h2).clm_apply (hasDerivAt_const (0 : ℝ) u)).congr_deriv ?_
    rw [map_zero, add_zero, hbase, zero_smul, hZ0, Prod.snd_zero, map_zero, zero_add]
  obtain ⟨g', hg'⟩ : ∃ g', HasDerivAt (fun s : ℝ => 1 / 2 * fderiv ℝ S.G (p + s • y) u w w
      - fderiv ℝ S.G (p + s • y) w w u) g' 0 := by
    have hc : ∀ z : E, HasDerivAt (fun _ : ℝ => z) 0 0 := fun z => hasDerivAt_const (0 : ℝ) z
    exact ⟨_, ((((g2.clm_apply (hc u)).clm_apply (hc w)).clm_apply (hc w)).const_mul (1 / 2)).sub
      (((g2.clm_apply (hc w)).clm_apply (hc w)).clm_apply (hc u))⟩
  have hr : HasDerivAt (fun s : ℝ => s ^ 2 * (1 / 2 * fderiv ℝ S.G (p + s • y) u w w
      - fderiv ℝ S.G (p + s • y) w w u) - fderiv ℝ S.U (p + s • y) u)
      (-fderiv ℝ (fderiv ℝ S.U) p y u) 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).pow 2).mul hg').sub
      (g3.clm_apply (hasDerivAt_const (0 : ℝ) u))).congr_deriv ?_
    simp
  refine hl.unique (hr.congr_of_eventuallyEq ?_)
  have hin : ∀ᶠ s : ℝ in 𝓝 0, p + s • y ∈ S.Ω := by
    have h3 : ContinuousAt (fun s : ℝ => p + s • y) 0 := by fun_prop
    refine h3.eventually (S.isOpen_Ω.mem_nhds ?_)
    change p + (0 : ℝ) • y ∈ S.Ω
    rw [hbase]
    exact hp
  filter_upwards [hin] with s hs
  rw [S.Z_snd hs]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- **Proposition (the linearized system).** The linearization of the field `Z` at `(p, 0)` is the
linear system `q' = v`, `T₀ v' = -U₀ q`. Its solutions are the motions of the Lagrangian `L₂`, that
is the solutions of `T₀ q'' + U₀ q = 0`. In Lean `p` is an equilibrium of a system in a chart, and
the equation of columns is tested with each vector `u`. -/
@[book "prop:sosc-linearized"]
theorem linearized [FiniteDimensional ℝ E] {p : E} (hp : p ∈ S.Ω) (hcrit : fderiv ℝ S.U p = 0) :
    ∃ D : E × E →L[ℝ] E × E, HasFDerivAt S.Z D (p, 0) ∧
      (∀ q v, (D (q, v)).1 = v ∧ ∀ u, S.T₀ p (D (q, v)).2 u = -S.U₀ p q u) ∧
      (∀ (I : Set ℝ) (q v : ℝ → E), (∀ t ∈ I, HasDerivAt (fun s => (q s, v s)) (D (q t, v t)) t) ↔
        IsMotion (auto (S.L₂ p)) I q v) ∧
      ∀ (I : Set ℝ) (q v : ℝ → E), IsMotion (auto (S.L₂ p)) I q v ↔ ∀ t ∈ I, HasDerivAt q (v t) t ∧
        ∃ a, HasDerivAt v a t ∧ ∀ u, S.T₀ p a u + S.U₀ p (q t) u = 0 := by
  refine ⟨fderiv ℝ S.Z (p, 0), ((S.contDiffAt_Z hp 0).differentiableAt (by simp)).hasFDerivAt,
    fun q v => ?_, fun I q v => ?_, fun I q v => ?_⟩
  · rw [S.fderiv_Z hp hcrit]
    exact ⟨rfl, S.lin_Z hp q v⟩
  · rw [← S.lin_L hp, (S.lin hp).isMotion_iff fun _ _ => mem_univ _]
    simp only [S.fderiv_Z hp hcrit]
  · rw [← S.lin_L hp, (S.lin hp).isMotion_iff fun _ _ => mem_univ _]
    refine forall₂_congr fun t _ => ⟨fun h => ?_, ?_⟩
    · have h1 := HasFDerivAt.comp_hasDerivAt t (l := Prod.fst) (f := fun s => (q s, v s))
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (q t, v t))) h
      have h2 := HasFDerivAt.comp_hasDerivAt t (l := Prod.snd) (f := fun s => (q s, v s))
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (q t, v t))) h
      refine ⟨h1, _, h2, fun u => ?_⟩
      change S.G p ((S.lin hp).Z (q t, v t)).2 u + fderiv ℝ (fderiv ℝ S.U) p (q t) u = 0
      rw [S.lin_Z hp, neg_add_cancel]
    · rintro ⟨h1, a, h2, h3⟩
      have h4 : a = ((S.lin hp).Z (q t, v t)).2 := S.ext_G hp fun u => by
        rw [S.lin_Z hp]
        exact eq_neg_of_add_eq_zero_left (h3 u)
      rw [h4] at h2
      exact h1.prodMk h2

end NaturalSystem

/-! ### Normal modes -/

section Forms

open Module Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : LinearMap.BilinForm ℝ E} {n : ℕ}

/-- The basis `s` of `E` and the numbers `lam` are a system of normal modes of the two forms `A`
(the kinetic energy) and `B` (the potential energy). -/
structure IsNormalBasis (A B : LinearMap.BilinForm ℝ E) (s : Basis (Fin n) ℝ E)
    (lam : Fin n → ℝ) : Prop where
  mono : Monotone lam
  orth : ∀ j k, A (s j) (s k) = if j = k then 1 else 0
  eig : ∀ k x, B (s k) x = lam k * A (s k) x

/-- Two symmetric forms, the first one positive definite, have a system of normal modes. -/
theorem exists_isNormalBasis [FiniteDimensional ℝ E] (hA : ∀ x y, A x y = A y x)
    (hA0 : ∀ x, x ≠ 0 → 0 < A x x) (hB : ∀ x y, B x y = B y x) (hn : finrank ℝ E = n) :
    ∃ (s : Basis (Fin n) ℝ E) (lam : Fin n → ℝ), IsNormalBasis A B s lam := by
  let core : InnerProductSpace.Core ℝ E :=
    { inner := fun x y => A x y
      conj_inner_symm := fun x y => hA y x
      re_inner_nonneg := fun x => by
        by_cases hx : x = 0
        · change 0 ≤ A x x
          rw [hx, map_zero]
        · exact (hA0 x hx).le
      add_left := fun x y z => by
        change A (x + y) z = A x z + A y z
        rw [map_add, LinearMap.add_apply]
      smul_left := fun x y r => by
        change A (r • x) y = r * A x y
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun x h => by_contra fun hx => (hA0 x hx).ne' h }
  let : NormedAddCommGroup E := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore core.toCore
  have hin : ∀ x y : E, inner ℝ x y = A x y := fun _ _ => rfl
  have hnd : A.Nondegenerate := ⟨fun x h => by_contra fun hx => (hA0 x hx).ne' (h x),
    fun y h => by_contra fun hy => (hA0 y hy).ne' (h y)⟩
  let T : E →ₗ[ℝ] E := (A.toDual hnd).symm.toLinearMap ∘ₗ B
  have hT : ∀ x y, A (T x) y = B x y := fun x y =>
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnd) (B x) y
  have hsym : T.IsSymmetric := fun x y => by
    rw [hin, hin, hT, hA, hT, hB]
  let b := hsym.eigenvectorBasis hn
  refine ⟨b.toBasis.reindex Fin.revPerm, fun k => hsym.eigenvalues hn (Fin.rev k),
    fun i j hij => hsym.eigenvalues_antitone hn (Fin.rev_le_rev.mpr hij), fun j k => ?_,
    fun k x => ?_⟩
  · rw [Basis.reindex_apply, Basis.reindex_apply, OrthonormalBasis.coe_toBasis, ← hin,
      orthonormal_iff_ite.mp b.orthonormal]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  · rw [Basis.reindex_apply, OrthonormalBasis.coe_toBasis, ← hT]
    change A (T (hsym.eigenvectorBasis hn (Fin.rev k))) x
      = hsym.eigenvalues hn (Fin.rev k) * A (hsym.eigenvectorBasis hn (Fin.rev k)) x
    rw [hsym.apply_eigenvectorBasis hn (Fin.rev k), map_smul, LinearMap.smul_apply]
    rfl

namespace IsNormalBasis

variable {s : Basis (Fin n) ℝ E} {lam : Fin n → ℝ} (h : IsNormalBasis A B s lam)
include h

/-- The coordinate `k` of `x` is `A(s_k, x)`. -/
theorem coord (x : E) (k : Fin n) : A (s k) x = s.repr x k := by
  have h1 : A (s k) x = ∑ j, s.repr x j * A (s k) (s j) := by
    conv_lhs => rw [← s.sum_repr x, map_sum]
    exact sum_congr rfl fun j _ => map_smul _ _ _
  rw [h1]
  simp [h.orth]

theorem sum_coord (x : E) : ∑ k, A (s k) x • s k = x := by
  simp only [h.coord]
  exact s.sum_repr x

theorem coord_sum (c : Fin n → ℝ) (k : Fin n) : A (s k) (∑ j, c j • s j) = c k := by
  rw [h.coord, s.repr_sum_self]

theorem A_eq (x y : E) : A x y = ∑ k, s.repr x k * s.repr y k := by
  conv_lhs => rw [← s.sum_repr x, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul, LinearMap.smul_apply, h.coord, smul_eq_mul]

theorem B_eq (x y : E) : B x y = ∑ k, lam k * (s.repr x k * s.repr y k) := by
  conv_lhs => rw [← s.sum_repr x, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul, LinearMap.smul_apply, h.eig, h.coord, smul_eq_mul]
  ring

theorem symmA (x y : E) : A x y = A y x := by
  rw [h.A_eq, h.A_eq]
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem symmB (x y : E) : B x y = B y x := by
  rw [h.B_eq, h.B_eq]
  exact sum_congr rfl fun k _ => by rw [mul_comm (s.repr x k)]

theorem self_one (k : Fin n) : A (s k) (s k) = 1 := by
  rw [h.orth, ite_eq_left rfl]

theorem pos {x : E} (hx : x ≠ 0) : 0 < A x x := by
  obtain ⟨k, hk⟩ : ∃ k, s.repr x k ≠ 0 := by
    by_contra h1
    push Not at h1
    exact hx (s.ext_elem fun k => by rw [h1 k, map_zero, Finsupp.zero_apply])
  rw [h.A_eq]
  exact sum_pos' (fun _ _ => mul_self_nonneg _) ⟨k, mem_univ _, mul_self_pos.mpr hk⟩

theorem lam_pos (hB : ∀ x, x ≠ 0 → 0 < B x x) (k : Fin n) : 0 < lam k := by
  have h1 := hB (s k) (s.ne_zero k)
  rwa [h.eig, h.self_one, mul_one] at h1

theorem lam_nonneg (hB : ∀ x, 0 ≤ B x x) (k : Fin n) : 0 ≤ lam k := by
  have h1 := hB (s k)
  rwa [h.eig, h.self_one, mul_one] at h1

/-- The numbers `lam k` are the roots of the secular equation, with their multiplicities. -/
theorem secular (b : Basis (Fin n) ℝ E) (x : ℝ) :
    (LinearMap.BilinForm.toMatrix b B - x • LinearMap.BilinForm.toMatrix b A).det
      = (LinearMap.BilinForm.toMatrix b A).det * ∏ k, (lam k - x) := by
  have hC : LinearMap.BilinForm.toMatrix s (B - x • A)
      = Matrix.diagonal fun k => lam k - x := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.diagonal_apply]
    change B (s i) (s j) - x * A (s i) (s j) = _
    rw [h.eig, h.orth]
    split_ifs <;> ring
  have hA : LinearMap.BilinForm.toMatrix s A = 1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, h.orth, Matrix.one_apply]
  have h1 := congrArg Matrix.det (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b s (B - x • A))
  have h2 := congrArg Matrix.det (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b s A)
  rw [hC, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, map_sub,
    map_smul] at h1
  rw [hA, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h2
  linear_combination (-(LinearMap.BilinForm.toMatrix b B
    - x • LinearMap.BilinForm.toMatrix b A).det) * h2 + (LinearMap.BilinForm.toMatrix b A).det * h1

/-- A number with an eigenvector is one of the numbers `lam k`. -/
theorem exists_lam_eq {x : E} (hx : x ≠ 0) {μ : ℝ} (hμ : ∀ w, B x w = μ * A x w) :
    ∃ k, lam k = μ := by
  obtain ⟨k, hk⟩ : ∃ k, s.repr x k ≠ 0 := by
    by_contra h1
    push Not at h1
    exact hx (s.ext_elem fun k => by rw [h1 k, map_zero, Finsupp.zero_apply])
  refine ⟨k, mul_right_cancel₀ hk ?_⟩
  rw [← h.coord, ← h.eig, h.symmB, hμ, h.symmA]

end IsNormalBasis

end Forms

section Motions

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : LinearMap.BilinForm ℝ E}
  {n : ℕ}

/-- The curve `q` is a motion of the linearized system `A q'' + B q = 0`. -/
def IsLinearMotion (A B : LinearMap.BilinForm ℝ E) (q : ℝ → E) : Prop :=
  ∃ v a : ℝ → E, (∀ t, HasDerivAt q (v t) t) ∧ (∀ t, HasDerivAt v (a t) t) ∧
    ∀ t w, A (a t) w + B (q t) w = 0

/-- The curve `q` solves `A q'' + γ A q' + B q = cos(Ω t) f`. The column `f` of the force is a
linear form in Lean. -/
def IsForcedMotion (A B : LinearMap.BilinForm ℝ E) (γ Ω : ℝ) (f : E →ₗ[ℝ] ℝ) (q : ℝ → E) : Prop :=
  ∃ v a : ℝ → E, (∀ t, HasDerivAt q (v t) t) ∧ (∀ t, HasDerivAt v (a t) t) ∧
    ∀ t w, A (a t) w + γ * A (v t) w + B (q t) w = Real.cos (Ω * t) * f w

/-- The function `y` solves the scalar equation `y'' + γ y' + l y = c cos(Ω t)`. -/
def IsOsc (γ l Ω c : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ v a : ℝ → ℝ, (∀ t, HasDerivAt y (v t) t) ∧ (∀ t, HasDerivAt v (a t) t) ∧
    ∀ t, a t + γ * v t + l * y t = c * Real.cos (Ω * t)

theorem isLinearMotion_iff_forced (Ω : ℝ) (q : ℝ → E) :
    IsLinearMotion A B q ↔ IsForcedMotion A B 0 Ω 0 q := by
  simp only [IsLinearMotion, IsForcedMotion, zero_mul, add_zero, LinearMap.zero_apply, mul_zero]

theorem isOsc_zero_iff (l Ω : ℝ) (y : ℝ → ℝ) :
    IsOsc 0 l Ω 0 y ↔ ∃ v : ℝ → ℝ, ∀ t, HasDerivAt y (v t) t ∧ HasDerivAt v (-l * y t) t := by
  constructor
  · rintro ⟨v, a, h1, h2, h3⟩
    refine ⟨v, fun t => ⟨h1 t, (h2 t).congr_deriv ?_⟩⟩
    linear_combination h3 t
  · rintro ⟨v, hv⟩
    exact ⟨v, _, fun t => (hv t).1, fun t => (hv t).2, fun t => by ring⟩

namespace IsNormalBasis

variable [FiniteDimensional ℝ E] {s : Basis (Fin n) ℝ E} {lam : Fin n → ℝ}
  (h : IsNormalBasis A B s lam)
include h

/-- A curve can be differentiated in the coordinates of a normal basis. -/
theorem hasDerivAt_iff {q : ℝ → E} {v : E} {t : ℝ} : HasDerivAt q v t
    ↔ ∀ k, HasDerivAt (fun t => A (s k) (q t)) (A (s k) v) t := by
  constructor
  · intro h1 k
    exact ((A (s k)).toContinuousLinearMap.hasFDerivAt (x := q t)).comp_hasDerivAt t h1
  · intro h1
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (h1 k).smul_const (s k)
    simp only [h.sum_coord] at h2
    exact h2

/-- In the coordinates of a normal basis the equations of a forced system separate. -/
theorem forced_iff (γ Ω : ℝ) (f : E →ₗ[ℝ] ℝ) (q : ℝ → E) : IsForcedMotion A B γ Ω f q
    ↔ ∀ k, IsOsc γ (lam k) Ω (f (s k)) fun t => A (s k) (q t) := by
  constructor
  · rintro ⟨v, a, h1, h2, h3⟩ k
    refine ⟨fun t => A (s k) (v t), fun t => A (s k) (a t), fun t => h.hasDerivAt_iff.mp (h1 t) k,
      fun t => h.hasDerivAt_iff.mp (h2 t) k, fun t => ?_⟩
    have h4 := h3 t (s k)
    rw [h.symmA (a t), h.symmA (v t), h.symmB (q t), h.eig] at h4
    rw [h4, mul_comm]
  · intro h1
    choose v a h1 h2 h3 using h1
    refine ⟨fun t => ∑ k, v k t • s k, fun t => ∑ k, a k t • s k, fun t => ?_, fun t => ?_,
      fun t w => ?_⟩
    · refine h.hasDerivAt_iff.mpr fun k => ?_
      rw [h.coord_sum fun k => v k t]
      exact h1 k t
    · refine h.hasDerivAt_iff.mpr fun k => ?_
      rw [h.coord_sum fun k => a k t]
      simp only [h.coord_sum fun k => v k _]
      exact h2 k t
    · have h4 : A (∑ k, a k t • s k) + γ • A (∑ k, v k t • s k) + B (q t)
          = Real.cos (Ω * t) • f := by
        refine s.ext fun k => ?_
        change A (∑ k, a k t • s k) (s k) + γ * A (∑ k, v k t • s k) (s k) + B (q t) (s k)
          = Real.cos (Ω * t) * f (s k)
        rw [h.symmA _ (s k), h.symmA _ (s k), h.coord_sum fun k => a k t,
          h.coord_sum fun k => v k t, h.symmB, h.eig, h3 k t, mul_comm]
      exact LinearMap.congr_fun h4 w

theorem linear_iff (q : ℝ → E) : IsLinearMotion A B q ↔ ∀ k, ∃ v : ℝ → ℝ, ∀ t,
    HasDerivAt (fun t => A (s k) (q t)) (v t) t ∧
      HasDerivAt v (-lam k * A (s k) (q t)) t := by
  rw [isLinearMotion_iff_forced 0, h.forced_iff]
  exact forall_congr' fun k => isOsc_zero_iff (lam k) 0 _

end IsNormalBasis

/-- **Theorem (normal modes).** Let `T₀` and `U₀` be real symmetric matrices, and let `T₀` be
positive definite. There are numbers `λ₁ ≤ ... ≤ λₙ` and a basis `s₁, ..., sₙ` with `s_j · T₀ s_k =
1` for `j = k` and `0` for `j ≠ k`, and with `U₀ s_k = λ_k T₀ s_k`. The numbers `λ_k` are the roots
of `det(U₀ - λ T₀) = 0` with their multiplicities. With `q = ∑ y_k s_k` the quadratic parts are `T₂
= ½ ∑ (y_k')²` and `U₂ = ½ ∑ λ_k y_k²`, and the equations `T₀ q'' + U₀ q = 0` become `y_k'' = -λ_k
y_k`. If `U₀` is positive definite, all `λ_k` are positive. In Lean the matrices are the bilinear
forms `A` and `B` on a real vector space of dimension `n`, and the secular determinant is given in
each basis `b`: it is `det(T₀) ∏ (λ_k - λ)`. -/
@[book "thm:sosc-normal-modes"]
theorem normal_modes [FiniteDimensional ℝ E] (hA : ∀ x y, A x y = A y x)
    (hA0 : ∀ x, x ≠ 0 → 0 < A x x) (hB : ∀ x y, B x y = B y x) (hn : finrank ℝ E = n) :
    ∃ (s : Basis (Fin n) ℝ E) (lam : Fin n → ℝ), Monotone lam ∧
      (∀ j k, A (s j) (s k) = if j = k then 1 else 0) ∧ (∀ k x, B (s k) x = lam k * A (s k) x) ∧
      (∀ (b : Basis (Fin n) ℝ E) (x : ℝ),
        (LinearMap.BilinForm.toMatrix b B - x • LinearMap.BilinForm.toMatrix b A).det
          = (LinearMap.BilinForm.toMatrix b A).det * ∏ k, (lam k - x)) ∧
      (∀ y : Fin n → ℝ, quad A (∑ k, y k • s k) = 1 / 2 * ∑ k, y k ^ 2 ∧
        quad B (∑ k, y k • s k) = 1 / 2 * ∑ k, lam k * y k ^ 2) ∧
      (∀ y : Fin n → ℝ → ℝ, IsLinearMotion A B (fun t => ∑ k, y k t • s k) ↔
        ∀ k, ∃ v : ℝ → ℝ, ∀ t, HasDerivAt (y k) (v t) t ∧ HasDerivAt v (-lam k * y k t) t) ∧
      ((∀ x, x ≠ 0 → 0 < B x x) → ∀ k, 0 < lam k) := by
  obtain ⟨s, lam, h⟩ := exists_isNormalBasis hA hA0 hB hn
  refine ⟨s, lam, h.mono, h.orth, h.eig, h.secular, fun y => ⟨?_, ?_⟩, fun y => ?_, h.lam_pos⟩
  · rw [quad, h.A_eq, s.repr_sum_self]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => (sq _).symm)
  · rw [quad, h.B_eq, s.repr_sum_self]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [sq])
  · rw [h.linear_iff]
    simp only [h.coord_sum fun k => y k _]

/-- **Definition (normal mode).** A normal mode of the linearized system is a motion
`q(t) = C cos(ν t - δ) s` with `ν > 0` and `U₀ s = ν² T₀ s`, `s ≠ 0`. The column `s` is the shape of
the mode. -/
@[book "def:sosc-normal-mode"]
def IsNormalMode (A B : LinearMap.BilinForm ℝ E) (q : ℝ → E) : Prop :=
  ∃ (C ν δ : ℝ) (s : E), 0 < ν ∧ s ≠ 0 ∧ (∀ w, B s w = ν ^ 2 * A s w) ∧
    ∀ t, q t = (C * Real.cos (ν * t - δ)) • s

/-- A normal mode is a motion of the linearized system. -/
theorem IsNormalMode.isLinearMotion {q : ℝ → E} (h : IsNormalMode A B q) :
    IsLinearMotion A B q := by
  obtain ⟨C, ν, δ, s, -, -, hs, hq⟩ := h
  have h0 : ∀ t, HasDerivAt (fun t : ℝ => ν * t - δ) ν t := fun t =>
    (((hasDerivAt_id t).const_mul ν).sub_const δ).congr_deriv (mul_one ν)
  have h1 : ∀ t, HasDerivAt q ((C * (-Real.sin (ν * t - δ) * ν)) • s) t := fun t => by
    rw [funext hq]
    exact (((h0 t).cos).const_mul C).smul_const s
  refine ⟨_, _, h1, fun t => (((((h0 t).sin).neg.mul_const ν).const_mul C).smul_const s),
    fun t w => ?_⟩
  rw [hq, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hs, smul_eq_mul,
    smul_eq_mul]
  ring

/-- **Definition (normal frequency).** The numbers `ν_k = √λ_k` for the positive roots `λ_k` of the
secular equation are the normal frequencies of the system. In Lean a normal frequency is a number
`ν > 0` such that `ν²` has an eigenvector, and `isNormalFrequency_iff` shows that these are the
numbers `√λ_k`. -/
@[book "def:sosc-normal-frequency"]
def IsNormalFrequency (A B : LinearMap.BilinForm ℝ E) (ν : ℝ) : Prop :=
  0 < ν ∧ ∃ s, s ≠ 0 ∧ ∀ w, B s w = ν ^ 2 * A s w

/-- The normal frequencies are the numbers `√λ_k` for the positive roots `λ_k`. -/
theorem isNormalFrequency_iff {s : Basis (Fin n) ℝ E} {lam : Fin n → ℝ}
    (h : IsNormalBasis A B s lam) (ν : ℝ) :
    IsNormalFrequency A B ν ↔ ∃ k, 0 < lam k ∧ ν = √(lam k) := by
  constructor
  · rintro ⟨hν, x, hx, hxB⟩
    obtain ⟨k, hk⟩ := h.exists_lam_eq hx hxB
    refine ⟨k, ?_, ?_⟩
    · rw [hk]
      positivity
    · rw [hk, Real.sqrt_sq hν.le]
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Real.sqrt_pos.mpr hk, s k, s.ne_zero k, fun w => by rw [Real.sq_sqrt hk.le, h.eig]⟩

/-- **Definition (zero mode).** A zero mode is a column `s ≠ 0` with `U₀ s = 0`. -/
@[book "def:sosc-zero-mode"]
def IsZeroMode (B : LinearMap.BilinForm ℝ E) (s : E) : Prop := s ≠ 0 ∧ B s = 0

/-- With a zero mode, `0` is a root of the secular equation. -/
theorem IsZeroMode.exists_lam_eq_zero {b : Basis (Fin n) ℝ E} {lam : Fin n → ℝ}
    (h : IsNormalBasis A B b lam) {s : E} (hs : IsZeroMode B s) : ∃ k, lam k = 0 :=
  h.exists_lam_eq hs.1 fun w => by rw [hs.2, LinearMap.zero_apply, zero_mul]

/-- For a zero mode `s`, the curve `(a + b t) s` is a motion for all numbers `a` and `b`. -/
theorem IsZeroMode.isLinearMotion (A : LinearMap.BilinForm ℝ E) {s : E} (hs : IsZeroMode B s)
    (a b : ℝ) : IsLinearMotion A B fun t => (a + b * t) • s := by
  refine ⟨fun _ => b • s, fun _ => 0, fun t => ?_, fun t => hasDerivAt_const t _, fun t w => ?_⟩
  · exact ((((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (mul_one b)).smul_const s
  · rw [map_zero, LinearMap.zero_apply, zero_add, map_smul, hs.2, smul_zero, LinearMap.zero_apply]

end Motions

/-! ### The chain with fixed ends -/

section Chain

open Module

/-- The displacement of the mass `i` of a chain, as a linear function of the displacements
`x₁, ..., xₙ` of the masses. The ends `0` and `n + 1` are fixed, so their displacement is `0`. In
Lean the coordinates of `x` are numbered from `0`. -/
noncomputable def chainExt (n : ℕ) : ℕ → (Fin n → ℝ) →ₗ[ℝ] ℝ
  | 0 => 0
  | i + 1 => if h : i < n then LinearMap.proj ⟨i, h⟩ else 0

theorem chainExt_succ {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : chainExt n (i + 1) x = x i := by
  rw [chainExt, dite_eq_left i.2]
  rfl

theorem chainExt_last {n : ℕ} (x : Fin n → ℝ) : chainExt n (n + 1) x = 0 := by
  rw [chainExt, dite_eq_right (lt_irrefl n)]
  rfl

/-- The form of the kinetic energy of the chain: `T(x, y) = m ∑ x_i y_i`. -/
noncomputable def chainT (n : ℕ) (m : ℝ) : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  m • ∑ i : Fin n, LinearMap.BilinForm.linMulLin (chainExt n (i + 1)) (chainExt n (i + 1))

/-- The form of the potential energy of the chain: `U(x, y) = k ∑ (x_{i+1} - x_i)(y_{i+1} - y_i)`,
where `i` runs from `0` to `n`. -/
noncomputable def chainU (n : ℕ) (k : ℝ) : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  k • ∑ i ∈ Finset.range (n + 1), LinearMap.BilinForm.linMulLin
    (chainExt n (i + 1) - chainExt n i) (chainExt n (i + 1) - chainExt n i)

theorem chainT_apply (n : ℕ) (m : ℝ) (x y : Fin n → ℝ) :
    chainT n m x y = m * ∑ i, x i * y i := by
  rw [chainT, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sum_apply, smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [LinearMap.BilinForm.linMulLin_apply, chainExt_succ, chainExt_succ]

theorem chainU_apply (n : ℕ) (k : ℝ) (x y : Fin n → ℝ) :
    chainU n k x y = k * ∑ i ∈ Finset.range (n + 1),
      (chainExt n (i + 1) x - chainExt n i x) * (chainExt n (i + 1) y - chainExt n i y) := by
  rw [chainU, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sum_apply, smul_eq_mul]
  rfl

/-- Summation by parts. -/
theorem sum_diff_mul_diff (g h : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (g (i + 1) - g i) * (h (i + 1) - h i)
      = (g (n + 1) - g n) * h (n + 1) - (g 1 - g 0) * h 0
        + ∑ i ∈ Finset.range n, (2 * g (i + 1) - g i - g (i + 2)) * h (i + 1) := by
  induction n with
  | zero =>
    simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ n]
    ring

/-- The shape of the mode `j` of the chain, with the entries `sin(i j π / (n + 1))`. In Lean the
index `i` starts at `0`, so that the entry `i` is `sin((i + 1) j π / (n + 1))`. -/
noncomputable def chainShape (n j : ℕ) : Fin n → ℝ :=
  fun i => Real.sin (((i : ℕ) + 1 : ℝ) * (j * Real.pi / (n + 1)))

/-- The frequency `ν_j = 2 √(k/m) sin(j π / (2(n + 1)))` of the chain. -/
noncomputable def chainFreq (n : ℕ) (m k : ℝ) (j : ℕ) : ℝ :=
  2 * √(k / m) * Real.sin (j * Real.pi / (2 * (n + 1)))

theorem chainExt_shape (n j : ℕ) {i : ℕ} (hi : i ≤ n + 1) :
    chainExt n i (chainShape n j) = Real.sin (i * (j * Real.pi / (n + 1))) := by
  rcases i with _ | i
  · rw [Nat.cast_zero, zero_mul, Real.sin_zero]
    rfl
  · rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with h1 | h1
    · rw [chainExt_succ _ ⟨i, h1⟩, chainShape, Nat.cast_succ]
    · subst h1
      have h2 : ((i + 1 : ℕ) : ℝ) * (j * Real.pi / (i + 1)) = j * Real.pi := by
        have h3 : (i : ℝ) + 1 ≠ 0 := by positivity
        rw [Nat.cast_succ]
        field_simp
      rw [chainExt_last, h2, Real.sin_nat_mul_pi]

/-- The shape `j` is an eigenvector for the square of the frequency `ν_j`. -/
theorem chainU_shape {n : ℕ} {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (j : ℕ) (w : Fin n → ℝ) :
    chainU n k (chainShape n j) w = chainFreq n m k j ^ 2 * chainT n m (chainShape n j) w := by
  have hc : chainFreq n m k j ^ 2 * m
      = k * (2 - 2 * Real.cos (j * Real.pi / (n + 1))) := by
    have h1 : (j : ℝ) * Real.pi / (n + 1) = 2 * (j * Real.pi / (2 * (n + 1))) := by
      have h3 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [h1, Real.cos_two_mul, Real.cos_sq', chainFreq, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [chainT_apply, chainU_apply, ← mul_assoc, hc, mul_assoc,
    sum_diff_mul_diff (fun i => chainExt n i (chainShape n j)) (fun i => chainExt n i w) n]
  refine congrArg _ ?_
  have h0 : chainExt n 0 w = 0 := rfl
  simp only [chainExt_last, h0, mul_zero, sub_zero, zero_add]
  rw [Finset.mul_sum, Finset.sum_range fun i => (2 * chainExt n (i + 1) (chainShape n j)
    - chainExt n i (chainShape n j) - chainExt n (i + 2) (chainShape n j)) * chainExt n (i + 1) w]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.2
  rw [chainExt_succ, chainExt_succ, chainExt_shape n j (by lia), chainExt_shape n j (by lia),
    chainShape]
  have h1 : (((i : ℕ) : ℕ) : ℝ) * (j * Real.pi / (n + 1))
      = ((i : ℕ) + 1 : ℝ) * (j * Real.pi / (n + 1)) - j * Real.pi / (n + 1) := by ring
  have h2 : (((i : ℕ) + 2 : ℕ) : ℝ) * (j * Real.pi / (n + 1))
      = ((i : ℕ) + 1 : ℝ) * (j * Real.pi / (n + 1)) + j * Real.pi / (n + 1) := by
    push_cast
    ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]
  ring

theorem chain_angle {n j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    0 < (j : ℝ) * Real.pi / (2 * (n + 1)) ∧ (j : ℝ) * Real.pi / (2 * (n + 1)) < Real.pi / 2 := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
  have h3 : (0 : ℝ) < j := by exact_mod_cast h1
  have h4 : (j : ℝ) < n + 1 := by exact_mod_cast Nat.lt_succ_of_le h2
  have hp := Real.pi_pos
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) two_pos]
  nlinarith

theorem chainFreq_pos {n : ℕ} {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 n) : 0 < chainFreq n m k j := by
  have h1 := chain_angle hj
  have h2 := Real.sin_pos_of_pos_of_lt_pi h1.1 (by linarith [h1.2, Real.pi_pos])
  have h3 := Real.sqrt_pos.mpr (div_pos hk hm)
  rw [chainFreq]
  positivity

theorem chainFreq_strictMonoOn {n : ℕ} {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    StrictMonoOn (chainFreq n m k) (Finset.Icc 1 n : Set ℕ) := by
  intro i hi j hj hij
  have h1 := chain_angle (Finset.mem_coe.mp hi)
  have h2 := chain_angle (Finset.mem_coe.mp hj)
  have h3 := Real.sqrt_pos.mpr (div_pos hk hm)
  have hp := Real.pi_pos
  have h4 : (i : ℝ) < j := by exact_mod_cast hij
  refine mul_lt_mul_of_pos_left (Real.strictMonoOn_sin ⟨by linarith, h1.2.le⟩
    ⟨by linarith, h2.2.le⟩ ?_) (by positivity)
  gcongr

theorem chainShape_ne_zero {n j : ℕ} (hj : j ∈ Finset.Icc 1 n) : chainShape n j ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
  have h3 := congrFun h ⟨0, by lia⟩
  have h4 := chain_angle hj
  have h5 : (((0 : ℕ) : ℝ) + 1) * (j * Real.pi / (n + 1)) = 2 * (j * Real.pi / (2 * (n + 1))) := by
    have h6 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.cast_zero, zero_add, one_mul]
    field_simp
  change Real.sin ((((0 : ℕ) : ℝ) + 1) * (j * Real.pi / (n + 1))) = 0 at h3
  rw [h5] at h3
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne' h3

theorem chainT_pos {n : ℕ} {m : ℝ} (hm : 0 < m) {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < chainT n m x x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  rw [chainT_apply]
  exact mul_pos hm (Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩)

theorem chainT_comm (n : ℕ) (m : ℝ) (x y : Fin n → ℝ) : chainT n m x y = chainT n m y x := by
  rw [chainT_apply, chainT_apply]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem chainU_comm (n : ℕ) (k : ℝ) (x y : Fin n → ℝ) : chainU n k x y = chainU n k y x := by
  rw [chainU_apply, chainU_apply]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- **Proposition (the chain with fixed ends).** The normal frequencies of the chain are
`ν_j = 2 √(k/m) sin(j π / (2(n + 1)))` for `j = 1, ..., n`, and the shape of the mode `j` has the
entries `sin(i j π / (n + 1))` for `i = 1, ..., n`. In Lean it is also stated that the numbers `ν_j`
grow with `j`, so that they are `n` different numbers. -/
@[book "prop:sosc-chain"]
theorem chain_frequencies (n : ℕ) {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    (∀ ν, IsNormalFrequency (chainT n m) (chainU n k) ν
      ↔ ∃ j ∈ Finset.Icc 1 n, ν = chainFreq n m k j) ∧
    StrictMonoOn (chainFreq n m k) (Finset.Icc 1 n : Set ℕ) ∧
    ∀ j ∈ Finset.Icc 1 n, chainShape n j ≠ 0 ∧ ∀ w,
      chainU n k (chainShape n j) w = chainFreq n m k j ^ 2 * chainT n m (chainShape n j) w := by
  refine ⟨fun ν => ⟨?_, ?_⟩, chainFreq_strictMonoOn hm hk,
    fun j hj => ⟨chainShape_ne_zero hj, chainU_shape hm hk j⟩⟩
  · rintro ⟨hν, x, hx, hxU⟩
    by_contra hne
    push Not at hne
    have horth : ∀ {y z : Fin n → ℝ} {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
        (∀ w, chainU n k y w = a ^ 2 * chainT n m y w) →
        (∀ w, chainU n k z w = b ^ 2 * chainT n m z w) → chainT n m y z = 0 := by
      intro y z a b ha hb hab hy hz
      have h1 := hy z
      rw [chainU_comm, hz, chainT_comm n m z y] at h1
      have h2 : b ^ 2 - a ^ 2 ≠ 0 := fun h3 =>
        hab ((pow_left_inj₀ ha.le hb.le two_ne_zero).mp (by linarith))
      refine (mul_eq_zero.mp ?_).resolve_left h2
      linear_combination h1
    let e : Fin n → Fin n → ℝ := fun i => chainShape n (i + 1)
    have he : ∀ i : Fin n, (i : ℕ) + 1 ∈ Finset.Icc 1 n := fun i =>
      Finset.mem_Icc.mpr ⟨by lia, i.2⟩
    have hli : LinearIndependent ℝ e := by
      refine LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := chainT n m) ?_
        fun i => (chainT_pos hm (chainShape_ne_zero (he i))).ne'
      refine LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij => ?_
      refine horth (chainFreq_pos hm hk (he i)) (chainFreq_pos hm hk (he j)) (fun h1 => hij ?_)
        (chainU_shape hm hk _) (chainU_shape hm hk _)
      have h2 := (chainFreq_strictMonoOn hm hk).injOn (Finset.mem_coe.mpr (he i))
        (Finset.mem_coe.mpr (he j)) h1
      exact Fin.ext (Nat.succ_injective h2)
    have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
    have hzero : chainT n m x = 0 := LinearMap.ext_on_range hspan fun i => by
      rw [LinearMap.zero_apply]
      exact horth hν (chainFreq_pos hm hk (he i)) (hne _ (he i)) hxU (chainU_shape hm hk _)
    exact (chainT_pos hm hx).ne' (by rw [hzero, LinearMap.zero_apply])
  · rintro ⟨j, hj, rfl⟩
    exact ⟨chainFreq_pos hm hk hj, _, chainShape_ne_zero hj, chainU_shape hm hk j⟩

end Chain

/-! ### The squared frequencies as min-max values -/

section MinMax

open Module Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : LinearMap.BilinForm ℝ E} {n : ℕ}

/-- The Rayleigh quotient `R(x) = (x · U₀ x) / (x · T₀ x)`. -/
noncomputable def rayleigh (A B : LinearMap.BilinForm ℝ E) (x : E) : ℝ := B x x / A x x

/-- The values of the Rayleigh quotient on the nonzero vectors of a subspace. -/
noncomputable def rayleighSet (A B : LinearMap.BilinForm ℝ E) (S : Submodule ℝ E) : Set ℝ :=
  rayleigh A B '' {x | x ∈ S ∧ x ≠ 0}

namespace IsNormalBasis

variable {s : Basis (Fin n) ℝ E} {lam : Fin n → ℝ} (h : IsNormalBasis A B s lam)
include h

theorem le_of_repr {k : Fin n} {x : E} (hx : ∀ j ∉ Finset.Iic k, s.repr x j = 0) :
    B x x ≤ lam k * A x x := by
  rw [h.B_eq, h.A_eq, mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ Finset.Iic k
  · exact mul_le_mul_of_nonneg_right (h.mono (Finset.mem_Iic.mp hj)) (mul_self_nonneg _)
  · rw [hx j hj]
    simp

theorem ge_of_repr {k : Fin n} {x : E} (hx : ∀ j ∉ Finset.Ici k, s.repr x j = 0) :
    lam k * A x x ≤ B x x := by
  rw [h.B_eq, h.A_eq, mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ Finset.Ici k
  · exact mul_le_mul_of_nonneg_right (h.mono (Finset.mem_Ici.mp hj)) (mul_self_nonneg _)
  · rw [hx j hj]
    simp

omit h in
theorem repr_of_mem_span {t : Finset (Fin n)} {x : E}
    (hx : x ∈ Submodule.span ℝ (s '' (t : Set (Fin n)))) : ∀ j ∉ t, s.repr x j = 0 := by
  intro j hj
  by_contra h1
  exact hj (Finset.mem_coe.mp (s.mem_span_image.mp hx (Finsupp.mem_support_iff.mpr h1)))

omit h in
theorem finrank_span (s : Basis (Fin n) ℝ E) (t : Finset (Fin n)) :
    finrank ℝ (Submodule.span ℝ (s '' (t : Set (Fin n)))) = t.card := by
  have h1 := finrank_span_eq_card (R := ℝ)
    (s.linearIndependent.comp (fun i : t => (i : Fin n)) Subtype.val_injective)
  have h2 : Set.range (fun i : t => (i : Fin n)) = (t : Set (Fin n)) := by
    ext j
    simp
  rw [Set.range_comp, h2, Fintype.card_coe] at h1
  exact h1

omit h in
/-- A subspace of large dimension has a nonzero vector whose coordinates outside of `t` vanish. -/
theorem exists_mem_span (s : Basis (Fin n) ℝ E) (t : Finset (Fin n)) {S : Submodule ℝ E}
    (hS : n < finrank ℝ S + t.card) : ∃ x ∈ S, x ≠ 0 ∧ ∀ j ∉ t, s.repr x j = 0 := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis s
  have hE : finrank ℝ E = n := by rw [finrank_eq_card_basis s, Fintype.card_fin]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S
    (Submodule.span ℝ (s '' (t : Set (Fin n))))
  rw [finrank_span] at h1
  have h2 := Submodule.finrank_le (S ⊔ Submodule.span ℝ (s '' (t : Set (Fin n))))
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := S ⊓ Submodule.span ℝ (s '' (t : Set (Fin n)))) fun h3 => by
      rw [h3, finrank_bot] at h1
      lia
  exact ⟨x, hx.1, hx0, repr_of_mem_span hx.2⟩

/-- In a subspace of dimension at least `k + 1` (counted from `0`) some quotient is at least
`λ_k`. -/
theorem exists_ge (k : Fin n) {S : Submodule ℝ E} (hS : (k : ℕ) + 1 ≤ finrank ℝ S) :
    ∃ x ∈ S, x ≠ 0 ∧ lam k * A x x ≤ B x x := by
  obtain ⟨x, hx, hx0, h1⟩ := exists_mem_span s (Finset.Ici k) (S := S) (by
    rw [Fin.card_Ici]
    have := k.2
    lia)
  exact ⟨x, hx, hx0, h.ge_of_repr h1⟩

/-- In a subspace of dimension at least `n - k` some quotient is at most `λ_k`. -/
theorem exists_le (k : Fin n) {S : Submodule ℝ E} (hS : n - (k : ℕ) ≤ finrank ℝ S) :
    ∃ x ∈ S, x ≠ 0 ∧ B x x ≤ lam k * A x x := by
  obtain ⟨x, hx, hx0, h1⟩ := exists_mem_span s (Finset.Iic k) (S := S) (by
    rw [Fin.card_Iic]
    have := k.2
    lia)
  exact ⟨x, hx, hx0, h.le_of_repr h1⟩

theorem rayleigh_self (k : Fin n) : rayleigh A B (s k) = lam k := by
  rw [rayleigh, h.eig, h.self_one, mul_one, div_one]

/-- On the span of the first `k + 1` shapes the quotient has the maximum `λ_k`. -/
theorem isGreatest_span (k : Fin n) : IsGreatest (rayleighSet A B
    (Submodule.span ℝ (s '' (Finset.Iic k : Set (Fin n))))) (lam k) := by
  refine ⟨⟨s k, ⟨Submodule.subset_span ⟨k, by simp, rfl⟩, s.ne_zero k⟩, h.rayleigh_self k⟩, ?_⟩
  rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
  exact (div_le_iff₀ (h.pos hx0)).mpr (h.le_of_repr (repr_of_mem_span hx))

/-- On the span of the last `n - k` shapes the quotient has the minimum `λ_k`. -/
theorem isLeast_span (k : Fin n) : IsLeast (rayleighSet A B
    (Submodule.span ℝ (s '' (Finset.Ici k : Set (Fin n))))) (lam k) := by
  refine ⟨⟨s k, ⟨Submodule.subset_span ⟨k, by simp, rfl⟩, s.ne_zero k⟩, h.rayleigh_self k⟩, ?_⟩
  rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
  exact (le_div_iff₀ (h.pos hx0)).mpr (h.ge_of_repr (repr_of_mem_span hx))

theorem isLeast_top (k : Fin n) (hk : (k : ℕ) = 0) : IsLeast (rayleighSet A B ⊤) (lam k) := by
  refine ⟨⟨s k, ⟨Submodule.mem_top, s.ne_zero k⟩, h.rayleigh_self k⟩, ?_⟩
  rintro _ ⟨x, ⟨-, hx0⟩, rfl⟩
  refine (le_div_iff₀ (h.pos hx0)).mpr (h.ge_of_repr fun j hj => absurd ?_ hj)
  exact Finset.mem_Ici.mpr (Fin.le_def.mpr (by lia))

theorem isGreatest_top (k : Fin n) (hk : (k : ℕ) + 1 = n) :
    IsGreatest (rayleighSet A B ⊤) (lam k) := by
  refine ⟨⟨s k, ⟨Submodule.mem_top, s.ne_zero k⟩, h.rayleigh_self k⟩, ?_⟩
  rintro _ ⟨x, ⟨-, hx0⟩, rfl⟩
  refine (div_le_iff₀ (h.pos hx0)).mpr (h.le_of_repr fun j hj => absurd ?_ hj)
  exact Finset.mem_Iic.mpr (Fin.le_def.mpr (by have := j.2; lia))

/-- The restrictions of the two forms to a subspace have a system of normal modes. -/
theorem exists_restrict (S : Submodule ℝ E) : ∃ (s' : Basis (Fin (finrank ℝ S)) ℝ S)
    (lam' : Fin (finrank ℝ S) → ℝ), IsNormalBasis (A.restrict S) (B.restrict S) s' lam' := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis s
  exact exists_isNormalBasis (fun x y => h.symmA x y)
    (fun x hx => h.pos (x := (x : E)) fun h1 => hx (Subtype.ext h1)) (fun x y => h.symmB x y) rfl

omit h in
theorem rayleighSet_restrict (A B : LinearMap.BilinForm ℝ E) (S : Submodule ℝ E) :
    rayleighSet (A.restrict S) (B.restrict S) ⊤ = rayleighSet A B S := by
  ext μ
  constructor
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    exact ⟨x, ⟨x.2, fun h1 => hx (Subtype.ext h1)⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨⟨x, hx⟩, ⟨Submodule.mem_top, fun h1 => hx0 (congrArg Subtype.val h1)⟩, rfl⟩

/-- On a subspace that is not zero the quotient has a minimum and a maximum. -/
theorem exists_extrema {S : Submodule ℝ E} (hS : 0 < finrank ℝ S) :
    (∃ μ, IsLeast (rayleighSet A B S) μ) ∧ ∃ μ, IsGreatest (rayleighSet A B S) μ := by
  obtain ⟨s', lam', h'⟩ := h.exists_restrict S
  rw [← rayleighSet_restrict]
  exact ⟨⟨_, h'.isLeast_top ⟨0, hS⟩ rfl⟩,
    ⟨_, h'.isGreatest_top ⟨finrank ℝ S - 1, by lia⟩ (Nat.sub_add_cancel hS)⟩⟩

end IsNormalBasis

/-- **Proposition (the squared frequencies as min-max values).** Let `λ₁ ≤ ... ≤ λₙ` be as in the
theorem on normal modes. Then `λ_k` is the minimum over the subspaces `S` of dimension `k` of the
maximum of `R` on the nonzero vectors of `S`, and it is the maximum over the subspaces `S` of
dimension `n - k + 1` of the minimum of `R`. In particular `λ₁ = min R` and `λₙ = max R`. In Lean
the index `k` starts at `0`, so that the dimensions are `k + 1` and `n - k`, and the first part says
that the inner maxima and minima exist. -/
@[book "prop:sosc-minmax"]
theorem minmax {s : Basis (Fin n) ℝ E} {lam : Fin n → ℝ} (h : IsNormalBasis A B s lam) :
    (∀ S : Submodule ℝ E, 0 < finrank ℝ S →
      (∃ μ, IsLeast (rayleighSet A B S) μ) ∧ ∃ μ, IsGreatest (rayleighSet A B S) μ) ∧
    (∀ k : Fin n, IsLeast {μ | ∃ S : Submodule ℝ E, finrank ℝ S = (k : ℕ) + 1 ∧
      IsGreatest (rayleighSet A B S) μ} (lam k)) ∧
    (∀ k : Fin n, IsGreatest {μ | ∃ S : Submodule ℝ E, finrank ℝ S = n - (k : ℕ) ∧
      IsLeast (rayleighSet A B S) μ} (lam k)) ∧
    (∀ k : Fin n, (k : ℕ) = 0 → IsLeast (rayleighSet A B ⊤) (lam k)) ∧
    ∀ k : Fin n, (k : ℕ) + 1 = n → IsGreatest (rayleighSet A B ⊤) (lam k) := by
  refine ⟨fun S hS => h.exists_extrema hS, fun k => ⟨⟨_, ?_, h.isGreatest_span k⟩, ?_⟩,
    fun k => ⟨⟨_, ?_, h.isLeast_span k⟩, ?_⟩, h.isLeast_top, h.isGreatest_top⟩
  · rw [IsNormalBasis.finrank_span, Fin.card_Iic]
  · rintro μ ⟨S, hS, hμ⟩
    obtain ⟨x, hx, hx0, h1⟩ := h.exists_ge k hS.ge
    exact ((le_div_iff₀ (h.pos hx0)).mpr h1).trans (hμ.2 ⟨x, ⟨hx, hx0⟩, rfl⟩)
  · rw [IsNormalBasis.finrank_span, Fin.card_Ici]
  · rintro μ ⟨S, hS, hμ⟩
    obtain ⟨x, hx, hx0, h1⟩ := h.exists_le k hS.ge
    exact (hμ.2 ⟨x, ⟨hx, hx0⟩, rfl⟩).trans ((div_le_iff₀ (h.pos hx0)).mpr h1)

/-- **Proposition (stiffer and heavier systems), part 1.** If `U₀' - U₀` is positive semidefinite,
then the roots `λ_k'` for `(T₀, U₀')` satisfy `λ_k' ≥ λ_k` for all `k`. -/
@[book "prop:sosc-stiffer"]
theorem stiffer {B' : LinearMap.BilinForm ℝ E} {s s' : Basis (Fin n) ℝ E} {lam lam' : Fin n → ℝ}
    (h : IsNormalBasis A B s lam) (h' : IsNormalBasis A B' s' lam')
    (hB : ∀ x, 0 ≤ (B' - B) x x) (k : Fin n) : lam k ≤ lam' k := by
  obtain ⟨x, hx, hx0, h1⟩ := h.exists_ge k
    (S := Submodule.span ℝ (s' '' (Finset.Iic k : Set (Fin n))))
    (by rw [IsNormalBasis.finrank_span, Fin.card_Iic])
  have h2 := h'.le_of_repr (IsNormalBasis.repr_of_mem_span hx)
  have h3 := hB x
  rw [LinearMap.sub_apply, LinearMap.sub_apply] at h3
  exact le_of_mul_le_mul_right (by linarith) (h.pos hx0)

/-- **Proposition (stiffer and heavier systems), part 2.** If `T₀' - T₀` and `U₀` are positive
semidefinite, then the roots `λ_k'` for `(T₀', U₀)` satisfy `λ_k' ≤ λ_k` for all `k`. -/
@[book "prop:sosc-stiffer"]
theorem heavier {A' : LinearMap.BilinForm ℝ E} {s s' : Basis (Fin n) ℝ E} {lam lam' : Fin n → ℝ}
    (h : IsNormalBasis A B s lam) (h' : IsNormalBasis A' B s' lam')
    (hA : ∀ x, 0 ≤ (A' - A) x x) (hB : ∀ x, 0 ≤ B x x) (k : Fin n) : lam' k ≤ lam k := by
  obtain ⟨x, hx, hx0, h1⟩ := h'.exists_ge k
    (S := Submodule.span ℝ (s '' (Finset.Iic k : Set (Fin n))))
    (by rw [IsNormalBasis.finrank_span, Fin.card_Iic])
  have h2 := h.le_of_repr (IsNormalBasis.repr_of_mem_span hx)
  have h3 := hA x
  rw [LinearMap.sub_apply, LinearMap.sub_apply] at h3
  have h4 := mul_le_mul_of_nonneg_left (sub_nonneg.mp h3) (h'.lam_nonneg hB k)
  exact le_of_mul_le_mul_right (by linarith) (h.pos hx0)

/-- **Proposition (one constraint).** Let `λ₁' ≤ ... ≤ λ'_{n-1}` be the roots for the restrictions
of `T₂` and `U₂` to a hyperplane `H`. Then `λ₁ ≤ λ₁' ≤ λ₂ ≤ λ₂' ≤ ... ≤ λ'_{n-1} ≤ λₙ`. Each shape
`s_k` that lies in `H` is also the shape of a mode of the constrained system, with the same `λ_k`.
In Lean the space has the dimension `n + 1` and `H` has the dimension `n`. -/
@[book "prop:sosc-interlace"]
theorem interlace {s : Basis (Fin (n + 1)) ℝ E} {lam : Fin (n + 1) → ℝ}
    (h : IsNormalBasis A B s lam) (H : Submodule ℝ E) {s' : Basis (Fin n) ℝ H} {lam' : Fin n → ℝ}
    (h' : IsNormalBasis (A.restrict H) (B.restrict H) s' lam') :
    (∀ k : Fin n, lam k.castSucc ≤ lam' k ∧ lam' k ≤ lam k.succ) ∧
      ∀ (k : Fin (n + 1)) (hk : s k ∈ H), (⟨s k, hk⟩ : H) ≠ 0 ∧
        ∀ w, B.restrict H ⟨s k, hk⟩ w = lam k * A.restrict H ⟨s k, hk⟩ w := by
  refine ⟨fun k => ⟨?_, ?_⟩, fun k hk => ⟨fun h1 => s.ne_zero k (congrArg Subtype.val h1),
    fun w => h.eig k w⟩⟩
  · obtain ⟨x, hx, hx0, h1⟩ := h.exists_ge k.castSucc
      (S := (Submodule.span ℝ (s' '' (Finset.Iic k : Set (Fin n)))).map H.subtype)
      (by rw [Submodule.finrank_map_subtype_eq, IsNormalBasis.finrank_span, Fin.card_Iic,
        Fin.val_castSucc])
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    have h2 : B y y ≤ lam' k * A y y := h'.le_of_repr (IsNormalBasis.repr_of_mem_span hy)
    exact le_of_mul_le_mul_right (h1.trans h2) (h.pos hx0)
  · obtain ⟨x, hx, hx0, h1⟩ := h.exists_le k.succ
      (S := (Submodule.span ℝ (s' '' (Finset.Ici k : Set (Fin n)))).map H.subtype)
      (by
        rw [Submodule.finrank_map_subtype_eq, IsNormalBasis.finrank_span, Fin.card_Ici,
          Fin.val_succ]
        lia)
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    have h2 : lam' k * A y y ≤ B y y := h'.ge_of_repr (IsNormalBasis.repr_of_mem_span hy)
    exact le_of_mul_le_mul_right (h2.trans h1) (h.pos hx0)

end MinMax

/-! ### The response to a periodic force -/

section Forced

open Module

/-- The combination `p cos(Ω t) + q sin(Ω t)` solves the forced equation if its coefficients do. -/
theorem isOsc_combination {γ l Ω c p q : ℝ} (h1 : (l - Ω ^ 2) * p + γ * Ω * q = c)
    (h2 : (l - Ω ^ 2) * q - γ * Ω * p = 0) :
    IsOsc γ l Ω c fun t => p * Real.cos (Ω * t) + q * Real.sin (Ω * t) := by
  have h0 : ∀ t : ℝ, HasDerivAt (fun t => Ω * t) Ω t := fun t =>
    ((hasDerivAt_id t).const_mul Ω).congr_deriv (mul_one Ω)
  refine ⟨_, _, fun t => (((h0 t).cos).const_mul p).add (((h0 t).sin).const_mul q),
    fun t => (((((h0 t).sin).neg).mul_const Ω).const_mul p).add
      ((((h0 t).cos).mul_const Ω).const_mul q), fun t => ?_⟩
  simp only
  linear_combination Real.cos (Ω * t) * h1 + Real.sin (Ω * t) * h2

/-- The difference of two solutions of the forced equation solves the equation without a force. -/
theorem IsOsc.sub {γ l Ω c : ℝ} {y z : ℝ → ℝ} (hy : IsOsc γ l Ω c y) (hz : IsOsc γ l Ω c z) :
    IsOsc γ l Ω 0 fun t => y t - z t := by
  obtain ⟨v, a, h1, h2, h3⟩ := hy
  obtain ⟨v', a', h1', h2', h3'⟩ := hz
  refine ⟨fun t => v t - v' t, fun t => a t - a' t, fun t => (h1 t).sub (h1' t),
    fun t => (h2 t).sub (h2' t), fun t => ?_⟩
  linear_combination h3 t - h3' t

/-- Resonance: at the times `t = (π/2 + 2 π n)/Ω` the value `Ω y(t)` is `y'(0) + c t/2`. -/
theorem IsOsc.resonance {Ω c : ℝ} (hΩ : 0 < Ω) (hc : c ≠ 0) {y : ℝ → ℝ}
    (hy : IsOsc 0 (Ω ^ 2) Ω c y) (R : ℝ) : ∃ t, 0 ≤ t ∧ R < |y t| := by
  obtain ⟨v, a, h1, h2, h3⟩ := hy
  have h0 : ∀ t : ℝ, HasDerivAt (fun t => Ω * t) Ω t := fun t =>
    ((hasDerivAt_id t).const_mul Ω).congr_deriv (mul_one Ω)
  let Q : ℝ → ℝ := fun t => v t * Real.cos (Ω * t) + Ω * y t * Real.sin (Ω * t)
    - c * (t / 2 + Real.sin (Ω * t) * Real.cos (Ω * t) / (2 * Ω))
  have hQ : ∀ t, HasDerivAt Q 0 t := fun t => by
    refine ((((h2 t).mul (h0 t).cos).add (((h1 t).const_mul Ω).mul (h0 t).sin)).sub
      ((((hasDerivAt_id t).div_const 2).add
        ((((h0 t).sin).mul (h0 t).cos).div_const (2 * Ω))).const_mul c)).congr_deriv ?_
    have h4 : a t = c * Real.cos (Ω * t) - Ω ^ 2 * y t := by linear_combination h3 t
    rw [h4]
    field_simp
    linear_combination c * Real.sin_sq_add_cos_sq (Ω * t)
  have hconst : ∀ t, Q t = v 0 := fun t => by
    rw [is_const_of_deriv_eq_zero (fun t => (hQ t).differentiableAt) (fun t => (hQ t).deriv) t 0]
    simp [Q]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (R * Ω + |v 0|) * Ω / |c|)
  have hp := Real.pi_gt_three
  have hc0 : 0 < |c| := abs_pos.mpr hc
  set t : ℝ := (Real.pi / 2 + n * (2 * Real.pi)) / Ω with ht
  have ht0 : (n : ℝ) / Ω ≤ t := by
    rw [ht]
    refine div_le_div_of_nonneg_right ?_ hΩ.le
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have harg : Ω * t = Real.pi / 2 + n * (2 * Real.pi) := by
    rw [ht]
    field_simp
  have hval := hconst t
  simp only [Q] at hval
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_pi_div_two,
    Real.sin_pi_div_two] at hval
  have hval' : Ω * y t = v 0 + c * (t / 2) := by linear_combination hval
  refine ⟨t, le_trans (by positivity) ht0, ?_⟩
  have h5 : |c| * (t / 2) - |v 0| ≤ Ω * |y t| := by
    have h6 : |Ω * y t| = Ω * |y t| := by rw [abs_mul, abs_of_pos hΩ]
    have h7 : |c * (t / 2)| = |c| * (t / 2) := by
      rw [abs_mul, abs_of_nonneg (a := t / 2) (by
        have : (0 : ℝ) ≤ n / Ω := by positivity
        linarith)]
    rw [← h6, hval', ← h7]
    have h8 := abs_sub_abs_le_abs_sub (c * (t / 2)) (-v 0)
    rw [abs_neg, sub_neg_eq_add, add_comm (c * (t / 2))] at h8
    exact h8
  rw [div_lt_iff₀ hc0] at hn
  have h9 : 2 * (R * Ω + |v 0|) < |c| * t := by
    have h10 : 2 * (R * Ω + |v 0|) < n * |c| / Ω := by rwa [lt_div_iff₀ hΩ]
    have h11 : n * |c| / Ω = |c| * (n / Ω) := by ring
    rw [h11] at h10
    exact h10.trans_le (mul_le_mul_of_nonneg_left ht0 hc0.le)
  nlinarith

/-- With damping each free oscillation tends to `0`. -/
theorem IsOsc.tendsto_zero {γ l Ω : ℝ} (hγ : 0 < γ) (hl : 0 < l) {z : ℝ → ℝ}
    (hz : IsOsc γ l Ω 0 z) : Tendsto z atTop (𝓝 0) := by
  obtain ⟨v, a, h1, h2, h3⟩ := hz
  obtain ⟨ε, hε, e1, e2, e3⟩ : ∃ ε > 0, 2 * ε ≤ γ ∧ 4 * ε ^ 2 ≤ l ∧ 2 * γ * ε ≤ l := by
    refine ⟨min (γ / 2) (min (√l / 2) (l / (2 * γ))), by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (γ / 2) (min (√l / 2) (l / (2 * γ)))]
    · have h4 : min (γ / 2) (min (√l / 2) (l / (2 * γ))) ≤ √l / 2 :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h5 : 0 < min (γ / 2) (min (√l / 2) (l / (2 * γ))) := by positivity
      nlinarith [Real.sq_sqrt hl.le, Real.sqrt_nonneg l]
    · have h4 : min (γ / 2) (min (√l / 2) (l / (2 * γ))) ≤ l / (2 * γ) :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h4
      linarith
  let V : ℝ → ℝ := fun t => 1 / 2 * v t ^ 2 + l / 2 * z t ^ 2 + ε * (z t * v t)
  have hV : ∀ t, HasDerivAt V (v t * a t + l * (z t * v t) + ε * (v t * v t + z t * a t)) t :=
    fun t => by
      refine ((((h2 t).pow 2).const_mul (1 / 2)).add (((h1 t).pow 2).const_mul (l / 2))
        |>.add (((h1 t).mul (h2 t)).const_mul ε)).congr_deriv ?_
      simp
      ring
  have hV' : ∀ t, v t * a t + l * (z t * v t) + ε * (v t * v t + z t * a t) ≤ -(ε / 2) * V t := by
    intro t
    have h4 : a t = -(γ * v t) - l * z t := by linear_combination h3 t
    rw [h4]
    have h5 : 0 ≤ γ * (v t / 2 + ε * z t) ^ 2 := by positivity
    have h6 : 0 ≤ (γ - 2 * ε) * v t ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h7 : 0 ≤ ε * (l - 2 * γ * ε) * z t ^ 2 :=
      mul_nonneg (mul_nonneg hε.le (by linarith)) (sq_nonneg _)
    have h8 : 0 ≤ ε * (v t - 2 * ε * z t) ^ 2 := by positivity
    have h9 : 0 ≤ ε * (l - 4 * ε ^ 2) * z t ^ 2 :=
      mul_nonneg (mul_nonneg hε.le (by linarith)) (sq_nonneg _)
    have h10 : 0 ≤ ε * l * z t ^ 2 := by positivity
    have h11 : 0 ≤ ε * v t ^ 2 := by positivity
    simp only [V]
    nlinarith
  have hVz : ∀ t, l / 4 * z t ^ 2 ≤ V t := fun t => by
    have h4 : 0 ≤ (l - 4 * ε ^ 2) * z t ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h5 : 0 ≤ (v t + ε * z t) ^ 2 := sq_nonneg _
    have h6 : 0 ≤ ε ^ 2 * z t ^ 2 := by positivity
    simp only [V]
    nlinarith
  have hW : ∀ t, HasDerivAt (fun t => V t * Real.exp (ε / 2 * t))
      ((v t * a t + l * (z t * v t) + ε * (v t * v t + z t * a t) + ε / 2 * V t)
        * Real.exp (ε / 2 * t)) t := fun t => by
    have h4 : HasDerivAt (fun t => ε / 2 * t) (ε / 2) t :=
      ((hasDerivAt_id t).const_mul (ε / 2)).congr_deriv (mul_one _)
    refine ((hV t).mul h4.exp).congr_deriv ?_
    ring
  have hanti : Antitone fun t => V t * Real.exp (ε / 2 * t) :=
    antitone_of_deriv_nonpos (fun t => (hW t).differentiableAt) fun t => by
      rw [(hW t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hV' t]) (Real.exp_pos _).le
  have hbound : ∀ᶠ t in atTop, z t ^ 2 ≤ 4 / l * V 0 * Real.exp (-(ε / 2 * t)) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h4 := hanti ht
    simp only [mul_zero, Real.exp_zero, mul_one] at h4
    have h5 : V t ≤ V 0 * Real.exp (-(ε / 2 * t)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact h4
    have h6 := (hVz t).trans h5
    have h7 : z t ^ 2 = 4 / l * (l / 4 * z t ^ 2) := by field_simp
    rw [h7, mul_assoc]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  have hexp : Tendsto (fun t => 4 / l * V 0 * Real.exp (-(ε / 2 * t))) atTop (𝓝 0) := by
    have h4 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0 < ε / 2 by positivity))).const_mul (4 / l * V 0)
    rw [mul_zero] at h4
    exact h4
  have hsq : Tendsto (fun t => z t ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun _ => sq_nonneg _) hbound
  have h4 := hsq.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h4
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h4

/-- A periodic function that tends to `0` is `0`. -/
theorem eq_zero_of_periodic {F : Type*} [NormedAddCommGroup F] {d : ℝ → F} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic d T) (h : Tendsto d atTop (𝓝 0)) (t : ℝ) : d t = 0 := by
  have h1 : Tendsto (fun n : ℕ => d (t + n * T)) atTop (𝓝 0) :=
    h.comp (tendsto_atTop_add_const_left _ t
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hT))
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) h1
  exact (hp.nat_mul n t).symm

/-- The amplitude `|f| / √((l - Ω²)² + γ² Ω²)` of the response of an oscillator with `ν² = l`. -/
noncomputable def forcedAmplitude (γ l f Ω : ℝ) : ℝ :=
  |f| / √((l - Ω ^ 2) ^ 2 + γ ^ 2 * Ω ^ 2)

/-- With damping there is a solution with the amplitude `forcedAmplitude` and the period of the
force. -/
theorem exists_isOsc_amplitude {γ l Ω : ℝ} (hγ : 0 < γ) (hΩ : 0 < Ω) (c : ℝ) :
    ∃ δ, IsOsc γ l Ω c fun t => forcedAmplitude γ l c Ω * Real.cos (Ω * t - δ) := by
  obtain ⟨θ, h1, h2⟩ := exists_polar (l - Ω ^ 2) (γ * Ω)
  rw [mul_pow γ] at h1 h2
  have hD0 : 0 < (l - Ω ^ 2) ^ 2 + γ ^ 2 * Ω ^ 2 := by positivity
  have hD := Real.sqrt_pos.mpr hD0
  generalize hR : √((l - Ω ^ 2) ^ 2 + γ ^ 2 * Ω ^ 2) = R at h1 h2 hD
  have hsol : IsOsc γ l Ω c fun t => c / R * Real.cos (Ω * t - θ) := by
    have h3 := isOsc_combination (γ := γ) (l := l) (Ω := Ω) (c := c)
      (p := c / R * Real.cos θ) (q := c / R * Real.sin θ) (by
        rw [h1, h2]
        field_simp
        linear_combination c * Real.sin_sq_add_cos_sq θ) (by
        rw [h1, h2]
        ring)
    refine (congrArg (IsOsc γ l Ω c) (funext fun t => ?_)).mp h3
    rw [Real.cos_sub]
    ring
  rcases le_total 0 c with h | h
  · refine ⟨θ, ?_⟩
    rw [forcedAmplitude, hR, abs_of_nonneg h]
    exact hsol
  · refine ⟨θ + Real.pi, ?_⟩
    rw [forcedAmplitude, hR, abs_of_nonpos h]
    refine (congrArg (IsOsc γ l Ω c) (funext fun t => ?_)).mp hsol
    rw [← sub_sub, Real.cos_sub_pi]
    ring

/-- For `γ² < 2 l` the amplitude is largest at `Ω = √(l - γ²/2)`. -/
theorem forcedAmplitude_lt {γ l f : ℝ} (hγ : 0 < γ) (hf : f ≠ 0) (hl : γ ^ 2 < 2 * l) {Ω : ℝ}
    (hΩ : 0 ≤ Ω) (hne : Ω ≠ √(l - γ ^ 2 / 2)) :
    forcedAmplitude γ l f Ω < forcedAmplitude γ l f (√(l - γ ^ 2 / 2)) := by
  have hr : 0 < l - γ ^ 2 / 2 := by linarith
  have h1 : Ω ^ 2 - (l - γ ^ 2 / 2) ≠ 0 := fun h => hne (by
    rw [← sub_eq_zero.mp h, Real.sqrt_sq hΩ])
  have h2 : 0 < (Ω ^ 2 - (l - γ ^ 2 / 2)) ^ 2 := by positivity
  have hγ2 : 0 < γ ^ 2 := by positivity
  rw [forcedAmplitude, forcedAmplitude, Real.sq_sqrt hr.le]
  refine div_lt_div_of_pos_left (abs_pos.mpr hf) (Real.sqrt_pos.mpr ?_)
    (Real.sqrt_lt_sqrt ?_ ?_)
  · positivity
  · positivity
  · nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A B : LinearMap.BilinForm ℝ E} {n : ℕ} {s : Basis (Fin n) ℝ E} {lam : Fin n → ℝ}

theorem periodic_cos_mul {Ω : ℝ} (hΩ : 0 < Ω) (δ t : ℝ) :
    Real.cos (Ω * (t + 2 * Real.pi / Ω) - δ) = Real.cos (Ω * t - δ) := by
  have h1 : Ω * (t + 2 * Real.pi / Ω) - δ = Ω * t - δ + 2 * Real.pi := by
    field_simp
    ring
  rw [h1, Real.cos_add_two_pi]

/-- **Proposition (the response to a periodic force), part 1.** Let `γ = 0`, and let `Ω² ≠ λ_k` for
each `k` with `f_k ≠ 0`. Then `q(t) = cos(Ω t) ∑ f_k/(λ_k - Ω²) s_k`, with the sum over the `k` with
`f_k ≠ 0`, is a solution of `T₀ q'' + U₀ q = cos(Ω t) f` with the period of the force. In Lean
`f_k = f(s_k)`. -/
@[book "prop:sosc-forced"]
theorem forced_response (h : IsNormalBasis A B s lam) {Ω : ℝ} (hΩ : 0 < Ω) (f : E →ₗ[ℝ] ℝ)
    (hne : ∀ k, f (s k) ≠ 0 → Ω ^ 2 ≠ lam k) :
    IsForcedMotion A B 0 Ω f (fun t => Real.cos (Ω * t)
      • ∑ k with f (s k) ≠ 0, (f (s k) / (lam k - Ω ^ 2)) • s k) ∧
    Function.Periodic (fun t => Real.cos (Ω * t)
      • ∑ k with f (s k) ≠ 0, (f (s k) / (lam k - Ω ^ 2)) • s k) (2 * Real.pi / Ω) := by
  have hsum : ∑ k with f (s k) ≠ 0, (f (s k) / (lam k - Ω ^ 2)) • s k
      = ∑ k, (f (s k) / (lam k - Ω ^ 2)) • s k := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    have h1 : f (s k) = 0 := by
      by_contra h2
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    rw [h1, zero_div, zero_smul]
  rw [hsum]
  constructor
  · refine (h.forced_iff 0 Ω f _).mpr fun k => ?_
    have h1 := isOsc_combination (γ := 0) (l := lam k) (Ω := Ω) (c := f (s k))
      (p := f (s k) / (lam k - Ω ^ 2)) (q := 0) (by
        by_cases h2 : f (s k) = 0
        · rw [h2]
          simp
        · have h3 : lam k - Ω ^ 2 ≠ 0 := sub_ne_zero.mpr (hne k h2).symm
          field_simp
          ring) (by simp)
    refine (congrArg (IsOsc 0 (lam k) Ω (f (s k))) (funext fun t => ?_)).mp h1
    rw [map_smul, h.coord_sum fun k => f (s k) / (lam k - Ω ^ 2), smul_eq_mul]
    ring
  · intro t
    have h1 := periodic_cos_mul hΩ 0 t
    simp only [sub_zero] at h1
    simp only [h1]

/-- **Proposition (the response to a periodic force), part 2.** Let `γ = 0`, and let `Ω² = λ_k` for
some `k` with `f_k ≠ 0`. Then every solution is unbounded, and none is periodic. In Lean every
solution is already unbounded for `t ≥ 0`. -/
@[book "prop:sosc-forced"]
theorem forced_resonance (h : IsNormalBasis A B s lam) {Ω : ℝ} (hΩ : 0 < Ω) (f : E →ₗ[ℝ] ℝ)
    {k : Fin n} (hk : Ω ^ 2 = lam k) (hf : f (s k) ≠ 0) {q : ℝ → E}
    (hq : IsForcedMotion A B 0 Ω f q) :
    ¬Bornology.IsBounded (q '' Ici 0) ∧ ∀ T, T ≠ 0 → ¬Function.Periodic q T := by
  have hy := (h.forced_iff 0 Ω f q).mp hq k
  rw [← hk] at hy
  have h1 : ¬Bornology.IsBounded (q '' Ici 0) := by
    intro hb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
    obtain ⟨t, ht, h2⟩ := hy.resonance hΩ hf (‖(A (s k)).toContinuousLinearMap‖ * C)
    have h3 := (A (s k)).toContinuousLinearMap.le_opNorm (q t)
    have h4 := mul_le_mul_of_nonneg_left (hC (q t) ⟨t, ht, rfl⟩)
      (norm_nonneg (A (s k)).toContinuousLinearMap)
    exact absurd (h2.trans_le (h3.trans h4)) (lt_irrefl _)
  refine ⟨h1, fun T hT hp => h1 ?_⟩
  obtain ⟨v, -, hv, -⟩ := hq
  exact (hp.isBounded_of_continuous hT
    (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt)).subset (image_subset_range _ _)

/-- **Proposition (the response to a periodic force), part 3.** Let `γ > 0`, and let `U₀` be
positive definite. Then there is exactly one solution of period `2π/Ω`, and every solution
approaches it as `t → ∞`. In it `y_k` is an oscillation with the amplitude `|f_k| / √((ν_k² - Ω²)² +
γ² Ω²)`. If `f_k ≠ 0` and `γ² < 2 ν_k²`, this is largest at `Ω = √(ν_k² - γ²/2)`. In Lean `ν_k²` is
the number `λ_k > 0`. -/
@[book "prop:sosc-forced"]
theorem forced_damped (h : IsNormalBasis A B s lam) (hB : ∀ x, x ≠ 0 → 0 < B x x) {γ Ω : ℝ}
    (hγ : 0 < γ) (hΩ : 0 < Ω) (f : E →ₗ[ℝ] ℝ) :
    (∃ q₀ : ℝ → E, (IsForcedMotion A B γ Ω f q₀ ∧ Function.Periodic q₀ (2 * Real.pi / Ω)) ∧
      (∀ q, IsForcedMotion A B γ Ω f q → Function.Periodic q (2 * Real.pi / Ω) → q = q₀) ∧
      (∀ q, IsForcedMotion A B γ Ω f q → Tendsto (fun t => q t - q₀ t) atTop (𝓝 0)) ∧
      ∀ k, ∃ δ, ∀ t, A (s k) (q₀ t)
        = forcedAmplitude γ (lam k) (f (s k)) Ω * Real.cos (Ω * t - δ)) ∧
    ∀ k, f (s k) ≠ 0 → γ ^ 2 < 2 * lam k → ∀ Ω', 0 ≤ Ω' → Ω' ≠ √(lam k - γ ^ 2 / 2) →
      forcedAmplitude γ (lam k) (f (s k)) Ω'
        < forcedAmplitude γ (lam k) (f (s k)) (√(lam k - γ ^ 2 / 2)) := by
  refine ⟨?_, fun k hf hl Ω' h1 h2 => forcedAmplitude_lt hγ hf hl h1 h2⟩
  choose δ hδ using fun k => exists_isOsc_amplitude (l := lam k) hγ hΩ (f (s k))
  let y : Fin n → ℝ → ℝ := fun k t =>
    forcedAmplitude γ (lam k) (f (s k)) Ω * Real.cos (Ω * t - δ k)
  have hq₀ : IsForcedMotion A B γ Ω f fun t => ∑ k, y k t • s k := by
    refine (h.forced_iff γ Ω f _).mpr fun k => ?_
    simp only [h.coord_sum fun k => y k _]
    exact hδ k
  have hper : Function.Periodic (fun t => ∑ k, y k t • s k) (2 * Real.pi / Ω) := fun t => by
    simp only [y, periodic_cos_mul hΩ]
  have hlim : ∀ q, IsForcedMotion A B γ Ω f q →
      Tendsto (fun t => q t - ∑ k, y k t • s k) atTop (𝓝 0) := by
    intro q hq
    have h1 : ∀ k, Tendsto (fun t => (A (s k) (q t) - y k t) • s k) atTop (𝓝 0) := fun k => by
      have h2 := (((h.forced_iff γ Ω f q).mp hq k).sub (hδ k)).tendsto_zero hγ (h.lam_pos hB k)
      have h3 := h2.smul_const (s k)
      rw [zero_smul] at h3
      exact h3
    have h2 := tendsto_finsetSum Finset.univ fun k _ => h1 k
    rw [Finset.sum_const_zero] at h2
    refine h2.congr fun t => ?_
    simp only [sub_smul, Finset.sum_sub_distrib, h.sum_coord]
  refine ⟨_, ⟨hq₀, hper⟩, fun q hq hqp => ?_, hlim, fun k => ⟨δ k, fun t =>
    h.coord_sum (fun k => y k t) k⟩⟩
  funext t
  exact sub_eq_zero.mp (eq_zero_of_periodic (by have := Real.pi_pos; positivity)
    (hqp.sub hper) (hlim q hq) t)

end Forced

/-! ### Linear equations with variable coefficients -/

section LinearODE

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The terms of the series of a solution of `y' = A(t) y` with `y(0) = x₀`: the first term is `x₀`,
and the next term is the integral of `A` times the term before. -/
noncomputable def seriesTerm (A : ℝ → F →L[ℝ] F) (x₀ : F) : ℕ → ℝ → F
  | 0 => fun _ => x₀
  | k + 1 => fun t => ∫ s in (0 : ℝ)..t, A s (seriesTerm A x₀ k s)

variable [CompleteSpace F] {A : ℝ → F →L[ℝ] F} (hA : Continuous A) (x₀ : F)
include hA

theorem continuous_seriesTerm (k : ℕ) : Continuous (seriesTerm A x₀ k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact continuous_iff_continuousAt.mpr fun t =>
      ((hA.clm_apply ih).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

theorem hasDerivAt_seriesTerm (k : ℕ) (t : ℝ) :
    HasDerivAt (seriesTerm A x₀ (k + 1)) (A t (seriesTerm A x₀ k t)) t :=
  ((hA.clm_apply (continuous_seriesTerm hA x₀ k)).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem norm_seriesTerm_le {R K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ s ∈ Icc (-R) R, ‖A s‖ ≤ K) (k : ℕ) :
    ∀ t ∈ Icc (-R) R, ‖seriesTerm A x₀ k t‖ ≤ ‖x₀‖ * K ^ k / k.factorial * |t| ^ k := by
  induction k with
  | zero =>
    intro t _
    simp [seriesTerm]
  | succ k ih =>
    intro t ht
    have hR : 0 ≤ R := by linarith [ht.1, ht.2]
    have hsub : uIoc 0 t ⊆ Icc (-R) R := by
      intro s hs
      rcases mem_uIoc.mp hs with h | h
      · exact ⟨by linarith [h.1], h.2.trans ht.2⟩
      · exact ⟨ht.1.trans h.1.le, h.2.trans hR⟩
    have hcont : Continuous fun s => A s (seriesTerm A x₀ k s) :=
      hA.clm_apply (continuous_seriesTerm hA x₀ k)
    have h1 : ‖seriesTerm A x₀ (k + 1) t‖ ≤ ∫ s in uIoc 0 t, ‖A s (seriesTerm A x₀ k s)‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    refine h1.trans ?_
    have h2 : ∫ s in uIoc 0 t, ‖A s (seriesTerm A x₀ k s)‖
        ≤ ∫ s in uIoc 0 t, K * (‖x₀‖ * K ^ k / k.factorial) * |s - 0| ^ k := by
      refine MeasureTheory.setIntegral_mono_on hcont.norm.integrableOn_uIoc
        (Continuous.integrableOn_uIoc (by fun_prop)) measurableSet_uIoc fun s hs => ?_
      have h3 := (A s).le_opNorm (seriesTerm A x₀ k s)
      rw [sub_zero, mul_assoc]
      exact h3.trans (mul_le_mul (hK s (hsub hs)) (ih s (hsub hs)) (norm_nonneg _) hK0)
    refine h2.trans (le_of_eq ?_)
    rw [MeasureTheory.integral_const_mul, integral_pow_abs_sub_uIoc, sub_zero, Nat.factorial_succ]
    push_cast
    have h4 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h5 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- A linear equation `y' = A(t) y` with a continuous coefficient has a solution on the whole line
for each start. -/
theorem exists_linear_ode : ∃ y : ℝ → F, y 0 = x₀ ∧ ∀ t, HasDerivAt y (A t (y t)) t := by
  have hzero : ∀ k, seriesTerm A x₀ (k + 1) 0 = 0 := fun k => intervalIntegral.integral_same
  refine ⟨fun t => ∑' k, seriesTerm A x₀ k t, ?_, fun t => ?_⟩
  · change ∑' k, seriesTerm A x₀ k 0 = x₀
    rw [tsum_eq_single 0 fun k hk => ?_]
    · rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      exact hzero j
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -(|t| + 1)) (b := |t| + 1)).exists_bound_of_continuousOn
    hA.continuousOn
  have hR : 0 < |t| + 1 := by positivity
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨by linarith, hR.le⟩)
  have hball : ∀ s ∈ ball (0 : ℝ) (|t| + 1), s ∈ Icc (-(|t| + 1)) (|t| + 1) := fun s hs => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    exact ⟨(abs_lt.mp hs).1.le, (abs_lt.mp hs).2.le⟩
  let b : ℕ → ℝ := fun k => ‖x₀‖ * ((K * (|t| + 1)) ^ k / k.factorial)
  have hb : Summable b := (Real.summable_pow_div_factorial _).mul_left _
  have hterm : ∀ k, ∀ s ∈ ball (0 : ℝ) (|t| + 1), ‖seriesTerm A x₀ k s‖ ≤ b k := fun k s hs => by
    refine (norm_seriesTerm_le hA x₀ hK0 hK k s (hball s hs)).trans ?_
    have h1 : |s| ^ k ≤ (|t| + 1) ^ k := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
      exact pow_le_pow_left₀ (abs_nonneg s) hs.le k
    calc ‖x₀‖ * K ^ k / k.factorial * |s| ^ k
        ≤ ‖x₀‖ * K ^ k / k.factorial * (|t| + 1) ^ k :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = b k := by
          simp only [b, mul_pow]
          ring
  have ht : t ∈ ball (0 : ℝ) (|t| + 1) := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith
  let d : ℕ → ℝ → F := fun k s => match k with
    | 0 => 0
    | j + 1 => A s (seriesTerm A x₀ j s)
  let u : ℕ → ℝ := fun k => match k with
    | 0 => 0
    | j + 1 => K * b j
  have hu : Summable u := (summable_nat_add_iff 1).mp (hb.mul_left K)
  have hd : ∀ k, ∀ s ∈ ball (0 : ℝ) (|t| + 1), HasDerivAt (seriesTerm A x₀ k) (d k s) s := by
    intro k s _
    rcases k with _ | j
    · exact hasDerivAt_const s x₀
    · exact hasDerivAt_seriesTerm hA x₀ j s
  have hdu : ∀ k, ∀ s ∈ ball (0 : ℝ) (|t| + 1), ‖d k s‖ ≤ u k := by
    intro k s hs
    rcases k with _ | j
    · exact norm_zero.le
    · exact ((A s).le_opNorm _).trans
        (mul_le_mul (hK s (hball s hs)) (hterm j s hs) (norm_nonneg _) hK0)
  have hsum : Summable fun k => seriesTerm A x₀ k t :=
    Summable.of_norm_bounded hb fun k => hterm k t ht
  have hsum0 : Summable fun k => seriesTerm A x₀ k 0 :=
    Summable.of_norm_bounded hb fun k => hterm k 0 (mem_ball_self hR)
  refine (hasDerivAt_tsum_of_isPreconnected hu isOpen_ball
    (convex_ball (0 : ℝ) (|t| + 1)).isPreconnected hd hdu (mem_ball_self hR) hsum0
    ht).congr_deriv ?_
  have hdsum : Summable fun k => d k t := Summable.of_norm_bounded hu fun k => hdu k t ht
  rw [hdsum.tsum_eq_zero_add]
  change (0 : F) + ∑' k, A t (seriesTerm A x₀ k t) = A t (∑' k, seriesTerm A x₀ k t)
  rw [zero_add, (A t).map_tsum hsum]

end LinearODE

/-! ### The trace test -/

section Hill

/-- The function `q` with the derivative `v` solves `q'' = -c(t) q`. -/
def IsHill (c q v : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt q (v t) t ∧ HasDerivAt v (-c t * q t) t

/-- The equation `q'' = -c(t) q` with a continuous `c` has a solution on the line for each start. -/
theorem exists_isHill {c : ℝ → ℝ} (hc : Continuous c) (a b : ℝ) :
    ∃ q v, IsHill c q v ∧ q 0 = a ∧ v 0 = b := by
  let P : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Q : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  obtain ⟨y, h0, hy⟩ := exists_linear_ode (A := fun t => P - c t • Q)
    (continuous_const.sub (hc.smul continuous_const)) (a, b)
  refine ⟨fun t => (y t).1, fun t => (y t).2, fun t => ⟨?_, ?_⟩, by simp only [h0],
    by simp only [h0]⟩
  · have h := HasFDerivAt.comp_hasDerivAt t (l := Prod.fst) (f := y)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := y t)) (hy t)
    refine h.congr_deriv ?_
    change (y t).2 - c t * 0 = (y t).2
    ring
  · have h := HasFDerivAt.comp_hasDerivAt t (l := Prod.snd) (f := y)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := y t)) (hy t)
    refine h.congr_deriv ?_
    change 0 - c t * (y t).1 = -c t * (y t).1
    ring

/-- The matrix `M` is the monodromy matrix of `q'' = -c(t) q` for the time `τ`: it takes `(q, q')`
at the time `0` to `(q, q')` at the time `τ`. Its columns are the values at `τ` of the solutions
with the starts `(1, 0)` and `(0, 1)`. -/
def IsMonodromy (c : ℝ → ℝ) (τ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ x₁ v₁ x₂ v₂ : ℝ → ℝ, IsHill c x₁ v₁ ∧ IsHill c x₂ v₂ ∧ x₁ 0 = 1 ∧ v₁ 0 = 0 ∧ x₂ 0 = 0 ∧
    v₂ 0 = 1 ∧ M = !![x₁ τ, x₂ τ; v₁ τ, v₂ τ]

theorem exists_isMonodromy {c : ℝ → ℝ} (hc : Continuous c) (τ : ℝ) : ∃ M, IsMonodromy c τ M := by
  obtain ⟨x₁, v₁, h₁, a₁, b₁⟩ := exists_isHill hc 1 0
  obtain ⟨x₂, v₂, h₂, a₂, b₂⟩ := exists_isHill hc 0 1
  exact ⟨_, x₁, v₁, x₂, v₂, h₁, h₂, a₁, b₁, a₂, b₂, rfl⟩

namespace IsHill

variable {c q v r w : ℝ → ℝ}

/-- The Wronskian of two solutions is constant. -/
theorem wronskian (h : IsHill c q v) (h' : IsHill c r w) (t : ℝ) :
    q t * w t - v t * r t = q 0 * w 0 - v 0 * r 0 := by
  have h1 : ∀ t, HasDerivAt (fun t => q t * w t - v t * r t) 0 t := fun t => by
    refine (((h t).1.mul (h' t).2).sub ((h t).2.mul (h' t).1)).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0

theorem combination (h : IsHill c q v) (h' : IsHill c r w) (a b : ℝ) :
    IsHill c (fun t => a * q t + b * r t) (fun t => a * v t + b * w t) := fun t =>
  ⟨((h t).1.const_mul a).add ((h' t).1.const_mul b),
    (((h t).2.const_mul a).add ((h' t).2.const_mul b)).congr_deriv (by ring)⟩

theorem shift {τ : ℝ} (hc : Function.Periodic c τ) (h : IsHill c q v) :
    IsHill c (fun t => q (t + τ)) (fun t => v (t + τ)) := fun t => by
  refine ⟨(h (t + τ)).1.comp_add_const t τ, ?_⟩
  have h1 := (h (t + τ)).2.comp_add_const t τ
  rw [hc t] at h1
  exact h1

theorem continuous (h : IsHill c q v) : Continuous q ∧ Continuous v :=
  ⟨continuous_iff_continuousAt.mpr fun t => (h t).1.continuousAt,
    continuous_iff_continuousAt.mpr fun t => (h t).2.continuousAt⟩

end IsHill

/-- The two solutions with the starts `(1, 0)` and `(0, 1)`. -/
structure HillPair (c x₁ v₁ x₂ v₂ : ℝ → ℝ) : Prop where
  sol₁ : IsHill c x₁ v₁
  sol₂ : IsHill c x₂ v₂
  x₁_zero : x₁ 0 = 1
  v₁_zero : v₁ 0 = 0
  x₂_zero : x₂ 0 = 0
  v₂_zero : v₂ 0 = 1

namespace HillPair

variable {c x₁ v₁ x₂ v₂ : ℝ → ℝ} (P : HillPair c x₁ v₁ x₂ v₂)
include P

theorem det_one (t : ℝ) : x₁ t * v₂ t - v₁ t * x₂ t = 1 := by
  rw [P.sol₁.wronskian P.sol₂, P.x₁_zero, P.v₁_zero, P.x₂_zero, P.v₂_zero]
  ring

/-- Each solution is a combination of the two. -/
theorem eq_combination {q v : ℝ → ℝ} (h : IsHill c q v) (t : ℝ) :
    q t = q 0 * x₁ t + v 0 * x₂ t ∧ v t = q 0 * v₁ t + v 0 * v₂ t := by
  have h1 := h.wronskian P.sol₁ t
  have h2 := h.wronskian P.sol₂ t
  have h3 := P.det_one t
  rw [P.x₁_zero, P.v₁_zero] at h1
  rw [P.x₂_zero, P.v₂_zero] at h2
  constructor
  · linear_combination (-q t) * h3 + x₁ t * h2 - x₂ t * h1
  · linear_combination (-v t) * h3 + v₁ t * h2 - v₂ t * h1

variable {τ : ℝ} (hc : Function.Periodic c τ)
include hc

theorem shift₁ (t : ℝ) : x₁ (t + τ) = x₁ τ * x₁ t + v₁ τ * x₂ t ∧
    v₁ (t + τ) = x₁ τ * v₁ t + v₁ τ * v₂ t := by
  have h1 := P.eq_combination (P.sol₁.shift hc) t
  simp only [zero_add] at h1
  exact h1

theorem shift₂ (t : ℝ) : x₂ (t + τ) = x₂ τ * x₁ t + v₂ τ * x₂ t ∧
    v₂ (t + τ) = x₂ τ * v₁ t + v₂ τ * v₂ t := by
  have h1 := P.eq_combination (P.sol₂.shift hc) t
  simp only [zero_add] at h1
  exact h1

/-- The equation `q(t + 2τ) = (tr M) q(t + τ) - q(t)`, which follows from `det M = 1`. -/
theorem recursion {q v : ℝ → ℝ} (h : IsHill c q v) (t : ℝ) :
    q (t + τ + τ) = (x₁ τ + v₂ τ) * q (t + τ) - q t ∧
      v (t + τ + τ) = (x₁ τ + v₂ τ) * v (t + τ) - v t := by
  have hdet := P.det_one τ
  have a1 := P.shift₁ hc
  have a2 := P.shift₂ hc
  have e := P.eq_combination h
  constructor
  · rw [(e (t + τ + τ)).1, (e (t + τ)).1, (e t).1, (a1 (t + τ)).1, (a2 (t + τ)).1, (a1 t).1,
      (a2 t).1]
    linear_combination (-(q 0 * x₁ t + v 0 * x₂ t)) * hdet
  · rw [(e (t + τ + τ)).2, (e (t + τ)).2, (e t).2, (a1 (t + τ)).2, (a2 (t + τ)).2, (a1 t).2,
      (a2 t).2]
    linear_combination (-(q 0 * v₁ t + v 0 * v₂ t)) * hdet

end HillPair

/-- A continuous function with `q(t + 2τ) = T q(t + τ) - q(t)` and `|T| < 2` is bounded, since
`q(t + τ)² - T q(t) q(t + τ) + q(t)²` has the period `τ`. -/
theorem isBounded_of_recursion {q : ℝ → ℝ} (hq : Continuous q) {τ T : ℝ} (hτ : τ ≠ 0) (hT : |T| < 2)
    (h : ∀ t, q (t + τ + τ) = T * q (t + τ) - q t) : Bornology.IsBounded (range q) := by
  let J : ℝ → ℝ := fun t => q (t + τ) ^ 2 - T * q t * q (t + τ) + q t ^ 2
  have hper : Function.Periodic J τ := fun t => by
    simp only [J, h t]
    ring
  have hcont : Continuous J := by
    have h1 : Continuous fun t => q (t + τ) := hq.comp (continuous_add_const τ)
    fun_prop
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hper.isBounded_of_continuous hτ hcont)
  have hT2 : 0 < 1 - T ^ 2 / 4 := by
    have h1 := sq_lt_sq' (by linarith [abs_nonneg T]) hT
    rw [sq_abs] at h1
    linarith
  refine isBounded_iff_forall_norm_le.mpr ⟨C / (1 - T ^ 2 / 4) + 1, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 : J t ≤ C := (le_abs_self _).trans (hC _ ⟨t, rfl⟩)
  have h2 : (1 - T ^ 2 / 4) * q t ^ 2 ≤ J t := by
    have h3 : 0 ≤ (q (t + τ) - T / 2 * q t) ^ 2 := sq_nonneg _
    simp only [J]
    nlinarith
  have h4 : q t ^ 2 ≤ C / (1 - T ^ 2 / 4) := by
    rw [le_div_iff₀ hT2]
    linarith
  rw [Real.norm_eq_abs]
  have h5 : 0 ≤ (|q t| - 1 / 2) ^ 2 := sq_nonneg _
  have h6 : |q t| ^ 2 = q t ^ 2 := sq_abs _
  nlinarith

/-- For `|T| > 2` the equation `ρ² - T ρ + 1 = 0` has a root with `|ρ| > 1`. -/
theorem exists_large_root {T : ℝ} (hT : 2 < |T|) : ∃ ρ : ℝ, 1 < |ρ| ∧ ρ ^ 2 - T * ρ + 1 = 0 := by
  have key : ∀ T : ℝ, 2 < T → ∃ ρ : ℝ, 1 < ρ ∧ ρ ^ 2 - T * ρ + 1 = 0 := fun T hT => by
    have h1 : 0 ≤ T ^ 2 - 4 := by nlinarith
    refine ⟨(T + √(T ^ 2 - 4)) / 2, by linarith [Real.sqrt_nonneg (T ^ 2 - 4)], ?_⟩
    linear_combination (1 / 4) * Real.sq_sqrt h1
  rcases lt_abs.mp hT with h | h
  · obtain ⟨ρ, h1, h2⟩ := key T h
    exact ⟨ρ, h1.trans_le (le_abs_self ρ), h2⟩
  · obtain ⟨ρ, h1, h2⟩ := key (-T) h
    refine ⟨-ρ, ?_, by linear_combination h2⟩
    rw [abs_neg]
    exact h1.trans_le (le_abs_self ρ)

/-- **Proposition (the trace test), first statement and parts 1 and 2.** Let `c` be continuous with
the period `τ`, and let `M` be the monodromy matrix of `q'' = -c(t) q`. Then `det M = 1`. If
`|tr M| < 2`, every solution is bounded for all real `t`, together with its derivative. If
`|tr M| > 2`, there is a solution `q ≠ 0` with `q(t + τ) = ρ q(t)` and `|ρ| > 1`, so it is
unbounded. The matrix `M` exists by `exists_isMonodromy`. -/
@[book "prop:sosc-trace"]
theorem trace_test {c : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) (hc : Function.Periodic c τ)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsMonodromy c τ M) :
    M.det = 1 ∧
    (|M.trace| < 2 → ∀ q v, IsHill c q v →
      Bornology.IsBounded (range q) ∧ Bornology.IsBounded (range v)) ∧
    (2 < |M.trace| → ∃ (q v : ℝ → ℝ) (ρ : ℝ), IsHill c q v ∧ q ≠ 0 ∧ 1 < |ρ| ∧
      (∀ t, q (t + τ) = ρ * q t) ∧ ¬Bornology.IsBounded (range q)) := by
  obtain ⟨x₁, v₁, x₂, v₂, h₁, h₂, a₁, b₁, a₂, b₂, rfl⟩ := hM
  have P : HillPair c x₁ v₁ x₂ v₂ := ⟨h₁, h₂, a₁, b₁, a₂, b₂⟩
  have hdet := P.det_one τ
  rw [Matrix.det_fin_two_of, Matrix.trace_fin_two_of]
  refine ⟨by linear_combination hdet, fun hT q v h => ?_, fun hT => ?_⟩
  · exact ⟨isBounded_of_recursion h.continuous.1 hτ.ne' hT fun t => (P.recursion hc h t).1,
      isBounded_of_recursion h.continuous.2 hτ.ne' hT fun t => (P.recursion hc h t).2⟩
  obtain ⟨ρ, hρ, hroot⟩ := exists_large_root hT
  have hρ2 : ρ ^ 2 ≠ 1 := fun h => by
    rw [← sq_abs] at h
    nlinarith [abs_nonneg ρ]
  obtain ⟨a, b, hab, e1, e2⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ x₁ τ * a + x₂ τ * b = ρ * a ∧
      v₁ τ * a + v₂ τ * b = ρ * b := by
    by_cases h : x₂ τ = 0 ∧ ρ = x₁ τ
    · refine ⟨ρ - v₂ τ, v₁ τ, ?_, by rw [h.1, ← h.2]; ring, by ring⟩
      by_contra h3
      push Not at h3
      refine hρ2 ?_
      have h4 : ρ = v₂ τ := by linarith [h3.1]
      rw [h.1, ← h.2, ← h4] at hdet
      linear_combination hdet
    · refine ⟨x₂ τ, ρ - x₁ τ, ?_, by ring, by linear_combination (-1) * hroot - hdet⟩
      by_contra h3
      push Not at h3
      exact h ⟨h3.1, by linarith [h3.2]⟩
  have hsol := P.sol₁.combination P.sol₂ a b
  have hshift : ∀ t, a * x₁ (t + τ) + b * x₂ (t + τ) = ρ * (a * x₁ t + b * x₂ t) := fun t => by
    rw [(P.shift₁ hc t).1, (P.shift₂ hc t).1]
    linear_combination x₁ t * e1 + x₂ t * e2
  have hne : (fun t => a * x₁ t + b * x₂ t) ≠ 0 := by
    intro h
    have h3 : ∀ t, a * x₁ t + b * x₂ t = 0 := fun t => congrFun h t
    have h4 := h3 0
    have h5 := (hsol 0).1.deriv
    rw [h] at h5
    have h6 : deriv (0 : ℝ → ℝ) 0 = 0 := deriv_const 0 (0 : ℝ)
    have h8 : (0 : ℝ) = a * v₁ 0 + b * v₂ 0 := h6.symm.trans h5
    rw [P.v₁_zero, P.v₂_zero] at h8
    rw [P.x₁_zero, P.x₂_zero] at h4
    rcases hab with h7 | h7
    · exact h7 (by linarith)
    · exact h7 (by linarith)
  refine ⟨_, _, ρ, hsol, hne, hρ, hshift, fun hb => ?_⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
  have ht0 : 0 < |a * x₁ t + b * x₂ t| := abs_pos.mpr ht
  have hpow : ∀ n : ℕ, a * x₁ (t + n * τ) + b * x₂ (t + n * τ)
      = ρ ^ n * (a * x₁ t + b * x₂ t) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h3 : t + ((n + 1 : ℕ) : ℝ) * τ = t + n * τ + τ := by
        push_cast
        ring
      rw [h3, hshift, ih]
      ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / |a * x₁ t + b * x₂ t|) hρ
  have h3 := hC _ ⟨t + n * τ, rfl⟩
  simp only [hpow n] at h3
  rw [Real.norm_eq_abs, abs_mul, abs_pow] at h3
  rw [div_lt_iff₀ ht0] at hn
  exact absurd (hn.trans_le h3) (lt_irrefl _)

/-- If `y` almost solves `y'' = -c(t) y`, with an error of at most `δ`, and has the start of a
solution, then the distance to the solution at the time `τ` is at most `δ e^{Kτ}`, where `K ≥ 1` is
a bound of `c`. -/
theorem IsHill.approx {c x v : ℝ → ℝ} (h : IsHill c x v) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : ∀ t, |c t| ≤ K) {y w w' : ℝ → ℝ} (hy : ∀ t, HasDerivAt y (w t) t)
    (hw : ∀ t, HasDerivAt w (w' t) t) {τ δ : ℝ} (hτ : 0 ≤ τ) (hδ : 0 ≤ δ)
    (hδw : ∀ t ∈ Icc 0 τ, |w' t + c t * y t| ≤ δ) (h0 : x 0 = y 0) (h0' : v 0 = w 0) :
    |x τ - y τ| ≤ δ * Real.exp (K * τ) ∧ |v τ - w τ| ≤ δ * Real.exp (K * τ) := by
  have hK0 : 0 < K := one_pos.trans_le hK1
  have hlip : ∀ t, LipschitzWith K.toNNReal fun z : ℝ × ℝ => (z.2, -c t * z.1) := fun t => by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.coe_toNNReal K hK0.le, Prod.dist_eq, Prod.dist_eq]
    refine max_le ?_ ?_
    · exact (le_max_right (dist a.1 b.1) (dist a.2 b.2)).trans
        (le_mul_of_one_le_left (le_max_of_le_left dist_nonneg) hK1)
    · have h1 : dist (-c t * a.1) (-c t * b.1) = |c t| * dist a.1 b.1 := by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_neg]
      rw [h1]
      exact mul_le_mul (hK t) (le_max_left _ _) dist_nonneg hK0.le
  have hf : ∀ t, HasDerivAt (fun t => (x t, v t)) (v t, -c t * x t) t := fun t =>
    (h t).1.prodMk (h t).2
  have hg : ∀ t, HasDerivAt (fun t => (y t, w t)) (w t, w' t) t := fun t => (hy t).prodMk (hw t)
  have h1 := dist_le_of_approx_trajectories_ODE (a := 0) (b := τ) (εf := 0) (εg := δ) (δ := 0)
    (v := fun t z => (z.2, -c t * z.1)) hlip
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivWithinAt)
    (fun t _ => (dist_self _).le)
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => (hg t).hasDerivWithinAt)
    (fun t ht => by
      rw [Prod.dist_eq]
      refine max_le ((dist_self _).trans_le hδ) ?_
      rw [Real.dist_eq]
      have h2 := hδw t ⟨ht.1, ht.2.le⟩
      have h3 : w' t - -c t * y t = w' t + c t * y t := by ring
      rw [h3]
      exact h2)
    (by rw [h0, h0', dist_self]) τ ⟨hτ, le_rfl⟩
  have h2 : gronwallBound 0 K.toNNReal (0 + δ) (τ - 0) ≤ δ * Real.exp (K * τ) := by
    rw [Real.coe_toNNReal K hK0.le, gronwallBound_of_K_ne_0 hK0.ne', zero_add, sub_zero]
    simp only [zero_mul, zero_add]
    have h3 : δ / K ≤ δ := div_le_self hδ hK1
    have h4 : 0 ≤ Real.exp (K * τ) - 1 := by
      have := Real.one_le_exp (mul_nonneg hK0.le hτ)
      linarith
    calc δ / K * (Real.exp (K * τ) - 1) ≤ δ * (Real.exp (K * τ) - 1) :=
          mul_le_mul_of_nonneg_right h3 h4
      _ ≤ δ * Real.exp (K * τ) := mul_le_mul_of_nonneg_left (by linarith) hδ
  have h3 := h1.trans h2
  rw [Prod.dist_eq] at h3
  exact ⟨(le_max_left _ _).trans h3, (le_max_right _ _).trans h3⟩

/-- **Proposition (the trace test), part 3.** Let `c(t) = ν² (1 + ε p(t))` with `ν > 0` and a
continuous function `p` of period `τ`. If `ν` is not a multiple of `π/τ`, then `|tr M| < 2` for all
small `ε`. -/
@[book "prop:sosc-trace"]
theorem trace_test_perturbed {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ) {p : ℝ → ℝ} (hp : Continuous p)
    (hper : Function.Periodic p τ) (hne : ∀ j : ℤ, ν ≠ j * (Real.pi / τ)) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ M, IsMonodromy (fun t => ν ^ 2 * (1 + ε * p t)) τ M → |M.trace| < 2 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hper.isBounded_of_continuous hτ.ne' hp)
  have hCp : ∀ t, |p t| ≤ C := fun t => hC _ ⟨t, rfl⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hCp 0)
  let K : ℝ := 1 + ν ^ 2 * (1 + C) + ν ^ 2
  have hcos : |2 * Real.cos (ν * τ)| < 2 := by
    have h1 : Real.sin (ν * τ) ≠ 0 := fun h => by
      obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp h
      refine hne j ?_
      field_simp
      linarith
    have h2 : 0 < Real.sin (ν * τ) ^ 2 := by positivity
    have h3 := Real.sin_sq_add_cos_sq (ν * τ)
    refine abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  let D : ℝ := (1 + ν) * (ν * C) * Real.exp (K * τ)
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < 1 ∧ 2 * (|ε| * D) < 2 - |2 * Real.cos (ν * τ)| := by
    have h1 : Continuous fun ε : ℝ => |ε| := continuous_abs
    have h2 : Continuous fun ε : ℝ => 2 * (|ε| * D) := by fun_prop
    refine (h1.continuousAt.eventually_lt continuousAt_const (by simp)).and
      (h2.continuousAt.eventually_lt continuousAt_const ?_)
    rw [abs_zero, zero_mul, mul_zero]
    linarith
  filter_upwards [hsmall] with ε hε M hM
  obtain ⟨x₁, v₁, x₂, v₂, h₁, h₂, a₁, b₁, a₂, b₂, rfl⟩ := hM
  rw [Matrix.trace_fin_two_of]
  have hν2 : 0 < ν ^ 2 := by positivity
  have hεp : ∀ t, |ε * p t| ≤ |ε| * C := fun t => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hCp t) (abs_nonneg ε)
  have hK1 : 1 ≤ K := by
    simp only [K]
    nlinarith [mul_nonneg hν2.le (by linarith : 0 ≤ 1 + C)]
  have hbound : ∀ t, |ν ^ 2 * (1 + ε * p t)| ≤ K := fun t => by
    rw [abs_mul, abs_of_pos hν2]
    have h1 : |1 + ε * p t| ≤ 1 + C := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]
      have := mul_le_mul_of_nonneg_right hε.1.le hC0
      linarith [hεp t]
    have h2 := mul_le_mul_of_nonneg_left h1 hν2.le
    simp only [K]
    linarith
  have h0 : ∀ t : ℝ, HasDerivAt (fun t => ν * t) ν t := fun t =>
    ((hasDerivAt_id t).const_mul ν).congr_deriv (mul_one ν)
  have hδ : 0 ≤ |ε| * ((1 + ν) * (ν * C)) := by positivity
  have e1 := h₁.approx hK1 hbound (y := fun t => Real.cos (ν * t))
    (w := fun t => -Real.sin (ν * t) * ν) (w' := fun t => -(Real.cos (ν * t) * ν) * ν)
    (fun t => (h0 t).cos) (fun t => ((h0 t).sin.neg).mul_const ν) hτ.le hδ (fun t _ => by
      have h3 : -(Real.cos (ν * t) * ν) * ν + ν ^ 2 * (1 + ε * p t) * Real.cos (ν * t)
          = ν ^ 2 * (ε * p t) * Real.cos (ν * t) := by ring
      rw [h3, abs_mul, abs_mul, abs_of_pos hν2]
      have h4 := Real.abs_cos_le_one (ν * t)
      calc ν ^ 2 * |ε * p t| * |Real.cos (ν * t)| ≤ ν ^ 2 * (|ε| * C) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hεp t) hν2.le) h4 (abs_nonneg _) (by positivity)
        _ ≤ |ε| * ((1 + ν) * (ν * C)) := by
            have h5 : 0 ≤ |ε| * (ν * C) := by positivity
            linarith) (by simp [a₁]) (by simp [b₁])
  have e2 := h₂.approx hK1 hbound (y := fun t => Real.sin (ν * t) / ν)
    (w := fun t => Real.cos (ν * t)) (w' := fun t => -Real.sin (ν * t) * ν)
    (fun t => (((h0 t).sin).div_const ν).congr_deriv (mul_div_cancel_right₀ _ hν.ne'))
    (fun t => (h0 t).cos) hτ.le hδ (fun t _ => by
      have h3 : -Real.sin (ν * t) * ν + ν ^ 2 * (1 + ε * p t) * (Real.sin (ν * t) / ν)
          = ν * (ε * p t) * Real.sin (ν * t) := by
        field_simp
        ring
      rw [h3, abs_mul, abs_mul, abs_of_pos hν]
      have h4 := Real.abs_sin_le_one (ν * t)
      calc ν * |ε * p t| * |Real.sin (ν * t)| ≤ ν * (|ε| * C) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hεp t) hν.le) h4 (abs_nonneg _) (by positivity)
        _ ≤ |ε| * ((1 + ν) * (ν * C)) := by
            have h5 : 0 ≤ |ε| * (ν * (ν * C)) := by positivity
            linarith) (by simp [a₂]) (by simp [b₂])
  have h3 : x₁ τ + v₂ τ = (x₁ τ - Real.cos (ν * τ)) + (v₂ τ - Real.cos (ν * τ))
      + 2 * Real.cos (ν * τ) := by ring
  have h4 : |ε| * ((1 + ν) * (ν * C)) * Real.exp (K * τ) = |ε| * D := by
    simp only [D]
    ring
  have h5 := e1.1
  have h6 := e2.2
  rw [h4] at h5 h6
  rw [h3]
  refine (abs_add_le _ _).trans_lt ?_
  have h7 := abs_add_le (x₁ τ - Real.cos (ν * τ)) (v₂ τ - Real.cos (ν * τ))
  linarith [hε.2]

/-- **Definition (parametric resonance).** An oscillator `q'' = -ν² (1 + ε p(t)) q` with `ν > 0` and
a periodic function `p` is in parametric resonance if it has an unbounded solution. -/
@[book "def:sosc-parametric-resonance"]
def IsParametricResonance (ν ε : ℝ) (p : ℝ → ℝ) : Prop :=
  0 < ν ∧ (∃ τ > 0, Function.Periodic p τ) ∧
    ∃ q v, IsHill (fun t => ν ^ 2 * (1 + ε * p t)) q v ∧ ¬Bornology.IsBounded (range q)

end Hill

/-! ### The inverted pendulum -/

section Kapitza

/-- One column of the expansion of the monodromy matrix in powers of `α`. The functions `y₀`, `b₁`
and `b₂` solve `y₀'' = 0`, `b₁'' = -cos(s) y₀` and `b₂'' = κ y₀ - cos(s) b₁`. -/
theorem kapitza_column (κ : ℝ) {y₀ y₀' b₁ b₁' b₂ b₂' : ℝ → ℝ} (h₀ : ∀ s, HasDerivAt y₀ (y₀' s) s)
    (h₀' : ∀ s, HasDerivAt y₀' 0 s) (h₁ : ∀ s, HasDerivAt b₁ (b₁' s) s)
    (h₁' : ∀ s, HasDerivAt b₁' (-Real.cos s * y₀ s) s) (h₂ : ∀ s, HasDerivAt b₂ (b₂' s) s)
    (h₂' : ∀ s, HasDerivAt b₂' (κ * y₀ s - Real.cos s * b₁ s) s) (z₁ : b₁ 0 = 0)
    (z₁' : b₁' 0 = 0) (z₂ : b₂ 0 = 0) (z₂' : b₂' 0 = 0) :
    ∃ C, ∀ α, 0 < α → α ≤ 1 → ∀ x v : ℝ → ℝ,
      IsHill (fun s => α * Real.cos s - κ * α ^ 2) x v → x 0 = y₀ 0 → v 0 = y₀' 0 →
      |x (2 * Real.pi) - (y₀ (2 * Real.pi) + α * b₁ (2 * Real.pi) + α ^ 2 * b₂ (2 * Real.pi))|
          ≤ C * α ^ 3 ∧
        |v (2 * Real.pi) - (y₀' (2 * Real.pi) + α * b₁' (2 * Real.pi)
          + α ^ 2 * b₂' (2 * Real.pi))| ≤ C * α ^ 3 := by
  have c1 : Continuous b₁ := continuous_iff_continuousAt.mpr fun s => (h₁ s).continuousAt
  have c2 : Continuous b₂ := continuous_iff_continuousAt.mpr fun s => (h₂ s).continuousAt
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := 0) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    c1.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := 0) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    c2.continuousOn
  have hp : 0 ≤ 2 * Real.pi := by positivity
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 ⟨le_rfl, hp⟩)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0 ⟨le_rfl, hp⟩)
  refine ⟨(C₂ + |κ| * C₁ + |κ| * C₂) * Real.exp ((1 + |κ|) * (2 * Real.pi)),
    fun α hα hα1 x v h hx hv => ?_⟩
  have hK1 : 1 ≤ 1 + |κ| := by linarith [abs_nonneg κ]
  have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hα.le hα1
  have hbound : ∀ s, |α * Real.cos s - κ * α ^ 2| ≤ 1 + |κ| := fun s => by
    have h1 : |α * Real.cos s - κ * α ^ 2| ≤ |α * Real.cos s| + |κ * α ^ 2| :=
      norm_sub_le (α * Real.cos s) (κ * α ^ 2)
    refine h1.trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_nonneg (sq_nonneg α)]
    exact add_le_add ((mul_le_of_le_one_right hα.le (Real.abs_cos_le_one s)).trans hα1)
      (mul_le_of_le_one_right (abs_nonneg κ) hα2)
  have h3 := h.approx hK1 hbound (y := fun s => y₀ s + α * b₁ s + α ^ 2 * b₂ s)
    (w := fun s => y₀' s + α * b₁' s + α ^ 2 * b₂' s)
    (w' := fun s => 0 + α * (-Real.cos s * y₀ s) + α ^ 2 * (κ * y₀ s - Real.cos s * b₁ s))
    (fun s => ((h₀ s).add ((h₁ s).const_mul α)).add ((h₂ s).const_mul (α ^ 2)))
    (fun s => ((h₀' s).add ((h₁' s).const_mul α)).add ((h₂' s).const_mul (α ^ 2)))
    hp (δ := (C₂ + |κ| * C₁ + |κ| * C₂) * α ^ 3) (by positivity) (fun s hs => ?_)
    (by simp only [z₁, z₂]; rw [hx]; ring) (by simp only [z₁', z₂']; rw [hv]; ring)
  · have h4 : (C₂ + |κ| * C₁ + |κ| * C₂) * α ^ 3 * Real.exp ((1 + |κ|) * (2 * Real.pi))
        = (C₂ + |κ| * C₁ + |κ| * C₂) * Real.exp ((1 + |κ|) * (2 * Real.pi)) * α ^ 3 := by ring
    rw [h4] at h3
    exact h3
  · have h4 : 0 + α * (-Real.cos s * y₀ s) + α ^ 2 * (κ * y₀ s - Real.cos s * b₁ s)
        + (α * Real.cos s - κ * α ^ 2) * (y₀ s + α * b₁ s + α ^ 2 * b₂ s)
        = α ^ 3 * (Real.cos s * b₂ s - κ * b₁ s - κ * (α * b₂ s)) := by ring
    have d1 : |b₁ s| ≤ C₁ := hC₁ s hs
    have d2 : |b₂ s| ≤ C₂ := hC₂ s hs
    have d3 : |Real.cos s * b₂ s| ≤ C₂ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one s)).trans d2
    have d4 : |κ * b₁ s| ≤ |κ| * C₁ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left d1 (abs_nonneg κ)
    have d5 : |κ * (α * b₂ s)| ≤ |κ| * C₂ := by
      rw [abs_mul, abs_mul, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg _) hα1).trans d2) (abs_nonneg κ)
    rw [h4, abs_mul, abs_of_pos (pow_pos hα 3), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_pos hα 3).le
    have d6 : ∀ x y z : ℝ, |x - y - z| ≤ |x| + |y| + |z| := fun x y z => by
      have h5 : |x - y - z| ≤ |x - y| + |z| := norm_sub_le (x - y) z
      have h6 : |x - y| ≤ |x| + |y| := norm_sub_le x y
      linarith
    exact (d6 _ _ _).trans (add_le_add (add_le_add d3 d4) d5)

/-- The trace of the monodromy matrix of `X'' = -(α cos s - κ α²) X` for the time `2π`, up to
`O(α³)`. -/
theorem kapitza_trace (κ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ α, 0 < α → α ≤ 1 → ∀ x₁ v₁ x₂ v₂ : ℝ → ℝ,
    HillPair (fun s => α * Real.cos s - κ * α ^ 2) x₁ v₁ x₂ v₂ →
    |x₁ (2 * Real.pi) + v₂ (2 * Real.pi) - (2 - 4 * Real.pi ^ 2 * (1 / 2 - κ) * α ^ 2)|
      ≤ C * α ^ 3 := by
  have hc := Real.hasDerivAt_cos
  have hs := Real.hasDerivAt_sin
  have hi : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id
  obtain ⟨C₁, h₁⟩ := kapitza_column κ (y₀ := fun _ => 1) (y₀' := fun _ => 0)
    (b₁ := fun s => Real.cos s - 1) (b₁' := fun s => -Real.sin s)
    (b₂ := fun s => (κ - 1 / 2) * s ^ 2 / 2 + Real.cos s ^ 2 / 4 - Real.cos s + 3 / 4)
    (b₂' := fun s => (κ - 1 / 2) * s - Real.cos s * Real.sin s / 2 + Real.sin s)
    (fun s => hasDerivAt_const s 1) (fun s => hasDerivAt_const s 0)
    (fun s => (hc s).sub_const 1) (fun s => (hs s).neg.congr_deriv (mul_one _).symm)
    (fun s => by
      refine (((((((hi s).pow 2).const_mul (κ - 1 / 2)).div_const 2).add
        (((hc s).pow 2).div_const 4)).sub (hc s)).add_const (3 / 4)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring)
    (fun s => by
      refine (((((hi s).const_mul (κ - 1 / 2)).sub (((hc s).mul (hs s)).div_const 2))).add
        (hs s)).congr_deriv ?_
      linear_combination (1 / 2) * Real.sin_sq_add_cos_sq s)
    (by simp) (by simp) (by norm_num) (by simp)
  obtain ⟨C₂, h₂⟩ := kapitza_column κ (y₀ := fun s => s) (y₀' := fun _ => 1)
    (b₁ := fun s => s * Real.cos s - 2 * Real.sin s + s)
    (b₁' := fun s => 1 - Real.cos s - s * Real.sin s)
    (b₂ := fun s => (κ - 1 / 2) * s ^ 3 / 6 + s * Real.cos s ^ 2 / 4
      - 3 / 4 * (Real.sin s * Real.cos s) + s * Real.cos s - 2 * Real.sin s + 3 / 2 * s)
    (b₂' := fun s => (κ - 1 / 2) * s ^ 2 / 2 - s * (Real.sin s * Real.cos s) / 2
      - 5 / 4 * Real.cos s ^ 2 - s * Real.sin s - Real.cos s + 9 / 4)
    hi (fun s => hasDerivAt_const s 1)
    (fun s => by
      refine ((((hi s).mul (hc s)).sub ((hs s).const_mul 2)).add (hi s)).congr_deriv ?_
      ring)
    (fun s => by
      refine (((hc s).const_sub 1).sub ((hi s).mul (hs s))).congr_deriv ?_
      ring)
    (fun s => by
      refine ((((((((hi s).pow 3).const_mul (κ - 1 / 2)).div_const 6).add
        (((hi s).mul ((hc s).pow 2)).div_const 4)).sub
        (((hs s).mul (hc s)).const_mul (3 / 4))).add ((hi s).mul (hc s))).sub
        ((hs s).const_mul 2) |>.add ((hi s).const_mul (3 / 2))).congr_deriv ?_
      simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      linear_combination (3 / 4) * Real.sin_sq_add_cos_sq s)
    (fun s => by
      refine ((((((((hi s).pow 2).const_mul (κ - 1 / 2)).div_const 2).sub
        (((hi s).mul ((hs s).mul (hc s))).div_const 2)).sub
        (((hc s).pow 2).const_mul (5 / 4))).sub ((hi s).mul (hs s))).sub
        (hc s) |>.add_const (9 / 4)).congr_deriv ?_
      simp only [Pi.mul_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      linear_combination (s / 2) * Real.sin_sq_add_cos_sq s)
    (by simp) (by simp) (by simp) (by norm_num)
  refine ⟨|C₁| + |C₂|, by positivity, fun α hα hα1 x₁ v₁ x₂ v₂ P => ?_⟩
  have e1 := (h₁ α hα hα1 x₁ v₁ P.sol₁ P.x₁_zero P.v₁_zero).1
  have e2 := (h₂ α hα hα1 x₂ v₂ P.sol₂ P.x₂_zero P.v₂_zero).2
  simp only [Real.cos_two_pi, Real.sin_two_pi] at e1 e2
  have h3 : x₁ (2 * Real.pi) + v₂ (2 * Real.pi) - (2 - 4 * Real.pi ^ 2 * (1 / 2 - κ) * α ^ 2)
      = (x₁ (2 * Real.pi) - (1 + α * (1 - 1) + α ^ 2 * ((κ - 1 / 2) * (2 * Real.pi) ^ 2 / 2
          + 1 ^ 2 / 4 - 1 + 3 / 4)))
        + (v₂ (2 * Real.pi) - (1 + α * (1 - 1 - 2 * Real.pi * 0)
          + α ^ 2 * ((κ - 1 / 2) * (2 * Real.pi) ^ 2 / 2 - 2 * Real.pi * (0 * 1) / 2
            - 5 / 4 * 1 ^ 2 - 2 * Real.pi * 0 - 1 + 9 / 4))) := by ring
  rw [h3, add_mul]
  refine (abs_add_le _ _).trans (add_le_add (e1.trans ?_) (e2.trans ?_))
  · exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  · exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

/-- The coefficient `c(t) = (d Ω² cos(Ω t) - g)/ℓ` of the equation `φ'' = -c(t) φ` of an upright
pendulum of length `ℓ` whose pivot moves with the height `d cos(Ω t)`. -/
noncomputable def invertedCoeff (g ℓ d Ω : ℝ) (t : ℝ) : ℝ := (d * Ω ^ 2 * Real.cos (Ω * t) - g) / ℓ

/-- In the time `s = Ω t` the equation of the upright pendulum is
`X'' = -(α cos s - κ α²) X`. -/
theorem isHill_rescale {g ℓ d Ω : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) (hΩ : 0 < Ω) {x v : ℝ → ℝ}
    (h : IsHill (invertedCoeff g ℓ d Ω) x v) (k : ℝ) :
    IsHill (fun s => d / ℓ * Real.cos s - g * ℓ / (d ^ 2 * Ω ^ 2) * (d / ℓ) ^ 2)
      (fun s => k * x (s / Ω)) (fun s => k * v (s / Ω) / Ω) := by
  intro s
  have h0 : HasDerivAt (fun s : ℝ => s / Ω) (1 / Ω) s := (hasDerivAt_id s).div_const Ω
  constructor
  · refine (((h (s / Ω)).1.comp s h0).const_mul k).congr_deriv ?_
    ring
  · refine ((((h (s / Ω)).2.comp s h0).const_mul k).div_const Ω).congr_deriv ?_
    have h1 : Ω * (s / Ω) = s := by field_simp
    rw [invertedCoeff, h1]
    field_simp

/-- **Proposition (the inverted pendulum).** Let `α = d/ℓ` and `κ = g ℓ/(d² Ω²)`, and let `M` be the
monodromy matrix of `φ'' = ((g - d Ω² cos(Ω t))/ℓ) φ` for `τ = 2π/Ω`. For fixed `κ > 0`, `tr M = 2 -
4π² (1/2 - κ) α² + O(α³)`. So if `κ < 1/2` and `α` is small enough for this `κ`, then all solutions
are bounded. If `κ > 1/2` and `α` is small enough, there is an unbounded solution. In Lean `κ` can
be any real number. -/
@[book "prop:sosc-kapitza"]
theorem kapitza (κ : ℝ) : ∃ C α₀ : ℝ, 0 < α₀ ∧ ∀ g ℓ d Ω : ℝ, 0 < ℓ → 0 < d → 0 < Ω →
    g * ℓ / (d ^ 2 * Ω ^ 2) = κ → d / ℓ < α₀ →
    (∀ M, IsMonodromy (invertedCoeff g ℓ d Ω) (2 * Real.pi / Ω) M →
      |M.trace - (2 - 4 * Real.pi ^ 2 * (1 / 2 - κ) * (d / ℓ) ^ 2)| ≤ C * (d / ℓ) ^ 3) ∧
    (κ < 1 / 2 → ∀ q v, IsHill (invertedCoeff g ℓ d Ω) q v →
      Bornology.IsBounded (range q) ∧ Bornology.IsBounded (range v)) ∧
    (1 / 2 < κ → ∃ q v, IsHill (invertedCoeff g ℓ d Ω) q v ∧
      ¬Bornology.IsBounded (range q)) := by
  obtain ⟨C, hC, hT⟩ := kapitza_trace κ
  have hp := Real.pi_pos
  let m : ℝ := 4 * Real.pi ^ 2 * |1 / 2 - κ|
  have hm : 0 ≤ m := by positivity
  obtain ⟨α₀, hα₀, b1, b2, b3⟩ : ∃ α₀ > 0, α₀ ≤ 1 ∧ (κ ≠ 1 / 2 → C * α₀ ≤ m) ∧
      (m + C) * α₀ ≤ 1 := by
    by_cases hκ : κ = 1 / 2
    · refine ⟨1 / (m + C + 1), by positivity, ?_, fun h => absurd hκ h, ?_⟩
      · rw [div_le_one (by positivity)]
        linarith
      · rw [mul_one_div, div_le_one (by positivity)]
        linarith
    · have hm0 : 0 < m := by
        have h1 : 0 < |1 / 2 - κ| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hκ))
        positivity
      refine ⟨min (1 / (m + C + 1)) (m / (C + 1)), by positivity, ?_, fun _ => ?_, ?_⟩
      · refine (min_le_left _ _).trans ?_
        rw [div_le_one (by positivity)]
        linarith
      · have h1 := min_le_right (1 / (m + C + 1)) (m / (C + 1))
        rw [le_div_iff₀ (by positivity)] at h1
        have h2 : 0 < min (1 / (m + C + 1)) (m / (C + 1)) := by positivity
        linarith
      · have h1 := min_le_left (1 / (m + C + 1)) (m / (C + 1))
        rw [le_div_iff₀ (by positivity)] at h1
        have h2 : 0 < min (1 / (m + C + 1)) (m / (C + 1)) := by positivity
        linarith
  refine ⟨C, α₀, hα₀, fun g ℓ d Ω hℓ hd hΩ hk hα => ?_⟩
  have hτ : 0 < 2 * Real.pi / Ω := by positivity
  have ha : 0 < d / ℓ := by positivity
  have htr : ∀ M, IsMonodromy (invertedCoeff g ℓ d Ω) (2 * Real.pi / Ω) M →
      |M.trace - (2 - 4 * Real.pi ^ 2 * (1 / 2 - κ) * (d / ℓ) ^ 2)| ≤ C * (d / ℓ) ^ 3 := by
    rintro _ ⟨x₁, v₁, x₂, v₂, h₁, h₂, a₁, e₁, a₂, e₂, rfl⟩
    have r1 := isHill_rescale hℓ hd hΩ h₁ 1
    have r2 := isHill_rescale hℓ hd hΩ h₂ Ω
    rw [hk] at r1 r2
    have h3 := hT (d / ℓ) ha (hα.le.trans b1) _ _ _ _ ⟨r1, r2, by simp [a₁], by simp [e₁],
      by simp [a₂], by simp [e₂, hΩ.ne']⟩
    rw [Matrix.trace_fin_two_of]
    have h4 : Ω * v₂ (2 * Real.pi / Ω) / Ω = v₂ (2 * Real.pi / Ω) := by field_simp
    simp only [one_mul, h4] at h3
    exact h3
  have hcont : Continuous (invertedCoeff g ℓ d Ω) := by
    unfold invertedCoeff
    fun_prop
  have hper : Function.Periodic (invertedCoeff g ℓ d Ω) (2 * Real.pi / Ω) := fun t => by
    have h1 : Ω * (t + 2 * Real.pi / Ω) = Ω * t + 2 * Real.pi := by field_simp
    rw [invertedCoeff, invertedCoeff, h1, Real.cos_add_two_pi]
  obtain ⟨M, hM⟩ := exists_isMonodromy hcont (2 * Real.pi / Ω)
  have ht := trace_test hτ hper hM
  have hb := abs_le.mp (htr M hM)
  generalize hαe : d / ℓ = α at ha hα hb
  have hα3 : α ^ 3 = α ^ 2 * α := by ring
  have hsq : 0 < α ^ 2 := by positivity
  have hCα : C * α ^ 3 ≤ C * α₀ * α ^ 2 := by
    rw [hα3]
    have h1 : 0 ≤ C * α ^ 2 := by positivity
    nlinarith
  refine ⟨by rw [← hαe]; exact htr, fun hκ => ht.2.1 ?_, fun hκ => ?_⟩
  · have hme : m = 4 * Real.pi ^ 2 * (1 / 2 - κ) := by
      simp only [m]
      rw [abs_of_pos (by linarith)]
    rw [← hme] at hb
    have h1 : C * α ^ 3 < m * α ^ 2 := by
      have h2 := b2 hκ.ne
      have h3 : 0 < m := by
        rw [hme]
        have : 0 < 1 / 2 - κ := by linarith
        positivity
      rw [hα3]
      by_cases hC0 : C = 0
      · rw [hC0, zero_mul]
        positivity
      · have hC1 : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
        have h4 : C * α < m := (mul_lt_mul_of_pos_left hα hC1).trans_le h2
        nlinarith
    have h5 : (m + C) * α ^ 2 ≤ 1 := by
      have h6 : α ^ 2 ≤ α₀ := by nlinarith
      exact (mul_le_mul_of_nonneg_left h6 (by positivity)).trans b3
    have h7 : C * α ^ 3 ≤ C * α ^ 2 := by
      rw [hα3]
      have h8 : 0 ≤ C * α ^ 2 := by positivity
      nlinarith
    exact abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · have hme : m = -(4 * Real.pi ^ 2 * (1 / 2 - κ)) := by
      simp only [m]
      rw [abs_of_neg (by linarith)]
      ring
    have h3 : 0 < m := by
      rw [hme]
      have : 0 < κ - 1 / 2 := by linarith
      have h4 : 0 < 4 * Real.pi ^ 2 * (κ - 1 / 2) := by positivity
      linarith
    have h1 : C * α ^ 3 < m * α ^ 2 := by
      have h2 := b2 hκ.ne'
      rw [hα3]
      by_cases hC0 : C = 0
      · rw [hC0, zero_mul]
        positivity
      · have hC1 : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
        have h4 : C * α < m := (mul_lt_mul_of_pos_left hα hC1).trans_le h2
        nlinarith
    have h2 : 4 * Real.pi ^ 2 * (1 / 2 - κ) * α ^ 2 = -(m * α ^ 2) := by
      rw [hme]
      ring
    rw [h2] at hb
    obtain ⟨q, v, ρ, hq, -, -, -, hub⟩ := ht.2.2 (lt_abs.mpr (Or.inl (by linarith [hb.1])))
    exact ⟨q, v, hq, hub⟩

end Kapitza

end Math3.C8
