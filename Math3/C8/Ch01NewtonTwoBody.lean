/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Math3.Core
import Math3.C8.Basic

/-!
# C8 Chapter 1: Newton's equations and the two-body problem

The statements of Chapter 1 of C8 Classical Mechanics. The chapter starts from the Galilean group
and Newton's equations. It finds the constants of the motion, the period of a closed orbit, the
motion in a central field, the reduction of the two-body problem, the conics of Kepler, the
Runge-Lenz vector and Kepler's equation.

In Lean the space is `E3`, that is `ℝ³` with its Euclidean length, and `cross` is the cross
product. A motion has the positions `x t` and the velocities `v t` at the times `t` of an open
interval `I`. A second derivative `m x'' = F` is written as `(m v)' = F` with `x' = v`.

Not stated here:

* `def:nwtn-inertial-frame`: it is a principle about nature and not a mathematical definition.
* `thm:nwtn-bertrand`: the book states Bertrand's theorem without a proof, and Mathlib does not
  have it.
-/

namespace Math3.C8

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace

/-! ### The Galilean group -/

/-- **Definition (Galilean group).** A Galilean transformation is an affine bijection of `ℝ × ℝ³`
that keeps the time interval between each two events and the distance between each two simultaneous
events. These maps form a group under composition, the Galilean group. -/
@[book "def:nwtn-galilean-group"]
def GalileanGroup : Subgroup ((ℝ × E3) ≃ᵃ[ℝ] (ℝ × E3)) where
  carrier := {g | (∀ p q, (g q).1 - (g p).1 = q.1 - p.1) ∧
    ∀ p q, p.1 = q.1 → ‖(g q).2 - (g p).2‖ = ‖q.2 - p.2‖}
  mul_mem' := by
    rintro g h ⟨g1, g2⟩ ⟨h1, h2⟩
    refine ⟨fun p q => (g1 (h p) (h q)).trans (h1 p q), fun p q hpq => ?_⟩
    have h3 : (h p).1 = (h q).1 := by linarith [h1 p q]
    exact (g2 (h p) (h q) h3).trans (h2 p q hpq)
  one_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  inv_mem' := by
    rintro g ⟨g1, g2⟩
    have e : ∀ p, g (g⁻¹ p) = p := fun p => g.apply_symm_apply p
    refine ⟨fun p q => ?_, fun p q hpq => ?_⟩
    · have h1 := g1 (g⁻¹ p) (g⁻¹ q)
      rw [e, e] at h1
      exact h1.symm
    · have h1 := g1 (g⁻¹ p) (g⁻¹ q)
      rw [e, e] at h1
      have h2 := g2 (g⁻¹ p) (g⁻¹ q) (by linarith)
      rw [e, e] at h2
      exact h2.symm

/-- The linear part `(t, x) ↦ (t, R x + t u)` of a Galilean transformation. -/
noncomputable def galileanLinear (u : E3) (R : E3 ≃ₗᵢ[ℝ] E3) : (ℝ × E3) ≃ₗ[ℝ] (ℝ × E3) where
  toFun p := (p.1, R p.2 + p.1 • u)
  map_add' p q := by
    refine Prod.ext rfl ?_
    change R (p.2 + q.2) + (p.1 + q.1) • u = (R p.2 + p.1 • u) + (R q.2 + q.1 • u)
    rw [map_add, add_smul]
    abel
  map_smul' c p := by
    refine Prod.ext rfl ?_
    change R (c • p.2) + (c * p.1) • u = c • (R p.2 + p.1 • u)
    rw [map_smul, smul_add, mul_smul]
  invFun p := (p.1, R.symm (p.2 - p.1 • u))
  left_inv p := by
    refine Prod.ext rfl ?_
    change R.symm (R p.2 + p.1 • u - p.1 • u) = p.2
    rw [add_sub_cancel_right, R.symm_apply_apply]
  right_inv p := by
    refine Prod.ext rfl ?_
    change R (R.symm (p.2 - p.1 • u)) + p.1 • u = p.2
    rw [R.apply_symm_apply, sub_add_cancel]

/-- The Galilean transformation `(t, x) ↦ (t + s, R x + t u + b)`. -/
noncomputable def galilean (s : ℝ) (u b : E3) (R : E3 ≃ₗᵢ[ℝ] E3) : (ℝ × E3) ≃ᵃ[ℝ] (ℝ × E3) :=
  (galileanLinear u R).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (ℝ × E3) (s, b))

theorem galilean_apply (s : ℝ) (u b : E3) (R : E3 ≃ₗᵢ[ℝ] E3) (p : ℝ × E3) :
    galilean s u b R p = (p.1 + s, R p.2 + p.1 • u + b) := by
  change ((s, b) : ℝ × E3) + (p.1, R p.2 + p.1 • u) = _
  rw [Prod.mk_add_mk, add_comm s, add_comm b]

theorem galilean_mem (s : ℝ) (u b : E3) (R : E3 ≃ₗᵢ[ℝ] E3) :
    galilean s u b R ∈ GalileanGroup := by
  refine ⟨fun p q => ?_, fun p q hpq => ?_⟩
  · rw [galilean_apply, galilean_apply]
    ring
  · rw [galilean_apply, galilean_apply]
    change ‖R q.2 + q.1 • u + b - (R p.2 + p.1 • u + b)‖ = _
    rw [hpq, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← map_sub, R.norm_map]

theorem galilean_param_unique {g : ℝ × E3 → ℝ × E3} {q q' : ℝ × E3 × E3 × (E3 ≃ₗᵢ[ℝ] E3)}
    (h : ∀ t x, g (t, x) = (t + q.1, q.2.2.2 x + t • q.2.1 + q.2.2.1))
    (h' : ∀ t x, g (t, x) = (t + q'.1, q'.2.2.2 x + t • q'.2.1 + q'.2.2.1)) : q = q' := by
  obtain ⟨s, u, b, R⟩ := q
  obtain ⟨s', u', b', R'⟩ := q'
  have key : ∀ t x, ((t + s, R x + t • u + b) : ℝ × E3) = (t + s', R' x + t • u' + b') :=
    fun t x => (h t x).symm.trans (h' t x)
  have h0 := key 0 0
  simp only [zero_add, map_zero, zero_smul, Prod.mk.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  have h1 := key 1 0
  simp only [zero_add, map_zero, one_smul, Prod.mk.injEq, true_and, add_left_inj] at h1
  subst h1
  have hR : R = R' := LinearIsometryEquiv.ext fun x => by
    have h2 := key 0 x
    simpa only [zero_smul, Prod.mk.injEq, true_and, add_left_inj, add_zero] using h2
  rw [hR]

theorem galilean_exists {G : (ℝ × E3) ≃ᵃ[ℝ] (ℝ × E3)} (hG : G ∈ GalileanGroup) :
    ∃ q : ℝ × E3 × E3 × (E3 ≃ₗᵢ[ℝ] E3),
      ∀ t x, G (t, x) = (t + q.1, q.2.2.2 x + t • q.2.1 + q.2.2.1) := by
  obtain ⟨g1, g2⟩ := hG
  have hL : ∀ p, G p = G.linear p + G 0 := fun p => by
    have := G.map_vadd 0 p
    rwa [vadd_eq_add, add_zero, vadd_eq_add] at this
  let B : E3 →ₗ[ℝ] E3 :=
    (LinearMap.snd ℝ ℝ E3).comp ((G.linear : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)).comp (LinearMap.inr ℝ ℝ E3))
  have hB : ∀ w, ‖B w‖ = ‖w‖ := fun w => by
    have h := g2 (0, 0) (0, w) rfl
    rw [hL (0, w), show ((0, 0) : ℝ × E3) = 0 from rfl] at h
    change ‖(G.linear (0, w)).2 + (G 0).2 - (G 0).2‖ = ‖w - 0‖ at h
    rwa [add_sub_cancel_right, sub_zero] at h
  let R : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometry.toLinearIsometryEquiv ⟨B, hB⟩ rfl
  refine ⟨((G 0).1, (G.linear (1, 0)).2, (G 0).2, R), fun t x => ?_⟩
  refine Prod.ext ?_ ?_
  · have h := g1 0 (t, x)
    change (G (t, x)).1 - (G 0).1 = t - 0 at h
    change (G (t, x)).1 = t + (G 0).1
    linarith
  · have hdec : ((t, x) : ℝ × E3) = (0, x) + t • ((1, 0) : ℝ × E3) := by
      refine Prod.ext ?_ ?_
      · change t = 0 + t * 1
        ring
      · change x = x + t • (0 : E3)
        rw [smul_zero, add_zero]
    rw [hL, hdec, map_add, map_smul]
    rfl

/-- **Proposition (the form of a Galilean transformation).** A map `g` of `ℝ × ℝ³` is a Galilean
transformation exactly when there are unique `s ∈ ℝ`, `u, b ∈ ℝ³` and `R ∈ O(3)` with
`g(t, x) = (t + s, R x + u t + b)`. In Lean the elements of `O(3)` are the linear isometries of
`ℝ³` onto itself, and `q` is the list `(s, u, b, R)`. -/
@[book "prop:nwtn-galilean-structure"]
theorem galilean_structure (g : ℝ × E3 → ℝ × E3) :
    (∃ G ∈ GalileanGroup, ⇑G = g) ↔ ∃! q : ℝ × E3 × E3 × (E3 ≃ₗᵢ[ℝ] E3),
      ∀ t x, g (t, x) = (t + q.1, q.2.2.2 x + t • q.2.1 + q.2.2.1) := by
  constructor
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨q, hq⟩ := galilean_exists hG
    exact ⟨q, hq, fun q' hq' => galilean_param_unique hq' hq⟩
  · rintro ⟨q, hq, -⟩
    refine ⟨galilean q.1 q.2.1 q.2.2.1 q.2.2.2, galilean_mem _ _ _ _, ?_⟩
    funext p
    rw [galilean_apply]
    exact (hq p.1 p.2).symm

/-- The uniform motion `g₁(t, x) = (t, x + u t)`. -/
def uniformMotion (u : E3) (p : ℝ × E3) : ℝ × E3 := (p.1, p.2 + p.1 • u)

/-- The shift `g₂(t, x) = (t + s, x + b)`. -/
def eventShift (s : ℝ) (b : E3) (p : ℝ × E3) : ℝ × E3 := (p.1 + s, p.2 + b)

/-- The rotation `g₃(t, x) = (t, R x)`. -/
def eventRotation (R : E3 ≃ₗᵢ[ℝ] E3) (p : ℝ × E3) : ℝ × E3 := (p.1, R p.2)

/-- **Proposition (the form of a Galilean transformation), second part.** Each Galilean
transformation is, in exactly one way, a product `g₁ ∘ g₂ ∘ g₃` of a uniform motion, a shift and a
rotation. -/
@[book "prop:nwtn-galilean-structure"]
theorem galilean_product {G : (ℝ × E3) ≃ᵃ[ℝ] (ℝ × E3)} (hG : G ∈ GalileanGroup) :
    ∃! q : ℝ × E3 × E3 × (E3 ≃ₗᵢ[ℝ] E3),
      ⇑G = uniformMotion q.2.1 ∘ eventShift q.1 q.2.2.1 ∘ eventRotation q.2.2.2 := by
  obtain ⟨⟨s, u, b, R⟩, hq⟩ := galilean_exists hG
  refine ⟨(s, u, b - s • u, R), ?_, ?_⟩
  · funext p
    refine (hq p.1 p.2).trans (Prod.ext rfl ?_)
    change R p.2 + p.1 • u + b = R p.2 + (b - s • u) + (p.1 + s) • u
    rw [add_smul]
    abel
  · rintro ⟨s', u', b', R'⟩ hq'
    have h1 : ∀ t x, G (t, x) = (t + s', R' x + t • u' + (b' + s' • u')) := fun t x => by
      rw [hq']
      refine Prod.ext rfl ?_
      change R' x + b' + (t + s') • u' = R' x + t • u' + (b' + s' • u')
      rw [add_smul]
      abel
    have h2 := galilean_param_unique (q := (s', u', b' + s' • u', R')) (q' := (s, u, b, R)) h1 hq
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
    rw [add_sub_cancel_right]

/-! ### Newton's equations -/

section Newton

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A motion of points with the masses `m i` under the forces `F` on the interval `I`: the state
`(x, v, t)` stays in the set `D` where the forces are given, `x' = v`, and `m x'' = F(x, x', t)`.
The last equation is written as `(m v)' = F`. -/
structure NewtonMotion (m : ι → ℝ) (D : Set ((ι → E) × (ι → E) × ℝ))
    (F : (ι → E) × (ι → E) × ℝ → ι → E) (I : Set ℝ) (x v : ℝ → ι → E) : Prop where
  mem : ∀ t ∈ I, (x t, v t, t) ∈ D
  dx : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => x s i) (v t i) t
  dv : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => m i • v s i) (F (x t, v t, t) i) t

/-- Every Galilean transformation maps the motions to motions. The image of the motion `x` under
`G` is at the place `(G (t, x t i)).2` at the time `t + s`, where `s` is the shift of time. -/
def GalileanInvariant (m : ι → ℝ) (D : Set ((ι → E3) × (ι → E3) × ℝ))
    (F : (ι → E3) × (ι → E3) × ℝ → ι → E3) : Prop :=
  ∀ G ∈ GalileanGroup, ∀ (a b : ℝ) (x v : ℝ → ι → E3), NewtonMotion m D F (Ioo a b) x v →
    ∃ w, NewtonMotion m D F (Ioo (a + (G 0).1) (b + (G 0).1))
      (fun t i => (G (t - (G 0).1, x (t - (G 0).1) i)).2) w

/-- Through each state there is a motion, by the theorem of Picard and Lindelöf. -/
theorem exists_newtonMotion [Fintype ι] {m : ι → ℝ} (hm : ∀ i, m i ≠ 0)
    [CompleteSpace E] {D : Set ((ι → E) × (ι → E) × ℝ)} (hD : IsOpen D)
    {F : (ι → E) × (ι → E) × ℝ → ι → E} (hF : ContDiffOn ℝ 1 F D) {p : (ι → E) × (ι → E) × ℝ}
    (hp : p ∈ D) : ∃ x v : ℝ → ι → E, x p.2.2 = p.1 ∧ v p.2.2 = p.2.1 ∧
      ∃ ε > 0, NewtonMotion m D F (Ioo (p.2.2 - ε) (p.2.2 + ε)) x v := by
  have hFp : ContDiffAt ℝ 1 F p := hF.contDiffAt (hD.mem_nhds hp)
  have hV : ContDiffAt ℝ 1 (fun q : (ι → E) × (ι → E) × ℝ =>
      ((q.2.1, fun i => (m i)⁻¹ • F q i, 1) : (ι → E) × (ι → E) × ℝ)) p :=
    (contDiff_fst.comp contDiff_snd).contDiffAt.prodMk
      ((contDiffAt_pi.mpr fun i => contDiffAt_const.smul (contDiffAt_pi.mp hFp i)).prodMk
        contDiffAt_const)
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    hV.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ p.2.2
  have h1 : ∀ t ∈ Ioo (p.2.2 - ε) (p.2.2 + ε), HasDerivAt (fun r => (α r).1) (α t).2.1 t :=
    fun t ht => by
      have h := HasFDerivAt.comp_hasDerivAt t (l := Prod.fst) (f := α)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := α t)) (hα t ht)
      exact h
  have h2 : ∀ t ∈ Ioo (p.2.2 - ε) (p.2.2 + ε), HasDerivAt (fun r => (α r).2)
      (fun i => (m i)⁻¹ • F (α t) i, 1) t :=
    fun t ht => by
      have h := HasFDerivAt.comp_hasDerivAt t (l := Prod.snd) (f := α)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := α t)) (hα t ht)
      exact h
  have h3 : ∀ t ∈ Ioo (p.2.2 - ε) (p.2.2 + ε), HasDerivAt (fun r => (α r).2.1)
      (fun i => (m i)⁻¹ • F (α t) i) t :=
    fun t ht => by
      have h := HasFDerivAt.comp_hasDerivAt t (l := Prod.fst) (f := fun r => (α r).2)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (α t).2)) (h2 t ht)
      exact h
  have h4 : ∀ t ∈ Ioo (p.2.2 - ε) (p.2.2 + ε), HasDerivAt (fun r => (α r).2.2) 1 t :=
    fun t ht => by
      have h := HasFDerivAt.comp_hasDerivAt t (l := Prod.snd) (f := fun r => (α r).2)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (α t).2)) (h2 t ht)
      exact h
  have hmid : p.2.2 ∈ Ioo (p.2.2 - ε) (p.2.2 + ε) := ⟨by linarith, by linarith⟩
  have htime : ∀ t ∈ Ioo (p.2.2 - ε) (p.2.2 + ε), (α t).2.2 = t := fun t ht => by
    rw [eq_add_of_hasDerivAt_const isOpen_Ioo isPreconnected_Ioo h4 hmid ht, hα0, smul_eq_mul]
    ring
  have hev : ∀ᶠ t in 𝓝 p.2.2, α t ∈ D :=
    (hα p.2.2 hmid).continuousAt (hD.mem_nhds (by rw [hα0]; exact hp))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hsub : Ioo (p.2.2 - min ε δ) (p.2.2 + min ε δ) ⊆ Ioo (p.2.2 - ε) (p.2.2 + ε) :=
    Ioo_subset_Ioo (by linarith [min_le_left ε δ]) (by linarith [min_le_left ε δ])
  refine ⟨fun t => (α t).1, fun t => (α t).2.1, congrArg (fun q => q.1) hα0,
    congrArg (fun q => q.2.1) hα0, min ε δ,
    lt_min hε hδ, ⟨fun t ht => ?_, fun t ht i => ?_, fun t ht i => ?_⟩⟩
  · have h5 : α t ∈ D := hball t (by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1, min_le_right ε δ], by linarith [ht.2, min_le_right ε δ]⟩)
    have h6 := htime t (hsub ht)
    rwa [show ((α t).1, (α t).2.1, t) = α t from Prod.ext rfl (Prod.ext rfl h6.symm)]
  · exact hasDerivAt_pi.mp (h1 t (hsub ht)) i
  · have h6 := htime t (hsub ht)
    rw [show ((α t).1, (α t).2.1, t) = α t from Prod.ext rfl (Prod.ext rfl h6.symm)]
    refine ((hasDerivAt_pi.mp (h3 t (hsub ht)) i).const_smul (m i)).congr_deriv ?_
    rw [smul_inv_smul₀ (hm i)]

/-- The equation `F(g(x, v, t)) = R F(x, v, t)` for a Galilean transformation `g`. -/
theorem galilean_force [Fintype ι] {m : ι → ℝ} (hm : ∀ i, m i ≠ 0)
    {D : Set ((ι → E3) × (ι → E3) × ℝ)} (hD : IsOpen D) {F : (ι → E3) × (ι → E3) × ℝ → ι → E3}
    (hF : ContDiffOn ℝ 1 F D) (H : GalileanInvariant m D F) (s : ℝ) (u b : E3)
    (R : E3 ≃ₗᵢ[ℝ] E3) {x₀ v₀ : ι → E3} {t₀ : ℝ} (hp : (x₀, v₀, t₀) ∈ D) :
    ((fun i => R (x₀ i) + t₀ • u + b, fun i => R (v₀ i) + u, t₀ + s) ∈ D) ∧
      ∀ i, F (fun i => R (x₀ i) + t₀ • u + b, fun i => R (v₀ i) + u, t₀ + s) i
        = R (F (x₀, v₀, t₀) i) := by
  obtain ⟨x, v, hx0, hv0, ε, hε, hmot⟩ := exists_newtonMotion hm hD hF hp
  simp only at hx0 hv0 hmot
  obtain ⟨w, hw⟩ := H _ (galilean_mem s u b R) _ _ _ _ hmot
  have hs : (galilean s u b R 0).1 = s := by
    rw [galilean_apply]
    exact zero_add s
  simp only [hs] at hw
  simp only [galilean_apply] at hw
  have hsh : ∀ t ∈ Ioo (t₀ - ε + s) (t₀ + ε + s), t - s ∈ Ioo (t₀ - ε) (t₀ + ε) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hR : ∀ {y : ℝ → E3} {y' : E3} {t : ℝ}, HasDerivAt y y' t →
      HasDerivAt (fun r => R (y r)) (R y') t := fun {y y' t} h =>
    (R.toContinuousLinearEquiv : E3 →L[ℝ] E3).hasFDerivAt.comp_hasDerivAt t h
  have hwv : ∀ t ∈ Ioo (t₀ - ε + s) (t₀ + ε + s), ∀ i, w t i = R (v (t - s) i) + u := by
    intro t ht i
    have h1 := hR ((hmot.dx _ (hsh t ht) i).comp_sub_const t s)
    have h2 : HasDerivAt (fun r : ℝ => (r - s) • u) ((1 : ℝ) • u) t :=
      ((hasDerivAt_id t).sub_const s).smul_const u
    rw [one_smul] at h2
    exact (hw.dx t ht i).unique ((h1.add h2).add_const b)
  have hτ : t₀ + s ∈ Ioo (t₀ - ε + s) (t₀ + ε + s) := ⟨by linarith, by linarith⟩
  have e1 : (fun i => R (x (t₀ + s - s) i) + (t₀ + s - s) • u + b)
      = fun i => R (x₀ i) + t₀ • u + b := by rw [add_sub_cancel_right, hx0]
  have e2 : w (t₀ + s) = fun i => R (v₀ i) + u := by
    funext i
    rw [hwv _ hτ, add_sub_cancel_right, hv0]
  have hmem := hw.mem _ hτ
  rw [e1, e2] at hmem
  refine ⟨hmem, fun i => ?_⟩
  have h1 := hw.dv _ hτ i
  rw [e1, e2] at h1
  have hmid : t₀ + s - s ∈ Ioo (t₀ - ε) (t₀ + ε) := hsh _ hτ
  have h2 := (hR ((hmot.dv _ hmid i).comp_sub_const (t₀ + s) s)).add_const (m i • u)
  have h3 : (fun r => m i • w r i) =ᶠ[𝓝 (t₀ + s)] fun r => R (m i • v (r - s) i) + m i • u := by
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with r hr
    rw [hwv r hr i, smul_add, map_smul]
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  rw [h4, add_sub_cancel_right, hx0, hv0]

/-- **Proposition (Galilean invariance of the forces).** Let every Galilean transformation map the
solutions of Newton's equations to solutions. Then: 1. the forces do not depend on `t`; 2. they
depend on the positions and the velocities only through the differences `x_i - x_j` and
`x_i' - x_j'`; 3. `F_i(R x, R v) = R F_i(x, v)` for every `R ∈ O(3)`, where `R` acts on each point.
In Lean the forces are of class `C¹` on an open set `D` of states `(x, v, t)`, and the proof shows
also that `D` is invariant. -/
@[book "prop:nwtn-galilean-invariance"]
theorem galilean_invariance [Fintype ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set ((ι → E3) × (ι → E3) × ℝ)} (hD : IsOpen D) {F : (ι → E3) × (ι → E3) × ℝ → ι → E3}
    (hF : ContDiffOn ℝ 1 F D) (H : GalileanInvariant m D F) :
    (∀ x v t t', (x, v, t) ∈ D → (x, v, t') ∈ D ∧ F (x, v, t') = F (x, v, t)) ∧
      (∀ x v t x' v', (x, v, t) ∈ D → (∀ i j, x' i - x' j = x i - x j) →
        (∀ i j, v' i - v' j = v i - v j) → (x', v', t) ∈ D ∧ F (x', v', t) = F (x, v, t)) ∧
      ∀ (R : E3 ≃ₗᵢ[ℝ] E3) (x v : ι → E3) (t : ℝ), (x, v, t) ∈ D →
        (fun i => R (x i), fun i => R (v i), t) ∈ D ∧
          ∀ i, F (fun i => R (x i), fun i => R (v i), t) i = R (F (x, v, t) i) := by
  have hm' : ∀ i, m i ≠ 0 := fun i => (hm i).ne'
  refine ⟨fun x v t t' h => ?_, fun x v t x' v' h hx hv => ?_, fun R x v t h => ?_⟩
  · have h1 := galilean_force hm' hD hF H (t' - t) 0 0 (LinearIsometryEquiv.refl ℝ E3) h
    simp only [LinearIsometryEquiv.coe_refl, id_eq, smul_zero, add_zero,
      add_sub_cancel] at h1
    exact ⟨h1.1, funext h1.2⟩
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨k⟩⟩
    · rw [Subsingleton.elim x' x, Subsingleton.elim v' v]
      exact ⟨h, rfl⟩
    · have h1 := galilean_force hm' hD hF H 0 (v' k - v k) (x' k - x k - t • (v' k - v k))
        (LinearIsometryEquiv.refl ℝ E3) h
      have e1 : (fun i => x i + t • (v' k - v k) + (x' k - x k - t • (v' k - v k))) = x' := by
        funext i
        rw [add_assoc, add_sub_cancel, add_sub, add_comm, add_sub_assoc, ← hx i k,
          add_sub_cancel]
      have e2 : (fun i => v i + (v' k - v k)) = v' := by
        funext i
        rw [add_sub, add_comm, add_sub_assoc, ← hv i k, add_sub_cancel]
      simp only [LinearIsometryEquiv.coe_refl, id_eq, add_zero, e1, e2] at h1
      exact ⟨h1.1, funext h1.2⟩
  · have h1 := galilean_force hm' hD hF H 0 0 0 R h
    simpa only [smul_zero, add_zero] using h1

/-! ### Momentum and energy -/

/-- **Definition (linear momentum).** The linear momentum of the system is `P = ∑ m_i x_i'`. -/
@[book "def:nwtn-linear-momentum"]
def linearMomentum [Fintype ι] (m : ι → ℝ) (v : ι → E) : E := ∑ i, m i • v i

/-- **Definition (linear momentum), second part.** The center of mass of the system is
`X = (1/m) ∑ m_i x_i`, where `m` is the total mass. -/
@[book "def:nwtn-linear-momentum"]
noncomputable def centerOfMass [Fintype ι] (m : ι → ℝ) (x : ι → E) : E :=
  (∑ i, m i)⁻¹ • ∑ i, m i • x i

/-- **Proposition (conservation of momentum).** Let `F_1 + … + F_N = 0` at every state. Then `P` is
constant along every motion, and the center of mass moves uniformly: `X(t) = X(0) + t P/m`. In Lean
the time `0` is any time `s` of the interval. -/
@[book "prop:nwtn-momentum"]
theorem momentum_conserved [Fintype ι] {m : ι → ℝ} {D : Set ((ι → E) × (ι → E) × ℝ)}
    {F : (ι → E) × (ι → E) × ℝ → ι → E} (hF : ∀ p ∈ D, ∑ i, F p i = 0) {I : Set ℝ}
    (hI : IsOpen I) (hc : IsPreconnected I) {x v : ℝ → ι → E} (h : NewtonMotion m D F I x v)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    linearMomentum m (v t) = linearMomentum m (v s) ∧
      centerOfMass m (x t) = centerOfMass m (x s)
        + (t - s) • (∑ i, m i)⁻¹ • linearMomentum m (v s) := by
  have hP : ∀ {s t : ℝ}, s ∈ I → t ∈ I → linearMomentum m (v t) = linearMomentum m (v s) := by
    intro s t hs ht
    refine eq_of_hasDerivAt_zero hI hc (f := fun r => linearMomentum m (v r)) (fun r hr => ?_) ht hs
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h.dv r hr i
    rwa [hF _ (h.mem r hr)] at h1
  refine ⟨hP hs ht, ?_⟩
  refine eq_add_of_hasDerivAt_const hI hc (f := fun r => centerOfMass m (x r)) (fun r hr => ?_)
    hs ht
  rw [← hP hs hr]
  exact (HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ => (h.dx r hr i).const_smul (m i)).const_smul _

/-- **Proposition (conservation of momentum), case 1.** The sum of the forces is `0` when the
forces come in pairs, `F_i = ∑_{j ≠ i} F_ij` with `F_ji = -F_ij`. -/
@[book "prop:nwtn-momentum"]
theorem sum_force_eq_zero_of_pairs [Fintype ι] [DecidableEq ι] {F : ι → E} {f : ι → ι → E}
    (hf : ∀ i j, i ≠ j → f j i = -f i j) (hF : ∀ i, F i = ∑ j ∈ Finset.univ.erase i, f i j) :
    ∑ i, F i = 0 := by
  have h1 : ∀ i, F i = ∑ j, if j = i then 0 else f i j := fun i => by
    rw [hF i, ← Finset.sum_erase Finset.univ (a := i) (by rw [ite_eq_left rfl])]
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  have h2 : ∑ i, F i = -∑ i, F i := by
    calc ∑ i, F i = ∑ i, ∑ j, (if j = i then 0 else f i j) := Finset.sum_congr rfl fun i _ => h1 i
      _ = ∑ j, ∑ i, (if j = i then 0 else f i j) := Finset.sum_comm
      _ = ∑ j, -F j := Finset.sum_congr rfl fun j _ => by
          rw [h1 j, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hij : i = j
          · rw [ite_eq_left hij.symm, ite_eq_left hij, neg_zero]
          · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, hf j i (Ne.symm hij)]
      _ = -∑ i, F i := Finset.sum_neg_distrib _
  have h3 : (2 : ℝ) • ∑ i, F i = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h2
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- The forces `F` have the potential energy `U` on the set `Q` of positions:
`F_i = -∂U/∂x_i`. -/
def HasPotential [Fintype ι] [DecidableEq ι] (U : (ι → E) → ℝ) (F : (ι → E) → ι → E)
    (Q : Set (ι → E)) : Prop :=
  ∀ x ∈ Q, ∃ U' : (ι → E) →L[ℝ] ℝ, HasFDerivAt U U' x ∧
    ∀ i w, U' (Pi.single i w) = -⟪F x i, w⟫_ℝ

theorem potential_apply [Fintype ι] [DecidableEq ι] {F : ι → E} {U' : (ι → E) →L[ℝ] ℝ}
    (h : ∀ i w, U' (Pi.single i w) = -⟪F i, w⟫_ℝ) (w : ι → E) :
    U' w = -∑ i, ⟪F i, w i⟫_ℝ := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => h i (w i)

/-- **Proposition (conservation of momentum), case 2.** The sum of the forces is `0` when
`F_i = -∂U/∂x_i` for a function `U` with `U(x_1 + b, …, x_N + b) = U(x_1, …, x_N)` for all `b`. -/
@[book "prop:nwtn-momentum"]
theorem sum_force_eq_zero_of_potential [Fintype ι] [DecidableEq ι] {U : (ι → E) → ℝ}
    {F : (ι → E) → ι → E} {Q : Set (ι → E)} (hU : HasPotential U F Q)
    (hinv : ∀ x ∈ Q, ∀ b, U (fun i => x i + b) = U x) {x : ι → E} (hx : x ∈ Q) :
    ∑ i, F x i = 0 := by
  obtain ⟨U', h1, h2⟩ := hU x hx
  have h3 : ∀ b : E, U' (fun _ => b) = 0 := fun b => by
    have h4 : HasDerivAt (fun s : ℝ => x + s • fun _ : ι => b) (fun _ : ι => b) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (fun _ : ι => b)).const_add x
      rwa [one_smul] at this
    have h5 : HasFDerivAt U U' (x + (0 : ℝ) • fun _ : ι => b) := by rwa [zero_smul, add_zero]
    have h6 := h5.comp_hasDerivAt (0 : ℝ) h4
    have h7 : (U ∘ fun s : ℝ => x + s • fun _ : ι => b) = fun _ => U x :=
      funext fun s => hinv x hx (s • b)
    rw [h7] at h6
    exact h6.unique (hasDerivAt_const _ _)
  have h8 := h3 (∑ i, F x i)
  rw [potential_apply h2, neg_eq_zero, ← sum_inner, inner_self_eq_zero] at h8
  exact h8

/-- **Definition (kinetic energy).** The kinetic energy of the system is `T = ½ ∑ m_i |x_i'|²`. -/
@[book "def:nwtn-kinetic-energy"]
noncomputable def kineticEnergy [Fintype ι] (m : ι → ℝ) (v : ι → E) : ℝ :=
  1 / 2 * ∑ i, m i * ‖v i‖ ^ 2

/-- **Theorem (conservation of energy).** Let the system be conservative with the potential energy
`U`. Then the total energy `E = T + U` is constant along every motion. In Lean it is enough that
`U` is differentiable. -/
@[book "thm:nwtn-energy"]
theorem energy_conserved [Fintype ι] [DecidableEq ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {U : (ι → E) → ℝ} {G : (ι → E) → ι → E} {Q : Set (ι → E)} (hU : HasPotential U G Q)
    {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I) {x v : ℝ → ι → E}
    (h : NewtonMotion m {p | p.1 ∈ Q} (fun p => G p.1) I x v) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    kineticEnergy m (v s) + U (x s) = kineticEnergy m (v t) + U (x t) := by
  refine eq_of_hasDerivAt_zero hI hc (f := fun r => kineticEnergy m (v r) + U (x r))
    (fun r hr => ?_) hs ht
  obtain ⟨U', h1, h2⟩ := hU (x r) (h.mem r hr)
  have hv : ∀ i, HasDerivAt (fun q => v q i) ((m i)⁻¹ • G (x r) i) r := fun i => by
    have h3 := (h.dv r hr i).const_smul (m i)⁻¹
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    exact (inv_smul_smul₀ (hm i).ne' (v q i)).symm
  have hT := (HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ => ((hv i).norm_sq).const_mul (m i)).const_mul (1 / 2 : ℝ)
  have hx : HasDerivAt x (v r) r := hasDerivAt_pi.mpr fun i => h.dx r hr i
  refine (hT.add (h1.comp_hasDerivAt r hx)).congr_deriv ?_
  rw [potential_apply h2, ← sub_eq_add_neg, sub_eq_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, real_inner_comm]
  field_simp [(hm i).ne']

end Newton

/-! ### One degree of freedom -/

section Period

/-- A function with a positive derivative on `(a, b)` is a strictly increasing map of `[a, b]`, it
maps `(a, b)` onto `(f a, f b)`, and it gives a change of variables. -/
theorem image_of_deriv_pos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hp : ∀ t ∈ Ioo a b, 0 < f' t) :
    StrictMonoOn f (Icc a b) ∧ f '' Ioo a b = Ioo (f a) (f b) ∧
      ∀ g : ℝ → ℝ, ∫ y in (f a)..(f b), g y = ∫ t in a..b, f' t * g (f t) := by
  have hmono : StrictMonoOn f (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hf fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t ht).deriv]
    exact hp t ht
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have himg : f '' Ioo a b = Ioo (f a) (f b) := by
    refine Subset.antisymm ?_ (intermediate_value_Ioo hab.le hf)
    rintro y ⟨t, ht, rfl⟩
    exact ⟨hmono ha (Ioo_subset_Icc_self ht) ht.1, hmono (Ioo_subset_Icc_self ht) hb ht.2⟩
  refine ⟨hmono, himg, fun g => ?_⟩
  rw [intervalIntegral.integral_of_le (hmono ha hb hab).le, integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun t ht => (hd t ht).hasDerivWithinAt)
      (hmono.monotoneOn.mono Ioo_subset_Icc_self) g,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  rfl

theorem growth {f f' : ℝ → ℝ} {c T : ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hc : ∀ t, T ≤ t → c ≤ f' t) {t : ℝ} (ht : T ≤ t) : f T + c * (t - T) ≤ f t := by
  have h := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Ici T) (f := f) (C := c)
    (fun r _ => (hd r).continuousAt.continuousWithinAt)
    (fun r _ => (hd r).differentiableAt.differentiableWithinAt)
    (fun r hr => by
      rw [(hd r).deriv]
      exact hc r (interior_subset hr)) T self_mem_Ici t ht ht
  linarith

/-- The data of the period: `U` is of class `C²` on an open set `J` that holds `[a, b]`, with
`U(a) = U(b) = E`, `U(x) < E` for `a < x < b` and `U'(a) < 0 < U'(b)`. The curve `x` with the
velocity `v` solves `m x'' = -U'(x)` in `J`, has the energy `E`, and starts between `a` and `b`. -/
structure WellMotion (m : ℝ) (J : Set ℝ) (U U' : ℝ → ℝ) (a b E : ℝ) (x v : ℝ → ℝ) : Prop where
  hm : 0 < m
  hab : a < b
  hJ : IsOpen J
  sub : Icc a b ⊆ J
  dU : ∀ y ∈ J, HasDerivAt U (U' y) y
  dU' : ContDiffOn ℝ 1 U' J
  Ua : U a = E
  Ub : U b = E
  lt : ∀ y ∈ Ioo a b, U y < E
  da : U' a < 0
  db : 0 < U' b
  mem : ∀ t, x t ∈ J
  dx : ∀ t, HasDerivAt x (v t) t
  dv : ∀ t, HasDerivAt (fun s => m * v s) (-U' (x t)) t
  start : x 0 ∈ Icc a b
  energy : 1 / 2 * m * v 0 ^ 2 + U (x 0) = E

namespace WellMotion

variable {m : ℝ} {J : Set ℝ} {U U' : ℝ → ℝ} {a b E : ℝ} {x v : ℝ → ℝ}

theorem reflect (h : WellMotion m J U U' a b E x v) :
    WellMotion m (Neg.neg ⁻¹' J) (fun y => U (-y)) (fun y => -U' (-y)) (-b) (-a) E (fun t => -x t)
      (fun t => -v t) where
  hm := h.hm
  hab := neg_lt_neg h.hab
  hJ := h.hJ.preimage continuous_neg
  sub y hy := h.sub ⟨by linarith [hy.2], by linarith [hy.1]⟩
  dU y hy := by
    have h1 := (h.dU (-y) hy).comp y (hasDerivAt_neg y)
    refine h1.congr_deriv ?_
    ring
  dU' := (h.dU'.comp contDiff_neg.contDiffOn fun _ hy => hy).neg
  Ua := by rw [neg_neg, h.Ub]
  Ub := by rw [neg_neg, h.Ua]
  lt y hy := h.lt _ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  da := by
    rw [neg_neg]
    linarith [h.db]
  db := by
    rw [neg_neg]
    linarith [h.da]
  mem t := by
    rw [mem_preimage, neg_neg]
    exact h.mem t
  dx t := (h.dx t).neg
  dv t := by
    have h1 := (h.dv t).neg
    refine (h1.congr_deriv (by simp only [neg_neg])).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    change m * -v s = -(m * v s)
    ring
  start := ⟨by linarith [h.start.2], by linarith [h.start.1]⟩
  energy := by
    rw [neg_neg, neg_sq]
    exact h.energy

theorem dv' (h : WellMotion m J U U' a b E x v) (t : ℝ) : HasDerivAt v (-U' (x t) / m) t := by
  refine ((h.dv t).div_const m).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact (mul_div_cancel_left₀ (v s) h.hm.ne').symm

theorem energy_eq (h : WellMotion m J U U' a b E x v) (t : ℝ) :
    1 / 2 * m * v t ^ 2 + U (x t) = E := by
  rw [← h.energy]
  refine eq_of_hasDerivAt_zero isOpen_univ isPreconnected_univ
    (f := fun s => 1 / 2 * m * v s ^ 2 + U (x s)) (fun s _ => ?_) (mem_univ t) (mem_univ 0)
  refine ((((h.dv' s).pow 2).const_mul (1 / 2 * m)).add
    ((h.dU _ (h.mem s)).comp s (h.dx s))).congr_deriv ?_
  have := h.hm.ne'
  field_simp
  ring

theorem le_energy (h : WellMotion m J U U' a b E x v) (t : ℝ) : U (x t) ≤ E := by
  have h1 := h.energy_eq t
  have h2 : 0 ≤ 1 / 2 * m * v t ^ 2 := by
    have := h.hm
    positivity
  linarith

/-- To the left of `a` the potential energy is above `E`, so the motion does not go there. -/
theorem eventually_left (h : WellMotion m J U U' a b E x v) {t : ℝ} (ht : x t ∈ Icc a b) :
    ∀ᶠ s in 𝓝 t, a ≤ x s := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · have h1 := hasDerivAt_iff_tendsto_slope.mp (h.dU a (h.sub (left_mem_Icc.mpr h.hab.le)))
    have h2 : ∀ᶠ y in 𝓝 a, y ≠ a → slope U a y < 0 :=
      eventually_nhdsWithin_iff.mp (h1.eventually_lt_const h.da)
    rw [h0] at h2
    filter_upwards [(h.dx t).continuousAt.eventually h2] with s hs
    by_contra hlt
    rw [not_le] at hlt
    have h3 := hs (by rw [← h0]; exact hlt.ne)
    rw [← h0, slope_def_field, h.Ua] at h3
    have h4 := h.le_energy s
    have h5 : 0 ≤ (U (x s) - E) / (x s - a) :=
      div_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  · filter_upwards [(h.dx t).continuousAt.eventually (eventually_gt_nhds h0)] with s hs
    exact hs.le

theorem range_mem (h : WellMotion m J U U' a b E x v) (t : ℝ) : x t ∈ Icc a b := by
  have hcont : Continuous x := continuous_iff_continuousAt.mpr fun s => (h.dx s).continuousAt
  have hopen : IsOpen (x ⁻¹' Icc a b) := isOpen_iff_mem_nhds.mpr fun s hs => by
    have hr := h.reflect.eventually_left (t := s)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    filter_upwards [h.eventually_left hs, hr] with r h1 h2
    exact ⟨h1, by linarith⟩
  have huniv := IsClopen.eq_univ ⟨isClosed_Icc.preimage hcont, hopen⟩ ⟨0, h.start⟩
  exact (huniv ▸ mem_univ t : t ∈ x ⁻¹' Icc a b)

/-- The velocity cannot stay positive after a time `t₀`. -/
theorem not_pos (h : WellMotion m J U U' a b E x v) (t₀ : ℝ) : ¬ ∀ t, t₀ < t → 0 < v t := by
  intro hpos
  have hm := h.hm
  have hcont : ContinuousOn U (Icc a b) := fun y hy =>
    (h.dU y (h.sub hy)).continuousAt.continuousWithinAt
  -- near `b` the force is negative and bounded away from `0`
  have hb : b ∈ Icc a b := right_mem_Icc.mpr h.hab.le
  have hU'b : ∀ᶠ y in 𝓝 b, U' b / 2 < U' y :=
    ((h.dU'.continuousOn.continuousAt (h.hJ.mem_nhds (h.sub hb))).eventually
      (lt_mem_nhds (by linarith [h.db])))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hU'b
  have hx1 : ∀ t, t₀ + 1 ≤ t → x (t₀ + 1) ≤ x t := fun t ht => by
    have := growth (f' := v) (c := 0) h.dx (fun r hr => (hpos r (by linarith)).le) ht
    linarith
  have hax : a < x (t₀ + 1) := by
    have h1 : StrictMonoOn x (Icc (t₀ + 1 / 2) (t₀ + 1)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun r _ => (h.dx r).continuousAt.continuousWithinAt) fun r hr => ?_
      rw [interior_Icc] at hr
      rw [(h.dx r).deriv]
      exact hpos r (by linarith [hr.1])
    have h2 := h1 (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      (by linarith : t₀ + 1 / 2 < t₀ + 1)
    linarith [(h.range_mem (t₀ + 1 / 2)).1]
  by_cases hnear : ∃ T, t₀ + 1 ≤ T ∧ b - δ / 2 ≤ x T
  · obtain ⟨T, hT, hxT⟩ := hnear
    have hge : ∀ t, T ≤ t → U' b / 2 / m ≤ -(-U' (x t) / m) := fun t ht => by
      have h1 : x T ≤ x t := by
        have := growth (f' := v) (c := 0) h.dx (fun r hr => (hpos r (by linarith)).le) ht
        linarith
      have h2 := hball (x t) (by
        rw [Real.ball_eq_Ioo]
        exact ⟨by linarith, by linarith [(h.range_mem t).2]⟩)
      rw [neg_div, neg_neg]
      exact (div_le_div_iff_of_pos_right hm).mpr h2.le
    have hc : 0 < U' b / 2 / m := div_pos (half_pos h.db) hm
    have h3 := growth (f := fun t => -v t) (T := T) (t := T + v T / (U' b / 2 / m))
      (fun t => (h.dv' t).neg) hge
      (by linarith [div_pos (hpos T (by linarith)) hc])
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne'] at h3
    have h4 := hpos (T + v T / (U' b / 2 / m))
      (by linarith [div_pos (hpos T (by linarith)) hc])
    linarith
  · push Not at hnear
    have hsub : Icc (x (t₀ + 1)) (b - δ / 2) ⊆ Ioo a b := fun y hy =>
      ⟨lt_of_lt_of_le hax hy.1, by linarith [hy.2]⟩
    obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨x (t₀ + 1), left_mem_Icc.mpr (hnear _ le_rfl).le⟩
      (hcont.mono (hsub.trans Ioo_subset_Icc_self))
    have hUy : 0 < E - U y := by linarith [h.lt y (hsub hy)]
    have hw : 0 < 2 * (E - U y) / m := by positivity
    have hge : ∀ t, t₀ + 1 ≤ t → √(2 * (E - U y) / m) ≤ v t := fun t ht => by
      have h1 : U (x t) ≤ U y := hmax ⟨hx1 t ht, (hnear t ht).le⟩
      refine (Real.sqrt_le_left (hpos t (by linarith)).le).mpr ?_
      rw [div_le_iff₀ hm]
      nlinarith [h.energy_eq t]
    have hs : 0 < √(2 * (E - U y) / m) := Real.sqrt_pos.mpr hw
    have h3 := growth (T := t₀ + 1) (t := t₀ + 1 + (b - a) / √(2 * (E - U y) / m)) h.dx hge
      (by linarith [div_pos (sub_pos.mpr h.hab) hs])
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hs.ne'] at h3
    linarith [(h.range_mem (t₀ + 1 + (b - a) / √(2 * (E - U y) / m))).2]

/-- After each time there is a time with the velocity `0`. -/
theorem exists_zero (h : WellMotion m J U U' a b E x v) (t₀ : ℝ) : ∃ t, t₀ < t ∧ v t = 0 := by
  by_contra hno
  push Not at hno
  have hcont : Continuous v := continuous_iff_continuousAt.mpr fun s => (h.dv' s).continuousAt
  rcases pos_or_neg isPreconnected_Ioi hcont.continuousOn hno with h1 | h1
  · exact h.not_pos t₀ h1
  · exact h.reflect.not_pos t₀ fun t ht => neg_pos.mpr (h1 t ht)

/-- Where the velocity is `0`, the point is at `a` or at `b`. -/
theorem end_of_zero (h : WellMotion m J U U' a b E x v) {t : ℝ} (ht : v t = 0) :
    x t = a ∨ x t = b := by
  by_contra hno
  rw [not_or] at hno
  have h1 := h.range_mem t
  have h2 := h.lt (x t) ⟨lt_of_le_of_ne h1.1 (Ne.symm hno.1), lt_of_le_of_ne h1.2 hno.2⟩
  have h3 := h.energy_eq t
  rw [ht] at h3
  nlinarith

/-- From a turning point at `a` the point runs to `b` with a positive velocity. -/
theorem next_turn (h : WellMotion m J U U' a b E x v) {t₀ : ℝ} (hx : x t₀ = a) :
    ∃ t₁, t₀ < t₁ ∧ v t₁ = 0 ∧ x t₁ = b ∧ ∀ t ∈ Ioo t₀ t₁, 0 < v t := by
  have hcont : Continuous v := continuous_iff_continuousAt.mpr fun s => (h.dv' s).continuousAt
  have hd := h.dv' t₀
  have hne : -U' (x t₀) / m ≠ 0 := by
    rw [hx]
    exact (div_pos (by linarith [h.da]) h.hm).ne'
  have hev : ∀ᶠ t in 𝓝 t₀, t ≠ t₀ → v t ≠ 0 :=
    eventually_nhdsWithin_iff.mp (hd.eventually_ne hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  obtain ⟨T, hT, hvT⟩ := h.exists_zero t₀
  have hTδ : t₀ + δ ≤ T := by
    by_contra hlt
    rw [not_le] at hlt
    refine hball T ?_ hT.ne' hvT
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, hlt⟩
  obtain ⟨t₁, ht₁, hleast⟩ := (isCompact_Icc.inter_right (isClosed_eq hcont continuous_const) :
    IsCompact (Icc (t₀ + δ) T ∩ {t | v t = 0})).exists_isLeast ⟨T, ⟨hTδ, le_rfl⟩, hvT⟩
  have h01 : t₀ < t₁ := by linarith [ht₁.1.1]
  have hnz : ∀ t ∈ Ioo t₀ t₁, v t ≠ 0 := fun t ht h0 => by
    by_cases hlt : t < t₀ + δ
    · refine hball t ?_ ht.1.ne' h0
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1], hlt⟩
    · have := hleast ⟨⟨not_lt.mp hlt, by linarith [ht.2, ht₁.1.2]⟩, h0⟩
      linarith [ht.2]
  have hxc : ContinuousOn x (Icc t₀ t₁) := fun r _ => (h.dx r).continuousAt.continuousWithinAt
  have hpos : ∀ t ∈ Ioo t₀ t₁, 0 < v t := by
    rcases pos_or_neg isPreconnected_Ioo hcont.continuousOn hnz with h1 | h1
    · exact h1
    · exfalso
      have h2 := (image_of_deriv_pos (f := fun t => -x t) (f' := fun t => -v t) h01 hxc.neg
        (fun t _ => (h.dx t).neg) fun t ht => neg_pos.mpr (h1 t ht)).1
        (left_mem_Icc.mpr h01.le) (right_mem_Icc.mpr h01.le) h01
      simp only [hx] at h2
      linarith [(h.range_mem t₁).1]
  refine ⟨t₁, h01, ht₁.2, ?_, hpos⟩
  have h2 := (image_of_deriv_pos h01 hxc (fun t _ => h.dx t) hpos).1
    (left_mem_Icc.mpr h01.le) (right_mem_Icc.mpr h01.le) h01
  rw [hx] at h2
  exact (h.end_of_zero ht₁.2).resolve_left h2.ne'

/-- The motion is symmetric about each turning point. -/
theorem symm_turn (h : WellMotion m J U U' a b E x v) {t₀ : ℝ} (hv : v t₀ = 0) (t : ℝ) :
    x (2 * t₀ - t) = x t := by
  have hV : ∀ s ∈ (univ : Set ℝ), ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (q.2, -U' q.1 / m))
      (x s, v s) := fun s _ => by
    have h1 : ContDiffAt ℝ 1 U' (x s) := h.dU'.contDiffAt (h.hJ.mem_nhds (h.mem s))
    exact contDiffAt_snd.prodMk ((h1.comp (x s, v s) contDiffAt_fst).neg.div_const m)
  have hsub : ∀ s, HasDerivAt (fun r : ℝ => 2 * t₀ - r) (-1) s := fun s =>
    (hasDerivAt_id s).const_sub (2 * t₀)
  have h1 := ode_unique (x := fun s => (x s, v s))
    (y := fun s => (x (2 * t₀ - s), -v (2 * t₀ - s))) isPreconnected_univ hV isOpen_univ
    (fun s _ => (h.dx s).prodMk (h.dv' s))
    (fun s _ => by
      refine HasDerivAt.prodMk ?_ ?_
      · refine ((h.dx (2 * t₀ - s)).comp s (hsub s)).congr_deriv ?_
        ring
      · refine ((h.dv' (2 * t₀ - s)).comp s (hsub s)).neg.congr_deriv ?_
        ring)
    (mem_univ t₀) (by
      have h2 : 2 * t₀ - t₀ = t₀ := by ring
      simp only [h2, hv, neg_zero]) t (mem_univ t)
  exact (Prod.mk.inj h1).1.symm

theorem period_aux (h : WellMotion m J U U' a b E x v) {t₀ : ℝ} (hv : v t₀ = 0) (hx : x t₀ = a) :
    0 < √(2 * m) * ∫ y in a..b, 1 / √(E - U y) ∧
      Function.Periodic x (√(2 * m) * ∫ y in a..b, 1 / √(E - U y)) ∧
      ∀ P, 0 < P → Function.Periodic x P → √(2 * m) * ∫ y in a..b, 1 / √(E - U y) ≤ P := by
  have hm := h.hm
  obtain ⟨t₁, h01, hv1, hx1, hpos⟩ := h.next_turn hx
  have hxc : ContinuousOn x (Icc t₀ t₁) := fun r _ => (h.dx r).continuousAt.continuousWithinAt
  obtain ⟨hmono, himg, hint⟩ := image_of_deriv_pos h01 hxc (fun t _ => h.dx t) hpos
  have hI : ∫ y in a..b, 1 / √(E - U y) = (t₁ - t₀) * √(2 / m) := by
    have h1 := hint fun y => 1 / √(E - U y)
    rw [hx, hx1] at h1
    rw [h1, intervalIntegral.integral_of_le h01.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun (g := fun _ => √(2 / m)) measurableSet_Ioo fun t ht => ?_,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h01.le,
      intervalIntegral.integral_const, smul_eq_mul]
    have h2 := hpos t ht
    have h3 : E - U (x t) = m / 2 * v t ^ 2 := by linarith [h.energy_eq t]
    have h4 : √(E - U (x t)) = √(m / 2) * v t := by
      rw [h3, Real.sqrt_mul (by positivity), Real.sqrt_sq h2.le]
    have h5 : √(2 / m) = (√(m / 2))⁻¹ := by rw [← Real.sqrt_inv, inv_div]
    have h6 : √(m / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    change v t * (1 / √(E - U (x t))) = √(2 / m)
    rw [h4, h5]
    field_simp
  have hT : √(2 * m) * ∫ y in a..b, 1 / √(E - U y) = 2 * (t₁ - t₀) := by
    have h1 : √(2 * m) * √(2 / m) = 2 := by
      rw [← Real.sqrt_mul (by positivity), show 2 * m * (2 / m) = 2 ^ 2 by field_simp,
        Real.sqrt_sq two_pos.le]
    rw [hI]
    linear_combination (t₁ - t₀) * h1
  rw [hT]
  refine ⟨by linarith, fun t => ?_, fun P hP hper => ?_⟩
  · rw [← h.symm_turn hv1 (t + 2 * (t₁ - t₀)), ← h.symm_turn hv t]
    congr 1
    ring
  · by_contra hlt
    rw [not_le] at hlt
    have h1 := hper t₀
    have ha : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr h01.le
    by_cases h2 : t₀ + P ≤ t₁
    · exact (hmono ha ⟨by linarith, h2⟩ (by linarith : t₀ < t₀ + P)).ne' h1
    · rw [not_le] at h2
      rw [← h.symm_turn hv1 (t₀ + P)] at h1
      exact (hmono ha (⟨by linarith, by linarith⟩ : 2 * t₁ - (t₀ + P) ∈ Icc t₀ t₁)
        (by linarith : t₀ < 2 * t₁ - (t₀ + P))).ne' h1

/-- There is a turning point at `a`. -/
theorem exists_left_turn (h : WellMotion m J U U' a b E x v) : ∃ t₀, v t₀ = 0 ∧ x t₀ = a := by
  obtain ⟨t₀, -, hv⟩ := h.exists_zero 0
  rcases h.end_of_zero hv with hx | hx
  · exact ⟨t₀, hv, hx⟩
  · obtain ⟨t₁, -, h1, h2, -⟩ := h.reflect.next_turn (t₀ := t₀) (by rw [hx])
    exact ⟨t₁, neg_eq_zero.mp h1, neg_inj.mp h2⟩

end WellMotion

/-- **Proposition (the period of a closed orbit).** Let `a < b` with `U(a) = U(b) = E`,
`U(x) < E` for `a < x < b` and `U'(a) < 0 < U'(b)`. Then the motion of `m x'' = -U'(x)` with the
energy `E` between `a` and `b` is periodic, with the period `T = √(2m) ∫_a^b dx / √(E - U(x))`.
In Lean `T` is the least positive period. -/
@[book "prop:nwtn-period"]
theorem period_closed_orbit {m : ℝ} {J : Set ℝ} {U U' : ℝ → ℝ} {a b E : ℝ} {x v : ℝ → ℝ}
    (h : WellMotion m J U U' a b E x v) :
    0 < √(2 * m) * ∫ y in a..b, 1 / √(E - U y) ∧
      Function.Periodic x (√(2 * m) * ∫ y in a..b, 1 / √(E - U y)) ∧
      ∀ P, 0 < P → Function.Periodic x P → √(2 * m) * ∫ y in a..b, 1 / √(E - U y) ≤ P := by
  obtain ⟨t₀, hv, hx⟩ := h.exists_left_turn
  exact h.period_aux hv hx

/-- The complete elliptic integral of the first kind,
`K(k) = ∫_0^{π/2} dφ / √(1 - k² sin² φ)`. -/
noncomputable def ellipticK (k : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(Real.pi / 2), 1 / √(1 - k ^ 2 * Real.sin φ ^ 2)

theorem one_sub_sq_mul_pos {k : ℝ} (hk : k ^ 2 < 1) (φ : ℝ) : 0 < 1 - k ^ 2 * Real.sin φ ^ 2 := by
  nlinarith [Real.sin_sq_le_one φ, sq_nonneg (Real.sin φ), sq_nonneg k]

theorem integral_ellipticK {k : ℝ} (hk : k ^ 2 < 1) :
    ∫ φ in (-(Real.pi / 2))..(Real.pi / 2), 1 / √(1 - k ^ 2 * Real.sin φ ^ 2)
      = 2 * ellipticK k := by
  have hc : Continuous fun φ => 1 / √(1 - k ^ 2 * Real.sin φ ^ 2) :=
    continuous_const.div (by fun_prop) fun φ =>
      (Real.sqrt_pos.mpr (one_sub_sq_mul_pos hk φ)).ne'
  have h1 : ∫ φ in (-(Real.pi / 2))..0, 1 / √(1 - k ^ 2 * Real.sin φ ^ 2) = ellipticK k := by
    have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi / 2)
      fun φ => 1 / √(1 - k ^ 2 * Real.sin φ ^ 2)
    rw [neg_zero] at h2
    rw [← h2]
    unfold ellipticK
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [Real.sin_neg, neg_sq]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
    (hc.intervalIntegrable 0 _), h1, two_mul]
  rfl

theorem hasDerivAt_arcsin_mul_sin {k φ : ℝ} (h : |k * Real.sin φ| < 1) :
    HasDerivAt (fun φ => 2 * Real.arcsin (k * Real.sin φ))
      (2 * (k * Real.cos φ / √(1 - k ^ 2 * Real.sin φ ^ 2))) φ := by
  have h1 : HasDerivAt (fun φ => k * Real.sin φ) (k * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul k
  have h2 : HasDerivAt Real.arcsin (1 / √(1 - (k * Real.sin φ) ^ 2)) (k * Real.sin φ) :=
    Real.hasDerivAt_arcsin (abs_lt.mp h).1.ne' (abs_lt.mp h).2.ne
  have h3 : HasDerivAt (fun φ => Real.arcsin (k * Real.sin φ))
      (1 / √(1 - (k * Real.sin φ) ^ 2) * (k * Real.cos φ)) φ :=
    HasDerivAt.comp (h₂ := Real.arcsin) (h := fun φ => k * Real.sin φ) φ h2 h1
  refine (h3.const_mul 2).congr_deriv ?_
  rw [mul_pow]
  ring

/-- **Proposition (the period of the pendulum).** The swing of `q'' = -sin q` with the amplitude
`0 < A < π` has the period `T(A) = 4 K(sin(A/2))`. In Lean the swing is a solution with the energy
`-cos A` that starts between `-A` and `A`.

Partial: The decimal values of `T(0.1)`, `T(1)` and `T(π/2)` are left out. -/
@[book "prop:nwtn-pendulum-period"]
theorem pendulum_period {A : ℝ} (hA : 0 < A) (hA' : A < Real.pi) {q p : ℝ → ℝ}
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (-Real.sin (q t)) t)
    (h0 : q 0 ∈ Icc (-A) A) (hE : 1 / 2 * p 0 ^ 2 - Real.cos (q 0) = -Real.cos A) :
    0 < 4 * ellipticK (Real.sin (A / 2)) ∧
      Function.Periodic q (4 * ellipticK (Real.sin (A / 2))) ∧
      ∀ P, 0 < P → Function.Periodic q P → 4 * ellipticK (Real.sin (A / 2)) ≤ P := by
  have hw : WellMotion 1 univ (fun y => -Real.cos y) Real.sin (-A) A (-Real.cos A) q p :=
    { hm := one_pos
      hab := by linarith
      hJ := isOpen_univ
      sub := subset_univ _
      dU := fun y _ => (Real.hasDerivAt_cos y).neg.congr_deriv (neg_neg _)
      dU' := Real.contDiff_sin.contDiffOn
      Ua := by rw [Real.cos_neg]
      Ub := rfl
      lt := fun y hy => neg_lt_neg (by
        rw [← Real.cos_abs y]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg y) hA'.le (abs_lt.mpr hy))
      da := by
        rw [Real.sin_neg]
        exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hA hA')
      db := Real.sin_pos_of_pos_of_lt_pi hA hA'
      mem := fun _ => mem_univ _
      dx := hq
      dv := fun t => by simpa only [one_mul] using hp t
      start := h0
      energy := by linarith }
  have hk0 : 0 < Real.sin (A / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hk1 : Real.sin (A / 2) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
  obtain ⟨k, hk⟩ : ∃ k, k = Real.sin (A / 2) := ⟨_, rfl⟩
  rw [← hk] at hk0 hk1 ⊢
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hcosA : Real.cos A = 1 - 2 * k ^ 2 := by
    rw [hk, show A = 2 * (A / 2) by ring, Real.cos_two_mul, Real.cos_sq', mul_div_cancel_left₀ _
      two_ne_zero]
    ring
  have hlt : ∀ φ, |k * Real.sin φ| < 1 := fun φ => by
    rw [abs_mul, abs_of_pos hk0]
    nlinarith [Real.abs_sin_le_one φ, abs_nonneg (Real.sin φ)]
  have hd : ∀ φ, HasDerivAt (fun φ => 2 * Real.arcsin (k * Real.sin φ))
      (2 * (k * Real.cos φ / √(1 - k ^ 2 * Real.sin φ ^ 2))) φ := fun φ =>
    hasDerivAt_arcsin_mul_sin (hlt φ)
  have hpi := Real.pi_pos
  obtain ⟨-, -, hint⟩ := image_of_deriv_pos (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (by linarith) (fun φ _ => (hd φ).continuousAt.continuousWithinAt) (fun φ _ => hd φ)
    fun φ hφ => by
      have h1 := Real.cos_pos_of_mem_Ioo hφ
      have h2 := Real.sqrt_pos.mpr (one_sub_sq_mul_pos hk2 φ)
      positivity
  have hend : 2 * Real.arcsin (k * Real.sin (Real.pi / 2)) = A := by
    rw [Real.sin_pi_div_two, mul_one, hk, Real.arcsin_sin (by linarith) (by linarith)]
    ring
  have hend' : 2 * Real.arcsin (k * Real.sin (-(Real.pi / 2))) = -A := by
    rw [Real.sin_neg, mul_neg, Real.arcsin_neg, mul_neg, hend]
  have hI := hint fun y => 1 / √(-Real.cos A - -Real.cos y)
  simp only [hend, hend'] at hI
  have hmain : ∫ y in (-A)..A, 1 / √(-Real.cos A - -Real.cos y) = √2 * (2 * ellipticK k) := by
    rw [hI, ← integral_ellipticK hk2, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    have h1 := Real.cos_pos_of_mem_Ioo hφ
    have h2 := Real.sqrt_pos.mpr (one_sub_sq_mul_pos hk2 φ)
    have h3 : Real.cos (2 * Real.arcsin (k * Real.sin φ)) = 1 - 2 * (k * Real.sin φ) ^ 2 := by
      rw [Real.cos_two_mul, Real.cos_sq',
        Real.sin_arcsin (abs_lt.mp (hlt φ)).1.le (abs_lt.mp (hlt φ)).2.le]
      ring
    have h4 : -Real.cos A - -Real.cos (2 * Real.arcsin (k * Real.sin φ))
        = 2 * (k * Real.cos φ) ^ 2 := by
      rw [h3, hcosA]
      linear_combination (-2 * k ^ 2) * Real.sin_sq_add_cos_sq φ
    have h5 : √(2 * (k * Real.cos φ) ^ 2) = √2 * (k * Real.cos φ) := by
      rw [Real.sqrt_mul two_pos.le, Real.sqrt_sq (by positivity)]
    have h6 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have h7 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
    change 2 * (k * Real.cos φ / √(1 - k ^ 2 * Real.sin φ ^ 2)) *
      (1 / √(-Real.cos A - -Real.cos (2 * Real.arcsin (k * Real.sin φ))))
        = √2 * (1 / √(1 - k ^ 2 * Real.sin φ ^ 2))
    rw [h4, h5]
    field_simp
    linear_combination -h7
  have hfin := period_closed_orbit hw
  have hT : √(2 * 1) * ∫ y in (-A)..A, 1 / √(-Real.cos A - -Real.cos y) = 4 * ellipticK k := by
    rw [hmain, mul_one, ← mul_assoc, Real.mul_self_sqrt two_pos.le]
    ring
  rw [hT] at hfin
  exact hfin

end Period

/-! ### Angular momentum and central forces -/

/-- **Definition (angular momentum).** The angular momentum about the origin of a point of mass `m`
at `x` with the velocity `v = x'` is `M = m x × x'`. -/
@[book "def:nwtn-angular-momentum"]
noncomputable def angularMomentum (m : ℝ) (x v : E3) : E3 := m • cross x v

/-- **Definition (angular momentum), second part.** The torque of a force `F` at `x` is `x × F`. -/
@[book "def:nwtn-angular-momentum"]
noncomputable def torque (x F : E3) : E3 := cross x F

/-- The angular momentum changes at the rate of the torque: `M' = x × F` when `m x'' = F`. -/
theorem hasDerivAt_angularMomentum {m : ℝ} {x v : ℝ → E3} {F : E3} {t : ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt (fun s => m • v s) F t) :
    HasDerivAt (fun s => angularMomentum m (x s) (v s)) (torque (x t) F) t := by
  have h1 := hasDerivAt_cross hx hv
  rw [cross_smul, cross_self, smul_zero, add_zero] at h1
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => (cross_smul m (x s) (v s)).symm)

section Central

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The field `F(x) = f(|x|) x/|x|`. -/
noncomputable def centralForce (f : ℝ → ℝ) (x : E) : E := (f ‖x‖ / ‖x‖) • x

/-- **Definition (central force).** A central force is a field `F(x) = f(|x|) x/|x|` on
`ℝ³ \ {0}`, with `f` of class `C¹` on `(0, ∞)`. -/
@[book "def:nwtn-central-force"]
def IsCentralForce (F : E → E) : Prop :=
  ∃ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Ioi 0) ∧ ∀ x, x ≠ 0 → F x = centralForce f x

/-- The motion of a point of mass `m` in the central field `f(|x|) x/|x|` on the interval `I`: it
does not meet the center, `x' = v` and `(m v)' = F(x)`. -/
structure CentralMotion (m : ℝ) (f : ℝ → ℝ) (I : Set ℝ) (x v : ℝ → E) : Prop where
  ne : ∀ t ∈ I, x t ≠ 0
  dx : ∀ t ∈ I, HasDerivAt x (v t) t
  dv : ∀ t ∈ I, HasDerivAt (fun s => m • v s) (centralForce f (x t)) t

theorem CentralMotion.dv' {m : ℝ} (hm : m ≠ 0) {f : ℝ → ℝ} {I : Set ℝ} {x v : ℝ → E}
    (h : CentralMotion m f I x v) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt v ((f ‖x t‖ / (m * ‖x t‖)) • x t) t := by
  have h1 := (h.dv t ht).const_smul m⁻¹
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · exact (inv_smul_smul₀ hm (v s)).symm
  · rw [centralForce, smul_smul]
    congr 1
    have := (norm_pos_iff.mpr (h.ne t ht)).ne'
    field_simp

/-- The energy `½ m |v|² + U(|x|)` is constant in the central field with the potential energy
`U`. -/
theorem CentralMotion.energy {m : ℝ} (hm : m ≠ 0) {U U' : ℝ → ℝ}
    (hU : ∀ r, 0 < r → HasDerivAt U (U' r) r) {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I)
    {x v : ℝ → E} (h : CentralMotion m (fun r => -U' r) I x v) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    1 / 2 * m * ‖v s‖ ^ 2 + U ‖x s‖ = 1 / 2 * m * ‖v t‖ ^ 2 + U ‖x t‖ := by
  refine eq_of_hasDerivAt_zero hI hc (f := fun r => 1 / 2 * m * ‖v r‖ ^ 2 + U ‖x r‖)
    (fun r hr => ?_) hs ht
  have hr0 := norm_pos_iff.mpr (h.ne r hr)
  refine ((((h.dv' hm hr).norm_sq).const_mul (1 / 2 * m)).add
    ((hU _ hr0).comp r (hasDerivAt_norm (h.dx r hr) (h.ne r hr)))).congr_deriv ?_
  rw [inner_smul_right, real_inner_comm]
  field_simp
  ring

/-- The second derivative of the distance: `(⟨x, v⟩/r)' = (r² |v|² - ⟨x, v⟩²)/r³ + f(r)/m`. -/
theorem CentralMotion.d2r {m : ℝ} (hm : m ≠ 0) {f : ℝ → ℝ} {I : Set ℝ} {x v : ℝ → E}
    (h : CentralMotion m f I x v) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => ⟪x s, v s⟫_ℝ / ‖x s‖)
      ((‖x t‖ ^ 2 * ‖v t‖ ^ 2 - ⟪x t, v t⟫_ℝ ^ 2) / ‖x t‖ ^ 3 + f ‖x t‖ / m) t := by
  have h0 := (norm_pos_iff.mpr (h.ne t ht)).ne'
  refine (((h.dx t ht).inner ℝ (h.dv' hm ht)).div (hasDerivAt_norm (h.dx t ht) (h.ne t ht))
    h0).congr_deriv ?_
  rw [inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- The derivative of the direction: `(x/|x|)' = (|x|² v - ⟨x, v⟩ x)/|x|³`. -/
theorem hasDerivAt_direction {x : ℝ → E} {v : E} {t : ℝ} (hx : HasDerivAt x v t) (h0 : x t ≠ 0) :
    HasDerivAt (fun s => ‖x s‖⁻¹ • x s)
      ((‖x t‖ ^ 3)⁻¹ • ((‖x t‖ ^ 2) • v - ⟪x t, v⟫_ℝ • x t)) t := by
  have h1 := (norm_pos_iff.mpr h0).ne'
  have h2 : HasDerivAt (fun s => ‖x s‖⁻¹) (-(⟪x t, v⟫_ℝ / ‖x t‖) / ‖x t‖ ^ 2) t :=
    (hasDerivAt_norm hx h0).inv h1
  refine (h2.smul hx).congr_deriv ?_
  rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  · field_simp
  · field_simp

end Central

/-- **Proposition (motion in a central field is planar).** Let a point move in a central field.
Then: 1. its angular momentum `M` is constant; 2. if `M ≠ 0`, the motion lies in the plane through
`0` orthogonal to `M`; 3. if `M = 0`, the motion lies on a line through `0`. -/
@[book "prop:nwtn-central-planar"]
theorem central_planar {m : ℝ} (hm : 0 < m) {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hc : IsPreconnected I) {x v : ℝ → E3} (h : CentralMotion m f I x v) {t₀ : ℝ} (h₀ : t₀ ∈ I) :
    (∀ t ∈ I, angularMomentum m (x t) (v t) = angularMomentum m (x t₀) (v t₀)) ∧
      (angularMomentum m (x t₀) (v t₀) ≠ 0 →
        ∀ t ∈ I, ⟪x t, angularMomentum m (x t₀) (v t₀)⟫_ℝ = 0) ∧
      (angularMomentum m (x t₀) (v t₀) = 0 → ∃ e : E3, ∀ t ∈ I, ∃ c : ℝ, x t = c • e) := by
  have h1 : ∀ t ∈ I, angularMomentum m (x t) (v t) = angularMomentum m (x t₀) (v t₀) :=
    fun t ht => by
      refine eq_of_hasDerivAt_zero hI hc (f := fun r => angularMomentum m (x r) (v r))
        (fun r hr => ?_) ht h₀
      refine (hasDerivAt_angularMomentum (h.dx r hr) (h.dv r hr)).congr_deriv ?_
      rw [torque, centralForce, cross_smul, cross_self, smul_zero]
  refine ⟨h1, fun _ t ht => ?_, fun h0 => ⟨‖x t₀‖⁻¹ • x t₀, fun t ht => ⟨‖x t‖, ?_⟩⟩⟩
  · rw [← h1 t ht, angularMomentum, inner_smul_right, inner_cross_left, mul_zero]
  · have h2 := eq_of_hasDerivAt_zero hI hc (f := fun r => ‖x r‖⁻¹ • x r) (fun r hr => ?_) h₀ ht
    · rw [h2, smul_inv_smul₀ (norm_pos_iff.mpr (h.ne t ht)).ne']
    · refine (hasDerivAt_direction (h.dx r hr) (h.ne r hr)).congr_deriv ?_
      have h3 : cross (x r) (v r) = 0 := by
        have := (h1 r hr).trans h0
        rw [angularMomentum] at this
        exact (smul_eq_zero.mp this).resolve_left hm.ne'
      have h4 := cross_cross_self (x r) (v r)
      rw [h3, show cross (x r) 0 = 0 by vec3] at h4
      rw [← neg_sub, ← h4, neg_zero, smul_zero]

/-- The motion has the polar angle `θ` in the plane `x_3 = 0`: `x = |x| (cos θ, sin θ, 0)`. -/
def HasAngle (I : Set ℝ) (x : ℝ → E3) (θ : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, x t 0 = ‖x t‖ * Real.cos (θ t) ∧ x t 1 = ‖x t‖ * Real.sin (θ t) ∧ x t 2 = 0

/-- The angular momentum is `M e_3` along the motion. -/
def HasMoment (m M : ℝ) (I : Set ℝ) (x v : ℝ → E3) : Prop :=
  ∀ t ∈ I, angularMomentum m (x t) (v t) = !₂[0, 0, M]

theorem HasMoment.eq {m M : ℝ} {I : Set ℝ} {x v : ℝ → E3} (h : HasMoment m M I x v) {t : ℝ}
    (ht : t ∈ I) : m * (x t 0 * v t 1 - x t 1 * v t 0) = M :=
  congrArg (fun y : E3 => y 2) (h t ht)

theorem HasMoment.plane {m M : ℝ} (hM : M ≠ 0) {I : Set ℝ} {x v : ℝ → E3}
    (h : HasMoment m M I x v) {t : ℝ} (ht : t ∈ I) : x t 2 = 0 := by
  have h1 : ⟪x t, angularMomentum m (x t) (v t)⟫_ℝ = 0 := by
    rw [angularMomentum, inner_smul_right, inner_cross_left, mul_zero]
  rw [h t ht, inner3] at h1
  change x t 0 * 0 + x t 1 * 0 + x t 2 * M = 0 at h1
  rw [mul_zero, mul_zero, zero_add, zero_add] at h1
  exact (mul_eq_zero.mp h1).resolve_right hM

theorem HasMoment.norm_cross {m M : ℝ} (hm : 0 < m) {I : Set ℝ} {x v : ℝ → E3}
    (h : HasMoment m M I x v) {t : ℝ} (ht : t ∈ I) : ‖cross (x t) (v t)‖ ^ 2 = M ^ 2 / m ^ 2 := by
  have h1 : m ^ 2 * ‖cross (x t) (v t)‖ ^ 2 = M ^ 2 := by
    have h2 : ‖angularMomentum m (x t) (v t)‖ ^ 2 = M ^ 2 := by
      rw [h t ht, norm_sq3]
      change (0 : ℝ) ^ 2 + 0 ^ 2 + M ^ 2 = M ^ 2
      ring
    rwa [angularMomentum, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
  rw [eq_div_iff (by positivity), mul_comm]
  exact h1

/-- There are polar coordinates along a motion with `M ≠ 0`, and `θ' = M/(m r²)`. -/
theorem exists_hasAngle {m M : ℝ} (hm : 0 < m) (hM : M ≠ 0) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hc : IsPreconnected I) {x v : ℝ → E3} (h : CentralMotion m f I x v)
    (hmom : HasMoment m M I x v) :
    ∃ θ : ℝ → ℝ, HasAngle I x θ ∧ ∀ t ∈ I, HasDerivAt θ (M / (m * ‖x t‖ ^ 2)) t := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, h₀⟩
  · exact ⟨fun _ => 0, fun t ht => ht.elim, fun t ht => ht.elim⟩
  have hn : ∀ t ∈ I, ‖x t‖ ≠ 0 := fun t ht => (norm_pos_iff.mpr (h.ne t ht)).ne'
  have hsq : ∀ t ∈ I, ‖x t‖ ^ 2 = x t 0 ^ 2 + x t 1 ^ 2 := fun t ht => by
    rw [norm_sq3, hmom.plane hM ht]
    ring
  have hxc : ContinuousOn x I := fun t ht => (h.dx t ht).continuousAt.continuousWithinAt
  have hω : ContinuousOn (fun t => M / (m * ‖x t‖ ^ 2)) I :=
    continuousOn_const.div (continuousOn_const.mul (hxc.norm.pow 2)) fun t ht =>
      mul_ne_zero hm.ne' (pow_ne_zero 2 (hn t ht))
  have hdir : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => x s i / ‖x s‖)
      ((‖x t‖ ^ 3)⁻¹ * (‖x t‖ ^ 2 * v t i - ⟪x t, v t⟫_ℝ * x t i)) t := fun t ht i => by
    have h1 := hasDerivAt3.mp (hasDerivAt_direction (h.dx t ht) (h.ne t ht)) i
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change x s i / ‖x s‖ = ‖x s‖⁻¹ * x s i
    rw [div_eq_inv_mul]
  have hin : ∀ t ∈ I, ⟪x t, v t⟫_ℝ = x t 0 * v t 0 + x t 1 * v t 1 := fun t ht => by
    rw [inner3, hmom.plane hM ht]
    ring
  obtain ⟨u₀, hu1, hu2⟩ := exists_cos_sin (c := x t₀ 0 / ‖x t₀‖) (s := x t₀ 1 / ‖x t₀‖) (by
    rw [div_pow, div_pow, ← add_div, ← hsq t₀ h₀, div_self (pow_ne_zero 2 (hn t₀ h₀))])
  obtain ⟨θ, -, hθ⟩ := exists_angle hI hc (c := fun t => x t 0 / ‖x t‖)
    (s := fun t => x t 1 / ‖x t‖) hω
    (fun t ht => (hdir t ht 0).congr_deriv (by
      have h1 := hn t ht
      have h2 := hmom.eq ht
      have h3 := hm.ne'
      have h4 : ‖x t‖ ^ 2 * v t 0 - (x t 0 * v t 0 + x t 1 * v t 1) * x t 0
          = -((x t 0 * v t 1 - x t 1 * v t 0) * x t 1) := by
        rw [hsq t ht]
        ring
      rw [hin t ht, h4, ← h2]
      field_simp))
    (fun t ht => (hdir t ht 1).congr_deriv (by
      have h1 := hn t ht
      have h2 := hmom.eq ht
      have h3 := hm.ne'
      have h4 : ‖x t‖ ^ 2 * v t 1 - (x t 0 * v t 0 + x t 1 * v t 1) * x t 1
          = (x t 0 * v t 1 - x t 1 * v t 0) * x t 0 := by
        rw [hsq t ht]
        ring
      rw [hin t ht, h4, ← h2]
      field_simp)) h₀ hu1 hu2
  refine ⟨θ, fun t ht => ⟨?_, ?_, hmom.plane hM ht⟩, fun t ht => (hθ t ht).1⟩
  · rw [← (hθ t ht).2.1, mul_div_cancel₀ _ (hn t ht)]
  · rw [← (hθ t ht).2.2, mul_div_cancel₀ _ (hn t ht)]

/-- The equation `M = m r² θ'` for each polar angle of the motion. -/
theorem HasAngle.rate {m M : ℝ} {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {x v : ℝ → E3}
    (h : CentralMotion m f I x v) (hmom : HasMoment m M I x v) {θ : ℝ → ℝ} (hθ : HasAngle I x θ)
    {t ω : ℝ} (ht : t ∈ I) (hd : HasDerivAt θ ω t) : m * ‖x t‖ ^ 2 * ω = M := by
  have hr := hasDerivAt_norm (h.dx t ht) (h.ne t ht)
  have hev : ∀ᶠ s in 𝓝 t, s ∈ I := hI.mem_nhds ht
  have h0 : v t 0 = _ := (hasDerivAt3.mp (h.dx t ht) 0).unique
    ((hr.mul hd.cos).congr_of_eventuallyEq (hev.mono fun s hs => (hθ s hs).1))
  have h1 : v t 1 = _ := (hasDerivAt3.mp (h.dx t ht) 1).unique
    ((hr.mul hd.sin).congr_of_eventuallyEq (hev.mono fun s hs => (hθ s hs).2.1))
  have h2 := hmom.eq ht
  rw [h0, h1, (hθ t ht).1, (hθ t ht).2.1] at h2
  rw [← h2]
  linear_combination (-(m * ‖x t‖ ^ 2 * ω)) * Real.sin_sq_add_cos_sq (θ t)

/-- **Corollary (Kepler's second law).** In a central field the segment from the center to the
point sweeps equal areas in equal times, at the rate `S' = M/(2m)`. In Lean `θ` is a polar angle of
the motion with the derivative `ω`. The rate is `½ r² θ'`, and the area between two times is the
integral of this rate. -/
@[book "cor:nwtn-areal"]
theorem areal_law {m M : ℝ} (hm : 0 < m) {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hc : IsPreconnected I) {x v : ℝ → E3} (h : CentralMotion m f I x v)
    (hmom : HasMoment m M I x v) {θ ω : ℝ → ℝ} (hθ : HasAngle I x θ)
    (hd : ∀ t ∈ I, HasDerivAt θ (ω t) t) :
    (∀ t ∈ I, 1 / 2 * ‖x t‖ ^ 2 * ω t = M / (2 * m)) ∧
      ∀ t₀ ∈ I, ∀ t₁ ∈ I, ∫ t in t₀..t₁, 1 / 2 * ‖x t‖ ^ 2 * ω t = M / (2 * m) * (t₁ - t₀) := by
  have h1 : ∀ t ∈ I, 1 / 2 * ‖x t‖ ^ 2 * ω t = M / (2 * m) := fun t ht => by
    rw [← hθ.rate hI h hmom ht (hd t ht)]
    field_simp
  refine ⟨h1, fun t₀ h₀ t₁ h₁ => ?_⟩
  rw [intervalIntegral.integral_congr (g := fun _ => M / (2 * m)) fun t ht =>
    h1 t (hc.ordConnected.uIcc_subset h₀ h₁ ht), intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

/-- **Definition (effective potential).** For a point of mass `m` in the central field with the
potential energy `U(r)` and the angular momentum `M > 0`, the effective potential is
`U_eff(r) = U(r) + M²/(2 m r²)`. -/
@[book "def:nwtn-effective-potential"]
noncomputable def effectivePotential (U : ℝ → ℝ) (m M r : ℝ) : ℝ := U r + M ^ 2 / (2 * m * r ^ 2)

/-- The derivative of the effective potential is `U'(r) - M²/(m r³)`. -/
theorem hasDerivAt_effectivePotential {U U' : ℝ → ℝ} {m M r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hU : HasDerivAt U (U' r) r) :
    HasDerivAt (effectivePotential U m M) (U' r - M ^ 2 / (m * r ^ 3)) r := by
  have h1 : HasDerivAt (fun r : ℝ => 2 * m * r ^ 2) (2 * m * (2 * r)) r := by
    have := (hasDerivAt_pow 2 r).const_mul (2 * m)
    refine this.congr_deriv ?_
    norm_num
  refine (hU.add ((hasDerivAt_const r (M ^ 2)).div h1 (by positivity))).congr_deriv ?_
  field_simp
  ring

/-- **Proposition (reduction to one degree of freedom).** The distance `r(t)` obeys
`m r'' = -U_eff'(r)`, the energy is `E = ½ m r'² + U_eff(r)`, and the angle follows from
`θ' = M/(m r²)`. The motion stays where `U_eff(r) ≤ E`. In Lean `s` is the function `r'`. -/
@[book "prop:nwtn-effective-potential"]
theorem effective_potential_reduction {m M : ℝ} (hm : 0 < m) (hM : 0 < M) {U U' : ℝ → ℝ}
    (hU : ∀ r, 0 < r → HasDerivAt U (U' r) r) {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I)
    {x v : ℝ → E3} (h : CentralMotion m (fun r => -U' r) I x v) (hmom : HasMoment m M I x v)
    {E : ℝ} (hE : ∀ t ∈ I, 1 / 2 * m * ‖v t‖ ^ 2 + U ‖x t‖ = E) :
    (∃ s : ℝ → ℝ, ∀ t ∈ I, HasDerivAt (fun q => ‖x q‖) (s t) t ∧
        HasDerivAt (fun q => m * s q) (-deriv (effectivePotential U m M) ‖x t‖) t ∧
        E = 1 / 2 * m * s t ^ 2 + effectivePotential U m M ‖x t‖) ∧
      (∃ θ : ℝ → ℝ, HasAngle I x θ ∧ ∀ t ∈ I, HasDerivAt θ (M / (m * ‖x t‖ ^ 2)) t) ∧
      ∀ t ∈ I, effectivePotential U m M ‖x t‖ ≤ E := by
  have hen : ∀ t ∈ I, E = 1 / 2 * m * (⟪x t, v t⟫_ℝ / ‖x t‖) ^ 2
      + effectivePotential U m M ‖x t‖ := fun t ht => by
    have h0 := norm_pos_iff.mpr (h.ne t ht)
    have h1 := norm_sq_cross (x t) (v t)
    rw [hmom.norm_cross hm ht] at h1
    have h2 : M ^ 2 = m ^ 2 * (‖x t‖ ^ 2 * ‖v t‖ ^ 2 - ⟪x t, v t⟫_ℝ ^ 2) := by
      rw [← h1]
      field_simp
    rw [← hE t ht, effectivePotential, h2]
    field_simp
    ring
  refine ⟨⟨fun t => ⟪x t, v t⟫_ℝ / ‖x t‖, fun t ht => ⟨hasDerivAt_norm (h.dx t ht) (h.ne t ht),
    ?_, hen t ht⟩⟩, exists_hasAngle hm hM.ne' hI hc h hmom, fun t ht => ?_⟩
  · have h0 := norm_pos_iff.mpr (h.ne t ht)
    refine ((h.d2r hm.ne' ht).const_mul m).congr_deriv ?_
    rw [(hasDerivAt_effectivePotential (M := M) hm h0 (hU _ h0)).deriv, ← norm_sq_cross,
      hmom.norm_cross hm ht]
    field_simp
    ring
  · have h1 := hen t ht
    have h2 : 0 ≤ 1 / 2 * m * (⟪x t, v t⟫_ℝ / ‖x t‖) ^ 2 := by positivity
    linarith

/-! ### The two-body problem -/

section TwoBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Definition (reduced mass).** The reduced mass of two points with the masses `m₁` and `m₂` is
`μ = m₁ m₂/(m₁ + m₂)`. -/
@[book "def:nwtn-reduced-mass"]
noncomputable def reducedMass (m₁ m₂ : ℝ) : ℝ := m₁ * m₂ / (m₁ + m₂)

/-- **Definition (reduced mass), second part.** The reduced mass obeys `1/μ = 1/m₁ + 1/m₂`. -/
theorem inv_reducedMass {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    1 / reducedMass m₁ m₂ = 1 / m₁ + 1 / m₂ := by
  rw [reducedMass]
  field_simp
  ring

/-- The equations of the two-body problem on the interval `I`, with the potential energy `U(r)`
that has the derivative `U'`. -/
def TwoBodyMotion (m₁ m₂ : ℝ) (U' : ℝ → ℝ) (I : Set ℝ) (x₁ x₂ v₁ v₂ : ℝ → E) : Prop :=
  ∀ t ∈ I, HasDerivAt (fun s => m₁ • v₁ s)
      (-(U' ‖x₁ t - x₂ t‖ / ‖x₁ t - x₂ t‖) • (x₁ t - x₂ t)) t ∧
    HasDerivAt (fun s => m₂ • v₂ s) (-(U' ‖x₁ t - x₂ t‖ / ‖x₁ t - x₂ t‖) • (x₂ t - x₁ t)) t

/-- **Theorem (reduction of the two-body problem).** Let `m = m₁ + m₂`, let
`X = (m₁ x₁ + m₂ x₂)/m` and `x = x₁ - x₂`. Then `(x₁, x₂)` solves the two-body problem exactly when
`X'' = 0` and `μ x'' = -U'(|x|) x/|x|`. The bodies are at `x₁ = X + (m₂/m) x` and
`x₂ = X - (m₁/m) x`, and the energy is `E = ½ m |X'|² + ½ μ |x'|² + U(|x|)`. In Lean `v₁` and `v₂`
are the velocities of the bodies, so `X' = (m₁ v₁ + m₂ v₂)/m` and `x' = v₁ - v₂`. -/
@[book "thm:nwtn-two-body"]
theorem two_body_reduction {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (U U' : ℝ → ℝ) {I : Set ℝ}
    {x₁ x₂ v₁ v₂ : ℝ → E} (hx₁ : ∀ t ∈ I, HasDerivAt x₁ (v₁ t) t)
    (hx₂ : ∀ t ∈ I, HasDerivAt x₂ (v₂ t) t) :
    (TwoBodyMotion m₁ m₂ U' I x₁ x₂ v₁ v₂ ↔
      ∀ t ∈ I, HasDerivAt (fun s => (m₁ + m₂)⁻¹ • (m₁ • v₁ s + m₂ • v₂ s)) 0 t ∧
        HasDerivAt (fun s => reducedMass m₁ m₂ • (v₁ s - v₂ s))
          (-(U' ‖x₁ t - x₂ t‖ / ‖x₁ t - x₂ t‖) • (x₁ t - x₂ t)) t) ∧
      (∀ t ∈ I, HasDerivAt (fun s => (m₁ + m₂)⁻¹ • (m₁ • x₁ s + m₂ • x₂ s))
          ((m₁ + m₂)⁻¹ • (m₁ • v₁ t + m₂ • v₂ t)) t ∧
        HasDerivAt (fun s => x₁ s - x₂ s) (v₁ t - v₂ t) t) ∧
      (∀ t, x₁ t = (m₁ + m₂)⁻¹ • (m₁ • x₁ t + m₂ • x₂ t) + (m₂ / (m₁ + m₂)) • (x₁ t - x₂ t) ∧
        x₂ t = (m₁ + m₂)⁻¹ • (m₁ • x₁ t + m₂ • x₂ t) - (m₁ / (m₁ + m₂)) • (x₁ t - x₂ t)) ∧
      ∀ t, 1 / 2 * m₁ * ‖v₁ t‖ ^ 2 + 1 / 2 * m₂ * ‖v₂ t‖ ^ 2 + U ‖x₁ t - x₂ t‖
        = 1 / 2 * (m₁ + m₂) * ‖(m₁ + m₂)⁻¹ • (m₁ • v₁ t + m₂ • v₂ t)‖ ^ 2
          + 1 / 2 * reducedMass m₁ m₂ * ‖v₁ t - v₂ t‖ ^ 2 + U ‖x₁ t - x₂ t‖ := by
  have hm : m₁ + m₂ ≠ 0 := (add_pos h₁ h₂).ne'
  have h₁' := h₁.ne'
  have h₂' := h₂.ne'
  refine ⟨⟨fun h t ht => ⟨?_, ?_⟩, fun h t ht => ⟨?_, ?_⟩⟩, fun t ht => ⟨?_, ?_⟩,
    fun t => ⟨?_, ?_⟩, fun t => ?_⟩
  · refine (((h t ht).1.add (h t ht).2).const_smul (m₁ + m₂)⁻¹).congr_deriv ?_
    rw [← smul_add, add_comm (x₁ t - x₂ t), sub_add_sub_cancel, sub_self, smul_zero, smul_zero]
  · refine ((((h t ht).1.const_smul (m₂ / (m₁ + m₂))).sub
      ((h t ht).2.const_smul (m₁ / (m₁ + m₂)))).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    · rw [← neg_sub (x₁ t) (x₂ t), smul_neg, smul_neg, sub_neg_eq_add, ← add_smul, ← add_div,
        add_comm m₂, div_self hm, one_smul]
    · change (m₁ * m₂ / (m₁ + m₂)) • (v₁ s - v₂ s)
        = (m₂ / (m₁ + m₂)) • m₁ • v₁ s - (m₁ / (m₁ + m₂)) • m₂ • v₂ s
      rw [smul_smul, smul_smul, smul_sub]
      congr 2 <;> ring
  · refine ((((h t ht).1.const_smul m₁).add (h t ht).2).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    · rw [smul_zero, zero_add]
    · change m₁ • v₁ s = m₁ • (m₁ + m₂)⁻¹ • (m₁ • v₁ s + m₂ • v₂ s)
        + (m₁ * m₂ / (m₁ + m₂)) • (v₁ s - v₂ s)
      match_scalars <;> field_simp
      ring
  · refine ((((h t ht).1.const_smul m₂).sub (h t ht).2).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    · rw [smul_zero, zero_sub, ← smul_neg, neg_sub]
    · change m₂ • v₂ s = m₂ • (m₁ + m₂)⁻¹ • (m₁ • v₁ s + m₂ • v₂ s)
        - (m₁ * m₂ / (m₁ + m₂)) • (v₁ s - v₂ s)
      match_scalars <;> (field_simp; ring)
  · exact (((hx₁ t ht).const_smul m₁).add ((hx₂ t ht).const_smul m₂)).const_smul _
  · exact (hx₁ t ht).sub (hx₂ t ht)
  · match_scalars <;> field_simp
    ring
  · match_scalars <;> field_simp <;> ring
  · rw [reducedMass, norm_smul, mul_pow, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      inner_smul_left, inner_smul_right, Real.norm_of_nonneg h₁.le, Real.norm_of_nonneg h₂.le,
      Real.norm_of_nonneg (inv_nonneg.mpr (add_pos h₁ h₂).le)]
    simp only [conj_trivial]
    field_simp
    ring

end TwoBody

/-! ### Binet's equation -/

/-- **Proposition (Binet's equation).** In a central field with the potential energy `U(r)` and
`M > 0`, the function `u(θ) = 1/r` satisfies `ü + u = -(m/M²) d/du U(1/u)`. In Lean `θ` is a polar
angle of the motion, `u` is a function with `u(θ(t)) = 1/r(t)`, and `u₁` and `u₂` are its first and
second derivatives along the values of the angle. -/
@[book "prop:nwtn-binet"]
theorem binet {m M : ℝ} (hm : 0 < m) (hM : 0 < M) {U U' : ℝ → ℝ}
    (hU : ∀ r, 0 < r → HasDerivAt U (U' r) r) {I : Set ℝ} (hI : IsOpen I)
    {x v : ℝ → E3} (h : CentralMotion m (fun r => -U' r) I x v) (hmom : HasMoment m M I x v)
    {θ ω : ℝ → ℝ} (hθ : HasAngle I x θ) (hd : ∀ t ∈ I, HasDerivAt θ (ω t) t) {u u₁ u₂ : ℝ → ℝ}
    (hu : ∀ t ∈ I, u (θ t) = 1 / ‖x t‖) (hu₁ : ∀ t ∈ I, HasDerivAt u (u₁ (θ t)) (θ t))
    (hu₂ : ∀ t ∈ I, HasDerivAt u₁ (u₂ (θ t)) (θ t)) {t : ℝ} (ht : t ∈ I) :
    u₂ (θ t) + u (θ t) = -(m / M ^ 2) * deriv (fun w => U (1 / w)) (u (θ t)) := by
  have hω : ∀ s ∈ I, ω s = M / (m * ‖x s‖ ^ 2) := fun s hs => by
    have h0 := norm_pos_iff.mpr (h.ne s hs)
    rw [eq_div_iff (by positivity), ← hθ.rate hI h hmom hs (hd s hs)]
    ring
  have hs1 : ∀ s ∈ I, ⟪x s, v s⟫_ℝ / ‖x s‖ = -(M / m) * u₁ (θ s) := fun s hs => by
    have h0 := norm_pos_iff.mpr (h.ne s hs)
    have hev : ∀ᶠ q in 𝓝 s, q ∈ I := hI.mem_nhds hs
    have h1 := (hasDerivAt_norm (h.dx s hs) (h.ne s hs)).inv h0.ne'
    have h2 := (((hu₁ s hs).comp s (hd s hs)).congr_of_eventuallyEq
      (f₁ := fun q => ‖x q‖⁻¹) (hev.mono fun q hq => by
        rw [Function.comp_apply, hu q hq, one_div])).unique h1
    rw [hω s hs] at h2
    have h3 : u₁ (θ s) = -(m / M) * (⟪x s, v s⟫_ℝ / ‖x s‖) := by
      field_simp at h2 ⊢
      linear_combination h2
    rw [h3]
    field_simp
  have h0 := norm_pos_iff.mpr (h.ne t ht)
  have hev : ∀ᶠ q in 𝓝 t, q ∈ I := hI.mem_nhds ht
  have h2 := ((((hu₂ t ht).comp t (hd t ht)).const_mul (-(M / m))).congr_of_eventuallyEq
    (hev.mono fun q hq => hs1 q hq)).unique (h.d2r hm.ne' ht)
  rw [← norm_sq_cross, hmom.norm_cross hm ht, hω t ht] at h2
  have h3 : deriv (fun w => U (1 / w)) (u (θ t)) = -(U' ‖x t‖ * ‖x t‖ ^ 2) := by
    have h4 : HasDerivAt (fun w : ℝ => 1 / w) (-(‖x t‖ ^ 2)) (u (θ t)) := by
      rw [hu t ht]
      have h5 := hasDerivAt_inv (one_div_ne_zero h0.ne')
      refine (h5.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => one_div w)
      field_simp
    have h6 : HasDerivAt U (U' ‖x t‖) (1 / u (θ t)) := by
      rw [hu t ht, one_div_one_div]
      exact hU _ h0
    refine (h6.comp (u (θ t)) h4).deriv.trans ?_
    ring
  rw [h3, hu t ht]
  field_simp at h2 ⊢
  linear_combination (-1) * h2

/-- The motion of a point of mass `m` in the field with the potential energy `-k/r`. -/
def KeplerMotion (m k : ℝ) (I : Set ℝ) (x v : ℝ → E3) : Prop :=
  CentralMotion m (fun r => -(k / r ^ 2)) I x v

theorem hasDerivAt_keplerPotential (k : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => -k / r) (k / r ^ 2) r := by
  refine ((hasDerivAt_const r (-k)).div (hasDerivAt_id r) hr.ne').congr_deriv ?_
  simp only [id_eq]
  ring

/-- **Proposition (Binet's equation), the Kepler problem.** For the Kepler problem Binet's
equation is `ü + u = m k/M²`. -/
@[book "prop:nwtn-binet"]
theorem binet_kepler {m k M : ℝ} (hm : 0 < m) (hM : 0 < M) {I : Set ℝ} (hI : IsOpen I)
    {x v : ℝ → E3} (h : KeplerMotion m k I x v) (hmom : HasMoment m M I x v)
    {θ ω : ℝ → ℝ} (hθ : HasAngle I x θ) (hd : ∀ t ∈ I, HasDerivAt θ (ω t) t) {u u₁ u₂ : ℝ → ℝ}
    (hu : ∀ t ∈ I, u (θ t) = 1 / ‖x t‖) (hu₁ : ∀ t ∈ I, HasDerivAt u (u₁ (θ t)) (θ t))
    (hu₂ : ∀ t ∈ I, HasDerivAt u₁ (u₂ (θ t)) (θ t)) {t : ℝ} (ht : t ∈ I) :
    u₂ (θ t) + u (θ t) = m * k / M ^ 2 := by
  rw [binet (U := fun r => -k / r) (U' := fun r => k / r ^ 2) hm hM
    (fun r hr => hasDerivAt_keplerPotential k hr) hI h hmom hθ hd hu hu₁ hu₂ ht]
  have h1 : (fun w : ℝ => -k / (1 / w)) = fun w => -k * w := by
    funext w
    rw [div_div_eq_mul_div, div_one]
  have h2 : deriv (fun w : ℝ => -k * w) (u (θ t)) = -k :=
    (((hasDerivAt_id (u (θ t))).const_mul (-k)).congr_deriv (mul_one _)).deriv
  rw [h1, h2]
  ring

/-! ### The Runge-Lenz vector -/

/-- **Definition (Runge-Lenz vector).** For a motion of the Kepler problem with the angular
momentum `M = m x × x'`, the Runge-Lenz vector is `A = x' × M - k x/|x|`. -/
@[book "def:nwtn-runge-lenz"]
noncomputable def rungeLenz (m k : ℝ) (x v : E3) : E3 :=
  cross v (angularMomentum m x v) - k • ‖x‖⁻¹ • x

/-- **Theorem (the Runge-Lenz vector is constant).** Along every motion of the Kepler problem:
1. the vector `A` is constant; 2. `A · M = 0`, so for `M ≠ 0` the vector `A` lies in the plane of
the orbit. -/
@[book "thm:nwtn-runge-lenz"]
theorem rungeLenz_constant {m k : ℝ} (hm : 0 < m) {I : Set ℝ} (hI : IsOpen I)
    (hc : IsPreconnected I) {x v : ℝ → E3} (h : KeplerMotion m k I x v) :
    (∀ s ∈ I, ∀ t ∈ I, rungeLenz m k (x s) (v s) = rungeLenz m k (x t) (v t)) ∧
      ∀ t ∈ I, ⟪rungeLenz m k (x t) (v t), angularMomentum m (x t) (v t)⟫_ℝ = 0 := by
  refine ⟨fun s hs t ht => ?_, fun t _ => ?_⟩
  · refine eq_of_hasDerivAt_zero hI hc (f := fun r => rungeLenz m k (x r) (v r))
      (fun r hr => ?_) hs ht
    have h0 := (norm_pos_iff.mpr (h.ne r hr)).ne'
    have h1 := hasDerivAt_angularMomentum (h.dx r hr) (h.dv r hr)
    rw [torque, centralForce, cross_smul, cross_self, smul_zero] at h1
    refine ((hasDerivAt_cross (h.dv' hm.ne' hr) h1).sub
      ((hasDerivAt_direction (h.dx r hr) (h.ne r hr)).const_smul k)).congr_deriv ?_
    have h2 : cross (v r) 0 = 0 := by vec3
    have h3 := cross_cross_self (x r) (v r)
    rw [h2, zero_add, angularMomentum, smul_cross, cross_smul, h3, smul_smul, smul_smul,
      ← neg_sub ((‖x r‖ ^ 2) • v r), smul_neg, ← neg_smul, ← sub_smul]
    rw [show -(-(k / ‖x r‖ ^ 2) / (m * ‖x r‖) * m) - k * (‖x r‖ ^ 3)⁻¹ = 0 by
      field_simp
      ring, zero_smul]
  · rw [rungeLenz, inner_sub_left, real_inner_comm, inner_cross_right, inner_smul_left,
      inner_smul_left, angularMomentum, inner_smul_right, inner_cross_left]
    ring

/-- The rule `A · x = M²/m - k |x|` for a state. -/
theorem inner_rungeLenz (m k : ℝ) (x v : E3) (hx : x ≠ 0) :
    ⟪rungeLenz m k x v, x⟫_ℝ = m * ‖cross x v‖ ^ 2 - k * ‖x‖ := by
  have h1 : ⟪cross v (angularMomentum m x v), x⟫_ℝ = m * ‖cross x v‖ ^ 2 := by
    rw [angularMomentum, cross_smul, inner_smul_left, norm_sq3, inner3]
    simp only [cross_zero_apply, cross_one_apply, cross_two_apply, conj_trivial]
    ring
  have h0 := (norm_pos_iff.mpr hx).ne'
  rw [rungeLenz, inner_sub_left, h1, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  field_simp

/-- The rule `|A|² = k² + 2 E M²/m` for a state with the energy `E`. -/
theorem norm_sq_rungeLenz (m k : ℝ) (x v : E3) (hx : x ≠ 0) :
    ‖rungeLenz m k x v‖ ^ 2
      = k ^ 2 + 2 * (1 / 2 * m * ‖v‖ ^ 2 + -k / ‖x‖) * (m * ‖cross x v‖ ^ 2) := by
  have h0 := (norm_pos_iff.mpr hx).ne'
  have h1 : ⟪cross v (angularMomentum m x v), x⟫_ℝ = m * ‖cross x v‖ ^ 2 := by
    rw [angularMomentum, cross_smul, inner_smul_left, norm_sq3, inner3]
    simp only [cross_zero_apply, cross_one_apply, cross_two_apply, conj_trivial]
    ring
  have h2 : ‖cross v (angularMomentum m x v)‖ ^ 2 = m ^ 2 * (‖v‖ ^ 2 * ‖cross x v‖ ^ 2) := by
    rw [norm_sq_cross, angularMomentum, inner_smul_right, inner_cross_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [rungeLenz, norm_sub_sq_real, h2, inner_smul_right, inner_smul_right, h1, norm_smul,
    norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0, mul_one, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- **Corollary (the orbit from the Runge-Lenz vector).** Let `M > 0`, `p = M²/(m k)` and
`e = √(1 + 2 E M²/(m k²))`. Then: 1. `A · x = M²/m - k |x|` along the motion; 2. `|A| = k e`; 3. if
`e > 0`, then `A` points from the center to the nearest point of the orbit, and with the angle `θ`
measured from `A` the orbit is `r = p/(1 + e cos θ)`. In Lean `A`, `M` and `E` are the constant
values along the motion. In part 3 the distance is at least `p/(1 + e)`, and it has this value
exactly when the angle from `A` is `0`. -/
@[book "cor:nwtn-orbit-from-a"]
theorem orbit_from_rungeLenz {m k M E p e : ℝ} (hm : 0 < m) (hk : 0 < k) (hM : 0 < M)
    (hp : p = M ^ 2 / (m * k)) (he : e = √(1 + 2 * E * M ^ 2 / (m * k ^ 2))) {I : Set ℝ}
    {x v : ℝ → E3} (h : KeplerMotion m k I x v) {A : E3}
    (hA : ∀ t ∈ I, rungeLenz m k (x t) (v t) = A)
    (hmom : ∀ t ∈ I, ‖angularMomentum m (x t) (v t)‖ = M)
    (hE : ∀ t ∈ I, 1 / 2 * m * ‖v t‖ ^ 2 + -k / ‖x t‖ = E) {t : ℝ} (ht : t ∈ I) :
    ⟪A, x t⟫_ℝ = M ^ 2 / m - k * ‖x t‖ ∧ ‖A‖ = k * e ∧
      (0 < e → p / (1 + e) ≤ ‖x t‖ ∧
        (‖x t‖ = p / (1 + e) ↔ InnerProductGeometry.angle A (x t) = 0) ∧
        0 < 1 + e * Real.cos (InnerProductGeometry.angle A (x t)) ∧
        ‖x t‖ = p / (1 + e * Real.cos (InnerProductGeometry.angle A (x t)))) := by
  have h0 := norm_pos_iff.mpr (h.ne t ht)
  have hC : m * ‖cross (x t) (v t)‖ ^ 2 = M ^ 2 / m := by
    rw [← hmom t ht, angularMomentum, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  have h1 : ⟪A, x t⟫_ℝ = M ^ 2 / m - k * ‖x t‖ := by
    rw [← hA t ht, inner_rungeLenz _ _ _ _ (h.ne t ht), hC]
  have h2 : ‖A‖ = k * e := by
    have h3 : ‖A‖ ^ 2 = k ^ 2 * (1 + 2 * E * M ^ 2 / (m * k ^ 2)) := by
      rw [← hA t ht, norm_sq_rungeLenz _ _ _ _ (h.ne t ht), hC, hE t ht]
      field_simp
    rw [← Real.sqrt_sq (norm_nonneg A), h3, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le, he]
  refine ⟨h1, h2, fun hepos => ?_⟩
  set φ := InnerProductGeometry.angle A (x t) with hφ
  have h3 : ‖x t‖ * (1 + e * Real.cos φ) = p := by
    have h4 := InnerProductGeometry.cos_angle_mul_norm_mul_norm A (x t)
    rw [← hφ, h1, h2] at h4
    rw [hp, eq_div_iff (by positivity)]
    field_simp at h4
    linear_combination h4
  have hp0 : 0 < p := by
    rw [hp]
    positivity
  have h5 : 0 < 1 + e * Real.cos φ := by
    by_contra hno
    rw [not_lt] at hno
    linarith [mul_nonpos_of_nonneg_of_nonpos h0.le hno]
  have h6 : 0 < 1 + e := by linarith
  refine ⟨?_, ?_, h5, by rw [eq_div_iff h5.ne', h3]⟩
  · rw [div_le_iff₀ h6, ← h3]
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    nlinarith [Real.cos_le_one φ]
  · rw [← InnerProductGeometry.cos_eq_one_iff_angle_eq_zero, ← hφ, eq_div_iff h6.ne', ← h3]
    constructor
    · intro h7
      have h8 := mul_left_cancel₀ h0.ne' h7
      have h9 : e * (Real.cos φ - 1) = 0 := by linarith
      linarith [(mul_eq_zero.mp h9).resolve_left hepos.ne']
    · intro h7
      rw [h7, mul_one]

/-! ### The orbits of the Kepler problem -/

/-- The equations of a Kepler motion in the axes along and across the Runge-Lenz vector: with
`X = x_1 cos θ₀ + x_2 sin θ₀` and `Y = x_2 cos θ₀ - x_1 sin θ₀`, the distance is `r = p - e X`,
and `X' = -(k/M) Y/r`, `Y' = (k/M)(e + X/r)`. -/
theorem kepler_frame {m k M E p e : ℝ} (hm : 0 < m) (hk : 0 < k) (hM : 0 < M)
    (hp : p = M ^ 2 / (m * k)) (he : e = √(1 + 2 * E * M ^ 2 / (m * k ^ 2))) {I : Set ℝ}
    (hI : IsOpen I) (hc : IsPreconnected I) (hne : I.Nonempty)
    {x v : ℝ → E3} (h : KeplerMotion m k I x v) (hmom : HasMoment m M I x v)
    (hE : ∀ t ∈ I, 1 / 2 * m * ‖v t‖ ^ 2 + -k / ‖x t‖ = E) :
    0 ≤ 1 + 2 * E * M ^ 2 / (m * k ^ 2) ∧ ∃ θ₀ : ℝ, ∀ t ∈ I,
      ‖x t‖ = p - e * (x t 0 * Real.cos θ₀ + x t 1 * Real.sin θ₀) ∧
      HasDerivAt (fun s => x s 0 * Real.cos θ₀ + x s 1 * Real.sin θ₀)
        (-(k / M) * ((x t 1 * Real.cos θ₀ - x t 0 * Real.sin θ₀) / ‖x t‖)) t ∧
      HasDerivAt (fun s => x s 1 * Real.cos θ₀ - x s 0 * Real.sin θ₀)
        (k / M * (e + (x t 0 * Real.cos θ₀ + x t 1 * Real.sin θ₀) / ‖x t‖)) t := by
  obtain ⟨t₀, h₀⟩ := hne
  have hL : ∀ t ∈ I, ‖angularMomentum m (x t) (v t)‖ = M := fun t ht => by
    rw [hmom t ht, ← Real.sqrt_sq (norm_nonneg _), norm_sq3]
    change √((0 : ℝ) ^ 2 + 0 ^ 2 + M ^ 2) = M
    rw [zero_pow two_ne_zero, zero_add, zero_add, Real.sqrt_sq hM.le]
  set A := rungeLenz m k (x t₀) (v t₀) with hAdef
  have hA : ∀ t ∈ I, rungeLenz m k (x t) (v t) = A := fun t ht =>
    (rungeLenz_constant hm hI hc h).1 t ht t₀ h₀
  have horb := fun t (ht : t ∈ I) => orbit_from_rungeLenz hm hk hM hp he h hA hL hE ht
  have hA2 : A 2 = 0 := by
    have h1 := (rungeLenz_constant hm hI hc h).2 t₀ h₀
    rw [hmom t₀ h₀, ← hAdef, inner3] at h1
    change A 0 * 0 + A 1 * 0 + A 2 * M = 0 at h1
    rw [mul_zero, mul_zero, zero_add, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right hM.ne'
  have hAn : √(A 0 ^ 2 + A 1 ^ 2) = k * e := by
    rw [← (horb t₀ h₀).2.1, ← Real.sqrt_sq (norm_nonneg A), norm_sq3, hA2]
    ring_nf
  refine ⟨?_, ?_⟩
  · have h1 := norm_sq_rungeLenz m k (x t₀) (v t₀) (h.ne t₀ h₀)
    have hC : m * ‖cross (x t₀) (v t₀)‖ ^ 2 = M ^ 2 / m := by
      rw [← hL t₀ h₀, angularMomentum, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp
    rw [hC, hE t₀ h₀] at h1
    have h2 : 1 + 2 * E * M ^ 2 / (m * k ^ 2)
        = ‖rungeLenz m k (x t₀) (v t₀)‖ ^ 2 / k ^ 2 := by
      rw [h1]
      field_simp
    rw [h2]
    positivity
  obtain ⟨θ₀, hc₀, hs₀⟩ := exists_polar (A 0) (A 1)
  rw [hAn] at hc₀ hs₀
  refine ⟨θ₀, fun t ht => ?_⟩
  have h0 := (norm_pos_iff.mpr (h.ne t ht)).ne'
  have hv1 : M * v t 1 = k * (e * Real.cos θ₀ + x t 0 / ‖x t‖) := by
    have h1 : A 0 = _ := congrArg (fun y : E3 => y 0) (hA t ht).symm
    rw [rungeLenz, hmom t ht] at h1
    change A 0 = (v t 1 * M - v t 2 * 0) - k * (‖x t‖⁻¹ * x t 0) at h1
    rw [div_eq_inv_mul]
    linear_combination hc₀ - h1
  have hv0 : M * v t 0 = -(k * (e * Real.sin θ₀ + x t 1 / ‖x t‖)) := by
    have h1 : A 1 = _ := congrArg (fun y : E3 => y 1) (hA t ht).symm
    rw [rungeLenz, hmom t ht] at h1
    change A 1 = (v t 2 * 0 - v t 0 * M) - k * (‖x t‖⁻¹ * x t 1) at h1
    rw [div_eq_inv_mul]
    linear_combination h1 - hs₀
  have hd0 := hasDerivAt3.mp (h.dx t ht) 0
  have hd1 := hasDerivAt3.mp (h.dx t ht) 1
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (horb t ht).1
    rw [inner3, hA2, hc₀, hs₀] at h1
    have h2 : k * p = M ^ 2 / m := by
      rw [hp]
      field_simp
    have h3 : k * ‖x t‖ = k * (p - e * (x t 0 * Real.cos θ₀ + x t 1 * Real.sin θ₀)) := by
      rw [mul_sub, h2]
      linear_combination h1
    exact mul_left_cancel₀ hk.ne' h3
  · refine ((hd0.mul_const (Real.cos θ₀)).add (hd1.mul_const (Real.sin θ₀))).congr_deriv ?_
    refine mul_left_cancel₀ hM.ne' ?_
    have h1 : M * (-(k / M) * ((x t 1 * Real.cos θ₀ - x t 0 * Real.sin θ₀) / ‖x t‖))
        = -k * ((x t 1 * Real.cos θ₀ - x t 0 * Real.sin θ₀) / ‖x t‖) := by field_simp
    rw [h1]
    linear_combination Real.cos θ₀ * hv0 + Real.sin θ₀ * hv1
  · refine ((hd1.mul_const (Real.cos θ₀)).sub (hd0.mul_const (Real.sin θ₀))).congr_deriv ?_
    refine mul_left_cancel₀ hM.ne' ?_
    have h1 : M * (k / M * (e + (x t 0 * Real.cos θ₀ + x t 1 * Real.sin θ₀) / ‖x t‖))
        = k * (e + (x t 0 * Real.cos θ₀ + x t 1 * Real.sin θ₀) / ‖x t‖) := by field_simp
    rw [h1]
    linear_combination Real.cos θ₀ * hv1 - Real.sin θ₀ * hv0
      + k * e * Real.sin_sq_add_cos_sq θ₀

/-- The kind of the conic `r = p - e X` with `r² = X² + Y²`, by the sign of the energy. -/
theorem conic_kind {m k M E p e : ℝ} (hm : 0 < m) (hk : 0 < k) (hM : 0 < M)
    (hp : p = M ^ 2 / (m * k)) (he : e = √(1 + 2 * E * M ^ 2 / (m * k ^ 2)))
    (h0 : 0 ≤ 1 + 2 * E * M ^ 2 / (m * k ^ 2)) :
    (E < 0 → e < 1 ∧ 0 < -k / (2 * E) ∧ p = -k / (2 * E) * (1 - e ^ 2) ∧
      ∀ X Y r : ℝ, r = p - e * X → r ^ 2 = X ^ 2 + Y ^ 2 →
        (X + -k / (2 * E) * e) ^ 2 / (-k / (2 * E)) ^ 2
          + Y ^ 2 / ((-k / (2 * E)) ^ 2 * (1 - e ^ 2)) = 1) ∧
    (E = 0 → e = 1 ∧
      ∀ X Y r : ℝ, r = p - e * X → r ^ 2 = X ^ 2 + Y ^ 2 → Y ^ 2 = p ^ 2 - 2 * p * X) ∧
    (0 < E → 1 < e ∧ p = k / (2 * E) * (e ^ 2 - 1) ∧
      ∀ X Y r : ℝ, 0 < r → r = p - e * X → r ^ 2 = X ^ 2 + Y ^ 2 → X < k / (2 * E) * e ∧
        (X - k / (2 * E) * e) ^ 2 / (k / (2 * E)) ^ 2
          - Y ^ 2 / ((k / (2 * E)) ^ 2 * (e ^ 2 - 1)) = 1) := by
  have he0 : 0 ≤ e := by
    rw [he]
    exact Real.sqrt_nonneg _
  have he2 : e ^ 2 = 1 + 2 * E * M ^ 2 / (m * k ^ 2) := by rw [he, Real.sq_sqrt h0]
  have hC : 0 < M ^ 2 / (m * k ^ 2) := by positivity
  have he2' : e ^ 2 = 1 + 2 * E * (M ^ 2 / (m * k ^ 2)) := by
    rw [he2]
    ring
  refine ⟨fun hE => ?_, fun hE => ?_, fun hE => ?_⟩
  · have h1 : e ^ 2 < 1 := by nlinarith
    have h2 : e < 1 := by nlinarith
    have ha : 0 < -k / (2 * E) := div_pos_of_neg_of_neg (by linarith) (by linarith)
    have h3 : p = -k / (2 * E) * (1 - e ^ 2) := by
      have := hE.ne
      rw [he2, hp]
      field_simp
      ring
    refine ⟨h2, ha, h3, fun X Y r hr hr2 => ?_⟩
    set a := -k / (2 * E)
    have h4 : 0 < 1 - e ^ 2 := by linarith
    have h5 : Y ^ 2 = (p - e * X) ^ 2 - X ^ 2 := by rw [← hr, hr2]; ring
    rw [h5, h3]
    field_simp
    ring
  · have h1 : e = 1 := by
      rw [he, hE]
      simp
    refine ⟨h1, fun X Y r hr hr2 => ?_⟩
    have h5 : Y ^ 2 = (p - e * X) ^ 2 - X ^ 2 := by rw [← hr, hr2]; ring
    rw [h5, h1]
    ring
  · have h1 : 1 < e ^ 2 := by nlinarith
    have h2 : 1 < e := by nlinarith
    have ha : 0 < k / (2 * E) := by positivity
    have h3 : p = k / (2 * E) * (e ^ 2 - 1) := by
      rw [he2, hp]
      field_simp
      ring
    refine ⟨h2, h3, fun X Y r hr0 hr hr2 => ⟨?_, ?_⟩⟩
    · set a := k / (2 * E)
      rw [h3] at hr
      by_contra hno
      rw [not_lt] at hno
      nlinarith [mul_le_mul_of_nonneg_left hno he0]
    · set a := k / (2 * E)
      have h4 : 0 < e ^ 2 - 1 := by linarith
      have h5 : Y ^ 2 = (p - e * X) ^ 2 - X ^ 2 := by rw [← hr, hr2]; ring
      rw [h5, h3]
      field_simp
      ring

/-- **Theorem (the orbits of the Kepler problem).** Let a motion of the Kepler problem have the
energy `E` and `M > 0`, and let `p = M²/(m k)` and `e = √(1 + 2 E M²/(m k²))`. Then for some angle
`θ₀` the orbit is the curve `r = p/(1 + e cos(θ - θ₀))`, where `1 + e cos(θ - θ₀) > 0`. It is a
conic with a focus at the center and the eccentricity `e`: a circle if `e = 0`, an ellipse if
`E < 0`, a parabola if `E = 0` and one branch of a hyperbola if `E > 0`. For `E < 0` the semi-major
axis is `a = -k/(2E)`, and `p = a(1 - e²)`. In Lean every point of the motion is on the curve, with
any polar angle `θ` of the motion, and the conics are given by their equations in the coordinates
`X = r cos(θ - θ₀)` and `Y = r sin(θ - θ₀)`.

Partial: That the motion covers the whole curve is left out. -/
@[book "thm:nwtn-kepler-orbit"]
theorem kepler_orbit {m k M E p e : ℝ} (hm : 0 < m) (hk : 0 < k) (hM : 0 < M)
    (hp : p = M ^ 2 / (m * k)) (he : e = √(1 + 2 * E * M ^ 2 / (m * k ^ 2))) {I : Set ℝ}
    (hI : IsOpen I) (hc : IsPreconnected I) (hne : I.Nonempty)
    {x v : ℝ → E3} (h : KeplerMotion m k I x v) (hmom : HasMoment m M I x v)
    (hE : ∀ t ∈ I, 1 / 2 * m * ‖v t‖ ^ 2 + -k / ‖x t‖ = E) {θ : ℝ → ℝ} (hθ : HasAngle I x θ) :
    ∃ θ₀ : ℝ, ∀ t ∈ I, ∀ X Y : ℝ, X = ‖x t‖ * Real.cos (θ t - θ₀) →
      Y = ‖x t‖ * Real.sin (θ t - θ₀) →
      0 < 1 + e * Real.cos (θ t - θ₀) ∧ ‖x t‖ = p / (1 + e * Real.cos (θ t - θ₀)) ∧
      (e = 0 → ‖x t‖ = p) ∧
      (E < 0 → e < 1 ∧ p = -k / (2 * E) * (1 - e ^ 2) ∧
        (X + -k / (2 * E) * e) ^ 2 / (-k / (2 * E)) ^ 2
          + Y ^ 2 / ((-k / (2 * E)) ^ 2 * (1 - e ^ 2)) = 1) ∧
      (E = 0 → e = 1 ∧ Y ^ 2 = p ^ 2 - 2 * p * X) ∧
      (0 < E → 1 < e ∧ X < k / (2 * E) * e ∧
        (X - k / (2 * E) * e) ^ 2 / (k / (2 * E)) ^ 2
          - Y ^ 2 / ((k / (2 * E)) ^ 2 * (e ^ 2 - 1)) = 1) := by
  obtain ⟨hpos, θ₀, hfr⟩ := kepler_frame hm hk hM hp he hI hc hne h hmom hE
  obtain ⟨k1, k2, k3⟩ := conic_kind hm hk hM hp he hpos
  refine ⟨θ₀, fun t ht X Y hX hY => ?_⟩
  have h0 := norm_pos_iff.mpr (h.ne t ht)
  have h1 : ‖x t‖ = p - e * X := by
    have h2 := (hfr t ht).1
    rw [hX, Real.cos_sub]
    have h3 : x t 0 * Real.cos θ₀ + x t 1 * Real.sin θ₀ = ‖x t‖ * (Real.cos (θ t) * Real.cos θ₀
        + Real.sin (θ t) * Real.sin θ₀) := by
      linear_combination Real.cos θ₀ * (hθ t ht).1 + Real.sin θ₀ * (hθ t ht).2.1
    rw [← h3]
    exact h2
  have h2 : ‖x t‖ ^ 2 = X ^ 2 + Y ^ 2 := by
    rw [hX, hY]
    linear_combination (-‖x t‖ ^ 2) * Real.sin_sq_add_cos_sq (θ t - θ₀)
  have h3 : ‖x t‖ * (1 + e * Real.cos (θ t - θ₀)) = p := by
    rw [hX] at h1
    linear_combination h1
  have hp0 : 0 < p := by
    rw [hp]
    positivity
  have h4 : 0 < 1 + e * Real.cos (θ t - θ₀) := by
    by_contra hno
    rw [not_lt] at hno
    linarith [mul_nonpos_of_nonneg_of_nonpos h0.le hno]
  refine ⟨h4, by rw [eq_div_iff h4.ne', h3], fun h5 => ?_, fun h5 => ?_, fun h5 => ?_,
    fun h5 => ?_⟩
  · rw [h1, h5, zero_mul, sub_zero]
  · obtain ⟨h6, -, h7, h8⟩ := k1 h5
    exact ⟨h6, h7, h8 X Y _ h1 h2⟩
  · obtain ⟨h6, h7⟩ := k2 h5
    exact ⟨h6, h7 X Y _ h1 h2⟩
  · obtain ⟨h6, -, h7⟩ := k3 h5
    exact ⟨h6, h7 X Y _ h0 h1 h2⟩

/-! ### Kepler's equation -/

/-- For `0 ≤ e < 1` the function `u - e sin u` is strictly increasing. -/
theorem strictMono_kepler {e : ℝ} (he : 0 ≤ e) (he' : e < 1) :
    StrictMono fun u : ℝ => u - e * Real.sin u := by
  refine strictMono_of_deriv_pos fun u => ?_
  have h1 : HasDerivAt (fun u : ℝ => u - e * Real.sin u) (1 - e * Real.cos u) u :=
    (hasDerivAt_id u).sub ((Real.hasDerivAt_sin u).const_mul e)
  rw [h1.deriv]
  nlinarith [Real.cos_le_one u, Real.neg_one_le_cos u]

/-- **Proposition (Kepler's equation has one solution).** Let `0 ≤ e < 1`. For each `ℓ ∈ ℝ` the
equation `u - e sin u = ℓ` has exactly one solution `u(ℓ)`. If `0 ≤ ℓ ≤ π`, then `0 ≤ u(ℓ) ≤ π`.
Also `u(-ℓ) = -u(ℓ)` and `u(ℓ + 2π) = u(ℓ) + 2π`. -/
@[book "prop:nwtn-kepler-unique"]
theorem kepler_unique {e : ℝ} (he : 0 ≤ e) (he' : e < 1) :
    (∀ l : ℝ, ∃! u : ℝ, u - e * Real.sin u = l) ∧
      ∀ u : ℝ → ℝ, (∀ l, u l - e * Real.sin (u l) = l) →
        (∀ l, 0 ≤ l → l ≤ Real.pi → 0 ≤ u l ∧ u l ≤ Real.pi) ∧ (∀ l, u (-l) = -u l) ∧
          ∀ l, u (l + 2 * Real.pi) = u l + 2 * Real.pi := by
  have hmono := strictMono_kepler he he'
  have hcont : Continuous fun u : ℝ => u - e * Real.sin u := by fun_prop
  have hle : ∀ u : ℝ, |e * Real.sin u| ≤ 1 := fun u => by
    rw [abs_mul, abs_of_nonneg he]
    nlinarith [Real.abs_sin_le_one u, abs_nonneg (Real.sin u)]
  have hsurj : Function.Surjective fun u : ℝ => u - e * Real.sin u := by
    refine hcont.surjective ?_ ?_
    · exact tendsto_atTop_mono (fun u => by
        simp only [id_eq]
        linarith [(abs_le.mp (hle u)).2])
        (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    · exact tendsto_atBot_mono (fun u => by
        simp only [id_eq]
        linarith [(abs_le.mp (hle u)).1])
        (tendsto_atBot_add_const_right atBot 1 tendsto_id)
  refine ⟨fun l => ?_, fun u hu => ⟨fun l h0 h1 => ⟨?_, ?_⟩, fun l => ?_, fun l => ?_⟩⟩
  · obtain ⟨u, hu⟩ := hsurj l
    exact ⟨u, hu, fun w hw => hmono.injective (hw.trans hu.symm)⟩
  · refine hmono.le_iff_le.mp ?_
    simp only [Real.sin_zero, hu]
    linarith
  · refine hmono.le_iff_le.mp ?_
    simp only [Real.sin_pi, hu]
    linarith
  · refine hmono.injective ?_
    simp only [hu, Real.sin_neg]
    linarith [hu l]
  · refine hmono.injective ?_
    simp only [hu, Real.sin_add_two_pi]
    linarith [hu l]

/-- The eccentric anomaly along an elliptic motion, in the axes of `kepler_frame`. -/
theorem exists_anomaly {m k M E a e n : ℝ} (hm : 0 < m) (hk : 0 < k) (hM : 0 < M) (hE0 : E < 0)
    (ha : a = -k / (2 * E)) (he : e = √(1 + 2 * E * M ^ 2 / (m * k ^ 2)))
    (hn : n = √(k / (m * a ^ 3))) {x v : ℝ → E3} (h : KeplerMotion m k univ x v)
    (hmom : HasMoment m M univ x v) (hE : ∀ t, 1 / 2 * m * ‖v t‖ ^ 2 + -k / ‖x t‖ = E) :
    0 ≤ e ∧ e < 1 ∧ 0 < a ∧ 0 < n ∧ ∃ (θ₀ t₀ : ℝ) (u : ℝ → ℝ), Continuous u ∧ u t₀ = 0 ∧ ∀ t,
      n * (t - t₀) = u t - e * Real.sin (u t) ∧ ‖x t‖ = a * (1 - e * Real.cos (u t)) ∧
      x t 0 * Real.cos θ₀ + x t 1 * Real.sin θ₀ = a * (Real.cos (u t) - e) ∧
      x t 1 * Real.cos θ₀ - x t 0 * Real.sin θ₀ = a * √(1 - e ^ 2) * Real.sin (u t) := by
  obtain ⟨hpos, θ₀, hfr⟩ := kepler_frame hm hk hM rfl he isOpen_univ isPreconnected_univ
    ⟨0, mem_univ 0⟩ h hmom fun t _ => hE t
  obtain ⟨he1, ha0, hp, -⟩ := (conic_kind hm hk hM rfl he hpos).1 hE0
  rw [← ha] at ha0 hp
  have he0 : 0 ≤ e := by
    rw [he]
    exact Real.sqrt_nonneg _
  have hq0 : 0 < 1 - e ^ 2 := by nlinarith
  set q := √(1 - e ^ 2) with hq
  have hqpos : 0 < q := Real.sqrt_pos.mpr hq0
  have hq2 : q ^ 2 = 1 - e ^ 2 := Real.sq_sqrt hq0.le
  rw [← hq2] at hp
  have hM2 : M ^ 2 = m * k * (a * q ^ 2) := by
    rw [← hp]
    field_simp
  have hnq : n = k * q / (M * a) := by
    rw [hn, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), ← sq, div_pow, mul_pow, mul_pow,
      hM2]
    field_simp
  have hn0 : 0 < n := by
    rw [hnq]
    positivity
  refine ⟨he0, he1, ha0, hn0, θ₀, ?_⟩
  have hr : ∀ t, 0 < ‖x t‖ := fun t => norm_pos_iff.mpr (h.ne t (mem_univ t))
  have hrot : ∀ t, ‖x t‖ ^ 2 = (x t 0 * Real.cos θ₀ + x t 1 * Real.sin θ₀) ^ 2
      + (x t 1 * Real.cos θ₀ - x t 0 * Real.sin θ₀) ^ 2 := fun t => by
    rw [norm_sq3, hmom.plane hM.ne' (mem_univ t)]
    linear_combination (-(x t 0 ^ 2 + x t 1 ^ 2)) * Real.sin_sq_add_cos_sq θ₀
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t =>
    (h.dx t (mem_univ t)).continuousAt
  have hωc : Continuous fun t => k * q / (M * ‖x t‖) :=
    continuous_const.div (continuous_const.mul hxc.norm) fun t => mul_ne_zero hM.ne' (hr t).ne'
  obtain ⟨w, hw1, hw2⟩ := exists_cos_sin
    (c := (x 0 0 * Real.cos θ₀ + x 0 1 * Real.sin θ₀) / a + e)
    (s := (x 0 1 * Real.cos θ₀ - x 0 0 * Real.sin θ₀) / (a * q)) (by
      have h1 := hrot 0
      rw [(hfr 0 (mem_univ 0)).1, hp] at h1
      field_simp
      linear_combination (-1) * h1 + (a ^ 2 * q ^ 2
        + (x 0 0 * Real.cos θ₀ + x 0 1 * Real.sin θ₀) ^ 2) * hq2)
  obtain ⟨u, -, hu⟩ := exists_angle isOpen_univ isPreconnected_univ
    (c := fun t => (x t 0 * Real.cos θ₀ + x t 1 * Real.sin θ₀) / a + e)
    (s := fun t => (x t 1 * Real.cos θ₀ - x t 0 * Real.sin θ₀) / (a * q)) hωc.continuousOn
    (fun t ht => by
      have h0 := (hr t).ne'
      refine (((hfr t ht).2.1.div_const a).add_const e).congr_deriv ?_
      field_simp)
    (fun t ht => by
      have h0 := (hr t).ne'
      refine ((hfr t ht).2.2.div_const (a * q)).congr_deriv ?_
      have h1 := (hfr t ht).1
      rw [hp] at h1
      field_simp
      linear_combination e * h1 - (x t 0 * Real.cos θ₀ + x t 1 * Real.sin θ₀) * hq2)
    (mem_univ 0) hw1 hw2
  have hX : ∀ t, x t 0 * Real.cos θ₀ + x t 1 * Real.sin θ₀ = a * (Real.cos (u t) - e) :=
    fun t => by
      rw [← (hu t (mem_univ t)).2.1]
      field_simp
      ring
  have hY : ∀ t, x t 1 * Real.cos θ₀ - x t 0 * Real.sin θ₀ = a * q * Real.sin (u t) :=
    fun t => by
      rw [← (hu t (mem_univ t)).2.2]
      field_simp
  have hR : ∀ t, ‖x t‖ = a * (1 - e * Real.cos (u t)) := fun t => by
    rw [(hfr t (mem_univ t)).1, hp, hX t]
    linear_combination a * hq2
  have hg : ∀ t ∈ (univ : Set ℝ), HasDerivAt (fun t => u t - e * Real.sin (u t)) n t :=
    fun t ht => by
      have h1 := (hu t ht).1
      refine (h1.sub (h1.sin.const_mul e)).congr_deriv ?_
      have h0 := hr t
      have h2 := hR t
      rw [hnq]
      field_simp
      linear_combination (-1 : ℝ) * h2
  have hlin : ∀ t, u t - e * Real.sin (u t) = u 0 - e * Real.sin (u 0) + t * n := fun t => by
    have h1 := eq_add_of_hasDerivAt_const isOpen_univ isPreconnected_univ hg (mem_univ 0)
      (mem_univ t)
    rwa [sub_zero, smul_eq_mul] at h1
  have hkep : ∀ t, n * (t - -(u 0 - e * Real.sin (u 0)) / n) = u t - e * Real.sin (u t) :=
    fun t => by
      rw [hlin t]
      field_simp
      ring
  refine ⟨-(u 0 - e * Real.sin (u 0)) / n, u, continuous_iff_continuousAt.mpr fun t =>
    (hu t (mem_univ t)).1.continuousAt, ?_, fun t => ⟨hkep t, hR t, hX t, hY t⟩⟩
  refine (strictMono_kepler he0 he1).injective ?_
  simp only [Real.sin_zero, mul_zero, sub_zero]
  rw [← hkep, sub_self, mul_zero]

/-- The period of an elliptic motion is `2π/n`. -/
theorem kepler_period {m k M E a e n : ℝ} (hm : 0 < m) (hk : 0 < k) (hM : 0 < M) (hE0 : E < 0)
    (ha : a = -k / (2 * E)) (he : e = √(1 + 2 * E * M ^ 2 / (m * k ^ 2)))
    (hn : n = √(k / (m * a ^ 3))) {x v : ℝ → E3} (h : KeplerMotion m k univ x v)
    (hmom : HasMoment m M univ x v) (hE : ∀ t, 1 / 2 * m * ‖v t‖ ^ 2 + -k / ‖x t‖ = E) :
    0 < 2 * Real.pi / n ∧ Function.Periodic x (2 * Real.pi / n) ∧
      ∀ P, 0 < P → Function.Periodic x P → 2 * Real.pi / n ≤ P := by
  obtain ⟨he0, he1, ha0, hn0, θ₀, t₀, u, -, hu0, hu⟩ := exists_anomaly hm hk hM hE0 ha he hn h
    hmom hE
  have hinj := (strictMono_kepler he0 he1).injective
  refine ⟨by positivity, fun t => ?_, fun P hP hper => ?_⟩
  · have h1 : u (t + 2 * Real.pi / n) = u t + 2 * Real.pi := by
      refine hinj ?_
      simp only [Real.sin_add_two_pi]
      have h2 : n * (2 * Real.pi / n) = 2 * Real.pi := by field_simp
      rw [← (hu _).1]
      linear_combination (hu t).1 + h2
    have hX := (hu (t + 2 * Real.pi / n)).2.2.1.trans (by rw [h1, Real.cos_add_two_pi])
      |>.trans (hu t).2.2.1.symm
    have hY := (hu (t + 2 * Real.pi / n)).2.2.2.trans (by rw [h1, Real.sin_add_two_pi])
      |>.trans (hu t).2.2.2.symm
    refine ext3 ?_ ?_ ?_
    · linear_combination Real.cos θ₀ * hX - Real.sin θ₀ * hY
        + (x t 0 - x (t + 2 * Real.pi / n) 0) * Real.sin_sq_add_cos_sq θ₀
    · linear_combination Real.sin θ₀ * hX + Real.cos θ₀ * hY
        + (x t 1 - x (t + 2 * Real.pi / n) 1) * Real.sin_sq_add_cos_sq θ₀
    · rw [hmom.plane hM.ne' (mem_univ _), hmom.plane hM.ne' (mem_univ _)]
  · have h1 := (hu (t₀ + P)).2.2.1
    rw [hper t₀, (hu t₀).2.2.1, hu0, Real.cos_zero] at h1
    have h2 : Real.cos (u (t₀ + P)) = 1 := by
      have := mul_left_cancel₀ ha0.ne' h1
      linarith
    obtain ⟨j, hj⟩ := (Real.cos_eq_one_iff _).mp h2
    have h3 := (hu (t₀ + P)).1
    have h4 : Real.sin (u (t₀ + P)) = 0 := by
      have := Real.sin_sq_add_cos_sq (u (t₀ + P))
      rw [h2] at this
      nlinarith
    rw [h4, mul_zero, sub_zero, add_sub_cancel_left, ← hj] at h3
    have hpi := Real.pi_pos
    have h5 : (0 : ℝ) < j := by
      by_contra hno
      rw [not_lt] at hno
      nlinarith [mul_pos hn0 hP]
    have h6 : (1 : ℝ) ≤ j := by exact_mod_cast (Int.cast_pos.mp h5 : (0 : ℤ) < j)
    rw [div_le_iff₀ hn0]
    nlinarith

/-- **Proposition (Kepler's equation).** Let `n = √(k/(m a³))`. Then along the motion
`n(t - t₀) = u - e sin u`, and the distance is `r = a(1 - e cos u)`. The period is `T = 2π/n`. In
Lean the eccentric anomaly `u` is a continuous function of the time with `u(t₀) = 0`, and the point
is at `(a(cos u - e), b sin u)` with `b = a√(1 - e²)` in axes that are turned by an angle `θ₀`. The
period is the least positive one. -/
@[book "prop:nwtn-kepler-equation"]
theorem kepler_equation {m k M E a e n : ℝ} (hm : 0 < m) (hk : 0 < k) (hM : 0 < M) (hE0 : E < 0)
    (ha : a = -k / (2 * E)) (he : e = √(1 + 2 * E * M ^ 2 / (m * k ^ 2)))
    (hn : n = √(k / (m * a ^ 3))) {x v : ℝ → E3} (h : KeplerMotion m k univ x v)
    (hmom : HasMoment m M univ x v) (hE : ∀ t, 1 / 2 * m * ‖v t‖ ^ 2 + -k / ‖x t‖ = E) :
    (∃ (θ₀ t₀ : ℝ) (u : ℝ → ℝ), Continuous u ∧ u t₀ = 0 ∧ ∀ t,
      n * (t - t₀) = u t - e * Real.sin (u t) ∧ ‖x t‖ = a * (1 - e * Real.cos (u t)) ∧
      x t 0 * Real.cos θ₀ + x t 1 * Real.sin θ₀ = a * (Real.cos (u t) - e) ∧
      x t 1 * Real.cos θ₀ - x t 0 * Real.sin θ₀ = a * √(1 - e ^ 2) * Real.sin (u t)) ∧
      Function.Periodic x (2 * Real.pi / n) ∧
      ∀ P, 0 < P → Function.Periodic x P → 2 * Real.pi / n ≤ P :=
  ⟨(exists_anomaly hm hk hM hE0 ha he hn h hmom hE).2.2.2.2,
    (kepler_period hm hk hM hE0 ha he hn h hmom hE).2⟩

/-- **Proposition (Kepler's third law).** An elliptic orbit with the semi-major axis `a` has the
period `T = 2π √(m a³/k)`. So `T² = 4π² a³/(G m₀)` around a fixed sun of mass `m₀`, and
`T² = 4π² a³/(G(m₁ + m₂))` for two bodies, with `a` from the relative orbit. In Lean `T` is the
least positive period. The two formulas for `T²` are the cases `k = G m₀ m` and `m = μ`,
`k = G m₁ m₂`. -/
@[book "prop:nwtn-third-law"]
theorem kepler_third_law {m k M E a : ℝ} (hm : 0 < m) (hk : 0 < k) (hM : 0 < M) (hE0 : E < 0)
    (ha : a = -k / (2 * E)) {x v : ℝ → E3} (h : KeplerMotion m k univ x v)
    (hmom : HasMoment m M univ x v) (hE : ∀ t, 1 / 2 * m * ‖v t‖ ^ 2 + -k / ‖x t‖ = E) :
    Function.Periodic x (2 * Real.pi * √(m * a ^ 3 / k)) ∧
      (∀ P, 0 < P → Function.Periodic x P → 2 * Real.pi * √(m * a ^ 3 / k) ≤ P) ∧
      (∀ G m₀ : ℝ, 0 < G → 0 < m₀ → k = G * m₀ * m →
        (2 * Real.pi * √(m * a ^ 3 / k)) ^ 2 = 4 * Real.pi ^ 2 * a ^ 3 / (G * m₀)) ∧
      ∀ G m₁ m₂ : ℝ, 0 < G → 0 < m₁ → 0 < m₂ → m = reducedMass m₁ m₂ → k = G * m₁ * m₂ →
        (2 * Real.pi * √(m * a ^ 3 / k)) ^ 2 = 4 * Real.pi ^ 2 * a ^ 3 / (G * (m₁ + m₂)) := by
  have ha0 : 0 < a := by
    rw [ha]
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have h1 := kepler_period hm hk hM hE0 ha rfl rfl h hmom hE
  have h2 : 2 * Real.pi / √(k / (m * a ^ 3)) = 2 * Real.pi * √(m * a ^ 3 / k) := by
    rw [div_eq_mul_inv, ← Real.sqrt_inv, inv_div]
  rw [h2] at h1
  have h3 : (2 * Real.pi * √(m * a ^ 3 / k)) ^ 2 = 4 * Real.pi ^ 2 * (m * a ^ 3 / k) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  refine ⟨h1.2.1, h1.2.2, fun G m₀ hG hm₀ hkG => ?_, fun G m₁ m₂ hG hm₁ hm₂ hμ hkG => ?_⟩
  · rw [h3, hkG]
    field_simp
  · rw [h3, hkG, hμ, reducedMass]
    field_simp

end Math3.C8
