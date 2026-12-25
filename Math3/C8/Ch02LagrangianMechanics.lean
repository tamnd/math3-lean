/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Math3.Core
import Math3.C8.Stability

/-!
# C8 Chapter 2: Lagrangian mechanics

The statements of Chapter 2 of C8 Classical Mechanics. The chapter starts from constraints and
d'Alembert's principle, finds Lagrange's equations, and moves them to a manifold. It proves the
conservation of the energy and studies turning frames and magnetic fields.

In Lean a Lagrangian in a chart is a function `L` of `(q, v, t)`, a point of `E × E × ℝ`, where the
space `E` has the coordinates `q`. The derivatives `∂L/∂q` and `∂L/∂v` are the linear forms `dq L`
and `dv L` on `E`. Their values on the basis vectors are the partial derivatives
`∂L/∂qⁱ` and `∂L/∂vⁱ`. So one equation of linear forms holds the `n` equations of Lagrange. The
statements on `TQ` are proved in a natural chart, as in the proofs of the book.

The book makes some of these statements for every manifold `Q`. Where Lean has only the case of an
open set of a vector space, the docstring says so, and the declaration has no `book` attribute.
-/

namespace Math3.C8

open Filter Set Topology
open scoped InnerProductSpace ContDiff Manifold

/-! ### Constraints -/

/-- **Definition (holonomic constraint).** Let `W ⊆ ℝᵈ` be open, let `g : W → ℝᵏ` be smooth, and
let `c` be a regular value of `g` with `g⁻¹(c)` not empty. The holonomic constraint given by `g` and
`c` is the condition `g(x(t)) = c` at every time. In Lean `ℝᵈ` is a real inner product space `V`,
and the condition on a curve is `HolonomicConstraint.Holds`. -/
@[book "def:lagm-holonomic-constraint"]
structure HolonomicConstraint (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (k : ℕ) where
  /-- The open set where `g` is defined. -/
  W : Set V
  isOpen_W : IsOpen W
  /-- The functions of the constraint. -/
  g : V → EuclideanSpace ℝ (Fin k)
  smooth : ContDiffOn ℝ ∞ g W
  /-- The regular value. -/
  c : EuclideanSpace ℝ (Fin k)
  regular : ∀ x ∈ W, g x = c → Function.Surjective (fderiv ℝ g x)
  nonempty : ∃ x ∈ W, g x = c

namespace HolonomicConstraint

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

/-- **Definition (configuration space).** The configuration space of the constraint is
`Q = g⁻¹(c)`. Its tangent spaces are `T_x Q = {v : ∇gⱼ(x) · v = 0 for all j}`, that is the kernel of
the derivative of `g`, see `HolonomicConstraint.tangent`. -/
@[book "def:lagm-configuration-space"]
def Q (C : HolonomicConstraint V k) : Set V := {x | x ∈ C.W ∧ C.g x = C.c}

/-- The tangent space `T_x Q` of the configuration space. -/
@[book "def:lagm-configuration-space"]
noncomputable def tangent (C : HolonomicConstraint V k) (x : V) : Submodule ℝ V :=
  (fderiv ℝ C.g x).ker

/-- The constraint holds along the curve `x` on the time interval `I`. -/
def Holds (C : HolonomicConstraint V k) (I : Set ℝ) (x : ℝ → V) : Prop := ∀ t ∈ I, x t ∈ C.Q

theorem differentiableAt (C : HolonomicConstraint V k) {x : V} (hx : x ∈ C.Q) :
    DifferentiableAt ℝ C.g x :=
  (C.smooth.contDiffAt (C.isOpen_W.mem_nhds hx.1)).differentiableAt (by simp)

/-- The tangent spaces have the dimension `n = d - k`, the number of degrees of freedom. -/
theorem finrank_tangent [FiniteDimensional ℝ V] (C : HolonomicConstraint V k) {x : V}
    (hx : x ∈ C.Q) : k + Module.finrank ℝ (C.tangent x) = Module.finrank ℝ V := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ C.g x).toLinearMap
  rw [LinearMap.range_eq_top.mpr (C.regular x hx.1 hx.2), finrank_top,
    finrank_euclideanSpace_fin] at h1
  exact h1

/-- **Definition (generalized coordinates).** Generalized coordinates of a system are the
coordinates `q` of a smooth chart of `Q`. The inverse of the chart is a map `x = X(q)`, and the
vectors `∂X/∂qⁱ` form a basis of `T_x Q`. In Lean the chart is given by the map `X` on an open set
of `ℝⁿ`: it is smooth and injective, maps open sets to open sets of `Q`, and its derivative is
injective with the range `T_x Q`. -/
@[book "def:lagm-generalized-coordinates"]
structure Coordinates (C : HolonomicConstraint V k) (n : ℕ) where
  /-- The open set of the coordinates. -/
  dom : Set (EuclideanSpace ℝ (Fin n))
  isOpen_dom : IsOpen dom
  /-- The position as a function of the coordinates. -/
  X : EuclideanSpace ℝ (Fin n) → V
  smooth : ContDiffOn ℝ ∞ X dom
  injOn : InjOn X dom
  image_open : ∀ U ⊆ dom, IsOpen U → ∃ O, IsOpen O ∧ X '' U = C.Q ∩ O
  injective_fderiv : ∀ q ∈ dom, Function.Injective (fderiv ℝ X q)
  range_fderiv : ∀ q ∈ dom, (fderiv ℝ X q).range = C.tangent (X q)

/-- **Definition (virtual displacement).** A virtual displacement at the position `x ∈ Q` is a
tangent vector `w ∈ T_x Q`. -/
@[book "def:lagm-virtual-displacement"]
def IsVirtualDisplacement (C : HolonomicConstraint V k) (x w : V) : Prop :=
  x ∈ C.Q ∧ w ∈ C.tangent x

end HolonomicConstraint

section Dalembert

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

/-- The constraint force `R(t) = m x''(t) - F(x(t), x'(t), t)` along a curve with the velocity `v`
and the acceleration `a`. The masses are a linear map `m` on `ℝᵈ`, for instance a diagonal
matrix. -/
@[book "def:lagm-ideal-constraint"]
def constraintForce (m : V →L[ℝ] V) (F : V × V × ℝ → V) (x v a : ℝ → V) (t : ℝ) : V :=
  m (a t) - F (x t, v t, t)

/-- **Definition (ideal constraint).** A curve `x(t)` in `Q` is a motion of the system with the
ideal constraint when the constraint force does no work on virtual displacements:
`R(t) · w = 0` for all `t` and all `w ∈ T_{x(t)} Q`. In Lean the curve has the velocity `v` and the
acceleration `a`. -/
@[book "def:lagm-ideal-constraint"]
def IsIdealMotion (C : HolonomicConstraint V k) (m : V →L[ℝ] V) (F : V × V × ℝ → V) (I : Set ℝ)
    (x v a : ℝ → V) : Prop :=
  (∀ t ∈ I, x t ∈ C.Q ∧ HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t) ∧
    ∀ t ∈ I, ∀ w ∈ C.tangent (x t), ⟪constraintForce m F x v a t, w⟫_ℝ = 0

/-- **Theorem (d'Alembert's principle).** For a smooth curve in `Q` the following are equivalent:
1. the curve is a motion of the system with the ideal constraint; 2. at every time
`(m x'' - F) · w = 0` for every virtual displacement `w`; 3. at every time, in a chart at `x(t)`
with the inverse `X`, the `n` equations `(m x'' - F) · ∂X/∂qⁱ = 0` hold. In Lean the charts `K t`
with `X(q(t)) = x(t)` are given. -/
@[book "thm:lagm-dalembert"]
theorem dalembert (C : HolonomicConstraint V k) (m : V →L[ℝ] V) (F : V × V × ℝ → V) {I : Set ℝ}
    {x v a : ℝ → V} (h : ∀ t ∈ I, x t ∈ C.Q ∧ HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t) {n : ℕ}
    (K : ℝ → C.Coordinates n) (q : ℝ → EuclideanSpace ℝ (Fin n))
    (hK : ∀ t ∈ I, q t ∈ (K t).dom ∧ (K t).X (q t) = x t) :
    List.TFAE [IsIdealMotion C m F I x v a,
      ∀ t ∈ I, ∀ w, C.IsVirtualDisplacement (x t) w → ⟪m (a t) - F (x t, v t, t), w⟫_ℝ = 0,
      ∀ t ∈ I, ∀ i, ⟪m (a t) - F (x t, v t, t),
        fderiv ℝ (K t).X (q t) (EuclideanSpace.single i 1)⟫_ℝ = 0] := by
  tfae_have 1 → 2 := fun h1 t ht w hw => h1.2 t ht w hw.2
  tfae_have 2 → 1 := fun h2 => ⟨h, fun t ht w hw => h2 t ht w ⟨(h t ht).1, hw⟩⟩
  tfae_have 2 → 3 := fun h2 t ht i => by
    refine h2 t ht _ ⟨(h t ht).1, ?_⟩
    rw [← (hK t ht).2, ← (K t).range_fderiv _ (hK t ht).1]
    exact ⟨_, rfl⟩
  tfae_have 3 → 2 := fun h3 t ht w hw => by
    have h4 := hw.2
    rw [← (hK t ht).2, ← (K t).range_fderiv _ (hK t ht).1] at h4
    obtain ⟨y, rfl⟩ := h4
    change ⟪_, fderiv ℝ (K t).X (q t) y⟫_ℝ = 0
    have h5 : y = ∑ i, y i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    rw [h5, map_sum, inner_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, inner_smul_right, h3 t ht i, mul_zero]
  tfae_finish

/-- **Proposition (the constraint force by multipliers).** Along a motion with the ideal constraint
there are at each time unique numbers `λ₁, …, λₖ` with `m x'' - F = λ₁ ∇g₁(x) + … + λₖ ∇gₖ(x)`.
They solve the linear system
`∑ⱼ (∇gᵢ · m⁻¹ ∇gⱼ) λⱼ = -x' · D²gᵢ(x) x' - ∇gᵢ · m⁻¹ F`, and the matrix of this system is positive
definite. In Lean the masses are a symmetric positive map `m`, and `I` is open. -/
@[book "prop:lagm-constraint-force"]
theorem constraint_force_multipliers [FiniteDimensional ℝ V] (C : HolonomicConstraint V k)
    (m : V ≃L[ℝ] V) (hsym : ∀ y z, ⟪m y, z⟫_ℝ = ⟪y, m z⟫_ℝ) (hpos : ∀ y, y ≠ 0 → 0 < ⟪y, m y⟫_ℝ)
    (F : V × V × ℝ → V) {I : Set ℝ} (hI : IsOpen I) {x v a : ℝ → V}
    (h : IsIdealMotion C m F I x v a) {t : ℝ} (ht : t ∈ I) :
    (∃! l : Fin k → ℝ, m (a t) - F (x t, v t, t)
      = ∑ j, l j • gradient (fun y => C.g y j) (x t)) ∧
    (∀ l : Fin k → ℝ, m (a t) - F (x t, v t, t)
        = ∑ j, l j • gradient (fun y => C.g y j) (x t) → ∀ i,
      ∑ j, ⟪gradient (fun y => C.g y i) (x t), m.symm (gradient (fun y => C.g y j) (x t))⟫_ℝ * l j
        = -(fderiv ℝ (fderiv ℝ C.g) (x t) (v t) (v t)) i
          - ⟪gradient (fun y => C.g y i) (x t), m.symm (F (x t, v t, t))⟫_ℝ) ∧
    (∀ i j, ⟪gradient (fun y => C.g y i) (x t), m.symm (gradient (fun y => C.g y j) (x t))⟫_ℝ
      = ⟪gradient (fun y => C.g y j) (x t), m.symm (gradient (fun y => C.g y i) (x t))⟫_ℝ) ∧
    ∀ z : Fin k → ℝ, z ≠ 0 → 0 < ∑ i, ∑ j, z i * z j *
      ⟪gradient (fun y => C.g y i) (x t), m.symm (gradient (fun y => C.g y j) (x t))⟫_ℝ := by
  have hQ := (h.1 t ht).1
  set D := fderiv ℝ C.g (x t) with hD
  set G : Fin k → V := fun j => gradient (fun y => C.g y j) (x t) with hG
  have hgrad : ∀ j w, ⟪G j, w⟫_ℝ = D w j := fun j w => by
    have h1 : HasFDerivAt (fun y => C.g y j) ((EuclideanSpace.proj j).comp D) (x t) :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).hasFDerivAt.comp (x t)
        (C.differentiableAt hQ).hasFDerivAt
    change ⟪(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (fun y => C.g y j) (x t)), w⟫_ℝ = _
    rw [h1.fderiv, InnerProductSpace.toDual_symm_apply]
    rfl
  have hadj : ∀ l : Fin k → ℝ, ContinuousLinearMap.adjoint D (WithLp.toLp 2 l)
      = ∑ j, l j • G j := fun l => by
    refine ext_inner_right ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, sum_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, hgrad]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hsurj : Function.Surjective D := C.regular _ hQ.1 hQ.2
  have hinj : ∀ l : Fin k → ℝ, ∑ j, l j • G j = 0 → l = 0 := fun l hl => by
    obtain ⟨w, hw⟩ := hsurj (WithLp.toLp 2 l)
    have h1 : ⟪ContinuousLinearMap.adjoint D (WithLp.toLp 2 l), w⟫_ℝ = 0 := by
      rw [hadj, hl, inner_zero_left]
    rw [ContinuousLinearMap.adjoint_inner_left, hw, inner_self_eq_zero] at h1
    funext j
    exact congrArg (fun y : EuclideanSpace ℝ (Fin k) => y j) h1
  have hms : ∀ y z, ⟪y, m.symm z⟫_ℝ = ⟪m.symm y, z⟫_ℝ := fun y z => by
    conv_lhs => rw [← m.apply_symm_apply y]
    rw [hsym, m.apply_symm_apply]
  refine ⟨?_, fun l hl i => ?_, fun i j => ?_, fun z hz => ?_⟩
  · have h1 : m (a t) - F (x t, v t, t) ∈ D.kerᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [real_inner_comm]
      exact h.2 t ht w hw
    rw [ContinuousLinearMap.orthogonal_ker,
      IsClosed.submodule_topologicalClosure_eq (Submodule.isClosed_of_finiteDimensional _)] at h1
    obtain ⟨l, hl⟩ := h1
    have hl' : m (a t) - F (x t, v t, t) = ∑ j, l j • G j := by
      rw [← hl]
      exact hadj l.ofLp
    refine ⟨l.ofLp, hl', fun l' h2 => ?_⟩
    have h3 := hinj (fun j => l' j - l j) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← hl', ← h2, sub_self])
    funext j
    exact sub_eq_zero.mp (congrFun h3 j)
  · have h1 : ∀ s ∈ I, fderiv ℝ C.g (x s) (v s) = 0 := fun s hs => by
      have h2 := (C.differentiableAt (h.1 s hs).1).hasFDerivAt.comp_hasDerivAt s (h.1 s hs).2.1
      have h3 : (C.g ∘ x) =ᶠ[𝓝 s] fun _ => C.c := by
        filter_upwards [hI.mem_nhds hs] with r hr using (h.1 r hr).1.2
      exact h2.unique ((hasDerivAt_const s C.c).congr_of_eventuallyEq h3)
    have h2 : HasFDerivAt (fderiv ℝ C.g) (fderiv ℝ (fderiv ℝ C.g) (x t)) (x t) := by
      have h3 := C.smooth.contDiffAt (C.isOpen_W.mem_nhds hQ.1)
      exact ((h3.fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)).hasFDerivAt
    have h3 := (h2.comp_hasDerivAt t (h.1 t ht).2.1).clm_apply (h.1 t ht).2.2
    have h4 : fderiv ℝ (fderiv ℝ C.g) (x t) (v t) (v t) + D (a t) = 0 := by
      refine h3.unique ((hasDerivAt_const t (0 : _)).congr_of_eventuallyEq ?_)
      filter_upwards [hI.mem_nhds ht] with r hr using h1 r hr
    have h5 : a t = m.symm (F (x t, v t, t)) + ∑ j, l j • m.symm (G j) := by
      have h6 : m (a t) = F (x t, v t, t) + ∑ j, l j • G j := by
        rw [← hl]
        abel
      rw [← m.symm_apply_apply (a t), h6, map_add, map_sum]
      simp only [map_smul]
    have h7 := congrArg (fun y : EuclideanSpace ℝ (Fin k) => y i) h4
    change (fderiv ℝ (fderiv ℝ C.g) (x t) (v t) (v t)) i + D (a t) i = 0 at h7
    rw [← hgrad, h5, inner_add_right, inner_sum] at h7
    simp only [inner_smul_right] at h7
    rw [Finset.sum_congr rfl fun j _ => mul_comm _ (l j)]
    linear_combination h7
  · rw [hms, real_inner_comm]
  · have h1 : ∑ i, z i • G i ≠ 0 := fun h0 => hz (hinj z h0)
    have h2 : m.symm (∑ i, z i • G i) ≠ 0 := fun h0 => h1 (by
      rw [← m.apply_symm_apply (∑ i, z i • G i), h0, map_zero])
    have h3 := hpos _ h2
    rw [m.apply_symm_apply, ← hms, sum_inner] at h3
    refine h3.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [real_inner_smul_left, map_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, inner_smul_right]
    ring

end Dalembert

/-! ### Lagrange's expression in a chart -/

section Lagrange

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The derivative `∂L/∂q` of a function of `(q, v, t)`, a linear form on `E`. -/
noncomputable def dq (L : E × E × ℝ → ℝ) (z : E × E × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ L z).comp (ContinuousLinearMap.inl ℝ E (E × ℝ))

/-- The derivative `∂L/∂v` of a function of `(q, v, t)`, a linear form on `E`. -/
noncomputable def dv (L : E × E × ℝ → ℝ) (z : E × E × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ L z).comp ((ContinuousLinearMap.inr ℝ E (E × ℝ)).comp (ContinuousLinearMap.inl ℝ E ℝ))

/-- The derivative `∂L/∂t` of a function of `(q, v, t)`. -/
noncomputable def dt (L : E × E × ℝ → ℝ) (z : E × E × ℝ) : ℝ := fderiv ℝ L z (0, 0, 1)

theorem dq_apply (L : E × E × ℝ → ℝ) (z : E × E × ℝ) (w : E) :
    dq L z w = fderiv ℝ L z (w, 0, 0) := rfl

theorem dv_apply (L : E × E × ℝ → ℝ) (z : E × E × ℝ) (w : E) :
    dv L z w = fderiv ℝ L z (0, w, 0) := rfl

theorem fderiv_split (L : E × E × ℝ → ℝ) (z : E × E × ℝ) (y w : E) (r : ℝ) :
    fderiv ℝ L z (y, w, r) = dq L z y + dv L z w + r * dt L z := by
  have h : ((y, w, r) : E × E × ℝ) = (y, 0, 0) + (0, w, 0) + r • ((0, 0, 1) : E × E × ℝ) := by
    simp
  rw [h, map_add, map_add, map_smul, dq_apply, dv_apply, dt, smul_eq_mul]

theorem dq_eq {L : E × E × ℝ → ℝ} {q v : E} {t : ℝ} (hL : DifferentiableAt ℝ L (q, v, t))
    {A : E →L[ℝ] ℝ} (hA : HasFDerivAt (fun y => L (y, v, t)) A q) : dq L (q, v, t) = A := by
  refine HasFDerivAt.unique ?_ hA
  exact hL.hasFDerivAt.comp q (hasFDerivAt_prodMk_left q (v, t))

theorem dv_eq {L : E × E × ℝ → ℝ} {q v : E} {t : ℝ} (hL : DifferentiableAt ℝ L (q, v, t))
    {A : E →L[ℝ] ℝ} (hA : HasFDerivAt (fun w => L (q, w, t)) A v) : dv L (q, v, t) = A := by
  refine HasFDerivAt.unique ?_ hA
  exact hL.hasFDerivAt.comp v
    ((hasFDerivAt_prodMk_right q (v, t)).comp v (hasFDerivAt_prodMk_left v t))

/-- The expression `d/dt ∂L/∂v - ∂L/∂q` along a curve `q` with the velocity `v`, a linear form
on `E`. -/
noncomputable def lagrangeExpr (L : E × E × ℝ → ℝ) (q v : ℝ → E) (t : ℝ) : E →L[ℝ] ℝ :=
  deriv (fun s => dv L (q s, v s, s)) t - dq L (q t, v t, t)

/-- The curve `q` with the velocity `v` is a motion of the Lagrangian `L` on `I`: it has an
acceleration, and it satisfies Lagrange's equations `d/dt ∂L/∂v = ∂L/∂q`. -/
def IsMotion (L : E × E × ℝ → ℝ) (I : Set ℝ) (q v : ℝ → E) : Prop :=
  ∀ t ∈ I, HasDerivAt q (v t) t ∧ DifferentiableAt ℝ v t ∧
    HasDerivAt (fun s => dv L (q s, v s, s)) (dq L (q t, v t, t)) t

theorem differentiableAt_dv {L : E × E × ℝ → ℝ} {z : E × E × ℝ} (hL : ContDiffAt ℝ 2 L z) :
    DifferentiableAt ℝ (dv L) z :=
  ((hL.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_comp
    (differentiableAt_const _)

theorem hasDerivAt_state {q v : ℝ → E} {q' v' : E} {t : ℝ} (hq : HasDerivAt q q' t)
    (hv : HasDerivAt v v' t) : HasDerivAt (fun s => (q s, v s, s)) (q', v', (1 : ℝ)) t :=
  hq.prodMk (hv.prodMk (hasDerivAt_id t))

theorem differentiableAt_dv_curve {L : E × E × ℝ → ℝ} {q v : ℝ → E} {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (q t, v t, t)) (hq : DifferentiableAt ℝ q t)
    (hv : DifferentiableAt ℝ v t) : DifferentiableAt ℝ (fun s => dv L (q s, v s, s)) t :=
  DifferentiableAt.comp t (g := dv L) (f := fun s => (q s, v s, s)) (differentiableAt_dv hL)
    (hasDerivAt_state hq.hasDerivAt hv.hasDerivAt).differentiableAt

/-- For a Lagrangian and a curve of class `C²`, Lagrange's equations say that the expression
`d/dt ∂L/∂v - ∂L/∂q` is `0`. -/
theorem isMotion_iff {L : E × E × ℝ → ℝ} {I : Set ℝ} {q v a : ℝ → E}
    (hL : ∀ t ∈ I, ContDiffAt ℝ 2 L (q t, v t, t)) (hq : ∀ t ∈ I, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ I, HasDerivAt v (a t) t) :
    IsMotion L I q v ↔ ∀ t ∈ I, lagrangeExpr L q v t = 0 := by
  refine forall₂_congr fun t ht => ?_
  have h1 := differentiableAt_dv_curve (hL t ht) (hq t ht).differentiableAt
    (hv t ht).differentiableAt
  rw [lagrangeExpr, sub_eq_zero]
  constructor
  · exact fun h => h.2.2.deriv
  · exact fun h => ⟨hq t ht, (hv t ht).differentiableAt, h ▸ h1.hasDerivAt⟩

/-- The motion depends only on the values of `L` close to the curve. -/
theorem lagrangeExpr_congr {L L' : E × E × ℝ → ℝ} {q v : ℝ → E} {t : ℝ}
    (hc : ContinuousAt (fun s => (q s, v s, s)) t) (h : L =ᶠ[𝓝 (q t, v t, t)] L') :
    lagrangeExpr L q v t = lagrangeExpr L' q v t := by
  have h1 : fderiv ℝ L =ᶠ[𝓝 (q t, v t, t)] fderiv ℝ L' := h.fderiv
  have h2 : (fun s => dv L (q s, v s, s)) =ᶠ[𝓝 t] fun s => dv L' (q s, v s, s) := by
    filter_upwards [hc.eventually h1] with s hs
    rw [dv, dv, hs]
  rw [lagrangeExpr, lagrangeExpr, h2.deriv_eq, dq, dq, h1.eq_of_nhds]

/-! ### A change of coordinates that depends on the time -/

/-- The map `(q, v, t) ↦ (τ(q, t), Dτ(q, t)(v, 1), t)` that belongs to a change of coordinates
`τ`. Its second entry is the velocity `V(q, v, t) = ∑ vⁱ ∂τ/∂qⁱ + ∂τ/∂t` of the image. -/
noncomputable def push (τ : E × ℝ → F) (z : E × E × ℝ) : F × F × ℝ :=
  (τ (z.1, z.2.2), fderiv ℝ τ (z.1, z.2.2) (z.2.1, 1), z.2.2)

theorem fderiv_push {τ : E × ℝ → F} {q v : E} {t : ℝ} (hτ : ContDiffAt ℝ 2 τ (q, t)) :
    DifferentiableAt ℝ (push τ) (q, v, t) ∧ ∀ y w : E,
      fderiv ℝ (push τ) (q, v, t) (y, w, 0) = (fderiv ℝ τ (q, t) (y, 0),
        fderiv ℝ τ (q, t) (w, 0) + fderiv ℝ (fderiv ℝ τ) (q, t) (y, 0) (v, 1), 0) := by
  have h1 : HasFDerivAt τ (fderiv ℝ τ (q, t)) (q, t) := (hτ.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) (q, t)) (q, t) :=
    ((hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun z : E × E × ℝ => (z.1, z.2.2))
      ((ContinuousLinearMap.fst ℝ E (E × ℝ)).prod
        ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ)))) (q, v, t) :=
    ContinuousLinearMap.hasFDerivAt ((ContinuousLinearMap.fst ℝ E (E × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))))
  have h4 : HasFDerivAt (fun z : E × E × ℝ => (z.2.1, (1 : ℝ)))
      (((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))).prod 0)
      (q, v, t) :=
    (ContinuousLinearMap.hasFDerivAt ((ContinuousLinearMap.fst ℝ E ℝ).comp
      (ContinuousLinearMap.snd ℝ E (E × ℝ)))).prodMk (hasFDerivAt_const _ _)
  have h5 : HasFDerivAt (fun z : E × E × ℝ => z.2.2)
      ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))) (q, v, t) :=
    ContinuousLinearMap.hasFDerivAt
      ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ)))
  have h6 := (HasFDerivAt.comp (q, v, t) (g := τ) h1 h3).prodMk
    (((HasFDerivAt.comp (q, v, t) (g := fderiv ℝ τ) h2 h3).clm_apply h4).prodMk h5)
  refine ⟨h6.differentiableAt, fun y w => ?_⟩
  have h7 : fderiv ℝ (push τ) (q, v, t) = _ := h6.fderiv
  rw [h7]
  rfl

theorem dv_comp_push {L : F × F × ℝ → ℝ} {τ : E × ℝ → F} {q v : E} {t : ℝ}
    (hτ : ContDiffAt ℝ 2 τ (q, t)) (hL : DifferentiableAt ℝ L (push τ (q, v, t))) :
    dv (fun z => L (push τ z)) (q, v, t) = (dv L (push τ (q, v, t))).comp
      ((fderiv ℝ τ (q, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) := by
  obtain ⟨h1, h2⟩ := fderiv_push (v := v) hτ
  ext w
  have h3 : fderiv ℝ (fun z => L (push τ z)) (q, v, t) = _ := fderiv_comp (q, v, t) hL h1
  rw [dv_apply, h3, ContinuousLinearMap.comp_apply, h2 0 w]
  change _ = dv L (push τ (q, v, t)) (fderiv ℝ τ (q, t) (w, 0))
  have h4 : ((0 : E), (0 : ℝ)) = 0 := rfl
  rw [dv_apply, h4, map_zero, map_zero, zero_apply, add_zero]

theorem dq_comp_push {L : F × F × ℝ → ℝ} {τ : E × ℝ → F} {q v : E} {t : ℝ}
    (hτ : ContDiffAt ℝ 2 τ (q, t)) (hL : DifferentiableAt ℝ L (push τ (q, v, t))) (w : E) :
    dq (fun z => L (push τ z)) (q, v, t) w = dq L (push τ (q, v, t)) (fderiv ℝ τ (q, t) (w, 0))
      + dv L (push τ (q, v, t)) (fderiv ℝ (fderiv ℝ τ) (q, t) (v, 1) (w, 0)) := by
  obtain ⟨h1, h2⟩ := fderiv_push (v := v) hτ
  have h3 : fderiv ℝ (fun z => L (push τ z)) (q, v, t) = _ := fderiv_comp (q, v, t) hL h1
  have h4 : ((0 : E), (0 : ℝ)) = 0 := rfl
  rw [dq_apply, h3, ContinuousLinearMap.comp_apply, h2 w 0, fderiv_split, h4, map_zero, zero_add,
    zero_mul, add_zero, (hτ.isSymmSndFDerivAt (by simp)) (w, 0) (v, 1)]

/-- The velocity of the image of a curve. -/
theorem hasDerivAt_image {τ : E × ℝ → F} {q : ℝ → E} {q' : E} {t : ℝ}
    (hτ : DifferentiableAt ℝ τ (q t, t)) (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s => τ (q s, s)) (fderiv ℝ τ (q t, t) (q', 1)) t :=
  HasFDerivAt.comp_hasDerivAt t (f := fun s => (q s, s)) hτ.hasFDerivAt
    (hq.prodMk (hasDerivAt_id t))

/-- Lagrange's expression after a change of coordinates `τ(q, t)` that depends on the time. If
`L(q, v, t) = L̃(τ(q, t), V(q, v, t), t)`, then the expression of `L` along a curve is the
expression of `L̃` along the image of the curve, taken after the derivative of `τ` in `q`. -/
theorem lagrangeExpr_comp_push {L : F × F × ℝ → ℝ} {τ : E × ℝ → F} {q v : ℝ → E} {a : E} {t : ℝ}
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t) (hτ : ContDiffAt ℝ 2 τ (q t, t))
    (hL : ContDiffAt ℝ 2 L (push τ (q t, v t, t))) :
    lagrangeExpr (fun z => L (push τ z)) q v t
      = (lagrangeExpr L (fun s => τ (q s, s)) (fun s => fderiv ℝ τ (q s, s) (v s, 1)) t).comp
        ((fderiv ℝ τ (q t, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) := by
  have hz := hasDerivAt_state hq hv
  have hpt : HasDerivAt (fun s => (q s, s)) (v t, (1 : ℝ)) t := hq.prodMk (hasDerivAt_id t)
  have hP1 : DifferentiableAt ℝ (fun s => push τ (q s, v s, s)) t :=
    DifferentiableAt.comp t (g := push τ) (f := fun s => (q s, v s, s)) (fderiv_push hτ).1
      hz.differentiableAt
  have hP : HasDerivAt (fun s => dv L (push τ (q s, v s, s)))
      (deriv (fun s => dv L (push τ (q s, v s, s))) t) t :=
    (DifferentiableAt.comp t (g := dv L) (f := fun s => push τ (q s, v s, s))
      (differentiableAt_dv hL) hP1).hasDerivAt
  have hD : HasDerivAt (fun s => fderiv ℝ τ (q s, s))
      (fderiv ℝ (fderiv ℝ τ) (q t, t) (v t, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t (f := fun s => (q s, s))
      ((hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt hpt
  have hD' := hD.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inl ℝ E ℝ))
  have hev : (fun s => dv (fun z => L (push τ z)) (q s, v s, s)) =ᶠ[𝓝 t] fun s =>
      (dv L (push τ (q s, v s, s))).comp ((fderiv ℝ τ (q s, s)).comp
        (ContinuousLinearMap.inl ℝ E ℝ)) := by
    filter_upwards [hpt.continuousAt.eventually (hτ.eventually (by simp)),
      hP1.continuousAt.eventually (hL.eventually (by simp))] with s h1 h2
    exact dv_comp_push h1 (h2.differentiableAt (by simp))
  have h1 := (hP.clm_comp hD').congr_of_eventuallyEq hev
  ext w
  rw [lagrangeExpr, h1.deriv, sub_apply, add_apply, ContinuousLinearMap.comp_zero, add_zero,
    dq_comp_push hτ (hL.differentiableAt (by simp))]
  change deriv (fun s => dv L (push τ (q s, v s, s))) t (fderiv ℝ τ (q t, t) (w, 0))
      + dv L (push τ (q t, v t, t)) (fderiv ℝ (fderiv ℝ τ) (q t, t) (v t, 1) (w, 0)) - _
    = deriv (fun s => dv L (push τ (q s, v s, s))) t (fderiv ℝ τ (q t, t) (w, 0))
      - dq L (push τ (q t, v t, t)) (fderiv ℝ τ (q t, t) (w, 0))
  ring

end Lagrange

/-! ### Lagrangians of the second degree in the velocity -/

section Mech

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

theorem contDiffAt_push {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : E × ℝ → F}
    {z : E × E × ℝ} (hτ : ContDiffAt ℝ 3 τ (z.1, z.2.2)) : ContDiffAt ℝ 2 (push τ) z := by
  have h1 : ContDiffAt ℝ 2 (fun z : E × E × ℝ => (z.1, z.2.2)) z :=
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun z : E × E × ℝ => (z.2.1, (1 : ℝ))) z :=
    ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const).contDiffAt
  have h3 : ContDiffAt ℝ 2 (fun z : E × E × ℝ => z.2.2) z :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have h4 := ContDiffAt.comp z (g := τ) (hτ.of_le (by norm_num)) h1
  have h5 := ContDiffAt.comp z (g := fderiv ℝ τ) (hτ.fderiv_right (m := 2) (by norm_num)) h1
  exact h4.prodMk ((h5.clm_apply h2).prodMk h3)

/-- The Lagrangian `½ G(q)(v, v) + b(q, t)(v) - U(q, t)` in a chart. All Lagrangians of the
chapter have this form: `G` is the metric of the kinetic energy, `b` is a linear form, and `U` is a
potential. -/
noncomputable def mechL (G : E → E →L[ℝ] E →L[ℝ] ℝ) (b : E × ℝ → E →L[ℝ] ℝ) (U : E × ℝ → ℝ)
    (z : E × E × ℝ) : ℝ :=
  1 / 2 * G z.1 z.2.1 z.2.1 + b (z.1, z.2.2) z.2.1 - U (z.1, z.2.2)

/-- Lagrange's expression of `mechL G b U` at the state `(q, v, t)` with the acceleration `a`,
evaluated on the vector `w`. -/
noncomputable def mechEL (G : E → E →L[ℝ] E →L[ℝ] ℝ) (b : E × ℝ → E →L[ℝ] ℝ) (U : E × ℝ → ℝ)
    (q v a : E) (t : ℝ) (w : E) : ℝ :=
  G q a w + fderiv ℝ G q v v w + fderiv ℝ b (q, t) (v, 1) w - 1 / 2 * fderiv ℝ G q w v v
    - fderiv ℝ b (q, t) (w, 0) v + fderiv ℝ U (q, t) (w, 0)

variable {G : E → E →L[ℝ] E →L[ℝ] ℝ} {b : E × ℝ → E →L[ℝ] ℝ} {U : E × ℝ → ℝ}

theorem hasFDerivAt_mechL {q v : E} {t : ℝ} (hG : DifferentiableAt ℝ G q)
    (hb : DifferentiableAt ℝ b (q, t)) (hU : DifferentiableAt ℝ U (q, t)) :
    ∃ D : E × E × ℝ →L[ℝ] ℝ, HasFDerivAt (mechL G b U) D (q, v, t) ∧ ∀ y w r,
      D (y, w, r) = 1 / 2 * (fderiv ℝ G q y v v + G q w v + G q v w)
        + (fderiv ℝ b (q, t) (y, r) v + b (q, t) w) - fderiv ℝ U (q, t) (y, r) := by
  have h1 : HasFDerivAt (fun z : E × E × ℝ => z.1) (ContinuousLinearMap.fst ℝ E (E × ℝ))
      (q, v, t) := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : E × E × ℝ => z.2.1)
      ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))) (q, v, t) :=
    ContinuousLinearMap.hasFDerivAt
      ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ)))
  have h3 : HasFDerivAt (fun z : E × E × ℝ => (z.1, z.2.2))
      ((ContinuousLinearMap.fst ℝ E (E × ℝ)).prod
        ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ)))) (q, v, t) :=
    ContinuousLinearMap.hasFDerivAt ((ContinuousLinearMap.fst ℝ E (E × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))))
  have hG' := HasFDerivAt.comp (q, v, t) (g := G) hG.hasFDerivAt h1
  have hb' := HasFDerivAt.comp (q, v, t) (g := b) hb.hasFDerivAt h3
  have hU' := HasFDerivAt.comp (q, v, t) (g := U) hU.hasFDerivAt h3
  refine ⟨_, ((((hG'.clm_apply h2).clm_apply h2).const_mul (1 / 2)).add
    (hb'.clm_apply h2)).sub hU', fun y w r => ?_⟩
  change 1 / 2 * (G q v w + (G q w v + fderiv ℝ G q y v v))
    + (b (q, t) w + fderiv ℝ b (q, t) (y, r) v) - fderiv ℝ U (q, t) (y, r) = _
  ring

theorem dv_mechL (hsym : ∀ y u w, G y u w = G y w u) {q : E} (v : E) {t : ℝ}
    (hG : DifferentiableAt ℝ G q) (hb : DifferentiableAt ℝ b (q, t))
    (hU : DifferentiableAt ℝ U (q, t)) : dv (mechL G b U) (q, v, t) = G q v + b (q, t) := by
  obtain ⟨D, hD, hD'⟩ := hasFDerivAt_mechL (v := v) hG hb hU
  ext w
  have h0 : ((0 : E), (0 : ℝ)) = 0 := rfl
  rw [dv_apply, hD.fderiv, hD', h0, map_zero, map_zero, map_zero]
  simp only [zero_apply, add_apply]
  rw [hsym q w v]
  ring

theorem dq_mechL {q : E} (v : E) {t : ℝ} (hG : DifferentiableAt ℝ G q)
    (hb : DifferentiableAt ℝ b (q, t)) (hU : DifferentiableAt ℝ U (q, t)) (w : E) :
    dq (mechL G b U) (q, v, t) w = 1 / 2 * fderiv ℝ G q w v v + fderiv ℝ b (q, t) (w, 0) v
      - fderiv ℝ U (q, t) (w, 0) := by
  obtain ⟨D, hD, hD'⟩ := hasFDerivAt_mechL (v := v) hG hb hU
  rw [dq_apply, hD.fderiv, hD', map_zero, map_zero, map_zero]
  simp only [zero_apply]
  ring

theorem hasDerivAt_dv_mechL (hsym : ∀ y u w, G y u w = G y w u) {q v : ℝ → E} {a : E} {t : ℝ}
    (hG : ContDiffAt ℝ 1 G (q t)) (hb : ContDiffAt ℝ 1 b (q t, t)) (hU : ContDiffAt ℝ 1 U (q t, t))
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s => dv (mechL G b U) (q s, v s, s))
      (G (q t) a + fderiv ℝ G (q t) (v t) (v t) + fderiv ℝ b (q t, t) (v t, 1)) t := by
  have hpt : HasDerivAt (fun s => (q s, s)) (v t, (1 : ℝ)) t := hq.prodMk (hasDerivAt_id t)
  have h1 : HasDerivAt (fun s => G (q s)) (fderiv ℝ G (q t) (v t)) t :=
    (hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hq
  have h2 : HasDerivAt (fun s => b (q s, s)) (fderiv ℝ b (q t, t) (v t, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t (f := fun s => (q s, s))
      (hb.differentiableAt (by simp)).hasFDerivAt hpt
  refine (((h1.clm_apply hv).add h2).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [add_comm (fderiv ℝ G (q t) (v t) (v t))]
  · filter_upwards [hq.continuousAt.eventually (hG.eventually (by simp)),
      hpt.continuousAt.eventually (hb.eventually (by simp)),
      hpt.continuousAt.eventually (hU.eventually (by simp))] with s h3 h4 h5
    exact dv_mechL hsym _ (h3.differentiableAt (by simp)) (h4.differentiableAt (by simp))
      (h5.differentiableAt (by simp))

theorem lagrangeExpr_mechL (hsym : ∀ y u w, G y u w = G y w u) {q v : ℝ → E} {a : E} {t : ℝ}
    (hG : ContDiffAt ℝ 1 G (q t)) (hb : ContDiffAt ℝ 1 b (q t, t)) (hU : ContDiffAt ℝ 1 U (q t, t))
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t) (w : E) :
    lagrangeExpr (mechL G b U) q v t w = mechEL G b U (q t) (v t) a t w := by
  rw [lagrangeExpr, (hasDerivAt_dv_mechL hsym hG hb hU hq hv).deriv,
    sub_apply, dq_mechL _ (hG.differentiableAt (by simp))
      (hb.differentiableAt (by simp)) (hU.differentiableAt (by simp)), mechEL,
    add_apply, add_apply]
  ring

/-- Lagrange's equations of a Lagrangian of the second degree in the velocity. -/
theorem isMotion_mechL (hsym : ∀ y u w, G y u w = G y w u) {I : Set ℝ} {q v a : ℝ → E}
    (hG : ∀ t ∈ I, ContDiffAt ℝ 1 G (q t)) (hb : ∀ t ∈ I, ContDiffAt ℝ 1 b (q t, t))
    (hU : ∀ t ∈ I, ContDiffAt ℝ 1 U (q t, t)) (hq : ∀ t ∈ I, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ I, HasDerivAt v (a t) t) :
    IsMotion (mechL G b U) I q v ↔ ∀ t ∈ I, ∀ w, mechEL G b U (q t) (v t) (a t) t w = 0 := by
  refine forall₂_congr fun t ht => ?_
  have h1 := hasDerivAt_dv_mechL hsym (hG t ht) (hb t ht) (hU t ht) (hq t ht) (hv t ht)
  have h2 := lagrangeExpr_mechL hsym (hG t ht) (hb t ht) (hU t ht) (hq t ht) (hv t ht)
  constructor
  · intro h w
    rw [← h2, lagrangeExpr, h.2.2.deriv, sub_self, zero_apply]
  · intro h
    refine ⟨hq t ht, (hv t ht).differentiableAt, ?_⟩
    have h3 : lagrangeExpr (mechL G b U) q v t = 0 := by
      ext w
      rw [h2, h w, zero_apply]
    rw [lagrangeExpr, sub_eq_zero] at h3
    rw [← h3]
    exact h1.differentiableAt.hasDerivAt

/-- The scalar product as a bilinear map. -/
noncomputable def ip : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ

theorem ip_apply (x y : V) : ip x y = ⟪x, y⟫_ℝ := rfl

/-- The Lagrangian `½ v · m v - U(x, t)` of points with the masses `m` in a space with a scalar
product. -/
noncomputable def cartesianL (m : V →L[ℝ] V) (U : V × ℝ → ℝ) (z : V × V × ℝ) : ℝ :=
  1 / 2 * ⟪m z.2.1, z.2.1⟫_ℝ - U (z.1, z.2.2)

theorem cartesianL_eq (m : V →L[ℝ] V) (U : V × ℝ → ℝ) :
    cartesianL m U = mechL (fun _ => ip.comp m) (fun _ => 0) U := by
  funext z
  change 1 / 2 * ⟪m z.2.1, z.2.1⟫_ℝ - _ = 1 / 2 * ⟪m z.2.1, z.2.1⟫_ℝ + 0 - _
  rw [add_zero]

theorem fderiv_time_slice {U : V × ℝ → ℝ} {x : V} {t : ℝ} (hU : DifferentiableAt ℝ U (x, t))
    [CompleteSpace V] (w : V) :
    ⟪gradient (fun y => U (y, t)) x, w⟫_ℝ = fderiv ℝ U (x, t) (w, 0) := by
  have h1 : HasFDerivAt (fun y => U (y, t))
      ((fderiv ℝ U (x, t)).comp (ContinuousLinearMap.inl ℝ V ℝ)) x :=
    HasFDerivAt.comp x (g := U) hU.hasFDerivAt (hasFDerivAt_prodMk_left x t)
  change ⟪(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (fun y => U (y, t)) x), w⟫_ℝ = _
  rw [h1.fderiv, InnerProductSpace.toDual_symm_apply]
  rfl

theorem contDiffAt_cartesianL {m : V →L[ℝ] V} {U : V × ℝ → ℝ} {z : V × V × ℝ}
    (hU : ContDiffAt ℝ 2 U (z.1, z.2.2)) : ContDiffAt ℝ 2 (cartesianL m U) z := by
  have h1 : ContDiffAt ℝ 2 (fun z : V × V × ℝ => z.2.1) z :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun z : V × V × ℝ => (z.1, z.2.2)) z :=
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffAt
  exact (contDiffAt_const.mul ((m.contDiff.contDiffAt.comp z h1).inner ℝ h1)).sub
    (ContDiffAt.comp z (g := U) hU h2)

theorem lagrangeExpr_cartesianL [CompleteSpace V] {m : V →L[ℝ] V}
    (hsym : ∀ y z, ⟪m y, z⟫_ℝ = ⟪y, m z⟫_ℝ) {U : V × ℝ → ℝ} {x v : ℝ → V} {a : V} {t : ℝ}
    (hU : ContDiffAt ℝ 1 U (x t, t)) (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v a t) (w : V) :
    lagrangeExpr (cartesianL m U) x v t w
      = ⟪m a + gradient (fun y => U (y, t)) (x t), w⟫_ℝ := by
  rw [cartesianL_eq, lagrangeExpr_mechL (fun _ u w => ?_) contDiffAt_const contDiffAt_const hU hx
    hv, mechEL, inner_add_left, fderiv_time_slice (hU.differentiableAt (by simp))]
  · simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, mul_zero, add_zero,
      sub_zero]
    rfl
  · change ⟪m u, w⟫_ℝ = ⟪m w, u⟫_ℝ
    rw [hsym, real_inner_comm]

/-- **Proposition (Lagrange's equations).** Let `L(q, v, t) = T(q, v, t) - U(q, t)`. For each curve
`q(t)` and `x(t) = X(q(t), t)`,
`(m x'' + ∇U) · ∂X/∂qⁱ = d/dt ∂L/∂vⁱ - ∂L/∂qⁱ`. So `x(t)` satisfies d'Alembert's principle exactly
when `q(t)` satisfies Lagrange's equations. In Lean `T` is the kinetic energy of the velocity
`X_q v + X_t`, and the equation is stated for each vector `w` in the place of the `i`-th basis
vector, so that `X_q w` stands for `∂X/∂qⁱ`. -/
@[book "prop:lagm-lagrange-equations"]
theorem lagrange_equations [CompleteSpace V] {m : V →L[ℝ] V}
    (hsym : ∀ y z, ⟪m y, z⟫_ℝ = ⟪y, m z⟫_ℝ) {U : V × ℝ → ℝ} {X : E × ℝ → V} {q v : ℝ → E} {a : E}
    {t : ℝ} (hX : ContDiffAt ℝ 2 X (q t, t)) (hU : ContDiffAt ℝ 2 U (X (q t, t), t))
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s => X (q s, s)) (fderiv ℝ X (q t, t) (v t, 1)) t ∧
    ∃ acc, HasDerivAt (fun s => fderiv ℝ X (q s, s) (v s, 1)) acc t ∧
      (∀ w, ⟪m acc + gradient (fun y => U (y, t)) (X (q t, t)), fderiv ℝ X (q t, t) (w, 0)⟫_ℝ
        = lagrangeExpr (fun z => cartesianL m U (push X z)) q v t w) ∧
      ((∀ w, ⟪m acc + gradient (fun y => U (y, t)) (X (q t, t)),
        fderiv ℝ X (q t, t) (w, 0)⟫_ℝ = 0) ↔
        lagrangeExpr (fun z => cartesianL m U (push X z)) q v t = 0) := by
  have hpt : HasDerivAt (fun s => (q s, s)) (v t, (1 : ℝ)) t := hq.prodMk (hasDerivAt_id t)
  have h1 := hasDerivAt_image (hX.differentiableAt (by simp)) hq
  have hD : HasDerivAt (fun s => fderiv ℝ X (q s, s))
      (fderiv ℝ (fderiv ℝ X) (q t, t) (v t, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t (f := fun s => (q s, s))
      ((hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt hpt
  have h2 := hD.clm_apply (hv.prodMk (hasDerivAt_const t (1 : ℝ)))
  have key : ∀ w, ⟪m _ + gradient (fun y => U (y, t)) (X (q t, t)),
      fderiv ℝ X (q t, t) (w, 0)⟫_ℝ
        = lagrangeExpr (fun z => cartesianL m U (push X z)) q v t w := fun w => by
    rw [lagrangeExpr_comp_push hq hv hX (contDiffAt_cartesianL hU)]
    exact (lagrangeExpr_cartesianL hsym (x := fun s => X (q s, s))
      (v := fun s => fderiv ℝ X (q s, s) (v s, 1)) (hU.of_le (by norm_num)) h1 h2 _).symm
  refine ⟨h1, _, h2, key, fun h => ?_, fun h w => ?_⟩
  · ext w
    rw [← key, h w, zero_apply]
  · rw [key, h, zero_apply]

/-- **Proposition (Lagrange's equations), the case of a chart of `Q`.** When the constraint does not
move, `x(t) = X(q(t))` is a motion with the ideal constraint and the force `-∇U` exactly when `q(t)`
satisfies Lagrange's equations. -/
@[book "prop:lagm-lagrange-equations"]
theorem isIdealMotion_iff [CompleteSpace V] {k n : ℕ} {C : HolonomicConstraint V k}
    (K : C.Coordinates n) {m : V →L[ℝ] V} (hsym : ∀ y z, ⟪m y, z⟫_ℝ = ⟪y, m z⟫_ℝ) {U : V → ℝ}
    (hU : ∀ x ∈ C.Q, ContDiffAt ℝ 2 U x) {I : Set ℝ} {q v a : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : ∀ t ∈ I, q t ∈ K.dom ∧ HasDerivAt q (v t) t ∧ HasDerivAt v (a t) t) {x' x'' : ℝ → V}
    (hx' : ∀ t, x' t = fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n) × ℝ => K.X p.1) (q t, t) (v t, 1))
    (hx'' : ∀ t ∈ I, HasDerivAt x' (x'' t) t) :
    IsIdealMotion C m (fun z => -gradient U z.1) I (fun t => K.X (q t)) x' x''
      ↔ IsMotion (fun z => cartesianL m (fun p => U p.1)
          (push (fun p : EuclideanSpace ℝ (Fin n) × ℝ => K.X p.1) z)) I q v := by
  obtain rfl : x' = _ := funext hx'
  have hQ : ∀ y ∈ K.dom, K.X y ∈ C.Q := fun y hy => by
    obtain ⟨O, -, hO⟩ := K.image_open K.dom subset_rfl K.isOpen_dom
    have h1 := mem_image_of_mem K.X hy
    rw [hO] at h1
    exact h1.1
  have hX : ∀ t ∈ I, ContDiffAt ℝ 2 K.X (q t) := fun t ht =>
    ((K.smooth.contDiffAt (K.isOpen_dom.mem_nhds (hq t ht).1)).of_le ENat.LEInfty.out)
  have hX' : ∀ t ∈ I, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × ℝ => K.X p.1) (q t, t) :=
    fun t ht => ContDiffAt.comp (q t, t) (g := K.X) (hX t ht) contDiffAt_fst
  have hU' : ∀ t ∈ I, ContDiffAt ℝ 2 (fun p : V × ℝ => U p.1) (K.X (q t), t) := fun t ht =>
    ContDiffAt.comp (K.X (q t), t) (g := U) (hU _ (hQ _ (hq t ht).1)) contDiffAt_fst
  have hD : ∀ t ∈ I, ∀ w, fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n) × ℝ => K.X p.1) (q t, t)
      (w, 0) = fderiv ℝ K.X (q t) w := fun t ht w => by
    have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ => K.X p.1)
        ((fderiv ℝ K.X (q t)).comp (ContinuousLinearMap.fst ℝ _ ℝ)) (q t, t) :=
      HasFDerivAt.comp (q t, t) (g := K.X) ((hX t ht).differentiableAt (by simp)).hasFDerivAt
        hasFDerivAt_fst
    rw [h1.fderiv]
    rfl
  have h1 := fun t ht => lagrange_equations hsym (hX' t ht) (hU' t ht) (hq t ht).2.1 (hq t ht).2.2
  have hx := fun t ht => (h1 t ht).1
  have hiff : ∀ t ∈ I, (∀ w : EuclideanSpace ℝ (Fin n), ⟪m (x'' t) + gradient U (K.X (q t)),
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n) × ℝ => K.X p.1) (q t, t) (w, 0)⟫_ℝ = 0) ↔
      lagrangeExpr (fun z => cartesianL m (fun p => U p.1)
        (push (fun p : EuclideanSpace ℝ (Fin n) × ℝ => K.X p.1) z)) q v t = 0 := fun t ht => by
    obtain ⟨-, acc, hacc, -, h2⟩ := h1 t ht
    rw [hacc.unique (hx'' t ht)] at h2
    exact h2
  have hL : ∀ t ∈ I, ContDiffAt ℝ 2 (fun z => cartesianL m (fun p => U p.1)
      (push (fun p : EuclideanSpace ℝ (Fin n) × ℝ => K.X p.1) z)) (q t, v t, t) := fun t ht => by
    have h2 : ContDiffAt ℝ 2 (push (fun p : EuclideanSpace ℝ (Fin n) × ℝ => K.X p.1))
        (q t, v t, t) := by
      have h3 : ContDiffAt ℝ 3 (fun p : EuclideanSpace ℝ (Fin n) × ℝ => K.X p.1) (q t, t) :=
        ContDiffAt.comp (q t, t) (g := K.X) ((K.smooth.contDiffAt
          (K.isOpen_dom.mem_nhds (hq t ht).1)).of_le ENat.LEInfty.out) contDiffAt_fst
      exact contDiffAt_push (by exact h3)
    exact ContDiffAt.comp (q t, v t, t) (g := cartesianL m fun p : V × ℝ => U p.1)
      (f := push (fun p : EuclideanSpace ℝ (Fin n) × ℝ => K.X p.1))
      (contDiffAt_cartesianL (hU' t ht)) h2
  rw [isMotion_iff hL (fun t ht => (hq t ht).2.1) fun t ht => (hq t ht).2.2]
  constructor
  · intro h t ht
    refine (hiff t ht).mp fun w => ?_
    have h2 := h.2 t ht (fderiv ℝ K.X (q t) w) (by
      rw [← K.range_fderiv _ (hq t ht).1]
      exact ⟨w, rfl⟩)
    rw [constraintForce, sub_neg_eq_add] at h2
    rw [hD t ht]
    exact h2
  · intro h
    refine ⟨fun t ht => ⟨hQ _ (hq t ht).1, hx t ht, hx'' t ht⟩, fun t ht w hw => ?_⟩
    rw [← K.range_fderiv _ (hq t ht).1] at hw
    obtain ⟨y, rfl⟩ := hw
    have h2 := (hiff t ht).mpr (h t ht) y
    rw [hD t ht] at h2
    rw [constraintForce, sub_neg_eq_add]
    exact h2

end Mech
/-! ### Lagrangian systems on a manifold -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Definition (Lagrangian).** A Lagrangian on the smooth manifold `Q` is a smooth function
`L : TQ → ℝ`. -/
@[book "def:lagm-lagrangian"]
structure Lagrangian (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] where
  /-- The function on the tangent bundle. -/
  toFun : TangentBundle 𝓘(ℝ, E) M → ℝ
  smooth : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ) ∞ toFun

/-- A Lagrangian that depends on the time is a smooth function `L : TQ × J → ℝ` with an open
interval `J`. -/
@[book "def:lagm-lagrangian"]
structure TimeLagrangian (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] where
  /-- The interval of the times. -/
  J : Set ℝ
  isOpen_J : IsOpen J
  ordConnected_J : J.OrdConnected
  /-- The function on the tangent bundle and the times. -/
  toFun : TangentBundle 𝓘(ℝ, E) M × ℝ → ℝ
  smooth : ContMDiffOn (𝓘(ℝ, E).tangent.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ toFun (univ ×ˢ J)

/-- The function `L(q, v)` of a Lagrangian in the natural chart of the chart `φ` of `Q`. -/
noncomputable def Lagrangian.inChart (L : Lagrangian E M) (φ : OpenPartialHomeomorph M E)
    (z : E × E × ℝ) : ℝ :=
  L.toFun ⟨φ.symm z.1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm z.1 (z.2.1 : TangentSpace 𝓘(ℝ, E) z.1)⟩

/-- **Definition (Lagrangian system).** A Lagrangian system is a manifold `Q` with a Lagrangian `L`
on `Q`. A motion of the system is a smooth curve in `Q` that satisfies Lagrange's equations in each
chart that it meets. In Lean the motion is defined on the set `I` of times. -/
@[book "def:lagm-lagrangian-system"]
def Lagrangian.IsMotionOn (L : Lagrangian E M) (I : Set ℝ) (γ : ℝ → M) : Prop :=
  ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ I ∧ ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M,
    IsMotion (L.inChart φ) (I ∩ γ ⁻¹' φ.source) (fun t => φ (γ t)) (deriv fun t => φ (γ t))

/-- **Definition (natural mechanical system).** The Lagrangian system with
`L(p, v) = ½ ⟨v, v⟩ - U(p)` for a Riemannian metric `g` and a smooth function `U` on `Q` is a
natural mechanical system. -/
@[book "def:lagm-natural-system"]
def Lagrangian.IsNatural (L : Lagrangian E M)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
    (U : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ U ∧
    ∀ (p : M) (v : TangentSpace 𝓘(ℝ, E) p), L.toFun ⟨p, v⟩ = 1 / 2 * g.inner p v v - U p

/-- The Lagrangian `L(q, v) = ½ ∑ gᵢⱼ(q) vⁱ vʲ - U(q)` of a natural mechanical system in a chart. -/
@[book "def:lagm-natural-system"]
noncomputable def naturalL (G : E → E →L[ℝ] E →L[ℝ] ℝ) (U : E → ℝ) (z : E × E × ℝ) : ℝ :=
  1 / 2 * G z.1 z.2.1 z.2.1 - U z.1

theorem naturalL_eq (G : E → E →L[ℝ] E →L[ℝ] ℝ) (U : E → ℝ) :
    naturalL G U = mechL G (fun _ => 0) (fun p => U p.1) := by
  funext z
  change _ = 1 / 2 * G z.1 z.2.1 z.2.1 + 0 - U z.1
  rw [add_zero, naturalL]

end Manifold

section Charts

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem lagrangeExpr_congr_curve {L : E × E × ℝ → ℝ} {q v q' v' : ℝ → E} {t : ℝ}
    (hq : q =ᶠ[𝓝 t] q') (hv : v =ᶠ[𝓝 t] v') : lagrangeExpr L q v t = lagrangeExpr L q' v' t := by
  have h1 : (fun s => dv L (q s, v s, s)) =ᶠ[𝓝 t] fun s => dv L (q' s, v' s, s) := by
    filter_upwards [hq, hv] with s h2 h3
    rw [h2, h3]
  rw [lagrangeExpr, lagrangeExpr, h1.deriv_eq, hq.eq_of_nhds, hv.eq_of_nhds]

theorem fderiv_comp_fst {τ : E → F} {q : E} (t : ℝ) (hτ : DifferentiableAt ℝ τ q) (w : E) (r : ℝ) :
    fderiv ℝ (fun p : E × ℝ => τ p.1) (q, t) (w, r) = fderiv ℝ τ q w := by
  have h1 : HasFDerivAt (fun p : E × ℝ => τ p.1)
      ((fderiv ℝ τ q).comp (ContinuousLinearMap.fst ℝ E ℝ)) (q, t) :=
    HasFDerivAt.comp (q, t) (g := τ) hτ.hasFDerivAt hasFDerivAt_fst
  rw [h1.fderiv]
  rfl

/-- **Theorem (Lagrange's equations in two charts).** Let `τ` be the transition map of two charts,
and let `L(q, v, t) = L̃(τ(q), Dτ(q) v, t)` be the same Lagrangian in the two natural charts. Then
the expressions along a curve satisfy `𝓔ᵢ = ∑ⱼ ∂q̃ʲ/∂qⁱ 𝓔̃ⱼ`. So the curve satisfies Lagrange's
equations in one chart exactly when it satisfies them in the other. In Lean `𝓔` and `𝓔̃` are linear
forms, and the first equation is `𝓔 = 𝓔̃ ∘ Dτ`. The curve and the functions are of class `C²`. -/
@[book "thm:lagm-coordinate-free"]
theorem lagrange_two_charts {L : E × E × ℝ → ℝ} {L' : F × F × ℝ → ℝ} {τ : E → F} {q v : ℝ → E}
    {a : E} {t : ℝ} (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t)
    (hτ : ContDiffAt ℝ 2 τ (q t)) (hL' : ContDiffAt ℝ 2 L' (τ (q t), fderiv ℝ τ (q t) (v t), t))
    (hL : ∀ᶠ z in 𝓝 (q t, v t, t), L z = L' (τ z.1, fderiv ℝ τ z.1 z.2.1, z.2.2)) :
    lagrangeExpr L q v t = (lagrangeExpr L' (fun s => τ (q s))
        (fun s => fderiv ℝ τ (q s) (v s)) t).comp (fderiv ℝ τ (q t)) ∧
      (Function.Surjective (fderiv ℝ τ (q t)) → (lagrangeExpr L q v t = 0 ↔
        lagrangeExpr L' (fun s => τ (q s)) (fun s => fderiv ℝ τ (q s) (v s)) t = 0)) := by
  have hz := (hasDerivAt_state hq hv).continuousAt
  have hτ' : ContDiffAt ℝ 2 (fun p : E × ℝ => τ p.1) (q t, t) :=
    ContDiffAt.comp (q t, t) (g := τ) hτ contDiffAt_fst
  have hd : ∀ᶠ y in 𝓝 (q t), DifferentiableAt ℝ τ y :=
    (hτ.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have h1 : L =ᶠ[𝓝 (q t, v t, t)] fun z => L' (push (fun p : E × ℝ => τ p.1) z) := by
    filter_upwards [hL, continuousAt_fst.eventually hd] with z h1 h2
    rw [h1, push, fderiv_comp_fst _ h2]
  have h2 : (fun s => fderiv ℝ (fun p : E × ℝ => τ p.1) (q s, s) (v s, 1)) =ᶠ[𝓝 t]
      fun s => fderiv ℝ τ (q s) (v s) := by
    filter_upwards [hq.continuousAt.eventually hd] with s hs
    exact fderiv_comp_fst _ hs _ _
  have h3 : lagrangeExpr L q v t = (lagrangeExpr L' (fun s => τ (q s))
      (fun s => fderiv ℝ τ (q s) (v s)) t).comp (fderiv ℝ τ (q t)) := by
    rw [lagrangeExpr_congr hz h1, lagrangeExpr_comp_push hq hv hτ' (by
      rw [push, fderiv_comp_fst _ hd.self_of_nhds]
      exact hL'), lagrangeExpr_congr_curve EventuallyEq.rfl h2]
    ext w
    change lagrangeExpr L' _ _ t (fderiv ℝ (fun p : E × ℝ => τ p.1) (q t, t) (w, 0)) = _
    rw [fderiv_comp_fst _ hd.self_of_nhds]
    rfl
  refine ⟨h3, fun hs => ?_⟩
  rw [h3]
  refine ⟨fun h => ?_, fun h => by rw [h, ContinuousLinearMap.zero_comp]⟩
  ext y
  obtain ⟨w, rfl⟩ := hs y
  exact congrArg (fun A : E →L[ℝ] ℝ => A w) h

end Charts

/-! ### The vector field of the motions -/

section Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The matrix `W = (∂²L/∂vⁱ∂vʲ)` as a map from `E` to the linear forms on `E`. -/
noncomputable def hessV (L : E × E × ℝ → ℝ) (z : E × E × ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (fderiv ℝ (dv L) z).comp ((ContinuousLinearMap.inr ℝ E (E × ℝ)).comp
    (ContinuousLinearMap.inl ℝ E ℝ))

/-- The acceleration `a` that solves
`∑ⱼ Wᵢⱼ aʲ = ∂L/∂qⁱ - ∑ⱼ (∂²L/∂vⁱ∂qʲ) vʲ - ∂²L/∂vⁱ∂t`. -/
noncomputable def accel (L : E × E × ℝ → ℝ) (z : E × E × ℝ) : E :=
  (hessV L z).inverse (dq L z - fderiv ℝ (dv L) z (z.2.1, 0, 1))

/-- With an invertible matrix `W`, Lagrange's equations give the acceleration. -/
theorem lagrange_iff_accel {L : E × E × ℝ → ℝ} {q v : ℝ → E} {a : E} {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (q t, v t, t)) (hW : (hessV L (q t, v t, t)).IsInvertible)
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s => dv L (q s, v s, s)) (dq L (q t, v t, t)) t
      ↔ a = accel L (q t, v t, t) := by
  have h1 : HasDerivAt (fun s => dv L (q s, v s, s))
      (fderiv ℝ (dv L) (q t, v t, t) (v t, a, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t (l := dv L) (f := fun s => (q s, v s, s))
      (differentiableAt_dv hL).hasFDerivAt (hasDerivAt_state hq hv)
  have h2 : fderiv ℝ (dv L) (q t, v t, t) (v t, a, 1)
      = fderiv ℝ (dv L) (q t, v t, t) (v t, 0, 1) + hessV L (q t, v t, t) a := by
    have h3 : ((v t, a, 1) : E × E × ℝ) = (v t, 0, 1) + (0, a, 0) := by simp
    rw [h3, map_add]
    rfl
  obtain ⟨e, he⟩ := hW
  rw [accel, ← he, ContinuousLinearMap.inverse_equiv]
  constructor
  · intro h
    have h4 := h1.unique h
    rw [h2, ← he] at h4
    rw [← h4, add_sub_cancel_left]
    exact (e.symm_apply_apply a).symm
  · intro h
    refine h1.congr_deriv ?_
    rw [h2, ← he, h]
    change _ + e (e.symm _) = _
    rw [e.apply_symm_apply, add_sub_cancel]

/-- A Lagrangian that does not depend on the time, as a function of `(q, v, t)`. -/
def auto (L : E × E → ℝ) (z : E × E × ℝ) : ℝ := L (z.1, z.2.1)

theorem fderiv_auto (L : E × E → ℝ) (q v : E) (t : ℝ) :
    fderiv ℝ (auto L) (q, v, t) = fderiv ℝ (auto L) (q, v, 0) := by
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := auto L) (x := (q, v, (0 : ℝ))) (0, 0, t)
  have h2 : ((q, v, (0 : ℝ)) : E × E × ℝ) + (0, 0, t) = (q, v, t) := by simp
  have h3 : (fun x : E × E × ℝ => auto L (x + (0, 0, t))) = auto L := by
    funext x
    simp [auto]
  rw [h2, h3] at h1
  exact h1.symm

theorem dq_auto (L : E × E → ℝ) (q v : E) (t : ℝ) :
    dq (auto L) (q, v, t) = dq (auto L) (q, v, 0) := by
  rw [dq, dq, fderiv_auto]

theorem dv_auto (L : E × E → ℝ) (q v : E) (t : ℝ) :
    dv (auto L) (q, v, t) = dv (auto L) (q, v, 0) := by
  rw [dv, dv, fderiv_auto]

theorem fderiv_dv_auto (L : E × E → ℝ) (q v : E) (t : ℝ) :
    fderiv ℝ (dv (auto L)) (q, v, t) = fderiv ℝ (dv (auto L)) (q, v, 0) := by
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := dv (auto L)) (x := (q, v, (0 : ℝ))) (0, 0, t)
  have h2 : ((q, v, (0 : ℝ)) : E × E × ℝ) + (0, 0, t) = (q, v, t) := by simp
  have h3 : (fun x : E × E × ℝ => dv (auto L) (x + (0, 0, t))) = dv (auto L) := by
    funext x
    obtain ⟨y, w, r⟩ := x
    have h4 : ((y, w, r) : E × E × ℝ) + (0, 0, t) = (y, w, r + t) := by simp
    rw [h4, dv_auto, dv_auto L y w r]
  rw [h2, h3] at h1
  exact h1.symm

theorem accel_auto (L : E × E → ℝ) (q v : E) (t : ℝ) :
    accel (auto L) (q, v, t) = accel (auto L) (q, v, 0) := by
  rw [accel, accel, hessV, hessV, fderiv_dv_auto, dq_auto]

/-- The field `Z = ∑ vⁱ ∂/∂qⁱ + ∑ aⁱ(q, v) ∂/∂vⁱ` of a Lagrangian that does not depend on the
time. -/
noncomputable def motionField (L : E × E → ℝ) (x : E × E) : E × E :=
  (x.2, accel (auto L) (x.1, x.2, 0))

theorem contDiffAt_auto {n : WithTop ℕ∞} {L : E × E → ℝ} {q v : E} {t : ℝ}
    (hL : ContDiffAt ℝ n L (q, v)) : ContDiffAt ℝ n (auto L) (q, v, t) :=
  ContDiffAt.comp (q, v, t) (g := L) (f := fun z : E × E × ℝ => (z.1, z.2.1)) hL
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt

theorem contDiffAt_motionField [CompleteSpace E] {L : E × E → ℝ} {x : E × E}
    (hL : ContDiffAt ℝ ∞ L x) (hW : (hessV (auto L) (x.1, x.2, 0)).IsInvertible) :
    ContDiffAt ℝ ∞ (motionField L) x := by
  have h1 : ContDiffAt ℝ ∞ (auto L) (x.1, x.2, 0) := contDiffAt_auto hL
  have h2 : ContDiffAt ℝ ∞ (dv (auto L)) (x.1, x.2, 0) :=
    (h1.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  have h3 : ContDiffAt ℝ ∞ (dq (auto L)) (x.1, x.2, 0) :=
    (h1.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  have h4 : ContDiffAt ℝ ∞ (fderiv ℝ (dv (auto L))) (x.1, x.2, 0) :=
    h2.fderiv_right (m := ∞) (by simp)
  have h5 : ContDiffAt ℝ ∞ (hessV (auto L)) (x.1, x.2, 0) := h4.clm_comp contDiffAt_const
  have h6 : ContDiffAt ℝ ∞ (fun z => (hessV (auto L) z).inverse) (x.1, x.2, 0) := by
    obtain ⟨e, he⟩ := hW
    have h7 := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
    rw [he] at h7
    exact ContDiffAt.comp (x.1, x.2, 0) (g := ContinuousLinearMap.inverse) h7 h5
  have h8 : ContDiffAt ℝ ∞ (fun z : E × E × ℝ => ((z.2.1, 0, 1) : E × E × ℝ)) (x.1, x.2, 0) :=
    ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const).contDiffAt
  have h9 : ContDiffAt ℝ ∞ (accel (auto L)) (x.1, x.2, 0) :=
    h6.clm_apply (h3.sub (h4.clm_apply h8))
  have h10 : ContDiffAt ℝ ∞ (fun x : E × E => ((x.1, x.2, 0) : E × E × ℝ)) x :=
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt
  exact contDiffAt_snd.prodMk (ContDiffAt.comp x (g := accel (auto L)) h9 h10)

/-- The lift of a curve is an integral curve of `Z` exactly when the curve is a motion. -/
theorem isMotion_auto_iff {L : E × E → ℝ} {I : Set ℝ} {q v : ℝ → E}
    (hL : ∀ t ∈ I, ContDiffAt ℝ 2 L (q t, v t))
    (hW : ∀ t ∈ I, (hessV (auto L) (q t, v t, 0)).IsInvertible) :
    IsMotion (auto L) I q v
      ↔ ∀ t ∈ I, HasDerivAt (fun s => (q s, v s)) (motionField L (q t, v t)) t := by
  have hW' : ∀ t ∈ I, (hessV (auto L) (q t, v t, t)).IsInvertible := fun t ht => by
    rw [hessV, fderiv_dv_auto]
    exact hW t ht
  refine forall₂_congr fun t ht => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (lagrange_iff_accel (contDiffAt_auto (hL t ht)) (hW' t ht) h.1
      h.2.1.hasDerivAt).mp h.2.2
    refine (h.1.prodMk h.2.1.hasDerivAt).congr_deriv ?_
    rw [h1, accel_auto]
    rfl
  · have h1 : HasDerivAt q (v t) t := by
      have h1 := HasFDerivAt.comp_hasDerivAt t (l := Prod.fst) (f := fun s => (q s, v s))
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (q t, v t))) h
      exact h1
    have h2 : HasDerivAt v (accel (auto L) (q t, v t, t)) t := by
      rw [accel_auto]
      have h2 := HasFDerivAt.comp_hasDerivAt t (l := Prod.snd) (f := fun s => (q s, v s))
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (q t, v t))) h
      exact h2
    exact ⟨h1, h2.differentiableAt,
      (lagrange_iff_accel (contDiffAt_auto (hL t ht)) (hW' t ht) h1 h2).mpr rfl⟩

/-- **Proposition (a vector field on `TQ`).** Let `L` be a Lagrangian that does not depend on `t`,
and let `W` be invertible at every point. There is exactly one smooth vector field `Z` whose
integral curves are the lifts of the motions, and
`Z = ∑ vⁱ ∂/∂qⁱ + ∑ aⁱ(q, v) ∂/∂vⁱ` with `W a = ∂L/∂q - (∂²L/∂v∂q) v`. For each `(p, v)` there is
exactly one maximal motion with `γ(0) = p` and `γ'(0) = v`. In Lean this is stated in a natural
chart, that is on `Ω × E` with an open set `Ω`: 1. `Z` is smooth; 2. a curve is a motion exactly
when its lift is an integral curve of `Z`; 3. a field of class `C¹` with the property 2 is `Z`;
4. there is a motion in `Ω` with the given start that extends every other such motion.

This is the case of a configuration space that is an open set of a vector space. -/
theorem second_order_field [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {L : E × E → ℝ}
    (hL : ContDiffOn ℝ ∞ L (Ω ×ˢ univ))
    (hW : ∀ q ∈ Ω, ∀ v, (hessV (auto L) (q, v, 0)).IsInvertible) :
    ContDiffOn ℝ ∞ (motionField L) (Ω ×ˢ univ) ∧
    (∀ q ∈ Ω, ∀ v, (motionField L (q, v)).1 = v ∧ hessV (auto L) (q, v, 0) (motionField L (q, v)).2
      = dq (auto L) (q, v, 0) - fderiv ℝ (dv (auto L)) (q, v, 0) (v, 0, 1)) ∧
    (∀ (I : Set ℝ) (q v : ℝ → E), (∀ t ∈ I, q t ∈ Ω) → (IsMotion (auto L) I q v
      ↔ ∀ t ∈ I, HasDerivAt (fun s => (q s, v s)) (motionField L (q t, v t)) t)) ∧
    (∀ Z : E × E → E × E, ContDiffOn ℝ 1 Z (Ω ×ˢ univ) →
      (∀ (I : Set ℝ) (q v : ℝ → E), IsOpen I → (∀ t ∈ I, q t ∈ Ω) →
        (∀ t ∈ I, HasDerivAt (fun s => (q s, v s)) (Z (q t, v t)) t) → IsMotion (auto L) I q v) →
      EqOn Z (motionField L) (Ω ×ˢ univ)) ∧
    ∀ p ∈ Ω, ∀ w : E, ∃ (I : Set ℝ) (q v : ℝ → E), IsOpen I ∧ I.OrdConnected ∧ (0 : ℝ) ∈ I ∧
      q 0 = p ∧ v 0 = w ∧ (∀ t ∈ I, q t ∈ Ω) ∧ IsMotion (auto L) I q v ∧
      ∀ (J : Set ℝ) (q' v' : ℝ → E), IsOpen J → J.OrdConnected → (0 : ℝ) ∈ J → q' 0 = p →
        v' 0 = w → (∀ t ∈ J, q' t ∈ Ω) → IsMotion (auto L) J q' v' → J ⊆ I ∧ EqOn q' q J := by
  have hS : IsOpen (Ω ×ˢ (univ : Set E)) := hΩ.prod isOpen_univ
  have hLat : ∀ q ∈ Ω, ∀ v, ContDiffAt ℝ ∞ L (q, v) := fun q hq v =>
    hL.contDiffAt (hS.mem_nhds ⟨hq, mem_univ v⟩)
  have hZ : ∀ x ∈ Ω ×ˢ (univ : Set E), ContDiffAt ℝ ∞ (motionField L) x := fun x hx =>
    contDiffAt_motionField (hLat x.1 hx.1 x.2) (hW x.1 hx.1 x.2)
  have hiff : ∀ (I : Set ℝ) (q v : ℝ → E), (∀ t ∈ I, q t ∈ Ω) → (IsMotion (auto L) I q v
      ↔ ∀ t ∈ I, HasDerivAt (fun s => (q s, v s)) (motionField L (q t, v t)) t) :=
    fun I q v h => isMotion_auto_iff
      (fun t ht => (hLat _ (h t ht) _).of_le ENat.LEInfty.out)
      fun t ht => hW _ (h t ht) _
  refine ⟨fun x hx => (hZ x hx).contDiffWithinAt, fun q hq v => ⟨rfl, ?_⟩, hiff, ?_, ?_⟩
  · obtain ⟨e, he⟩ := hW q hq v
    change hessV (auto L) (q, v, 0) (accel (auto L) (q, v, 0)) = _
    rw [accel, ← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply _
  · intro Z hZ1 hZ2 x hx
    obtain ⟨I, hI, -, h0, y, hy0, hy, -⟩ := exists_maximal_solution hS
      (fun x hx => hZ1.contDiffAt (hS.mem_nhds hx)) hx
    have h1 := (hiff I (fun s => (y s).1) (fun s => (y s).2) fun t ht => (hy t ht).1.1).mp
      (hZ2 I _ _ hI (fun t ht => (hy t ht).1.1) fun t ht => (hy t ht).2) 0 h0
    have h2 := (hy 0 h0).2.unique h1
    rw [hy0] at h2
    exact h2
  · intro p hp w
    obtain ⟨I, hI, hIc, h0, y, hy0, hy, hmax⟩ := exists_maximal_solution hS
      (fun x hx => (hZ x hx).of_le ENat.LEInfty.out)
      (⟨hp, mem_univ w⟩ : (p, w) ∈ Ω ×ˢ (univ : Set E))
    refine ⟨I, fun s => (y s).1, fun s => (y s).2, hI, hIc, h0, congrArg Prod.fst hy0,
      congrArg Prod.snd hy0, fun t ht => (hy t ht).1.1,
      (hiff I _ _ fun t ht => (hy t ht).1.1).mpr fun t ht => (hy t ht).2, ?_⟩
    intro J q' v' hJ hJc h0' hq hv hmem hmot
    have h1 := (hiff J q' v' hmem).mp hmot
    obtain ⟨h2, h3⟩ := hmax J (fun s => (q' s, v' s)) hJ hJc h0' (Prod.ext hq hv)
      fun t ht => ⟨⟨hmem t ht, mem_univ _⟩, h1 t ht⟩
    exact ⟨h2, fun t ht => congrArg Prod.fst (h3 ht)⟩

/-- **Definition (energy function).** The energy function of a Lagrangian is
`E(q, v, t) = ∑ vⁱ ∂L/∂vⁱ - L`.

This is the case of a configuration space that is an open set of a vector space. -/
noncomputable def energy (L : E × E × ℝ → ℝ) (z : E × E × ℝ) : ℝ := dv L z z.2.1 - L z

theorem energy_deriv {L : E × E × ℝ → ℝ} {I : Set ℝ} {q v : ℝ → E} (h : IsMotion L I q v) {t : ℝ}
    (ht : t ∈ I) (hL : DifferentiableAt ℝ L (q t, v t, t)) :
    HasDerivAt (fun s => energy L (q s, v s, s)) (-dt L (q t, v t, t)) t := by
  obtain ⟨h1, h2, h3⟩ := h t ht
  have h4 : HasDerivAt (fun s => L (q s, v s, s))
      (fderiv ℝ L (q t, v t, t) (v t, deriv v t, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t (l := L) (f := fun s => (q s, v s, s)) hL.hasFDerivAt
      (hasDerivAt_state h1 h2.hasDerivAt)
  refine ((h3.clm_apply h2.hasDerivAt).sub h4).congr_deriv ?_
  rw [fderiv_split]
  ring

theorem energy_auto (L : E × E → ℝ) (q v : E) (t : ℝ) :
    energy (auto L) (q, v, t) = energy (auto L) (q, v, 0) := by
  rw [energy, energy, dv_auto]
  rfl

theorem dt_auto (L : E × E → ℝ) (q v : E) (t : ℝ) (hL : DifferentiableAt ℝ L (q, v)) :
    dt (auto L) (q, v, t) = 0 := by
  have h1 : HasFDerivAt (auto L) ((fderiv ℝ L (q, v)).comp
      ((ContinuousLinearMap.fst ℝ E (E × ℝ)).prod ((ContinuousLinearMap.fst ℝ E ℝ).comp
        (ContinuousLinearMap.snd ℝ E (E × ℝ))))) (q, v, t) :=
    HasFDerivAt.comp (q, v, t) (g := L) (f := fun z : E × E × ℝ => (z.1, z.2.1)) hL.hasFDerivAt
      (ContinuousLinearMap.hasFDerivAt ((ContinuousLinearMap.fst ℝ E (E × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ)))))
  rw [dt, h1.fderiv]
  exact map_zero (fderiv ℝ L (q, v))

/-- **Theorem (conservation of energy).** Along each motion `d/dt E(q, q', t) = -∂L/∂t(q, q', t)`.
So if `L` does not depend on `t`, then `E` is constant along each motion. If also the matrix `W` is
invertible, then `E` is a first integral of the field `Z`, that is `DE · Z = 0`. The last part is
stated in a natural chart.

This is the case of a configuration space that is an open set of a vector space. -/
theorem energy_theorem [CompleteSpace E] :
    (∀ (L : E × E × ℝ → ℝ) (I : Set ℝ) (q v : ℝ → E), IsMotion L I q v →
      (∀ t ∈ I, DifferentiableAt ℝ L (q t, v t, t)) → ∀ t ∈ I,
        HasDerivAt (fun s => energy L (q s, v s, s)) (-dt L (q t, v t, t)) t) ∧
    (∀ (L : E × E → ℝ) (I : Set ℝ) (q v : ℝ → E), IsOpen I → IsPreconnected I →
      IsMotion (auto L) I q v → (∀ t ∈ I, DifferentiableAt ℝ L (q t, v t)) →
        ∀ s ∈ I, ∀ t ∈ I, energy (auto L) (q s, v s, 0) = energy (auto L) (q t, v t, 0)) ∧
    ∀ (Ω : Set E) (L : E × E → ℝ), IsOpen Ω → ContDiffOn ℝ ∞ L (Ω ×ˢ univ) →
      (∀ q ∈ Ω, ∀ v, (hessV (auto L) (q, v, 0)).IsInvertible) → ∀ x ∈ Ω ×ˢ (univ : Set E),
        fderiv ℝ (fun y : E × E => energy (auto L) (y.1, y.2, 0)) x (motionField L x) = 0 := by
  have h2 : ∀ (L : E × E → ℝ) (I : Set ℝ) (q v : ℝ → E), IsMotion (auto L) I q v →
      (∀ t ∈ I, DifferentiableAt ℝ L (q t, v t)) → ∀ t ∈ I,
        HasDerivAt (fun s => energy (auto L) (q s, v s, 0)) 0 t := fun L I q v h hL t ht => by
    have h3 : DifferentiableAt ℝ (auto L) (q t, v t, t) :=
      DifferentiableAt.comp (q t, v t, t) (g := L) (f := fun z : E × E × ℝ => (z.1, z.2.1))
        (hL t ht) (differentiableAt_fst.prodMk (differentiableAt_fst.comp _ differentiableAt_snd))
    have h4 := energy_deriv h ht h3
    rw [dt_auto _ _ _ _ (hL t ht), neg_zero] at h4
    exact h4.congr_of_eventuallyEq (Eventually.of_forall fun s => (energy_auto L _ _ s).symm)
  refine ⟨fun L I q v h hL t ht => energy_deriv h ht (hL t ht), fun L I q v hI hc h hL s hs t ht =>
    eq_of_hasDerivAt_zero hI hc (f := fun s => energy (auto L) (q s, v s, 0)) (h2 L I q v h hL)
      hs ht, fun Ω L hΩ hL hW x hx => ?_⟩
  have hS : IsOpen (Ω ×ˢ (univ : Set E)) := hΩ.prod isOpen_univ
  have hLat : ∀ q ∈ Ω, ∀ v, ContDiffAt ℝ ∞ L (q, v) := fun q hq v =>
    hL.contDiffAt (hS.mem_nhds ⟨hq, mem_univ v⟩)
  obtain ⟨I, hI, -, h0, y, hy0, hy, -⟩ := exists_maximal_solution hS (V := motionField L)
    (fun x hx => (contDiffAt_motionField (hLat x.1 hx.1 x.2) (hW x.1 hx.1 x.2)).of_le
      ENat.LEInfty.out) hx
  have h3 : IsMotion (auto L) I (fun s => (y s).1) fun s => (y s).2 :=
    (isMotion_auto_iff (fun t ht => (hLat _ (hy t ht).1.1 _).of_le ENat.LEInfty.out)
      fun t ht => hW _ (hy t ht).1.1 _).mpr fun t ht => (hy t ht).2
  have h4 := h2 L I _ _ h3
    (fun t ht => (hLat _ (hy t ht).1.1 _).differentiableAt (by simp)) 0 h0
  have h5 : DifferentiableAt ℝ (fun y : E × E => energy (auto L) (y.1, y.2, 0)) x := by
    have h6 : ContDiffAt ℝ 2 (auto L) (x.1, x.2, 0) :=
      contDiffAt_auto ((hLat x.1 hx.1 x.2).of_le ENat.LEInfty.out)
    have h7 : DifferentiableAt ℝ (energy (auto L)) (x.1, x.2, 0) :=
      ((differentiableAt_dv h6).clm_apply (differentiableAt_fst.comp _ differentiableAt_snd)).sub
        (h6.differentiableAt (by simp))
    exact DifferentiableAt.comp x (g := energy (auto L))
      (f := fun y : E × E => ((y.1, y.2, 0) : E × E × ℝ)) h7
      (differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const _)))
  have h6 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := y)
    (l := fun y : E × E => energy (auto L) (y.1, y.2, 0)) (by rw [hy0]; exact h5.hasFDerivAt)
    (hy 0 h0).2
  rw [hy0] at h6
  exact h6.unique h4

end Field
/-! ### Motion in a turning frame -/

section Frame

/-- The map `y ↦ Ω × y` as a linear map of `ℝ³`. -/
noncomputable def crossL (Ω : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := cross Ω
      map_add' := cross_add Ω
      map_smul' := fun c y => cross_smul c Ω y }

theorem crossL_apply (Ω y : E3) : crossL Ω y = cross Ω y := rfl

theorem inner_cross_swap (Ω x y : E3) : ⟪cross Ω x, y⟫_ℝ = -⟪x, cross Ω y⟫_ℝ := by
  rw [inner3, inner3, cross_zero_apply, cross_one_apply, cross_two_apply, cross_zero_apply,
    cross_one_apply, cross_two_apply]
  ring

/-- The Lagrangian `½ m |v + Ω × y|² - U(y)` of a point in a turning frame. -/
noncomputable def frameL (m : ℝ) (Ω : E3) (U : E3 → ℝ) (z : E3 × E3 × ℝ) : ℝ :=
  1 / 2 * m * ‖z.2.1 + cross Ω z.1‖ ^ 2 - U z.1

/-- The linear form `m (Ω × y) · v` in the Lagrangian of a turning frame. -/
noncomputable def frameB (m : ℝ) (Ω : E3) : E3 × ℝ →L[ℝ] E3 →L[ℝ] ℝ :=
  m • (ip.comp ((crossL Ω).comp (ContinuousLinearMap.fst ℝ E3 ℝ)))

theorem frameL_eq (m : ℝ) (Ω : E3) (U : E3 → ℝ) : frameL m Ω U = mechL (fun _ => m • ip)
    (frameB m Ω) (fun p => U p.1 - 1 / 2 * m * ‖crossL Ω p.1‖ ^ 2) := by
  funext z
  change 1 / 2 * m * ‖z.2.1 + cross Ω z.1‖ ^ 2 - U z.1 = 1 / 2 * (m * ⟪z.2.1, z.2.1⟫_ℝ)
    + m * ⟪cross Ω z.1, z.2.1⟫_ℝ - (U z.1 - 1 / 2 * m * ‖cross Ω z.1‖ ^ 2)
  rw [norm_add_sq_real, real_inner_self_eq_norm_sq, real_inner_comm z.2.1]
  ring

/-- **Proposition (motion in a turning frame).** Let a point of mass `m` have a potential energy
`U(y)` that does not depend on `t` in the turning frame. Its Lagrangian in the coordinates `y` is
`L(y, v) = ½ m |v + Ω × y|² - U(y)`, and Lagrange's equations are
`m y'' = -∇U - 2m Ω × y' - m Ω × (Ω × y)`. In Lean the turning frame is a curve `A(t)` of linear
maps that keep the lengths, with `A' y = A(Ω × y)`, and the position in the frame at rest is
`A(t) y(t)`. The first part says that `L` is its kinetic energy minus `U`. -/
@[book "prop:lagm-rotating-frame"]
theorem rotating_frame {m : ℝ} {Ω : E3} {U : E3 → ℝ} {A : ℝ → E3 →L[ℝ] E3}
    (hA : ∀ t y, ‖A t y‖ = ‖y‖) (hA' : ∀ t, HasDerivAt A ((A t).comp (crossL Ω)) t) {I : Set ℝ}
    {y v a : ℝ → E3} (hU : ∀ t ∈ I, ContDiffAt ℝ 1 U (y t)) (hy : ∀ t ∈ I, HasDerivAt y (v t) t)
    (hv : ∀ t ∈ I, HasDerivAt v (a t) t) :
    (∀ t ∈ I, ∃ x', HasDerivAt (fun s => A s (y s)) x' t ∧
      1 / 2 * m * ‖x'‖ ^ 2 - U (y t) = frameL m Ω U (y t, v t, t)) ∧
    (IsMotion (frameL m Ω U) I y v ↔ ∀ t ∈ I, m • a t
      = -gradient U (y t) - (2 * m) • cross Ω (v t) - m • cross Ω (cross Ω (y t))) := by
  constructor
  · intro t ht
    refine ⟨_, (hA' t).clm_apply (hy t ht), ?_⟩
    have h1 : ((A t).comp (crossL Ω)) (y t) + (A t) (v t) = A t (v t + cross Ω (y t)) := by
      rw [map_add, add_comm]
      rfl
    rw [h1, hA]
    rfl
  · have hn : ContDiff ℝ 1 fun p : E3 × ℝ => 1 / 2 * m * ‖crossL Ω p.1‖ ^ 2 :=
      contDiff_const.mul (((crossL Ω).contDiff.comp contDiff_fst).norm_sq ℝ)
    have hU1 : ∀ t ∈ I, ContDiffAt ℝ 1 (fun p : E3 × ℝ => U p.1) (y t, t) := fun t ht =>
      ContDiffAt.comp (y t, t) (g := U) (hU t ht) contDiffAt_fst
    rw [frameL_eq, isMotion_mechL (a := a) (fun _ u w => ?_) (fun _ _ => contDiffAt_const)
      (fun t _ => (frameB m Ω).contDiff.contDiffAt)
      (fun t ht => (hU1 t ht).sub hn.contDiffAt) hy hv]
    · refine forall₂_congr fun t ht => ?_
      have hd : ∀ w, fderiv ℝ (fun p : E3 × ℝ => U p.1 - 1 / 2 * m * ‖crossL Ω p.1‖ ^ 2) (y t, t)
          (w, 0) = ⟪gradient U (y t), w⟫_ℝ - m * ⟪cross Ω (y t), cross Ω w⟫_ℝ := fun w => by
        have h1 : HasFDerivAt (fun y => U y - 1 / 2 * m * ‖crossL Ω y‖ ^ 2) _ (y t) :=
          ((hU t ht).differentiableAt (by simp)).hasFDerivAt.sub
            (((crossL Ω).hasFDerivAt (x := y t)).norm_sq.const_mul (1 / 2 * m))
        rw [fderiv_comp_fst (τ := fun y => U y - 1 / 2 * m * ‖crossL Ω y‖ ^ 2) t
          h1.differentiableAt, h1.fderiv]
        change fderiv ℝ U (y t) w - 1 / 2 * m * (2 • ⟪cross Ω (y t), cross Ω w⟫_ℝ)
          = ⟪(InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ U (y t)), w⟫_ℝ - _
        rw [InnerProductSpace.toDual_symm_apply, two_nsmul]
        ring
      have key : ∀ w, mechEL (fun _ => m • ip) (frameB m Ω)
          (fun p => U p.1 - 1 / 2 * m * ‖crossL Ω p.1‖ ^ 2) (y t) (v t) (a t) t w
            = ⟪m • a t - (-gradient U (y t) - (2 * m) • cross Ω (v t)
              - m • cross Ω (cross Ω (y t))), w⟫_ℝ := fun w => by
        rw [mechEL, hd, ContinuousLinearMap.fderiv, fderiv_fun_const]
        change m * ⟪a t, w⟫_ℝ + 0 + m * ⟪cross Ω (v t), w⟫_ℝ - 1 / 2 * 0 - m * ⟪cross Ω w, v t⟫_ℝ
          + _ = _
        have h1 : ⟪cross Ω w, v t⟫_ℝ = -⟪cross Ω (v t), w⟫_ℝ := by
          rw [inner_cross_swap, real_inner_comm]
        have h2 : ⟪cross Ω (y t), cross Ω w⟫_ℝ = -⟪cross Ω (cross Ω (y t)), w⟫_ℝ := by
          rw [inner_cross_swap Ω (cross Ω (y t)) w, neg_neg]
        rw [h1, h2, inner_sub_left, inner_sub_left, inner_sub_left, inner_neg_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
        ring
      constructor
      · intro h
        exact sub_eq_zero.mp (ext_inner_right ℝ fun w => by rw [← key, h w, inner_zero_left])
      · intro h w
        rw [key, h, sub_self, inner_zero_left]
    · change m * ⟪u, w⟫_ℝ = m * ⟪w, u⟫_ℝ
      rw [real_inner_comm]

end Frame

/-! ### The bead on the hoop -/

section Hoop

/-- The field `(q, v) ↦ (v, f(q))` of the equation `q'' = f(q)`. -/
def newtonField (f : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (x.2, f x.1)

theorem newton_energy {f V : ℝ → ℝ} (hV : ∀ q, HasDerivAt V (-f q) q) {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : SolvesOn (newtonField f) T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    1 / 2 * ((x t).2 * (x t).2) + V (x t).1 = 1 / 2 * ((x 0).2 * (x 0).2) + V (x 0).1 := by
  have h1 : ∀ s ∈ Icc 0 T,
      HasDerivAt (fun s => 1 / 2 * ((x s).2 * (x s).2) + V (x s).1) 0 s := fun s hs => by
    have h2 : HasDerivAt (fun s => (x s).1) (x s).2 s := by
      have h := HasFDerivAt.comp_hasDerivAt s (l := Prod.fst) (f := x)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := x s)) (hx s hs)
      exact h
    have h3 : HasDerivAt (fun s => (x s).2) (f (x s).1) s := by
      have h := HasFDerivAt.comp_hasDerivAt s (l := Prod.snd) (f := x)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := x s)) (hx s hs)
      exact h
    have h4 : HasDerivAt (fun s => V (x s).1) (-f (x s).1 * (x s).2) s :=
      HasDerivAt.comp (h₂ := V) s (hV (x s).1) h2
    refine (((h3.mul h3).const_mul (1 / 2)).add h4).congr_deriv ?_
    ring
  exact constant_of_has_deriv_right_zero (f := fun s => 1 / 2 * ((x s).2 * (x s).2) + V (x s).1)
    (fun s hs => (h1 s hs).continuousAt.continuousWithinAt)
    (fun s hs => (h1 s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) t ht

theorem abs_fst_le {p r : ℝ} {x : ℝ × ℝ} (hx : x ∈ Metric.closedBall ((p, 0) : ℝ × ℝ) r) :
    |x.1 - p| ≤ r := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hx
  exact hx.1

theorem continuous_newton_energy {f V : ℝ → ℝ} (hV : ∀ q, HasDerivAt V (-f q) q) :
    Continuous fun x : ℝ × ℝ => 1 / 2 * (x.2 * x.2) + V x.1 :=
  (continuous_const.mul (continuous_snd.mul continuous_snd)).add
    ((continuous_iff_continuousAt.mpr fun q => (hV q).continuousAt).comp continuous_fst)

/-- A strict local minimum of the potential is a stable equilibrium of `q'' = -V'(q)`. -/
theorem isStable_newton {f V : ℝ → ℝ} (hV : ∀ q, HasDerivAt V (-f q) q) {p r : ℝ} (hr : 0 < r)
    (hp : f p = 0) (hmin : ∀ q, |q - p| ≤ r → q ≠ p → V p < V q) :
    IsStable (newtonField f) (p, 0) := by
  refine isStable_of_lyapunov (F := fun x => 1 / 2 * (x.2 * x.2) + V x.1) (Prod.ext rfl hp) hr
    (continuous_newton_energy hV).continuousOn (fun x hx hne => ?_)
    fun T hT x hx _ => (newton_energy hV hx ⟨hT, le_rfl⟩).le
  change 1 / 2 * ((0 : ℝ) * 0) + V p < _
  by_cases h : x.1 = p
  · have h2 : x.2 ≠ 0 := fun h0 => hne (Prod.ext h h0)
    have h3 := mul_self_pos.mpr h2
    rw [h]
    linarith
  · have h2 := hmin x.1 (abs_fst_le hx) h
    linarith [mul_self_nonneg x.2]

/-- A strict local maximum of the potential where the force points away is an unstable
equilibrium. -/
theorem not_isStable_newton {f V : ℝ → ℝ} (hV : ∀ q, HasDerivAt V (-f q) q) (hf : ContDiff ℝ 1 f)
    {p r : ℝ} (hr : 0 < r) (hmax : ∀ q, |q - p| ≤ r → q ≠ p → V q < V p)
    (hout : ∀ q, |q - p| ≤ r → q ≠ p → 0 < (q - p) * f q) :
    ¬IsStable (newtonField f) (p, 0) := by
  have hfield : ContDiff ℝ 1 (newtonField f) := contDiff_snd.prodMk (hf.comp contDiff_fst)
  refine not_isStable_of_growth (W := fun x => (x.1 - p) * x.2)
    (W' := fun x => (x.1 - p) • ContinuousLinearMap.snd ℝ ℝ ℝ
      + x.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) hr (fun x _ => hfield.contDiffAt)
    (fun x _ => (hasFDerivAt_fst.sub_const p).mul hasFDerivAt_snd) fun δ hδ => ?_
  obtain ⟨d, hd, hd1, hd2⟩ : ∃ d > 0, d < δ ∧ d ≤ r :=
    ⟨min (δ / 2) r, lt_min (half_pos hδ) hr, (min_le_left _ _).trans_lt (half_lt_self hδ),
      min_le_right _ _⟩
  have hnorm : ‖((p + d, 0) : ℝ × ℝ) - (p, 0)‖ = d := by
    rw [Prod.mk_sub_mk, add_sub_cancel_left, sub_self, Prod.norm_mk, norm_zero,
      max_eq_left (norm_nonneg _), Real.norm_of_nonneg hd.le]
  refine ⟨(p + d, 0), by rw [hnorm]; exact hd1, ?_⟩
  set K : Set (ℝ × ℝ) := Metric.closedBall (p, 0) r ∩
    {x | 1 / 2 * (x.2 * x.2) + V x.1 = V (p + d)} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_eq (continuous_newton_energy hV) continuous_const)
  have hx₀ : ((p + d, 0) : ℝ × ℝ) ∈ K := by
    refine ⟨mem_closedBall_iff_norm.mpr (hnorm.trans_le hd2), ?_⟩
    change 1 / 2 * ((0 : ℝ) * 0) + V (p + d) = V (p + d)
    ring
  have hcont : Continuous fun x : ℝ × ℝ => (x.1 - p) * f x.1 + x.2 * x.2 :=
    ((continuous_fst.sub continuous_const).mul (hf.continuous.comp continuous_fst)).add
      (continuous_snd.mul continuous_snd)
  obtain ⟨y, hy, hmin⟩ := hKc.exists_isMinOn ⟨_, hx₀⟩ hcont.continuousOn
  have hVd : V (p + d) < V p := hmax _ (by rw [add_sub_cancel_left, abs_of_pos hd]; exact hd2)
    (by linarith)
  have hyp : y.1 ≠ p := fun h => by
    have h1 : 1 / 2 * (y.2 * y.2) + V y.1 = V (p + d) := hy.2
    rw [h] at h1
    linarith [mul_self_nonneg y.2]
  refine ⟨(y.1 - p) * f y.1 + y.2 * y.2,
    by linarith [hout _ (abs_fst_le hy.1) hyp, mul_self_nonneg y.2],
    fun T hT x h0 hx hin => ?_⟩
  have h1 := newton_energy hV hx ⟨hT, le_rfl⟩
  rw [h0] at h1
  change _ = 1 / 2 * ((0 : ℝ) * 0) + V (p + d) at h1
  have h2 : x T ∈ K := ⟨hin T ⟨hT, le_rfl⟩, by
    change 1 / 2 * ((x T).2 * (x T).2) + V (x T).1 = V (p + d)
    rw [h1]
    ring⟩
  exact hmin h2

/-- The Lagrangian of the bead on the turning hoop,
`L = ½ m R² (v² + Ω² sin² q) + m g R cos q`. -/
noncomputable def hoopL (m g R Ω : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  1 / 2 * m * R ^ 2 * (z.2.1 ^ 2 + Ω ^ 2 * Real.sin z.1 ^ 2) + m * g * R * Real.cos z.1

/-- The right side of the equation `q'' = Ω² sin q cos q - (g/R) sin q` of the bead. -/
noncomputable def hoopForce (g R Ω q : ℝ) : ℝ :=
  Ω ^ 2 * Real.sin q * Real.cos q - g / R * Real.sin q

/-- The potential `V(q) = -(g/R) cos q - (Ω²/2) sin² q` of the bead. -/
noncomputable def hoopPotential (g R Ω q : ℝ) : ℝ :=
  -(g / R) * Real.cos q - Ω ^ 2 / 2 * (Real.sin q * Real.sin q)

theorem hasDerivAt_hoopPotential (g R Ω q : ℝ) :
    HasDerivAt (hoopPotential g R Ω) (-hoopForce g R Ω q) q := by
  refine (((Real.hasDerivAt_cos q).const_mul (-(g / R))).sub
    (((Real.hasDerivAt_sin q).mul (Real.hasDerivAt_sin q)).const_mul (Ω ^ 2 / 2))).congr_deriv ?_
  rw [hoopForce]
  ring

/-- The equation of the bead is Lagrange's equation of `hoopL`. -/
theorem hoop_equation {m g R Ω : ℝ} (hm : m ≠ 0) (hR : R ≠ 0) {I : Set ℝ} {q v a : ℝ → ℝ}
    (hq : ∀ t ∈ I, HasDerivAt q (v t) t) (hv : ∀ t ∈ I, HasDerivAt v (a t) t) :
    IsMotion (hoopL m g R Ω) I q v ↔ ∀ t ∈ I, a t = hoopForce g R Ω (q t) := by
  have h1 : hoopL m g R Ω = mechL (fun _ => (m * R ^ 2) • ip) (fun _ => 0)
      (fun p => m * R ^ 2 * hoopPotential g R Ω p.1) := by
    funext z
    change _ = 1 / 2 * (m * R ^ 2 * (z.2.1 * z.2.1)) + 0 - m * R ^ 2 * hoopPotential g R Ω z.1
    rw [hoopL, hoopPotential]
    field_simp
    ring
  have h2 : ∀ x, HasDerivAt (fun x => m * R ^ 2 * hoopPotential g R Ω x)
      (m * R ^ 2 * -hoopForce g R Ω x) x := fun x =>
    (hasDerivAt_hoopPotential g R Ω x).const_mul _
  have h3 : ContDiff ℝ 1 fun p : ℝ × ℝ => m * R ^ 2 * hoopPotential g R Ω p.1 := by
    have h4 : ContDiff ℝ 1 (hoopPotential g R Ω) := (contDiff_const.mul Real.contDiff_cos).sub
      (contDiff_const.mul (Real.contDiff_sin.mul Real.contDiff_sin))
    exact contDiff_const.mul (h4.comp contDiff_fst)
  rw [h1, isMotion_mechL (a := a) (fun _ u w => ?_) (fun _ _ => contDiffAt_const)
    (fun _ _ => contDiffAt_const) (fun _ _ => h3.contDiffAt) hq hv]
  · refine forall₂_congr fun t _ => ?_
    have key : ∀ w, mechEL (fun _ => (m * R ^ 2) • ip) (fun _ => 0)
        (fun p => m * R ^ 2 * hoopPotential g R Ω p.1) (q t) (v t) (a t) t w
          = m * R ^ 2 * w * (a t - hoopForce g R Ω (q t)) := fun w => by
      rw [mechEL, fderiv_comp_fst (τ := fun x => m * R ^ 2 * hoopPotential g R Ω x) t
        (h2 _).differentiableAt, (h2 _).hasFDerivAt.fderiv, fderiv_fun_const, fderiv_fun_const]
      change m * R ^ 2 * (w * a t) + 0 + 0 - 1 / 2 * 0 - 0
        + w * (m * R ^ 2 * -hoopForce g R Ω (q t)) = _
      ring
    constructor
    · intro h
      have h4 := h 1
      rw [key] at h4
      exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left
        (mul_ne_zero (mul_ne_zero hm (pow_ne_zero 2 hR)) one_ne_zero))
    · intro h w
      rw [key, h, sub_self, mul_zero]
  · change m * R ^ 2 * (w * u) = m * R ^ 2 * (u * w)
    ring

theorem mul_sin_pos {q : ℝ} (h : |q| < Real.pi) (h0 : q ≠ 0) : 0 < q * Real.sin q := by
  rw [abs_lt] at h
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · exact mul_pos_of_neg_of_neg h1 (Real.sin_neg_of_neg_of_neg_pi_lt h1 h.1)
  · exact mul_pos h1 (Real.sin_pos_of_pos_of_lt_pi h1 h.2)

theorem cos_lt_one_of_abs {q : ℝ} (h : |q| ≤ Real.pi) (h0 : q ≠ 0) : Real.cos q < 1 := by
  rw [← Real.cos_abs, ← Real.cos_zero]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h (abs_pos.mpr h0)

theorem hoopPotential_sub_zero (g R Ω q : ℝ) : hoopPotential g R Ω q - hoopPotential g R Ω 0
    = (1 - Real.cos q) * (g / R - Ω ^ 2 * (1 + Real.cos q) / 2) := by
  rw [hoopPotential, hoopPotential, Real.sin_zero, Real.cos_zero]
  linear_combination (-(Ω ^ 2 / 2)) * Real.sin_sq_add_cos_sq q

theorem hoop_unstable_pi {g R : ℝ} (Ω : ℝ) (hg : 0 < g / R) :
    ¬IsStable (newtonField (hoopForce g R Ω)) (Real.pi, 0) := by
  have hf : ContDiff ℝ 1 (hoopForce g R Ω) :=
    ((contDiff_const.mul Real.contDiff_sin).mul Real.contDiff_cos).sub
      (contDiff_const.mul Real.contDiff_sin)
  have hs : ∀ q, |q - Real.pi| ≤ 1 → q ≠ Real.pi → 0 < Real.cos (q - Real.pi) ∧
      Real.cos (q - Real.pi) < 1 ∧ 0 < (q - Real.pi) * Real.sin (q - Real.pi) ∧
      Real.sin q = -Real.sin (q - Real.pi) ∧ Real.cos q = -Real.cos (q - Real.pi) := by
    intro q h1 h2
    have h3 := sub_ne_zero.mpr h2
    have h4 := Real.pi_gt_three
    have h5 := abs_le.mp h1
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩,
      cos_lt_one_of_abs (by linarith) h3, mul_sin_pos (by linarith) h3, ?_, ?_⟩
    · rw [Real.sin_sub_pi, neg_neg]
    · rw [Real.cos_sub_pi, neg_neg]
  refine not_isStable_newton (hasDerivAt_hoopPotential g R Ω) hf one_pos (fun q h1 h2 => ?_)
    fun q h1 h2 => ?_
  · obtain ⟨-, h4, -, h6, h7⟩ := hs q h1 h2
    rw [hoopPotential, hoopPotential, Real.sin_pi, Real.cos_pi, h7]
    have h8 := mul_pos hg (sub_pos.mpr h4)
    have h9 := mul_nonneg (sq_nonneg Ω) (mul_self_nonneg (Real.sin q))
    nlinarith
  · obtain ⟨h3, -, h5, h6, h7⟩ := hs q h1 h2
    rw [hoopForce, h6, h7]
    have h8 : 0 < Ω ^ 2 * Real.cos (q - Real.pi) + g / R :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg Ω) h3.le) hg
    refine (mul_pos h5 h8).trans_eq ?_
    ring

/-- **Proposition (the equilibria of the bead).** 1. If `Ω² ≤ g/R`, the equilibria in `(-π, π]` are
`0` and `π`. The lowest point `0` is stable, and `π` is unstable. 2. If `Ω² > g/R`, there are two
more equilibria `±q_*` with `cos q_* = g/(R Ω²)`. They are stable, and `0` and `π` are unstable.
Small oscillations about `±q_*` have the frequency `Ω sin q_*`. In Lean the last part says that the
derivative of the right side at `±q_*` is `-(Ω sin q_*)²`. The equation is Lagrange's equation of
the bead by `hoop_equation`. -/
@[book "prop:lagm-hoop"]
theorem hoop_equilibria {g R : ℝ} (hg : 0 < g) (hR : 0 < R) (Ω : ℝ) :
    (Ω ^ 2 ≤ g / R → (∀ q ∈ Ioc (-Real.pi) Real.pi, hoopForce g R Ω q = 0 ↔ q = 0 ∨ q = Real.pi) ∧
      IsStable (newtonField (hoopForce g R Ω)) (0, 0) ∧
      ¬IsStable (newtonField (hoopForce g R Ω)) (Real.pi, 0)) ∧
    (g / R < Ω ^ 2 → ∃ qs ∈ Ioo 0 (Real.pi / 2), Real.cos qs = g / (R * Ω ^ 2) ∧
      (∀ q ∈ Ioc (-Real.pi) Real.pi,
        hoopForce g R Ω q = 0 ↔ q = 0 ∨ q = Real.pi ∨ q = qs ∨ q = -qs) ∧
      IsStable (newtonField (hoopForce g R Ω)) (qs, 0) ∧
      IsStable (newtonField (hoopForce g R Ω)) (-qs, 0) ∧
      ¬IsStable (newtonField (hoopForce g R Ω)) (0, 0) ∧
      ¬IsStable (newtonField (hoopForce g R Ω)) (Real.pi, 0) ∧
      HasDerivAt (hoopForce g R Ω) (-(Ω * Real.sin qs) ^ 2) qs ∧
      HasDerivAt (hoopForce g R Ω) (-(Ω * Real.sin qs) ^ 2) (-qs)) := by
  have hgR : 0 < g / R := div_pos hg hR
  have hpi := Real.pi_gt_three
  have hzero : ∀ q ∈ Ioc (-Real.pi) Real.pi,
      hoopForce g R Ω q = 0 ↔ (q = 0 ∨ q = Real.pi) ∨ Ω ^ 2 * Real.cos q = g / R := by
    intro q hq
    have h1 : hoopForce g R Ω q = Real.sin q * (Ω ^ 2 * Real.cos q - g / R) := by
      rw [hoopForce]
      ring
    rw [h1, mul_eq_zero, sub_eq_zero]
    refine or_congr ⟨fun h => ?_, ?_⟩ Iff.rfl
    · rcases hq.2.lt_or_eq with h2 | h2
      · exact Or.inl ((Real.sin_eq_zero_iff_of_lt_of_lt hq.1 h2).mp h)
      · exact Or.inr h2
    · rintro (rfl | rfl)
      · exact Real.sin_zero
      · exact Real.sin_pi
  constructor
  · intro hΩ
    refine ⟨fun q hq => (hzero q hq).trans ⟨?_, Or.inl⟩, ?_, hoop_unstable_pi Ω hgR⟩
    · rintro (h | h)
      · exact h
      · have h1 : Real.cos q = 1 := by
          have h2 := Real.cos_le_one q
          have h3 : 0 < Ω ^ 2 := by
            rcases (sq_nonneg Ω).lt_or_eq with h4 | h4
            · exact h4
            · rw [← h4, zero_mul] at h
              exact absurd h hgR.ne
          nlinarith
        by_contra hne
        have h2 : q ≠ 0 := fun h0 => hne (Or.inl h0)
        exact absurd h1 (cos_lt_one_of_abs (abs_le.mpr ⟨hq.1.le, hq.2⟩) h2).ne
    · refine isStable_newton (hasDerivAt_hoopPotential g R Ω) one_pos ?_ fun q h1 h2 => ?_
      · rw [hoopForce, Real.sin_zero]
        ring
      · rw [sub_zero] at h1
        have h3 := cos_lt_one_of_abs (by linarith) h2
        have h4 := Real.neg_one_le_cos q
        have h5 : 0 < g / R - Ω ^ 2 * (1 + Real.cos q) / 2 := by nlinarith
        have h6 := mul_pos (sub_pos.mpr h3) h5
        rw [← hoopPotential_sub_zero] at h6
        linarith
  · intro hΩ
    have hΩ0 : 0 < Ω ^ 2 := hgR.trans hΩ
    have hΩne : Ω ≠ 0 := fun h => by
      rw [h] at hΩ0
      norm_num at hΩ0
    have hc0 : 0 < g / (R * Ω ^ 2) := by positivity
    have hc : Ω ^ 2 * (g / (R * Ω ^ 2)) = g / R := by field_simp
    have hc1 : g / (R * Ω ^ 2) < 1 := by nlinarith
    obtain ⟨qs, hqs⟩ : ∃ qs, qs = Real.arccos (g / (R * Ω ^ 2)) := ⟨_, rfl⟩
    have hcos : Real.cos qs = g / (R * Ω ^ 2) := by
      rw [hqs, Real.cos_arccos (by linarith) hc1.le]
    have hq0 : 0 < qs := by
      rw [hqs]
      exact Real.arccos_pos.mpr hc1
    have hq1 : qs < Real.pi / 2 := by
      rw [hqs]
      exact Real.arccos_lt_pi_div_two.mpr hc0
    have hcs : Ω ^ 2 * Real.cos qs = g / R := by rw [hcos, hc]
    have hinj : ∀ q, 0 ≤ q → q ≤ Real.pi → Real.cos q = Real.cos qs → q = qs := fun q h1 h2 h =>
      Real.injOn_cos ⟨h1, h2⟩ ⟨hq0.le, by linarith⟩ h
    have hfqs : hoopForce g R Ω qs = 0 := by
      rw [hoopForce]
      linear_combination Real.sin qs * hcs
    have hodd : ∀ q, hoopForce g R Ω (-q) = -hoopForce g R Ω q := fun q => by
      rw [hoopForce, hoopForce, Real.sin_neg, Real.cos_neg]
      ring
    have heven : ∀ q, hoopPotential g R Ω (-q) = hoopPotential g R Ω q := fun q => by
      rw [hoopPotential, hoopPotential, Real.sin_neg, Real.cos_neg]
      ring
    have hmin : ∀ q, |q - qs| ≤ qs → q ≠ qs → hoopPotential g R Ω qs < hoopPotential g R Ω q := by
      intro q h1 h2
      have h3 := abs_le.mp h1
      have h4 : Real.cos q - Real.cos qs ≠ 0 := fun h =>
        h2 (hinj q (by linarith) (by linarith) (sub_eq_zero.mp h))
      have h5 : 0 < Ω ^ 2 / 2 * ((Real.cos q - Real.cos qs) * (Real.cos q - Real.cos qs)) :=
        mul_pos (half_pos hΩ0) (mul_self_pos.mpr h4)
      have h6 : hoopPotential g R Ω q - hoopPotential g R Ω qs
          = Ω ^ 2 / 2 * ((Real.cos q - Real.cos qs) * (Real.cos q - Real.cos qs)) := by
        rw [hoopPotential, hoopPotential]
        linear_combination (Real.cos q - Real.cos qs) * hcs
          - Ω ^ 2 / 2 * Real.sin_sq_add_cos_sq q + Ω ^ 2 / 2 * Real.sin_sq_add_cos_sq qs
      linarith
    have hder : ∀ q, Real.cos q = Real.cos qs → Real.sin q ^ 2 = Real.sin qs ^ 2 →
        HasDerivAt (hoopForce g R Ω) (-(Ω * Real.sin qs) ^ 2) q := fun q h1 h2 => by
      refine ((((Real.hasDerivAt_sin q).const_mul (Ω ^ 2)).mul (Real.hasDerivAt_cos q)).sub
        ((Real.hasDerivAt_sin q).const_mul (g / R))).congr_deriv ?_
      rw [h1]
      linear_combination Real.cos qs * hcs - Ω ^ 2 * h2
    refine ⟨qs, ⟨hq0, hq1⟩, hcos, fun q hq => (hzero q hq).trans ?_, ?_, ?_, ?_,
      hoop_unstable_pi Ω hgR, hder qs rfl rfl, hder (-qs) (Real.cos_neg qs) (by
        rw [Real.sin_neg, neg_sq])⟩
    · rw [or_assoc]
      refine or_congr Iff.rfl (or_congr Iff.rfl ⟨fun h => ?_, ?_⟩)
      · have h1 : Real.cos |q| = Real.cos qs := by
          rw [Real.cos_abs]
          exact mul_left_cancel₀ hΩ0.ne' (h.trans hcs.symm)
        have h2 := hinj |q| (abs_nonneg q) (abs_le.mpr ⟨hq.1.le, hq.2⟩) h1
        exact (abs_eq hq0.le).mp h2
      · rintro (rfl | rfl)
        · exact hcs
        · rw [Real.cos_neg]
          exact hcs
    · exact isStable_newton (hasDerivAt_hoopPotential g R Ω) hq0 hfqs hmin
    · refine isStable_newton (hasDerivAt_hoopPotential g R Ω) hq0 (by rw [hodd, hfqs, neg_zero])
        fun q h1 h2 => ?_
      rw [heven, ← heven q]
      refine hmin (-q) ?_ fun h => h2 (by rw [← h, neg_neg])
      rwa [← abs_neg, neg_sub, sub_neg_eq_add, add_comm, ← sub_neg_eq_add]
    · have hf : ContDiff ℝ 1 (hoopForce g R Ω) :=
        ((contDiff_const.mul Real.contDiff_sin).mul Real.contDiff_cos).sub
          (contDiff_const.mul Real.contDiff_sin)
      have hnear : ∀ q, |q| ≤ qs / 2 → g / R < Ω ^ 2 * Real.cos q := fun q h => by
        rw [← hcs, ← Real.cos_abs q]
        exact mul_lt_mul_of_pos_left (Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg q)
          (by linarith) (by linarith)) hΩ0
      refine not_isStable_newton (hasDerivAt_hoopPotential g R Ω) hf (half_pos hq0)
        (fun q h1 h2 => ?_) fun q h1 h2 => ?_
      · rw [sub_zero] at h1
        have h3 := cos_lt_one_of_abs (by linarith) h2
        have h4 : 0 < Ω ^ 2 * (1 + Real.cos q) / 2 - g / R := by linarith [hnear q h1]
        have h5 := mul_pos (sub_pos.mpr h3) h4
        have h6 := hoopPotential_sub_zero g R Ω q
        linarith
      · rw [sub_zero] at h1 ⊢
        have h3 := mul_sin_pos (by linarith) h2
        have h4 := mul_pos h3 (sub_pos.mpr (hnear q h1))
        rw [hoopForce]
        linarith

end Hoop

/-! ### Forces that depend on the velocity -/

section Magnetic

/-- The curl of a vector field with the derivative `D`: its first coordinate is
`∂₂A₃ - ∂₃A₂`, and the others follow by turning the indices. -/
noncomputable def curlOf (D : E3 →L[ℝ] E3) : E3 :=
  WithLp.toLp 2 ![D (EuclideanSpace.single 1 1) 2 - D (EuclideanSpace.single 2 1) 1,
    D (EuclideanSpace.single 2 1) 0 - D (EuclideanSpace.single 0 1) 2,
    D (EuclideanSpace.single 0 1) 1 - D (EuclideanSpace.single 1 1) 0]

theorem apply3 (D : E3 →L[ℝ] E3) (w : E3) (i : Fin 3) :
    D w i = w 0 * D (EuclideanSpace.single 0 1) i + w 1 * D (EuclideanSpace.single 1 1) i
      + w 2 * D (EuclideanSpace.single 2 1) i := by
  have h : w = w 0 • EuclideanSpace.single 0 (1 : ℝ) + w 1 • EuclideanSpace.single 1 (1 : ℝ)
      + w 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    refine ext3 ?_ ?_ ?_ <;> simp
  conv_lhs => rw [h, map_add, map_add, map_smul, map_smul, map_smul]
  rfl

/-- The rule `v × curl A = ∇(A · v) - (v · ∇) A`. -/
theorem inner_cross_curlOf (D : E3 →L[ℝ] E3) (v w : E3) :
    ⟪cross v (curlOf D), w⟫_ℝ = ⟪D w, v⟫_ℝ - ⟪D v, w⟫_ℝ := by
  have h0 : curlOf D 0
      = D (EuclideanSpace.single 1 1) 2 - D (EuclideanSpace.single 2 1) 1 := rfl
  have h1 : curlOf D 1
      = D (EuclideanSpace.single 2 1) 0 - D (EuclideanSpace.single 0 1) 2 := rfl
  have h2 : curlOf D 2
      = D (EuclideanSpace.single 0 1) 1 - D (EuclideanSpace.single 1 1) 0 := rfl
  rw [inner3, inner3, inner3, cross_zero_apply, cross_one_apply, cross_two_apply, h0, h1, h2,
    apply3 D w 0, apply3 D w 1, apply3 D w 2, apply3 D v 0, apply3 D v 1, apply3 D v 2]
  ring

/-- The Lagrangian `½ m |v|² + e A(x, t) · v - e φ(x, t)` of a charged particle. -/
noncomputable def chargeL (m e : ℝ) (A : E3 × ℝ → E3) (φ : E3 × ℝ → ℝ) (z : E3 × E3 × ℝ) : ℝ :=
  1 / 2 * m * ‖z.2.1‖ ^ 2 + e * ⟪A (z.1, z.2.2), z.2.1⟫_ℝ - e * φ (z.1, z.2.2)

/-- The electric field `E = -∇φ - ∂A/∂t`. -/
noncomputable def electricField (A : E3 × ℝ → E3) (φ : E3 × ℝ → ℝ) (x : E3) (t : ℝ) : E3 :=
  -gradient (fun y => φ (y, t)) x - fderiv ℝ A (x, t) (0, 1)

/-- The magnetic field `B = curl A`. -/
noncomputable def magneticField (A : E3 × ℝ → E3) (x : E3) (t : ℝ) : E3 :=
  curlOf ((fderiv ℝ A (x, t)).comp (ContinuousLinearMap.inl ℝ E3 ℝ))

theorem chargeL_eq (m e : ℝ) (A : E3 × ℝ → E3) (φ : E3 × ℝ → ℝ) : chargeL m e A φ
    = mechL (fun _ => m • ip) (fun p => (e • ip) (A p)) (fun p => e * φ p) := by
  funext z
  change _ = 1 / 2 * (m * ⟪z.2.1, z.2.1⟫_ℝ) + e * ⟪A (z.1, z.2.2), z.2.1⟫_ℝ - e * φ (z.1, z.2.2)
  rw [chargeL, real_inner_self_eq_norm_sq]
  ring

/-- **Proposition (the Lorentz force).** The Lagrangian
`L(x, v, t) = ½ m |v|² + e A(x, t) · v - e φ(x, t)` has the Lagrange equations
`m x'' = e (E + x' × B)`. Its energy function is `½ m |v|² + e φ`. Here `E = -∇φ - ∂A/∂t` and
`B = curl A`. -/
@[book "prop:lagm-lorentz"]
theorem lorentz_force {m e : ℝ} {A : E3 × ℝ → E3} {φ : E3 × ℝ → ℝ} {I : Set ℝ} {x v a : ℝ → E3}
    (hA : ∀ t ∈ I, ContDiffAt ℝ 1 A (x t, t)) (hφ : ∀ t ∈ I, ContDiffAt ℝ 1 φ (x t, t))
    (hx : ∀ t ∈ I, HasDerivAt x (v t) t) (hv : ∀ t ∈ I, HasDerivAt v (a t) t) :
    (IsMotion (chargeL m e A φ) I x v ↔ ∀ t ∈ I, m • a t
      = e • (electricField A φ (x t) t + cross (v t) (magneticField A (x t) t))) ∧
    ∀ y w t, DifferentiableAt ℝ A (y, t) → DifferentiableAt ℝ φ (y, t) →
      energy (chargeL m e A φ) (y, w, t) = 1 / 2 * m * ‖w‖ ^ 2 + e * φ (y, t) := by
  have hsym : ∀ (_ : E3) (u w : E3), (m • ip : E3 →L[ℝ] E3 →L[ℝ] ℝ) u w = (m • ip) w u :=
    fun _ u w => by
      change m * ⟪u, w⟫_ℝ = m * ⟪w, u⟫_ℝ
      rw [real_inner_comm]
  constructor
  · have hb : ∀ t ∈ I, ContDiffAt ℝ 1
        (fun p : E3 × ℝ => (e • ip : E3 →L[ℝ] E3 →L[ℝ] ℝ) (A p)) (x t, t) := fun t ht =>
      ContDiffAt.comp (x t, t) (g := fun y : E3 => (e • ip : E3 →L[ℝ] E3 →L[ℝ] ℝ) y)
        (e • ip : E3 →L[ℝ] E3 →L[ℝ] ℝ).contDiff.contDiffAt (hA t ht)
    have hU : ∀ t ∈ I, ContDiffAt ℝ 1 (fun p : E3 × ℝ => e * φ p) (x t, t) := fun t ht =>
      contDiffAt_const.mul (hφ t ht)
    rw [chargeL_eq, isMotion_mechL (a := a) hsym (fun _ _ => contDiffAt_const) hb hU hx hv]
    refine forall₂_congr fun t ht => ?_
    have hAd := (hA t ht).differentiableAt (by simp)
    have hφd := (hφ t ht).differentiableAt (by simp)
    have h1 : fderiv ℝ (fun p => (e • ip : E3 →L[ℝ] E3 →L[ℝ] ℝ) (A p)) (x t, t)
        = (e • ip : E3 →L[ℝ] E3 →L[ℝ] ℝ).comp (fderiv ℝ A (x t, t)) :=
      (HasFDerivAt.comp (x t, t) (g := (e • ip : E3 →L[ℝ] E3 →L[ℝ] ℝ))
        (ContinuousLinearMap.hasFDerivAt _) hAd.hasFDerivAt).fderiv
    have h2 : ∀ w, fderiv ℝ (fun p => e * φ p) (x t, t) (w, 0)
        = e * ⟪gradient (fun y => φ (y, t)) (x t), w⟫_ℝ := fun w => by
      rw [(hφd.hasFDerivAt.const_mul e).fderiv, fderiv_time_slice hφd]
      rfl
    have h3 : fderiv ℝ A (x t, t) (v t, 1)
        = fderiv ℝ A (x t, t) (v t, 0) + fderiv ℝ A (x t, t) (0, 1) := by
      rw [← map_add]
      simp
    have key : ∀ w, mechEL (fun _ => m • ip) (fun p => (e • ip) (A p)) (fun p => e * φ p) (x t)
        (v t) (a t) t w = ⟪m • a t - e • (electricField A φ (x t) t
          + cross (v t) (magneticField A (x t) t)), w⟫_ℝ := fun w => by
      rw [mechEL, h1, h2, fderiv_fun_const]
      change m * ⟪a t, w⟫_ℝ + 0 + e * ⟪fderiv ℝ A (x t, t) (v t, 1), w⟫_ℝ - 1 / 2 * 0
        - e * ⟪fderiv ℝ A (x t, t) (w, 0), v t⟫_ℝ + _ = _
      have h4 : ⟪cross (v t) (magneticField A (x t) t), w⟫_ℝ
          = ⟪fderiv ℝ A (x t, t) (w, 0), v t⟫_ℝ - ⟪fderiv ℝ A (x t, t) (v t, 0), w⟫_ℝ :=
        inner_cross_curlOf _ _ _
      rw [h3, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
        inner_add_left, h4, electricField, inner_sub_left, inner_neg_left]
      ring
    constructor
    · intro h
      exact sub_eq_zero.mp (ext_inner_right ℝ fun w => by rw [← key, h w, inner_zero_left])
    · intro h w
      rw [key, h, sub_self, inner_zero_left]
  · intro y w t h1 h2
    have h3 : DifferentiableAt ℝ (fun p => (e • ip : E3 →L[ℝ] E3 →L[ℝ] ℝ) (A p)) (y, t) :=
      (ContinuousLinearMap.differentiableAt _).comp (y, t) h1
    rw [energy, chargeL_eq, dv_mechL hsym _ (differentiableAt_const _) h3 (h2.const_mul e)]
    change m * ⟪w, w⟫_ℝ + e * ⟪A (y, t), w⟫_ℝ
      - (1 / 2 * (m * ⟪w, w⟫_ℝ) + e * ⟪A (y, t), w⟫_ℝ - e * φ (y, t)) = _
    rw [real_inner_self_eq_norm_sq]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Proposition (adding a time derivative).** Let `f` be a smooth function of `(q, t)`, and let
`L̃(q, v, t) = L(q, v, t) + ∂f/∂t(q, t) + ∑ ∂f/∂qⁱ(q, t) vⁱ`. Then `L`
and `L̃` have the same Lagrange equations. In Lean `Df(q, t)(v, 1)` is the added function, and the
expressions `d/dt ∂L/∂v - ∂L/∂q` of `L` and `L̃` agree along each curve of class `C²`. -/
@[book "prop:lagm-gauge"]
theorem gauge {L : E × E × ℝ → ℝ} {f : E × ℝ → ℝ} {I : Set ℝ} {q v a : ℝ → E}
    (hL : ∀ t ∈ I, ContDiffAt ℝ 2 L (q t, v t, t)) (hf : ∀ t ∈ I, ContDiffAt ℝ 3 f (q t, t))
    (hq : ∀ t ∈ I, HasDerivAt q (v t) t) (hv : ∀ t ∈ I, HasDerivAt v (a t) t) :
    (∀ t ∈ I, lagrangeExpr (fun z => L z + fderiv ℝ f (z.1, z.2.2) (z.2.1, 1)) q v t
      = lagrangeExpr L q v t) ∧
    (IsMotion (fun z => L z + fderiv ℝ f (z.1, z.2.2) (z.2.1, 1)) I q v ↔ IsMotion L I q v) := by
  have hg : ∀ t ∈ I, ContDiffAt ℝ 2 (fun z : E × E × ℝ => fderiv ℝ f (z.1, z.2.2) (z.2.1, 1))
      (q t, v t, t) := fun t ht =>
    contDiffAt_fst.comp _ (contDiffAt_snd.comp _ (contDiffAt_push (z := (q t, v t, t)) (hf t ht)))
  have key : ∀ t ∈ I, lagrangeExpr (fun z => L z + fderiv ℝ f (z.1, z.2.2) (z.2.1, 1)) q v t
      = lagrangeExpr L q v t := fun t ht => by
    have hz := hasDerivAt_state (hq t ht) (hv t ht)
    have h1 : (fun z : E × E × ℝ => fderiv ℝ f (z.1, z.2.2) (z.2.1, 1))
        = fun z => (fun x : ℝ × ℝ × ℝ => x.2.1) (push f z) := rfl
    -- the expression of the added function is `0`, since it comes from `L(x, w, t) = w` on `ℝ`
    have h2 : lagrangeExpr (fun z : E × E × ℝ => fderiv ℝ f (z.1, z.2.2) (z.2.1, 1)) q v t = 0 := by
      have h5 : ContDiffAt ℝ 2 (fun x : ℝ × ℝ × ℝ => x.2.1) (push f (q t, v t, t)) :=
        (contDiff_fst.comp contDiff_snd).contDiffAt
      rw [h1, lagrangeExpr_comp_push (L := fun x : ℝ × ℝ × ℝ => x.2.1) (hq t ht) (hv t ht)
        ((hf t ht).of_le (by norm_num)) h5]
      have h3 : lagrangeExpr (fun x : ℝ × ℝ × ℝ => x.2.1) (fun s => f (q s, s))
          (fun s => fderiv ℝ f (q s, s) (v s, 1)) t = 0 := by
        have h4 : ∀ z : ℝ × ℝ × ℝ, fderiv ℝ (fun x : ℝ × ℝ × ℝ => x.2.1) z
            = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) :=
          fun z => ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).fderiv
        rw [lagrangeExpr]
        simp only [dv, dq, h4, deriv_const]
        ext
        simp
      rw [h3, ContinuousLinearMap.zero_comp]
    have h5 : ∀ᶠ z in 𝓝 (q t, v t, t),
        fderiv ℝ (fun z => L z + fderiv ℝ f (z.1, z.2.2) (z.2.1, 1)) z
          = fderiv ℝ L z + fderiv ℝ (fun z => fderiv ℝ f (z.1, z.2.2) (z.2.1, 1)) z := by
      filter_upwards [(hL t ht).eventually (by simp), (hg t ht).eventually (by simp)] with z h6 h7
      exact fderiv_fun_add (h6.differentiableAt (by simp)) (h7.differentiableAt (by simp))
    have h6 : (fun s => dv (fun z => L z + fderiv ℝ f (z.1, z.2.2) (z.2.1, 1)) (q s, v s, s))
        =ᶠ[𝓝 t] fun s => dv L (q s, v s, s)
          + dv (fun z => fderiv ℝ f (z.1, z.2.2) (z.2.1, 1)) (q s, v s, s) := by
      filter_upwards [hz.continuousAt.eventually h5] with s hs
      rw [dv, hs, ContinuousLinearMap.add_comp]
      rfl
    have h7 := differentiableAt_dv_curve (hL t ht) (hq t ht).differentiableAt
      (hv t ht).differentiableAt
    have h8 := differentiableAt_dv_curve (hg t ht) (hq t ht).differentiableAt
      (hv t ht).differentiableAt
    rw [lagrangeExpr, h6.deriv_eq, deriv_fun_add h7 h8, dq, h5.self_of_nhds,
      ContinuousLinearMap.add_comp, add_sub_add_comm]
    exact add_eq_left.mpr h2
  refine ⟨key, ?_⟩
  rw [isMotion_iff hL hq hv, isMotion_iff (fun t ht => (hL t ht).add (hg t ht)) hq hv]
  exact forall₂_congr fun t ht => by rw [key t ht]

end Magnetic

end Math3.C8
