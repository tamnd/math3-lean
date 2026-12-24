/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Math3.C4.Ch01ConvexSets
import Math3.C4.Ch02ConvexFunctions
import Math3.Core

/-!
# C4 Chapter 3: Optimality conditions and KKT

This module states and proves results of Chapter 3 of the volume C4.

* The optimization problem with inequality and equality constraints, its feasible set, its
  optimal value and its minimizers; the existence of a minimizer.
* Convex programs, and their local minimizers.
* The tangent cone and the normal cone, the condition of the first order on a set, and this
  condition as a fixed point of the projection.
* Active constraints, the linearized cone, LICQ, MFCQ, KKT points and the critical cone.
* KKT points of convex programs are minimizers, Slater points, and the independence of the
  multipliers from the minimizer.

Not stated here: the conditions of the second order for unconstrained problems, the examples of
normal cones, the inclusion of the tangent cone in the linearized cone, the KKT theorem under
LICQ, the theorem of Fritz John, the result under MFCQ, the conditions of the second order with
constraints, the KKT theorem for convex programs under Slater's condition, the active set method
for quadratic programs and the check of the KKT conditions, the Markowitz portfolio and water
filling.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.C4.Kkt

open Set Filter Topology
open scoped RealInnerProductSpace

/-- **Definition (optimization problem).** Let `f, g_1, ..., g_m, h_1, ..., h_p` be functions
from `ℝ^n` to `ℝ`. The problem "minimize `f(x)` subject to `g_i(x) ≤ 0` and `h_j(x) = 0`" has
the objective function `f`, the inequality constraints `g_i(x) ≤ 0` and the equality constraints
`h_j(x) = 0`.

In Lean: a structure with the objective and the two families of constraints, on a space `E`. -/
@[book "def:kkt-problem"]
structure Problem (E : Type*) (m p : ℕ) where
  /-- The objective function. -/
  f : E → ℝ
  /-- The functions of the inequality constraints `g_i(x) ≤ 0`. -/
  g : Fin m → E → ℝ
  /-- The functions of the equality constraints `h_j(x) = 0`. -/
  h : Fin p → E → ℝ

namespace Problem

variable {E : Type*} {m p : ℕ} (P : Problem E m p)

/-- The feasible set `S` is the set of the points that satisfy all constraints. -/
@[book "def:kkt-problem"]
def feasible : Set E :=
  {x | (∀ i, P.g i x ≤ 0) ∧ ∀ j, P.h j x = 0}

/-- The optimal value `p* = inf {f(x) : x ∈ S}`, with `p* = +∞` when `S` is empty and
`p* = -∞` when `f` is not bounded below on `S`. -/
@[book "def:kkt-problem"]
noncomputable def optVal : EReal :=
  ⨅ x ∈ P.feasible, (P.f x : EReal)

/-- A point `x* ∈ S` is a global minimizer if `f(x*) ≤ f(x)` for all `x ∈ S`. -/
@[book "def:kkt-problem"]
def IsGlobalMin (x : E) : Prop :=
  x ∈ P.feasible ∧ ∀ y ∈ P.feasible, P.f x ≤ P.f y

/-- A point `x* ∈ S` is a local minimizer if there is an `r > 0` with `f(x*) ≤ f(x)` for all
`x ∈ S` with `‖x - x*‖ < r`. It is strict if the inequality is strict for `x ≠ x*`. -/
@[book "def:kkt-problem"]
def IsLocalMinimizer [PseudoMetricSpace E] (x : E) : Prop :=
  x ∈ P.feasible ∧ ∃ r > 0, ∀ y ∈ P.feasible, dist y x < r → P.f x ≤ P.f y

/-- A strict local minimizer. -/
@[book "def:kkt-problem"]
def IsStrictLocalMinimizer [PseudoMetricSpace E] (x : E) : Prop :=
  x ∈ P.feasible ∧ ∃ r > 0, ∀ y ∈ P.feasible, dist y x < r → y ≠ x → P.f x < P.f y

theorem isLocalMinOn_of_isLocalMinimizer [PseudoMetricSpace E] {x : E}
    (hx : P.IsLocalMinimizer x) : IsLocalMinOn P.f P.feasible x := by
  obtain ⟨-, r, hr, hmin⟩ := hx
  filter_upwards [inter_mem_nhdsWithin P.feasible (Metric.ball_mem_nhds x hr)] with y hy
  exact hmin y hy.1 hy.2

theorem isClosed_feasible [TopologicalSpace E] (hg : ∀ i, Continuous (P.g i))
    (hh : ∀ j, Continuous (P.h j)) : IsClosed P.feasible := by
  have e : P.feasible = (⋂ i, {x | P.g i x ≤ 0}) ∩ ⋂ j, {x | P.h j x = 0} := by
    ext x
    simp [feasible]
  rw [e]
  exact (isClosed_iInter fun i => isClosed_le (hg i) continuous_const).inter
    (isClosed_iInter fun j => isClosed_eq (hh j) continuous_const)

/-- **Proposition (existence of a minimizer).** Let `f`, `g_i` and `h_j` be continuous and the
feasible set `S` nonempty. Then `S` is closed, and `f` has a global minimizer on `S` in each of
these two cases. 1. `S` is bounded. 2. `f` is coercive: `f(x) → ∞` as `‖x‖ → ∞`.

In Lean: `E` is a proper metric space, such as `ℝ^n`, and the coercivity is the limit along the
filter `cocompact E` of the complements of the compact sets. -/
@[book "prop:kkt-existence"]
theorem existence [MetricSpace E] [ProperSpace E] (hf : Continuous P.f)
    (hg : ∀ i, Continuous (P.g i)) (hh : ∀ j, Continuous (P.h j)) (hne : P.feasible.Nonempty) :
    IsClosed P.feasible ∧
      (Bornology.IsBounded P.feasible → ∃ x ∈ P.feasible, IsMinOn P.f P.feasible x) ∧
      (Tendsto P.f (cocompact E) atTop → ∃ x ∈ P.feasible, IsMinOn P.f P.feasible x) := by
  have hcl := P.isClosed_feasible hg hh
  refine ⟨hcl, fun hb => ?_, fun hc => ?_⟩
  · exact (Metric.isCompact_of_isClosed_isBounded hcl hb).exists_isMinOn hne hf.continuousOn
  · obtain ⟨x₀, hx₀⟩ := hne
    refine hf.continuousOn.exists_isMinOn' hcl hx₀ ?_
    exact Filter.Eventually.filter_mono inf_le_left (hc.eventually (eventually_ge_atTop (P.f x₀)))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition (convex optimization problem).** The problem is a convex optimization problem,
or a convex program, if `f` and `g_1, ..., g_m` are convex and `h_1, ..., h_p` are affine.

In Lean: each `h_j` has the form `x ↦ a_j(x) + c_j` with a continuous linear form `a_j`. -/
@[book "def:kkt-convex-problem"]
def IsConvexProgram : Prop :=
  ConvexOn ℝ univ P.f ∧ (∀ i, ConvexOn ℝ univ (P.g i)) ∧
    ∀ j, ∃ (a : E →L[ℝ] ℝ) (c : ℝ), ∀ x, P.h j x = a x + c

theorem convex_feasible (hP : P.IsConvexProgram) : Convex ℝ P.feasible := by
  obtain ⟨-, hg, hh⟩ := hP
  rintro x ⟨hgx, hhx⟩ y ⟨hgy, hhy⟩ a b ha hb hab
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hc := (hg i).2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hc
    linarith [mul_nonpos_of_nonneg_of_nonpos ha (hgx i), mul_nonpos_of_nonneg_of_nonpos hb (hgy i)]
  · obtain ⟨l, c, hlc⟩ := hh j
    have hx := hhx j
    have hy := hhy j
    rw [hlc] at hx hy ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination a * hx + b * hy - c * hab

/-- **Proposition (local minimizers of convex problems are global), part 1.** For a convex
optimization problem, each local minimizer is a global minimizer. -/
@[book "prop:kkt-local-global"]
theorem local_global (hP : P.IsConvexProgram) {x : E} (hx : P.IsLocalMinimizer x) :
    P.IsGlobalMin x :=
  ⟨hx.1, isMinOn_iff.1 (Cvxf.local_min_global (hP.1.subset (subset_univ _) (P.convex_feasible hP))
    hx.1 (P.isLocalMinOn_of_isLocalMinimizer hx))⟩

/-- **Proposition (local minimizers of convex problems are global), part 2.** The set of the
minimizers is convex. -/
@[book "prop:kkt-local-global"]
theorem isGlobalMin_convex (hP : P.IsConvexProgram) : Convex ℝ {x | P.IsGlobalMin x} := by
  have h := Cvxf.convex_minimizers (hP.1.subset (subset_univ _) (P.convex_feasible hP))
  have e : {x | P.IsGlobalMin x} = {x | x ∈ P.feasible ∧ IsMinOn P.f P.feasible x} := by
    ext x
    exact and_congr_right fun _ => isMinOn_iff.symm
  rw [e]
  exact h

/-- **Proposition (local minimizers of convex problems are global), part 3.** If `f` is
strictly convex, there is at most one minimizer. -/
@[book "prop:kkt-local-global"]
theorem isGlobalMin_unique (hP : P.IsConvexProgram) (hs : StrictConvexOn ℝ univ P.f) {x y : E}
    (hx : P.IsGlobalMin x) (hy : P.IsGlobalMin y) : x = y :=
  Cvxf.minimizer_unique (hs.subset (subset_univ _) (P.convex_feasible hP)) hx.1 hy.1
    (isMinOn_iff.2 hx.2) (isMinOn_iff.2 hy.2)

end Problem

section Cones

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition (tangent cone).** Let `C ⊆ ℝ^n` and `x ∈ C`. A vector `d` is a tangent
direction of `C` at `x` if there are points `x_k ∈ C` and numbers `t_k > 0` with `x_k → x`,
`t_k → 0` and `(x_k - x) / t_k → d`. The set `T_C(x)` of these vectors is the tangent cone of
`C` at `x`. -/
@[book "def:kkt-tangent-cone"]
def tangentCone (C : Set E) (x : E) : Set E :=
  {d | ∃ (xs : ℕ → E) (ts : ℕ → ℝ), (∀ k, xs k ∈ C) ∧ (∀ k, 0 < ts k) ∧
    Tendsto xs atTop (𝓝 x) ∧ Tendsto ts atTop (𝓝 0) ∧
    Tendsto (fun k => (ts k)⁻¹ • (xs k - x)) atTop (𝓝 d)}

/-- Each tangent direction lies in Mathlib's positive tangent cone. -/
theorem tangentCone_subset_posTangentConeAt (C : Set E) (x : E) :
    tangentCone C x ⊆ posTangentConeAt C x := by
  rintro d ⟨xs, ts, hmem, hts, hxs, -, hlim⟩
  refine mem_tangentConeAt_of_seq atTop (fun k => (⟨(ts k)⁻¹, (inv_pos.2 (hts k)).le⟩ : NNReal))
    (fun k => xs k - x) (tendsto_sub_nhds_zero_iff.2 hxs)
    (Eventually.of_forall fun k => by simpa using hmem k) ?_
  exact hlim.congr fun k => rfl

end Cones

section NormalCone

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Definition (normal cone).** Let `C ⊆ ℝ^n` be convex and `x ∈ C`. The normal cone of `C`
at `x` is `N_C(x) = {g ∈ ℝ^n : ⟨g, y - x⟩ ≤ 0 for all y ∈ C}`. -/
@[book "def:kkt-normal-cone"]
def normalCone (C : Set F) (x : F) : Set F :=
  {g | ∀ y ∈ C, ⟪g, y - x⟫ ≤ 0}

end NormalCone

section Variational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem (condition of the first order on a set), part 1.** Let `f : ℝ^n → ℝ` be
differentiable and `x* ∈ S ⊆ ℝ^n`. If `x*` is a local minimizer of `f` on `S`, then
`⟨∇f(x*), d⟩ ≥ 0` for all `d ∈ T_S(x*)`.

In Lean: `⟨∇f(x*), d⟩` is the derivative `fderiv ℝ f x* d`. -/
@[book "thm:kkt-variational"]
theorem variational_tangent {S : Set E} {f : E → ℝ} {x : E} (hmin : IsLocalMinOn f S x)
    (hd : DifferentiableAt ℝ f x) {d : E} (hdT : d ∈ tangentCone S x) :
    0 ≤ fderiv ℝ f x d :=
  hmin.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt
    (tangentCone_subset_posTangentConeAt S x hdT)

/-- **Theorem (condition of the first order on a set), part 2.** If `S = C` is convex and `x*`
is a local minimizer, then `⟨∇f(x*), y - x*⟩ ≥ 0` for all `y ∈ C`. -/
@[book "thm:kkt-variational"]
theorem variational_convex {C : Set E} (hC : Convex ℝ C) {f : E → ℝ} {x : E} (hx : x ∈ C)
    (hmin : IsLocalMinOn f C x) (hd : DifferentiableAt ℝ f x) {y : E} (hy : y ∈ C) :
    0 ≤ fderiv ℝ f x (y - x) :=
  hmin.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (hC.segment_subset hx hy))

/-- **Theorem (condition of the first order on a set), part 3.** If `C` and `f` are convex and
the condition of part 2 holds, then `x*` is a global minimizer of `f` on `C`. -/
@[book "thm:kkt-variational"]
theorem variational_sufficient {C : Set E} {f : E → ℝ} (hf : ConvexOn ℝ C f) {x : E}
    (hx : x ∈ C) (hd : DifferentiableAt ℝ f x) (hv : ∀ y ∈ C, 0 ≤ fderiv ℝ f x (y - x)) :
    IsMinOn f C x :=
  isMinOn_iff.2 fun y hy => by
    have := Cvxf.fderiv_le_of_convexOn hf hx hy hd
    linarith [hv y hy]

end Variational

section FixedPoint

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Proposition (the condition as a fixed point).** Let `C` be nonempty, closed and convex,
let `f` be differentiable, `x* ∈ C` and `t > 0`. Then the condition
`⟨∇f(x*), y - x*⟩ ≥ 0` for all `y ∈ C` holds exactly when `x* = P_C(x* - t ∇f(x*))`.

In Lean: `∇f(x*)` is `gradient f x*`, and `P_C` is the projection `Cvxs.proj C` of Chapter 1. -/
@[book "prop:kkt-fixed-point"]
theorem fixed_point {C : Set F} (hne : C.Nonempty) (hcl : IsClosed C) (hC : Convex ℝ C)
    (f : F → ℝ) {x : F} (hx : x ∈ C) {t : ℝ} (ht : 0 < t) :
    (∀ y ∈ C, 0 ≤ ⟪gradient f x, y - x⟫) ↔ x = Cvxs.proj C (x - t • gradient f x) := by
  rw [eq_comm, Cvxs.proj_eq_iff hne hcl hC, Cvxs.isNearest_iff_inner hC hx]
  refine forall₂_congr fun y _ => ?_
  rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos,
    mul_nonneg_iff_of_pos_left ht]

end FixedPoint

namespace Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m p : ℕ} (P : Problem E m p)

/-- **Definition (active constraints).** Let `x ∈ S`. The constraint `g_i(x) ≤ 0` is active at
`x` if `g_i(x) = 0`, and the active set is `A(x) = {i : g_i(x) = 0}`. -/
@[book "def:kkt-active"]
def activeSet (x : E) : Set (Fin m) :=
  {i | P.g i x = 0}

/-- The linearized cone at `x` is
`F(x) = {d : ⟨∇g_i(x), d⟩ ≤ 0 for i ∈ A(x), ⟨∇h_j(x), d⟩ = 0 for all j}`.

In Lean: `⟨∇g(x), d⟩` is the derivative `fderiv ℝ g x d`. -/
@[book "def:kkt-active"]
def linearizedCone (x : E) : Set E :=
  {d | (∀ i ∈ P.activeSet x, fderiv ℝ (P.g i) x d ≤ 0) ∧ ∀ j, fderiv ℝ (P.h j) x d = 0}

/-- **Definition (LICQ).** The linear independence constraint qualification holds at `x ∈ S`
if the gradients `∇g_i(x)` for `i ∈ A(x)` and `∇h_j(x)` for `j = 1, ..., p` are linearly
independent.

In Lean: the gradients are the derivatives, which are linear forms on `E`. -/
@[book "def:kkt-licq"]
def LICQ (x : E) : Prop :=
  LinearIndependent ℝ (Sum.elim (fun i : P.activeSet x => fderiv ℝ (P.g i) x)
    (fun j : Fin p => fderiv ℝ (P.h j) x))

/-- **Definition (MFCQ).** The Mangasarian-Fromovitz constraint qualification holds at `x ∈ S`
if the gradients `∇h_j(x)` are linearly independent and there is a `d` with
`⟨∇g_i(x), d⟩ < 0` for `i ∈ A(x)` and `⟨∇h_j(x), d⟩ = 0` for all `j`. -/
@[book "def:kkt-mfcq"]
def MFCQ (x : E) : Prop :=
  LinearIndependent ℝ (fun j : Fin p => fderiv ℝ (P.h j) x) ∧
    ∃ d, (∀ i ∈ P.activeSet x, fderiv ℝ (P.g i) x d < 0) ∧ ∀ j, fderiv ℝ (P.h j) x d = 0

/-- The condition of stationarity `∇f(x) + ∑ λ_i ∇g_i(x) + ∑ ν_j ∇h_j(x) = 0`. -/
def Stationary (x : E) (lam : Fin m → ℝ) (nu : Fin p → ℝ) : Prop :=
  fderiv ℝ P.f x + ∑ i, lam i • fderiv ℝ (P.g i) x + ∑ j, nu j • fderiv ℝ (P.h j) x = 0

/-- **Definition (KKT point).** The KKT conditions are
`∇f(x*) + ∑ λ_i ∇g_i(x*) + ∑ ν_j ∇h_j(x*) = 0`, `g_i(x*) ≤ 0`, `h_j(x*) = 0`, `λ_i ≥ 0` and
`λ_i g_i(x*) = 0` for all `i, j`. A point `x*` for which some `(λ, ν)` satisfies them is a
KKT point. The numbers `λ_i` and `ν_j` are its multipliers. The last condition is complementary
slackness. -/
@[book "def:kkt-point"]
def KKT (x : E) (lam : Fin m → ℝ) (nu : Fin p → ℝ) : Prop :=
  P.Stationary x lam nu ∧ x ∈ P.feasible ∧ (∀ i, 0 ≤ lam i) ∧ ∀ i, lam i * P.g i x = 0

/-- A KKT point is a point with some multipliers for the KKT conditions. -/
@[book "def:kkt-point"]
def IsKKTPoint (x : E) : Prop :=
  ∃ lam nu, P.KKT x lam nu

/-- **Definition (critical cone).** The critical cone of a KKT point `x*` with the multipliers
`(λ*, ν*)` is `C(x*, λ*) = {d ∈ F(x*) : ⟨∇g_i(x*), d⟩ = 0 for all i ∈ A(x*) with λ*_i > 0}`. -/
@[book "def:kkt-critical-cone"]
def criticalCone (x : E) (lam : Fin m → ℝ) : Set E :=
  {d | d ∈ P.linearizedCone x ∧ ∀ i ∈ P.activeSet x, 0 < lam i → fderiv ℝ (P.g i) x d = 0}

/-- The Lagrange function `L(x, λ, ν) = f(x) + ∑ λ_i g_i(x) + ∑ ν_j h_j(x)`. -/
def lagrangian (lam : Fin m → ℝ) (nu : Fin p → ℝ) (x : E) : ℝ :=
  P.f x + ∑ i, lam i * P.g i x + ∑ j, nu j * P.h j x

theorem fderiv_affine {h : E → ℝ} {a : E →L[ℝ] ℝ} {c : ℝ} (hh : ∀ x, h x = a x + c) (x : E) :
    fderiv ℝ h x = a := by
  have e : h = fun x => a x + c := funext hh
  rw [e]
  exact (a.hasFDerivAt.add_const c).fderiv

/-- For a convex program, a stationary point of the Lagrange function with `λ ≥ 0` minimizes
the Lagrange function. -/
theorem lagrangian_le (hP : P.IsConvexProgram) {x : E} {lam : Fin m → ℝ} {nu : Fin p → ℝ}
    (hdf : DifferentiableAt ℝ P.f x) (hdg : ∀ i, DifferentiableAt ℝ (P.g i) x)
    (hlam : ∀ i, 0 ≤ lam i) (hstat : P.Stationary x lam nu) (y : E) :
    P.lagrangian lam nu x ≤ P.lagrangian lam nu y := by
  obtain ⟨hf, hg, hh⟩ := hP
  have h1 := Cvxf.fderiv_le_of_convexOn hf (mem_univ x) (mem_univ y) hdf
  have h2 : ∑ i, lam i * (P.g i x + fderiv ℝ (P.g i) x (y - x)) ≤ ∑ i, lam i * P.g i y :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Cvxf.fderiv_le_of_convexOn (hg i) (mem_univ x) (mem_univ y) (hdg i)) (hlam i)
  have h3 : ∑ j, nu j * (P.h j x + fderiv ℝ (P.h j) x (y - x)) = ∑ j, nu j * P.h j y := by
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨a, c, hac⟩ := hh j
    rw [fderiv_affine hac, hac, hac, map_sub]
    ring
  have h4 := congrArg (fun L : E →L[ℝ] ℝ => L (y - x)) hstat
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply] at h4
  simp only [mul_add, Finset.sum_add_distrib] at h2 h3
  unfold lagrangian
  linarith

theorem lagrangian_eq_of_KKT {x : E} {lam : Fin m → ℝ} {nu : Fin p → ℝ} (hk : P.KKT x lam nu) :
    P.lagrangian lam nu x = P.f x := by
  obtain ⟨-, ⟨-, hh⟩, -, hcs⟩ := hk
  simp [lagrangian, hcs, hh]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem lagrangian_le_of_feasible {lam : Fin m → ℝ} (nu : Fin p → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    {y : E} (hy : y ∈ P.feasible) : P.lagrangian lam nu y ≤ P.f y := by
  have h1 : ∑ i, lam i * P.g i y ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hlam i) (hy.1 i)
  have h2 : ∑ j, nu j * P.h j y = 0 := Finset.sum_eq_zero fun j _ => by rw [hy.2 j, mul_zero]
  unfold lagrangian
  linarith

/-- **Theorem (KKT points of convex programs are minimizers).** Let the problem be a convex
program with differentiable `f` and `g_i`. If `x*` is a KKT point, then `x*` is a global
minimizer. -/
@[book "thm:kkt-sufficient"]
theorem kkt_sufficient (hP : P.IsConvexProgram) {x : E} {lam : Fin m → ℝ} {nu : Fin p → ℝ}
    (hdf : DifferentiableAt ℝ P.f x) (hdg : ∀ i, DifferentiableAt ℝ (P.g i) x)
    (hk : P.KKT x lam nu) : P.IsGlobalMin x := by
  refine ⟨hk.2.1, fun y hy => ?_⟩
  have h1 := P.lagrangian_le hP hdf hdg hk.2.2.1 hk.1 y
  have h2 := P.lagrangian_le_of_feasible nu hk.2.2.1 hy
  rw [P.lagrangian_eq_of_KKT hk] at h1
  linarith

/-- **Definition (Slater's condition).** A convex program satisfies Slater's condition if it
has a Slater point: a point `x̄` with `g_i(x̄) < 0` for all `i` and `h_j(x̄) = 0` for all `j`. -/
@[book "def:kkt-slater"]
def IsSlaterPoint (x : E) : Prop :=
  (∀ i, P.g i x < 0) ∧ ∀ j, P.h j x = 0

/-- Slater's condition: there is a Slater point. -/
@[book "def:kkt-slater"]
def Slater : Prop :=
  ∃ x, P.IsSlaterPoint x

theorem hasFDerivAt_lagrangian (lam : Fin m → ℝ) (nu : Fin p → ℝ) {x : E}
    (hdf : DifferentiableAt ℝ P.f x) (hdg : ∀ i, DifferentiableAt ℝ (P.g i) x)
    (hdh : ∀ j, DifferentiableAt ℝ (P.h j) x) :
    HasFDerivAt (P.lagrangian lam nu)
      (fderiv ℝ P.f x + ∑ i, lam i • fderiv ℝ (P.g i) x + ∑ j, nu j • fderiv ℝ (P.h j) x) x := by
  have h := (hdf.hasFDerivAt.add (HasFDerivAt.sum (u := Finset.univ)
    fun i _ => (hdg i).hasFDerivAt.const_mul (lam i))).add
    (HasFDerivAt.sum (u := Finset.univ) fun j _ => (hdh j).hasFDerivAt.const_mul (nu j))
  convert h using 1
  ext y
  simp only [lagrangian, Pi.add_apply, Finset.sum_apply]

/-- **Proposition (the multipliers do not depend on the minimizer).** Let the problem be a
convex program with differentiable functions. If `(λ*, ν*)` are multipliers for one KKT point
`x*`, they are multipliers for every minimizer. -/
@[book "prop:kkt-multipliers-independent"]
theorem multipliers_independent (hP : P.IsConvexProgram) (hdf : Differentiable ℝ P.f)
    (hdg : ∀ i, Differentiable ℝ (P.g i)) {x : E} {lam : Fin m → ℝ} {nu : Fin p → ℝ}
    (hk : P.KKT x lam nu) {x' : E} (hx' : P.IsGlobalMin x') : P.KKT x' lam nu := by
  have hdh : ∀ j, Differentiable ℝ (P.h j) := fun j => by
    obtain ⟨a, c, hac⟩ := hP.2.2 j
    have e : P.h j = fun x => a x + c := funext hac
    rw [e]
    exact a.differentiable.add_const c
  have hmin := P.kkt_sufficient hP (hdf x) (fun i => hdg i x) hk
  have hLx := P.lagrangian_eq_of_KKT hk
  have hlow := P.lagrangian_le hP (hdf x) (fun i => hdg i x) hk.2.2.1 hk.1
  have hff : P.f x' = P.f x := le_antisymm (hx'.2 x hmin.1) (hmin.2 x' hx'.1)
  have hsum0 : ∑ i, lam i * P.g i x' = 0 := by
    have h1 := hlow x'
    have h2 : ∑ j, nu j * P.h j x' = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hx'.1.2 j, mul_zero]
    have h3 : ∑ i, lam i * P.g i x' ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hk.2.2.1 i) (hx'.1.1 i)
    unfold lagrangian at h1 hLx
    linarith
  have hcs : ∀ i, lam i * P.g i x' = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hk.2.2.1 i) (hx'.1.1 i)).1 hsum0 i (Finset.mem_univ i)
  have hLx' : P.lagrangian lam nu x' = P.lagrangian lam nu x := by
    have h2 : ∑ j, nu j * P.h j x' = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hx'.1.2 j, mul_zero]
    rw [hLx]
    unfold lagrangian
    rw [hsum0, h2, hff, add_zero, add_zero]
  have hgmin : IsMinOn (P.lagrangian lam nu) univ x' :=
    isMinOn_iff.2 fun y _ => by rw [hLx']; exact hlow y
  have hstat := (hgmin.isLocalMin univ_mem).hasFDerivAt_eq_zero
    (P.hasFDerivAt_lagrangian lam nu (hdf x') (fun i => hdg i x') (fun j => hdh j x'))
  exact ⟨hstat, hx'.1, hk.2.2.1, hcs⟩

end Problem

/-- **Exercise (Fermat's rule in Lean).** If `a` is a local minimum of `f : ℝ → ℝ`, then
`f'(a) = 0`. -/
theorem deriv_zero_of_isLocalMin (f : ℝ → ℝ) (a : ℝ) (h : IsLocalMin f a) : deriv f a = 0 :=
  h.deriv_eq_zero

end Math3.C4.Kkt
