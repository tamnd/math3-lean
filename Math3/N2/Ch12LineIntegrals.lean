/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.PathConnected
import Math3.N2.Ch04TotalDerivative

/-!
# N2 Chapter 12: line integrals and vector fields

This module states and proves the results of Chapter 12 of the volume N2.

* Vector fields `LiVectorField`, flow lines `LiFlowLine` and piecewise smooth curves
  `LiPiecewiseSmooth`.
* The line integrals `liArcIntegral` and `liIntegral`, their rules, and their behaviour under a
  change of parameter.
* The gradient theorem, conservative fields `LiConservative` and path independence.
* Closed fields `LiClosedField` and star-shaped sets `LiStarShaped`.
* Central fields and their potentials, conservative fields of class `C^1` as closed fields, and
  polygonal paths in open path-connected sets.
* The angle field `liAngleField`, closed but not conservative, and the winding number `liWinding`,
  with the winding number 1 of the unit circle.

The space `ℝ^n` is `EuclideanSpace ℝ (Fin n)`, the gradient is `totGradient` of Chapter 4, and the
velocity of a curve `γ : ℝ → ℝ^n` is `deriv γ`. A line integral is one integral over `[a, b]`: the
sum of the book over a partition is this integral, because the values of `deriv γ` at the finitely
many points `t_i` do not change it. For the angle field and the winding number the plane is
`ℝ × ℝ`.

Not stated here: differentiation under the integral (`lem:li-differentiate-under`), the Poincaré
lemma (`thm:poincare-lemma`), the local potential of the angle field (`prop:li-angle-potential`),
the winding number as an integer (`thm:winding-integer`), and the rules for the winding number
(`prop:li-winding-rules`).

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open MeasureTheory Set Filter Topology Real intervalIntegral
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### Vector fields and curves -/

/-- Vector field: let `U` be an open set of `ℝ^n`. A vector field on `U` is a map `F : U → ℝ^n`.
It is continuous, or of class `C^1`, if the map `F` is continuous, or of class `C^1`.

In Lean: `LiVectorField k U F` says that `U` is open and `F` is of class `C^k` on `U`. The class
`C^0` means continuous, by `liVectorField_zero_iff`. -/
@[book "def:vector-field"]
def LiVectorField (k : WithTop ℕ∞) (U : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ k F U

/-- A vector field of class `C^0` is a continuous vector field. -/
theorem liVectorField_zero_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    LiVectorField 0 U F ↔ IsOpen U ∧ ContinuousOn F U := by
  rw [LiVectorField, contDiffOn_zero]

/-- Flow line: let `F` be a vector field on `U`. A flow line of `F` is a curve `γ : I → U` of class
`C^1` on an open interval `I` with `γ'(t) = F(γ(t))` for all `t ∈ I`. Flow lines are also called
integral curves.

In Lean: `I` is an open set of `ℝ`. -/
@[book "def:flow-line"]
def LiFlowLine (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsOpen I ∧ ContDiffOn ℝ 1 γ I ∧ ∀ t ∈ I, HasDerivAt γ (F (γ t)) t

/-- Piecewise smooth curve: a curve `γ : [a, b] → ℝ^n` is a piecewise smooth curve if it is
continuous and there is a partition `a = t_0 < t_1 < ... < t_k = b` such that `γ` is of class
`C^1` on each interval `[t_{i-1}, t_i]`, with one-sided derivatives at the ends. We also say
piecewise `C^1`. The curve is a closed curve if `γ(a) = γ(b)`.

In Lean: the class `C^1` on `[t_{i-1}, t_i]` is `ContDiffOn ℝ 1`, which uses the one-sided
derivatives at the ends. A closed curve is written `γ a = γ b`. -/
@[book "def:piecewise-smooth-curve"]
def LiPiecewiseSmooth (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) : Prop :=
  ContinuousOn γ (Icc a b) ∧ ∃ (k : ℕ) (t : Fin (k + 1) → ℝ), StrictMono t ∧ t 0 = a ∧
    t (Fin.last k) = b ∧ ∀ i : Fin k, ContDiffOn ℝ 1 γ (Icc (t i.castSucc) (t i.succ))

/-- A curve of class `C^1` on `[a, b]` is piecewise smooth, with the partition `a < b`. -/
theorem liPiecewiseSmooth_of_contDiffOn {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hab : a < b) (h : ContDiffOn ℝ 1 γ (Icc a b)) : LiPiecewiseSmooth γ a b := by
  refine ⟨h.continuousOn, 1, ![a, b], ?_, rfl, rfl, fun i => ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    exact hab
  · fin_cases i
    exact h

/-! ### Line integrals -/

/-- Line integral with respect to arc length: let `γ : [a, b] → ℝ^n` be piecewise smooth with the
partition `t_0 < ... < t_k`, and let `f` be a continuous function on a set that contains the trace
of `γ`. The line integral of `f` along `γ` with respect to arc length is
`∫_γ f ds = ∑_{i=1}^k ∫_{t_{i-1}}^{t_i} f(γ(t)) ‖γ'(t)‖ dt`.

In Lean: one integral over `[a, b]`. For a piecewise smooth curve it is the sum of the integrals
over the pieces. -/
@[book "def:line-integral-scalar"]
noncomputable def liArcIntegral (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) : ℝ :=
  ∫ t in a..b, f (γ t) * ‖deriv γ t‖

/-- Line integral of a vector field: let `γ : [a, b] → ℝ^n` be piecewise smooth with the partition
`t_0 < ... < t_k`, and let `F` be a continuous vector field on an open set `U` that contains the
trace of `γ`. The line integral of `F` along `γ` is
`∫_γ F · dr = ∑_{i=1}^k ∫_{t_{i-1}}^{t_i} F(γ(t)) · γ'(t) dt`. If `F` is a force, the line
integral is the work of `F` along `γ`.

In Lean: one integral over `[a, b]`. For a piecewise smooth curve it is the sum of the integrals
over the pieces. -/
@[book "def:line-integral-vector"]
noncomputable def liIntegral (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ⟪F (γ t), deriv γ t⟫_ℝ

/-- Rules of the line integral: let `F` and `G` be continuous vector fields on an open set `U`, let
`c ∈ ℝ`, and let `γ`, `γ_1` and `γ_2` be piecewise smooth curves in `U`.

1. `∫_γ (F + cG) · dr = ∫_γ F · dr + c ∫_γ G · dr`.
2. If `γ_1` ends where `γ_2` starts, then `∫_{γ_1 + γ_2} F · dr = ∫_{γ_1} F · dr + ∫_{γ_2} F · dr`.
3. If `‖F‖ ≤ M` on the trace of `γ` and `L` is the length of `γ`, then `|∫_γ F · dr| ≤ M L`.

In Lean: the integrands are integrable. In part 3 the length is `∫_a^b ‖γ'(t)‖ dt`.

Partial: In part 2 the curves `γ_1` and `γ_2` must be the parts of one curve `γ` on `[a, b]` and on
`[b, c]`. The joined curve `γ_1 + γ_2` of two curves, which needs a shift of the parameter of
`γ_2`, is left out. -/
@[book "prop:li-rules"]
theorem li_rules {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b c : ℝ}
    (hF : IntervalIntegrable (fun t => ⟪F (γ t), deriv γ t⟫_ℝ) volume a b)
    (hG : IntervalIntegrable (fun t => ⟪G (γ t), deriv γ t⟫_ℝ) volume a b) (r : ℝ) :
    liIntegral (fun x => F x + r • G x) γ a b = liIntegral F γ a b + r * liIntegral G γ a b ∧
    (IntervalIntegrable (fun t => ⟪F (γ t), deriv γ t⟫_ℝ) volume b c →
      liIntegral F γ a b + liIntegral F γ b c = liIntegral F γ a c) ∧
    ∀ M : ℝ, a ≤ b → (∀ t ∈ Icc a b, ‖F (γ t)‖ ≤ M) →
      IntervalIntegrable (fun t => ‖deriv γ t‖) volume a b →
      |liIntegral F γ a b| ≤ M * ∫ t in a..b, ‖deriv γ t‖ := by
  refine ⟨?_, fun hbc => integral_add_adjacent_intervals hF hbc, fun M hab hM hL => ?_⟩
  · simp only [liIntegral, inner_add_left, real_inner_smul_left]
    rw [integral_add hF (hG.const_mul r), intervalIntegral.integral_const_mul]
  · rw [liIntegral, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hab (Eventually.of_forall fun t ht => ?_) (hL.const_mul M)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hM t (Ioc_subset_Icc_self ht)) (norm_nonneg _))

/-- The line integral along a curve in the reverse direction changes its sign. -/
theorem liIntegral_symm (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    liIntegral F γ b a = -liIntegral F γ a b :=
  integral_symm _ _

/-- Line integrals and reparametrization: let `γ : [a, b] → ℝ^n` be piecewise smooth, let
`δ = γ ∘ φ` be a reparametrization, and let `F` and `f` be continuous on an open set that contains
the trace.

1. If `φ` keeps the direction, then `∫_δ F · dr = ∫_γ F · dr`.
2. If `φ` reverses the direction, then `∫_δ F · dr = -∫_γ F · dr`. In particular
   `∫_{-γ} F · dr = -∫_γ F · dr`.
3. In both cases `∫_δ f ds = ∫_γ f ds`.

In Lean: `γ` and `φ` are of class `C^1` on `ℝ`, and `F` is continuous on `ℝ^n`. The integral along
`γ ∘ φ` on `[c, d]` is the integral along `γ` from `φ(c)` to `φ(d)`. When `φ` keeps the direction
these ends are `a` and `b`, and when it reverses the direction they are `b` and `a`, so
`liIntegral_symm` gives the sign.

Partial: Part 3, on the integral of `f` with respect to arc length, and the case of a curve that is
only piecewise smooth, are left out. -/
theorem line_integral_reparametrization
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → ℝ} (hF : Continuous F) (hγ : ContDiff ℝ 1 γ) (hφ : ContDiff ℝ 1 φ) (c d : ℝ) :
    liIntegral F (γ ∘ φ) c d = liIntegral F γ (φ c) (φ d) := by
  have hγd : ∀ s, HasDerivAt γ (deriv γ s) s := fun s =>
    (hγ.differentiable one_ne_zero s).hasDerivAt
  have hφd : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    (hφ.differentiable one_ne_zero t).hasDerivAt
  have hd : ∀ t, deriv (γ ∘ φ) t = deriv φ t • deriv γ (φ t) := fun t =>
    ((hγd (φ t)).scomp t (hφd t)).deriv
  have hg : Continuous fun s => ⟪F (γ s), deriv γ s⟫_ℝ :=
    (hF.comp hγ.continuous).inner (hγ.continuous_deriv le_rfl)
  unfold liIntegral
  rw [← integral_comp_mul_deriv' (fun t _ => hφd t) (hφ.continuous_deriv le_rfl).continuousOn
    hg.continuousOn]
  refine integral_congr fun t _ => ?_
  simp only [Function.comp_apply, hd, real_inner_smul_right, mul_comm]

/-! ### The gradient theorem and conservative fields -/

/-- Where `f` is differentiable, the dot product with the gradient is the derivative. -/
theorem li_inner_totGradient {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪totGradient f x, v⟫_ℝ = fderiv ℝ f x v := by
  rw [totGradient_eq hf, inner_gradient_left]

/-- Gradient theorem: let `U ⊆ ℝ^n` be open, let `f : U → ℝ` be of class `C^1`, and let
`γ : [a, b] → U` be a piecewise smooth curve. Then `∫_γ ∇f · dr = f(γ(b)) - f(γ(a))`. In
particular the line integral of `∇f` along each closed piecewise smooth curve in `U` is 0.

In Lean: the curve is of class `C^1` on `ℝ`, with its trace on `[a, b]` in `U`. The case of a
closed curve is `gradient_theorem_closed`.

Partial: The formula and the case of a closed curve are proved only for curves of class `C^1`, so
a piecewise smooth curve that is not of class `C^1` is left out. -/
@[book "thm:gradient-theorem"]
theorem gradient_theorem {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 1 f U) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiff ℝ 1 γ) {a b : ℝ} (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) :
    liIntegral (totGradient f) γ a b = f (γ b) - f (γ a) := by
  have hfd : ∀ t ∈ uIcc a b, DifferentiableAt ℝ f (γ t) := fun t ht =>
    (hf.differentiableOn one_ne_zero _ (hγU t ht)).differentiableAt (hU.mem_nhds (hγU t ht))
  have hγd : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    (hγ.differentiable one_ne_zero t).hasDerivAt
  have heq : EqOn (fun t => ⟪totGradient f (γ t), deriv γ t⟫_ℝ)
      (fun t => fderiv ℝ f (γ t) (deriv γ t)) (uIcc a b) := fun t ht =>
    li_inner_totGradient (hfd t ht) _
  rw [liIntegral, integral_congr heq]
  apply integral_eq_sub_of_hasDerivAt
  · intro t ht
    exact (hfd t ht).hasFDerivAt.comp_hasDerivAt t (hγd t)
  · apply ContinuousOn.intervalIntegrable
    have h1 : ContinuousOn (fun t => fderiv ℝ f (γ t)) (uIcc a b) :=
      (hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp hγ.continuous.continuousOn hγU
    exact h1.clm_apply (hγ.continuous_deriv le_rfl).continuousOn

/-- The line integral of a gradient along a closed curve is 0. -/
theorem gradient_theorem_closed {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 1 f U) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiff ℝ 1 γ) {a b : ℝ} (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hab : γ a = γ b) :
    liIntegral (totGradient f) γ a b = 0 := by
  rw [gradient_theorem hU hf hγ hγU, hab, sub_self]

/-- Conservative field: let `U ⊆ ℝ^n` be open and let `F : U → ℝ^n` be continuous. The field `F` is
a conservative field if there is a function `f : U → ℝ` of class `C^1` with `∇f = F` on `U`. Such a
function `f` is a potential function of `F`, or a potential for short. We also say that `F` is a
gradient field. -/
@[book "def:conservative-field"]
def LiConservative (U : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 f U ∧ ∀ x ∈ U, totGradient f x = F x

/-- Conservative fields and path independence: let `U ⊆ ℝ^n` be open and path-connected, and let
`F : U → ℝ^n` be continuous. The following three statements are equivalent.

1. `F` is conservative.
2. `F` has path-independent line integrals in `U`.
3. `∮_γ F · dr = 0` for each closed piecewise smooth curve `γ` in `U`.

In Lean: statement 1 implies statements 2 and 3, for curves of class `C^1`.

Partial: The steps from 2 to 1 and from 3 to 2 are left out, and so are the curves that are only
piecewise smooth. -/
theorem conservative_path_independent {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : LiConservative U F)
    {γ δ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContDiff ℝ 1 γ) (hδ : ContDiff ℝ 1 δ)
    {a b c d : ℝ} (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hδU : ∀ t ∈ uIcc c d, δ t ∈ U)
    (h0 : γ a = δ c) (h1 : γ b = δ d) :
    liIntegral F γ a b = liIntegral F δ c d ∧ (γ a = γ b → liIntegral F γ a b = 0) := by
  obtain ⟨f, hf, hfF⟩ := hF
  have e1 : liIntegral F γ a b = liIntegral (totGradient f) γ a b :=
    integral_congr fun t ht => by simp only [hfF _ (hγU t ht)]
  have e2 : liIntegral F δ c d = liIntegral (totGradient f) δ c d :=
    integral_congr fun t ht => by simp only [hfF _ (hδU t ht)]
  rw [e1, e2, gradient_theorem hU hf hγ hγU, gradient_theorem hU hf hδ hδU, h0, h1]
  exact ⟨rfl, fun h => by rw [h, sub_self]⟩

/-! ### Closed fields and star-shaped sets -/

/-- Closed field: let `U ⊆ ℝ^n` be open. A vector field `F : U → ℝ^n` of class `C^1` is a closed
field if `∂F_i / ∂x_j = ∂F_j / ∂x_i` on `U` for all `i, j`. In the plane, with `F = (P, Q)`, the
condition is `∂P / ∂y = ∂Q / ∂x`.

In Lean: the partial derivative `∂F_i / ∂x_j` at `x` is the derivative of `y ↦ F(y)_i` at `x` in
the direction of the basis vector `e_j`. -/
@[book "def:closed-field"]
def LiClosedField (U : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 F U ∧ ∀ x ∈ U, ∀ i j : Fin n,
    fderiv ℝ (fun y => F y i) x (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y => F y j) x (EuclideanSpace.single i 1)

/-- Star-shaped set: a set `U ⊆ ℝ^n` is star-shaped with respect to a point `c ∈ U` if the segment
from `c` to `x` lies in `U` for each `x ∈ U`.

In Lean: `liStarShaped_iff` links it to `StarConvex` of Mathlib. -/
@[book "def:star-shaped"]
def LiStarShaped (U : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) : Prop :=
  c ∈ U ∧ ∀ x ∈ U, segment ℝ c x ⊆ U

/-- A star-shaped set is a set that is star-convex with respect to a point of the set. -/
theorem liStarShaped_iff {U : Set (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} :
    LiStarShaped U c ↔ c ∈ U ∧ StarConvex ℝ c U := by
  refine and_congr_right fun _ => ⟨fun h y hy a b ha hb hab => ?_, fun h x hx =>
    h.segment_subset hx⟩
  exact h y hy ⟨a, b, ha, hb, hab, rfl⟩

/-! ### Central fields, closed fields and polygonal paths -/

/-- The norm has the derivative `w ↦ ⟪x, w⟫ / ‖x‖` at a point `x ≠ 0`. -/
theorem li_hasFDerivAt_norm {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖)
      ((1 / (2 * √(‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h

/-- Central fields have a potential: let `g` be continuous on `(0, ∞)`, let `h` be an antiderivative
of `g`, and let `F(x) = g(‖x‖) x / ‖x‖` on `ℝ^n \ {0}`. Then `F = ∇f` with `f(x) = h(‖x‖)`. So the
work of `F` along a piecewise smooth curve from `p` to `q` that does not pass through `0` is
`h(‖q‖) - h(‖p‖)`.

In Lean: the three parts are `∇f = F` on `ℝ^n \ {0}`, the field `F` is conservative there, and the
work along a curve of class `C^1` that does not pass through `0`.

Partial: The work formula is proved only for curves of class `C^1`, so a piecewise smooth curve
that is not of class `C^1` is left out. -/
@[book "prop:li-central"]
theorem li_central {g h : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    (hh : ∀ r > 0, HasDerivAt h (g r) r) :
    (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      totGradient (fun y => h ‖y‖) x = (g ‖x‖ / ‖x‖) • x) ∧
    LiConservative {x | x ≠ 0} (fun x : EuclideanSpace ℝ (Fin n) => (g ‖x‖ / ‖x‖) • x) ∧
    ∀ γ : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 γ → ∀ a b : ℝ, (∀ t ∈ uIcc a b, γ t ≠ 0) →
      liIntegral (fun x => (g ‖x‖ / ‖x‖) • x) γ a b = h ‖γ b‖ - h ‖γ a‖ := by
  have hU : IsOpen {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} := isOpen_ne
  have hfd : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      HasFDerivAt (fun y => h ‖y‖) (InnerProductSpace.toDual ℝ _ ((g ‖x‖ / ‖x‖) • x)) x := by
    intro x hx
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hn' : ‖x‖ ≠ 0 := hn.ne'
    have h1 : HasFDerivAt (fun y => h ‖y‖) _ x :=
      (hh ‖x‖ hn).comp_hasFDerivAt x (li_hasFDerivAt_norm hx)
    convert h1 using 1
    ext w
    simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      smul_apply, innerSL_apply_apply, smul_eq_mul,
      Real.sqrt_sq (norm_nonneg _), nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      totGradient (fun y => h ‖y‖) x = (g ‖x‖ / ‖x‖) • x := fun x hx => by
    rw [totGradient_eq (hfd x hx).differentiableAt]
    exact (hasGradientAt_iff_hasFDerivAt.2 (hfd x hx)).gradient
  have hh1 : ContDiffOn ℝ 1 h (Ioi 0) := by
    rw [← zero_add (1 : WithTop ℕ∞)]
    exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).2
      ⟨fun r hr => (hh r hr).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.2 (hg.congr fun r hr => (hh r hr).deriv)⟩
  have hf1 : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => h ‖y‖) {x | x ≠ 0} :=
    hh1.comp (fun x hx => (contDiffAt_norm ℝ hx).contDiffWithinAt) fun x hx =>
      norm_pos_iff.2 hx
  refine ⟨hgrad, ⟨_, hf1, hgrad⟩, fun γ hγ a b hγU => ?_⟩
  have e : liIntegral (fun x => (g ‖x‖ / ‖x‖) • x) γ a b =
      liIntegral (totGradient fun y => h ‖y‖) γ a b :=
    integral_congr fun t ht => by simp only [hgrad _ (hγU t ht)]
  rw [e, gradient_theorem hU hf1 hγ hγU]

/-- Conservative fields are closed: a conservative field of class `C^1` is closed.

In Lean: the set `U` is open, and the field is of class `C^1` on `U`. -/
@[book "prop:li-conservative-closed"]
theorem li_conservative_closed {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : LiConservative U F)
    (hF1 : ContDiffOn ℝ 1 F U) : LiClosedField U F := by
  obtain ⟨f, hf, hfF⟩ := hF
  refine ⟨hU, hF1, fun x hx i j => ?_⟩
  have hd : ∀ y ∈ U, DifferentiableAt ℝ f y := fun y hy =>
    (hf.differentiableOn one_ne_zero y hy).differentiableAt (hU.mem_nhds hy)
  have hFk : ∀ k : Fin n, ∀ y ∈ U, F y k = fderiv ℝ f y (EuclideanSpace.single k 1) := by
    intro k y hy
    rw [← hfF y hy, ← li_inner_totGradient (hd y hy), EuclideanSpace.inner_single_right]
    simp
  have hD : ∀ y ∈ U, fderiv ℝ f y = InnerProductSpace.toDual ℝ _ (F y) := fun y hy => by
    rw [← hfF y hy, totGradient_eq (hd y hy), toDual_gradient]
  have hD1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).contDiff.comp_contDiffOn hF1).congr
      hD
  have h2 : ContDiffOn ℝ (1 + 1) f U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hU).2 ⟨hf.differentiableOn one_ne_zero,
      by simp, hD1⟩
  have hsym := ((h2 x hx).contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt
    (by simpa using one_add_one_eq_two.symm.le)
  have hDx : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hD1.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have key : ∀ k l : Fin n, fderiv ℝ (fun y => F y k) x (EuclideanSpace.single l 1) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single l 1) (EuclideanSpace.single k 1) := by
    intro k l
    have he : (fun y => F y k) =ᶠ[𝓝 x] fun y => fderiv ℝ f y (EuclideanSpace.single k 1) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hFk k y hy
    have h3 := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt.comp
      x hDx).fderiv
    rw [he.fderiv_eq]
    exact congrArg (fun L => L (EuclideanSpace.single l 1)) h3
  rw [key, key]
  exact hsym _ _

/-- Polygonal paths: let `U ⊆ ℝ^n` be open and path-connected. Then each two points of `U` are
joined by a polygonal path in `U`, made of finitely many segments.

In Lean: a polygonal path from `x` to `y` is a chain `x = p_0, p_1, ..., p_k = y` in which each
segment from `p_(i-1)` to `p_i` lies in `U`. This is `Relation.ReflTransGen` of the relation
"the segment from `p` to `q` lies in `U`". -/
@[book "lem:li-polygonal"]
theorem li_polygonal {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hc : IsPathConnected U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ U) :
    Relation.ReflTransGen (fun p q => segment ℝ p q ⊆ U) x y := by
  have key : ∀ z ∈ U, ∃ r > 0, ∀ w ∈ Metric.ball z r,
      w ∈ U ∧ segment ℝ z w ⊆ U ∧ segment ℝ w z ⊆ U := by
    intro z hz
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU z hz
    refine ⟨r, hr, fun w hw => ⟨hb hw, ?_, ?_⟩⟩
    · exact ((convex_ball z r).segment_subset (Metric.mem_ball_self hr) hw).trans hb
    · exact ((convex_ball z r).segment_subset hw (Metric.mem_ball_self hr)).trans hb
  have hu : IsOpen {z | z ∈ U ∧ Relation.ReflTransGen (fun p q => segment ℝ p q ⊆ U) x z} := by
    refine Metric.isOpen_iff.2 fun z hz => ?_
    obtain ⟨r, hr, h⟩ := key z hz.1
    exact ⟨r, hr, fun w hw => ⟨(h w hw).1, hz.2.tail (h w hw).2.1⟩⟩
  have hv : IsOpen {z | z ∈ U ∧ ¬ Relation.ReflTransGen (fun p q => segment ℝ p q ⊆ U) x z} := by
    refine Metric.isOpen_iff.2 fun z hz => ?_
    obtain ⟨r, hr, h⟩ := key z hz.1
    exact ⟨r, hr, fun w hw => ⟨(h w hw).1, fun hxw => hz.2 (hxw.tail (h w hw).2.2)⟩⟩
  have hsub := hc.isConnected.isPreconnected.subset_left_of_subset_union hu hv
    (Set.disjoint_left.2 fun z h1 h2 => h2.2 h1.2)
    (fun z hz => (em (Relation.ReflTransGen (fun p q => segment ℝ p q ⊆ U) x z)).elim
      (fun h => Or.inl ⟨hz, h⟩) fun h => Or.inr ⟨hz, h⟩)
    ⟨x, hx, hx, Relation.ReflTransGen.refl⟩
  exact (hsub hy).2

/-! ### The angle field and the winding number -/

/-- Angle field: the angle field is the vector field on `ℝ^2 \ {0}`
`A(x, y) = (-y / (x^2 + y^2), x / (x^2 + y^2))`.

In Lean: the plane is `ℝ × ℝ`. -/
@[book "def:angle-field"]
noncomputable def liAngleField (q : ℝ × ℝ) : ℝ × ℝ :=
  (-q.2 / (q.1 ^ 2 + q.2 ^ 2), q.1 / (q.1 ^ 2 + q.2 ^ 2))

/-- Winding number: let `γ` be a closed piecewise smooth curve in `ℝ^2` and let `p` be a point that
is not on its trace. The winding number of `γ` around `p` is
`w(γ, p) = (1 / 2π) ∮_γ A_p · dr`, the line integral of the angle field `A_p(x) = A(x - p)`.

In Lean: the plane is `ℝ × ℝ`, and the dot product is written with the coordinates. The unit circle
has the winding number 1 around the origin, by `liWinding_circle`. -/
@[book "def:winding-number"]
noncomputable def liWinding (γ : ℝ → ℝ × ℝ) (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ t in a..b, ((liAngleField (γ t - p)).1 * (deriv γ t).1 +
    (liAngleField (γ t - p)).2 * (deriv γ t).2)

/-- The unit circle goes once around the origin. -/
theorem liWinding_circle : liWinding (fun t => (cos t, sin t)) 0 (2 * π) 0 = 1 := by
  have hd : ∀ t, deriv (fun t => (cos t, sin t)) t = (-sin t, cos t) := fun t =>
    (HasDerivAt.prodMk (hasDerivAt_cos t) (hasDerivAt_sin t)).deriv
  have h1 : ∀ t : ℝ, (liAngleField ((cos t, sin t) - 0)).1 *
      (deriv (fun t => (cos t, sin t)) t).1 + (liAngleField ((cos t, sin t) - 0)).2 *
      (deriv (fun t => (cos t, sin t)) t).2 = 1 := by
    intro t
    rw [hd, sub_zero]
    simp only [liAngleField, cos_sq_add_sin_sq, div_one]
    nlinarith [sin_sq_add_cos_sq t]
  unfold liWinding
  rw [integral_congr (g := fun _ => (1 : ℝ)) fun t _ => h1 t, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one, inv_mul_cancel₀ (by positivity)]

/-- The angle field never meets the zero denominator away from the origin. -/
theorem liAngle_den_ne {q : ℝ × ℝ} (hq : q ≠ 0) : q.1 ^ 2 + q.2 ^ 2 ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
  exact hq (Prod.ext ((pow_eq_zero_iff two_ne_zero).1 h1) ((pow_eq_zero_iff two_ne_zero).1 h2))

/-- The angle field is closed but not conservative: the angle field `A` is a closed field on
`ℝ^2 \ {0}`, but it is not conservative there.

In Lean: the plane is `ℝ × ℝ`, and the partial derivatives `∂P / ∂y` and `∂Q / ∂x` of
`A = (P, Q)` are derivatives of functions of one variable. The last part says more than "not
conservative": no function that is differentiable on `ℝ^2 \ {0}` has the derivative
`v ↦ A · v`. -/
@[book "prop:angle-form-not-exact"]
theorem angle_form_not_exact :
    ContDiffOn ℝ 1 liAngleField {q | q ≠ 0} ∧
    (∀ x y : ℝ, (x, y) ≠ 0 →
      deriv (fun s => (liAngleField (x, s)).1) y = deriv (fun s => (liAngleField (s, y)).2) x) ∧
    ¬ ∃ f : ℝ × ℝ → ℝ, ∀ q : ℝ × ℝ, q ≠ 0 → DifferentiableAt ℝ f q ∧
      ∀ v : ℝ × ℝ, fderiv ℝ f q v = (liAngleField q).1 * v.1 + (liAngleField q).2 * v.2 := by
  refine ⟨?_, fun x y hxy => ?_, ?_⟩
  · have hden : ContDiff ℝ 1 fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 := by fun_prop
    have hne : ∀ q ∈ {q : ℝ × ℝ | q ≠ 0}, q.1 ^ 2 + q.2 ^ 2 ≠ 0 := fun q hq => liAngle_den_ne hq
    exact (contDiff_snd.neg.contDiffOn.div hden.contDiffOn hne).prodMk
      (contDiff_fst.contDiffOn.div hden.contDiffOn hne)
  · have hne : x ^ 2 + y ^ 2 ≠ 0 := liAngle_den_ne hxy
    have hsq : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := fun s => by
      simpa using hasDerivAt_pow 2 s
    have hP : HasDerivAt (fun s => -s / (x ^ 2 + s ^ 2))
        ((-1 * (x ^ 2 + y ^ 2) - -y * (2 * y)) / (x ^ 2 + y ^ 2) ^ 2) y :=
      (hasDerivAt_neg y).div ((hsq y).const_add (x ^ 2)) hne
    have hQ : HasDerivAt (fun s => s / (s ^ 2 + y ^ 2))
        ((1 * (x ^ 2 + y ^ 2) - x * (2 * x)) / (x ^ 2 + y ^ 2) ^ 2) x :=
      (hasDerivAt_id' x).div ((hsq x).add_const (y ^ 2)) hne
    have e1 : (fun s => (liAngleField (x, s)).1) = fun s => -s / (x ^ 2 + s ^ 2) := rfl
    have e2 : (fun s => (liAngleField (s, y)).2) = fun s => s / (s ^ 2 + y ^ 2) := rfl
    rw [e1, e2, hP.deriv, hQ.deriv]
    ring
  · rintro ⟨f, hf⟩
    have hγ : ∀ t : ℝ, (cos t, sin t) ≠ 0 := fun t h => by
      have h1 : cos t = 0 := congrArg Prod.fst h
      have h2 : sin t = 0 := congrArg Prod.snd h
      have h3 := sin_sq_add_cos_sq t
      rw [h1, h2] at h3
      norm_num at h3
    have hder : ∀ t : ℝ, HasDerivAt (fun t => f (cos t, sin t)) 1 t := by
      intro t
      have h1 := (hf _ (hγ t)).1.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_cos t).prodMk (hasDerivAt_sin t))
      refine h1.congr_deriv ?_
      rw [(hf _ (hγ t)).2]
      simp only [liAngleField, cos_sq_add_sin_sq, div_one]
      nlinarith [sin_sq_add_cos_sq t]
    have h2 := integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π) (fun t _ => hder t)
      intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, cos_two_pi, sin_two_pi, cos_zero,
      sin_zero, sub_self, sub_zero] at h2
    exact two_pi_pos.ne' h2

end Math3.N2
