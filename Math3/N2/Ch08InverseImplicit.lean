/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting
import Math3.Core

/-!
# N2 Chapter 8: the inverse and implicit function theorems

This module states and proves the results of Chapter 8 of the volume N2.

* Diffeomorphisms `InvDiffeoOn`, local diffeomorphisms `InvLocalDiffeo`, and the derivative of an
  inverse map.
* The contraction mapping theorem on a closed set of `ℝ^n`, with the error bound, and a
  contraction from a bound of the derivative.
* The inverse function theorem.
* Regular points `InvRegularPoint`, regular values `InvRegularValue`, and the tangent space
  `invTangentSpace` of a set, with the inclusion of the tangent space of a level set in the kernel
  of the derivative.
* The implicit function theorem for a map of `ℝ^l × ℝ^m` and in two variables, with the blocks
  `invBlockA` and `invBlockB` of the derivative.
* The tangent space of a level set at a regular point as the kernel of the derivative, with its
  dimension, and the curves with a given velocity `mem_invTangentSpace_of_ker`.
* The quadratic convergence of Newton's method.

The space `ℝ^n` is `EuclideanSpace ℝ (Fin n)`, and the derivative `Df(a)` is `fderiv ℝ f a`, a
continuous linear map. An invertible derivative is a continuous linear equivalence `≃L[ℝ]`. The
maps are defined on all of `ℝ^n`; an open set `U` of the book is a hypothesis where it is needed.

Not stated here: the level sets near regular points (`cor:inv-level-set-graph`), which choose `m`
of the `n` coordinates and put them last; here the implicit function theorem is stated only for
`ℝ^l × ℝ^m` with the split given.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open Filter Topology Set Metric

variable {n m : ℕ}

/-! ### Local diffeomorphisms -/

/-- The map `f` is a diffeomorphism of the open set `V` onto the open set `W`: it is a bijection of
`V` onto `W` of class `C^1`, with an inverse of class `C^1`. -/
def InvDiffeoOn (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V W : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen V ∧ IsOpen W ∧ BijOn f V W ∧ ContDiffOn ℝ 1 f V ∧
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), InvOn g f V W ∧ ContDiffOn ℝ 1 g W

/-- Local diffeomorphism: let `V` and `W` be open sets of `ℝ^n`. A map `f : V → W` is a
diffeomorphism of `V` onto `W` when `f` is a bijection, `f` is of class `C^1`, and the inverse map
`f^{-1} : W → V` is of class `C^1`.

Let `U ⊆ ℝ^n` be open, let `f : U → ℝ^n` be of class `C^1`, and let `a ∈ U`. The map `f` is a
local diffeomorphism at `a` when there are open sets `V ⊆ U` and `W` with `a ∈ V` and `f(a) ∈ W`,
such that `f` restricted to `V` is a diffeomorphism of `V` onto `W`.

In Lean: the diffeomorphisms are `InvDiffeoOn`. -/
@[book "def:local-diffeomorphism"]
def InvLocalDiffeo (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∃ V W, V ⊆ U ∧ a ∈ V ∧ f a ∈ W ∧ InvDiffeoOn f V W

/-- The derivative of an inverse: let `V` and `W` be open sets of `ℝ^n`, and let `f : V → W` be a
bijection with the inverse `g : W → V`. Let `a ∈ V` and `b = f(a)`. If `f` is differentiable at
`a` and `g` is differentiable at `b`, then the matrix `Df(a)` is invertible, and
`Dg(b) = Df(a)^{-1}`.

In Lean: the two derivatives are inverse to each other on both sides. -/
@[book "prop:inverse-derivative-rn"]
theorem inverse_derivative_rn {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V W : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hW : IsOpen W) (hfVW : MapsTo f V W)
    (hfg : InvOn g f V W) {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ V)
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g (f a)) :
    (fderiv ℝ g (f a)).comp (fderiv ℝ f a) = ContinuousLinearMap.id ℝ _ ∧
      (fderiv ℝ f a).comp (fderiv ℝ g (f a)) = ContinuousLinearMap.id ℝ _ := by
  have h1 : g ∘ f =ᶠ[𝓝 a] id :=
    Filter.eventually_of_mem (hV.mem_nhds ha) fun x hx => hfg.1 hx
  have h2 : f ∘ g =ᶠ[𝓝 (f a)] id :=
    Filter.eventually_of_mem (hW.mem_nhds (hfVW ha)) fun y hy => hfg.2 hy
  have hga : g (f a) = a := hfg.1 ha
  have hf' : DifferentiableAt ℝ f (g (f a)) := by
    rw [hga]
    exact hf
  have hc := fderiv_comp (f a) hf' hg
  rw [hga] at hc
  refine ⟨?_, ?_⟩
  · rw [← fderiv_comp a hg hf, h1.fderiv_eq, fderiv_id]
  · rw [← hc, h2.fderiv_eq, fderiv_id]

/-! ### The contraction principle -/

/-- Contraction mapping theorem in `ℝ^n`: let `E` be a closed set of `ℝ^n` that is not empty, and
let `g : E → E` be a contraction with the constant `L < 1`. Then:

1. the map `g` has exactly one fixed point `p` in `E`;
2. for each `x_0` in `E`, the sequence `x_{k+1} = g(x_k)` converges to `p`;
3. the error satisfies `‖x_k - p‖ ≤ L^k / (1 - L) ‖x_1 - x_0‖` for all `k ≥ 0`.

In Lean: `g` is a map of `ℝ^n` that sends `E` into `E`, with `‖g x - g y‖ ≤ L ‖x - y‖` on `E`
and `0 ≤ L < 1`, and `x_k` is the iterate `g^[k] x_0`. The proof uses `ContractingWith` of
Mathlib. -/
@[book "thm:contraction-rn"]
theorem contraction_rn {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsClosed E) (hne : E.Nonempty)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : MapsTo g E E) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : L < 1) (hc : ∀ x ∈ E, ∀ y ∈ E, ‖g x - g y‖ ≤ L * ‖x - y‖) :
    ∃ p ∈ E, g p = p ∧ (∀ q ∈ E, g q = q → q = p) ∧
      ∀ x₀ ∈ E, Tendsto (fun k => g^[k] x₀) atTop (𝓝 p) ∧
        ∀ k : ℕ, ‖g^[k] x₀ - p‖ ≤ L ^ k / (1 - L) * ‖g x₀ - x₀‖ := by
  have : CompleteSpace E := hE.completeSpace_coe
  have : Nonempty E := hne.to_subtype
  set K : NNReal := ⟨L, hL0⟩ with hKdef
  have hKL : (K : ℝ) = L := rfl
  have hK1 : K < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, hKL]
    exact hL
  have hK : ContractingWith K (hg.restrict g E E) := by
    refine ⟨hK1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm, hKL]
    exact hc x x.2 y y.2
  have hit : ∀ (k : ℕ) (x : E), ((hg.restrict g E E)^[k] x : EuclideanSpace ℝ (Fin n)) =
      g^[k] x := fun k x => hg.coe_iterate_restrict x k
  set p := ContractingWith.fixedPoint _ hK
  refine ⟨p, p.2, congrArg Subtype.val hK.fixedPoint_isFixedPt, fun q hq hgq => ?_,
    fun x₀ hx₀ => ⟨?_, fun k => ?_⟩⟩
  · have hfix : Function.IsFixedPt (hg.restrict g E E) ⟨q, hq⟩ := Subtype.ext hgq
    exact congrArg Subtype.val (hK.fixedPoint_unique hfix)
  · have h := (continuous_subtype_val.tendsto _).comp (hK.tendsto_iterate_fixedPoint ⟨x₀, hx₀⟩)
    simpa [Function.comp_def, hit] using h
  · have h := hK.apriori_dist_iterate_fixedPoint_le ⟨x₀, hx₀⟩ k
    simp only [Subtype.dist_eq, hit, dist_eq_norm, MapsTo.val_restrict_apply, hKL] at h
    rw [norm_sub_rev x₀] at h
    refine h.trans (le_of_eq ?_)
    ring

/-- A derivative bound gives a contraction: let `U ⊆ ℝ^n` be open, let `g : U → ℝ^n` be
differentiable, and let the closed ball `B̄ = B̄(c, r)` lie in `U`. Suppose that there is a number
`L < 1` with `‖Dg(x)‖ ≤ L` for all `x ∈ B̄`, and `‖g(c) - c‖ ≤ (1 - L) r`. Then `g` maps `B̄` into
`B̄` and is a contraction of `B̄` with the constant `L`. So `g` has exactly one fixed point in `B̄`.

In Lean: `g` is differentiable at each point of the closed ball, and no open set `U` is needed. -/
@[book "prop:inv-derivative-contraction"]
theorem inv_derivative_contraction {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n)} {r L : ℝ} (hL : L < 1)
    (hg : ∀ x ∈ closedBall c r, DifferentiableAt ℝ g x)
    (hD : ∀ x ∈ closedBall c r, ‖fderiv ℝ g x‖ ≤ L) (hc : ‖g c - c‖ ≤ (1 - L) * r) :
    MapsTo g (closedBall c r) (closedBall c r) ∧
      (∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, ‖g x - g y‖ ≤ L * ‖x - y‖) ∧
      ∃! p, p ∈ closedBall c r ∧ g p = p := by
  have hr : 0 ≤ r := by nlinarith [norm_nonneg (g c - c)]
  have hcB : c ∈ closedBall c r := mem_closedBall_self hr
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hD c hcB)
  have hlip : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, ‖g x - g y‖ ≤ L * ‖x - y‖ :=
    fun x hx y hy => (convex_closedBall c r).norm_image_sub_le_of_norm_fderiv_le hg hD hy hx
  have hmaps : MapsTo g (closedBall c r) (closedBall c r) := by
    intro x hx
    rw [mem_closedBall_iff_norm] at hx ⊢
    have h1 := hlip x (mem_closedBall_iff_norm.2 hx) c hcB
    calc ‖g x - c‖ = ‖(g x - g c) + (g c - c)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖g x - g c‖ + ‖g c - c‖ := norm_add_le _ _
      _ ≤ L * ‖x - c‖ + (1 - L) * r := add_le_add h1 hc
      _ ≤ L * r + (1 - L) * r := by gcongr
      _ = r := by ring
  obtain ⟨p, hp, hgp, huniq, -⟩ :=
    contraction_rn isClosed_closedBall ⟨c, hcB⟩ hmaps hL0 hL hlip
  exact ⟨hmaps, hlip, p, ⟨hp, hgp⟩, fun q hq => huniq q hq.1 hq.2⟩

/-! ### The inverse function theorem -/

/-- Inverse function theorem: let `U ⊆ ℝ^n` be open, let `f : U → ℝ^n` be of class `C^1`, and let
`a ∈ U` with `Df(a)` invertible. Then there are an open set `V ⊆ U` with `a ∈ V` and an open set
`W` with `f(a) ∈ W` such that:

1. the map `f` sends `V` one to one onto `W`;
2. the inverse `g : W → V` of `f` on `V` is of class `C^1`, and `Dg(y) = Df(g(y))^{-1}` for all
   `y ∈ W`.

So `f` is a local diffeomorphism at `a`.

In Lean: `Df(a)` is the equivalence `f'`. For each `y ∈ W` the derivative of `f` at `g(y)` is an
equivalence `e`, and the derivative of `g` at `y` is `e.symm`. The last claim is
`inverse_function_localDiffeo`. The proof uses `ContDiffAt.toOpenPartialHomeomorph` of
Mathlib. -/
@[book "thm:inverse-function"]
theorem inverse_function {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiffOn ℝ 1 f U)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U)
    {f' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hf' : HasFDerivAt f (f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) a) :
    ∃ V W : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ IsOpen W ∧ V ⊆ U ∧ a ∈ V ∧ f a ∈ W ∧
      BijOn f V W ∧ ∃ g, InvOn g f V W ∧ ContDiffOn ℝ 1 g W ∧
        ∀ y ∈ W, ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
          HasFDerivAt f (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (g y) ∧
          HasFDerivAt g (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y := by
  have hfa : ContDiffAt ℝ 1 f a := hf.contDiffAt (hU.mem_nhds ha)
  obtain ⟨Φ, hΦf, haΦ⟩ : ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)), ⇑Φ = f ∧ a ∈ Φ.source :=
    ⟨hfa.toOpenPartialHomeomorph f hf' one_ne_zero, rfl,
      hfa.mem_toOpenPartialHomeomorph_source hf' one_ne_zero⟩
  subst hΦf
  set O : Set (EuclideanSpace ℝ (Fin n)) := U ∩ fderiv ℝ Φ ⁻¹'
    range ((↑) : (EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) with hOdef
  have hO : IsOpen O :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  set V := Φ.source ∩ O with hVdef
  have hV : IsOpen V := Φ.open_source.inter hO
  have haV : a ∈ V := ⟨haΦ, ha, f', hf'.fderiv.symm⟩
  set W := Φ.target ∩ Φ.symm ⁻¹' V with hWdef
  have hW : IsOpen W := Φ.isOpen_inter_preimage_symm hV
  have hl : ∀ x ∈ V, Φ.symm (Φ x) = x := fun x hx => Φ.left_inv hx.1
  have hr : ∀ y ∈ W, Φ (Φ.symm y) = y := fun y hy => Φ.right_inv hy.1
  have hfW : MapsTo Φ V W := fun x hx =>
    ⟨Φ.map_source hx.1, by rw [mem_preimage, hl x hx]; exact hx⟩
  have hgV : MapsTo Φ.symm W V := fun y hy => hy.2
  have hbij : BijOn Φ V W := by
    refine ⟨hfW, fun x hx y hy hxy => ?_, fun y hy => ⟨Φ.symm y, hgV hy, hr y hy⟩⟩
    calc x = Φ.symm (Φ x) := (hl x hx).symm
      _ = Φ.symm (Φ y) := by rw [hxy]
      _ = y := hl y hy
  have hder : ∀ y ∈ W, ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivAt Φ (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (Φ.symm y) ∧
        ContDiffAt ℝ 1 Φ.symm y ∧
        HasFDerivAt Φ.symm (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
          y := by
    intro y hy
    obtain ⟨e, he⟩ := hy.2.2.2
    have hcd : ContDiffAt ℝ 1 Φ (Φ.symm y) := hf.contDiffAt (hU.mem_nhds hy.2.2.1)
    have hd : HasFDerivAt Φ (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (Φ.symm y) := by
      rw [he]
      exact (hcd.differentiableAt one_ne_zero).hasFDerivAt
    exact ⟨e, hd, Φ.contDiffAt_symm hy.1 hd hcd, Φ.hasFDerivAt_symm hy.1 hd⟩
  refine ⟨V, W, hV, hW, fun x hx => hx.2.1, haV, hfW haV, hbij, Φ.symm,
    ⟨fun x hx => hl x hx, fun y hy => hr y hy⟩,
    fun y hy => (hder y hy).choose_spec.2.1.contDiffWithinAt, fun y hy => ?_⟩
  obtain ⟨e, hd, -, hds⟩ := hder y hy
  exact ⟨e, hd, hds⟩

/-- The last claim of the inverse function theorem: under its hypotheses, `f` is a local
diffeomorphism at `a`. -/
theorem inverse_function_localDiffeo {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiffOn ℝ 1 f U)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U)
    {f' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hf' : HasFDerivAt f (f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) a) :
    InvLocalDiffeo U f a := by
  obtain ⟨V, W, hV, hW, hVU, haV, hfaW, hbij, g, hinv, hg, -⟩ := inverse_function hU hf ha hf'
  exact ⟨V, W, hVU, haV, hfaW, hV, hW, hbij, hf.mono hVU, g, hinv, hg⟩

/-! ### Level sets -/

/-- The point `x` is a regular point of `F` when the derivative `DF(x)` has rank `m`. -/
def InvRegularPoint (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Module.finrank ℝ (LinearMap.range
    (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) = m

/-- Regular point and regular value: let `U ⊆ ℝ^n` be open, and let `F : U → ℝ^m` be of class
`C^1` with `m ≤ n`. A point `x` of `U` is a regular point of `F` when the matrix `DF(x)` has rank
`m`. A vector `c` of `ℝ^m` is a regular value of `F` when every point `x` of `U` with `F(x) = c` is
a regular point.

In Lean: the regular points are `InvRegularPoint`, with the rank as the dimension of the range
of `fderiv ℝ F x`. -/
@[book "def:regular-value"]
def InvRegularValue (U : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin m)) :
    Prop :=
  ∀ x ∈ U, F x = c → InvRegularPoint F x

/-- Tangent space of a level set: let `S` be a set of `ℝ^n`, and let `a ∈ S`. A vector `v` of
`ℝ^n` is a tangent vector of `S` at `a` when there are a `δ > 0` and a curve
`γ : (-δ, δ) → ℝ^n` of class `C^1` with values in `S`, `γ(0) = a` and `γ'(0) = v`. The set of the
tangent vectors is the tangent space `T_a S`. -/
@[book "def:tangent-space-level-set"]
def invTangentSpace (S : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ δ > 0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 γ (Ioo (-δ) δ) ∧
    (∀ t ∈ Ioo (-δ) δ, γ t ∈ S) ∧ γ 0 = a ∧ HasDerivAt γ v 0}

/-- The zero vector is a tangent vector: take the constant curve. -/
theorem zero_mem_invTangentSpace {S : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ S) : 0 ∈ invTangentSpace S a :=
  ⟨1, one_pos, fun _ => a, contDiffOn_const, fun _ _ => ha, rfl, hasDerivAt_const 0 a⟩

/-- One inclusion of `prop:tangent-space-kernel`: a tangent vector of the level set
`{x : F(x) = c}` at `a` lies in the kernel of `DF(a)`. -/
theorem invTangentSpace_subset_ker {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin m)} {a : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F a)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ invTangentSpace {x | F x = c} a) :
    fderiv ℝ F a v = 0 := by
  obtain ⟨δ, hδ, γ, -, hS, h0, hγ⟩ := hv
  have hFa : HasFDerivAt F (fderiv ℝ F a) (γ 0) := by
    rw [h0]
    exact hF.hasFDerivAt
  have h1 : HasDerivAt (F ∘ γ) (fderiv ℝ F a v) 0 := hFa.comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt (F ∘ γ) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (by linarith : -δ < 0) hδ] with t ht
    exact hS t ht
  exact h1.unique h2

/-! ### The implicit function theorem -/

section Implicit

variable {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- The block `A(x)` of the derivative `DF(x)` of a map `F` of `x = (u, w)`: the derivative by
`u`. -/
noncomputable def invBlockA (F : E₁ × E₂ → G) (x : E₁ × E₂) : E₁ →L[ℝ] G :=
  fderiv ℝ F x ∘L ContinuousLinearMap.inl ℝ E₁ E₂

/-- The block `B(x)` of the derivative `DF(x)` of a map `F` of `x = (u, w)`: the derivative by
`w`. -/
noncomputable def invBlockB (F : E₁ × E₂ → G) (x : E₁ × E₂) : E₂ →L[ℝ] G :=
  fderiv ℝ F x ∘L ContinuousLinearMap.inr ℝ E₁ E₂

/-- The implicit function theorem for a map of a product `E₁ × E₂` of two complete spaces. It is
`thm:implicit-function` with `ℝ^(n-m) × ℝ^m` replaced by `E₁ × E₂`. The proof uses
`ContDiffAt.implicitFunction` of Mathlib at `a`, and again at each point of the graph. -/
theorem implicit_function_prod {U : Set (E₁ × E₂)} (hU : IsOpen U) {F : E₁ × E₂ → G}
    {k : WithTop ℕ∞} (hk : 1 ≤ k) (hF : ContDiffOn ℝ k F U) {a : E₁ × E₂} (ha : a ∈ U)
    (hB : (invBlockB F a).IsInvertible) :
    ∃ (V : Set E₁) (W : Set (E₁ × E₂)) (φ : E₁ → E₂), IsOpen V ∧ a.1 ∈ V ∧ IsOpen W ∧ W ⊆ U ∧
      a ∈ W ∧ ContDiffOn ℝ k φ V ∧ φ a.1 = a.2 ∧
      {x ∈ W | F x = F a} = (fun u => (u, φ u)) '' V ∧
      ∀ u ∈ V, (invBlockB F (u, φ u)).IsInvertible ∧
        HasFDerivAt φ (-(invBlockB F (u, φ u)).inverse ∘L invBlockA F (u, φ u)) u := by
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have hcd : ∀ x ∈ U, ContDiffAt ℝ k F x := fun x hx => hF.contDiffAt (hU.mem_nhds hx)
  set O : Set (E₁ × E₂) := U ∩ invBlockB F ⁻¹' range ((↑) : (E₂ ≃L[ℝ] G) → E₂ →L[ℝ] G)
    with hOdef
  have hO : IsOpen O :=
    ((hF.continuousOn_fderiv_of_isOpen hU hk).clm_comp continuousOn_const).isOpen_inter_preimage
      hU ContinuousLinearEquiv.isOpen
  have haO : a ∈ O := ⟨ha, hB⟩
  set ψ := (hcd a ha).implicitFunction hk0 hB with hψ
  obtain ⟨W, hWp, hW, haW⟩ := _root_.eventually_nhds_iff.mp
    ((hO.eventually_mem haO).and ((hcd a ha).eventually_apply_eq_iff_implicitFunction hk0 hB))
  have key : ∀ u, (u, ψ u) ∈ W → ContDiffAt ℝ k ψ u ∧
      HasFDerivAt ψ (-(invBlockB F (u, ψ u)).inverse ∘L invBlockA F (u, ψ u)) u := by
    intro u hu
    obtain ⟨⟨hbU, hbB⟩, -⟩ := hWp _ hu
    have hFb : F (u, ψ u) = F a := (hWp _ hu).2.mpr rfl
    have h1 : (hcd _ hbU).implicitFunction hk0 hbB u = ψ u :=
      (hcd _ hbU).implicitFunction_apply_self hk0 hbB
    have hc : ContinuousAt (fun x => (x, (hcd _ hbU).implicitFunction hk0 hbB x)) u :=
      continuousAt_id.prodMk ((hcd _ hbU).contDiffAt_implicitFunction hk0 hbB).continuousAt
    have hWu : W ∈ 𝓝 (u, (hcd _ hbU).implicitFunction hk0 hbB u) := by
      rw [h1]
      exact hW.mem_nhds hu
    have heq : ψ =ᶠ[𝓝 u] (hcd _ hbU).implicitFunction hk0 hbB := by
      filter_upwards [hc.preimage_mem_nhds hWu,
        (hcd _ hbU).eventually_apply_implicitFunction hk0 hbB] with x hx hFx
      exact (hWp _ hx).2.mp (hFx.trans hFb)
    exact ⟨((hcd _ hbU).contDiffAt_implicitFunction hk0 hbB).congr_of_eventuallyEq heq,
      ((hcd _ hbU).hasStrictFDerivAt_implicitFunction hk0 hbB).hasFDerivAt.congr_of_eventuallyEq
        heq⟩
  set V : Set E₁ := {u | (u, ψ u) ∈ W} with hVdef
  have hV : IsOpen V := isOpen_iff_mem_nhds.mpr fun u hu =>
    (continuousAt_id.prodMk (key u hu).1.continuousAt).preimage_mem_nhds (hW.mem_nhds hu)
  have hψa : ψ a.1 = a.2 := (hcd a ha).implicitFunction_apply_self hk0 hB
  have haV : a.1 ∈ V := by
    change (a.1, ψ a.1) ∈ W
    rw [hψa]
    exact haW
  refine ⟨V, W, ψ, hV, haV, hW, fun x hx => (hWp x hx).1.1, haW,
    fun u hu => (key u hu).1.contDiffWithinAt, hψa, ?_,
    fun u hu => ⟨(hWp _ hu).1.2, (key u hu).2⟩⟩
  ext x
  constructor
  · rintro ⟨hxW, hFx⟩
    have h : ψ x.1 = x.2 := (hWp x hxW).2.mp hFx
    refine ⟨x.1, ?_, ?_⟩
    · change (x.1, ψ x.1) ∈ W
      rw [h]
      exact hxW
    · change (x.1, ψ x.1) = x
      rw [h]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hu, (hWp _ hu).2.mpr rfl⟩

end Implicit

/-- Implicit function theorem: let `U ⊆ ℝ^n` be open, let `F : U → ℝ^m` be of class `C^1` with
`1 ≤ m < n`, let `a = (b, a_2)` be a point of `U`, and let `c = F(a)`. Write `DF(a) = [A B]` as
above, and suppose that the `m × m` matrix `B` is invertible. Then there are an open set `V` of
`ℝ^(n-m)` with `b ∈ V`, an open set `W ⊆ U` with `a ∈ W`, and a map `φ : V → ℝ^m` of class `C^1`
with `φ(b) = a_2`, such that `{x ∈ W : F(x) = c} = {(u, φ(u)) : u ∈ V}`. For each `u` in `V` the
block `B(u, φ(u))` is invertible, and `Dφ(u) = -B(u, φ(u))^{-1} A(u, φ(u))`, in particular
`Dφ(b) = -B^{-1} A`. If `F` is of class `C^k`, then `φ` is of class `C^k`.

In Lean: `ℝ^n` is the product `ℝ^l × ℝ^m` with `l = n - m`, so a point is the pair `(u, w)`. The
blocks are `invBlockA` and `invBlockB`, and the class is any `k ≥ 1`, with `k = 1` for the first
claim. The bounds `1 ≤ m < n` are not needed. -/
@[book "thm:implicit-function"]
theorem implicit_function {l : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {k : WithTop ℕ∞} (hk : 1 ≤ k) (hF : ContDiffOn ℝ k F U)
    {a : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)} (ha : a ∈ U)
    (hB : (invBlockB F a).IsInvertible) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin l)))
      (W : Set (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))
      (φ : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)), IsOpen V ∧ a.1 ∈ V ∧
      IsOpen W ∧ W ⊆ U ∧ a ∈ W ∧ ContDiffOn ℝ k φ V ∧ φ a.1 = a.2 ∧
      {x ∈ W | F x = F a} = (fun u => (u, φ u)) '' V ∧
      ∀ u ∈ V, (invBlockB F (u, φ u)).IsInvertible ∧
        HasFDerivAt φ (-(invBlockB F (u, φ u)).inverse ∘L invBlockA F (u, φ u)) u :=
  implicit_function_prod hU hk hF ha hB

/-- Implicit function theorem in two variables: let `U ⊆ ℝ^2` be open, let `F : U → ℝ` be of class
`C^1`, and let `(a, b)` be a point of `U` with `F(a, b) = 0` and `F_y(a, b) ≠ 0`. Then there are
open intervals `I` with `a ∈ I` and `J` with `b ∈ J`, with `I × J ⊆ U`, and a function
`φ : I → J` of class `C^1`, such that for all `(x, y)` in `I × J`: `F(x, y) = 0 ↔ y = φ(x)`. The
derivative of `φ` is `φ'(x) = -F_x(x, φ(x)) / F_y(x, φ(x))` for all `x ∈ I`.

In Lean: the plane is `ℝ × ℝ`, the partial derivatives are `F_x(p) = DF(p)(1, 0)` and
`F_y(p) = DF(p)(0, 1)`, and the intervals are `I = (a - δ, a + δ)` and `J = (b - ε, b + ε)`. The
claim includes `F_y(x, φ(x)) ≠ 0`. The proof uses `implicit_function_prod`. -/
@[book "thm:implicit-function-two-variables"]
theorem implicit_function_two_variables {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F U) {a b : ℝ} (hab : (a, b) ∈ U) (hF0 : F (a, b) = 0)
    (hFy : fderiv ℝ F (a, b) (0, 1) ≠ 0) :
    ∃ δ > 0, ∃ ε > 0, ∃ φ : ℝ → ℝ, Ioo (a - δ) (a + δ) ×ˢ Ioo (b - ε) (b + ε) ⊆ U ∧
      MapsTo φ (Ioo (a - δ) (a + δ)) (Ioo (b - ε) (b + ε)) ∧
      ContDiffOn ℝ 1 φ (Ioo (a - δ) (a + δ)) ∧
      (∀ x ∈ Ioo (a - δ) (a + δ), ∀ y ∈ Ioo (b - ε) (b + ε), F (x, y) = 0 ↔ y = φ x) ∧
      ∀ x ∈ Ioo (a - δ) (a + δ), fderiv ℝ F (x, φ x) (0, 1) ≠ 0 ∧
        HasDerivAt φ (-(fderiv ℝ F (x, φ x) (1, 0) / fderiv ℝ F (x, φ x) (0, 1))) x := by
  have hB : (invBlockB F (a, b)).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hFy), by ext; simp [invBlockB]⟩
  obtain ⟨V, W, φ, hV, haV, hW, hWU, habW, hφ, hφa, hgraph, hder⟩ :=
    implicit_function_prod hU le_rfl hF hab hB
  have hφa' : φ a = b := hφa
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW _ habW
  have hφc : ContinuousAt φ a := (hφ.contDiffAt (hV.mem_nhds haV)).continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁φ⟩ := Metric.continuousAt_iff.mp hφc ε hε
  obtain ⟨δ₂, hδ₂, hδ₂V⟩ := Metric.isOpen_iff.mp hV a haV
  have hδ : 0 < min (min δ₁ δ₂) ε := lt_min (lt_min hδ₁ hδ₂) hε
  refine ⟨min (min δ₁ δ₂) ε, hδ, ε, hε, φ, ?_⟩
  simp only [← Real.ball_eq_Ioo]
  set δ := min (min δ₁ δ₂) ε with hδdef
  have hxV : ∀ x ∈ ball a δ, x ∈ V := fun x hx =>
    hδ₂V (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx)
  have hbox : ball a δ ×ˢ ball b ε ⊆ W := by
    refine Subset.trans ?_ hεW
    rw [← ball_prod_same]
    exact prod_mono (ball_subset_ball (min_le_right _ _)) subset_rfl
  have hmaps : MapsTo φ (ball a δ) (ball b ε) := by
    intro x hx
    rw [mem_ball, ← hφa']
    exact hδ₁φ (lt_of_lt_of_le (mem_ball.mp hx) ((min_le_left _ _).trans (min_le_left _ _)))
  refine ⟨hbox.trans hWU, hmaps, hφ.mono fun x hx => hxV x hx, fun x hx y hy => ?_,
    fun x hx => ?_⟩
  · have hxyW : (x, y) ∈ W := hbox ⟨hx, hy⟩
    constructor
    · intro h
      have h' : (x, y) ∈ {p ∈ W | F p = F (a, b)} := ⟨hxyW, by rw [h, hF0]⟩
      rw [hgraph] at h'
      obtain ⟨u, -, hu⟩ := h'
      simp only [Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      rfl
    · rintro rfl
      have h' : (x, φ x) ∈ (fun u => (u, φ u)) '' V := ⟨x, hxV x hx, rfl⟩
      rw [← hgraph] at h'
      exact h'.2.trans hF0
  · obtain ⟨⟨e, he⟩, hdx⟩ := hder x (hxV x hx)
    have hBe : ∀ t : ℝ, e t = t * fderiv ℝ F (x, φ x) (0, 1) := by
      intro t
      rw [← ContinuousLinearEquiv.coe_coe, he]
      have ht : ((0 : ℝ), t) = t • ((0 : ℝ), (1 : ℝ)) := by simp
      simp only [invBlockB, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.inr_apply]
      rw [ht, map_smul, smul_eq_mul]
    have hFy' : fderiv ℝ F (x, φ x) (0, 1) ≠ 0 := by
      intro h0
      have h1 : e 1 = 0 := by rw [hBe, h0, mul_zero]
      exact one_ne_zero (e.map_eq_zero_iff.mp h1)
    refine ⟨hFy', ?_⟩
    have hval : (-(invBlockB F (x, φ x)).inverse ∘L invBlockA F (x, φ x)) 1 =
        -(fderiv ℝ F (x, φ x) (1, 0) / fderiv ℝ F (x, φ x) (0, 1)) := by
      rw [← he, ContinuousLinearMap.inverse_equiv]
      simp only [neg_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearEquiv.coe_coe, neg_inj]
      rw [ContinuousLinearEquiv.symm_apply_eq, hBe, div_mul_cancel₀ _ hFy']
      simp [invBlockA]
    have h := hdx.hasDerivAt
    rwa [hval] at h

/-! ### The tangent space of a level set -/

/-- Curves with a given velocity: at a regular point `a` of `F` in `U`, each vector `v` of the
kernel of `DF(a)` is the velocity of a `C^1` curve in the level set `U ∩ {x : F(x) = F(a)}`. The
curve is `t ↦ ψ(F(a), t v)`, with the implicit function `ψ` of
`HasStrictFDerivAt.implicitFunction` of Mathlib. This is `lem:lag-tangent-curves` of Chapter 9,
and the second inclusion of `prop:tangent-space-kernel`. -/
theorem mem_invTangentSpace_of_ker {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : ContDiffOn ℝ 1 F U)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U) (hreg : InvRegularPoint F a)
    {v : EuclideanSpace ℝ (Fin n)} (hv : fderiv ℝ F a v = 0) :
    v ∈ invTangentSpace (U ∩ {x | F x = F a}) a := by
  have hcd : ContDiffAt ℝ 1 F a := hF.contDiffAt (hU.mem_nhds ha)
  have hs : HasStrictFDerivAt F (fderiv ℝ F a) a :=
    hcd.hasStrictFDerivAt (hcd.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hrange : (fderiv ℝ F a).range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_euclideanSpace_fin]
    exact hreg
  have hker := (fderiv ℝ F a).ker_closedComplemented_of_finiteDimensional_range
  set D := hs.implicitFunctionDataOfComplemented F (fderiv ℝ F a) hrange hker with hDdef
  set φ := hs.implicitFunction F (fderiv ℝ F a) hrange with hφdef
  have hpt : D.prodFun D.pt = (F a, 0) := by simp [hDdef, ImplicitFunctionData.prodFun]
  have hl : ContDiffAt ℝ 1 D.leftFun D.pt := hcd
  have hr : ContDiffAt ℝ 1 D.rightFun D.pt := by
    change ContDiffAt ℝ 1 (fun x => (Classical.choose hker) (x - a)) a
    exact ((Classical.choose hker).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hcdφ : ContDiffAt ℝ 1 (Function.uncurry φ) (F a, 0) := by
    have h := D.contDiffAt_implicitFunction hl hr one_ne_zero
    rw [hpt] at h
    exact h
  have hφ0 : Function.uncurry φ (F a, 0) = a := hs.implicitFunction_apply_image hrange
  have hUev : ∀ᶠ q in 𝓝 (F a, (0 : (fderiv ℝ F a).ker)), Function.uncurry φ q ∈ U :=
    hcdφ.continuousAt.preimage_mem_nhds (by rw [hφ0]; exact hU.mem_nhds ha)
  set w : (fderiv ℝ F a).ker := ⟨v, LinearMap.mem_ker.mpr hv⟩ with hwdef
  set c : ℝ → EuclideanSpace ℝ (Fin m) × (fderiv ℝ F a).ker := fun t => (F a, t • w) with hcdef
  have hcc : ContDiff ℝ 1 c := contDiff_const.prodMk (contDiff_id.smul contDiff_const)
  have hc0 : c 0 = (F a, 0) := by simp [hcdef]
  have ht : Tendsto c (𝓝 0) (𝓝 (F a, 0)) := by
    have h := hcc.continuous.tendsto 0
    rwa [hc0] at h
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (c t) ∧
      F (Function.uncurry φ (c t)) = (c t).1 ∧ Function.uncurry φ (c t) ∈ U :=
    ht.eventually ((hcdφ.eventually (by simp)).and
      ((hs.map_implicitFunction_eq hrange).and hUev))
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.mp hev
  have hIoo : ∀ t ∈ Ioo (-δ) δ, dist t 0 < δ := fun t ht => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ht
  refine ⟨δ, hδ, fun t => Function.uncurry φ (c t), fun t ht' => ?_, fun t ht' => ?_, ?_, ?_⟩
  · exact ((hP (hIoo t ht')).1.comp t hcc.contDiffAt).contDiffWithinAt
  · exact ⟨(hP (hIoo t ht')).2.2, (hP (hIoo t ht')).2.1⟩
  · change Function.uncurry φ (c 0) = a
    rw [hc0]
    exact hφ0
  · have h1 : HasDerivAt (fun t : ℝ => t • w) ((1 : ℝ) • w) 0 := (hasDerivAt_id 0).smul_const w
    have h2 := (hs.to_implicitFunction hrange).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1
      (by simp)
    have h3 : HasDerivAt (fun t => Function.uncurry φ (c t))
        ((fderiv ℝ F a).ker.subtypeL ((1 : ℝ) • w)) 0 := h2
    rwa [one_smul, Submodule.subtypeL_apply] at h3

/-- The tangent space is a kernel: let `U ⊆ ℝ^n` be open, let `F : U → ℝ^m` be of class `C^1`
with `m < n`, let `S = {x ∈ U : F(x) = c}`, and let `a` be a point of `S` that is a regular point
of `F`. Then `T_a S = ker DF(a) = {v ∈ ℝ^n : DF(a) v = 0}`. In particular `T_a S` is a subspace of
`ℝ^n` of dimension `n - m`.

In Lean: the kernel is the kernel of `fderiv ℝ F a` as a linear map, and the bound `m < n` is not
needed. One inclusion is `invTangentSpace_subset_ker`, the other is `mem_invTangentSpace_of_ker`,
and the dimension comes from the rank-nullity theorem. -/
@[book "prop:tangent-space-kernel"]
theorem tangent_space_kernel {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : ContDiffOn ℝ 1 F U)
    {c : EuclideanSpace ℝ (Fin m)} {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U) (hac : F a = c)
    (hreg : InvRegularPoint F a) :
    invTangentSpace (U ∩ {x | F x = c}) a =
        (LinearMap.ker (fderiv ℝ F a : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
          Set (EuclideanSpace ℝ (Fin n))) ∧
      Module.finrank ℝ (LinearMap.ker
        (fderiv ℝ F a : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) = n - m := by
  subst hac
  have hda : DifferentiableAt ℝ F a :=
    (hF.contDiffAt (hU.mem_nhds ha)).differentiableAt one_ne_zero
  refine ⟨Subset.antisymm (fun v hv => ?_) (fun v hv => mem_invTangentSpace_of_ker hU hF ha hreg
    (LinearMap.mem_ker.mp hv)), ?_⟩
  · obtain ⟨δ, hδ, γ, hγ, hS, h0, hd⟩ := hv
    exact LinearMap.mem_ker.mpr (invTangentSpace_subset_ker hda
      ⟨δ, hδ, γ, hγ, fun t ht => (hS t ht).2, h0, hd⟩)
  · have h := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ F a : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    rw [finrank_euclideanSpace_fin] at h
    unfold InvRegularPoint at hreg
    omega

/-! ### Newton's method -/

/-- The radius `ρ = min(r, 1/(2K))` of Newton's method, where `1/(2K)` is read as `∞` for
`K = 0`, so that then `ρ = r`. -/
noncomputable def newtonRadius (r K : ℝ) : ℝ :=
  if K = 0 then r else min r (1 / (2 * K))

theorem newtonRadius_le (r K : ℝ) : newtonRadius r K ≤ r := by
  unfold newtonRadius
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Quadratic convergence of Newton's method: let `U ⊆ ℝ^n` be open, let `F : U → ℝ^n` be
differentiable, and let `p ∈ U` with `F(p) = 0`. Suppose that there are numbers `r > 0`, `β` and
`γ` such that the closed ball `B = B(p, r)` lies in `U` and, for all `x, y` in `B`, `DF(x)` is
invertible with `‖DF(x)^{-1}‖ ≤ β`, and `‖DF(x) - DF(y)‖ ≤ γ ‖x - y‖`. Put `K = βγ`. If
`‖x_0 - p‖ ≤ ρ` with `ρ = min(r, 1/(2K))`, then the Newton iterates stay in `B(p, ρ)`, they
converge to `p`, and `‖x_{k+1} - p‖ ≤ K ‖x_k - p‖^2` for all `k ≥ 0`.

In Lean: the iterates are any sequence with `x_{k+1} = x_k - DF(x_k)^{-1} F(x_k)`, where the
inverse is `ContinuousLinearMap.inverse`, and an invertible `DF(x)` is a continuous linear
equivalence `L`. The radius `ρ` is `newtonRadius r K`, which is `r` for `K = 0`. -/
@[book "thm:newton-rn"]
theorem newton_rn {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : DifferentiableOn ℝ F U)
    {p : EuclideanSpace ℝ (Fin n)} (hFp : F p = 0) {r β γ : ℝ} (hr : 0 < r)
    (hBU : closedBall p r ⊆ U)
    (hinv : ∀ x ∈ closedBall p r, ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ F x ∧
        ‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ β)
    (hlip : ∀ x ∈ closedBall p r, ∀ y ∈ closedBall p r,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ γ * ‖x - y‖)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k, x (k + 1) = x k - (fderiv ℝ F (x k)).inverse (F (x k)))
    (hx0 : ‖x 0 - p‖ ≤ newtonRadius r (β * γ)) :
    (∀ k, x k ∈ closedBall p (newtonRadius r (β * γ))) ∧ Tendsto x atTop (𝓝 p) ∧
      ∀ k, ‖x (k + 1) - p‖ ≤ β * γ * ‖x k - p‖ ^ 2 := by
  have hp : p ∈ closedBall p r := mem_closedBall_self hr.le
  have hβ : 0 ≤ β := by
    obtain ⟨L, -, hL⟩ := hinv p hp
    exact (norm_nonneg _).trans hL
  have step : ∀ y ∈ closedBall p r,
      ‖y - (fderiv ℝ F y).inverse (F y) - p‖ ≤ β * γ * ‖y - p‖ ^ 2 := by
    intro y hy
    rcases le_or_gt 0 γ with hγ | hγ
    · obtain ⟨L, hL, hLβ⟩ := hinv y hy
      set M := fderiv ℝ F y with hMdef
      set s := closedBall y ‖y - p‖ ∩ closedBall p r with hsdef
      have hs : Convex ℝ s := (convex_closedBall _ _).inter (convex_closedBall _ _)
      have hys : y ∈ s := ⟨mem_closedBall_self (norm_nonneg _), hy⟩
      have hps : p ∈ s :=
        ⟨mem_closedBall.mpr (le_of_eq (by rw [dist_comm, dist_eq_norm])), hp⟩
      have hG : ∀ z ∈ s, HasFDerivWithinAt (fun w => F w - M w) (fderiv ℝ F z - M) s z :=
        fun z hz => (((hF z (hBU hz.2)).differentiableAt
          (hU.mem_nhds (hBU hz.2))).hasFDerivAt.sub M.hasFDerivAt).hasFDerivWithinAt
      have hGb : ∀ z ∈ s, ‖fderiv ℝ F z - M‖ ≤ γ * ‖y - p‖ := fun z hz =>
        (hlip z hz.2 y hy).trans (mul_le_mul_of_nonneg_left
          (by rw [← dist_eq_norm]; exact hz.1) hγ)
      have hmv := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hG hGb hys hps
      have hkey : y - M.inverse (F y) - p = L.symm ((F p - M p) - (F y - M y)) := by
        rw [← hL, ContinuousLinearMap.inverse_equiv, hFp, zero_sub]
        simp only [ContinuousLinearEquiv.coe_coe, map_sub, map_neg,
          ContinuousLinearEquiv.symm_apply_apply]
        abel
      calc ‖y - M.inverse (F y) - p‖
          = ‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
              ((F p - M p) - (F y - M y))‖ := by rw [hkey]; rfl
        _ ≤ ‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
              ‖(F p - M p) - (F y - M y)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ β * (γ * ‖y - p‖ * ‖p - y‖) := mul_le_mul hLβ hmv (norm_nonneg _) hβ
        _ = β * γ * ‖y - p‖ ^ 2 := by rw [norm_sub_rev p y]; ring
    · have h := hlip y hy p hp
      have he : ‖y - p‖ ≤ 0 := by
        nlinarith [norm_nonneg (fderiv ℝ F y - fderiv ℝ F p), norm_nonneg (y - p)]
      have hyp : y = p := sub_eq_zero.mp (norm_le_zero_iff.mp he)
      subst hyp
      simp [hFp]
  have hKe : ∀ e, 0 ≤ e → e ≤ newtonRadius r (β * γ) → β * γ * e ≤ 1 / 2 := by
    intro e he heρ
    rcases le_or_gt (β * γ) 0 with hK | hK
    · nlinarith
    · have h1 : e ≤ 1 / (2 * (β * γ)) := by
        rw [newtonRadius] at heρ
        split_ifs at heρ with h0
        · exact absurd h0 hK.ne'
        · exact heρ.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
  have hdec : ∀ k, ‖x k - p‖ ≤ (1 / 2) ^ k * ‖x 0 - p‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hek : ‖x k - p‖ ≤ newtonRadius r (β * γ) := ih.trans ((mul_le_of_le_one_left
        (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans hx0)
      have hxk : x k ∈ closedBall p r := by
        rw [mem_closedBall, dist_eq_norm]
        exact hek.trans (newtonRadius_le _ _)
      rw [hx k]
      calc ‖x k - (fderiv ℝ F (x k)).inverse (F (x k)) - p‖
          ≤ β * γ * ‖x k - p‖ ^ 2 := step (x k) hxk
        _ = (β * γ * ‖x k - p‖) * ‖x k - p‖ := by ring
        _ ≤ 1 / 2 * ‖x k - p‖ :=
          mul_le_mul_of_nonneg_right (hKe _ (norm_nonneg _) hek) (norm_nonneg _)
        _ ≤ 1 / 2 * ((1 / 2) ^ k * ‖x 0 - p‖) := by gcongr
        _ = (1 / 2) ^ (k + 1) * ‖x 0 - p‖ := by ring
  have hle : ∀ k, ‖x k - p‖ ≤ newtonRadius r (β * γ) := fun k =>
    (hdec k).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans hx0)
  refine ⟨fun k => by rw [mem_closedBall, dist_eq_norm]; exact hle k, ?_, fun k => ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * ‖x 0 - p‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (by norm_num)).mul_const ‖x 0 - p‖
    exact squeeze_zero (fun k => norm_nonneg _) hdec h0
  · have hxk : x k ∈ closedBall p r := by
      rw [mem_closedBall, dist_eq_norm]
      exact (hle k).trans (newtonRadius_le _ _)
    rw [hx k]
    exact step (x k) hxk

end Math3.N2
