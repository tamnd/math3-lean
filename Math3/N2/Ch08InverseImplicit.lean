/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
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

The space `ℝ^n` is `EuclideanSpace ℝ (Fin n)`, and the derivative `Df(a)` is `fderiv ℝ f a`, a
continuous linear map. An invertible derivative is a continuous linear equivalence `≃L[ℝ]`. The
maps are defined on all of `ℝ^n`; an open set `U` of the book is a hypothesis where it is needed.

Not stated here: the implicit function theorem in two variables
(`thm:implicit-function-two-variables`) and in `ℝ^n` (`thm:implicit-function`), the level sets near
regular points (`cor:inv-level-set-graph`), the equality of the tangent space and the kernel
(`prop:tangent-space-kernel`, of which `invTangentSpace_subset_ker` is one inclusion), and the
quadratic convergence of Newton's method (`thm:newton-rn`).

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

end Math3.N2
