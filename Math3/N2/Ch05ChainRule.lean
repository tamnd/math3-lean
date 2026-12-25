/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Connected.PathConnected
import Math3.N2.Ch04TotalDerivative

/-!
# N2 Chapter 5: the chain rule

This module states and proves the results of Chapter 5 of the volume N2.

* The chain rule in `ℝ^n` (`HasFDerivAt.comp` of Mathlib), the rules for sums and products of
  gradients, and the product of Jacobian matrices.
* The gradient is orthogonal to the level sets.
* The mean value theorem for a function of several variables (`domain_mvt` of Mathlib), the mean
  value inequality, the bound on a convex set, and the constancy of a map with zero derivative on
  a path-connected open set.
* Homogeneous functions `ChainHomogeneous` and Euler's identity.
* The polar map `chainPolar`, the spherical map `chainSpherical` and the determinant of the
  matrix of the spherical map.

The space `ℝ^n` is `EuclideanSpace ℝ (Fin n)`. The maps are defined on all of `ℝ^n`; an open set
`U` of the book is a hypothesis where it is needed.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open Filter Topology Set
open scoped InnerProductSpace

variable {n m p : ℕ}

/-! ### The chain rule -/

/-- Chain rule in `ℝ^n`: let `f : U → ℝ^m` and `g : V → ℝ^p` with `f(U) ⊆ V`. If `f` is
differentiable at `a` and `g` is differentiable at `b = f(a)`, then `g ∘ f` is differentiable
at `a`, and `D(g ∘ f)(a) = Dg(b) ∘ Df(a)`.

In Lean: the derivatives are the derivatives `HasFDerivAt` of Mathlib, which are the total
derivatives of the book by `totHasDeriv_iff`. -/
@[book "thm:chain-rule-rn"]
theorem chain_rule_rn {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)} {a : EuclideanSpace ℝ (Fin n)}
    {Df : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {Dg : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hf : HasFDerivAt f Df a) (hg : HasFDerivAt g Dg (f a)) :
    HasFDerivAt (g ∘ f) (Dg.comp Df) a :=
  hg.comp a hf

/-- Sums and products: let `f, g : U → ℝ` be differentiable at `a`. Then `f + g` and `fg` are
differentiable at `a`, with `∇(f + g)(a) = ∇f(a) + ∇g(a)` and
`∇(fg)(a) = g(a) ∇f(a) + f(a) ∇g(a)`. -/
@[book "prop:chain-sum-product"]
theorem chain_sum_product {f g : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a) :
    DifferentiableAt ℝ (f + g) a ∧ DifferentiableAt ℝ (f * g) a ∧
      totGradient (f + g) a = totGradient f a + totGradient g a ∧
      totGradient (f * g) a = g a • totGradient f a + f a • totGradient g a := by
  have hs := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  have hp := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  refine ⟨hf.add hg, hf.mul hg, ?_, ?_⟩
  · ext i
    simp only [totGradient, totPartial, PiLp.toLp_apply, PiLp.add_apply]
    rw [(hf.add hg).lineDeriv_eq_fderiv, hf.lineDeriv_eq_fderiv, hg.lineDeriv_eq_fderiv, hs]
    rfl
  · ext i
    simp only [totGradient, totPartial, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [(hf.mul hg).lineDeriv_eq_fderiv, hf.lineDeriv_eq_fderiv, hg.lineDeriv_eq_fderiv, hp]
    have h : ∀ v, (f a • fderiv ℝ g a + g a • fderiv ℝ f a) v =
        f a * fderiv ℝ g a v + g a * fderiv ℝ f a v := fun v => rfl
    rw [h]
    ring

/-- Jacobian of a composition: under the hypotheses of the chain rule,
`J_{g ∘ f}(a) = J_g(f(a)) J_f(a)`. In entries,
`∂(g_i ∘ f)/∂x_j (a) = ∑_k ∂g_i/∂y_k (f(a)) ∂f_k/∂x_j (a)`. -/
@[book "thm:jacobian-product"]
theorem jacobian_product {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)} {a : EuclideanSpace ℝ (Fin n)}
    {Df : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {Dg : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hf : HasFDerivAt f Df a) (hg : HasFDerivAt g Dg (f a)) :
    totJacobian (g ∘ f) a = totJacobian g (f a) * totJacobian f a := by
  ext i j
  have h := linearMap_apply_eq_sum (Dg : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (Df (EuclideanSpace.single j 1)) i
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [totJacobian_apply (hg.comp a hf), Matrix.mul_apply, ContinuousLinearMap.comp_apply, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [totJacobian_apply hg, totJacobian_apply hf]

/-- The gradient is orthogonal to level sets: let `f : U → ℝ` be differentiable, and let
`γ : I → U` be a differentiable curve with `f(γ(t)) = c` for all `t ∈ I`. Then
`∇f(γ(t)) · γ'(t) = 0` for all `t ∈ I`.

In Lean: `I` is an interval with more than one point (a convex set of `ℝ` with an interior
point), and `γ` has the derivative `v` within `I` at the point `t ∈ I`, so `t` can be an end of
`I`. -/
@[book "prop:chain-gradient-level-set"]
theorem chain_gradient_level_set {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ} {c t : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hI : Convex ℝ I) (hI' : (interior I).Nonempty) (ht : t ∈ I) (hc : ∀ s ∈ I, f (γ s) = c)
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : HasDerivWithinAt γ v I t) :
    ⟪totGradient f (γ t), v⟫_ℝ = 0 := by
  have h1 : HasDerivWithinAt (f ∘ γ) (fderiv ℝ f (γ t) v) I t :=
    hf.hasFDerivAt.comp_hasDerivWithinAt t hγ
  have h0 : HasDerivWithinAt (f ∘ γ) 0 I t :=
    (hasDerivWithinAt_const t I c).congr (fun s hs => hc s hs) (hc t ht)
  rw [← lineDeriv_eq_inner_totGradient hf, hf.lineDeriv_eq_fderiv]
  exact (uniqueDiffOn_convex hI hI' t ht).eq_deriv _ h1 h0

/-! ### The mean value theorem -/

/-- Mean value theorem for a function of several variables: let `f : U → ℝ` be differentiable on
an open set `U ⊆ ℝ^n`, and let `a, b ∈ U` with `[a, b] ⊆ U`. Then there is a point `c ∈ [a, b]`
with `f(b) - f(a) = ∇f(c) · (b - a)`.

In Lean: `f` is differentiable at each point of the segment `[a, b]`. -/
@[book "prop:chain-mvt-scalar"]
theorem chain_mvt_scalar {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x ∈ segment ℝ a b, DifferentiableAt ℝ f x) :
    ∃ c ∈ segment ℝ a b, f b - f a = ⟪totGradient f c, b - a⟫_ℝ := by
  obtain ⟨c, hc, h⟩ := domain_mvt (f' := fun x => fderiv ℝ f x)
    (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt) (convex_segment a b)
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  refine ⟨c, hc, ?_⟩
  rw [h, ← lineDeriv_eq_inner_totGradient (hf c hc), (hf c hc).lineDeriv_eq_fderiv]

/-- Mean value inequality: let `f : U → ℝ^m` be differentiable on an open set `U ⊆ ℝ^n`, let
`[a, b] ⊆ U`, and suppose that `‖Df(x)‖ ≤ M` for all `x ∈ [a, b]`. Then
`‖f(b) - f(a)‖ ≤ M ‖b - a‖`.

In Lean: `f` is differentiable at each point of the segment `[a, b]`, and `‖Df(x)‖` is the
operator norm. -/
@[book "thm:mean-value-inequality"]
theorem mean_value_inequality {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {a b : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hf : ∀ x ∈ segment ℝ a b, DifferentiableAt ℝ f x)
    (hM : ∀ x ∈ segment ℝ a b, ‖fderiv ℝ f x‖ ≤ M) :
    ‖f b - f a‖ ≤ M * ‖b - a‖ :=
  (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le hf hM (left_mem_segment ℝ a b)
    (right_mem_segment ℝ a b)

/-- A bound on the derivative on a convex set: let `U ⊆ ℝ^n` be open and convex, and let
`f : U → ℝ^m` be differentiable with `‖Df(x)‖ ≤ M` for all `x ∈ U`. Then
`‖f(x) - f(y)‖ ≤ M ‖x - y‖` for all `x, y ∈ U`.

In Lean: the proof does not need `U` to be open. -/
@[book "cor:chain-convex-lipschitz"]
theorem chain_convex_lipschitz {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} (hU : Convex ℝ U)
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) (hM : ∀ x ∈ U, ‖fderiv ℝ f x‖ ≤ M)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ U) :
    ‖f x - f y‖ ≤ M * ‖x - y‖ :=
  hU.norm_image_sub_le_of_norm_fderiv_le hf hM hy hx

/-- Zero derivative on a path-connected open set: let `U ⊆ ℝ^n` be open and path-connected, and
let `f : U → ℝ^m` be differentiable with `Df(x) = 0` for all `x ∈ U`. Then `f` is constant on
`U`. -/
@[book "prop:zero-derivative-constant-rn"]
theorem zero_derivative_constant_rn {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU' : IsPathConnected U)
    (hf : ∀ x ∈ U, HasFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) x)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ U) : f x = f y :=
  hU.is_const_of_fderiv_eq_zero hU'.isConnected.isPreconnected
    (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hf z hz).fderiv) hx hy

/-! ### Homogeneous functions -/

/-- Homogeneous function: let `C ⊆ ℝ^n` be a cone and `k` a real number. A function `f : C → ℝ`
is homogeneous of degree `k` if `f(t x) = t^k f(x)` for all `x ∈ C` and `t > 0`.

In Lean: `f` is defined on all of `ℝ^n`, and only its values on `C` count. The power `t ^ k` is
the real power `Real.rpow`. -/
@[book "def:homogeneous-function"]
def ChainHomogeneous (C : Set (EuclideanSpace ℝ (Fin n))) (k : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ C, ∀ t : ℝ, 0 < t → f (t • x) = t ^ k * f x

/-- The derivative of `t ↦ f(t x)`. -/
theorem hasDerivAt_comp_smul {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {t : ℝ} (hf : DifferentiableAt ℝ f (t • x)) :
    HasDerivAt (fun s : ℝ => f (s • x)) ⟪totGradient f (t • x), x⟫_ℝ t := by
  have h : HasDerivAt (fun s : ℝ => f (s • x)) (fderiv ℝ f (t • x) ((1 : ℝ) • x)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
  rw [one_smul] at h
  rw [← lineDeriv_eq_inner_totGradient hf, hf.lineDeriv_eq_fderiv]
  exact h

/-- Euler's identity: let `C ⊆ ℝ^n` be an open cone and `f : C → ℝ` differentiable. Then `f` is
homogeneous of degree `k` if and only if `x · ∇f(x) = ∑ x_i ∂f/∂x_i (x) = k f(x)` for all
`x ∈ C`.

In Lean: `C` is a cone (`t x ∈ C` for `x ∈ C` and `t > 0`) and `f` is differentiable at each
point of `C`. The proof does not need `C` to be open. -/
@[book "prop:euler-homogeneous"]
theorem euler_homogeneous {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {k : ℝ} (hC : ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C) (hf : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    ChainHomogeneous C k f ↔ ∀ x ∈ C, ⟪x, totGradient f x⟫_ℝ = k * f x := by
  constructor
  · intro hom x hx
    have h1 : HasDerivAt (fun s : ℝ => f (s • x)) ⟪totGradient f x, x⟫_ℝ 1 := by
      simpa using hasDerivAt_comp_smul (t := 1) (by simpa using hf x hx)
    have h2 : HasDerivAt (fun s : ℝ => s ^ k * f x) (k * (1 : ℝ) ^ (k - 1) * f x) 1 :=
      (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).mul_const _
    have heq : (fun s : ℝ => f (s • x)) =ᶠ[𝓝 1] fun s : ℝ => s ^ k * f x :=
      Filter.eventually_of_mem (Ioi_mem_nhds one_pos) fun s hs => hom x hx s hs
    rw [real_inner_comm, h1.unique (h2.congr_of_eventuallyEq heq), Real.one_rpow, mul_one]
  · intro he x hx t ht
    set g : ℝ → ℝ := fun s => s ^ (-k) * f (s • x) with hg
    have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g 0 s := by
      intro s hs
      have hs0 : (0 : ℝ) < s := hs
      have h1 := (Real.hasDerivAt_rpow_const (p := -k) (Or.inl hs0.ne')).mul
        (hasDerivAt_comp_smul (hf _ (hC x hx s hs0)))
      convert h1 using 1
      have hk := he _ (hC x hx s hs0)
      rw [real_inner_smul_left, real_inner_comm] at hk
      have hx' : ⟪totGradient f (s • x), x⟫_ℝ = k * f (s • x) / s := by
        rw [eq_div_iff hs0.ne']
        linear_combination hk
      rw [hx', Real.rpow_sub_one hs0.ne']
      simp only [div_eq_mul_inv]
      ring
    have hconst : g t = g 1 :=
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hd s hs).deriv) ht (Set.mem_Ioi.mpr one_pos)
    simp only [hg, Real.one_rpow, one_smul, one_mul] at hconst
    rw [← hconst, ← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]

/-! ### Polar and spherical coordinates -/

/-- Polar coordinates: the polar map is `P : (0, ∞) × ℝ → ℝ^2`, `P(r, θ) = (r cos θ, r sin θ)`.
The numbers `r` and `θ` with `(x, y) = P(r, θ)` are polar coordinates of the point `(x, y)`.

In Lean: the map is defined on all of `ℝ × ℝ`, and only its values on `(0, ∞) × ℝ` count. -/
@[book "def:polar-map"]
noncomputable def chainPolar (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[q.1 * Real.cos q.2, q.1 * Real.sin q.2]

/-- Spherical coordinates: the spherical map is `S : (0, ∞) × (0, π) × ℝ → ℝ^3`,
`S(ρ, φ, θ) = (ρ sin φ cos θ, ρ sin φ sin θ, ρ cos φ)`. The numbers `(ρ, φ, θ)` are spherical
coordinates of the point `S(ρ, φ, θ)`.

In Lean: the map is defined on all of `ℝ × ℝ × ℝ`, and only its values on
`(0, ∞) × (0, π) × ℝ` count. -/
@[book "def:spherical-map"]
noncomputable def chainSpherical (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1 * Real.sin q.2.1 * Real.cos q.2.2, q.1 * Real.sin q.2.1 * Real.sin q.2.2,
    q.1 * Real.cos q.2.1]

/-- The matrix of the partial derivatives of the spherical map at `(ρ, φ, θ)`, with the columns
`∂/∂ρ`, `∂/∂φ` and `∂/∂θ`, as in the book. -/
noncomputable def chainSphericalJacobian (ρ φ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sin φ * Real.cos θ, ρ * Real.cos φ * Real.cos θ, -(ρ * Real.sin φ * Real.sin θ);
    Real.sin φ * Real.sin θ, ρ * Real.cos φ * Real.sin θ, ρ * Real.sin φ * Real.cos θ;
    Real.cos φ, -(ρ * Real.sin φ), 0]

/-- The determinant of the spherical map: `det J_S(ρ, φ, θ) = ρ^2 sin φ`.

In Lean: `J_S` is the matrix `chainSphericalJacobian` of the partial derivatives, written out
entry by entry as in the book. -/
@[book "prop:chain-spherical-determinant"]
theorem chain_spherical_determinant (ρ φ θ : ℝ) :
    (chainSphericalJacobian ρ φ θ).det = ρ ^ 2 * Real.sin φ := by
  set J := chainSphericalJacobian ρ φ θ
  have e00 : J 0 0 = Real.sin φ * Real.cos θ := rfl
  have e01 : J 0 1 = ρ * Real.cos φ * Real.cos θ := rfl
  have e02 : J 0 2 = -(ρ * Real.sin φ * Real.sin θ) := rfl
  have e10 : J 1 0 = Real.sin φ * Real.sin θ := rfl
  have e11 : J 1 1 = ρ * Real.cos φ * Real.sin θ := rfl
  have e12 : J 1 2 = ρ * Real.sin φ * Real.cos θ := rfl
  have e20 : J 2 0 = Real.cos φ := rfl
  have e21 : J 2 1 = -(ρ * Real.sin φ) := rfl
  have e22 : J 2 2 = 0 := rfl
  rw [Matrix.det_fin_three, e00, e01, e02, e10, e11, e12, e20, e21, e22]
  linear_combination ρ ^ 2 * Real.sin φ *
    ((Real.sin φ ^ 2 + Real.cos φ ^ 2) * Real.sin_sq_add_cos_sq θ + Real.sin_sq_add_cos_sq φ)

end Math3.N2
