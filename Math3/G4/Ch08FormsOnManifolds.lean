/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import Math3.G4.Ch07TensorsLieDerivative

/-!
# G4 Manifolds, Chapter 8: Differential forms

This file states the chapter on alternating tensors and differential forms. It covers:

* alternating tensors on a vector space and the subspace that they form;
* the interior product;
* differential forms on a manifold and the space `Ω^k(M)`;
* the pullback of a form by a smooth map;
* the Hamiltonian vector field of a function.

An alternating `k`-tensor at `p` is a continuous alternating map
`TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ`, and the bundle of these maps is Mathlib's bundle with the model
fibre `E [⋀^Fin k]→L[ℝ] ℝ`.

Not stated here: the basis of wedge products, the pullback of a top form, the existence and the
definition of the exterior derivative, the rule `d ∘ d = 0`, the pullback and `d`, the gradient,
the curl and the divergence as `d`, the invariant formula for `d`, Cartan's formula, divergence free
fields, closed and exact forms, the angle form, the closed area form, Maxwell's equations, the
tautological form, symplectic forms, Darboux's canonical form and the Hamiltonian flow. The handbook
gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G4.Ch08FormsOnManifolds`.
-/

namespace Math3.G4

open Set Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-! ### Alternating tensors -/

/-- **Alternating tensor.** A covariant $k$-tensor $\alpha$ on $V$ is an alternating tensor when
it changes sign each time two of its arguments are swapped:
$\alpha(\dots, v_i, \dots, v_j, \dots) = -\alpha(\dots, v_j, \dots, v_i, \dots)$.

In Lean: a `k`-linear map on `V`, with the swap of the arguments `i` and `j` as the composition
with `Equiv.swap i j`. -/
@[book "def:dfm-alternating-tensor"]
def IsAlternatingTensor {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (α : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) : Prop :=
  ∀ (v : Fin k → V) (i j : Fin k), i ≠ j → α (v ∘ Equiv.swap i j) = -α v

/-- **Alternating tensor.** The alternating $k$-tensors form a subspace $\Lambda^k(V^*)$ of
$T^k(V^*)$.

In Lean: the submodule of the `k`-linear maps that satisfy `IsAlternatingTensor`. -/
@[book "def:dfm-alternating-tensor"]
def alternatingTensors (V : Type*) [AddCommGroup V] [Module ℝ V] (k : ℕ) :
    Submodule ℝ (MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) where
  carrier := {α | IsAlternatingTensor α}
  add_mem' {α β} (hα : IsAlternatingTensor α) (hβ : IsAlternatingTensor β) v i j hij := by
    change α (v ∘ Equiv.swap i j) + β (v ∘ Equiv.swap i j) = -(α v + β v)
    rw [hα v i j hij, hβ v i j hij, neg_add]
  zero_mem' _ _ _ _ := neg_zero.symm
  smul_mem' c {α} (hα : IsAlternatingTensor α) v i j hij := by
    change c • α (v ∘ Equiv.swap i j) = -(c • α v)
    rw [hα v i j hij, smul_neg]

/-- **Interior product.** For $v \in V$ and $\alpha \in \Lambda^k(V^*)$ with $k \ge 1$, the
interior product of $v$ and $\alpha$ is the alternating $(k - 1)$-tensor
$(i_v \alpha)(v_1, \dots, v_{k-1}) = \alpha(v, v_1, \dots, v_{k-1})$. For $k = 0$ we set
$i_v \alpha = 0$.

In Lean: for `k + 1` it is Mathlib's `ContinuousAlternatingMap.curryLeft`; the formula is
`interiorProduct_succ_apply`. -/
@[book "def:dfm-interior-product"]
noncomputable def interiorProduct {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) :
    (k : ℕ) → (V [⋀^Fin k]→L[ℝ] ℝ) → (V [⋀^Fin (k - 1)]→L[ℝ] ℝ)
  | 0, _ => 0
  | _ + 1, α => α.curryLeft v

/-- The formula `(i_v α)(v₁, …, v_k) = α(v, v₁, …, v_k)`. -/
theorem interiorProduct_succ_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V)
    {k : ℕ} (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (w : Fin k → V) :
    interiorProduct v (k + 1) α w = α (Matrix.vecCons v w) :=
  rfl

/-! ### Differential forms -/

/-- **Differential form.** A differential form on a manifold $M$, of degree $k$, is a smooth
section $\omega$ of $\Lambda^kT^*M$: an alternating $k$-tensor $\omega_p$ on $T_pM$ at each point
$p$, smooth in $p$.

In Lean: `θ p` is a continuous alternating `k`-linear map on `TangentSpace I p`, and the map
`p ↦ (p, θ p)` into Mathlib's bundle of these maps is smooth. -/
@[book "def:dfm-k-form"]
def IsDifferentialForm (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] {k : ℕ}
    (θ : Π p : M, TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
    (fun p ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) p (θ p))

/-- **Differential form.** We write $\Omega^k(M)$ for the vector space of the $k$-forms on $M$.

In Lean: Mathlib's type of the smooth sections of the bundle of alternating `k`-linear maps, with
its structure of a vector space over `ℝ`. -/
@[book "def:dfm-k-form"]
abbrev DifferentialForms (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (k : ℕ) : Type _ :=
  Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun p : M ↦ TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ⟯

/-- **Pullback of a form.** Let $F \colon M \to N$ be a smooth map and $\omega \in \Omega^k(N)$.
The pullback of $\omega$ by $F$ is the $k$-form $F^*\omega$ on $M$ with
$(F^*\omega)_p(v_1, \dots, v_k) = \omega_{F(p)}(dF_p(v_1), \dots, dF_p(v_k))$.

In Lean: the composition of `θ (F p)` with the differential `mfderiv I I' F p`, by Mathlib's
`ContinuousAlternatingMap.compContinuousLinearMap`.

Partial: The smoothness of `F^*θ`, so that it is again a `k`-form, is not proved here. -/
@[book "def:dfm-pullback"]
noncomputable def pullbackForm {k : ℕ} (F : M → M')
    (θ : Π q : M', TangentSpace I' q [⋀^Fin k]→L[ℝ] ℝ) :
    Π p : M, TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ :=
  fun p ↦ (θ (F p)).compContinuousLinearMap (mfderiv I I' F p)

/-- **Hamiltonian vector field.** Let $(M, \omega)$ be a symplectic manifold and $H$ a smooth
function on $M$. The Hamiltonian vector field of $H$ is the vector field $X_H$ with
$i_{X_H} \omega = dH$.

In Lean: the equation at each point `p` and on each tangent vector `v`, so
`θ_p(X_H(p), v) = dH_p(v)`. -/
@[book "def:dfm-hamiltonian-field"]
def IsHamiltonianField (θ : Π p : M, TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (H : M → ℝ)
    (X : Π p : M, TangentSpace I p) : Prop :=
  ∀ (p : M) (v : TangentSpace I p), θ p ![X p, v] = mfderiv I 𝓘(ℝ, ℝ) H p v

end Math3.G4
