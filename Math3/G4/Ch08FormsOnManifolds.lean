/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import Mathlib.Topology.Instances.Matrix
import Math3.G4.Ch07TensorsLieDerivative

/-!
# G4 Manifolds, Chapter 8: Differential forms

This file states the chapter on alternating tensors and differential forms. It covers:

* alternating tensors on a vector space and the subspace that they form;
* the interior product;
* the basis `ε^I` of the alternating tensors;
* differential forms on a manifold and the space `Ω^k(M)`;
* the pullback of a form by a smooth map;
* the Hamiltonian vector field of a function;
* the gradient, the curl and the divergence on `ℝ³` as the exterior derivative;
* the pullback of a top form in charts.

An alternating `k`-tensor at `p` is a continuous alternating map
`TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ`, and the bundle of these maps is Mathlib's bundle with the model
fibre `E [⋀^Fin k]→L[ℝ] ℝ`.

Not stated here: the existence and the definition of the exterior derivative, the rule `d ∘ d = 0`,
the pullback and `d`, the invariant formula for `d`, Cartan's formula, divergence free fields,
closed and exact forms, the angle form, the closed area form, Maxwell's equations, the tautological
form, symplectic forms, Darboux's canonical form and the Hamiltonian flow. The handbook gives the
reasons.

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

/-! ### A basis of the alternating tensors -/

section WedgeBasis

open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n k : ℕ}

/-- The wedge `ω¹ ∧ ⋯ ∧ ωᵏ` of `k` covectors, the map `(v₁, …, vₖ) ↦ det (ωⁱ(vⱼ))`. -/
noncomputable def wedgeCov (φ : Fin k → Dual ℝ V) : V [⋀^Fin k]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi φ)

/-- The value of `ω¹ ∧ ⋯ ∧ ωᵏ` is the determinant of the matrix `(ωⁱ(vⱼ))`. -/
theorem wedgeCov_apply (φ : Fin k → Dual ℝ V) (v : Fin k → V) :
    wedgeCov φ v = (Matrix.of fun i j => φ i (v j)).det := by
  rw [← Matrix.det_transpose]
  rfl

/-- The tensor `ε^I = ε^{i₁} ∧ ⋯ ∧ ε^{iₖ}` for the increasing tuple `I` of the elements of `s`. -/
noncomputable def epsI (e : Basis (Fin n) ℝ V) (s : {s : Finset (Fin n) // s.card = k}) :
    V [⋀^Fin k]→ₗ[ℝ] ℝ :=
  wedgeCov fun a => e.coord (s.1.orderEmbOfFin s.2 a)

/-- The value of `ε^I` on an increasing tuple `J` of basis vectors is `1` for `J = I` and `0`
for every other `J`. -/
theorem epsI_apply_basis (e : Basis (Fin n) ℝ V) (s t : {s : Finset (Fin n) // s.card = k}) :
    epsI e s (fun b => e (t.1.orderEmbOfFin t.2 b)) = if s = t then 1 else 0 := by
  rw [epsI, wedgeCov_apply]
  split_ifs with h
  · subst h
    have h1 : (Matrix.of fun i j => e.coord (s.1.orderEmbOfFin s.2 i)
        (e (s.1.orderEmbOfFin s.2 j))) = 1 := by
      ext i j
      simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Matrix.one_apply, eq_comm]
    rw [h1, Matrix.det_one]
  · have hst : ¬s.1 ⊆ t.1 := fun hsub =>
      h (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [s.2, t.2])))
    obtain ⟨x, hxs, hxt⟩ := Finset.not_subset.1 hst
    have hx : x ∈ Set.range (s.1.orderEmbOfFin s.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hxs
    obtain ⟨a, rfl⟩ := hx
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    have hne : t.1.orderEmbOfFin t.2 b ≠ s.1.orderEmbOfFin s.2 a := fun h' =>
      hxt (h' ▸ Finset.orderEmbOfFin_mem _ _ _)
    simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, hne]

private theorem exists_sort (v : Fin k → Fin n) (hv : Function.Injective v) :
    ∃ (t : {s : Finset (Fin n) // s.card = k}) (σ : Equiv.Perm (Fin k)),
      v = t.1.orderEmbOfFin t.2 ∘ σ := by
  have hc : (Finset.univ.image v).card = k := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨_, hc⟩, (Tuple.sort v)⁻¹, ?_⟩
  have hm : StrictMono (v ∘ Tuple.sort v) :=
    (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Equiv.injective _))
  have h := Finset.orderEmbOfFin_unique hc (f := v ∘ Tuple.sort v)
    (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm
  funext a
  have h2 := congrFun h ((Tuple.sort v)⁻¹ a)
  rw [Function.comp_apply, ← h2]
  simp

/-- Each alternating `k`-tensor is `∑_I α(e_{i₁}, …, e_{iₖ}) ε^I`. -/
theorem wedge_expansion (e : Basis (Fin n) ℝ V) (α : V [⋀^Fin k]→ₗ[ℝ] ℝ) :
    α = ∑ s, α (fun b => e (s.1.orderEmbOfFin s.2 b)) • epsI e s := by
  refine e.ext_alternating fun v hv => ?_
  obtain ⟨t, σ, rfl⟩ := exists_sort v hv
  change α ((fun b => e (t.1.orderEmbOfFin t.2 b)) ∘ σ) =
    (∑ s, α (fun b => e (s.1.orderEmbOfFin s.2 b)) • epsI e s)
      ((fun b => e (t.1.orderEmbOfFin t.2 b)) ∘ σ)
  rw [α.map_perm, AlternatingMap.map_perm]
  congr 1
  simp [epsI_apply_basis]

/-- The coordinates `α ↦ (α(e_{i₁}, …, e_{iₖ}))_I` of the alternating `k`-tensors. -/
noncomputable def wedgeEquiv (e : Basis (Fin n) ℝ V) (k : ℕ) :
    (V [⋀^Fin k]→ₗ[ℝ] ℝ) ≃ₗ[ℝ] ({s : Finset (Fin n) // s.card = k} → ℝ) where
  toFun α s := α (fun b => e (s.1.orderEmbOfFin s.2 b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ∑ s, c s • epsI e s
  left_inv α := (wedge_expansion e α).symm
  right_inv c := by
    funext t
    simp [epsI_apply_basis]

/-- **A basis of the alternating tensors.** The tensors $\varepsilon^I$, for the increasing
$k$-tuples $I$ of $\{1, \dots, n\}$, form a basis of $\Lambda^k(V^*)$. Each
$\alpha \in \Lambda^k(V^*)$ is
$\alpha = \sum_{I} \alpha(e_{i_1}, \dots, e_{i_k}) \, \varepsilon^I$, so
$\dim \Lambda^k(V^*) = \binom{n}{k}$. For $k = n$ there is one basis element, and
$\varepsilon^1 \wedge \dots \wedge \varepsilon^n (v_1, \dots, v_n)$ is the determinant of the
matrix of the coordinates of $v_1, \dots, v_n$.

In Lean: `Λ^k(V^*)` is Mathlib's space `V [⋀^Fin k]→ₗ[ℝ] ℝ` of the alternating `k`-linear maps.
An increasing `k`-tuple is a subset `s` of `Fin n` with `k` elements, listed in order by
`Finset.orderEmbOfFin`. The tensor `ε^I` is `epsI e s`, the wedge `wedgeCov` of the dual
covectors `e.coord i` with the determinant formula `det (ωⁱ(vⱼ))`. The last part says that
`ε^1 ∧ ⋯ ∧ ε^n` is Mathlib's determinant `e.det` in the basis `e`. -/
@[book "prop:dfm-wedge-basis"]
theorem wedge_basis (e : Basis (Fin n) ℝ V) (k : ℕ) :
    ∃ b : Basis {s : Finset (Fin n) // s.card = k} ℝ (V [⋀^Fin k]→ₗ[ℝ] ℝ),
      (∀ s, b s = epsI e s) ∧
      (∀ α : V [⋀^Fin k]→ₗ[ℝ] ℝ, α = ∑ s, α (fun j => e (s.1.orderEmbOfFin s.2 j)) • epsI e s) ∧
      finrank ℝ (V [⋀^Fin k]→ₗ[ℝ] ℝ) = n.choose k ∧
      ∀ v : Fin n → V, epsI e ⟨Finset.univ, Finset.card_fin n⟩ v = e.det v := by
  classical
  let b := Basis.ofEquivFun (wedgeEquiv e k)
  have hb : ∀ s, b s = epsI e s := by
    intro s
    rw [Basis.coe_ofEquivFun]
    simp [wedgeEquiv, Pi.single_apply]
  refine ⟨b, hb, wedge_expansion e, ?_, fun v => ?_⟩
  · rw [finrank_eq_card_basis b, Fintype.card_finset_len, Fintype.card_fin]
  · have hid : ⇑((Finset.univ : Finset (Fin n)).orderEmbOfFin (Finset.card_fin n)) = id :=
      (Finset.orderEmbOfFin_unique (Finset.card_fin n) (f := id) (fun x => Finset.mem_univ _)
        strictMono_id).symm
    rw [epsI, wedgeCov_apply, Basis.det_apply]
    congr 1
    ext i j
    simp [Basis.toMatrix_apply, hid, Basis.coord_apply]

end WedgeBasis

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

/-! ### Gradient, curl and divergence -/

section Vector

open Module Filter
open scoped Topology

private theorem det3_apply (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det u =
      u 0 0 * u 1 1 * u 2 2 - u 0 0 * u 1 2 * u 2 1 - u 0 1 * u 1 0 * u 2 2 +
        u 0 1 * u 1 2 * u 2 0 + u 0 2 * u 1 0 * u 2 1 - u 0 2 * u 1 1 * u 2 0 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  ring

/-- The volume form `dx ∧ dy ∧ dz` of `ℝ³`, the determinant in the standard basis. -/
noncomputable def volForm3 : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ :=
  { (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det with
    cont := by
      change Continuous fun u => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det u
      simp only [det3_apply]
      fun_prop }

/-- The volume form of `ℝ³` as the explicit formula for the determinant. -/
theorem volForm3_apply (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    volForm3 u = u 0 0 * u 1 1 * u 2 2 - u 0 0 * u 1 2 * u 2 1 - u 0 1 * u 1 0 * u 2 2 +
      u 0 1 * u 1 2 * u 2 0 + u 0 2 * u 1 0 * u 2 1 - u 0 2 * u 1 1 * u 2 0 :=
  det3_apply u

/-- The coordinate covector `dx_i` of `ℝ³` as a `1`-form. -/
noncomputable def dx3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (EuclideanSpace.proj i)

/-- The work form `ω_F = F₁ dx + F₂ dy + F₃ dz` of a vector field `F` on `ℝ³`. -/
noncomputable def workForm3 (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ :=
  ∑ i, F x i • dx3 i

/-- The flux form `Φ_F = F₁ dy ∧ dz + F₂ dz ∧ dx + F₃ dx ∧ dy` of a vector field `F` on `ℝ³`,
the form `(v, w) ↦ det (F, v, w)`. -/
noncomputable def fluxForm3 (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ :=
  volForm3.curryLeft (F x)

/-- The partial derivative `∂F_i/∂x_j` at `x`. -/
noncomputable def pd3 (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  fderiv ℝ F x (EuclideanSpace.single j 1) i

/-- The curl of a vector field on `ℝ³`. -/
noncomputable def curl3 (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[pd3 F x 2 1 - pd3 F x 1 2, pd3 F x 0 2 - pd3 F x 2 0, pd3 F x 1 0 - pd3 F x 0 1]

/-- The divergence of a vector field on `ℝ³`. -/
noncomputable def div3 (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  pd3 F x 0 0 + pd3 F x 1 1 + pd3 F x 2 2

/-- The gradient of a function on `ℝ³`, the vector of its partial derivatives. -/
noncomputable def grad3 (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[fderiv ℝ f x (EuclideanSpace.single 0 1), fderiv ℝ f x (EuclideanSpace.single 1 1),
    fderiv ℝ f x (EuclideanSpace.single 2 1)]

private theorem eq_sum_single3 (u : EuclideanSpace ℝ (Fin 3)) :
    u = ∑ i, u i • EuclideanSpace.single i 1 := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u]
  simp

private theorem fderiv_apply3 (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ F x v i = ∑ j, v j * pd3 F x i j := by
  conv_lhs => rw [eq_sum_single3 v]
  simp [pd3]

/-- **Gradient, curl and divergence as `d`.** For a function $f$ and a vector field $F$ on an
open set of $\mathbb{R}^3$, $df = \omega_{\nabla f}$, $d\omega_F = \Phi_{\operatorname{curl} F}$,
$d\Phi_F = (\operatorname{div} F) \operatorname{vol}$. So $d \circ d = 0$ says that
$\operatorname{curl} \nabla f = 0$ and $\operatorname{div} \operatorname{curl} F = 0$.

In Lean: the three rules at a point `x`, with Mathlib's exterior derivative `extDeriv` of forms on
`ℝ³`. The function `f` is the `0`-form `constOfIsEmpty (f y)`, `ω_F` is `workForm3 F`, `Φ_F` is
`fluxForm3 F` and `vol` is `volForm3`. The rules for `F` need `F` to be differentiable at `x`. The
second claim is `curl_grad_div_curl`. -/
@[book "prop:dfm-grad-curl-div"]
theorem grad_curl_div (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (f y)) x =
      workForm3 (grad3 f) x ∧
    (DifferentiableAt ℝ F x → extDeriv (workForm3 F) x = fluxForm3 (curl3 F) x) ∧
    (DifferentiableAt ℝ F x → extDeriv (fluxForm3 F) x = div3 F x • volForm3) := by
  refine ⟨?_, fun hF => ?_, fun hF => ?_⟩
  · rw [extDeriv_constOfIsEmpty]
    ext v
    simp only [Fin.isValue, ContinuousAlternatingMap.ofSubsingleton_apply_apply, workForm3, dx3,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.coe_smul, Pi.smul_apply,
      PiLp.proj_apply, smul_eq_mul]
    conv_lhs => rw [eq_sum_single3 (v 0)]
    simp [Fin.sum_univ_three, grad3, mul_comm]
  · have hD : HasFDerivAt (workForm3 F)
        (∑ i, (EuclideanSpace.proj i ∘L fderiv ℝ F x).smulRight (dx3 i)) x := by
      unfold workForm3
      exact HasFDerivAt.fun_sum fun i _ =>
        (((EuclideanSpace.proj i).hasFDerivAt.comp x hF.hasFDerivAt).smul_const (dx3 i))
    ext v
    rw [extDeriv, hD.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    have e1 : Fin.tail v 0 = v 1 := rfl
    have e2 : Fin.removeNth 1 v 0 = v 0 := rfl
    simp only [Nat.reduceAdd, Int.reduceNeg, dx3, Fin.isValue, Fin.sum_univ_three, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      fderiv_apply3, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.coe_smul,
      Pi.smul_apply, ContinuousAlternatingMap.ofSubsingleton_apply_apply, smul_eq_mul, smul_add,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Fin.sum_univ_two,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Fin.removeNth_zero, e1, one_mul, Nat.mod_succ,
      pow_one, e2, neg_mul,
      fluxForm3, curl3, ContinuousAlternatingMap.curryLeft_apply_apply, volForm3_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · have hD : HasFDerivAt (fluxForm3 F) (volForm3.curryLeft ∘L fderiv ℝ F x) x :=
      volForm3.curryLeft.hasFDerivAt.comp x hF.hasFDerivAt
    ext v
    rw [extDeriv, hD.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    have e1 : Fin.tail v 0 = v 1 := rfl
    have e2 : Fin.tail v 1 = v 2 := rfl
    have e3 : Fin.removeNth 1 v 0 = v 0 := rfl
    have e4 : Fin.removeNth 1 v 1 = v 2 := rfl
    have e5 : Fin.removeNth 2 v 0 = v 0 := rfl
    have e6 : Fin.removeNth 2 v 1 = v 1 := rfl
    simp only [Nat.reduceAdd, Int.reduceNeg, ContinuousLinearMap.comp_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, volForm3_apply, Fin.isValue,
      Matrix.cons_val_zero, fderiv_apply3, Fin.sum_univ_three, Matrix.cons_val_one, Matrix.cons_val,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      pow_zero, Fin.removeNth_zero, e1, e2, one_mul, Nat.one_mod, pow_one, e3, e4, neg_mul, neg_sub,
      Nat.mod_succ, even_two, Even.neg_pow, one_pow, e5, e6, div3,
      ContinuousAlternatingMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

private theorem differentiableAt3 {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (h : ∀ i, DifferentiableAt ℝ (fun y => G y i) x) :
    DifferentiableAt ℝ G x := by
  have hG : G = fun y => ∑ i, G y i • EuclideanSpace.single i 1 :=
    funext fun y => eq_sum_single3 (G y)
  rw [hG]
  exact DifferentiableAt.fun_sum fun i _ => (h i).smul_const _

private theorem differentiableAt_pd3 {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ (fderiv ℝ F) x) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => pd3 F y i j) x := by
  have h := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp x
    (hF.clm_apply (differentiableAt_const (EuclideanSpace.single j (1 : ℝ))))
  exact h

/-- **Gradient, curl and divergence as `d`.** So $d \circ d = 0$ says that
$\operatorname{curl} \nabla f = 0$ and $\operatorname{div} \operatorname{curl} F = 0$.

In Lean: the two rules at a point `x` where `f` and `F` are `C²`, from `grad_curl_div` and
Mathlib's `extDeriv_extDeriv_apply`. -/
@[book "prop:dfm-grad-curl-div"]
theorem curl_grad_div_curl (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    (ContDiffAt ℝ 2 f x → curl3 (grad3 f) x = 0) ∧
    (ContDiffAt ℝ 2 F x → div3 (curl3 F) x = 0) := by
  have hr : minSmoothness ℝ 2 ≤ 2 := by simp
  refine ⟨fun hf => ?_, fun hF => ?_⟩
  · have hω : ContDiffAt ℝ 2 (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (EuclideanSpace ℝ (Fin 3)) (Fin 0) (f y)) x :=
      (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
        (Fin 0)).contDiff.contDiffAt.comp x hf
    have hdd := extDeriv_extDeriv_apply hω hr
    have h1 : extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (EuclideanSpace ℝ (Fin 3)) (Fin 0) (f y)) = workForm3 (grad3 f) :=
      funext fun y => (grad_curl_div f F y).1
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hg : DifferentiableAt ℝ (grad3 f) x := by
      refine differentiableAt3 fun i => ?_
      fin_cases i <;> simpa [grad3] using hd.clm_apply (differentiableAt_const _)
    rw [h1, ((grad_curl_div f (grad3 f) x).2.1 hg)] at hdd
    ext i
    fin_cases i
    · simpa [fluxForm3, volForm3_apply] using
        congrArg (fun φ => φ ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) hdd
    · simpa [fluxForm3, volForm3_apply] using
        congrArg (fun φ => φ ![EuclideanSpace.single 2 1, EuclideanSpace.single 0 1]) hdd
    · simpa [fluxForm3, volForm3_apply] using
        congrArg (fun φ => φ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]) hdd
  · have hω : ContDiffAt ℝ 2 (workForm3 F) x := by
      unfold workForm3
      exact ContDiffAt.sum fun i _ =>
        ((EuclideanSpace.proj i).contDiff.contDiffAt.comp x hF).smul contDiffAt_const
    have hdd := extDeriv_extDeriv_apply hω hr
    have hev : extDeriv (workForm3 F) =ᶠ[𝓝 x] fluxForm3 (curl3 F) :=
      (hF.eventually (by simp)).mono fun y hy =>
        (grad_curl_div f F y).2.1 (hy.differentiableAt (by norm_num))
    have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hc : DifferentiableAt ℝ (curl3 F) x := by
      refine differentiableAt3 fun i => ?_
      fin_cases i
      · exact (differentiableAt_pd3 hd 2 1).sub (differentiableAt_pd3 hd 1 2)
      · exact (differentiableAt_pd3 hd 0 2).sub (differentiableAt_pd3 hd 2 0)
      · exact (differentiableAt_pd3 hd 1 0).sub (differentiableAt_pd3 hd 0 1)
    rw [hev.extDeriv_eq, (grad_curl_div f (curl3 F) x).2.2 hc] at hdd
    simpa [volForm3_apply] using congrArg
      (fun φ => φ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        EuclideanSpace.single 2 1]) hdd

end Vector

/-! ### The pullback of a top form -/

section TopForm

/-- The volume form `dx¹ ∧ ⋯ ∧ dxⁿ` of `ℝ^n`, the determinant in the standard basis. -/
noncomputable def volFormE (n : ℕ) : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ :=
  { (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det with
    cont := by
      change Continuous fun u => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det u
      simp only [Module.Basis.det_apply]
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr]
      fun_prop }

/-- The volume form of `ℝ^n` is the determinant in the standard basis. -/
theorem volFormE_apply {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    volFormE n u = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det u :=
  rfl

variable {n : ℕ}

/-- The top form `dx¹ ∧ ⋯ ∧ dxⁿ` of the chart at `x`, at the point `q` of its domain. -/
noncomputable def chartVolForm (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
    [IsManifold I 1 M] (x q : M) :
    TangentSpace I q [⋀^Fin n]→L[ℝ] ℝ :=
  (volFormE n).compContinuousLinearMap
    ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x).continuousLinearMapAt ℝ q)

/-- **Pullback of a top form.** Let $F \colon M \to N$ be a smooth map of $n$-manifolds, with
charts $(x^j)$ on $M$ and $(y^i)$ on $N$. Then
$F^*(g \, dy^1 \wedge \dots \wedge dy^n)
= (g \circ F) \det(\partial F^i / \partial x^j) \, dx^1 \wedge \dots \wedge dx^n$.

In Lean: the charts are the charts of the atlas at `x` and at `y`, and `chartVolForm I x` is the
form `dx^1 ∧ ⋯ ∧ dx^n`, the determinant of the coordinates read in the trivialization of the
tangent bundle at `x`. The Jacobian matrix is the derivative of `F` in the charts, at the point
`p` of the chart domain. The claim holds at each point where `F` is differentiable. -/
@[book "prop:dfm-top-pullback"]
theorem top_pullback {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'} [I.Boundaryless] [I'.Boundaryless]
    [IsManifold I ∞ M] [IsManifold I' ∞ M'] {F : M → M'} {x p : M} {y : M'}
    (hx : p ∈ (chartAt H x).source) (hy : F p ∈ (chartAt H' y).source)
    (hF : MDifferentiableAt I I' F p) (g : M' → ℝ) :
    pullbackForm F (fun q => g q • chartVolForm I' y q) p =
      (g (F p) * LinearMap.det (fderiv ℝ (extChartAt I' y ∘ F ∘ (extChartAt I x).symm)
        (extChartAt I x p) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) •
        chartVolForm I x p := by
  set J := fderiv ℝ (extChartAt I' y ∘ F ∘ (extChartAt I x).symm) (extChartAt I x p)
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x
  let e' := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I') y
  have hb : p ∈ e.baseSet := by simpa [e] using hx
  have hpt : (extChartAt I x).symm (extChartAt I x p) = p :=
    (extChartAt I x).left_inv (by simpa using hx)
  have hsymm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (extChartAt I x).symm
      (extChartAt I x p) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I)
      ((extChartAt I x).map_source (by simpa using hx))
    rw [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
    exact h
  have hF' : MDifferentiableAt I I' F ((extChartAt I x).symm (extChartAt I x p)) := by
    rw [hpt]; exact hF
  have hy' : MDifferentiableAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt I' y)
      (F ((extChartAt I x).symm (extChartAt I x p))) := by
    rw [hpt]; exact mdifferentiableAt_extChartAt hy
  have hS : (e.symmL ℝ p : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I p) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (extChartAt I x).symm (extChartAt I x p) := by
    rw [TangentBundle.symmL_trivializationAt hx, I.range_eq_univ, mfderivWithin_univ]
  have hL : (e'.continuousLinearMapAt ℝ (F p) :
      TangentSpace I' (F p) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt I' y) (F p) :=
    TangentBundle.continuousLinearMapAt_trivializationAt hy
  have hq : ∀ q, (extChartAt I x).symm (extChartAt I x p) = q → ∀ w,
      mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt I' y) (F q)
        (mfderiv I I' F q
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (extChartAt I x).symm (extChartAt I x p) w)) =
      mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt I' y)
        (F ((extChartAt I x).symm (extChartAt I x p)))
        (mfderiv I I' F ((extChartAt I x).symm (extChartAt I x p))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (extChartAt I x).symm (extChartAt I x p)
            w)) := by
    rintro q rfl w; rfl
  have hJ : ∀ w, J w = e'.continuousLinearMapAt ℝ (F p) (mfderiv I I' F p (e.symmL ℝ p w)) := by
    intro w
    have hc := mfderiv_comp (extChartAt I x p) hy' (hF'.comp (extChartAt I x p) hsymm)
    have hc2 := mfderiv_comp (extChartAt I x p) hF' hsymm
    refine (DFunLike.congr_fun mfderiv_eq_fderiv w).symm.trans ?_
    refine (DFunLike.congr_fun hc w).trans ?_
    refine (congrArg _ (DFunLike.congr_fun hc2 w)).trans ?_
    refine (hq p hpt w).symm.trans ?_
    rw [hL, hS]
    rfl
  have hkey : ∀ v : TangentSpace I p, e'.continuousLinearMapAt ℝ (F p) (mfderiv I I' F p v) =
      J (e.continuousLinearMapAt ℝ p v) := by
    intro v
    rw [hJ, e.symmL_continuousLinearMapAt (R := ℝ) hb v]
  ext v
  simp only [pullbackForm, chartVolForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, volFormE_apply]
  have hfun : (e'.continuousLinearMapAt ℝ (F p) ∘ (mfderiv I I' F p) ∘ v) =
      ⇑(J : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘
        (e.continuousLinearMapAt ℝ p ∘ v) :=
    funext fun i => hkey (v i)
  rw [hfun, Module.Basis.det_comp]
  ring

end TopForm

end Math3.G4
