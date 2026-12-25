/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic.FunProp
import Math3.Core

/-!
# G12 Lie Groups, Chapter 1: Lie groups and their Lie algebras

This file states the chapter on Lie groups and their Lie algebras. It covers:

* the compact symplectic group `Sp(n)` of the quaternionic matrices with `A* A = I`;
* the identity component of a topological group, as Mathlib's subgroup;
* the identity component is open, closed and normal, its cosets are the components, each open
  subgroup is closed, and a discrete normal subgroup of a connected group lies in the center;
* complex Lie groups;
* real forms of a complex Lie algebra;
* the group structure of a semidirect product.

Not stated here: the angle of the four turns, quaternionic matrices as complex matrices, the table
of the classical groups, the connected classical groups, the constant rank of homomorphisms,
bijective homomorphisms, the smooth structure of a semidirect product and its Lie algebra, the
adjoint representation, the derivative of `Ad`, the center and the Lie algebra, the two real forms
of `sl(2, ℂ)`, compact complex groups, and the Lie algebra as a null space. The handbook gives the
reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G12

open scoped Quaternion Manifold ContDiff

/-! ### The compact symplectic group -/

/-- **Compact symplectic group.** The compact symplectic group is
$Sp(n) = \{ A \in M(n, \mathbb{H}) : A^*A = I \}$, the group of the matrices that preserve the
form $v^*w$ on $\mathbb{H}^n$.

In Lean: Mathlib's `unitary` of the ring of quaternionic `n × n` matrices, where the star is the
conjugate transpose. An element of `unitary` has `star A * A = 1` and `A * star A = 1`; for a
square matrix over `ℍ` the first equation gives the second. -/
@[book "def:gliea-sp"]
abbrev compactSymplecticGroup (n : ℕ) : Submonoid (Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
  unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])

/-! ### Components -/

/-- **Identity component.** The identity component $G_0$ of a Lie group $G$ is the connected
component of $G$ that contains $e$.

In Lean: Mathlib's `Subgroup.connectedComponentOfOne`, for each topological group. -/
@[book "def:gliea-identity-component"]
abbrev identityComponent (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    Subgroup G :=
  Subgroup.connectedComponentOfOne G

/-- **Components and normal subgroups.** Let $G$ be a Lie group.
1. $G_0$ is open and closed in $G$, and it is a normal subgroup. The components of $G$ are the
   cosets $gG_0$.
2. Each open subgroup of $G$ is closed, and it contains $G_0$. So a connected Lie group has no
   open subgroup except itself.
3. Let $G$ be connected and let $N$ be a normal subgroup of $G$ that is discrete. Then $N$ lies
   in the center $Z(G)$.

In Lean: for a topological group that is locally connected, as each Lie group is. The coset
`g G₀` is the image of `G₀` under `x ↦ g * x`, and a discrete subgroup is a subgroup with the
discrete topology. -/
@[book "prop:gliea-components"]
theorem gliea_components {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [LocallyConnectedSpace G] :
    (IsOpen (identityComponent G : Set G) ∧ IsClosed (identityComponent G : Set G) ∧
      (identityComponent G).Normal ∧
      ∀ g : G, connectedComponent g = (g * ·) '' (identityComponent G : Set G)) ∧
    (∀ H : Subgroup G, IsOpen (H : Set G) → IsClosed (H : Set G) ∧ identityComponent G ≤ H) ∧
    (ConnectedSpace G → ∀ H : Subgroup G, IsOpen (H : Set G) → H = ⊤) ∧
    (ConnectedSpace G → ∀ N : Subgroup G, N.Normal → DiscreteTopology N →
      N ≤ Subgroup.center G) := by
  have hc : (identityComponent G : Set G) = connectedComponent (1 : G) := rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hc]
    exact isOpen_connectedComponent
  · rw [hc]
    exact isClosed_connectedComponent
  · refine ⟨fun n hn g => ?_⟩
    have hcont : Continuous fun x : G => g * x * g⁻¹ := by fun_prop
    have h1 := hcont.image_connectedComponent_subset (1 : G)
    simp only [mul_one, mul_inv_cancel] at h1
    exact h1 ⟨n, hn, rfl⟩
  · intro g
    rw [hc]
    apply Set.Subset.antisymm
    · intro x hx
      have hm : Continuous fun y : G => g⁻¹ * y := by fun_prop
      have h2 := hm.image_connectedComponent_subset g
      simp only [inv_mul_cancel] at h2
      exact ⟨g⁻¹ * x, h2 ⟨x, hx, rfl⟩, mul_inv_cancel_left g x⟩
    · have hm : Continuous fun y : G => g * y := by fun_prop
      have h3 := hm.image_connectedComponent_subset (1 : G)
      simp only [mul_one] at h3
      exact h3
  · intro H hH
    have hcl := H.isClosed_of_isOpen hH
    exact ⟨hcl, fun x hx => IsClopen.connectedComponent_subset ⟨hcl, hH⟩ H.one_mem hx⟩
  · intro _ H hH
    have h0 : identityComponent G ≤ H := fun x hx =>
      IsClopen.connectedComponent_subset ⟨H.isClosed_of_isOpen hH, hH⟩ H.one_mem hx
    refine top_le_iff.1 (le_trans (fun x _ => ?_) h0)
    change x ∈ connectedComponent (1 : G)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ x
  · intro _ N hN _ n hn
    rw [Subgroup.mem_center_iff]
    intro g
    let f : G → N := fun x => ⟨x * n * x⁻¹, hN.conj_mem n hn x⟩
    have hf : Continuous f := by
      apply Continuous.subtype_mk
      fun_prop
    have h := congrArg Subtype.val (hf.isConst_of_preconnectedSpace g 1)
    simp only [f, one_mul, inv_one, mul_one] at h
    exact (mul_inv_eq_iff_eq_mul.mp h)

/-! ### Complex Lie groups and real forms -/

/-- **Complex Lie group.** A complex Lie group is a Lie group $G$ with charts to open sets of
$\mathbb{C}^n$ that cover $G$, such that the changes of charts, the multiplication and the
inversion are holomorphic.

In Lean: `G` has an atlas of charts to `ℂⁿ`, the changes of charts are analytic over `ℂ`
(Mathlib's `IsManifold` of order `ω`), and the product and the inverse are analytic over `ℂ`
(Mathlib's `LieGroup` of order `ω`). -/
@[book "def:gliea-complex-lie-group"]
def IsComplexLieGroup (n : ℕ) (G : Type*) [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) G] [Group G] : Prop :=
  IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω G ∧ LieGroup 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω G

/-- **Real form.** Let $\mathfrak{h}$ be a complex Lie algebra. A real form of $\mathfrak{h}$ is
a real Lie subalgebra $\mathfrak{g}$ with $\mathfrak{h} = \mathfrak{g} \oplus i\mathfrak{g}$ as a
real vector space.

In Lean: `g` is a real subspace of `h` that is closed under the bracket, and each `z` in `h` is
`x + i y` with `x` and `y` in `g` in exactly one way. -/
@[book "def:gliea-real-form"]
def IsRealForm {L : Type*} [LieRing L] [LieAlgebra ℂ L] (g : Submodule ℝ L) : Prop :=
  (∀ x ∈ g, ∀ y ∈ g, ⁅x, y⁆ ∈ g) ∧
    ∀ z : L, ∃! p : L × L, p.1 ∈ g ∧ p.2 ∈ g ∧ z = p.1 + Complex.I • p.2

/-! ### Semidirect products -/

/-- **Semidirect product of Lie groups.** Let $N$ and $H$ be Lie groups. For each $h \in H$ let
$\alpha_h$ be an automorphism of $N$, with $\alpha_{hh'} = \alpha_h \circ \alpha_{h'}$, such that
$(h, n) \mapsto \alpha_h(n)$ is smooth. The semidirect product of Lie groups $N \rtimes H$ is the
manifold $N \times H$ with the product $(n, h)(n', h') = (n \, \alpha_h(n'), hh')$.

In Lean: Mathlib's semidirect product `N ⋊[α] H` of groups for a homomorphism
`α : H →* MulAut N`, with the same product (`SemidirectProduct.mul_left` and
`SemidirectProduct.mul_right`).

Partial: only the group is stated; the smoothness of the action and the manifold structure on
`N × H` are not. -/
abbrev semidirectProduct (N H : Type*) [Group N] [Group H] (α : H →* MulAut N) : Type _ :=
  N ⋊[α] H

end Math3.G12
