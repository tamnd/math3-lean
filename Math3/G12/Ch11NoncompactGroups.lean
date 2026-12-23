/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Math3.Core

/-!
# G12 Lie Groups, Chapter 11: Noncompact semisimple groups

Cartan involutions, restricted roots and the real rank of a real Lie algebra.

Not stated here: the two parts of a Cartan involution, algebras of matrices, the existence and
the conjugacy of Cartan involutions, the conjugacy of compact real forms, the Cartan
decomposition of a group, compact subgroups, the decomposition into restricted root spaces,
maximal abelian subspaces and their conjugacy, the restricted root system, orbits in `𝔞`, an
adapted basis, the Iwasawa decomposition, the decomposition `K A⁺ K`, the Haar measure in the
factors, the standard parabolic subgroups, the Bruhat decomposition of `SL(n)`, the restricted
roots of the classical groups and the absence of unitary representations of finite dimension.
The handbook gives the reasons. The Lean exercise of the chapter, on the Bruhat decomposition of
`SL(2, F)`, is in `Math3.Exercises.G12.Ch11NoncompactGroups`.
-/

namespace Math3.G12

variable {g : Type*} [LieRing g] [LieAlgebra ℝ g]

/-- **Definition (Cartan involution).** A Cartan involution of `𝔤` is an automorphism `θ` with
`θ² = 1` for which the symmetric form `κ_θ(X, Y) = -κ(X, θY)` is positive definite. Its
eigenspaces are `𝔨 = {X : θX = X}` and `𝔭 = {X : θX = -X}`.

In Lean: `κ` is Mathlib's `killingForm ℝ g`, and the eigenspace `𝔭` is `cartanP θ` below. -/
@[book "def:ncss-cartan-involution"]
def IsCartanInvolution (θ : g ≃ₗ⁅ℝ⁆ g) : Prop :=
  (∀ X, θ (θ X) = X) ∧ ∀ X : g, X ≠ 0 → 0 < -killingForm ℝ g X (θ X)

/-- The eigenspace `𝔭 = {X : θX = -X}` of `θ`. -/
def cartanP (θ : g ≃ₗ⁅ℝ⁆ g) : Submodule ℝ g where
  carrier := {X | θ X = -X}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred] at hX hY ⊢
    rw [map_add, hX, hY, neg_add]
  smul_mem' c X hX := by
    simp only [Set.mem_ofPred] at hX ⊢
    rw [map_smul, hX, smul_neg]

/-- The space `𝔤_α` of the `X ∈ 𝔤` with `[H, X] = α(H)X` for all `H ∈ 𝔞`. -/
def restrictedRootSpace (a : Submodule ℝ g) (α : Module.Dual ℝ a) : Submodule ℝ g where
  carrier := {X | ∀ H : a, ⁅(H : g), X⁆ = α H • X}
  zero_mem' := by simp
  add_mem' {X Y} hX hY H := by
    rw [lie_add, hX H, hY H, smul_add]
  smul_mem' c X hX H := by
    rw [lie_smul, hX H, smul_comm]

/-- **Definition (restricted roots).** Let `𝔞` be a maximal abelian subspace of `𝔭`. For a
linear form `α` on `𝔞` let `𝔤_α` be the space of the `X ∈ 𝔤` with `[H, X] = α(H)X` for all
`H ∈ 𝔞`. A form `α ≠ 0` with `𝔤_α ≠ 0` is a restricted root, and `m_α = dim 𝔤_α` is its
multiplicity.

In Lean: `𝔤_α` is `restrictedRootSpace a α`, defined for each subspace `a`, and the
multiplicity is `Module.finrank ℝ (restrictedRootSpace a α)`. -/
@[book "def:ncss-restricted-roots"]
def IsRestrictedRoot (a : Submodule ℝ g) (α : Module.Dual ℝ a) : Prop :=
  α ≠ 0 ∧ restrictedRootSpace a α ≠ ⊥

/-- **Definition (real rank).** The real rank of `𝔤`, and of `G`, is `dim 𝔞`.

In Lean: the largest dimension of an abelian subspace of `𝔭`, for the Cartan involution `θ`.

Partial: that each maximal abelian subspace `𝔞` of `𝔭` has this dimension, and that it does
not depend on `θ`, is the conjugacy of these subspaces and of the Cartan involutions, which is
not stated here. -/
@[book "def:ncss-real-rank"]
noncomputable def realRank (θ : g ≃ₗ⁅ℝ⁆ g) : ℕ :=
  sSup {d : ℕ | ∃ a : Submodule ℝ g, a ≤ cartanP θ ∧ (∀ X ∈ a, ∀ Y ∈ a, ⁅X, Y⁆ = 0) ∧
    Module.finrank ℝ a = d}

end Math3.G12
