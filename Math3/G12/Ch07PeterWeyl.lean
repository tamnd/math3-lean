/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Math3.G12.Ch06RepresentationsSU2

/-!
# G12 Lie Groups, Chapter 7: Compact groups and the Peter-Weyl theorem

Matrix coefficients, the regular representation, the convolution, faithful representations and
unitary representations.

Not stated here: the algebra of the representative functions, the orthogonality of matrix
coefficients and of characters, the rules for the convolution, narrow functions, compact
convolution operators, finite-dimensional spaces of functions, the theorem of Peter and Weyl,
small kernels, descending chains of closed subgroups, compact Lie groups as matrix groups,
compact groups with no small subgroups, the Plancherel theorem and the class functions, the
uniform convergence of the series of a smooth function, finite-dimensional invariant subspaces
and the decomposition of unitary representations, induced representations and Frobenius
reciprocity, and the distance of a random walk from the Haar measure. The handbook gives the
reasons. The Lean exercise of the chapter, on the mean of `f(ρ(g)v)` over a finite group, is in
`Math3.Exercises.G12.Ch07PeterWeyl`.
-/

namespace Math3.G12

open MeasureTheory

/-- **Definition (matrix coefficient).** Let `V` be a representation of a compact group `G` with
an invariant scalar product. For `v, w ∈ V` the function `φ_{v,w}(g) = ⟨v, gw⟩` is a matrix
coefficient of `V`.

In Lean: for a continuous representation on a complex inner product space; the invariance of the
scalar product is not part of the definition.

Partial: The spaces `𝓜(V)` and `𝓡(G)` of the sums of matrix coefficients are not defined. -/
@[book "def:pewe-matrix-coefficient"]
noncomputable def matrixCoefficient {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : ContinuousRepresentation ℂ G V)
    (v w : V) (g : G) : ℂ :=
  inner ℂ v ((ρ g : V →L[ℂ] V) w)

/-- **Definition (regular representation).** The regular representation on `L²(G)` is the action
of `G` by the maps `R_a`, with `(R_a f)(g) = f(ga)`. The left regular representation is the
action by the maps `L_a`.

In Lean: the right action `R_a` on all functions `G → ℂ`, as a homomorphism from `G` to the
linear maps.

Partial: the action on `L²(G)` and the left regular representation are not stated. -/
def rightRegular (G : Type*) [Group G] : G →* Module.End ℂ (G → ℂ) where
  toFun a :=
    { toFun := fun f g => f (g * a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f g
    simp
  map_mul' a b := by
    ext f g
    simp [mul_assoc]

/-- **Definition (convolution).** For `f, h ∈ L²(G)` the convolution on a compact group is
`(f * h)(g) = ∫_G f(x) h(x⁻¹g) dx`.

In Lean: for functions `G → ℂ` and a measure `μ` on `G`, which is the Haar measure in the book.

Partial: The classes in `L²(G)` are left out. The definition is for functions on `G`. -/
@[book "def:pewe-convolution"]
noncomputable def groupConvolution {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (f h : G → ℂ) (g : G) : ℂ :=
  ∫ x, f x * h (x⁻¹ * g) ∂μ

/-- **Definition (faithful representation).** A faithful representation of a compact group `G`
is a representation in which only `e` acts as the identity.

In Lean: for a continuous representation of a topological group. -/
@[book "def:pewe-faithful"]
def IsFaithful {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] (ρ : ContinuousRepresentation 𝕜 G V) : Prop :=
  ∀ g : G, ρ g = 1 → g = 1

/-- **Definition (unitary representation).** A unitary representation of `G` on a Hilbert space
`H` is a homomorphism from `G` to the group of the unitary operators of `H` such that `g ↦ gv` is
continuous for each `v ∈ H`.

In Lean: a homomorphism to `unitary (H →L[ℂ] H)` with the continuity for each `v`. -/
@[book "def:pewe-unitary"]
structure UnitaryRepresentation (G H : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The homomorphism to the unitary operators. -/
  toHom : G →* unitary (H →L[ℂ] H)
  /-- The map `g ↦ gv` is continuous for each `v`. -/
  continuous_apply : ∀ v : H, Continuous fun g => ((toHom g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v

end Math3.G12
