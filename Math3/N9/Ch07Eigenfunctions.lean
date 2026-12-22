/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Math3.Core

/-!
# N9 Chapter 7: Separation of variables and eigenfunctions

The statements of Chapter 7 of N9 Partial Differential Equations. The space `ℝⁿ` is
`EuclideanSpace ℝ (Fin n)`, and `L²(U)` is the space `L²` of the restriction of the volume to
`U`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N9

open Laplacian InnerProductSpace Metric Set MeasureTheory Filter Topology
open scoped ContDiff

/-- The nodal set of `u` on `U`: the points `x ∈ U` with `u(x) = 0`. -/
@[book "def:psv-nodal"]
def psvNodal {E : Type*} (U : Set E) (u : E → ℝ) : Set E :=
  {x ∈ U | u x = 0}

/-- The space `𝓗_l`: the polynomials in `x₁, x₂, x₃` that are homogeneous of degree `l` and
harmonic. -/
def PsvHarmonicPoly (l : ℕ) (p : MvPolynomial (Fin 3) ℝ) : Prop :=
  p.IsHomogeneous l ∧
    ∀ x, Δ (fun y : EuclideanSpace ℝ (Fin 3) => MvPolynomial.eval (fun i => y i) p) x = 0

/-- A spherical harmonic of degree `l`: a function on the unit sphere `S` of `ℝ³` that is the
restriction of a polynomial `p ∈ 𝓗_l`.

In Lean: the space `𝓗_l` is given by `PsvHarmonicPoly l`. -/
@[book "def:psv-spherical-harmonic"]
def PsvSphericalHarmonic (l : ℕ) (Y : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∃ p, PsvHarmonicPoly l p ∧
    ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Y x = MvPolynomial.eval (fun i => x i) p

variable {n : ℕ}

/-- The energy space `V(U)`: `u ∈ L²(U)` lies in it with the gradient `∇u = G` when there are
functions `v_j ∈ C_c^∞(U)` with `v_j → u` and `∂_i v_j → G_i` in `L²(U)`.

In Lean: the form `D(u, v) = ∫_U ∇u · ∇v dx` is `psvDirichletForm U G G'` for the gradients
`G` and `G'`. -/
@[book "def:psv-energy"]
def PsvEnergy (U : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp u 2 (volume.restrict U) ∧ (∀ i, MemLp (G i) 2 (volume.restrict U)) ∧
    ∃ v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ j, ContDiff ℝ ∞ (v j) ∧ HasCompactSupport (v j) ∧ tsupport (v j) ⊆ U) ∧
      Tendsto (fun j => eLpNorm (v j - u) 2 (volume.restrict U)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun j => eLpNorm (fun x => fderiv ℝ (v j) x (EuclideanSpace.single i 1) -
        G i x) 2 (volume.restrict U)) atTop (𝓝 0)

/-- The form `D(u, v) = ∫_U ∇u · ∇v dx` for the gradients `G = ∇u` and `G' = ∇v`. -/
noncomputable def psvDirichletForm (U : Set (EuclideanSpace ℝ (Fin n)))
    (G G' : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x in U, ∑ i, G i x * G' i x

/-- A Dirichlet eigenvalue `λ` of `U`: there is `u ∈ V(U)`, `u ≠ 0`, with
`D(u, v) = λ ∫_U u v dx` for all `v ∈ V(U)`. -/
@[book "def:psv-eigenvalue"]
def PsvDirichletEigenvalue (U : Set (EuclideanSpace ℝ (Fin n))) (lam : ℝ) : Prop :=
  ∃ u G, PsvEnergy U u G ∧ ¬ (u =ᵐ[volume.restrict U] 0) ∧
    ∀ v G', PsvEnergy U v G' → psvDirichletForm U G G' = lam * ∫ x in U, u x * v x

end Math3.N9
