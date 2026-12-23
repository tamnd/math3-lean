/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Cotangent
import Math3.G7.Ch04Dimension

/-!
# G7 Chapter 5: Tangent spaces and smoothness

The statements of Chapter 5 of G7 Algebraic Varieties. The differential `d_pf` of a polynomial
`f` at `p` is the linear form `v ↦ ∑ i, ∂f/∂xᵢ(p) vᵢ`, written with `MvPolynomial.pderiv`. The
tangent spaces are subspaces of `kⁿ` and of `kⁿ⁺¹`, and the dimension at a point is read off the
Zariski topologies of Chapters 1 and 2 and the dimension of Chapter 4.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.G7

open MvPolynomial Topology

variable {k : Type*} [Field k] {n : ℕ}

/-- The differential `d_pf` of a polynomial `f` at `p`, the linear form
`v ↦ ∑ i, ∂f/∂xᵢ(p) vᵢ`. -/
noncomputable def tspcD (p : Fin n → k) (f : MvPolynomial (Fin n) k) : (Fin n → k) →ₗ[k] k where
  toFun v := ∑ i, eval p (pderiv i f) * v i
  map_add' v w := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- The Zariski tangent space `T_pX = {v ∈ kⁿ : d_pf(v) = 0 for all f ∈ I(X)}` of `X ⊆ 𝔸ⁿ`
at `p`.

In Lean: `X` is any subset of `𝔸ⁿ` and `p` any point. -/
@[book "def:tspc-tangent"]
noncomputable def tspcTangent (X : Set (Fin n → k)) (p : Fin n → k) : Submodule k (Fin n → k) :=
  ⨅ f ∈ vanishingIdeal k X, LinearMap.ker (tspcD p f)

/-- The differential `d_pφ : kⁿ → kᵐ` at `p` of the polynomial map `φ = (f₁, …, fₘ)`, the
Jacobian map `v ↦ (d_pf₁(v), …, d_pfₘ(v))`.

In Lean: the map of `kⁿ` to `kᵐ` given by the coordinates `f` of `φ`.

Partial: The map between the tangent spaces of `X` and `Y`, its definition as the dual of the map
`𝔪_{φ(p)}/𝔪_{φ(p)}² → 𝔪_p/𝔪_p²`, and the form `D ↦ D ∘ φ*` for derivations are left out. -/
noncomputable def tspcDifferential {m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)
    (p : Fin n → k) : (Fin n → k) →ₗ[k] (Fin m → k) :=
  LinearMap.pi fun j => tspcD p (f j)

/-- A point `p` is a smooth point of `X ⊆ 𝔸ⁿ` if `dim T_pX = dim_p X`. Here `dim_p X` is the
dimension of `X ∩ V` for each small open `V ∋ p`: there is an open `U ∋ p` such that
`dim (X ∩ V) = dim T_pX` for each open `V` with `p ∈ V ⊆ U`.

In Lean: `X` is a subset of `𝔸ⁿ`.

Partial: Quasi-projective varieties that are not in `𝔸ⁿ`, the singular locus `Sing X` and the name
smooth variety are left out. -/
@[book "def:tspc-smooth"]
def TspcSmooth (X : Set (Fin n → k)) (p : Fin n → k) : Prop :=
  ∃ U : Set (Fin n → k), IsOpen[avarZariski k n] U ∧ p ∈ U ∧
    ∀ V : Set (Fin n → k), IsOpen[avarZariski k n] V → p ∈ V → V ⊆ U →
      vdimDimAffine (X ∩ V) = ((Module.finrank k (tspcTangent X p) : ℕ∞) : WithBot ℕ∞)

/-- Elements `u₁, …, u_r` of the maximal ideal `𝔪` of a local ring `R` are local parameters if
their classes form a basis of `𝔪/𝔪²` over the residue field.

In Lean: `R` is any local ring in place of `𝒪_{X,p}`. In the book `R` is the local ring `𝒪_{X,p}`,
the point `p` is smooth and `r = dim_p X`. -/
@[book "def:tspc-parameters"]
def TspcParameters (R : Type*) [CommRing R] [IsLocalRing R] {r : ℕ}
    (u : Fin r → IsLocalRing.maximalIdeal R) : Prop :=
  ∃ b : Module.Basis (Fin r) (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R),
    ∀ i, b i = IsLocalRing.toCotangentSpace R (u i)

/-- `X` and `Y` meet transversally at `p`: `p` is a smooth point of both and
`T_pX + T_pY = kⁿ`.

In Lean: `X` and `Y` are subsets of `𝔸ⁿ` and the condition is at one point `p`.

Partial: The case of subsets of `ℙⁿ` and the transversal intersection of varieties, which is
transversal at each common point, are left out. -/
@[book "def:tspc-transversal"]
def TspcTransversal (X Y : Set (Fin n → k)) (p : Fin n → k) : Prop :=
  p ∈ X ∩ Y ∧ TspcSmooth X p ∧ TspcSmooth Y p ∧ tspcTangent X p ⊔ tspcTangent Y p = ⊤

/-- The cone of the projective tangent space at `p = [a]`: the vectors `v ∈ kⁿ⁺¹` with
`∑ⱼ ∂F/∂xⱼ(a) vⱼ = 0` for each form `F ∈ I(X)`. -/
noncomputable def tspcProjCone (X : Set (PvarSpace k n)) (p : PvarSpace k n) :
    Submodule k (Fin (n + 1) → k) :=
  ⨅ F ∈ {F ∈ pvarIdeal X | ∃ d, F.IsHomogeneous d}, LinearMap.ker (tspcD p.rep F)

/-- The projective tangent space
`𝕋_pX = {[v] ∈ ℙⁿ : ∑ⱼ ∂F/∂xⱼ(a) vⱼ = 0 for all forms F ∈ I(X)}` at `p = [a]`, with `a = p.rep`.

In Lean: `X` is any subset of `ℙⁿ`. -/
@[book "def:tspc-projective"]
def tspcProjective (X : Set (PvarSpace k n)) (p : PvarSpace k n) : Set (PvarSpace k n) :=
  {q | q.rep ∈ tspcProjCone X p}

/-- A point `p` is a smooth point of `X ⊆ ℙⁿ` if `dim 𝕋_pX = dim_p X`, where `dim 𝕋_pX` is one
less than the dimension of its cone and `dim_p X` is read off small open sets as in
`TspcSmooth`. -/
def TspcSmoothProj (X : Set (PvarSpace k n)) (p : PvarSpace k n) : Prop :=
  ∃ U : Set (PvarSpace k n), IsOpen[pvarZariski k n] U ∧ p ∈ U ∧
    ∀ V : Set (PvarSpace k n), IsOpen[pvarZariski k n] V → p ∈ V → V ⊆ U →
      vdimDim (X ∩ V) + 1 = ((Module.finrank k (tspcProjCone X p) : ℕ∞) : WithBot ℕ∞)

/-- The dual variety `X*`, the closure of the set of the hyperplanes that contain `𝕋_pX` for some
smooth point `p` of `X`. The dual space is `ℙⁿ` again: `[w]` is the hyperplane
`w₀x₀ + ⋯ + wₙxₙ = 0`.

In Lean: `X` is any subset of `ℙⁿ`; the hypotheses that `X` is irreducible and `X ≠ ℙⁿ` are not
part of the definition. -/
@[book "def:tspc-dual"]
def tspcDual (X : Set (PvarSpace k n)) : Set (PvarSpace k n) :=
  closure[pvarZariski k n]
    {H | ∃ p ∈ X, TspcSmoothProj X p ∧ ∀ v ∈ tspcProjCone X p, ∑ i, H.rep i * v i = 0}

end Math3.G7
