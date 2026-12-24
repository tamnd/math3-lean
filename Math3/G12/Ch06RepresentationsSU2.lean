/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Math3.Core

/-!
# G12 Lie Groups, Chapter 6: Representations of SU(2) and SO(3)

Continuous representations and their characters, Schur's lemma, harmonic polynomials and the
type of a self-dual representation.

Not stated here: the irreducible representation of `SO(3)` on the traceless symmetric matrices,
orthogonal pieces of a representation with an invariant scalar product, the invariant scalar
product on `V_m`, the irreducible representations of `SU(2)` and `SO(3)`, the integration of
class functions on `SU(2)`, the orthogonality and completeness of the characters of `SU(2)` and
the multiplicities, the operator `Ω` and the Clebsch-Gordan decomposition, the decomposition of
the homogeneous polynomials into harmonic ones, the Casimir element and the sphere, the Wigner
matrices and their entries, the middle entries and the Legendre polynomials, what the types mean,
the types of `V_m`, the integral of `χ(g²)` and the recursion from degree `m - 1` to degree `m`.
The handbook gives the reasons. The Lean exercise of the chapter, on the product of two
characters of `SU(2)`, is in `Math3.Exercises.G12.Ch06RepresentationsSU2`.
-/

namespace Math3.G12

/-- **Definition (continuous representation).** Let `G` be a Lie group and `V` a real or complex
vector space of finite dimension. A continuous representation of `G` on `V` is a continuous
homomorphism from `G` to `GL(V)`.

In Lean: a continuous monoid homomorphism from `G` to the units of `V →L[𝕜] V`, for a normed
space `V` over `𝕜 = ℝ` or `ℂ`. In finite dimension this is the definition of the book.

Partial: The case of a Hilbert space of infinite dimension, where only `g ↦ gv` must be
continuous for each `v`, is not stated. -/
@[book "def:sutw-representation"]
abbrev ContinuousRepresentation (𝕜 G V : Type*) [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] :=
  G →ₜ* (V →L[𝕜] V)ˣ

/-- **Definition (character).** Let `V` be a complex continuous representation of `G` of finite
dimension. The character of `V` is the function `χ_V : G → ℂ` for which `χ_V(g)` is the trace of
`g` on `V`.

In Lean: the trace of `ρ g` as a linear map. -/
@[book "def:sutw-character"]
noncomputable def character {G V : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup V]
    [NormedSpace ℂ V] (ρ : ContinuousRepresentation ℂ G V) (g : G) : ℂ :=
  LinearMap.trace ℂ V ((ρ g : V →L[ℂ] V) : V →ₗ[ℂ] V)

/-- **Proposition (Schur's lemma).** Let `V` and `W` be irreducible complex representations of
`G` of finite dimension. A `G`-map `A : V → W` is `0` or bijective. A `G`-map `A : V → V` is
`c · 1` with a number `c ∈ ℂ`.

In Lean: for representations of a group without topology, as Mathlib's
`Representation.IntertwiningMap`, through `Representation.IsIrreducible.bijective_or_eq_zero` and
`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`. -/
@[book "prop:sutw-schur"]
theorem sutw_schur {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] :
    (∀ A : ρ.IntertwiningMap σ, Function.Bijective A ∨ A = 0) ∧
      ∀ A : ρ.IntertwiningMap ρ, ∃ c : ℂ, ∀ v, A v = c • v := by
  refine ⟨fun A => Representation.IsIrreducible.bijective_or_eq_zero A, fun A => ?_⟩
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 A
  refine ⟨c, fun v => ?_⟩
  rw [← hc, Representation.IntertwiningMap.algebraMap_apply]
  rfl

/-- **Definition (harmonic polynomial).** A harmonic polynomial of degree `l` is a homogeneous
polynomial `p ∈ 𝒫_l` with `Lp = 0`, where `L` is the Laplacian. The space of these is `ℋ_l`.

In Lean: a polynomial in three variables with complex coefficients, homogeneous of degree `l`,
with `∑ᵢ ∂ᵢ∂ᵢ p = 0`. -/
@[book "def:sutw-harmonic-polynomial"]
def IsHarmonicPolynomial (l : ℕ) (p : MvPolynomial (Fin 3) ℂ) : Prop :=
  p.IsHomogeneous l ∧ ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) = 0

/-- The three types of a self-dual representation and of the other ones. -/
inductive RepresentationType
  | real
  | quaternionic
  | complex

/-- **Definition (type).** Let `V` be an irreducible complex representation of a group `G` of
finite dimension. The type of `V` is real, if there is an invariant symmetric bilinear form
`b ≠ 0` on `V`; quaternionic, if there is an invariant alternating bilinear form `b ≠ 0` on `V`.
If there is no invariant bilinear form `b ≠ 0`, then `V` is not self-dual, and it has the
complex type.

In Lean: `HasType ρ t` says that `ρ` has the type `t`. -/
@[book "def:sutw-type"]
def HasType {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    RepresentationType → Prop
  | .real => ∃ b : LinearMap.BilinForm ℂ V, b ≠ 0 ∧ b.IsSymm ∧
      ∀ g v w, b (ρ g v) (ρ g w) = b v w
  | .quaternionic => ∃ b : LinearMap.BilinForm ℂ V, b ≠ 0 ∧ b.IsAlt ∧
      ∀ g v w, b (ρ g v) (ρ g w) = b v w
  | .complex => ∀ b : LinearMap.BilinForm ℂ V, (∀ g v w, b (ρ g v) (ρ g w) = b v w) → b = 0

end Math3.G12
