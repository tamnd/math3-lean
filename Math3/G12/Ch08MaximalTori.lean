/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Math3.Core

/-!
# G12 Lie Groups, Chapter 8: Maximal tori and the Weyl group

Topological generators, tori and maximal tori, the Weyl group, the rank and regular elements.

Not stated here: the angles of a rotation, Kronecker's theorem, maximal tori and maximal abelian
subalgebras, the finiteness of the Weyl group, the conjugacy of maximal tori, the exponential map
onto a compact connected group, the center as the intersection of the maximal tori, centralizers
of tori, conjugation inside a maximal torus, the space of the conjugacy classes, roots and their
comparison with the roots of A9, the homomorphism `SU(2) → G` of a root, the two Weyl groups,
the roots and Weyl groups of the classical groups, regular elements of a torus, the codimension
of the singular set and a random element that finds the torus. The handbook gives the reasons.
The Lean exercise of the chapter, on conjugate elements of an abelian Sylow subgroup, is in
`Math3.Exercises.G12.Ch08MaximalTori`.
-/

namespace Math3.G12

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Definition (topological generator).** An element `t` of a torus `T` is a topological
generator of `T` if the set of its powers `tⁿ`, `n ∈ ℤ`, is dense in `T`.

In Lean: for an element of any topological group. -/
@[book "def:mtor-generator"]
def IsTopologicalGenerator (t : G) : Prop :=
  Dense (Subgroup.zpowers t : Set G)

/-- A torus in `G`: a subgroup that is isomorphic, as a topological group, to `(S¹)ᵏ` for some
`k`. -/
def IsTorus (T : Subgroup G) : Prop :=
  ∃ k : ℕ, Nonempty (T ≃ₜ* (Fin k → Circle))

/-- **Definition (maximal torus).** A maximal torus of a compact group `G` is a torus `T ⊆ G`
such that no torus in `G` contains `T` except `T`.

In Lean: a torus is a subgroup that is isomorphic, as a topological group, to `(S¹)ᵏ`
(`IsTorus`). -/
@[book "def:mtor-maximal-torus"]
def IsMaximalTorus (T : Subgroup G) : Prop :=
  IsTorus T ∧ ∀ S : Subgroup G, IsTorus S → T ≤ S → S = T

/-- **Definition (Weyl group).** Let `T` be a maximal torus of a compact Lie group `G`. The Weyl
group of `T` is the quotient `W = N(T)/T`.

In Lean: the quotient of the normalizer of `T` by `T`, defined for each subgroup `T`. -/
@[book "def:mtor-weyl-group"]
abbrev WeylGroup (T : Subgroup G) : Type _ :=
  Subgroup.normalizer (T : Set G) ⧸ T.subgroupOf (Subgroup.normalizer (T : Set G))

/-- **Definition (rank).** Let `G` be a compact connected Lie group. The rank of `G` is the
dimension of its maximal tori.

In Lean: the least `k` for which a maximal torus is isomorphic to `(S¹)ᵏ`; it is `0` if `G` has
no maximal torus.

Partial: That all maximal tori have this dimension is the conjugacy of maximal tori, which is not
stated here. -/
@[book "def:mtor-rank"]
noncomputable def rank (G : Type*) [Group G] [TopologicalSpace G] : ℕ :=
  sInf {k : ℕ | ∃ T : Subgroup G, IsMaximalTorus T ∧ Nonempty (T ≃ₜ* (Fin k → Circle))}

/-- **Definition (regular element).** A regular element of a compact connected Lie group `G` is
an element that lies in exactly one maximal torus of `G`. The other elements are singular.

In Lean: for an element of any topological group. -/
@[book "def:mtor-regular"]
def IsRegularElement (x : G) : Prop :=
  ∃! T : Subgroup G, IsMaximalTorus T ∧ x ∈ T

end Math3.G12
