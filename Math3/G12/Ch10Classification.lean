/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.Tactic.Ring
import Math3.G12.Ch01LieGroups

/-!
# G12 Lie Groups, Chapter 10: The classification of compact groups

Compact real forms, root data and their duals, the octonions with the rules for their norm and
their conjugation, and simple compact Lie groups.

Not stated here: the groups with the algebra `su(2)`, finitely generated fundamental groups, the
center and the lattices, Weyl's theorem on the universal covering, the structure of compact
connected groups, compact semisimple groups, the cocharacters of a simply connected group, the
fundamental group from the coroots, simply connected groups, the center from the roots, the
centers of the simply connected groups, the isomorphism theorem, the compact real form of a
semisimple algebra, the datum of a group, the roots in a root datum, duality of the center and
the fundamental group, the uniqueness and existence theorems for root data, isomorphic groups,
outer automorphisms, a compact group for each algebra, the classification, one pair of roots,
simple compact groups and their roots, the table of the simple compact groups, all compact
connected groups, basic triples and the group `G₂`. The handbook gives the reasons. The Lean
exercise of the chapter, on the norm of a product of quaternions, is in
`Math3.Exercises.G12.Ch10Classification`.
-/

namespace Math3.G12

open scoped Quaternion

/-- **Definition (compact real form).** Let `L` be a complex Lie algebra of finite dimension. A
compact real form of `L` is a real form of `L` that is a compact Lie algebra.

In Lean: `g` is a real form in the sense of `IsRealForm`, and the condition of
`IsCompactLieAlgebra` is written out on `g`: there is a real bilinear form `B` that is symmetric
and positive definite on `g`, with `B([X, Y], Z) = -B(Y, [X, Z])` for `X, Y, Z ∈ g`. -/
@[book "def:ccls-compact-form"]
def IsCompactRealForm {L : Type*} [LieRing L] [LieAlgebra ℂ L] (g : Submodule ℝ L) : Prop :=
  FiniteDimensional ℂ L ∧ IsRealForm g ∧ ∃ B : LinearMap.BilinForm ℝ L,
    (∀ x ∈ g, ∀ y ∈ g, B x y = B y x) ∧ (∀ x ∈ g, x ≠ 0 → 0 < B x x) ∧
      ∀ X ∈ g, ∀ Y ∈ g, ∀ Z ∈ g, B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆

section RootDatum

variable {ι X Xv : Type*} [AddCommGroup X] [AddCommGroup Xv]

/-- **Definition (root datum).** Let `X` and `X^∨` be free abelian groups of finite rank with a
bilinear map `⟨ , ⟩ : X × X^∨ → ℤ` that makes each of them the dual of the other one. Let
`Φ ⊆ X` and `Φ^∨ ⊆ X^∨` be finite sets with a bijection `α ↦ α^∨`. This is a root datum if, for
each `α ∈ Φ`, `⟨α, α^∨⟩ = 2`, the reflections `x ↦ x - ⟨x, α^∨⟩α` and `y ↦ y - ⟨α, y⟩α^∨` keep
`Φ` and `Φ^∨`, and the only rational multiples of `α` in `Φ` are `±α`.

In Lean: Mathlib's `RootDatum ι X Xv` is a root pairing over `ℤ`: the perfect pairing, the roots
and the coroots indexed by `ι`, the value `2` and the reflections. We add that `ι`, `X` and `Xv`
are finite, and that the datum is reduced (`RootPairing.IsReduced`); then `X` and `Xv` are free.

Partial: the root datum `(X^*(T), Φ, X_*(T), Φ^∨)` of a compact group is not defined here. -/
@[book "def:ccls-root-datum"]
def IsRootDatum (P : RootDatum ι X Xv) : Prop :=
  Finite ι ∧ Module.Finite ℤ X ∧ Module.Finite ℤ Xv ∧ P.IsReduced

/-- **Definition (dual root datum).** The dual datum of a root datum `(X, Φ, X^∨, Φ^∨)` is
`(X^∨, Φ^∨, X, Φ)`.

In Lean: Mathlib's `RootPairing.flip`, which exchanges the roots and the coroots. -/
@[book "def:ccls-dual-datum"]
abbrev dualRootDatum (P : RootDatum ι X Xv) : RootDatum ι Xv X :=
  P.flip

end RootDatum

/-- **Definition (octonions).** The octonions are the real vector space `𝕆 = ℍ × ℍ` with the
product `(a, b)(c, d) = (ac - d̄b, da + bc̄)`. The conjugate of `x = (a, b)` is `x̄ = (ā, -b)`,
and its norm is `N(x) = |a|² + |b|²`.

In Lean: the type `Octonion`, with the product, the conjugate `Octonion.conj` and the norm
`Octonion.normSq` below. -/
@[book "def:ccls-octonions"]
def Octonion : Type :=
  ℍ[ℝ] × ℍ[ℝ]

namespace Octonion

noncomputable instance : AddCommGroup Octonion :=
  inferInstanceAs (AddCommGroup (ℍ[ℝ] × ℍ[ℝ]))

noncomputable instance : Module ℝ Octonion :=
  inferInstanceAs (Module ℝ (ℍ[ℝ] × ℍ[ℝ]))

/-- The octonion with the two quaternion parts `a` and `b`. -/
def mk (a b : ℍ[ℝ]) : Octonion :=
  (a, b)

/-- The first quaternion part. -/
def fst (x : Octonion) : ℍ[ℝ] :=
  Prod.fst (α := ℍ[ℝ]) (β := ℍ[ℝ]) x

/-- The second quaternion part. -/
def snd (x : Octonion) : ℍ[ℝ] :=
  Prod.snd (α := ℍ[ℝ]) (β := ℍ[ℝ]) x

/-- The product `(a, b)(c, d) = (ac - d̄b, da + bc̄)`. -/
noncomputable instance : Mul Octonion :=
  ⟨fun x y => mk (x.fst * y.fst - star y.snd * x.snd) (y.snd * x.fst + x.snd * star y.fst)⟩

/-- The conjugate `(ā, -b)` of `(a, b)`. -/
noncomputable def conj (x : Octonion) : Octonion :=
  mk (star x.fst) (-x.snd)

/-- The norm `N(a, b) = |a|² + |b|²`. -/
noncomputable def normSq (x : Octonion) : ℝ :=
  Quaternion.normSq x.fst + Quaternion.normSq x.snd

theorem mul_fst (x y : Octonion) : (x * y).fst = x.fst * y.fst - star y.snd * x.snd :=
  rfl

theorem mul_snd (x y : Octonion) : (x * y).snd = y.snd * x.fst + x.snd * star y.fst :=
  rfl

theorem ext {x y : Octonion} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  Prod.ext h1 h2

/-- **Lemma (rules for octonions), part 1.** For all `x, y ∈ 𝕆`, `N(xy) = N(x)N(y)` and
`conj(xy) = ȳx̄`.

In Lean: the norm identity is an identity of polynomials in the eight coordinates of `x` and the
eight of `y`, and `ring` checks it.

Partial: parts 2 and 3, on the scalar product and on orthogonal imaginary octonions, are not
stated here. -/
@[book "lem:ccls-octonion-rules"]
theorem ccls_octonion_rules (x y : Octonion) :
    normSq (x * y) = normSq x * normSq y ∧ conj (x * y) = conj y * conj x := by
  constructor
  · simp only [normSq, mul_fst, mul_snd, Quaternion.normSq_def', Quaternion.re_sub,
      Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_add,
      Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    ring
  · apply ext
    · change star (x.fst * y.fst - star y.snd * x.snd) =
        star y.fst * star x.fst - star (-x.snd) * (-y.snd)
      simp [star_sub, star_mul]
    · change -(y.snd * x.fst + x.snd * star y.fst) =
        -x.snd * star y.fst + -y.snd * star (star x.fst)
      simp only [star_star, neg_mul, neg_add_rev]

end Octonion

/-- **Definition (simple compact Lie group).** A simple compact Lie group is a compact connected
Lie group whose Lie algebra is not abelian and has no ideals except `0` and itself.

In Lean: `G` is a real Lie group modelled on `I`, it is compact and connected, and its Lie
algebra `GroupLieAlgebra I G` of Mathlib (the tangent space at `1` with the bracket of the left
invariant vector fields) is simple in the sense of `LieAlgebra.IsSimple`. This class asks exactly
that the algebra is not abelian and that its only ideals are `0` and itself. Mathlib's Lie
algebra asks the group to be of class `C³` (`minSmoothness ℝ 3`); each smooth Lie group is of
this class. -/
@[book "def:ccls-simple"]
def IsSimpleCompactLieGroup {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G] :
    Prop :=
  CompactSpace G ∧ ConnectedSpace G ∧ LieAlgebra.IsSimple ℝ (GroupLieAlgebra I G)

end Math3.G12
