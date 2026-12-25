/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.UniversalEnveloping
import Math3.Core

/-!
# A9 Chapter 10: Universal enveloping algebras and the PBW theorem

The statements of Chapter 10 of A9 Lie Algebras, for a Lie algebra `L` over a field `k`. The
universal enveloping algebra is Mathlib's `UniversalEnvelopingAlgebra k L`, with the map
`UniversalEnvelopingAlgebra.ι k : L →ₗ⁅k⁆ U(L)`. The free Lie algebra is Mathlib's
`FreeLieAlgebra k X`, which Mathlib builds as the book does, as the quotient of the free
nonassociative algebra by the relations of a Lie algebra.

An associative algebra `A` is a Lie algebra with the bracket `ab - ba` through Mathlib's
`LieRing.ofAssociativeRing`, which is a local instance here.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.A9

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]

/-- The universal enveloping algebra `U(L) = T(L)/J`.

In Lean: Mathlib's `UniversalEnvelopingAlgebra k L`. -/
@[book "def:pbw-enveloping"]
abbrev pbwEnveloping : Type (max u v) :=
  UniversalEnvelopingAlgebra k L

/-- **Theorem (the universal property of `U(L)`).** For every Lie homomorphism `f : L → A` into
an associative algebra `A` with the bracket `ab - ba` there is exactly one homomorphism of
algebras `F : U(L) → A` with `F ∘ ι = f`.

In Lean: Mathlib's `UniversalEnvelopingAlgebra.lift` and `UniversalEnvelopingAlgebra.lift_unique`.
-/
@[book "thm:pbw-universal"]
theorem pbw_universal {A : Type w} [Ring A] [Algebra k A] (f : L →ₗ⁅k⁆ A) :
    ∃! F : UniversalEnvelopingAlgebra k L →ₐ[k] A, F ∘ UniversalEnvelopingAlgebra.ι k = f :=
  ⟨UniversalEnvelopingAlgebra.lift k f, UniversalEnvelopingAlgebra.ι_comp_lift k f,
    fun g hg => (UniversalEnvelopingAlgebra.lift_unique k f g).mp hg⟩

/-- **Proposition (modules over `L` and over `U(L)`).** For every `L`-module `V` there is exactly
one homomorphism of algebras `U(L) → End V`, that is one structure of a `U(L)`-module on `V`,
with `ι(x) v = x v`.

In Lean: Mathlib's `UniversalEnvelopingAlgebra.lift` of `LieModule.toEnd`.

Partial: That every `U(L)`-module comes from an `L`-module in this way is left out, and so is the
second part. -/
@[book "prop:pbw-modules"]
theorem pbw_modules (V : Type w) [AddCommGroup V] [Module k V] [LieRingModule L V]
    [LieModule k L V] :
    ∃! F : UniversalEnvelopingAlgebra k L →ₐ[k] Module.End k V,
      ∀ x : L, F (UniversalEnvelopingAlgebra.ι k x) = LieModule.toEnd k L V x := by
  refine ⟨UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k L V),
    fun x => UniversalEnvelopingAlgebra.lift_ι_apply k _ x, fun g hg => ?_⟩
  exact (UniversalEnvelopingAlgebra.lift_unique k _ g).mp (funext hg)

/-- A filtered algebra: an algebra `A` with subspaces `A₀ ⊆ A₁ ⊆ ⋯` such that `1 ∈ A₀`, the union
of the `A_p` is `A`, and `A_p A_q ⊆ A_{p+q}`. -/
@[book "def:pbw-filtered"]
structure PbwFiltration (A : Type w) [Ring A] [Algebra k A] where
  /-- The subspace `A_p`. -/
  F : ℕ → Submodule k A
  mono : Monotone F
  one_mem : (1 : A) ∈ F 0
  iSup_eq_top : ⨆ p, F p = ⊤
  mul_le : ∀ p q, F p * F q ≤ F (p + q)

/-- The ordered monomials `x_{i₁} x_{i₂} ⋯ x_{i_p}` with `i₁ ≤ i₂ ≤ ⋯ ≤ i_p` of a basis `x` of `L`
with a total order on its indices. They form the PBW basis of `U(L)`; that they form a basis is
the theorem of Poincaré, Birkhoff and Witt, which is not stated. -/
@[book "def:pbw-basis"]
noncomputable def pbwBasis {I : Type w} [LinearOrder I] (x : Module.Basis I k L) :
    {l : List I // l.Pairwise (· ≤ ·)} → UniversalEnvelopingAlgebra k L :=
  fun l => (l.1.map fun i => UniversalEnvelopingAlgebra.ι k (x i)).prod

/-- The free Lie algebra `𝓛(X)` on a set `X`.

In Lean: Mathlib's `FreeLieAlgebra k X`. -/
@[book "def:pbw-free"]
abbrev pbwFree (X : Type w) : Type (max u w) :=
  FreeLieAlgebra k X

/-- **Proposition (the universal property of the free Lie algebra).** For every map `g : X → M`
into a Lie algebra `M` there is exactly one homomorphism of Lie algebras `𝓛(X) → M` that sends
the class of `x` to `g x`.

In Lean: Mathlib's `FreeLieAlgebra.lift` and `FreeLieAlgebra.lift_unique`. -/
@[book "prop:pbw-free-universal"]
theorem pbw_free_universal {X : Type w} {M : Type v} [LieRing M] [LieAlgebra k M] (g : X → M) :
    ∃! F : FreeLieAlgebra k X →ₗ⁅k⁆ M, F ∘ FreeLieAlgebra.of k = g :=
  ⟨FreeLieAlgebra.lift k g, FreeLieAlgebra.of_comp_lift g,
    fun F hF => (FreeLieAlgebra.lift_unique g F).mp hF⟩

/-- **Theorem (the enveloping algebra of a free Lie algebra).** There is an isomorphism of algebras
`U(𝓛(X)) ≅ k⟨X⟩` that sends the class of `x` to `x`.

In Lean: Mathlib's `FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra`.

Partial: The second part is left out. -/
@[book "thm:pbw-free-envelope"]
theorem pbw_free_envelope (X : Type w) :
    ∃ e : UniversalEnvelopingAlgebra k (FreeLieAlgebra k X) ≃ₐ[k] FreeAlgebra k X,
      ∀ x : X, e (UniversalEnvelopingAlgebra.ι k (FreeLieAlgebra.of k x)) = FreeAlgebra.ι k x :=
  ⟨FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra k X, fun x => by simp⟩

/-- The Lie algebra `⟨X | R⟩ = 𝓛(X)/I` with the generators `X` and the relations `R`, where `I`
is the smallest ideal of `𝓛(X)` that contains `R`. -/
@[book "def:pbw-relations"]
abbrev pbwPresented (X : Type w) (rels : Set (FreeLieAlgebra k X)) : Type (max u w) :=
  FreeLieAlgebra k X ⧸ LieSubmodule.lieSpan k (FreeLieAlgebra k X) rels

/-- **Lemma (powers of `ad x`).** In an algebra `A` over a field of characteristic `p`,
`(ad x)^p u = x^p u - u x^p`. -/
@[book "lem:pbw-p-power"]
theorem pbw_p_power (p : ℕ) [Fact p.Prime] [CharP k p] {A : Type w} [Ring A] [Algebra k A]
    (x u : A) : (LieAlgebra.ad k A x ^ p) u = x ^ p * u - u * x ^ p := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP (Module.End k A) p :=
    charP_of_injective_algebraMap (algebraMap k (Module.End k A)).injective p
  have h := congrFun (LieAlgebra.ad_eq_lmul_left_sub_lmul_right (R := k) A) x
  simp only [Pi.sub_apply] at h
  rw [h, sub_pow_char_of_commute p (LinearMap.commute_mulLeft_right x x),
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight]
  simp

end Math3.A9
