/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Math3.Core

/-!
# G13 Schemes, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of G13 Schemes. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G13.Ch07Proj`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Math3.Exercises.G13

/-- **Exercise (closed subschemes of Proj are proper).** Show in Lean that a closed immersion
followed by a proper morphism is proper. Deduce that a closed subscheme of
$\operatorname{Proj} S_\bullet$ is proper over $\operatorname{Spec} S_0$ if $S_\bullet$ is a
finitely generated algebra over $S_0$. -/
@[book "exr:prj-lean"]
def PrjLean : Prop :=
  (∀ {X P S : Scheme.{u}} (i : X ⟶ P) (π : P ⟶ S) [IsClosedImmersion i] [IsProper π],
      IsProper (i ≫ π)) ∧
    ∀ {σ A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
      [GradedRing 𝒜] [Algebra.FiniteType (𝒜 0) A] {X : Scheme.{u}} (i : X ⟶ Proj 𝒜)
      [IsClosedImmersion i], IsProper (i ≫ Proj.toSpecZero 𝒜)

/-- Replace `sorry` by your proof. -/
theorem prjLean : PrjLean.{u} := by
  sorry

end Math3.Exercises.G13
