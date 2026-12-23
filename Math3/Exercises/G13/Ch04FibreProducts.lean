/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.Pullbacks
import Math3.Core

/-!
# G13 Schemes, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of G13 Schemes. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G13.Ch04FibreProducts`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace Math3.Exercises.G13

/-- **Exercise (the fibre product of affine schemes in Lean).** State and prove in Lean that
$\operatorname{Spec}(A \otimes_R B)$ is the fibre product of $\operatorname{Spec} A$ and
$\operatorname{Spec} B$ over $\operatorname{Spec} R$. Mathlib knows that the tensor product is a
pushout of commutative rings. -/
@[book "exr:fpr-lean"]
def FprLean : Prop :=
  ∀ (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] B)))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))

/-- Replace `sorry` by your proof. -/
theorem fprLean : FprLean.{u} := by
  sorry

end Math3.Exercises.G13
