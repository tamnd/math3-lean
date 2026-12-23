/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Math3.Core

/-!
# G13 Schemes, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of G13 Schemes. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G13.Ch08QuasiCoherent`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace Math3.Exercises.G13

/-- **Exercise (the sheaf of a direct sum).** State and prove in Lean that the sheaf of a direct
sum $M \oplus N$ of two $R$-modules is the direct sum of the two sheaves. In Mathlib the sheaf
of a module is given by the functor `tilde.functor R`. -/
@[book "exr:qcoh-lean"]
def QcohLean : Prop :=
  ∀ (R : CommRingCat.{u}) (M N : ModuleCat.{u} R),
    Nonempty ((tilde.functor R).obj (M ⊞ N) ≅
      (tilde.functor R).obj M ⊞ (tilde.functor R).obj N)

/-- Replace `sorry` by your proof. -/
theorem qcohLean : QcohLean.{u} := by
  sorry

end Math3.Exercises.G13
