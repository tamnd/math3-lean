/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Exact.Basic
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of A10 Homological Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.A10.Ch09DoubleFiltered`.
-/

namespace Math3.Exercises.A10

/-- **Exercise (two exact rows in Lean).** Let $f\colon A \to B$ be a homomorphism with
$fd = df$, where $A$ and $B$ are abelian groups with an endomorphism $d$ and
$\ker d = \operatorname{im} d$. Prove in Lean that $D(a, b) = (-da, fa + db)$ has the same
property on $A \times B$. -/
@[book "exr:dbcx-lean"]
def DbcxLean : Prop :=
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (d : A →+ A) (e : B →+ B) (f : A →+ B),
    Function.Exact d d → Function.Exact e e → (∀ a, f (d a) = e (f a)) →
      Function.Exact (fun x : A × B => (-d x.1, f x.1 + e x.2))
        (fun x : A × B => (-d x.1, f x.1 + e x.2))

/-- Replace `sorry` by your proof. -/
theorem dbcxLean : DbcxLean := by
  sorry

end Math3.Exercises.A10
