/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A3.Ch11FreeGroups

/-!
# A3 Groups, Chapter 11: exercises

The Lean form of some exercises of Chapter 11 of A3 Groups. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.A3.Ch11FreeGroups`.
-/

namespace Math3.Exercises.A3

open Math3.A3

/-- **Exercise (free groups are torsion free).** Show that every element `w ≠ 1` of a free group
`F(S)` has infinite order: `w^n ≠ 1` for every `n ≥ 1`. -/
@[book "exr:pres-torsion-free"]
def PresTorsionFree : Prop :=
  ∀ (S : Type) (w : FreeGroup S), w ≠ 1 → ∀ n : ℕ, 0 < n → w ^ n ≠ 1

/-- Replace `sorry` by your proof. -/
theorem presTorsionFree : PresTorsionFree := by
  sorry

/-- **Exercise (the universal property fixes the free group).** Let `ι : S → G` be a map with the
universal property: for every group `K` and every map `f : S → K` there is exactly one
homomorphism `φ : G → K` with `φ ∘ ι = f`. Show that there is an isomorphism `F(S) → G` that sends
each `x ∈ S` to `ι(x)`. -/
@[book "exr:pres-universal-unique"]
def PresUniversalUnique : Prop :=
  ∀ (S G : Type) [Group G] (ι : S → G),
    (∀ (K : Type) [Group K] (f : S → K), ∃! φ : G →* K, ∀ s, φ (ι s) = f s) →
      ∃ e : FreeGroup S ≃* G, ∀ s, e (FreeGroup.of s) = ι s

/-- Replace `sorry` by your proof. -/
theorem presUniversalUnique : PresUniversalUnique := by
  sorry

/-- **Exercise (the abelianization of a free group).** Show that the abelianization `F_n / F_n'`
of `F_n` is isomorphic to `ℤ^n`, written multiplicatively. -/
@[book "exr:pres-abelianize-free"]
def PresAbelianizeFree : Prop :=
  ∀ n : ℕ, Nonempty (Group.Abelianization (FreeGroup (Fin n)) ≃* Multiplicative (Fin n → ℤ))

/-- Replace `sorry` by your proof. -/
theorem presAbelianizeFree : PresAbelianizeFree := by
  sorry

end Math3.Exercises.A3
