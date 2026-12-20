/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Math3.Exercises.F4.Ch10LargeProjects

/-!
# F4 Formal Mathematics, Chapter 10: solutions

The solutions of the exercises in `Math3.Exercises.F4.Ch10LargeProjects`. Each solution is a
theorem that proves the statement of the exercise, and carries the same label of the book.
-/

namespace Math3.Solutions.F4

open Math3.Exercises.F4

/-- Solution of the exercise `exr:blue-ready-lean`. The first claim follows from the definition.
For the second, `Relation.TransGen uses` is transitive and irreflexive on a finite type, so it is
well founded, and so is `uses`. A node that is not done and minimal for `uses` is ready. -/
@[book "exr:blue-ready-lean"]
theorem blueReadyLean : BlueReadyLean := by
  refine ⟨fun _ _ _ a _ ha hb hab => ha.1 (hb.2 a hab), ?_⟩
  intro _ _ uses acyclic done h
  have : Std.Irrefl (Relation.TransGen uses) := ⟨acyclic⟩
  have wf : WellFounded uses :=
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen uses)).mono
      (fun _ _ hab => Relation.TransGen.single hab)
  obtain ⟨b, hb, hmin⟩ := wf.has_min doneᶜ h
  refine ⟨b, hb, fun a hab => ?_⟩
  by_contra ha
  exact hmin a ha hab

/-- If `a` and `b` are coprime and `a` divides `b * c`, then `a` divides `c`. -/
theorem coprime_dvd (a b c : ℤ) (hab : IsCoprime a b) (h : a ∣ b * c) : a ∣ c := by
  obtain ⟨u, v, huv⟩ := hab
  have hc : c = a * (u * c) + v * (b * c) := by linear_combination (-c) * huv
  rw [hc]
  exact dvd_add (dvd_mul_right a _) (dvd_mul_of_dvd_right h v)

/-- Solution of the exercise `exr:blue-two-nodes`. Multiply `u * a + v * b = 1` by `c` for the
first lemma. For Euclid's lemma, an irreducible `p` that does not divide `a` is coprime to it. -/
@[book "exr:blue-two-nodes"]
theorem blueTwoNodes : BlueTwoNodes := by
  refine ⟨coprime_dvd, fun p a b hp h => ?_⟩
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (coprime_dvd p a b ((Irreducible.coprime_iff_not_dvd hp).2 ha) h)

end Math3.Solutions.F4
