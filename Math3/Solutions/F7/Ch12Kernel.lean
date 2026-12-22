/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F7.Ch12Kernel

/-!
# F7 Type Theory, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of F7 Type Theory, stated in
`Math3.Exercises.F7.Ch12Kernel`. The proof here is complete.
-/

namespace Math3.Solutions.F7

open Math3.Exercises.F7
open Math3.F7

/-- Solution of the exercise `exr:lkern-diaconescu-lean`. Let `U x` be `x = True ∨ p` and `V x` be
`x = False ∨ p`. Both are inhabited, by `True` and by `False`, so `Classical.choose` picks `u` with
`U u` and `v` with `V v`. If `p` holds, then `U` and `V` are equal by `funext` and `propext`, and
after the rewriting the two choices are the same term, so `u = v`. Now `U u` gives `u = True` or
`p`, and `V v` gives `v = False` or `p`. If `p` comes out of either, we are done. Otherwise `u =
True` and `v = False`, and then `p` is false: from `p` we would get `True = u = v = False`. The
proof uses `funext`, which comes from `Quot.sound`, and `propext` and `Classical.choice`, the three
axioms that `#print axioms` lists. -/
@[book "exr:lkern-diaconescu-lean"]
theorem lkernDiaconescuLean : LkernDiaconescuLean :=
  by
    delta LkernDiaconescuLean
    intro p
    let U (x : Prop) : Prop := x = True ∨ p
    let V (x : Prop) : Prop := x = False ∨ p
    have exU : ∃ x, U x := ⟨True, Or.inl rfl⟩
    have exV : ∃ x, V x := ⟨False, Or.inl rfl⟩
    have hu : Classical.choose exU = True ∨ p := Classical.choose_spec exU
    have hv : Classical.choose exV = False ∨ p := Classical.choose_spec exV
    have same : p → Classical.choose exU = Classical.choose exV := by
      intro hp
      have hUV : U = V := funext fun _ => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
      have key : ∀ (W₁ W₂ : Prop → Prop), W₁ = W₂ →
          ∀ (h₁ : ∃ x, W₁ x) (h₂ : ∃ x, W₂ x), Classical.choose h₁ = Classical.choose h₂ := by
        intro W₁ W₂ e
        subst e
        intro _ _
        rfl
      exact key U V hUV exU exV
    rcases hu with hT | hp
    · rcases hv with hF | hp
      · exact Or.inr fun hp => cast (hT.symm.trans ((same hp).trans hF)) trivial
      · exact Or.inl hp
    · exact Or.inl hp

end Math3.Solutions.F7
