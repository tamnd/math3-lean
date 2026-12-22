/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch08Inductive
import Math3.Core

/-!
# F7 Type Theory, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of F7 Type Theory. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.F7.Ch08Inductive`.
-/

namespace Math3.Exercises.F7

open Math3.F7

/-- **Exercise (binary trees as a W-type).** With the binary trees `WTree α` of the section on
W-types, define `WTree.size : WTree α → Nat`, the number of nodes, by `WType.elim`. Prove
`WTree.size (WTree.node l a r) = WTree.size l + WTree.size r + 1` by `rfl`, and compute the size of
the tree `node leaf 5 (node leaf 6 leaf)`. Then read `#check @WType.equivSigma`, and prove that its
inverse sends `⟨a, f⟩` to `WType.mk a f`.

In Lean: the trees are `WTreeIndt α` of the chapter, with `WTreeIndt.leaf` and `WTreeIndt.node`. The
size is a variable `size` with the hypothesis that it is the function given by `WType.elim`, in
place of a definition. -/
@[book "exr:indt-lean-wtype"]
def IndtLeanWtype : Prop :=
  ∀ size : (α : Type) → WTreeIndt α → ℕ,
    size = (fun _ => WType.elim ℕ fun
      | ⟨none, _⟩ => 0
      | ⟨some _, f⟩ => f false + f true + 1) →
    (∀ (α : Type) (l : WTreeIndt α) (a : α) (r : WTreeIndt α),
      size α (WTreeIndt.node l a r) = size α l + size α r + 1) ∧
    size ℕ (WTreeIndt.node WTreeIndt.leaf 5 (WTreeIndt.node WTreeIndt.leaf 6 WTreeIndt.leaf)) =
      2 ∧
    ∀ {γ : Type} {β : γ → Type} (c : γ) (f : β c → WType β),
      (WType.equivSigma β).symm ⟨c, f⟩ = WType.mk c f

/-- Replace `sorry` by your proof. -/
theorem indtLeanWtype : IndtLeanWtype := by
  sorry

end Math3.Exercises.F7
