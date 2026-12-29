/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Order.Extension.Linear
import Math3.Core

/-!
# F8 Chapter 2: colorings of infinite graphs and extensions of orders

This module proves the first results by compactness of Chapter 2 of the volume F8.

* The theorem of de Bruijn and Erdős on colorings of a graph.
* Each partial order extends to a linear order, on a finite set and on any set.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

/-! ### Colorings -/

/-- **Theorem (De Bruijn and Erdős).** Let `k ≥ 1`, and let `G` be a graph with any set `V` of
vertices. If each finite induced subgraph of `G` has a `k`-coloring, then `G` has a `k`-coloring.

In Lean: a finite induced subgraph is `G.induce W` for a finite set `W` of vertices. The case
`k = 0` is true too. -/
@[book "thm:cpct-de-bruijn-erdos"]
theorem cpct_de_bruijn_erdos {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (h : ∀ W : Finset V, (G.induce (W : Set V)).Colorable k) : G.Colorable k := by
  refine SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom fun G' hG' => ?_
  have C := (h hG'.toFinset).some
  have hm : ∀ v : G'.verts, (v : V) ∈ ((hG'.toFinset : Finset V) : Set V) := fun v => by
    rw [hG'.coe_toFinset]
    exact v.2
  exact SimpleGraph.Coloring.mk (fun v => C ⟨v, hm v⟩) fun {v w} hvw =>
    C.valid (v := ⟨v, hm v⟩) (w := ⟨w, hm w⟩) (G'.adj_sub hvw)

/-! ### Orders -/

/-- A partial order `<` in the strict form: `x < x` is never true, and `<` is transitive. -/
structure CpctIsPartialOrder {X : Type*} (r : X → X → Prop) : Prop where
  irrefl : ∀ x, ¬r x x
  trans : ∀ x y z, r x y → r y z → r x z

/-- A linear order `<` in the strict form: a partial order in which any two different elements
are comparable. -/
structure CpctIsLinearOrder {X : Type*} (r : X → X → Prop) : Prop extends
    CpctIsPartialOrder r where
  total : ∀ x y, x ≠ y → r x y ∨ r y x

theorem CpctIsPartialOrder.asymm {X : Type*} {r : X → X → Prop} (h : CpctIsPartialOrder r)
    {x y : X} (hxy : r x y) : ¬r y x := fun hyx =>
  h.irrefl x (h.trans x y x hxy hyx)

/-- **Theorem (Extension to a linear order).** Let `<` be a partial order on a set `X`. Then
there is a linear order on `X` that extends `<`. -/
@[book "thm:cpct-order-extension"]
theorem cpct_order_extension {X : Type*} {r : X → X → Prop} (hr : CpctIsPartialOrder r) :
    ∃ s : X → X → Prop, CpctIsLinearOrder s ∧ ∀ x y, r x y → s x y := by
  have hpo : IsPartialOrder X fun x y => x = y ∨ r x y :=
    { refl := fun x => Or.inl rfl
      trans := fun x y z hxy hyz => by
        rcases hxy with rfl | hxy
        · exact hyz
        · rcases hyz with rfl | hyz
          · exact Or.inr hxy
          · exact Or.inr (hr.trans x y z hxy hyz)
      antisymm := fun x y hxy hyx => by
        rcases hxy with rfl | hxy
        · rfl
        · rcases hyx with h | hyx
          · exact h.symm
          · exact absurd hyx (hr.asymm hxy) }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder fun x y => x = y ∨ r x y
  refine ⟨fun x y => s x y ∧ x ≠ y, ⟨⟨fun x h => h.2 rfl, ?_⟩, ?_⟩, fun x y h => ?_⟩
  · rintro x y z ⟨hxy, hne⟩ ⟨hyz, _⟩
    refine ⟨hs.trans x y z hxy hyz, ?_⟩
    rintro rfl
    exact hne (hs.antisymm x y hxy hyz)
  · intro x y hne
    rcases hs.total x y with h | h
    · exact Or.inl ⟨h, hne⟩
    · exact Or.inr ⟨h, hne.symm⟩
  · refine ⟨hrs x y (Or.inr h), ?_⟩
    rintro rfl
    exact hr.irrefl x h

/-- **Lemma (The finite case).** Each partial order on a finite set extends to a linear order on
the same set.

In Lean: this is the case of a finite type of `cpct_order_extension`, whose proof in Mathlib uses
Zorn's lemma and not the finite case. -/
@[book "lem:cpct-finite-order"]
theorem cpct_finite_order {X : Type*} [Finite X] {r : X → X → Prop} (hr : CpctIsPartialOrder r) :
    ∃ s : X → X → Prop, CpctIsLinearOrder s ∧ ∀ x y, r x y → s x y :=
  cpct_order_extension hr

end Math3.F8
