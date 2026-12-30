/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.ModelTheory.Graph
import Math3.F8.Ch09Homogeneous

/-!
# F8 Chapter 9: classes of finite graphs

This module ties Section 9.4 of the volume F8. The finite graphs without a complete subgraph on `n`
vertices form a Fraïssé class for `n ≥ 3`, and the finite forests do not have the amalgamation
property.

A graph is a structure of Mathlib's language `Language.graph` that satisfies the axioms of the
simple graphs. Such a structure is `G.structure` for one simple graph `G`, and the embeddings of
these structures are the embeddings of graphs, which keep edges and non-edges.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure CategoryTheory

universe w

/-! ### Graphs as structures -/

/-- A graph as a structure of the language of graphs. -/
def fraiGraph {V : Type w} (G : SimpleGraph V) : Bundled.{w} Language.graph.Structure :=
  ⟨V, G.structure⟩

/-- An embedding of graphs is an embedding of structures. -/
def fraiGraphEmb {V W : Type w} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    fraiGraph G ↪[Language.graph] fraiGraph H :=
  letI := G.structure
  letI := H.structure
  { toFun := f
    inj' := f.injective
    map_fun' := fun g => isEmptyElim g
    map_rel' := by
      rintro _ ⟨⟩ x
      exact f.map_adj_iff }

/-- An embedding of structures between graphs is an embedding of graphs. -/
def fraiGraphOfEmb {V W : Type w} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : fraiGraph G ↪[Language.graph] fraiGraph H) : G ↪g H where
  toFun := f
  inj' := f.injective
  map_rel_iff' := by
    intro a b
    exact f.map_rel adj ![a, b]

/-- The class of the finite graphs with the property `P`. -/
def fraiGraphClass (P : ∀ ⦃V : Type w⦄, SimpleGraph V → Prop) :
    Set (Bundled.{w} Language.graph.Structure) :=
  {A | Finite A ∧ Nonempty A ∧ ∃ G : SimpleGraph A, A = fraiGraph G ∧ P G}

/-- A finite graph with a vertex and with the property `P` is a member of the class. -/
theorem frai_graph_mem {P : ∀ ⦃V : Type w⦄, SimpleGraph V → Prop} {V : Type w} [Finite V]
    [Nonempty V] (G : SimpleGraph V) (h : P G) : fraiGraph G ∈ fraiGraphClass P :=
  ⟨‹Finite V›, ‹Nonempty V›, G, rfl, h⟩

/-- Each member of the class is a finite graph with a vertex and with the property `P`. -/
theorem frai_graph_cases {P : ∀ ⦃V : Type w⦄, SimpleGraph V → Prop}
    {A : Bundled.{w} Language.graph.Structure} (hA : A ∈ fraiGraphClass P) :
    ∃ (V : Type w) (G : SimpleGraph V), Finite V ∧ Nonempty V ∧ A = fraiGraph G ∧ P G := by
  obtain ⟨h1, h2, G, h3, h4⟩ := hA
  exact ⟨A, G, h1, h2, h3, h4⟩

/-- A structure that embeds into a graph is a graph. -/
theorem frai_graph_of_embedding {A : Bundled.{w} Language.graph.Structure} {W : Type w}
    {H : SimpleGraph W} (f : A ↪[Language.graph] fraiGraph H) :
    ∃ G : SimpleGraph A, A = fraiGraph G := by
  obtain ⟨V, S⟩ := A
  refine ⟨H.comap f, ?_⟩
  have h : S = (H.comap f).structure := by
    ext n
    · exact isEmptyElim (α := Language.graph.Functions n) ‹_›
    · rename_i r x
      cases r
      exact (f.map_rel adj x).symm
  exact congrArg (fun S => (⟨V, S⟩ : Bundled.{w} Language.graph.Structure)) h

/-! ### The free amalgam -/

/-- The set of an amalgam. Two injections of `A` into `B₁` and `B₂` go on to injections into one set
`C`, which has no other elements than the images, and the two images meet only in the image of
`A`. -/
theorem frai_amalgam_set {A B₁ B₂ : Type w} (f₁ : A ↪ B₁) (f₂ : A ↪ B₂) :
    ∃ (C : Type w) (g₁ : B₁ ↪ C) (g₂ : B₂ ↪ C), (∀ a, g₁ (f₁ a) = g₂ (f₂ a)) ∧
      (∀ c, c ∈ Set.range g₁ ∨ c ∈ Set.range g₂) ∧
      ∀ x y, g₁ x = g₂ y → ∃ a, f₁ a = x ∧ f₂ a = y := by
  classical
  let g₂ : B₂ → B₁ ⊕ {b : B₂ // ¬ ∃ a, f₂ a = b} := fun b =>
    if h : ∃ a, f₂ a = b then Sum.inl (f₁ h.choose) else Sum.inr ⟨b, h⟩
  have h1 : ∀ a, g₂ (f₂ a) = Sum.inl (f₁ a) := by
    intro a
    have h : ∃ a', f₂ a' = f₂ a := ⟨a, rfl⟩
    have h2 : g₂ (f₂ a) = Sum.inl (f₁ h.choose) := dite_eq_left h
    rw [h2, f₂.injective h.choose_spec]
  have h2 : ∀ (b) (h : ¬ ∃ a, f₂ a = b), g₂ b = Sum.inr ⟨b, h⟩ := fun b h => dite_eq_right h
  have h3 : Function.Injective g₂ := by
    intro x y hxy
    by_cases hx : ∃ a, f₂ a = x <;> by_cases hy : ∃ a, f₂ a = y
    · obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      rw [h1, h1] at hxy
      rw [f₁.injective (Sum.inl_injective hxy)]
    · obtain ⟨a, rfl⟩ := hx
      rw [h1, h2 y hy] at hxy
      cases hxy
    · obtain ⟨a, rfl⟩ := hy
      rw [h1, h2 x hx] at hxy
      cases hxy
    · rw [h2 x hx, h2 y hy] at hxy
      exact congrArg Subtype.val (Sum.inr_injective hxy)
  refine ⟨_, ⟨Sum.inl, Sum.inl_injective⟩, ⟨g₂, h3⟩, fun a => (h1 a).symm, ?_, fun x y h => ?_⟩
  · rintro (x | ⟨b, hb⟩)
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨b, h2 b hb⟩
  · change Sum.inl x = g₂ y at h
    by_cases hy : ∃ a, f₂ a = y
    · obtain ⟨a, rfl⟩ := hy
      rw [h1] at h
      exact ⟨a, (Sum.inl_injective h).symm, rfl⟩
    · rw [h2 y hy] at h
      cases h

/-- The graph `G` is a free union of the graphs `G₁` and `G₂` if both are induced subgraphs, each
vertex lies in one of them, and each edge is an edge of one of them. -/
structure FraiFreeUnion {C B₁ B₂ : Type w} (G : SimpleGraph C) (G₁ : SimpleGraph B₁)
    (G₂ : SimpleGraph B₂) (g₁ : G₁ ↪g G) (g₂ : G₂ ↪g G) : Prop where
  /-- Each vertex lies in one of the two graphs. -/
  vertex : ∀ c, c ∈ Set.range g₁ ∨ c ∈ Set.range g₂
  /-- Both ends of an edge lie in the same graph. -/
  edge : ∀ c d, G.Adj c d → (c ∈ Set.range g₁ ∧ d ∈ Set.range g₁) ∨
    (c ∈ Set.range g₂ ∧ d ∈ Set.range g₂)

/-- The free amalgam of two graphs over a common induced subgraph. -/
theorem frai_free_amalgam {A B₁ B₂ : Type w} {GA : SimpleGraph A} {G₁ : SimpleGraph B₁}
    {G₂ : SimpleGraph B₂} (f₁ : GA ↪g G₁) (f₂ : GA ↪g G₂) :
    ∃ (C : Type w) (G : SimpleGraph C) (g₁ : G₁ ↪g G) (g₂ : G₂ ↪g G),
      (∀ a, g₁ (f₁ a) = g₂ (f₂ a)) ∧ FraiFreeUnion G G₁ G₂ g₁ g₂ := by
  obtain ⟨C, g₁, g₂, h1, h2, h3⟩ := frai_amalgam_set f₁.toEmbedding f₂.toEmbedding
  have hadj : ∀ c d, (G₁.map g₁ ⊔ G₂.map g₂).Adj c d ↔
      (∃ x y, G₁.Adj x y ∧ g₁ x = c ∧ g₁ y = d) ∨ ∃ x y, G₂.Adj x y ∧ g₂ x = c ∧ g₂ y = d := by
    intro c d
    rw [SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.map_adj]
  refine ⟨C, G₁.map g₁ ⊔ G₂.map g₂, ⟨g₁, ?_⟩, ⟨g₂, ?_⟩, h1, h2, ?_⟩
  · intro x y
    rw [hadj]
    constructor
    · rintro (⟨x', y', h, hx, hy⟩ | ⟨x', y', h, hx, hy⟩)
      · rwa [← g₁.injective hx, ← g₁.injective hy]
      · obtain ⟨a, rfl, rfl⟩ := h3 _ _ hx.symm
        obtain ⟨b, rfl, rfl⟩ := h3 _ _ hy.symm
        exact f₁.map_adj_iff.2 (f₂.map_adj_iff.1 h)
    · exact fun h => Or.inl ⟨x, y, h, rfl, rfl⟩
  · intro x y
    rw [hadj]
    constructor
    · rintro (⟨x', y', h, hx, hy⟩ | ⟨x', y', h, hx, hy⟩)
      · obtain ⟨a, rfl, rfl⟩ := h3 _ _ hx
        obtain ⟨b, rfl, rfl⟩ := h3 _ _ hy
        exact f₂.map_adj_iff.2 (f₁.map_adj_iff.1 h)
      · rwa [← g₂.injective hx, ← g₂.injective hy]
    · exact fun h => Or.inr ⟨x, y, h, rfl, rfl⟩
  · intro c d h
    rcases (hadj c d).1 h with ⟨x, y, _, rfl, rfl⟩ | ⟨x, y, _, rfl, rfl⟩
    · exact Or.inl ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    · exact Or.inr ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩

/-- Let `P` be a property of graphs that passes to induced subgraphs and to free unions, and let one
finite graph with a vertex have it. Then the finite graphs with the property `P` form a Fraïssé
class. -/
theorem frai_graphClass_isClass {P : ∀ ⦃V : Type w⦄, SimpleGraph V → Prop}
    (hne : (fraiGraphClass P).Nonempty)
    (hind : ∀ ⦃V W : Type w⦄ (G : SimpleGraph V) (H : SimpleGraph W), (G ↪g H) → P H → P G)
    (hfree : ∀ ⦃C B₁ B₂ : Type w⦄ (G : SimpleGraph C) (G₁ : SimpleGraph B₁) (G₂ : SimpleGraph B₂)
      (g₁ : G₁ ↪g G) (g₂ : G₂ ↪g G), FraiFreeUnion G G₁ G₂ g₁ g₂ → P G₁ → P G₂ → P G) :
    FraiIsClass (fraiGraphClass P) := by
  have hsub : ∀ A ∈ fraiGraphClass P, ∀ B : Bundled.{w} Language.graph.Structure, Nonempty B →
      (B ↪[Language.graph] A) → B ∈ fraiGraphClass P := by
    intro A hA B hB f
    obtain ⟨V, G, hV, _, rfl, hP⟩ := frai_graph_cases hA
    have : Finite (fraiGraph G) := hV
    obtain ⟨H, hH⟩ := frai_graph_of_embedding f
    have h1 : Finite B := Finite.of_injective f f.injective
    refine ⟨h1, hB, H, hH, ?_⟩
    rw [hH] at f
    exact hind _ _ (fraiGraphOfEmb f) hP
  have hfin : ∀ {C B₁ B₂ : Type w} [Finite B₁] [Finite B₂] (g₁ : B₁ → C) (g₂ : B₂ → C),
      (∀ c, c ∈ Set.range g₁ ∨ c ∈ Set.range g₂) → Finite C := by
    intro C B₁ B₂ _ _ g₁ g₂ h
    refine Finite.of_surjective (Sum.elim g₁ g₂) fun c => ?_
    rcases h c with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr x, rfl⟩
  refine ⟨⟨hne, fun A hA => hA.2.1, fun A hA => ?_, fun A hA B hB => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have := hA.1
    exact Structure.FG.of_finite
  · exact hsub A hA B (hA.2.1.map hB.some) hB.some.symm.toEmbedding
  · -- the types are counted by the graphs on the sets with `n` elements
    let F : (Σ n : ℕ, SimpleGraph (Fin n)) → Bundled.{w} Language.graph.Structure :=
      fun p => fraiGraph (p.2.comap (ULift.down.{w} : ULift.{w} (Fin p.1) → Fin p.1))
    refine ⟨Set.range F ∩ fraiGraphClass P, Set.inter_subset_right,
      (Set.countable_range F).mono Set.inter_subset_left, fun A hA => ?_⟩
    obtain ⟨V, G, _, hV, rfl, hP⟩ := frai_graph_cases hA
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    let e' : V ≃ ULift.{w} (Fin n) := e.trans Equiv.ulift.symm
    let H : SimpleGraph (ULift.{w} (Fin n)) := (G.comap e.symm).comap ULift.down
    let i : G ≃g H := ⟨e', by
      intro a b
      change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
      rw [e.symm_apply_apply, e.symm_apply_apply]⟩
    let j : fraiGraph G ≃[Language.graph] fraiGraph H :=
      { e' with
        map_fun' := fun g => isEmptyElim g
        map_rel' := (fraiGraphEmb i.toEmbedding).map_rel' }
    exact ⟨fraiGraph H, ⟨⟨⟨n, G.comap e.symm⟩, rfl⟩,
      hsub _ hA _ (hV.map e') j.symm.toEmbedding⟩, ⟨j⟩⟩
  · rintro A hA S hS _
    exact hsub A hA _ hS S.subtype
  · intro A hA B hB
    obtain ⟨V, G₁, _, hV, rfl, h1⟩ := frai_graph_cases hA
    obtain ⟨W, G₂, _, _, rfl, h2⟩ := frai_graph_cases hB
    obtain ⟨C, G, g₁, g₂, -, h⟩ := frai_free_amalgam
      (GA := (⊥ : SimpleGraph PEmpty.{w + 1})) (G₁ := G₁) (G₂ := G₂)
      ⟨⟨PEmpty.elim, fun x => x.elim⟩, fun {x} => x.elim⟩
      ⟨⟨PEmpty.elim, fun x => x.elim⟩, fun {x} => x.elim⟩
    have := hfin g₁ g₂ h.vertex
    have := hV.map g₁
    exact ⟨_, frai_graph_mem G (hfree G G₁ G₂ g₁ g₂ h h1 h2), ⟨fraiGraphEmb g₁⟩,
      ⟨fraiGraphEmb g₂⟩⟩
  · intro A hA B₁ hB₁ B₂ hB₂ f₁ f₂
    obtain ⟨U, G₀, _, _, rfl, _⟩ := frai_graph_cases hA
    obtain ⟨V, G₁, _, hV, rfl, h1⟩ := frai_graph_cases hB₁
    obtain ⟨W, G₂, _, _, rfl, h2⟩ := frai_graph_cases hB₂
    obtain ⟨C, G, g₁, g₂, h0, h⟩ := frai_free_amalgam (fraiGraphOfEmb f₁) (fraiGraphOfEmb f₂)
    have := hfin g₁ g₂ h.vertex
    have := hV.map g₁
    exact ⟨_, frai_graph_mem G (hfree G G₁ G₂ g₁ g₂ h h1 h2), fraiGraphEmb g₁, fraiGraphEmb g₂,
      Embedding.ext h0⟩

/-! ### Graphs without a complete part -/

/-- A free union of two graphs without a complete subgraph on `n` vertices has none either. -/
theorem frai_cliqueFree_freeUnion {C B₁ B₂ : Type w} {G : SimpleGraph C} {G₁ : SimpleGraph B₁}
    {G₂ : SimpleGraph B₂} {g₁ : G₁ ↪g G} {g₂ : G₂ ↪g G} (h : FraiFreeUnion G G₁ G₂ g₁ g₂) {n : ℕ}
    (h1 : G₁.CliqueFree n) (h2 : G₂.CliqueFree n) : G.CliqueFree n := by
  have key : ∀ {B : Type w} {H : SimpleGraph B} (g : H ↪g G), H.CliqueFree n →
      ∀ c : (SimpleGraph.completeGraph (Fin n)).Copy G, ¬ ∀ i, c i ∈ Set.range g := by
    intro B H g hH c hc
    choose d hd using hc
    refine (SimpleGraph.not_cliqueFree_iff_top_isContained n).2 ⟨⟨⟨d, ?_⟩, ?_⟩⟩ hH
    · intro i j hij
      rw [← g.map_adj_iff, hd, hd]
      exact c.toHom.map_adj hij
    · intro i j hij
      apply c.injective
      change c i = c j
      rw [← hd i, ← hd j]
      exact congrArg g hij
  by_contra hG
  obtain ⟨c⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained n).1 hG
  obtain ⟨i, hi⟩ := not_forall.1 (key g₁ h1 c)
  obtain ⟨j, hj⟩ := not_forall.1 (key g₂ h2 c)
  have hij : i ≠ j := by
    rintro rfl
    exact (h.vertex (c i)).elim hi hj
  rcases h.edge _ _ (c.toHom.map_adj ((SimpleGraph.top_adj i j).2 hij)) with h3 | h3
  · exact hi h3.1
  · exact hj h3.2

/-- **Proposition (Graphs without a complete part).** Let `n ≥ 3`. The finite graphs that contain no
complete subgraph on `n` vertices form a Fraïssé class.

In Lean: `G.CliqueFree n` says that `G` has no complete subgraph on `n` vertices. -/
@[book "prop:frai-henson"]
theorem frai_henson {n : ℕ} (hn : 3 ≤ n) :
    FraiIsClass (fraiGraphClass.{w} fun _ G => G.CliqueFree n) := by
  refine frai_graphClass_isClass ?_ (fun V W G H f hH => ?_)
    fun C B₁ B₂ G G₁ G₂ g₁ g₂ h => frai_cliqueFree_freeUnion h
  · refine ⟨_, frai_graph_mem (⊥ : SimpleGraph PUnit.{w + 1}) ?_⟩
    exact SimpleGraph.cliqueFree_bot (by omega)
  · exact hH.comap ⟨f.toCopy⟩

/-! ### Forests -/

/-- **Proposition (Forests do not amalgamate).** The class of finite forests, with induced subgraphs
as substructures, does not have the amalgamation property.

In Lean: a forest is a graph `G` with `G.IsAcyclic`. -/
@[book "prop:frai-forests"]
theorem frai_forests : ¬ FraiAmalgamation (fraiGraphClass.{0} fun _ G => G.IsAcyclic) := by
  intro h
  let f₁ : (⊥ : SimpleGraph (Fin 2)) ↪g SimpleGraph.pathGraph 3 :=
    ⟨⟨![0, 2], by decide⟩, by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [SimpleGraph.pathGraph_adj]⟩
  let f₂ : (⊥ : SimpleGraph (Fin 2)) ↪g SimpleGraph.pathGraph 4 :=
    ⟨⟨![0, 3], by decide⟩, by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [SimpleGraph.pathGraph_adj]⟩
  obtain ⟨C, hC, g₁, g₂, hg⟩ := h _ (frai_graph_mem ⊥ SimpleGraph.isAcyclic_bot)
    _ (frai_graph_mem _ (SimpleGraph.isAcyclic_pathGraph 3))
    _ (frai_graph_mem _ (SimpleGraph.isAcyclic_pathGraph 4)) (fraiGraphEmb f₁) (fraiGraphEmb f₂)
  obtain ⟨V, H, _, _, rfl, hH⟩ := frai_graph_cases hC
  let e₁ : SimpleGraph.pathGraph 3 ↪g H := fraiGraphOfEmb g₁
  let e₂ : SimpleGraph.pathGraph 4 ↪g H := fraiGraphOfEmb g₂
  have h0 : e₂ 0 = e₁ 0 := (DFunLike.congr_fun hg (0 : Fin 2)).symm
  have h3 : e₂ 3 = e₁ 2 := (DFunLike.congr_fun hg (1 : Fin 2)).symm
  have a₁ : ∀ i j : Fin 3, i.val + 1 = j.val → H.Adj (e₁ i) (e₁ j) := fun i j hij =>
    e₁.map_adj_iff.2 (SimpleGraph.pathGraph_adj.2 (Or.inl hij))
  have a₂ : ∀ i j : Fin 4, i.val + 1 = j.val → H.Adj (e₂ i) (e₂ j) := fun i j hij =>
    e₂.map_adj_iff.2 (SimpleGraph.pathGraph_adj.2 (Or.inl hij))
  let w₁ : H.Walk (e₁ 0) (e₁ 2) := .cons (a₁ 0 1 rfl) (.cons (a₁ 1 2 rfl) .nil)
  let w₂ : H.Walk (e₂ 0) (e₂ 3) :=
    .cons (a₂ 0 1 rfl) (.cons (a₂ 1 2 rfl) (.cons (a₂ 2 3 rfl) .nil))
  have p₁ : w₁.IsPath := by
    simp [w₁, SimpleGraph.Walk.isPath_def, e₁.injective.eq_iff]
  have p₂ : w₂.IsPath := by
    simp [w₂, SimpleGraph.Walk.isPath_def, e₂.injective.eq_iff]
  have hu := (hH.subsingleton_path _ _).elim ⟨w₁, p₁⟩ ⟨w₂.copy h0 h3, by simpa using p₂⟩
  have hl := congrArg (fun p : H.Path (e₁ 0) (e₁ 2) => p.1.length) hu
  simp [w₁, w₂] at hl

end Math3.F8
