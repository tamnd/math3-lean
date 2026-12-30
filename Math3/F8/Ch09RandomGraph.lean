/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.ModelTheory.Graph
import Math3.F8.Ch09Henson
import Math3.F8.Ch09Theory

/-!
# F8 Chapter 9: the random graph

This module ties Section 9.6 of the volume F8. The random graph is the countable graph with the
extension property. It is unique, it is the Fraïssé limit of the finite graphs, and its theory has
the extension axioms.

The proofs use that a graph has the extension property if and only if its structure is a model of
the theory `T_K` of the class `K` of all finite graphs.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure CategoryTheory

universe w w'

/-! ### The extension axioms -/

/-- The variable for `z` in the formulas below. -/
abbrev fraiNew (ι : Type*) : Language.graph.Term (ι ⊕ Unit) := Term.var (Sum.inr ())

/-- The formula for "`z ≠ u_i` and `z` is joined to `u_i`, and `z ≠ v_j` and `z` is not joined to
`v_j`, for all `i` and `j`". -/
noncomputable def fraiWitness (k l : ℕ) : Language.graph.Formula ((Fin k ⊕ Fin l) ⊕ Unit) :=
  (Formula.iInf fun i : Fin k =>
    ((fraiNew _).equal (Term.var (Sum.inl (Sum.inl i)))).not ⊓
      adj.formula₂ (fraiNew _) (Term.var (Sum.inl (Sum.inl i)))) ⊓
  Formula.iInf fun j : Fin l =>
    ((fraiNew _).equal (Term.var (Sum.inl (Sum.inr j)))).not ⊓
      (adj.formula₂ (fraiNew _) (Term.var (Sum.inl (Sum.inr j)))).not

/-- The formula that says that the variables are different. -/
noncomputable def fraiAllDistinct (ι : Type*) [Finite ι] : Language.graph.Formula ι :=
  Formula.iInf fun p : {p : ι × ι // p.1 ≠ p.2} =>
    ((Term.var p.1.1).equal (Term.var p.1.2)).not

/-- The extension axiom for `k` and `l`. -/
noncomputable def fraiExtensionAxiom (k l : ℕ) : Language.graph.Sentence :=
  Formula.iAlls (Fin k ⊕ Fin l)
    (((fraiAllDistinct (Fin k ⊕ Fin l)).imp (Formula.iExs Unit (fraiWitness k l))).relabel Sum.inr)

/-- **Definition (Extension property of a graph).** The extension axiom for `k` and `l` says that
for all different `u_1, ..., u_k, v_1, ..., v_l` there is a `z` that is different from all of them,
is joined to each `u_i` and is joined to no `v_j`. A graph has the extension property if it
satisfies the extension axioms for all `k` and `l`. In other words, for any disjoint finite sets `U`
and `V` of vertices there is a vertex `z ∉ U ∪ V` joined to each vertex of `U` and to no vertex of
`V`.

In Lean: the axiom is the sentence `fraiExtensionAxiom k l`, and `frai_extensionProperty_iff` proves
the form with the sets `U` and `V`. -/
@[book "def:frai-extension-property"]
def FraiExtensionProperty {V : Type w} (G : SimpleGraph V) : Prop :=
  letI := G.structure
  ∀ k l : ℕ, V ⊨ fraiExtensionAxiom k l

/-- The meaning of an extension axiom. -/
theorem frai_extensionAxiom_realize {V : Type w} (G : SimpleGraph V) (k l : ℕ) :
    (letI := G.structure; V ⊨ fraiExtensionAxiom k l) ↔
      ∀ a : Fin k ⊕ Fin l → V, Function.Injective a → ∃ z,
        (∀ i, z ≠ a (Sum.inl i) ∧ G.Adj z (a (Sum.inl i))) ∧
          ∀ j, z ≠ a (Sum.inr j) ∧ ¬ G.Adj z (a (Sum.inr j)) := by
  let := G.structure
  refine Formula.realize_iAlls.trans (forall_congr' fun a => ?_)
  refine Formula.realize_relabel.trans (Formula.realize_imp.trans (imp_congr ?_ ?_))
  · rw [fraiAllDistinct, Formula.realize_iInf]
    constructor
    · intro h i j hij
      by_contra hne
      exact Formula.realize_not.1 (h ⟨(i, j), hne⟩) (Formula.realize_equal.2 hij)
    · exact fun h p => Formula.realize_not.2 fun h1 => p.2 (h (Formula.realize_equal.1 h1))
  · refine Formula.realize_iExs.trans ?_
    have key : ∀ z : Unit → V, (fraiWitness k l).Realize (Sum.elim (a ∘ id) z) ↔
        (∀ i, z () ≠ a (Sum.inl i) ∧ G.Adj (z ()) (a (Sum.inl i))) ∧
          ∀ j, z () ≠ a (Sum.inr j) ∧ ¬ G.Adj (z ()) (a (Sum.inr j)) := by
      intro z
      rw [fraiWitness, Formula.realize_inf, Formula.realize_iInf, Formula.realize_iInf]
      refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
      · rw [Formula.realize_inf, Formula.realize_not, Formula.realize_equal, Formula.realize_rel₂]
        exact Iff.rfl
      · rw [Formula.realize_inf, Formula.realize_not, Formula.realize_not, Formula.realize_equal,
          Formula.realize_rel₂]
        exact Iff.rfl
    exact ⟨fun ⟨z, hz⟩ => ⟨z (), (key z).1 hz⟩, fun ⟨z, hz⟩ => ⟨fun _ => z, (key fun _ => z).2 hz⟩⟩

/-- The extension property with finite sets `U` and `W`. -/
theorem frai_extensionProperty_iff {V : Type w} (G : SimpleGraph V) :
    FraiExtensionProperty G ↔ ∀ U W : Finset V, Disjoint U W →
      ∃ z, z ∉ U ∧ z ∉ W ∧ (∀ u ∈ U, G.Adj z u) ∧ ∀ v ∈ W, ¬ G.Adj z v := by
  classical
  constructor
  · intro h U W hUW
    let a : Fin U.card ⊕ Fin W.card → V :=
      Sum.elim (fun i => (U.equivFin.symm i : V)) fun j => (W.equivFin.symm j : V)
    have ha : Function.Injective a := by
      refine Function.Injective.sumElim (Subtype.val_injective.comp (Equiv.injective _))
        (Subtype.val_injective.comp (Equiv.injective _)) fun i j hij => ?_
      exact Finset.disjoint_left.1 hUW (U.equivFin.symm i).2 (hij ▸ (W.equivFin.symm j).2)
    obtain ⟨z, h1, h2⟩ := (frai_extensionAxiom_realize G _ _).1 (h _ _) a ha
    have hU : ∀ u ∈ U, z ≠ u ∧ G.Adj z u := fun u hu => by
      have h3 := h1 (U.equivFin ⟨u, hu⟩)
      simpa [a] using h3
    have hW : ∀ v ∈ W, z ≠ v ∧ ¬ G.Adj z v := fun v hv => by
      have h3 := h2 (W.equivFin ⟨v, hv⟩)
      simpa [a] using h3
    exact ⟨z, fun hz => (hU z hz).1 rfl, fun hz => (hW z hz).1 rfl, fun u hu => (hU u hu).2,
      fun v hv => (hW v hv).2⟩
  · intro h k l
    refine (frai_extensionAxiom_realize G k l).2 fun a ha => ?_
    obtain ⟨z, h1, h2, h3, h4⟩ := h (Finset.univ.image (a ∘ Sum.inl))
      (Finset.univ.image (a ∘ Sum.inr)) (by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hx'
        exact Sum.inr_ne_inl (ha hj))
    have hU : ∀ i, a (Sum.inl i) ∈ Finset.univ.image (a ∘ Sum.inl) := fun i =>
      Finset.mem_image_of_mem (a ∘ Sum.inl) (Finset.mem_univ i)
    have hW : ∀ j, a (Sum.inr j) ∈ Finset.univ.image (a ∘ Sum.inr) := fun j =>
      Finset.mem_image_of_mem (a ∘ Sum.inr) (Finset.mem_univ j)
    exact ⟨z, fun i => ⟨fun hz => h1 (hz ▸ hU i), h3 _ (hU i)⟩,
      fun j => ⟨fun hz => h2 (hz ▸ hW j), h4 _ (hW j)⟩⟩

/-- An isomorphism of graphs keeps the extension property. -/
theorem frai_extensionProperty_iso {V : Type w} {W : Type w'} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (h : FraiExtensionProperty G) : FraiExtensionProperty H := by
  classical
  rw [frai_extensionProperty_iff] at h ⊢
  intro U W' hUW
  have hsub : ∀ (U : Finset W) (x : V), x ∈ U.map e.symm.toEquiv.toEmbedding ↔ e x ∈ U := by
    intro U x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change e (e.symm y) ∈ U
      rwa [e.apply_symm_apply]
    · exact fun hx => ⟨e x, hx, e.symm_apply_apply x⟩
  obtain ⟨z, h1, h2, h3, h4⟩ := h (U.map e.symm.toEquiv.toEmbedding)
    (W'.map e.symm.toEquiv.toEmbedding) ((Finset.disjoint_map _).2 hUW)
  have hz : ∀ y, H.Adj (e z) y ↔ G.Adj z (e.symm y) := by
    intro y
    rw [← e.map_adj_iff, e.apply_symm_apply]
  refine ⟨e z, fun hy => h1 ((hsub U z).2 hy), fun hy => h2 ((hsub W' z).2 hy), fun u hu => ?_,
    fun v hv => ?_⟩
  · refine (hz u).2 (h3 _ ((hsub U _).2 ?_))
    rwa [e.apply_symm_apply]
  · refine fun h5 => h4 _ ((hsub W' _).2 ?_) ((hz v).1 h5)
    rwa [e.apply_symm_apply]

/-! ### The class of the finite graphs -/

/-- The class of all finite graphs with a vertex. -/
abbrev fraiAllGraphs : Set (Bundled.{w} Language.graph.Structure) := fraiGraphClass fun _ _ => True

/-- The finite graphs form a Fraïssé class. -/
theorem frai_allGraphs_isClass : FraiIsClass fraiAllGraphs.{w} :=
  frai_graphClass_isClass ⟨_, frai_graph_mem (⊥ : SimpleGraph PUnit.{w + 1}) trivial⟩
    (fun _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ _ _ _ _ _ => trivial

/-- The language of graphs has one relation. -/
instance frai_graph_relations_finite : Finite (Σ m, Language.graph.Relations m) := by
  refine Finite.of_surjective (fun _ : Unit => ⟨2, adj⟩) ?_
  rintro ⟨_, ⟨⟩⟩
  exact ⟨(), rfl⟩

/-- The structure of a family in a graph is the structure of a graph on the indices. -/
theorem frai_pull_graph {V : Type w} (G : SimpleGraph V) {ι : Type*} (a : ι → V) :
    @fraiPull Language.graph _ ι V G.structure a = (G.comap a).structure := by
  let := G.structure
  let := (G.comap a).structure
  refine frai_pull_eq.2 fun r x => ?_
  cases r
  exact Iff.rfl

/-- A graph is fixed by its structure. -/
theorem frai_structure_injective {V : Type w} {G H : SimpleGraph V}
    (h : G.structure = H.structure) : G = H := by
  ext a b
  exact iff_of_eq (congrArg (fun S : Language.graph.Structure V => @RelMap _ _ S 2 adj ![a, b]) h)

/-- The members of the class on `Fin n` are the graphs on `Fin n`. -/
theorem frai_on_graph {n : ℕ} (hn : 1 ≤ n) {S : Language.graph.Structure (Fin n)} :
    S ∈ fraiOn fraiAllGraphs.{w} n ↔ ∃ H : SimpleGraph (Fin n), S = H.structure := by
  constructor
  · rintro ⟨D, hD, e, rfl⟩
    obtain ⟨V, G, _, _, rfl, _⟩ := frai_graph_cases hD
    exact ⟨G.comap e, frai_pull_graph G e⟩
  · rintro ⟨H, rfl⟩
    have : Nonempty (ULift.{w} (Fin n)) := ⟨ULift.up ⟨0, hn⟩⟩
    exact ⟨_, frai_graph_mem (H.comap (ULift.down : ULift.{w} (Fin n) → Fin n)) trivial,
      Equiv.ulift.symm, (frai_pull_graph (H.comap ULift.down) _).symm⟩

/-- The graph on `V` with one new vertex that is joined to the vertices in `U`. -/
def fraiAddVertex {V : Type w} (G : SimpleGraph V) (U : Set V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | some x, none => x ∈ U
    | none, some y => y ∈ U
    | none, none => False
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact G.loopless.irrefl x h⟩

/-- A graph has the extension property if and only if its structure is a model of `T_K` that is not
empty. -/
theorem frai_extensionProperty_model {V : Type w'} (G : SimpleGraph V) :
    FraiExtensionProperty G ↔
      Nonempty V ∧ (letI := G.structure; FraiModel fraiAllGraphs.{w} V) := by
  classical
  let := G.structure
  rw [frai_extensionProperty_iff]
  constructor
  · intro h
    obtain ⟨z, -⟩ := h ∅ ∅ (Finset.disjoint_empty_left _)
    refine ⟨⟨z⟩, fun n hn a _ => (frai_on_graph hn).2 ⟨_, frai_pull_graph G a⟩, ?_⟩
    intro n hn a ha B hB hBa
    obtain ⟨H, rfl⟩ := (frai_on_graph (by omega)).1 hB
    have hBa' : ∀ i j, H.Adj (Fin.castSucc i) (Fin.castSucc j) ↔ G.Adj (a i) (a j) := by
      intro i j
      have h1 : (H.comap Fin.castSucc).structure = (G.comap a).structure :=
        (frai_pull_graph H _).symm.trans (hBa.trans (frai_pull_graph G a))
      have h2 := congrArg (fun K : SimpleGraph (Fin n) => K.Adj i j) (frai_structure_injective h1)
      exact iff_of_eq h2
    obtain ⟨y, h1, h2, h3, h4⟩ := h
      ((Finset.univ.filter fun i => H.Adj (Fin.last n) (Fin.castSucc i)).image a)
      ((Finset.univ.filter fun i => ¬ H.Adj (Fin.last n) (Fin.castSucc i)).image a) (by
        rw [Finset.disjoint_image ha]
        exact Finset.disjoint_filter_filter_not _ _ _)
    have hy : ∀ i, G.Adj y (a i) ↔ H.Adj (Fin.last n) (Fin.castSucc i) := by
      intro i
      by_cases hi : H.Adj (Fin.last n) (Fin.castSucc i)
      · exact iff_of_true (h3 _ (Finset.mem_image_of_mem a (Finset.mem_filter.2
          ⟨Finset.mem_univ i, hi⟩))) hi
      · exact iff_of_false (h4 _ (Finset.mem_image_of_mem a (Finset.mem_filter.2
          ⟨Finset.mem_univ i, hi⟩))) hi
    have hya : y ∉ Set.range a := by
      rintro ⟨i, rfl⟩
      by_cases hi : H.Adj (Fin.last n) (Fin.castSucc i)
      · exact h1 (Finset.mem_image_of_mem a (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))
      · exact h2 (Finset.mem_image_of_mem a (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))
    refine ⟨y, Fin.snoc_injective_iff.2 ⟨ha, hya⟩, (frai_pull_graph G _).trans ?_⟩
    refine congrArg SimpleGraph.structure (SimpleGraph.ext (funext fun i => funext fun j => ?_))
    refine propext ?_
    change G.Adj ((Fin.snoc a y : Fin (n + 1) → V) i) ((Fin.snoc a y : Fin (n + 1) → V) j) ↔ _
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · exact iff_of_false (G.loopless.irrefl _) (H.loopless.irrefl _)
    · rw [Fin.snoc_last, Fin.snoc_castSucc]
      exact hy j
    · rw [Fin.snoc_last, Fin.snoc_castSucc, G.adj_comm, H.adj_comm]
      exact hy i
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact (hBa' i j).symm
  · rintro ⟨⟨c⟩, h⟩ U W hUW
    rcases Nat.eq_zero_or_pos (U ∪ W).card with h0 | hn
    · have h1 := Finset.card_eq_zero.1 h0
      rw [Finset.union_eq_empty] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨c, Finset.notMem_empty c, Finset.notMem_empty c, fun _ hu =>
        absurd hu (Finset.notMem_empty _), fun _ hv => absurd hv (Finset.notMem_empty _)⟩
    · let a : Fin (U ∪ W).card → V := fun i => ((U ∪ W).equivFin.symm i : V)
      have ha : Function.Injective a := Subtype.val_injective.comp (Equiv.injective _)
      have hs : ∀ x ∈ U ∪ W, ∃ i, a i = x := fun x hx =>
        ⟨(U ∪ W).equivFin ⟨x, hx⟩, congrArg Subtype.val (Equiv.symm_apply_apply _ _)⟩
      let q : Fin ((U ∪ W).card + 1) → Option V := Fin.snoc (some ∘ a) none
      have hq : ∀ i, q (Fin.castSucc i) = some (a i) := fun i =>
        Fin.snoc_castSucc (α := fun _ => Option V) none (some ∘ a) i
      have hq' : q (Fin.last _) = none := Fin.snoc_last (α := fun _ => Option V) none (some ∘ a)
      let H := (fraiAddVertex G (U : Set V)).comap q
      obtain ⟨y, hy, hyH⟩ := h.ext _ hn a ha H.structure ((frai_on_graph (by omega)).2 ⟨H, rfl⟩) (by
        rw [frai_pull_graph, frai_pull_graph]
        refine congrArg SimpleGraph.structure (SimpleGraph.ext (funext fun i => funext fun j => ?_))
        change (fraiAddVertex G (U : Set V)).Adj (q (Fin.castSucc i)) (q (Fin.castSucc j)) = _
        rw [hq, hq]
        rfl)
      rw [frai_pull_graph] at hyH
      have h1 : ∀ i, G.Adj y (a i) ↔ a i ∈ U := by
        intro i
        have h2 := congrArg (fun K : SimpleGraph _ => K.Adj (Fin.last _) (Fin.castSucc i))
          (frai_structure_injective hyH)
        change G.Adj ((Fin.snoc a y : Fin _ → V) (Fin.last _))
          ((Fin.snoc a y : Fin _ → V) (Fin.castSucc i)) =
          (fraiAddVertex G (U : Set V)).Adj (q (Fin.last _)) (q (Fin.castSucc i)) at h2
        rw [Fin.snoc_last, Fin.snoc_castSucc, hq, hq'] at h2
        exact iff_of_eq h2
      have h2 := (Fin.snoc_injective_iff.1 hy).2
      refine ⟨y, fun hz => h2 (hs y (Finset.mem_union_left _ hz)),
        fun hz => h2 (hs y (Finset.mem_union_right _ hz)), fun u hu => ?_, fun v hv => ?_⟩
      · obtain ⟨i, rfl⟩ := hs u (Finset.mem_union_left _ hu)
        exact (h1 i).2 hu
      · obtain ⟨i, rfl⟩ := hs v (Finset.mem_union_right _ hv)
        exact fun h3 => Finset.disjoint_left.1 hUW ((h1 i).1 h3) hv

/-- A countable graph has the extension property if and only if it is the Fraïssé limit of the
finite graphs. -/
theorem frai_extensionProperty_limit {V : Type w} [Countable V] (G : SimpleGraph V) :
    FraiExtensionProperty G ↔ FraiIsLimit fraiAllGraphs (fraiGraph G) := by
  let S := G.structure
  have hK := frai_allGraphs_isClass.{w}
  rw [frai_extensionProperty_model.{w} G]
  constructor
  · rintro ⟨hV, h⟩
    obtain ⟨M, hM⟩ := frai_exists_limit hK
    obtain ⟨h1, h2⟩ := ((frai_theory hK hM).1 V).1 (frai_theory_model.2 h)
    exact ⟨hV, ‹Countable V›, (frai_extension_homogeneous V).1.2 (h1.symm ▸ h2), h1⟩
  · intro h
    have hV : Nonempty V := h.nonempty
    refine ⟨hV, frai_theory_model.1 (((frai_theory hK h).1 V).2 ⟨h.age, ?_⟩)⟩
    have h1 := (frai_extension_homogeneous V).1.1 h.ultrahomogeneous
    have h2 : fraiAge Language.graph V = fraiAllGraphs := h.age
    exact (congrArg (fun K => FraiExtends K V) h2).mp h1

/-- An isomorphism of structures between graphs is an isomorphism of graphs. -/
def fraiGraphIso {V W : Type w} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : fraiGraph G ≃[Language.graph] fraiGraph H) : G ≃g H where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    exact e.map_rel adj ![a, b]

/-- Two countable graphs with the extension property are isomorphic. -/
theorem frai_extensionProperty_unique {V : Type w} {W : Type w'} [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : FraiExtensionProperty G)
    (hH : FraiExtensionProperty H) : Nonempty (G ≃g H) := by
  let G' : SimpleGraph (ULift.{w'} V) := G.comap ULift.down
  let H' : SimpleGraph (ULift.{w} W) := H.comap ULift.down
  let i : G' ≃g G := ⟨Equiv.ulift, Iff.rfl⟩
  let j : H' ≃g H := ⟨Equiv.ulift, Iff.rfl⟩
  have h1 := (frai_extensionProperty_limit G').1 (frai_extensionProperty_iso i.symm hG)
  have h2 := (frai_extensionProperty_limit H').1 (frai_extensionProperty_iso j.symm hH)
  obtain ⟨e⟩ := (frai_fraisse.1 _ frai_allGraphs_isClass).2 _ _ h1 h2
  exact ⟨i.symm.trans ((fraiGraphIso e).trans j)⟩

/-! ### The digits graph -/

/-- The digits graph: `i < j` are joined if the binary digit of `j` at the place `2 ^ i` is `1`. -/
def fraiDigits : SimpleGraph ℕ where
  Adj i j := (i < j ∧ j.testBit i) ∨ (j < i ∧ i.testBit j)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => h.elim (fun h => lt_irrefl i h.1) fun h => lt_irrefl i h.1⟩

/-- The digits graph has the extension property. -/
theorem frai_digits_extension : FraiExtensionProperty fraiDigits := by
  classical
  rw [frai_extensionProperty_iff]
  intro U W hUW
  obtain ⟨m, hm⟩ : ∃ m, ∀ x ∈ U ∪ W, x < m :=
    ⟨(U ∪ W).sup id + 1, fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)⟩
  let z := Nat.ofBits fun i : Fin (m + 1) => decide ((i : ℕ) = m ∨ (i : ℕ) ∈ U)
  have hz : ∀ i, i < m + 1 → z.testBit i = decide (i = m ∨ i ∈ U) := fun i hi =>
    Nat.testBit_ofBits_lt _ i hi
  have hlt : ∀ x ∈ U ∪ W, x < z := by
    intro x hx
    have h1 : z ≥ 2 ^ m := Nat.ge_two_pow_of_testBit (by rw [hz m (by omega)]; simp)
    exact (hm x hx).trans (Nat.lt_two_pow_self.trans_le h1)
  have hadj : ∀ x ∈ U ∪ W, fraiDigits.Adj z x ↔ x ∈ U := by
    intro x hx
    have h1 := hlt x hx
    have h2 := hm x hx
    change (z < x ∧ x.testBit z) ∨ (x < z ∧ z.testBit x) ↔ _
    rw [hz x (by omega)]
    constructor
    · rintro (h | ⟨-, h⟩)
      · omega
      · exact (of_decide_eq_true h).resolve_left h2.ne
    · exact fun h => Or.inr ⟨h1, decide_eq_true (Or.inr h)⟩
  refine ⟨z, fun h => lt_irrefl z (hlt z (Finset.mem_union_left _ h)),
    fun h => lt_irrefl z (hlt z (Finset.mem_union_right _ h)),
    fun u hu => (hadj u (Finset.mem_union_left _ hu)).2 hu, fun v hv h => ?_⟩
  exact Finset.disjoint_left.1 hUW ((hadj v (Finset.mem_union_right _ hv)).1 h) hv

/-- **Proposition (The digits graph is the random graph).** Let the vertices be the natural numbers,
and join `i < j` if the binary digit of `j` at the place `2 ^ i` is `1`. This graph has the
extension property, so it is isomorphic to the random graph.

In Lean: the graph is `fraiDigits`, and the random graph is any countable graph with the extension
property. -/
@[book "prop:frai-digits"]
theorem frai_digits : FraiExtensionProperty fraiDigits ∧
    ∀ {V : Type w} [Countable V] (R : SimpleGraph V), FraiExtensionProperty R →
      Nonempty (fraiDigits ≃g R) :=
  ⟨frai_digits_extension, fun _ hR => frai_extensionProperty_unique frai_digits_extension hR⟩

/-! ### The theory of the random graph -/

/-- The axioms of graphs and the extension axioms. -/
noncomputable def fraiRandomTheory : Language.graph.Theory :=
  Theory.simpleGraph ∪ Set.range fun p : ℕ × ℕ => fraiExtensionAxiom p.1 p.2

/-- A graph is a model of the theory if and only if it has the extension property. -/
theorem frai_randomTheory_graph {V : Type w} (G : SimpleGraph V) :
    (letI := G.structure; V ⊨ fraiRandomTheory) ↔ FraiExtensionProperty G := by
  let := G.structure
  rw [fraiRandomTheory, Theory.model_union_iff]
  constructor
  · rintro ⟨-, h⟩ k l
    exact Theory.realize_sentence_of_mem
      (Set.range fun p : ℕ × ℕ => fraiExtensionAxiom p.1 p.2) ⟨(k, l), rfl⟩
  · refine fun h => ⟨inferInstance, Theory.model_iff _ |>.2 ?_⟩
    rintro _ ⟨p, rfl⟩
    exact h p.1 p.2

/-- The models of the theory are the models of `T_K` that are not empty. -/
theorem frai_randomTheory_model {N : Type w'} [Language.graph.Structure N] :
    N ⊨ fraiRandomTheory ↔ Nonempty N ∧ N ⊨ fraiTheory fraiAllGraphs.{w} := by
  have key : ∀ (S : Language.graph.Structure N) (G : SimpleGraph N), G.structure = S →
      (N ⊨ fraiRandomTheory ↔ Nonempty N ∧ N ⊨ fraiTheory fraiAllGraphs.{w}) := by
    rintro S G rfl
    let := G.structure
    exact (frai_randomTheory_graph G).trans ((frai_extensionProperty_model.{w} G).trans
      (and_congr_right fun _ => frai_theory_model.symm))
  constructor
  · intro h
    have h1 : N ⊨ Theory.simpleGraph := h.mono Set.subset_union_left
    exact (key _ (simpleGraphOfStructure N) (structure_simpleGraphOfStructure)).1 h
  · intro h
    have h1 := frai_theory_model.1 h.2
    have hirr : ∀ x : N, ¬ RelMap adj ![x, x] := by
      intro x hx
      obtain ⟨H, hH⟩ := (frai_on_graph le_rfl).1
        (h1.age 1 le_rfl (fun _ => x) fun i j _ => Subsingleton.elim i j)
      refine H.loopless.irrefl 0 ((frai_pull_eq.1 hH adj ![0, 0]).1 ?_)
      convert hx using 1
      funext i
      fin_cases i <;> rfl
    have hsymm : ∀ x y : N, RelMap adj ![x, y] → RelMap adj ![y, x] := by
      intro x y hxy
      have hne : x ≠ y := by
        rintro rfl
        exact hirr x hxy
      obtain ⟨H, hH⟩ := (frai_on_graph (by omega)).1 (h1.age 2 (by omega) ![x, y] (by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hne
        · exact absurd hij.symm hne
        · rfl))
      have h2 : ∀ i j : Fin 2, RelMap adj ![(![x, y] : Fin 2 → N) i, (![x, y] : Fin 2 → N) j] ↔
          H.Adj i j := by
        intro i j
        refine Iff.trans (iff_of_eq (congrArg _ ?_)) (frai_pull_eq.1 hH adj ![i, j])
        funext m
        fin_cases m <;> rfl
      exact (h2 1 0).2 ((h2 0 1).1 hxy).symm
    have h2 : N ⊨ Theory.simpleGraph := Theory.simpleGraph_model_iff.2 ⟨⟨hirr⟩, ⟨hsymm⟩⟩
    exact (key _ (simpleGraphOfStructure N) (structure_simpleGraphOfStructure)).2 h

/-- **Theorem (The random graph).**

1. There is a countable graph with the extension property, and any two such graphs are isomorphic.
2. A countable graph has the extension property if and only if it is the Fraïssé limit of the class
   of finite graphs. So the random graph `R` is ultrahomogeneous.
3. Each countable graph is isomorphic to an induced subgraph of `R`.
4. The axioms of graphs and the extension axioms form a complete theory. It eliminates quantifiers,
   and its countable models are the copies of `R`.

In Lean: the graph of part 1 has the vertices `ℕ`. An embedding `H ↪g R` is an isomorphism of `H`
onto an induced subgraph. The theory is `fraiRandomTheory`, and elimination of quantifiers says that
each formula in the variables `x_1, ..., x_n` is equivalent modulo the theory to a formula in these
variables without quantifiers. -/
@[book "thm:frai-random-graph"]
theorem frai_random_graph :
    ((∃ G : SimpleGraph ℕ, FraiExtensionProperty G) ∧
      ∀ {V : Type w} {W : Type w'} [Countable V] [Countable W] (G : SimpleGraph V)
        (H : SimpleGraph W), FraiExtensionProperty G → FraiExtensionProperty H →
          Nonempty (G ≃g H)) ∧
    (∀ {V : Type w} [Countable V] (R : SimpleGraph V),
      (FraiExtensionProperty R ↔ FraiIsLimit fraiAllGraphs (fraiGraph R)) ∧
      (FraiExtensionProperty R → Language.graph.IsUltrahomogeneous (fraiGraph R))) ∧
    (∀ {V W : Type w} [Countable V] [Countable W] (R : SimpleGraph V) (H : SimpleGraph W),
      FraiExtensionProperty R → Nonempty (H ↪g R)) ∧
    fraiRandomTheory.IsComplete ∧
    (∀ (n : ℕ) (φ : Language.graph.Formula (Fin n)), ∃ θ : Language.graph.Formula (Fin n),
      BoundedFormula.IsQF θ ∧ fraiRandomTheory ⊨ᵇ φ.iff θ) ∧
    ∀ {V : Type w} [Countable V] (R : SimpleGraph V), FraiExtensionProperty R →
      ∀ (N : Type w) [Language.graph.Structure N] [Countable N],
        N ⊨ fraiRandomTheory ↔ Nonempty (N ≃[Language.graph] fraiGraph R) := by
  have hK := frai_allGraphs_isClass.{0}
  have hlim := (frai_extensionProperty_limit fraiDigits).1 frai_digits_extension
  let := fraiDigits.structure
  obtain ⟨-, -, ⟨hc, -⟩, hqe⟩ := frai_theory hK hlim
  have hmem : ∀ σ ∈ fraiTheory fraiAllGraphs.{0}, fraiRandomTheory ⊨ᵇ σ := fun σ hσ =>
    Theory.models_sentence_iff.2 fun N =>
      have := (frai_randomTheory_model.{0}.1 N.is_model).2
      Theory.realize_sentence_of_mem _ hσ
  have hlift : ∀ {α : Type} {φ : Language.graph.Formula α}, fraiTheory fraiAllGraphs.{0} ⊨ᵇ φ →
      fraiRandomTheory ⊨ᵇ φ := fun h => Theory.models_of_models_theory hmem h
  refine ⟨⟨⟨_, frai_digits_extension⟩, fun _ _ hG hH => frai_extensionProperty_unique hG hH⟩,
    fun R => ⟨frai_extensionProperty_limit R, fun hR =>
      ((frai_extensionProperty_limit R).1 hR).ultrahomogeneous⟩, fun {V W} _ _ R H hR => ?_,
    ⟨?_, fun φ => (hc.2 φ).imp hlift hlift⟩, fun n φ => ?_, fun {V} _ R hR N _ _ => ?_⟩
  · rcases isEmpty_or_nonempty W with hW | hW
    · exact ⟨⟨⟨fun x => (hW.false x).elim, fun x => (hW.false x).elim⟩, fun {x} =>
        (hW.false x).elim⟩⟩
    · have h1 := (frai_extensionProperty_limit R).1 hR
      let := R.structure
      let := H.structure
      have hV : Nonempty V := h1.nonempty
      have h2 : fraiAge Language.graph V = fraiAllGraphs := h1.age
      obtain ⟨f⟩ := (frai_extension_homogeneous V).2.1 W (by
        refine Set.Subset.trans ?_ (Eq.subset h2.symm)
        rintro A ⟨hA, hfg, ⟨f⟩⟩
        obtain ⟨G, hG⟩ := frai_graph_of_embedding (H := H) f
        exact ⟨Structure.fg_iff_finite.1 hfg, hA, G, hG, trivial⟩)
        ((frai_extension_homogeneous V).1.1 h1.ultrahomogeneous)
      exact ⟨fraiGraphOfEmb f⟩
  · have : ℕ ⊨ fraiRandomTheory := (frai_randomTheory_graph fraiDigits).2 frai_digits_extension
    exact Theory.Model.isSatisfiable ℕ
  · obtain ⟨θ, h1, h2⟩ := hqe n φ
    exact ⟨θ, h1, hlift h2⟩
  · have h1 := (frai_extensionProperty_limit R).1 hR
    let := R.structure
    have h2 : fraiGraph R ⊨ fraiRandomTheory := (frai_randomTheory_graph R).2 hR
    constructor
    · intro h
      obtain ⟨h3, h4⟩ := frai_randomTheory_model.{w}.1 h
      exact (frai_theory frai_allGraphs_isClass h1).2.1 N h4
    · rintro ⟨e⟩
      exact (StrongHomClass.theory_model e.symm : N ⊨ fraiRandomTheory)

/-! ### Cutting the random graph -/

/-- **Proposition (One part is the whole).** Let the vertex set of the random graph `R` be cut into
finitely many disjoint parts. Then the induced subgraph on one of the parts is isomorphic to `R`.

In Lean: the parts are the sets `{x | c x = i}` for a function `c` from the vertices to a finite
set. -/
@[book "prop:frai-pieces"]
theorem frai_pieces {V : Type w} [Countable V] (R : SimpleGraph V) (hR : FraiExtensionProperty R)
    {ι : Type*} [Finite ι] (c : V → ι) : ∃ i, Nonempty (R.induce {x | c x = i} ≃g R) := by
  classical
  have := Fintype.ofFinite ι
  by_contra hno
  have h1 : ∀ i, ¬ FraiExtensionProperty (R.induce {x | c x = i}) := fun i hi =>
    hno ⟨i, frai_extensionProperty_unique hi hR⟩
  have h2 : ∀ i, ∃ U W : Finset {x | c x = i}, Disjoint U W ∧ ∀ z : {x | c x = i}, z ∉ U → z ∉ W →
      (∀ u ∈ U, R.Adj z u) → ∃ v ∈ W, R.Adj z v := by
    intro i
    by_contra h
    refine h1 i ((frai_extensionProperty_iff _).2 fun U W hUW => ?_)
    by_contra h3
    refine h ⟨U, W, hUW, fun z hz hz' hu => ?_⟩
    by_contra h4
    exact h3 ⟨z, hz, hz', hu, fun v hv hzv => h4 ⟨v, hv, hzv⟩⟩
  choose U W hUW hno' using h2
  let U' : Finset V := Finset.univ.biUnion fun i => (U i).map (Function.Embedding.subtype _)
  let W' : Finset V := Finset.univ.biUnion fun i => (W i).map (Function.Embedding.subtype _)
  have hmem : ∀ (T : ∀ i, Finset {x | c x = i}) (x : V),
      (x ∈ Finset.univ.biUnion fun i => (T i).map (Function.Embedding.subtype _)) ↔
        (⟨x, rfl⟩ : {y | c y = c x}) ∈ T (c x) := by
    intro T x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨i, -, hi⟩
      obtain ⟨⟨y, hy⟩, h, rfl⟩ := Finset.mem_map.1 hi
      obtain rfl : c y = i := hy
      exact h
    · exact fun h => ⟨c x, Finset.mem_univ _, Finset.mem_map.2 ⟨_, h, rfl⟩⟩
  obtain ⟨z, h3, h4, h5, h6⟩ := (frai_extensionProperty_iff R).1 hR U' W' (by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact Finset.disjoint_left.1 (hUW (c x)) ((hmem U x).1 hx) ((hmem W x).1 hx'))
  obtain ⟨v, hv, hzv⟩ := hno' (c z) ⟨z, rfl⟩ (fun h => h3 ((hmem U z).2 h))
    (fun h => h4 ((hmem W z).2 h)) fun u hu => h5 u (Finset.mem_biUnion.2
      ⟨c z, Finset.mem_univ _, Finset.mem_map.2 ⟨u, hu, rfl⟩⟩)
  exact h6 v (Finset.mem_biUnion.2 ⟨c z, Finset.mem_univ _, Finset.mem_map.2 ⟨v, hv, rfl⟩⟩) hzv

end Math3.F8
