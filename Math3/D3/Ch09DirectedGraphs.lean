/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.D3.Ch08Turan

/-!
# D3 Chapter 9: Directed Graphs

The statements of Chapter 9 of D3 Graph Theory. Directed graphs are Mathlib's `Digraph`. A
vertex `u` reaches `v` along a directed walk of length at least 1 when
`Relation.TransGen D.Adj u v`, and along a directed walk of any length when
`Relation.ReflTransGen D.Adj u v`.

These statements are not stated here: the direction of `thm:dig-topological-order` from acyclic to
a topological order, `prop:dig-tarjan`, Robbins's theorem `thm:dig-robbins`, `prop:dig-transitive`,
Rédei's theorem `thm:dig-redei`, Camion's theorem `thm:dig-camion`, Moon's theorem `thm:dig-moon`,
Landau's theorem `thm:dig-landau-scores`, the Gallai-Roy theorem `thm:dig-gallai-roy`,
`cor:dig-redei-again`, `prop:dig-acyclic-recursion`, Euler's theorem `thm:dig-euler-directed`,
`thm:dig-de-bruijn`, `prop:dig-acyclic-kernel`, Richardson's theorem `thm:dig-richardson` and the
theorem of Chvátal and Lovász `thm:dig-semi-kernel`.
-/

namespace Math3.D3

open Finset SimpleGraph Relation

variable {V : Type*}

/-! ### Degrees -/

/-- Let `D` be a directed graph with `m` arcs. Then the sum of the out-degrees and the sum of the
in-degrees are both `m`. Moreover, for every set `X` of vertices, the sum of `deg⁺(v) - deg⁻(v)`
over `v ∈ X` is `a⁺(X) - a⁻(X)`, the number of the arcs that leave `X` minus the number of the arcs
that enter `X`.

In Lean: the arcs are the pairs `p` with `D.Adj p.1 p.2`, and the second formula is an equation of
integers. -/
@[book "prop:dig-degree-sum"]
theorem sum_outDegree_eq_sum_inDegree [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] :
    ∑ v, outDegreeBook D v = #{p : V × V | D.Adj p.1 p.2} ∧
      ∑ v, inDegreeBook D v = #{p : V × V | D.Adj p.1 p.2} ∧
      ∀ X : Finset V, ∑ v ∈ X, ((outDegreeBook D v : ℤ) - inDegreeBook D v) =
        #{p : V × V | p.1 ∈ X ∧ p.2 ∉ X ∧ D.Adj p.1 p.2} -
          #{p : V × V | p.1 ∉ X ∧ p.2 ∈ X ∧ D.Adj p.1 p.2} := by
  refine ⟨?_, ?_, fun X => ?_⟩
  · simp only [outDegreeBook, card_filter, Fintype.sum_prod_type]
  · simp only [inDegreeBook, card_filter, Fintype.sum_prod_type_right]
  · have h1 : ({p : V × V | p.1 ∈ X ∧ p.2 ∉ X ∧ D.Adj p.1 p.2} : Finset (V × V)) =
        {p ∈ X ×ˢ Xᶜ | D.Adj p.1 p.2} := by
      ext p
      simp [and_assoc]
    have h2 : ({p : V × V | p.1 ∉ X ∧ p.2 ∈ X ∧ D.Adj p.1 p.2} : Finset (V × V)) =
        {p ∈ Xᶜ ×ˢ X | D.Adj p.1 p.2} := by
      ext p
      simp [and_assoc]
    rw [h1, h2]
    simp only [outDegreeBook, inDegreeBook, card_filter, sum_product, ← sum_add_sum_compl X,
      Nat.cast_add, sum_sub_distrib, sum_add_distrib, Nat.cast_sum]
    rw [sum_comm (s := X) (t := X), sum_comm (s := Xᶜ) (t := X)]
    ring

/-! ### Acyclic graphs and topological orders -/

/-- A directed acyclic graph is a directed graph with no directed cycle. -/
@[book "def:dig-topological-order"]
def IsAcyclicBook (D : Digraph V) : Prop :=
  ∀ v, ¬ TransGen D.Adj v v

/-- A topological order puts the vertices in an order in which each arc goes forward.

In Lean: the order is given by an injective function `f : V → ℕ`. -/
@[book "def:dig-topological-order"]
def IsTopologicalOrderBook (D : Digraph V) (f : V → ℕ) : Prop :=
  Function.Injective f ∧ ∀ u v, D.Adj u v → f u < f v

/-- A directed graph with a topological order is acyclic.

Partial: The converse, that an acyclic graph has a topological order, is left out. -/
theorem isAcyclic_of_isTopologicalOrder {D : Digraph V} {f : V → ℕ}
    (h : IsTopologicalOrderBook D f) : IsAcyclicBook D := by
  have key : ∀ u v, TransGen D.Adj u v → f u < f v := fun u v huv => by
    induction huv with
    | single hab => exact h.2 _ _ hab
    | tail _ hbc ih => exact ih.trans (h.2 _ _ hbc)
  exact fun v hv => lt_irrefl _ (key v v hv)

/-! ### Strong components and the condensation -/

/-- A directed graph is strongly connected if each vertex reaches each other vertex. -/
@[book "def:dig-strongly-connected"]
def IsStronglyConnectedBook (D : Digraph V) : Prop :=
  ∀ u v, ReflTransGen D.Adj u v

/-- The relation `u ∼ v`: `u` reaches `v` and `v` reaches `u`. -/
def strongSetoidBook (D : Digraph V) : Setoid V where
  r u v := ReflTransGen D.Adj u v ∧ ReflTransGen D.Adj v u
  iseqv := ⟨fun _ => ⟨.refl, .refl⟩, fun h => ⟨h.2, h.1⟩,
    fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩

/-- The strong components of `D` are the classes of the relation `∼`. -/
@[book "def:dig-strong-component"]
abbrev strongComponentBook (D : Digraph V) : Type _ :=
  Quotient (strongSetoidBook D)

/-- The condensation of `D` has one vertex for each strong component of `D`, and an arc from
`C` to `C'` when `C ≠ C'` and `D` has an arc from a vertex of `C` to a vertex of `C'`. -/
@[book "def:dig-condensation"]
def condensationBook (D : Digraph V) : Digraph (strongComponentBook D) where
  Adj C C' := C ≠ C' ∧ ∃ u v, Quotient.mk _ u = C ∧ Quotient.mk _ v = C' ∧ D.Adj u v

/-- A directed walk in the condensation lifts to a directed walk in `D`. -/
theorem reflTransGen_of_condensation {D : Digraph V} {C C' : strongComponentBook D}
    (h : TransGen (condensationBook D).Adj C C') :
    ∀ x y, Quotient.mk _ x = C → Quotient.mk _ y = C' → ReflTransGen D.Adj x y := by
  induction h with
  | single hab =>
    obtain ⟨_, u, v, rfl, rfl, huv⟩ := hab
    intro x y hx hy
    exact ((Quotient.exact hx).1.tail huv).trans (Quotient.exact hy.symm).1
  | tail _ hbc ih =>
    obtain ⟨_, u, v, rfl, rfl, huv⟩ := hbc
    intro x y hx hy
    exact ((ih x u hx rfl).tail huv).trans (Quotient.exact hy.symm).1

/-- The condensation of each directed graph is a directed acyclic graph. -/
@[book "thm:dig-condensation"]
theorem condensation_isAcyclic (D : Digraph V) : IsAcyclicBook (condensationBook D) := by
  intro C hC
  obtain ⟨C', ⟨hne, u, v, rfl, rfl, huv⟩, hback⟩ := TransGen.head'_iff.1 hC
  rcases reflTransGen_iff_eq_or_transGen.1 hback with h | h
  · exact hne h
  · exact hne (Quotient.sound ⟨.single huv, reflTransGen_of_condensation h v u rfl rfl⟩)

/-! ### Orientations and tournaments -/

/-- A strong orientation of `G` is an orientation of `G` that is strongly connected. -/
@[book "def:dig-strong-orientation"]
def IsStrongOrientationBook (G : SimpleGraph V) (D : Digraph V) : Prop :=
  IsOrientationBook G D ∧ IsStronglyConnectedBook D

/-- A tournament is an orientation of a complete graph. -/
@[book "def:dig-tournament"]
def IsTournamentBook (D : Digraph V) : Prop :=
  IsOrientationBook ⊤ D

/-- A transitive tournament is a tournament in which `u → v` and `v → w` imply `u → w`. -/
@[book "def:dig-transitive-tournament"]
def IsTransitiveTournamentBook (D : Digraph V) : Prop :=
  IsTournamentBook D ∧ ∀ u v w, D.Adj u v → D.Adj v w → D.Adj u w

/-- A king of a tournament is a vertex `v` that reaches each other vertex along a directed path
of length at most 2. -/
@[book "def:dig-king"]
def IsKingBook (D : Digraph V) (v : V) : Prop :=
  ∀ w, w ≠ v → D.Adj v w ∨ ∃ x, D.Adj v x ∧ D.Adj x w

/-- Landau's king theorem: in every tournament, a vertex of largest score is a king.

In Lean: the score of `v` is its out-degree `outDegreeBook D v`. -/
@[book "thm:dig-landau-king"]
theorem landau_king [Fintype V] {D : Digraph V} [DecidableRel D.Adj] (hT : IsTournamentBook D)
    {v : V} (hv : ∀ w, outDegreeBook D w ≤ outDegreeBook D v) : IsKingBook D v := by
  classical
  intro w hwv
  by_contra hcon
  simp only [not_or, not_exists, not_and] at hcon
  obtain ⟨hvw, hx⟩ := hcon
  have hwv' : D.Adj w v := ((hT w v).1.1 (by simpa using hwv)).resolve_right hvw
  have hsub : insert v ({x | D.Adj v x} : Finset V) ⊆ ({x | D.Adj w x} : Finset V) := by
    intro x hxm
    simp only [mem_insert, mem_filter, mem_univ, true_and] at hxm ⊢
    rcases hxm with rfl | hxm
    · exact hwv'
    · have hxw : x ≠ w := fun h => hvw (h ▸ hxm)
      exact ((hT x w).1.1 (by simpa using hxw)).resolve_left (hx x hxm)
  have hvv : v ∉ ({x | D.Adj v x} : Finset V) := by
    simp only [mem_filter, mem_univ, true_and]
    exact fun h => (hT v v).2 ⟨h, h⟩
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem hvv] at h1
  have h2 := hv w
  simp only [outDegreeBook] at h2
  omega

/-- The score sequence of a tournament is the list of its scores in increasing order.

In Lean: the multiset of the scores, the out-degrees. -/
@[book "def:dig-score-sequence"]
def scoreSequenceBook [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : Multiset ℕ :=
  univ.val.map (outDegreeBook D)

/-! ### Euler circuits, de Bruijn graphs and semi-kernels -/

/-- An Euler circuit of `D` is a closed directed walk that uses each arc of `D` exactly once.

In Lean: the walk is the list `l` of its vertices, and its arcs are the pairs of consecutive
vertices, `l.zip l.tail`. -/
@[book "def:dig-eulerian"]
def IsEulerCircuitBook (D : Digraph V) (l : List V) : Prop :=
  l ≠ [] ∧ l.head? = l.getLast? ∧ (l.zip l.tail).Nodup ∧
    ∀ u v, (u, v) ∈ l.zip l.tail ↔ D.Adj u v

/-- A directed graph is Eulerian if it has an Euler circuit. -/
@[book "def:dig-eulerian"]
def IsEulerianDigraphBook (D : Digraph V) : Prop :=
  ∃ l, IsEulerCircuitBook D l

/-- The de Bruijn graph `B(k, n)` has the words of length `n - 1` over `k` letters as its
vertices, with an arc from `a_1 a_2 ... a_{n-1}` to `a_2 ... a_{n-1} a_n`.

In Lean: `m = n - 1`, and a word is a function `Fin m → Fin k`. -/
@[book "def:dig-de-bruijn-graph"]
def deBruijnGraphBook (k m : ℕ) : Digraph (Fin m → Fin k) where
  Adj x y := ∀ i j : Fin m, j.val = i.val + 1 → y i = x j

/-- A de Bruijn sequence for `k` and `n` is a cyclic sequence of `k^n` letters in which each
word of length `n` appears exactly once as `n` consecutive letters.

In Lean: the sequence is a function `s : ℕ → Fin k` with period `k^n`. -/
@[book "def:dig-de-bruijn-graph"]
def IsDeBruijnSeqBook (k n : ℕ) (s : ℕ → Fin k) : Prop :=
  (∀ i, s (i + k ^ n) = s i) ∧ ∀ w : Fin n → Fin k, ∃! i, i < k ^ n ∧ ∀ j : Fin n, s (i + j) = w j

/-- A semi-kernel of `D` is an independent set `S` such that each vertex outside `S` reaches
`S` along a directed path of length at most 2. -/
@[book "def:dig-semi-kernel"]
def IsSemiKernelBook (D : Digraph V) (S : Set V) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, ¬ D.Adj x y) ∧
    ∀ x ∉ S, ∃ y ∈ S, D.Adj x y ∨ ∃ z, D.Adj x z ∧ D.Adj z y

end Math3.D3
