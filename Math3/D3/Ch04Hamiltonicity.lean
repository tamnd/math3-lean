/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.ENNReal.Inv
import Math3.D1.Ch10Connectivity
import Math3.D3.Ch03Factors

/-!
# D3 Chapter 4: Hamiltonicity

The statements of Chapter 4 of D3 Graph Theory. A Hamiltonian path is Mathlib's
`SimpleGraph.Walk.IsHamiltonian`, and a Hamiltonian cycle is `Walk.IsHamiltonianCycle`. For a
set `S` of vertices, `c(G - S)` is the number of components of `G.induce Sᶜ`.

These statements are not stated here: the crossing lemma `lem:ham-crossing`, Ore's theorem
`thm:ham-ore`, the theorem of Bondy and Chvátal `thm:ham-closure`, `prop:ham-closure-unique`,
`cor:ham-dirac-again`, Chvátal's theorem `thm:ham-chvatal-degree`, Pósa's theorem
`cor:ham-posa`, `thm:ham-chvatal-erdos`, `cor:ham-path-chvatal-erdos`, the bound for traceable
graphs in `thm:ham-tough-necessary`, `thm:ham-bauer`, `thm:ham-petersen`, Grinberg's theorem
`thm:ham-grinberg` and the test of Bellman, Held and Karp `thm:ham-held-karp`.
-/

namespace Math3.D3

open Finset SimpleGraph
open scoped ENNReal

variable {V : Type*}

/-! ### Hamiltonian paths and graphs -/

/-- A Hamiltonian path of `G` is a path that contains every vertex of `G`.

In Lean: Mathlib's `SimpleGraph.Walk.IsHamiltonian`, a walk that visits each vertex exactly
once. -/
@[book "def:ham-hamiltonian-path"]
abbrev IsHamiltonianPathBook [DecidableEq V] {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    Prop :=
  p.IsHamiltonian

/-- A Hamiltonian graph is a graph with a Hamiltonian cycle. -/
@[book "def:ham-hamiltonian-path"]
def IsHamiltonianGraphBook [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsHamiltonianCycle

/-- A traceable graph is a graph with a Hamiltonian path. -/
@[book "def:ham-hamiltonian-path"]
def IsTraceableBook [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (a b : V) (p : G.Walk a b), IsHamiltonianPathBook p

/-! ### Paths from cycles -/

/-- The join `G ∨ K_1`: the graph `G` with one new vertex `y`, adjacent to each vertex of `G`.

In Lean: the new vertex is `none`, and a vertex `v` of `G` is `some v`. -/
def joinK1Book (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some a, some b => G.Adj a b
    | none, some _ => True
    | some _, none => True
    | none, none => False
  symm := ⟨fun a b h => by cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun a h => by
    cases a with
    | none => exact h
    | some a => exact G.irrefl h⟩

/-- A Hamiltonian path of `G ∨ K_1` that starts at the new vertex gives a Hamiltonian path
of `G`. -/
theorem isTraceableBook_of_joinK1Book [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    {w : Option V} (t : (joinK1Book G).Walk none w) (ht : t.IsHamiltonian) :
    IsTraceableBook G := by
  cases t with
  | nil => exact absurd (ht.mem_support (some (Classical.arbitrary V))) (by simp)
  | cons h r =>
    have hr := (Walk.cons_isPath_iff h r).1 ht.isPath
    let s : Set (Option V) := {x | x ≠ none}
    have hs : ∀ x ∈ r.support, x ∈ s := fun x hx hx' => hr.2 (hx' ▸ hx)
    let ψ : (joinK1Book G).induce s →g G :=
      { toFun := fun x => x.1.get (Option.isSome_iff_ne_none.2 x.2)
        map_rel' := by
          rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩ hab
          · exact absurd rfl ha
          · exact absurd rfl ha
          · exact absurd rfl hb
          · exact hab }
    have hψ : Function.Injective ψ := by
      rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩ hab
      · exact absurd rfl ha
      · exact absurd rfl ha
      · exact absurd rfl hb
      · have : a = b := hab
        subst this
        rfl
    refine ⟨_, _, (r.induce s hs).map ψ, ?_⟩
    change ((r.induce s hs).map ψ).IsHamiltonian
    rw [Walk.isHamiltonian_iff_isPath_and_forall_mem_support]
    refine ⟨Walk.IsPath.map hψ ?_, fun v => ?_⟩
    · rw [Walk.isPath_def, Walk.support_induce, List.nodup_attachWith]
      exact hr.1.support_nodup
    · have hv : some v ∈ r.support := by
        have := ht.mem_support (some v)
        rw [Walk.support_cons, List.mem_cons] at this
        exact this.resolve_left (Option.some_ne_none v)
      rw [Walk.support_map, Walk.support_induce, List.mem_map]
      exact ⟨⟨some v, hs _ hv⟩, (List.mem_attachWith hs _).2 hv, rfl⟩

/-- **Proposition (Paths from cycles).** A graph `G` with at least two vertices is traceable if
and only if `G ∨ K_1` is Hamiltonian. -/
@[book "prop:ham-traceable"]
theorem isTraceableBook_iff_joinK1Book [Finite V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) : IsTraceableBook G ↔ IsHamiltonianGraphBook (joinK1Book G) := by
  cases nonempty_fintype V
  constructor
  · rintro ⟨a, b, p, hp⟩
    let φ : G →g joinK1Book G := ⟨some, fun h => h⟩
    have hφ : Function.Injective φ := Option.some_injective V
    let q : (joinK1Book G).Walk none (some b) :=
      Walk.cons (show (joinK1Book G).Adj none (some a) from trivial) (p.map φ)
    have hq : q.IsHamiltonian := by
      refine Walk.IsPath.isHamiltonian_of_mem ?_ fun w => ?_
      · rw [Walk.cons_isPath_iff]
        exact ⟨Walk.IsPath.map hφ hp.isPath, by simp [φ, Walk.support_map]⟩
      · cases w with
        | none => simp [q]
        | some v =>
          simp only [q, Walk.support_cons, Walk.support_map, List.mem_cons, List.mem_map]
          exact Or.inr ⟨v, hp.mem_support v, rfl⟩
    have hJ : (joinK1Book G).IsHamiltonian := by
      refine hq.isHamiltonian_of_adj (show (joinK1Book G).Adj none (some b) from trivial) ?_
      have h1 := hp.length_add_one_eq
      have h2 := Fintype.one_lt_card (α := V)
      simp only [q, Walk.length_cons, Walk.length_map]
      omega
    obtain ⟨u, c, hc⟩ := hJ (by simp [Fintype.card_option, Fintype.card_ne_zero])
    exact ⟨u, c, hc⟩
  · rintro ⟨u, c, hc⟩
    obtain ⟨c', hc'⟩ := hc.isHamiltonian.exists_isHamiltonianCycle none
    exact isTraceableBook_of_joinK1Book _ (Walk.isHamiltonian_reverse.2 hc'.isHamiltonian_tail)

/-! ### Toughness -/

/-- The number `c(G - S)` of components of `G - S`. -/
noncomputable def componentsBook (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.induce Sᶜ).ConnectedComponent

/-- The toughness `t(G)` is the least value of `|S|/c(G - S)` over the sets `S` of vertices with
`c(G - S) ≥ 2`. A complete graph has no such set, and its toughness is `∞`. -/
@[book "def:ham-toughness"]
noncomputable def toughnessBook (G : SimpleGraph V) : ℝ≥0∞ :=
  ⨅ (S : Finset V) (_ : 2 ≤ componentsBook G S), (#S : ℝ≥0∞) / componentsBook G S

/-- A graph is `t`-tough when `t(G) ≥ t`. -/
@[book "def:ham-toughness"]
def IsToughBook (G : SimpleGraph V) (t : ℝ≥0∞) : Prop :=
  t ≤ toughnessBook G

/-- **Theorem (Hamiltonian graphs are 1-tough), in part.** In a Hamiltonian graph,
`c(G - S) ≤ |S|` for each nonempty set `S` of vertices.

In Lean: the theorem `conn_hamilton_components` of D1. The bound `c(G - S) ≤ |S| + 1` for
traceable graphs is not stated here. -/
@[book "thm:ham-tough-necessary"]
theorem hamiltonian_components [DecidableEq V] {G : SimpleGraph V}
    (hG : IsHamiltonianGraphBook G) (S : Finset V) (hS : S.Nonempty) :
    componentsBook G S ≤ #S := by
  obtain ⟨u, c, hc⟩ := hG
  exact Math3.D1.conn_hamilton_components
    ⟨u, c, (Math3.D1.connIsHamiltonianCycle_iff c).mpr hc⟩ S hS

/-! ### The closure -/

/-- A graph `H` on `n` vertices is closed when each two vertices `u` and `v` that are not
adjacent have `deg(u) + deg(v) < n`. -/
def IsDegreeClosedBook (H : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ u v : V, u ≠ v → ¬ H.Adj u v → (H.neighborSet u).ncard + (H.neighborSet v).ncard < n

/-- The closure `cl(G)` of a graph `G` with `n` vertices: add an edge `uv` between two vertices
that are not adjacent with `deg(u) + deg(v) ≥ n`, as long as such a pair exists.

In Lean: the least closed graph that contains `G`. A meet of closed graphs that contain `G` is
closed, and the graph of the book is this least one. -/
@[book "def:ham-closure"]
noncomputable def closureBook (G : SimpleGraph V) : SimpleGraph V :=
  sInf {H | G ≤ H ∧ IsDegreeClosedBook H (Nat.card V)}

/-! ### Bipartite graphs -/

/-- Along a walk from `u` to `v` in a bipartite graph with the sides `X` and `Y`, give each visit
of `X` the sign `1` and each other visit the sign `-1`. Twice the sum of the signs is the sum of
the signs of `u` and `v`. -/
theorem two_mul_sum_sign_support_book [DecidableEq V] {G : SimpleGraph V} {X Y : Finset V}
    (hG : G.IsBipartiteWith ↑X ↑Y) : ∀ {u v : V} (p : G.Walk u v),
      2 * (p.support.map fun w => if w ∈ X then (1 : ℤ) else -1).sum =
        (if u ∈ X then 1 else -1) + (if v ∈ X then 1 else -1)
  | _, _, .nil => by
    simp only [Walk.support_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  | u, _, .cons (v := w) h p => by
    rw [Walk.support_cons, List.map_cons, List.sum_cons, mul_add,
      two_mul_sum_sign_support_book hG p]
    rcases hG.mem_of_adj h with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · have hw' : w ∉ X := fun hx => Set.disjoint_left.1 hG.disjoint hx hw
      have hu' : u ∈ X := hu
      simp only [hu', hw', ↓reduceIte]
      ring
    · have hu' : u ∉ X := fun hx => Set.disjoint_left.1 hG.disjoint hx hu
      have hw' : w ∈ X := hw
      simp only [hu', hw', ↓reduceIte]
      ring

/-- **Proposition.** Let `G` be bipartite with sides of sizes `a` and `b`. If `G` is Hamiltonian,
then `a = b`. If `G` is traceable, then `|a - b| ≤ 1`.

In Lean: the sides are the disjoint sets `X` and `Y`, which together hold all vertices. -/
@[book "prop:ham-bipartite-count"]
theorem card_sides_of_isBipartiteWith_book [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} (hG : G.IsBipartiteWith ↑X ↑Y) (hcov : ∀ v, v ∈ X ∨ v ∈ Y) :
    (IsHamiltonianGraphBook G → #X = #Y) ∧ (IsTraceableBook G → |(#X : ℤ) - #Y| ≤ 1) := by
  cases nonempty_fintype V
  have hsum : ∀ {a b : V} (p : G.Walk a b), p.IsHamiltonian →
      (p.support.map fun w => if w ∈ X then (1 : ℤ) else -1).sum = #X - #Y := by
    intro a b p hp
    rw [← List.sum_toFinset _ hp.isPath.support_nodup, hp.toFinset_support, Finset.sum_ite]
    have hY : (univ.filter fun w => w ∉ X) = Y := by
      ext w
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => (hcov w).resolve_left h,
        fun h hx => Set.disjoint_left.1 hG.disjoint hx h⟩
    rw [hY, Finset.filter_mem_eq_inter, univ_inter]
    simp [sub_eq_add_neg]
  have hopp : ∀ v w, G.Adj v w →
      (if v ∈ X then (1 : ℤ) else -1) + (if w ∈ X then 1 else -1) = 0 := by
    intro v w h
    rcases hG.mem_of_adj h with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · have hw' : w ∉ X := fun hx => Set.disjoint_left.1 hG.disjoint hx hw
      have hv' : v ∈ X := hv
      simp [hv', hw']
    · have hv' : v ∉ X := fun hx => Set.disjoint_left.1 hG.disjoint hx hv
      have hw' : w ∈ X := hw
      simp [hv', hw']
  refine ⟨fun ⟨u, c, hc⟩ => ?_, fun ⟨a, b, p, hp⟩ => ?_⟩
  · have h1 := two_mul_sum_sign_support_book hG c.tail
    rw [hsum _ hc.isHamiltonian_tail] at h1
    have h2 := hopp _ _ (c.adj_snd hc.not_nil)
    have h3 : (#X : ℤ) = #Y := by linarith
    exact_mod_cast h3
  · have h1 := two_mul_sum_sign_support_book hG p
    rw [hsum _ hp] at h1
    rw [abs_le]
    constructor <;> split_ifs at h1 <;> linarith

end Math3.D3
