/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Math3.D3.Ch11StronglyRegular

/-!
# D3 Chapter 12: Kuratowski's Theorem

The statements of Chapter 12 of D3 Graph Theory. Mathlib has no plane drawings of graphs, so the
statements on drawings, faces and planarity are not stated. The statements stated here are
the combinatorial ones: subdivisions, minors, fragments, rotation systems and the genus.

These statements are not stated here: `thm:kur-plane-facts`, `prop:kur-face-cycles`, the dual graph
`def:kur-dual`, `prop:kur-dual-faces`, the plane triangulation `def:kur-triangulation`,
`prop:kur-triangulation-edges`, `thm:kur-minor-closed`, `lem:kur-tripod`, `thm:kur-k5-k33-minor`,
`lem:kur-contraction`, Kuratowski's theorem `thm:kur-kuratowski`,
`lem:kur-three-connected-reduction`, `lem:kur-extend-embedding`, Wagner's theorem `thm:kur-wagner`,
the convex drawing `def:kur-convex-drawing`, `prop:kur-barycentre-solution`, Tutte's theorem
`thm:kur-tutte-embedding`, Fáry's theorem `thm:kur-fary`, Whitney's theorem
`thm:kur-whitney-unique`, the admissible faces of `def:kur-fragment`, `prop:kur-fragments-conflict`,
`thm:kur-dmp`, `cor:kur-certificate`, `prop:kur-separating-triangle`, the configuration
`def:kur-configuration`, `prop:kur-charge-sum`, Wernicke's theorem `thm:kur-wernicke`,
`thm:kur-rsst`, `thm:kur-genus-integer`, Heawood's theorem `thm:kur-heawood`, `cor:kur-k7-torus`,
the Ringel-Youngs theorem `thm:kur-ringel-youngs` and `thm:kur-gonthier`.
-/

namespace Math3.D3

open Finset SimpleGraph

variable {V : Type*}

/-! ### Subdivisions and minors -/

/-- `G` contains a subdivision of `H`, so `H` is a topological minor of `G`: there are branch
vertices `φ h` for the vertices `h` of `H`, and for each edge `hk` of `H` a path in `G` from
`φ h` to `φ k`. The inner vertices of the paths are not branch vertices, and different paths
have no inner vertex in common. -/
@[book "def:kur-subdivision"]
def IsTopologicalMinorBook {W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ φ : W ↪ V, ∃ P : ∀ h k, H.Adj h k → G.Walk (φ h) (φ k),
    (∀ h k hk, (P h k hk).IsPath) ∧
    ∀ h k hk, ∀ x ∈ (P h k hk).support.tail.dropLast, x ∉ Set.range φ ∧
      ∀ h' k' hk', s(h, k) ≠ s(h', k') → x ∉ (P h' k' hk').support

/-- `H` is a minor of `G` if `G` has disjoint sets `V_h` of vertices, the branch sets, one for
each vertex `h` of `H`, such that each `G[V_h]` is connected and for each edge `hk` of `H` some
edge of `G` joins `V_h` to `V_k`. -/
@[book "def:kur-minor"]
def IsMinorBook {W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, Pairwise (fun h k => Disjoint (B h) (B k)) ∧
    (∀ h, (G.induce (B h)).Connected) ∧
    ∀ h k, H.Adj h k → ∃ x ∈ B h, ∃ y ∈ B k, G.Adj x y

/-! ### Rotation systems -/

/-- A rotation system of `G` is a choice of a cyclic order of `N(v)` for each vertex `v`.

In Lean: the cyclic order at `v` is a permutation `σ v` of `N(v)` with one orbit. -/
@[book "def:kur-rotation-system"]
def IsRotationSystemBook (G : SimpleGraph V) (σ : ∀ v, Equiv.Perm (G.neighborSet v)) : Prop :=
  ∀ v (x y : G.neighborSet v), ∃ i : ℤ, (σ v ^ i) x = y

/-- The face permutation of a rotation system: the dart after `(u, v)` is `(v, w)`, where `w`
follows `u` in the cyclic order at `v`. A face walk is a cycle of darts under this rule.

In Lean: the darts are Mathlib's `SimpleGraph.Dart`, and the cyclic order at `v` is the
permutation `σ v` of `N(v)`, so `w = σ v u`. -/
@[book "def:kur-rotation-system"]
def faceMapBook (G : SimpleGraph V) (σ : ∀ v, Equiv.Perm (G.neighborSet v)) :
    Equiv.Perm G.Dart where
  toFun d := ⟨(d.snd, σ d.snd ⟨d.fst, d.adj.symm⟩), (σ d.snd ⟨d.fst, d.adj.symm⟩).2⟩
  invFun d := ⟨(((σ d.fst).symm ⟨d.snd, d.adj⟩ : V), d.fst),
    ((G.mem_neighborSet _ _).1 ((σ d.fst).symm ⟨d.snd, d.adj⟩).2).symm⟩
  left_inv d := by
    apply Dart.ext
    exact Prod.ext (congrArg Subtype.val ((σ d.snd).symm_apply_apply ⟨d.fst, d.adj.symm⟩)) rfl
  right_inv d := by
    apply Dart.ext
    exact Prod.ext rfl (congrArg Subtype.val ((σ d.fst).apply_symm_apply ⟨d.snd, d.adj⟩))

/-- The number `f` of face walks of a rotation system.

In Lean: the number of cycles of the face permutation, the classes of `Equiv.Perm.SameCycle`. -/
@[book "def:kur-rotation-system"]
noncomputable def faceCountBook (G : SimpleGraph V) (σ : ∀ v, Equiv.Perm (G.neighborSet v)) :
    ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (faceMapBook G σ)))

/-- The genus of a rotation system of a connected graph is `g = (2 - n + m - f)/2`.

In Lean: `n`, `m` and `f` are `Nat.card V`, `Nat.card G.edgeSet` and `faceCountBook G σ`, and the
value is a real number. The formula is used for every graph. -/
@[book "def:kur-genus"]
noncomputable def rotationGenusBook (G : SimpleGraph V)
    (σ : ∀ v, Equiv.Perm (G.neighborSet v)) : ℝ :=
  (2 - Nat.card V + Nat.card G.edgeSet - faceCountBook G σ) / 2

/-- The genus `γ(G)` of a connected graph `G` is the least genus of its rotation systems.

In Lean: the infimum over the rotation systems `σ` of `G`. For a finite graph there are finitely
many rotation systems, and the infimum is the least genus. -/
@[book "def:kur-genus"]
noncomputable def graphGenusBook (G : SimpleGraph V) : ℝ :=
  ⨅ σ : {σ : ∀ v, Equiv.Perm (G.neighborSet v) // IsRotationSystemBook G σ},
    rotationGenusBook G σ.1

/-! ### Fragments -/

/-- Let `H` be a subgraph of `G`. A fragment of `G` with respect to `H` is of one of two kinds.
It is either an edge of `G` that is not in `H` but has both ends in `H`, or a component `D` of
`G - V(H)` together with the edges from `D` to `H` and their ends. If `H` is drawn, a face of `H`
is admissible for a fragment when all attachments of the fragment lie on the boundary of the
face.

In Lean: the fragment `B` is a subgraph of `G`. In the second kind `D` is the vertex set of a
connected component `C` of `G[V \ V(H)]`, the vertices of `B` are `D` and the vertices of `H` with
a neighbour in `D`, and the edges of `B` are the edges of `G` with an end in `D`. The admissible
faces are not stated, since there are no plane drawings here. -/
@[book "def:kur-fragment"]
def IsFragmentBook (G : SimpleGraph V) (H B : G.Subgraph) : Prop :=
  (∃ u v, ∃ huv : G.Adj u v, ¬ H.Adj u v ∧ u ∈ H.verts ∧ v ∈ H.verts ∧
    B = G.subgraphOfAdj huv) ∨
  ∃ C : (G.induce H.vertsᶜ).ConnectedComponent,
    B.verts = Subtype.val '' C.supp ∪
      {x | x ∈ H.verts ∧ ∃ y ∈ Subtype.val '' C.supp, G.Adj x y} ∧
    ∀ x y, B.Adj x y ↔ G.Adj x y ∧ (x ∈ Subtype.val '' C.supp ∨ y ∈ Subtype.val '' C.supp)

/-- The attachments of a fragment `B` with respect to `H` are the vertices of `B` that lie in
`H`. -/
@[book "def:kur-fragment"]
def fragmentAttachmentsBook {G : SimpleGraph V} (H B : G.Subgraph) : Set V :=
  B.verts ∩ H.verts

end Math3.D3
