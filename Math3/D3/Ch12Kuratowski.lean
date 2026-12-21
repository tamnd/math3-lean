/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.D3.Ch11StronglyRegular

/-!
# D3 Chapter 12: Kuratowski's Theorem

The statements of Chapter 12 of D3 Graph Theory. Mathlib has no plane drawings of graphs, so the
statements on drawings, faces and planarity are not stated. The statements stated here are
the combinatorial ones: subdivisions, minors and rotation systems.

These statements are not stated here: `thm:kur-plane-facts`, `prop:kur-face-cycles`, the dual
graph `def:kur-dual`, `prop:kur-dual-faces`, the plane triangulation `def:kur-triangulation`,
`prop:kur-triangulation-edges`, `thm:kur-minor-closed`, `lem:kur-tripod`,
`thm:kur-k5-k33-minor`, `lem:kur-contraction`, Kuratowski's theorem `thm:kur-kuratowski`,
`lem:kur-three-connected-reduction`, `lem:kur-extend-embedding`, Wagner's theorem
`thm:kur-wagner`, the convex drawing `def:kur-convex-drawing`, `prop:kur-barycentre-solution`,
Tutte's theorem `thm:kur-tutte-embedding`, Fáry's theorem `thm:kur-fary`, Whitney's theorem
`thm:kur-whitney-unique`, the fragment `def:kur-fragment`, `prop:kur-fragments-conflict`,
`thm:kur-dmp`, `cor:kur-certificate`, `prop:kur-separating-triangle`, the configuration
`def:kur-configuration`, `prop:kur-charge-sum`, Wernicke's theorem `thm:kur-wernicke`,
`thm:kur-rsst`, `thm:kur-genus-integer`, the genus `def:kur-genus`, Heawood's theorem
`thm:kur-heawood`, `cor:kur-k7-torus`, the Ringel-Youngs theorem `thm:kur-ringel-youngs` and
`thm:kur-gonthier`.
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

end Math3.D3
