/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Math3.Core

/-!
# D4 Chapter 7: exposure martingales

This module states the definitions of Chapter 7 of the volume D4: edge and vertex Lipschitz
functions on the graphs with the vertex set `[n]`, the convex distance of Talagrand, and
certifiable functions. It checks that a vertex Lipschitz function is edge Lipschitz.

Not stated here: the exposure martingales, the inequality of Azuma for them, the concentration of
the chromatic number, Talagrand's inequality and its applications. They need the martingales of
P3, which this module leaves for later.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D4

open Finset

section Lipschitz

variable {n : ℕ}

/-- Two graphs on `[n]` that differ in exactly one pair `{u, v}`. -/
def DifferInOnePairBook (H H' : SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧ (H.Adj u v ↔ ¬ H'.Adj u v) ∧
    ∀ a b : Fin n, s(a, b) ≠ s(u, v) → (H.Adj a b ↔ H'.Adj a b)

/-- Two graphs on `[n]` that agree on every pair that does not contain the vertex `v`. -/
def AgreeOffVertexBook (H H' : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∀ a b : Fin n, a ≠ v → b ≠ v → (H.Adj a b ↔ H'.Adj a b)

/-- Book: let `f` be a real function on the graphs with the vertex set `[n]`. `f` is an **edge
Lipschitz function** if `|f(H) - f(H')| ≤ 1` for all graphs `H` and `H'` that differ in exactly
one pair. -/
@[book "def:expo-lipschitz"]
def IsEdgeLipschitzBook (f : SimpleGraph (Fin n) → ℝ) : Prop :=
  ∀ H H' : SimpleGraph (Fin n), DifferInOnePairBook H H' → |f H - f H'| ≤ 1

/-- Book: `f` is a **vertex Lipschitz function** if `|f(H) - f(H')| ≤ 1` for all graphs `H` and
`H'` that agree on every pair that does not contain a vertex `v`, for some `v ∈ [n]`. -/
@[book "def:expo-lipschitz"]
def IsVertexLipschitzBook (f : SimpleGraph (Fin n) → ℝ) : Prop :=
  ∀ H H' : SimpleGraph (Fin n), (∃ v, AgreeOffVertexBook H H' v) → |f H - f H'| ≤ 1

/-- Two graphs that differ in one pair `{u, v}` agree off the vertex `u`. -/
theorem DifferInOnePairBook.agreeOffVertex {H H' : SimpleGraph (Fin n)}
    (h : DifferInOnePairBook H H') : ∃ v, AgreeOffVertexBook H H' v := by
  obtain ⟨u, v, -, -, hab⟩ := h
  refine ⟨u, fun a b ha hb => hab a b fun hs => ?_⟩
  rcases Sym2.eq_iff.1 hs with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact ha h1
  · exact hb h2

/-- A vertex Lipschitz function is edge Lipschitz. -/
theorem IsVertexLipschitzBook.isEdgeLipschitz {f : SimpleGraph (Fin n) → ℝ}
    (hf : IsVertexLipschitzBook f) : IsEdgeLipschitzBook f :=
  fun H H' h => hf H H' h.agreeOffVertex

end Lipschitz

section Talagrand

variable {N : ℕ} {Ω : Fin N → Type*} [∀ i, DecidableEq (Ω i)]

/-- The vector `u(x, y) ∈ {0, 1}^N` with `u(x, y)_i = 1` when `x_i ≠ y_i` and `0` when
`x_i = y_i`, as a point of the Euclidean space `ℝ^N`. -/
def diffVecBook (x y : ∀ i, Ω i) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => if x i = y i then 0 else 1

/-- Book: let `A ⊆ Ω` be nonempty and `x ∈ Ω`. Let `U_A(x) = {u(x, y) : y ∈ A}`, and let
`V_A(x)` be the set of the convex combinations of the vectors of `U_A(x)`. The **convex distance**
from `x` to `A` is `d_T(x, A) = min {|v| : v ∈ V_A(x)}`.

In Lean: `Ω` is the product of the types `Ω i`, and the minimum is the infimum `sInf`. The
infimum is a minimum, since the hull of finitely many points is compact; this module does not
prove that. -/
@[book "def:expo-convex-distance"]
noncomputable def convexDistBook (A : Set (∀ i, Ω i)) (x : ∀ i, Ω i) : ℝ :=
  sInf ((fun v : EuclideanSpace ℝ (Fin N) => ‖v‖) '' convexHull ℝ ((diffVecBook x ·) '' A))

/-- The convex distance is at least `0`. -/
theorem convexDistBook_nonneg (A : Set (∀ i, Ω i)) (x : ∀ i, Ω i) : 0 ≤ convexDistBook A x :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ norm_nonneg _

end Talagrand

section Certifiable

variable {N : ℕ} {Ω : Fin N → Type*}

/-- Book: a function `f : Ω → {0, 1, 2, …}` is a **certifiable function** if for every `y ∈ Ω`
and every integer `s ≥ 1` with `f(y) ≥ s` there is a set `I ⊆ [N]` with `|I| ≤ s` such that
`f(z) ≥ s` for every `z ∈ Ω` with `z_i = y_i` for all `i ∈ I`. -/
@[book "def:expo-certifiable"]
def IsCertifiableBook (f : (∀ i, Ω i) → ℕ) : Prop :=
  ∀ y : ∀ i, Ω i, ∀ s : ℕ, 1 ≤ s → s ≤ f y → ∃ I : Finset (Fin N), #I ≤ s ∧
    ∀ z : ∀ i, Ω i, (∀ i ∈ I, z i = y i) → s ≤ f z

/-- A constant function is certifiable, with the empty set as the certificate. -/
theorem isCertifiableBook_const (c : ℕ) : IsCertifiableBook (fun _ : (∀ i, Ω i) => c) :=
  fun _ _ _ hs => ⟨∅, by simp, fun _ _ => hs⟩

end Certifiable

end Math3.D4
