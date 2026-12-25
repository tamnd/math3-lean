/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity
import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Projectivization.Basic
import Math3.D3.Ch07ListColoring

/-!
# D3 Chapter 8: Turán's Theorem

The statements of Chapter 8 of D3 Graph Theory. The extremal number, the Turán graph, the
number of its edges `t_r(n)` and the Turán density are Mathlib's `SimpleGraph.extremalNumber`,
`SimpleGraph.turanGraph`, `SimpleGraph.turanNumber` and `SimpleGraph.turanDensity`. A graph with
no `K_{r+1}` is `G.CliqueFree (r + 1)`.

These statements are not stated here: the part of Mantel's theorem `thm:tur-mantel` on the
extremal graph, `prop:tur-triangle-count`, the Motzkin-Straus theorem `thm:tur-motzkin-straus`, the
Kővári-Sós-Turán bound `thm:tur-kst`, `thm:tur-polarity`, `thm:tur-c4`, the form of the
Erdős-Stone theorem `thm:tur-erdos-stone` with an edge count (only the form with a minimum
degree is stated) and the theorem of Erdős and Simonovits `thm:tur-erdos-simonovits`.
-/

namespace Math3.D3

open Finset SimpleGraph

variable {V : Type*}

/-! ### Extremal numbers and Mantel's theorem -/

/-- The extremal number `ex(n, H)` is the largest number of edges of an `H`-free graph on `n`
vertices.

In Lean: Mathlib's `SimpleGraph.extremalNumber`. -/
@[book "def:tur-extremal-number"]
noncomputable abbrev extremalNumberBook (n : ℕ) {W : Type*} (H : SimpleGraph W) : ℕ :=
  extremalNumber n H

/-- Mantel's theorem: a graph on `n` vertices with no triangle has at most `⌊n²/4⌋` edges.

In Lean: the statement is the bound on the number of edges.

Partial: The second sentence, that the only extremal graph is the complete bipartite graph with two
parts of nearly equal size, is left out. -/
@[book "thm:tur-mantel"]
theorem mantel [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.CliqueFree 3) :
    #G.edgeFinset ≤ Fintype.card V ^ 2 / 4 := by
  have := h.card_edgeFinset_le (r := 2)
  rwa [turanNumber_two] at this

/-! ### Complete multipartite graphs and the Turán graph -/

/-- A graph is complete multipartite if its vertex set has a partition into independent sets
such that any two vertices in different parts are adjacent.

In Lean: Mathlib's `SimpleGraph.IsCompleteMultipartite`, which says that non-adjacency is
transitive. -/
@[book "def:tur-complete-multipartite"]
abbrev IsCompleteMultipartiteBook (G : SimpleGraph V) : Prop :=
  G.IsCompleteMultipartite

/-- The Turán graph `T_r(n)`, the complete `r`-partite graph on `n` vertices whose part sizes
differ by at most 1.

In Lean: Mathlib's `SimpleGraph.turanGraph`; the parts are the classes of the vertices
modulo `r`. -/
@[book "def:tur-turan-graph"]
abbrev turanGraphBook (n r : ℕ) : SimpleGraph (Fin n) :=
  turanGraph n r

/-- For `s ≤ r` the Turán graph `T_r(s)` is complete, so `t_r(s) = C(s, 2)`. -/
theorem turanNumber_of_le {s r : ℕ} (hs : s ≤ r) : turanNumber s r = s.choose 2 := by
  have := card_edgeFinset_top_eq_card_choose_two (V := Fin s)
  rw [Fintype.card_fin] at this
  convert this
  rw [turanGraph_eq_top]
  exact .inr hs

/-- The additive form of the formula for `t_r(n)`, with `n = m r + s` and `s < r`. -/
theorem turanNumber_add_form {r : ℕ} (hr : 0 < r) (m s : ℕ) (hs : s < r) :
    turanNumber (m * r + s) r + s * (m + 1).choose 2 + (r - s) * m.choose 2 =
      (m * r + s).choose 2 := by
  induction m with
  | zero => simp [turanNumber_of_le hs.le, Nat.choose_eq_zero_of_lt]
  | succ m ih =>
    have hN : (m + 1) * r + s = (m * r + s) + r := by ring
    rw [hN, turanNumber_add]
    have ih' := congrArg (Nat.cast : ℕ → ℚ) ih
    push_cast [Nat.cast_sub hs.le, Nat.cast_choose_two] at ih'
    apply Nat.cast_injective (R := ℚ)
    push_cast [Nat.cast_sub hs.le, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hr.ne'),
      Nat.cast_choose_two]
    linear_combination ih'

/-- The book form of the formula, with `q = n / r` and `s = n % r`. -/
theorem turanNumber_formula {n r : ℕ} (hr : 0 < r) :
    turanNumber n r = n.choose 2 - (n % r) * (n / r + 1).choose 2 -
      (r - n % r) * (n / r).choose 2 := by
  have h := turanNumber_add_form hr (n / r) (n % r) (Nat.mod_lt n hr)
  rw [mul_comm (n / r) r, Nat.div_add_mod] at h
  rw [Nat.sub_sub]
  exact Nat.eq_sub_of_add_eq (by rw [← add_assoc]; exact h)

/-- Equality in the bound when `r` divides `n`. -/
theorem mul_turanNumber_eq_of_dvd {n r : ℕ} (hr : 0 < r) (hd : r ∣ n) :
    2 * r * turanNumber n r = (r - 1) * n ^ 2 := by
  obtain ⟨q, rfl⟩ := hd
  have h := turanNumber_add_form hr q 0 hr
  simp only [add_zero, zero_mul, Nat.sub_zero] at h
  rw [mul_comm q r] at h
  have h' := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast [Nat.cast_choose_two] at h'
  apply Nat.cast_injective (R := ℚ)
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hr.ne')]
  linear_combination (2 * (r : ℚ)) * h'

/-- Let `n = q r + s` with `0 ≤ s < r`.
1. `T_r(n)` has no `K_{r+1}`.
2. `t_r(n) = C(n, 2) - s C(q + 1, 2) - (r - s) C(q, 2)`, and `t_r(n) ≤ (1 - 1/r) n²/2`, with
   equality when `r` divides `n`.

In Lean: `q = n / r` and `s = n % r`, and the bound is `2 r t_r(n) ≤ (r - 1) n²`. Part 3 is
`turanGraph_max_multipartite`. -/
@[book "prop:tur-edge-count"]
theorem turanGraph_edge_count {n r : ℕ} (hr : 0 < r) :
    (turanGraph n r).CliqueFree (r + 1) ∧
      (turanNumber n r = n.choose 2 - (n % r) * (n / r + 1).choose 2 -
        (r - n % r) * (n / r).choose 2 ∧
      2 * r * turanNumber n r ≤ (r - 1) * n ^ 2 ∧
      (r ∣ n → 2 * r * turanNumber n r = (r - 1) * n ^ 2)) :=
  ⟨turanGraph_cliqueFree hr, turanNumber_formula hr, mul_turanNumber_le,
    mul_turanNumber_eq_of_dvd hr⟩

/-- Part 3 of the Turán graph: among the complete `r`-partite graphs on `n` vertices, with empty
parts allowed, `T_r(n)` has the most edges, and every other one has fewer.

In Lean: a complete `r`-partite graph is given by a map `f : V → Fin r` to the parts, with `x`
and `y` adjacent when `f x ≠ f y`. A graph with `t_r(n)` edges is isomorphic to `T_r(n)`. -/
@[book "prop:tur-edge-count"]
theorem turanGraph_max_multipartite [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : 0 < r) (f : V → Fin r) (hG : ∀ x y, G.Adj x y ↔ f x ≠ f y) :
    #G.edgeFinset ≤ turanNumber (Fintype.card V) r ∧
      (#G.edgeFinset = turanNumber (Fintype.card V) r →
        Nonempty (G ≃g turanGraph (Fintype.card V) r)) := by
  have hc : G.CliqueFree (r + 1) :=
    Colorable.cliqueFree ⟨Coloring.mk f fun h => (hG _ _).1 h⟩ (Nat.lt_succ_self r)
  exact ⟨hc.card_edgeFinset_le, fun he =>
    (isTuranMaximal_iff_nonempty_iso_turanGraph hr).1
      ⟨hc, fun _ _ h' => he ▸ h'.card_edgeFinset_le⟩⟩

/-- Turán's theorem: a graph on `n` vertices with no `K_{r+1}` has at most `t_r(n)` edges. -/
@[book "thm:tur-turan"]
theorem turan [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (h : G.CliqueFree (r + 1)) : #G.edgeFinset ≤ turanNumber (Fintype.card V) r :=
  h.card_edgeFinset_le

/-- Turán's theorem for extremal numbers: `ex(n, K_{r+1}) = t_r(n)` for `r ≥ 1`. -/
@[book "thm:tur-turan"]
theorem extremalNumber_complete (n r : ℕ) :
    extremalNumber n (⊤ : SimpleGraph (Fin (r + 2))) = turanNumber n (r + 1) := by
  rw [extremalNumber_top, Fintype.card_fin]
  rfl

/-- The Zykov symmetrization of `u` to `v` removes the edges at `u` and joins `u` to each
neighbour of `v`. -/
@[book "def:tur-symmetrization"]
def zykovBook (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ G.Adj v y)

/-- The extremal graph is unique: each graph on `n` vertices with no `K_{r+1}` and `t_r(n)`
edges is isomorphic to `T_r(n)`. -/
@[book "thm:tur-turan-unique"]
theorem turan_unique [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 0 < r)
    (h : G.CliqueFree (r + 1)) (he : #G.edgeFinset = turanNumber (Fintype.card V) r) :
    Nonempty (G ≃g turanGraph (Fintype.card V) r) :=
  (isTuranMaximal_iff_nonempty_iso_turanGraph hr).1
    ⟨h, fun _ _ h' => he ▸ h'.card_edgeFinset_le⟩

/-! ### The Caro-Wei bound -/

/-- The Caro-Wei bound inside a set `U` of vertices: `U` contains an independent set `s` with
`∑_{u ∈ U} 1 / (d_U(u) + 1) ≤ |s|`, where `d_U(u)` is the number of neighbours of `u` in `U`. -/
theorem caro_wei_finset (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ∃ s ⊆ U, G.IsIndepSet (s : Set V) ∧
      ∑ u ∈ U, (1 : ℝ) / (#{w ∈ U | G.Adj u w} + 1) ≤ #s := by
  classical
  induction U using Finset.strongInduction with
  | H U ih =>
  rcases U.eq_empty_or_nonempty with rfl | hU
  · exact ⟨∅, subset_refl _, by simp, by simp⟩
  obtain ⟨v, hvU, hvmin⟩ := U.exists_min_image (fun u => #{w ∈ U | G.Adj u w}) hU
  set U' := {u ∈ U | u ≠ v ∧ ¬ G.Adj v u} with hU'
  have hU'U : U' ⊂ U := filter_ssubset.2 ⟨v, hvU, by simp⟩
  have hvU' : v ∉ U' := by simp [hU']
  obtain ⟨s, hsU', hs, hsum⟩ := ih U' hU'U
  have hvs : v ∉ s := fun h => hvU' (hsU' h)
  refine ⟨insert v s, insert_subset hvU (hsU'.trans (filter_subset _ _)), ?_, ?_⟩
  · rw [isIndepSet_iff]
    intro x hx y hy hxy
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
    have hnv : ∀ z ∈ s, ¬ G.Adj v z := fun z hz => by
      have := hsU' hz
      simp only [hU', mem_filter] at this
      exact this.2.2
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hnv y hy
    · exact fun h => hnv x hx h.symm
    · exact hs hx hy hxy
  -- the vertices of `N[v]` contribute at most 1
  have hA : ∑ u ∈ U \ U', (1 : ℝ) / (#{w ∈ U | G.Adj u w} + 1) ≤ 1 := by
    have hcard : #(U \ U') ≤ #{w ∈ U | G.Adj v w} + 1 := by
      refine (card_le_card fun u hu => ?_).trans (card_insert_le v _)
      simp only [hU', mem_sdiff, mem_filter, not_and, not_not] at hu
      simp only [mem_insert, mem_filter]
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr ⟨hu.1, hu.2 hu.1 huv⟩
    calc ∑ u ∈ U \ U', (1 : ℝ) / (#{w ∈ U | G.Adj u w} + 1)
        ≤ ∑ _u ∈ U \ U', (1 : ℝ) / (#{w ∈ U | G.Adj v w} + 1) := by
          refine sum_le_sum fun u hu => one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast Nat.add_le_add_right (hvmin u (mem_sdiff.1 hu).1) 1
      _ = #(U \ U') / (#{w ∈ U | G.Adj v w} + 1 : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast hcard
  -- the other vertices have no more neighbours in `U'` than in `U`
  have hB : ∑ u ∈ U', (1 : ℝ) / (#{w ∈ U | G.Adj u w} + 1) ≤ #s := by
    refine le_trans (sum_le_sum fun u _ => one_div_le_one_div_of_le (by positivity) ?_) hsum
    exact_mod_cast Nat.add_le_add_right
      (card_le_card (filter_subset_filter _ (filter_subset _ U))) 1
  rw [card_insert_of_notMem hvs, Nat.cast_add, Nat.cast_one, add_comm (#s : ℝ),
    ← sum_sdiff (filter_subset _ U : U' ⊆ U)]
  exact add_le_add hA hB

/-- The Caro-Wei bound: every graph `G` satisfies `α(G) ≥ ∑_v 1 / (deg v + 1)`.

In Lean: `α(G)` is Mathlib's `SimpleGraph.indepNum`. -/
@[book "thm:tur-caro-wei"]
theorem caro_wei [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, (1 : ℝ) / (G.degree v + 1) ≤ G.indepNum := by
  classical
  obtain ⟨s, -, hs, hsum⟩ := caro_wei_finset G univ
  have hdeg : ∀ u, #{w ∈ (univ : Finset V) | G.Adj u w} = G.degree u := fun u => by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  simp only [hdeg] at hsum
  exact hsum.trans (by exact_mod_cast hs.card_le_indepNum)

/-- A graph with `n` vertices and average degree `d` has `α(G) ≥ n / (d + 1)`.

In Lean: the average degree is `d = (∑_v deg v) / n`. -/
@[book "cor:tur-independence"]
theorem caro_wei_average_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) / ((∑ v, (G.degree v : ℝ)) / Fintype.card V + 1) ≤ G.indepNum := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · simp [hn]
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hcs := sq_sum_div_le_sum_sq_div univ (fun _ => (1 : ℝ))
    (g := fun v => (G.degree v : ℝ) + 1) (fun v _ => by positivity)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, one_pow, sum_add_distrib] at hcs
  refine le_trans (le_of_eq ?_) (hcs.trans (caro_wei G))
  field_simp

/-! ### Stability -/

/-- Andrásfai, Erdős and Sós for triangles: a graph on `n` vertices with no triangle and with
minimum degree `δ(G) > 2n/5` is bipartite.

In Lean: the condition `δ(G) > 2n/5` is written `2n < 5 δ(G)`, and bipartite is
`G.IsBipartite`, which says that `G` is 2-colorable. -/
@[book "thm:tur-andrasfai"]
theorem andrasfai_erdos_sos [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.CliqueFree 3) (hδ : 2 * Fintype.card V < 5 * G.minDegree) : G.IsBipartite :=
  colorable_of_cliqueFree_lt_minDegree (r := 2) h (by omega)

/-- The blow-up of the 5-cycle with parts of size `t`: each vertex of `C_5` is replaced by an
independent set of `t` vertices, and each vertex of one set is joined to each vertex of the next
set around the cycle.

In Lean: the vertices are the pairs `(i, a)` with `i : ZMod 5` and `a : Fin t`, and `(i, a)` is
adjacent to `(j, b)` when `j = i + 1` or `i = j + 1`. -/
def blowupC5Book (t : ℕ) : SimpleGraph (ZMod 5 × Fin t) where
  Adj x y := x.1 - y.1 = 1 ∨ y.1 - x.1 = 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by simp only [sub_self, or_self] at h; exact absurd h (by decide)⟩

instance (t : ℕ) : DecidableRel (blowupC5Book t).Adj :=
  fun x y => inferInstanceAs (Decidable (x.1 - y.1 = 1 ∨ y.1 - x.1 = 1))

/-- The blow-up of `C_5`: let `t ≥ 1`. The blow-up of `C_5` with parts of size `t` has
`n = 5t` vertices, no triangle, and every degree is `2t = 2n/5`. It is not bipartite. -/
@[book "prop:tur-blowup"]
theorem blowupC5_props {t : ℕ} (ht : 1 ≤ t) :
    Fintype.card (ZMod 5 × Fin t) = 5 * t ∧ (blowupC5Book t).CliqueFree 3 ∧
      (∀ v, (blowupC5Book t).degree v = 2 * t) ∧ ¬ (blowupC5Book t).IsBipartite := by
  refine ⟨by simp [ZMod.card], ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 hs
    have key : ∀ i j k : ZMod 5, (i - j = 1 ∨ j - i = 1) → (i - k = 1 ∨ k - i = 1) →
        (j - k = 1 ∨ k - j = 1) → False := by decide
    exact key a.1 b.1 c.1 hab hac hbc
  · intro v
    have key : ∀ i j : ZMod 5, (i - j = 1 ∨ j - i = 1) ↔ (j = i + 1 ∨ j = i - 1) := by decide
    have hne : ∀ i : ZMod 5, i + 1 ≠ i - 1 := by decide
    have hN : (blowupC5Book t).neighborFinset v =
        ({v.1 + 1, v.1 - 1} : Finset (ZMod 5)) ×ˢ univ := by
      ext ⟨j, b⟩
      simp only [mem_neighborFinset, mem_product, mem_insert, mem_singleton, mem_univ, and_true]
      exact key v.1 j
    rw [← card_neighborFinset_eq_degree, hN, card_product, card_pair (hne v.1), card_univ,
      Fintype.card_fin]
  · rintro ⟨c⟩
    have h01 : c (0, ⟨0, ht⟩) ≠ c (1, ⟨0, ht⟩) :=
      c.valid (Or.inr (show (1 : ZMod 5) - 0 = 1 by decide))
    have h12 : c (1, ⟨0, ht⟩) ≠ c (2, ⟨0, ht⟩) :=
      c.valid (Or.inr (show (2 : ZMod 5) - 1 = 1 by decide))
    have h23 : c (2, ⟨0, ht⟩) ≠ c (3, ⟨0, ht⟩) :=
      c.valid (Or.inr (show (3 : ZMod 5) - 2 = 1 by decide))
    have h34 : c (3, ⟨0, ht⟩) ≠ c (4, ⟨0, ht⟩) :=
      c.valid (Or.inr (show (4 : ZMod 5) - 3 = 1 by decide))
    have h40 : c (4, ⟨0, ht⟩) ≠ c (0, ⟨0, ht⟩) :=
      c.valid (Or.inr (show (0 : ZMod 5) - 4 = 1 by decide))
    -- two colors: colors two steps apart are equal
    have key : ∀ a b d : Fin 2, a ≠ b → b ≠ d → a = d := by
      intro a b d h1 h2
      rw [Ne, Fin.ext_iff] at h1 h2
      have := a.isLt
      have := b.isLt
      have := d.isLt
      exact Fin.ext (by omega)
    exact h40 ((key _ _ _ h01 h12).trans (key _ _ _ h23 h34)).symm

/-! ### The polarity graph and the Turán density -/

/-- Let `p` be a prime. The polarity graph `ER_p` has the points of the projective plane over
`𝔽_p` as its vertices, and two different points `x` and `y` are adjacent when `x · y = 0`. -/
@[book "def:tur-polarity-graph"]
noncomputable def polarityGraphBook (p : ℕ) [Fact p.Prime] :
    SimpleGraph (Projectivization (ZMod p) (Fin 3 → ZMod p)) :=
  SimpleGraph.fromRel fun x y => dotProduct x.rep y.rep = 0

/-- The Turán density `π(H)`, the limit of `ex(n, H) / C(n, 2)`.

In Lean: Mathlib's `SimpleGraph.turanDensity`. -/
@[book "def:tur-turan-density"]
noncomputable abbrev turanDensityBook {W : Type*} (H : SimpleGraph W) : ℝ :=
  turanDensity H

/-! ### The Erdős-Stone theorem -/

/-- The Erdős-Stone theorem: let `r ≥ 1`, `t ≥ 1` and `ε > 0`. There is an `n₀` such that every
graph on `n ≥ n₀` vertices with at least `(1 - 1/r + ε) n²/2` edges contains `K_{r+1}(t)`.

In Lean: the statement is the form with a minimum degree: every graph on `n ≥ n₀` vertices with
`δ(G) ≥ (1 - 1/r + ε) n` contains `K_{r+1}(t)`. This form needs no bound on `r` and `t`. The graph
`K_{r+1}(t)` is Mathlib's `completeEquipartiteGraph (r + 1) t`, and `H ⊑ G` says that `G` contains a
copy of `H`.

Partial: The form of the theorem with an edge count is left out. -/
theorem erdos_stone_minDegree (r t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀, ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (1 - 1 / r + ε) * n ≤ G.minDegree → completeEquipartiteGraph (r + 1) t ⊑ G := by
  obtain ⟨n₀, h⟩ := Filter.eventually_atTop.1
    (eventually_completeEquipartiteGraph_isContained_of_minDegree hε r t)
  exact ⟨n₀, fun n hn G _ hδ => h n hn hδ⟩

end Math3.D3
