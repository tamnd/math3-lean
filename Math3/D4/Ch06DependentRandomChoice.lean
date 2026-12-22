/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# D4 Chapter 6: dependent random choice

This module states and proves results of Chapter 6 of the volume D4.

* The common neighbourhood `N(S)` of a set `S` of vertices, and of a list of vertices.
* The lemma of dependent random choice: when
  `d^t / n^{t - 1} - C(n, r) (m / n)^t ≥ a`, a graph with `n` vertices and average degree `d`
  has a set `U` of at least `a` vertices in which every `r` vertices have at least `m` common
  neighbours.
* The Ramsey number `r(H)` of a graph `H`.

The proof of the lemma counts the lists `T` of `t` vertices in place of a random list: the sum of
`|N(T)|` over all lists is `∑_v deg(v)^t`, and the sum of the number of bad `r`-sets in `N(T)`
is `∑_S |N(S)|^t` over the bad sets `S`.

Not stated here: the Turán numbers of bipartite graphs with bounded degree on one side, the
bound for `K_{s,t}`, and the Ramsey numbers of bipartite graphs with bounded degree.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D4

open Finset

section CommonNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Book: let `G` be a graph and `S` a set of vertices. The common neighborhood of `S` is
`N(S) = { v ∈ V(G) : v is adjacent to every vertex of S }`. -/
@[book "def:drch-common-neighborhood"]
def commonNbhdBook (S : Finset V) : Finset V :=
  {v | ∀ u ∈ S, G.Adj u v}

/-- Book: for a list `T` of vertices, possibly with repeats, `N(T)` is the common neighborhood
of the set of its entries. A list of length `t` is a map `Fin t → V`. -/
@[book "def:drch-common-neighborhood"]
def commonNbhdTupleBook {t : ℕ} (T : Fin t → V) : Finset V :=
  commonNbhdBook G (univ.image T)

theorem mem_commonNbhdBook {S : Finset V} {v : V} :
    v ∈ commonNbhdBook G S ↔ ∀ u ∈ S, G.Adj u v := by
  simp [commonNbhdBook]

theorem mem_commonNbhdTupleBook {t : ℕ} {T : Fin t → V} {v : V} :
    v ∈ commonNbhdTupleBook G T ↔ ∀ i, G.Adj (T i) v := by
  simp [commonNbhdTupleBook, commonNbhdBook]

/-- The book: `N(∅) = V(G)`. -/
theorem commonNbhdBook_empty : commonNbhdBook G ∅ = univ := by
  ext v
  simp [commonNbhdBook]

/-- The book: `N({v}) = N(v)`. -/
theorem commonNbhdBook_singleton (v : V) : commonNbhdBook G {v} = G.neighborFinset v := by
  ext u
  simp [commonNbhdBook]

/-- The number of lists of length `t` with all their entries in `s` is `|s|^t`. -/
theorem card_filter_tuple_mem {t : ℕ} (s : Finset V) :
    #(univ.filter (fun T : Fin t → V => ∀ i, T i ∈ s)) = #s ^ t := by
  have h : univ.filter (fun T : Fin t → V => ∀ i, T i ∈ s) = Fintype.piFinset (fun _ => s) := by
    ext T
    simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset]
  simp

/-- The sum of `|N(T)|` over the lists `T` of length `t` is `∑_v deg(v)^t`. -/
theorem sum_card_commonNbhdTupleBook (t : ℕ) :
    ∑ T : Fin t → V, #(commonNbhdTupleBook G T) = ∑ v, G.degree v ^ t := by
  have h1 : ∀ T : Fin t → V,
      #(commonNbhdTupleBook G T) = ∑ v, if ∀ i, G.Adj (T i) v then 1 else 0 := by
    intro T
    rw [← card_filter]
    congr 1
    ext v
    simp [mem_commonNbhdTupleBook]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_filter_tuple_mem, card_filter]
  refine Finset.sum_congr rfl fun T _ => if_congr ?_ rfl rfl
  simp only [SimpleGraph.mem_neighborFinset]
  exact forall_congr' fun i => G.adj_comm _ _

/-- For a family `B` of sets, the sum over the lists `T` of length `t` of the number of members
of `B` inside `N(T)` is `∑_{S ∈ B} |N(S)|^t`. -/
theorem sum_card_subset_commonNbhd (t : ℕ) (B : Finset (Finset V)) :
    ∑ T : Fin t → V, #(B.filter (fun S => S ⊆ commonNbhdTupleBook G T)) =
      ∑ S ∈ B, #(commonNbhdBook G S) ^ t := by
  simp only [card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← card_filter_tuple_mem, card_filter]
  refine Finset.sum_congr rfl fun T _ => if_congr ?_ rfl rfl
  simp only [Finset.subset_iff, mem_commonNbhdTupleBook, mem_commonNbhdBook]
  exact ⟨fun h i u hu => (h hu i).symm, fun h u hu i => (h i u hu).symm⟩

/-- The bad sets: the `r`-sets of vertices with fewer than `m` common neighbours. -/
def badSetsBook (r m : ℕ) : Finset (Finset V) :=
  (powersetCard r univ).filter (fun S => #(commonNbhdBook G S) < m)

end CommonNeighborhood

/-- One point of a nonempty set, as a set with one element, and the empty set for the empty
set. -/
noncomputable def pickBook {V : Type*} (S : Finset V) : Finset V :=
  if hS : S.Nonempty then {hS.choose} else ∅

theorem card_pickBook_le {V : Type*} (S : Finset V) : #(pickBook S) ≤ 1 := by
  unfold pickBook
  split_ifs <;> simp

theorem mem_pickBook {V : Type*} {S : Finset V} (hS : S.Nonempty) : hS.choose ∈ pickBook S := by
  simp [pickBook, hS]

section Lemma

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Book (dependent random choice): let `a, m, n, r, t` be positive integers, and let `G` be a
graph with `n` vertices and average degree `d`. Suppose that
`d^t / n^{t - 1} - C(n, r) (m / n)^t ≥ a`. Then `G` has a set `U` of at least `a` vertices such
that every `r` vertices of `U` have at least `m` common neighbors.
Here `d = (∑_v deg(v)) / n`, and `a` and `m` may also be `0`. -/
@[book "thm:drch-lemma"]
theorem dependent_random_choice_book {a m r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    (h : (a : ℝ) ≤ ((∑ v, (G.degree v : ℝ)) / Fintype.card V) ^ t /
        (Fintype.card V : ℝ) ^ (t - 1) -
      ((Fintype.card V).choose r : ℝ) * ((m : ℝ) / Fintype.card V) ^ t) :
    ∃ U : Finset V, a ≤ #U ∧ ∀ S ⊆ U, #S = r → m ≤ #(commonNbhdBook G S) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine ⟨∅, le_rfl, fun S hS hSr => ?_⟩
    rw [Finset.subset_empty.mp hS, card_empty] at hSr
    omega
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n := ⟨_, rfl⟩
  rw [hn] at h
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have h1 : (a : ℝ) ≤ 0 := by
        simpa [ht.ne', Nat.choose_eq_zero_of_lt hr] using h
      have h2 : (0 : ℝ) < a := by exact_mod_cast ha
      linarith
    · exact h0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  have hX := sum_card_commonNbhdTupleBook G (k + 1)
  have hY := sum_card_subset_commonNbhd G (k + 1) (badSetsBook G r m)
  -- the mean of the powers of the degrees
  have hpow : (∑ v, (G.degree v : ℝ)) ^ (k + 1) / (n : ℝ) ^ k ≤
      ∑ v, (G.degree v : ℝ) ^ (k + 1) := by
    have := pow_sum_div_card_le_sum_pow (s := (univ : Finset V))
      (f := fun v => (G.degree v : ℝ)) (fun v _ => by positivity) k
    rwa [card_univ, hn] at this
  -- the bad sets
  have hYle : ∑ S ∈ badSetsBook G r m, (#(commonNbhdBook G S) : ℝ) ^ (k + 1) ≤
      (n.choose r : ℝ) * (m : ℝ) ^ (k + 1) := by
    calc ∑ S ∈ badSetsBook G r m, (#(commonNbhdBook G S) : ℝ) ^ (k + 1)
        ≤ ∑ _S ∈ badSetsBook G r m, (m : ℝ) ^ (k + 1) := by
          refine sum_le_sum fun S hS => ?_
          have hlt : #(commonNbhdBook G S) < m := (mem_filter.mp hS).2
          have hle : (#(commonNbhdBook G S) : ℝ) ≤ m := by exact_mod_cast hlt.le
          gcongr
      _ = #(badSetsBook G r m) * (m : ℝ) ^ (k + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (n.choose r : ℝ) * (m : ℝ) ^ (k + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hB : #(badSetsBook G r m) ≤ n.choose r := by
            calc #(badSetsBook G r m) ≤ #(powersetCard r (univ : Finset V)) :=
                  card_filter_le _ _
              _ = n.choose r := by rw [card_powersetCard, card_univ, hn]
          exact_mod_cast hB
  -- the hypothesis times `n^t`
  have hscale : (n : ℝ) ^ (k + 1) * a ≤
      (∑ v, (G.degree v : ℝ)) ^ (k + 1) / (n : ℝ) ^ k - (n.choose r : ℝ) * (m : ℝ) ^ (k + 1) := by
    have e : (n : ℝ) ^ (k + 1) * (((∑ v, (G.degree v : ℝ)) / n) ^ (k + 1) / (n : ℝ) ^ k -
        (n.choose r : ℝ) * ((m : ℝ) / n) ^ (k + 1)) =
        (∑ v, (G.degree v : ℝ)) ^ (k + 1) / (n : ℝ) ^ k -
          (n.choose r : ℝ) * (m : ℝ) ^ (k + 1) := by
      rw [div_pow, div_pow]
      field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  -- the sum over all lists
  have hsum : ∑ _T : Fin (k + 1) → V, (a : ℝ) ≤
      ∑ T : Fin (k + 1) → V, ((#(commonNbhdTupleBook G T) : ℝ) -
        #((badSetsBook G r m).filter (fun S => S ⊆ commonNbhdTupleBook G T))) := by
    have hconst : ∑ _T : Fin (k + 1) → V, (a : ℝ) = (n : ℝ) ^ (k + 1) * a := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, hn, nsmul_eq_mul,
        Nat.cast_pow]
    have hX' : ∑ T : Fin (k + 1) → V, (#(commonNbhdTupleBook G T) : ℝ) =
        ∑ v, (G.degree v : ℝ) ^ (k + 1) := by
      exact_mod_cast hX
    have hY' : ∑ T : Fin (k + 1) → V,
        (#((badSetsBook G r m).filter (fun S => S ⊆ commonNbhdTupleBook G T)) : ℝ) =
        ∑ S ∈ badSetsBook G r m, (#(commonNbhdBook G S) : ℝ) ^ (k + 1) := by
      exact_mod_cast hY
    rw [hconst, sum_sub_distrib, hX', hY']
    linarith
  have hne : (univ : Finset (Fin (k + 1) → V)).Nonempty := by
    have : Nonempty V := Fintype.card_pos_iff.mp (hn ▸ hn0)
    exact univ_nonempty
  obtain ⟨T, -, hT⟩ := exists_le_of_sum_le hne hsum
  have hnat : a + #((badSetsBook G r m).filter (fun S => S ⊆ commonNbhdTupleBook G T)) ≤
      #(commonNbhdTupleBook G T) := by
    have hT' : (a : ℝ) + #((badSetsBook G r m).filter (fun S => S ⊆ commonNbhdTupleBook G T)) ≤
        #(commonNbhdTupleBook G T) := by linarith
    exact_mod_cast hT'
  -- delete one vertex of each bad set inside `N(T)`
  have hR : #(((badSetsBook G r m).filter (fun S => S ⊆ commonNbhdTupleBook G T)).biUnion
      pickBook) ≤ #((badSetsBook G r m).filter (fun S => S ⊆ commonNbhdTupleBook G T)) := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum fun S _ => card_pickBook_le S).trans ?_
    simp
  refine ⟨commonNbhdTupleBook G T \
    ((badSetsBook G r m).filter (fun S => S ⊆ commonNbhdTupleBook G T)).biUnion pickBook,
    ?_, ?_⟩
  · have := le_card_sdiff (((badSetsBook G r m).filter
      (fun S => S ⊆ commonNbhdTupleBook G T)).biUnion pickBook) (commonNbhdTupleBook G T)
    omega
  · intro S hS hSr
    by_contra hlt
    rw [not_le] at hlt
    have hSB : S ∈ (badSetsBook G r m).filter (fun S => S ⊆ commonNbhdTupleBook G T) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hSr⟩, hlt⟩,
        hS.trans sdiff_subset⟩
    have hSne : S.Nonempty := card_pos.mp (hSr ▸ hr)
    have hpick : hSne.choose ∈
        ((badSetsBook G r m).filter (fun S => S ⊆ commonNbhdTupleBook G T)).biUnion pickBook :=
      mem_biUnion.mpr ⟨S, hSB, mem_pickBook hSne⟩
    exact (mem_sdiff.mp (hS hSne.choose_spec)).2 hpick

end Lemma

/-! ## Ramsey numbers of graphs -/

/-- A monochromatic copy of `H` in a colouring `c` of the edges of `K_N` in two colours: an
injective map of the vertices of `H` into `[N]` that sends all the edges of `H` to edges of one
colour. -/
def HasMonochromaticCopyBook {W : Type*} (H : SimpleGraph W) {N : ℕ}
    (c : Sym2 (Fin N) → Bool) : Prop :=
  ∃ (b : Bool) (f : W ↪ Fin N), ∀ u v, H.Adj u v → c s(f u, f v) = b

/-- Book: the **Ramsey number of a graph** `H`, written `r(H)`, is the least positive integer
`N` such that every coloring of the edges of `K_N` in red and blue has a monochromatic copy of
`H`. The colours are `true` and `false`, and the value of `c` on the pairs `s(v, v)` plays no
part. The value is `0` when there is no such `N`. -/
@[book "def:drch-graph-ramsey"]
noncomputable def graphRamseyBook {W : Type*} (H : SimpleGraph W) : ℕ :=
  sInf {N | 0 < N ∧ ∀ c : Sym2 (Fin N) → Bool, HasMonochromaticCopyBook H c}

end Math3.D4
