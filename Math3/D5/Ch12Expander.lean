/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Math3.D5.Ch02LinearCodes

/-!
# D5 Chapter 12: Expander codes

This module states and proves results of Chapter 12 of the volume D5.

* The Tanner graph of a check matrix, the binary code of a bipartite graph, and LDPC codes.
* The rate of the code of a graph from its degrees.
* Bipartite expanders and unique neighbours: expansion above `c / 2` gives unique neighbours,
  and so it gives a large minimum distance.
* Expander codes, the bit flipping algorithm (as a relation), and the check matrix of a code
  on the edges of a graph.

A bipartite graph with `n` positions and `m` checks is given by the set `G i` of the checks
that are joined to the position `i` (`BipGraphBook n m`).

Not stated here: the random graph and the expansion check algorithms, the theorem that random
graphs are expanders and its consequences, the explicit construction of Capalbo, Reingold, Vadhan
and Wigderson, the iteration of bit flipping with its correctness and linear running time, the
expander mixing lemma and the distance of Tanner codes, Zemor decoding, and the codes of
Spielman.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D5

open Finset Matrix Module

/-- A bipartite graph with `n` positions on the left and `m` checks on the right, given by the
set `G i` of the checks that are joined to the position `i`. -/
abbrev BipGraphBook (n m : ℕ) := Fin n → Finset (Fin m)

section Tanner

variable {F : Type*} [Field F] {n m : ℕ}

/-- **Tanner graph.** Let `H = (h_{ji})` be an `m × n` matrix over `𝔽_q`, and let
`C = {x ∈ 𝔽_q^n : H x^T = 0}`. The Tanner graph of `H` is the bipartite graph with the `n`
positions on the left and the `m` rows of `H`, called checks, on the right. Position `i` and
check `j` are joined exactly when `h_{ji} ≠ 0`. We also call it a Tanner graph of the code `C`.

In Lean: the field is any field `F`, and the graph is given by the set of checks of each
position (see `mem_tannerGraphBook`). -/
@[book "def:expc-tanner"]
def tannerGraphBook [DecidableEq F] (H : Matrix (Fin m) (Fin n) F) : BipGraphBook n m :=
  fun i => univ.filter fun j => H j i ≠ 0

theorem mem_tannerGraphBook [DecidableEq F] (H : Matrix (Fin m) (Fin n) F) (i : Fin n)
    (j : Fin m) : j ∈ tannerGraphBook H i ↔ H j i ≠ 0 := by
  simp [tannerGraphBook]

end Tanner

section Graphs

variable {n m : ℕ}

/-- The binary `m × n` matrix of a bipartite graph: the entry is 1 when check `j` and position
`i` are joined. -/
def incMatBook (G : BipGraphBook n m) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  fun j i => if j ∈ G i then 1 else 0

/-- The binary code `C(G)` of a bipartite graph `G`: the words `x` with `H x^T = 0` for the
binary matrix `H` of `G`. -/
def graphCodeBook (G : BipGraphBook n m) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.ker (incMatBook G).mulVecLin

theorem tannerGraphBook_incMatBook (G : BipGraphBook n m) :
    tannerGraphBook (incMatBook G) = G := by
  funext i
  ext j
  by_cases h : j ∈ G i <;> simp [tannerGraphBook, incMatBook, h]

theorem incMatBook_mulVec (G : BipGraphBook n m) (x : Fin n → ZMod 2) (j : Fin m) :
    (incMatBook G *ᵥ x) j = ∑ i ∈ univ.filter (fun i => j ∈ G i), x i := by
  simp only [mulVec, dotProduct, incMatBook, ite_mul, one_mul, zero_mul, sum_filter]

/-- A word lies in `C(G)` exactly when at each check the letters of the joined positions have
the sum 0. -/
theorem mem_graphCodeBook (G : BipGraphBook n m) (x : Fin n → ZMod 2) :
    x ∈ graphCodeBook G ↔ ∀ j, ∑ i ∈ univ.filter (fun i => j ∈ G i), x i = 0 := by
  rw [graphCodeBook, LinearMap.mem_ker, mulVecLin_apply, funext_iff]
  simp only [incMatBook_mulVec, Pi.zero_apply]

/-- The graph is `(c, d)`-regular: each position has degree `c` and each check has degree
`d`. -/
def IsBiregularBook (G : BipGraphBook n m) (c d : ℕ) : Prop :=
  (∀ i, #(G i) = c) ∧ ∀ j, #(univ.filter fun i => j ∈ G i) = d

/-- **LDPC code.** Let `c ≥ 1` and `d ≥ 1`. A Tanner graph is `(c, d)`-regular if each position
has degree `c` and each check has degree `d`. The binary code of a `(c, d)`-regular graph is a
low-density parity-check code, or LDPC code.

In Lean: `IsLDPCBook C c d` says that `c ≥ 1`, `d ≥ 1`, and `C` is the binary code
`graphCodeBook G` of some `(c, d)`-regular graph `G` (`IsBiregularBook`). -/
@[book "def:expc-ldpc"]
def IsLDPCBook (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (c d : ℕ) : Prop :=
  1 ≤ c ∧ 1 ≤ d ∧ ∃ (m : ℕ) (G : BipGraphBook n m), IsBiregularBook G c d ∧ C = graphCodeBook G

/-- The number of edges, counted at the positions and at the checks. -/
theorem sum_card_eq_sum_card_book (G : BipGraphBook n m) :
    ∑ i, #(G i) = ∑ j, #(univ.filter fun i => j ∈ G i) := by
  have h1 : ∀ i, (univ : Finset (Fin m)).bipartiteAbove (fun i j => j ∈ G i) i = G i := by
    intro i
    ext j
    simp [bipartiteAbove]
  calc ∑ i, #(G i)
      = ∑ i, #((univ : Finset (Fin m)).bipartiteAbove (fun i j => j ∈ G i) i) :=
        sum_congr rfl fun i _ => by rw [h1]
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i j => j ∈ G i)
      (s := univ) (t := univ)

/-- **The rate from the degrees.** Let `G` be a Tanner graph with `n` positions and `m` checks.

1. The code has rate at least `1 - m/n`.
2. If `G` is `(c, d)`-regular, then `m = cn/d`, so `C(G)` has rate at least `1 - c/d`.
3. If `G` is `(c, d)`-regular and `c` is even, then the dimension of `C(G)` is at least
   `n - m + 1`.

In Lean: with `k` the dimension of `C(G)`, part 1 is `n ≤ k + m`, part 2 is `m d = n c` and
`n d ≤ k d + n c`, and part 3 is `n + 1 ≤ k + m`. Part 3 uses `c ≥ 1` and `n ≥ 1` (which the
book assumes), and only the degrees of the positions. -/
@[book "prop:expc-ldpc-rate"]
theorem expc_ldpc_rate_book (G : BipGraphBook n m) :
    n ≤ finrank (ZMod 2) (graphCodeBook G) + m ∧
    (∀ c d, IsBiregularBook G c d →
      m * d = n * c ∧ n * d ≤ finrank (ZMod 2) (graphCodeBook G) * d + n * c) ∧
    (∀ c d, IsBiregularBook G c d → Even c → 1 ≤ c → 0 < n →
      n + 1 ≤ finrank (ZMod 2) (graphCodeBook G) + m) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (incMatBook G).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hr : finrank (ZMod 2) (LinearMap.range (incMatBook G).mulVecLin) ≤ m := by
    have := Submodule.finrank_le (LinearMap.range (incMatBook G).mulVecLin)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  have h1 : n ≤ finrank (ZMod 2) (graphCodeBook G) + m := by
    unfold graphCodeBook
    omega
  refine ⟨h1, fun c d hG => ?_, fun c d hG hc hc1 hn => ?_⟩
  · have hmd : m * d = n * c := by
      have h := sum_card_eq_sum_card_book G
      simp only [hG.1, hG.2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
      rw [h]
    refine ⟨hmd, ?_⟩
    have := Nat.mul_le_mul_right d h1
    rw [add_mul, hmd] at this
    exact this
  · have hm : 0 < m := by
      by_contra hm0
      have h0 := hG.1 ⟨0, hn⟩
      have hle := card_le_univ (G ⟨0, hn⟩)
      rw [Fintype.card_fin] at hle
      omega
    have hcol : ∀ i, ∑ j, incMatBook G j i = 0 := by
      intro i
      have hfil : (univ.filter fun j => j ∈ G i) = G i := by
        ext j
        simp
      simp only [incMatBook]
      rw [sum_boole, hfil, hG.1 i]
      exact ZMod.natCast_eq_zero_iff_even.2 hc
    have hne : LinearMap.range (incMatBook G).mulVecLin ≠ ⊤ := by
      intro htop
      have hmem : (Pi.single (⟨0, hm⟩ : Fin m) (1 : ZMod 2)) ∈
          LinearMap.range (incMatBook G).mulVecLin := by
        rw [htop]
        exact Submodule.mem_top
      obtain ⟨x, hx⟩ := hmem
      rw [mulVecLin_apply] at hx
      have hsum : ∑ j, (incMatBook G *ᵥ x) j = 0 := by
        simp only [mulVec, dotProduct]
        rw [sum_comm]
        simp only [← sum_mul, hcol, zero_mul, sum_const_zero]
      rw [hx] at hsum
      simp at hsum
    have hlt := Submodule.finrank_lt hne
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hlt
    unfold graphCodeBook
    omega

end Graphs

section Expanders

variable {n m : ℕ}

/-- The set `N(S)` of the checks that are joined to at least one position of `S`. -/
def nbrsBook (G : BipGraphBook n m) (S : Finset (Fin n)) : Finset (Fin m) :=
  S.biUnion G

/-- **Bipartite expander.** Let `c ≥ 1`, `0 < γ ≤ 1` and `0 < α < 1`. A bipartite graph with `n`
positions, each of degree `c`, is a `(c, γ, α)` bipartite expander if `|N(S)| > α c |S|` for
every nonempty set `S` of at most `γ n` positions.

In Lean: the conditions on `c`, `γ` and `α` are not part of the definition; results that need
them have them as hypotheses. -/
@[book "def:expc-expander"]
def IsExpanderBook (G : BipGraphBook n m) (c : ℕ) (γ α : ℝ) : Prop :=
  (∀ i, #(G i) = c) ∧
    ∀ S : Finset (Fin n), S.Nonempty → (#S : ℝ) ≤ γ * n → α * c * #S < #(nbrsBook G S)

/-- **Unique neighbour.** Let `S` be a set of positions. A unique neighbour of `S` is a check
that is joined to exactly one position of `S`.

In Lean: `uniqueNbrsBook G S` is the set of the unique neighbours of `S`. -/
@[book "def:expc-unique-neighbour"]
def uniqueNbrsBook (G : BipGraphBook n m) (S : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun j => #(S.filter fun i => j ∈ G i) = 1

/-- **Expansion gives unique neighbours.** Let `G` be a `(c, γ, α)` bipartite expander with
`α ≥ 1/2`. Then every nonempty set `S` of at most `γ n` positions has more than
`(2α - 1) c |S|` unique neighbours. In particular, it has at least one. -/
@[book "thm:expc-unique"]
theorem expc_unique_book {G : BipGraphBook n m} {c : ℕ} {γ α : ℝ}
    (hG : IsExpanderBook G c γ α) (hα : 1 / 2 ≤ α) {S : Finset (Fin n)} (hS : S.Nonempty)
    (hSγ : (#S : ℝ) ≤ γ * n) :
    (2 * α - 1) * c * #S < #(uniqueNbrsBook G S) ∧ 0 < #(uniqueNbrsBook G S) := by
  have hexp := hG.2 S hS hSγ
  set N := nbrsBook G S with hN
  set U := uniqueNbrsBook G S with hU
  have hdc : ∑ i ∈ S, #(N.bipartiteAbove (fun i j => j ∈ G i) i) =
      ∑ j ∈ N, #(S.bipartiteBelow (fun i j => j ∈ G i) j) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i j => j ∈ G i) (s := S) (t := N)
  have habove : ∀ i ∈ S, #(N.bipartiteAbove (fun i j => j ∈ G i) i) = c := by
    intro i hi
    have h : N.bipartiteAbove (fun i j => j ∈ G i) i = G i := by
      ext j
      rw [mem_bipartiteAbove, hN, nbrsBook, mem_biUnion]
      exact ⟨fun h => h.2, fun h => ⟨⟨i, hi, h⟩, h⟩⟩
    rw [h, hG.1 i]
  rw [sum_congr rfl habove, sum_const, smul_eq_mul] at hdc
  have hUN : U ⊆ N := by
    intro j hj
    rw [hU, uniqueNbrsBook, mem_filter] at hj
    obtain ⟨i, hi⟩ := card_pos.1 (by rw [hj.2]; exact Nat.one_pos :
      0 < #(S.filter fun i => j ∈ G i))
    rw [mem_filter] at hi
    exact mem_biUnion.2 ⟨i, hi.1, hi.2⟩
  have hpt : ∀ j ∈ N,
      2 ≤ #(S.bipartiteBelow (fun i j => j ∈ G i) j) + (if j ∈ U then 1 else 0) := by
    intro j hj
    obtain ⟨i, hi, hji⟩ := mem_biUnion.1 hj
    have hpos : 0 < #(S.bipartiteBelow (fun i j => j ∈ G i) j) :=
      card_pos.2 ⟨i, (mem_bipartiteBelow _).2 ⟨hi, hji⟩⟩
    by_cases hjU : j ∈ U
    · rw [ite_eq_left hjU]
      omega
    · rw [ite_eq_right hjU]
      have h1 : #(S.bipartiteBelow (fun i j => j ∈ G i) j) ≠ 1 := fun h => hjU (by
        rw [hU, uniqueNbrsBook, mem_filter]
        exact ⟨mem_univ _, h⟩)
      omega
  have hcount : ∑ j ∈ N, (if j ∈ U then 1 else 0) = #U := by
    rw [← card_filter]
    congr 1
    ext j
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hUN h, h⟩⟩
  have hsum := sum_le_sum hpt
  rw [sum_const, smul_eq_mul, sum_add_distrib, hcount, ← hdc] at hsum
  have hR : (#N : ℝ) * 2 ≤ #S * c + #U := by exact_mod_cast hsum
  have h1 : (2 * α - 1) * c * #S < #U := by linarith
  refine ⟨h1, ?_⟩
  have h0 : 0 ≤ (2 * α - 1) * c * #S :=
    mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have : (0 : ℝ) < #U := by linarith
  exact_mod_cast this

/-- **Expansion gives distance.** Let `H` be a matrix over `𝔽_q` whose Tanner graph is a
`(c, γ, α)` bipartite expander with `α ≥ 1/2`, and let `C = {x : H x^T = 0}`. Then every nonzero
codeword of `C` has weight more than `γ n`. So if `C ≠ {0}`, then `d(C) > γ n`.

In Lean: the field is any finite field `F`, the code is the kernel of `H`, and `d(C)` is
`minDistBook` of its set of codewords. -/
@[book "thm:expc-distance"]
theorem expc_distance_book {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (H : Matrix (Fin m) (Fin n) F) {c : ℕ} {γ α : ℝ}
    (hG : IsExpanderBook (tannerGraphBook H) c γ α) (hα : 1 / 2 ≤ α) :
    (∀ x ∈ LinearMap.ker H.mulVecLin, x ≠ 0 → γ * n < hammingNorm x) ∧
    (LinearMap.ker H.mulVecLin ≠ ⊥ →
      γ * n < minDistBook (codeWordsBook (LinearMap.ker H.mulVecLin))) := by
  have key : ∀ x ∈ LinearMap.ker H.mulVecLin, x ≠ 0 → γ * n < hammingNorm x := by
    intro x hx hx0
    by_contra hle
    push Not at hle
    set S : Finset (Fin n) := univ.filter fun i => x i ≠ 0 with hS
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra h
        push Not at h
        exact hx0 (funext h)
      exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
    have hSγ : (#S : ℝ) ≤ γ * n := hle
    obtain ⟨-, hpos⟩ := expc_unique_book hG hα hSne hSγ
    obtain ⟨j, hj⟩ := card_pos.1 hpos
    rw [uniqueNbrsBook, mem_filter] at hj
    obtain ⟨i₀, hi₀⟩ := card_eq_one.1 hj.2
    have hi₀mem : i₀ ∈ S.filter (fun i => j ∈ tannerGraphBook H i) := by
      rw [hi₀]
      exact mem_singleton_self _
    rw [mem_filter, mem_tannerGraphBook] at hi₀mem
    have hxi₀ : x i₀ ≠ 0 := (mem_filter.1 hi₀mem.1).2
    have hxj : (H *ᵥ x) j = 0 := by
      have := congrFun (LinearMap.mem_ker.1 hx) j
      simpa using this
    simp only [mulVec, dotProduct] at hxj
    rw [sum_eq_single i₀] at hxj
    · exact mul_ne_zero hi₀mem.2 hxi₀ hxj
    · intro i _ hne
      by_cases hxi : x i = 0
      · rw [hxi, mul_zero]
      · have hHi : H j i = 0 := by
          by_contra hHi
          have hmem : i ∈ S.filter (fun i => j ∈ tannerGraphBook H i) := by
            rw [mem_filter, mem_tannerGraphBook]
            exact ⟨mem_filter.2 ⟨mem_univ _, hxi⟩, hHi⟩
          rw [hi₀, mem_singleton] at hmem
          exact hne hmem
        rw [hHi, zero_mul]
    · intro h
      exact absurd (mem_univ i₀) h
  refine ⟨key, fun hne => ?_⟩
  rw [lcod_min_weight_book]
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hW : Set.Nonempty
      {w | ∃ c ∈ LinearMap.ker H.mulVecLin, c ≠ 0 ∧ hammingNorm c = w} :=
    ⟨_, b, hb, hb0, rfl⟩
  obtain ⟨c', hc', hc'0, hw⟩ := Nat.sInf_mem hW
  rw [← hw]
  exact key c' hc' hc'0

/-- **Expander code.** Let `G` be a `(c, γ, α)` bipartite expander with `α ≥ 1/2` and with
checks of degree at most `d`. The binary code `C(G)` is an expander code of `G`.

In Lean: `IsExpanderCodeBook C c d γ α` says that `α ≥ 1/2` and that `C = C(G)` for such a
graph `G`. -/
@[book "def:expc-expander-code"]
def IsExpanderCodeBook (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (c d : ℕ) (γ α : ℝ) : Prop :=
  1 / 2 ≤ α ∧ ∃ (m : ℕ) (G : BipGraphBook n m), IsExpanderBook G c γ α ∧
    (∀ j, #(univ.filter fun i => j ∈ G i) ≤ d) ∧ C = graphCodeBook G

end Expanders

section Flipping

variable {n m : ℕ}

/-- The number of unsatisfied checks of the position `i` for the word `y`: the checks of `i`
where the letters of the joined positions have the sum 1. -/
def unsatBook (G : BipGraphBook n m) (y : Fin n → ZMod 2) (i : Fin n) : ℕ :=
  #((G i).filter fun j => (incMatBook G *ᵥ y) j ≠ 0)

/-- The number of satisfied checks of the position `i` for the word `y`. -/
def satBook (G : BipGraphBook n m) (y : Fin n → ZMod 2) (i : Fin n) : ℕ :=
  #((G i).filter fun j => (incMatBook G *ᵥ y) j = 0)

/-- One step of bit flipping: a position with more unsatisfied than satisfied checks changes
its letter. -/
def FlipStepBook (G : BipGraphBook n m) (y y' : Fin n → ZMod 2) : Prop :=
  ∃ i, satBook G y i < unsatBook G y i ∧ y' = Function.update y i (y i + 1)

/-- **Bit flipping algorithm.** Let `G` be a Tanner graph and let `y` be a binary word. The bit
flipping algorithm repeats one step: choose a position that has more unsatisfied than
satisfied checks, and change its letter in `y`. It stops when no position has this property.

In Lean: the choice of the position is free, so the algorithm is a relation.
`FlipRunBook G y z` says that some run of the steps `FlipStepBook` leads from `y` to `z`, and
that it stops at `z`. -/
@[book "def:expc-flipping"]
def FlipRunBook (G : BipGraphBook n m) (y z : Fin n → ZMod 2) : Prop :=
  Relation.ReflTransGen (FlipStepBook G) y z ∧ ∀ i, unsatBook G z i ≤ satBook G z i

end Flipping

section EdgeCode

variable {R : Type*} [Zero R] {n N : ℕ}

/-- The list of the edges at the vertex `v`, in increasing order. An edge `e` joins the
vertices `(edges e).1` and `(edges e).2`. -/
def edgesAtBook (edges : Fin n → Fin N × Fin N) (v : Fin N) : List (Fin n) :=
  (List.finRange n).filter fun e => decide ((edges e).1 = v ∨ (edges e).2 = v)

/-- **The check matrix of a code on edges.**

1. input: the list of the `n` edges of `G` and a parity check matrix `H_0` of `C_0`
2. for each vertex `v` and for each row `(h_1, ..., h_d)` of `H_0`:
3. write a row of length `n` with the entry `h_k` in the place of the `k`-th edge at `v`, and 0
   elsewhere
4. output: the matrix of the `N (d - k_0)` rows

In Lean: the edges are a function `Fin n → Fin N × Fin N`, the order of the edges at a vertex is
the increasing order (`edgesAtBook`), `H_0` has `r` rows (`r = d - k_0`), and the rows of the
output are indexed by the pairs `(v, row of H_0)`. `edgeCheckMatBook_triangle` computes an
example. -/
@[book "alg:expc-tanner"]
def edgeCheckMatBook {r d : ℕ} (edges : Fin n → Fin N × Fin N) (H₀ : Matrix (Fin r) (Fin d) R) :
    Matrix (Fin N × Fin r) (Fin n) R :=
  fun p e => if e ∈ edgesAtBook edges p.1 then
    (if h : (edgesAtBook edges p.1).idxOf e < d then H₀ p.2 ⟨_, h⟩ else 0) else 0

/-- For the triangle and the inner code of the words of even weight of length 2, the output is
the matrix of the vertices and the edges. -/
theorem edgeCheckMatBook_triangle :
    edgeCheckMatBook ![((0 : Fin 3), (1 : Fin 3)), (1, 2), (0, 2)] !![(1 : ZMod 2), 1] =
      fun p e => if p.1 = ![(0 : Fin 3), 1, 0] e ∨ p.1 = ![(1 : Fin 3), 2, 2] e then 1 else 0 := by
  funext p e
  fin_cases p <;> fin_cases e <;> rfl

end EdgeCode

end Math3.D5
