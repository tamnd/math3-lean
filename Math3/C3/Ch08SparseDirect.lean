/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.WellFounded
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 8: Sparse Direct Methods

This file states the chapter on sparse direct methods. It covers:

* the compressed sparse row format,
* the graph of a matrix,
* the elimination tree,
* the envelope of a matrix, and the theorem that the fill stays in the envelope,
* vertex separators and nested dissection.

Not stated here: the cost of the product in the compressed sparse row format, the edges of the
elimination graphs, the fill path theorem, the band order of the grid, the results on climbing
the elimination tree, the rows of `L` as subtrees, the symbolic factorization, the arrow matrix,
the fill of a separator, the counts for nested dissection of the grid, the lower bound of
Hoffman, Martin and Rose and the planar separator theorem. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Finset Matrix

namespace Math3.C3

/-- The three arrays of the compressed sparse row format: `nnz` stored values `val`, their
columns `col`, and the `n + 1` row pointers `rowPtr`. -/
structure SpmCSR (n : ℕ) where
  /-- The number of stored entries. -/
  nnz : ℕ
  /-- The stored values, row by row. -/
  val : Fin nnz → ℝ
  /-- The column of each stored value. -/
  col : Fin nnz → Fin n
  /-- The row pointers. -/
  rowPtr : Fin (n + 1) → ℕ

/-- **Compressed sparse row format.** Let $A$ be an $n \times n$ matrix, with rows and columns
counted from 0. The compressed sparse row format of $A$ is three arrays. `Val` holds the stored
values row by row, and `Col[p]` is the column of `Val[p]`. `RowPtr` has length $n + 1$, with
`RowPtr[0]` $= 0$, and the entries of row $i$ are those with
$\mathrm{RowPtr}[i] \le p < \mathrm{RowPtr}[i + 1]$. So `RowPtr[n]` $= \operatorname{nnz}(A)$. In
each row the columns are in increasing order.

In Lean: `SpmCSRFormat A c` says that the arrays `c` are the compressed sparse row format of `A`:
the pointers start at 0, end at the number of stored entries and increase; the stored entries of
row `i` are its nonzero entries, each stored once with its column, in increasing order of the
columns. -/
@[book "def:spm-csr"]
def SpmCSRFormat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : SpmCSR n) : Prop :=
  c.rowPtr 0 = 0 ∧ c.rowPtr (Fin.last n) = c.nnz ∧ Monotone c.rowPtr ∧
    (∀ p, c.val p ≠ 0) ∧
    (∀ (i : Fin n) (p : Fin c.nnz), c.rowPtr i.castSucc ≤ p → (p : ℕ) < c.rowPtr i.succ →
      A i (c.col p) = c.val p) ∧
    (∀ (i : Fin n) (p q : Fin c.nnz), c.rowPtr i.castSucc ≤ p → p < q →
      (q : ℕ) < c.rowPtr i.succ → c.col p < c.col q) ∧
    ∀ i j, A i j ≠ 0 → ∃ p : Fin c.nnz, c.rowPtr i.castSucc ≤ p ∧ (p : ℕ) < c.rowPtr i.succ ∧
      c.col p = j

/-- **Graph of a matrix.** Let $A$ be an $n \times n$ matrix with a symmetric sparsity pattern.
The graph of a matrix $A$ is the graph $G(A)$ with the vertices $1, \dots, n$ and an edge
$\{i, j\}$ for each pair $i \ne j$ with $a_{ij} \ne 0$.

In Lean: the vertices are `Fin n`, counted from 0. The edge `{i, j}` is there when `a i j ≠ 0` or
`a j i ≠ 0`, which for a symmetric pattern is the same as `a i j ≠ 0`. -/
@[book "def:spm-matrix-graph"]
def spmGraph {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => A i j ≠ 0

/-- The parent of the column `j` in the elimination tree: the least `i > j` with `l i j ≠ 0`,
or `none` when column `j` has no nonzero below the diagonal. -/
noncomputable def spmParent {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    Option (Fin n) :=
  if h : (univ.filter fun i => j < i ∧ L i j ≠ 0).Nonempty then
    some ((univ.filter fun i => j < i ∧ L i j ≠ 0).min' h)
  else none

/-- **Elimination tree.** Let $A = LL^{\mathsf T}$. For each column $j$ with a nonzero below the
diagonal, the parent of $j$ is
$$\operatorname{parent}(j) = \min \{ i > j : l_{ij} \ne 0 \}.$$
A column with no nonzero below the diagonal is a root. The elimination tree of $A$ is the graph on
the vertices $1, \dots, n$ with an edge from each $j$ to its parent.

In Lean: `spmEliminationTree L` is the graph on `Fin n` with an edge between each `j` and its
parent `spmParent L j`; the roots are the `j` with `spmParent L j = none`. -/
@[book "def:spm-elimination-tree"]
noncomputable def spmEliminationTree {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun j i => spmParent L j = some i

/-- The first column `f i` of row `i`: the least `j` with `a i j ≠ 0`. The diagonal is nonzero,
so adding `i` itself to the set changes nothing and makes the set nonempty. -/
noncomputable def spmFirst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Fin n :=
  (univ.filter fun j => A i j ≠ 0 ∨ j = i).min' ⟨i, by simp⟩

/-- **Envelope.** Let $A$ be symmetric with a nonzero diagonal. For each row $i$, let
$f_i = \min \{ j : a_{ij} \ne 0 \}$, so $f_i \le i$. The envelope of a matrix $A$ is the set
$$\operatorname{Env}(A) = \{ (i, j) : f_i \le j < i \}.$$
Its size is $\lvert \operatorname{Env}(A) \rvert = \sum_i (i - f_i)$, and the half-bandwidth is
$\beta = \max_i (i - f_i)$.

In Lean: `spmEnvelope A`, with `f i = spmFirst A i`. -/
@[book "def:spm-envelope"]
noncomputable def spmEnvelope {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n × Fin n) :=
  {p | spmFirst A p.1 ≤ p.2 ∧ p.2 < p.1}

theorem spm_first_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (hj : j < spmFirst A i) : A i j = 0 := by
  by_contra h
  have := Finset.min'_le (univ.filter fun j => A i j ≠ 0 ∨ j = i) j (by simp [h])
  exact absurd hj (not_lt.mpr this)

theorem spm_first_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (hA : A i i ≠ 0) :
    A i (spmFirst A i) ≠ 0 := by
  have h := Finset.min'_mem (univ.filter fun j => A i j ≠ 0 ∨ j = i) ⟨i, by simp⟩
  rw [Finset.mem_filter] at h
  rcases h.2 with h | h
  · exact h
  · rw [show spmFirst A i = i from h]
    exact hA

/-- **Fill stays in the envelope.** Let $A$ be symmetric positive definite with
$A = LL^{\mathsf T}$. If $l_{ij} \ne 0$ with $j < i$, then $(i, j) \in \operatorname{Env}(A)$.
Moreover $l_{i f_i} \ne 0$, so row $i$ of $L$ starts in the same column $f_i$ as row $i$ of $A$.

In Lean: `L` is lower triangular with a nonzero diagonal, as the Cholesky factor is, and
`A = L Lᵀ`; such an `A` is symmetric positive definite. -/
@[book "thm:spm-envelope-fill"]
theorem spm_envelope_fill {n : ℕ} (A L : Matrix (Fin n) (Fin n) ℝ)
    (hL : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i ≠ 0) (hA : A = L * Lᵀ) :
    (∀ i j, j < i → L i j ≠ 0 → (i, j) ∈ spmEnvelope A) ∧ ∀ i, L i (spmFirst A i) ≠ 0 := by
  have hsum : ∀ i j, (∀ k < j, L i k = 0) → A i j = L i j * L j j := by
    intro i j hk
    rw [hA, Matrix.mul_apply, Finset.sum_eq_single j, transpose_apply]
    · intro k _ hkj
      rcases lt_or_gt_of_ne hkj with h | h
      · rw [hk k h, zero_mul]
      · rw [transpose_apply, hL j k h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hAii : ∀ i, A i i ≠ 0 := by
    intro i
    have hle : L i i * L i i ≤ ∑ k, L i k * L i k :=
      Finset.single_le_sum (f := fun k => L i k * L i k) (fun k _ => mul_self_nonneg (L i k))
        (Finset.mem_univ i)
    have hpos : 0 < L i i * L i i := mul_self_pos.mpr (hd i)
    have hAi : A i i = ∑ k, L i k * L i k := by
      simp only [hA, Matrix.mul_apply, transpose_apply]
    rw [hAi]
    exact (hpos.trans_le hle).ne'
  have hzero : ∀ i j, j < spmFirst A i → L i j = 0 := by
    intro i j
    refine WellFoundedLT.induction (motive := fun j => j < spmFirst A i → L i j = 0) j
      fun j ih hj => ?_
    have h0 : L i j * L j j = 0 := by
      rw [← hsum i j fun k hk => ih k hk (hk.trans hj)]
      exact spm_first_lt A i j hj
    exact (mul_eq_zero.mp h0).resolve_right (hd j)
  refine ⟨fun i j hji hL0 => ?_, fun i => ?_⟩
  · change spmFirst A i ≤ j ∧ j < i
    exact ⟨not_lt.mp fun h => hL0 (hzero i j h), hji⟩
  · have h := spm_first_ne A i (hAii i)
    rw [hsum i (spmFirst A i) fun k hk => hzero i k hk] at h
    exact left_ne_zero_of_mul h

/-- **Vertex separator.** Let $G$ be a graph with the vertex set $V$. A vertex separator of $G$ is
a set $S \subseteq V$ such that $V \setminus S$ is the union of two disjoint sets $V_1$ and $V_2$
with no edge between $V_1$ and $V_2$.

In Lean: `SpmSeparator G S`. -/
@[book "def:spm-separator"]
def SpmSeparator {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ V₁ V₂ : Set V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Sᶜ ∧ ∀ u ∈ V₁, ∀ w ∈ V₂, ¬ G.Adj u w

/-- **Nested dissection.** Nested dissection orders a graph as follows. Find a separator $S$ with
the parts $V_1$ and $V_2$. Order $V_1$ and then $V_2$ by nested dissection, and give the vertices
of $S$ the last numbers. A graph with no edge is ordered in any way.

In Lean: `SpmNestedDissection G U l` says that the list `l`, from the first number to the last, is
an order of the vertex set `U` of the subgraph of `G` that nested dissection can give. -/
@[book "def:spm-nested-dissection"]
inductive SpmNestedDissection {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    Finset V → List V → Prop
  /-- A set with no edge, ordered in any way. -/
  | noEdge (U : Finset V) (l : List V) : (∀ u ∈ U, ∀ w ∈ U, ¬ G.Adj u w) → l.Nodup →
      l.toFinset = U → SpmNestedDissection G U l
  /-- A separator `S` of `U` with the parts `V₁` and `V₂`: order `V₁`, then `V₂`, then `S`. -/
  | split (U S V₁ V₂ : Finset V) (l₁ l₂ lS : List V) : Disjoint V₁ V₂ → Disjoint V₁ S →
      Disjoint V₂ S → V₁ ∪ V₂ ∪ S = U → (∀ u ∈ V₁, ∀ w ∈ V₂, ¬ G.Adj u w) →
      SpmNestedDissection G V₁ l₁ → SpmNestedDissection G V₂ l₂ → lS.Nodup → lS.toFinset = S →
      SpmNestedDissection G U (l₁ ++ l₂ ++ lS)

end Math3.C3
