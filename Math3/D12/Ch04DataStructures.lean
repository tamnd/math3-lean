/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finmap
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Fib.Basic
import Math3.Core

/-!
# D12 Chapter 4: data structures

This module states and proves results of Chapter 4 of the volume D12.

* Dictionaries and priority queues as abstract data types.
* Binary search trees, the in-order traversal and rotations.
* AVL trees and the Fibonacci bound on their nodes.
* Red-black trees and the bound `2 log₂(n + 1)` on their height.
* Universal families of hash functions and the expected length of a chain.
* The universal family `((ax + b) mod p) mod m`.

Not stated here: the costs of a binary min-heap, the union of binomial heaps, the depth of a
random search tree, and the expected number of probes with open addressing.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D12

open Finset

/-! ### Dictionaries and priority queues -/

/-- An **abstract data type** is a set of states together with a list of operations. Each
operation is given by its result and its effect on the state, and not by a method. A
**dictionary** has as its states the finite sets `S` of pairs `(k, v)` of a key and a value, with
at most one pair for each key. Its operations are Search(`k`), Insert(`k, v`) and Delete(`k`).
If the keys come from a totally ordered set, an ordered dictionary has the operations Min, Max,
Successor(`k`) and Predecessor(`k`) too.

In Lean: the states are Mathlib's finite maps `Finmap`. Search is `Finmap.lookup`, with `none`
for "absent". `dst_dictionary_ops` gives the effect of each operation. -/
@[book "def:dst-dictionary"]
abbrev DstDict (κ ν : Type*) := Finmap (fun _ : κ => ν)

section Dict

variable {κ ν : Type*} [DecidableEq κ]

/-- Search(`k`): the value of the pair with the key `k`, or `none`. -/
@[book "def:dst-dictionary"]
def dstSearch (k : κ) (S : DstDict κ ν) : Option ν := S.lookup k

/-- Insert(`k, v`): remove the pair with the key `k`, if there is one, and add `(k, v)`. -/
@[book "def:dst-dictionary"]
def dstInsert (k : κ) (v : ν) (S : DstDict κ ν) : DstDict κ ν := S.insert k v

/-- Delete(`k`): remove the pair with the key `k`, if there is one. -/
@[book "def:dst-dictionary"]
def dstDelete (k : κ) (S : DstDict κ ν) : DstDict κ ν := S.erase k

/-- Min, Max, Successor(`k`) and Predecessor(`k`) of an ordered dictionary, on its keys. -/
@[book "def:dst-dictionary"]
def dstOrderedOps [LinearOrder κ] (S : DstDict κ ν) (k : κ) :
    WithTop κ × WithBot κ × WithTop κ × WithBot κ :=
  (S.keys.min, S.keys.max, (S.keys.filter (k < ·)).min, (S.keys.filter (· < k)).max)

theorem dst_dictionary_ops (S : DstDict κ ν) (k k' : κ) (v : ν) (h : k' ≠ k) :
    dstSearch k (dstInsert k v S) = some v ∧ dstSearch k' (dstInsert k v S) = dstSearch k' S ∧
      dstSearch k (dstDelete k S) = none ∧ dstSearch k' (dstDelete k S) = dstSearch k' S :=
  ⟨Finmap.lookup_insert S, Finmap.lookup_insert_of_ne S h, Finmap.lookup_erase k S,
    Finmap.lookup_erase_ne h⟩

end Dict

section PQ

variable {ι κ : Type*} [DecidableEq ι] [LinearOrder κ]

/-- A **priority queue** stores a finite set of items, and each item `v` has a key `κ(v)` from a
totally ordered set. Its operations are Insert(`v, k`), Min, ExtractMin and DecreaseKey(`v, k`).
A meldable priority queue has the operation Union(`Q_1, Q_2`) too.

In Lean: a state is a finite map from the items to their keys. -/
@[book "def:dst-priority-queue"]
abbrev DstPQ (ι κ : Type*) := Finmap (fun _ : ι => κ)

/-- Insert(`v, k`): add the item `v` with `κ(v) = k`. -/
@[book "def:dst-priority-queue"]
def dstPQInsert (v : ι) (k : κ) (Q : DstPQ ι κ) : DstPQ ι κ := Q.insert v k

/-- Min: `v` is an item with the smallest key. -/
@[book "def:dst-priority-queue"]
def DstIsMinItem (Q : DstPQ ι κ) (v : ι) : Prop :=
  ∃ k, Q.lookup v = some k ∧ ∀ w k', Q.lookup w = some k' → k ≤ k'

/-- ExtractMin: remove the item `v`, an item with the smallest key. -/
@[book "def:dst-priority-queue"]
def dstExtractMin (Q : DstPQ ι κ) (v : ι) : DstPQ ι κ := Q.erase v

/-- DecreaseKey(`v, k`): for an item `v` in the queue and `k ≤ κ(v)`, set `κ(v) = k`. -/
@[book "def:dst-priority-queue"]
def dstDecreaseKey (Q : DstPQ ι κ) (v : ι) (k : κ) : DstPQ ι κ :=
  match Q.lookup v with
  | some k₀ => if k ≤ k₀ then Q.insert v k else Q
  | none => Q

/-- Union(`Q_1, Q_2`): one queue with the items of both. -/
@[book "def:dst-priority-queue"]
def dstMeld (Q₁ Q₂ : DstPQ ι κ) : DstPQ ι κ := Q₁ ∪ Q₂

end PQ

/-! ### Binary search trees -/

/-- Binary trees with a key at each node. -/
inductive DstTree (α : Type*)
  | nil
  | node (l : DstTree α) (k : α) (r : DstTree α)

variable {α : Type*}

/-- The in-order traversal: the left subtree, then the root, then the right subtree. -/
def DstTree.inorder : DstTree α → List α
  | .nil => []
  | .node l k r => l.inorder ++ k :: r.inorder

/-- A **binary search tree** is a binary tree with a key at each node, where the keys are
distinct and come from a totally ordered set. For each node `x`, every key in the left subtree of
`x` is less than the key of `x`, and every key in its right subtree is larger. -/
@[book "def:dst-bst"]
def DstIsBST [LinearOrder α] : DstTree α → Prop
  | .nil => True
  | .node l k r => DstIsBST l ∧ DstIsBST r ∧ (∀ x ∈ l.inorder, x < k) ∧ ∀ x ∈ r.inorder, k < x

/-- The in-order traversal visits the left subtree, then the root, then the right subtree, each
subtree in the same way. In a binary search tree it lists the keys in increasing order. A binary
tree with distinct keys is a binary search tree if and only if its in-order traversal lists the
keys in increasing order.

In Lean: "lists the keys in increasing order" is `Pairwise (· < ·)`, which also says that the keys
are distinct. -/
@[book "prop:dst-inorder"]
theorem dst_inorder [LinearOrder α] (t : DstTree α) :
    DstIsBST t ↔ t.inorder.Pairwise (· < ·) := by
  induction t with
  | nil => simp [DstIsBST, DstTree.inorder]
  | node l k r ihl ihr =>
    rw [DstIsBST, DstTree.inorder, List.pairwise_append, List.pairwise_cons, ← ihl, ← ihr]
    constructor
    · rintro ⟨hl, hr, hlk, hkr⟩
      refine ⟨hl, ⟨hkr, hr⟩, fun a ha b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hlk a ha
      · exact (hlk a ha).trans (hkr b hb)
    · rintro ⟨hl, ⟨hkr, hr⟩, hlr⟩
      exact ⟨hl, hr, fun a ha => hlr a ha k (by simp), hkr⟩

/-- The right rotation at the root. -/
def DstTree.rotateRight : DstTree α → DstTree α
  | .node (.node a x b) y c => .node a x (.node b y c)
  | t => t

/-- The left rotation at the root. -/
def DstTree.rotateLeft : DstTree α → DstTree α
  | .node a x (.node b y c) => .node (.node a x b) y c
  | t => t

/-- A rotation changes three links, in `O(1)` steps. It keeps the in-order sequence of the tree.
So a rotation in a binary search tree gives a binary search tree with the same keys.

Partial: The count of three changed links and of `O(1)` steps is left out, since the Lean trees
are values with no links. -/
@[book "prop:dst-rotation"]
theorem dst_rotation [LinearOrder α] (t : DstTree α) :
    t.rotateRight.inorder = t.inorder ∧ t.rotateLeft.inorder = t.inorder ∧
      (DstIsBST t → DstIsBST t.rotateRight ∧ DstIsBST t.rotateLeft) := by
  have h1 : t.rotateRight.inorder = t.inorder := by
    rcases t with _ | ⟨_ | ⟨a, x, b⟩, y, c⟩
    · rfl
    · rfl
    · simp [DstTree.rotateRight, DstTree.inorder]
  have h2 : t.rotateLeft.inorder = t.inorder := by
    rcases t with _ | ⟨a, x, _ | ⟨b, y, c⟩⟩
    · rfl
    · rfl
    · simp [DstTree.rotateLeft, DstTree.inorder]
  refine ⟨h1, h2, fun h => ?_⟩
  rw [dst_inorder] at h ⊢
  rw [dst_inorder, h1, h2]
  exact ⟨h, h⟩

/-! ### AVL trees -/

/-- The height plus one: the empty tree has `ht = 0`. -/
def DstTree.ht : DstTree α → ℕ
  | .nil => 0
  | .node l _ r => max l.ht r.ht + 1

/-- The number of nodes. -/
def DstTree.size : DstTree α → ℕ
  | .nil => 0
  | .node l _ r => l.size + r.size + 1

/-- At each node, the heights of the two subtrees differ by at most 1. -/
def DstIsBalanced : DstTree α → Prop
  | .nil => True
  | .node l _ r => DstIsBalanced l ∧ DstIsBalanced r ∧ l.ht ≤ r.ht + 1 ∧ r.ht ≤ l.ht + 1

/-- An **AVL tree** is a binary search tree in which, at each node, the heights of the left and
the right subtree differ by at most 1. The empty subtree has height `-1`.

In Lean: `DstTree.ht` is the height plus one, so that the empty tree has `ht = 0`. -/
@[book "def:dst-avl"]
def DstIsAVL [LinearOrder α] (t : DstTree α) : Prop :=
  DstIsBST t ∧ DstIsBalanced t

theorem dst_balanced_fib (t : DstTree α) (h : DstIsBalanced t) :
    Nat.fib (t.ht + 2) ≤ t.size + 1 := by
  induction t with
  | nil => simp [DstTree.ht, DstTree.size]
  | node l k r ihl ihr =>
    obtain ⟨hbl, hbr, h1, h2⟩ := h
    have il := ihl hbl
    have ir := ihr hbr
    change Nat.fib (max l.ht r.ht + 1 + 2) ≤ l.size + r.size + 1 + 1
    rcases le_total r.ht l.ht with hle | hle
    · rw [max_eq_left hle]
      have hm : Nat.fib (l.ht + 1) ≤ Nat.fib (r.ht + 2) := Nat.fib_mono (by omega)
      have hf : Nat.fib (l.ht + 1 + 2) = Nat.fib (l.ht + 1) + Nat.fib (l.ht + 2) :=
        Nat.fib_add_two
      omega
    · rw [max_eq_right hle]
      have hm : Nat.fib (r.ht + 1) ≤ Nat.fib (l.ht + 2) := Nat.fib_mono (by omega)
      have hf : Nat.fib (r.ht + 1 + 2) = Nat.fib (r.ht + 1) + Nat.fib (r.ht + 2) :=
        Nat.fib_add_two
      omega

/-- An AVL tree of height `h` has at least `F_{h+3} - 1` nodes, where `F_k` is the `k`-th
Fibonacci number. So an AVL tree of `n` nodes has the height
`h < 1.4405 log₂(n + 2) - 1.3277 < 1.45 log₂(n + 2)`.

In Lean: the height `h` is `t.ht - 1`, so `F_{h+3} = F_{t.ht + 2}`.

Partial: The bound on the height in terms of `log₂(n + 2)` is left out. -/
@[book "thm:dst-avl-height"]
theorem dst_avl_height [LinearOrder α] (t : DstTree α) (h : DstIsAVL t) :
    Nat.fib (t.ht + 2) ≤ t.size + 1 :=
  dst_balanced_fib t h.2

/-! ### Red-black trees -/

/-- The two colours. -/
inductive DstColor
  | red
  | black

/-- `1` for red and `0` for black. -/
def DstColor.isRed : DstColor → ℕ
  | .red => 1
  | .black => 0

/-- Binary trees whose inner nodes have a colour. The nil leaves are `nil`. -/
inductive DstRBTree (α : Type*)
  | nil
  | node (c : DstColor) (l : DstRBTree α) (k : α) (r : DstRBTree α)

/-- The colour of the root; the nil leaves are black. -/
def DstRBTree.color : DstRBTree α → DstColor
  | .nil => .black
  | .node c _ _ _ => c

/-- The tree without the colours. -/
def DstRBTree.toTree : DstRBTree α → DstTree α
  | .nil => .nil
  | .node _ l k r => .node l.toTree k r.toTree

/-- The number of inner nodes. -/
def DstRBTree.size : DstRBTree α → ℕ
  | .nil => 0
  | .node _ l _ r => l.size + r.size + 1

/-- The height: the number of links on a longest path from the root down to a nil leaf. -/
def DstRBTree.ht : DstRBTree α → ℕ
  | .nil => 0
  | .node _ l _ r => max l.ht r.ht + 1

/-- A red node has no red child. -/
def DstNoRedRed : DstRBTree α → Prop
  | .nil => True
  | .node .red l _ r => l.color = .black ∧ r.color = .black ∧ DstNoRedRed l ∧ DstNoRedRed r
  | .node .black l _ r => DstNoRedRed l ∧ DstNoRedRed r

/-- `DstBlackCount t n`: every path from the root of `t` down to a nil leaf meets `n` black inner
nodes, the root counted. -/
def DstBlackCount : DstRBTree α → ℕ → Prop
  | .nil, n => n = 0
  | .node .black l _ r, n => ∃ m, n = m + 1 ∧ DstBlackCount l m ∧ DstBlackCount r m
  | .node .red l _ r, n => DstBlackCount l n ∧ DstBlackCount r n

/-- A **red-black tree** is a binary search tree in which each inner node is red or black, and the
nil leaves are black, such that:
1. the root is black;
2. a red node has no red child;
3. for each node `x`, all paths from `x` down to a nil leaf meet the same number of black nodes.

This number, with `x` not counted and the nil leaf counted, is the black height `bh(x)`.

In Lean: the third condition at the root gives it at each node. The black height `bh(x)` is
`n - c + 1` when `DstBlackCount x n` and `c` is `1` for a black `x` and `0` for a red one. -/
@[book "def:dst-red-black"]
def DstIsRB [LinearOrder α] (t : DstRBTree α) : Prop :=
  DstIsBST t.toTree ∧ t.color = .black ∧ DstNoRedRed t ∧ ∃ n, DstBlackCount t n

theorem dst_blackCount_size (t : DstRBTree α) (n : ℕ) (h : DstBlackCount t n) :
    2 ^ n ≤ t.size + 1 := by
  induction t generalizing n with
  | nil =>
    simp only [DstBlackCount] at h
    simp [h, DstRBTree.size]
  | node c l k r ihl ihr =>
    cases c with
    | red =>
      obtain ⟨hl, hr⟩ := h
      have := ihl n hl
      have := ihr n hr
      simp only [DstRBTree.size]
      omega
    | black =>
      obtain ⟨m, rfl, hl, hr⟩ := h
      have := ihl m hl
      have := ihr m hr
      simp only [DstRBTree.size, pow_succ]
      omega

theorem dst_blackCount_ht (t : DstRBTree α) (n : ℕ) (hn : DstNoRedRed t)
    (h : DstBlackCount t n) : t.ht ≤ 2 * n + t.color.isRed := by
  induction t generalizing n with
  | nil => simp [DstRBTree.ht]
  | node c l k r ihl ihr =>
    cases c with
    | red =>
      obtain ⟨hlc, hrc, hnl, hnr⟩ := hn
      obtain ⟨hl, hr⟩ := h
      have il := ihl n hnl hl
      have ir := ihr n hnr hr
      rw [hlc] at il
      rw [hrc] at ir
      simp only [DstColor.isRed] at il ir
      simp only [DstRBTree.ht, DstRBTree.color, DstColor.isRed]
      omega
    | black =>
      obtain ⟨hnl, hnr⟩ := hn
      obtain ⟨m, rfl, hl, hr⟩ := h
      have il := ihl m hnl hl
      have ir := ihr m hnr hr
      have cl : l.color.isRed ≤ 1 := by cases l.color <;> simp [DstColor.isRed]
      have cr : r.color.isRed ≤ 1 := by cases r.color <;> simp [DstColor.isRed]
      simp only [DstRBTree.ht, DstRBTree.color, DstColor.isRed]
      omega

/-- A red-black tree with `n` inner nodes has a height of at most `2 log₂(n + 1)`. -/
@[book "thm:dst-red-black-height"]
theorem dst_red_black_height [LinearOrder α] (t : DstRBTree α) (h : DstIsRB t) :
    (t.ht : ℝ) ≤ 2 * Real.logb 2 (t.size + 1) := by
  obtain ⟨_, hb, hn, n, hc⟩ := h
  have h1 := dst_blackCount_ht t n hn hc
  rw [hb] at h1
  simp only [DstColor.isRed, add_zero] at h1
  have h2 := dst_blackCount_size t n hc
  have h3 : (n : ℝ) ≤ Real.logb 2 (t.size + 1) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast h2
  have h4 : (t.ht : ℝ) ≤ 2 * n := by exact_mod_cast h1
  linarith

/-! ### Universal hashing -/

/-- A family `H` of hash functions `U → {0, …, m - 1}` is universal if for all keys `x ≠ y` in
`U`, at most `|H|/m` of the functions `h ∈ H` have `h(x) = h(y)`. So for `h` drawn at random from
`H`, `Pr[h(x) = h(y)] ≤ 1/m` for all `x ≠ y`. **Universal hashing** draws the hash function at
random from a universal family.

In Lean: the family is indexed by a finite type `ι`, and the bound is written without a
division. -/
@[book "def:dst-universal-family"]
def DstIsUniversal {ι U : Type*} [Fintype ι] (m : ℕ) (h : ι → U → Fin m) : Prop :=
  ∀ x y, x ≠ y → #(univ.filter fun i => h i x = h i y) * m ≤ Fintype.card ι

theorem dst_chain_sum {ι U : Type*} [Fintype ι] {m : ℕ} {h : ι → U → Fin m}
    (hu : DstIsUniversal m h) (k : U) (T : Finset U) (hk : k ∉ T) :
    (∑ x ∈ T, #(univ.filter fun i => h i x = h i k)) * m ≤ #T * Fintype.card ι := by
  rw [Finset.sum_mul]
  calc ∑ x ∈ T, #(univ.filter fun i => h i x = h i k) * m ≤ ∑ _x ∈ T, Fintype.card ι :=
        Finset.sum_le_sum fun x hx => hu x k fun e => hk (e ▸ hx)
    _ = #T * Fintype.card ι := by rw [Finset.sum_const, smul_eq_mul]

/-- Let a table with chaining hold `n` keys in `m` slots, with `α = n/m`, and let `h` be drawn at
random from a universal family. For a key `k` not in the table, the chain `T[h(k)]` has an
expected length of at most `α`. For a key `k` in the table, the chain of `k` holds at most
`1 + α` keys in expectation. So each operation of the table costs `O(1 + α)` steps in
expectation, for every set of keys.

In Lean: the expectation is the mean over the family, and the chain of `k` under `h_i` holds the
keys `x ∈ S` with `h_i(x) = h_i(k)`.

Partial: The cost of the operations is left out. -/
@[book "thm:dst-chaining"]
theorem dst_chaining {ι U : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (hm : 0 < m) (h : ι → U → Fin m) (hu : DstIsUniversal m h) (S : Finset U) (k : U) :
    (k ∉ S → (∑ i, (#(S.filter fun x => h i x = h i k) : ℝ)) / Fintype.card ι ≤ #S / m) ∧
      (k ∈ S → (∑ i, (#(S.filter fun x => h i x = h i k) : ℝ)) / Fintype.card ι ≤
        1 + #S / m) := by
  classical
  have hswap : ∑ i, #(S.filter fun x => h i x = h i k) =
      ∑ x ∈ S, #(univ.filter fun i => h i x = h i k) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Nat.cast_sum, hswap]
  constructor
  · intro hk
    rw [div_le_div_iff₀ hN hm']
    exact_mod_cast dst_chain_sum hu k S hk
  · intro hk
    have hsplit : #(univ.filter fun i => h i k = h i k) +
        ∑ x ∈ S.erase k, #(univ.filter fun i => h i x = h i k) =
        ∑ x ∈ S, #(univ.filter fun i => h i x = h i k) :=
      Finset.add_sum_erase S (fun x => #(univ.filter fun i => h i x = h i k)) hk
    have hck : #(univ.filter fun i => h i k = h i k) = Fintype.card ι := by simp
    have h0 := dst_chain_sum hu k (S.erase k) (Finset.notMem_erase k S)
    have h1 : ((∑ x ∈ S.erase k, #(univ.filter fun i => h i x = h i k) : ℕ) : ℝ) * m ≤
        #S * Fintype.card ι := by
      exact_mod_cast h0.trans (Nat.mul_le_mul_right _ (Finset.card_erase_le))
    have h2 : ((∑ x ∈ S.erase k, #(univ.filter fun i => h i x = h i k) : ℕ) : ℝ) ≤
        #S * Fintype.card ι / m := by
      rw [le_div_iff₀ hm']
      exact h1
    rw [← hsplit, hck, Nat.cast_add, div_le_iff₀ hN, add_mul, one_mul, div_mul_eq_mul_div]
    linarith

/-- For `v < p`, at most `(p - 1)/m` numbers `k < p` other than `v` have `k ≡ v (mod m)`. -/
theorem dst_count_mod (p m v : ℕ) (hm : 0 < m) (hv : v < p) :
    #((range p).filter fun k => v ≠ k ∧ v % m = k % m) * m ≤ p - 1 := by
  have hS : (range p).filter (fun k => v ≠ k ∧ v % m = k % m) =
      ((range p).filter fun k => k ≡ v [MOD m]).erase v := by
    ext k
    rw [mem_filter, mem_erase, mem_filter, mem_range]
    unfold Nat.ModEq
    constructor
    · rintro ⟨hk, hne, he⟩
      exact ⟨Ne.symm hne, hk, he.symm⟩
    · rintro ⟨hne, hk, he⟩
      exact ⟨hk, Ne.symm hne, he.symm⟩
  have hmem : v ∈ (range p).filter fun k => k ≡ v [MOD m] := by
    rw [mem_filter, mem_range]
    exact ⟨hv, Nat.ModEq.refl v⟩
  rw [hS, card_erase_of_mem hmem, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hm]
  have h1 := Nat.div_add_mod p m
  split_ifs with h
  · rw [Nat.add_sub_cancel, mul_comm]
    generalize m * (p / m) = t at h1 ⊢
    generalize p % m = r at h1 h ⊢
    omega
  · rw [Nat.add_zero, Nat.sub_mul, one_mul, mul_comm]
    generalize m * (p / m) = t at h1 ⊢
    omega

/-- Let `p` be a prime, `U = {0, …, p - 1}`, and `2 ≤ m < p`. For `a ∈ {1, …, p - 1}` and
`b ∈ {0, …, p - 1}`, let `h_{a,b}(x) = ((ax + b) mod p) mod m`. The family of the `p(p - 1)`
functions `h_{a,b}` is universal.

In Lean: `U` is `ZMod p`, the family is indexed by the pairs `(a, b)` of `ZMod p` with
`a ≠ 0`, and `(ax + b) mod p` is the value of `ax + b` in `ZMod p`. The proof does not need
the bound `m < p`. -/
@[book "thm:dst-universal"]
theorem dst_universal (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m) :
    DstIsUniversal m (fun (i : {a : ZMod p // a ≠ 0} × ZMod p) (x : ZMod p) =>
      (⟨(i.1.1 * x + i.2).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m)) := by
  classical
  intro x y hxy
  have hm0 : 0 < m := by omega
  have hxy' : x - y ≠ 0 := sub_ne_zero.2 hxy
  -- the pairs `(r, s)` with `r ≠ s` and `r ≡ s (mod m)`
  let P : Finset (ZMod p × ZMod p) :=
    univ.filter fun rs => rs.1 ≠ rs.2 ∧ rs.1.val % m = rs.2.val % m
  have h1 : #(univ.filter fun i : {a : ZMod p // a ≠ 0} × ZMod p =>
      (⟨(i.1.1 * x + i.2).val % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨(i.1.1 * y + i.2).val % m, Nat.mod_lt _ hm0⟩) ≤ #P := by
    refine card_le_card_of_injOn (fun i => (i.1.1 * x + i.2, i.1.1 * y + i.2)) ?_ ?_
    · intro i hi
      simp only [mem_coe, mem_filter, mem_univ, true_and, Fin.mk.injEq] at hi
      simp only [P, mem_coe, mem_filter, mem_univ, true_and]
      refine ⟨fun e => ?_, hi⟩
      have h0 : i.1.1 * (x - y) = 0 := by linear_combination e
      rcases mul_eq_zero.1 h0 with h | h
      · exact i.1.2 h
      · exact hxy' h
    · intro i _ j _ e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have ha : i.1.1 = j.1.1 := by
        have h0 : (i.1.1 - j.1.1) * (x - y) = 0 := by linear_combination e1 - e2
        rcases mul_eq_zero.1 h0 with h | h
        · exact sub_eq_zero.1 h
        · exact absurd h hxy'
      have hb : i.2 = j.2 := by
        rw [ha] at e1
        exact add_left_cancel e1
      exact Prod.ext (Subtype.ext ha) hb
  have h2 : ∀ r : ZMod p, #(univ.filter fun s : ZMod p => r ≠ s ∧ r.val % m = s.val % m) * m ≤
      p - 1 := by
    intro r
    refine le_trans (Nat.mul_le_mul_right m ?_) (dst_count_mod p m r.val hm0 (ZMod.val_lt r))
    refine card_le_card_of_injOn ZMod.val ?_ ?_
    · intro s hs
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hs
      simp only [mem_coe, mem_filter, mem_range]
      exact ⟨ZMod.val_lt s, fun e => hs.1 (ZMod.val_injective p e), hs.2⟩
    · intro s _ t _ e
      exact ZMod.val_injective p e
  have hP : #P = ∑ r : ZMod p, #(univ.filter fun s : ZMod p => r ≠ s ∧ r.val % m = s.val % m) := by
    simp only [P, card_filter]
    exact Fintype.sum_prod_type _
  have hcard : Fintype.card ({a : ZMod p // a ≠ 0} × ZMod p) = p * (p - 1) := by
    rw [Fintype.card_prod, Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ _),
      card_univ, ZMod.card, mul_comm]
  refine le_trans (Nat.mul_le_mul_right m h1) ?_
  rw [hP, sum_mul, hcard]
  calc ∑ r : ZMod p, #(univ.filter fun s : ZMod p => r ≠ s ∧ r.val % m = s.val % m) * m
      ≤ ∑ _r : ZMod p, (p - 1) := sum_le_sum fun r _ => h2 r
    _ = p * (p - 1) := by rw [sum_const, card_univ, ZMod.card, smul_eq_mul]

end Math3.D12
