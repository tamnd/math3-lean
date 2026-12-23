/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Hom.Basic
import Math3.Core

/-!
# D2 Chapter 3: Permutation Statistics

The statements of Chapter 3 of D2 Combinatorics. A permutation of `[n]` is a permutation
`w : Equiv.Perm (Fin n)`, and its word is `w 0, w 1, …, w (n - 1)`. The places of the word are
numbered from `0` in Lean and from `1` in the book; the descent set and the major index keep the
numbers of the book.

These statements are not stated here: the Lehmer code as a bijection `prop:pst-lehmer-bijection`,
the generating functions `thm:pst-inversion-gf`, `thm:pst-macmahon` and `cor:pst-mahonian`, the
bijection of Foata `thm:pst-foata`, the Eulerian numbers and polynomials
(`prop:pst-eulerian-recurrence`, `thm:pst-worpitzky`, `thm:pst-eulerian-gf`), the fundamental
bijection (`thm:pst-fundamental-bijection`, `cor:pst-exc-eulerian`), and the patterns
(`thm:pst-avoid-132`, `thm:pst-stack-sortable`, `thm:pst-marcus-tardos`).
-/

namespace Math3.D2

open Finset Equiv

variable {n : ℕ}

/-! ### Statistics and inversions -/

/-- A permutation statistic assigns to each permutation `w` a number `st(w) ≥ 0`. Its distribution
on `S_n` is the list of the numbers `|{w ∈ S_n : st(w) = k}|`.

In Lean: a statistic on `S_n` is a function `Equiv.Perm (Fin n) → ℕ`, and this is the number of
the permutations with the value `k`. The generating polynomial is `genPolyBook`. -/
@[book "def:pst-statistic"]
def distributionBook (st : Perm (Fin n) → ℕ) (k : ℕ) : ℕ :=
  #{w | st w = k}

/-- The generating polynomial `∑_{w ∈ S_n} q^{st(w)}` of a statistic. -/
@[book "def:pst-statistic"]
noncomputable def genPolyBook (st : Perm (Fin n) → ℕ) : Polynomial ℤ :=
  ∑ w, Polynomial.X ^ st w

/-- An inversion of `w` is a pair `(i, j)` of places with `i < j` and `w_i > w_j`, and `inv(w)` is
the number of the inversions. -/
@[book "def:pst-inversion"]
def invBook (w : Perm (Fin n)) : ℕ :=
  #{p : Fin n × Fin n | p.1 < p.2 ∧ w p.2 < w p.1}

/-- The sign of a permutation of `Fin n` is the function `Equiv.Perm.signAux` of Mathlib, which
counts the pairs `j < i` with `w i ≤ w j`. -/
theorem sign_eq_signAux_book (w : Perm (Fin n)) : Perm.sign w = Perm.signAux w := by
  induction w using Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [Perm.sign_mul, Perm.signAux_mul, ih, Perm.sign_swap hxy, Perm.signAux_swap hxy]

/-- The function `Equiv.Perm.signAux` is `(-1)^{inv(w)}`. -/
theorem signAux_eq_neg_one_pow_invBook (w : Perm (Fin n)) :
    Perm.signAux w = (-1) ^ invBook w := by
  rw [Perm.signAux, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  refine Finset.card_nbij' (fun x => (x.2, x.1)) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, Perm.mem_finPairsLT] at hx
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hx.1,
      lt_of_le_of_ne hx.2 fun h => ne_of_gt hx.1 (w.injective h)⟩
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    rw [Finset.mem_coe, Finset.mem_filter, Perm.mem_finPairsLT]
    exact ⟨hp.2.1, hp.2.2.le⟩
  · intro x _
    rfl
  · intro p _
    rfl

/-- The number `cyc(w)` of the cycles of `w`, with the fixed points as cycles of length `1`. -/
def cycBook (w : Perm (Fin n)) : ℕ :=
  w.partition.parts.card

/-- For each `w ∈ S_n`, `sgn w = (-1)^{inv(w)} = (-1)^{n - cyc(w)}`.

In Lean: the first equation is from `Equiv.Perm.signAux` and `Equiv.Perm.finPairsLT` of Mathlib,
and the second one from `Equiv.Perm.sign_of_cycleType`. The number `cyc(w)` is `cycBook w`. -/
@[book "prop:pst-sign-inversions"]
theorem sign_inversions_book (w : Perm (Fin n)) :
    Perm.sign w = (-1) ^ invBook w ∧ Perm.sign w = (-1) ^ (n - cycBook w) := by
  refine ⟨by rw [sign_eq_signAux_book, signAux_eq_neg_one_pow_invBook], ?_⟩
  have hle : w.cycleType.card ≤ w.cycleType.sum := by
    have h := Multiset.card_nsmul_le_sum (s := w.cycleType) (a := 1) fun x hx =>
      (Perm.one_lt_of_mem_cycleType hx).le
    rwa [smul_eq_mul, mul_one] at h
  have hn : w.cycleType.sum ≤ n := by
    simpa using w.sum_cycleType_le
  have hc : cycBook w = w.cycleType.card + (n - w.cycleType.sum) := by
    rw [cycBook, Perm.parts_partition, Multiset.card_add, Multiset.card_replicate, Fintype.card_fin,
      Perm.sum_cycleType]
  rw [Perm.sign_of_cycleType, hc, show w.cycleType.sum + w.cycleType.card =
    n - (w.cycleType.card + (n - w.cycleType.sum)) + 2 * w.cycleType.card by omega, pow_add,
    pow_mul, neg_one_sq, one_pow, mul_one]

/-- The Lehmer code of `w` is the sequence `(c_1, …, c_n)` in which `c_i` is the number of the
places `j > i` with `w_j < w_i`. -/
@[book "def:pst-lehmer-code"]
def lehmerBook (w : Perm (Fin n)) (i : Fin n) : ℕ :=
  #{j | i < j ∧ w j < w i}

/-! ### Descents and the major index -/

/-- A descent of `w` is a place `i ∈ [n - 1]` with `w_i > w_{i+1}`. The descent set is `Des(w)`,
and `des(w) = |Des(w)|`.

In Lean: the places are numbered from `1` as in the book, so the place `i` holds `w (i - 1)`.
The number `des(w)` is `desBook`. -/
@[book "def:pst-descent"]
def desSetBook (w : Perm (Fin n)) : Finset ℕ :=
  {i ∈ Ioo 0 n | ∃ h : i < n, w ⟨i, h⟩ < w ⟨i - 1, by omega⟩}

/-- The number `des(w)` of the descents of `w`. -/
@[book "def:pst-descent"]
def desBook (w : Perm (Fin n)) : ℕ :=
  #(desSetBook w)

/-- The major index of `w` is the sum of its descents, `maj(w) = ∑_{i ∈ Des(w)} i`. -/
@[book "def:pst-major-index"]
def majBook (w : Perm (Fin n)) : ℕ :=
  ∑ i ∈ desSetBook w, i

/-- A permutation statistic is Mahonian if it is equidistributed with `inv` on `S_n` for every `n`.

In Lean: a statistic is a family of functions `Equiv.Perm (Fin n) → ℕ`, one for each `n`. -/
@[book "def:pst-mahonian"]
def IsMahonianBook (st : ∀ n, Perm (Fin n) → ℕ) : Prop :=
  ∀ n k, #{w : Perm (Fin n) | st n w = k} = #{w : Perm (Fin n) | invBook w = k}

/-- For `1 ≤ k ≤ n`, the Eulerian number `A(n, k)` is the number of the `w ∈ S_n` with
`des(w) = k - 1`.

In Lean: the condition is written `des(w) + 1 = k`, so `A(n, 0) = 0`. -/
@[book "def:pst-eulerian-number"]
def eulerianBook (n k : ℕ) : ℕ :=
  #{w : Perm (Fin n) | desBook w + 1 = k}

/-- An excedance of `w` is a place `i` with `w_i > i`, and `exc(w)` is the number of the
excedances. -/
@[book "def:pst-excedance"]
def excBook (w : Perm (Fin n)) : ℕ :=
  #{i | i < w i}

/-! ### Patterns -/

/-- Let `p ∈ S_k` and `w ∈ S_n`. Then `w` contains the pattern `p` if there are places
`i_1 < ⋯ < i_k` such that `w_{i_a} < w_{i_b}` exactly when `p_a < p_b`. Otherwise `w` avoids `p`,
and `Av_n(p)` is the set of the permutations that avoid `p`.

In Lean: the places are an order embedding `f : Fin k ↪o Fin n`. The set `Av_n(p)` is
`avoidersBook`. -/
@[book "def:pst-pattern"]
def ContainsPatternBook {k : ℕ} (w : Perm (Fin n)) (p : Perm (Fin k)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ a b, w (f a) < w (f b) ↔ p a < p b

/-- The set `Av_n(p)` of the permutations of `[n]` that avoid `p`. -/
@[book "def:pst-pattern"]
def avoidersBook (n : ℕ) {k : ℕ} (p : Perm (Fin k)) : Set (Perm (Fin n)) :=
  {w | ¬ ContainsPatternBook w p}

/-! ### Stack sorting -/

/-- One step of the stack sort before the letter `x` is pushed: pop to the output the letters on
top of the stack that are smaller than `x`. The stack is a list with its top first, and the result
is the popped letters in order and the rest of the stack. -/
def popSmallerBook (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | y :: s => if y < x then (y :: (popSmallerBook x s).1, (popSmallerBook x s).2) else ([], y :: s)

/-- Stack sort: read the word from left to right; before each letter is pushed, pop to the output
the letters on top that are smaller than it. At the end, pop all the rest. -/
def stackSortBook (w : List ℕ) : List ℕ :=
  let r := w.foldl (fun (r : List ℕ × List ℕ) x =>
    (r.1 ++ (popSmallerBook x r.2).1, x :: (popSmallerBook x r.2).2)) ([], [])
  r.1 ++ r.2

/-- The stack sort turns `231` into `213` and `312` into `123`, in the letters `0, 1, 2`. -/
theorem stackSortBook_examples :
    stackSortBook [1, 2, 0] = [1, 0, 2] ∧ stackSortBook [2, 0, 1] = [0, 1, 2] := by
  decide

/-- A permutation `w` is stack-sortable if the stack sort outputs `1 2 ⋯ n`.

In Lean: the letters of `w` are `0, …, n - 1`, so the output is `0 1 ⋯ (n - 1)`. -/
@[book "def:pst-stack-sortable"]
def IsStackSortableBook (w : Perm (Fin n)) : Prop :=
  stackSortBook (List.ofFn fun i => (w i : ℕ)) = List.range n

end Math3.D2
