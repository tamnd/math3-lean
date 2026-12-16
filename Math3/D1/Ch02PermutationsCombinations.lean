/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.Perm.DomMulAct
import Math3.D1.Ch01Counting

/-!
# D1 Chapter 2: Permutations and combinations

This module states and proves the results of Chapter 2 of the volume D1.

* Permutations as bijections, arrangements as words with different letters, and the falling
  factorial, which agrees with Mathlib's `Nat.descFactorial`. The counts of injections and of
  permutations, from `Fintype.card_embedding_eq` and `Fintype.card_perm`.
* The next permutation in lexicographic order, as a program that runs, with the list of all
  permutations of `[n]` that it gives.
* The `k`-subsets of a finite set, Mathlib's `Finset.powersetCard`, and their count. Lattice
  paths as words of steps, and their count.
* Selections with repetition as maps to `ℕ` with a given sum, which are Mathlib's `Sym`, and
  stars and bars from `Sym.card_sym_eq_choose`. Positive solutions.
* Multinomial coefficients, Mathlib's `Nat.multinomial`, the count of words with given letter
  counts, and the multinomial theorem.
* The division rule for an equivalence relation with classes of equal size, and the count of
  seatings at a round table.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D1

open Finset Function Nat

/-! ### Permutations and falling factorials -/

/-- Let `A` be a finite set. A permutation of `A` is a bijection from `A` to `A`. More generally,
for `0 ≤ k ≤ |A|`, a `k`-arrangement of `A` is a word of length `k` over `A` whose `k` letters are
all different.

In Lean: `SelPermutation A` is the type of bijections `A → A`. It is Mathlib's `Equiv.Perm A`
by `selPermutationEquivPerm`. The `k`-arrangements are `SelArrangement A k`. -/
@[book "def:permutation"]
def SelPermutation (α : Type*) : Type _ :=
  {f : α → α // Bijective f}

/-- A `k`-arrangement of `A`: a word of length `k` over `A` whose letters are all different.

In Lean: a word is a map `Fin k → A` (`CntWord` of Chapter 1), and its letters are different when
the map is injective. -/
@[book "def:permutation"]
abbrev SelArrangement (α : Type*) (k : ℕ) : Type _ :=
  {w : CntWord α k // Injective w}

/-- The bijections `A → A` are Mathlib's permutations `Equiv.Perm A`. -/
noncomputable def selPermutationEquivPerm (α : Type*) : SelPermutation α ≃ Equiv.Perm α where
  toFun f := Equiv.ofBijective f.1 f.2
  invFun σ := ⟨σ, σ.bijective⟩
  left_inv _ := rfl
  right_inv _ := Equiv.ext fun _ => rfl

/-- For integers `n` and `k ≥ 0`, the falling factorial is
`n^(k) = n (n - 1) (n - 2) ⋯ (n - k + 1)`, the product of `k` factors that start at `n` and go
down by 1. For `k = 0` the product is empty and `n^(0) = 1`.

In Lean: `n` is an integer and `k` a natural number. For a natural number `n` it is Mathlib's
`Nat.descFactorial n k`, by `selFalling_natCast`. -/
@[book "def:falling-factorial"]
def selFalling (n : ℤ) (k : ℕ) : ℤ :=
  ∏ i ∈ Finset.range k, (n - i)

/-- For a natural number `n` the falling factorial is `Nat.descFactorial n k`. -/
theorem selFalling_natCast (n k : ℕ) : selFalling n k = (n.descFactorial k : ℤ) := by
  induction k with
  | zero => simp [selFalling]
  | succ k ih =>
    simp only [selFalling] at ih ⊢
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
    rcases le_or_gt k n with h | h
    · rw [Nat.cast_mul, Nat.cast_sub h, mul_comm]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]
      simp

/-- The examples of the book: `8^(3) = 336` and `3^(5) = 0`. -/
theorem selFalling_examples : selFalling 8 3 = 336 ∧ selFalling 3 5 = 0 := by
  refine ⟨?_, ?_⟩ <;> simp [selFalling, Finset.prod_range_succ]

/-- The injective maps `α → β` number `|β|^(|α|)`. -/
theorem sel_card_injective (α β : Type*) [Fintype α] [Fintype β] :
    Nat.card {f : α → β // Injective f} = (Fintype.card β).descFactorial (Fintype.card α) := by
  classical
  rw [Nat.card_congr (Equiv.subtypeInjectiveEquivEmbedding α β), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq]

/-- Let `A` and `B` be finite sets with `|A| = k` and `|B| = n`. The number of injective functions
from `A` to `B` is `n^(k)`. In particular `B` has `n^(k)` arrangements of length `k`.

In Lean: `A` and `B` are finite types `α` and `β`, and `n^(k)` is `Nat.descFactorial n k`. -/
@[book "thm:count-injections"]
theorem sel_count_injections {α β : Type*} [Fintype α] [Fintype β] {k n : ℕ}
    (hk : Fintype.card α = k) (hn : Fintype.card β = n) :
    Nat.card {f : α → β // Injective f} = n.descFactorial k ∧
      Nat.card (SelArrangement β k) = n.descFactorial k := by
  refine ⟨by rw [sel_card_injective, hk, hn], ?_⟩
  exact (sel_card_injective (Fin k) β).trans (by rw [Fintype.card_fin, hn])

/-- A finite set with `n` elements has exactly `n!` permutations.

In Lean: the set is a finite type `α`. -/
@[book "thm:count-permutations"]
theorem sel_count_permutations {α : Type*} [Fintype α] {n : ℕ} (hn : Fintype.card α = n) :
    Nat.card (SelPermutation α) = n ! := by
  classical
  rw [Nat.card_congr (selPermutationEquivPerm α), Nat.card_eq_fintype_card, Fintype.card_perm,
    hn]

/-- The podiums of 8 runners and the words of length 3 with different letters. -/
theorem sel_podium_example :
    Fintype.card (Fin 3 ↪ Fin 8) = 336 ∧ Fintype.card (Fin 3 ↪ Fin 26) = 15600 := by
  simp [Fintype.card_embedding_eq, Nat.descFactorial]

/-! ### Listing the permutations -/

/-- Step 1 of the next permutation: the largest index `i` with `a i < a (i + 1)`, with indices
from 0, or `none` when there is none. -/
def selLastAscent (a : List ℕ) : Option ℕ :=
  ((List.range (a.length - 1)).filter fun i => a.getD i 0 < a.getD (i + 1) 0).getLast?

/-- The next permutation in lexicographic order. Input: a permutation `a₁ a₂ ⋯ aₙ`.
1. Find the largest `i` with `aᵢ < aᵢ₊₁`. If there is none, the permutation is `n ⋯ 21`, the
   last one: stop.
2. Find the largest `j` with `aⱼ > aᵢ`.
3. Swap `aᵢ` and `aⱼ`.
4. Reverse the order of `aᵢ₊₁, ..., aₙ`.

In Lean: a permutation is a list of natural numbers, indices start at 0, and the program returns
`none` when it stops at step 1. -/
@[book "alg:next-permutation"]
def selNextPermutation (a : List ℕ) : Option (List ℕ) :=
  (selLastAscent a).map fun i =>
    let j := (((List.range a.length).filter fun j => a.getD i 0 < a.getD j 0).getLast?).getD i
    let b := (a.set i (a.getD j 0)).set j (a.getD i 0)
    b.take (i + 1) ++ (b.drop (i + 1)).reverse

/-- Run the next permutation at most `fuel` times from `a`, and list the permutations met. -/
def selListLex : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | fuel + 1, a => a :: match selNextPermutation a with
    | none => []
    | some b => selListLex fuel b

/-- All permutations of `[n]` in lexicographic order: start with `12 ⋯ n` and pass from each
permutation to the next one. -/
def selPermutationsLex (n : ℕ) : List (List ℕ) :=
  selListLex n ! ((List.range n).map (· + 1))

/-- The example of the book: the permutation after 2431 is 3124. -/
theorem selNextPermutation_example : selNextPermutation [2, 4, 3, 1] = some [3, 1, 2, 4] := by
  decide

/-- The last permutation has no next one. -/
example : selNextPermutation [4, 3, 2, 1] = none := by
  decide

/-- The permutations of `[3]`, the leaves of the tree of the book. -/
example : selPermutationsLex 3 =
    [[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]] := by
  decide

/-- For `n = 4` the list has `4! = 24` entries, all different, in increasing lexicographic order,
and each is a permutation of `[4]`. -/
theorem selPermutationsLex_four :
    (selPermutationsLex 4).length = 24 ∧ (selPermutationsLex 4).Pairwise (· < ·) ∧
      ∀ a ∈ selPermutationsLex 4, a.Perm [1, 2, 3, 4] := by
  decide

/-! ### Combinations -/

/-- Let `A` be a finite set and `k ≥ 0` an integer. A `k`-combination of `A`, also called a
`k`-subset of `A`, is a subset of `A` with exactly `k` elements. We write `(A choose k)` for the
set of all `k`-subsets of `A`.

In Lean: `A` is a `Finset`, and `(A choose k)` is `selCombinations A k`, which is Mathlib's
`A.powersetCard k` by `selCombinations_eq`. -/
@[book "def:combination"]
def selCombinations {α : Type*} (A : Finset α) (k : ℕ) : Finset (Finset α) :=
  A.powerset.filter fun S => S.card = k

/-- The `k`-subsets of `A` are Mathlib's `A.powersetCard k`. -/
theorem selCombinations_eq {α : Type*} (A : Finset α) (k : ℕ) :
    selCombinations A k = A.powersetCard k :=
  Finset.powersetCard_eq_filter.symm

/-- The number of `k`-subsets is `n choose k`. -/
theorem card_selCombinations {α : Type*} (A : Finset α) (k : ℕ) :
    (selCombinations A k).card = A.card.choose k := by
  rw [selCombinations_eq, Finset.card_powersetCard]

/-- Let `A` be a finite set with `n` elements and let `0 ≤ k ≤ n`. Then
`|(A choose k)| = n^(k) / k! = n! / (k! (n - k)!)`.

In Lean: the divisions are divisions of natural numbers; they are exact. -/
@[book "thm:count-combinations"]
theorem sel_count_combinations {α : Type*} (A : Finset α) {n k : ℕ} (hn : A.card = n)
    (hk : k ≤ n) :
    (selCombinations A k).card = n.descFactorial k / k ! ∧
      (selCombinations A k).card = n ! / (k ! * (n - k)!) := by
  rw [card_selCombinations, hn]
  exact ⟨Nat.choose_eq_descFactorial_div_factorial n k, Nat.choose_eq_factorial_div_factorial hk⟩

/-- A committee of 4 from 10 and a poker hand. -/
theorem sel_committees_example : (10 : ℕ).choose 4 = 210 ∧ (52 : ℕ).choose 5 = 2598960 := by
  decide

/-! ### Lattice paths -/

/-- The end point of the walk from `(0, 0)` with the steps `w`: the sum of the steps, where
`true` is a step east `(1, 0)` and `false` a step north `(0, 1)`. -/
def selLatticeEnd {N : ℕ} (w : Fin N → Bool) : ℕ × ℕ :=
  ∑ i, if w i then (1, 0) else (0, 1)

/-- A lattice path from `(0, 0)` to `(m, n)`: a walk on the integer grid that makes `m + n` unit
steps, each one step east or one step north, and ends at `(m, n)`. The path is given by the word
of its steps, `true` for a step east and `false` for a step north. -/
abbrev SelLatticePath (m n : ℕ) : Type :=
  {w : Fin (m + n) → Bool // selLatticeEnd w = (m, n)}

/-- The end point of a walk counts its steps east and north. -/
theorem selLatticeEnd_eq {N : ℕ} (w : Fin N → Bool) :
    selLatticeEnd w = ((univ.filter fun i => w i = true).card,
      (univ.filter fun i => ¬ w i = true).card) := by
  refine Prod.ext ?_ ?_
  · simp only [selLatticeEnd, Prod.fst_sum]
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by cases w i <;> rfl
  · simp only [selLatticeEnd, Prod.snd_sum]
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by cases w i <;> rfl

/-- Let `m, n ≥ 0`. The number of lattice paths from `(0, 0)` to `(m, n)` is
`(m + n choose m)`.

In Lean: a path is the word of its steps that ends at `(m, n)`, see `SelLatticePath`. -/
@[book "prop:sel-lattice-paths"]
theorem sel_lattice_paths (m n : ℕ) : Fintype.card (SelLatticePath m n) = (m + n).choose m := by
  have hiff : ∀ w : Fin (m + n) → Bool,
      selLatticeEnd w = (m, n) ↔ (univ.filter fun i => w i = true).card = m := by
    intro w
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (m + n))))
      (fun i => w i = true)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [selLatticeEnd_eq, Prod.mk.injEq]
    omega
  let e : {w : Fin (m + n) → Bool // (univ.filter fun i => w i = true).card = m} ≃
      {s : Finset (Fin (m + n)) // s.card = m} :=
    { toFun := fun w => ⟨univ.filter fun i => w.1 i = true, w.2⟩
      invFun := fun s => ⟨fun i => decide (i ∈ s.1), by simpa using s.2⟩
      left_inv := fun w => Subtype.ext (funext fun i => by simp)
      right_inv := fun s => Subtype.ext (by ext i; simp) }
  have hu : (univ.filter fun s : Finset (Fin (m + n)) => s.card = m) = powersetCard m univ := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [Fintype.card_congr ((Equiv.subtypeEquivRight hiff).trans e), Fintype.card_subtype, hu,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The walks from `(0, 0)` to `(5, 3)`, and those through `(2, 1)`. -/
theorem sel_paths_through_example :
    (8 : ℕ).choose 3 = 56 ∧ (3 : ℕ).choose 1 * (5 : ℕ).choose 2 = 30 := by
  decide

/-! ### Selections with repetition -/

/-- Let `A` be a finite set and `k ≥ 0`. A `k`-multiset on `A`, or a selection of `k` elements
of `A` with repetition, is a function `m : A → {0, 1, 2, ...}` with `∑_{a ∈ A} m(a) = k`. The
number `m(a)` is the multiplicity of `a`.

In Lean: `A` is a finite type `α`. These maps are Mathlib's `Sym α k`, the multisets with `k`
elements, by `selMultisetEquivSym`. -/
@[book "def:multiset-selection"]
def SelMultiset (α : Type*) [Fintype α] (k : ℕ) : Type _ :=
  {m : α → ℕ // ∑ a, m a = k}

/-- The `k`-multisets on `α` in the sense of the book are Mathlib's `Sym α k`. -/
noncomputable def selMultisetEquivSym (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    SelMultiset α k ≃ Sym α k :=
  (Sym.equivNatSumOfFintype α k).symm

/-- The number of `k`-multisets on `α` is `(|α| + k - 1 choose k)`. -/
theorem sel_card_multiset (α : Type*) [Fintype α] (k : ℕ) :
    Nat.card (SelMultiset α k) = (Fintype.card α + k - 1).choose k := by
  classical
  rw [Nat.card_congr (selMultisetEquivSym α k), Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]

/-- Let `n ≥ 1` and `k ≥ 0`. The number of `k`-multisets on a set of `n` elements, and the
number of solutions of `x₁ + x₂ + ⋯ + xₙ = k` in nonnegative integers, is
`(n + k - 1 choose k) = (n + k - 1 choose n - 1)`.

In Lean: the set is a finite type `α`, and the solutions are the maps `x : Fin n → ℕ`. -/
@[book "thm:stars-and-bars"]
theorem sel_stars_and_bars {α : Type*} [Fintype α] {n : ℕ}
    (hn : Fintype.card α = n) (h1 : 1 ≤ n) (k : ℕ) :
    Nat.card (SelMultiset α k) = (n + k - 1).choose k ∧
      Nat.card {x : Fin n → ℕ // ∑ i, x i = k} = (n + k - 1).choose k ∧
      (n + k - 1).choose k = (n + k - 1).choose (n - 1) := by
  refine ⟨by rw [sel_card_multiset, hn], ?_, ?_⟩
  · exact (sel_card_multiset (Fin n) k).trans (by rw [Fintype.card_fin])
  · have h : n + k - 1 = k + (n - 1) := by omega
    rw [h, Nat.choose_symm_add]

/-- The boxes of 6 donuts of 4 kinds, and the results of three plain dice. -/
theorem sel_donuts_example :
    Nat.card {x : Fin 4 → ℕ // ∑ i, x i = 6} = 84 ∧
      Nat.card {x : Fin 6 → ℕ // ∑ i, x i = 3} = 56 := by
  refine ⟨(sel_stars_and_bars (Fintype.card_fin 4) (by norm_num) 6).2.1.trans ?_,
    (sel_stars_and_bars (Fintype.card_fin 6) (by norm_num) 3).2.1.trans ?_⟩ <;> decide

/-- Let `1 ≤ n ≤ k`. The number of solutions of `x₁ + x₂ + ⋯ + xₙ = k` in integers `xᵢ ≥ 1` is
`(k - 1 choose n - 1)`.

In Lean: the solutions are the maps `x : Fin n → ℕ` with all values at least 1. -/
@[book "cor:sel-positive"]
theorem sel_positive {n k : ℕ} (h1 : 1 ≤ n) (hnk : n ≤ k) :
    Nat.card {x : Fin n → ℕ // (∀ i, 1 ≤ x i) ∧ ∑ i, x i = k} = (k - 1).choose (n - 1) := by
  have hsum : ∀ y : Fin n → ℕ, ∑ i, (y i + 1) = ∑ i, y i + n := by
    intro y
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  let e : {x : Fin n → ℕ // (∀ i, 1 ≤ x i) ∧ ∑ i, x i = k} ≃
      {y : Fin n → ℕ // ∑ i, y i = k - n} :=
    { toFun := fun x => ⟨fun i => x.1 i - 1, by
        have h : ∑ i, (x.1 i - 1 + 1) = ∑ i, (x.1 i - 1) + n := hsum _
        rw [Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (x.2.1 i), x.2.2] at h
        change ∑ i, (x.1 i - 1) = k - n
        omega⟩
      invFun := fun y => ⟨fun i => y.1 i + 1, fun i => Nat.le_add_left 1 _, by
        rw [hsum, y.2]
        omega⟩
      left_inv := fun x => Subtype.ext (funext fun i => Nat.sub_add_cancel (x.2.1 i))
      right_inv := fun y => Subtype.ext (funext fun i => by simp) }
  rw [Nat.card_congr e]
  obtain ⟨-, h2, h3⟩ := sel_stars_and_bars (Fintype.card_fin n) h1 (k - n)
  rw [h2, h3]
  congr 1
  omega

/-- Ten sweets for four children, each child at least one: 84 ways. -/
theorem sel_candy_example :
    Nat.card {x : Fin 4 → ℕ // (∀ i, 1 ≤ x i) ∧ ∑ i, x i = 10} = 84 :=
  (sel_positive (by norm_num) (by norm_num)).trans (by decide)

/-! ### Multinomial coefficients -/

/-- Let `k₁, ..., kₘ ≥ 0` be integers with sum `n`. The multinomial coefficient is
`(n choose k₁, k₂, ..., kₘ) = n! / (k₁! k₂! ⋯ kₘ!)`.

In Lean: the list `k₁, ..., kₘ` is a map `k : Fin m → ℕ`, and `n` is its sum. The division is a
division of natural numbers. It is Mathlib's `Nat.multinomial`, by `selMultinomial_eq`. -/
@[book "def:multinomial-coefficient"]
def selMultinomial {m : ℕ} (k : Fin m → ℕ) : ℕ :=
  (∑ i, k i)! / ∏ i, (k i)!

/-- The multinomial coefficient is Mathlib's `Nat.multinomial`. -/
theorem selMultinomial_eq {m : ℕ} (k : Fin m → ℕ) :
    selMultinomial k = Nat.multinomial Finset.univ k :=
  rfl

/-- The anagrams of MISSISSIPPI. -/
theorem selMultinomial_mississippi : selMultinomial ![1, 4, 4, 2] = 34650 := by
  decide

/-- The maps `f : α → Fin m` that take each value `i` exactly `k i` times number
`selMultinomial k`, when `|α|` is the sum of the `k i`. -/
theorem sel_multinomial_count_aux {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (k : Fin m → ℕ) (hα : Fintype.card α = ∑ i, k i) :
    Fintype.card {f : α → Fin m // ∀ i, (univ.filter fun a => f a = i).card = k i} =
      selMultinomial k := by
  -- One map `w₀` with the given counts.
  let e0 : α ≃ (i : Fin m) × Fin (k i) :=
    (Fintype.equivFinOfCardEq hα).trans finSigmaFinEquiv.symm
  let w0 : α → Fin m := fun a => (e0 a).1
  have hw0 : ∀ i, Fintype.card {a // w0 a = i} = k i := by
    intro i
    rw [Fintype.card_congr ((e0.subtypeEquiv (p := fun a => w0 a = i)
      (q := fun s => s.1 = i) fun a => Iff.rfl).trans (Equiv.sigmaSubtype i)),
      Fintype.card_fin]
  have hcard : ∀ (f : α → Fin m) i,
      (univ.filter fun a => f a = i).card = Fintype.card {a // f a = i} :=
    fun f i => (Fintype.card_subtype _).symm
  -- Each permutation `σ` gives the map `w₀ ∘ σ` with the same counts.
  let Φ : Equiv.Perm α → {f : α → Fin m // ∀ i, (univ.filter fun a => f a = i).card = k i} :=
    fun σ => ⟨w0 ∘ σ, fun i => by
      rw [hcard, ← hw0 i]
      exact Fintype.card_congr (σ.subtypeEquiv (q := fun b => w0 b = i) fun a => Iff.rfl)⟩
  -- Each map with the counts `k` comes from `∏ kᵢ!` permutations.
  have hfib : ∀ x, Fintype.card {σ // Φ σ = x} = ∏ i, (k i)! := by
    rintro ⟨w, hw⟩
    have he : ∀ c, Fintype.card {a // w a = c} = Fintype.card {b // w0 b = c} := fun c => by
      rw [← hcard, hw c, hw0 c]
    let τ : Equiv.Perm α := Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (he c)
    have hτ : ∀ a, w0 (τ a) = w a := Equiv.ofFiberEquiv_map _
    have hiff : ∀ σ : Equiv.Perm α, Φ σ = ⟨w, hw⟩ ↔ w0 ∘ ⇑(σ * τ⁻¹) = w0 := by
      intro σ
      have h0 : Φ σ = ⟨w, hw⟩ ↔ w0 ∘ ⇑σ = w := Subtype.ext_iff
      rw [h0]
      constructor
      · intro h
        funext a
        simpa [← hτ] using congrFun h (τ⁻¹ a)
      · intro h
        funext a
        simpa [hτ] using congrFun h (τ a)
    rw [← Nat.card_eq_fintype_card, Nat.card_congr ((Equiv.mulRight τ⁻¹).subtypeEquiv
      (q := fun g : Equiv.Perm α => w0 ∘ ⇑g = w0) hiff), Nat.card_eq_fintype_card,
      DomMulAct.stabilizer_card]
    exact Finset.prod_congr rfl fun i _ => by rw [hw0]
  -- Count the permutations by the map they give.
  have hperm : (Fintype.card α)! =
      Fintype.card {f : α → Fin m // ∀ i, (univ.filter fun a => f a = i).card = k i} *
        ∏ i, (k i)! := by
    rw [← Fintype.card_perm, Fintype.card_congr (Equiv.sigmaFiberEquiv Φ).symm,
      Fintype.card_sigma, Finset.sum_congr rfl fun x _ => hfib x, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  have hpos : 0 < ∏ i, (k i)! := Finset.prod_pos fun i _ => Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [selMultinomial_eq, mul_comm (Nat.multinomial _ _), Nat.multinomial_spec, ← hα]
  exact hperm.symm

/-- Let `k₁, ..., kₘ ≥ 0` with sum `n`. The number of words of length `n` over the letters
`a₁, ..., aₘ` in which `aᵢ` appears exactly `kᵢ` times is `(n choose k₁, ..., kₘ)`. The same
number counts the ways to place `n` different objects into `m` labelled boxes so that box `i`
holds `kᵢ` objects.

In Lean: the letters and the boxes are `Fin m`, a word is a map `Fin n → Fin m`, and a placement
of the objects of a finite type `α` with `n` elements is a map `α → Fin m`. -/
@[book "thm:multinomial-count"]
theorem sel_multinomial_count {m n : ℕ} (k : Fin m → ℕ) (hn : ∑ i, k i = n) :
    Fintype.card {w : CntWord (Fin m) n // ∀ i, (univ.filter fun j => w j = i).card = k i} =
      selMultinomial k ∧
    ∀ (α : Type*) [Fintype α] [DecidableEq α], Fintype.card α = n →
      Fintype.card {f : α → Fin m // ∀ i, (univ.filter fun a => f a = i).card = k i} =
        selMultinomial k :=
  ⟨sel_multinomial_count_aux k (by rw [Fintype.card_fin, hn]),
    fun _ _ _ hα => sel_multinomial_count_aux k (by rw [hα, hn])⟩

/-- For numbers `x₁, ..., xₘ` and an integer `n ≥ 0`,
`(x₁ + x₂ + ⋯ + xₘ)^n = ∑ (n choose k₁, ..., kₘ) x₁^k₁ x₂^k₂ ⋯ xₘ^kₘ`, where the sum is over all
lists `(k₁, ..., kₘ)` of nonnegative integers with sum `n`.

In Lean: the numbers lie in any commutative semiring `R`, and the lists with sum `n` are
Mathlib's `Finset.piAntidiag univ n`. -/
@[book "thm:sel-multinomial-theorem"]
theorem sel_multinomial_theorem {R : Type*} [CommSemiring R] {m : ℕ} (x : Fin m → R) (n : ℕ) :
    (∑ i, x i) ^ n =
      ∑ k ∈ Finset.piAntidiag Finset.univ n, (selMultinomial k : R) * ∏ i, x i ^ k i :=
  Finset.sum_pow_eq_sum_piAntidiag _ _ _

/-! ### Circular arrangements -/

/-- Let `X` be a finite set, and let `∼` be an equivalence relation on `X` whose equivalence
classes all have exactly `d ≥ 1` elements. Then the number of classes is `|X| / d`.

In Lean: the relation is a `Setoid` on a finite type `X`, the class of `x` is the subtype of the
`y` with `y ∼ x`, and the classes are the type `Quotient s`. The division is a division of natural
numbers; it is exact. -/
@[book "prop:sel-division-rule"]
theorem sel_division_rule {X : Type*} [Finite X] (s : Setoid X) {d : ℕ} (hd : 1 ≤ d)
    (hcls : ∀ x : X, Nat.card {y // s.r y x} = d) :
    Nat.card (Quotient s) = Nat.card X / d := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have hfib : ∀ q : Quotient s, Nat.card {x // Quotient.mk s x = q} = d := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      rw [← hcls x]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun y => Quotient.eq)
  have hX : Nat.card X = Nat.card (Quotient s) * d := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk s)), Nat.card_eq_fintype_card,
      Fintype.card_sigma, Nat.card_eq_fintype_card (α := Quotient s), ← Finset.card_univ,
      Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Nat.card_eq_fintype_card, hfib q]
  rw [hX, Nat.mul_div_cancel _ (by omega)]

/-- Seatings of the people `α` at a round table with the seats `0, 1, ..., n - 1`: two seatings
are equivalent when some number of turns takes one to the other. A turn by `r` places moves the
person in seat `i` to seat `i + r`, modulo `n`. -/
def selRoundSetoid (α : Type*) (n : ℕ) [NeZero n] : Setoid (α ≃ Fin n) where
  r s t := ∃ i : Fin n, t = s.trans (Equiv.addRight i)
  iseqv := by
    refine ⟨fun s => ⟨0, Equiv.ext fun a => by simp⟩, ?_, ?_⟩
    · rintro s t ⟨i, rfl⟩
      exact ⟨-i, Equiv.ext fun a => by simp⟩
    · rintro s t u ⟨i, rfl⟩ ⟨j, rfl⟩
      exact ⟨i + j, Equiv.ext fun a => by simp [add_assoc]⟩

/-- The `n ≥ 1` people can sit at a round table in `(n - 1)!` ways, when two seatings that differ
by a turn count as the same.

In Lean: the people are a finite type `α` with `n` elements, a seating is a bijection
`α ≃ Fin n`, `n ≥ 1` is the instance `NeZero n`, and the seatings up to turns are the classes of
`selRoundSetoid α n`. -/
@[book "prop:sel-round-table"]
theorem sel_round_table {α : Type*} [Fintype α] {n : ℕ} [NeZero n]
    (hn : Fintype.card α = n) :
    Nat.card (Quotient (selRoundSetoid α n)) = (n - 1)! := by
  classical
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hcls : ∀ s : α ≃ Fin n, Nat.card {t // (selRoundSetoid α n).r t s} = n := by
    intro s
    obtain ⟨a⟩ : Nonempty α := by
      rw [← Fintype.card_pos_iff, hn]
      exact hn0
    let g : Fin n → {t // (selRoundSetoid α n).r t s} :=
      fun i => ⟨s.trans (Equiv.addRight i), -i, Equiv.ext fun b => by simp⟩
    have hg : Bijective g := by
      refine ⟨fun i j hij => ?_, fun ⟨t, i, hi⟩ => ⟨-i, ?_⟩⟩
      · have := congrArg (fun t : {t // (selRoundSetoid α n).r t s} => t.1 a) hij
        simpa [g] using this
      · refine Subtype.ext (Equiv.ext fun b => ?_)
        simp only [g, hi]
        simp
    rw [← Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_fin]
  have htot : Nat.card (α ≃ Fin n) = n ! := by
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivFinOfCardEq hn), hn]
  rw [sel_division_rule _ hn0 hcls, htot, ← Nat.mul_factorial_pred (NeZero.ne n),
    Nat.mul_div_cancel_left _ hn0]

end Math3.D1
