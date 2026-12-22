/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Math3.Core

/-!
# D4 Chapter 2: alterations

This module states and proves results of Chapter 2 of the volume D4.

* Dominating sets and the domination number `γ(G)`.
* Binary codes with a given minimum distance and at least `2^{n - 1} / V(n, d - 1)` words.

The theorem on codes is proved here by a code of greatest size: the balls of radius `d - 1`
around its words cover the cube, which gives the greedy bound `2^n / V(n, d - 1)`, twice the
bound of the book.

Not stated here: the independent sets of Turán by deletion, graphs of large girth and large
chromatic number, the bound on the domination number, and the crossing lemma.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D4

open Finset

/-! ## Dominating sets -/

variable {V : Type*}

/-- **Dominating set.** A set `D` of vertices of a graph `G` is a dominating set if each vertex of
`G` is in `D` or has a neighbor in `D`. The domination number `γ(G)` is the least size of a
dominating set of `G`.

In Lean: `γ(G)` is `dominationNumberBook`. -/
@[book "def:altr-dominating-set"]
def IsDominatingSetBook (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- The domination number `γ(G)`: the least size of a dominating set of `G`. -/
noncomputable def dominationNumberBook (G : SimpleGraph V) : ℕ :=
  sInf {m | ∃ D : Finset V, IsDominatingSetBook G D ∧ #D = m}

/-! ## Codes -/

/-- `V(n, r) = ∑_{i = 0}^{r} C(n, i)`, the number of words at distance at most `r` from a fixed
word of `{0, 1}^n`. -/
def hammingVolumeBook (n r : ℕ) : ℕ :=
  ∑ i ∈ range (r + 1), n.choose i

/-- The ball of radius `r` around a word has at most `V(n, r)` words: a word is fixed by the set
of the places where it differs from the center. -/
theorem card_hammingBall_le (n r : ℕ) (x : Fin n → Bool) :
    #{y : Fin n → Bool | hammingDist x y ≤ r} ≤ hammingVolumeBook n r := by
  classical
  let diff : (Fin n → Bool) → Finset (Fin n) := fun y => {i | x i ≠ y i}
  have hinj : Set.InjOn diff {y | hammingDist x y ≤ r} := by
    intro y _ y' _ h
    funext i
    have hi := congrArg (i ∈ ·) h
    simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at hi
    revert hi
    cases x i <;> cases y i <;> cases y' i <;> simp
  have hmaps : ∀ y ∈ ({y | hammingDist x y ≤ r} : Finset (Fin n → Bool)),
      diff y ∈ (range (r + 1)).biUnion fun i => powersetCard i (univ : Finset (Fin n)) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨hammingDist x y, Nat.lt_succ_of_le hy, subset_univ _, rfl⟩
  calc #{y : Fin n → Bool | hammingDist x y ≤ r}
      ≤ #((range (r + 1)).biUnion fun i => powersetCard i (univ : Finset (Fin n))) :=
        Finset.card_le_card_of_injOn diff hmaps (by simpa using hinj)
    _ ≤ ∑ i ∈ range (r + 1), #(powersetCard i (univ : Finset (Fin n))) := Finset.card_biUnion_le
    _ = hammingVolumeBook n r := by simp [hammingVolumeBook]

/-- **Codes by deletion.** Let `1 ≤ d ≤ n`. There is a binary code of length `n` with minimum
distance at least `d` and at least `2^{n - 1} / V(n, d - 1)` words.

In Lean: a code is a `Finset (Fin n → Bool)`, and the bound `d ≤ n` is not needed. -/
@[book "thm:altr-codes"]
theorem exists_code_book {n d : ℕ} (hd : 1 ≤ d) :
    ∃ C : Finset (Fin n → Bool), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
      (2 : ℝ) ^ (n - 1) / hammingVolumeBook n (d - 1) ≤ #C := by
  classical
  let codes : Finset (Finset (Fin n → Bool)) :=
    {C | ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y}
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image codes (fun C => #C)
    ⟨∅, by simp [codes]⟩
  simp only [codes, Finset.mem_filter, Finset.mem_univ, true_and] at hC hmax
  refine ⟨C, hC, ?_⟩
  -- the balls of radius `d - 1` around the words of `C` cover the cube
  have hcover : (univ : Finset (Fin n → Bool)) ⊆
      C.biUnion fun x => {y | hammingDist x y ≤ d - 1} := by
    intro y _
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hy
    simp only [not_exists, not_and, not_le] at hy
    have hyC : y ∉ C := fun h => by
      have := hy y h
      simp at this
    have hcode : ∀ x ∈ insert y C, ∀ z ∈ insert y C, x ≠ z → d ≤ hammingDist x z := by
      intro x hx z hz hxz
      rw [Finset.mem_insert] at hx hz
      rcases hx with rfl | hx <;> rcases hz with rfl | hz
      · exact absurd rfl hxz
      · rw [hammingDist_comm]
        have := hy z hz
        omega
      · have := hy x hx
        omega
      · exact hC x hx z hz hxz
    have := hmax _ hcode
    rw [Finset.card_insert_of_notMem hyC] at this
    omega
  have hnat : 2 ^ n ≤ #C * hammingVolumeBook n (d - 1) := by
    calc 2 ^ n = #(univ : Finset (Fin n → Bool)) := by simp
      _ ≤ #(C.biUnion fun x => {y | hammingDist x y ≤ d - 1}) := Finset.card_le_card hcover
      _ ≤ ∑ x ∈ C, #{y : Fin n → Bool | hammingDist x y ≤ d - 1} := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ C, hammingVolumeBook n (d - 1) :=
          Finset.sum_le_sum fun x _ => card_hammingBall_le n (d - 1) x
      _ = #C * hammingVolumeBook n (d - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hV : 0 < hammingVolumeBook n (d - 1) := by
    have := Finset.single_le_sum (f := fun i => n.choose i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.succ_pos (d - 1)))
    simp only [Nat.choose_zero_right] at this
    exact this
  rw [div_le_iff₀ (by exact_mod_cast hV)]
  calc (2 : ℝ) ^ (n - 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
    _ ≤ _ := by exact_mod_cast hnat

end Math3.D4
