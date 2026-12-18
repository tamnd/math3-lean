/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# D11 Chapter 4: the extremal principle

This module states and proves the results of Chapter 4 of the volume D11.

* The extremal principle: an object that makes a natural quantity least.
* The end of a longest path in a graph, and a cycle of length at least `δ(G) + 1`.
* The quotient `(a ^ 2 + b ^ 2) / (a b + 1)` of IMO 1988, by descent.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D11

open Finset

/-! ### The extremal principle -/

/-- **Definition (The extremal principle).** To prove that an object with a property exists, or
that a configuration cannot exist, choose a quantity that measures the objects, check that some
object makes the quantity largest, or least, and take such an extremal object.

In Lean: `a` is an extremal object for the property `P` and the quantity `f` with values in the
natural numbers if `a` has the property and makes `f` least among the objects with it. -/
@[book "def:xtr-extremal-principle"]
def XtrExtremal {α : Type*} (P : α → Prop) (f : α → ℕ) (a : α) : Prop :=
  P a ∧ ∀ b, P b → f a ≤ f b

/-- Step 2 of the extremal principle: for a quantity with values in the natural numbers, an
extremal object exists as soon as some object has the property. -/
theorem xtr_exists_extremal {α : Type*} {P : α → Prop} (f : α → ℕ) (h : ∃ a, P a) :
    ∃ a, XtrExtremal P f a := by
  classical
  have hn : ∃ n, ∃ a, P a ∧ f a = n := let ⟨a, ha⟩ := h; ⟨f a, a, ha, rfl⟩
  obtain ⟨a, ha, hfa⟩ := Nat.find_spec hn
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [hfa]
  exact Nat.find_min' hn ⟨b, hb, rfl⟩

/-! ### Longest paths and long cycles -/

section Graph

variable {V : Type*} {G : SimpleGraph V}

/-- **Lemma (The end of a longest path).** Let `P = v₀ v₁ … v_m` be a longest path in a graph
`G`. Every neighbour of `v₀` lies on the path `P`.

In Lean: `p` is a path from `u` that is at least as long as every path of `G`. -/
@[book "lem:xtr-end"]
theorem xtr_end {u w : V} (p : G.Walk u w) (hp : p.IsPath)
    (hmax : ∀ (x y : V) (q : G.Walk x y), q.IsPath → q.length ≤ p.length) {y : V}
    (hy : G.Adj u y) : y ∈ p.support := by
  by_contra h
  have := hmax _ _ (SimpleGraph.Walk.cons hy.symm p)
    ((SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨hp, h⟩)
  simp at this

/-- A finite graph with a vertex has a longest path. -/
theorem xtr_exists_longest_path [Finite V] [Nonempty V] :
    ∃ (u w : V) (p : G.Walk u w), p.IsPath ∧
      ∀ (x y : V) (q : G.Walk x y), q.IsPath → q.length ≤ p.length := by
  classical
  have := Fintype.ofFinite V
  let P : ℕ → Prop := fun n => ∃ (u w : V) (p : G.Walk u w), p.IsPath ∧ p.length = n
  have h0 : P 0 := let v := Classical.arbitrary V; ⟨v, v, .nil, by simp, rfl⟩
  obtain ⟨u, w, p, hp, hlen⟩ : P (Nat.findGreatest P (Fintype.card V)) :=
    Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨u, w, p, hp, fun x y q hq => ?_⟩
  rw [hlen]
  exact Nat.le_findGreatest hq.length_lt.le ⟨x, y, q, hq, rfl⟩

/-- **Proposition (A long cycle).** Let `G` be a graph with `δ(G) = d ≥ 2`. Then `G` has a cycle
of length at least `d + 1`.

In Lean: `G` is a finite graph with at least one vertex, and `δ(G)` is `G.minDegree`. -/
@[book "prop:xtr-long-cycle"]
theorem xtr_long_cycle [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hd : 2 ≤ G.minDegree) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ G.minDegree + 1 ≤ c.length := by
  classical
  obtain ⟨u, w, p, hp, hmax⟩ := xtr_exists_longest_path (G := G)
  let I := (range (p.length + 1)).filter fun i => G.Adj u (p.getVert i)
  have hsub : G.neighborFinset u ⊆ I.image p.getVert := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨n, hn, hnl⟩ :=
      SimpleGraph.Walk.mem_support_iff_exists_getVert.1 (xtr_end p hp hmax hy)
    exact mem_image.2 ⟨n, mem_filter.2 ⟨mem_range.2 (by omega), by rw [hn]; exact hy⟩, hn⟩
  have hcard : G.minDegree ≤ #I :=
    (G.minDegree_le_degree u).trans <| (card_le_card hsub).trans card_image_le
  have hI : I.Nonempty := card_pos.1 (by omega)
  set j := I.max' hI with hj
  have hjI : j ∈ I := I.max'_mem hI
  obtain ⟨hjr, hadj⟩ := mem_filter.1 hjI
  have hIj : I ⊆ Icc 1 j := by
    intro i hi
    obtain ⟨-, hai⟩ := mem_filter.1 hi
    refine mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 fun h0 => ?_, I.le_max' i hi⟩
    rw [h0, SimpleGraph.Walk.getVert_zero] at hai
    exact absurd hai (G.loopless.irrefl u)
  have hdj : G.minDegree ≤ j := by
    have := card_le_card hIj
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    omega
  have hjl : j ≤ p.length := by rw [mem_range] at hjr; omega
  let q := p.take j
  have hql : q.length = j := by
    simp only [q, SimpleGraph.Walk.take_length]
    omega
  refine ⟨p.getVert j, SimpleGraph.Walk.cons hadj.symm q, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.tail_cons]
      simpa using hp.take j
    · rw [SimpleGraph.Walk.length_cons]
      omega
  · rw [SimpleGraph.Walk.length_cons]
    omega

end Graph

/-! ### The quotient of IMO 1988 -/

/-- The descent of IMO 1988 for a fixed `k`: if `a ^ 2 + b ^ 2 = k (a b + 1)` for integers
`a, b ≥ 0` with `a + b = n`, then `k` is a square. -/
lemma xtr_imo1988_aux (k : ℤ) (n : ℕ) :
    ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a + b = n → a ^ 2 + b ^ 2 = k * (a * b + 1) → IsSquare k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b ha hb hn h
  -- the case `b = 0`, and then the case `a = 0` by symmetry
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0
    exact ⟨a, by linear_combination -h⟩
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    exact ⟨b, by linear_combination -h⟩
  -- order the pair so that `b ≤ a`
  wlog hba : b ≤ a generalizing a b
  · exact this b a hb ha (by linarith) (by linear_combination h) ha0 hb0 (by linarith)
  have hk : 0 < k := by
    by_contra hk
    push Not at hk
    nlinarith [mul_pos ha0 hb0, mul_pos ha0 ha0]
  -- the other root `c` of `x ^ 2 - k b x + b ^ 2 - k = 0`
  set c := k * b - a with hc
  have hc2 : c ^ 2 + b ^ 2 = k * (c * b + 1) := by
    rw [hc]; linear_combination h
  have hac : a * c = b ^ 2 - k := by
    rw [hc]; linear_combination -h
  have hc0 : 0 ≤ c := by
    by_contra hneg
    push Not at hneg
    have hc1 : c ≤ -1 := by omega
    have hcb : c * b + 1 ≤ 0 := by nlinarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le hcb, sq_nonneg c, mul_pos hb0 hb0]
  have hca : c < a := by
    by_contra hge
    push Not at hge
    nlinarith [mul_le_mul_of_nonneg_left hge ha, mul_le_mul hba hba hb ha]
  exact ih (c + b).toNat (by omega) c b hc0 hb (by omega) hc2

/-- **Proposition (The quotient is a square).** If `a` and `b` are positive integers and
`k = (a ^ 2 + b ^ 2) / (a b + 1)` is an integer, then `k` is the square of an integer.

In Lean: `k` is an integer with `a ^ 2 + b ^ 2 = k (a b + 1)`. -/
@[book "prop:xtr-imo1988"]
theorem xtr_imo1988 {a b k : ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 + b ^ 2 = k * (a * b + 1)) : IsSquare k :=
  xtr_imo1988_aux k (a + b).toNat a b ha.le hb.le (by omega) h

end Math3.D11
