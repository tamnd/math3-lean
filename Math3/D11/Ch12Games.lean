/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Nat.Lattice
import Math3.Core

/-!
# D11 Chapter 12: games

This module states and proves the results of Chapter 12 of the volume D11.

* Impartial games under normal play, with P-positions and N-positions.
* Zermelo's theorem: each position of a finite impartial game is a P-position or an
  N-position, and not both.
* The nim-sum and Bouton's theorem for Nim.
* The mex, the Grundy value, and the fact that the P-positions are the positions with Grundy
  value 0.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D11

/-! ### Positions -/

/-- **Definition (Combinatorial game, impartial game).** A combinatorial game has a set of
positions and, for each position, a set of positions that a move can reach, the options of the
position. Both players have the same options at each position. The game is finite.

In Lean: the positions are a type `α`, and `opt x` is the set of options of `x`. The game is
finite when each position has finitely many options and no play goes on forever, that is, the
relation "`y` is an option of `x`" is well-founded. The start position plays no part here. -/
@[book "def:cgt-impartial"]
structure CgtGame (α : Type*) where
  /-- The options of a position. -/
  opt : α → Set α
  /-- Each position has finitely many options. -/
  finite_opt : ∀ x, (opt x).Finite
  /-- No play goes on forever. -/
  wf : WellFounded fun y x => y ∈ opt x

mutual
/-- **Definition (P-position and N-position).** Let `x` be a position of an impartial game under
normal play. Then `x` is a P-position if the previous player can force a win from `x`. It is an
N-position if the next player can force a win from `x`.

In Lean: the two notions are defined together. A position is a P-position when each of its
options is an N-position, and an N-position when it has an option that is a P-position. A
terminal position is a P-position, since the player to move there has lost. -/
@[book "def:cgt-p-position"]
inductive CgtIsP {α : Type*} (opt : α → Set α) : α → Prop
  | intro (x : α) : (∀ y ∈ opt x, CgtIsN opt y) → CgtIsP opt x

/-- A position is an N-position when it has an option that is a P-position. -/
inductive CgtIsN {α : Type*} (opt : α → Set α) : α → Prop
  | intro (x y : α) : y ∈ opt x → CgtIsP opt y → CgtIsN opt x
end

section Positions

variable {α : Type*} {opt : α → Set α}

lemma cgtIsP_iff {x : α} : CgtIsP opt x ↔ ∀ y ∈ opt x, CgtIsN opt y := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · exact CgtIsP.intro x

lemma cgtIsN_iff {x : α} : CgtIsN opt x ↔ ∃ y ∈ opt x, CgtIsP opt y := by
  constructor
  · rintro ⟨_, y, hy, h⟩
    exact ⟨y, hy, h⟩
  · rintro ⟨y, hy, h⟩
    exact CgtIsN.intro x y hy h

lemma cgt_p_or_n (hwf : WellFounded fun y x => y ∈ opt x) (x : α) :
    CgtIsP opt x ∨ CgtIsN opt x := by
  refine hwf.induction x ?_
  intro x ih
  by_cases h : ∃ y ∈ opt x, CgtIsP opt y
  · exact Or.inr (cgtIsN_iff.2 h)
  · push Not at h
    exact Or.inl (cgtIsP_iff.2 fun y hy => (ih y hy).resolve_left (h y hy))

lemma cgt_not_p_and_n (hwf : WellFounded fun y x => y ∈ opt x) (x : α) :
    ¬ (CgtIsP opt x ∧ CgtIsN opt x) := by
  refine hwf.induction x ?_
  intro x ih ⟨hP, hN⟩
  obtain ⟨y, hy, hPy⟩ := cgtIsN_iff.1 hN
  exact ih y hy ⟨hPy, cgtIsP_iff.1 hP y hy⟩

end Positions

/-- **Theorem (Every position has a winner).** In a finite impartial game under normal play,
each position is either a P-position or an N-position, and not both. A position is a P-position
exactly when each of its options is an N-position. In particular, every terminal position is a
P-position. -/
@[book "thm:cgt-zermelo"]
theorem cgt_zermelo {α : Type*} (G : CgtGame α) :
    (∀ x, (CgtIsP G.opt x ∨ CgtIsN G.opt x) ∧ ¬ (CgtIsP G.opt x ∧ CgtIsN G.opt x)) ∧
      (∀ x, CgtIsP G.opt x ↔ ∀ y ∈ G.opt x, CgtIsN G.opt y) ∧
      ∀ x, G.opt x = ∅ → CgtIsP G.opt x := by
  refine ⟨fun x => ⟨cgt_p_or_n G.wf x, cgt_not_p_and_n G.wf x⟩, fun x => cgtIsP_iff,
    fun x hx => cgtIsP_iff.2 fun y hy => ?_⟩
  rw [hx] at hy
  exact absurd hy (Set.notMem_empty y)

/-! ### Nim -/

/-- **Definition (Nim-sum).** Let `a` and `b` be natural numbers, written in binary. Their
nim-sum `a ⊕ b` is the number whose binary digit in each place is 1 when exactly one of `a`
and `b` has the digit 1 there, and 0 otherwise.

In Lean: the nim-sum is `a ^^^ b`, and `cgt_nimSum_testBit` gives its binary digits. -/
@[book "def:cgt-nim-sum"]
def cgtNimSum (a b : ℕ) : ℕ := a ^^^ b

lemma cgt_nimSum_testBit (a b i : ℕ) :
    (cgtNimSum a b).testBit i = (a.testBit i != b.testBit i) := by
  rw [cgtNimSum, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

/-- The nim-sum of a list of heaps. -/
def cgtNimSumList (l : List ℕ) : ℕ := l.foldr cgtNimSum 0

/-- The options of a position of Nim: one heap gets smaller. -/
def cgtNimOpt (l : List ℕ) : Set (List ℕ) :=
  {l' | ∃ i, ∃ hi : i < l.length, ∃ m < l[i], l' = l.set i m}

section Nim

lemma cgt_xor_cancel (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> rfl

lemma cgt_xor_swap (a b c : ℕ) : a ^^^ b ^^^ a ^^^ c = c ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> cases c.testBit j <;> rfl

lemma cgt_xor_move (a b c d : ℕ) : a ^^^ (b ^^^ c) ^^^ d = a ^^^ c ^^^ (d ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> cases c.testBit j <;> cases d.testBit j <;> rfl

lemma cgt_xor_zero (a b : ℕ) : a ^^^ b ^^^ (b ^^^ a) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor, Nat.zero_testBit]
  cases a.testBit j <;> cases b.testBit j <;> rfl

lemma cgt_nimSumList_cons (a : ℕ) (t : List ℕ) :
    cgtNimSumList (a :: t) = a ^^^ cgtNimSumList t := rfl

lemma cgt_nimSumList_set (l : List ℕ) (i : ℕ) (hi : i < l.length) (m : ℕ) :
    cgtNimSumList (l.set i m) = cgtNimSumList l ^^^ l[i] ^^^ m := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, cgt_nimSumList_cons, List.getElem_cons_zero]
      rw [cgt_xor_swap]
    | succ k =>
      simp only [List.set_cons_succ, cgt_nimSumList_cons, List.getElem_cons_succ]
      rw [ih k (by simpa using hi)]
      simp only [Nat.xor_assoc]

lemma cgt_sum_set (l : List ℕ) (i : ℕ) (hi : i < l.length) (m : ℕ) :
    (l.set i m).sum + l[i] = l.sum + m := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, List.sum_cons, List.getElem_cons_zero]; omega
    | succ k =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have := ih k (by simpa using hi)
      omega

/-- For each `c` below the nim-sum `s` of the heaps, some heap `h` has `h ⊕ s ⊕ c < h`. The case
`c = 0` gives a winning move. -/
lemma cgt_exists_move (l : List ℕ) (c : ℕ) (hc : c < cgtNimSumList l) :
    ∃ i, ∃ hi : i < l.length, l[i] ^^^ cgtNimSumList l ^^^ c < l[i] := by
  induction l generalizing c with
  | nil => simp [cgtNimSumList] at hc
  | cons a t ih =>
    rw [cgt_nimSumList_cons] at hc ⊢
    rcases Nat.lt_xor_cases hc with h | h
    · refine ⟨0, by simp, ?_⟩
      simp only [List.getElem_cons_zero]
      rw [cgt_xor_cancel, Nat.xor_comm]
      exact h
    · obtain ⟨i, hi, hlt⟩ := ih (c ^^^ a) h
      refine ⟨i + 1, by simpa using hi, ?_⟩
      simp only [List.getElem_cons_succ]
      rw [cgt_xor_move]
      exact hlt

lemma cgt_nim_wf : WellFounded fun y x => y ∈ cgtNimOpt x := by
  refine Subrelation.wf (r := fun y x : List ℕ => y.sum < x.sum) (fun {y x} h => ?_)
    (measure List.sum).wf
  obtain ⟨i, hi, m, hm, rfl⟩ := h
  show (x.set i m).sum < x.sum
  have := cgt_sum_set x i hi m
  omega

lemma cgt_bouton_aux (n : ℕ) : ∀ l : List ℕ, l.sum = n →
    (cgtNimSumList l = 0 → CgtIsP cgtNimOpt l) ∧
      (cgtNimSumList l ≠ 0 → CgtIsN cgtNimOpt l) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hl
  constructor
  · intro h0
    refine cgtIsP_iff.2 fun l' hl' => ?_
    obtain ⟨i, hi, m, hm, rfl⟩ := hl'
    have hsum : (l.set i m).sum < n := by
      have := cgt_sum_set l i hi m
      omega
    refine (ih _ hsum _ rfl).2 ?_
    rw [cgt_nimSumList_set l i hi m, h0, Nat.zero_xor]
    intro h
    have : m = l[i] := by rw [← cgt_xor_cancel l[i] m, h, Nat.xor_zero]
    omega
  · intro h0
    obtain ⟨i, hi, hlt⟩ := cgt_exists_move l 0 (Nat.pos_of_ne_zero h0)
    rw [Nat.xor_zero] at hlt
    refine cgtIsN_iff.2 ⟨l.set i (l[i] ^^^ cgtNimSumList l), ⟨i, hi, _, hlt, rfl⟩, ?_⟩
    have hsum : (l.set i (l[i] ^^^ cgtNimSumList l)).sum < n := by
      have := cgt_sum_set l i hi (l[i] ^^^ cgtNimSumList l)
      omega
    refine (ih _ hsum _ rfl).1 ?_
    rw [cgt_nimSumList_set l i hi]
    exact cgt_xor_zero _ _

/-- **Theorem (Bouton's theorem).** A position of Nim with heaps of sizes `a₁, …, a_k` is a
P-position exactly when `a₁ ⊕ a₂ ⊕ ⋯ ⊕ a_k = 0`.

In Lean: the position is the list of the sizes of the heaps, and a move makes one heap smaller. -/
@[book "thm:cgt-bouton"]
theorem cgt_bouton (l : List ℕ) : CgtIsP cgtNimOpt l ↔ cgtNimSumList l = 0 := by
  constructor
  · intro hP
    by_contra h
    exact cgt_not_p_and_n cgt_nim_wf l ⟨hP, (cgt_bouton_aux _ l rfl).2 h⟩
  · exact (cgt_bouton_aux _ l rfl).1

end Nim

/-! ### Grundy values -/

/-- **Definition (Mex).** The mex of a finite set `S` of natural numbers is the least natural
number that is not in `S`.

In Lean: the mex is the infimum of the complement of `S`. -/
@[book "def:cgt-mex"]
noncomputable def cgtMex (S : Set ℕ) : ℕ := sInf Sᶜ

lemma cgtMex_notMem {S : Set ℕ} (hS : S.Finite) : cgtMex S ∉ S :=
  Nat.sInf_mem hS.infinite_compl.nonempty

lemma cgtMex_eq_zero_iff {S : Set ℕ} (hS : S.Finite) : cgtMex S = 0 ↔ 0 ∉ S := by
  constructor
  · intro h
    rw [← h]
    exact cgtMex_notMem hS
  · intro h
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le h)

section Grundy

variable {α : Type*}

/-- **Definition (Grundy value).** Let `x` be a position of a finite impartial game. The Grundy
value of `x` is `𝒢(x) = mex {𝒢(y) : y an option of x}`.

In Lean: the value is defined by well-founded recursion on the options, and `cgtGrundy_eq`
gives the equation of the book. -/
@[book "def:cgt-grundy"]
noncomputable def cgtGrundy (G : CgtGame α) : α → ℕ :=
  G.wf.fix fun x rec => cgtMex {n | ∃ y, ∃ h : y ∈ G.opt x, rec y h = n}

lemma cgtGrundy_eq (G : CgtGame α) (x : α) :
    cgtGrundy G x = cgtMex (cgtGrundy G '' G.opt x) := by
  rw [cgtGrundy, WellFounded.fix_eq]
  congr 1
  ext n
  exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, h⟩⟩

/-- **Lemma (Value 0 means P).** A position `x` is a P-position exactly when `𝒢(x) = 0`. -/
@[book "lem:cgt-grundy-zero"]
theorem cgt_grundy_zero (G : CgtGame α) (x : α) : CgtIsP G.opt x ↔ cgtGrundy G x = 0 := by
  refine G.wf.induction x ?_
  intro x ih
  rw [cgtGrundy_eq, cgtMex_eq_zero_iff ((G.finite_opt x).image _)]
  constructor
  · rintro hP ⟨y, hy, hy0⟩
    exact cgt_not_p_and_n G.wf y ⟨(ih y hy).2 hy0, cgtIsP_iff.1 hP y hy⟩
  · intro h
    refine cgtIsP_iff.2 fun y hy => (cgt_p_or_n G.wf y).resolve_left fun hPy => h ?_
    exact ⟨y, hy, (ih y hy).1 hPy⟩

end Grundy

end Math3.D11
