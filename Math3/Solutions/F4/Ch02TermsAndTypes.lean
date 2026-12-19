/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Math3.Exercises.F4.Ch02TermsAndTypes

/-!
# F4 Formal Mathematics, Chapter 2: solutions

The solutions of the Lean exercises of Chapter 2 of F4 Formal Mathematics, stated in
`Math3.Exercises.F4.Ch02TermsAndTypes`. Each proof here is complete.
-/

namespace Math3.Solutions.F4

open Math3.Exercises.F4

/-- Solution of the exercise `exr:typ-five-funs`. Each value holds by computation. -/
@[book "exr:typ-five-funs"]
theorem typFiveFuns : TypFiveFuns :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Solution of the exercise `exr:typ-tautologies`. Each proof is a term with `fun`; the third is
the rule S of combinatory logic. -/
@[book "exr:typ-tautologies"]
theorem typTautologies : TypTautologies :=
  ⟨fun _ _ hp _ => hp, fun _ _ h => Or.inl h.1, fun _ _ _ f g hp => f hp (g hp),
    fun _ h => h.2 h.1, fun _ _ h => h.1.elim (fun hp => (h.2 hp).elim) (fun hq => hq)⟩

/-- Solution of the exercise `exr:typ-curry`. The first direction curries, and the second
uncurries. -/
@[book "exr:typ-curry"]
theorem typCurry : TypCurry :=
  fun _ _ _ => ⟨fun h hp hq => h ⟨hp, hq⟩, fun h hpq => h hpq.1 hpq.2⟩

/-- Solution of the exercise `exr:typ-de-morgan`. Only the third law uses the excluded middle. -/
@[book "exr:typ-de-morgan"]
theorem typDeMorgan : TypDeMorgan :=
  ⟨fun _ _ => ⟨fun h => ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩,
      fun h hpq => hpq.elim h.1 h.2⟩,
    fun _ _ h hpq => h.elim (fun hnp => hnp hpq.1) (fun hnq => hnq hpq.2),
    fun p _ h => (Classical.em p).elim (fun hp => Or.inr (fun hq => h ⟨hp, hq⟩))
      (fun hnp => Or.inl hnp)⟩

/-- Solution of the exercise `exr:typ-exists`. The converse fails for `P x := x = 0` and
`Q x := x = 1`. -/
@[book "exr:typ-exists"]
theorem typExists : TypExists := by
  refine ⟨fun _ _ ⟨x, hp, hq⟩ => ⟨⟨x, hp⟩, ⟨x, hq⟩⟩,
    fun _ => ⟨fun h x hx => h ⟨x, hx⟩, fun h ⟨x, hx⟩ => h x hx⟩, fun h => ?_⟩
  obtain ⟨x, h0, h1⟩ := h (fun x => x = 0) (fun x => x = 1) ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  exact absurd (h0.symm.trans h1) (by decide)

/-- Solution of the exercise `exr:typ-tree-size`, by induction on the tree. -/
@[book "exr:typ-tree-size"]
theorem typTreeSize : TypTreeSize := by
  intro size h0 hs t
  induction t with
  | leaf => rfl
  | node l a r ihl ihr =>
    rw [Math3.F4.BTree.mirror, hs, hs, ihl, ihr]
    omega

/-- Solution of the exercise `exr:typ-append`. The first fact is the first equation of the
definition; the second needs induction on `l`, since the recursion is on the first list. -/
@[book "exr:typ-append"]
theorem typAppend : TypAppend := by
  intro α append h0 hs
  refine ⟨h0, fun l => ?_⟩
  induction l with
  | nil => exact h0 _
  | cons a k ih => rw [hs, ih]

/-- Solution of the exercise `exr:typ-option`, by cases on the list. -/
@[book "exr:typ-option"]
theorem typOption : TypOption := by
  intro α head? h0 hs
  refine ⟨hs, fun l => ?_⟩
  cases l with
  | nil => simp [h0]
  | cons a k => simp [hs]

/-- Solution of the exercise `exr:typ-rfl-or-not`. `rfl` proves the first, third, sixth and
seventh equations; the others need `Nat.one_add`, `Nat.zero_mul` and `Nat.mul_one`. -/
@[book "exr:typ-rfl-or-not"]
theorem typRflOrNot : TypRflOrNot :=
  ⟨fun _ => rfl, Nat.one_add, fun _ => rfl, Nat.zero_mul, Nat.mul_one, rfl, rfl⟩

namespace MyNat

open Math3.Exercises.F4.MyNat

theorem add_succ (m n : Math3.Exercises.F4.MyNat) : add m (succ n) = succ (add m n) := rfl

theorem zero_add (n : Math3.Exercises.F4.MyNat) : add zero n = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [add_succ, ih]

theorem succ_add (m n : Math3.Exercises.F4.MyNat) : add (succ m) n = succ (add m n) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [add_succ, ih, add_succ]

end MyNat

/-- Solution of the exercise `exr:typ-add-left`. By `rfl`: `add m zero = m`,
`add m (succ n) = succ (add m n)`, `add' zero n = n` and `add' (succ m) n = succ (add' m n)`. The
lemmas `zero_add` and `succ_add` move `zero` and `succ` across the first argument of `add`. -/
@[book "exr:typ-add-left"]
theorem typAddLeft : TypAddLeft := by
  intro m n
  induction m with
  | zero => exact (MyNat.zero_add n).symm
  | succ k ih =>
    change Math3.Exercises.F4.MyNat.succ _ = _
    rw [ih, MyNat.succ_add]

/-- Solution of the exercise `exr:typ-even`. From left to right, induction on the proof of `Ev n`;
from right to left, write `n = 2 * k` and use induction on `k`. -/
@[book "exr:typ-even"]
theorem typEven : TypEven := by
  intro n
  constructor
  · intro h
    induction h with
    | zero => rfl
    | step k _ ih => omega
  · intro h
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    clear h
    induction k with
    | zero => exact Ev.zero
    | succ j ih =>
      have e : 2 * (j + 1) = 2 * j + 2 := by ring
      rw [e]
      exact Ev.step _ ih

/-- Solution of the exercise `exr:typ-btree-rec`, by induction on the tree. -/
@[book "exr:typ-btree-rec"]
theorem typBtreeRec : TypBtreeRec := by
  intro t
  induction t with
  | leaf => rfl
  | node l a r ihl ihr =>
    change _ + a + _ = Math3.F4.BTree.sum l + a + Math3.F4.BTree.sum r
    rw [ihl, ihr]

/-- The Ackermann function, with the pairs of arguments ordered by the first and then by the
second. -/
def ack : ℕ → ℕ → ℕ
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

/-- Solution of the exercise `exr:typ-ackermann`. The calls `ack m 1` and `ack m (...)` go down in
the first part, and the call `ack (m + 1) n` keeps the first part and goes down in the second. -/
@[book "exr:typ-ackermann"]
theorem typAckermann : TypAckermann :=
  ⟨ack, fun n => by rw [ack], fun m => by rw [ack], fun m n => by rw [ack], by simp [ack]⟩

end Math3.Solutions.F4
