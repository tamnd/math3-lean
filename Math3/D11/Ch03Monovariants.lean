/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# D11 Chapter 3: monovariants

This module states and proves the results of Chapter 3 of the volume D11.

* Monovariants of a process, and the theorem that a monovariant with values in the natural
  numbers stops the process.
* The signs in a table of integers, and the bound on the number of moves.
* The pentagon of IMO 1986 and the change of its monovariant at a step.
* The lexicographic order on lists of natural numbers and its well-foundedness.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D11

open Finset

/-! ### Monovariants -/

/-- **Definition (Monovariant).** Let `f` be a function from the states of a process to the real
numbers. Then `f` is a monovariant if every move changes `f` in the same direction: either
`f t ≤ f s` for every move from a state `s` to a state `t`, or `f t ≥ f s` for every move.

In Lean: the process is a relation `move` on the states. -/
@[book "def:mono-monovariant"]
def MonoMonovariant {σ : Type*} (move : σ → σ → Prop) (f : σ → ℝ) : Prop :=
  (∀ s t, move s t → f t ≤ f s) ∨ (∀ s t, move s t → f s ≤ f t)

/-- **Theorem (A natural monovariant stops the process).** Let `f` be a function from the states
of a process to the natural numbers, and let every move lower `f`. Then every sequence of moves
from a state `s` is finite, and it has at most `f s` moves.

In Lean: a run of `k` moves from `s 0` has `k ≤ f (s 0)`, and there is no infinite run. -/
@[book "thm:mono-stops"]
theorem mono_stops {σ : Type*} {move : σ → σ → Prop} {f : σ → ℕ}
    (hf : ∀ s t, move s t → f t < f s) :
    (∀ (s : ℕ → σ) (k : ℕ), (∀ i < k, move (s i) (s (i + 1))) → k ≤ f (s 0)) ∧
      ¬∃ s : ℕ → σ, ∀ n, move (s n) (s (n + 1)) := by
  have key : ∀ (s : ℕ → σ) (k : ℕ), (∀ i < k, move (s i) (s (i + 1))) →
      f (s k) + k ≤ f (s 0) := by
    intro s k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih fun i hi => hk i (by omega)
      have h2 := hf _ _ (hk k (by omega))
      omega
  refine ⟨fun s k hk => by have := key s k hk; omega, ?_⟩
  rintro ⟨s, hs⟩
  have := key s (f (s 0) + 1) fun i _ => hs i
  omega

/-! ### Changing signs in a table -/

/-- The table `M` with the signs of row `i` changed. -/
def monoRowFlip {m n : ℕ} (M : Fin m → Fin n → ℤ) (i : Fin m) : Fin m → Fin n → ℤ :=
  fun a b => if a = i then -M a b else M a b

/-- The table `M` with the signs of column `j` changed. -/
def monoColFlip {m n : ℕ} (M : Fin m → Fin n → ℤ) (j : Fin n) : Fin m → Fin n → ℤ :=
  fun a b => if b = j then -M a b else M a b

/-- A move of the sign process: change the signs of a row or a column with a negative sum. -/
inductive MonoSignMove {m n : ℕ} : (Fin m → Fin n → ℤ) → (Fin m → Fin n → ℤ) → Prop
  | row (M : Fin m → Fin n → ℤ) (i : Fin m) :
      ∑ b, M i b < 0 → MonoSignMove M (monoRowFlip M i)
  | col (M : Fin m → Fin n → ℤ) (j : Fin n) :
      ∑ a, M a j < 0 → MonoSignMove M (monoColFlip M j)

/-- The total of the entries of a table. -/
def monoTotal {m n : ℕ} (M : Fin m → Fin n → ℤ) : ℤ := ∑ a, ∑ b, M a b

/-- The sum of the absolute values of the entries of a table. -/
def monoAbs {m n : ℕ} (M : Fin m → Fin n → ℤ) : ℤ := ∑ a, ∑ b, |M a b|

lemma monoTotal_le_monoAbs {m n : ℕ} (M : Fin m → Fin n → ℤ) : monoTotal M ≤ monoAbs M :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_abs_self _

lemma monoTotal_rowFlip {m n : ℕ} (M : Fin m → Fin n → ℤ) (i : Fin m) :
    monoTotal (monoRowFlip M i) = monoTotal M - 2 * ∑ b, M i b := by
  have h : ∀ a b, monoRowFlip M i a b = M a b - 2 * (if a = i then M a b else 0) := by
    intro a b; unfold monoRowFlip; split_ifs <;> ring
  simp only [monoTotal, h, sum_sub_distrib, ← mul_sum]
  rw [mul_sum, ← sum_sub_distrib]
  simp

lemma monoTotal_colFlip {m n : ℕ} (M : Fin m → Fin n → ℤ) (j : Fin n) :
    monoTotal (monoColFlip M j) = monoTotal M - 2 * ∑ a, M a j := by
  have h : ∀ a b, monoColFlip M j a b = M a b - 2 * (if b = j then M a b else 0) := by
    intro a b; unfold monoColFlip; split_ifs <;> ring
  simp only [monoTotal, h, sum_sub_distrib, ← mul_sum]
  simp [mul_sum]

lemma monoAbs_rowFlip {m n : ℕ} (M : Fin m → Fin n → ℤ) (i : Fin m) :
    monoAbs (monoRowFlip M i) = monoAbs M := by
  unfold monoAbs monoRowFlip
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

lemma monoAbs_colFlip {m n : ℕ} (M : Fin m → Fin n → ℤ) (j : Fin n) :
    monoAbs (monoColFlip M j) = monoAbs M := by
  unfold monoAbs monoColFlip
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

lemma monoSignMove_total {m n : ℕ} {M N : Fin m → Fin n → ℤ} (h : MonoSignMove M N) :
    monoTotal M + 2 ≤ monoTotal N ∧ monoAbs N = monoAbs M := by
  cases h with
  | row i hi => exact ⟨by rw [monoTotal_rowFlip]; omega, monoAbs_rowFlip M i⟩
  | col j hj => exact ⟨by rw [monoTotal_colFlip]; omega, monoAbs_colFlip M j⟩

/-- **Proposition (Changing signs in a table).** Start with a table of integers, and let a move
change the signs of a row or a column with a negative sum. Then every sequence of moves stops,
after at most `(A - T₀) / 2` moves, where `T₀` is the total at the start and `A` is the sum of
the absolute values of the entries. When it stops, every row and every column has a sum of at
least 0.

In Lean: a run of `k` moves from `s 0` has `T₀ + 2 k ≤ A`, and a table with no move has all its
row and column sums at least 0. -/
@[book "prop:mono-signs"]
theorem mono_signs {m n : ℕ} :
    (∀ (s : ℕ → Fin m → Fin n → ℤ) (k : ℕ), (∀ i < k, MonoSignMove (s i) (s (i + 1))) →
        monoTotal (s 0) + 2 * k ≤ monoAbs (s 0)) ∧
      ∀ M : Fin m → Fin n → ℤ, (∀ N, ¬MonoSignMove M N) →
        (∀ i, 0 ≤ ∑ b, M i b) ∧ ∀ j, 0 ≤ ∑ a, M a j := by
  refine ⟨fun s k hk => ?_, fun M hM => ?_⟩
  · have key : monoTotal (s 0) + 2 * k ≤ monoTotal (s k) ∧ monoAbs (s k) = monoAbs (s 0) := by
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨h1, h2⟩ := ih fun i hi => hk i (by omega)
        obtain ⟨h3, h4⟩ := monoSignMove_total (hk k (by omega))
        push_cast
        exact ⟨by linarith, h4.trans h2⟩
    have := monoTotal_le_monoAbs (s k)
    linarith [key.1, key.2]
  · exact ⟨fun i => not_lt.1 fun h => hM _ (.row M i h),
      fun j => not_lt.1 fun h => hM _ (.col M j h)⟩

/-! ### The pentagon of IMO 1986 -/

/-- A step of the pentagon process at the vertex `i`: the numbers `x, y, z` at the vertices
`i - 1, i, i + 1` become `x + y, -y, z + y`. -/
def monoPentStep (x : Fin 5 → ℤ) (i : Fin 5) : Fin 5 → ℤ :=
  fun j => if j = i then -x i else if j = i + 1 ∨ j = i - 1 then x j + x i else x j

/-- The monovariant of the pentagon: the sum of the squares `(x (i + 1) - x (i - 1)) ^ 2`. -/
def monoPentF (x : Fin 5 → ℤ) : ℤ := ∑ i, (x (i + 1) - x (i - 1)) ^ 2

/-- **Proposition (The pentagon must stop).** A step at a vertex with the number `y < 0` changes
`f` by exactly `2 y S`. Since `S ≥ 1` and `y ≤ -1`, every step lowers `f` by at least 2, and the
process stops after at most `f / 2` steps, where `f` is its value at the start.

In Lean: the step keeps the sum `S`, it changes `f` by `2 y S`, and it lowers `f` by at least 2
when `y < 0` and `S > 0`. The number of steps is in `mono_pentagon_stops`. -/
@[book "prop:mono-pentagon"]
theorem mono_pentagon (x : Fin 5 → ℤ) (i : Fin 5) :
    ∑ j, monoPentStep x i j = ∑ j, x j ∧
      monoPentF (monoPentStep x i) = monoPentF x + 2 * x i * ∑ j, x j ∧
      (x i < 0 → 0 < ∑ j, x j → monoPentF (monoPentStep x i) + 2 ≤ monoPentF x) := by
  have hS : ∑ j, monoPentStep x i j = ∑ j, x j := by
    fin_cases i <;> simp [monoPentStep, Fin.sum_univ_five] <;> ring
  have hF : monoPentF (monoPentStep x i) = monoPentF x + 2 * x i * ∑ j, x j := by
    fin_cases i <;> simp [monoPentF, monoPentStep, Fin.sum_univ_five] <;> ring
  refine ⟨hS, hF, fun hy hpos => ?_⟩
  rw [hF]
  nlinarith

/-- **Proposition (The pentagon must stop).** The process stops after at most `f / 2` steps, where
`f` is its value at the start.

In Lean: `n` steps in a row, each at a vertex with a negative number, have `2 n ≤ f`. -/
@[book "prop:mono-pentagon"]
theorem mono_pentagon_stops (x : ℕ → Fin 5 → ℤ) (i : ℕ → Fin 5) (n : ℕ) (hS : 0 < ∑ j, x 0 j)
    (h : ∀ k < n, x k (i k) < 0 ∧ x (k + 1) = monoPentStep (x k) (i k)) :
    2 * (n : ℤ) ≤ monoPentF (x 0) := by
  have key : ∀ k ≤ n, ∑ j, x k j = ∑ j, x 0 j ∧
      monoPentF (x k) + 2 * (k : ℤ) ≤ monoPentF (x 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := h k (by omega)
      obtain ⟨h5, -, h6⟩ := mono_pentagon (x k) (i k)
      rw [h4]
      refine ⟨h5.trans h1, ?_⟩
      have := h6 h3 (h1 ▸ hS)
      push_cast
      linarith
  have h0 : 0 ≤ monoPentF (x n) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [(key n le_rfl).2]

/-! ### The lexicographic order -/

/-- **Definition (Lexicographic order).** Let `a = (a₁, …, a_k)` and `b = (b₁, …, b_k)` be lists
of `k` natural numbers, and let `a ≠ b`. Let `i` be the first place where they differ. Then
`a < b` in the lexicographic order if `aᵢ < bᵢ`. -/
@[book "def:mono-lex"]
def MonoLexLt {k : ℕ} (a b : Fin k → ℕ) : Prop :=
  ∃ i, (∀ j < i, a j = b j) ∧ a i < b i

/-- **Theorem (The lexicographic order has no infinite falling chain).** For every `k ≥ 1`, there
is no infinite sequence `t₁ > t₂ > t₃ > ⋯` of lists in `ℕ^k`, in the lexicographic order.

In Lean: the order is well-founded, and no sequence falls at every step. The statement holds for
`k = 0` too. -/
@[book "thm:mono-lex-wellfounded"]
theorem mono_lex_wellFounded (k : ℕ) :
    WellFounded (@MonoLexLt k) ∧ ¬∃ t : ℕ → Fin k → ℕ, ∀ n, MonoLexLt (t (n + 1)) (t n) := by
  have hwf : WellFounded (@MonoLexLt k) :=
    Pi.Lex.wellFounded (· < ·) (s := fun _ => (· < ·)) (hs := fun _ => wellFounded_lt)
  refine ⟨hwf, ?_⟩
  rintro ⟨t, ht⟩
  obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (h := hwf) t
  exact hn (ht n)

end Math3.D11
