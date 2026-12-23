/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.LinearRecurrence
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Math3.Core

/-!
# D1 Chapter 6: Recurrences

This module states and proves the results of Chapter 6 of the volume D1.

* The towers of Hanoi as a puzzle of states and legal moves, with the least number of moves
  `2 ^ n - 1`; the rule for lines in the plane; the tilings of a strip by squares and dominoes,
  counted by the Fibonacci numbers `Nat.fib`.
* Linear recurrences with constant coefficients and an extra term, their solutions, the tie to
  Mathlib's `LinearRecurrence`, and the characteristic polynomial.
* Geometric solutions, the theorem on distinct roots (by the Vandermonde determinant), and the
  theorem on repeated roots, with the operators `Δ_r` and `L_p` of the book written through the
  shift of sequences and `Polynomial.aeval`.
* Recurrences with an extra term: the solutions are a particular solution plus the solutions of
  the homogeneous part, and an extra term `Q(n) s^n` has a particular solution `n^m q(n) s^n`.
* The golden ratio (Mathlib's `Real.goldenRatio`), Binet's formula, the nearest integer, the
  quotients of neighbours, the doubling formulas, and fast doubling as a program that runs.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D1

open Finset Polynomial

/-! ### The towers of Hanoi -/

/-- A move of the towers of Hanoi with `n` discs. The discs are `Fin n`, and disc `i` is smaller
than disc `j` when `i < j`. A state `x : Fin n → Fin 3` gives the peg of each disc. A move takes a
disc `d` to a new peg `p`; no smaller disc may lie on the old peg of `d` (so `d` is on top) or on
`p` (so `d` goes on top of larger discs only). -/
def RecHanoiMove {n : ℕ} (x y : Fin n → Fin 3) : Prop :=
  ∃ d : Fin n, ∃ p : Fin 3, x d ≠ p ∧ (∀ e, e < d → x e ≠ x d ∧ x e ≠ p) ∧
    y = Function.update x d p

/-- A solution with `L` moves that carries the tower from peg `a` to peg `b`: a sequence of
states `w 0, ..., w L` from all discs on `a` to all discs on `b`, each one a move from the one
before. -/
def RecHanoiSolves (n L : ℕ) (w : ℕ → Fin n → Fin 3) (a b : Fin 3) : Prop :=
  w 0 = (fun _ => a) ∧ w L = (fun _ => b) ∧ ∀ t < L, RecHanoiMove (w t) (w (t + 1))

/-- The least number `T_n` of moves that carry a tower of `n` discs from peg 0 to peg 1. -/
noncomputable def recHanoi (n : ℕ) : ℕ :=
  sInf {L | ∃ w, RecHanoiSolves n L w 0 1}

/-- A move can be undone. -/
theorem recHanoiMove_symm {n : ℕ} {x y : Fin n → Fin 3} (h : RecHanoiMove x y) :
    RecHanoiMove y x := by
  obtain ⟨d, p, hd, hsm, rfl⟩ := h
  refine ⟨d, x d, by rw [Function.update_self]; exact hd.symm, fun e he => ?_, ?_⟩
  · rw [Function.update_self, Function.update_of_ne he.ne]
    exact ⟨(hsm e he).2, (hsm e he).1⟩
  · simp

/-- Forgetting the largest disc turns a move into a move or into no change. -/
theorem recHanoi_init {n : ℕ} {x y : Fin (n + 1) → Fin 3} (h : x = y ∨ RecHanoiMove x y) :
    Fin.init x = Fin.init y ∨ RecHanoiMove (Fin.init x) (Fin.init y) := by
  rcases h with rfl | ⟨d, p, hd, hsm, rfl⟩
  · exact Or.inl rfl
  · induction d using Fin.lastCases with
    | last =>
      left
      funext e
      simp [Fin.init]
    | cast d =>
      right
      exact ⟨d, p, hd, fun e he => hsm e.castSucc (Fin.castSucc_lt_castSucc_iff.2 he),
        Fin.init_update_castSucc ..⟩

/-- A move of the smaller discs stays a move when the largest disc sits on any peg. -/
theorem recHanoiMove_snoc {n : ℕ} {x y : Fin n → Fin 3} (c : Fin 3) (h : RecHanoiMove x y) :
    RecHanoiMove (Fin.snoc (α := fun _ => Fin 3) x c) (Fin.snoc (α := fun _ => Fin 3) y c) := by
  obtain ⟨d, p, hd, hsm, rfl⟩ := h
  refine ⟨d.castSucc, p, by simpa using hd, fun e he => ?_, Fin.snoc_update ..⟩
  induction e using Fin.lastCases with
  | last => exact absurd he (not_lt.2 (Fin.castSucc_lt_last d).le)
  | cast e =>
    simpa using hsm e (Fin.castSucc_lt_castSucc_iff.1 he)

/-- Two pegs leave a third one. -/
theorem recHanoi_third : ∀ a p : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ p := by
  decide

/-- The third peg is unique. -/
theorem recHanoi_third_unique : ∀ a p c x : Fin 3, a ≠ p → c ≠ a → c ≠ p → x ≠ a → x ≠ p →
    x = c := by
  decide

theorem recHanoi_snoc_const {n : ℕ} (a : Fin 3) :
    (Fin.snoc (α := fun _ => Fin 3) (fun _ : Fin n => a) a) = fun _ => a := by
  funext e
  induction e using Fin.lastCases <;> simp

/-- The first move of the largest disc. If the largest disc leaves peg `a`, where all discs
start, the smaller discs need at least `2 ^ n - 1` steps before. -/
theorem recHanoi_first {n : ℕ}
    (ih : ∀ (a b : Fin 3), a ≠ b → ∀ (L : ℕ) (w : ℕ → Fin n → Fin 3),
      w 0 = (fun _ => a) → w L = (fun _ => b) →
      (∀ t < L, w t = w (t + 1) ∨ RecHanoiMove (w t) (w (t + 1))) → 2 ^ n - 1 ≤ L)
    (a : Fin 3) (L : ℕ) (w : ℕ → Fin (n + 1) → Fin 3) (h0 : w 0 = fun _ => a)
    (hL : w L (Fin.last n) ≠ a)
    (hw : ∀ t < L, w t = w (t + 1) ∨ RecHanoiMove (w t) (w (t + 1))) :
    ∃ i, 1 ≤ i ∧ i ≤ L ∧ 2 ^ n - 1 ≤ i - 1 ∧ ∀ t < i, w t (Fin.last n) = a := by
  classical
  have hex : ∃ i, w i (Fin.last n) ≠ a := ⟨L, hL⟩
  obtain ⟨i, hi, hmin⟩ : ∃ i, w i (Fin.last n) ≠ a ∧ ∀ t < i, w t (Fin.last n) = a :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => not_not.1 (Nat.find_min hex ht)⟩
  have hiL : i ≤ L := by
    by_contra h
    exact hL (hmin L (by omega))
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := by
    refine ⟨i - 1, ?_⟩
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exact absurd (by rw [h0]) hi
    · omega
  refine ⟨j + 1, by omega, hiL, ?_, hmin⟩
  have hja : w j (Fin.last n) = a := hmin j (by omega)
  rcases hw j (by omega) with h | ⟨d, p, hd, hsm, hy⟩
  · exact absurd (by rw [← h, hja]) hi
  · induction d using Fin.lastCases with
    | cast d =>
      exfalso
      apply hi
      rw [hy, Function.update_of_ne (Fin.castSucc_lt_last d).ne', hja]
    | last =>
      rw [hja] at hd hsm
      obtain ⟨c, hca, hcp⟩ := recHanoi_third a p
      have hthird : ∀ x : Fin 3, x ≠ a → x ≠ p → x = c := fun x =>
        recHanoi_third_unique a p c x hd hca hcp
      have := ih a c hca.symm j (fun t => Fin.init (w t)) (by funext e; simp [h0, Fin.init])
        (by
          funext e
          exact hthird _ (hsm e.castSucc (Fin.castSucc_lt_last e)).1
            (hsm e.castSucc (Fin.castSucc_lt_last e)).2)
        (fun t ht => recHanoi_init (hw t (by omega)))
      omega

/-- The lower bound: any sequence of states from all discs on `a` to all discs on `b ≠ a`, in
which each step is a move or no change, has at least `2 ^ n - 1` steps. -/
theorem recHanoi_lower : ∀ (n : ℕ) (a b : Fin 3), a ≠ b → ∀ (L : ℕ) (w : ℕ → Fin n → Fin 3),
    w 0 = (fun _ => a) → w L = (fun _ => b) →
    (∀ t < L, w t = w (t + 1) ∨ RecHanoiMove (w t) (w (t + 1))) → 2 ^ n - 1 ≤ L
  | 0, _, _, _, _, _, _, _, _ => by simp
  | n + 1, a, b, hab, L, w, h0, hL, hw => by
    obtain ⟨i, hi1, hiL, hi, hmin⟩ :=
      recHanoi_first (recHanoi_lower n) a L w h0 (by rw [hL]; exact hab.symm) hw
    have hrev : ∀ t < L, w (L - t) = w (L - (t + 1)) ∨
        RecHanoiMove (w (L - t)) (w (L - (t + 1))) := by
      intro t ht
      have h := hw (L - (t + 1)) (by omega)
      rw [show L - (t + 1) + 1 = L - t by omega] at h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (recHanoiMove_symm h)
    obtain ⟨i', hi1', -, hi', hmin'⟩ :=
      recHanoi_first (recHanoi_lower n) b L (fun t => w (L - t)) (by simpa using hL)
        (by simp only [Nat.sub_self, h0]; exact hab) hrev
    have hsum : i - 1 + i' ≤ L := by
      by_contra hc
      have h := hmin' (L - (i - 1)) (by omega)
      rw [show L - (L - (i - 1)) = i - 1 by omega, hmin (i - 1) (by omega)] at h
      exact hab h
    rw [pow_succ]
    omega

/-- The upper bound: `2 ^ n - 1` moves carry the tower from any peg to any other peg. -/
theorem recHanoi_upper : ∀ (n : ℕ) (a b : Fin 3), a ≠ b → ∃ w, RecHanoiSolves n (2 ^ n - 1) w a b
  | 0, a, b, _ => ⟨fun _ _ => a, rfl, funext fun e => e.elim0, fun t ht => by simp at ht⟩
  | n + 1, a, b, hab => by
    obtain ⟨c, hca, hcb⟩ := recHanoi_third a b
    obtain ⟨u, hu0, huL, hu⟩ := recHanoi_upper n a c hca.symm
    obtain ⟨v, hv0, hvL, hv⟩ := recHanoi_upper n c b hcb
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hN : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + 1 + (2 ^ n - 1) := by rw [pow_succ]; omega
    refine ⟨fun t => if t ≤ 2 ^ n - 1 then Fin.snoc (α := fun _ => Fin 3) (u t) a
      else Fin.snoc (α := fun _ => Fin 3) (v (t - 2 ^ n)) b, ?_, ?_, ?_⟩
    · simp [hu0, recHanoi_snoc_const]
    · dsimp only
      rw [hN, ite_eq_right (by omega),
        show 2 ^ n - 1 + 1 + (2 ^ n - 1) - 2 ^ n = 2 ^ n - 1 by omega,
        hvL, recHanoi_snoc_const]
    · intro t ht
      dsimp only
      rw [hN] at ht
      rcases lt_trichotomy t (2 ^ n - 1) with h | h | h
      · rw [ite_eq_left h.le, ite_eq_left (by omega)]
        exact recHanoiMove_snoc a (hu t h)
      · subst h
        rw [ite_eq_left le_rfl, ite_eq_right (by omega), show 2 ^ n - 1 + 1 - 2 ^ n = 0 by omega,
          huL, hv0]
        refine ⟨Fin.last n, b, by simpa using hab, fun e he => ?_, ?_⟩
        · induction e using Fin.lastCases with
          | last => exact absurd he (lt_irrefl _)
          | cast e => simpa using ⟨hca, hcb⟩
        · rw [Fin.update_snoc_last]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show t + 1 - 2 ^ n = t - 2 ^ n + 1 by omega]
        exact recHanoiMove_snoc b (hv _ (by omega))

/-- For each `n ≥ 1`, `T_n = 2 T_{n-1} + 1`. So `T_n = 2^n - 1` for each `n ≥ 0`.

In Lean: `T_n` is `recHanoi n`, the least length of a sequence of legal moves (`RecHanoiMove`)
from all discs on peg 0 to all discs on peg 1. -/
@[book "prop:hanoi-moves"]
theorem rec_hanoi_moves :
    (∀ n, 1 ≤ n → recHanoi n = 2 * recHanoi (n - 1) + 1) ∧ ∀ n, recHanoi n = 2 ^ n - 1 := by
  have key : ∀ n, recHanoi n = 2 ^ n - 1 := by
    intro n
    apply le_antisymm
    · obtain ⟨w, hw⟩ := recHanoi_upper n 0 1 (by decide)
      exact Nat.sInf_le ⟨w, hw⟩
    · apply le_csInf ⟨_, recHanoi_upper n 0 1 (by decide)⟩
      rintro L ⟨w, h0, hL, hw⟩
      exact recHanoi_lower n 0 1 (by decide) L w h0 hL fun t ht => Or.inr (hw t ht)
  refine ⟨fun n hn => ?_, key⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [key, key, Nat.add_sub_cancel, pow_succ]
  omega

/-! ### Lines in the plane -/

/-- The numbers `L_n` given by the rule of the book: `L_0 = 1` and `L_n = L_{n-1} + n`. -/
def recLines : ℕ → ℕ
  | 0 => 1
  | n + 1 => recLines n + (n + 1)

/-- For each `n ≥ 1`, `L_n = L_{n-1} + n`. So `L_n = 1 + n(n+1)/2` for each `n ≥ 0`.

In Lean: the statement is on the numbers `recLines n` only. `recLines` is defined by the rule
`L_n = L_{n-1} + n` that the proof of the book draws from the geometry, and the theorem proves the
rule and the closed formula.

Partial: The regions of the plane, and so the proof that `n` lines give `L_n = L_{n-1} + n` regions,
are left out. -/
theorem rec_lines_regions :
    (∀ n, 1 ≤ n → recLines n = recLines (n - 1) + n) ∧ ∀ n, recLines n = 1 + n * (n + 1) / 2 := by
  refine ⟨fun n hn => ?_, fun n => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rfl
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [recLines, ih, show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ two_pos]
      ring

/-! ### Tilings with squares and dominoes -/

/-- A piece of a tiling of a strip: a square fills one cell, a domino fills two. -/
inductive RecPiece
  | square
  | domino
  deriving DecidableEq

/-- The number of cells that a list of pieces, read from left to right, covers. -/
def recTileLength : List RecPiece → ℕ
  | [] => 0
  | RecPiece.square :: l => 1 + recTileLength l
  | RecPiece.domino :: l => 2 + recTileLength l

theorem recTiles_zero : {l | recTileLength l = 0} = {[]} := by
  ext l
  rcases l with _ | ⟨_ | _, l⟩ <;> simp [recTileLength]

theorem recTiles_one : {l | recTileLength l = 1} = {[RecPiece.square]} := by
  ext l
  rcases l with _ | ⟨_ | _, _ | ⟨_ | _, l⟩⟩ <;> simp [recTileLength] <;> omega

/-- The sum rule step: a tiling of `n + 2` cells starts with a square or with a domino. -/
theorem recTiles_add_two (n : ℕ) : {l | recTileLength l = n + 2} =
    List.cons RecPiece.square '' {l | recTileLength l = n + 1} ∪
      List.cons RecPiece.domino '' {l | recTileLength l = n} := by
  ext l
  constructor
  · intro h
    rcases l with _ | ⟨_ | _, l⟩
    · simp [recTileLength] at h
    · left; exact ⟨l, by simp only [recTileLength, Set.mem_ofPred_eq] at h ⊢; omega, rfl⟩
    · right; exact ⟨l, by simp only [recTileLength, Set.mem_ofPred_eq] at h ⊢; omega, rfl⟩
  · rintro (⟨l, h, rfl⟩ | ⟨l, h, rfl⟩) <;>
      simp only [recTileLength, Set.mem_ofPred_eq] at h ⊢ <;> omega

theorem recTiles_card : ∀ n, {l | recTileLength l = n}.Finite ∧
    {l | recTileLength l = n}.ncard = Nat.fib (n + 1) ∧
    {l | recTileLength l = n + 1}.Finite ∧ {l | recTileLength l = n + 1}.ncard = Nat.fib (n + 2)
  | 0 => by
    simp only [zero_add, recTiles_zero, recTiles_one]
    simp
  | n + 1 => by
    obtain ⟨hf0, hc0, hf1, hc1⟩ := recTiles_card n
    refine ⟨hf1, hc1, ?_, ?_⟩
    · rw [recTiles_add_two]
      exact (hf1.image _).union (hf0.image _)
    · rw [recTiles_add_two, Set.ncard_union_eq _ (hf1.image _) (hf0.image _),
        Set.ncard_image_of_injective _ List.cons_injective,
        Set.ncard_image_of_injective _ List.cons_injective, hc0, hc1,
        Nat.fib_add_two (n := n + 1)]
      · ring
      · rw [Set.disjoint_left]
        rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
        simp at h

/-- For each `n ≥ 0`, the strip of `1 × n` cells has `t_n = F_{n+1}` tilings by squares and
dominoes.

In Lean: a tiling is the list of its pieces from left to right (`RecPiece`), the number of tilings
is the `Set.ncard` of the lists that cover `n` cells, and `F` is Mathlib's `Nat.fib`. -/
@[book "prop:rec-square-domino"]
theorem rec_square_domino (n : ℕ) :
    {l : List RecPiece | recTileLength l = n}.ncard = Nat.fib (n + 1) :=
  (recTiles_card n).2.1

/-! ### Linear recurrences -/

/-- A linear recurrence of order `k ≥ 1` with constant coefficients `c_1, ..., c_k`, `c_k ≠ 0`,
and an extra term `f(n)`: the rule
`a_n = c_1 a_{n-1} + c_2 a_{n-2} + ... + c_k a_{n-k} + f(n)` for `n ≥ k`.

In Lean: the numbers lie in a field `K`; `coeff i` is `c_{i+1}` for `i : Fin k`, and the extra
term is a sequence `extra : ℕ → K` whose values for `n < k` are not used. -/
@[book "def:linear-recurrence"]
structure RecLinear (K : Type*) [Field K] where
  /-- The order `k`. -/
  order : ℕ
  /-- The coefficients: `coeff i` is `c_{i+1}`. -/
  coeff : Fin order → K
  /-- The extra term `f(n)`. -/
  extra : ℕ → K
  order_pos : 0 < order
  coeff_last : coeff ⟨order - 1, Nat.sub_lt order_pos one_pos⟩ ≠ 0

namespace RecLinear

variable {K : Type*} [Field K] (E : RecLinear K)

/-- A solution is a sequence `(a_n)_{n ≥ 0}` that obeys the rule for each `n ≥ k`. -/
@[book "def:linear-recurrence"]
def IsSolution (a : ℕ → K) : Prop :=
  ∀ n, E.order ≤ n → a n = (∑ i : Fin E.order, E.coeff i * a (n - (i + 1))) + E.extra n

/-- The recurrence is homogeneous when `f(n) = 0` for each `n ≥ k`. -/
@[book "def:linear-recurrence"]
def IsHomogeneous : Prop :=
  ∀ n, E.order ≤ n → E.extra n = 0

/-- The homogeneous part: the same rule with `f(n)` replaced by 0. -/
def homogeneous : RecLinear K :=
  { E with extra := 0 }

theorem homogeneous_isHomogeneous : E.homogeneous.IsHomogeneous :=
  fun _ _ => rfl

/-- The recurrence as a `LinearRecurrence` of Mathlib, which writes the rule as
`u (n + k) = ∑ i, coeffs i * u (n + i)`. -/
def toLinearRecurrence : LinearRecurrence K :=
  ⟨E.order, fun i => E.coeff i.rev⟩

/-- A homogeneous recurrence has the same solutions as the `LinearRecurrence` of Mathlib. -/
theorem isSolution_iff_linearRecurrence (hE : E.IsHomogeneous) (a : ℕ → K) :
    E.IsSolution a ↔ E.toLinearRecurrence.IsSolution a := by
  have key : ∀ n, ∑ i : Fin E.order, E.coeff i.rev * a (n + i) =
      ∑ i : Fin E.order, E.coeff i * a (n + E.order - (i + 1)) := by
    intro n
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    congr 2
    omega
  constructor
  · intro h n
    change a (n + E.order) = ∑ i : Fin E.order, E.coeff i.rev * a (n + i)
    rw [h (n + E.order) (by omega), hE (n + E.order) (by omega), add_zero]
    exact (key n).symm
  · intro h n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + E.order := ⟨n - E.order, by omega⟩
    have hm : a (m + E.order) = ∑ i : Fin E.order, E.coeff i.rev * a (m + i) := h m
    rw [hE _ hn, add_zero, hm]
    exact key m

/-- The characteristic polynomial `p(x) = x^k - c_1 x^{k-1} - c_2 x^{k-2} - ... - c_k` of the
recurrence. -/
@[book "def:recurrence-characteristic-polynomial"]
noncomputable def charPoly : K[X] :=
  X ^ E.order - ∑ i : Fin E.order, C (E.coeff i) * X ^ (E.order - (i + 1))

/-- The characteristic polynomial is the one of Mathlib's `LinearRecurrence`. -/
theorem charPoly_eq : E.charPoly = E.toLinearRecurrence.charPoly := by
  simp only [charPoly, LinearRecurrence.charPoly, toLinearRecurrence,
    ← C_mul_X_pow_eq_monomial, C_1, one_mul]
  congr 1
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_).symm
  simp only [Fin.revPerm_apply, Fin.val_rev]
  congr 2
  omega

theorem charPoly_monic : E.charPoly.Monic := by
  rw [charPoly_eq]
  exact LinearRecurrence.charPoly_monic _

theorem natDegree_charPoly : E.charPoly.natDegree = E.order := by
  rw [charPoly_eq]
  exact natDegree_eq_of_degree_eq_some (LinearRecurrence.charPoly_degree_eq_order _)

theorem eval_charPoly (r : K) : E.charPoly.eval r =
    r ^ E.order - ∑ i : Fin E.order, E.coeff i * r ^ (E.order - (i + 1)) := by
  simp [charPoly, eval_finsetSum]

/-- Since `c_k ≠ 0`, the number 0 is not a root of the characteristic polynomial. -/
theorem eval_charPoly_zero : E.charPoly.eval 0 ≠ 0 := by
  have hk := E.order_pos
  rw [eval_charPoly, zero_pow hk.ne',
    Finset.sum_eq_single ⟨E.order - 1, Nat.sub_lt hk one_pos⟩]
  · simp only [show E.order - (E.order - 1 + 1) = 0 by omega, pow_zero, mul_one, zero_sub,
      neg_ne_zero]
    exact E.coeff_last
  · intro i _ hi
    have : E.order - (i + 1) ≠ 0 := by
      intro h
      apply hi
      ext
      simp only
      omega
    rw [zero_pow this, mul_zero]
  · simp

/-- The sequence that the rule defines from `k` start values. -/
def seq (u : Fin E.order → K) : ℕ → K
  | n =>
    if h : n < E.order then u ⟨n, h⟩
    else
      (∑ i : Fin E.order,
        have : n - (i + 1) < n := by have := i.isLt; omega
        E.coeff i * seq u (n - (i + 1))) + E.extra n

theorem seq_isSolution (u : Fin E.order → K) : E.IsSolution (E.seq u) := by
  intro n hn
  rw [seq, dite_eq_right (by omega)]

theorem seq_start (u : Fin E.order → K) (i : Fin E.order) : E.seq u i = u i := by
  rw [seq, dite_eq_left i.isLt]

/-- Two solutions with the same first `k` terms are equal. -/
theorem eq_of_isSolution {a b : ℕ → K} (ha : E.IsSolution a) (hb : E.IsSolution b)
    (h : ∀ n < E.order, a n = b n) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n E.order with hn | hn
    · exact h n hn
    · rw [ha n hn, hb n hn]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih _ (by have := i.isLt; omega)]

/-- Take a linear recurrence of order `k`.

1. For any numbers `u_0, ..., u_{k-1}`, the recurrence has exactly one solution with `a_i = u_i`
   for `i = 0, ..., k - 1`.
2. If the recurrence is homogeneous, `(a_n)` and `(b_n)` are solutions, and `s` and `t` are
   numbers, then `(s a_n + t b_n)` is a solution. -/
@[book "prop:rec-solutions"]
theorem rec_solutions :
    (∀ u : Fin E.order → K, ∃! a : ℕ → K, (∀ i : Fin E.order, a i = u i) ∧ E.IsSolution a) ∧
    (E.IsHomogeneous → ∀ a b : ℕ → K, E.IsSolution a → E.IsSolution b → ∀ s t : K,
      E.IsSolution fun n => s * a n + t * b n) := by
  refine ⟨fun u => ⟨E.seq u, ⟨E.seq_start u, E.seq_isSolution u⟩, ?_⟩, ?_⟩
  · rintro a ⟨ha0, ha⟩
    exact E.eq_of_isSolution ha (E.seq_isSolution u) fun n hn => by
      rw [show n = ((⟨n, hn⟩ : Fin E.order) : ℕ) from rfl, ha0, seq_start]
  · intro hE a b ha hb s t n hn
    simp only [hE n hn, add_zero]
    rw [ha n hn, hb n hn, hE n hn, add_zero, add_zero, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The sequence `(r^n)` obeys the rule at `n ≥ k` exactly when it obeys it at `k`. -/
theorem geom_rule (r : K) {n : ℕ} (hn : E.order ≤ n) :
    r ^ n - ∑ i : Fin E.order, E.coeff i * r ^ (n - (i + 1)) =
      r ^ (n - E.order) * E.charPoly.eval r := by
  rw [eval_charPoly, mul_sub, Finset.mul_sum, ← pow_add, Nat.sub_add_cancel hn]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, ← pow_add]
  congr 2
  have := i.isLt
  omega

/-- Let `r ≠ 0`. The sequence `(r^n)` solves the homogeneous recurrence with characteristic
polynomial `p` if and only if `p(r) = 0`.

In Lean: the hypothesis `r ≠ 0` is not needed. -/
@[book "prop:rec-geometric-solution"]
theorem rec_geometric_solution (hE : E.IsHomogeneous) (r : K) :
    E.IsSolution (fun n => r ^ n) ↔ E.charPoly.IsRoot r := by
  constructor
  · intro h
    have h1 := h E.order le_rfl
    dsimp only at h1
    rw [hE E.order le_rfl, add_zero] at h1
    have := E.geom_rule r le_rfl
    rw [← h1, sub_self, Nat.sub_self, pow_zero, one_mul] at this
    exact this.symm
  · intro h n hn
    have := E.geom_rule r hn
    rw [h.eq_zero, mul_zero, sub_eq_zero] at this
    rw [hE n hn, add_zero]
    exact this

/-- A sum of multiples of solutions of a homogeneous recurrence is a solution. -/
theorem isSolution_sum (hE : E.IsHomogeneous) {ι : Type*} (s : Finset ι) (b : ι → K)
    (g : ι → ℕ → K) (hg : ∀ i ∈ s, E.IsSolution (g i)) :
    E.IsSolution fun n => ∑ i ∈ s, b i * g i n := by
  intro n hn
  simp only [hE n hn, add_zero]
  calc ∑ i ∈ s, b i * g i n
      = ∑ i ∈ s, b i * ∑ j : Fin E.order, E.coeff j * g i (n - (j + 1)) :=
        Finset.sum_congr rfl fun i hi => by rw [hg i hi n hn, hE n hn, add_zero]
    _ = ∑ j : Fin E.order, E.coeff j * ∑ i ∈ s, b i * g i (n - (j + 1)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Take a homogeneous linear recurrence of order `k` whose characteristic polynomial has `k`
distinct roots `r_1, ..., r_k`, real or complex. Then a sequence `(a_n)` is a solution if and only
if there are numbers `b_1, ..., b_k` with `a_n = b_1 r_1^n + b_2 r_2^n + ... + b_k r_k^n` for each
`n ≥ 0`.

In Lean: the numbers lie in a field `K`, and the roots are an injective map `r : Fin k → K`. The
proof finds the `b_i` from the start values with the Vandermonde determinant. -/
@[book "thm:distinct-roots-solution"]
theorem rec_distinct_roots (hE : E.IsHomogeneous) (r : Fin E.order → K)
    (hr : Function.Injective r) (hroot : ∀ i, E.charPoly.IsRoot (r i)) (a : ℕ → K) :
    E.IsSolution a ↔ ∃ b : Fin E.order → K, ∀ n, a n = ∑ i, b i * r i ^ n := by
  have hsol : ∀ b : Fin E.order → K, E.IsSolution fun n => ∑ i, b i * r i ^ n := fun b =>
    E.isSolution_sum hE _ b (fun i n => r i ^ n)
      fun i _ => (E.rec_geometric_solution hE (r i)).2 (hroot i)
  constructor
  · intro ha
    set V := Matrix.vandermonde r
    have hV : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hr)
    set b := Matrix.vecMul (fun j : Fin E.order => a j) V⁻¹ with hb
    have hbV : Matrix.vecMul b V = fun j : Fin E.order => a j := by
      rw [hb, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hV, Matrix.vecMul_one]
    refine ⟨b, fun n => ?_⟩
    refine congrFun (E.eq_of_isSolution ha (hsol b) fun m hm => ?_) n
    have h := congrFun hbV ⟨m, hm⟩
    simp only [Matrix.vecMul, dotProduct, V, Matrix.vandermonde_apply] at h
    exact h.symm
  · rintro ⟨b, hb⟩
    rw [show a = fun n => ∑ i, b i * r i ^ n from funext hb]
    exact hsol b

/-! ### Repeated roots -/

end RecLinear

variable {K : Type*} [Field K]

/-- The shift of sequences, `(S a)_n = a_{n+1}`. -/
def recShift : Module.End K (ℕ → K) :=
  LinearMap.funLeft K K (· + 1)

theorem recShift_apply (a : ℕ → K) (n : ℕ) : recShift a n = a (n + 1) :=
  rfl

theorem recShift_pow_apply (i : ℕ) (a : ℕ → K) (n : ℕ) : (recShift ^ i) a n = a (n + i) := by
  induction i generalizing a n with
  | zero => rfl
  | succ i ih => rw [pow_succ, mul_apply_eq_comp, ih, recShift_apply, add_assoc]

/-- The operator `Δ_r` of the book: `(Δ_r a)_n = a_{n+1} - r a_n`. -/
def recDelta (r : K) (a : ℕ → K) : ℕ → K :=
  fun n => a (n + 1) - r * a n

/-- The operator `L_p` of the book for `p(x) = e_0 + e_1 x + ... + e_k x^k`:
`(L_p a)_n = e_0 a_n + e_1 a_{n+1} + ... + e_k a_{n+k}`. -/
noncomputable def recL (p : K[X]) (a : ℕ → K) : ℕ → K :=
  fun n => ∑ i ∈ range (p.natDegree + 1), p.coeff i * a (n + i)

/-- `L_p` is `p` evaluated at the shift. -/
theorem recL_eq_aeval (p : K[X]) (a : ℕ → K) : recL p a = aeval recShift p a := by
  funext n
  change ∑ i ∈ range (p.natDegree + 1), p.coeff i * a (n + i) = _
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, recShift_pow_apply, smul_eq_mul]

theorem recDelta_eq_aeval (r : K) (a : ℕ → K) : recDelta r a = aeval recShift (X - C r) a := by
  funext n
  simp [recDelta, Module.algebraMap_end_apply, recShift_apply]

theorem recL_mul (p q : K[X]) (a : ℕ → K) : recL (p * q) a = recL p (recL q a) := by
  simp only [recL_eq_aeval, map_mul, mul_apply_eq_comp]

/-- Let `p(x) = (x - r) p_1(x)`. For each sequence `a`, `L_p a = L_{p_1} (Δ_r a) = Δ_r (L_{p_1} a)`.
In particular, `a` obeys `p` if and only if `Δ_r a` obeys `p_1`.

In Lean: `a` obeys `p` when `recL p a = 0`. -/
@[book "lem:rec-peel"]
theorem rec_peel {p p₁ : K[X]} {r : K} (hp : p = (X - C r) * p₁) (a : ℕ → K) :
    recL p a = recL p₁ (recDelta r a) ∧ recL p a = recDelta r (recL p₁ a) ∧
      (recL p a = 0 ↔ recL p₁ (recDelta r a) = 0) := by
  have h1 : recL p a = recL p₁ (recDelta r a) := by
    rw [hp, mul_comm, recL_mul, recDelta_eq_aeval, ← recL_eq_aeval]
  have h2 : recL p a = recDelta r (recL p₁ a) := by
    rw [hp, recDelta_eq_aeval, ← recL_eq_aeval, recL_mul]
  exact ⟨h1, h2, by rw [h1]⟩

/-- The sequence `q(n) s^n` for a polynomial `q` and a number `s`. -/
noncomputable def recPG (q : K[X]) (s : K) : ℕ → K :=
  fun n => q.eval (n : K) * s ^ n

/-- The polynomial map behind `Δ_r` on `q(n) s^n`: `q ↦ s q(x + 1) - r q(x)`. -/
noncomputable def recStep (r s : K) : K[X] →ₗ[K] K[X] :=
  s • (taylor (1 : K)) - r • LinearMap.id

theorem recStep_apply (r s : K) (q : K[X]) : recStep r s q = s • taylor 1 q - r • q :=
  rfl

/-- The formula `Δ_r (q(n) s^n) = (s q(n+1) - r q(n)) s^n` of the book. -/
theorem recDelta_recPG (r s : K) (q : K[X]) :
    recDelta r (recPG q s) = recPG (recStep r s q) s := by
  funext n
  simp only [recDelta, recPG, recStep_apply, eval_sub, eval_smul, taylor_eval, smul_eq_mul,
    Nat.cast_succ, pow_succ]
  ring

theorem recDelta_sum {ι : Type*} (U : Finset ι) (r : K) (g : ι → ℕ → K) :
    recDelta r (fun n => ∑ t ∈ U, g t n) = fun n => ∑ t ∈ U, recDelta r (g t) n := by
  funext n
  simp only [recDelta, Finset.mul_sum, Finset.sum_sub_distrib]

theorem rec_coeff_smul (c : K) (p : K[X]) (n : ℕ) : (c • p).coeff n = c * p.coeff n := by
  simp

theorem rec_mem_degreeLT_zero {q : K[X]} : q ∈ degreeLT K 0 ↔ q = 0 := by
  rw [mem_degreeLT, Nat.cast_zero, ← not_le, zero_le_degree_iff, not_not]

theorem rec_degree_le_of_mem {q : K[X]} {d : ℕ} (h : q ∈ degreeLT K (d + 1)) : q.degree ≤ d := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero] at h
  rw [degree_le_iff_coeff_zero]
  intro m hm
  have : d < m := by exact_mod_cast hm
  exact h m (by omega)

theorem rec_mem_of_degree_le {q : K[X]} {d : ℕ} (h : q.degree ≤ d) : q ∈ degreeLT K (d + 1) := by
  rw [degree_le_iff_coeff_zero] at h
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro m hm
  exact h m (by exact_mod_cast (show d < m by omega))

theorem rec_degree_eq_iff {q : K[X]} {d : ℕ} :
    q.degree = d ↔ q ∈ degreeLT K (d + 1) ∧ q.coeff d ≠ 0 :=
  ⟨fun h => ⟨rec_mem_of_degree_le h.le, coeff_ne_zero_of_eq_degree h⟩,
    fun h => degree_eq_of_le_of_coeff_ne_zero (rec_degree_le_of_mem h.1) h.2⟩

theorem rec_taylor_mem {q : K[X]} {m : ℕ} (h : q ∈ degreeLT K m) : taylor 1 q ∈ degreeLT K m := by
  rw [mem_degreeLT, degree_taylor]
  exact mem_degreeLT.1 h

/-- If `deg q ≤ m`, then `q(x + 1)` and `q(x)` have the same coefficient of `x^m`. -/
theorem rec_taylor_coeff {q : K[X]} {m : ℕ} (h : q ∈ degreeLT K (m + 1)) :
    (taylor 1 q).coeff m = q.coeff m := by
  have hd := rec_degree_le_of_mem h
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hnd : q.natDegree ≤ m := natDegree_le_iff_degree_le.2 hd
  rcases hnd.lt_or_eq with hlt | heq
  · rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt]
    rwa [natDegree_taylor]
  · rw [← heq, coeff_taylor_natDegree]
    rfl

/-- `Δ_r` keeps the bound `deg < m` on the polynomial in front of `s^n`. -/
theorem recStep_mem {r s : K} {q : K[X]} {m : ℕ} (h : q ∈ degreeLT K m) :
    recStep r s q ∈ degreeLT K m := by
  rw [recStep_apply]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (rec_taylor_mem h)) (Submodule.smul_mem _ _ h)

theorem recStep_coeff (r s : K) {q : K[X]} {m : ℕ} (h : q ∈ degreeLT K (m + 1)) :
    (recStep r s q).coeff m = (s - r) * q.coeff m := by
  rw [recStep_apply, coeff_sub, rec_coeff_smul, rec_coeff_smul, rec_taylor_coeff h]
  ring

/-- For `s = r`, `Δ_r` lowers the bound on the degree by one. -/
theorem recStep_self_mem {r : K} {q : K[X]} {m : ℕ} (h : q ∈ degreeLT K (m + 1)) :
    recStep r r q ∈ degreeLT K m := by
  have h1 := mem_degreeLT.1 (recStep_mem (r := r) (s := r) h)
  rw [degree_lt_iff_coeff_zero] at h1
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro j hj
  rcases hj.lt_or_eq with hj | rfl
  · exact h1 j hj
  · rw [recStep_coeff r r h, sub_self, zero_mul]

/-- The inverse step: if `T` sends a polynomial `P n` of degree less than `n + 1 + j` to one of
degree less than `n + 1` with the coefficient 1 at `x^n`, then each polynomial of degree less
than `n` is `T q` for some `q` of degree less than `n + j`. -/
theorem rec_surj_aux (T : K[X] →ₗ[K] K[X]) (j : ℕ) (P : ℕ → K[X])
    (hP : ∀ n, P n ∈ degreeLT K (n + 1 + j)) (hTP : ∀ n, T (P n) ∈ degreeLT K (n + 1))
    (hc : ∀ n, (T (P n)).coeff n = 1) :
    ∀ n, ∀ Q ∈ degreeLT K n, ∃ q ∈ degreeLT K (n + j), T q = Q := by
  intro n
  induction n with
  | zero =>
    intro Q hQ
    rw [rec_mem_degreeLT_zero.1 hQ]
    exact ⟨0, Submodule.zero_mem _, map_zero T⟩
  | succ n ih =>
    intro Q hQ
    have hQ' : Q - Q.coeff n • T (P n) ∈ degreeLT K n := by
      have h1 := (degree_lt_iff_coeff_zero _ _).1 (mem_degreeLT.1 hQ)
      have h2 := (degree_lt_iff_coeff_zero _ _).1 (mem_degreeLT.1 (hTP n))
      rw [mem_degreeLT, degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, rec_coeff_smul]
      rcases hm.lt_or_eq with hm | rfl
      · rw [h1 m hm, h2 m hm, mul_zero, sub_zero]
      · rw [hc, mul_one, sub_self]
    obtain ⟨q, hq, hTq⟩ := ih _ hQ'
    refine ⟨q + Q.coeff n • P n, Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hP n)), ?_⟩
    · exact degreeLT_mono (by omega) hq
    · rw [map_add, map_smul, hTq, sub_add_cancel]

/-- For `s ≠ r`, each `Q` of degree less than `m` is `Δ_r` of some `q` of degree less than
`m`. -/
theorem recStep_surj {r s : K} (hrs : s ≠ r) (m : ℕ) {Q : K[X]} (hQ : Q ∈ degreeLT K m) :
    ∃ q ∈ degreeLT K m, recStep r s q = Q := by
  have hsr : s - r ≠ 0 := sub_ne_zero.2 hrs
  have hX : ∀ n, (X ^ n : K[X]) ∈ degreeLT K (n + 1) := fun n => by
    rw [mem_degreeLT, degree_X_pow]
    exact_mod_cast Nat.lt_succ_self n
  have := rec_surj_aux (recStep r s) 0 (fun n => (s - r)⁻¹ • X ^ n)
    (fun n => Submodule.smul_mem _ _ (hX n))
    (fun n => recStep_mem (Submodule.smul_mem _ _ (hX n)))
    (fun n => by
      rw [recStep_coeff r s (Submodule.smul_mem _ _ (hX n)), rec_coeff_smul,
        coeff_X_pow_self, mul_one, mul_inv_cancel₀ hsr]) m Q hQ
  simpa using this

/-- For `s = r ≠ 0`, each `Q` of degree less than `m` is `Δ_r` of some `q` of degree less than
`m + 1`. -/
theorem recStep_self_surj [CharZero K] {r : K} (hr : r ≠ 0) (m : ℕ) {Q : K[X]}
    (hQ : Q ∈ degreeLT K m) : ∃ q ∈ degreeLT K (m + 1), recStep r r q = Q := by
  have hX : ∀ n, (X ^ (n + 1) : K[X]) ∈ degreeLT K (n + 1 + 1) := fun n => by
    rw [mem_degreeLT, degree_X_pow]
    exact_mod_cast Nat.lt_succ_self (n + 1)
  have hn : ∀ n : ℕ, ((n : K) + 1) * r ≠ 0 := fun n =>
    mul_ne_zero (Nat.cast_add_one_ne_zero n) hr
  exact rec_surj_aux (recStep r r) 1 (fun n => (((n : K) + 1) * r)⁻¹ • X ^ (n + 1))
    (fun n => Submodule.smul_mem _ _ (hX n))
    (fun n => recStep_self_mem (Submodule.smul_mem _ _ (hX n)))
    (fun n => by
      rw [map_smul, rec_coeff_smul, recStep_apply, coeff_sub, rec_coeff_smul, rec_coeff_smul,
        taylor_X_pow,
        coeff_X_add_C_pow, coeff_X_pow, ite_eq_right (by omega), one_pow, one_mul,
        Nat.choose_succ_self_right, mul_zero, sub_zero,
        Nat.cast_succ]
      field_simp) m Q hQ

/-- Let `r, s ≠ 0`, and let `Q` be a polynomial of degree `d`.

1. If `s ≠ r`, then `Δ_r` maps each `q(n) s^n` with `deg q = d` to some `Q'(n) s^n` with
   `deg Q' = d`. Each `Q(n) s^n` is `Δ_r` of some `q(n) s^n` with `deg q = d`.
2. If `s = r`, then `Δ_r` maps each `q(n) r^n` with `deg q = d` to some `Q'(n) r^n` with
   `deg Q' < d`. Each `Q(n) r^n` is `Δ_r` of some `q(n) r^n` with `deg q = d + 1`.

In Lean: the numbers lie in a field `K` of characteristic zero; the hypothesis `s ≠ 0` is not
needed, and `r ≠ 0` is used in part 2 only. -/
@[book "lem:rec-step"]
theorem rec_step [CharZero K] {r s : K} (hr : r ≠ 0) (d : ℕ) :
    (s ≠ r →
      (∀ q : K[X], q.degree = d →
        ∃ Q' : K[X], Q'.degree = d ∧ recDelta r (recPG q s) = recPG Q' s) ∧
      (∀ Q : K[X], Q.degree = d →
        ∃ q : K[X], q.degree = d ∧ recDelta r (recPG q s) = recPG Q s)) ∧
    (s = r →
      (∀ q : K[X], q.degree = d →
        ∃ Q' : K[X], Q'.degree < d ∧ recDelta r (recPG q r) = recPG Q' r) ∧
      (∀ Q : K[X], Q.degree = d →
        ∃ q : K[X], q.degree = (d + 1 : ℕ) ∧ recDelta r (recPG q r) = recPG Q r)) := by
  refine ⟨fun hrs => ⟨fun q hq => ?_, fun Q hQ => ?_⟩, fun hrs => ⟨fun q hq => ?_, fun Q hQ => ?_⟩⟩
  · rw [rec_degree_eq_iff] at hq
    refine ⟨recStep r s q, rec_degree_eq_iff.2 ⟨recStep_mem hq.1, ?_⟩, recDelta_recPG r s q⟩
    rw [recStep_coeff r s hq.1]
    exact mul_ne_zero (sub_ne_zero.2 hrs) hq.2
  · rw [rec_degree_eq_iff] at hQ
    obtain ⟨q, hq, rfl⟩ := recStep_surj hrs (d + 1) hQ.1
    refine ⟨q, rec_degree_eq_iff.2 ⟨hq, fun h => hQ.2 ?_⟩, recDelta_recPG r s q⟩
    rw [recStep_coeff r s hq, h, mul_zero]
  · subst hrs
    rw [rec_degree_eq_iff] at hq
    exact ⟨recStep s s q, mem_degreeLT.1 (recStep_self_mem hq.1), recDelta_recPG s s q⟩
  · subst hrs
    rw [rec_degree_eq_iff] at hQ
    obtain ⟨q, hq, rfl⟩ := recStep_self_surj hr (d + 1) hQ.1
    refine ⟨q, rec_degree_eq_iff.2 ⟨hq, fun h => hQ.2 ?_⟩, recDelta_recPG s s q⟩
    have hq' : q ∈ degreeLT K (d + 1) := by
      have h1 := (degree_lt_iff_coeff_zero _ _).1 (mem_degreeLT.1 hq)
      rw [mem_degreeLT, degree_lt_iff_coeff_zero]
      intro m hm
      rcases hm.lt_or_eq with hm | rfl
      · exact h1 m hm
      · exact h
    have := (degree_lt_iff_coeff_zero _ _).1 (mem_degreeLT.1 (recStep_self_mem (r := s) hq'))
    exact this d le_rfl

/-- The sequences `∑_{t ∈ U} q_t(n) t^n` with `deg q_t` less than the number of times `t` occurs
in the multiset `s`. -/
def RecForm [DecidableEq K] (U : Finset K) (s : Multiset K) (a : ℕ → K) : Prop :=
  ∃ q : K → K[X], (∀ t, q t ∈ degreeLT K (s.count t)) ∧ a = fun n => ∑ t ∈ U, recPG (q t) t n

/-- If `Δ_r b = 0`, then `b_n = b_0 r^n`. -/
theorem rec_delta_eq_zero {r : K} {b : ℕ → K} (h : recDelta r b = 0) (n : ℕ) :
    b n = b 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := congrFun h n
    simp only [recDelta, Pi.zero_apply, sub_eq_zero] at this
    rw [this, ih, pow_succ]
    ring

/-- The core of the theorem on repeated roots: the sequences that obey `∏_{t ∈ s} (x - t)` are
the sequences `∑ q_t(n) t^n` with `deg q_t` less than the multiplicity of `t`. -/
theorem rec_core [CharZero K] [DecidableEq K] (U : Finset K) (s : Multiset K)
    (h0 : ∀ t ∈ s, t ≠ 0) (hU : ∀ t ∈ s, t ∈ U) (a : ℕ → K) :
    recL (s.map fun t => X - C t).prod a = 0 ↔ RecForm U s a := by
  induction s using Multiset.induction_on generalizing a with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, recL_eq_aeval, map_one,
      one_apply_eq_self, RecForm, Multiset.count_zero, rec_mem_degreeLT_zero]
    constructor
    · rintro rfl
      exact ⟨0, fun _ => rfl, by funext n; simp [recPG]⟩
    · rintro ⟨q, hq, rfl⟩
      funext n
      simp [recPG, hq]
  | cons r s ih =>
    have hr : r ≠ 0 := h0 r (Multiset.mem_cons_self r s)
    have hrU : r ∈ U := hU r (Multiset.mem_cons_self r s)
    rw [Multiset.map_cons, Multiset.prod_cons,
      (rec_peel rfl a).2.2, ih (fun t ht => h0 t (Multiset.mem_cons_of_mem ht))
        (fun t ht => hU t (Multiset.mem_cons_of_mem ht))]
    constructor
    · rintro ⟨Q, hQ, hΔ⟩
      have hex : ∀ t, ∃ q ∈ degreeLT K ((r ::ₘ s).count t), recStep r t q = Q t := by
        intro t
        rw [Multiset.count_cons]
        by_cases ht : t = r
        · subst ht
          simpa using recStep_self_surj hr _ (hQ t)
        · simpa [ht] using recStep_surj ht _ (hQ t)
      choose q hq hTq using hex
      set u : ℕ → K := fun n => ∑ t ∈ U, recPG (q t) t n
      have hu : recDelta r (a - u) = 0 := by
        have : recDelta r (a - u) = recDelta r a - recDelta r u := by
          funext n; simp only [recDelta, Pi.sub_apply]; ring
        rw [this, hΔ, recDelta_sum]
        funext n
        simp [recDelta_recPG, hTq]
      set c := a 0 - u 0
      refine ⟨fun t => q t + if t = r then C c else 0, fun t => ?_, ?_⟩
      · refine Submodule.add_mem _ (hq t) ?_
        split_ifs with ht
        · subst ht
          rw [Multiset.count_cons_self, mem_degreeLT]
          exact degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos _)
        · exact Submodule.zero_mem _
      · funext n
        have h1 := rec_delta_eq_zero hu n
        simp only [Pi.sub_apply] at h1
        simp only [recPG, eval_add, add_mul, Finset.sum_add_distrib, apply_ite (eval _),
          eval_C, eval_zero, ite_mul, zero_mul, Finset.sum_ite_eq', ite_eq_left hrU]
        change a n = u n + c * r ^ n
        linear_combination h1
    · rintro ⟨q, hq, rfl⟩
      refine ⟨fun t => recStep r t (q t), fun t => ?_, ?_⟩
      · have h := hq t
        rw [Multiset.count_cons] at h
        by_cases ht : t = r
        · subst ht
          simp only [ite_true] at h
          exact recStep_self_mem h
        · simp only [ht, ite_false, add_zero] at h
          exact recStep_mem h
      · rw [recDelta_sum]
        funext n
        simp [recDelta_recPG]

namespace RecLinear

variable (E : RecLinear K)

/-- `L_p a` for the characteristic polynomial `p` is the rule at `n + k`, without the extra
term. -/
theorem recL_charPoly_apply (a : ℕ → K) (n : ℕ) : recL E.charPoly a n =
    a (n + E.order) - ∑ i : Fin E.order, E.coeff i * a (n + (E.order - (i + 1))) := by
  rw [recL_eq_aeval]
  simp [charPoly, recShift_pow_apply, Module.algebraMap_end_apply, LinearMap.sum_apply,
    Finset.sum_apply]

/-- A sequence solves the recurrence exactly when `L_p a` is the extra term, shifted by `k`. -/
theorem isSolution_iff_recL (a : ℕ → K) :
    E.IsSolution a ↔ ∀ n, recL E.charPoly a n = E.extra (n + E.order) := by
  have key : ∀ n, ∑ i : Fin E.order, E.coeff i * a (n + (E.order - (i + 1))) =
      ∑ i : Fin E.order, E.coeff i * a (n + E.order - (i + 1)) := fun n =>
    Finset.sum_congr rfl fun i _ => by
      have := i.isLt
      rw [show n + (E.order - (i + 1)) = n + E.order - (i + 1) by omega]
  constructor
  · intro h n
    rw [recL_charPoly_apply, key, h (n + E.order) (by omega)]
    ring
  · intro h n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + E.order := ⟨n - E.order, by omega⟩
    have := h m
    rw [recL_charPoly_apply, key] at this
    rw [← this]
    ring

theorem isSolution_iff_recL_zero (hE : E.IsHomogeneous) (a : ℕ → K) :
    E.IsSolution a ↔ recL E.charPoly a = 0 := by
  rw [isSolution_iff_recL, funext_iff]
  exact forall_congr' fun n => by rw [hE _ (by omega), Pi.zero_apply]

/-- Take a homogeneous linear recurrence whose characteristic polynomial has the distinct roots
`r_1, ..., r_s` with multiplicities `m_1, ..., m_s`. A sequence `(a_n)` is a solution if and only
if there are polynomials `q_1, ..., q_s`, with `q_j` of degree less than `m_j`, such that
`a_n = q_1(n) r_1^n + q_2(n) r_2^n + ... + q_s(n) r_s^n` for each `n ≥ 0`.

In Lean: the numbers lie in a field `K` of characteristic zero, and the characteristic polynomial
splits: it has `k` roots counted with multiplicity (over `ℂ` this always holds, by
`IsAlgClosed.card_roots_eq_natDegree`). The roots are `E.charPoly.roots.toFinset`, the
multiplicity of `r` is `E.charPoly.rootMultiplicity r`, and the polynomial in front of `r^n` is
`q r`. -/
@[book "thm:repeated-roots-solution"]
theorem rec_repeated_roots [CharZero K] [DecidableEq K] (hE : E.IsHomogeneous)
    (hsplit : Multiset.card E.charPoly.roots = E.order) (a : ℕ → K) :
    E.IsSolution a ↔ ∃ q : K → K[X], (∀ r ∈ E.charPoly.roots.toFinset,
      (q r).degree < E.charPoly.rootMultiplicity r) ∧
      ∀ n, a n = ∑ r ∈ E.charPoly.roots.toFinset, (q r).eval (n : K) * r ^ n := by
  have hprod : (E.charPoly.roots.map fun t => X - C t).prod = E.charPoly :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq E.charPoly_monic
      (by rw [hsplit, natDegree_charPoly])
  have h0 : ∀ t ∈ E.charPoly.roots, t ≠ 0 := by
    rintro t ht rfl
    exact E.eval_charPoly_zero (isRoot_of_mem_roots ht)
  rw [isSolution_iff_recL_zero E hE, ← hprod,
    rec_core _ _ h0 (fun t ht => Multiset.mem_toFinset.2 ht), hprod]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q, fun r _ => ?_, fun n => rfl⟩
    rw [← count_roots]
    exact mem_degreeLT.1 (hq r)
  · rintro ⟨q, hq, ha⟩
    refine ⟨fun t => if t ∈ E.charPoly.roots.toFinset then q t else 0, fun t => ?_, ?_⟩
    · dsimp only
      split_ifs with ht
      · rw [mem_degreeLT, count_roots]
        exact hq t ht
      · exact Submodule.zero_mem _
    · funext n
      rw [ha n]
      exact Finset.sum_congr rfl fun t ht => by simp only [recPG, ite_eq_left ht]

/-! ### Recurrences with an extra term -/

/-- Let `(u_n)` be one solution of a linear recurrence. Then a sequence `(a_n)` is a solution if
and only if `(a_n - u_n)` is a solution of its homogeneous part. -/
@[book "thm:inhomogeneous-solution"]
theorem rec_inhomogeneous {u : ℕ → K} (hu : E.IsSolution u) (a : ℕ → K) :
    E.IsSolution a ↔ E.homogeneous.IsSolution fun n => a n - u n := by
  constructor
  · intro ha n hn
    change a n - u n = (∑ i : Fin E.order, E.coeff i * (a (n - (i + 1)) - u (n - (i + 1)))) + 0
    rw [ha n hn, hu n hn]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  · intro h n hn
    have h1 := h n hn
    have h2 := hu n hn
    change a n - u n = (∑ i : Fin E.order, E.coeff i * (a (n - (i + 1)) - u (n - (i + 1)))) + 0
      at h1
    simp only [mul_sub, Finset.sum_sub_distrib, add_zero] at h1
    linear_combination h1 + h2

end RecLinear

/-- The polynomial map behind the shift on `q(n) s^n`: `q ↦ s q(x + 1)`. -/
theorem recShift_recPG (s : K) (q : K[X]) :
    recShift (recPG q s) = recPG ((s • taylor (1 : K)) q) s := by
  funext n
  simp only [recShift_apply, recPG, LinearMap.smul_apply, eval_smul, taylor_eval, smul_eq_mul,
    Nat.cast_succ, pow_succ]
  ring

/-- `L_p` on `q(n) s^n` is `Φ_p(q)(n) s^n`, where `Φ_p` is `p` evaluated at `q ↦ s q(x + 1)`. -/
theorem recL_recPG (s : K) (p q : K[X]) :
    recL p (recPG q s) = recPG (aeval (s • taylor (1 : K)) p q) s := by
  rw [recL_eq_aeval]
  induction p using Polynomial.induction_on generalizing q with
  | C c =>
    funext n
    simp [recPG, Module.algebraMap_end_apply]
    ring
  | add p₁ p₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
    funext n
    simp [recPG, add_mul]
  | monomial k c ih =>
    have : (C c * X ^ (k + 1) : K[X]) = (C c * X ^ k) * X := by ring
    rw [this, map_mul (aeval recShift), map_mul (aeval (s • taylor (1 : K))), mul_apply_eq_comp,
      mul_apply_eq_comp, aeval_X, aeval_X, recShift_recPG, ih]

theorem recStep_eq_aeval (r s : K) : recStep r s = aeval (s • taylor (1 : K)) (X - C r) := by
  refine LinearMap.ext fun q => ?_
  simp only [recStep_apply, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
    Module.algebraMap_end_apply, LinearMap.smul_apply]

/-- `Φ_p` keeps the bound `deg < n + 1` and multiplies the coefficient of `x^n` by `p(s)`. -/
theorem rec_aeval_coeff (s : K) (p : K[X]) {n : ℕ} :
    ∀ q ∈ degreeLT K (n + 1), aeval (s • taylor (1 : K)) p q ∈ degreeLT K (n + 1) ∧
      (aeval (s • taylor (1 : K)) p q).coeff n = p.eval s * q.coeff n := by
  induction p using Polynomial.induction_on with
  | C c =>
    intro q hq
    simp only [aeval_C, Module.algebraMap_end_apply, eval_C, rec_coeff_smul]
    exact ⟨Submodule.smul_mem _ _ hq, trivial⟩
  | add p₁ p₂ h₁ h₂ =>
    intro q hq
    simp only [map_add, LinearMap.add_apply, coeff_add, eval_add, add_mul]
    exact ⟨Submodule.add_mem _ (h₁ q hq).1 (h₂ q hq).1, by rw [(h₁ q hq).2, (h₂ q hq).2]⟩
  | monomial k c ih =>
    intro q hq
    have : (C c * X ^ (k + 1) : K[X]) = (C c * X ^ k) * X := by ring
    rw [this, map_mul (aeval (s • taylor (1 : K))), mul_apply_eq_comp, aeval_X]
    have hT : (s • taylor (1 : K)) q ∈ degreeLT K (n + 1) :=
      Submodule.smul_mem _ _ (rec_taylor_mem hq)
    refine ⟨(ih _ hT).1, ?_⟩
    rw [(ih _ hT).2, LinearMap.smul_apply, rec_coeff_smul, rec_taylor_coeff hq]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    ring

namespace RecLinear

variable (E : RecLinear K)

/-- Let the extra term be `f(n) = Q(n) s^n`, where `Q` is a polynomial of degree `d` and `s ≠ 0`.
Let `m` be the multiplicity of `s` as a root of the characteristic polynomial `p`, with `m = 0`
when `p(s) ≠ 0`. Then the recurrence has a particular solution of the form `u_n = n^m q(n) s^n`,
with a polynomial `q` of degree at most `d`.

In Lean: the numbers lie in a field `K` of characteristic zero; `Q` may have any degree at most
`d`; `m` is `E.charPoly.rootMultiplicity s`, which is 0 when `s` is not a root. The proof does not
need the characteristic polynomial to split. -/
@[book "prop:rec-particular"]
theorem rec_particular [CharZero K] {Q : K[X]} {d : ℕ} (hQ : Q.degree ≤ d) {s : K} (hs : s ≠ 0)
    (hf : ∀ n, E.order ≤ n → E.extra n = Q.eval (n : K) * s ^ n) :
    ∃ q : K[X], q.degree ≤ d ∧ E.IsSolution fun n =>
      (n : K) ^ E.charPoly.rootMultiplicity s * q.eval (n : K) * s ^ n := by
  set p := E.charPoly
  set m := p.rootMultiplicity s
  set p₁ := p /ₘ (X - C s) ^ m
  have hp : p = p₁ * (X - C s) ^ m := by
    rw [mul_comm]; exact (pow_mul_divByMonic_rootMultiplicity_eq p s).symm
  have hp₁ : p₁.eval s ≠ 0 :=
    eval_divByMonic_pow_rootMultiplicity_ne_zero s E.charPoly_monic.ne_zero
  -- the target: `L_p u = R(n) s^n`
  set R : K[X] := s ^ E.order • taylor (E.order : K) Q
  have hR : R ∈ degreeLT K (d + 1) := by
    refine Submodule.smul_mem _ _ (rec_mem_of_degree_le ?_)
    rwa [degree_taylor]
  -- step A: invert `Φ_{p₁}`
  have hX : ∀ n, (X ^ n : K[X]) ∈ degreeLT K (n + 1) := fun n => by
    rw [mem_degreeLT, degree_X_pow]
    exact_mod_cast Nat.lt_succ_self n
  obtain ⟨w, hw, hTw⟩ := rec_surj_aux (aeval (s • taylor (1 : K)) p₁) 0
    (fun n => (p₁.eval s)⁻¹ • X ^ n)
    (fun n => Submodule.smul_mem _ _ (hX n))
    (fun n => (rec_aeval_coeff s p₁ _ (Submodule.smul_mem _ _ (hX n))).1)
    (fun n => by
      rw [(rec_aeval_coeff s p₁ _ (Submodule.smul_mem _ _ (hX n))).2, rec_coeff_smul,
        coeff_X_pow_self, mul_one, mul_inv_cancel₀ hp₁]) (d + 1) R hR
  -- step B: invert `Δ_s^m` on `x^m q`
  have hB1 : ∀ j, ∀ v ∈ degreeLT K (d + 1), ∃ q' ∈ degreeLT K (d + 1 + j),
      (recStep s s ^ j) q' = v := by
    intro j
    induction j with
    | zero => exact fun v hv => ⟨v, hv, rfl⟩
    | succ j ih =>
      intro v hv
      obtain ⟨q₁, hq₁, rfl⟩ := ih v hv
      obtain ⟨q', hq', rfl⟩ := recStep_self_surj hs _ hq₁
      exact ⟨q', hq', by rw [pow_succ, mul_apply_eq_comp]⟩
  have hB2 : ∀ j, ∀ q ∈ degreeLT K j, (recStep s s ^ j) q = 0 := by
    intro j
    induction j with
    | zero => exact fun q hq => by rw [rec_mem_degreeLT_zero.1 hq]; rfl
    | succ j ih =>
      intro q hq
      rw [pow_succ, mul_apply_eq_comp, ih _ (recStep_self_mem hq)]
  obtain ⟨q', hq', hTq'⟩ := hB1 m w (by simpa using hw)
  set h := q' /ₘ X ^ m
  have hdecomp : q' %ₘ X ^ m + X ^ m * h = q' := modByMonic_add_div q' (X ^ m)
  have hlow : q' %ₘ X ^ m ∈ degreeLT K m := by
    rw [mem_degreeLT, ← degree_X_pow (R := K) m]
    exact degree_modByMonic_lt _ (monic_X_pow m)
  have hh : h ∈ degreeLT K (d + 1) := by
    rcases eq_or_ne h 0 with h0 | h0
    · rw [h0]; exact Submodule.zero_mem _
    have hq'0 : q' ≠ 0 := by
      rintro rfl
      exact h0 (zero_divByMonic _)
    rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt h0, natDegree_divByMonic _ (monic_X_pow m),
      natDegree_X_pow]
    have := (natDegree_lt_iff_degree_lt hq'0).2 (mem_degreeLT.1 hq')
    omega
  have hmain : aeval (s • taylor (1 : K)) p (X ^ m * h) = R := by
    have hstep : (recStep s s ^ m) (X ^ m * h) = w := by
      rw [← hTq']
      conv_rhs => rw [← hdecomp]
      rw [map_add, hB2 m _ hlow, zero_add]
    rw [hp, map_mul (aeval (s • taylor (1 : K))), mul_apply_eq_comp,
      map_pow (aeval (s • taylor (1 : K))), ← recStep_eq_aeval, hstep, hTw]
  refine ⟨h, rec_degree_le_of_mem hh, ?_⟩
  have hu : (fun n : ℕ => (n : K) ^ m * h.eval (n : K) * s ^ n) = recPG (X ^ m * h) s := by
    funext n
    simp [recPG]
  rw [hu, isSolution_iff_recL]
  intro n
  rw [recL_recPG, hmain, hf _ (by omega)]
  simp only [recPG, R, eval_smul, taylor_eval, smul_eq_mul, Nat.cast_add, pow_add]
  ring

end RecLinear

/-! ### Binet's formula and the golden ratio -/

open Real
open scoped goldenRatio

/-- The golden ratio is the number `φ = (1 + √5)/2 ≈ 1.618`.

In Lean: this is Mathlib's `Real.goldenRatio`, with the notation `φ`. -/
@[book "def:golden-ratio"]
noncomputable def recGoldenRatio : ℝ :=
  (1 + √5) / 2

/-- We write `ψ = (1 - √5)/2 ≈ -0.618` for the other root of `x^2 - x - 1`.

In Lean: this is Mathlib's `Real.goldenConj`, with the notation `ψ`. -/
@[book "def:golden-ratio"]
noncomputable def recGoldenConj : ℝ :=
  (1 - √5) / 2

theorem recGoldenRatio_eq : recGoldenRatio = φ :=
  rfl

theorem recGoldenConj_eq : recGoldenConj = ψ :=
  rfl

/-- The facts of the book on the two roots of `x^2 - x - 1`: `φ^2 = φ + 1`, `ψ^2 = ψ + 1`,
`φ + ψ = 1`, `φ ψ = -1`, `φ - ψ = √5`, and `|ψ| < 1`. -/
theorem rec_phi_facts : φ ^ 2 = φ + 1 ∧ ψ ^ 2 = ψ + 1 ∧ φ + ψ = 1 ∧ φ * ψ = -1 ∧ φ - ψ = √5 ∧
    |ψ| < 1 :=
  ⟨goldenRatio_sq, goldenConj_sq, goldenRatio_add_goldenConj, goldenRatio_mul_goldenConj,
    goldenRatio_sub_goldenConj, abs_lt.2 ⟨neg_one_lt_goldenConj, goldenConj_neg.trans one_pos⟩⟩

/-- For each `n ≥ 0`, `F_n = (φ^n - ψ^n)/√5`.

In Lean: `F_n` is Mathlib's `Nat.fib n`, and the formula is Mathlib's `Real.coe_fib_eq`. -/
@[book "thm:binet"]
theorem rec_binet (n : ℕ) : (Nat.fib n : ℝ) = (φ ^ n - ψ ^ n) / √5 :=
  coe_fib_eq n

theorem rec_two_lt_sqrt_five : (2 : ℝ) < √5 :=
  (lt_sqrt (by norm_num)).2 (by norm_num)

/-- For each `n ≥ 0`, `F_n` is the integer nearest to `φ^n / √5`.

In Lean: the distance is less than `1/2`, and so `round (φ^n / √5) = F_n`. -/
@[book "prop:rec-fib-nearest"]
theorem rec_fib_nearest (n : ℕ) :
    |(Nat.fib n : ℝ) - φ ^ n / √5| < 1 / 2 ∧ round (φ ^ n / √5) = (Nat.fib n : ℤ) := by
  have h5 := rec_two_lt_sqrt_five
  have hpos : (0 : ℝ) < √5 := by linarith
  have hψ : |ψ| < 1 := rec_phi_facts.2.2.2.2.2
  have hdist : |(Nat.fib n : ℝ) - φ ^ n / √5| < 1 / 2 := by
    rw [rec_binet, show (φ ^ n - ψ ^ n) / √5 - φ ^ n / √5 = -(ψ ^ n / √5) by ring, abs_neg,
      abs_div, abs_of_pos hpos, abs_pow]
    have h1 : |ψ| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) hψ.le
    calc |ψ| ^ n / √5 ≤ 1 / √5 := by gcongr
      _ < 1 / 2 := by gcongr
  refine ⟨hdist, ?_⟩
  rw [round_eq, Int.floor_eq_iff]
  rw [abs_lt] at hdist
  push_cast
  constructor <;> linarith [hdist.1, hdist.2]

/-- For each `n ≥ 0`, `F_{n+1} - φ F_n = ψ^n`. So for `n ≥ 1`, `F_{n+1}/F_n - φ = ψ^n / F_n`,
which is negative for odd `n`, positive for even `n`, and less than `0.62^n` in absolute value. -/
@[book "prop:rec-fib-ratio"]
theorem rec_fib_ratio :
    (∀ n : ℕ, (Nat.fib (n + 1) : ℝ) - φ * Nat.fib n = ψ ^ n) ∧
    ∀ n : ℕ, 1 ≤ n →
      (Nat.fib (n + 1) : ℝ) / Nat.fib n - φ = ψ ^ n / Nat.fib n ∧
      (Odd n → (Nat.fib (n + 1) : ℝ) / Nat.fib n - φ < 0) ∧
      (Even n → 0 < (Nat.fib (n + 1) : ℝ) / Nat.fib n - φ) ∧
      |(Nat.fib (n + 1) : ℝ) / Nat.fib n - φ| < 0.62 ^ n := by
  refine ⟨fib_succ_sub_goldenRatio_mul_fib, fun n hn => ?_⟩
  have hF1 : (1 : ℝ) ≤ Nat.fib n := by exact_mod_cast Nat.fib_pos.2 hn
  have hF : (0 : ℝ) < Nat.fib n := by linarith
  have heq : (Nat.fib (n + 1) : ℝ) / Nat.fib n - φ = ψ ^ n / Nat.fib n := by
    rw [← fib_succ_sub_goldenRatio_mul_fib]
    field_simp
  rw [heq]
  refine ⟨rfl, fun ho => div_neg_of_neg_of_pos (ho.pow_neg goldenConj_neg) hF,
    fun he => div_pos (he.pow_pos goldenConj_ne_zero) hF, ?_⟩
  have hψ : |ψ| < 0.62 := by
    rw [abs_of_neg goldenConj_neg, goldenConj]
    have : √5 < 2.24 := (sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  rw [abs_div, abs_of_pos hF, abs_pow]
  calc |ψ| ^ n / Nat.fib n ≤ |ψ| ^ n := div_le_self (by positivity) hF1
    _ < 0.62 ^ n := pow_lt_pow_left₀ hψ (abs_nonneg _) (by omega)

/-! ### Fast doubling -/

/-- For each `m ≥ 1` and `n ≥ 0`, `F_{m+n} = F_m F_{n+1} + F_{m-1} F_n`. In particular, for each
`k ≥ 0`, `F_{2k} = F_k (2F_{k+1} - F_k)` and `F_{2k+1} = F_k^2 + F_{k+1}^2`.

In Lean: the numbers are natural numbers; `2F_{k+1} - F_k` does not drop below 0, so the
subtraction of `ℕ` is the true one. -/
@[book "prop:rec-doubling"]
theorem rec_doubling :
    (∀ m n : ℕ, 1 ≤ m → Nat.fib (m + n) = Nat.fib m * Nat.fib (n + 1) +
      Nat.fib (m - 1) * Nat.fib n) ∧
    ∀ k : ℕ, Nat.fib (2 * k) = Nat.fib k * (2 * Nat.fib (k + 1) - Nat.fib k) ∧
      Nat.fib (2 * k + 1) = Nat.fib k ^ 2 + Nat.fib (k + 1) ^ 2 := by
  refine ⟨fun m n hm => ?_, fun k => ⟨Nat.fib_two_mul k, ?_⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [show m + 1 + n = m + n + 1 by ring, Nat.fib_add, Nat.add_sub_cancel]
    ring
  · rw [Nat.fib_two_mul_add_one]
    ring

/-- The pair `(F_n, F_{n+1})` by fast doubling. The recursion on `n / 2` reads the bits of `n`
from the left, as the loop of the book does. -/
def recFastDoublingPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let p := recFastDoublingPair ((n + 1) / 2)
    let c := p.1 * (2 * p.2 - p.1)
    let d := p.1 ^ 2 + p.2 ^ 2
    if (n + 1) % 2 = 1 then (d, c + d) else (c, d)

/-- Fast doubling: given `n ∈ ℕ` with the bits `β_{ℓ-1} ... β_1 β_0` in base 2, set
`(a, b) = (0, 1)`; for `i` from `ℓ - 1` down to 0, set `(c, d) = (a(2b - a), a^2 + b^2)`, and if
`β_i = 1` then set `(a, b) = (d, c + d)`, else set `(a, b) = (c, d)`; return `a`.

In Lean: the loop is written as a recursion on `n / 2` (`recFastDoublingPair`), which runs the
rounds in the same order. -/
@[book "alg:fast-doubling"]
def recFastDoubling (n : ℕ) : ℕ :=
  (recFastDoublingPair n).1

theorem recFastDoublingPair_eq : ∀ n, recFastDoublingPair n = (Nat.fib n, Nat.fib (n + 1))
  | 0 => by simp [recFastDoublingPair]
  | n + 1 => by
    have ih := recFastDoublingPair_eq ((n + 1) / 2)
    rw [recFastDoublingPair, ih]
    dsimp only
    set k := (n + 1) / 2
    have h2 := Nat.fib_two_mul k
    have h3 := Nat.fib_two_mul_add_one k
    split_ifs with h
    · rw [show n + 1 = 2 * k + 1 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by ring,
        Nat.fib_add_two, h2, h3]
      rw [Prod.mk.injEq]
      exact ⟨by ring, by ring⟩
    · rw [show n + 1 = 2 * k by omega, h2, h3]
      rw [Prod.mk.injEq]
      exact ⟨by ring, by ring⟩

/-- Fast doubling computes the Fibonacci numbers. -/
theorem recFastDoubling_eq (n : ℕ) : recFastDoubling n = Nat.fib n := by
  rw [recFastDoubling, recFastDoublingPair_eq]

theorem recFastDoubling_hundred : recFastDoubling 100 = 354224848179261915075 := by
  rw [recFastDoubling_eq]
  norm_num

end Math3.D1
