/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# D11 Chapter 2: invariants

This module states and proves the results of Chapter 2 of the volume D11.

* A process as a relation on its states, the states reachable from a state, invariants, and the
  invariant test.
* The lamps switched in threes and their two invariants modulo 2.
* The MIU puzzle and the count of the letters `I` modulo 3.
* The board where a move writes `a + b + ab`, and the product of the numbers `1 + x`.
* The inversions of a permutation, their parity under a swap, and the parity of the number of
  swaps in a product.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D11

open Finset

/-! ### States, moves and invariants -/

/-- **State graph.** A process is a set `S` of states together with a set of moves: each move
takes a state `s` to a state `t`. The state graph of the process is the directed graph with vertex
set `S` and an edge from `s` to `t` for each move from `s` to `t`. A state `t` is reachable from
`s` if a finite sequence of moves, possibly empty, takes `s` to `t`.

In Lean: the moves are a relation `move : S → S → Prop`, which is the state graph, and `t` is
reachable from `s` when the reflexive and transitive closure of `move` holds. -/
@[book "def:ivt-state-graph"]
def IvtReachable {S : Type*} (move : S → S → Prop) (s t : S) : Prop :=
  Relation.ReflTransGen move s t

/-- **Invariant of a process.** A function `f` on the set of states of a process is an invariant
if `f(t) = f(s)` for every move from a state `s` to a state `t`. -/
@[book "def:ivt-invariant"]
def IvtInvariant {S α : Type*} (move : S → S → Prop) (f : S → α) : Prop :=
  ∀ s t, move s t → f t = f s

/-- **The invariant test.** Let `f` be an invariant of a process. If `t` is reachable from `s`,
then `f(t) = f(s)`. So if `f(t) ≠ f(s)`, then `t` cannot be reached from `s`. -/
@[book "prop:ivt-unreachable"]
theorem ivt_unreachable {S α : Type*} {move : S → S → Prop} {f : S → α}
    (hf : IvtInvariant move f) {s t : S} :
    (IvtReachable move s t → f t = f s) ∧ (f t ≠ f s → ¬IvtReachable move s t) := by
  have key : IvtReachable move s t → f t = f s := by
    intro h
    induction h with
    | refl => rfl
    | tail _ hm ih => rw [hf _ _ hm, ih]
  exact ⟨key, fun hne h => hne (key h)⟩

/-! ### Lamps switched in threes -/

/-- A move on a row of `n` lamps, numbered `1` to `n`: it switches the three neighbouring lamps
`j + 1`, `j + 2` and `j + 3`. In Lean: a state is a function `Fin n → ZMod 2`, with `1` for a
lamp that is on, and the lamp `i : Fin n` has the number `i + 1`. -/
def IvtLampMove (n : ℕ) (x y : Fin n → ZMod 2) : Prop :=
  ∃ (j : ℕ) (h : j + 2 < n), y = x + Pi.single ⟨j, by omega⟩ 1 + Pi.single ⟨j + 1, by omega⟩ 1 +
    Pi.single ⟨j + 2, h⟩ 1

/-- `c_r` modulo 2: the number of lamps that are on and have a number `≡ r (mod 3)`. -/
def ivtLampCount {n : ℕ} (r : ℕ) (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i ∈ univ.filter (fun i : Fin n => (i.val + 1) % 3 = r), x i

theorem ivtLampCount_add {n : ℕ} (r : ℕ) (x y : Fin n → ZMod 2) :
    ivtLampCount r (x + y) = ivtLampCount r x + ivtLampCount r y := by
  simp [ivtLampCount, sum_add_distrib]

theorem ivtLampCount_single {n : ℕ} (r : ℕ) (a : Fin n) :
    ivtLampCount r (Pi.single a (1 : ZMod 2)) = if (a.val + 1) % 3 = r then 1 else 0 := by
  rw [ivtLampCount, sum_pi_single']
  simp

theorem ivt_three (j r : ℕ) (hr : r < 3) :
    ((if (j + 1) % 3 = r then 1 else 0) + (if (j + 1 + 1) % 3 = r then 1 else 0) +
      (if (j + 2 + 1) % 3 = r then 1 else 0) : ZMod 2) = 1 := by
  obtain ⟨k, hk, h1, h2, h3⟩ : ∃ k < 3, (j + 1) % 3 = (k + 1) % 3 ∧
      (j + 1 + 1) % 3 = (k + 2) % 3 ∧ (j + 2 + 1) % 3 = k % 3 :=
    ⟨j % 3, Nat.mod_lt _ (by norm_num), by omega, by omega, by omega⟩
  rw [h1, h2, h3]
  interval_cases k <;> interval_cases r <;> decide

theorem ivt_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- **Lamps switched in threes.** In a row of `n ≥ 3` lamps, numbered 1 to `n`, let a move switch
three neighbouring lamps. Then `c₀ + c₁` and `c₁ + c₂` modulo 2 are invariants. In particular, if
all lamps are off at the start, no sequence of moves ends with exactly one lamp on. -/
@[book "prop:ivt-lamps"]
theorem ivt_lamps (n : ℕ) :
    IvtInvariant (IvtLampMove n)
        (fun x => (ivtLampCount 0 x + ivtLampCount 1 x, ivtLampCount 1 x + ivtLampCount 2 x)) ∧
      ∀ k : Fin n, ¬IvtReachable (IvtLampMove n) 0 (Pi.single k 1) := by
  have hinv : IvtInvariant (IvtLampMove n)
      (fun x => (ivtLampCount 0 x + ivtLampCount 1 x, ivtLampCount 1 x + ivtLampCount 2 x)) := by
    rintro x y ⟨j, hj, rfl⟩
    have hc : ∀ r < 3, ivtLampCount r (x + Pi.single ⟨j, by omega⟩ 1 +
        Pi.single ⟨j + 1, by omega⟩ 1 + Pi.single ⟨j + 2, hj⟩ 1) = ivtLampCount r x + 1 := by
      intro r hr
      rw [ivtLampCount_add, ivtLampCount_add, ivtLampCount_add, ivtLampCount_single,
        ivtLampCount_single, ivtLampCount_single, add_assoc, add_assoc, ← add_assoc (ite _ _ _)]
      exact congrArg _ (ivt_three j r hr)
    simp only [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num)]
    rw [add_add_add_comm, ivt_one_add_one, add_zero, add_add_add_comm, ivt_one_add_one, add_zero]
  refine ⟨hinv, fun k h => ?_⟩
  have := (ivt_unreachable hinv).1 h
  simp only [ivtLampCount_single, Prod.mk.injEq] at this
  have h0 : ivtLampCount 0 (0 : Fin n → ZMod 2) = 0 := by simp [ivtLampCount]
  have h1 : ivtLampCount 1 (0 : Fin n → ZMod 2) = 0 := by simp [ivtLampCount]
  have h2 : ivtLampCount 2 (0 : Fin n → ZMod 2) = 0 := by simp [ivtLampCount]
  rw [h0, h1, h2] at this
  obtain ⟨m, hm, e⟩ : ∃ m < 3, (k.val + 1) % 3 = m := ⟨_, Nat.mod_lt _ (by norm_num), rfl⟩
  rw [e] at this
  interval_cases m <;> revert this <;> decide

/-! ### The MIU puzzle -/

/-- The three letters of the MIU puzzle. -/
inductive MiuLetter
  | M
  | I
  | U
  deriving DecidableEq

/-- The four rules of the MIU puzzle: add `U` after a final `I`, double what follows the first
`M`, replace `III` by `U`, and remove `UU`. -/
inductive MiuRule : List MiuLetter → List MiuLetter → Prop
  | addU (x : List MiuLetter) : MiuRule (x ++ [.I]) (x ++ [.I, .U])
  | double (x : List MiuLetter) : MiuRule (.M :: x) (.M :: (x ++ x))
  | threeI (x y : List MiuLetter) : MiuRule (x ++ [.I, .I, .I] ++ y) (x ++ [.U] ++ y)
  | twoU (x y : List MiuLetter) : MiuRule (x ++ [.U, .U] ++ y) (x ++ y)

/-- **MU cannot be reached.** For every string made from MI by the four rules, the number of
letters I is not divisible by 3. In particular, MU cannot be made. -/
@[book "prop:ivt-miu"]
theorem ivt_miu {s : List MiuLetter} (h : IvtReachable MiuRule [.M, .I] s) :
    s.count .I % 3 ≠ 0 ∧ s ≠ [.M, .U] := by
  have key : s.count .I % 3 ≠ 0 := by
    induction h with
    | refl => decide
    | tail _ hm ih =>
      cases hm with
      | addU x => simp_all [List.count_append]
      | double x => simp_all [List.count_append]; omega
      | threeI x y => simp_all [List.count_append]; omega
      | twoU x y => simp_all [List.count_append]
  exact ⟨key, by rintro rfl; exact key (by decide)⟩

/-! ### The product of the shifted numbers -/

/-- The move on a board of rational numbers that erases `a` and `b` and writes `a + b + ab`. The
board is a multiset. -/
def IvtBoardMove (s t : Multiset ℚ) : Prop :=
  ∃ a b r, s = a ::ₘ b ::ₘ r ∧ t = (a + b + a * b) ::ₘ r

theorem ivt_prod_range (n : ℕ) :
    (((Multiset.range n).map (fun k : ℕ => (1 : ℚ) / (k + 1))).map (1 + ·)).prod = (n : ℚ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.range_succ, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, ih]
    have : (n : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp

/-- **The product of the shifted numbers.** Let a move on a board of numbers erase `a` and `b` and
write `a + b + ab`. Then the product of `1 + x` over the numbers `x` on the board is an invariant.
On the board `1, 1/2, …, 1/n` the last number is `n`, whatever the order of the moves. -/
@[book "prop:ivt-product-board"]
theorem ivt_product_board :
    IvtInvariant IvtBoardMove (fun s => (s.map (1 + ·)).prod) ∧
      ∀ (n : ℕ) (x : ℚ), IvtReachable IvtBoardMove
        ((Multiset.range n).map (fun k : ℕ => 1 / (k + 1))) {x} → x = n := by
  have hinv : IvtInvariant IvtBoardMove (fun s => (s.map (1 + ·)).prod) := by
    rintro s t ⟨a, b, r, rfl, rfl⟩
    simp only [Multiset.map_cons, Multiset.prod_cons]
    ring
  refine ⟨hinv, fun n x h => ?_⟩
  have := (ivt_unreachable hinv).1 h
  simp only [Multiset.map_singleton, Multiset.prod_singleton, ivt_prod_range] at this
  linarith

/-! ### Inversions of a permutation -/

open Equiv Equiv.Perm

/-- The number of inversions of a permutation `p` of `Fin n`: the pairs `i < j` with
`p j < p i`. -/
def ivtInv {n : ℕ} (p : Perm (Fin n)) : ℕ :=
  #{x : Fin n × Fin n | x.1 < x.2 ∧ p x.2 < p x.1}

theorem ivt_sign_eq_signAux {n : ℕ} (p : Perm (Fin n)) : sign p = signAux p := by
  refine swap_induction_on p (by simp) ?_
  intro f x y hxy ih
  rw [sign_mul, signAux_mul, ih, sign_swap hxy, signAux_swap hxy]

/-- The sign of a permutation is `(-1)` to the number of its inversions. -/
theorem ivt_sign_eq {n : ℕ} (p : Perm (Fin n)) : sign p = (-1) ^ ivtInv p := by
  rw [ivt_sign_eq_signAux, signAux, prod_ite, prod_const_one, mul_one, prod_const]
  congr 1
  refine card_nbij' (fun x => (x.2, x.1)) (fun y => ⟨y.2, y.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_finPairsLT, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hx.1, lt_of_le_of_ne hx.2 fun h => absurd (p.injective h) hx.1.ne'⟩
  · intro y hy
    simp only [mem_finPairsLT, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    exact ⟨hy.1, hy.2.le⟩
  · intro x _; rfl
  · intro y _; rfl

theorem ivt_units_val (a : ℕ) : (((-1 : ℤˣ) ^ a : ℤˣ) : ℤ) = (-1) ^ (a % 2) := by
  rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, neg_one_pow_eq_pow_mod_two]

theorem ivt_pow_mod_two (a b : ℕ) (h : ((-1 : ℤˣ) ^ a) = -(-1) ^ b) : a % 2 ≠ b % 2 := by
  have h' := congrArg (fun u : ℤˣ => (u : ℤ)) h
  simp only [Units.val_neg, ivt_units_val] at h'
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> rw [ha, hb] at h' <;> omega

/-- **A swap changes the parity of the inversions.** If `q` is made from the permutation `p` by
swapping two entries, then `inv(q) - inv(p)` is odd. -/
@[book "thm:ivt-swap-parity"]
theorem ivt_swap_parity {n : ℕ} (p : Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    Odd ((ivtInv (p * swap i j) : ℤ) - ivtInv p) := by
  have h : ((-1 : ℤˣ) ^ ivtInv (p * swap i j)) = -(-1) ^ ivtInv p := by
    rw [← ivt_sign_eq, ← ivt_sign_eq, sign_mul, sign_swap hij, mul_neg_one]
  have := ivt_pow_mod_two _ _ h
  rw [Int.odd_iff]
  omega

/-- **The number of swaps has a fixed parity.** If a permutation `p` is written as a product of
`k` swaps in one way and of `l` swaps in another, then `k ≡ l ≡ inv(p) (mod 2)`. In Lean: a list
of swaps with product `p` has a length with the parity of `inv(p)`. -/
@[book "cor:ivt-swap-count"]
theorem ivt_swap_count {n : ℕ} {p : Perm (Fin n)} {l : List (Perm (Fin n))}
    (hl : ∀ g ∈ l, g.IsSwap) (hp : l.prod = p) : l.length % 2 = ivtInv p % 2 := by
  have h := sign_prod_list_swap hl
  rw [hp, ivt_sign_eq] at h
  have h' := congrArg (fun u : ℤˣ => (u : ℤ)) h
  simp only [ivt_units_val] at h'
  rcases Nat.mod_two_eq_zero_or_one (ivtInv p) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one l.length with hb | hb <;> rw [ha, hb] at h' <;> omega

end Math3.D11
