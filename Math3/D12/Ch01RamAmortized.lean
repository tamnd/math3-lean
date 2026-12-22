/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Math3.Core

/-!
# D12 Chapter 1: the RAM model, invariants and amortized analysis

This module states and proves the results of Chapter 1 of the volume D12.

* The word RAM as a small instruction set with a step function, and the cost of a run as its
  number of steps.
* Loop variants, and the variant of Euclid's algorithm with the bounds `b` and
  `2 ⌊log₂ b⌋ + 2` on the number of passes.
* Worst-case and average-case cost.
* Sums of monotone functions bounded by integrals, and the bounds on `log₂ n!`.
* Amortized costs, potentials and the potential method.
* The binary counter and its `2n - s(n)` flips, the dynamic array with `n` appends in fewer
  than `3n` steps, the queue from two stacks, and the array that grows and shrinks.

Not stated here: the expected number of records of a random permutation.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D12

open Finset

/-! ### The word RAM -/

/-- The operations of the word RAM on two registers: arithmetic, division with remainder and
the bitwise operations. -/
inductive AmzOp
  | add | sub | mul | div | mod | and | or | xor

/-- The value of an operation on words of `w` bits. Addition and multiplication are taken
modulo `2 ^ w`, and subtraction is cut off at `0`. -/
def AmzOp.eval (w : ℕ) : AmzOp → ℕ → ℕ → ℕ
  | .add, x, y => (x + y) % 2 ^ w
  | .sub, x, y => x - y
  | .mul, x, y => x * y % 2 ^ w
  | .div, x, y => x / y
  | .mod, x, y => x % y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y

/-- Let `w ≥ 1` be an integer, the word size. The **word RAM** has a memory of words
`M[0], M[1], M[2], …` and a fixed number of registers, and each word and each register holds an
integer from 0 to `2^w - 1`. In one step it does one of these operations:

1. read the word `M[j]` into a register, or write a register into `M[j]`, where the address `j`
   is in a register;
2. add, subtract, multiply or divide with remainder two registers, compare them, or combine them
   bit by bit;
3. jump to another instruction of the program, if a comparison holds or in all cases.

An input of size `n` fills `n` words, and we assume `w ≥ log₂ n`. The cost of a run is its
number of steps.

In Lean: `AmzInstr r` are the instructions of a machine with `r` registers, `amzStep` is one
step, and `AmzHaltsIn` says that a run stops after exactly `k` steps. -/
@[book "def:amz-word-ram"]
inductive AmzInstr (r : ℕ)
  /-- Read `M[reg a]` into the register `d`. -/
  | load (d a : Fin r)
  /-- Write the register `x` into `M[reg a]`. -/
  | store (x a : Fin r)
  /-- Apply an operation to the registers `x` and `y`, and put the result in `d`. -/
  | op (o : AmzOp) (d x y : Fin r)
  /-- Jump to the instruction `t` if `reg x < reg y`. -/
  | jumpLt (x y : Fin r) (t : ℕ)
  /-- Jump to the instruction `t`. -/
  | jump (t : ℕ)

/-- The state of the word RAM: the program counter, the registers and the memory. -/
structure AmzState (r : ℕ) where
  /-- The number of the next instruction. -/
  pc : ℕ
  /-- The registers. -/
  reg : Fin r → ℕ
  /-- The memory. -/
  mem : ℕ → ℕ

/-- One step of the word RAM with the word size `w`. The machine stops, with the value `none`,
when the program counter is past the program. -/
@[book "def:amz-word-ram"]
def amzStep {r : ℕ} (w : ℕ) (prog : List (AmzInstr r)) (s : AmzState r) :
    Option (AmzState r) :=
  match prog[s.pc]? with
  | none => none
  | some (.load d a) =>
    some { s with pc := s.pc + 1, reg := Function.update s.reg d (s.mem (s.reg a)) }
  | some (.store x a) =>
    some { s with pc := s.pc + 1, mem := Function.update s.mem (s.reg a) (s.reg x) }
  | some (.op o d x y) =>
    some { s with pc := s.pc + 1, reg := Function.update s.reg d (o.eval w (s.reg x) (s.reg y)) }
  | some (.jumpLt x y t) => some { s with pc := if s.reg x < s.reg y then t else s.pc + 1 }
  | some (.jump t) => some { s with pc := t }

/-- The run from `s` stops after exactly `k` steps: its cost is `k`. -/
@[book "def:amz-word-ram"]
def AmzHaltsIn {r : ℕ} (w : ℕ) (prog : List (AmzInstr r)) : ℕ → AmzState r → Prop
  | 0, s => amzStep w prog s = none
  | k + 1, s => ∃ s', amzStep w prog s = some s' ∧ AmzHaltsIn w prog k s'

/-! ### Loop variants -/

/-- A **loop variant** of a loop is a function `V` of the variables of the algorithm with values
in `ℕ` such that each pass through the loop makes the value of `V` smaller.

In Lean: the loop is a function `step` that gives the next state, or `none` when the loop
stops. -/
@[book "def:amz-variant"]
def AmzIsVariant {σ : Type*} (step : σ → Option σ) (V : σ → ℕ) : Prop :=
  ∀ s s', step s = some s' → V s' < V s

/-- One pass of Euclid's loop: `(a, b)` becomes `(b, a mod b)` while `b ≠ 0`. -/
def amzEuclidStep (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if p.2 = 0 then none else some (p.2, p.1 % p.2)

/-- The number of passes of Euclid's loop on `(a, b)`. -/
def amzEuclidSteps (a b : ℕ) : ℕ :=
  if h : b = 0 then 0 else 1 + amzEuclidSteps b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

theorem amzEuclidSteps_le (a b : ℕ) : amzEuclidSteps a b ≤ b := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    rw [amzEuclidSteps]
    split_ifs with h
    · omega
    · have hr := Nat.mod_lt a (Nat.pos_of_ne_zero h)
      have := ih (a % b) hr b
      omega

theorem amzEuclidSteps_le_log (a b : ℕ) (hb : 1 ≤ b) :
    amzEuclidSteps a b ≤ 2 * Nat.log 2 b + 2 := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    rw [amzEuclidSteps]
    split_ifs with h
    · omega
    · have hr : a % b < b := Nat.mod_lt a (by omega)
      rw [amzEuclidSteps]
      split_ifs with h0
      · omega
      · have hr' : b % (a % b) < a % b := Nat.mod_lt b (by omega)
        have hdiv : 1 ≤ b / (a % b) := (Nat.one_le_div_iff (by omega)).2 hr.le
        have hsum : b % (a % b) + a % b ≤ b := by
          have h1 := Nat.mod_add_div b (a % b)
          have h2 : a % b ≤ a % b * (b / (a % b)) := Nat.le_mul_of_pos_right _ hdiv
          omega
        by_cases h1 : b % (a % b) = 0
        · have := amzEuclidSteps_le (a % b) (b % (a % b))
          omega
        · have hih := ih (b % (a % b)) (by omega) (a % b) (by omega)
          have hlog : Nat.log 2 (b % (a % b)) + 1 ≤ Nat.log 2 b := by
            rw [← Nat.log_mul_base (by norm_num) h1]
            exact Nat.log_mono_right (by omega)
          omega

/-- Let `a, b ∈ ℕ`. In Euclid's algorithm the second number `b` is a loop variant, so the loop
stops after at most `b` passes. If `b ≥ 1`, it stops after at most `2 ⌊log₂ b⌋ + 2` passes. -/
@[book "prop:amz-euclid-variant"]
theorem amz_euclid_variant (a b : ℕ) :
    AmzIsVariant amzEuclidStep Prod.snd ∧ amzEuclidSteps a b ≤ b ∧
      (1 ≤ b → amzEuclidSteps a b ≤ 2 * Nat.log 2 b + 2) := by
  refine ⟨fun s s' h => ?_, amzEuclidSteps_le a b, amzEuclidSteps_le_log a b⟩
  unfold amzEuclidStep at h
  split_ifs at h with h0
  cases h
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero h0)

/-! ### Worst-case and average-case cost -/

/-- Let `c(I)` be the number of steps of an algorithm on the input `I`. Its **worst-case cost**
is the function `T(n) = max { c(I) : I an input of size n }`.

In Lean: the inputs of size `n` form a finite type `ι n`. -/
@[book "def:amz-worst-case"]
def amzWorstCase {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (c : ∀ n, ι n → ℕ) (n : ℕ) : ℕ :=
  Finset.univ.sup (c n)

/-- Fix for each `n` a probability distribution on the inputs of size `n`, and let `I_n` be a
random input with that distribution. The **average-case cost** of the algorithm is the
expectation `A(n) = E[c(I_n)] = ∑_I Pr[I_n = I] c(I)`. -/
@[book "def:amz-average-case"]
noncomputable def amzAverageCase {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (P : ∀ n, PMF (ι n))
    (c : ∀ n, ι n → ℕ) (n : ℕ) : ℝ :=
  ∑ I, (P n I).toReal * c n I

/-! ### Sums and integrals -/

/-- Let `a < b` be integers and let `f` be nondecreasing on `[a, b]`. Then
`∑_{k=a}^{b-1} f(k) ≤ ∫_a^b f(x) dx ≤ ∑_{k=a+1}^{b} f(k)`. If `f` is nonincreasing on `[a, b]`,
the two inequalities are reversed.

In Lean: `b = a + N`, and `a` may be any real number. -/
@[book "prop:amz-sum-integral"]
theorem amz_sum_integral (f : ℝ → ℝ) (a : ℝ) (N : ℕ) :
    (MonotoneOn f (Set.Icc a (a + N)) →
      ∑ k ∈ range N, f (a + k) ≤ ∫ x in a..a + N, f x ∧
        ∫ x in a..a + N, f x ≤ ∑ k ∈ range N, f (a + ((k + 1 : ℕ) : ℝ))) ∧
    (AntitoneOn f (Set.Icc a (a + N)) →
      ∫ x in a..a + N, f x ≤ ∑ k ∈ range N, f (a + k) ∧
        ∑ k ∈ range N, f (a + ((k + 1 : ℕ) : ℝ)) ≤ ∫ x in a..a + N, f x) :=
  ⟨fun hf => ⟨hf.sum_le_integral, hf.integral_le_sum⟩,
    fun hf => ⟨hf.integral_le_sum, hf.sum_le_integral⟩⟩

theorem amz_log_factorial_lower (n : ℕ) (hn : 2 ≤ n) :
    n * Real.log n - (n - 1) ≤ Real.log n.factorial := by
  have h := Stirling.le_log_factorial_stirling (n := n) (by omega)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hpi := Real.two_le_pi
  have he := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have h2 : (2 : ℝ) ≤ Real.log (2 * Real.pi * n) := by
    rw [Real.le_log_iff_exp_le (mul_pos (by positivity) hnpos)]
    have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have h8 : Real.exp 1 * Real.exp 1 < 8 := by nlinarith
    have h8' : (8 : ℝ) ≤ 2 * Real.pi * n := by nlinarith
    linarith
  rw [Real.log_mul (by positivity) (ne_of_gt hnpos)] at h2
  linarith

theorem amz_log_factorial_upper (n : ℕ) (hn : 2 ≤ n) :
    Real.log n.factorial ≤ n * Real.log n - n + Real.log n + 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← Real.sum_log_add_one_eq_log_factorial, sum_range_succ]
  have hmono : MonotoneOn Real.log (Set.Icc (1 : ℝ) (1 + m)) :=
    Real.strictMonoOn_log.monotoneOn.mono fun x hx => lt_of_lt_of_le one_pos hx.1
  have hs := hmono.sum_le_integral
  rw [integral_log] at hs
  have hs' : ∑ i ∈ range m, Real.log (i + 1) = ∑ i ∈ range m, Real.log (1 + i) :=
    sum_congr rfl fun i _ => by rw [add_comm]
  push_cast
  rw [hs']
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hl : (0 : ℝ) ≤ Real.log (m + 1) := Real.log_nonneg (by linarith)
  rw [Real.log_one, mul_zero, sub_zero, add_comm (1 : ℝ) m] at hs
  nlinarith

/-- For `n ≥ 2`,
`n log₂ n - (n - 1) log₂ e ≤ log₂ n! ≤ n log₂ n - n log₂ e + log₂ n + 2 log₂ e`.
So `log₂ n! = n log₂ n - n log₂ e + O(log n)`. -/
@[book "prop:amz-log-factorial"]
theorem amz_log_factorial (n : ℕ) (hn : 2 ≤ n) :
    n * Real.logb 2 n - (n - 1) * Real.logb 2 (Real.exp 1) ≤ Real.logb 2 n.factorial ∧
      Real.logb 2 n.factorial ≤
        n * Real.logb 2 n - n * Real.logb 2 (Real.exp 1) + Real.logb 2 n +
          2 * Real.logb 2 (Real.exp 1) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb, Real.log_exp]
  constructor
  · rw [show (n : ℝ) * (Real.log n / Real.log 2) - (n - 1) * (1 / Real.log 2) =
      (n * Real.log n - (n - 1)) / Real.log 2 by ring]
    exact (div_le_div_iff_of_pos_right h2).2 (amz_log_factorial_lower n hn)
  · rw [show (n : ℝ) * (Real.log n / Real.log 2) - n * (1 / Real.log 2) +
      Real.log n / Real.log 2 + 2 * (1 / Real.log 2) =
      (n * Real.log n - n + Real.log n + 2) / Real.log 2 by ring]
    exact (div_le_div_iff_of_pos_right h2).2 (amz_log_factorial_upper n hn)

/-! ### Amortized costs and potentials -/

section Amortized

variable {σ ο : Type*} (step : σ → ο → σ)

/-- The state after a sequence of operations. -/
def amzFinal (D : σ) (os : List ο) : σ :=
  os.foldl step D

/-- The total cost of a sequence of operations from the state `D`, where `c D o` is the cost of
the operation `o` in the state `D`. -/
def amzTotal (c : σ → ο → ℝ) : σ → List ο → ℝ
  | _, [] => 0
  | D, o :: os => c D o + amzTotal c (step D o) os

/-- Give each operation `i` a number `ĉ_i`, computed from the kind of the operation and the
state before it. Each `ĉ_i` is called the **amortized cost** of the operation `i` if every
sequence of operations from `D_0` satisfies, for each `m`, `∑_{i=1}^m c_i ≤ ∑_{i=1}^m ĉ_i`.

In Lean: the inequality is asked for every list of operations, so for every prefix. -/
@[book "def:amz-amortized-cost"]
def AmzIsAmortized (c ĉ : σ → ο → ℝ) (D₀ : σ) : Prop :=
  ∀ os, amzTotal step c D₀ os ≤ amzTotal step ĉ D₀ os

/-- A potential is a function `Φ` from the states of a data structure to the real numbers with
`Φ(D_0) = 0` and `Φ(D) ≥ 0` for every state `D` that operations can reach from `D_0`. -/
@[book "def:amz-potential"]
def AmzIsPotential (D₀ : σ) (Φ : σ → ℝ) : Prop :=
  Φ D₀ = 0 ∧ ∀ os, 0 ≤ Φ (amzFinal step D₀ os)

/-- The **potential method** gives the `i`-th operation, from `D_{i-1}` to `D_i` with the
actual cost `c_i`, the amortized cost `ĉ_i = c_i + Φ(D_i) - Φ(D_{i-1})`. -/
@[book "def:amz-potential"]
def amzPotentialCost (c : σ → ο → ℝ) (Φ : σ → ℝ) (D : σ) (o : ο) : ℝ :=
  c D o + Φ (step D o) - Φ D

theorem amzTotal_potential (c : σ → ο → ℝ) (Φ : σ → ℝ) (D : σ) (os : List ο) :
    amzTotal step c D os =
      amzTotal step (amzPotentialCost step c Φ) D os - Φ (amzFinal step D os) + Φ D := by
  induction os generalizing D with
  | nil => simp [amzTotal, amzFinal]
  | cons o os ih =>
    simp only [amzTotal, amzFinal, List.foldl_cons, amzPotentialCost] at ih ⊢
    rw [ih]
    ring

/-- Let `Φ` be a potential. For every sequence of `m` operations from `D_0`,
`∑ c_i = ∑ ĉ_i - Φ(D_m) ≤ ∑ ĉ_i`. -/
@[book "thm:amz-potential-method"]
theorem amz_potential_method (c : σ → ο → ℝ) (D₀ : σ) (Φ : σ → ℝ)
    (hΦ : AmzIsPotential step D₀ Φ) (os : List ο) :
    amzTotal step c D₀ os =
        amzTotal step (amzPotentialCost step c Φ) D₀ os - Φ (amzFinal step D₀ os) ∧
      amzTotal step c D₀ os ≤ amzTotal step (amzPotentialCost step c Φ) D₀ os := by
  have h := amzTotal_potential step c Φ D₀ os
  rw [hΦ.1, add_zero] at h
  exact ⟨h, by linarith [hΦ.2 os]⟩

/-- If each operation from a state with an invariant `I` costs at most `b o`, then a sequence
of operations costs at most the sum of the `b o`. -/
theorem amzTotal_le (c : σ → ο → ℝ) (I : σ → Prop) (hI : ∀ D o, I D → I (step D o))
    (b : ο → ℝ) (hc : ∀ D o, I D → c D o ≤ b o) (D : σ) (hD : I D) (os : List ο) :
    amzTotal step c D os ≤ (os.map b).sum := by
  induction os generalizing D with
  | nil => simp [amzTotal]
  | cons o os ih =>
    simp only [amzTotal, List.map_cons, List.sum_cons]
    linarith [hc D o hD, ih (step D o) (hI D o hD)]

theorem amzFinal_invariant (I : σ → Prop) (hI : ∀ D o, I D → I (step D o)) (D : σ) (hD : I D)
    (os : List ο) : I (amzFinal step D os) := by
  induction os generalizing D with
  | nil => exact hD
  | cons o os ih => exact ih (step D o) (hI D o hD)

end Amortized

/-! ### The binary counter -/

/-- One increment of a binary counter, lowest bit first. It returns the new bits and the number
of bits flipped. -/
def amzIncr : List Bool → List Bool × ℕ
  | [] => ([true], 1)
  | false :: bs => (true :: bs, 1)
  | true :: bs => (false :: (amzIncr bs).1, (amzIncr bs).2 + 1)

/-- The bits after `n` increments from zero, and the total number of flips. -/
def amzRun : ℕ → List Bool × ℕ
  | 0 => ([], 0)
  | n + 1 => ((amzIncr (amzRun n).1).1, (amzRun n).2 + (amzIncr (amzRun n).1).2)

theorem amzIncr_flips (l : List Bool) :
    (amzIncr l).2 + (amzIncr l).1.count true = l.count true + 2 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · change 1 + List.count true (true :: l) = List.count true (false :: l) + 2
      have e : List.count true (false :: l) = List.count true l := by simp
      rw [List.count_cons_self, e]
      omega
    · change (amzIncr l).2 + 1 + List.count true (false :: (amzIncr l).1) =
        List.count true (true :: l) + 2
      have e : List.count true (false :: (amzIncr l).1) = List.count true (amzIncr l).1 := by
        simp
      rw [List.count_cons_self, e]
      omega

theorem amzIncr_digits (m : ℕ) (L : List Bool) (hL : L.map Bool.toNat = Nat.digits 2 m) :
    (amzIncr L).1.map Bool.toNat = Nat.digits 2 (m + 1) := by
  induction m using Nat.strong_induction_on generalizing L with
  | _ m ih =>
    have hd : Nat.digits 2 (m + 1) = (m + 1) % 2 :: Nat.digits 2 ((m + 1) / 2) :=
      Nat.digits_def' (by norm_num) (by omega)
    rw [hd]
    cases L with
    | nil =>
      have hm : m = 0 := Nat.digits_eq_nil_iff_eq_zero.1 hL.symm
      subst hm
      simp [amzIncr]
    | cons b L =>
      have hm : m ≠ 0 := by
        rintro rfl
        simp at hL
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm), List.map_cons] at hL
      obtain ⟨hb, hL'⟩ := List.cons.inj hL
      cases b
      · simp only [Bool.toNat_false] at hb
        simp only [amzIncr, List.map_cons, Bool.toNat_true]
        rw [show (m + 1) / 2 = m / 2 by omega, ← hL']
        congr 1
        omega
      · simp only [Bool.toNat_true] at hb
        simp only [amzIncr, List.map_cons, Bool.toNat_false]
        rw [ih (m / 2) (by omega) L hL', show (m + 1) / 2 = m / 2 + 1 by omega]
        congr 1
        omega

theorem amzRun_digits (n : ℕ) : (amzRun n).1.map Bool.toNat = Nat.digits 2 n := by
  induction n with
  | zero => simp [amzRun]
  | succ n ih => exact amzIncr_digits n _ ih

theorem amz_sum_toNat (l : List Bool) : (l.map Bool.toNat).sum = l.count true := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases b
    · simp
    · rw [List.count_cons_self, Bool.toNat_true]
      omega

theorem amzRun_flips (n : ℕ) : (amzRun n).2 + (amzRun n).1.count true = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := amzIncr_flips (amzRun n).1
    simp only [amzRun]
    omega

/-- Start a binary counter at 0. Then `n` increments flip exactly `2n - s(n)` bits, where `s(n)`
is the number of ones in the binary form of `n`. In particular, they flip fewer than `2n` bits.

In Lean: `s(n)` is the sum of the binary digits `Nat.digits 2 n`. -/
@[book "thm:amz-counter"]
theorem amz_counter (n : ℕ) :
    (amzRun n).2 = 2 * n - (Nat.digits 2 n).sum ∧ (1 ≤ n → (amzRun n).2 < 2 * n) := by
  have h := amzRun_flips n
  have hs : (Nat.digits 2 n).sum = (amzRun n).1.count true := by
    rw [← amzRun_digits, amz_sum_toNat]
  refine ⟨by omega, fun hn => ?_⟩
  have hpos : 1 ≤ (Nat.digits 2 n).sum := by
    by_contra h0
    have hz : ∀ L : List ℕ, L.sum = 0 → Nat.ofDigits 2 L = 0 := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons x L ih =>
        intro hL
        rw [List.sum_cons] at hL
        rw [Nat.ofDigits_cons, ih (by omega)]
        omega
    have := hz (Nat.digits 2 n) (by omega)
    rw [Nat.ofDigits_digits] at this
    omega
  omega

/-! ### The dynamic array -/

/-- The operations on a dynamic array. -/
inductive AmzArrOp
  | append | delete

/-- The dynamic array as the pair `(n, c)` of its number of items and its capacity. An append
to a full block moves the items to a block of size `max(1, 2c)`; a delete that leaves
`4n < c` moves them to a block of size `⌊c/2⌋`. -/
def amzArrStep : ℕ × ℕ → AmzArrOp → ℕ × ℕ
  | (n, c), .append => if n = c then (n + 1, max 1 (2 * c)) else (n + 1, c)
  | (n, c), .delete => if n = 0 then (n, c) else if 4 * (n - 1) < c then (n - 1, c / 2)
      else (n - 1, c)

/-- The cost of an operation: one step for the write or the read, and one step for each item
that is copied. -/
def amzArrCost : ℕ × ℕ → AmzArrOp → ℝ
  | (n, c), .append => if n = c then n + 1 else 1
  | (n, c), .delete => if n = 0 then 0 else if 4 * (n - 1) < c then n else 1

theorem amzArr_appends (k : ℕ) (hk : 1 ≤ k) :
    amzFinal amzArrStep (0, 0) (List.replicate k .append) =
        (k, (amzFinal amzArrStep (0, 0) (List.replicate k .append)).2) ∧
      k ≤ (amzFinal amzArrStep (0, 0) (List.replicate k .append)).2 ∧
      (amzFinal amzArrStep (0, 0) (List.replicate k .append)).2 < 2 * k ∧
      amzTotal amzArrStep amzArrCost (0, 0) (List.replicate k .append) ≤
        k - 1 + (amzFinal amzArrStep (0, 0) (List.replicate k .append)).2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [amzFinal, amzTotal, amzArrStep, amzArrCost]
    obtain ⟨h1, h2, h3, h4⟩ := ih hk0
    set c := (amzFinal amzArrStep (0, 0) (List.replicate k .append)).2 with hc
    have hfin : amzFinal amzArrStep (0, 0) (List.replicate (k + 1) .append) =
        amzArrStep (k, c) .append := by
      rw [amzFinal, List.replicate_succ', List.foldl_append]
      change amzArrStep (amzFinal amzArrStep (0, 0) (List.replicate k .append)) .append = _
      rw [h1]
    have htot : amzTotal amzArrStep amzArrCost (0, 0) (List.replicate (k + 1) .append) =
        amzTotal amzArrStep amzArrCost (0, 0) (List.replicate k .append) +
          amzArrCost (k, c) .append := by
      have key : ∀ (D : ℕ × ℕ) (os : List AmzArrOp) (o : AmzArrOp),
          amzTotal amzArrStep amzArrCost D (os ++ [o]) =
            amzTotal amzArrStep amzArrCost D os + amzArrCost (amzFinal amzArrStep D os) o := by
        intro D os o
        induction os generalizing D with
        | nil => simp [amzTotal, amzFinal]
        | cons p os ih =>
          simp only [List.cons_append, amzTotal, ih]
          simp only [amzFinal, List.foldl_cons]
          ring
      rw [List.replicate_succ', key, h1]
    rw [hfin, htot]
    by_cases hkc : k = c
    · have hm : max 1 (2 * c) = 2 * c := max_eq_right (by omega)
      have e1 : amzArrStep (k, c) .append = (k + 1, 2 * c) := by
        simp [amzArrStep, hkc, hm]
      have e2 : amzArrCost (k, c) .append = k + 1 := by
        simp [amzArrCost, hkc]
      rw [e1, e2]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · change k + 1 ≤ 2 * c
        omega
      · change 2 * c < 2 * (k + 1)
        omega
      · change _ ≤ ((k + 1 : ℕ) : ℝ) - 1 + ((2 * c : ℕ) : ℝ)
        have hkc' : (k : ℝ) = c := by exact_mod_cast hkc
        push_cast
        linarith
    · have e1 : amzArrStep (k, c) .append = (k + 1, c) := by
        simp [amzArrStep, hkc]
      have e2 : amzArrCost (k, c) .append = 1 := by
        simp [amzArrCost, hkc]
      rw [e1, e2]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · change k + 1 ≤ c
        omega
      · change c < 2 * (k + 1)
        omega
      · change _ ≤ ((k + 1 : ℕ) : ℝ) - 1 + (c : ℝ)
        push_cast
        linarith

/-- Start with an empty dynamic array. Then `n` appends cost fewer than `3n` steps. -/
@[book "thm:amz-dynamic-array"]
theorem amz_dynamic_array (n : ℕ) (hn : 1 ≤ n) :
    amzTotal amzArrStep amzArrCost (0, 0) (List.replicate n .append) < 3 * n := by
  obtain ⟨-, -, h3, h4⟩ := amzArr_appends n hn
  have : ((amzFinal amzArrStep (0, 0) (List.replicate n .append)).2 : ℝ) < 2 * n := by
    exact_mod_cast h3
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- The potential `Φ(n, c) = max(2n - c, c/2 - n)` of the dynamic array. -/
noncomputable def amzArrPotential (s : ℕ × ℕ) : ℝ :=
  max (2 * s.1 - s.2) (s.2 / 2 - s.1)

/-- The invariant of the dynamic array: `n ≤ c`, and `c` is `0` or a power of 2. -/
def AmzArrInv (s : ℕ × ℕ) : Prop :=
  s.1 ≤ s.2 ∧ (s.2 = 0 ∨ ∃ j, s.2 = 2 ^ j)

theorem amzArrInv_iff (n c : ℕ) :
    AmzArrInv (n, c) ↔ n ≤ c ∧ (c = 0 ∨ ∃ j, c = 2 ^ j) :=
  Iff.rfl

theorem amzArrInv_step (s : ℕ × ℕ) (o : AmzArrOp) (h : AmzArrInv s) :
    AmzArrInv (amzArrStep s o) := by
  obtain ⟨n, c⟩ := s
  obtain ⟨h1, h2⟩ := (amzArrInv_iff n c).1 h
  cases o
  · change AmzArrInv (if n = c then (n + 1, max 1 (2 * c)) else (n + 1, c))
    split_ifs with hnc
    · subst hnc
      rw [amzArrInv_iff]
      rcases h2 with rfl | ⟨j, rfl⟩
      · exact ⟨by norm_num, Or.inr ⟨0, by norm_num⟩⟩
      · have hj := Nat.one_le_two_pow (n := j)
        have hm : max 1 (2 * 2 ^ j) = 2 ^ j * 2 := by
          rw [max_eq_right (by omega), mul_comm]
        rw [hm]
        exact ⟨by omega, Or.inr ⟨j + 1, (pow_succ 2 j).symm⟩⟩
    · rw [amzArrInv_iff]
      exact ⟨by omega, h2⟩
  · change AmzArrInv
      (if n = 0 then (n, c) else if 4 * (n - 1) < c then (n - 1, c / 2) else (n - 1, c))
    split_ifs with h0 h4
    · exact (amzArrInv_iff n c).2 ⟨h1, h2⟩
    · rw [amzArrInv_iff]
      rcases h2 with rfl | ⟨j, rfl⟩
      · exfalso
        omega
      · rcases j with _ | j
        · exact ⟨by omega, Or.inl (by norm_num)⟩
        · rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
          rw [pow_succ] at h4
          exact ⟨by omega, Or.inr ⟨j, rfl⟩⟩
    · rw [amzArrInv_iff]
      exact ⟨by omega, h2⟩

theorem amzArr_amortized (s : ℕ × ℕ) (o : AmzArrOp) (h : AmzArrInv s) :
    amzPotentialCost amzArrStep amzArrCost amzArrPotential s o ≤ 3 := by
  obtain ⟨n, c⟩ := s
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  unfold amzPotentialCost amzArrPotential
  cases o
  · unfold amzArrStep amzArrCost
    by_cases hnc : n = c
    · simp only [hnc, ↓reduceIte]
      subst hnc
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · norm_num
      · have hmax : max 1 (2 * n) = 2 * n := max_eq_right (by omega)
        rw [hmax]
        push_cast
        have e1 : max (2 * ((n : ℝ) + 1) - 2 * n) (2 * n / 2 - (n + 1)) = 2 := by
          rw [max_eq_left (by linarith)]
          ring
        have e2 : max (2 * (n : ℝ) - n) (n / 2 - n) = n := by
          rw [max_eq_left (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)]
          ring
        rw [e1, e2]
        linarith
    · simp only [hnc, ↓reduceIte]
      push_cast
      have hb := le_max_left (2 * (n : ℝ) - c) (c / 2 - n)
      have hb' := le_max_right (2 * (n : ℝ) - c) (c / 2 - n)
      have : max (2 * ((n : ℝ) + 1) - c) (c / 2 - (n + 1)) ≤
          2 + max (2 * (n : ℝ) - c) (c / 2 - n) := max_le (by linarith) (by linarith)
      linarith
  · unfold amzArrStep amzArrCost
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte]
      linarith
    · simp only [h0, ↓reduceIte]
      by_cases h4 : 4 * (n - 1) < c
      · simp only [h4, ↓reduceIte]
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at h4 ⊢
        rcases h2 with h2 | ⟨j, hj⟩
        · omega
        · rcases j with _ | j
          · simp only [pow_zero] at hj
            subst hj
            have hm : m = 0 := by omega
            subst hm
            norm_num
          · have hc2 : c / 2 = 2 ^ j := by rw [hj, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
            rw [hc2]
            have hcr : (c : ℝ) = 2 * 2 ^ j := by rw [hj, pow_succ]; push_cast; ring
            have h4r : 4 * (m : ℝ) < c := by exact_mod_cast h4
            rw [hcr] at h4r ⊢
            push_cast
            have hb := le_max_right (2 * ((m : ℝ) + 1) - 2 * 2 ^ j) (2 * 2 ^ j / 2 - (m + 1))
            have : max (2 * (m : ℝ) - 2 ^ j) (2 ^ j / 2 - m) ≤
                2 - (m + 1) + max (2 * ((m : ℝ) + 1) - 2 * 2 ^ j) (2 * 2 ^ j / 2 - (m + 1)) :=
              max_le (by linarith) (by linarith)
            linarith
      · simp only [h4, ↓reduceIte]
        have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
          rw [Nat.cast_sub (by omega)]
          simp
        rw [hn1]
        have hb := le_max_left (2 * (n : ℝ) - c) (c / 2 - n)
        have hb' := le_max_right (2 * (n : ℝ) - c) (c / 2 - n)
        have : max (2 * ((n : ℝ) - 1) - c) (c / 2 - (n - 1)) ≤
            1 + max (2 * (n : ℝ) - c) (c / 2 - n) := max_le (by linarith) (by linarith)
        linarith

/-- With the potential `Φ` above, every append and every delete of the dynamic array has an
amortized cost of at most 3. So any `m` appends and deletes from an empty array cost at most
`3m` steps. -/
@[book "prop:amz-shrinking-array"]
theorem amz_shrinking_array (os : List AmzArrOp) :
    (∀ s o, AmzArrInv s →
      amzPotentialCost amzArrStep amzArrCost amzArrPotential s o ≤ 3) ∧
      amzTotal amzArrStep amzArrCost (0, 0) os ≤ 3 * os.length := by
  refine ⟨amzArr_amortized, ?_⟩
  have hΦ : AmzIsPotential amzArrStep (0, 0) amzArrPotential := by
    refine ⟨by norm_num [amzArrPotential], fun os => ?_⟩
    unfold amzArrPotential
    by_contra h
    push Not at h
    have := max_lt_iff.1 h
    linarith [this.1, this.2]
  have h1 := (amz_potential_method amzArrStep amzArrCost (0, 0) amzArrPotential hΦ os).2
  have h2 := amzTotal_le amzArrStep _ AmzArrInv amzArrInv_step (fun _ => 3)
    (fun s o h => amzArr_amortized s o h) (0, 0) ⟨le_rfl, Or.inl rfl⟩ os
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul] at h2
  linarith

/-! ### The queue from two stacks -/

/-- The operations on a queue. -/
inductive AmzQOp (α : Type*)
  | enqueue (x : α)
  | dequeue

/-- The items of the queue from the two stacks `(In, Out)`, oldest first: the out-stack from
its top, then the in-stack from its bottom. -/
def amzQItems {α : Type*} (s : List α × List α) : List α :=
  s.2 ++ s.1.reverse

/-- A dequeue: if the out-stack is empty, move the in-stack onto it, then pop the out-stack.
It returns the item, or `none` when the queue is empty, and the new stacks. -/
def amzDequeue {α : Type*} (s : List α × List α) : Option α × (List α × List α) :=
  match s.2 with
  | x :: xs => (some x, (s.1, xs))
  | [] =>
    match s.1.reverse with
    | [] => (none, ([], []))
    | x :: xs => (some x, ([], xs))

/-- One operation on the two stacks. -/
def amzQStep {α : Type*} (s : List α × List α) : AmzQOp α → List α × List α
  | .enqueue x => (x :: s.1, s.2)
  | .dequeue => (amzDequeue s).2

/-- The number of pushes and pops of an operation. -/
def amzQCost {α : Type*} (s : List α × List α) : AmzQOp α → ℝ
  | .enqueue _ => 1
  | .dequeue => match s.2 with
    | _ :: _ => 1
    | [] => if s.1 = [] then 0 else 2 * s.1.length + 1

/-- The operation is an enqueue. -/
def AmzQOp.isEnqueue {α : Type*} : AmzQOp α → Bool
  | .enqueue _ => true
  | .dequeue => false

theorem amzQ_amortized {α : Type*} (s : List α × List α) (o : AmzQOp α) :
    amzPotentialCost amzQStep amzQCost (fun s => 2 * (s.1.length : ℝ)) s o ≤
      if o.isEnqueue then 3 else 1 := by
  obtain ⟨i, u⟩ := s
  unfold amzPotentialCost
  cases o with
  | enqueue x =>
    simp only [amzQStep, amzQCost, AmzQOp.isEnqueue, List.length_cons, ↓reduceIte]
    push_cast
    linarith
  | dequeue =>
    simp only [amzQStep, amzQCost, AmzQOp.isEnqueue, Bool.false_eq_true, ↓reduceIte]
    cases u with
    | cons x xs => simp [amzDequeue]
    | nil =>
      simp only [amzDequeue]
      cases hr : i.reverse with
      | nil =>
        have : i = [] := List.reverse_eq_nil_iff.1 hr
        subst this
        simp
      | cons x xs =>
        have : i ≠ [] := by
          rintro rfl
          simp at hr
        simp only [this, ↓reduceIte, List.length_nil, Nat.cast_zero]
        linarith

/-- The queue from two stacks returns the items in the order of their enqueues. Starting from
empty stacks, a sequence of `e` enqueues and `d` dequeues costs at most `3e + d` pushes and pops,
so `m` operations cost at most `3m`.

In Lean: `amzQItems` lists the items oldest first. An enqueue adds its item at the end, and a
dequeue returns the first item, or `none` when there is none. -/
@[book "prop:amz-two-stack-queue"]
theorem amz_two_stack_queue {α : Type*} (os : List (AmzQOp α)) :
    (∀ (s : List α × List α) (x : α),
      amzQItems (amzQStep s (.enqueue x)) = amzQItems s ++ [x]) ∧
    (∀ (s : List α × List α),
      match amzDequeue s with
      | (some x, s') => amzQItems s = x :: amzQItems s'
      | (none, s') => amzQItems s = [] ∧ amzQItems s' = []) ∧
    amzTotal amzQStep amzQCost ([], []) os ≤
      3 * (os.filter AmzQOp.isEnqueue).length + (os.filter (fun o => !o.isEnqueue)).length ∧
    amzTotal amzQStep amzQCost ([], []) os ≤ 3 * os.length := by
  refine ⟨fun s x => by simp [amzQItems, amzQStep], fun ⟨i, u⟩ => ?_, ?_⟩
  · cases u with
    | cons x xs => simp [amzDequeue, amzQItems]
    | nil =>
      simp only [amzDequeue]
      cases hr : i.reverse with
      | nil => simp [amzQItems, hr]
      | cons x xs => simp [amzQItems, hr]
  · have hΦ : AmzIsPotential (amzQStep (α := α)) ([], []) (fun s => 2 * (s.1.length : ℝ)) :=
      ⟨by simp, fun _ => by positivity⟩
    have h1 := (amz_potential_method amzQStep amzQCost ([], []) _ hΦ os).2
    have h2 := amzTotal_le amzQStep _ (fun _ => True) (fun _ _ _ => trivial)
      (fun o => if o.isEnqueue then (3 : ℝ) else 1) (fun s o _ => amzQ_amortized s o)
      ([], []) trivial os
    have hsum : ∀ l : List (AmzQOp α),
        (l.map fun o => if o.isEnqueue then (3 : ℝ) else 1).sum =
          3 * (l.filter AmzQOp.isEnqueue).length + (l.filter (fun o => !o.isEnqueue)).length := by
      intro l
      induction l with
      | nil => simp
      | cons o l ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        cases o with
        | enqueue x =>
          have e0 : (if (AmzQOp.enqueue x : AmzQOp α).isEnqueue = true then (3 : ℝ) else 1) = 3 :=
            rfl
          rw [e0, List.filter_cons_of_pos (p := AmzQOp.isEnqueue) (a := .enqueue x) rfl,
            List.filter_cons_of_neg (p := fun o : AmzQOp α => !o.isEnqueue) (a := .enqueue x)
              Bool.false_ne_true, List.length_cons]
          push_cast
          ring
        | dequeue =>
          have e0 : (if (AmzQOp.dequeue : AmzQOp α).isEnqueue = true then (3 : ℝ) else 1) = 1 :=
            rfl
          rw [e0, List.filter_cons_of_neg (p := AmzQOp.isEnqueue) (a := .dequeue)
              Bool.false_ne_true,
            List.filter_cons_of_pos (p := fun o : AmzQOp α => !o.isEnqueue) (a := .dequeue) rfl,
            List.length_cons]
          push_cast
          ring
    rw [hsum] at h2
    have hlen : ((os.filter AmzQOp.isEnqueue).length : ℝ) +
        (os.filter (fun o => !o.isEnqueue)).length = os.length := by
      have := List.length_eq_length_filter_add (l := os) AmzQOp.isEnqueue
      exact_mod_cast this.symm
    have hd : (0 : ℝ) ≤ (os.filter (fun o => !o.isEnqueue)).length := by positivity
    exact ⟨by linarith, by linarith⟩

end Math3.D12
