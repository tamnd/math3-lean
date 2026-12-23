/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Computability.Ackermann
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Math3.Core

/-!
# F5 Chapter 3: Primitive recursive functions and the Ackermann function

The statements of Chapter 3 of F5 Computability. A function of `k` arguments is a function
`(Fin k → ℕ) → ℕ`. It is primitive recursive (`PrecPR`) when Mathlib's `Nat.Primrec'` holds for
it, read on vectors; `precPR_iff` shows that this is Mathlib's `Primrec` on `Fin k → ℕ`. The
Ackermann-Péter function is Mathlib's `ack`, and computable means Mathlib's `Computable`.

These statements are not stated here: `thm:prec-computable`, `thm:prec-closure`,
`prop:prec-nth-prime`, `prop:prec-coding`, `thm:prec-loop`, `prop:prec-course-of-values`,
`thm:prec-ackermann-dominates` and `thm:prec-diagonal`. They have a reason in the handbook. Of
`prop:prec-ackermann-computable`, part 1 is not stated.
-/

namespace Math3.F5

/-- The initial function `zero`, with `zero(x) = 0`. -/
def precZero : (Fin 1 → ℕ) → ℕ := fun _ => 0

/-- The initial function `succ`, with `succ(x) = x + 1`. -/
def precSucc : (Fin 1 → ℕ) → ℕ := fun x => x 0 + 1

/-- The projection `proj^k_i`, with `proj^k_i(x_1, …, x_k) = x_i`; here `i : Fin k` counts from
`0`. -/
def precProj (k : ℕ) (i : Fin k) : (Fin k → ℕ) → ℕ := fun x => x i

/-- The initial functions are `precZero`, `precSucc` and `precProj`. The composition
`g ∘ (f_1, …, f_l)` of `g : ℕ^l → ℕ` with `f_1, …, f_l : ℕ^k → ℕ` is the function
`h(x) = g(f_1(x), …, f_l(x))`. -/
@[book "def:prec-initial"]
def precComp {k l : ℕ} (g : (Fin l → ℕ) → ℕ) (f : Fin l → (Fin k → ℕ) → ℕ) :
    (Fin k → ℕ) → ℕ :=
  fun x => g fun i => f i x

/-- Primitive recursion: `h = Rec(f, g)` with `h(x, 0) = f(x)` and
`h(x, y + 1) = g(x, y, h(x, y))`, the argument `y` last. The form `Rec(a, g)` without `x` is
`precRec₀`. -/
@[book "def:prec-primitive-recursion"]
def precRec {k : ℕ} (f : (Fin k → ℕ) → ℕ) (g : (Fin (k + 2) → ℕ) → ℕ) :
    (Fin (k + 1) → ℕ) → ℕ := fun v =>
  Nat.rec (motive := fun _ => ℕ) (f (Fin.init v))
    (fun y r => g (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (Fin.init v) y) r))
    (v (Fin.last k))

/-- Primitive recursion without parameters: `h(0) = a` and `h(y + 1) = g(y, h(y))`. -/
def precRec₀ (a : ℕ) (g : (Fin 2 → ℕ) → ℕ) : (Fin 1 → ℕ) → ℕ := fun v =>
  Nat.rec (motive := fun _ => ℕ) a (fun y r => g ![y, r]) (v 0)

/-- The primitive recursive functions of `k` arguments: Mathlib's `Nat.Primrec'`, the smallest
class of functions on vectors that contains the zero function, the successor and the projections
and is closed under composition and primitive recursion, read on `Fin k → ℕ`. Mathlib's zero
function has no argument and its recursion runs on the first argument; these choices give the
same class, by `precPR_iff` and `Nat.Primrec'.prim_iff`. -/
@[book "def:prec-primitive-recursive"]
def PrecPR {k : ℕ} (f : (Fin k → ℕ) → ℕ) : Prop :=
  Nat.Primrec' fun v : List.Vector ℕ k => f v.get

theorem precPR_iff {k : ℕ} (f : (Fin k → ℕ) → ℕ) : PrecPR f ↔ Primrec f := by
  unfold PrecPR
  rw [Nat.Primrec'.prim_iff]
  constructor
  · intro h
    exact (h.comp Primrec.vector_ofFn').of_eq fun x =>
      congrArg f (funext fun i => List.Vector.get_ofFn x i)
  · intro h
    exact h.comp Primrec.vector_get'

theorem primrec_fin_apply {k : ℕ} (i : Fin k) : Primrec fun x : Fin k → ℕ => x i :=
  (Primrec.fin_app.comp Primrec.id (Primrec.const i)).of_eq fun _ => rfl

/-- The functions `x + y`, `x y`, `x ^ y`, `x!`, `pred(x) = x ∸ 1`, `x ∸ y`, `sg(x)`,
`1 ∸ sg(x)`, `|x - y| = (x ∸ y) + (y ∸ x)`, `min(x, y)` and `max(x, y)` are primitive
recursive. -/
@[book "prop:prec-arithmetic"]
theorem prec_arithmetic :
    PrecPR (fun x : Fin 2 → ℕ => x 0 + x 1) ∧ PrecPR (fun x : Fin 2 → ℕ => x 0 * x 1) ∧
      PrecPR (fun x : Fin 2 → ℕ => x 0 ^ x 1) ∧ PrecPR (fun x : Fin 1 → ℕ => (x 0).factorial) ∧
      PrecPR (fun x : Fin 1 → ℕ => x 0 - 1) ∧ PrecPR (fun x : Fin 2 → ℕ => x 0 - x 1) ∧
      PrecPR (fun x : Fin 1 → ℕ => if x 0 = 0 then 0 else 1) ∧
      PrecPR (fun x : Fin 1 → ℕ => 1 - if x 0 = 0 then 0 else 1) ∧
      PrecPR (fun x : Fin 2 → ℕ => (x 0 - x 1) + (x 1 - x 0)) ∧
      PrecPR (fun x : Fin 2 → ℕ => min (x 0) (x 1)) ∧
      PrecPR (fun x : Fin 2 → ℕ => max (x 0) (x 1)) := by
  simp only [precPR_iff]
  have h0 := primrec_fin_apply (k := 2) 0
  have h1 := primrec_fin_apply (k := 2) 1
  have g0 := primrec_fin_apply (k := 1) 0
  have hsg : Primrec fun x : Fin 1 → ℕ => if x 0 = 0 then 0 else 1 :=
    (Primrec.nat_min.comp g0 (Primrec.const 1)).of_eq fun x => by
      split_ifs <;> omega
  refine ⟨Primrec.nat_add.comp h0 h1, Primrec.nat_mul.comp h0 h1, ?_, ?_,
    Primrec.nat_sub.comp g0 (Primrec.const 1), Primrec.nat_sub.comp h0 h1, hsg,
    Primrec.nat_sub.comp (Primrec.const 1) hsg,
    Primrec.nat_add.comp (Primrec.nat_sub.comp h0 h1) (Primrec.nat_sub.comp h1 h0),
    Primrec.nat_min.comp h0 h1, Primrec.nat_max.comp h0 h1⟩
  · have hm : Primrec₂ fun (x : Fin 2 → ℕ) (z : ℕ) => x 0 * z :=
      Primrec.nat_mul.comp (h0.comp Primrec.fst) Primrec.snd
    refine (Primrec.nat_iterate h1 (Primrec.const 1) hm).of_eq fun x => ?_
    generalize x 1 = y
    induction y with
    | zero => simp
    | succ y ih => simp only [Function.iterate_succ_apply', ih, pow_succ]; ring
  · have hf : Primrec (Nat.rec (motive := fun _ => ℕ) 1 fun k acc => (k + 1) * acc) :=
      Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
    refine (hf.comp g0).of_eq fun x => ?_
    generalize x 0 = n
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.factorial_succ, ← ih]

/-- A predicate `P ⊆ ℕ^k` is primitive recursive when its indicator function `χ_P` is
primitive recursive. -/
def PrecPRPred {k : ℕ} (P : (Fin k → ℕ) → Prop) : Prop :=
  open scoped Classical in PrecPR fun x => if P x then 1 else 0

/-- A primitive recursive predicate is `PrecPRPred`. The bounded minimization
`μ y ≤ z [P(x, y)]` is the least `y ≤ z` with `P(x, y)` if there is one, and `z + 1`
otherwise. -/
@[book "def:prec-bounded-minimization"]
noncomputable def precBMin {k : ℕ} (P : (Fin k → ℕ) → ℕ → Prop) (x : Fin k → ℕ) (z : ℕ) : ℕ :=
  open scoped Classical in if h : ∃ y, y ≤ z ∧ P x y then Nat.find h else z + 1

/-- A LOOP program: `zero i` is `R_i ← 0`, `succ i` is `R_i ← R_i + 1`, `copy i j` is
`R_i ← R_j`, and `loop i Q` is `LOOP R_i DO Q END`; `seq p q` runs `p` and then `q`, and `skip`
is the empty program, so that a list of instructions is a `seq` of them. A program computes `f`
when it ends with `f(x)` in `R_0` from `x` in `R_1, …, R_k` (`PrecLoop.Computes`). -/
@[book "def:prec-loop-program"]
inductive PrecLoop
  | zero (i : ℕ)
  | succ (i : ℕ)
  | copy (i j : ℕ)
  | loop (i : ℕ) (body : PrecLoop)
  | seq (p q : PrecLoop)
  | skip

/-- The run of a LOOP program on the registers. A loop reads `n = R_i` when it starts and runs its
body `n` times. -/
def PrecLoop.run : PrecLoop → (ℕ → ℕ) → ℕ → ℕ
  | zero i, R => Function.update R i 0
  | succ i, R => Function.update R i (R i + 1)
  | copy i j, R => Function.update R i (R j)
  | loop i Q, R => Q.run^[R i] R
  | seq p q, R => q.run (p.run R)
  | skip, R => R

/-- The program `Q` computes `f : ℕ^k → ℕ`. -/
def PrecLoop.Computes {k : ℕ} (Q : PrecLoop) (f : (Fin k → ℕ) → ℕ) : Prop :=
  ∀ x : Fin k → ℕ,
    Q.run (fun r => if h : 1 ≤ r ∧ r ≤ k then x ⟨r - 1, by omega⟩ else 0) 0 = f x

/-! ### The Ackermann-Péter function -/

/-- The Ackermann-Péter function, Mathlib's `ack`, with `A(0, n) = n + 1`,
`A(m + 1, 0) = A(m, 1)` and `A(m + 1, n + 1) = A(m, A(m + 1, n))`. -/
@[book "def:prec-ackermann"]
abbrev precAck : ℕ → ℕ → ℕ := ack

theorem precAck_eqns (m n : ℕ) :
    precAck 0 n = n + 1 ∧ precAck (m + 1) 0 = precAck m 1 ∧
      precAck (m + 1) (n + 1) = precAck m (precAck (m + 1) n) :=
  ⟨ack_zero n, ack_succ_zero m, ack_succ_succ m n⟩

/-- The Ackermann-Péter function is a total computable function (part 2).

Partial: Part 1, on the runs of the stack algorithm, is left out. -/
@[book "prop:prec-ackermann-computable"]
theorem prec_ackermann_computable : Computable₂ precAck := computable₂_ack

/-- Monotonicity: `A(m, n) > n`; `A(m, n + 1) > A(m, n)`; `A(m + 1, n) ≥ A(m, n + 1)`;
`A(m + 1, n) > A(m, n)` and `A(m, 0) ≥ m + 1`; `A(m₁, A(m₂, n)) < A(max(m₁, m₂) + 2, n)`; and so
`A(m, n) ≤ A(m', n')` for `m ≤ m'` and `n ≤ n'`. -/
@[book "prop:prec-ackermann-monotone"]
theorem prec_ackermann_monotone (m n : ℕ) :
    n < precAck m n ∧ precAck m n < precAck m (n + 1) ∧ precAck m (n + 1) ≤ precAck (m + 1) n ∧
      precAck m n < precAck (m + 1) n ∧ m + 1 ≤ precAck m 0 ∧
      (∀ m₁ m₂, precAck m₁ (precAck m₂ n) < precAck (max m₁ m₂ + 2) n) ∧
      ∀ m' n', m ≤ m' → n ≤ n' → precAck m n ≤ precAck m' n' :=
  ⟨lt_ack_right m n, ack_strictMono_right m (Nat.lt_succ_self n),
    ack_succ_right_le_ack_succ_left m n, ack_strictMono_left n (Nat.lt_succ_self m),
    lt_ack_left m 0, fun m₁ m₂ => ack_ack_lt_ack_max_add_two m₁ m₂ n,
    fun _ _ hm hn => ack_le_ack hm hn⟩

/-- The Ackermann-Péter function is not primitive recursive: neither `n ↦ A(n, n)` nor `A` is.
Both are total and computable. -/
@[book "thm:prec-ackermann-not-pr"]
theorem prec_ackermann_not_pr :
    ¬ PrecPR (fun x : Fin 1 → ℕ => precAck (x 0) (x 0)) ∧
      ¬ PrecPR (fun x : Fin 2 → ℕ => precAck (x 0) (x 1)) ∧
      Computable (fun n => precAck n n) ∧ Computable₂ precAck := by
  refine ⟨fun h => ?_, fun h => ?_, computable₂_ack.comp Computable.id Computable.id,
    computable₂_ack⟩
  · rw [precPR_iff] at h
    have hv : Primrec fun n : ℕ => (List.Vector.ofFn fun _ : Fin 1 => n).get :=
      Primrec.vector_get'.comp (Primrec.vector_ofFn (f := fun _ (n : ℕ) => n)
        fun _ => Primrec.id)
    exact not_primrec_ack_self ((h.comp hv).of_eq fun n => by simp)
  · rw [precPR_iff] at h
    have hv : Primrec fun p : ℕ × ℕ => (List.Vector.ofFn ![p.1, p.2]).get := by
      refine Primrec.vector_get'.comp
        (Primrec.vector_ofFn (f := fun i (p : ℕ × ℕ) => ![p.1, p.2] i) fun i => ?_)
      fin_cases i
      · exact Primrec.fst
      · exact Primrec.snd
    exact not_primrec₂_ack ((h.comp hv).of_eq fun p => by simp)

end Math3.F5
