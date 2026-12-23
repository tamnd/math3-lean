/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Logic.Function.Basic
import Math3.Core

/-!
# F5 Chapter 2: Turing machines

The definitions of Chapter 2 of F5 Computability. A machine `TurmMachine Γ Q` has a blank, a
start state and a partial transition function `δ : Q → Γ → Option (Γ × TurmDir × Q)`. The tape
is a function `ℤ → Γ`, so a configuration `TurmConfig Γ Q` is a state, a tape and the cell under
the head. The run `M.run c t` is the configuration after `t` steps, or `none` when the run has
halted before. Mathlib has its own machines `Turing.TM0`, whose steps write or move but not
both, so this chapter keeps the machines of the book.

These statements are not stated here: `prop:turm-binary-successor`, `prop:turm-palindromes`,
`thm:turm-one-way`, `prop:turm-two-symbols`, `thm:turm-multitape`, `thm:turm-simulates-regm`,
`thm:turm-regm-simulates`, `thm:turm-equivalence`, `prop:turm-two-counters` and
`prop:turm-automaton`. They have a reason in the handbook.
-/

namespace Math3.F5

/-- The two moves of the head of a Turing machine: one cell left, or one cell right. -/
inductive TurmDir
  | L
  | R
  deriving DecidableEq

/-- A Turing machine with the tape alphabet `Γ` and the states `Q`: a blank `⊔ ∈ Γ`, a start
state `q_0 ∈ Q` and a partial transition function `δ : Q × Γ ⇀ Γ × {L, R} × Q`, here a function
to `Option`. The book asks `Γ` and `Q` to be finite; `TurmComputable` asks it. -/
@[book "def:turm-machine"]
structure TurmMachine (Γ Q : Type*) where
  /-- The blank `⊔`. -/
  blank : Γ
  /-- The start state `q_0`. -/
  start : Q
  /-- The transition function `δ`; `none` where it is undefined. -/
  delta : Q → Γ → Option (Γ × TurmDir × Q)

/-- A configuration `(q, τ, i)` of a Turing machine: the state, the tape and the cell under the
head. -/
@[book "def:turm-configuration"]
structure TurmConfig (Γ Q : Type*) where
  /-- The state `q`. -/
  state : Q
  /-- The tape `τ`, a symbol in each cell `i ∈ ℤ`. -/
  tape : ℤ → Γ
  /-- The cell `i` under the head. -/
  head : ℤ

namespace TurmMachine

variable {Γ Q : Type*} (M : TurmMachine Γ Q)

/-- One step: if `δ(q, τ(i)) = (b, D, p)`, write `b` in the cell `i`, move the head to `i ± 1`
and enter `p`; `none` when the configuration is halting. -/
@[book "def:turm-configuration"]
def step (c : TurmConfig Γ Q) : Option (TurmConfig Γ Q) :=
  (M.delta c.state (c.tape c.head)).map fun r =>
    ⟨r.2.2, Function.update c.tape c.head r.1,
      match r.2.1 with
      | .L => c.head - 1
      | .R => c.head + 1⟩

/-- A configuration is halting if `δ(q, τ(i))` is undefined. -/
@[book "def:turm-configuration"]
def IsHalting (c : TurmConfig Γ Q) : Prop :=
  M.delta c.state (c.tape c.head) = none

/-- The configuration after `t` steps from `c`, or `none` if the run has halted before. -/
@[book "def:turm-configuration"]
def run (c : TurmConfig Γ Q) : ℕ → Option (TurmConfig Γ Q)
  | 0 => some c
  | t + 1 => (run c t).bind M.step

/-- The start configuration `(q_0, τ_w, 0)` on the word `w`: `τ_w(j) = a_j` for `0 ≤ j < n`, and
the blank elsewhere. -/
@[book "def:turm-configuration"]
def init (w : List Γ) : TurmConfig Γ Q where
  state := M.start
  tape j := if h : 0 ≤ j ∧ j.toNat < w.length then w[j.toNat]'h.2 else M.blank
  head := 0

/-- The run from `c` halts after `t` steps, with the halting configuration `d`. -/
@[book "def:turm-configuration"]
def HaltsWith (c : TurmConfig Γ Q) (t : ℕ) (d : TurmConfig Γ Q) : Prop :=
  M.run c t = some d ∧ M.IsHalting d

/-- The run on the word `w` halts after `t` steps, and then `w'` is on the tape from the head to
the first blank on its right, and every other cell is blank. -/
def HaltsWithOutput (w : List Γ) (t : ℕ) (w' : List Γ) : Prop :=
  ∃ d, M.HaltsWith (M.init w) t d ∧ (∀ a ∈ w', a ≠ M.blank) ∧
    ∀ i : ℤ, d.tape i =
      if h : d.head ≤ i ∧ (i - d.head).toNat < w'.length then w'[(i - d.head).toNat]'h.2
      else M.blank

/-- The machine computes `g : Σ^* ⇀ Σ^*`: its run on `w` halts exactly when `g(w) ↓`, and then
with `g(w)` from the head to the first blank and every other cell blank. -/
@[book "def:turm-computable"]
def ComputesWord (g : List Γ →. List Γ) : Prop :=
  ∀ w, ((∃ t d, M.HaltsWith (M.init w) t d) ↔ (g w).Dom) ∧
    ∀ w' ∈ g w, ∃ t, M.HaltsWithOutput w t w'

/-- The input word `1^{x_1} ⊔ 1^{x_2} ⊔ ⋯ ⊔ 1^{x_k}`, with the symbol `one` for `1`. -/
def unaryInput {k : ℕ} (one : Γ) (x : Fin k → ℕ) : List Γ :=
  List.intercalate [M.blank] (List.ofFn fun i => List.replicate (x i) one)

/-- The machine, with the symbol `one` for `1`, computes `f : ℕ^k ⇀ ℕ`: its run on
`1^{x_1} ⊔ ⋯ ⊔ 1^{x_k}` halts exactly when `f(x) ↓`, and then with `1^{f(x)}` from the head to the
first blank on its right and every other cell blank. -/
@[book "def:turm-computable"]
def Computes {k : ℕ} (one : Γ) (f : (Fin k → ℕ) →. ℕ) : Prop :=
  ∀ x, ((∃ t d, M.HaltsWith (M.init (M.unaryInput one x)) t d) ↔ (f x).Dom) ∧
    ∀ y ∈ f x, ∃ t, M.HaltsWithOutput (M.unaryInput one x) t (List.replicate y one)

end TurmMachine

/-- A partial function `f : ℕ^k ⇀ ℕ` is Turing computable if some Turing machine with a finite
alphabet, finitely many states and an input symbol `1 ≠ ⊔` computes it. -/
@[book "def:turm-computable"]
def TurmComputable {k : ℕ} (f : (Fin k → ℕ) →. ℕ) : Prop :=
  ∃ (Γ Q : Type) (M : TurmMachine Γ Q) (one : Γ), Finite Γ ∧ Finite Q ∧ one ≠ M.blank ∧
    M.Computes one f

/-- The three moves of a head of a machine with several tapes: left, right, or stay. -/
inductive TurmMove
  | L
  | R
  | S
  deriving DecidableEq

/-- A Turing machine with `k` tapes: `δ : Q × Γ^k ⇀ Γ^k × {L, R, S}^k × Q`. -/
@[book "def:turm-multitape"]
structure TurmMultiMachine (Γ Q : Type*) (k : ℕ) where
  /-- The blank `⊔`. -/
  blank : Γ
  /-- The start state `q_0`. -/
  start : Q
  /-- The transition function `δ`; `none` where it is undefined. -/
  delta : Q → (Fin k → Γ) → Option ((Fin k → Γ) × (Fin k → TurmMove) × Q)

/-- A configuration of a machine with `k` tapes: the state, the tapes and the heads. -/
@[book "def:turm-multitape"]
structure TurmMultiConfig (Γ Q : Type*) (k : ℕ) where
  /-- The state. -/
  state : Q
  /-- The tapes. -/
  tape : Fin k → ℤ → Γ
  /-- The cells under the heads. -/
  head : Fin k → ℤ

namespace TurmMultiMachine

variable {Γ Q : Type*} {k : ℕ} (M : TurmMultiMachine Γ Q k)

/-- The new position of a head after the move `m`. -/
def moveHead (m : TurmMove) (i : ℤ) : ℤ :=
  match m with
  | .L => i - 1
  | .R => i + 1
  | .S => i

/-- One step: read the `k` symbols under the heads, write a symbol under each head, move each
head, and change the state; `none` when `δ` is undefined. -/
@[book "def:turm-multitape"]
def step (c : TurmMultiConfig Γ Q k) : Option (TurmMultiConfig Γ Q k) :=
  (M.delta c.state fun j => c.tape j (c.head j)).map fun r =>
    ⟨r.2.2, fun j => Function.update (c.tape j) (c.head j) (r.1 j),
      fun j => moveHead (r.2.1 j) (c.head j)⟩

/-- The configuration after `t` steps, or `none` if the run has halted before. -/
def run (c : TurmMultiConfig Γ Q k) : ℕ → Option (TurmMultiConfig Γ Q k)
  | 0 => some c
  | t + 1 => (run c t).bind M.step

/-- The start configuration: the word `w` on tape `1` from cell `0`, the other tapes blank, all
heads on cell `0`. -/
def init (hk : 0 < k) (w : List Γ) : TurmMultiConfig Γ Q k where
  state := M.start
  tape j i :=
    if j = ⟨0, hk⟩ then (if h : 0 ≤ i ∧ i.toNat < w.length then w[i.toNat]'h.2 else M.blank)
    else M.blank
  head _ := 0

/-- The machine computes `f : ℕ^n ⇀ ℕ`: the input `1^{x_1} ⊔ ⋯ ⊔ 1^{x_n}` is on tape `1`, the run
halts exactly when `f(x) ↓`, and then tape `1` holds `1^{f(x)}` from its head to the first blank
and is blank elsewhere; the other tapes may hold anything. -/
@[book "def:turm-multitape"]
def Computes (hk : 0 < k) {n : ℕ} (one : Γ) (f : (Fin n → ℕ) →. ℕ) : Prop :=
  ∀ x, let w := List.intercalate [M.blank] (List.ofFn fun i => List.replicate (x i) one)
    ((∃ t d, M.run (M.init hk w) t = some d ∧ M.step d = none) ↔ (f x).Dom) ∧
    ∀ y ∈ f x, ∃ t d, M.run (M.init hk w) t = some d ∧ M.step d = none ∧
      ∀ i : ℤ, d.tape ⟨0, hk⟩ i =
        if d.head ⟨0, hk⟩ ≤ i ∧ i < d.head ⟨0, hk⟩ + y then one else M.blank

end TurmMultiMachine

/-- The blank tape: the start configuration on the empty word. -/
def turmBlankStart {Q : Type*} (M : TurmMachine Bool Q) : TurmConfig Bool Q := M.init []

/-- The machines with `n` states `0, …, n - 1`, the start `0` (the book's `A`), and the tape
alphabet `{⊔, 1}`, read as `Bool` with `false` the blank. -/
abbrev TurmBusyMachine (n : ℕ) : Type := {M : TurmMachine Bool (Fin n) // M.start.val = 0 ∧
  M.blank = false}

/-- The busy beaver function `Σ(n)`: the largest number of `1`s left on the tape at the halt, among
the machines with `n` states that halt when started on the blank tape. -/
@[book "def:turm-busy-beaver"]
noncomputable def turmBusyBeaver (n : ℕ) : ℕ :=
  sSup {m | ∃ (M : TurmBusyMachine n) (t : ℕ) (d : TurmConfig Bool (Fin n)),
    M.1.HaltsWith (turmBlankStart M.1) t d ∧ m = {i : ℤ | d.tape i = true}.ncard}

/-- The function `S(n)`: the largest number of steps before the halt, among the machines with `n`
states that halt when started on the blank tape. -/
@[book "def:turm-busy-beaver"]
noncomputable def turmBusySteps (n : ℕ) : ℕ :=
  sSup {t | ∃ (M : TurmBusyMachine n) (d : TurmConfig Bool (Fin n)),
    M.1.HaltsWith (turmBlankStart M.1) t d}

end Math3.F5
