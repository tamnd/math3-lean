/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Card
import Math3.Core

/-!
# D12 Chapter 11: P, NP and reductions

This module states and proves results of Chapter 11 of the volume D12.

* Decision problems, encodings, and polynomially related encodings.
* The one-tape Turing machine of the book.
* The classes P, NP and coNP, verifiers, and polynomial-time reductions.
* NP-hard and NP-complete problems.
* The reductions between independent sets, cliques and vertex covers, for the graphs.

Polynomial time is the time of Mathlib's machines with several stacks,
`Turing.TM2ComputableInPolyTime`. Mathlib has no composition of these machines yet, so the
results that compose two machines are not stated.

Not stated here: encodings do not change polynomial time, P is in NP, NP is in EXP, the
reductions compose, P and NP are closed under reductions, Hamiltonian paths and cycles, parts
1 and 2 of the theorem on one NP-complete problem in P, and search reduces to decision.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D12

/-! ### Problems and encodings -/

/-- A **decision problem** is a set `L ⊆ {0, 1}^*`. A string `x` is a yes instance of `L` if
`x ∈ L`, and a no instance otherwise. An algorithm decides `L` if it stops on every input `x`
and outputs 1 when `x ∈ L` and 0 when `x ∉ L`.

In Lean: a string is a list of booleans. -/
@[book "def:npc-decision-problem"]
abbrev NpcProblem := Set (List Bool)

/-- The function `f` gives the answers of the decision problem `L`. -/
@[book "def:npc-decision-problem"]
def NpcDecides (f : List Bool → Bool) (L : NpcProblem) : Prop :=
  ∀ x, f x = true ↔ x ∈ L

/-- An **encoding** of a set `I` of instances is a one-to-one map `e : I → {0, 1}^*`. The
size of an instance `i` under `e` is `|e(i)|`. The problem of `I` under `e` is the set of the
strings `e(i)` for the yes instances `i`. -/
@[book "def:npc-encoding"]
structure NpcEncoding (I : Type*) where
  /-- The code of an instance. -/
  encode : I → List Bool
  /-- Different instances have different codes. -/
  injective : Function.Injective encode

namespace NpcEncoding

variable {I : Type*}

/-- The size of an instance under an encoding. -/
def size (e : NpcEncoding I) (i : I) : ℕ := (e.encode i).length

/-- The problem of the yes instances `Y` under the encoding `e`. -/
def problem (e : NpcEncoding I) (Y : Set I) : NpcProblem := e.encode '' Y

end NpcEncoding

/-- A function on strings that a machine computes in polynomial time. -/
def NpcPolyTime (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (fun w : List Bool => w) (fun w => w) f)

/-- Two encodings `e` and `e'` of `I` are polynomially related if there are algorithms that
compute `e'(i)` from `e(i)` and `e(i)` from `e'(i)` in time polynomial in the length of their
input. -/
@[book "def:npc-related"]
def NpcRelated {I : Type*} (e e' : NpcEncoding I) : Prop :=
  ∃ f g : List Bool → List Bool, NpcPolyTime f ∧ NpcPolyTime g ∧
    ∀ i, f (e.encode i) = e'.encode i ∧ g (e'.encode i) = e.encode i

/-! ### Turing machines -/

/-- A **Turing machine** `M` has a finite set `Q` of states and a finite tape alphabet `Γ` that
contains `0`, `1` and the blank `⊔`. The set `Q` contains a start state `q₀`, an accepting
state `q_acc` and a rejecting state `q_rej`. The machine has a transition function
`δ : (Q \ {q_acc, q_rej}) × Γ → Q × Γ × {L, R}`. The tape is a row of cells `0, 1, 2, ...`.
At the start the input `x` is in the cells `0, ..., |x| - 1`, all other cells hold `⊔`, the
head is at cell 0 and the state is `q₀`. In a step with `δ(q, a) = (q', b, D)`, where `a` is
the symbol under the head, the machine writes `b`, moves the head one cell left or right, and
enters `q'`. A move left at cell 0 keeps the head at cell 0. The machine halts when it enters
`q_acc` or `q_rej`, and it accepts `x` in the first case.

In Lean: `δ` is defined on all states, and its values on the halting states are not used. The
direction is `true` for a move right. -/
@[book "def:npc-turing-machine"]
structure NpcTM where
  /-- The states. -/
  Q : Type
  /-- The tape alphabet. -/
  Γ : Type
  [finQ : Finite Q]
  [finΓ : Finite Γ]
  [decQ : DecidableEq Q]
  /-- The symbol `0`. -/
  zero : Γ
  /-- The symbol `1`. -/
  one : Γ
  /-- The blank. -/
  blank : Γ
  zero_ne_one : zero ≠ one
  blank_ne_zero : blank ≠ zero
  blank_ne_one : blank ≠ one
  /-- The start state. -/
  q₀ : Q
  /-- The accepting state. -/
  qAcc : Q
  /-- The rejecting state. -/
  qRej : Q
  acc_ne_rej : qAcc ≠ qRej
  /-- The transition function; the direction is `true` for a move right. -/
  δ : Q → Γ → Q × Γ × Bool

attribute [instance] NpcTM.decQ

namespace NpcTM

/-- A configuration: the state, the tape and the cell of the head. -/
structure Cfg (M : NpcTM) where
  /-- The state. -/
  state : M.Q
  /-- The contents of the cells. -/
  tape : ℕ → M.Γ
  /-- The cell of the head. -/
  head : ℕ

/-- The symbol of a cell of the start tape. -/
def inputSym (M : NpcTM) (x : List Bool) (i : ℕ) : M.Γ :=
  match x[i]? with
  | some true => M.one
  | some false => M.zero
  | none => M.blank

/-- The start configuration on the input `x`. -/
def init (M : NpcTM) (x : List Bool) : M.Cfg := ⟨M.q₀, M.inputSym x, 0⟩

/-- A state is halting if it is `q_acc` or `q_rej`. -/
def IsHalting (M : NpcTM) (q : M.Q) : Prop := q = M.qAcc ∨ q = M.qRej

instance (M : NpcTM) (q : M.Q) : Decidable (M.IsHalting q) := by
  unfold IsHalting
  infer_instance

/-- One step of the machine. A halting configuration does not change. -/
@[book "def:npc-turing-machine"]
def step (M : NpcTM) (c : M.Cfg) : M.Cfg :=
  if M.IsHalting c.state then c
  else
    let t := M.δ c.state (c.tape c.head)
    ⟨t.1, Function.update c.tape c.head t.2.1, if t.2.2 then c.head + 1 else c.head - 1⟩

/-- The configuration after `n` steps, or the last one if the machine halts before. -/
def run (M : NpcTM) (x : List Bool) (n : ℕ) : M.Cfg := M.step^[n] (M.init x)

/-- The machine accepts `x`. -/
@[book "def:npc-turing-machine"]
def Accepts (M : NpcTM) (x : List Bool) : Prop := ∃ n, (M.run x n).state = M.qAcc

end NpcTM

/-! ### The classes P, NP and coNP -/

/-- A machine runs in **polynomial time** if `t_M(n) = O(n^k)` for a constant `k`. The
**class P** is the set of the decision problems that some Turing machine decides in polynomial
time.

In Lean: the machine is one of Mathlib's machines with several stacks, which computes the
answer in a number of steps bounded by a polynomial in the length of the input. -/
@[book "def:npc-class-p"]
def NpcInP (L : NpcProblem) : Prop :=
  ∃ f : List Bool → Bool, NpcDecides f L ∧
    Nonempty (Turing.TM2ComputableInPolyTime (fun w : List Bool => w) (fun b : Bool => [b]) f)

/-- The code of a pair of strings, with a separator between them. -/
def npcPairEnc (p : List Bool × List Bool) : List (Option Bool) :=
  p.1.map some ++ none :: p.2.map some

/-- A **verifier** for a decision problem `L` is an algorithm `V` with two inputs, together
with a polynomial `p`, such that `V` runs in time polynomial in `|x|` and, for all `x`,
`x ∈ L` if and only if there is `y ∈ {0, 1}^*` with `|y| ≤ p(|x|)` and `V(x, y) = 1`. A string
`y` with `V(x, y) = 1` is a certificate for `x`.

In Lean: the time of `V` is bounded by a polynomial in the length of the pair `(x, y)`. -/
@[book "def:npc-verifier"]
def NpcIsVerifier (L : NpcProblem) (V : List Bool × List Bool → Bool) (p : Polynomial ℕ) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime npcPairEnc (fun b : Bool => [b]) V) ∧
    ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ V (x, y) = true

/-- The **class NP** is the set of the decision problems that have a verifier. -/
@[book "def:npc-class-np"]
def NpcInNP (L : NpcProblem) : Prop := ∃ V p, NpcIsVerifier L V p

/-- The **class coNP** is the set of the decision problems `L` such that `L̄ ∈ NP`. -/
@[book "def:npc-class-conp"]
def NpcInCoNP (L : NpcProblem) : Prop := NpcInNP Lᶜ

/-! ### Reductions -/

/-- A **polynomial-time reduction** from a decision problem `A` to a decision problem `B` is a
function `f : {0, 1}^* → {0, 1}^*` that a machine computes in polynomial time, such that for
all `x`, `x ∈ A ↔ f(x) ∈ B`. If one exists, write `A ≤_p B`. -/
@[book "def:npc-reduction"]
def NpcReduces (A B : NpcProblem) : Prop :=
  ∃ f : List Bool → List Bool, NpcPolyTime f ∧ ∀ x, x ∈ A ↔ f x ∈ B

/-- A decision problem `B` is **NP-hard** if `A ≤_p B` for every `A ∈ NP`. -/
@[book "def:npc-complete"]
def NpcHard (B : NpcProblem) : Prop := ∀ A, NpcInNP A → NpcReduces A B

/-- A decision problem is **NP-complete** if it is NP-hard and it is in NP. -/
@[book "def:npc-complete"]
def NpcComplete (B : NpcProblem) : Prop := NpcHard B ∧ NpcInNP B

/-- Let `B` be NP-complete.

1. If `B ∈ P`, then `P = NP`.
2. If `B ≤_p C` and `C ∈ NP`, then `C` is NP-complete.
3. Any two NP-complete problems reduce to each other.

In Lean: part 3. Parts 1 and 2 compose two machines and are not stated. -/
@[book "thm:npc-complete-in-p"]
theorem npc_complete_in_p {A B : NpcProblem} (hA : NpcComplete A) (hB : NpcComplete B) :
    NpcReduces A B ∧ NpcReduces B A :=
  ⟨hB.1 A hA.2, hA.1 B hB.2⟩

/-! ### Independent sets, cliques and vertex covers -/

/-- The map `(G, k) ↦ (Ḡ, k)` is a polynomial-time reduction from INDEPENDENT-SET to CLIQUE,
and also from CLIQUE to INDEPENDENT-SET.

In Lean: the graph part. `G` has an independent set of `k` vertices exactly when `Ḡ` has a
clique of `k` vertices, and `G` has a clique of `k` vertices exactly when `Ḡ` has an
independent set of `k` vertices. The time of the map is not stated. -/
@[book "prop:npc-independent-clique"]
theorem npc_independent_clique {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    ((∃ s, G.IsNIndepSet k s) ↔ ∃ s, Gᶜ.IsNClique k s) ∧
      ((∃ s, G.IsNClique k s) ↔ ∃ s, Gᶜ.IsNIndepSet k s) := by
  constructor
  · simp only [SimpleGraph.isNClique_compl]
  · simp only [SimpleGraph.isNIndepSet_compl]

/-- A set `S` of vertices of `G` is independent if and only if `V \ S` is a vertex cover. So
`(G, k) ↦ (G, n - k)` is a polynomial-time reduction from INDEPENDENT-SET to VERTEX-COVER, and
back, where `n` is the number of vertices.

In Lean: the first sentence, and that `G` has an independent set of `k ≤ n` vertices exactly
when it has a vertex cover of `n - k` vertices. The time of the map is not stated. -/
@[book "prop:npc-cover-independent"]
theorem npc_cover_independent {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (∀ s : Finset V, G.IsIndepSet (s : Set V) ↔ G.IsVertexCover ((sᶜ : Finset V) : Set V)) ∧
      ∀ k ≤ Fintype.card V, (∃ s, G.IsNIndepSet k s) ↔
        ∃ c : Finset V, c.card = Fintype.card V - k ∧ G.IsVertexCover (c : Set V) := by
  refine ⟨fun s => ?_, fun k hk => ⟨?_, ?_⟩⟩
  · rw [Finset.coe_compl, SimpleGraph.isVertexCover_compl]
  · rintro ⟨s, hs⟩
    refine ⟨sᶜ, by rw [Finset.card_compl, hs.card_eq], ?_⟩
    rw [Finset.coe_compl, SimpleGraph.isVertexCover_compl]
    exact hs.isIndepSet
  · rintro ⟨c, hc, hcov⟩
    refine ⟨cᶜ, ⟨?_, ?_⟩⟩
    · rw [Finset.coe_compl, SimpleGraph.isIndepSet_compl_iff_isVertexCover]
      exact hcov
    · rw [Finset.card_compl, hc]
      omega

end Math3.D12
