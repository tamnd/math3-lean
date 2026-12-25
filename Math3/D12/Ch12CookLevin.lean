/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Math3.D12.Ch11NpReductions

/-!
# D12 Chapter 12: the theorem of Cook and Levin

This module states and proves results of Chapter 12 of the volume D12.

* CNF formulas, satisfiability, CNF-SAT and 3-SAT.
* The tableau of a Turing machine and the windows of a tableau.
* The graph of a formula, and the reduction from satisfiability to independent sets.
* The "or" gadget of the reduction from 3-SAT to colourings.

Not stated here: CNF-SAT is in NP, the windows fix the next row, the theorem of Cook and Levin,
3-SAT is NP-complete, 2-SAT is in P, clique and vertex cover are NP-complete, colourings,
detours and Hamiltonian cycles, the removal of directions, the travelling salesman
problem, subset sum, knapsack and partition.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D12

/-! ### Formulas -/

/-- A literal: a variable, numbered from 0, and a flag for negation. -/
structure CklLit where
  /-- The variable. -/
  var : ℕ
  /-- The literal is `¬ x_var` when this flag is `true`. -/
  neg : Bool
deriving DecidableEq

/-- A clause is a list of literals. -/
abbrev CklClause := List CklLit

/-- A CNF formula is a list of clauses. -/
abbrev CklCnf := List CklClause

/-- The value of a literal under an assignment. -/
def CklLit.eval (x : ℕ → Bool) (l : CklLit) : Bool := x l.var != l.neg

/-- An assignment satisfies a formula if it makes a literal of each clause true. -/
def CklSatisfies (x : ℕ → Bool) (φ : CklCnf) : Prop := ∀ C ∈ φ, ∃ l ∈ C, l.eval x = true

/-- A formula is satisfiable if some assignment satisfies it. -/
def CklSatisfiable (φ : CklCnf) : Prop := ∃ x, CklSatisfies x φ

/-- **CNF-SAT** is the decision problem: given a formula `φ` in conjunctive normal form, is
there an assignment that satisfies `φ`? A formula with such an assignment is satisfiable.

In Lean: the set of the satisfiable formulas. The code of a formula as a string is not
fixed. -/
@[book "def:ckl-cnf-sat"]
def cklCnfSat : Set CklCnf := {φ | CklSatisfiable φ}

/-- Each clause of `φ` has exactly three literals, on three different variables. -/
def CklIs3Cnf (φ : CklCnf) : Prop := ∀ C ∈ φ, C.length = 3 ∧ (C.map CklLit.var).Nodup

/-- **3-SAT** is the restriction of CNF-SAT to formulas in which each clause has exactly three
literals, on three different variables. -/
@[book "def:ckl-three-sat"]
def cklThreeSat : Set CklCnf := {φ | CklIs3Cnf φ ∧ CklSatisfiable φ}

/-! ### Tableaux and windows -/

/-- The content of a cell of a tableau: a tape symbol, or a state and a tape symbol for the
cell of the head. -/
abbrev CklCell (M : NpcTM) := M.Γ ⊕ M.Q × M.Γ

/-- The row of a configuration. -/
def cklRow {M : NpcTM} (c : M.Cfg) (j : ℕ) : CklCell M :=
  if c.head = j then Sum.inr (c.state, c.tape j) else Sum.inl (c.tape j)

/-- Let `M` be a one-tape Turing machine, `w` an input and `T ≥ |w|` the number of steps. The
**tableau** of `M` on `w` for `T` steps is the table with rows `0, ..., T` and cells
`0, ..., T` in each row. Row `i` is the configuration of `M` after `i` steps, or the last
configuration if `M` halts after fewer than `i` steps. -/
@[book "def:ckl-tableau"]
def cklTableau (M : NpcTM) (w : List Bool) (T : ℕ) (i j : Fin (T + 1)) : CklCell M :=
  cklRow (M.run w i) j

/-- The head moves into a cell from the cell `a` on its left. -/
def CklEntersFromLeft {M : NpcTM} : Option (CklCell M) → Option M.Q
  | some (Sum.inr (r, s)) =>
    if M.IsHalting r then none else if (M.δ r s).2.2 then some (M.δ r s).1 else none
  | _ => none

/-- The head moves into a cell from the cell `c` on its right. -/
def CklEntersFromRight {M : NpcTM} : Option (CklCell M) → Option M.Q
  | some (Sum.inr (r, s)) =>
    if M.IsHalting r then none else if (M.δ r s).2.2 then none else some (M.δ r s).1
  | _ => none

/-- The rule `ν(a, b, c)` for the cell `j` of the next row, where `a` and `c` are left out
when their cells are outside the tableau. -/
def cklNu {M : NpcTM} (j : ℕ) (a : Option (CklCell M)) (b : CklCell M)
    (c : Option (CklCell M)) : CklCell M :=
  match b with
  | Sum.inr (r, s) =>
    if M.IsHalting r then b
    else if j = 0 ∧ (M.δ r s).2.2 = false then Sum.inr ((M.δ r s).1, (M.δ r s).2.1)
    else Sum.inl (M.δ r s).2.1
  | Sum.inl s =>
    match CklEntersFromLeft a, CklEntersFromRight c with
    | some r', _ => Sum.inr (r', s)
    | none, some r' => Sum.inr (r', s)
    | none, none => Sum.inl s

/-- For a cell `j` of row `i + 1`, the **window** is the cells `j - 1`, `j`, `j + 1` of row
`i`, with contents `a`, `b`, `c`, together with cell `j` of row `i + 1`. A cell outside
`0, ..., T` is left out. The window is legal if cell `j` of row `i + 1` holds `ν(a, b, c)`,
where `ν` is the following rule:

1. if `b = (r, s)` with `r` a halting state, then `ν = b`;
2. if `b = (r, s)` and `δ(r, s) = (r', s', D)`, then `ν = (r', s')` when the head cannot move,
   at cell 0 with `D = L`; otherwise `ν = s'`;
3. if `b` is a tape symbol, `ν = (r', b)` when the head moves into cell `j`, which means
   `a = (r, s)` with `δ(r, s)` moving right, or `c = (r, s)` with `δ(r, s)` moving left;
   otherwise `ν = b`.

In Lean: `row` is row `i` and `row'` is row `i + 1`. -/
@[book "def:ckl-window"]
def CklWindowLegal {M : NpcTM} {T : ℕ} (row row' : Fin (T + 1) → CklCell M)
    (j : Fin (T + 1)) : Prop :=
  row' j = cklNu j.val
    (if 1 ≤ j.val then some (row ⟨j.val - 1, by have := j.isLt; omega⟩) else none) (row j)
    (if h : j.val + 1 ≤ T then some (row ⟨j.val + 1, by omega⟩) else none)

/-! ### Independent sets -/

/-- The vertices of the graph `G_φ`: one for each literal of each clause. -/
abbrev CklVertex (φ : CklCnf) := Σ j : Fin φ.length, Fin (φ[j.1]'j.2).length

/-- The literal of a vertex of `G_φ`. -/
def cklLitOf {φ : CklCnf} (v : CklVertex φ) : CklLit := (φ[v.1.1]'v.1.2)[v.2.1]'v.2.2

/-- The graph `G_φ`: two vertices are joined when they lie in the same clause, or when their
literals are opposite. -/
def cklGraph (φ : CklCnf) : SimpleGraph (CklVertex φ) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨
    ((cklLitOf u).var = (cklLitOf v).var ∧ (cklLitOf u).neg ≠ (cklLitOf v).neg))
  symm := ⟨fun u v ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨h1.symm, Ne.symm h2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem cklLit_eval_eq {x : ℕ → Bool} {l l' : CklLit} (h : l.eval x = true)
    (h' : l'.eval x = true) (hv : l.var = l'.var) : l.neg = l'.neg := by
  unfold CklLit.eval at h h'
  rw [hv] at h
  revert h h'
  cases x l'.var <;> cases l.neg <;> cases l'.neg <;> decide

/-- `φ` is satisfiable if and only if `G_φ` has an independent set of `m` vertices. So
INDEPENDENT-SET is NP-complete.

In Lean: the first sentence, for any CNF formula with `m` clauses.

Partial: The second sentence, that INDEPENDENT-SET is NP-complete, is left out. -/
theorem ckl_independent_set (φ : CklCnf) :
    CklSatisfiable φ ↔ ∃ S, (cklGraph φ).IsNIndepSet φ.length S := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    have hpick : ∀ j : Fin φ.length, ∃ i : Fin (φ[j.1]'j.2).length,
        (cklLitOf ⟨j, i⟩).eval x = true := by
      intro j
      obtain ⟨l, hl, hle⟩ := hx (φ[j.1]'j.2) (List.getElem_mem ..)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      exact ⟨⟨i, hi⟩, hle⟩
    choose f hf using hpick
    let g : Fin φ.length → CklVertex φ := fun j => ⟨j, f j⟩
    have hg : Function.Injective g := fun a b h => congrArg Sigma.fst h
    refine ⟨Finset.univ.image g, ?_, ?_⟩
    · intro u hu v hv hne hadj
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      rcases hadj.2 with h | ⟨h1, h2⟩
      · exact hadj.1 (by rw [show a = b from h])
      · exact h2 (cklLit_eval_eq (hf a) (hf b) h1)
    · rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨S, hS⟩
    have hinj : Set.InjOn (fun v : CklVertex φ => v.1) (S : Set (CklVertex φ)) := by
      intro u hu v hv h
      by_contra hne
      exact hS.isIndepSet hu hv hne ⟨hne, Or.inl h⟩
    have hsurj : ∀ j : Fin φ.length, ∃ v ∈ S, v.1 = j := by
      have himg : S.image (fun v : CklVertex φ => v.1) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injOn hinj, hS.card_eq, Fintype.card_fin]
      intro j
      have hj : j ∈ S.image (fun v : CklVertex φ => v.1) := by
        rw [himg]
        exact Finset.mem_univ j
      exact Finset.mem_image.1 hj
    let x : ℕ → Bool := fun n => decide (∃ v ∈ S, cklLitOf v = ⟨n, false⟩)
    refine ⟨x, fun C hC => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
    obtain ⟨v, hvS, hvj⟩ := hsurj ⟨j, hj⟩
    have hmem : cklLitOf v ∈ φ[j] := by
      obtain ⟨⟨j', hj'⟩, i⟩ := v
      obtain rfl : j' = j := congrArg Fin.val hvj
      exact List.getElem_mem ..
    refine ⟨cklLitOf v, hmem, ?_⟩
    rcases hlit : cklLitOf v with ⟨n, b⟩
    unfold CklLit.eval
    cases b with
    | false =>
      have : x n = true := decide_eq_true ⟨v, hvS, hlit⟩
      simp [this]
    | true =>
      have : x n = false := by
        apply decide_eq_false
        rintro ⟨w, hwS, hw⟩
        have hne : w ≠ v := by
          rintro rfl
          rw [hw] at hlit
          cases hlit
        refine hS.isIndepSet (Finset.mem_coe.2 hwS) (Finset.mem_coe.2 hvS) hne
          ⟨hne, Or.inr ⟨?_, ?_⟩⟩
        · rw [hw, hlit]
        · rw [hw, hlit]
          exact Bool.false_ne_true
      simp [this]

/-! ### The "or" gadget -/

/-- The three colours, named after the vertices `T`, `F` and `B` of the palette. -/
inductive CklColour
  | T
  | F
  | B
deriving DecidableEq

/-- The vertices of the "or" gadget: the inputs `a` and `b`, and the triangle `p`, `q`, `r`
with the output `r`. -/
inductive CklOrVertex
  | a
  | b
  | p
  | q
  | r
deriving DecidableEq

/-- A colouring `c` of the "or" gadget with the three colours: the ends of each of the edges
`ap`, `bq`, `pq`, `qr` and `pr` get different colours. -/
def CklOrProper (c : CklOrVertex → CklColour) : Prop :=
  c .a ≠ c .p ∧ c .b ≠ c .q ∧ c .p ≠ c .q ∧ c .q ≠ c .r ∧ c .p ≠ c .r

/-- Take a colouring with the three colours of `T`, `F` and `B`.

1. If `a` and `b` both have the colour of `F`, then `r` has the colour of `F`.
2. Let `a` and `b` have colours in `{T, F}`, and let at least one of them have the colour of
   `T`. Then the colours of `a` and `b` extend to a colouring of the gadget in which `r` has
   the colour of `T`.

In Lean: the gadget has the vertices `CklOrVertex`, and `CklOrProper c` says that `c` is a
colouring of it. -/
@[book "lem:ckl-or-gadget"]
theorem ckl_or_gadget :
    (∀ c : CklOrVertex → CklColour, CklOrProper c → c .a = .F → c .b = .F → c .r = .F) ∧
      ∀ ca cb : CklColour, ca ≠ .B → cb ≠ .B → (ca = .T ∨ cb = .T) →
        ∃ c : CklOrVertex → CklColour, CklOrProper c ∧ c .a = ca ∧ c .b = cb ∧ c .r = .T := by
  refine ⟨fun c ⟨h1, h2, h3, h4, h5⟩ ha hb => ?_, fun ca cb hca hcb h => ?_⟩
  · rw [ha] at h1
    rw [hb] at h2
    revert h1 h2 h3 h4 h5
    generalize c .p = x
    generalize c .q = y
    generalize c .r = z
    cases x <;> cases y <;> cases z <;> decide
  · refine ⟨fun v => match v with
      | .a => ca
      | .b => cb
      | .p => if ca = .T then .F else .B
      | .q => if ca = .T then .B else .F
      | .r => .T, ?_, rfl, rfl, rfl⟩
    unfold CklOrProper
    cases ca <;> cases cb <;> first | decide | simp at hca hcb h

end Math3.D12
