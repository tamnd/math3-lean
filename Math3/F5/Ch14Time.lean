/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Math3.F5.Ch02TuringMachines

/-!
# F5 Chapter 14: Time

The definitions of Chapter 14 of F5 Computability, for the Turing machines of Chapter 2. A word
over the input alphabet `Σ` goes on the tape through a map `ι : Σ → Γ`, and the sets of words are
sets of `List Bool`. The time of a run that does not halt is `0`, as the infimum of the empty set
of `ℕ`, and the time complexity is a supremum in `ℕ`, which is a maximum when `Σ` is finite. In a
verifier the separator `#` is `none : Option Bool`.

These statements are not stated here: `thm:pnp-multitape`, `thm:pnp-register-cost`,
`prop:pnp-unit-cost`, `def:pnp-bounded-halting`, `prop:pnp-bounded-halting-decidable`,
`thm:pnp-fischer-rabin`, `prop:pnp-np-sigma-one`, `thm:pnp-bounded-tableau`,
`prop:pnp-tableau-size` and `thm:pnp-baker-gill-solovay`. They have a reason in the handbook.
Part 2 of `def:pnp-time`, on register programs with arithmetic, is not stated either.
-/

namespace Math3.F5

/-! ### Time -/

/-- The time `t_M(w)` of a one-tape machine on `w`: the number of steps of its run on `w`. -/
@[book "def:pnp-time"]
noncomputable def pnpTime {Γ Q : Type*} (M : TurmMachine Γ Q) (w : List Γ) : ℕ :=
  sInf {t | ∃ d, M.HaltsWith (M.init w) t d}

/-- The time complexity `t_M(n) = max {t_M(w) : w ∈ Σ^*, |w| = n}` of a one-tape machine, with
the input alphabet `Σ` put on the tape by `ι`. -/
@[book "def:pnp-time"]
noncomputable def pnpTimeComplexity {α Γ Q : Type*} (M : TurmMachine Γ Q) (ι : α → Γ) (n : ℕ) :
    ℕ :=
  sSup {t | ∃ w : List α, w.length = n ∧ t = pnpTime M (w.map ι)}

/-- The time of a machine with `k ≥ 1` tapes on `w`. -/
@[book "def:pnp-time"]
noncomputable def pnpMultiTime {Γ Q : Type*} {k : ℕ} (M : TurmMultiMachine Γ Q k) (hk : 0 < k)
    (w : List Γ) : ℕ :=
  sInf {t | ∃ d, M.run (M.init hk w) t = some d ∧ M.step d = none}

/-- The time complexity of a machine with `k ≥ 1` tapes. -/
@[book "def:pnp-time"]
noncomputable def pnpMultiTimeComplexity {α Γ Q : Type*} {k : ℕ} (M : TurmMultiMachine Γ Q k)
    (hk : 0 < k) (ι : α → Γ) (n : ℕ) : ℕ :=
  sSup {t | ∃ w : List α, w.length = n ∧ t = pnpMultiTime M hk (w.map ι)}

/-! ### Time classes -/

/-- A one-tape machine decides `A ⊆ {0, 1}^*`: it halts on every word `w`, with `1` under the
head when `w ∈ A` and `0` when `w ∉ A`. -/
@[book "def:pnp-time-class"]
def PnpDecides {Γ Q : Type*} (M : TurmMachine Γ Q) (ι : Bool → Γ) (A : Set (List Bool)) : Prop :=
  ∀ w, ∃ t d, M.HaltsWith (M.init (w.map ι)) t d ∧
    (w ∈ A → d.tape d.head = ι true) ∧ (w ∉ A → d.tape d.head = ι false)

/-- `TIME(t)`: the sets decided by a one-tape machine, with finitely many symbols and states,
whose time complexity is `O(t(n))`. -/
@[book "def:pnp-time-class"]
def PnpTIME (t : ℕ → ℕ) : Set (Set (List Bool)) :=
  {A | ∃ (Γ Q : Type) (M : TurmMachine Γ Q) (ι : Bool → Γ), Finite Γ ∧ Finite Q ∧
    Function.Injective ι ∧ (∀ b, ι b ≠ M.blank) ∧ PnpDecides M ι A ∧
    ∃ c N : ℕ, ∀ n ≥ N, pnpTimeComplexity M ι n ≤ c * t n}

/-- `P`, the union of the classes `TIME(n^k)` for `k ≥ 1`. -/
@[book "def:pnp-time-class"]
def PnpP : Set (Set (List Bool)) := ⋃ k ≥ 1, PnpTIME fun n => n ^ k

/-! ### NP -/

/-- A verifier for `A ⊆ {0, 1}^*`: a one-tape machine `V` over the symbols `0`, `1` and `#`, and a
polynomial `p`, such that `V` decides a set of words in polynomial time, and `x ∈ A` exactly when
`V` answers `1` on `x # y` for some `y` with `|y| ≤ p(|x|)`. -/
@[book "def:pnp-np"]
def PnpVerifier (A : Set (List Bool)) : Prop :=
  ∃ (Γ Q : Type) (V : TurmMachine Γ Q) (ι : Option Bool → Γ) (B : Set (List (Option Bool)))
    (p : Polynomial ℕ) (k : ℕ), Finite Γ ∧ Finite Q ∧ Function.Injective ι ∧
    (∀ b, ι b ≠ V.blank) ∧
    (∀ w, ∃ t d, V.HaltsWith (V.init (w.map ι)) t d ∧ t ≤ k * w.length ^ k + k ∧
      (w ∈ B → d.tape d.head = ι (some true)) ∧ (w ∉ B → d.tape d.head = ι (some false))) ∧
    ∀ x, x ∈ A ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧
      x.map some ++ none :: y.map some ∈ B

/-- `NP`, the sets with a verifier. -/
@[book "def:pnp-np"]
def PnpNP : Set (Set (List Bool)) := {A | PnpVerifier A}

/-- `coNP`, the complements of the sets in `NP`. -/
@[book "def:pnp-np"]
def PnpCoNP : Set (Set (List Bool)) := {A | Aᶜ ∈ PnpNP}

/-- A function `f` on words is computable in polynomial time: a one-tape machine with finitely
many symbols and states halts on every `w` within `k |w|^k + k` steps with `f(w)` on its tape. -/
@[book "def:pnp-np"]
def PnpPolyComputable (f : List Bool → List Bool) : Prop :=
  ∃ (Γ Q : Type) (M : TurmMachine Γ Q) (ι : Bool → Γ) (k : ℕ), Finite Γ ∧ Finite Q ∧
    Function.Injective ι ∧ (∀ b, ι b ≠ M.blank) ∧
    ∀ w, ∃ t ≤ k * w.length ^ k + k, M.HaltsWithOutput (w.map ι) t ((f w).map ι)

/-- `A ≤_p B`: a function `f` computable in polynomial time has `f(x) ∈ B` exactly when
`x ∈ A`. -/
@[book "def:pnp-np"]
def PnpReducible (A B : Set (List Bool)) : Prop :=
  ∃ f, PnpPolyComputable f ∧ ∀ x, f x ∈ B ↔ x ∈ A

/-- `B` is NP-complete: `B ∈ NP` and `A ≤_p B` for every `A ∈ NP`. -/
@[book "def:pnp-np"]
def PnpNPComplete (B : Set (List Bool)) : Prop :=
  B ∈ PnpNP ∧ ∀ A ∈ PnpNP, PnpReducible A B

/-- `B` is coNP-complete: `B ∈ coNP` and `A ≤_p B` for every `A ∈ coNP`. -/
@[book "def:pnp-np"]
def PnpCoNPComplete (B : Set (List Bool)) : Prop :=
  B ∈ PnpCoNP ∧ ∀ A ∈ PnpCoNP, PnpReducible A B

end Math3.F5
