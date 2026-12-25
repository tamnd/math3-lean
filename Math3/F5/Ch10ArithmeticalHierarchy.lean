/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Computability.Reduce
import Mathlib.Computability.RE
import Mathlib.Computability.TuringDegree
import Math3.F5.Ch01RegisterMachines

/-!
# F5 Chapter 10: The arithmetical hierarchy

The statements of Chapter 10 of F5 Computability. A relation on `ℕ^k` is a predicate on
`Fin k → ℕ`. The quantifier prefix `∃ y_1 ∀ y_2 ⋯` in front of a decidable matrix is
`ahierPrefix`, which reads the values `y_1, …, y_n` as a list, and the matrix is a computable
predicate on pairs of an argument and a list. An oracle machine is a register machine of
Chapter 1 with one more instruction, `ask`. Turing reducibility of sets is Mathlib's
`TuringReducible` on the indicator functions: a function is computable in `A` when it is in the
class `Nat.RecursiveIn` of the oracle `χ_A`. The equivalence of this class with the functions
computed by oracle machines is not proved here.

These statements are not stated here: `thm:ahier-tot`, `prop:ahier-fin`, `prop:ahier-cof`,
`prop:ahier-use`, `prop:ahier-empty-jump`, `thm:ahier-jump`, `prop:ahier-jump-monotone`,
`lem:ahier-post-step`, `thm:ahier-post`, `thm:ahier-proper`, `thm:ahier-limit`,
`prop:ahier-expansionary` and `prop:ahier-truth`. They have a reason in the handbook. Of
`prop:ahier-contraction`, part 2 is not stated. Of `thm:ahier-closure`, part 1 is stated without
its last sentence, and parts 2 and 3 are not stated.
-/

namespace Math3.F5

/-! ### The classes `Σ_n` and `Π_n` -/

/-- The quantifier prefix of length `n` in front of `P`, starting with `∃` when `ex` is true and
with `∀` when it is false, and alternating: `∃ y_1 ∀ y_2 ⋯ P [y_1, …, y_n]`. -/
def ahierPrefix : ℕ → Bool → (List ℕ → Prop) → Prop
  | 0, _, P => P []
  | n + 1, true, P => ∃ y, ahierPrefix n false fun l => P (y :: l)
  | n + 1, false, P => ∀ y, ahierPrefix n true fun l => P (y :: l)

/-- A relation `R ⊆ ℕ^k` is `Σ_n` when `R(x) ↔ ∃ y_1 ∀ y_2 ⋯ D(x, y_1, …, y_n)` for a decidable
`D`, `Π_n` when the same holds with the prefix starting with `∀`, and `Δ_n` when it is both. A
set `A ⊆ ℕ` is arithmetical when it is `Σ_n` for some `n`. -/
@[book "def:ahier-sigma-n"]
def AhierSigma (n : ℕ) {k : ℕ} (R : (Fin k → ℕ) → Prop) : Prop :=
  ∃ D : (Fin k → ℕ) × List ℕ → Prop, ComputablePred D ∧
    ∀ x, R x ↔ ahierPrefix n true fun l => D (x, l)

/-- A `Π_n` relation: the prefix starts with `∀`. -/
@[book "def:ahier-sigma-n"]
def AhierPi (n : ℕ) {k : ℕ} (R : (Fin k → ℕ) → Prop) : Prop :=
  ∃ D : (Fin k → ℕ) × List ℕ → Prop, ComputablePred D ∧
    ∀ x, R x ↔ ahierPrefix n false fun l => D (x, l)

/-- A `Δ_n` relation: both `Σ_n` and `Π_n`. -/
@[book "def:ahier-sigma-n"]
def AhierDelta (n : ℕ) {k : ℕ} (R : (Fin k → ℕ) → Prop) : Prop :=
  AhierSigma n R ∧ AhierPi n R

/-- A set `A ⊆ ℕ` as a relation on `ℕ^1`. -/
def ahierSet (A : Set ℕ) : (Fin 1 → ℕ) → Prop := fun x => x 0 ∈ A

/-- An arithmetical set: `Σ_n` for some `n ≥ 1`. -/
@[book "def:ahier-sigma-n"]
def AhierArithmetical (A : Set ℕ) : Prop :=
  ∃ n, 1 ≤ n ∧ AhierSigma n (ahierSet A)

theorem ahier_pred_comp {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop}
    {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a => p (f a) := by
  obtain ⟨inst, hc⟩ := hp
  exact ⟨fun a => inst (f a), hc.comp hf⟩

/-- Contraction: two like quantifiers in front of a decidable relation are one quantifier over
the codes `w` of pairs, with a decidable matrix.

Partial: Part 2, that the `Σ_n` and `Π_n` relations are those defined in `𝔑` by `n` alternating
blocks of unbounded quantifiers in front of a bounded formula, is left out. -/
@[book "prop:ahier-contraction"]
theorem ahier_contraction {α : Type*} [Primcodable α] {D : α × ℕ × ℕ → Prop}
    (hD : ComputablePred D) :
    ComputablePred (fun p : α × ℕ => D (p.1, p.2.unpair.1, p.2.unpair.2)) ∧
      ∀ x, ((∃ y z, D (x, y, z)) ↔ ∃ w : ℕ, D (x, w.unpair.1, w.unpair.2)) ∧
        ((∀ y z, D (x, y, z)) ↔ ∀ w : ℕ, D (x, w.unpair.1, w.unpair.2)) := by
  have hu : Computable fun p : α × ℕ => (p.1, p.2.unpair.1, p.2.unpair.2) :=
    Computable.fst.pair ((Computable.fst.comp (Computable.unpair.comp Computable.snd)).pair
      (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
  refine ⟨ahier_pred_comp hD hu, fun x => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rintro ⟨y, z, h⟩
    exact ⟨Nat.pair y z, by simpa using h⟩
  · rintro ⟨w, h⟩
    exact ⟨_, _, h⟩
  · exact fun h w => h _ _
  · intro h y z
    simpa using h (Nat.pair y z)

/-- Closure under total computable substitution: if `R` is `Σ_n` and `f` is total computable,
then `{x : R(f(x))}` is `Σ_n`.

Partial: The consequence for many-one reductions in part 1 is left out. Parts 2 and 3, the closure
of `Σ_n`, `Π_n` and `Δ_n` under the connectives and the quantifiers, are left out as well. -/
@[book "thm:ahier-closure"]
theorem ahier_closure {n j k : ℕ} {R : (Fin j → ℕ) → Prop} (hR : AhierSigma n R)
    {f : (Fin k → ℕ) → Fin j → ℕ} (hf : Computable f) : AhierSigma n fun x => R (f x) := by
  obtain ⟨D, hD, h⟩ := hR
  exact ⟨fun p => D (f p.1, p.2), ahier_pred_comp hD ((hf.comp Computable.fst).pair
    Computable.snd), fun x => h (f x)⟩

/-- A set `A` in `Σ_n` is `Σ_n`-complete when `B ≤_m A` for every `B` in `Σ_n`, and in the same
way for `Π_n`. -/
@[book "def:ahier-complete"]
def AhierSigmaComplete (n : ℕ) (A : Set ℕ) : Prop :=
  AhierSigma n (ahierSet A) ∧
    ∀ B : Set ℕ, AhierSigma n (ahierSet B) → ManyOneReducible (· ∈ B) (· ∈ A)

/-- A `Π_n`-complete set. -/
@[book "def:ahier-complete"]
def AhierPiComplete (n : ℕ) (A : Set ℕ) : Prop :=
  AhierPi n (ahierSet A) ∧
    ∀ B : Set ℕ, AhierPi n (ahierSet B) → ManyOneReducible (· ∈ B) (· ∈ A)

/-! ### Oracle machines -/

/-- The instructions of an oracle machine: those of a register machine and `ask(r, k)`. An
oracle program is a list of them, numbered from `1`. With the oracle `A`, `ask(r, k)` goes to the
next instruction if `R_r ∈ A` and jumps to instruction `k` if not (`ahierStep`). The partial
function `φ^A_P` computed by `P` with the oracle `A` is `ahierPhi P A`. -/
@[book "def:ahier-oracle"]
inductive AhierInstr
  | base (i : RgmInstr)
  | ask (r k : ℕ)

/-- An oracle program, a list of oracle instructions. -/
@[book "def:ahier-oracle"]
abbrev AhierProgram : Type := List AhierInstr

/-- The instruction `I_ℓ` of the oracle program, if `1 ≤ ℓ ≤ n`. -/
def ahierFetch (P : AhierProgram) (ℓ : ℕ) : Option AhierInstr :=
  if ℓ = 0 then none else P[ℓ - 1]?

/-- A configuration is halting when there is no instruction `I_ℓ` or it is `halt`. -/
def AhierHalting (P : AhierProgram) (c : RgmConfig) : Prop :=
  ahierFetch P c.pc = none ∨ ahierFetch P c.pc = some (.base .halt)

/-- One step of an oracle program with the oracle `A`. A halting configuration is left as it
is. -/
noncomputable def ahierStep (A : Set ℕ) (P : AhierProgram) (c : RgmConfig) : RgmConfig :=
  open scoped Classical in
  match ahierFetch P c.pc with
  | some (.base (.inc r)) => ⟨c.pc + 1, c.regs + Finsupp.single r 1⟩
  | some (.base (.dec r k)) =>
    if c.regs r = 0 then ⟨k, c.regs⟩ else ⟨c.pc + 1, c.regs - Finsupp.single r 1⟩
  | some (.ask r k) => if c.regs r ∈ A then ⟨c.pc + 1, c.regs⟩ else ⟨k, c.regs⟩
  | _ => c

/-- The configuration after `t` steps of the run from `c` with the oracle `A`. -/
noncomputable def ahierRun (A : Set ℕ) (P : AhierProgram) (c : RgmConfig) (t : ℕ) : RgmConfig :=
  (ahierStep A P)^[t] c

/-- The partial function `φ^A_P` computed by the oracle program `P` with the oracle `A`. -/
@[book "def:ahier-oracle"]
noncomputable def ahierPhi (P : AhierProgram) (A : Set ℕ) : ℕ →. ℕ := fun x =>
  ⟨∃ t, AhierHalting P (ahierRun A P (rgmInit ![x]) t),
    fun h => (ahierRun A P (rgmInit ![x]) (Classical.choose h)).regs 0⟩

/-! ### Turing reducibility -/

/-- The indicator function `χ_A` as a partial function. -/
noncomputable def ahierChi (A : Set ℕ) : ℕ →. ℕ :=
  open scoped Classical in fun n => Part.some (if n ∈ A then 1 else 0)

/-- `B ≤_T A`: the indicator function of `B` is computable in the oracle `χ_A`. Then `A ≡_T B`
is `A ≤_T B` and `B ≤_T A`, and `A <_T B` is `A ≤_T B` and not `B ≤_T A`. -/
@[book "def:ahier-turing-reducible"]
def AhierTuringReducible (B A : Set ℕ) : Prop := TuringReducible (ahierChi B) (ahierChi A)

/-- `A ≡_T B`: `A ≤_T B` and `B ≤_T A`. -/
@[book "def:ahier-turing-reducible"]
def AhierTuringEquiv (A B : Set ℕ) : Prop := AhierTuringReducible A B ∧ AhierTuringReducible B A

/-- `A <_T B`: `A ≤_T B` and not `B ≤_T A`. -/
@[book "def:ahier-turing-reducible"]
def AhierTuringLt (A B : Set ℕ) : Prop := AhierTuringReducible A B ∧ ¬AhierTuringReducible B A

/-- `A` is c.e. in `B`: `A` is the domain of a partial function computable in `χ_B`. -/
def AhierCEIn (A B : Set ℕ) : Prop :=
  ∃ f : ℕ →. ℕ, TuringReducible f (ahierChi B) ∧ ∀ x, x ∈ A ↔ (f x).Dom

theorem ahier_compl_le (A : Set ℕ) : AhierTuringReducible Aᶜ A := by
  have hs : Computable fun v : ℕ => 1 - v := (Primrec.nat_sub.comp (Primrec.const 1)
    Primrec.id).to_comp
  change RecursiveIn {ahierChi A} (ahierChi Aᶜ)
  refine RecursiveIn.iff_nat.2 ((Nat.RecursiveIn.comp
    (Nat.Partrec.recursiveIn (Partrec.nat_iff.1 hs.partrec))
    (Nat.RecursiveIn.oracle _ (Set.mem_singleton _))).of_eq fun n => ?_)
  unfold ahierChi
  refine Part.eq_some_iff.2 (Part.mem_bind (Part.mem_some _) (Part.mem_some_iff.2 ?_))
  by_cases hn : n ∈ A <;> simp [hn]

theorem ahier_m_le {A B : Set ℕ} (h : ManyOneReducible (· ∈ A) (· ∈ B)) :
    AhierTuringReducible A B := by
  obtain ⟨f, hf, hAB⟩ := h
  change RecursiveIn {ahierChi B} (ahierChi A)
  refine RecursiveIn.iff_nat.2 ((Nat.RecursiveIn.comp
    (Nat.RecursiveIn.oracle _ (Set.mem_singleton _))
    (Nat.Partrec.recursiveIn (Partrec.nat_iff.1 hf.partrec))).of_eq fun n => ?_)
  unfold ahierChi
  refine Part.eq_some_iff.2 (Part.mem_bind (Part.mem_some _) (Part.mem_some_iff.2 ?_))
  have h' : n ∈ A ↔ f n ∈ B := hAB n
  by_cases hn : n ∈ A
  · simp [hn, h'.1 hn]
  · simp [hn, mt h'.2 hn]

theorem ahier_dec_le {A : Set ℕ} (B : Set ℕ) (h : ComputablePred (· ∈ A)) :
    AhierTuringReducible A B := by
  obtain ⟨_, hc⟩ := h
  have hg : Computable fun n => bif decide (n ∈ A) then 1 else 0 :=
    Computable.cond hc (Computable.const 1) (Computable.const 0)
  change TuringReducible (ahierChi A) (ahierChi B)
  refine Partrec.turingReducible (hg.partrec.of_eq fun n => ?_)
  by_cases hn : n ∈ A <;> simp [ahierChi, hn, PFun.coe_val]

/-- Turing reducibility is a preorder, it extends `≤_m`, every decidable set is below every set,
`A ≡_T Ā`, and being c.e. in a set passes up along `≤_T`. -/
@[book "prop:ahier-preorder"]
theorem ahier_preorder :
    (∀ A, AhierTuringReducible A A) ∧
    (∀ A B C, AhierTuringReducible A B → AhierTuringReducible B C → AhierTuringReducible A C) ∧
    (∀ A B : Set ℕ, ManyOneReducible (· ∈ A) (· ∈ B) → AhierTuringReducible A B) ∧
    (∀ A B : Set ℕ, ComputablePred (· ∈ A) → AhierTuringReducible A B) ∧
    (∀ A : Set ℕ, AhierTuringEquiv A Aᶜ) ∧
    (∀ A B C, AhierCEIn A B → AhierTuringReducible B C → AhierCEIn A C) := by
  refine ⟨fun A => TuringReducible.refl _, fun A B C h1 h2 => TuringReducible.trans h1 h2,
    fun A B h => ahier_m_le h, fun A B h => ahier_dec_le B h, fun A => ⟨?_, ahier_compl_le A⟩,
    fun A B C ⟨f, hf, hA⟩ hBC => ⟨f, TuringReducible.trans hf hBC, hA⟩⟩
  have h := ahier_compl_le Aᶜ
  rwa [compl_compl] at h

/-! ### The jump -/

/-- The equivalence of the oracle instructions with `RgmInstr ⊕ (ℕ × ℕ)`, for their
encoding. -/
def ahierInstrEquiv : AhierInstr ≃ RgmInstr ⊕ (ℕ × ℕ) where
  toFun
    | .base i => .inl i
    | .ask r k => .inr (r, k)
  invFun
    | .inl i => .base i
    | .inr (r, k) => .ask r k
  left_inv i := by cases i <;> rfl
  right_inv i := by rcases i with i | ⟨r, k⟩ <;> rfl

instance : Encodable AhierInstr := Encodable.ofEquiv _ ahierInstrEquiv

/-- The oracle program with the number `e`, and the empty program when `e` codes no list. -/
def ahierIndex (e : ℕ) : AhierProgram := (Encodable.decode e).getD []

/-- The Turing jump `A' = {e : φ^A_e(e)↓}`, and its iterates `A^(n)`. -/
@[book "def:ahier-jump"]
def ahierJump (A : Set ℕ) : Set ℕ := {e | (ahierPhi (ahierIndex e) A e).Dom}

/-- The iterates `A^(0) = A` and `A^(n + 1) = (A^(n))'` of the jump. -/
@[book "def:ahier-jump"]
def ahierJumpIter (A : Set ℕ) (n : ℕ) : Set ℕ := ahierJump^[n] A

/-! ### Limit computable functions -/

/-- A total `f` is limit computable when `f(x) = lim_s g(x, s)` for a total computable `g`: for
each `x`, `g(x, s) = f(x)` for all large `s`. A set is limit computable when its indicator
function is. -/
@[book "def:ahier-limit-computable"]
def AhierLimitComputable (f : ℕ → ℕ) : Prop :=
  ∃ g : ℕ → ℕ → ℕ, Computable₂ g ∧ ∀ x, ∃ s₀, ∀ s ≥ s₀, g x s = f x

/-- A set is limit computable when its indicator function is. -/
@[book "def:ahier-limit-computable"]
def AhierLimitComputableSet (A : Set ℕ) : Prop :=
  open scoped Classical in AhierLimitComputable fun n => if n ∈ A then 1 else 0

end Math3.F5
