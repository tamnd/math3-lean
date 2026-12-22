/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch01Untyped

/-!
# F7 Chapter 7: Dependent Types

The statements of Chapter 7 of F7 Type Theory.

The Π-types and Σ-types of the first sections are Lean's own: `PiDept A B` is `(x : A) → B x`,
`SigmaDept A B` is `(x : A) × B x`, and `sigmaRecDept` is the dependent eliminator of `Sigma`.

A pure type system over a type of sorts `S` is `PtsDept S`, with the axioms `Ax` and the rules
`Rl`. Its terms are `TmDept S`, in the style of Church with indices for the variables as in
Chapter 3: the index `i` refers to the `i`-th entry of the context, `Γ, x : A` is `A :: Γ`, and
the types in a context are read in the context after them, so the type of the index `i` is the
entry `Γ[i]` lifted by `i + 1` (`liftDept`). Renamings and substitutions are `renDept` and
`sbDept`, `t[x := a]` is `sbDept (consDept a .var) t`, and `shiftDept` lifts a term by one.
The β-step is `BetaDept`, `=_β` is `ConvDept`, the typing judgement is `TypedDept P Γ t C`, and
`WfDept P Γ` says that each entry of `Γ` has a sort. The λ-cube is `cubeDept b₁ b₂ b₃`, whose
three flags switch on the rules `(□, *)`, `(*, □)` and `(□, □)`. The bidirectional judgements
are `ElabDept P true Γ e e' A`, for `Γ ⊢ e ⇒ A` with the elaborated term `e' = e*`, and
`ElabDept P false Γ c c' A`, for `Γ ⊢ c ⇐ A` with `c' = c^A`.

Some statements are partial. Of `lem:dept-pts-basic` we state substitution, generation for a
Π-type and that types are typed; generation for the other forms and Π-injectivity are left out.
Of `thm:dept-cube` we state part 1 and the half of part 2 that types the three terms; that
they have no type in the other systems is left out. Of `thm:dept-bidirectional` we state
soundness for the fragment without Σ-types; completeness is left out. In `prop:dept-arrow` the
equivalence of the premises of ΠF, which needs strengthening, is left out, and
`def:dept-conversion` is stated without Σ-types, annotations and definitions.

These statements are not stated here: `thm:dept-subject-reduction`, `thm:dept-decidable`,
`thm:dept-coc-sn`, `prop:dept-system-f` and `prop:dept-nbe`.
-/

namespace Math3.F7

universe u v w

/-! ### Π-types and Σ-types in Lean -/

/-- **Definition (Π-type).** Let `Γ ⊢ A : Type` and let `B` be a type in the context
`Γ, x : A`. The Π-type `Πx:A.B` is the type of the functions that send each `a : A` to a term
of `B[x := a]`, with the rules ΠF, ΠI (`λx:A.b`) and ΠE (`f a : B[x := a]`) and the β-rule
`(λx:A.b) a →β b[x := a]`.

In Lean: the Π-type is Lean's dependent function type `(x : A) → B x`, for `A` and `B x` in
any sorts, with `B` a Lean function in place of a type with a free variable. The rules are
Lean's own, and the β-rule holds by `rfl` (`piDept_beta`). -/
@[book "def:dept-pi"]
abbrev PiDept (A : Sort u) (B : A → Sort v) : Sort (imax u v) := (x : A) → B x

theorem piDept_beta {A : Sort u} {B : A → Sort v} (b : (x : A) → B x) (a : A) :
    (fun x => b x : PiDept A B) a = b a := rfl

/-- **Proposition (The rules for ∀ are the rules for Π).** Let `P` be a family of propositions
over a type `A`. Read `∀x:A. P x` as `Πx:A. P x`. Then the rule ∀E is ΠE, and the rule ∀I,
with its eigenvariable condition, is ΠI.

In Lean: `∀ x, P x` is the Π-type `PiDept A P` itself, by `rfl`; ∀E is the application `f a`
and ∀I is the abstraction `fun x => b x`. The eigenvariable condition is not expressed. -/
@[book "prop:dept-forall-rules"]
theorem forallRulesDept (A : Sort u) (P : A → Prop) :
    (∀ x, P x) = PiDept A P ∧ (∀ a : A, PiDept A P → P a) ∧
      (((x : A) → P x) → ∀ x, P x) :=
  ⟨rfl, fun a f => f a, fun b x => b x⟩

/-- **Definition (Σ-type).** Let `Γ ⊢ A : Type` and `Γ, x : A ⊢ B : Type`. The Σ-type
`Σx:A.B` is the type of the pairs `(a, b)` with `a : A` and `b : B[x := a]`, with the rules
ΣF, ΣI, ΣE₁, ΣE₂ and the dependent eliminator ΣE.

In Lean: the Σ-type is Lean's `Sigma`, for `A` and `B x` in universes `Type u` and `Type v`,
the pair is `⟨a, b⟩`, and the dependent eliminator is `sigmaRecDept`. -/
@[book "def:dept-sigma"]
abbrev SigmaDept (A : Type u) (B : A → Type v) : Type (max u v) := (x : A) × B x

/-- **Definition (Σ-type), the dependent eliminator.** For a type `C` over `Σx:A.B` and
`c : C[z := (x, y)]` in the context `x : A, y : B`, `rec_{z.C}(x.y.c, p) : C[z := p]`, with
the computation rule `rec_{z.C}(x.y.c, (a, b)) → c[x := a, y := b]`.

In Lean: `C` is a Lean function into any sort and `c` a function of two arguments; the
computation rule holds by `rfl` (`sigmaRecDept_mk`). -/
@[book "def:dept-sigma"]
def sigmaRecDept {A : Type u} {B : A → Type v} {C : SigmaDept A B → Sort w}
    (c : (x : A) → (y : B x) → C ⟨x, y⟩) (p : SigmaDept A B) : C p :=
  Sigma.rec (motive := C) c p

theorem sigmaRecDept_mk {A : Type u} {B : A → Type v} {C : SigmaDept A B → Sort w}
    (c : (x : A) → (y : B x) → C ⟨x, y⟩) (a : A) (b : B a) :
    sigmaRecDept c ⟨a, b⟩ = c a b := rfl

/-- The first projection `fst p := rec_{z.A}(x.y.x, p)`. -/
def fstDept {A : Type u} {B : A → Type v} (p : SigmaDept A B) : A :=
  sigmaRecDept (C := fun _ => A) (fun x _ => x) p

/-- The second projection `snd p := rec_{z.B[x := fst z]}(x.y.y, p)`. -/
def sndDept {A : Type u} {B : A → Type v} (p : SigmaDept A B) : B (fstDept p) :=
  sigmaRecDept (C := fun z => B (fstDept z)) (fun _ y => y) p

/-- **Proposition (Projections from the eliminator).** Define `fst p := rec_{z.A}(x.y.x, p)`
and `snd p := rec_{z.B[x := fst z]}(x.y.y, p)`. Then the rules ΣE₁ and ΣE₂ hold, and so do
their computation rules.

In Lean: the two rules are the types `fstDept p : A` and `sndDept p : B (fstDept p)` of the
definitions, which Lean checks; the theorem states the computation rules
`fst (a, b) = a` and `snd (a, b) = b`, which hold by `rfl`. -/
@[book "prop:dept-projections"]
theorem projectionsDept {A : Type u} {B : A → Type v} (a : A) (b : B a) :
    fstDept (⟨a, b⟩ : SigmaDept A B) = a ∧ sndDept (⟨a, b⟩ : SigmaDept A B) = b :=
  ⟨rfl, rfl⟩

/-- **Proposition (Exists has no first projection).** In Lean there is no function
`w : (∃ n : Nat, True) → Nat` such that `w ⟨n, trivial⟩ = n` for each `n : Nat`.

In Lean: as in the book. -/
@[book "prop:dept-exists"]
theorem existsNoFstDept : ¬ ∃ w : (∃ _ : ℕ, True) → ℕ, ∀ n, w ⟨n, trivial⟩ = n := by
  rintro ⟨w, hw⟩
  have e : (⟨0, trivial⟩ : ∃ _ : ℕ, True) = ⟨1, trivial⟩ := rfl
  have h0 := hw 0
  rw [e, hw 1] at h0
  exact absurd h0 (by decide)

/-! ### Pure type systems -/

/-- **Definition (Pure type system).** A pure type system is given by a set `S` of sorts, a
set of axioms `s₁ : s₂` and a set of rules `(s₁, s₂, s₃)`.

In Lean: the sorts are a type `S`, and the axioms and rules are predicates on `S`. -/
@[book "def:dept-pts"]
structure PtsDept (S : Type) where
  /-- The axioms `s₁ : s₂`. -/
  Ax : S → S → Prop
  /-- The rules `(s₁, s₂, s₃)`. -/
  Rl : S → S → S → Prop

/-- **Definition (Pure type system), the terms.** `t ::= x | s | Πx:t.t | λx:t.t | t t`.

In Lean: the variables are indices, `pi A B` and `lam A b` bind the index `0` in `B` and `b`. -/
@[book "def:dept-pts"]
inductive TmDept (S : Type) : Type
  | var : ℕ → TmDept S
  | sort : S → TmDept S
  | pi : TmDept S → TmDept S → TmDept S
  | lam : TmDept S → TmDept S → TmDept S
  | app : TmDept S → TmDept S → TmDept S

variable {S : Type}

/-- The simultaneous renaming of the free indices of a term by `ρ`. -/
def renDept (ρ : ℕ → ℕ) : TmDept S → TmDept S
  | .var i => .var (ρ i)
  | .sort s => .sort s
  | .pi A B => .pi (renDept ρ A) (renDept (upRenUlc ρ) B)
  | .lam A b => .lam (renDept ρ A) (renDept (upRenUlc ρ) b)
  | .app f a => .app (renDept ρ f) (renDept ρ a)

/-- A term lifted over one more entry of the context. -/
abbrev shiftDept (t : TmDept S) : TmDept S := renDept Nat.succ t

/-- A term lifted over `k` more entries of the context. -/
def liftDept : ℕ → TmDept S → TmDept S
  | 0, t => t
  | k + 1, t => shiftDept (liftDept k t)

/-- A substitution of terms for indices, moved under one binder. -/
def upDept (σ : ℕ → TmDept S) : ℕ → TmDept S
  | 0 => .var 0
  | i + 1 => shiftDept (σ i)

/-- The simultaneous substitution of `σ i` for each free index `i` of a term. -/
def sbDept (σ : ℕ → TmDept S) : TmDept S → TmDept S
  | .var i => σ i
  | .sort s => .sort s
  | .pi A B => .pi (sbDept σ A) (sbDept (upDept σ) B)
  | .lam A b => .lam (sbDept σ A) (sbDept (upDept σ) b)
  | .app f a => .app (sbDept σ f) (sbDept σ a)

/-- The substitution that sends `0` to `N` and `i + 1` to `σ i`. -/
def consDept (N : TmDept S) (σ : ℕ → TmDept S) : ℕ → TmDept S
  | 0 => N
  | i + 1 => σ i

theorem liftDept_zero (t : TmDept S) : liftDept 0 t = t := rfl

theorem liftDept_succ (k : ℕ) (t : TmDept S) :
    liftDept (k + 1) t = shiftDept (liftDept k t) := rfl

theorem upRenUlc_comp_dept (ρ τ : ℕ → ℕ) : upRenUlc ρ ∘ upRenUlc τ = upRenUlc (ρ ∘ τ) := by
  funext i
  cases i <;> rfl

theorem renDept_renDept (ρ τ : ℕ → ℕ) (M : TmDept S) :
    renDept ρ (renDept τ M) = renDept (ρ ∘ τ) M := by
  induction M generalizing ρ τ <;>
    simp only [renDept, upRenUlc_comp_dept, Function.comp_apply, *]

theorem upDept_comp_upRenUlc (σ : ℕ → TmDept S) (ρ : ℕ → ℕ) :
    upDept σ ∘ upRenUlc ρ = upDept (σ ∘ ρ) := by
  funext i
  cases i <;> rfl

theorem sbDept_renDept (σ : ℕ → TmDept S) (ρ : ℕ → ℕ) (M : TmDept S) :
    sbDept σ (renDept ρ M) = sbDept (σ ∘ ρ) M := by
  induction M generalizing σ ρ <;>
    simp only [renDept, sbDept, upDept_comp_upRenUlc, Function.comp_apply, *]

theorem renDept_upDept (ρ : ℕ → ℕ) (σ : ℕ → TmDept S) :
    renDept (upRenUlc ρ) ∘ upDept σ = upDept (renDept ρ ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change renDept (upRenUlc ρ) (renDept Nat.succ (σ i)) = renDept Nat.succ (renDept ρ (σ i))
    exact (renDept_renDept _ _ _).trans (renDept_renDept Nat.succ ρ (σ i)).symm

theorem renDept_sbDept (ρ : ℕ → ℕ) (σ : ℕ → TmDept S) (M : TmDept S) :
    renDept ρ (sbDept σ M) = sbDept (renDept ρ ∘ σ) M := by
  induction M generalizing ρ σ <;>
    simp only [renDept, sbDept, renDept_upDept, Function.comp_apply, *]

theorem sbDept_upDept (τ σ : ℕ → TmDept S) :
    sbDept (upDept τ) ∘ upDept σ = upDept (sbDept τ ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (sbDept_renDept _ _ _).trans (renDept_sbDept _ _ _).symm

theorem sbDept_sbDept (τ σ : ℕ → TmDept S) (M : TmDept S) :
    sbDept τ (sbDept σ M) = sbDept (sbDept τ ∘ σ) M := by
  induction M generalizing τ σ <;> simp only [sbDept, sbDept_upDept, Function.comp_apply, *]

theorem upDept_var : upDept (TmDept.var : ℕ → TmDept S) = TmDept.var := by
  funext i
  cases i <;> rfl

theorem sbDept_var (M : TmDept S) : sbDept TmDept.var M = M := by
  induction M <;> simp only [sbDept, upDept_var, *]

theorem upDept_var_comp (ρ : ℕ → ℕ) :
    upDept (TmDept.var ∘ ρ : ℕ → TmDept S) = TmDept.var ∘ upRenUlc ρ := by
  funext i
  cases i <;> rfl

theorem renDept_eq_sbDept (ρ : ℕ → ℕ) (M : TmDept S) :
    renDept ρ M = sbDept (TmDept.var ∘ ρ) M := by
  induction M generalizing ρ <;>
    simp only [renDept, sbDept, upDept_var_comp, Function.comp_apply, *]

theorem sbDept_shiftDept (σ : ℕ → TmDept S) (M : TmDept S) :
    sbDept σ (shiftDept M) = sbDept (σ ∘ Nat.succ) M :=
  sbDept_renDept _ _ _

theorem sbDept_cons_shiftDept (N : TmDept S) (σ : ℕ → TmDept S) (M : TmDept S) :
    sbDept (consDept N σ) (shiftDept M) = sbDept σ M :=
  sbDept_renDept _ _ _

theorem sbDept_beta (τ : ℕ → TmDept S) (M N : TmDept S) :
    sbDept τ (sbDept (consDept N TmDept.var) M) =
      sbDept (consDept (sbDept τ N) TmDept.var) (sbDept (upDept τ) M) := by
  rw [sbDept_sbDept, sbDept_sbDept]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (sbDept_var _).symm.trans (sbDept_cons_shiftDept _ _ _).symm

theorem sbDept_upDept_shiftDept (σ : ℕ → TmDept S) (N : TmDept S) :
    sbDept (upDept σ) (shiftDept N) = shiftDept (sbDept σ N) := by
  rw [sbDept_shiftDept]
  change _ = renDept Nat.succ (sbDept σ N)
  rw [renDept_sbDept]
  rfl

theorem renDept_upRenUlc_shiftDept (ρ : ℕ → ℕ) (N : TmDept S) :
    renDept (upRenUlc ρ) (shiftDept N) = shiftDept (renDept ρ N) := by
  change renDept (upRenUlc ρ) (renDept Nat.succ N) = renDept Nat.succ (renDept ρ N)
  rw [renDept_renDept, renDept_renDept]
  rfl

theorem renDept_eq_pi {ρ : ℕ → ℕ} {t A B : TmDept S} (e : renDept ρ t = .pi A B) :
    ∃ A₀ B₀, t = .pi A₀ B₀ ∧ A = renDept ρ A₀ ∧ B = renDept (upRenUlc ρ) B₀ := by
  cases t <;> cases e
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- **Definition (Pure type system), the β-rule.** `(λx:A.b) a →β b[x := a]`, in any position.

In Lean: a step at the root or inside one of the parts of a term. -/
@[book "def:dept-pts"]
inductive BetaDept : TmDept S → TmDept S → Prop
  | beta (A b a : TmDept S) : BetaDept (.app (.lam A b) a) (sbDept (consDept a .var) b)
  | piL {A A' : TmDept S} (B : TmDept S) : BetaDept A A' → BetaDept (.pi A B) (.pi A' B)
  | piR (A : TmDept S) {B B' : TmDept S} : BetaDept B B' → BetaDept (.pi A B) (.pi A B')
  | lamL {A A' : TmDept S} (b : TmDept S) : BetaDept A A' → BetaDept (.lam A b) (.lam A' b)
  | lamR (A : TmDept S) {b b' : TmDept S} : BetaDept b b' → BetaDept (.lam A b) (.lam A b')
  | appL {f f' : TmDept S} (a : TmDept S) : BetaDept f f' → BetaDept (.app f a) (.app f' a)
  | appR (f : TmDept S) {a a' : TmDept S} : BetaDept a a' → BetaDept (.app f a) (.app f a')

/-- **Definition (Conversion).** Conversion `A ≡ B` is the least congruence on terms that
contains the β-rule, the rules `fst (a, b) → a` and `snd (a, b) → b`, the erasure of an
annotation, and the δ-rule `c → d` for each definition `c := d`. The conversion rule infers
`Γ ⊢ t : B` from `Γ ⊢ t : A`, `Γ ⊢ B : s` and `A ≡ B`.

In Lean: the terms have no Σ-types, annotations or definitions, so conversion is the
β-equality `=_β` of the pure type systems, the least equivalence relation that contains
`BetaDept`. The conversion rule is the constructor `TypedDept.conv`. -/
@[book "def:dept-conversion"]
abbrev ConvDept (A B : TmDept S) : Prop := Relation.EqvGen BetaDept A B

theorem betaDept_sbDept {t t' : TmDept S} (h : BetaDept t t') (σ : ℕ → TmDept S) :
    BetaDept (sbDept σ t) (sbDept σ t') := by
  induction h generalizing σ with
  | beta A b a => rw [sbDept_beta]; exact .beta _ _ _
  | piL B _ ih => exact .piL _ (ih σ)
  | piR A _ ih => exact .piR _ (ih _)
  | lamL b _ ih => exact .lamL _ (ih σ)
  | lamR A _ ih => exact .lamR _ (ih _)
  | appL a _ ih => exact .appL _ (ih σ)
  | appR f _ ih => exact .appR _ (ih σ)

theorem convDept_sbDept {A B : TmDept S} (h : ConvDept A B) (σ : ℕ → TmDept S) :
    ConvDept (sbDept σ A) (sbDept σ B) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (betaDept_sbDept h σ)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem convDept_shiftDept {A B : TmDept S} (h : ConvDept A B) :
    ConvDept (shiftDept A) (shiftDept B) := by
  rw [shiftDept, shiftDept, renDept_eq_sbDept, renDept_eq_sbDept]
  exact convDept_sbDept h _

/-- **Definition (Pure type system), the typing rules.** The rules axiom, start, weakening,
product, abstraction, application and conversion.

In Lean: `TypedDept P Γ t C` is `Γ ⊢ t : C`. The new variable of start and weakening is the
index `0`, so the old terms are lifted by `shiftDept`, and `B[x := a]` in the rule of
application is `sbDept (consDept a .var) B`. -/
@[book "def:dept-pts"]
inductive TypedDept (P : PtsDept S) : List (TmDept S) → TmDept S → TmDept S → Prop
  | ax {s₁ s₂ : S} : P.Ax s₁ s₂ → TypedDept P [] (.sort s₁) (.sort s₂)
  | start {Γ : List (TmDept S)} {A : TmDept S} {s : S} :
      TypedDept P Γ A (.sort s) → TypedDept P (A :: Γ) (.var 0) (shiftDept A)
  | weak {Γ : List (TmDept S)} {t C A : TmDept S} {s : S} :
      TypedDept P Γ t C → TypedDept P Γ A (.sort s) →
      TypedDept P (A :: Γ) (shiftDept t) (shiftDept C)
  | pi {Γ : List (TmDept S)} {A B : TmDept S} {s₁ s₂ s₃ : S} :
      TypedDept P Γ A (.sort s₁) → TypedDept P (A :: Γ) B (.sort s₂) → P.Rl s₁ s₂ s₃ →
      TypedDept P Γ (.pi A B) (.sort s₃)
  | lam {Γ : List (TmDept S)} {A b B : TmDept S} {s : S} :
      TypedDept P (A :: Γ) b B → TypedDept P Γ (.pi A B) (.sort s) →
      TypedDept P Γ (.lam A b) (.pi A B)
  | app {Γ : List (TmDept S)} {f a A B : TmDept S} :
      TypedDept P Γ f (.pi A B) → TypedDept P Γ a A →
      TypedDept P Γ (.app f a) (sbDept (consDept a .var) B)
  | conv {Γ : List (TmDept S)} {t A B : TmDept S} {s : S} :
      TypedDept P Γ t A → TypedDept P Γ B (.sort s) → ConvDept A B → TypedDept P Γ t B

/-- A context in which each entry has a sort in the context after it. -/
inductive WfDept (P : PtsDept S) : List (TmDept S) → Prop
  | nil : WfDept P []
  | cons {Γ : List (TmDept S)} {A : TmDept S} {s : S} :
      WfDept P Γ → TypedDept P Γ A (.sort s) → WfDept P (A :: Γ)

variable {P : PtsDept S}

theorem typedDept_wf {Γ : List (TmDept S)} {t C : TmDept S} (h : TypedDept P Γ t C) :
    WfDept P Γ := by
  induction h with
  | ax _ => exact .nil
  | start h ih => exact .cons ih h
  | weak _ h ih _ => exact .cons ih h
  | pi _ _ _ ih _ => exact ih
  | lam _ _ _ ih => exact ih
  | app _ _ ih _ => exact ih
  | conv _ _ _ ih _ => exact ih

theorem typedDept_sort {Γ : List (TmDept S)} (hΓ : WfDept P Γ) {s₁ s₂ : S} (h : P.Ax s₁ s₂) :
    TypedDept P Γ (.sort s₁) (.sort s₂) := by
  induction hΓ with
  | nil => exact .ax h
  | cons _ hA ih => exact .weak ih hA

theorem typedDept_var {Γ : List (TmDept S)} (hΓ : WfDept P Γ) {i : ℕ} {A : TmDept S}
    (h : Γ[i]? = some A) : TypedDept P Γ (.var i) (liftDept (i + 1) A) := by
  induction hΓ generalizing i A with
  | nil => simp at h
  | cons _ hB ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact .start hB
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      exact .weak (ih h) hB

theorem typedDept_up {Γ Δ : List (TmDept S)} {σ : ℕ → TmDept S} {A : TmDept S} {s : S}
    (hσ : ∀ i B, Γ[i]? = some B → TypedDept P Δ (σ i) (sbDept σ (liftDept (i + 1) B)))
    (hA : TypedDept P Δ (sbDept σ A) (.sort s)) :
    ∀ i B, (A :: Γ)[i]? = some B →
      TypedDept P (sbDept σ A :: Δ) (upDept σ i) (sbDept (upDept σ) (liftDept (i + 1) B)) := by
  intro i B hB
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hB
    subst hB
    rw [liftDept_succ, liftDept_zero, sbDept_upDept_shiftDept]
    exact .start hA
  | succ i =>
    simp only [List.getElem?_cons_succ] at hB
    rw [liftDept_succ, sbDept_upDept_shiftDept]
    exact .weak (hσ i B hB) hA

theorem typedDept_pi_dom {Γ : List (TmDept S)} {t C : TmDept S} (h : TypedDept P Γ t C) :
    ∀ {A B : TmDept S}, t = .pi A B → ∃ s, TypedDept P Γ A (.sort s) := by
  induction h with
  | ax _ => intro _ _ e; cases e
  | start _ _ => intro _ _ e; cases e
  | weak _ hX ih _ =>
    intro A B e
    obtain ⟨A₀, B₀, rfl, rfl, rfl⟩ := renDept_eq_pi e
    obtain ⟨s, hs⟩ := ih rfl
    exact ⟨s, .weak hs hX⟩
  | pi hA _ _ _ _ => intro _ _ e; cases e; exact ⟨_, hA⟩
  | lam _ _ _ _ => intro _ _ e; cases e
  | app _ _ _ _ => intro _ _ e; cases e
  | conv _ _ _ ih _ => intro _ _ e; exact ih e

/-- Substitution, in the simultaneous form: a substitution that sends each index of `Γ` to a
term of the substituted type in `Δ` carries each judgement in `Γ` to `Δ`. -/
theorem typedDept_subst {Γ : List (TmDept S)} {t C : TmDept S} (h : TypedDept P Γ t C) :
    ∀ {Δ : List (TmDept S)} {σ : ℕ → TmDept S}, WfDept P Δ →
      (∀ i A, Γ[i]? = some A → TypedDept P Δ (σ i) (sbDept σ (liftDept (i + 1) A))) →
      TypedDept P Δ (sbDept σ t) (sbDept σ C) := by
  induction h with
  | ax hs => intro Δ σ hΔ _; exact typedDept_sort hΔ hs
  | start _ _ => intro Δ σ _ hσ; exact hσ 0 _ (by simp)
  | weak _ _ ih _ =>
    intro Δ σ hΔ hσ
    rw [sbDept_shiftDept, sbDept_shiftDept]
    refine ih hΔ fun i B hB => ?_
    have h' := hσ (i + 1) B (by simpa using hB)
    rw [liftDept_succ, sbDept_shiftDept] at h'
    exact h'
  | pi _ _ hr ih₁ ih₂ =>
    intro Δ σ hΔ hσ
    have hA := ih₁ hΔ hσ
    exact .pi hA (ih₂ (.cons hΔ hA) (typedDept_up hσ hA)) hr
  | lam _ _ ih₁ ih₂ =>
    intro Δ σ hΔ hσ
    have hP := ih₂ hΔ hσ
    obtain ⟨s₁, hA⟩ := typedDept_pi_dom hP rfl
    exact .lam (ih₁ (.cons hΔ hA) (typedDept_up hσ hA)) hP
  | app _ _ ih₁ ih₂ =>
    intro Δ σ hΔ hσ
    rw [sbDept_beta]
    exact .app (ih₁ hΔ hσ) (ih₂ hΔ hσ)
  | conv _ _ hc ih₁ ih₂ =>
    intro Δ σ hΔ hσ
    exact .conv (ih₁ hΔ hσ) (ih₂ hΔ hσ) (convDept_sbDept hc σ)

/-- Renaming, the case `σ = var ∘ ρ` of substitution. -/
theorem typedDept_rename {Γ Δ : List (TmDept S)} {t C : TmDept S} {ρ : ℕ → ℕ}
    (h : TypedDept P Γ t C) (hΔ : WfDept P Δ)
    (hρ : ∀ i A, Γ[i]? = some A → TypedDept P Δ (.var (ρ i)) (renDept ρ (liftDept (i + 1) A))) :
    TypedDept P Δ (renDept ρ t) (renDept ρ C) := by
  rw [renDept_eq_sbDept, renDept_eq_sbDept]
  refine typedDept_subst h hΔ fun i A hA => ?_
  rw [← renDept_eq_sbDept]
  exact hρ i A hA

theorem typedDept_thin {Γ : List (TmDept S)} {A₀ B₀ X : TmDept S} {s s₁ s₂ : S}
    (hB : TypedDept P (A₀ :: Γ) B₀ (.sort s₂)) (hX : TypedDept P Γ X (.sort s))
    (hA : TypedDept P Γ A₀ (.sort s₁)) :
    TypedDept P (shiftDept A₀ :: X :: Γ) (renDept (upRenUlc Nat.succ) B₀) (.sort s₂) := by
  have hA' : TypedDept P (X :: Γ) (shiftDept A₀) (.sort s₁) := .weak hA hX
  have hΔ : WfDept P (shiftDept A₀ :: X :: Γ) := .cons (.cons (typedDept_wf hX) hX) hA'
  refine typedDept_rename (C := .sort s₂) hB hΔ fun i B hB' => ?_
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hB'
    subst hB'
    rw [liftDept_succ, liftDept_zero, renDept_upRenUlc_shiftDept]
    exact .start hA'
  | succ i =>
    simp only [List.getElem?_cons_succ] at hB'
    rw [liftDept_succ, renDept_upRenUlc_shiftDept]
    exact typedDept_var hΔ (i := i + 2) (by simpa using hB')

/-- Generation for a Π-type. -/
theorem typedDept_gen_pi {Γ : List (TmDept S)} {t C : TmDept S} (h : TypedDept P Γ t C) :
    ∀ {A B : TmDept S}, t = .pi A B → ∃ s₁ s₂ s₃, P.Rl s₁ s₂ s₃ ∧
      TypedDept P Γ A (.sort s₁) ∧ TypedDept P (A :: Γ) B (.sort s₂) ∧
      ConvDept C (.sort s₃) := by
  induction h with
  | ax _ => intro _ _ e; cases e
  | start _ _ => intro _ _ e; cases e
  | weak _ hX ih _ =>
    intro A B e
    obtain ⟨A₀, B₀, rfl, rfl, rfl⟩ := renDept_eq_pi e
    obtain ⟨s₁, s₂, s₃, hr, hA, hB, hC⟩ := ih rfl
    exact ⟨s₁, s₂, s₃, hr, .weak hA hX, typedDept_thin hB hX hA, convDept_shiftDept hC⟩
  | pi hA hB hr _ _ => intro _ _ e; cases e; exact ⟨_, _, _, hr, hA, hB, .refl _⟩
  | lam _ _ _ _ => intro _ _ e; cases e
  | app _ _ _ _ => intro _ _ e; cases e
  | conv _ _ hc ih _ =>
    intro _ _ e
    obtain ⟨s₁, s₂, s₃, hr, hA, hB, hC⟩ := ih e
    exact ⟨s₁, s₂, s₃, hr, hA, hB, .trans _ _ _ (.symm _ _ hc) hC⟩

/-- Substitution of one term for the last variable of the context. -/
theorem typedDept_subst1 {Γ : List (TmDept S)} {A t C a : TmDept S}
    (h : TypedDept P (A :: Γ) t C) (ha : TypedDept P Γ a A) :
    TypedDept P Γ (sbDept (consDept a .var) t) (sbDept (consDept a .var) C) := by
  refine typedDept_subst h (typedDept_wf ha) fun i B hB => ?_
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hB
    subst hB
    rw [liftDept_succ, liftDept_zero, sbDept_cons_shiftDept, sbDept_var]
    exact ha
  | succ i =>
    simp only [List.getElem?_cons_succ] at hB
    rw [liftDept_succ, sbDept_cons_shiftDept, sbDept_var]
    exact typedDept_var (typedDept_wf ha) hB

theorem typedDept_type {Γ : List (TmDept S)} {t C : TmDept S} (h : TypedDept P Γ t C) :
    (∃ s, C = .sort s) ∨ ∃ s, TypedDept P Γ C (.sort s) := by
  induction h with
  | ax _ => exact .inl ⟨_, rfl⟩
  | start hA _ => exact .inr ⟨_, .weak hA hA⟩
  | weak _ hX ih _ =>
    rcases ih with ⟨s, rfl⟩ | ⟨s, hs⟩
    · exact .inl ⟨s, rfl⟩
    · exact .inr ⟨s, .weak hs hX⟩
  | pi _ _ _ _ _ => exact .inl ⟨_, rfl⟩
  | lam _ hP _ _ => exact .inr ⟨_, hP⟩
  | app _ ha ih _ =>
    rcases ih with ⟨s, e⟩ | ⟨s, hs⟩
    · cases e
    · obtain ⟨s₁, s₂, s₃, _, _, hB, _⟩ := typedDept_gen_pi hs rfl
      exact .inr ⟨s₂, typedDept_subst1 hB ha⟩
  | conv _ hB _ _ _ => exact .inr ⟨_, hB⟩

/-- **Lemma (Properties of every pure type system).** In every pure type system:
1. substitution: if `Γ, x : A, Δ ⊢ t : C` and `Γ ⊢ a : A`, then
   `Γ, Δ[x := a] ⊢ t[x := a] : C[x := a]`;
2. generation: if `Γ ⊢ t : C`, then the premises of the rule for the outer form of `t` hold,
   and `C` is β-equal to the type in its conclusion;
3. types are typed: if `Γ ⊢ t : C`, then `C` is a sort or `Γ ⊢ C : s` for a sort `s`;
4. Π-injectivity.

In Lean: substitution is stated in the simultaneous form (first conjunct), for a substitution
`σ` from `Γ` to a well formed context `Δ`, and in the form of the book with `Δ` empty (second
conjunct). Generation is stated for a Π-type only (third conjunct), and part 3 is the fourth
conjunct. Generation for the other forms and Π-injectivity are not stated. -/
@[book "lem:dept-pts-basic"]
theorem ptsBasicDept (P : PtsDept S) :
    (∀ {Γ Δ : List (TmDept S)} {t C : TmDept S} {σ : ℕ → TmDept S},
      TypedDept P Γ t C → WfDept P Δ →
      (∀ i A, Γ[i]? = some A → TypedDept P Δ (σ i) (sbDept σ (liftDept (i + 1) A))) →
      TypedDept P Δ (sbDept σ t) (sbDept σ C)) ∧
    (∀ {Γ : List (TmDept S)} {A t C a : TmDept S}, TypedDept P (A :: Γ) t C →
      TypedDept P Γ a A →
      TypedDept P Γ (sbDept (consDept a .var) t) (sbDept (consDept a .var) C)) ∧
    (∀ {Γ : List (TmDept S)} {A B C : TmDept S}, TypedDept P Γ (.pi A B) C →
      ∃ s₁ s₂ s₃, P.Rl s₁ s₂ s₃ ∧ TypedDept P Γ A (.sort s₁) ∧
        TypedDept P (A :: Γ) B (.sort s₂) ∧ ConvDept C (.sort s₃)) ∧
    (∀ {Γ : List (TmDept S)} {t C : TmDept S}, TypedDept P Γ t C →
      (∃ s, C = .sort s) ∨ ∃ s, TypedDept P Γ C (.sort s)) :=
  ⟨fun h hΔ hσ => typedDept_subst h hΔ hσ, typedDept_subst1, fun h => typedDept_gen_pi h rfl,
    typedDept_type⟩

/-- The arrow `A → B`, the Π-type `Πx:A.B` with `x` not free in `B`. -/
def arrDept (A B : TmDept S) : TmDept S := .pi A (shiftDept B)

/-- **Proposition (The arrow is a Π-type).** Let `x` be not free in `B`, and write `A → B` for
`Πx:A.B`. Then the rules ΠF, ΠI and ΠE for `A → B` are the rules for the function type, and
the rules →I and →E are their instances.

In Lean: in every pure type system, ΠE for `arrDept A B` gives `f a : B` (→E), ΠI gives
`λx:A.b : A → B` from `Γ, x : A ⊢ b : B` (→I), and ΠF gives `A → B` a sort from `Γ ⊢ B : s₂`
by weakening. That the premise of ΠF holds only if `Γ ⊢ B : s₂`, which needs strengthening, is
not stated. -/
@[book "prop:dept-arrow"]
theorem arrowDept (P : PtsDept S) {Γ : List (TmDept S)} {A B : TmDept S} :
    (∀ {f a : TmDept S}, TypedDept P Γ f (arrDept A B) → TypedDept P Γ a A →
      TypedDept P Γ (.app f a) B) ∧
    (∀ {b : TmDept S} {s : S}, TypedDept P (A :: Γ) b (shiftDept B) →
      TypedDept P Γ (arrDept A B) (.sort s) → TypedDept P Γ (.lam A b) (arrDept A B)) ∧
    (∀ {s₁ s₂ s₃ : S}, TypedDept P Γ A (.sort s₁) → TypedDept P Γ B (.sort s₂) →
      P.Rl s₁ s₂ s₃ → TypedDept P Γ (arrDept A B) (.sort s₃)) := by
  refine ⟨fun hf ha => ?_, fun hb hP => .lam hb hP, fun hA hB hr => .pi hA (.weak hB hA) hr⟩
  have h := TypedDept.app hf ha
  rwa [sbDept_cons_shiftDept, sbDept_var] at h

/-! ### The λ-cube -/

/-- The sorts `*` and `□` of the λ-cube. -/
inductive SortDept : Type
  | star : SortDept
  | box : SortDept
  deriving DecidableEq

/-- The system of the λ-cube with the axiom `* : □`, the rule `(*, *)`, and the rules
`(□, *)`, `(*, □)` and `(□, □)` when `b₁`, `b₂` and `b₃` are true. A rule `(s₁, s₂)` stands for
`(s₁, s₂, s₂)`. -/
def cubeDept (b₁ b₂ b₃ : Bool) : PtsDept SortDept where
  Ax s₁ s₂ := s₁ = .star ∧ s₂ = .box
  Rl s₁ s₂ s₃ := s₂ = s₃ ∧ ((s₁ = .star ∧ s₂ = .star) ∨ (b₁ = true ∧ s₁ = .box ∧ s₂ = .star) ∨
    (b₂ = true ∧ s₁ = .star ∧ s₂ = .box) ∨ (b₃ = true ∧ s₁ = .box ∧ s₂ = .box))

/-- **Definition (Calculus of constructions).** The calculus of constructions `λC` is the pure
type system with the sorts `*` and `□`, the axiom `* : □`, and the four rules `(*, *)`,
`(□, *)`, `(*, □)` and `(□, □)`.

In Lean: the corner of `cubeDept` with all three flags true. -/
@[book "def:dept-coc"]
def cocDept : PtsDept SortDept := cubeDept true true true

theorem typedDept_mono {S : Type} {P Q : PtsDept S} (hAx : ∀ s₁ s₂, P.Ax s₁ s₂ → Q.Ax s₁ s₂)
    (hRl : ∀ s₁ s₂ s₃, P.Rl s₁ s₂ s₃ → Q.Rl s₁ s₂ s₃) {Γ : List (TmDept S)} {t C : TmDept S}
    (h : TypedDept P Γ t C) : TypedDept Q Γ t C := by
  induction h with
  | ax hs => exact .ax (hAx _ _ hs)
  | start _ ih => exact .start ih
  | weak _ _ ih₁ ih₂ => exact .weak ih₁ ih₂
  | pi _ _ hr ih₁ ih₂ => exact .pi ih₁ ih₂ (hRl _ _ _ hr)
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | conv _ _ hc ih₁ ih₂ => exact .conv ih₁ ih₂ hc

theorem cubeDept_mono {b₁ b₂ b₃ b₁' b₂' b₃' : Bool} (h₁ : b₁ = true → b₁' = true)
    (h₂ : b₂ = true → b₂' = true) (h₃ : b₃ = true → b₃' = true) {Γ : List (TmDept SortDept)}
    {t C : TmDept SortDept} (h : TypedDept (cubeDept b₁ b₂ b₃) Γ t C) :
    TypedDept (cubeDept b₁' b₂' b₃') Γ t C := by
  refine typedDept_mono (P := cubeDept b₁ b₂ b₃) (Q := cubeDept b₁' b₂' b₃')
    (fun _ _ hs => hs) ?_ h
  rintro s₁ s₂ s₃ ⟨e, hr | ⟨hb, hr⟩ | ⟨hb, hr⟩ | ⟨hb, hr⟩⟩
  exacts [⟨e, .inl hr⟩, ⟨e, .inr (.inl ⟨h₁ hb, hr⟩)⟩, ⟨e, .inr (.inr (.inl ⟨h₂ hb, hr⟩))⟩,
    ⟨e, .inr (.inr (.inr ⟨h₃ hb, hr⟩))⟩]

/-- The term `λB:*. λx:B. x`. -/
def polyIdDept : TmDept SortDept := .lam (.sort .star) (.lam (.var 0) (.var 0))

/-- The type `ΠB:*. B → B`. -/
def polyIdTyDept : TmDept SortDept := .pi (.sort .star) (.pi (.var 0) (.var 1))

/-- The term `λx:A. A`, in the context `A : *`. -/
def famDept : TmDept SortDept := .lam (.var 0) (.var 1)

/-- The kind `A → *`, in the context `A : *`. -/
def famTyDept : TmDept SortDept := .pi (.var 0) (.sort .star)

/-- The term `λB:*. B → B`. -/
def opDept : TmDept SortDept := .lam (.sort .star) (.pi (.var 0) (.var 1))

/-- The kind `* → *`. -/
def opTyDept : TmDept SortDept := .pi (.sort .star) (.sort .star)

theorem cubeDept_polyId (b₂ b₃ : Bool) :
    TypedDept (cubeDept true b₂ b₃) [.sort .star] polyIdDept polyIdTyDept := by
  have dA : TypedDept (cubeDept true b₂ b₃) [] (.sort .star) (.sort .box) := .ax ⟨rfl, rfl⟩
  have d1 := TypedDept.weak dA dA
  have dB := TypedDept.start d1
  have dx := TypedDept.start dB
  have dB' := TypedDept.weak dB dB
  have hss : (cubeDept true b₂ b₃).Rl .star .star .star := ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  have hbs : (cubeDept true b₂ b₃).Rl .box .star .star := ⟨rfl, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
  have dP := TypedDept.pi dB dB' hss
  exact .lam (.lam dx dP) (.pi d1 dP hbs)

theorem cubeDept_fam (b₁ b₃ : Bool) :
    TypedDept (cubeDept b₁ true b₃) [.sort .star] famDept famTyDept := by
  have dA : TypedDept (cubeDept b₁ true b₃) [] (.sort .star) (.sort .box) := .ax ⟨rfl, rfl⟩
  have d1 := TypedDept.weak dA dA
  have dA0 := TypedDept.start dA
  have dS := TypedDept.weak d1 dA0
  have dV := TypedDept.weak dA0 dA0
  have hsb : (cubeDept b₁ true b₃).Rl .star .box .box :=
    ⟨rfl, .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))⟩
  exact .lam dV (.pi dA0 dS hsb)

theorem cubeDept_op (b₁ b₂ : Bool) :
    TypedDept (cubeDept b₁ b₂ true) [.sort .star] opDept opTyDept := by
  have dA : TypedDept (cubeDept b₁ b₂ true) [] (.sort .star) (.sort .box) := .ax ⟨rfl, rfl⟩
  have d1 := TypedDept.weak dA dA
  have dB := TypedDept.start d1
  have dB' := TypedDept.weak dB dB
  have d2 := TypedDept.weak d1 d1
  have hss : (cubeDept b₁ b₂ true).Rl .star .star .star := ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  have hbb : (cubeDept b₁ b₂ true).Rl .box .box .box :=
    ⟨rfl, .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))⟩
  exact .lam (.pi dB dB' hss) (.pi d1 d2 hbb)

/-- **Theorem (The λ-cube).**
1. If two systems of the cube have rule sets `R ⊆ R'`, then each judgement derivable with `R`
   is derivable with `R'`.
2. In the context `A : *`, the term `λB:*. λx:B. x` has a type exactly in the systems with
   `(□, *)`, the term `λx:A. A` exactly in those with `(*, □)`, and the term `λB:*. B → B`
   exactly in those with `(□, □)`.

In Lean: part 1 is the first conjunct, with the inclusion of rule sets read on the three
flags. Of part 2 the theorem states the half that gives the three terms the types
`ΠB:*. B → B`, `A → *` and `* → *` in each system with the rule; that they have no type in the
other systems, and so that the eight systems type eight different sets of terms, is not
stated. -/
@[book "thm:dept-cube"]
theorem lambdaCubeDept :
    (∀ {b₁ b₂ b₃ b₁' b₂' b₃' : Bool}, (b₁ = true → b₁' = true) → (b₂ = true → b₂' = true) →
      (b₃ = true → b₃' = true) → ∀ {Γ : List (TmDept SortDept)} {t C : TmDept SortDept},
        TypedDept (cubeDept b₁ b₂ b₃) Γ t C → TypedDept (cubeDept b₁' b₂' b₃') Γ t C) ∧
    (∀ b₂ b₃, TypedDept (cubeDept true b₂ b₃) [.sort .star] polyIdDept polyIdTyDept) ∧
    (∀ b₁ b₃, TypedDept (cubeDept b₁ true b₃) [.sort .star] famDept famTyDept) ∧
    (∀ b₁ b₂, TypedDept (cubeDept b₁ b₂ true) [.sort .star] opDept opTyDept) :=
  ⟨fun h₁ h₂ h₃ _ _ _ h => cubeDept_mono h₁ h₂ h₃ h, cubeDept_polyId, cubeDept_fam,
    cubeDept_op⟩

/-! ### Bidirectional checking -/

/-- The terms of bidirectional checking: a λ has no domain, and `ann c A` is the annotation
`(c : A)`. Which terms are checkable and which are inferable is fixed by the rules of
`ElabDept`. -/
inductive BtmDept (S : Type) : Type
  | var : ℕ → BtmDept S
  | sort : S → BtmDept S
  | pi : BtmDept S → BtmDept S → BtmDept S
  | lam : BtmDept S → BtmDept S
  | app : BtmDept S → BtmDept S → BtmDept S
  | ann : BtmDept S → BtmDept S → BtmDept S

/-- The bidirectional rules with their elaborated terms: `ElabDept P true Γ e e' A` is
`Γ ⊢ e ⇒ A` with `e' = e*`, and `ElabDept P false Γ c c' A` is `Γ ⊢ c ⇐ A` with `c' = c^A`.
The premises `e ⇒ Πx:A.B` and `A ⇒ s` ask for a Π-type and a sort literally. -/
inductive ElabDept (P : PtsDept S) :
    Bool → List (TmDept S) → BtmDept S → TmDept S → TmDept S → Prop
  | var {Γ : List (TmDept S)} {i : ℕ} {A : TmDept S} :
      Γ[i]? = some A → ElabDept P true Γ (.var i) (.var i) (liftDept (i + 1) A)
  | sort {Γ : List (TmDept S)} {s₁ s₂ : S} :
      P.Ax s₁ s₂ → ElabDept P true Γ (.sort s₁) (.sort s₁) (.sort s₂)
  | pi {Γ : List (TmDept S)} {A B : BtmDept S} {A' B' : TmDept S} {s₁ s₂ s₃ : S} :
      ElabDept P true Γ A A' (.sort s₁) → ElabDept P true (A' :: Γ) B B' (.sort s₂) →
      P.Rl s₁ s₂ s₃ → ElabDept P true Γ (.pi A B) (.pi A' B') (.sort s₃)
  | app {Γ : List (TmDept S)} {e c : BtmDept S} {e' c' A B : TmDept S} :
      ElabDept P true Γ e e' (.pi A B) → ElabDept P false Γ c c' A →
      ElabDept P true Γ (.app e c) (.app e' c') (sbDept (consDept c' .var) B)
  | ann {Γ : List (TmDept S)} {c A : BtmDept S} {c' A' : TmDept S} {s : S} :
      ElabDept P true Γ A A' (.sort s) → ElabDept P false Γ c c' A' →
      ElabDept P true Γ (.ann c A) c' A'
  | lam {Γ : List (TmDept S)} {c : BtmDept S} {c' A B : TmDept S} :
      ElabDept P false (A :: Γ) c c' B → ElabDept P false Γ (.lam c) (.lam A c') (.pi A B)
  | switch {Γ : List (TmDept S)} {e : BtmDept S} {e' A A' : TmDept S} :
      ElabDept P true Γ e e' A' → ConvDept A' A → ElabDept P false Γ e e' A

theorem elabDept_sound {m : Bool} {Γ : List (TmDept S)} {e : BtmDept S} {e' A : TmDept S}
    (h : ElabDept P m Γ e e' A) : WfDept P Γ →
      (m = true → TypedDept P Γ e' A) ∧
      (m = false → ∀ s, TypedDept P Γ A (.sort s) → TypedDept P Γ e' A) := by
  induction h with
  | var hA => exact fun hΓ => ⟨fun _ => typedDept_var hΓ hA, (fun e => nomatch e)⟩
  | sort hs => exact fun hΓ => ⟨fun _ => typedDept_sort hΓ hs, (fun e => nomatch e)⟩
  | pi _ _ hr ih₁ ih₂ =>
    intro hΓ
    have hA := (ih₁ hΓ).1 rfl
    have hB := (ih₂ (.cons hΓ hA)).1 rfl
    exact ⟨fun _ => .pi hA hB hr, (fun e => nomatch e)⟩
  | app _ _ ih₁ ih₂ =>
    intro hΓ
    have hf := (ih₁ hΓ).1 rfl
    rcases typedDept_type hf with ⟨s, e⟩ | ⟨s, hs⟩
    · cases e
    · obtain ⟨s₁, _, _, _, hA, _, _⟩ := typedDept_gen_pi hs rfl
      exact ⟨fun _ => .app hf ((ih₂ hΓ).2 rfl s₁ hA), (fun e => nomatch e)⟩
  | ann _ _ ih₁ ih₂ =>
    intro hΓ
    have hA := (ih₁ hΓ).1 rfl
    exact ⟨fun _ => (ih₂ hΓ).2 rfl _ hA, (fun e => nomatch e)⟩
  | lam _ ih =>
    intro hΓ
    refine ⟨(fun e => nomatch e), fun _ s hP => ?_⟩
    obtain ⟨s₁, s₂, _, _, hA, hB, _⟩ := typedDept_gen_pi hP rfl
    exact .lam ((ih (.cons hΓ hA)).2 rfl s₂ hB) hP
  | switch _ hc ih =>
    intro hΓ
    exact ⟨(fun e => nomatch e), fun _ s hA => .conv ((ih hΓ).1 rfl) hA hc⟩

/-- **Theorem (Bidirectional checking is sound and complete).**
1. Soundness: if `Γ ⊢ e ⇒ A`, then `Γ ⊢ e* : A`, and if `Γ ⊢ c ⇐ A` with `A` a type, then
   `Γ ⊢ c^A : A`.
2. Completeness: a term `t` in normal form with `Γ ⊢ t : A` checks against each `A' ≡ A` once
   the domains of its λ are removed.

In Lean: part 1 for any pure type system and a well formed context, for the terms without
Σ-types, pairs and projections, with `≡` the β-equality. The premises `e ⇒ Πx:A.B` and
`A ⇒ s` ask for a Π-type and a sort literally, in place of a type that normalizes to one.
Part 2 is not stated. -/
@[book "thm:dept-bidirectional"]
theorem bidirectionalDept (P : PtsDept S) {Γ : List (TmDept S)} (hΓ : WfDept P Γ) :
    (∀ {e : BtmDept S} {e' A : TmDept S}, ElabDept P true Γ e e' A → TypedDept P Γ e' A) ∧
    (∀ {c : BtmDept S} {c' A : TmDept S} {s : S}, ElabDept P false Γ c c' A →
      TypedDept P Γ A (.sort s) → TypedDept P Γ c' A) :=
  ⟨fun h => (elabDept_sound h hΓ).1 rfl, fun h hA => (elabDept_sound h hΓ).2 rfl _ hA⟩

end Math3.F7
