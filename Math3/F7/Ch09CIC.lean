/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Relation
import Math3.Core

/-!
# F7 Chapter 9: The Calculus of Inductive Constructions

The statements of Chapter 9 of F7 Type Theory.

The kernel of the chapter checks the calculus with `Prop`, `Type u`, Π-types, inductive types,
recursors and definitions. Here it is modelled on a fragment. The types `TyCic` are built from
`Nat` and arrows. The terms `TmCic` have indices for the variables, as in Chapter 1, the constants
`const c` of a global environment `EnvCic`, abstraction, application, and the three constants
`zero`, `succ` and `natRec A` of the declaration of `Nat`, where `natRec A` is `Nat.rec` at
the constant motive `λ _. A`. A declaration of the environment is an axiom or a definition.
The judgement is `HasTypeCic E Γ t A`, a well-formed environment is `WfEnvCic E`, and `StepCic E`
is the union of the β-steps, the δ-steps of the definitions of `E` and the two ι-steps of
`Nat.rec`, closed under the term formers. The kernel of the fragment is `inferCic`, with the check
`checkEnvCic` of an environment.

The fragment leaves out the sorts, the dependent Π-types, the conversion rule (no simple type has a
redex, so conversion of types is equality), the η-equation, motives that depend on the major
premise, and inductive declarations other than `Nat`. The inductive declarations of the chapter are
then Lean's own: `VecCic` with the conditions that Lean checks, the refused declarations `Big` and
`D`, the trees and forests `TFCic` as one family over `Bool`, and the rose trees `RoseCic` with
their mutual translation `RoseMCic` and `RoseListCic`.

The weak head normal form `alg:cic-whnf` is `whnfCic`, with `δ = false` for the variant without
δ at the head.

These statements are not stated here: `def:cic-guard`, `thm:cic-confluence`, `thm:cic-sn`,
`prop:cic-recursor-guard`, `prop:cic-transitivity`, `prop:cic-abel-coquand` and `alg:cic-defeq`.
-/

namespace Math3.F7

open Relation

universe u

/-! ### The fragment of the kernel -/

/-- **Definition (the rules), the types of the fragment.** The types of the fragment are `Nat` and
the arrows `A → B`, the Π-types `Πx:A.B` in which `x` is not free in `B`.

In Lean: the types are `Nat` and the arrows `A → B`. -/
inductive TyCic : Type
  | nat : TyCic
  | arr (A B : TyCic) : TyCic
  deriving DecidableEq

/-- **Definition (the rules), the terms of the fragment.** The terms are
`t ::= x | c | λx:A.t | t t`, with the constants `Nat.zero`, `Nat.succ` and `Nat.rec` of the
declaration of `Nat`.

In Lean: a variable is an index `var i`, a constant of the environment is `const c` with a natural
number `c` for its name, and `natRec A` is `Nat.rec` at the constant motive `λ _. A`, with its
arguments taken by application. -/
inductive TmCic : Type
  | var (i : ℕ) : TmCic
  | const (c : ℕ) : TmCic
  | lam (A : TyCic) (b : TmCic) : TmCic
  | app (f a : TmCic) : TmCic
  | zero : TmCic
  | succ : TmCic
  | natRec (A : TyCic) : TmCic
  deriving DecidableEq

/-- **Definition (global environment), the declarations.** A declaration is an axiom `c : A` or a
definition `c : A := t`.

In Lean: the declaration of `Nat` is built into the terms.

Partial: The inductive declarations of the book are left out. -/
inductive DeclCic : Type
  | ax (A : TyCic) : DeclCic
  | defn (A : TyCic) (t : TmCic) : DeclCic

/-- The declared type of a declaration. -/
def DeclCic.ty : DeclCic → TyCic
  | .ax A => A
  | .defn A _ => A

/-- **Definition (global environment).** A global environment is a finite list of declarations,
the last one first.

In Lean: a list of pairs of a name and a declaration. -/
abbrev EnvCic : Type := List (ℕ × DeclCic)

/-- The declaration of a name in an environment, the last one found first. -/
def lookupCic : EnvCic → ℕ → Option DeclCic
  | [], _ => none
  | (d, D) :: E, c => if c = d then some D else lookupCic E c

/-- A context, the type of the variable `i` at the position `i`. -/
abbrev CtxCic : Type := List TyCic

/-- **Definition (the rules), the judgement.** The judgement `E; Γ ⊢ t : A` is given by the rules
var, const, λ and app, with the types of `Nat.zero`, `Nat.succ` and
`Nat.rec : A → (Nat → A → A) → Nat → A`.

In Lean: the rules are those of a fragment without sorts. Conversion of simple types is equality, so
there is no conversion rule. The conditions that `E` and `Γ` are well formed are not part of the
rules: `WfEnvCic E` is a hypothesis of the theorems that need it, and each simple type is a type.

Partial: The sorts, the dependent Π-types and the conversion rule of the book are left out. -/
inductive HasTypeCic (E : EnvCic) : CtxCic → TmCic → TyCic → Prop
  | var {Γ : CtxCic} {i : ℕ} {A : TyCic} : Γ[i]? = some A → HasTypeCic E Γ (.var i) A
  | const {Γ : CtxCic} {c : ℕ} {D : DeclCic} :
      lookupCic E c = some D → HasTypeCic E Γ (.const c) D.ty
  | lam {Γ : CtxCic} {A B : TyCic} {b : TmCic} :
      HasTypeCic E (A :: Γ) b B → HasTypeCic E Γ (.lam A b) (.arr A B)
  | app {Γ : CtxCic} {A B : TyCic} {f a : TmCic} :
      HasTypeCic E Γ f (.arr A B) → HasTypeCic E Γ a A → HasTypeCic E Γ (.app f a) B
  | zero {Γ : CtxCic} : HasTypeCic E Γ .zero .nat
  | succ {Γ : CtxCic} : HasTypeCic E Γ .succ (.arr .nat .nat)
  | natRec {Γ : CtxCic} {A : TyCic} :
      HasTypeCic E Γ (.natRec A) (.arr A (.arr (.arr .nat (.arr A A)) (.arr .nat A)))

/-- **Definition (global environment), well formed.** A name is declared at most once, each
declaration uses only the constants declared before it, and for a definition `c : A := t`, the
term `t` has the type `A` in the environment before it.

In Lean: a type of the fragment is always a type, so an axiom needs only a new name. -/
inductive WfEnvCic : EnvCic → Prop
  | nil : WfEnvCic []
  | ax {E : EnvCic} {c : ℕ} {A : TyCic} :
      WfEnvCic E → lookupCic E c = none → WfEnvCic ((c, .ax A) :: E)
  | defn {E : EnvCic} {c : ℕ} {A : TyCic} {t : TmCic} :
      WfEnvCic E → lookupCic E c = none → HasTypeCic E [] t A → WfEnvCic ((c, .defn A t) :: E)

/-- Lifting a renaming under a binder. -/
def upRenCic (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Renaming the variables of a term. -/
def renCic (ρ : ℕ → ℕ) : TmCic → TmCic
  | .var i => .var (ρ i)
  | .const c => .const c
  | .lam A b => .lam A (renCic (upRenCic ρ) b)
  | .app f a => .app (renCic ρ f) (renCic ρ a)
  | .zero => .zero
  | .succ => .succ
  | .natRec A => .natRec A

/-- Lifting a substitution under a binder. -/
def upCic (σ : ℕ → TmCic) : ℕ → TmCic
  | 0 => .var 0
  | n + 1 => renCic Nat.succ (σ n)

/-- Simultaneous substitution of terms for the variables. -/
def sbCic (σ : ℕ → TmCic) : TmCic → TmCic
  | .var i => σ i
  | .const c => .const c
  | .lam A b => .lam A (sbCic (upCic σ) b)
  | .app f a => .app (sbCic σ f) (sbCic σ a)
  | .zero => .zero
  | .succ => .succ
  | .natRec A => .natRec A

/-- The substitution that sends `0` to `a` and `n + 1` to `σ n`. -/
def consCic (a : TmCic) (σ : ℕ → TmCic) : ℕ → TmCic
  | 0 => a
  | n + 1 => σ n

/-- The term `b[x := a]`, for the body `b` of an abstraction. -/
def instCic (b a : TmCic) : TmCic :=
  sbCic (consCic a .var) b

/-- **Definition (the rules), the steps.** The steps of `→` are the β-steps
`(λx:A.b) a → b[x := a]`, the δ-steps `c → t` for each definition `c : A := t` of `E`, and the
ι-steps `Nat.rec z s Nat.zero → z` and `Nat.rec z s (Nat.succ n) → s n (Nat.rec z s n)`, in any
part of a term.

In Lean: the η-equation is not a step, as in the book. -/
inductive StepCic (E : EnvCic) : TmCic → TmCic → Prop
  | beta {A : TyCic} {b a : TmCic} : StepCic E (.app (.lam A b) a) (instCic b a)
  | delta {c : ℕ} {A : TyCic} {t : TmCic} :
      lookupCic E c = some (.defn A t) → StepCic E (.const c) t
  | iotaZero {A : TyCic} {z s : TmCic} : StepCic E (.app (.app (.app (.natRec A) z) s) .zero) z
  | iotaSucc {A : TyCic} {z s n : TmCic} :
      StepCic E (.app (.app (.app (.natRec A) z) s) (.app .succ n))
        (.app (.app s n) (.app (.app (.app (.natRec A) z) s) n))
  | lam {A : TyCic} {b b' : TmCic} : StepCic E b b' → StepCic E (.lam A b) (.lam A b')
  | appL {f f' a : TmCic} : StepCic E f f' → StepCic E (.app f a) (.app f' a)
  | appR {f a a' : TmCic} : StepCic E a a' → StepCic E (.app f a) (.app f a')

/-! ### Renaming, substitution and weakening -/

theorem hasTypeCic_renCic {E : EnvCic} {Γ : CtxCic} {t : TmCic} {A : TyCic}
    (h : HasTypeCic E Γ t A) : ∀ {Δ : CtxCic} {ρ : ℕ → ℕ},
    (∀ i B, Γ[i]? = some B → Δ[ρ i]? = some B) → HasTypeCic E Δ (renCic ρ t) A := by
  induction h with
  | var hi => intro Δ ρ hρ; exact .var (hρ _ _ hi)
  | const hc => intro Δ ρ _; exact .const hc
  | lam _ ih =>
    intro Δ ρ hρ
    refine .lam (ih ?_)
    intro i B hi
    cases i with
    | zero => simpa [upRenCic] using hi
    | succ n => simpa [upRenCic] using hρ n B (by simpa using hi)
  | app _ _ ihf iha => intro Δ ρ hρ; exact .app (ihf hρ) (iha hρ)
  | zero => intro _ _ _; exact .zero
  | succ => intro _ _ _; exact .succ
  | natRec => intro _ _ _; exact .natRec

theorem hasTypeCic_sbCic {E : EnvCic} {Γ : CtxCic} {t : TmCic} {A : TyCic}
    (h : HasTypeCic E Γ t A) : ∀ {Δ : CtxCic} {σ : ℕ → TmCic},
    (∀ i B, Γ[i]? = some B → HasTypeCic E Δ (σ i) B) → HasTypeCic E Δ (sbCic σ t) A := by
  induction h with
  | var hi => intro Δ σ hσ; exact hσ _ _ hi
  | const hc => intro Δ σ _; exact .const hc
  | lam _ ih =>
    intro Δ σ hσ
    refine .lam (ih ?_)
    intro i B hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact .var (by simp)
    | succ n =>
      exact hasTypeCic_renCic (hσ n B (by simpa using hi)) (fun j C hj => by simpa using hj)
  | app _ _ ihf iha => intro Δ σ hσ; exact .app (ihf hσ) (iha hσ)
  | zero => intro _ _ _; exact .zero
  | succ => intro _ _ _; exact .succ
  | natRec => intro _ _ _; exact .natRec

/-- The substitution lemma for a β-step. -/
theorem hasTypeCic_instCic {E : EnvCic} {Γ : CtxCic} {A B : TyCic} {b a : TmCic}
    (hb : HasTypeCic E (A :: Γ) b B) (ha : HasTypeCic E Γ a A) :
    HasTypeCic E Γ (instCic b a) B := by
  refine hasTypeCic_sbCic hb ?_
  intro i C hi
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact ha
  | succ n => exact .var (by simpa using hi)

theorem getElem?_append_of_cic {Γ Δ : CtxCic} {A : TyCic} :
    ∀ {i : ℕ}, Γ[i]? = some A → (Γ ++ Δ)[i]? = some A := by
  induction Γ with
  | nil => intro i h; simp at h
  | cons B Γ ih =>
    intro i h
    cases i with
    | zero => simpa using h
    | succ n => simpa using ih (by simpa using h)

/-- Weakening at the end of the context. -/
theorem hasTypeCic_append {E : EnvCic} {Γ : CtxCic} {t : TmCic} {A : TyCic}
    (h : HasTypeCic E Γ t A) (Δ : CtxCic) : HasTypeCic E (Γ ++ Δ) t A := by
  induction h with
  | var hi => exact .var (getElem?_append_of_cic hi)
  | const hc => exact .const hc
  | lam _ ih => exact .lam ih
  | app _ _ ihf iha => exact .app ihf iha
  | zero => exact .zero
  | succ => exact .succ
  | natRec => exact .natRec

/-- Weakening of the environment. -/
theorem hasTypeCic_env {E E' : EnvCic} {Γ : CtxCic} {t : TmCic} {A : TyCic}
    (h : HasTypeCic E Γ t A) (hE : ∀ c D, lookupCic E c = some D → lookupCic E' c = some D) :
    HasTypeCic E' Γ t A := by
  induction h with
  | var hi => exact .var hi
  | const hc => exact .const (hE _ _ hc)
  | lam _ ih => exact .lam ih
  | app _ _ ihf iha => exact .app ihf iha
  | zero => exact .zero
  | succ => exact .succ
  | natRec => exact .natRec

theorem lookupCic_cons_of_none {E : EnvCic} {c : ℕ} {D : DeclCic} (hc : lookupCic E c = none) :
    ∀ c' D', lookupCic E c' = some D' → lookupCic ((c, D) :: E) c' = some D' := by
  intro c' D' h
  by_cases hcc : c' = c
  · subst hcc
    rw [hc] at h
    cases h
  · simp [lookupCic, hcc, h]

/-- In a well-formed environment, the value of a definition has its declared type. -/
theorem lookupCic_defn {E : EnvCic} (hE : WfEnvCic E) {c : ℕ} {A : TyCic} {t : TmCic} :
    lookupCic E c = some (.defn A t) → HasTypeCic E [] t A := by
  induction hE with
  | nil => intro h; simp [lookupCic] at h
  | @ax E d B _ hd ih =>
    intro h
    by_cases hcd : c = d
    · simp [lookupCic, hcd] at h
    · have h' : lookupCic E c = some (.defn A t) := by simpa [lookupCic, hcd] using h
      exact hasTypeCic_env (ih h') (lookupCic_cons_of_none hd)
  | @defn E d B s _ hd hs ih =>
    intro h
    by_cases hcd : c = d
    · have h' : DeclCic.defn B s = .defn A t := by simpa [lookupCic, hcd] using h
      cases h'
      exact hasTypeCic_env hs (lookupCic_cons_of_none hd)
    · have h' : lookupCic E c = some (.defn A t) := by simpa [lookupCic, hcd] using h
      exact hasTypeCic_env (ih h') (lookupCic_cons_of_none hd)

/-! ### Metatheory of the fragment -/

/-- **Theorem (subject reduction).** If `E; Γ ⊢ t : C` and `t → t'`, then `E; Γ ⊢ t' : C`.

In Lean: for the fragment, with `E` well formed. The three cases at the root are the β-step, the
δ-step and the two ι-steps of `Nat.rec`; the other cases are the steps inside a part.

Partial: The recursors of other inductive types and the dependent types of the book are left out. -/
theorem subjectReductionCic {E : EnvCic} (hE : WfEnvCic E) {t t' : TmCic}
    (hs : StepCic E t t') :
    ∀ {Γ : CtxCic} {C : TyCic}, HasTypeCic E Γ t C → HasTypeCic E Γ t' C := by
  induction hs with
  | beta =>
    intro Γ C h
    cases h with
    | app hf ha =>
      cases hf with
      | lam hb => exact hasTypeCic_instCic hb ha
  | delta hc =>
    intro Γ C h
    cases h with
    | const hc' =>
      rw [hc] at hc'
      cases hc'
      exact hasTypeCic_append (lookupCic_defn hE hc) Γ
  | iotaZero =>
    intro Γ C h
    cases h with
    | app h1 _ =>
      cases h1 with
      | app h3 _ =>
        cases h3 with
        | app h5 hz =>
          cases h5 with
          | natRec => exact hz
  | iotaSucc =>
    intro Γ C h
    cases h with
    | app h1 h2 =>
      cases h1 with
      | app h3 hs =>
        cases h3 with
        | app h5 hz =>
          cases h5 with
          | natRec =>
            cases h2 with
            | app h7 hn =>
              cases h7 with
              | succ => exact .app (.app hs hn) (.app (.app (.app .natRec hz) hs) hn)
  | lam _ ih =>
    intro Γ C h
    cases h with
    | lam hb => exact .lam (ih hb)
  | appL _ ih =>
    intro Γ C h
    cases h with
    | app hf ha => exact .app (ih hf) ha
  | appR _ ih =>
    intro Γ C h
    cases h with
    | app hf ha => exact .app hf (ih ha)

/-- Subject reduction for `↠`, the reflexive and transitive closure of `→`. -/
theorem subjectReductionCic_rtg {E : EnvCic} (hE : WfEnvCic E) {t t' : TmCic}
    (hs : ReflTransGen (StepCic E) t t') {Γ : CtxCic} {C : TyCic} (h : HasTypeCic E Γ t C) :
    HasTypeCic E Γ t' C := by
  induction hs with
  | refl => exact h
  | tail _ hst ih => exact subjectReductionCic hE hst ih

/-- **Proposition (uniqueness of types).** If `E; Γ ⊢ t : A` and `E; Γ ⊢ t : B`, then `A ≡ B`.

In Lean: for the fragment, where `A ≡ B` is the equality `A = B` of simple types. -/
theorem uniqueTypeCic {E : EnvCic} {Γ : CtxCic} {t : TmCic} {A B : TyCic}
    (hA : HasTypeCic E Γ t A) (hB : HasTypeCic E Γ t B) : A = B := by
  induction hA generalizing B with
  | var hi =>
    cases hB with
    | var hj => rw [hi] at hj; cases hj; rfl
  | const hc =>
    cases hB with
    | const hd => rw [hc] at hd; cases hd; rfl
  | lam _ ih =>
    cases hB with
    | lam hb => rw [ih hb]
  | app _ _ ihf _ =>
    cases hB with
    | app hf _ => cases ihf hf; rfl
  | zero => cases hB; rfl
  | succ => cases hB; rfl
  | natRec => cases hB; rfl

/-! ### The kernel of the fragment -/

/-- **Algorithm (a kernel for the calculus).** The type of a term, by the rules read from the
bottom up: a variable or a constant has its type, an abstraction the arrow to the type of its
body, and an application `f a` the codomain of the type of `f`, when the type of `a` is its domain.

In Lean: for the fragment, where the test of conversion in step 5 is equality of simple types, so
no weak head normal form is needed. The kernel returns `none` where the book prints the rule that
fails, and it prints no judgements. -/
def inferCic (E : EnvCic) : CtxCic → TmCic → Option TyCic
  | Γ, .var i => Γ[i]?
  | _, .const c => (lookupCic E c).map DeclCic.ty
  | Γ, .lam A b => (inferCic E (A :: Γ) b).map (TyCic.arr A)
  | Γ, .app f a =>
    match inferCic E Γ f with
    | some (.arr A B) =>
      match inferCic E Γ a with
      | some A' => if A = A' then some B else none
      | none => none
    | _ => none
  | _, .zero => some .nat
  | _, .succ => some (.arr .nat .nat)
  | _, .natRec A => some (.arr A (.arr (.arr .nat (.arr A A)) (.arr .nat A)))

/-- A type returned by the kernel is a type of the term. -/
theorem inferCic_sound {E : EnvCic} : ∀ {Γ : CtxCic} {t : TmCic} {A : TyCic},
    inferCic E Γ t = some A → HasTypeCic E Γ t A := by
  intro Γ t
  induction t generalizing Γ with
  | var i => intro A h; exact .var h
  | const c =>
    intro A h
    cases hc : lookupCic E c with
    | none => simp [inferCic, hc] at h
    | some D =>
      have h' : some D.ty = some A := by simpa [inferCic, hc] using h
      obtain rfl := Option.some.inj h'
      exact .const hc
  | lam B b ih =>
    intro A h
    cases hb : inferCic E (B :: Γ) b with
    | none => simp [inferCic, hb] at h
    | some T =>
      have h' : some (TyCic.arr B T) = some A := by simpa [inferCic, hb] using h
      obtain rfl := Option.some.inj h'
      exact .lam (ih hb)
  | app f a ihf iha =>
    intro A h
    cases hf : inferCic E Γ f with
    | none => simp [inferCic, hf] at h
    | some T =>
      cases T with
      | nat => simp [inferCic, hf] at h
      | arr A₁ B₁ =>
        cases ha : inferCic E Γ a with
        | none => simp [inferCic, hf, ha] at h
        | some A₂ =>
          by_cases hA : A₁ = A₂
          · subst hA
            have h' : some B₁ = some A := by simpa [inferCic, hf, ha] using h
            obtain rfl := Option.some.inj h'
            exact .app (ihf hf) (iha ha)
          · simp [inferCic, hf, ha, hA] at h
  | zero =>
    intro A h
    have h' : some TyCic.nat = some A := by simpa [inferCic] using h
    obtain rfl := Option.some.inj h'
    exact .zero
  | succ =>
    intro A h
    have h' : some (TyCic.arr .nat .nat) = some A := by simpa [inferCic] using h
    obtain rfl := Option.some.inj h'
    exact .succ
  | natRec B =>
    intro A h
    have h' : some (TyCic.arr B (.arr (.arr .nat (.arr B B)) (.arr .nat B))) = some A := by
      simpa [inferCic] using h
    obtain rfl := Option.some.inj h'
    exact .natRec

/-- The kernel finds the type of each typed term. -/
theorem inferCic_complete {E : EnvCic} {Γ : CtxCic} {t : TmCic} {A : TyCic}
    (h : HasTypeCic E Γ t A) : inferCic E Γ t = some A := by
  induction h with
  | var hi => exact hi
  | const hc => simp [inferCic, hc]
  | lam _ ih => simp [inferCic, ih]
  | app _ _ ihf iha => simp [inferCic, ihf, iha]
  | zero => rfl
  | succ => rfl
  | natRec => rfl

/-- The check of an environment: each name is new, and each definition has its declared type. -/
def checkEnvCic : EnvCic → Bool
  | [] => true
  | (c, D) :: E =>
    checkEnvCic E && (lookupCic E c).isNone &&
      match D with
      | .ax _ => true
      | .defn A t => decide (inferCic E [] t = some A)

theorem checkEnvCic_iff : ∀ E : EnvCic, checkEnvCic E = true ↔ WfEnvCic E
  | [] => ⟨fun _ => .nil, fun _ => rfl⟩
  | (c, .ax A) :: E => by
    constructor
    · intro h
      have h' : checkEnvCic E = true ∧ lookupCic E c = none := by simpa [checkEnvCic] using h
      exact .ax ((checkEnvCic_iff E).1 h'.1) h'.2
    · intro h
      cases h with
      | ax hE hc => simp [checkEnvCic, (checkEnvCic_iff E).2 hE, hc]
  | (c, .defn A t) :: E => by
    constructor
    · intro h
      have h' : (checkEnvCic E = true ∧ lookupCic E c = none) ∧ inferCic E [] t = some A := by
        simpa [checkEnvCic] using h
      exact .defn ((checkEnvCic_iff E).1 h'.1.1) h'.1.2 (inferCic_sound h'.2)
    · intro h
      cases h with
      | defn hE hc ht => simp [checkEnvCic, (checkEnvCic_iff E).2 hE, hc, inferCic_complete ht]

/-- **Theorem (decidable type checking).** For a well-formed environment `E`, a context `Γ` and
terms `t` and `A`, it is decidable whether `E; Γ ⊢ t : A`, and it is decidable whether a
declaration is admissible in `E`.

In Lean: for the fragment, as Boolean tests that are correct, one for the judgement and one for
the well-formedness of an environment, which tests each declaration in the environment before it.
The fragment needs no normalization: its types have no redexes, so the hypotheses of strong
normalization and confluence of the book are not used. -/
theorem decidableCic :
    (∃ f : EnvCic → CtxCic → TmCic → TyCic → Bool,
      ∀ E Γ t A, f E Γ t A = true ↔ HasTypeCic E Γ t A) ∧
    ∃ g : EnvCic → Bool, ∀ E, g E = true ↔ WfEnvCic E :=
  ⟨⟨fun E Γ t A => decide (inferCic E Γ t = some A), fun E Γ t A => by
      simp only [decide_eq_true_eq]
      exact ⟨inferCic_sound, inferCic_complete⟩⟩,
    ⟨checkEnvCic, checkEnvCic_iff⟩⟩

/-- **Proposition (the kernel is sound).** If the kernel accepts the declarations of an
environment `E` and then accepts `t : A`, then `E` is well formed and `E; · ⊢ t : A`.

In Lean: for the kernel `inferCic` of the fragment, with `checkEnvCic` for the declarations. -/
theorem kernelSoundCic {E : EnvCic} {t : TmCic} {A : TyCic} (hE : checkEnvCic E = true)
    (ht : inferCic E [] t = some A) : WfEnvCic E ∧ HasTypeCic E [] t A :=
  ⟨(checkEnvCic_iff E).1 hE, inferCic_sound ht⟩

/-! ### Addition -/

/-- The definition `add` of the chapter,
`λ (n m : Nat). Nat.rec (λ _. Nat) n (λ (k ih : Nat). Nat.succ ih) m`, with indices. -/
def addTmCic : TmCic :=
  .lam .nat (.lam .nat (.app (.app (.app (.natRec .nat) (.var 1))
    (.lam .nat (.lam .nat (.app .succ (.var 0))))) (.var 0)))

/-- The environment with the one definition `add : Nat → Nat → Nat`, under the name `0`. -/
def envAddCic : EnvCic :=
  [(0, .defn (.arr .nat (.arr .nat .nat)) addTmCic)]

/-- **Proposition (n + 0 = n by conversion).** In the environment of the chapter,
`λ (n : Nat). Eq.refl Nat n : Π (n : Nat). Eq Nat (Nat.add n 0) n`, and the kernel accepts it, by
the steps δ, β, β and ι that turn `Nat.add n 0` into `n`. The kernel refuses the judgement with
`Nat.add 0 n` in place of `Nat.add n 0`.

In Lean: the fragment has no `Eq`, so the part on the fragment is the conversion that the kernel
uses. In the environment `envAddCic`, which is well formed, `add n 0 : Nat` for the variable `n`,
and `add n 0` reduces to `n` by a δ-step, two β-steps and an ι-step. The term `add 0 n` reduces to
`natRec Nat 0 s n`, with the variable `n` as major premise, which is a normal form other than `n`.
The part in Lean itself is `Nat.add n 0 = n` by `rfl`.

Partial: The proof term with `Eq` in the environment of the chapter, and that the kernel refuses
`Nat.add 0 n` in place of `Nat.add n 0`, are left out. -/
@[book "prop:cic-nat-add"]
theorem natAddCic :
    WfEnvCic envAddCic ∧
    HasTypeCic envAddCic [.nat] (.app (.app (.const 0) (.var 0)) .zero) .nat ∧
    ReflTransGen (StepCic envAddCic) (.app (.app (.const 0) (.var 0)) .zero) (.var 0) ∧
    ReflTransGen (StepCic envAddCic) (.app (.app (.const 0) .zero) (.var 0))
      (.app (.app (.app (.natRec .nat) .zero) (.lam .nat (.lam .nat (.app .succ (.var 0)))))
        (.var 0)) ∧
    (∀ t', ¬ StepCic envAddCic
      (.app (.app (.app (.natRec .nat) .zero) (.lam .nat (.lam .nat (.app .succ (.var 0)))))
        (.var 0)) t') ∧
    ∀ n : ℕ, Nat.add n 0 = n := by
  refine ⟨(checkEnvCic_iff _).1 rfl, inferCic_sound rfl, ?_, ?_, ?_, fun _ => rfl⟩
  · refine .head (.appL (.appL (.delta rfl))) ?_
    refine .head (b := .app (.lam .nat (.app (.app (.app (.natRec .nat) (.var 1))
      (.lam .nat (.lam .nat (.app .succ (.var 0))))) (.var 0))) .zero) (.appL .beta) ?_
    refine .head (b := .app (.app (.app (.natRec .nat) (.var 0))
      (.lam .nat (.lam .nat (.app .succ (.var 0))))) .zero) .beta ?_
    exact .head .iotaZero .refl
  · refine .head (.appL (.appL (.delta rfl))) ?_
    refine .head (b := .app (.lam .nat (.app (.app (.app (.natRec .nat) .zero)
      (.lam .nat (.lam .nat (.app .succ (.var 0))))) (.var 0))) (.var 0)) (.appL .beta) ?_
    exact .head .beta .refl
  · intro t' h
    cases h with
    | appL h =>
      cases h with
      | appL h =>
        cases h with
        | appL h => cases h
        | appR h => cases h
      | appR h =>
        cases h with
        | lam h =>
          cases h with
          | lam h =>
            cases h with
            | appL h => cases h
            | appR h => cases h
    | appR h => cases h

/-! ### Inductive declarations in Lean -/

/-- **Definition (conditions on a declaration).** A declaration of `T` with the parameters
`(p : P)`, the type former `T : (p : P) → (i : I) → Sort ℓ` and constructors
`c_j : (p : P) → (a_1 : A_1) → ⋯ → (a_m : A_m) → T p e` is admissible when the type of `T` is a
type, the type of each `c_j` is a type with `T` added as an axiom, the parameters are uniform, `T`
is strictly positive in each `A_i`, and, if `ℓ > 0`, each `A_i` has a sort `Sort u_i` with
`u_i ≤ ℓ`. The recursor `T.rec` takes the parameters, the motive, the minor premises, the indices
and the major premise.

In Lean: the conditions are the ones that the kernel of Lean checks on each `inductive` command,
so the definition is tied to a declaration that Lean accepts, the vectors `VecCic α n` with the
parameter `α` and the index `n`. Lean refuses `BigCic`, which breaks condition 5, as the check
with `#guard_msgs` below shows. The kernel also refuses `D` with `lam : (D → D) → D`, which breaks
condition 4, but that check is not run here: after the refusal Lean keeps `D` with `sorryAx`. -/
@[book "def:cic-inductive"]
inductive VecCic (α : Type u) : ℕ → Type u
  | nil : VecCic α 0
  | cons (a : α) (n : ℕ) (v : VecCic α n) : VecCic α (n + 1)

/--
error: Invalid universe level in constructor `Math3.F7.BigCic.mk`: Parameter has type
  Type
at universe level
  2
which is not less than or equal to the inductive type's resulting universe level
  1
-/
#guard_msgs in
inductive BigCic : Type
  | mk : Type → BigCic

/-- The trees and forests over `Bool` as one family: `TFCic true` holds the trees and
`TFCic false` the forests, the lists of trees. -/
inductive TFCic : Bool → Type
  | node (cs : TFCic false) : TFCic true
  | nil : TFCic false
  | cons (t : TFCic true) (f : TFCic false) : TFCic false

/-- The motive of `TFCic` made from a motive for trees and one for forests, by `Bool.rec` on the
index. -/
def motiveTFCic (M₁ : TFCic true → Sort u) (M₂ : TFCic false → Sort u) :
    (b : Bool) → TFCic b → Sort u :=
  fun b => Bool.rec (motive := fun b => TFCic b → Sort u) M₂ M₁ b

/-- The mutual recursor on trees, from `TFCic.rec`. -/
noncomputable def recTreeCic {M₁ : TFCic true → Sort u} {M₂ : TFCic false → Sort u}
    (node : ∀ cs, M₂ cs → M₁ (TFCic.node cs)) (nil : M₂ TFCic.nil)
    (cons : ∀ t f, M₁ t → M₂ f → M₂ (TFCic.cons t f)) (t : TFCic true) : M₁ t :=
  TFCic.rec (motive := motiveTFCic M₁ M₂) node nil cons t

/-- The mutual recursor on forests, from `TFCic.rec`. -/
noncomputable def recForestCic {M₁ : TFCic true → Sort u} {M₂ : TFCic false → Sort u}
    (node : ∀ cs, M₂ cs → M₁ (TFCic.node cs)) (nil : M₂ TFCic.nil)
    (cons : ∀ t f, M₁ t → M₂ f → M₂ (TFCic.cons t f)) (f : TFCic false) : M₂ f :=
  TFCic.rec (motive := motiveTFCic M₁ M₂) node nil cons f

/-- **Proposition (mutual types as one family).** Let `T_1, …, T_n` be mutual inductive types,
and `U : K → Sort ℓ` the family with one constructor `c'` for each constructor `c` of each `T_j`.
Then `T_j := U k_j` satisfies the rules of the mutual declaration: the constructors have the right
types, and the mutual recursor and its ι-rules are definable from `U.rec`, with each ι-rule an
equation by conversion.

In Lean: for the trees and forests of the chapter, with `n = 2`, `K = Bool` and no parameters. The
mutual recursors `recTreeCic` and `recForestCic` are defined from `TFCic.rec` with the motive
`motiveTFCic`, and the three ι-rules hold by `rfl`.

Partial: The general case of `n` mutual inductive types is left out. -/
theorem mutualCic {M₁ : TFCic true → Sort u} {M₂ : TFCic false → Sort u}
    (node : ∀ cs, M₂ cs → M₁ (TFCic.node cs)) (nil : M₂ TFCic.nil)
    (cons : ∀ t f, M₁ t → M₂ f → M₂ (TFCic.cons t f)) :
    (∀ cs, recTreeCic node nil cons (TFCic.node cs) = node cs (recForestCic node nil cons cs)) ∧
    recForestCic node nil cons TFCic.nil = nil ∧
    ∀ t f, recForestCic node nil cons (TFCic.cons t f) =
      cons t f (recTreeCic node nil cons t) (recForestCic node nil cons f) :=
  ⟨fun _ => rfl, rfl, fun _ _ => rfl⟩

/-- **Definition (nested inductive type).** A declaration of `T` is a nested inductive type when an
argument of a constructor of `T` has a type that contains `F q` for an inductive type `F` declared
before `T`, and `T` occurs in a parameter among `q`.

In Lean: the definition is tied to the rose trees of the chapter, `RoseCic` with the one
constructor `node : List RoseCic → RoseCic`, which Lean accepts as a nested type. -/
@[book "def:cic-nested"]
inductive RoseCic : Type
  | node (cs : List RoseCic) : RoseCic

mutual
/-- The rose trees `T'` of the mutual pair that translates `RoseCic`. -/
inductive RoseMCic : Type
  | node (cs : RoseListCic) : RoseMCic
/-- The lists `F'` of the mutual pair, with a copy of each constructor of `List`. -/
inductive RoseListCic : Type
  | nil : RoseListCic
  | cons (t : RoseMCic) (l : RoseListCic) : RoseListCic
end

/-- The map `φ : F' → List T'`. -/
def phiCic : RoseListCic → List RoseMCic
  | .nil => []
  | .cons t l => t :: phiCic l

/-- The map `ψ : List T' → F'`. -/
def psiCic : List RoseMCic → RoseListCic
  | [] => .nil
  | t :: l => .cons t (psiCic l)

theorem psiCic_phiCic : ∀ x : RoseListCic, psiCic (phiCic x) = x
  | .nil => rfl
  | .cons t l => by rw [phiCic, psiCic, psiCic_phiCic l]

theorem phiCic_psiCic : ∀ y : List RoseMCic, phiCic (psiCic y) = y
  | [] => rfl
  | t :: l => by rw [psiCic, phiCic, phiCic_psiCic l]

/-- **Theorem (nested types are mutual types).** Let `F` be an inductive type with one parameter
`α`, in which `α` occurs only strictly positively, and `T` nested with `F T` in the arguments of
its constructors. Let `T'` and `F'` be the mutual pair in which each `F T` becomes `F'`. Then there
are maps `φ : F' → F T'` and `ψ : F T' → F'` with `ψ (φ x) = x` and `φ (ψ y) = y` for all `x`
and `y`.

In Lean: for `F = List` and the rose trees `T = RoseCic`, with the mutual pair `RoseMCic` and
`RoseListCic` and the maps `phiCic` and `psiCic`.

Partial: The general case of a nested inductive type is left out. -/
theorem nestedReductionCic :
    (∀ x : RoseListCic, psiCic (phiCic x) = x) ∧ ∀ y : List RoseMCic, phiCic (psiCic y) = y :=
  ⟨psiCic_phiCic, phiCic_psiCic⟩

/-! ### Weak head normal form -/

/-- The application `h a₁ ⋯ aₙ` of a head `h` to the arguments `a₁, …, aₙ`. -/
def mkAppCic : TmCic → List TmCic → TmCic
  | h, [] => h
  | h, a :: rest => mkAppCic (.app h a) rest

theorem mkAppCic_append_singleton (h a : TmCic) (l : List TmCic) :
    mkAppCic h (l ++ [a]) = .app (mkAppCic h l) a := by
  induction l generalizing h with
  | nil => rfl
  | cons b l ih => exact ih _

/-- The head and the arguments of a term. -/
def spineCic : TmCic → TmCic × List TmCic
  | .var i => (.var i, [])
  | .const c => (.const c, [])
  | .lam A b => (.lam A b, [])
  | .app f a => ((spineCic f).1, (spineCic f).2 ++ [a])
  | .zero => (.zero, [])
  | .succ => (.succ, [])
  | .natRec A => (.natRec A, [])

theorem mkAppCic_spineCic (t : TmCic) : mkAppCic (spineCic t).1 (spineCic t).2 = t := by
  induction t with
  | app f a ihf _ =>
    simp only [spineCic]
    rw [mkAppCic_append_singleton, ihf]
  | var _ => rfl
  | const _ => rfl
  | lam _ _ _ => rfl
  | zero => rfl
  | succ => rfl
  | natRec _ => rfl

theorem stepCic_mkAppCic {E : EnvCic} {f f' : TmCic} (l : List TmCic) (h : StepCic E f f') :
    StepCic E (mkAppCic f l) (mkAppCic f' l) := by
  induction l generalizing f f' with
  | nil => exact h
  | cons a l ih => exact ih (.appL h)

/-- A sequence of steps `t → u₁ → ⋯ → uₖ = t'`, with the list `[u₁, …, uₖ]`. -/
inductive StepsCic (E : EnvCic) : TmCic → List TmCic → TmCic → Prop
  | nil (t : TmCic) : StepsCic E t [] t
  | cons {t u t' : TmCic} {l : List TmCic} :
      StepCic E t u → StepsCic E u l t' → StepsCic E t (u :: l) t'

theorem StepsCic.append {E : EnvCic} {t u v : TmCic} {l l' : List TmCic}
    (h : StepsCic E t l u) (h' : StepsCic E u l' v) : StepsCic E t (l ++ l') v := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

theorem StepsCic.rtg {E : EnvCic} {t t' : TmCic} {l : List TmCic} (h : StepsCic E t l t') :
    ReflTransGen (StepCic E) t t' := by
  induction h with
  | nil => exact .refl
  | cons hs _ ih => exact .head hs ih

theorem StepsCic.map {E : EnvCic} {C : TmCic → TmCic}
    (hC : ∀ u v, StepCic E u v → StepCic E (C u) (C v)) {t t' : TmCic} {l : List TmCic}
    (h : StepsCic E t l t') : StepsCic E (C t) (l.map C) (C t') := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (hC _ _ hs) ih

/-- The value `d` of a definition `c : A := d` of `E`. -/
def defnCic (E : EnvCic) (c : ℕ) : Option TmCic :=
  match lookupCic E c with
  | some (.defn _ d) => some d
  | _ => none

theorem defnCic_some {E : EnvCic} {c : ℕ} {d : TmCic} (h : defnCic E c = some d) :
    ∃ A, lookupCic E c = some (.defn A d) := by
  unfold defnCic at h
  split at h
  · cases h
    exact ⟨_, ‹_›⟩
  · cases h

theorem defnCic_none {E : EnvCic} {c : ℕ} (h : defnCic E c = none) (A : TyCic) (d : TmCic) :
    lookupCic E c ≠ some (.defn A d) := by
  intro hl
  simp only [defnCic, hl, reduceCtorEq] at h

/-- The ι-step of `Nat.rec z s m a₁ ⋯ aₙ`, if the major premise `m` is a constructor applied to
all its arguments. -/
def iotaCic (A : TyCic) (z s : TmCic) (rest : List TmCic) : TmCic → Option TmCic
  | .zero => some (mkAppCic z rest)
  | .app .succ k => some (mkAppCic (.app (.app s k) (.app (.app (.app (.natRec A) z) s) k)) rest)
  | _ => none

theorem iotaCic_step {E : EnvCic} {A : TyCic} {z s m t₃ : TmCic} {rest : List TmCic}
    (h : iotaCic A z s rest m = some t₃) :
    StepCic E (mkAppCic (.natRec A) (z :: s :: m :: rest)) t₃ := by
  change StepCic E (mkAppCic (.app (.app (.app (.natRec A) z) s) m) rest) t₃
  unfold iotaCic at h
  split at h
  · cases h
    exact stepCic_mkAppCic rest .iotaZero
  · cases h
    exact stepCic_mkAppCic rest .iotaSucc
  · cases h

theorem iotaCic_none {A : TyCic} {z s m : TmCic} {rest : List TmCic}
    (h : iotaCic A z s rest m = none) : ¬ (m = .zero ∨ ∃ k, m = .app .succ k) := by
  rintro (rfl | ⟨k, rfl⟩) <;> simp [iotaCic] at h

/-- The test that the head of `h a₁ ⋯ aₙ` is a redex: a λ-term with an argument, a definition
when `δ` is `true`, or `Nat.rec` with a constructor applied to all its arguments as its major
premise. -/
def headRedexCic (E : EnvCic) (δ : Bool) : TmCic → List TmCic → Prop
  | .lam _ _, _ :: _ => True
  | .const c, _ => δ = true ∧ ∃ A d, lookupCic E c = some (.defn A d)
  | .natRec _, _ :: _ :: m :: _ => m = .zero ∨ ∃ k, m = .app .succ k
  | _, _ => False

/-- The head of `t` is a redex. -/
def HeadRedexCic (E : EnvCic) (δ : Bool) (t : TmCic) : Prop :=
  headRedexCic E δ (spineCic t).1 (spineCic t).2

/-- The list `pre ++ l` of steps, for a result `(t', l)`. -/
def prefixCic (pre : List TmCic) : Option (TmCic × List TmCic) → Option (TmCic × List TmCic)
  | some (t', l) => some (t', pre ++ l)
  | none => none

theorem prefixCic_eq {pre : List TmCic} {r : Option (TmCic × List TmCic)} {t' : TmCic}
    {l : List TmCic} (h : prefixCic pre r = some (t', l)) :
    ∃ l', r = some (t', l') ∧ l = pre ++ l' := by
  rcases r with _ | ⟨u, l'⟩
  · cases h
  · simp only [prefixCic, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨l', rfl, rfl⟩

/-- **Algorithm (Weak head normal form).** Input: a term `t`. Output: a term `t'` with
`t ↠ t'` whose head is not a redex, and the list of steps.
1. Split `t` into its head `h` and arguments `a₁, …, aₙ`.
2. If `h` is a λ-term and `n ≥ 1`, take a β-step and go to 1.
3. If `h` is a definition, unfold it by a δ-step and go to 1. In the variant without δ at the
   head, used by `alg:cic-defeq`, skip this step.
4. If `h` is `T.rec` with enough arguments, put the major premise in weak head normal form. If
   it is a constructor `cⱼ` of `T` applied to all its arguments, take the ι-step of
   `def:indt-recursor` and go to 1.
5. Otherwise return `t`.

In Lean: `whnfCic E δ n t` for the fragment, where `T.rec` is `natRec A` and the variant without
δ at the head is `δ = false`. The result is `some (t', l)`, where `l` is the list of the terms
after each step; the steps that put the major premise in weak head normal form are steps inside
the term. The bound `n` on the depth of the recursion makes the algorithm end, with `none` when
it runs out.

Partial: The algorithm is for the fragment, where `natRec` is the one recursor; the steps for the
recursors `T.rec` of other inductive types are left out. -/
@[book "alg:cic-whnf"]
def whnfCic (E : EnvCic) (δ : Bool) : ℕ → TmCic → Option (TmCic × List TmCic)
  | 0, _ => none
  | n + 1, t =>
    match spineCic t with
    | (.lam _ b, a :: rest) =>
      prefixCic [mkAppCic (instCic b a) rest] (whnfCic E δ n (mkAppCic (instCic b a) rest))
    | (.const c, args) =>
      match δ, defnCic E c with
      | true, some d => prefixCic [mkAppCic d args] (whnfCic E δ n (mkAppCic d args))
      | _, _ => some (t, [])
    | (.natRec A, z :: s :: m :: rest) =>
      match whnfCic E δ n m with
      | none => none
      | some (m', ms) =>
        match iotaCic A z s rest m' with
        | some t₃ =>
          prefixCic (ms.map (fun u => mkAppCic (.natRec A) (z :: s :: u :: rest)) ++ [t₃])
            (whnfCic E δ n t₃)
        | none => some (t, [])
    | _ => some (t, [])

theorem whnfCic_ctor {E : EnvCic} {δ : Bool} {n : ℕ} {m m' : TmCic} {ms : List TmCic}
    (hm : m = .zero ∨ ∃ k, m = .app .succ k) (h : whnfCic E δ n m = some (m', ms)) : m' = m := by
  cases n with
  | zero => simp [whnfCic] at h
  | succ n =>
    rcases hm with rfl | ⟨k, rfl⟩
    · simp only [whnfCic, spineCic, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      rfl
    · simp only [whnfCic, spineCic, List.nil_append, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      rfl

theorem doneCic {E : EnvCic} {δ : Bool} {t h t' : TmCic} {args l : List TmCic}
    (hsp : spineCic t = (h, args)) (hn : ¬ headRedexCic E δ h args)
    (H : some (t, []) = some (t', l)) : StepsCic E t l t' ∧ ¬ HeadRedexCic E δ t' := by
  simp only [Option.some.injEq, Prod.mk.injEq] at H
  obtain ⟨rfl, rfl⟩ := H
  refine ⟨.nil _, ?_⟩
  rw [HeadRedexCic, hsp]
  exact hn

/-- **Algorithm (Weak head normal form).** The result `t'` of the algorithm has `t ↠ t'` by the
steps of its list, and the head of `t'` is not a redex.

In Lean: `StepsCic E t l t'` says that `l` lists the terms of a sequence of steps from `t` to
`t'`, and `¬ HeadRedexCic E δ t'` that the head of `t'` is not a redex, with the δ-redexes only
when `δ = true`.

Partial: The algorithm is for the fragment, where `natRec` is the one recursor; the steps for the
recursors `T.rec` of other inductive types are left out. -/
@[book "alg:cic-whnf"]
theorem whnfCic_sound {E : EnvCic} {δ : Bool} :
    ∀ (n : ℕ) {t t' : TmCic} {l : List TmCic}, whnfCic E δ n t = some (t', l) →
      StepsCic E t l t' ∧ ReflTransGen (StepCic E) t t' ∧ ¬ HeadRedexCic E δ t' := by
  suffices H : ∀ (n : ℕ) {t t' : TmCic} {l : List TmCic}, whnfCic E δ n t = some (t', l) →
      StepsCic E t l t' ∧ ¬ HeadRedexCic E δ t' by
    intro n t t' l h
    obtain ⟨h1, h2⟩ := H n h
    exact ⟨h1, h1.rtg, h2⟩
  intro n
  induction n with
  | zero => intro t t' l H; simp [whnfCic] at H
  | succ n ih =>
    intro t t' l H
    rcases hsp : spineCic t with ⟨h, args⟩
    have ht : mkAppCic h args = t := by rw [← mkAppCic_spineCic t, hsp]
    cases h with
    | var _ => simp only [whnfCic, hsp] at H; exact doneCic hsp nofun H
    | app _ _ => simp only [whnfCic, hsp] at H; exact doneCic hsp nofun H
    | zero => simp only [whnfCic, hsp] at H; exact doneCic hsp nofun H
    | succ => simp only [whnfCic, hsp] at H; exact doneCic hsp nofun H
    | lam A b =>
      cases args with
      | nil => simp only [whnfCic, hsp] at H; exact doneCic hsp nofun H
      | cons a rest =>
        simp only [whnfCic, hsp] at H
        obtain ⟨l', hw, rfl⟩ := prefixCic_eq H
        obtain ⟨h1, h2⟩ := ih hw
        have hs : StepCic E (mkAppCic (.lam A b) (a :: rest)) (mkAppCic (instCic b a) rest) :=
          stepCic_mkAppCic rest .beta
        rw [ht] at hs
        exact ⟨.cons hs h1, h2⟩
    | const c =>
      cases δ with
      | false =>
        simp only [whnfCic, hsp] at H
        refine doneCic hsp ?_ H
        rintro ⟨h1, _⟩
        exact Bool.false_ne_true h1
      | true =>
        cases hd : defnCic E c with
        | none =>
          simp only [whnfCic, hsp, hd] at H
          refine doneCic hsp ?_ H
          rintro ⟨_, A, d, hl⟩
          exact defnCic_none hd A d hl
        | some d =>
          simp only [whnfCic, hsp, hd] at H
          obtain ⟨l', hw, rfl⟩ := prefixCic_eq H
          obtain ⟨h1, h2⟩ := ih hw
          obtain ⟨A, hl⟩ := defnCic_some hd
          have hs : StepCic E (mkAppCic (.const c) args) (mkAppCic d args) :=
            stepCic_mkAppCic args (.delta hl)
          rw [ht] at hs
          exact ⟨.cons hs h1, h2⟩
    | natRec A =>
      rcases args with _ | ⟨z, _ | ⟨s, _ | ⟨m, rest⟩⟩⟩
      · simp only [whnfCic, hsp] at H; exact doneCic hsp nofun H
      · simp only [whnfCic, hsp] at H; exact doneCic hsp nofun H
      · simp only [whnfCic, hsp] at H; exact doneCic hsp nofun H
      · simp only [whnfCic, hsp] at H
        cases hw : whnfCic E δ n m with
        | none => simp only [hw, reduceCtorEq] at H
        | some p =>
          obtain ⟨m', ms⟩ := p
          obtain ⟨hm1, _⟩ := ih hw
          cases hi : iotaCic A z s rest m' with
          | none =>
            simp only [hw, hi] at H
            refine doneCic hsp ?_ H
            intro hr
            have hr' : m = .zero ∨ ∃ k, m = .app .succ k := hr
            have e := whnfCic_ctor hr' hw
            rw [← e] at hr'
            exact iotaCic_none hi hr'
          | some t₃ =>
            simp only [hw, hi] at H
            obtain ⟨l', hw3, rfl⟩ := prefixCic_eq H
            obtain ⟨h1, h2⟩ := ih hw3
            have hl := StepsCic.map (C := fun u => mkAppCic (.natRec A) (z :: s :: u :: rest))
              (fun u v e => by
                change StepCic E (mkAppCic (.app (.app (.app (.natRec A) z) s) u) rest)
                  (mkAppCic (.app (.app (.app (.natRec A) z) s) v) rest)
                exact stepCic_mkAppCic rest (.appR e)) hm1
            rw [← ht]
            exact ⟨(hl.append (.cons (iotaCic_step hi) (.nil _))).append h1, h2⟩

end Math3.F7
