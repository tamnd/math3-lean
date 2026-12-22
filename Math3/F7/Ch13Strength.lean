/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.ZFC.Basic
import Math3.F7.Ch02SimpleTypes

/-!
# F7 Chapter 13: The Strength of Type Theory

The statements of Chapter 13 of F7 Type Theory.

The theorem `thm:tstr-normalization-consistency` is stated for an abstract type theory: a type
of terms and a type of types, with the predicates of being typed, closed, normal and of an
inductive type, a reduction, and the predicate that a term has a constructor of a type at its
head. That reduction keeps closed terms closed is an extra hypothesis. Canonicity
`def:tstr-canonicity` is defined for such an abstract type theory as well.

The set model is stated for the simply typed λ-calculus of Chapter 2, with the types `TyStlc`
and the contexts `ContextStlc`. Its terms are typed by construction: `TmTstr Γ A` is the type of
the terms of type `A` in the context `Γ`, with de Bruijn indices, and `toChTstr` sends them to
the terms `TmChStlc` in the style of Church, which they type (`hasTypeCh_toChTstr`). The set
`[[A]]` is a type `SemTyTstr X A` of Lean, with one type `X` for every atom, so the definition
`def:tstr-set-model` is stated only for the → fragment, and part 1 of `thm:tstr-set-model` holds
by the type of `evalTstr`. The relation `=βη` is the equivalence closure of the one step
`StepTstr` of β and η on these terms. In `prop:tstr-finite-model` the numerals are closed typed
terms and `X` is a finite type.

The proposition `prop:tstr-lean-zfc` is stated by the facts of Mathlib behind it: the universe
`Cardinal.univ.{u, u + 1}` is inaccessible, and it is the cardinal of the type `Cardinal.{u}`.
The consistency of ZFC itself is not stated.

These statements are not stated here: `prop:tstr-second-incompleteness`, `thm:tstr-canonicity`,
`prop:tstr-choice-breaks-canonicity`, `prop:tstr-axioms-sound`, `thm:tstr-werner`,
`thm:tstr-carneiro` and `thm:tstr-aczel`.
-/

namespace Math3.F7

open Relation

universe u v

/-! ### Consistency from normalization -/

/-- **Theorem (Consistency from normalization).** Let `T` be a type theory with an inductive
type `⊥` that has no constructors. Assume that:
1. every closed term that has a type reduces to a normal form;
2. reduction keeps types (subject reduction);
3. a closed normal term whose type is an inductive type has a constructor at its head.

Then no closed term has the type `⊥`.

In Lean: the type theory is abstract. `CtorHead t A` says that `t` has a constructor of `A` at
its head, so `⊥` has no constructors when `CtorHead t ⊥` fails for every `t`. That reduction
keeps closed terms closed is the extra hypothesis `hclosed`. -/
@[book "thm:tstr-normalization-consistency"]
theorem consistencyOfNormalizationTstr {Tm : Type u} {Ty : Type v} (HasType : Tm → Ty → Prop)
    (Closed : Tm → Prop) (Red : Tm → Tm → Prop) (Normal : Tm → Prop) (IsInductive : Ty → Prop)
    (CtorHead : Tm → Ty → Prop) (bot : Ty) (hbot : IsInductive bot)
    (hnoctor : ∀ t, ¬ CtorHead t bot)
    (hnorm : ∀ t A, Closed t → HasType t A → ∃ n, ReflTransGen Red t n ∧ Normal n)
    (hsr : ∀ t u A, HasType t A → Red t u → HasType u A)
    (hclosed : ∀ t u, Closed t → Red t u → Closed u)
    (hcanon : ∀ t A, Closed t → Normal t → HasType t A → IsInductive A → CtorHead t A) :
    ∀ t, Closed t → ¬ HasType t bot := by
  intro t ht hty
  obtain ⟨n, hred, hn⟩ := hnorm t bot ht hty
  have key : ∀ u, ReflTransGen Red t u → Closed u ∧ HasType u bot := by
    intro u h
    induction h with
    | refl => exact ⟨ht, hty⟩
    | tail _ hs ih => exact ⟨hclosed _ _ ih.1 hs, hsr _ _ _ ih.2 hs⟩
  obtain ⟨hc, hb⟩ := key n hred
  exact hnoctor n (hcanon n bot hc hn hb hbot)

/-! ### Canonicity -/

/-- **Definition (Canonicity).** A type theory has canonicity for `Nat` when each closed term
`t : Nat` is definitionally equal to a numeral `k`.

In Lean: the type theory is abstract, with the typing `HasType`, the closed terms `Closed`, the
definitional equality `DefEq`, the type `nat` and the numerals `numeral k`. -/
@[book "def:tstr-canonicity"]
def CanonicityTstr {Tm : Type u} {Ty : Type v} (HasType : Tm → Ty → Prop) (Closed : Tm → Prop)
    (DefEq : Tm → Tm → Prop) (nat : Ty) (numeral : ℕ → Tm) : Prop :=
  ∀ t, Closed t → HasType t nat → ∃ k, DefEq t (numeral k)

/-- **Definition (Canonicity).** A type theory has canonicity for an inductive type `T` when each
closed term of type `T` is definitionally equal to a constructor of `T` applied to arguments.

In Lean: the type theory is abstract, as in `CanonicityTstr`; `IsCtorApp u T` says that `u` is
a constructor of `T` applied to arguments. -/
@[book "def:tstr-canonicity"]
def CanonicityAtTstr {Tm : Type u} {Ty : Type v} (HasType : Tm → Ty → Prop)
    (Closed : Tm → Prop) (DefEq : Tm → Tm → Prop) (IsCtorApp : Tm → Ty → Prop) (T : Ty) :
    Prop :=
  ∀ t, Closed t → HasType t T → ∃ u, IsCtorApp u T ∧ DefEq t u

/-! ### Typed terms of the simply typed λ-calculus -/

/-- The variables of type `A` in the context `Γ`, as typed de Bruijn indices. -/
inductive VarTstr : ContextStlc → TyStlc → Type
  /-- The variable `0`, of the first type of the context. -/
  | zero {Γ : ContextStlc} {A : TyStlc} : VarTstr (A :: Γ) A
  /-- The variable `i + 1` of `B :: Γ` is the variable `i` of `Γ`. -/
  | succ {Γ : ContextStlc} {A B : TyStlc} : VarTstr Γ A → VarTstr (B :: Γ) A

/-- The terms of type `A` in the context `Γ`, typed by construction. -/
inductive TmTstr : ContextStlc → TyStlc → Type
  /-- A variable. -/
  | var {Γ : ContextStlc} {A : TyStlc} : VarTstr Γ A → TmTstr Γ A
  /-- An abstraction `λx:A.M`. -/
  | lam {Γ : ContextStlc} {A B : TyStlc} : TmTstr (A :: Γ) B → TmTstr Γ (.arr A B)
  /-- An application `M N`. -/
  | app {Γ : ContextStlc} {A B : TyStlc} : TmTstr Γ (.arr A B) → TmTstr Γ A → TmTstr Γ B

/-- The de Bruijn index of a variable. -/
def idxVarTstr {Γ : ContextStlc} {A : TyStlc} : VarTstr Γ A → ℕ
  | .zero => 0
  | .succ v => idxVarTstr v + 1

/-- The term in the style of Church of a typed term. -/
def toChTstr {Γ : ContextStlc} : {A : TyStlc} → TmTstr Γ A → TmChStlc
  | _, .var v => .idx (idxVarTstr v)
  | _, @TmTstr.lam _ A _ M => .lam A (toChTstr M)
  | _, .app M N => .app (toChTstr M) (toChTstr N)

theorem getElem?_idxVarTstr {Γ : ContextStlc} {A : TyStlc} (v : VarTstr Γ A) :
    Γ[idxVarTstr v]? = some A := by
  induction v with
  | zero => rfl
  | succ v ih => simpa [idxVarTstr] using ih

/-- A typed term types its term in the style of Church. -/
theorem hasTypeCh_toChTstr {Γ : ContextStlc} {A : TyStlc} (M : TmTstr Γ A) :
    HasTypeChStlc Γ (toChTstr M) A := by
  induction M with
  | var v => exact .var (getElem?_idxVarTstr v)
  | lam M ih => exact .lam ih
  | app M N ihM ihN => exact .app ihM ihN

theorem exists_varTstr : ∀ {Γ : ContextStlc} {i : ℕ} {A : TyStlc}, Γ[i]? = some A →
    ∃ v : VarTstr Γ A, idxVarTstr v = i
  | [], _, _, h => by simp at h
  | B :: Γ, 0, A, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨.zero, rfl⟩
  | B :: Γ, i + 1, A, h => by
      obtain ⟨v, hv⟩ := exists_varTstr (Γ := Γ) (i := i) (by simpa using h)
      exact ⟨.succ v, by simp [idxVarTstr, hv]⟩

/-- Each term in the style of Church that has a type is a typed term. -/
theorem exists_toChTstr {Γ : ContextStlc} {M : TmChStlc} {A : TyStlc}
    (h : HasTypeChStlc Γ M A) : ∃ t : TmTstr Γ A, toChTstr t = M := by
  induction h with
  | var h =>
      obtain ⟨v, hv⟩ := exists_varTstr h
      exact ⟨.var v, by simp [toChTstr, hv]⟩
  | lam _ ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨.lam t, by simp [toChTstr, ht]⟩
  | app _ _ ihM ihN =>
      obtain ⟨t, ht⟩ := ihM
      obtain ⟨s, hs⟩ := ihN
      exact ⟨.app t s, by simp [toChTstr, ht, hs]⟩

/-- The renaming of a typed term along a map of variables. -/
def renTstr {Γ Δ : ContextStlc} {A : TyStlc} :
    TmTstr Γ A → (∀ B, VarTstr Γ B → VarTstr Δ B) → TmTstr Δ A
  | .var v, r => .var (r _ v)
  | .lam M, r => .lam (renTstr M fun _ v => match v with
      | .zero => .zero
      | .succ v => .succ (r _ v))
  | .app M N, r => .app (renTstr M r) (renTstr N r)

/-- A substitution under one more binder. -/
def liftSubTstr {Γ Δ : ContextStlc} {B : TyStlc} (s : ∀ A, VarTstr Γ A → TmTstr Δ A) :
    ∀ A, VarTstr (B :: Γ) A → TmTstr (B :: Δ) A
  | _, .zero => .var .zero
  | _, .succ v => renTstr (s _ v) fun _ => .succ

/-- The substitution of typed terms for the variables of a typed term. -/
def subTstr {Γ Δ : ContextStlc} {A : TyStlc} :
    TmTstr Γ A → (∀ B, VarTstr Γ B → TmTstr Δ B) → TmTstr Δ A
  | .var v, s => s _ v
  | .lam M, s => .lam (subTstr M (liftSubTstr s))
  | .app M N, s => .app (subTstr M s) (subTstr N s)

/-- The substitution of `N` for the variable `0`. -/
def singleTstr {Γ : ContextStlc} {A : TyStlc} (N : TmTstr Γ A) :
    ∀ B, VarTstr (A :: Γ) B → TmTstr Γ B
  | _, .zero => N
  | _, .succ v => .var v

/-- One step of β- or η-reduction of typed terms, in any position. -/
inductive StepTstr : {Γ : ContextStlc} → {A : TyStlc} → TmTstr Γ A → TmTstr Γ A → Prop
  /-- The β-step `(λx:A.M) N → M[x := N]`. -/
  | beta {Γ : ContextStlc} {A B : TyStlc} (M : TmTstr (A :: Γ) B) (N : TmTstr Γ A) :
      StepTstr (.app (.lam M) N) (subTstr M (singleTstr N))
  /-- The η-step `λx:A.M x → M`, with `x` not free in `M`. -/
  | eta {Γ : ContextStlc} {A B : TyStlc} (M : TmTstr Γ (.arr A B)) :
      StepTstr (.lam (.app (renTstr M fun _ => .succ) (.var .zero))) M
  /-- A step under an abstraction. -/
  | lam {Γ : ContextStlc} {A B : TyStlc} {M M' : TmTstr (A :: Γ) B} :
      StepTstr M M' → StepTstr (.lam M) (.lam M')
  /-- A step in the function of an application. -/
  | appL {Γ : ContextStlc} {A B : TyStlc} {M M' : TmTstr Γ (.arr A B)} (N : TmTstr Γ A) :
      StepTstr M M' → StepTstr (.app M N) (.app M' N)
  /-- A step in the argument of an application. -/
  | appR {Γ : ContextStlc} {A B : TyStlc} (M : TmTstr Γ (.arr A B)) {N N' : TmTstr Γ A} :
      StepTstr N N' → StepTstr (.app M N) (.app M N')

/-! ### The set model -/

/-- **Definition (Set model).** A set model of a type theory gives each context `Γ` a set
`[[Γ]]` of environments, each type `A` a set `[[A]]γ`, and each term `Γ ⊢ t : A` a member
`[[t]]γ ∈ [[A]]γ`, with equal values for definitionally equal terms. The Π-types are read as
the sets of all functions: `[[Π x:A.B]]γ = Π_{a ∈ [[A]]γ} [[B]](γ, a)`.

In Lean: the model of the → fragment of the simply typed calculus over one type `X`, which is
`[[o]]` for each atom `o`, with `[[A → B]]` the type of all functions. Sets are types of Lean.
The values of terms are `evalTstr`. -/
@[book "def:tstr-set-model"]
def SemTyTstr (X : Type u) : TyStlc → Type u
  | .base _ => X
  | .tvar _ => X
  | .arr A B => SemTyTstr X A → SemTyTstr X B

/-- **Definition (Set model).** The environments `[[Γ]]` of a context `Γ`: an environment `ρ`
gives each variable `x : A` of `Γ` a member `ρ(x) ∈ [[A]]`.

In Lean: an environment is a function on the typed variables. -/
@[book "def:tstr-set-model"]
def EnvTstr (X : Type u) (Γ : ContextStlc) : Type u :=
  ∀ A, VarTstr Γ A → SemTyTstr X A

/-- The environment `ρ[x ↦ a]`, for the new variable `0`. -/
def consEnvTstr {X : Type u} {Γ : ContextStlc} {A : TyStlc} (ρ : EnvTstr X Γ)
    (a : SemTyTstr X A) : ∀ B, VarTstr (A :: Γ) B → SemTyTstr X B
  | _, .zero => a
  | _, .succ v => ρ _ v

/-- **Definition (Set model).** The value of a term is `[[x]]ρ = ρ(x)`,
`[[λx:A.M]]ρ = (a ↦ [[M]]ρ[x ↦ a])` and `[[M N]]ρ = [[M]]ρ ([[N]]ρ)`.

In Lean: `evalTstr M ρ` is a member of `SemTyTstr X A` for `M : TmTstr Γ A`. -/
@[book "def:tstr-set-model"]
def evalTstr {X : Type u} {Γ : ContextStlc} {A : TyStlc} :
    TmTstr Γ A → EnvTstr X Γ → SemTyTstr X A
  | .var v, ρ => ρ _ v
  | .lam M, ρ => fun a => evalTstr M (consEnvTstr ρ a)
  | .app M N, ρ => evalTstr M ρ (evalTstr N ρ)

theorem evalTstr_renTstr {X : Type u} {Γ Δ : ContextStlc} {A : TyStlc} (M : TmTstr Γ A)
    (r : ∀ B, VarTstr Γ B → VarTstr Δ B) (ρ : EnvTstr X Δ) :
    evalTstr (renTstr M r) ρ = evalTstr M fun B v => ρ B (r B v) := by
  induction M generalizing Δ with
  | var v => rfl
  | lam M ih =>
      funext a
      refine (ih _ _).trans (congrArg (evalTstr M) ?_)
      funext B v
      cases v <;> rfl
  | app M N ihM ihN =>
      exact congr (ihM r ρ) (ihN r ρ)

theorem evalTstr_subTstr {X : Type u} {Γ Δ : ContextStlc} {A : TyStlc} (M : TmTstr Γ A)
    (s : ∀ B, VarTstr Γ B → TmTstr Δ B) (ρ : EnvTstr X Δ) :
    evalTstr (subTstr M s) ρ = evalTstr M fun B v => evalTstr (s B v) ρ := by
  induction M generalizing Δ with
  | var v => rfl
  | lam M ih =>
      funext a
      refine (ih _ _).trans (congrArg (evalTstr M) ?_)
      funext B v
      cases v with
      | zero => rfl
      | succ v => exact evalTstr_renTstr _ _ _
  | app M N ihM ihN =>
      exact congr (ihM s ρ) (ihN s ρ)

theorem evalTstr_of_stepTstr {X : Type u} {Γ : ContextStlc} {A : TyStlc} {M N : TmTstr Γ A}
    (h : StepTstr M N) (ρ : EnvTstr X Γ) : evalTstr M ρ = evalTstr N ρ := by
  induction h with
  | beta M N =>
      refine Eq.symm ((evalTstr_subTstr _ _ _).trans (congrArg (evalTstr M) ?_))
      funext B v
      cases v <;> rfl
  | eta M =>
      funext a
      have h := congrFun (evalTstr_renTstr M (fun _ => .succ) (consEnvTstr ρ a)) a
      exact h
  | lam _ ih =>
      funext a
      exact ih _
  | appL N _ ih => exact congrFun (ih ρ) _
  | appR M _ ih => exact congrArg (evalTstr M ρ) (ih ρ)

/-- **Theorem (Soundness of the set model).** Let `X` be a set, and let `ρ` be an environment for
`Γ`. In the → fragment of the simply typed calculus:
1. if `Γ ⊢ M : A`, then `[[M]]ρ ∈ [[A]]`;
2. if `Γ ⊢ M : A` and `M =βη N`, then `[[M]]ρ = [[N]]ρ`.

In Lean: part 1 says that each term `M` with `Γ ⊢ M : A` is `toChTstr t` for a typed term
`t : TmTstr Γ A`, whose value `evalTstr t ρ` is a member of `SemTyTstr X A` by its type. In
part 2, `=βη` is `EqvGen StepTstr` on the typed terms. -/
@[book "thm:tstr-set-model"]
theorem setModelTstr (X : Type u) {Γ : ContextStlc} (ρ : EnvTstr X Γ) :
    (∀ {M : TmChStlc} {A : TyStlc}, HasTypeChStlc Γ M A → ∃ t : TmTstr Γ A, toChTstr t = M) ∧
      ∀ {A : TyStlc} {M N : TmTstr Γ A}, EqvGen StepTstr M N → evalTstr M ρ = evalTstr N ρ := by
  refine ⟨exists_toChTstr, ?_⟩
  intro A M N h
  induction h with
  | rel _ _ h => exact evalTstr_of_stepTstr h ρ
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- In the model over the empty type, a closed term of an atomic type has no value, so there is
no such term. -/
theorem isEmpty_tmTstr_base (n : ℕ) : IsEmpty (TmTstr [] (.base n)) :=
  ⟨fun t => (evalTstr (X := Empty) t (fun _ v => nomatch v) : Empty).elim⟩

/-! ### Numerals in a finite model -/

/-- The body `f (f (... (f x)))` with `n` copies of `f`, in the context `x : o, f : o → o`. -/
def numBodyTstr (o : TyStlc) : ℕ → TmTstr [o, .arr o o] o
  | 0 => .var .zero
  | n + 1 => .app (.var (.succ .zero)) (numBodyTstr o n)

/-- The numeral `λf:o → o. λx:o. f^n x` of Chapter 2, as a closed typed term. -/
def numTstr (o : TyStlc) (n : ℕ) : TmTstr [] (.arr (.arr o o) (.arr o o)) :=
  .lam (.lam (numBodyTstr o n))

theorem evalTstr_numBodyTstr {X : Type u} (o : TyStlc) (n : ℕ) (ρ : EnvTstr X [o, .arr o o])
    (f : SemTyTstr X o → SemTyTstr X o) (x : SemTyTstr X o) (hf : ρ _ (.succ .zero) = f)
    (hx : ρ _ .zero = x) : evalTstr (numBodyTstr o n) ρ = f^[n] x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
      have h3 := congrFun hf (evalTstr (numBodyTstr o n) ρ)
      rw [Function.iterate_succ_apply', ← ih]
      exact h3

/-- The value of the numeral `n` is `f ↦ f^n`. -/
theorem evalTstr_numTstr {X : Type u} (o : TyStlc) (n : ℕ) (ρ : EnvTstr X []) :
    evalTstr (numTstr o n) ρ = fun f x => f^[n] x := by
  funext f x
  exact evalTstr_numBodyTstr o n (consEnvTstr (consEnvTstr ρ f) x) f x rfl rfl

/-- Over a finite type `X` with `k` elements and for `m < n`, `f^m = f^n` for each `f : X → X`
if and only if `m ≥ k - 1` and each of `1, ..., k` divides `n - m`. -/
theorem iterate_eq_iff_tstr (X : Type u) [Fintype X] {m n : ℕ} (hmn : m < n) :
    (∀ f : X → X, f^[m] = f^[n]) ↔
      Fintype.card X - 1 ≤ m ∧ ∀ d, 1 ≤ d → d ≤ Fintype.card X → d ∣ n - m := by
  constructor
  · intro h
    have e := Fintype.equivFin X
    generalize Fintype.card X = k at e ⊢
    have hconj : ∀ (g : Fin k → Fin k) (t : ℕ), (e.symm ∘ g ∘ e)^[t] = e.symm ∘ g^[t] ∘ e := by
      intro g t
      induction t with
      | zero => funext x; simp
      | succ t ih =>
          rw [Function.iterate_succ', ih]
          funext x
          simp only [Function.comp_apply, Equiv.apply_symm_apply, Function.iterate_succ_apply']
    have hfin : ∀ g : Fin k → Fin k, g^[m] = g^[n] := by
      intro g
      have h1 := h (e.symm ∘ g ∘ e)
      rw [hconj, hconj] at h1
      funext y
      simpa using congrArg e (congrFun h1 (e.symm y))
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hk0 : 0 < k := by omega
      let g : Fin k → Fin k := fun x => ⟨min (x.val + 1) (k - 1), by omega⟩
      have hgv : ∀ x : Fin k, (g x).val = min (x.val + 1) (k - 1) := fun _ => rfl
      have hg : ∀ t, (g^[t] ⟨0, hk0⟩).val = min t (k - 1) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
            rw [Function.iterate_succ_apply', hgv, ih]
            omega
      have h1 := congrArg Fin.val (congrFun (hfin g) ⟨0, hk0⟩)
      rw [hg, hg] at h1
      omega
    · intro d hd1 hd2
      have hd0 : 0 < d := by omega
      have hk0 : 0 < k := by omega
      let g : Fin k → Fin k := fun x =>
        if x.val < d then ⟨(x.val + 1) % d, by have := Nat.mod_lt (x.val + 1) hd0; omega⟩ else x
      have hgv : ∀ x : Fin k, x.val < d → (g x).val = (x.val + 1) % d := by
        intro x hx
        simp [g, hx]
      have hg : ∀ t, (g^[t] ⟨0, hk0⟩).val = t % d := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
            have hlt : (g^[t] ⟨0, hk0⟩).val < d := by
              rw [ih]
              exact Nat.mod_lt _ hd0
            rw [Function.iterate_succ_apply', hgv _ hlt, ih, Nat.mod_add_mod]
      have h1 := congrArg Fin.val (congrFun (hfin g) ⟨0, hk0⟩)
      rw [hg, hg] at h1
      exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h1.symm)
  · rintro ⟨hm, hd⟩ f
    funext x
    have key : ∀ a b : ℕ, a < b → b ≤ Fintype.card X → f^[a] x = f^[b] x →
        f^[m] x = f^[n] x := by
      intro a b hab hb hfab
      have hper : ∀ t, a ≤ t → f^[t + (b - a)] x = f^[t] x := by
        intro t ht
        have e1 : t + (b - a) = (t - a) + b := by omega
        have e2 : t = (t - a) + a := by omega
        rw [e1, Function.iterate_add_apply, ← hfab, ← Function.iterate_add_apply, ← e2]
      obtain ⟨q, hq⟩ := hd (b - a) (by omega) (by omega)
      have hrep : ∀ r, f^[m + (b - a) * r] x = f^[m] x := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
            rw [mul_add_one, ← Nat.add_assoc, hper _ (by omega), ih]
      have hn : n = m + (b - a) * q := by
        rw [← hq]
        omega
      rw [hn, hrep]
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card X + 1) => f^[i.val] x) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
    · exact key _ _ hlt (Nat.le_of_lt_succ j.isLt) heq
    · exact key _ _ hlt (Nat.le_of_lt_succ i.isLt) heq.symm

/-- **Proposition (Numerals in a finite model).** Let `|X| = k` and `m < n`. The numerals `m`
and `n` have the same value in the model over `X` if and only if `m ≥ k - 1` and each of
`1, ..., k` divides `n - m`.

In Lean: `X` is a finite type with `Fintype.card X = k`, the numerals are `numTstr o m` and
`numTstr o n` for an atom `o`, and their values are taken in any environment of the empty
context. -/
@[book "prop:tstr-finite-model"]
theorem finiteModelTstr (X : Type u) [Fintype X] (b : ℕ) {m n : ℕ} (hmn : m < n)
    (ρ : EnvTstr X []) :
    evalTstr (numTstr (.base b) m) ρ = evalTstr (numTstr (.base b) n) ρ ↔
      Fintype.card X - 1 ≤ m ∧ ∀ d, 1 ≤ d → d ≤ Fintype.card X → d ∣ n - m := by
  rw [evalTstr_numTstr, evalTstr_numTstr, ← iterate_eq_iff_tstr X hmn]
  change (fun (f : X → X) (x : X) => f^[m] x) = (fun (f : X → X) (x : X) => f^[n] x) ↔ _
  exact ⟨fun h f => funext fun x => congrFun (congrFun h f) x,
    fun h => funext fun f => funext fun x => congrFun (h f) x⟩

/-! ### Lean and ZFC -/

/-- **Proposition (Lean is stronger than ZFC).** Lean proves the consistency of ZFC. More
exactly, Lean with `n + 2` universes proves `Con(ZFC_n)`.

In Lean: stated by the facts of Mathlib on which the proof rests: the cardinal
`Cardinal.univ.{u, u + 1}` of the universe `Type u` is inaccessible, and it is the cardinal of
the type `Cardinal.{u}`. The model `ZFSet.{u}` of ZFC lives in `Type (u + 1)`. The statement
`Con(ZFC)` itself is not stated. -/
@[book "prop:tstr-lean-zfc"]
theorem leanZfcTstr : Cardinal.IsInaccessible Cardinal.univ.{u, u + 1} ∧
    Cardinal.mk Cardinal.{u} = Cardinal.univ.{u, u + 1} :=
  ⟨Cardinal.IsInaccessible.univ, Cardinal.mk_cardinal⟩

end Math3.F7
