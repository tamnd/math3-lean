/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch02SimpleTypes

/-!
# F7 Chapter 5: System F

The statements of Chapter 5 of F7 Type Theory.

The types of System F are `TySysf`, with type variables as de Bruijn indices `tvar i`, arrows
and `all A` for `∀X.A`; `X` is the index `0` of `A`. The substitution `A[X := B]` is
`instTySysf A B`. The terms in the style of Church are `TmSysf`, with indices for the term
variables, `lam A M` for `λx:A.M`, `tlam M` for `ΛX.M` and `tapp M B` for `M [B]`. A context is
a list of types `CtxSysf`, and the typing judgement is `HasTypeSysf Γ M A`; at `ΛX.M` the types
of the context are shifted, which is the side condition that `X` is not free in `Γ`. Reduction
`BetaSysf` has the β-step and the `β∀`-step `(ΛX.M) [B] →_β M[X := B]`.

The encodings of data are the types `boolSysf`, `natSysf`, `prodSysf`, `sumSysf`, `listSysf` and
`botSysf`, with the constructors of the library; the other terms of the library used here are
`addSysf`, `mulSysf`, `iszeroSysf`, `fstSysf`, `sndSysf`, `stepSysf` and `predSysf`. The
connectives of second-order logic are those of the encodings, with `existsSysf` for `∃`. The
Lean versions of the connectives, `ImpAndSysf` and `ImpFalseSysf`, are propositions that
quantify over `Prop`. System F in the style of Curry, on the pure terms `DbUlc` of Chapter 1, is
`HasTypeCuSysf`, and the erasure `|M|` is `eraseSysf M`; Chapter 6 uses both.

The type checker `alg:sysf-check` returns the type and not the derivation. The defined
connectives `prop:sysf-connectives` are stated for the typing rules; the detour reductions are
not stated.

The relational interpretation `def:sysf-relation` is `interpSysf A ρ`, for an environment
`EnvSysf` that gives a value to every type index; β-equality is `ConvSysf`.

These statements are not stated here: `thm:sysf-church-rosser`, `thm:sysf-wells`,
`thm:sysf-reynolds`, `thm:sysf-abstraction`, `thm:sysf-identity` and `prop:sysf-map`.
-/

namespace Math3.F7

open Relation

/-! ### Types -/

/-- **Definition (types of System F).** The types of System F are built by the grammar
`A, B ::= X | A → B | ∀X.A`. In `∀X.A` the type variable `X` is bound, with the scope `A`.
Types that differ only in the names of bound variables are identified. A type with a `∀` is a
polymorphic type.

In Lean: type variables are de Bruijn indices, so `tvar i` refers to the `i`-th enclosing `∀`
and the identification of types up to bound names is equality. -/
@[book "def:sysf-types"]
inductive TySysf : Type
  | tvar (i : ℕ)
  | arr (A B : TySysf)
  | all (A : TySysf)
  deriving DecidableEq

/-- **Definition (types of System F).** The free type variables `FTV(A)`: `FreeTySysf i A` says
that the index `i` is free in `A`. -/
@[book "def:sysf-types"]
def FreeTySysf : ℕ → TySysf → Prop
  | i, .tvar j => i = j
  | i, .arr A B => FreeTySysf i A ∨ FreeTySysf i B
  | i, .all A => FreeTySysf (i + 1) A

/-- The simultaneous renaming of the free type indices of a type by `ρ`. -/
def renTySysf (ρ : ℕ → ℕ) : TySysf → TySysf
  | .tvar i => .tvar (ρ i)
  | .arr A B => .arr (renTySysf ρ A) (renTySysf ρ B)
  | .all A => .all (renTySysf (upRenUlc ρ) A)

/-- A substitution of type indices moved under one `∀`. -/
def upTySysf (σ : ℕ → TySysf) : ℕ → TySysf
  | 0 => .tvar 0
  | i + 1 => renTySysf Nat.succ (σ i)

/-- **Definition (types of System F).** The simultaneous substitution of `σ i` for each free type
index `i`; it avoids capture by construction. -/
@[book "def:sysf-types"]
def sbTySysf (σ : ℕ → TySysf) : TySysf → TySysf
  | .tvar i => σ i
  | .arr A B => .arr (sbTySysf σ A) (sbTySysf σ B)
  | .all A => .all (sbTySysf (upTySysf σ) A)

/-- The type substitution that sends `0` to `B` and `i + 1` to `σ i`. -/
def consTySysf (B : TySysf) (σ : ℕ → TySysf) : ℕ → TySysf
  | 0 => B
  | i + 1 => σ i

/-- **Definition (types of System F).** The substitution `A[X := B]` for the bound variable of
`∀X.A`: the index `0` of `A` becomes `B` and the other indices go down by one. -/
@[book "def:sysf-types"]
def instTySysf (A B : TySysf) : TySysf :=
  sbTySysf (consTySysf B TySysf.tvar) A

/-- The shift of a type under one more `∀`: every free type index goes up by one. -/
def shiftTySysf (A : TySysf) : TySysf :=
  renTySysf Nat.succ A

theorem renTySysf_renTySysf (ρ τ : ℕ → ℕ) (A : TySysf) :
    renTySysf ρ (renTySysf τ A) = renTySysf (ρ ∘ τ) A := by
  induction A generalizing ρ τ with
  | tvar _ => rfl
  | arr _ _ ihA ihB => simp only [renTySysf, ihA, ihB]
  | all _ ih =>
    have e : upRenUlc ρ ∘ upRenUlc τ = upRenUlc (ρ ∘ τ) := by
      funext i; cases i <;> rfl
    simp only [renTySysf, ih, e]

theorem sbTySysf_renTySysf (σ : ℕ → TySysf) (ρ : ℕ → ℕ) (A : TySysf) :
    sbTySysf σ (renTySysf ρ A) = sbTySysf (σ ∘ ρ) A := by
  induction A generalizing σ ρ with
  | tvar _ => rfl
  | arr _ _ ihA ihB => simp only [renTySysf, sbTySysf, ihA, ihB]
  | all _ ih =>
    have e : upTySysf σ ∘ upRenUlc ρ = upTySysf (σ ∘ ρ) := by
      funext i; cases i <;> rfl
    simp only [renTySysf, sbTySysf, ih, e]

theorem renTySysf_sbTySysf (ρ : ℕ → ℕ) (σ : ℕ → TySysf) (A : TySysf) :
    renTySysf ρ (sbTySysf σ A) = sbTySysf (renTySysf ρ ∘ σ) A := by
  induction A generalizing ρ σ with
  | tvar _ => rfl
  | arr _ _ ihA ihB => simp only [sbTySysf, renTySysf, ihA, ihB]
  | all _ ih =>
    have e : renTySysf (upRenUlc ρ) ∘ upTySysf σ = upTySysf (renTySysf ρ ∘ σ) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change renTySysf (upRenUlc ρ) (renTySysf Nat.succ (σ i)) =
          renTySysf Nat.succ (renTySysf ρ (σ i))
        exact (renTySysf_renTySysf _ _ _).trans (renTySysf_renTySysf Nat.succ ρ (σ i)).symm
    simp only [sbTySysf, renTySysf, ih, e]

theorem sbTySysf_sbTySysf (τ σ : ℕ → TySysf) (A : TySysf) :
    sbTySysf τ (sbTySysf σ A) = sbTySysf (sbTySysf τ ∘ σ) A := by
  induction A generalizing τ σ with
  | tvar _ => rfl
  | arr _ _ ihA ihB => simp only [sbTySysf, ihA, ihB]
  | all _ ih =>
    have e : sbTySysf (upTySysf τ) ∘ upTySysf σ = upTySysf (sbTySysf τ ∘ σ) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact (sbTySysf_renTySysf _ _ _).trans (renTySysf_sbTySysf _ _ _).symm
    simp only [sbTySysf, ih, e]

theorem sbTySysf_tvar (A : TySysf) : sbTySysf TySysf.tvar A = A := by
  have e : upTySysf TySysf.tvar = TySysf.tvar := by
    funext i; cases i <;> rfl
  induction A with
  | tvar _ => rfl
  | arr _ _ ihA ihB => simp only [sbTySysf, ihA, ihB]
  | all _ ih => simp only [sbTySysf, e, ih]

theorem renTySysf_eq_sbTySysf (ρ : ℕ → ℕ) (A : TySysf) :
    renTySysf ρ A = sbTySysf (fun i => .tvar (ρ i)) A := by
  induction A generalizing ρ with
  | tvar _ => rfl
  | arr _ _ ihA ihB => simp only [renTySysf, sbTySysf, ihA, ihB]
  | all _ ih =>
    have e : upTySysf (fun i => .tvar (ρ i)) = fun i => .tvar (upRenUlc ρ i) := by
      funext i; cases i <;> rfl
    simp only [renTySysf, sbTySysf, ih, e]

theorem sbTySysf_succ (A : TySysf) :
    sbTySysf (fun i => .tvar (i + 1)) A = shiftTySysf A :=
  (renTySysf_eq_sbTySysf Nat.succ A).symm

theorem sbTySysf_cons_shiftTySysf (B : TySysf) (σ : ℕ → TySysf) (C : TySysf) :
    sbTySysf (consTySysf B σ) (shiftTySysf C) = sbTySysf σ C :=
  sbTySysf_renTySysf _ _ _

theorem instTySysf_shiftTySysf (C B : TySysf) : instTySysf (shiftTySysf C) B = C :=
  (sbTySysf_cons_shiftTySysf _ _ _).trans (sbTySysf_tvar C)

theorem sbTySysf_upTySysf_shiftTySysf (σ : ℕ → TySysf) (C : TySysf) :
    sbTySysf (upTySysf σ) (shiftTySysf C) = shiftTySysf (sbTySysf σ C) :=
  (sbTySysf_renTySysf _ _ _).trans (renTySysf_sbTySysf _ _ _).symm

theorem sbTySysf_instTySysf (σ : ℕ → TySysf) (A B : TySysf) :
    sbTySysf σ (instTySysf A B) = instTySysf (sbTySysf (upTySysf σ) A) (sbTySysf σ B) := by
  unfold instTySysf
  rw [sbTySysf_sbTySysf, sbTySysf_sbTySysf]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change σ i = sbTySysf (consTySysf (sbTySysf σ B) TySysf.tvar) (renTySysf Nat.succ (σ i))
    rw [sbTySysf_renTySysf]
    exact (sbTySysf_tvar _).symm

/-! ### Terms, typing and reduction -/

/-- **Definition (System F).** The terms of System F in the style of Church are
`M, N ::= x | λx:A.M | M N | ΛX.M | M [A]`. The term `ΛX.M` binds `X` in `M`, and `M [A]`
applies `M` to the type `A`.

In Lean: term variables and type variables are two separate kinds of de Bruijn indices; `lam A M`
binds the term index `0` of `M` and `tlam M` binds the type index `0` of the types in `M`. -/
@[book "def:sysf-typing"]
inductive TmSysf : Type
  | idx (i : ℕ)
  | lam (A : TySysf) (M : TmSysf)
  | app (M N : TmSysf)
  | tlam (M : TmSysf)
  | tapp (M : TmSysf) (A : TySysf)
  deriving DecidableEq

/-- **Definition (System F).** A context is a list of types: the entry `i` is the type of the
term index `i`. -/
@[book "def:sysf-typing"]
abbrev CtxSysf : Type := List TySysf

/-- **Definition (System F).** System F derives the judgements `Γ ⊢ M : A` with the rules var,
`→I` and `→E` of the simply typed λ-calculus and two more: from `Γ ⊢ M : A` with
`X ∉ FTV(Γ)` it derives `Γ ⊢ ΛX.M : ∀X.A` (`∀I`), and from `Γ ⊢ M : ∀X.A` it derives
`Γ ⊢ M [B] : A[X := B]` (`∀E`).

In Lean: in the rule `∀I` the new type variable is the index `0`, and the side condition
`X ∉ FTV(Γ)` holds because the premise uses the context `Γ` with every type shifted, which has no
free index `0`. -/
@[book "def:sysf-typing"]
inductive HasTypeSysf : CtxSysf → TmSysf → TySysf → Prop
  | var {Γ : CtxSysf} {i : ℕ} {A : TySysf} : Γ[i]? = some A → HasTypeSysf Γ (.idx i) A
  | lam {Γ : CtxSysf} {A B : TySysf} {M : TmSysf} :
      HasTypeSysf (A :: Γ) M B → HasTypeSysf Γ (.lam A M) (.arr A B)
  | app {Γ : CtxSysf} {M N : TmSysf} {A B : TySysf} :
      HasTypeSysf Γ M (.arr A B) → HasTypeSysf Γ N A → HasTypeSysf Γ (.app M N) B
  | tlam {Γ : CtxSysf} {M : TmSysf} {A : TySysf} :
      HasTypeSysf (Γ.map shiftTySysf) M A → HasTypeSysf Γ (.tlam M) (.all A)
  | tapp {Γ : CtxSysf} {M : TmSysf} {A : TySysf} (B : TySysf) :
      HasTypeSysf Γ M (.all A) → HasTypeSysf Γ (.tapp M B) (instTySysf A B)

/-- The simultaneous renaming of the free term indices of a term by `ρ`. -/
def renTmSysf (ρ : ℕ → ℕ) : TmSysf → TmSysf
  | .idx i => .idx (ρ i)
  | .lam A M => .lam A (renTmSysf (upRenUlc ρ) M)
  | .app M N => .app (renTmSysf ρ M) (renTmSysf ρ N)
  | .tlam M => .tlam (renTmSysf ρ M)
  | .tapp M A => .tapp (renTmSysf ρ M) A

/-- **Definition (System F).** The substitution `M[X := B]` of types in the types inside `M`,
here simultaneous: `σ i` for each free type index `i`. -/
@[book "def:sysf-typing"]
def sbTyTmSysf (σ : ℕ → TySysf) : TmSysf → TmSysf
  | .idx i => .idx i
  | .lam A M => .lam (sbTySysf σ A) (sbTyTmSysf σ M)
  | .app M N => .app (sbTyTmSysf σ M) (sbTyTmSysf σ N)
  | .tlam M => .tlam (sbTyTmSysf (upTySysf σ) M)
  | .tapp M A => .tapp (sbTyTmSysf σ M) (sbTySysf σ A)

/-- The shift of the types inside a term under one more `Λ`. -/
def shiftTyTmSysf (M : TmSysf) : TmSysf :=
  sbTyTmSysf (fun i => .tvar (i + 1)) M

/-- A substitution of term indices moved under one `λ`. -/
def upTmSysf (σ : ℕ → TmSysf) : ℕ → TmSysf
  | 0 => .idx 0
  | i + 1 => renTmSysf Nat.succ (σ i)

/-- **Definition (System F).** The substitution `M[x := N]` of terms, here simultaneous: `σ i`
for each free term index `i`. Under a `Λ` the types inside `σ i` are shifted. -/
@[book "def:sysf-typing"]
def sbTmSysf (σ : ℕ → TmSysf) : TmSysf → TmSysf
  | .idx i => σ i
  | .lam A M => .lam A (sbTmSysf (upTmSysf σ) M)
  | .app M N => .app (sbTmSysf σ M) (sbTmSysf σ N)
  | .tlam M => .tlam (sbTmSysf (fun i => shiftTyTmSysf (σ i)) M)
  | .tapp M A => .tapp (sbTmSysf σ M) A

/-- The term substitution that sends `0` to `N` and `i + 1` to `σ i`. -/
def consTmSysf (N : TmSysf) (σ : ℕ → TmSysf) : ℕ → TmSysf
  | 0 => N
  | i + 1 => σ i

/-- **Definition (System F).** The reduction `→_β` is the least relation closed under the term
formers that contains `(λx:A.M) N →_β M[x := N]` and the `β∀`-step `(ΛX.M) [B] →_β M[X := B]`.
Zero or more steps are `ReflTransGen BetaSysf`. -/
@[book "def:sysf-typing"]
inductive BetaSysf : TmSysf → TmSysf → Prop
  | beta (A : TySysf) (M N : TmSysf) :
      BetaSysf (.app (.lam A M) N) (sbTmSysf (consTmSysf N TmSysf.idx) M)
  | tbeta (M : TmSysf) (B : TySysf) :
      BetaSysf (.tapp (.tlam M) B) (sbTyTmSysf (consTySysf B TySysf.tvar) M)
  | appL {M M' : TmSysf} (N : TmSysf) : BetaSysf M M' → BetaSysf (.app M N) (.app M' N)
  | appR (M : TmSysf) {N N' : TmSysf} : BetaSysf N N' → BetaSysf (.app M N) (.app M N')
  | lam (A : TySysf) {M M' : TmSysf} : BetaSysf M M' → BetaSysf (.lam A M) (.lam A M')
  | tlam {M M' : TmSysf} : BetaSysf M M' → BetaSysf (.tlam M) (.tlam M')
  | tappL {M M' : TmSysf} (B : TySysf) : BetaSysf M M' → BetaSysf (.tapp M B) (.tapp M' B)

/-- A term of System F is in normal form when it has no step. -/
def NormalSysf (M : TmSysf) : Prop :=
  ∀ N, ¬ BetaSysf M N

/-- A term of System F is strongly normalizing when it starts no infinite sequence of steps. -/
def SNSysf (M : TmSysf) : Prop :=
  ¬ ∃ f : ℕ → TmSysf, f 0 = M ∧ ∀ n, BetaSysf (f n) (f (n + 1))

/-! ### Substitution and subject reduction -/

theorem hasTypeSysf_renTmSysf {Γ Δ : CtxSysf} {M : TmSysf} {A : TySysf} {ρ : ℕ → ℕ}
    (h : HasTypeSysf Γ M A) (hρ : ∀ i B, Γ[i]? = some B → Δ[ρ i]? = some B) :
    HasTypeSysf Δ (renTmSysf ρ M) A := by
  induction h generalizing Δ ρ with
  | var h => exact .var (hρ _ _ h)
  | lam _ ih =>
    refine .lam (ih fun i B hi => ?_)
    cases i with
    | zero => simpa [upRenUlc] using hi
    | succ i => simpa [upRenUlc] using hρ i B (by simpa using hi)
  | app _ _ ihM ihN => exact .app (ihM hρ) (ihN hρ)
  | tlam _ ih =>
    refine .tlam (ih fun i B hi => ?_)
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hi ⊢
    obtain ⟨C, hC, rfl⟩ := hi
    exact ⟨C, hρ _ _ hC, rfl⟩
  | tapp B _ ih => exact .tapp B (ih hρ)

theorem hasTypeSysf_wk {Γ : CtxSysf} {M : TmSysf} {A : TySysf} (B : TySysf)
    (h : HasTypeSysf Γ M A) : HasTypeSysf (B :: Γ) (renTmSysf Nat.succ M) A :=
  hasTypeSysf_renTmSysf h fun i C hi => by simpa using hi

theorem hasTypeSysf_sbTyTmSysf {Γ : CtxSysf} {M : TmSysf} {A : TySysf} (σ : ℕ → TySysf)
    (h : HasTypeSysf Γ M A) :
    HasTypeSysf (Γ.map (sbTySysf σ)) (sbTyTmSysf σ M) (sbTySysf σ A) := by
  induction h generalizing σ with
  | var h =>
    refine .var ?_
    rw [List.getElem?_map, h]
    rfl
  | lam _ ih => exact .lam (ih σ)
  | app _ _ ihM ihN => exact .app (ihM σ) (ihN σ)
  | @tlam Γ M A _ ih =>
    refine .tlam ?_
    have e : (Γ.map (sbTySysf σ)).map shiftTySysf =
        (Γ.map shiftTySysf).map (sbTySysf (upTySysf σ)) := by
      simp only [List.map_map]
      congr 1
      funext C
      exact (sbTySysf_upTySysf_shiftTySysf σ C).symm
    rw [e]
    exact ih (upTySysf σ)
  | tapp B _ ih =>
    rw [sbTySysf_instTySysf]
    exact .tapp _ (ih σ)

theorem hasTypeSysf_shiftTyTmSysf {Γ : CtxSysf} {M : TmSysf} {A : TySysf}
    (h : HasTypeSysf Γ M A) :
    HasTypeSysf (Γ.map shiftTySysf) (shiftTyTmSysf M) (shiftTySysf A) := by
  have h' := hasTypeSysf_sbTyTmSysf (fun i => .tvar (i + 1)) h
  have e : sbTySysf (fun i => .tvar (i + 1)) = shiftTySysf := funext sbTySysf_succ
  rw [e] at h'
  exact h'

theorem hasTypeSysf_sbTmSysf {Γ Δ : CtxSysf} {M : TmSysf} {A : TySysf} {σ : ℕ → TmSysf}
    (h : HasTypeSysf Γ M A) (hσ : ∀ i B, Γ[i]? = some B → HasTypeSysf Δ (σ i) B) :
    HasTypeSysf Δ (sbTmSysf σ M) A := by
  induction h generalizing Δ σ with
  | var h => exact hσ _ _ h
  | @lam Γ C _ _ _ ih =>
    refine .lam (ih fun i B hi => ?_)
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact .var rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      exact hasTypeSysf_wk C (hσ i B hi)
  | app _ _ ihM ihN => exact .app (ihM hσ) (ihN hσ)
  | tlam _ ih =>
    refine .tlam (ih fun i B hi => ?_)
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨C, hC, rfl⟩ := hi
    exact hasTypeSysf_shiftTyTmSysf (hσ i C hC)
  | tapp B _ ih => exact .tapp B (ih hσ)

theorem map_sbTySysf_cons_shift (Γ : CtxSysf) (B : TySysf) :
    (Γ.map shiftTySysf).map (sbTySysf (consTySysf B TySysf.tvar)) = Γ := by
  simp only [List.map_map]
  conv_rhs => rw [← List.map_id Γ]
  congr 1
  funext C
  exact instTySysf_shiftTySysf C B

/-- **Proposition (substitution).**
1. If `Γ, x : A ⊢ M : B` and `Γ ⊢ N : A`, then `Γ ⊢ M[x := N] : B`.
2. If `Γ ⊢ M : A`, then `Γ[X := B] ⊢ M[X := B] : A[X := B]`, where `Γ[X := B]` substitutes in
each type of `Γ`.

In Lean: in part 2 the variable `X` is the type index `0`, so the substitution also lowers the
other free type indices by one; `hasTypeSysf_sbTyTmSysf` states the same for every simultaneous
substitution of types. -/
@[book "prop:sysf-substitution"]
theorem substitutionSysf :
    (∀ (Γ : CtxSysf) (A B : TySysf) (M N : TmSysf), HasTypeSysf (A :: Γ) M B →
      HasTypeSysf Γ N A → HasTypeSysf Γ (sbTmSysf (consTmSysf N TmSysf.idx) M) B) ∧
    ∀ (Γ : CtxSysf) (M : TmSysf) (A B : TySysf), HasTypeSysf Γ M A →
      HasTypeSysf (Γ.map (sbTySysf (consTySysf B TySysf.tvar)))
        (sbTyTmSysf (consTySysf B TySysf.tvar) M) (instTySysf A B) := by
  refine ⟨fun Γ A B M N hM hN => hasTypeSysf_sbTmSysf hM fun i C hi => ?_,
    fun Γ M A B h => hasTypeSysf_sbTyTmSysf _ h⟩
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact hN
  | succ i =>
    simp only [List.getElem?_cons_succ] at hi
    exact .var hi

/-- **Theorem (subject reduction).** If `Γ ⊢ M : A` and `M →_β N`, then `Γ ⊢ N : A`. -/
@[book "thm:sysf-subject-reduction"]
theorem subjectReductionSysf {Γ : CtxSysf} {M N : TmSysf} {A : TySysf}
    (h : HasTypeSysf Γ M A) (hMN : BetaSysf M N) : HasTypeSysf Γ N A := by
  induction hMN generalizing Γ A with
  | beta C P Q =>
    cases h with
    | app hP hQ =>
      cases hP with
      | lam hP => exact substitutionSysf.1 _ _ _ _ _ hP hQ
  | tbeta P B =>
    cases h with
    | tapp _ hP =>
      cases hP with
      | tlam hP =>
        have h' := substitutionSysf.2 _ _ _ B hP
        rwa [map_sbTySysf_cons_shift] at h'
  | appL _ _ ih =>
    cases h with
    | app hM hN => exact .app (ih hM) hN
  | appR _ _ ih =>
    cases h with
    | app hM hN => exact .app hM (ih hN)
  | lam _ _ ih =>
    cases h with
    | lam hM => exact .lam (ih hM)
  | tlam _ ih =>
    cases h with
    | tlam hM => exact .tlam (ih hM)
  | tappL _ _ ih =>
    cases h with
    | tapp _ hM => exact .tapp _ (ih hM)

/-- Subject reduction for zero or more steps. -/
theorem subjectReductionSysf_rtg {Γ : CtxSysf} {M N : TmSysf} {A : TySysf}
    (h : HasTypeSysf Γ M A) (hMN : ReflTransGen BetaSysf M N) : HasTypeSysf Γ N A := by
  induction hMN with
  | refl => exact h
  | tail _ hs ih => exact subjectReductionSysf ih hs

/-! ### Type checking -/

/-- **Algorithm (type checking in System F).** `Check(Γ, M)` follows the one rule for the form of
`M`, checks the premises first, and returns the type or fails. At `ΛX.M` it checks `M` in the
context with `X` fresh; at `M [B]` it requires a type `∀X.A` for `M` and substitutes `B` for `X`.

In Lean: the checker returns the type, not the derivation, and `none` when a rule fails; the
fresh variable at `ΛX.M` is the index `0`, with the context shifted. -/
@[book "alg:sysf-check"]
def inferSysf : CtxSysf → TmSysf → Option TySysf
  | Γ, .idx i => Γ[i]?
  | Γ, .lam A M => (inferSysf (A :: Γ) M).map (TySysf.arr A)
  | Γ, .app M N =>
    match inferSysf Γ M, inferSysf Γ N with
    | some (.arr A B), some A' => if A = A' then some B else none
    | _, _ => none
  | Γ, .tlam M => (inferSysf (Γ.map shiftTySysf) M).map TySysf.all
  | Γ, .tapp M B =>
    match inferSysf Γ M with
    | some (.all A) => some (instTySysf A B)
    | _ => none

/-- **Algorithm (type checking in System F).** The checker is correct and complete: it returns
`A` on `Γ` and `M` exactly when `Γ ⊢ M : A`. -/
@[book "alg:sysf-check"]
theorem inferSysf_iff (Γ : CtxSysf) (M : TmSysf) (A : TySysf) :
    inferSysf Γ M = some A ↔ HasTypeSysf Γ M A := by
  constructor
  · intro h
    induction M generalizing Γ A with
    | idx i => exact .var h
    | lam C M ih =>
      simp only [inferSysf, Option.map_eq_some_iff] at h
      obtain ⟨B, hB, rfl⟩ := h
      exact .lam (ih _ _ hB)
    | app M N ihM ihN =>
      simp only [inferSysf] at h
      split at h
      · rename_i C B C' hM hN
        split_ifs at h with hC
        cases h
        subst hC
        exact .app (ihM _ _ hM) (ihN _ _ hN)
      · cases h
    | tlam M ih =>
      simp only [inferSysf, Option.map_eq_some_iff] at h
      obtain ⟨B, hB, rfl⟩ := h
      exact .tlam (ih _ _ hB)
    | tapp M B ih =>
      simp only [inferSysf] at h
      split at h
      · rename_i C hM
        cases h
        exact .tapp B (ih _ _ hM)
      · cases h
  · intro h
    induction h with
    | var h => exact h
    | lam _ ih => simp only [inferSysf, ih, Option.map_some]
    | app _ _ ihM ihN => simp only [inferSysf, ihM, ihN, ite_true]
    | tlam _ ih => simp only [inferSysf, ih, Option.map_some]
    | tapp B _ ih => simp only [inferSysf, ih]

/-- A term has at most one type in a context. -/
theorem uniqueTypeSysf {Γ : CtxSysf} {M : TmSysf} {A B : TySysf} (hA : HasTypeSysf Γ M A)
    (hB : HasTypeSysf Γ M B) : A = B := by
  rw [← inferSysf_iff] at hA hB
  rw [hA] at hB
  exact Option.some.inj hB

/-! ### Algebra of term substitutions -/

theorem sbTmSysf_renTmSysf (σ : ℕ → TmSysf) (ρ : ℕ → ℕ) (M : TmSysf) :
    sbTmSysf σ (renTmSysf ρ M) = sbTmSysf (σ ∘ ρ) M := by
  induction M generalizing σ ρ with
  | idx _ => rfl
  | lam _ _ ih =>
    have e : upTmSysf σ ∘ upRenUlc ρ = upTmSysf (σ ∘ ρ) := by
      funext i; cases i <;> rfl
    simp only [renTmSysf, sbTmSysf, ih, e]
  | app _ _ ihM ihN => simp only [renTmSysf, sbTmSysf, ihM, ihN]
  | tlam _ ih => exact congrArg TmSysf.tlam (ih (fun i => shiftTyTmSysf (σ i)) ρ)
  | tapp _ _ ih => simp only [renTmSysf, sbTmSysf, ih]

theorem sbTmSysf_idx (M : TmSysf) : sbTmSysf TmSysf.idx M = M := by
  have e : upTmSysf TmSysf.idx = TmSysf.idx := by
    funext i; cases i <;> rfl
  induction M with
  | idx _ => rfl
  | lam _ _ ih => simp only [sbTmSysf, e, ih]
  | app _ _ ihM ihN => simp only [sbTmSysf, ihM, ihN]
  | tlam _ ih => exact congrArg TmSysf.tlam ih
  | tapp _ _ ih => simp only [sbTmSysf, ih]

theorem sbTmSysf_cons_renTmSysf (N : TmSysf) (σ : ℕ → TmSysf) (M : TmSysf) :
    sbTmSysf (consTmSysf N σ) (renTmSysf Nat.succ M) = sbTmSysf σ M :=
  sbTmSysf_renTmSysf _ _ _

/-- The iterate `f^n a` of a term `f` on a term `a`. -/
def iterSysf : ℕ → TmSysf → TmSysf → TmSysf
  | 0, _, a => a
  | n + 1, f, a => .app f (iterSysf n f a)

theorem renTmSysf_iterSysf (ρ : ℕ → ℕ) (n : ℕ) (f a : TmSysf) :
    renTmSysf ρ (iterSysf n f a) = iterSysf n (renTmSysf ρ f) (renTmSysf ρ a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterSysf, renTmSysf, ih]

theorem sbTmSysf_iterSysf (σ : ℕ → TmSysf) (n : ℕ) (f a : TmSysf) :
    sbTmSysf σ (iterSysf n f a) = iterSysf n (sbTmSysf σ f) (sbTmSysf σ a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterSysf, sbTmSysf, ih]

theorem sbTyTmSysf_iterSysf (σ : ℕ → TySysf) (n : ℕ) (f a : TmSysf) :
    sbTyTmSysf σ (iterSysf n f a) = iterSysf n (sbTyTmSysf σ f) (sbTyTmSysf σ a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterSysf, sbTyTmSysf, ih]

/-! ### Encodings of data -/

/-- **Definition (encodings of data).** The type `Bool = ∀X.X → X → X`. -/
@[book "def:sysf-encoding"]
def boolSysf : TySysf :=
  .all (.arr (.tvar 0) (.arr (.tvar 0) (.tvar 0)))

/-- **Definition (encodings of data).** The type `Nat = ∀X.(X → X) → X → X`. -/
@[book "def:sysf-encoding"]
def natSysf : TySysf :=
  .all (.arr (.arr (.tvar 0) (.tvar 0)) (.arr (.tvar 0) (.tvar 0)))

/-- **Definition (encodings of data).** The empty type `⊥ = ∀X.X`. -/
@[book "def:sysf-encoding"]
def botSysf : TySysf :=
  .all (.tvar 0)

/-- **Definition (encodings of data).** The product `A × B = ∀X.(A → B → X) → X`, where `X` is
not free in `A` or `B`.

In Lean: `A` and `B` are shifted under the new `∀`, so that the index `0` is not free in them. -/
@[book "def:sysf-encoding"]
def prodSysf (A B : TySysf) : TySysf :=
  .all (.arr (.arr (shiftTySysf A) (.arr (shiftTySysf B) (.tvar 0))) (.tvar 0))

/-- **Definition (encodings of data).** The sum `A + B = ∀X.(A → X) → (B → X) → X`, where `X` is
not free in `A` or `B`.

In Lean: `A` and `B` are shifted under the new `∀`. -/
@[book "def:sysf-encoding"]
def sumSysf (A B : TySysf) : TySysf :=
  .all (.arr (.arr (shiftTySysf A) (.tvar 0)) (.arr (.arr (shiftTySysf B) (.tvar 0)) (.tvar 0)))

/-- **Definition (encodings of data).** The lists `List A = ∀X.(A → X → X) → X → X`, where `X`
is not free in `A`.

In Lean: `A` is shifted under the new `∀`. -/
@[book "def:sysf-encoding"]
def listSysf (A : TySysf) : TySysf :=
  .all (.arr (.arr (shiftTySysf A) (.arr (.tvar 0) (.tvar 0))) (.arr (.tvar 0) (.tvar 0)))

/-- **Definition (encodings of data).** `true = ΛX.λx:X.λy:X.x`. -/
@[book "def:sysf-encoding"]
def trueSysf : TmSysf :=
  .tlam (.lam (.tvar 0) (.lam (.tvar 0) (.idx 1)))

/-- **Definition (encodings of data).** `false = ΛX.λx:X.λy:X.y`. -/
@[book "def:sysf-encoding"]
def falseSysf : TmSysf :=
  .tlam (.lam (.tvar 0) (.lam (.tvar 0) (.idx 0)))

/-- **Definition (encodings of data).** The numeral `n̄ = ΛX.λf:X → X.λx:X.f^n x`. -/
@[book "def:sysf-encoding"]
def numeralSysf (n : ℕ) : TmSysf :=
  .tlam (.lam (.arr (.tvar 0) (.tvar 0)) (.lam (.tvar 0) (iterSysf n (.idx 1) (.idx 0))))

/-- **Definition (encodings of data).** `succ = λn:Nat.ΛX.λf:X → X.λx:X.f (n [X] f x)`. -/
@[book "def:sysf-encoding"]
def succSysf : TmSysf :=
  .lam natSysf (.tlam (.lam (.arr (.tvar 0) (.tvar 0)) (.lam (.tvar 0)
    (.app (.idx 1) (.app (.app (.tapp (.idx 2) (.tvar 0)) (.idx 1)) (.idx 0))))))

/-- **Definition (encodings of data).** `pair = ΛA.ΛB.λa:A.λb:B.ΛX.λk:A → B → X.k a b`. -/
@[book "def:sysf-encoding"]
def pairSysf : TmSysf :=
  .tlam (.tlam (.lam (.tvar 1) (.lam (.tvar 0) (.tlam
    (.lam (.arr (.tvar 2) (.arr (.tvar 1) (.tvar 0))) (.app (.app (.idx 0) (.idx 2)) (.idx 1)))))))

/-- **Definition (encodings of data).** `inl = ΛA.ΛB.λa:A.ΛX.λf:A → X.λg:B → X.f a`. -/
@[book "def:sysf-encoding"]
def inlSysf : TmSysf :=
  .tlam (.tlam (.lam (.tvar 1) (.tlam (.lam (.arr (.tvar 2) (.tvar 0))
    (.lam (.arr (.tvar 1) (.tvar 0)) (.app (.idx 1) (.idx 2)))))))

/-- **Definition (encodings of data).** `inr = ΛA.ΛB.λb:B.ΛX.λf:A → X.λg:B → X.g b`. -/
@[book "def:sysf-encoding"]
def inrSysf : TmSysf :=
  .tlam (.tlam (.lam (.tvar 0) (.tlam (.lam (.arr (.tvar 2) (.tvar 0))
    (.lam (.arr (.tvar 1) (.tvar 0)) (.app (.idx 0) (.idx 2)))))))

/-- **Definition (encodings of data).** `nil = ΛA.ΛX.λc:A → X → X.λn:X.n`. -/
@[book "def:sysf-encoding"]
def nilSysf : TmSysf :=
  .tlam (.tlam (.lam (.arr (.tvar 1) (.arr (.tvar 0) (.tvar 0))) (.lam (.tvar 0) (.idx 0))))

/-- **Definition (encodings of data).**
`cons = ΛA.λh:A.λt:List A.ΛX.λc:A → X → X.λn:X.c h (t [X] c n)`. -/
@[book "def:sysf-encoding"]
def consSysf : TmSysf :=
  .tlam (.lam (.tvar 0) (.lam (listSysf (.tvar 0)) (.tlam
    (.lam (.arr (.tvar 1) (.arr (.tvar 0) (.tvar 0))) (.lam (.tvar 0)
      (.app (.app (.idx 1) (.idx 3))
        (.app (.app (.tapp (.idx 2) (.tvar 0)) (.idx 1)) (.idx 0))))))))

/-- `add = λm:Nat.λn:Nat.m [Nat] succ n`. -/
def addSysf : TmSysf :=
  .lam natSysf (.lam natSysf (.app (.app (.tapp (.idx 1) natSysf) succSysf) (.idx 0)))

/-- `mul = λm:Nat.λn:Nat.m [Nat] (add n) 0̄`. -/
def mulSysf : TmSysf :=
  .lam natSysf (.lam natSysf
    (.app (.app (.tapp (.idx 1) natSysf) (.app addSysf (.idx 0))) (numeralSysf 0)))

/-- `iszero = λn:Nat.n [Bool] (λb:Bool.false) true`. -/
def iszeroSysf : TmSysf :=
  .lam natSysf (.app (.app (.tapp (.idx 0) boolSysf) (.lam boolSysf falseSysf)) trueSysf)

/-- The checker types the constructors of the library. -/
theorem encodingTypesSysf :
    inferSysf [] trueSysf = some boolSysf ∧ inferSysf [] falseSysf = some boolSysf ∧
    inferSysf [] succSysf = some (.arr natSysf natSysf) ∧
    inferSysf [] addSysf = some (.arr natSysf (.arr natSysf natSysf)) ∧
    inferSysf [] mulSysf = some (.arr natSysf (.arr natSysf natSysf)) ∧
    inferSysf [] iszeroSysf = some (.arr natSysf boolSysf) ∧
    inferSysf [] pairSysf =
      some (.all (.all (.arr (.tvar 1) (.arr (.tvar 0) (prodSysf (.tvar 1) (.tvar 0)))))) ∧
    inferSysf [] inlSysf =
      some (.all (.all (.arr (.tvar 1) (sumSysf (.tvar 1) (.tvar 0))))) ∧
    inferSysf [] inrSysf =
      some (.all (.all (.arr (.tvar 0) (sumSysf (.tvar 1) (.tvar 0))))) ∧
    inferSysf [] nilSysf = some (.all (listSysf (.tvar 0))) ∧
    inferSysf [] consSysf =
      some (.all (.arr (.tvar 0) (.arr (listSysf (.tvar 0)) (listSysf (.tvar 0))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem hasTypeSysf_iterSysf (n : ℕ) :
    HasTypeSysf [.tvar 0, .arr (.tvar 0) (.tvar 0)] (iterSysf n (.idx 1) (.idx 0)) (.tvar 0) := by
  induction n with
  | zero => exact .var rfl
  | succ n ih => exact .app (.var rfl) ih

theorem hasTypeSysf_numeralSysf (n : ℕ) : HasTypeSysf [] (numeralSysf n) natSysf :=
  .tlam (.lam (.lam (hasTypeSysf_iterSysf n)))

theorem renTmSysf_numeralSysf (ρ : ℕ → ℕ) (n : ℕ) :
    renTmSysf ρ (numeralSysf n) = numeralSysf n := by
  simp only [numeralSysf, renTmSysf, renTmSysf_iterSysf]
  rfl

theorem sbTmSysf_numeralSysf (σ : ℕ → TmSysf) (n : ℕ) :
    sbTmSysf σ (numeralSysf n) = numeralSysf n := by
  simp only [numeralSysf, sbTmSysf, sbTmSysf_iterSysf]
  rfl

theorem sbTyTmSysf_numeralSysf (σ : ℕ → TySysf) (n : ℕ) :
    sbTyTmSysf σ (numeralSysf n) = numeralSysf n := by
  simp only [numeralSysf, sbTyTmSysf, sbTyTmSysf_iterSysf]
  rfl

/-! ### Closed normal Booleans and numbers -/

/-- Whether a term of System F has a redex. -/
def hasRedexSysf : TmSysf → Bool
  | .idx _ => false
  | .lam _ M => hasRedexSysf M
  | .app M N =>
    (match M with | .lam _ _ => true | _ => false) || hasRedexSysf M || hasRedexSysf N
  | .tlam M => hasRedexSysf M
  | .tapp M _ => (match M with | .tlam _ => true | _ => false) || hasRedexSysf M

theorem hasRedexSysf_of_betaSysf {M N : TmSysf} (h : BetaSysf M N) : hasRedexSysf M = true := by
  induction h with
  | beta _ _ _ => rfl
  | tbeta _ _ => rfl
  | appL _ _ ih => simp [hasRedexSysf, ih]
  | appR _ _ ih => simp [hasRedexSysf, ih]
  | lam _ _ ih => exact ih
  | tlam _ ih => exact ih
  | tappL _ _ ih => simp [hasRedexSysf, ih]

theorem normalSysf_of_hasRedexSysf {M : TmSysf} (h : hasRedexSysf M = false) : NormalSysf M :=
  fun _ hMN => Bool.false_ne_true (h.symm.trans (hasRedexSysf_of_betaSysf hMN))

theorem normalSysf_numeralSysf (n : ℕ) : NormalSysf (numeralSysf n) := by
  refine normalSysf_of_hasRedexSysf ?_
  have h : ∀ n, hasRedexSysf (iterSysf n (.idx 1) (.idx 0)) = false := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [iterSysf, hasRedexSysf, ih]
  exact h n

theorem appHeadSysf {Γ : CtxSysf} {M N : TmSysf} {T : TySysf} (h : HasTypeSysf Γ (.app M N) T)
    (hn : NormalSysf (.app M N)) :
    ∃ A, HasTypeSysf Γ M (.arr A T) ∧ HasTypeSysf Γ N A ∧ NormalSysf M ∧ NormalSysf N ∧
      (∀ B P, M ≠ .lam B P) ∧ ∀ P, M ≠ .tlam P := by
  cases h with
  | @app _ _ _ A _ hM hN =>
    refine ⟨A, hM, hN, fun _ hs => hn _ (.appL _ hs), fun _ hs => hn _ (.appR _ hs), ?_, ?_⟩
    · rintro B P rfl
      exact hn _ (.beta _ _ _)
    · rintro P rfl
      cases hM

theorem tappHeadSysf {Γ : CtxSysf} {M : TmSysf} {B T : TySysf} (h : HasTypeSysf Γ (.tapp M B) T)
    (hn : NormalSysf (.tapp M B)) :
    ∃ A, HasTypeSysf Γ M (.all A) ∧ NormalSysf M ∧ (∀ C P, M ≠ .lam C P) ∧ ∀ P, M ≠ .tlam P := by
  cases h with
  | @tapp _ _ A _ hM =>
    refine ⟨A, hM, fun _ hs => hn _ (.tappL _ hs), ?_, ?_⟩
    · rintro C P rfl
      cases hM
    · rintro P rfl
      exact hn _ (.tbeta _ _)

/-- A normal term that is not an abstraction is a variable applied to terms and types, so its
type is reached from the type of the variable by the eliminations. -/
theorem neutralTypeSysf (Q : TySysf → Prop) (hQ : ∀ A B, Q (.arr A B) → Q B)
    (hQ' : ∀ A, ¬ Q (.all A)) {Γ : CtxSysf} (hΓ : ∀ (i : ℕ) (B : TySysf), Γ[i]? = some B → Q B) :
    ∀ {M : TmSysf} {T : TySysf}, HasTypeSysf Γ M T → NormalSysf M → (∀ B P, M ≠ .lam B P) →
      (∀ P, M ≠ .tlam P) → Q T := by
  intro M
  induction M with
  | idx i =>
    intro T h _ _ _
    cases h with
    | var h => exact hΓ _ _ h
  | lam B P _ => exact fun _ _ hl => absurd rfl (hl B P)
  | app M N ihM _ =>
    intro T h hn _ _
    obtain ⟨A, hM, -, hnM, -, hlM, htM⟩ := appHeadSysf h hn
    exact hQ _ _ (ihM hM hnM hlM htM)
  | tlam P _ => exact fun _ _ _ ht => absurd rfl (ht P)
  | tapp M B ihM =>
    intro T h hn _ _
    obtain ⟨A, hM, hnM, hlM, htM⟩ := tappHeadSysf h hn
    exact absurd (ihM hM hnM hlM htM) (hQ' A)

/-- A closed normal term is an abstraction. -/
theorem closedNormalShapeSysf {M : TmSysf} {T : TySysf} (h : HasTypeSysf [] M T)
    (hn : NormalSysf M) : (∃ A N, M = .lam A N) ∨ ∃ N, M = .tlam N := by
  by_contra hM
  have hl : ∀ A N, M ≠ .lam A N := fun A N e => hM (Or.inl ⟨A, N, e⟩)
  have ht : ∀ N, M ≠ .tlam N := fun N e => hM (Or.inr ⟨N, e⟩)
  exact neutralTypeSysf (fun _ => False) (fun _ _ h => h) (fun _ h => h)
    (fun i B h => by simp at h) h hn hl ht

theorem iterShapeSysf : ∀ {M : TmSysf},
    HasTypeSysf [.tvar 0, .arr (.tvar 0) (.tvar 0)] M (.tvar 0) → NormalSysf M →
      ∃ n, M = iterSysf n (.idx 1) (.idx 0) := by
  let Q : TySysf → Prop := fun T => T = .arr (.tvar 0) (.tvar 0) ∨ T = .tvar 0
  have hQ1 : ∀ A B, Q (.arr A B) → Q B := by
    rintro A B (h | h)
    · cases h; exact Or.inr rfl
    · cases h
  have hQ2 : ∀ A, ¬ Q (.all A) := by
    rintro A (h | h) <;> cases h
  have hΓ : ∀ (i : ℕ) (B : TySysf),
      [TySysf.tvar 0, .arr (.tvar 0) (.tvar 0)][i]? = some B → Q B := by
    intro i B h
    match i, h with
    | 0, h => cases h; exact Or.inr rfl
    | 1, h => cases h; exact Or.inl rfl
    | _ + 2, h => cases h
  intro M
  induction M with
  | idx i =>
    intro h _
    cases h with
    | var h =>
      match i, h with
      | 0, _ => exact ⟨0, rfl⟩
      | 1, h => cases h
      | _ + 2, h => cases h
  | lam _ _ _ => intro h; cases h
  | app M N _ ihN =>
    intro h hn
    obtain ⟨A, hM, hN, hnM, hnN, hlM, htM⟩ := appHeadSysf h hn
    have hA := neutralTypeSysf Q hQ1 hQ2 hΓ hM hnM hlM htM
    have hA' : A = .tvar 0 := by
      rcases hA with h | h
      · cases h; rfl
      · cases h
    subst hA'
    obtain ⟨n, rfl⟩ := ihN hN hnN
    refine ⟨n + 1, ?_⟩
    cases M with
    | idx j =>
      cases hM with
      | var hj =>
        match j, hj with
        | 0, hj => cases hj
        | 1, _ => rfl
        | _ + 2, hj => cases hj
    | lam B P => exact absurd rfl (hlM B P)
    | app M' N' =>
      obtain ⟨A', hM', -, hnM', -, hlM', htM'⟩ := appHeadSysf hM hnM
      rcases neutralTypeSysf Q hQ1 hQ2 hΓ hM' hnM' hlM' htM' with h | h <;> cases h
    | tlam P => exact absurd rfl (htM P)
    | tapp M' B =>
      obtain ⟨A', hM', hnM', hlM', htM'⟩ := tappHeadSysf hM hnM
      exact absurd (neutralTypeSysf Q hQ1 hQ2 hΓ hM' hnM' hlM' htM') (hQ2 A')
  | tlam _ _ => intro h; cases h
  | tapp M B _ =>
    intro h hn
    obtain ⟨A, hM, hnM, hlM, htM⟩ := tappHeadSysf h hn
    exact absurd (neutralTypeSysf Q hQ1 hQ2 hΓ hM hnM hlM htM) (hQ2 A)

theorem boolShapeSysf {M : TmSysf} (h : HasTypeSysf [] M boolSysf) (hn : NormalSysf M) :
    M = trueSysf ∨ M = falseSysf := by
  rcases closedNormalShapeSysf h hn with ⟨A, N, rfl⟩ | ⟨M1, rfl⟩
  · cases h
  cases h with
  | tlam h1 =>
  have h1' : HasTypeSysf [] M1 (.arr (.tvar 0) (.arr (.tvar 0) (.tvar 0))) := h1
  have hn1 : NormalSysf M1 := fun _ hs => hn _ (.tlam hs)
  rcases closedNormalShapeSysf h1' hn1 with ⟨A, M2, rfl⟩ | ⟨N, rfl⟩
  swap
  · cases h1'
  cases h1' with
  | lam h2 =>
  have hn2 : NormalSysf M2 := fun _ hs => hn1 _ (.lam _ hs)
  have hΓ1 : ∀ (i : ℕ) (B : TySysf), [TySysf.tvar 0][i]? = some B → B = TySysf.tvar 0 := by
    intro i B h
    match i, h with
    | 0, h => simp at h; exact h.symm
    | _ + 1, h => simp at h
  cases M2 with
  | idx i =>
    cases h2 with
    | var h => cases hΓ1 _ _ h
  | app M N =>
    obtain ⟨A, hM, -, hnM, -, hlM, htM⟩ := appHeadSysf h2 hn2
    cases neutralTypeSysf (fun T => T = .tvar 0) (fun _ _ h => by cases h)
      (fun _ h => by cases h) hΓ1 hM hnM hlM htM
  | tapp M B =>
    obtain ⟨A, hM, hnM, hlM, htM⟩ := tappHeadSysf h2 hn2
    cases neutralTypeSysf (fun T => T = .tvar 0) (fun _ _ h => by cases h)
      (fun _ h => by cases h) hΓ1 hM hnM hlM htM
  | tlam _ => cases h2
  | lam A M3 =>
    cases h2 with
    | lam h3 =>
    have hn3 : NormalSysf M3 := fun _ hs => hn2 _ (.lam _ hs)
    have hΓ2 : ∀ (i : ℕ) (B : TySysf),
        [TySysf.tvar 0, .tvar 0][i]? = some B → B = TySysf.tvar 0 := by
      intro i B h
      match i, h with
      | 0, h => simp at h; exact h.symm
      | 1, h => simp at h; exact h.symm
      | _ + 2, h => simp at h
    cases M3 with
    | idx i =>
      cases h3 with
      | var h =>
        match i, h with
        | 0, _ => exact Or.inr rfl
        | 1, _ => exact Or.inl rfl
        | _ + 2, h => simp at h
    | app M N =>
      obtain ⟨A, hM, -, hnM, -, hlM, htM⟩ := appHeadSysf h3 hn3
      cases neutralTypeSysf (fun T => T = .tvar 0) (fun _ _ h => by cases h)
        (fun _ h => by cases h) hΓ2 hM hnM hlM htM
    | tapp M B =>
      obtain ⟨A, hM, hnM, hlM, htM⟩ := tappHeadSysf h3 hn3
      cases neutralTypeSysf (fun T => T = .tvar 0) (fun _ _ h => by cases h)
        (fun _ h => by cases h) hΓ2 hM hnM hlM htM
    | lam _ _ => cases h3
    | tlam _ => cases h3

theorem natShapeSysf {M : TmSysf} (h : HasTypeSysf [] M natSysf) (hn : NormalSysf M) :
    (∃ n, M = numeralSysf n) ∨ M = .tlam (.lam (.arr (.tvar 0) (.tvar 0)) (.idx 0)) := by
  rcases closedNormalShapeSysf h hn with ⟨A, N, rfl⟩ | ⟨M1, rfl⟩
  · cases h
  cases h with
  | tlam h1 =>
  have h1' : HasTypeSysf [] M1
      (.arr (.arr (.tvar 0) (.tvar 0)) (.arr (.tvar 0) (.tvar 0))) := h1
  have hn1 : NormalSysf M1 := fun _ hs => hn _ (.tlam hs)
  rcases closedNormalShapeSysf h1' hn1 with ⟨A, M2, rfl⟩ | ⟨N, rfl⟩
  swap
  · cases h1'
  cases h1' with
  | lam h2 =>
  have hn2 : NormalSysf M2 := fun _ hs => hn1 _ (.lam _ hs)
  let Q : TySysf → Prop := fun T => T = .arr (.tvar 0) (.tvar 0) ∨ T = .tvar 0
  have hQ1 : ∀ A B, Q (.arr A B) → Q B := by
    rintro A B (h | h)
    · cases h; exact Or.inr rfl
    · cases h
  have hQ2 : ∀ A, ¬ Q (.all A) := by
    rintro A (h | h) <;> cases h
  have hΓ : ∀ (i : ℕ) (B : TySysf), [TySysf.arr (.tvar 0) (.tvar 0)][i]? = some B → Q B := by
    intro i B h
    match i, h with
    | 0, h => simp at h; exact Or.inl h.symm
    | _ + 1, h => simp at h
  cases M2 with
  | idx i =>
    cases h2 with
    | var h =>
      match i, h with
      | 0, _ => exact Or.inr rfl
      | _ + 1, h => simp at h
  | app M N =>
    obtain ⟨A, hM, -, hnM, -, hlM, htM⟩ := appHeadSysf h2 hn2
    rcases neutralTypeSysf Q hQ1 hQ2 hΓ hM hnM hlM htM with h | h <;> cases h
  | tapp M B =>
    obtain ⟨A, hM, hnM, hlM, htM⟩ := tappHeadSysf h2 hn2
    exact absurd (neutralTypeSysf Q hQ1 hQ2 hΓ hM hnM hlM htM) (hQ2 A)
  | tlam _ => cases h2
  | lam A M3 =>
    cases h2 with
    | lam h3 =>
    have hn3 : NormalSysf M3 := fun _ hs => hn2 _ (.lam _ hs)
    obtain ⟨n, rfl⟩ := iterShapeSysf h3 hn3
    exact Or.inl ⟨n, rfl⟩

/-- **Proposition (closed normal Booleans and numbers).**
1. The closed normal terms of the type `Bool` are `true` and `false`.
2. The closed normal terms of the type `Nat` are the numerals `n̄` for `n ≥ 0` and
`ΛX.λf:X → X.f`.

In Lean: a closed term is a term typed in the empty context. -/
@[book "prop:sysf-booleans"]
theorem closedNormalSysf :
    (∀ M : TmSysf, HasTypeSysf [] M boolSysf ∧ NormalSysf M ↔ M = trueSysf ∨ M = falseSysf) ∧
    ∀ M : TmSysf, HasTypeSysf [] M natSysf ∧ NormalSysf M ↔
      (∃ n, M = numeralSysf n) ∨ M = .tlam (.lam (.arr (.tvar 0) (.tvar 0)) (.idx 0)) := by
  refine ⟨fun M => ⟨fun ⟨h, hn⟩ => boolShapeSysf h hn, ?_⟩,
    fun M => ⟨fun ⟨h, hn⟩ => natShapeSysf h hn, ?_⟩⟩
  · rintro (rfl | rfl)
    · exact ⟨(inferSysf_iff _ _ _).1 (by decide), normalSysf_of_hasRedexSysf rfl⟩
    · exact ⟨(inferSysf_iff _ _ _).1 (by decide), normalSysf_of_hasRedexSysf rfl⟩
  · rintro (⟨n, rfl⟩ | rfl)
    · exact ⟨hasTypeSysf_numeralSysf n, normalSysf_numeralSysf n⟩
    · exact ⟨.tlam (.lam (.var rfl)), normalSysf_of_hasRedexSysf rfl⟩

/-! ### Arithmetic on numerals -/

theorem rtgSysf_appL {M M' : TmSysf} (N : TmSysf) (h : ReflTransGen BetaSysf M M') :
    ReflTransGen BetaSysf (.app M N) (.app M' N) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (.appL N hs)

theorem rtgSysf_appR (M : TmSysf) {N N' : TmSysf} (h : ReflTransGen BetaSysf N N') :
    ReflTransGen BetaSysf (.app M N) (.app M N') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (.appR M hs)

theorem rtgSysf_lam (A : TySysf) {M M' : TmSysf} (h : ReflTransGen BetaSysf M M') :
    ReflTransGen BetaSysf (.lam A M) (.lam A M') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (.lam A hs)

theorem rtgSysf_tlam {M M' : TmSysf} (h : ReflTransGen BetaSysf M M') :
    ReflTransGen BetaSysf (.tlam M) (.tlam M') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (.tlam hs)

theorem numeralSysf_apply (n : ℕ) (A : TySysf) (f a : TmSysf) :
    ReflTransGen BetaSysf (.app (.app (.tapp (numeralSysf n) A) f) a) (iterSysf n f a) := by
  have s1 : BetaSysf (.tapp (numeralSysf n) A)
      (.lam (.arr A A) (.lam A (iterSysf n (.idx 1) (.idx 0)))) := by
    have h := BetaSysf.tbeta
      (.lam (.arr (.tvar 0) (.tvar 0)) (.lam (.tvar 0) (iterSysf n (.idx 1) (.idx 0)))) A
    simp only [sbTyTmSysf, sbTyTmSysf_iterSysf] at h
    exact h
  have e2 : sbTmSysf (consTmSysf f TmSysf.idx) (.lam A (iterSysf n (.idx 1) (.idx 0))) =
      .lam A (iterSysf n (renTmSysf Nat.succ f) (.idx 0)) := by
    simp only [sbTmSysf, sbTmSysf_iterSysf]
    rfl
  have e3 : sbTmSysf (consTmSysf a TmSysf.idx) (iterSysf n (renTmSysf Nat.succ f) (.idx 0)) =
      iterSysf n f a := by
    rw [sbTmSysf_iterSysf, sbTmSysf_cons_renTmSysf, sbTmSysf_idx]
    rfl
  refine ReflTransGen.head (.appL a (.appL f s1)) ?_
  refine ReflTransGen.head (.appL a (.beta _ _ _)) ?_
  rw [e2]
  refine ReflTransGen.head (.beta _ _ _) ?_
  rw [e3]

theorem succSysf_numeralSysf (n : ℕ) :
    ReflTransGen BetaSysf (.app succSysf (numeralSysf n)) (numeralSysf (n + 1)) := by
  have s : BetaSysf (.app succSysf (numeralSysf n)) (.tlam (.lam (.arr (.tvar 0) (.tvar 0))
      (.lam (.tvar 0) (.app (.idx 1) (.app (.app (.tapp (renTmSysf Nat.succ
        (renTmSysf Nat.succ (shiftTyTmSysf (numeralSysf n)))) (.tvar 0)) (.idx 1)) (.idx 0))))))
    := .beta _ _ _
  rw [shiftTyTmSysf, sbTyTmSysf_numeralSysf, renTmSysf_numeralSysf, renTmSysf_numeralSysf] at s
  exact ReflTransGen.head s (rtgSysf_tlam (rtgSysf_lam _ (rtgSysf_lam _
    (rtgSysf_appR _ (numeralSysf_apply n _ _ _)))))

theorem addSysf_numeralSysf (m n : ℕ) :
    ReflTransGen BetaSysf (.app (.app addSysf (numeralSysf m)) (numeralSysf n))
      (numeralSysf (m + n)) := by
  have s1 : BetaSysf (.app addSysf (numeralSysf m)) (.lam natSysf
      (.app (.app (.tapp (renTmSysf Nat.succ (numeralSysf m)) natSysf) succSysf) (.idx 0))) :=
    .beta _ _ _
  rw [renTmSysf_numeralSysf] at s1
  have s2 : BetaSysf
      (.app (.lam natSysf (.app (.app (.tapp (numeralSysf m) natSysf) succSysf) (.idx 0)))
        (numeralSysf n))
      (.app (.app (.tapp (sbTmSysf (consTmSysf (numeralSysf n) TmSysf.idx) (numeralSysf m))
        natSysf) succSysf) (numeralSysf n)) := .beta _ _ _
  rw [sbTmSysf_numeralSysf] at s2
  have h3 : ∀ k, ReflTransGen BetaSysf (iterSysf k succSysf (numeralSysf n))
      (numeralSysf (k + n)) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.zero_add]
      exact .refl
    | succ k ih =>
      rw [Nat.add_right_comm]
      exact (rtgSysf_appR succSysf ih).trans (succSysf_numeralSysf (k + n))
  exact (ReflTransGen.head (.appL _ s1) (ReflTransGen.head s2
    (numeralSysf_apply m natSysf succSysf (numeralSysf n)))).trans (h3 m)

theorem mulSysf_numeralSysf (m n : ℕ) :
    ReflTransGen BetaSysf (.app (.app mulSysf (numeralSysf m)) (numeralSysf n))
      (numeralSysf (m * n)) := by
  have s1 : BetaSysf (.app mulSysf (numeralSysf m)) (.lam natSysf
      (.app (.app (.tapp (renTmSysf Nat.succ (numeralSysf m)) natSysf) (.app addSysf (.idx 0)))
        (numeralSysf 0))) :=
    .beta _ _ _
  rw [renTmSysf_numeralSysf] at s1
  have s2 : BetaSysf
      (.app (.lam natSysf (.app (.app (.tapp (numeralSysf m) natSysf) (.app addSysf (.idx 0)))
        (numeralSysf 0))) (numeralSysf n))
      (.app (.app (.tapp (sbTmSysf (consTmSysf (numeralSysf n) TmSysf.idx) (numeralSysf m))
        natSysf) (.app addSysf (numeralSysf n))) (numeralSysf 0)) := .beta _ _ _
  rw [sbTmSysf_numeralSysf] at s2
  have h3 : ∀ k, ReflTransGen BetaSysf (iterSysf k (.app addSysf (numeralSysf n)) (numeralSysf 0))
      (numeralSysf (k * n)) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.zero_mul]
      exact .refl
    | succ k ih =>
      rw [Nat.succ_mul, Nat.add_comm (k * n) n]
      exact (rtgSysf_appR _ ih).trans (addSysf_numeralSysf n (k * n))
  exact (ReflTransGen.head (.appL _ s1) (ReflTransGen.head s2
    (numeralSysf_apply m natSysf _ (numeralSysf 0)))).trans (h3 m)

theorem iszeroSysf_numeralSysf (n : ℕ) :
    ReflTransGen BetaSysf (.app iszeroSysf (numeralSysf n))
      (iterSysf n (.lam boolSysf falseSysf) trueSysf) := by
  have s : BetaSysf (.app iszeroSysf (numeralSysf n))
      (.app (.app (.tapp (numeralSysf n) boolSysf) (.lam boolSysf falseSysf)) trueSysf) :=
    .beta _ _ _
  exact ReflTransGen.head s (numeralSysf_apply n _ _ _)

/-- **Proposition (arithmetic on numerals).** For all types `A`, closed terms `f : A → A` and
`a : A`, and all `m, n ≥ 0`:
1. `n̄ [A] f a ↠_β f^n a`;
2. `succ n̄ ↠_β (n + 1)‾`, `add m̄ n̄ ↠_β (m + n)‾` and `mul m̄ n̄ ↠_β (m n)‾`;
3. `iszero 0̄ ↠_β true` and `iszero (n + 1)‾ ↠_β false`.

In Lean: part 1 holds for all terms `f` and `a`, typed or not. -/
@[book "prop:sysf-numerals"]
theorem numeralsSysf :
    (∀ (A : TySysf) (f a : TmSysf) (n : ℕ),
      ReflTransGen BetaSysf (.app (.app (.tapp (numeralSysf n) A) f) a) (iterSysf n f a)) ∧
    (∀ m n : ℕ,
      ReflTransGen BetaSysf (.app succSysf (numeralSysf n)) (numeralSysf (n + 1)) ∧
      ReflTransGen BetaSysf (.app (.app addSysf (numeralSysf m)) (numeralSysf n))
        (numeralSysf (m + n)) ∧
      ReflTransGen BetaSysf (.app (.app mulSysf (numeralSysf m)) (numeralSysf n))
        (numeralSysf (m * n))) ∧
    ReflTransGen BetaSysf (.app iszeroSysf (numeralSysf 0)) trueSysf ∧
    ∀ n : ℕ, ReflTransGen BetaSysf (.app iszeroSysf (numeralSysf (n + 1))) falseSysf := by
  refine ⟨fun A f a n => numeralSysf_apply n A f a,
    fun m n => ⟨succSysf_numeralSysf n, addSysf_numeralSysf m n, mulSysf_numeralSysf m n⟩,
    iszeroSysf_numeralSysf 0, fun n => (iszeroSysf_numeralSysf (n + 1)).tail ?_⟩
  exact .beta _ _ _

/-! ### The predecessor -/

/-- `fst = ΛA.ΛB.λp:A × B.p [A] (λa:A.λb:B.a)`. -/
def fstSysf : TmSysf :=
  .tlam (.tlam (.lam (prodSysf (.tvar 1) (.tvar 0))
    (.app (.tapp (.idx 0) (.tvar 1)) (.lam (.tvar 1) (.lam (.tvar 0) (.idx 1))))))

/-- `snd = ΛA.ΛB.λp:A × B.p [B] (λa:A.λb:B.b)`. -/
def sndSysf : TmSysf :=
  .tlam (.tlam (.lam (prodSysf (.tvar 1) (.tvar 0))
    (.app (.tapp (.idx 0) (.tvar 0)) (.lam (.tvar 1) (.lam (.tvar 0) (.idx 0))))))

/-- `step = λp:Nat × Nat.pair [Nat] [Nat] (snd [Nat] [Nat] p) (succ (snd [Nat] [Nat] p))`. -/
def stepSysf : TmSysf :=
  .lam (prodSysf natSysf natSysf) (.app (.app (.tapp (.tapp pairSysf natSysf) natSysf)
    (.app (.tapp (.tapp sndSysf natSysf) natSysf) (.idx 0)))
    (.app succSysf (.app (.tapp (.tapp sndSysf natSysf) natSysf) (.idx 0))))

/-- `pred = λn:Nat.fst [Nat] [Nat] (n [Nat × Nat] step (pair [Nat] [Nat] 0̄ 0̄))`. -/
def predSysf : TmSysf :=
  .lam natSysf (.app (.tapp (.tapp fstSysf natSysf) natSysf)
    (.app (.app (.tapp (.idx 0) (prodSysf natSysf natSysf)) stepSysf)
      (.app (.app (.tapp (.tapp pairSysf natSysf) natSysf) (numeralSysf 0)) (numeralSysf 0))))

theorem predTypeSysf :
    inferSysf [] fstSysf =
      some (.all (.all (.arr (prodSysf (.tvar 1) (.tvar 0)) (.tvar 1)))) ∧
    inferSysf [] sndSysf =
      some (.all (.all (.arr (prodSysf (.tvar 1) (.tvar 0)) (.tvar 0)))) ∧
    inferSysf [] stepSysf =
      some (.arr (prodSysf natSysf natSysf) (prodSysf natSysf natSysf)) ∧
    inferSysf [] predSysf = some (.arr natSysf natSysf) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The term `pair [Nat] [Nat] a b`. -/
def pairTSysf (a b : TmSysf) : TmSysf :=
  .app (.app (.tapp (.tapp pairSysf natSysf) natSysf) a) b

/-- The normal form `ΛX.λk:Nat → Nat → X.k a b` of `pair [Nat] [Nat] a b`. -/
def pairVSysf (a b : TmSysf) : TmSysf :=
  .tlam (.lam (.arr natSysf (.arr natSysf (.tvar 0))) (.app (.app (.idx 0) a) b))

theorem pairTSysf_numeralSysf (i j : ℕ) :
    ReflTransGen BetaSysf (pairTSysf (numeralSysf i) (numeralSysf j))
      (pairVSysf (numeralSysf i) (numeralSysf j)) := by
  have s1 : BetaSysf (.tapp pairSysf natSysf) (.tlam (.lam natSysf (.lam (.tvar 0) (.tlam
      (.lam (.arr natSysf (.arr (.tvar 1) (.tvar 0))) (.app (.app (.idx 0) (.idx 2))
        (.idx 1))))))) := .tbeta _ _
  have s2 : BetaSysf (.tapp (.tlam (.lam natSysf (.lam (.tvar 0) (.tlam
      (.lam (.arr natSysf (.arr (.tvar 1) (.tvar 0))) (.app (.app (.idx 0) (.idx 2))
        (.idx 1))))))) natSysf)
      (.lam natSysf (.lam natSysf (.tlam (.lam (.arr natSysf (.arr natSysf (.tvar 0)))
        (.app (.app (.idx 0) (.idx 2)) (.idx 1)))))) := .tbeta _ _
  have s3 : BetaSysf (.app (.lam natSysf (.lam natSysf (.tlam
      (.lam (.arr natSysf (.arr natSysf (.tvar 0))) (.app (.app (.idx 0) (.idx 2)) (.idx 1))))))
      (numeralSysf i))
      (.lam natSysf (.tlam (.lam (.arr natSysf (.arr natSysf (.tvar 0)))
        (.app (.app (.idx 0) (renTmSysf Nat.succ (shiftTyTmSysf
          (renTmSysf Nat.succ (numeralSysf i))))) (.idx 1))))) := .beta _ _ _
  simp only [shiftTyTmSysf, renTmSysf_numeralSysf, sbTyTmSysf_numeralSysf] at s3
  have s4 : BetaSysf (.app (.lam natSysf (.tlam (.lam (.arr natSysf (.arr natSysf (.tvar 0)))
      (.app (.app (.idx 0) (numeralSysf i)) (.idx 1))))) (numeralSysf j))
      (.tlam (.lam (.arr natSysf (.arr natSysf (.tvar 0)))
        (.app (.app (.idx 0) (sbTmSysf (upTmSysf fun k =>
          shiftTyTmSysf (consTmSysf (numeralSysf j) TmSysf.idx k)) (numeralSysf i)))
          (renTmSysf Nat.succ (shiftTyTmSysf (numeralSysf j)))))) := .beta _ _ _
  simp only [shiftTyTmSysf, sbTmSysf_numeralSysf, renTmSysf_numeralSysf,
    sbTyTmSysf_numeralSysf] at s4
  refine ReflTransGen.head (.appL _ (.appL _ (.tappL _ s1))) ?_
  refine ReflTransGen.head (.appL _ (.appL _ s2)) ?_
  refine ReflTransGen.head (.appL _ s3) ?_
  exact ReflTransGen.single s4

theorem pairVSysf_apply (i j : ℕ) (f : TmSysf) :
    ReflTransGen BetaSysf
      (.app (.tapp (pairVSysf (numeralSysf i) (numeralSysf j)) natSysf) f)
      (.app (.app f (numeralSysf i)) (numeralSysf j)) := by
  have t1 : BetaSysf (.tapp (pairVSysf (numeralSysf i) (numeralSysf j)) natSysf)
      (.lam (.arr natSysf (.arr natSysf natSysf))
        (.app (.app (.idx 0) (sbTyTmSysf (consTySysf natSysf TySysf.tvar) (numeralSysf i)))
          (sbTyTmSysf (consTySysf natSysf TySysf.tvar) (numeralSysf j)))) := .tbeta _ _
  simp only [sbTyTmSysf_numeralSysf] at t1
  have t2 : BetaSysf (.app (.lam (.arr natSysf (.arr natSysf natSysf))
      (.app (.app (.idx 0) (numeralSysf i)) (numeralSysf j))) f)
      (.app (.app f (sbTmSysf (consTmSysf f TmSysf.idx) (numeralSysf i)))
        (sbTmSysf (consTmSysf f TmSysf.idx) (numeralSysf j))) := .beta _ _ _
  simp only [sbTmSysf_numeralSysf] at t2
  exact ReflTransGen.head (.appL _ t1) (ReflTransGen.single t2)

theorem fstSysf_pairVSysf (i j : ℕ) :
    ReflTransGen BetaSysf (.app (.tapp (.tapp fstSysf natSysf) natSysf)
      (pairVSysf (numeralSysf i) (numeralSysf j))) (numeralSysf i) := by
  have t1 : BetaSysf (.tapp fstSysf natSysf) (.tlam (.lam (prodSysf natSysf (.tvar 0))
      (.app (.tapp (.idx 0) natSysf) (.lam natSysf (.lam (.tvar 0) (.idx 1)))))) := .tbeta _ _
  have t2 : BetaSysf (.tapp (.tlam (.lam (prodSysf natSysf (.tvar 0))
      (.app (.tapp (.idx 0) natSysf) (.lam natSysf (.lam (.tvar 0) (.idx 1)))))) natSysf)
      (.lam (prodSysf natSysf natSysf)
        (.app (.tapp (.idx 0) natSysf) (.lam natSysf (.lam natSysf (.idx 1))))) := .tbeta _ _
  have t3 : BetaSysf (.app (.lam (prodSysf natSysf natSysf)
      (.app (.tapp (.idx 0) natSysf) (.lam natSysf (.lam natSysf (.idx 1)))))
      (pairVSysf (numeralSysf i) (numeralSysf j)))
      (.app (.tapp (pairVSysf (numeralSysf i) (numeralSysf j)) natSysf)
        (.lam natSysf (.lam natSysf (.idx 1)))) := .beta _ _ _
  have t4 : BetaSysf (.app (.lam natSysf (.lam natSysf (.idx 1))) (numeralSysf i))
      (.lam natSysf (renTmSysf Nat.succ (numeralSysf i))) := .beta _ _ _
  rw [renTmSysf_numeralSysf] at t4
  have t5 : BetaSysf (.app (.lam natSysf (numeralSysf i)) (numeralSysf j))
      (sbTmSysf (consTmSysf (numeralSysf j) TmSysf.idx) (numeralSysf i)) := .beta _ _ _
  rw [sbTmSysf_numeralSysf] at t5
  refine ReflTransGen.head (.appL _ (.tappL _ t1)) ?_
  refine ReflTransGen.head (.appL _ t2) ?_
  refine ReflTransGen.head t3 ?_
  refine (pairVSysf_apply i j _).trans ?_
  exact ReflTransGen.head (.appL _ t4) (ReflTransGen.single t5)

theorem sndSysf_pairVSysf (i j : ℕ) :
    ReflTransGen BetaSysf (.app (.tapp (.tapp sndSysf natSysf) natSysf)
      (pairVSysf (numeralSysf i) (numeralSysf j))) (numeralSysf j) := by
  have t1 : BetaSysf (.tapp sndSysf natSysf) (.tlam (.lam (prodSysf natSysf (.tvar 0))
      (.app (.tapp (.idx 0) (.tvar 0)) (.lam natSysf (.lam (.tvar 0) (.idx 0)))))) :=
    .tbeta _ _
  have t2 : BetaSysf (.tapp (.tlam (.lam (prodSysf natSysf (.tvar 0))
      (.app (.tapp (.idx 0) (.tvar 0)) (.lam natSysf (.lam (.tvar 0) (.idx 0)))))) natSysf)
      (.lam (prodSysf natSysf natSysf)
        (.app (.tapp (.idx 0) natSysf) (.lam natSysf (.lam natSysf (.idx 0))))) := .tbeta _ _
  have t3 : BetaSysf (.app (.lam (prodSysf natSysf natSysf)
      (.app (.tapp (.idx 0) natSysf) (.lam natSysf (.lam natSysf (.idx 0)))))
      (pairVSysf (numeralSysf i) (numeralSysf j)))
      (.app (.tapp (pairVSysf (numeralSysf i) (numeralSysf j)) natSysf)
        (.lam natSysf (.lam natSysf (.idx 0)))) := .beta _ _ _
  have t4 : BetaSysf (.app (.lam natSysf (.lam natSysf (.idx 0))) (numeralSysf i))
      (.lam natSysf (.idx 0)) := .beta _ _ _
  have t5 : BetaSysf (.app (.lam natSysf (.idx 0)) (numeralSysf j)) (numeralSysf j) :=
    .beta _ _ _
  refine ReflTransGen.head (.appL _ (.tappL _ t1)) ?_
  refine ReflTransGen.head (.appL _ t2) ?_
  refine ReflTransGen.head t3 ?_
  refine (pairVSysf_apply i j _).trans ?_
  exact ReflTransGen.head (.appL _ t4) (ReflTransGen.single t5)

theorem stepSysf_pairVSysf (i j : ℕ) :
    ReflTransGen BetaSysf (.app stepSysf (pairVSysf (numeralSysf i) (numeralSysf j)))
      (pairVSysf (numeralSysf j) (numeralSysf (j + 1))) := by
  have s : BetaSysf (.app stepSysf (pairVSysf (numeralSysf i) (numeralSysf j)))
      (pairTSysf (.app (.tapp (.tapp sndSysf natSysf) natSysf)
        (pairVSysf (numeralSysf i) (numeralSysf j)))
        (.app succSysf (.app (.tapp (.tapp sndSysf natSysf) natSysf)
          (pairVSysf (numeralSysf i) (numeralSysf j))))) := .beta _ _ _
  refine ReflTransGen.head s ?_
  refine (rtgSysf_appL _ (rtgSysf_appR _ (sndSysf_pairVSysf i j))).trans ?_
  refine (rtgSysf_appR _ ((rtgSysf_appR succSysf (sndSysf_pairVSysf i j)).trans
    (succSysf_numeralSysf j))).trans ?_
  exact pairTSysf_numeralSysf j (j + 1)

theorem rtgSysf_iterSysf (k : ℕ) (f : TmSysf) {a a' : TmSysf}
    (h : ReflTransGen BetaSysf a a') :
    ReflTransGen BetaSysf (iterSysf k f a) (iterSysf k f a') := by
  induction k with
  | zero => exact h
  | succ k ih => exact rtgSysf_appR f ih

theorem iterSysf_stepSysf (k : ℕ) :
    ReflTransGen BetaSysf (iterSysf k stepSysf (pairVSysf (numeralSysf 0) (numeralSysf 0)))
      (pairVSysf (numeralSysf (k - 1)) (numeralSysf k)) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [Nat.add_sub_cancel]
    exact (rtgSysf_appR stepSysf ih).trans (stepSysf_pairVSysf (k - 1) k)

theorem predSysf_numeralSysf (n : ℕ) :
    ReflTransGen BetaSysf (.app predSysf (numeralSysf n)) (numeralSysf (n - 1)) := by
  have s : BetaSysf (.app predSysf (numeralSysf n))
      (.app (.tapp (.tapp fstSysf natSysf) natSysf)
        (.app (.app (.tapp (numeralSysf n) (prodSysf natSysf natSysf)) stepSysf)
          (pairTSysf (numeralSysf 0) (numeralSysf 0)))) := .beta _ _ _
  refine ReflTransGen.head s (rtgSysf_appR _ ?_ |>.trans (fstSysf_pairVSysf (n - 1) n))
  exact (numeralSysf_apply n _ _ _).trans ((rtgSysf_iterSysf n stepSysf
    (pairTSysf_numeralSysf 0 0)).trans (iterSysf_stepSysf n))

/-- **Proposition (predecessor).** `pred 0̄ ↠_β 0̄`, and `pred (n + 1)‾ ↠_β n̄` for all
`n ≥ 0`. -/
@[book "prop:sysf-predecessor"]
theorem predecessorSysf :
    ReflTransGen BetaSysf (.app predSysf (numeralSysf 0)) (numeralSysf 0) ∧
    ∀ n : ℕ, ReflTransGen BetaSysf (.app predSysf (numeralSysf (n + 1))) (numeralSysf n) := by
  refine ⟨predSysf_numeralSysf 0, fun n => ?_⟩
  have h := predSysf_numeralSysf (n + 1)
  rwa [Nat.add_sub_cancel] at h

/-! ### Second-order logic: the defined connectives -/

/-- The existential quantifier `∃Y.A = ∀X.(∀Y.A → X) → X`, where `X` is not free in `A`.

In Lean: `Y` is the index `0` of `A`; under the new `∀X` the other free indices of `A` are
shifted by one. -/
def existsSysf (A : TySysf) : TySysf :=
  .all (.arr (.all (.arr (renTySysf (upRenUlc Nat.succ) A) (.tvar 1))) (.tvar 0))

theorem hasTypeSysf_wkShift {Γ : CtxSysf} {M : TmSysf} {A : TySysf} (C : TySysf)
    (h : HasTypeSysf Γ M A) :
    HasTypeSysf (C :: Γ.map shiftTySysf) (renTmSysf Nat.succ (shiftTyTmSysf M))
      (shiftTySysf A) :=
  hasTypeSysf_wk C (hasTypeSysf_shiftTyTmSysf h)

/-- **Proposition (defined connectives).** With the definitions `A ∧ B = A × B`, `A ∨ B = A + B`,
`⊥ = ∀X.X` and `∃Y.A = ∀X.(∀Y.A → X) → X`, the introduction and elimination rules are
derivable in System F. Part 1: if `Γ ⊢ M : A` and `Γ ⊢ N : B`, then
`Γ ⊢ ΛX.λk:A → B → X.k M N : A ∧ B`. If `Γ ⊢ P : A ∧ B`, then `Γ ⊢ P [A] (λa:A.λb:B.a) : A`,
and `B` in the same way.

In Lean: the copies of `M` and `N` under the new binders are weakened, their types shifted under
`ΛX` and their term indices shifted under `λk`. The detour reductions are not stated. -/
@[book "prop:sysf-connectives"]
theorem connAndSysf {Γ : CtxSysf} {A B : TySysf} :
    (∀ M N : TmSysf, HasTypeSysf Γ M A → HasTypeSysf Γ N B →
      HasTypeSysf Γ (.tlam (.lam (.arr (shiftTySysf A) (.arr (shiftTySysf B) (.tvar 0)))
        (.app (.app (.idx 0) (renTmSysf Nat.succ (shiftTyTmSysf M)))
          (renTmSysf Nat.succ (shiftTyTmSysf N))))) (prodSysf A B)) ∧
    ∀ P : TmSysf, HasTypeSysf Γ P (prodSysf A B) →
      HasTypeSysf Γ (.app (.tapp P A) (.lam A (.lam B (.idx 1)))) A ∧
      HasTypeSysf Γ (.app (.tapp P B) (.lam A (.lam B (.idx 0)))) B := by
  refine ⟨fun M N hM hN => .tlam (.lam (.app (.app (.var rfl) (hasTypeSysf_wkShift _ hM))
    (hasTypeSysf_wkShift _ hN))), fun P hP => ⟨?_, ?_⟩⟩
  · have e : instTySysf (.arr (.arr (shiftTySysf A) (.arr (shiftTySysf B) (.tvar 0))) (.tvar 0))
        A = .arr (.arr A (.arr B A)) A := by
      simp only [instTySysf, sbTySysf, consTySysf, sbTySysf_cons_shiftTySysf, sbTySysf_tvar]
    have h : HasTypeSysf Γ (.tapp P A) (.arr (.arr A (.arr B A)) A) := by
      rw [← e]
      exact .tapp A hP
    exact .app h (.lam (.lam (.var rfl)))
  · have e : instTySysf (.arr (.arr (shiftTySysf A) (.arr (shiftTySysf B) (.tvar 0))) (.tvar 0))
        B = .arr (.arr A (.arr B B)) B := by
      simp only [instTySysf, sbTySysf, consTySysf, sbTySysf_cons_shiftTySysf, sbTySysf_tvar]
    have h : HasTypeSysf Γ (.tapp P B) (.arr (.arr A (.arr B B)) B) := by
      rw [← e]
      exact .tapp B hP
    exact .app h (.lam (.lam (.var rfl)))

/-- **Proposition (defined connectives).** Part 2: if `Γ ⊢ M : A`, then
`Γ ⊢ ΛX.λf:A → X.λg:B → X.f M : A ∨ B`, and `B` in the same way. If `Γ ⊢ P : A ∨ B`,
`Γ, x : A ⊢ N₁ : C` and `Γ, y : B ⊢ N₂ : C`, then `Γ ⊢ P [C] (λx:A.N₁) (λy:B.N₂) : C`.

In Lean: the copy of `M` under the new binders is weakened. -/
@[book "prop:sysf-connectives"]
theorem connOrSysf {Γ : CtxSysf} {A B : TySysf} :
    (∀ M : TmSysf, HasTypeSysf Γ M A →
      HasTypeSysf Γ (.tlam (.lam (.arr (shiftTySysf A) (.tvar 0)) (.lam (.arr (shiftTySysf B)
        (.tvar 0)) (.app (.idx 1) (renTmSysf Nat.succ (renTmSysf Nat.succ
          (shiftTyTmSysf M))))))) (sumSysf A B)) ∧
    (∀ N : TmSysf, HasTypeSysf Γ N B →
      HasTypeSysf Γ (.tlam (.lam (.arr (shiftTySysf A) (.tvar 0)) (.lam (.arr (shiftTySysf B)
        (.tvar 0)) (.app (.idx 0) (renTmSysf Nat.succ (renTmSysf Nat.succ
          (shiftTyTmSysf N))))))) (sumSysf A B)) ∧
    ∀ (C : TySysf) (P N₁ N₂ : TmSysf), HasTypeSysf Γ P (sumSysf A B) →
      HasTypeSysf (A :: Γ) N₁ C → HasTypeSysf (B :: Γ) N₂ C →
      HasTypeSysf Γ (.app (.app (.tapp P C) (.lam A N₁)) (.lam B N₂)) C := by
  refine ⟨fun M hM => .tlam (.lam (.lam (.app (.var rfl)
      (hasTypeSysf_wk _ (hasTypeSysf_wkShift _ hM))))),
    fun N hN => .tlam (.lam (.lam (.app (.var rfl)
      (hasTypeSysf_wk _ (hasTypeSysf_wkShift _ hN))))),
    fun C P N₁ N₂ hP h₁ h₂ => ?_⟩
  have e : instTySysf (.arr (.arr (shiftTySysf A) (.tvar 0))
      (.arr (.arr (shiftTySysf B) (.tvar 0)) (.tvar 0))) C =
      .arr (.arr A C) (.arr (.arr B C) C) := by
    simp only [instTySysf, sbTySysf, consTySysf, sbTySysf_cons_shiftTySysf, sbTySysf_tvar]
  have h : HasTypeSysf Γ (.tapp P C) (.arr (.arr A C) (.arr (.arr B C) C)) := by
    rw [← e]
    exact .tapp C hP
  exact .app (.app h (.lam h₁)) (.lam h₂)

/-- **Proposition (defined connectives).** Part 3: if `Γ ⊢ P : ⊥`, then `Γ ⊢ P [C] : C`. -/
@[book "prop:sysf-connectives"]
theorem connBotSysf {Γ : CtxSysf} {P : TmSysf} (C : TySysf) (hP : HasTypeSysf Γ P botSysf) :
    HasTypeSysf Γ (.tapp P C) C :=
  .tapp C hP

/-- **Proposition (defined connectives).** Part 4: if `Γ ⊢ M : A[Y := B]`, then
`Γ ⊢ ΛX.λk:(∀Y.A → X).k [B] M : ∃Y.A`. If `Γ ⊢ P : ∃Y.A` and `Γ, y : A ⊢ N : C` with `Y` not
free in `Γ` or `C`, then `Γ ⊢ P [C] (ΛY.λy:A.N) : C`.

In Lean: `Y` is the type index `0` of `A`. The copy of `M` under the new binders is weakened, and
the side condition on `Y` is that the premise for `N` uses `Γ` and `C` shifted. The reduction of
the elimination of an introduction is not stated. -/
@[book "prop:sysf-connectives"]
theorem connExSysf {Γ : CtxSysf} {A : TySysf} :
    (∀ (B : TySysf) (M : TmSysf), HasTypeSysf Γ M (instTySysf A B) →
      HasTypeSysf Γ (.tlam (.lam (.all (.arr (renTySysf (upRenUlc Nat.succ) A) (.tvar 1)))
        (.app (.tapp (.idx 0) (shiftTySysf B)) (renTmSysf Nat.succ (shiftTyTmSysf M)))))
        (existsSysf A)) ∧
    ∀ (C : TySysf) (P N : TmSysf), HasTypeSysf Γ P (existsSysf A) →
      HasTypeSysf (A :: Γ.map shiftTySysf) N (shiftTySysf C) →
      HasTypeSysf Γ (.app (.tapp P C) (.tlam (.lam A N))) C := by
  refine ⟨fun B M hM => ?_, fun C P N hP hN => ?_⟩
  · have e : instTySysf (.arr (renTySysf (upRenUlc Nat.succ) A) (.tvar 1)) (shiftTySysf B) =
        .arr (shiftTySysf (instTySysf A B)) (.tvar 0) := by
      change TySysf.arr (sbTySysf (consTySysf (renTySysf Nat.succ B) TySysf.tvar)
          (renTySysf (upRenUlc Nat.succ) A)) (TySysf.tvar 0) =
        TySysf.arr (renTySysf Nat.succ (sbTySysf (consTySysf B TySysf.tvar) A)) (TySysf.tvar 0)
      rw [sbTySysf_renTySysf, renTySysf_sbTySysf]
      congr 2
      funext i
      cases i <;> rfl
    have h : HasTypeSysf (.all (.arr (renTySysf (upRenUlc Nat.succ) A) (.tvar 1)) ::
        Γ.map shiftTySysf) (.tapp (.idx 0) (shiftTySysf B))
        (.arr (shiftTySysf (instTySysf A B)) (.tvar 0)) := by
      rw [← e]
      exact .tapp _ (.var rfl)
    exact .tlam (.lam (.app h (hasTypeSysf_wkShift _ hM)))
  · have e : instTySysf (.arr (.all (.arr (renTySysf (upRenUlc Nat.succ) A) (.tvar 1)))
        (.tvar 0)) C = .arr (.all (.arr A (shiftTySysf C))) C := by
      change TySysf.arr (.all (.arr (sbTySysf (upTySysf (consTySysf C TySysf.tvar))
          (renTySysf (upRenUlc Nat.succ) A)) (shiftTySysf C))) C = _
      have e' : upTySysf (consTySysf C TySysf.tvar) ∘ upRenUlc Nat.succ = TySysf.tvar := by
        funext i
        cases i <;> rfl
      rw [sbTySysf_renTySysf, e', sbTySysf_tvar]
    have h : HasTypeSysf Γ (.tapp P C) (.arr (.all (.arr A (shiftTySysf C))) C) := by
      rw [← e]
      exact .tapp C hP
    exact .app h (.tlam (.lam hN))

/-- The impredicative conjunction in Lean, as in the book. -/
def ImpAndSysf (A B : Prop) : Prop := ∀ C : Prop, (A → B → C) → C

/-- The impredicative absurdity in Lean, as in the book. -/
def ImpFalseSysf : Prop := ∀ C : Prop, C

theorem impAndSysf_iff (A B : Prop) : ImpAndSysf A B ↔ A ∧ B :=
  Iff.intro (fun h => h (A ∧ B) (fun a b => ⟨a, b⟩)) (fun ⟨a, b⟩ _ k => k a b)

theorem impFalseSysf_iff : ImpFalseSysf ↔ False :=
  Iff.intro (fun h => h False) (fun h => h.elim)

/-! ### The style of Curry -/

/-- Typing of pure λ-terms in System F in the style of Curry: the rules of the style of Church
with the terms erased. -/
inductive HasTypeCuSysf : CtxSysf → DbUlc → TySysf → Prop
  | var {Γ : CtxSysf} {i : ℕ} {A : TySysf} : Γ[i]? = some A → HasTypeCuSysf Γ (.idx i) A
  | lam {Γ : CtxSysf} {A B : TySysf} {M : DbUlc} :
      HasTypeCuSysf (A :: Γ) M B → HasTypeCuSysf Γ (.lam M) (.arr A B)
  | app {Γ : CtxSysf} {M N : DbUlc} {A B : TySysf} :
      HasTypeCuSysf Γ M (.arr A B) → HasTypeCuSysf Γ N A → HasTypeCuSysf Γ (.app M N) B
  | gen {Γ : CtxSysf} {M : DbUlc} {A : TySysf} :
      HasTypeCuSysf (Γ.map shiftTySysf) M A → HasTypeCuSysf Γ M (.all A)
  | inst {Γ : CtxSysf} {M : DbUlc} {A : TySysf} (B : TySysf) :
      HasTypeCuSysf Γ M (.all A) → HasTypeCuSysf Γ M (instTySysf A B)

/-- The erasure `|M|` of a term in the style of Church: the types are removed. -/
def eraseSysf : TmSysf → DbUlc
  | .idx i => .idx i
  | .lam _ M => .lam (eraseSysf M)
  | .app M N => .app (eraseSysf M) (eraseSysf N)
  | .tlam M => eraseSysf M
  | .tapp M _ => eraseSysf M

theorem hasTypeCuSysf_eraseSysf {Γ : CtxSysf} {M : TmSysf} {A : TySysf}
    (h : HasTypeSysf Γ M A) : HasTypeCuSysf Γ (eraseSysf M) A := by
  induction h with
  | var h => exact .var h
  | lam _ ih => exact .lam ih
  | app _ _ ihM ihN => exact .app ihM ihN
  | tlam _ ih => exact .gen ih
  | tapp B _ ih => exact .inst B ih

/-! ### The relational interpretation -/

/-- The β-equality `=_β` of System F: the equivalence closure of the β-step. -/
abbrev ConvSysf : TmSysf → TmSysf → Prop :=
  EqvGen BetaSysf

/-- A type is closed when it has no free type index. -/
def ClosedTySysf (B : TySysf) : Prop :=
  ∀ i, ¬ FreeTySysf i B

/-- A binary relation on terms. -/
abbrev RelSysf : Type :=
  TmSysf → TmSysf → Prop

/-- For closed types `B` and `C`, a relation `R : B ↔ C` is a set of pairs `(b, c)` with `⊢ b : B`
and `⊢ c : C`, closed under conversion. -/
structure IsRelSysf (B C : TySysf) (R : RelSysf) : Prop where
  typed : ∀ b c, R b c → HasTypeSysf [] b B ∧ HasTypeSysf [] c C
  conv : ∀ b c b' c', R b c → ConvSysf b b' → ConvSysf c c' → HasTypeSysf [] b' B →
    HasTypeSysf [] c' C → R b' c'

/-- **Definition (Relational interpretation).** An environment `ρ` assigns to each type variable
`X` of a finite set `dom(ρ)` two closed types `ρ₁ X` and `ρ₂ X` and a relation
`ρ X : ρ₁ X ↔ ρ₂ X`.

In Lean: the type variables are the de Bruijn indices, and an environment gives a value to every
index, so that `FTV(A) ⊆ dom(ρ)` holds for every type `A`; the relation of a type depends only on
the values at its free indices. The conditions on the values are `EnvSysf.Wf`. -/
@[book "def:sysf-relation", ext]
structure EnvSysf where
  t1 : ℕ → TySysf
  t2 : ℕ → TySysf
  rel : ℕ → RelSysf

/-- **Definition (Relational interpretation).** The values of an environment are closed types and
relations between them. -/
@[book "def:sysf-relation"]
def EnvSysf.Wf (ρ : EnvSysf) : Prop :=
  ∀ i, ClosedTySysf (ρ.t1 i) ∧ ClosedTySysf (ρ.t2 i) ∧ IsRelSysf (ρ.t1 i) (ρ.t2 i) (ρ.rel i)

/-- The relations of an environment with `R` put in front. -/
def consRelSysf (R : RelSysf) (σ : ℕ → RelSysf) : ℕ → RelSysf
  | 0 => R
  | i + 1 => σ i

/-- **Definition (Relational interpretation).** The environment `ρ[X ↦ R]` for the bound variable
`X` of a `∀`, which is the index `0`: it sends `X` to `B`, `C` and `R`. -/
@[book "def:sysf-relation"]
def EnvSysf.cons (ρ : EnvSysf) (B C : TySysf) (R : RelSysf) : EnvSysf :=
  ⟨consTySysf B ρ.t1, consTySysf C ρ.t2, consRelSysf R ρ.rel⟩

/-- **Definition (Relational interpretation).** The environment `ρ` with the variable `i` sent to
`B`, `C` and `R`. -/
@[book "def:sysf-relation"]
def EnvSysf.update (ρ : EnvSysf) (i : ℕ) (B C : TySysf) (R : RelSysf) : EnvSysf :=
  ⟨Function.update ρ.t1 i B, Function.update ρ.t2 i C, Function.update ρ.rel i R⟩

/-- **Definition (Relational interpretation).** For a type `A` let `ρ₁ A` and `ρ₂ A` be `A` with
each free `X` replaced by `ρ₁ X` and by `ρ₂ X`. The relation `⟦A⟧ρ : ρ₁ A ↔ ρ₂ A` is defined by
recursion on `A`:
1. `⟦X⟧ρ = ρ X`;
2. `(f, g) ∈ ⟦A → B⟧ρ` if `(f a, g b) ∈ ⟦B⟧ρ` for all `(a, b) ∈ ⟦A⟧ρ`;
3. `(f, g) ∈ ⟦∀X.A⟧ρ` if `(f [B], g [C]) ∈ ⟦A⟧ρ[X ↦ R]` for all closed types `B`, `C` and all
   relations `R : B ↔ C`.
Here `ρ[X ↦ R]` is `ρ` with `X` sent to `B`, `C` and `R`. For a closed type `A` we write `⟦A⟧`
for `⟦A⟧ρ` with any `ρ`.

In Lean: `ρ₁ A` is `sbTySysf ρ.t1 A` and `⟦A⟧ρ` is `interpSysf A ρ`. In clauses 2 and 3 the pair
`(f, g)` is also typed, with `⊢ f : ρ₁ A` and `⊢ g : ρ₂ A` for the type `A` of the clause, since
all terms of the relation are closed and typed. -/
@[book "def:sysf-relation"]
def interpSysf : TySysf → EnvSysf → RelSysf
  | .tvar i, ρ => ρ.rel i
  | .arr A B, ρ => fun f g =>
      HasTypeSysf [] f (.arr (sbTySysf ρ.t1 A) (sbTySysf ρ.t1 B)) ∧
        HasTypeSysf [] g (.arr (sbTySysf ρ.t2 A) (sbTySysf ρ.t2 B)) ∧
          ∀ a b, interpSysf A ρ a b → interpSysf B ρ (.app f a) (.app g b)
  | .all A, ρ => fun f g =>
      HasTypeSysf [] f (.all (sbTySysf (upTySysf ρ.t1) A)) ∧
        HasTypeSysf [] g (.all (sbTySysf (upTySysf ρ.t2) A)) ∧
          ∀ B C, ClosedTySysf B → ClosedTySysf C → ∀ R, IsRelSysf B C R →
            interpSysf A (ρ.cons B C R) (.tapp f B) (.tapp g C)

theorem convSysf_appL {M M' : TmSysf} (N : TmSysf) (h : ConvSysf M M') :
    ConvSysf (.app M N) (.app M' N) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (.appL N h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem convSysf_tappL {M M' : TmSysf} (B : TySysf) (h : ConvSysf M M') :
    ConvSysf (.tapp M B) (.tapp M' B) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (.tappL B h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem instTySysf_upTySysf (σ : ℕ → TySysf) (A B : TySysf) :
    instTySysf (sbTySysf (upTySysf σ) A) B = sbTySysf (consTySysf B σ) A := by
  unfold instTySysf
  rw [sbTySysf_sbTySysf]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact instTySysf_shiftTySysf (σ i) B

theorem freeTySysf_renTySysf (A : TySysf) :
    ∀ (ξ : ℕ → ℕ) (m : ℕ), FreeTySysf m (renTySysf ξ A) → ∃ n, FreeTySysf n A ∧ ξ n = m := by
  induction A with
  | tvar i => exact fun ξ m h => ⟨i, rfl, Eq.symm h⟩
  | arr A B ihA ihB =>
    intro ξ m h
    rcases h with h | h
    · obtain ⟨n, h1, h2⟩ := ihA ξ m h
      exact ⟨n, Or.inl h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := ihB ξ m h
      exact ⟨n, Or.inr h1, h2⟩
  | all A ih =>
    intro ξ m h
    obtain ⟨n, h1, h2⟩ := ih (upRenUlc ξ) (m + 1) h
    cases n with
    | zero => exact (Nat.succ_ne_zero m h2.symm).elim
    | succ k => exact ⟨k, h1, Nat.succ.inj h2⟩

theorem freeTySysf_sbTySysf (A : TySysf) :
    ∀ (σ : ℕ → TySysf) (j : ℕ), FreeTySysf j (sbTySysf σ A) →
      ∃ i, FreeTySysf i A ∧ FreeTySysf j (σ i) := by
  induction A with
  | tvar i => exact fun σ j h => ⟨i, rfl, h⟩
  | arr A B ihA ihB =>
    intro σ j h
    rcases h with h | h
    · obtain ⟨i, h1, h2⟩ := ihA σ j h
      exact ⟨i, Or.inl h1, h2⟩
    · obtain ⟨i, h1, h2⟩ := ihB σ j h
      exact ⟨i, Or.inr h1, h2⟩
  | all A ih =>
    intro σ j h
    obtain ⟨i, h1, h2⟩ := ih (upTySysf σ) (j + 1) h
    cases i with
    | zero => exact (Nat.succ_ne_zero j h2).elim
    | succ k =>
      obtain ⟨n, h3, h4⟩ := freeTySysf_renTySysf (σ k) Nat.succ (j + 1) h2
      exact ⟨k, h1, Nat.succ.inj h4 ▸ h3⟩

theorem closedTySysf_sbTySysf {σ : ℕ → TySysf} (hσ : ∀ i, ClosedTySysf (σ i)) (A : TySysf) :
    ClosedTySysf (sbTySysf σ A) := fun j h =>
  let ⟨i, _, h2⟩ := freeTySysf_sbTySysf A σ j h
  hσ i j h2

theorem isRelSysf_interpSysf (A : TySysf) :
    ∀ ρ : EnvSysf, ρ.Wf → IsRelSysf (sbTySysf ρ.t1 A) (sbTySysf ρ.t2 A) (interpSysf A ρ) := by
  induction A with
  | tvar i => exact fun ρ hρ => (hρ i).2.2
  | arr A B ihA ihB =>
    intro ρ hρ
    refine ⟨fun f g h => ?_, fun f g f' g' h hf hg tf tg => ?_⟩
    · simp only [interpSysf] at h
      exact ⟨h.1, h.2.1⟩
    · simp only [interpSysf] at h ⊢
      refine ⟨tf, tg, fun a b hab => ?_⟩
      have hA := (ihA ρ hρ).typed a b hab
      exact (ihB ρ hρ).conv _ _ _ _ (h.2.2 a b hab) (convSysf_appL a hf) (convSysf_appL b hg)
        (.app tf hA.1) (.app tg hA.2)
  | all A ih =>
    intro ρ hρ
    refine ⟨fun f g h => ?_, fun f g f' g' h hf hg tf tg => ?_⟩
    · simp only [interpSysf] at h
      exact ⟨h.1, h.2.1⟩
    · simp only [interpSysf] at h ⊢
      refine ⟨tf, tg, fun B C hB hC R hR => ?_⟩
      have hρ' : (ρ.cons B C R).Wf := fun i => by
        cases i with
        | zero => exact ⟨hB, hC, hR⟩
        | succ i => exact hρ i
      have t1 := HasTypeSysf.tapp B tf
      have t2 := HasTypeSysf.tapp C tg
      rw [instTySysf_upTySysf] at t1 t2
      exact (ih (ρ.cons B C R) hρ').conv _ _ _ _ (h.2.2 B C hB hC R hR) (convSysf_tappL B hf)
        (convSysf_tappL C hg) t1 t2

theorem sbTySysf_congrFree (A : TySysf) :
    ∀ {σ τ : ℕ → TySysf}, (∀ i, FreeTySysf i A → σ i = τ i) → sbTySysf σ A = sbTySysf τ A := by
  induction A with
  | tvar i => exact fun h => h i rfl
  | arr A B ihA ihB =>
    intro σ τ h
    exact congrArg₂ TySysf.arr (ihA (σ := σ) (τ := τ) fun i hi => h i (Or.inl hi))
      (ihB (σ := σ) (τ := τ) fun i hi => h i (Or.inr hi))
  | all A ih =>
    intro σ τ h
    refine congrArg TySysf.all (ih (σ := upTySysf σ) (τ := upTySysf τ) fun i hi => ?_)
    cases i with
    | zero => rfl
    | succ i => exact congrArg (renTySysf Nat.succ) (h i hi)

theorem interpSysf_congrFree (A : TySysf) :
    ∀ ρ ρ' : EnvSysf, (∀ i, FreeTySysf i A → ρ.t1 i = ρ'.t1 i ∧ ρ.t2 i = ρ'.t2 i ∧
      ρ.rel i = ρ'.rel i) → interpSysf A ρ = interpSysf A ρ' := by
  induction A with
  | tvar i => exact fun ρ ρ' h => (h i rfl).2.2
  | arr A B ihA ihB =>
    intro ρ ρ' h
    have e1 : TySysf.arr (sbTySysf ρ.t1 A) (sbTySysf ρ.t1 B) =
        .arr (sbTySysf ρ'.t1 A) (sbTySysf ρ'.t1 B) :=
      sbTySysf_congrFree (.arr A B) fun i hi => (h i hi).1
    have e2 : TySysf.arr (sbTySysf ρ.t2 A) (sbTySysf ρ.t2 B) =
        .arr (sbTySysf ρ'.t2 A) (sbTySysf ρ'.t2 B) :=
      sbTySysf_congrFree (.arr A B) fun i hi => (h i hi).2.1
    have eA := ihA ρ ρ' fun i hi => h i (Or.inl hi)
    have eB := ihB ρ ρ' fun i hi => h i (Or.inr hi)
    simp only [interpSysf, e1, e2, eA, eB]
  | all A ih =>
    intro ρ ρ' h
    have e1 : TySysf.all (sbTySysf (upTySysf ρ.t1) A) = .all (sbTySysf (upTySysf ρ'.t1) A) :=
      sbTySysf_congrFree (.all A) fun i hi => (h i hi).1
    have e2 : TySysf.all (sbTySysf (upTySysf ρ.t2) A) = .all (sbTySysf (upTySysf ρ'.t2) A) :=
      sbTySysf_congrFree (.all A) fun i hi => (h i hi).2.1
    have e : ∀ B C R, interpSysf A (ρ.cons B C R) = interpSysf A (ρ'.cons B C R) :=
      fun B C R => ih _ _ fun i hi => by
        cases i with
        | zero => exact ⟨rfl, rfl, rfl⟩
        | succ i => exact h i hi
    simp only [interpSysf, e1, e2, e]

/-- The environment `ρ` read through a renaming `ξ` of the type indices. -/
def EnvSysf.ren (ρ : EnvSysf) (ξ : ℕ → ℕ) : EnvSysf :=
  ⟨ρ.t1 ∘ ξ, ρ.t2 ∘ ξ, ρ.rel ∘ ξ⟩

theorem EnvSysf.ren_t1 (ρ : EnvSysf) (ξ : ℕ → ℕ) : (ρ.ren ξ).t1 = ρ.t1 ∘ ξ := rfl

theorem EnvSysf.ren_t2 (ρ : EnvSysf) (ξ : ℕ → ℕ) : (ρ.ren ξ).t2 = ρ.t2 ∘ ξ := rfl

theorem EnvSysf.cons_ren (ρ : EnvSysf) (ξ : ℕ → ℕ) (B C : TySysf) (R : RelSysf) :
    (ρ.cons B C R).ren (upRenUlc ξ) = (ρ.ren ξ).cons B C R := by
  refine EnvSysf.ext ?_ ?_ ?_ <;> funext i <;> cases i <;> rfl

theorem EnvSysf.cons_ren_succ (ρ : EnvSysf) (B C : TySysf) (R : RelSysf) :
    (ρ.cons B C R).ren Nat.succ = ρ := by
  refine EnvSysf.ext ?_ ?_ ?_ <;> funext i <;> rfl

theorem upTySysf_comp_upRenUlc (σ : ℕ → TySysf) (ξ : ℕ → ℕ) :
    upTySysf σ ∘ upRenUlc ξ = upTySysf (σ ∘ ξ) := by
  funext i; cases i <;> rfl

theorem interpSysf_renTySysf (A : TySysf) :
    ∀ (ξ : ℕ → ℕ) (ρ : EnvSysf), interpSysf (renTySysf ξ A) ρ = interpSysf A (ρ.ren ξ) := by
  induction A with
  | tvar i => exact fun _ _ => rfl
  | arr A B ihA ihB =>
    intro ξ ρ
    simp only [renTySysf, interpSysf, sbTySysf_renTySysf, EnvSysf.ren_t1, EnvSysf.ren_t2, ihA,
      ihB]
  | all A ih =>
    intro ξ ρ
    simp only [renTySysf, interpSysf, sbTySysf_renTySysf, upTySysf_comp_upRenUlc,
      EnvSysf.ren_t1, EnvSysf.ren_t2, ih, EnvSysf.cons_ren]

/-- The environment that sends the index `i` to `ρ₁ (σ i)`, `ρ₂ (σ i)` and `⟦σ i⟧ρ`. -/
def EnvSysf.comp (ρ : EnvSysf) (σ : ℕ → TySysf) : EnvSysf :=
  ⟨sbTySysf ρ.t1 ∘ σ, sbTySysf ρ.t2 ∘ σ, fun i => interpSysf (σ i) ρ⟩

theorem EnvSysf.comp_t1 (ρ : EnvSysf) (σ : ℕ → TySysf) : (ρ.comp σ).t1 = sbTySysf ρ.t1 ∘ σ :=
  rfl

theorem EnvSysf.comp_t2 (ρ : EnvSysf) (σ : ℕ → TySysf) : (ρ.comp σ).t2 = sbTySysf ρ.t2 ∘ σ :=
  rfl

theorem EnvSysf.cons_comp (ρ : EnvSysf) (σ : ℕ → TySysf) (B C : TySysf) (R : RelSysf) :
    (ρ.cons B C R).comp (upTySysf σ) = (ρ.comp σ).cons B C R := by
  refine EnvSysf.ext ?_ ?_ ?_ <;> funext i
  · cases i with
    | zero => rfl
    | succ i => exact sbTySysf_cons_shiftTySysf _ _ _
  · cases i with
    | zero => rfl
    | succ i => exact sbTySysf_cons_shiftTySysf _ _ _
  · cases i with
    | zero => rfl
    | succ i =>
      change interpSysf (renTySysf Nat.succ (σ i)) (ρ.cons B C R) = interpSysf (σ i) ρ
      rw [interpSysf_renTySysf, EnvSysf.cons_ren_succ]

theorem sbTySysf_upTySysf_comp (τ σ : ℕ → TySysf) :
    sbTySysf (upTySysf τ) ∘ upTySysf σ = upTySysf (sbTySysf τ ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (sbTySysf_renTySysf _ _ _).trans (renTySysf_sbTySysf _ _ _).symm

theorem interpSysf_sbTySysf (A : TySysf) :
    ∀ (σ : ℕ → TySysf) (ρ : EnvSysf), interpSysf (sbTySysf σ A) ρ = interpSysf A (ρ.comp σ) := by
  induction A with
  | tvar i => exact fun _ _ => rfl
  | arr A B ihA ihB =>
    intro σ ρ
    simp only [sbTySysf, interpSysf, sbTySysf_sbTySysf, EnvSysf.comp_t1, EnvSysf.comp_t2, ihA,
      ihB]
  | all A ih =>
    intro σ ρ
    simp only [sbTySysf, interpSysf, sbTySysf_sbTySysf, sbTySysf_upTySysf_comp,
      EnvSysf.comp_t1, EnvSysf.comp_t2, ih, EnvSysf.cons_comp]

/-- **Lemma (Properties of the interpretation).**
1. Each `⟦A⟧ρ` is a relation `ρ₁ A ↔ ρ₂ A`: it is closed under conversion.
2. If `X` is not free in `A`, then `⟦A⟧ρ[X ↦ R] = ⟦A⟧ρ`.
3. `⟦A[X := B]⟧ρ = ⟦A⟧ρ[X ↦ ⟦B⟧ρ]`, where `X` is sent to `ρ₁ B`, `ρ₂ B` and `⟦B⟧ρ`.

In Lean: part 1 is for an environment `ρ` with closed types and relations as values, and it says
as well that `ρ₁ A` and `ρ₂ A` are closed. In part 2 the variable `X` is the index `i`, and part 2
holds for any values `B`, `C` and `R` at `X`. In part 3 the variable `X` is the index `0` of `A`,
the bound variable of `∀X.A`, as in `instTySysf A B`. -/
@[book "lem:sysf-relation"]
theorem relationSysf :
    (∀ (A : TySysf) (ρ : EnvSysf), ρ.Wf → ClosedTySysf (sbTySysf ρ.t1 A) ∧
      ClosedTySysf (sbTySysf ρ.t2 A) ∧ IsRelSysf (sbTySysf ρ.t1 A) (sbTySysf ρ.t2 A)
        (interpSysf A ρ)) ∧
    (∀ (A : TySysf) (ρ : EnvSysf) (i : ℕ) (B C : TySysf) (R : RelSysf), ¬ FreeTySysf i A →
      interpSysf A (ρ.update i B C R) = interpSysf A ρ) ∧
    (∀ (A B : TySysf) (ρ : EnvSysf), interpSysf (instTySysf A B) ρ =
      interpSysf A (ρ.cons (sbTySysf ρ.t1 B) (sbTySysf ρ.t2 B) (interpSysf B ρ))) := by
  refine ⟨fun A ρ hρ => ⟨closedTySysf_sbTySysf (fun i => (hρ i).1) A,
    closedTySysf_sbTySysf (fun i => (hρ i).2.1) A, isRelSysf_interpSysf A ρ hρ⟩,
    fun A ρ i B C R hA => ?_, fun A B ρ => ?_⟩
  · refine interpSysf_congrFree A _ _ fun j hj => ?_
    have hji : j ≠ i := fun e => hA (e ▸ hj)
    exact ⟨Function.update_of_ne hji _ _, Function.update_of_ne hji _ _,
      Function.update_of_ne hji _ _⟩
  · unfold instTySysf
    rw [interpSysf_sbTySysf]
    congr 1
    refine EnvSysf.ext ?_ ?_ ?_ <;> funext i <;> cases i <;> rfl

end Math3.F7
