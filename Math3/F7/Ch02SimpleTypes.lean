/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch01Untyped

/-!
# F7 Chapter 2: Simple Types and Tait's Normalization Proof

The statements of Chapter 2 of F7 Type Theory.

The simple types are `TyStlc`, with base types `base n`, type variables `tvar n` and arrows
`arr A B`. The terms are the terms with indices `DbUlc` of Chapter 1, so a variable is an index
and a context is a list of types `ContextStlc`: the index `i` has the type at position `i`, and
`Γ, x : A` is `A :: Γ`. The typing judgement `HasTypeStlc Γ M A` is the system in the style of
Curry on these pure terms; the terms in the style of Church, with a type on each `λ`, are
`TmChStlc`, typed by `HasTypeChStlc`. Named free variables `fv x` have no type. Reduction is the
relation `BetaUlc` of Chapter 1, and the substitution `M[x := N]` of a β-step is
`betaContrUlc M N`. The simultaneous substitution `M[x₁ := N₁, …, xₙ := Nₙ]` is `sbUlc σ M` with
`σ i = N_i`.

The reducible terms `RedStlc A` are defined by induction on `A`, with strongly normalizing terms
for atoms. Tait's proof gives strong normalization for every typable term.

The exercise on Church numerals in Lean uses the numerals `numStlc n` of the type
`NumStlc α = (α → α) → α → α`, defined here.

These statements are not stated here: `prop:stlc-equations`, `prop:stlc-unification`,
`thm:stlc-principal`, `lem:stlc-created`, `lem:stlc-closed-normal`, `thm:stlc-schwichtenberg`,
`prop:stlc-no-predecessor` and `prop:stlc-no-interpreter`.
-/

namespace Math3.F7

open Relation

/-! ### Types, contexts and typing -/

/-- **Definition (simple type).** Fix a set of base types and a set of type variables; both are
atoms. The simple types are built by two rules: every atom is a simple type, and if `A` and `B`
are simple types, then `A → B` is a simple type.

In Lean: the base types and the type variables are numbered by the natural numbers. -/
@[book "def:stlc-type"]
inductive TyStlc : Type
  | base (n : ℕ) : TyStlc
  | tvar (n : ℕ) : TyStlc
  | arr (A B : TyStlc) : TyStlc
  deriving DecidableEq

/-- **Definition (typing context).** A typing context is a finite list `x₁ : A₁, …, xₙ : Aₙ` of
variables with types, in which the variables are different; `Γ, x : A` is `Γ` with `x : A` added
at the end.

In Lean: with indices for variables, a context is the list of the types, the type of the index
`0` first. The variables are different by construction, the domain of `Γ` is the set of indices
below its length, and `Γ, x : A` is `A :: Γ`. -/
@[book "def:stlc-context"]
abbrev ContextStlc : Type := List TyStlc

/-- **Definition (typing judgement).** A judgement `Γ ⊢ M : A` is derivable in the simply typed
λ-calculus if it is the conclusion of a finite tree built with three rules: `Γ ⊢ x : A` for
`x : A` in `Γ`; from `Γ, x : A ⊢ M : B` infer `Γ ⊢ λx.M : A → B`; from `Γ ⊢ M : A → B` and
`Γ ⊢ N : A` infer `Γ ⊢ M N : B`. This is the style of Curry, on pure terms.

In Lean: on the terms with indices of Chapter 1. -/
@[book "def:stlc-typing"]
inductive HasTypeStlc : ContextStlc → DbUlc → TyStlc → Prop
  | var {Γ : ContextStlc} {i : ℕ} {A : TyStlc} : Γ[i]? = some A → HasTypeStlc Γ (.idx i) A
  | lam {Γ : ContextStlc} {A B : TyStlc} {M : DbUlc} :
      HasTypeStlc (A :: Γ) M B → HasTypeStlc Γ (.lam M) (.arr A B)
  | app {Γ : ContextStlc} {A B : TyStlc} {M N : DbUlc} :
      HasTypeStlc Γ M (.arr A B) → HasTypeStlc Γ N A → HasTypeStlc Γ (.app M N) B

/-- The terms in the style of Church: each abstraction `λx:A.M` carries the type of its
variable. -/
inductive TmChStlc : Type
  | idx (i : ℕ) : TmChStlc
  | lam (A : TyStlc) (M : TmChStlc) : TmChStlc
  | app (M N : TmChStlc) : TmChStlc

/-- **Definition (typing judgement).** In the style of Church the rule for abstraction concludes
`Γ ⊢ λx:A.M : A → B` from `Γ, x : A ⊢ M : B`. -/
@[book "def:stlc-typing"]
inductive HasTypeChStlc : ContextStlc → TmChStlc → TyStlc → Prop
  | var {Γ : ContextStlc} {i : ℕ} {A : TyStlc} : Γ[i]? = some A → HasTypeChStlc Γ (.idx i) A
  | lam {Γ : ContextStlc} {A B : TyStlc} {M : TmChStlc} :
      HasTypeChStlc (A :: Γ) M B → HasTypeChStlc Γ (.lam A M) (.arr A B)
  | app {Γ : ContextStlc} {A B : TyStlc} {M N : TmChStlc} :
      HasTypeChStlc Γ M (.arr A B) → HasTypeChStlc Γ N A → HasTypeChStlc Γ (.app M N) B

/-- The pure term of a term in the style of Church: the types on the abstractions removed. -/
def eraseStlc : TmChStlc → DbUlc
  | .idx i => .idx i
  | .lam _ M => .lam (eraseStlc M)
  | .app M N => .app (eraseStlc M) (eraseStlc N)

theorem hasTypeStlc_erase {Γ : ContextStlc} {M : TmChStlc} {A : TyStlc}
    (h : HasTypeChStlc Γ M A) : HasTypeStlc Γ (eraseStlc M) A := by
  induction h with
  | var h => exact .var h
  | lam _ ih => exact .lam ih
  | app _ _ ihM ihN => exact .app ihM ihN

/-! ### Basic properties -/

/-- `ClosedInUlc k M`: every free variable of `M` is an index below `k`. -/
def ClosedInUlc : ℕ → DbUlc → Prop
  | k, .idx i => i < k
  | _, .fv _ => False
  | k, .lam M => ClosedInUlc (k + 1) M
  | k, .app M N => ClosedInUlc k M ∧ ClosedInUlc k N

theorem lt_length_of_getElem?_stlc {Γ : ContextStlc} {i : ℕ} {A : TyStlc} (h : Γ[i]? = some A) :
    i < Γ.length := by
  by_contra hi
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

theorem hasTypeStlc_renUlc {Γ Δ : ContextStlc} {M : DbUlc} {A : TyStlc} {ρ : ℕ → ℕ}
    (h : HasTypeStlc Γ M A) (hρ : ∀ i B, Γ[i]? = some B → Δ[ρ i]? = some B) :
    HasTypeStlc Δ (renUlc ρ M) A := by
  induction h generalizing Δ ρ with
  | var h => exact .var (hρ _ _ h)
  | lam _ ih =>
    refine .lam (ih fun i B hi => ?_)
    cases i with
    | zero => simpa [upRenUlc] using hi
    | succ i => simpa [upRenUlc] using hρ i B (by simpa using hi)
  | app _ _ ihM ihN => exact .app (ihM hρ) (ihN hρ)

/-- **Proposition (free variables and weakening).** Let `Γ ⊢ M : A`.
1. Every free variable of `M` is in `dom(Γ)`.
2. If `Γ ⊆ Δ`, then `Δ ⊢ M : A`.
3. If `Γ'` is the part of `Γ` with the variables in `FV(M)`, then `Γ' ⊢ M : A`.

In Lean: with indices, part 2 is stated for a context `Δ` that extends `Γ` at the end, the
variables of `Γ` keeping their indices, and part 3 for the first `k` entries of `Γ` when every
free index of `M` is below `k`. -/
@[book "prop:stlc-weakening"]
theorem weakeningStlc {Γ : ContextStlc} {M : DbUlc} {A : TyStlc} (h : HasTypeStlc Γ M A) :
    ClosedInUlc Γ.length M ∧ (∀ Δ : ContextStlc, Γ <+: Δ → HasTypeStlc Δ M A) ∧
    ∀ k, ClosedInUlc k M → HasTypeStlc (Γ.take k) M A := by
  refine ⟨?_, fun Δ hΔ => ?_, ?_⟩
  · induction h with
    | var h => exact lt_length_of_getElem?_stlc h
    | lam _ ih => exact ih
    | app _ _ ihM ihN => exact ⟨ihM, ihN⟩
  · obtain ⟨t, rfl⟩ := hΔ
    have h' := hasTypeStlc_renUlc (Δ := Γ ++ t) (ρ := id) h fun i B hi => by
      rw [id, List.getElem?_append_left (lt_length_of_getElem?_stlc hi)]
      exact hi
    rwa [renUlc_id] at h'
  · induction h with
    | @var Γ i _ h =>
      intro k hk
      refine .var ?_
      rw [List.getElem?_take_of_lt hk]
      exact h
    | lam _ ih => exact fun k hk => .lam (ih (k + 1) hk)
    | app _ _ ihM ihN => exact fun k hk => .app (ihM k hk.1) (ihN k hk.2)

/-- `SubtermUlc N M`: `N` is a subterm of `M`. -/
inductive SubtermUlc : DbUlc → DbUlc → Prop
  | refl (M : DbUlc) : SubtermUlc M M
  | lam {N M : DbUlc} : SubtermUlc N M → SubtermUlc N (.lam M)
  | appL {N M : DbUlc} (P : DbUlc) : SubtermUlc N M → SubtermUlc N (.app M P)
  | appR {N : DbUlc} (M : DbUlc) {P : DbUlc} : SubtermUlc N P → SubtermUlc N (.app M P)

/-- **Proposition (generation lemma).**
1. If `Γ ⊢ x : A`, then `x : A` is in `Γ`.
2. If `Γ ⊢ M N : B`, then there is a type `A` with `Γ ⊢ M : A → B` and `Γ ⊢ N : A`.
3. If `Γ ⊢ λx.M : C` and `x ∉ dom(Γ)`, then `C = A → B` for some `A` and `B` with
`Γ, x : A ⊢ M : B`.
4. Every subterm of a typable term is typable.

In Lean: in the style of Curry; the remark on the style of Church in part 3 is not stated. -/
@[book "prop:stlc-generation"]
theorem generationStlc :
    (∀ (Γ : ContextStlc) (i : ℕ) (A : TyStlc), HasTypeStlc Γ (.idx i) A → Γ[i]? = some A) ∧
    (∀ (Γ : ContextStlc) (M N : DbUlc) (B : TyStlc), HasTypeStlc Γ (.app M N) B →
      ∃ A, HasTypeStlc Γ M (.arr A B) ∧ HasTypeStlc Γ N A) ∧
    (∀ (Γ : ContextStlc) (M : DbUlc) (C : TyStlc), HasTypeStlc Γ (.lam M) C →
      ∃ A B, C = .arr A B ∧ HasTypeStlc (A :: Γ) M B) ∧
    ∀ (Γ : ContextStlc) (M N : DbUlc) (A : TyStlc), HasTypeStlc Γ M A → SubtermUlc N M →
      ∃ Δ B, HasTypeStlc Δ N B := by
  refine ⟨fun Γ i A h => ?_, fun Γ M N B h => ?_, fun Γ M C h => ?_, fun Γ M N A h hs => ?_⟩
  · cases h with
    | var h => exact h
  · cases h with
    | app hM hN => exact ⟨_, hM, hN⟩
  · cases h with
    | lam h => exact ⟨_, _, rfl, h⟩
  · induction hs generalizing Γ A with
    | refl => exact ⟨Γ, A, h⟩
    | lam _ ih =>
      cases h with
      | lam h => exact ih _ _ h
    | appL _ _ ih =>
      cases h with
      | app hM _ => exact ih _ _ hM
    | appR _ _ ih =>
      cases h with
      | app _ hN => exact ih _ _ hN

/-- **Proposition (uniqueness of types).** In the style of Church, if `Γ ⊢ M : A` and
`Γ ⊢ M : A'`, then `A = A'`. -/
@[book "prop:stlc-unique-type"]
theorem uniqueTypeStlc {Γ : ContextStlc} {M : TmChStlc} {A A' : TyStlc}
    (h₁ : HasTypeChStlc Γ M A) (h₂ : HasTypeChStlc Γ M A') : A = A' := by
  induction h₁ generalizing A' with
  | var h =>
    cases h₂ with
    | var h' => exact Option.some.inj (h.symm.trans h')
  | lam _ ih =>
    cases h₂ with
    | lam h' => rw [ih h']
  | app _ _ ihM _ =>
    cases h₂ with
    | app hM' _ => exact (TyStlc.arr.inj (ihM hM')).2

/-- **Definition (degree).** The degree `δ(A)` of a type is its height as a tree: `δ(A) = 1` for
an atom and `δ(A → B) = 1 + max(δ(A), δ(B))`.

In Lean: the degrees of redexes and of terms, which need the types of the terms in the style of
Church, are not defined. -/
@[book "def:stlc-degree"]
def degTyStlc : TyStlc → ℕ
  | .base _ => 1
  | .tvar _ => 1
  | .arr A B => 1 + max (degTyStlc A) (degTyStlc B)

/-- The term `Y = λf.(λx.f(x x))(λx.f(x x))`. -/
def combYStlc : DbUlc :=
  .lam (.app (.lam (.app (.idx 1) (.app (.idx 0) (.idx 0))))
    (.lam (.app (.idx 1) (.app (.idx 0) (.idx 0)))))

/-- **Proposition (self-application has no type).** No typable term has a subterm of the form
`x x`, for a variable `x`. So the terms `λx.x x`, `Ω = (λx.x x)(λx.x x)` and
`Y = λf.(λx.f(x x))(λx.f(x x))` have no type, in any context.

In Lean: the variables are the indices; a named variable `fv x` has no type. -/
@[book "prop:stlc-no-omega"]
theorem noSelfAppStlc :
    (∀ (Γ : ContextStlc) (M : DbUlc) (A : TyStlc) (i : ℕ), HasTypeStlc Γ M A →
      ¬ SubtermUlc (.app (.idx i) (.idx i)) M) ∧
    (∀ (Γ : ContextStlc) (A : TyStlc), ¬ HasTypeStlc Γ omegaUlc A) ∧
    (∀ (Γ : ContextStlc) (A : TyStlc), ¬ HasTypeStlc Γ bigOmegaUlc A) ∧
    ∀ (Γ : ContextStlc) (A : TyStlc), ¬ HasTypeStlc Γ combYStlc A := by
  have key : ∀ (Γ : ContextStlc) (M : DbUlc) (A : TyStlc) (i : ℕ), HasTypeStlc Γ M A →
      ¬ SubtermUlc (.app (.idx i) (.idx i)) M := by
    intro Γ M A i h hs
    obtain ⟨Δ, B, hB⟩ := generationStlc.2.2.2 Γ M _ A h hs
    cases hB with
    | app h1 h2 =>
      cases h1 with
      | var e1 =>
        cases h2 with
        | var e2 =>
          have h3 := congrArg degTyStlc (Option.some.inj (e1.symm.trans e2))
          simp only [degTyStlc] at h3
          omega
  refine ⟨key, fun Γ A h => key Γ _ A 0 h (.lam (.refl _)),
    fun Γ A h => key Γ _ A 0 h (.appL _ (.lam (.refl _))),
    fun Γ A h => key Γ _ A 0 h (.lam (.appL _ (.lam (.appR _ (.refl _)))))⟩

theorem hasTypeStlc_sbUlc {Γ Δ : ContextStlc} {M : DbUlc} {A : TyStlc} {σ : ℕ → DbUlc}
    (h : HasTypeStlc Γ M A) (hσ : ∀ i B, Γ[i]? = some B → HasTypeStlc Δ (σ i) B) :
    HasTypeStlc Δ (sbUlc σ M) A := by
  induction h generalizing Δ σ with
  | var h => exact hσ _ _ h
  | lam _ ih =>
    refine .lam (ih fun i B hi => ?_)
    cases i with
    | zero => exact .var (by simpa using hi)
    | succ i => exact hasTypeStlc_renUlc (hσ i B (by simpa using hi)) fun j D hj => by simpa
  | app _ _ ihM ihN => exact .app (ihM hσ) (ihN hσ)

/-- **Proposition (substitution lemma for typing).** If `Γ, x : A ⊢ M : B` and `Γ ⊢ N : A`, then
`Γ ⊢ M[x := N] : B`.

In Lean: `x` is the index `0` of `M`, and `M[x := N]` is the contractum `betaContrUlc M N`. -/
@[book "prop:stlc-substitution"]
theorem substitutionStlc {Γ : ContextStlc} {M N : DbUlc} {A B : TyStlc}
    (hM : HasTypeStlc (A :: Γ) M B) (hN : HasTypeStlc Γ N A) :
    HasTypeStlc Γ (betaContrUlc M N) B := by
  rw [betaContrUlc_eq]
  refine hasTypeStlc_sbUlc hM fun i C hi => ?_
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact hN
  | succ i => exact .var (by simpa using hi)

theorem hasTypeStlc_of_betaUlc {M N : DbUlc} (hb : BetaUlc M N) :
    ∀ {Γ : ContextStlc} {A : TyStlc}, HasTypeStlc Γ M A → HasTypeStlc Γ N A := by
  induction hb with
  | beta _ _ =>
    intro Γ A h
    cases h with
    | app hL hN =>
      cases hL with
      | lam hM => exact substitutionStlc hM hN
  | appL _ _ ih =>
    intro Γ A h
    cases h with
    | app hM hN => exact .app (ih hM) hN
  | appR _ _ ih =>
    intro Γ A h
    cases h with
    | app hM hN => exact .app hM (ih hN)
  | lam _ ih =>
    intro Γ A h
    cases h with
    | lam hM => exact .lam (ih hM)

/-- **Theorem (subject reduction).** If `Γ ⊢ M : A` and `M →_β N`, then `Γ ⊢ N : A`. So if
`Γ ⊢ M : A` and `M ↠_β N`, then `Γ ⊢ N : A`. -/
@[book "thm:stlc-subject-reduction"]
theorem subjectReductionStlc :
    (∀ (Γ : ContextStlc) (M N : DbUlc) (A : TyStlc), HasTypeStlc Γ M A → BetaUlc M N →
      HasTypeStlc Γ N A) ∧
    ∀ (Γ : ContextStlc) (M N : DbUlc) (A : TyStlc), HasTypeStlc Γ M A →
      ReflTransGen BetaUlc M N → HasTypeStlc Γ N A := by
  refine ⟨fun Γ M N A h hb => hasTypeStlc_of_betaUlc hb h, fun Γ M N A h hr => ?_⟩
  induction hr with
  | refl => exact h
  | tail _ hb ih => exact hasTypeStlc_of_betaUlc hb ih

/-! ### Type inference -/

/-- The substitution `s` of types for the type variables, applied to a type. -/
def substTyStlc (s : ℕ → TyStlc) : TyStlc → TyStlc
  | .base n => .base n
  | .tvar n => s n
  | .arr A B => .arr (substTyStlc s A) (substTyStlc s B)

/-- **Definition (unifier and principal type).** A unifier of a finite set `E` of type equations
is a substitution `s` with `s(A) = s(B)` for each equation `A = B` in `E`.

In Lean: the set is a list of pairs of types. -/
@[book "def:stlc-unifier"]
def UnifierStlc (s : ℕ → TyStlc) (E : List (TyStlc × TyStlc)) : Prop :=
  ∀ e ∈ E, substTyStlc s e.1 = substTyStlc s e.2

/-- **Definition (unifier and principal type).** A unifier `σ` of `E` is most general if every
unifier `s` of `E` factors through it: `s(A) = s(σ(A))` for every type `A`. -/
@[book "def:stlc-unifier"]
def MostGeneralUnifierStlc (σ : ℕ → TyStlc) (E : List (TyStlc × TyStlc)) : Prop :=
  UnifierStlc σ E ∧ ∀ s, UnifierStlc s E → ∀ A, substTyStlc s A = substTyStlc s (substTyStlc σ A)

/-- **Definition (unifier and principal type).** A principal type of a closed pure term `M` is a
type `A` with `⊢ M : A` such that every type `B` with `⊢ M : B` is an instance of `A`. -/
@[book "def:stlc-unifier"]
def PrincipalStlc (M : DbUlc) (A : TyStlc) : Prop :=
  HasTypeStlc [] M A ∧ ∀ B, HasTypeStlc [] M B → ∃ s, substTyStlc s A = B

/-! ### Reducible terms -/

/-- **Definition (reducible term).** For each type `A` a set `Red_A` of pure terms: `Red_A = SN`
for an atom `A`, and `Red_{A → B}` is the set of the terms `M` such that `M N ∈ Red_B` for every
`N ∈ Red_A`. -/
@[book "def:stlc-reducible"]
def RedStlc : TyStlc → DbUlc → Prop
  | .base _, M => SNUlc M
  | .tvar _, M => SNUlc M
  | .arr A B, M => ∀ N, RedStlc A N → RedStlc B (.app M N)

/-- **Definition (reducible term).** A term is neutral if it is not an abstraction. -/
@[book "def:stlc-reducible"]
def NeutralStlc (M : DbUlc) : Prop :=
  ∀ P, M ≠ .lam P

theorem crSNStlc :
    (∀ M, SNUlc M → SNUlc M) ∧ (∀ M M', SNUlc M → BetaUlc M M' → SNUlc M') ∧
    ∀ M, NeutralStlc M → (∀ M', BetaUlc M M' → SNUlc M') → SNUlc M := by
  refine ⟨fun _ h => h, fun M M' h hb => snUlc_of_acc ((acc_of_snUlc h).inv hb), ?_⟩
  intro M _ h
  exact snUlc_of_acc (Acc.intro M fun M' hb => acc_of_snUlc (h M' hb))

theorem snUlc_of_app {M N : DbUlc} (h : SNUlc (.app M N)) : SNUlc M := by
  rintro ⟨f, h0, hf⟩
  exact h ⟨fun n => .app (f n) N, congrArg (fun P => DbUlc.app P N) h0, fun n => .appL N (hf n)⟩

theorem crStlc : ∀ A : TyStlc,
    (∀ M, RedStlc A M → SNUlc M) ∧ (∀ M M', RedStlc A M → BetaUlc M M' → RedStlc A M') ∧
    ∀ M, NeutralStlc M → (∀ M', BetaUlc M M' → RedStlc A M') → RedStlc A M
  | .base _ => crSNStlc
  | .tvar _ => crSNStlc
  | .arr A B => by
    obtain ⟨a1, a2, a3⟩ := crStlc A
    obtain ⟨b1, b2, b3⟩ := crStlc B
    have hvar : RedStlc A (.idx 0) := a3 _ (fun _ h => nomatch h) fun _ h => nomatch h
    refine ⟨fun M hM => snUlc_of_app (b1 _ (hM _ hvar)),
      fun M M' hM hb N hN => b2 _ _ (hM N hN) (.appL N hb), ?_⟩
    intro M hne hred N hN
    have hacc := acc_of_snUlc (a1 N hN)
    induction hacc with
    | intro N _ ih =>
      refine b3 _ (fun _ h => nomatch h) fun Q hb => ?_
      rcases betaUlc_app_inv hb with ⟨P, hP, rfl⟩ | ⟨M', hM', rfl⟩ | ⟨N', hN', rfl⟩
      · exact absurd hP (hne P)
      · exact hred M' hM' N hN
      · exact ih N' hN' (a2 N N' hN hN')

theorem redStlc_idx (A : TyStlc) (i : ℕ) : RedStlc A (.idx i) :=
  (crStlc A).2.2 _ (fun _ h => nomatch h) fun _ h => nomatch h

/-- **Proposition (properties of reducible terms).** For every type `A`: (CR1) `Red_A ⊆ SN`;
(CR2) if `M ∈ Red_A` and `M →_β M'`, then `M' ∈ Red_A`; (CR3) if `M` is neutral and every `M'`
with `M →_β M'` is in `Red_A`, then `M ∈ Red_A`. In particular every variable is in `Red_A`. -/
@[book "prop:stlc-reducible-sn"]
theorem reducibleSNStlc (A : TyStlc) :
    (∀ M, RedStlc A M → SNUlc M) ∧ (∀ M M', RedStlc A M → BetaUlc M M' → RedStlc A M') ∧
    (∀ M, NeutralStlc M → (∀ M', BetaUlc M M' → RedStlc A M') → RedStlc A M) ∧
    ∀ i, RedStlc A (.idx i) :=
  ⟨(crStlc A).1, (crStlc A).2.1, (crStlc A).2.2, redStlc_idx A⟩

theorem betaUlc_sbUlc {P P' : DbUlc} (h : BetaUlc P P') (σ : ℕ → DbUlc) :
    BetaUlc (sbUlc σ P) (sbUlc σ P') := by
  induction h generalizing σ with
  | beta M N =>
    refine betaUlc_of_eq ?_
    rw [betaContrUlc_eq]
    exact sbUlc_beta σ M N
  | appL N _ ih => exact .appL _ (ih σ)
  | appR M _ ih => exact .appR _ (ih σ)
  | lam _ ih => exact .lam (ih _)

/-- **Lemma (substitution keeps steps).** If `P →_β P'`, then `P[x := N] →_β P'[x := N]` for
every term `N` and variable `x`.

In Lean: for every simultaneous substitution `σ` of the indices, and in particular for the
substitution of `N` for the index `0`, as in a β-step. -/
@[book "lem:stlc-subst-step"]
theorem substStepStlc {P P' : DbUlc} (h : BetaUlc P P') :
    (∀ σ, BetaUlc (sbUlc σ P) (sbUlc σ P')) ∧
    ∀ N, BetaUlc (betaContrUlc P N) (betaContrUlc P' N) := by
  refine ⟨betaUlc_sbUlc h, fun N => ?_⟩
  rw [betaContrUlc_eq, betaContrUlc_eq]
  exact betaUlc_sbUlc h _

theorem acc_of_acc_sbUlc (σ : ℕ → DbUlc) {Q : DbUlc} (hQ : Acc (flip BetaUlc) Q) :
    ∀ P, sbUlc σ P = Q → Acc (flip BetaUlc) P := by
  induction hQ with
  | intro Q _ ih =>
    intro P e
    refine Acc.intro P fun P' hb => ih (sbUlc σ P') ?_ P' rfl
    rw [← e]
    exact betaUlc_sbUlc hb σ

theorem redStlc_lam_aux {A B : TyStlc} (P : DbUlc) (hP : Acc (flip BetaUlc) P) :
    ∀ N, Acc (flip BetaUlc) N → RedStlc A N →
      (∀ N, RedStlc A N → RedStlc B (betaContrUlc P N)) → RedStlc B (.app (.lam P) N) := by
  induction hP with
  | intro P _ ihP =>
    intro N hN
    induction hN with
    | intro N hNa ihN =>
      intro hRN h
      refine (crStlc B).2.2 _ (fun _ e => nomatch e) fun Q hb => ?_
      rcases betaUlc_app_inv hb with ⟨P', hP', rfl⟩ | ⟨M', hM', rfl⟩ | ⟨N', hN', rfl⟩
      · cases hP'
        exact h N hRN
      · obtain ⟨P', rfl, hPP'⟩ := betaUlc_lam_inv hM'
        exact ihP P' hPP' N (Acc.intro N hNa) hRN fun N hN =>
          (crStlc B).2.1 _ _ (h N hN) ((substStepStlc hPP').2 N)
      · exact ihN N' hN' ((crStlc A).2.1 N N' hRN hN') h

/-- **Lemma (reducible abstractions).** If `P[x := N] ∈ Red_B` for every `N ∈ Red_A`, then
`λx.P ∈ Red_{A → B}`.

In Lean: `x` is the index `0` of `P`, and `P[x := N]` is the contractum `betaContrUlc P N`. -/
@[book "lem:stlc-abstraction"]
theorem abstractionStlc {A B : TyStlc} {P : DbUlc}
    (h : ∀ N, RedStlc A N → RedStlc B (betaContrUlc P N)) : RedStlc (.arr A B) (.lam P) := by
  have hP : Acc (flip BetaUlc) P :=
    acc_of_acc_sbUlc _ (acc_of_snUlc ((crStlc B).1 _ (h _ (redStlc_idx A 0)))) P
      (betaContrUlc_eq P _).symm
  exact fun N hN => redStlc_lam_aux P hP N (acc_of_snUlc ((crStlc A).1 N hN)) hN h

/-- **Theorem (typed terms are reducible).** Let `x₁ : A₁, …, xₙ : Aₙ ⊢ M : B`, and let
`N_i ∈ Red_{A_i}` for `i = 1, …, n`. Then `M[x₁ := N₁, …, xₙ := Nₙ] ∈ Red_B`.

In Lean: the simultaneous substitution is `sbUlc σ M`, where `σ i` is reducible at the type of
the index `i` in the context. -/
@[book "thm:stlc-tait"]
theorem taitStlc {Γ : ContextStlc} {M : DbUlc} {B : TyStlc} (h : HasTypeStlc Γ M B)
    (σ : ℕ → DbUlc) (hσ : ∀ i A, Γ[i]? = some A → RedStlc A (σ i)) :
    RedStlc B (sbUlc σ M) := by
  induction h generalizing σ with
  | var h => exact hσ _ _ h
  | lam _ ih =>
    refine abstractionStlc fun N hN => ?_
    have e : sbUlc (consUlc N DbUlc.idx) ∘ upUlc σ = consUlc N σ := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact (sbUlc_cons_renUlc _ _ _).trans (sbUlc_idx _)
    rw [betaContrUlc_eq, sbUlc_sbUlc, e]
    refine ih (consUlc N σ) fun i C hi => ?_
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact hN
    | succ i => exact hσ i C (by simpa using hi)
  | app _ _ ihM ihN => exact ihM σ hσ _ (ihN σ hσ)

/-- **Theorem (strong normalization).** Every typable term of the simply typed λ-calculus, in the
style of Church or of Curry, is strongly normalizing.

In Lean: for the style of Church, the statement is that the pure term of a typable term is
strongly normalizing. -/
@[book "thm:stlc-strong-normalization"]
theorem strongNormalizationStlc :
    (∀ (Γ : ContextStlc) (M : DbUlc) (A : TyStlc), HasTypeStlc Γ M A → SNUlc M) ∧
    ∀ (Γ : ContextStlc) (M : TmChStlc) (A : TyStlc), HasTypeChStlc Γ M A →
      SNUlc (eraseStlc M) := by
  have curry : ∀ (Γ : ContextStlc) (M : DbUlc) (A : TyStlc), HasTypeStlc Γ M A → SNUlc M := by
    intro Γ M A h
    have hR := taitStlc h DbUlc.idx fun i A _ => redStlc_idx A i
    rw [sbUlc_idx] at hR
    exact (crStlc A).1 M hR
  exact ⟨curry, fun Γ M A h => curry Γ _ A (hasTypeStlc_erase h)⟩

/-- **Theorem (weak normalization).** Every term of the simply typed λ-calculus has a normal form.

In Lean: from strong normalization; the strategy that reaches the normal form is not stated. -/
@[book "thm:stlc-weak-normalization"]
theorem weakNormalizationStlc {Γ : ContextStlc} {M : DbUlc} {A : TyStlc}
    (h : HasTypeStlc Γ M A) : WNUlc M := by
  have hacc := acc_of_snUlc (strongNormalizationStlc.1 Γ M A h)
  clear h
  induction hacc with
  | intro M _ ih =>
    by_cases hn : NormalUlc M
    · exact ⟨M, .refl, hn⟩
    · simp only [NormalUlc, not_forall, not_not] at hn
      obtain ⟨N, hN⟩ := hn
      obtain ⟨P, hP, hPn⟩ := ih N hN
      exact ⟨P, .head hN hP, hPn⟩

/-! ### Church numerals in Lean -/

/-- The type `(α → α) → α → α` of the Church numerals at the type `α`. -/
def NumStlc (α : Type) : Type := (α → α) → α → α

/-- The Church numeral of a natural number. -/
def numStlc {α : Type} : ℕ → NumStlc α
  | 0 => fun _ x => x
  | n + 1 => fun f x => f (numStlc n f x)

/-- The numeral `2`. -/
def twoStlc {α : Type} : NumStlc α := fun f x => f (f x)

/-- The numeral `4`. -/
def fourStlc {α : Type} : NumStlc α := fun f x => f (f (f (f x)))

/-- The numeral `m` at the type `α → α` applied to the numeral `n` at the type `α`. -/
def powStlc {α : Type} (m : NumStlc (α → α)) (n : NumStlc α) : NumStlc α := m n

end Math3.F7
