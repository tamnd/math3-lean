/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Math3.Core

/-!
# F7 Chapter 1: The Untyped λ-Calculus

The statements of Chapter 1 of F7 Type Theory.

Variables are natural numbers. The named terms of the book are the type `TermUlc`, with the free
variables `fvUlc`, the variables `varsUlc` that occur in a term, the plain renaming
`renameUlc x y M` for `M{y/x}` and α-equivalence `AlphaUlc`.

The terms with indices are the type `DbUlc`: an index `idx i`, a named free variable `fv x`, an
abstraction `lam M` and an application `app M N`. The translation of a named term under a list of
names is `toDbUlc`, the shift and the substitution of the book are `shiftUlc` and `substUlc`, and
the contractum `shift⁻¹₀(M[0 := shift¹₀(N)])` of a β-step is `betaContrUlc M N`. The relations β
and η, parallel reduction and complete development are defined on the terms with indices, where
α-equivalent terms are equal. Reduction in zero or more steps is `Relation.ReflTransGen` and the
least equivalence relation is `Relation.EqvGen`.

The proofs use simultaneous renamings `renUlc ρ` and substitutions `sbUlc σ` of indices, and the
fact that `betaContrUlc M N` is `sbUlc (consUlc N DbUlc.idx) M`. The proof of the theorem of Church
and Rosser is Takahashi's proof with complete developments.

These statements are not stated here: `alg:ulc-parse`, `thm:ulc-de-bruijn` and
`thm:ulc-normalization`.
-/

namespace Math3.F7

open Relation

/-! ### Pure λ-terms -/

/-- **Definition (pure λ-term).** Fix an infinite set of variables. The pure λ-terms are built by
three rules: each variable `x` is a term; if `M` and `N` are terms, then the application `(M N)` is
one; if `x` is a variable and `M` is a term, then the abstraction `(λx.M)` is one.

In Lean: the variables are the natural numbers. -/
@[book "def:ulc-term"]
inductive TermUlc : Type
  | var (x : ℕ) : TermUlc
  | app (M N : TermUlc) : TermUlc
  | lam (x : ℕ) (M : TermUlc) : TermUlc
  deriving DecidableEq

/-- **Definition (free variables).** The set `FV(M)` of the free variables of `M` is defined by
`FV(x) = {x}`, `FV(M N) = FV(M) ∪ FV(N)` and `FV(λx.M) = FV(M) \ {x}`. -/
@[book "def:ulc-free-variables"]
def fvUlc : TermUlc → Finset ℕ
  | .var x => {x}
  | .app M N => fvUlc M ∪ fvUlc N
  | .lam x M => fvUlc M \ {x}

/-- **Definition (free variables).** A term `M` is closed when `FV(M) = ∅`. -/
@[book "def:ulc-free-variables"]
def ClosedUlc (M : TermUlc) : Prop :=
  fvUlc M = ∅

/-- The variables that occur in a term, free, bound or next to a `λ`. -/
def varsUlc : TermUlc → Finset ℕ
  | .var x => {x}
  | .app M N => varsUlc M ∪ varsUlc N
  | .lam x M => insert x (varsUlc M)

/-- The term `M{y/x}`: each free occurrence of `x` in `M` replaced by `y`, with no renaming. -/
def renameUlc (x y : ℕ) : TermUlc → TermUlc
  | .var z => if z = x then .var y else .var z
  | .app M N => .app (renameUlc x y M) (renameUlc x y N)
  | .lam z M => if z = x then .lam z M else .lam z (renameUlc x y M)

/-- **Definition (α-equivalence).** The relation `M =_α N` is given by three rules: `x =_α x`;
`M N =_α M' N'` when `M =_α M'` and `N =_α N'`; `λx.M =_α λy.N` when `M{z/x} =_α N{z/y}` for a
variable `z` that occurs in neither `M` nor `N`.

In Lean: the book defines the relation by recursion on the size of `M`; here it is the least
relation closed under the three rules. -/
@[book "def:ulc-alpha"]
inductive AlphaUlc : TermUlc → TermUlc → Prop
  | var (x : ℕ) : AlphaUlc (.var x) (.var x)
  | app {M N M' N' : TermUlc} : AlphaUlc M M' → AlphaUlc N N' → AlphaUlc (.app M N) (.app M' N')
  | lam {x y z : ℕ} {M N : TermUlc} : z ∉ varsUlc M → z ∉ varsUlc N →
      AlphaUlc (renameUlc x z M) (renameUlc y z N) → AlphaUlc (.lam x M) (.lam y N)

/-! ### De Bruijn indices -/

/-- **Definition (de Bruijn index).** The terms with indices: each natural number `i` is a term,
each variable `x` is a term, and if `M` and `N` are terms, then `λ.M` and `M N` are terms. -/
@[book "def:ulc-de-bruijn"]
inductive DbUlc : Type
  | idx (i : ℕ) : DbUlc
  | fv (x : ℕ) : DbUlc
  | lam (M : DbUlc) : DbUlc
  | app (M N : DbUlc) : DbUlc
  deriving DecidableEq

/-- **Definition (de Bruijn index).** The translation `⌜M⌝_Γ` of a named term under a list
`Γ = x_{n-1}, …, x_1, x_0` of names: `⌜x⌝_Γ = i` if `x = x_i` and `x ≠ x_k` for all `k < i`, and
`⌜x⌝_Γ = x` if `x` is not in `Γ`; `⌜M N⌝_Γ = ⌜M⌝_Γ ⌜N⌝_Γ`; `⌜λx.M⌝_Γ = λ.⌜M⌝_{Γ,x}`. The
translation of `M` is `⌜M⌝_∅`.

In Lean: the list is written with `x_0` first, so that `Γ, x` is `x :: Γ` and `x_i` is the entry
at position `i`. -/
@[book "def:ulc-de-bruijn"]
def toDbUlc (Γ : List ℕ) : TermUlc → DbUlc
  | .var x => if x ∈ Γ then .idx (Γ.idxOf x) else .fv x
  | .app M N => .app (toDbUlc Γ M) (toDbUlc Γ N)
  | .lam x M => .lam (toDbUlc (x :: Γ) M)

example : toDbUlc [] (.lam 0 (.lam 1 (.var 0))) = .lam (.lam (.idx 1)) := by decide

/-- **Definition (shift and substitution on indices).** For integers `d` and `c ≥ 0`, the shift
`shift^d_c(M)` adds `d` to each index of `M` that is at least the cutoff `c`, and leaves the
variables alone; `shift^d_c(λ.M) = λ.shift^d_{c+1}(M)`.

In Lean: an index is a natural number, so a negative `i + d` is sent to `0`. The book uses
`shift^{-1}` only where this does not happen. -/
@[book "def:ulc-shift"]
def shiftUlc (d : ℤ) : ℕ → DbUlc → DbUlc
  | c, .idx i => if c ≤ i then .idx ((i : ℤ) + d).toNat else .idx i
  | _, .fv x => .fv x
  | c, .lam M => .lam (shiftUlc d (c + 1) M)
  | c, .app M N => .app (shiftUlc d c M) (shiftUlc d c N)

/-- **Definition (shift and substitution on indices).** The substitution `M[j := N]`: `j` is
replaced by `N`, other indices and the variables stay, `(λ.M)[j := N] = λ.(M[j+1 := shift¹₀(N)])`
and `(M P)[j := N] = M[j := N] P[j := N]`. -/
@[book "def:ulc-shift"]
def substUlc : DbUlc → ℕ → DbUlc → DbUlc
  | .idx i, j, N => if i = j then N else .idx i
  | .fv x, _, _ => .fv x
  | .lam M, j, N => .lam (substUlc M (j + 1) (shiftUlc 1 0 N))
  | .app M P, j, N => .app (substUlc M j N) (substUlc P j N)

/-- **Definition (shift and substitution on indices).** The step of β on indices is
`(λ.M) N → shift^{-1}_0(M[0 := shift¹₀(N)])`; this is the contractum. -/
@[book "def:ulc-shift"]
def betaContrUlc (M N : DbUlc) : DbUlc :=
  shiftUlc (-1) 0 (substUlc M 0 (shiftUlc 1 0 N))

theorem shiftUlc_zero (c : ℕ) (M : DbUlc) : shiftUlc 0 c M = M := by
  induction M generalizing c with
  | idx i => by_cases h : c ≤ i <;> simp [shiftUlc, h]
  | fv _ => rfl
  | lam _ ih => simp only [shiftUlc, ih]
  | app _ _ ihM ihN => simp only [shiftUlc, ihM, ihN]

theorem shiftUlc_shiftUlc {d e : ℤ} (hd : 0 ≤ d) (he : 0 ≤ e) (c : ℕ) (M : DbUlc) :
    shiftUlc d c (shiftUlc e c M) = shiftUlc (d + e) c M := by
  induction M generalizing c with
  | idx i =>
    by_cases h : c ≤ i
    · have h2 : c ≤ ((i : ℤ) + e).toNat := by omega
      simp only [shiftUlc, h, h2, ↓reduceIte, DbUlc.idx.injEq]
      omega
    · simp only [shiftUlc, h, ↓reduceIte]
  | fv _ => rfl
  | lam _ ih => simp only [shiftUlc, ih]
  | app _ _ ihM ihN => simp only [shiftUlc, ihM, ihN]

theorem shiftUlc_neg_one_shiftUlc_one (c : ℕ) (M : DbUlc) :
    shiftUlc (-1) c (shiftUlc 1 c M) = M := by
  induction M generalizing c with
  | idx i =>
    by_cases h : c ≤ i
    · have h2 : c ≤ ((i : ℤ) + 1).toNat := by omega
      simp only [shiftUlc, h, h2, ↓reduceIte, DbUlc.idx.injEq]
      omega
    · simp only [shiftUlc, h, ↓reduceIte]
  | fv _ => rfl
  | lam _ ih => simp only [shiftUlc, ih]
  | app _ _ ihM ihN => simp only [shiftUlc, ihM, ihN]

/-- **Proposition (shifts compose).** For each term `M` with indices and each `c ≥ 0`:
`shift⁰_c(M) = M`; `shift^d_c(shift^e_c(M)) = shift^{d+e}_c(M)` for `d, e ≥ 0`; and
`shift^{-1}_c(shift¹_c(M)) = M`. -/
@[book "prop:ulc-shift"]
theorem shiftComposeUlc :
    (∀ (c : ℕ) (M : DbUlc), shiftUlc 0 c M = M) ∧
    (∀ (d e : ℤ), 0 ≤ d → 0 ≤ e → ∀ (c : ℕ) (M : DbUlc),
      shiftUlc d c (shiftUlc e c M) = shiftUlc (d + e) c M) ∧
    ∀ (c : ℕ) (M : DbUlc), shiftUlc (-1) c (shiftUlc 1 c M) = M :=
  ⟨shiftUlc_zero, fun _ _ hd he => shiftUlc_shiftUlc hd he, shiftUlc_neg_one_shiftUlc_one⟩

/-! ### Renamings and substitutions of indices -/

/-- A renaming of indices moved under one binder. -/
def upRenUlc (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ρ i + 1

/-- The simultaneous renaming of the free indices of a term by `ρ`. -/
def renUlc (ρ : ℕ → ℕ) : DbUlc → DbUlc
  | .idx i => .idx (ρ i)
  | .fv x => .fv x
  | .lam M => .lam (renUlc (upRenUlc ρ) M)
  | .app M N => .app (renUlc ρ M) (renUlc ρ N)

/-- A substitution of indices moved under one binder. -/
def upUlc (σ : ℕ → DbUlc) : ℕ → DbUlc
  | 0 => .idx 0
  | i + 1 => renUlc Nat.succ (σ i)

/-- The simultaneous substitution of `σ i` for each free index `i` of a term. -/
def sbUlc (σ : ℕ → DbUlc) : DbUlc → DbUlc
  | .idx i => σ i
  | .fv x => .fv x
  | .lam M => .lam (sbUlc (upUlc σ) M)
  | .app M N => .app (sbUlc σ M) (sbUlc σ N)

/-- The substitution that sends `0` to `N` and `i + 1` to `σ i`. -/
def consUlc (N : DbUlc) (σ : ℕ → DbUlc) : ℕ → DbUlc
  | 0 => N
  | i + 1 => σ i

theorem renUlc_renUlc (ρ τ : ℕ → ℕ) (M : DbUlc) :
    renUlc ρ (renUlc τ M) = renUlc (ρ ∘ τ) M := by
  induction M generalizing ρ τ with
  | idx _ => rfl
  | fv _ => rfl
  | lam _ ih =>
    have e : upRenUlc ρ ∘ upRenUlc τ = upRenUlc (ρ ∘ τ) := by
      funext i; cases i <;> rfl
    simp only [renUlc, ih, e]
  | app _ _ ihM ihN => simp only [renUlc, ihM, ihN]

theorem renUlc_id (M : DbUlc) : renUlc id M = M := by
  have e : upRenUlc id = id := by
    funext i; cases i <;> rfl
  induction M with
  | idx _ => rfl
  | fv _ => rfl
  | lam _ ih => simp only [renUlc, e, ih]
  | app _ _ ihM ihN => simp only [renUlc, ihM, ihN]

theorem sbUlc_renUlc (σ : ℕ → DbUlc) (ρ : ℕ → ℕ) (M : DbUlc) :
    sbUlc σ (renUlc ρ M) = sbUlc (σ ∘ ρ) M := by
  induction M generalizing σ ρ with
  | idx _ => rfl
  | fv _ => rfl
  | lam _ ih =>
    have e : upUlc σ ∘ upRenUlc ρ = upUlc (σ ∘ ρ) := by
      funext i; cases i <;> rfl
    simp only [renUlc, sbUlc, ih, e]
  | app _ _ ihM ihN => simp only [renUlc, sbUlc, ihM, ihN]

theorem renUlc_sbUlc (ρ : ℕ → ℕ) (σ : ℕ → DbUlc) (M : DbUlc) :
    renUlc ρ (sbUlc σ M) = sbUlc (renUlc ρ ∘ σ) M := by
  induction M generalizing ρ σ with
  | idx _ => rfl
  | fv _ => rfl
  | lam _ ih =>
    have e : renUlc (upRenUlc ρ) ∘ upUlc σ = upUlc (renUlc ρ ∘ σ) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change renUlc (upRenUlc ρ) (renUlc Nat.succ (σ i)) = renUlc Nat.succ (renUlc ρ (σ i))
        exact (renUlc_renUlc _ _ _).trans (renUlc_renUlc Nat.succ ρ (σ i)).symm
    simp only [renUlc, sbUlc, ih, e]
  | app _ _ ihM ihN => simp only [renUlc, sbUlc, ihM, ihN]

theorem sbUlc_sbUlc (τ σ : ℕ → DbUlc) (M : DbUlc) :
    sbUlc τ (sbUlc σ M) = sbUlc (sbUlc τ ∘ σ) M := by
  induction M generalizing τ σ with
  | idx _ => rfl
  | fv _ => rfl
  | lam _ ih =>
    have e : sbUlc (upUlc τ) ∘ upUlc σ = upUlc (sbUlc τ ∘ σ) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact (sbUlc_renUlc _ _ _).trans (renUlc_sbUlc _ _ _).symm
    simp only [sbUlc, ih, e]
  | app _ _ ihM ihN => simp only [sbUlc, ihM, ihN]

theorem sbUlc_idx (M : DbUlc) : sbUlc DbUlc.idx M = M := by
  have e : upUlc DbUlc.idx = DbUlc.idx := by
    funext i; cases i <;> rfl
  induction M with
  | idx _ => rfl
  | fv _ => rfl
  | lam _ ih => simp only [sbUlc, e, ih]
  | app _ _ ihM ihN => simp only [sbUlc, ihM, ihN]

theorem sbUlc_cons_renUlc (N : DbUlc) (σ : ℕ → DbUlc) (M : DbUlc) :
    sbUlc (consUlc N σ) (renUlc Nat.succ M) = sbUlc σ M :=
  sbUlc_renUlc _ _ _

/-- The substitution lemma for indices: a simultaneous substitution `τ` commutes with the
contraction of a redex. -/
theorem sbUlc_beta (τ : ℕ → DbUlc) (M N : DbUlc) :
    sbUlc τ (sbUlc (consUlc N DbUlc.idx) M) =
      sbUlc (consUlc (sbUlc τ N) DbUlc.idx) (sbUlc (upUlc τ) M) := by
  rw [sbUlc_sbUlc, sbUlc_sbUlc]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (sbUlc_idx _).symm.trans (sbUlc_cons_renUlc _ _ _).symm

/-- The renaming that adds `1` to the indices at least `c`. -/
def liftRenUlc (c i : ℕ) : ℕ :=
  if c ≤ i then i + 1 else i

theorem upRenUlc_liftRenUlc (c : ℕ) : upRenUlc (liftRenUlc c) = liftRenUlc (c + 1) := by
  funext i
  cases i with
  | zero => simp [upRenUlc, liftRenUlc]
  | succ i => by_cases h : c ≤ i <;> simp [upRenUlc, liftRenUlc, h]

theorem shiftUlc_one (c : ℕ) (M : DbUlc) : shiftUlc 1 c M = renUlc (liftRenUlc c) M := by
  induction M generalizing c with
  | idx i =>
    by_cases h : c ≤ i
    · simp only [shiftUlc, renUlc, liftRenUlc, h, ↓reduceIte, DbUlc.idx.injEq]
      omega
    · simp only [shiftUlc, renUlc, liftRenUlc, h, ↓reduceIte]
  | fv _ => rfl
  | lam _ ih => simp only [shiftUlc, renUlc, ih, upRenUlc_liftRenUlc]
  | app _ _ ihM ihN => simp only [shiftUlc, renUlc, ihM, ihN]

/-- The substitution that removes the index `k`: it puts `s` for `k` and lowers the indices
above `k`. -/
def instSbUlc (k : ℕ) (s : DbUlc) (i : ℕ) : DbUlc :=
  if i < k then .idx i else if i = k then s else .idx (i - 1)

theorem upUlc_instSbUlc (k : ℕ) (s : DbUlc) :
    upUlc (instSbUlc k s) = instSbUlc (k + 1) (renUlc Nat.succ s) := by
  funext i
  cases i with
  | zero => simp [upUlc, instSbUlc]
  | succ i =>
    rcases lt_trichotomy i k with h | rfl | h
    · simp [upUlc, instSbUlc, renUlc, h]
    · simp [upUlc, instSbUlc]
    · have h1 : ¬ i < k := by omega
      have h2 : i ≠ k := by omega
      simp [upUlc, instSbUlc, renUlc, h1, h2]
      omega

theorem shiftUlc_substUlc (M : DbUlc) (k : ℕ) (s : DbUlc) :
    shiftUlc (-1) k (substUlc M k (renUlc (liftRenUlc k) s)) = sbUlc (instSbUlc k s) M := by
  induction M generalizing k s with
  | idx i =>
    rcases lt_trichotomy i k with h | rfl | h
    · have h1 : i ≠ k := by omega
      have h2 : ¬ k ≤ i := by omega
      simp [substUlc, shiftUlc, sbUlc, instSbUlc, h, h1, h2]
    · simp only [substUlc, sbUlc, instSbUlc, lt_irrefl, ↓reduceIte]
      rw [← shiftUlc_one, shiftUlc_neg_one_shiftUlc_one]
    · have h1 : i ≠ k := by omega
      have h2 : k ≤ i := by omega
      have h3 : ¬ i < k := by omega
      simp only [substUlc, shiftUlc, sbUlc, instSbUlc, h1, h2, h3, ↓reduceIte,
        DbUlc.idx.injEq]
      omega
  | fv _ => rfl
  | lam M ih =>
    have e : shiftUlc 1 0 (renUlc (liftRenUlc k) s) =
        renUlc (liftRenUlc (k + 1)) (renUlc Nat.succ s) := by
      rw [shiftUlc_one, renUlc_renUlc, renUlc_renUlc]
      congr 1
      funext i
      by_cases h : k ≤ i <;> simp [liftRenUlc, h]
    simp only [substUlc, shiftUlc, sbUlc, e, ih, upUlc_instSbUlc]
  | app _ _ ihM ihN => simp only [substUlc, shiftUlc, sbUlc, ihM, ihN]

/-- The contractum of the book is the substitution of `N` for the index `0`. -/
theorem betaContrUlc_eq (M N : DbUlc) : betaContrUlc M N = sbUlc (consUlc N DbUlc.idx) M := by
  have e : instSbUlc 0 N = consUlc N DbUlc.idx := by
    funext i; cases i <;> simp [instSbUlc, consUlc]
  rw [betaContrUlc, shiftUlc_one, shiftUlc_substUlc, e]

/-- The size of a term with indices: the number of its nodes. -/
def sizeUlc : DbUlc → ℕ
  | .idx _ => 1
  | .fv _ => 1
  | .lam M => sizeUlc M + 1
  | .app M N => sizeUlc M + sizeUlc N + 1

/-! ### β and η -/

/-- **Definition (β-reduction and η-reduction).** The relation `→_β` is the least relation with
`(λx.M) N →_β M[x := N]` that is closed under the rules: if `M →_β M'`, then `M N →_β M' N`,
`N M →_β N M'` and `λx.M →_β λx.M'`.

In Lean: on the terms with indices, with the contractum `betaContrUlc M N` of the book. Zero or
more steps are `ReflTransGen BetaUlc`, and `=_β` is `EqvGen BetaUlc`. -/
@[book "def:ulc-beta-eta"]
inductive BetaUlc : DbUlc → DbUlc → Prop
  | beta (M N : DbUlc) : BetaUlc (.app (.lam M) N) (betaContrUlc M N)
  | appL {M M' : DbUlc} (N : DbUlc) : BetaUlc M M' → BetaUlc (.app M N) (.app M' N)
  | appR (M : DbUlc) {N N' : DbUlc} : BetaUlc N N' → BetaUlc (.app M N) (.app M N')
  | lam {M M' : DbUlc} : BetaUlc M M' → BetaUlc (.lam M) (.lam M')

/-- **Definition (β-reduction and η-reduction).** η-reduction is defined in the same way from the
steps `λx.M x →_η M` for `x ∉ FV(M)`.

In Lean: with indices the step is `λ.(shift¹₀(M) 0) →_η M`. -/
@[book "def:ulc-beta-eta"]
inductive EtaUlc : DbUlc → DbUlc → Prop
  | eta (M : DbUlc) : EtaUlc (.lam (.app (shiftUlc 1 0 M) (.idx 0))) M
  | appL {M M' : DbUlc} (N : DbUlc) : EtaUlc M M' → EtaUlc (.app M N) (.app M' N)
  | appR (M : DbUlc) {N N' : DbUlc} : EtaUlc N N' → EtaUlc (.app M N) (.app M N')
  | lam {M M' : DbUlc} : EtaUlc M M' → EtaUlc (.lam M) (.lam M')

/-- **Definition (β-reduction and η-reduction).** A step `→_{βη}` is a step of either kind;
βη-conversion is `EqvGen BetaEtaUlc`. -/
@[book "def:ulc-beta-eta"]
def BetaEtaUlc (M N : DbUlc) : Prop :=
  BetaUlc M N ∨ EtaUlc M N

/-- **Definition (β-reduction and η-reduction).** A term with no β-redex is in normal form; a
term `N` in normal form with `M ↠_β N` is a normal form of `M`.

In Lean: a term is in normal form when it has no β-step. -/
@[book "def:ulc-beta-eta"]
def NormalUlc (M : DbUlc) : Prop :=
  ∀ N, ¬ BetaUlc M N

/-- **Definition (normalizing terms).** A term is weakly normalizing if it has a normal form. -/
@[book "def:ulc-normalizing"]
def WNUlc (M : DbUlc) : Prop :=
  ∃ N, ReflTransGen BetaUlc M N ∧ NormalUlc N

/-- **Definition (normalizing terms).** A term `M` is strongly normalizing if there is no infinite
sequence `M = M_0 →_β M_1 →_β M_2 →_β ⋯`.

In Lean: the length `ν(M)` of the longest reduction is not defined. -/
@[book "def:ulc-normalizing"]
def SNUlc (M : DbUlc) : Prop :=
  ¬ ∃ f : ℕ → DbUlc, f 0 = M ∧ ∀ n, BetaUlc (f n) (f (n + 1))

theorem snUlc_of_acc {M : DbUlc} (h : Acc (flip BetaUlc) M) : SNUlc M := by
  induction h with
  | intro M _ ih =>
    rintro ⟨f, h0, hf⟩
    subst h0
    exact ih (f 1) (hf 0) ⟨fun n => f (n + 1), rfl, fun n => hf (n + 1)⟩

theorem acc_of_snUlc {M : DbUlc} (h : SNUlc M) : Acc (flip BetaUlc) M := by
  by_contra hM
  have step : ∀ a : {a : DbUlc // ¬ Acc (flip BetaUlc) a},
      ∃ b : {a : DbUlc // ¬ Acc (flip BetaUlc) a}, BetaUlc a.1 b.1 := by
    rintro ⟨a, ha⟩
    by_contra hb
    exact ha (Acc.intro a fun b hab => by_contra fun hb' => hb ⟨⟨b, hb'⟩, hab⟩)
  choose next hnext using step
  refine h ⟨fun n => (next^[n] ⟨M, hM⟩).1, rfl, fun n => ?_⟩
  change BetaUlc (next^[n] ⟨M, hM⟩).1 (next^[n + 1] ⟨M, hM⟩).1
  rw [Function.iterate_succ_apply']
  exact hnext _

theorem snUlc_iff_acc (M : DbUlc) : SNUlc M ↔ Acc (flip BetaUlc) M :=
  ⟨acc_of_snUlc, snUlc_of_acc⟩

/-- Whether a term has a β-redex. -/
def hasRedexUlc : DbUlc → Bool
  | .idx _ => false
  | .fv _ => false
  | .lam M => hasRedexUlc M
  | .app M N => (match M with | .lam _ => true | _ => false) || hasRedexUlc M || hasRedexUlc N

theorem hasRedexUlc_of_betaUlc {M N : DbUlc} (h : BetaUlc M N) : hasRedexUlc M = true := by
  induction h with
  | beta _ _ => rfl
  | appL _ _ ih => simp [hasRedexUlc, ih]
  | appR _ _ ih => simp [hasRedexUlc, ih]
  | lam _ ih => exact ih

theorem not_betaUlc_of_hasRedex {M N : DbUlc} (h : BetaUlc M N) (hM : hasRedexUlc M = false) :
    False :=
  Bool.false_ne_true (hM.symm.trans (hasRedexUlc_of_betaUlc h))

theorem betaUlc_of_eq {M N P : DbUlc} (e : P = sbUlc (consUlc N DbUlc.idx) M) :
    BetaUlc (.app (.lam M) N) P := by
  rw [e, ← betaContrUlc_eq]
  exact .beta M N

theorem betaUlc_app_inv {M N P : DbUlc} (h : BetaUlc (.app M N) P) :
    (∃ Q, M = .lam Q ∧ P = betaContrUlc Q N) ∨ (∃ M', BetaUlc M M' ∧ P = .app M' N) ∨
      ∃ N', BetaUlc N N' ∧ P = .app M N' := by
  cases h with
  | beta Q _ => exact Or.inl ⟨Q, rfl, rfl⟩
  | appL _ h => exact Or.inr (Or.inl ⟨_, h, rfl⟩)
  | appR _ h => exact Or.inr (Or.inr ⟨_, h, rfl⟩)

theorem betaUlc_lam_inv {M P : DbUlc} (h : BetaUlc (.lam M) P) :
    ∃ M', P = .lam M' ∧ BetaUlc M M' := by
  cases h with
  | lam h => exact ⟨_, rfl, h⟩

/-- The term `ω = λx.x x`. -/
def omegaUlc : DbUlc := .lam (.app (.idx 0) (.idx 0))

/-- The term `Ω = (λx.x x)(λx.x x)`. -/
def bigOmegaUlc : DbUlc := .app omegaUlc omegaUlc

/-- The term `λx.x x x`. -/
def omega3Ulc : DbUlc := .lam (.app (.app (.idx 0) (.idx 0)) (.idx 0))

/-- The reduction of `(λx.x x x)(λx.x x x)`: the term with `n + 2` copies of `λx.x x x`. -/
def omega3SeqUlc : ℕ → DbUlc
  | 0 => .app omega3Ulc omega3Ulc
  | n + 1 => .app (omega3SeqUlc n) omega3Ulc

theorem betaUlc_bigOmega {N : DbUlc} : BetaUlc bigOmegaUlc N ↔ N = bigOmegaUlc := by
  constructor
  · intro h
    rcases betaUlc_app_inv h with ⟨Q, hQ, rfl⟩ | ⟨M', hM', rfl⟩ | ⟨N', hN', rfl⟩
    · have hQ' := DbUlc.lam.inj hQ
      subst hQ'
      exact (betaContrUlc_eq _ _).trans rfl
    · exact (not_betaUlc_of_hasRedex hM' rfl).elim
    · exact (not_betaUlc_of_hasRedex hN' rfl).elim
  · rintro rfl
    exact betaUlc_of_eq rfl

theorem omega3SeqUlc_ne_lam (n : ℕ) (Q : DbUlc) : omega3SeqUlc n ≠ .lam Q := by
  cases n <;> simp [omega3SeqUlc]

theorem betaUlc_omega3Seq (n : ℕ) {N : DbUlc} :
    BetaUlc (omega3SeqUlc n) N ↔ N = omega3SeqUlc (n + 1) := by
  induction n generalizing N with
  | zero =>
    constructor
    · intro h
      rcases betaUlc_app_inv h with ⟨Q, hQ, rfl⟩ | ⟨M', hM', rfl⟩ | ⟨N', hN', rfl⟩
      · have hQ' := DbUlc.lam.inj hQ
        subst hQ'
        exact (betaContrUlc_eq _ _).trans rfl
      · exact (not_betaUlc_of_hasRedex hM' rfl).elim
      · exact (not_betaUlc_of_hasRedex hN' rfl).elim
    · rintro rfl
      exact betaUlc_of_eq rfl
  | succ n ih =>
    constructor
    · intro h
      rcases betaUlc_app_inv h with ⟨Q, hQ, rfl⟩ | ⟨M', hM', rfl⟩ | ⟨N', hN', rfl⟩
      · exact absurd hQ (omega3SeqUlc_ne_lam n Q)
      · exact congrArg (DbUlc.app · omega3Ulc) (ih.1 hM')
      · exact (not_betaUlc_of_hasRedex hN' rfl).elim
    · rintro rfl
      exact .appL _ (ih.2 rfl)

/-- **Proposition (terms with no normal form).**
1. `Ω = (λx.x x)(λx.x x)` has exactly one β-step, `Ω →_β Ω`, so it is not weakly normalizing.
2. `(λx.y) Ω` is weakly normalizing and not strongly normalizing.
3. `(λx.x x x)(λx.x x x)` has exactly one reduction. It does not stop, and the sizes of its terms
are `13, 20, 27, …`, so no term repeats.

In Lean: the terms of the reduction in part 3 are `omega3SeqUlc n`, each with exactly one step, to
the next term. -/
@[book "prop:ulc-omega"]
theorem omegaPropsUlc (y : ℕ) :
    ((∀ N, BetaUlc bigOmegaUlc N ↔ N = bigOmegaUlc) ∧ ¬ WNUlc bigOmegaUlc) ∧
    (WNUlc (.app (.lam (.fv y)) bigOmegaUlc) ∧ ¬ SNUlc (.app (.lam (.fv y)) bigOmegaUlc)) ∧
    ((∀ n N, BetaUlc (omega3SeqUlc n) N ↔ N = omega3SeqUlc (n + 1)) ∧
      ¬ WNUlc (omega3SeqUlc 0) ∧ ∀ n, sizeUlc (omega3SeqUlc n) = 13 + 7 * n) := by
  refine ⟨⟨fun N => betaUlc_bigOmega, ?_⟩, ⟨?_, ?_⟩, ⟨fun n N => betaUlc_omega3Seq n, ?_, ?_⟩⟩
  · rintro ⟨N, h, hN⟩
    have key : ∀ P, ReflTransGen BetaUlc bigOmegaUlc P → P = bigOmegaUlc := by
      intro P hP
      induction hP with
      | refl => rfl
      | tail _ h ih =>
        subst ih
        exact betaUlc_bigOmega.1 h
    rw [key N h] at hN
    exact hN _ (betaUlc_bigOmega.2 rfl)
  · exact ⟨.fv y, .single (betaUlc_of_eq rfl), fun N h => nomatch h⟩
  · intro h
    exact h ⟨fun _ => .app (.lam (.fv y)) bigOmegaUlc, rfl,
      fun _ => .appR _ (betaUlc_bigOmega.2 rfl)⟩
  · rintro ⟨N, h, hN⟩
    have key : ∀ P, ReflTransGen BetaUlc (omega3SeqUlc 0) P → ∃ n, P = omega3SeqUlc n := by
      intro P hP
      induction hP with
      | refl => exact ⟨0, rfl⟩
      | tail _ h ih =>
        obtain ⟨n, rfl⟩ := ih
        exact ⟨n + 1, (betaUlc_omega3Seq n).1 h⟩
    obtain ⟨n, rfl⟩ := key N h
    exact hN _ ((betaUlc_omega3Seq n).2 rfl)
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change sizeUlc (omega3SeqUlc n) + 6 + 1 = 13 + 7 * (n + 1)
      rw [ih]
      omega

/-! ### Confluence -/

/-- **Definition (diamond property and confluence).** The relation `→` has the diamond property if
for all `M`, `N₁` and `N₂` with `M → N₁` and `M → N₂` there is a `P` with `N₁ → P` and `N₂ → P`. -/
@[book "def:ulc-confluent"]
def DiamondUlc {α : Type*} (r : α → α → Prop) : Prop :=
  ∀ ⦃M N₁ N₂ : α⦄, r M N₁ → r M N₂ → ∃ P, r N₁ P ∧ r N₂ P

/-- **Definition (diamond property and confluence).** The relation `→` is confluent if `↠` has the
diamond property. -/
@[book "def:ulc-confluent"]
def ConfluentUlc {α : Type*} (r : α → α → Prop) : Prop :=
  DiamondUlc (ReflTransGen r)

/-- **Proposition (at most one β-step does not have the diamond property).** The term
`M = (λx.x x)((λy.y) z)` has the steps `M →_β (λy.y) z ((λy.y) z)` and `M →_β (λx.x x) z`, and no
term is reached from both of these terms in at most one step. -/
@[book "prop:ulc-diamond-fails"]
theorem diamondFailsUlc (z : ℕ) :
    BetaUlc (.app omegaUlc (.app (.lam (.idx 0)) (.fv z)))
        (.app (.app (.lam (.idx 0)) (.fv z)) (.app (.lam (.idx 0)) (.fv z))) ∧
      BetaUlc (.app omegaUlc (.app (.lam (.idx 0)) (.fv z))) (.app omegaUlc (.fv z)) ∧
      ¬ ∃ P, ReflGen BetaUlc
          (.app (.app (.lam (.idx 0)) (.fv z)) (.app (.lam (.idx 0)) (.fv z))) P ∧
        ReflGen BetaUlc (.app omegaUlc (.fv z)) P := by
  have hI : ∀ Q, BetaUlc (.app (.lam (.idx 0)) (.fv z)) Q → Q = .fv z := by
    intro Q h
    rcases betaUlc_app_inv h with ⟨Q', hQ', rfl⟩ | ⟨M', hM', rfl⟩ | ⟨N', hN', rfl⟩
    · have hQ'' := DbUlc.lam.inj hQ'
      subst hQ''
      exact (betaContrUlc_eq _ _).trans rfl
    · exact (not_betaUlc_of_hasRedex hM' rfl).elim
    · exact (not_betaUlc_of_hasRedex hN' rfl).elim
  refine ⟨betaUlc_of_eq rfl, .appR _ (betaUlc_of_eq rfl), ?_⟩
  rintro ⟨P, h1, h2⟩
  have r1 : P = .app (.app (.lam (.idx 0)) (.fv z)) (.app (.lam (.idx 0)) (.fv z)) ∨
      P = .app (.fv z) (.app (.lam (.idx 0)) (.fv z)) ∨
      P = .app (.app (.lam (.idx 0)) (.fv z)) (.fv z) := by
    cases h1 with
    | refl => exact Or.inl rfl
    | single h =>
      rcases betaUlc_app_inv h with ⟨Q, hQ, rfl⟩ | ⟨M', hM', rfl⟩ | ⟨N', hN', rfl⟩
      · cases hQ
      · exact Or.inr (Or.inl (by rw [hI M' hM']))
      · exact Or.inr (Or.inr (by rw [hI N' hN']))
  have r2 : P = .app omegaUlc (.fv z) ∨ P = .app (.fv z) (.fv z) := by
    cases h2 with
    | refl => exact Or.inl rfl
    | single h =>
      rcases betaUlc_app_inv h with ⟨Q, hQ, rfl⟩ | ⟨M', hM', rfl⟩ | ⟨N', hN', rfl⟩
      · have hQ' := DbUlc.lam.inj hQ
        subst hQ'
        exact Or.inr ((betaContrUlc_eq _ _).trans rfl)
      · exact (not_betaUlc_of_hasRedex hM' rfl).elim
      · exact (not_betaUlc_of_hasRedex hN' rfl).elim
  rcases r1 with rfl | rfl | rfl <;> rcases r2 with h | h <;> simp [omegaUlc] at h

theorem stripUlc {α : Type*} {r : α → α → Prop} (hr : DiamondUlc r) {M N₁ N₂ : α}
    (h1 : r M N₁) (h2 : ReflTransGen r M N₂) : ∃ P, ReflTransGen r N₁ P ∧ r N₂ P := by
  induction h2 with
  | refl => exact ⟨N₁, .refl, h1⟩
  | tail _ h ih =>
    obtain ⟨P, hP1, hP2⟩ := ih
    obtain ⟨Q, hQ1, hQ2⟩ := hr hP2 h
    exact ⟨Q, hP1.tail hQ1, hQ2⟩

/-- **Lemma (tiling).** If `→` has the diamond property, then `↠` has the diamond property, so
`→` is confluent. -/
@[book "lem:ulc-tiling"]
theorem tilingUlc {α : Type*} {r : α → α → Prop} (hr : DiamondUlc r) : ConfluentUlc r := by
  intro M N₁ N₂ h1 h2
  induction h1 with
  | refl => exact ⟨N₂, h2, .refl⟩
  | tail _ h ih =>
    obtain ⟨P, hP1, hP2⟩ := ih
    obtain ⟨Q, hQ1, hQ2⟩ := stripUlc hr h hP1
    exact ⟨Q, hQ1, hP2.tail hQ2⟩

/-- **Definition (parallel reduction).** The relation `M ⇒ N` is the least relation with four
rules: `x ⇒ x`; if `M ⇒ M'`, then `λx.M ⇒ λx.M'`; if `M ⇒ M'` and `N ⇒ N'`, then `M N ⇒ M' N'`;
if `M ⇒ M'` and `N ⇒ N'`, then `(λx.M) N ⇒ M'[x := N']`.

In Lean: on the terms with indices, where both indices and named variables are variables. -/
@[book "def:ulc-parallel"]
inductive ParUlc : DbUlc → DbUlc → Prop
  | idx (i : ℕ) : ParUlc (.idx i) (.idx i)
  | fv (x : ℕ) : ParUlc (.fv x) (.fv x)
  | lam {M M' : DbUlc} : ParUlc M M' → ParUlc (.lam M) (.lam M')
  | app {M M' N N' : DbUlc} : ParUlc M M' → ParUlc N N' → ParUlc (.app M N) (.app M' N')
  | beta {M M' N N' : DbUlc} : ParUlc M M' → ParUlc N N' →
      ParUlc (.app (.lam M) N) (betaContrUlc M' N')

theorem parUlc_refl (M : DbUlc) : ParUlc M M := by
  induction M with
  | idx i => exact .idx i
  | fv x => exact .fv x
  | lam _ ih => exact .lam ih
  | app _ _ ihM ihN => exact .app ihM ihN

theorem parUlc_of_betaUlc {M N : DbUlc} (h : BetaUlc M N) : ParUlc M N := by
  induction h with
  | beta M N => exact .beta (parUlc_refl M) (parUlc_refl N)
  | appL N _ ih => exact .app ih (parUlc_refl N)
  | appR M _ ih => exact .app (parUlc_refl M) ih
  | lam _ ih => exact .lam ih

theorem rtgUlc_lam {M M' : DbUlc} (h : ReflTransGen BetaUlc M M') :
    ReflTransGen BetaUlc (.lam M) (.lam M') :=
  h.lift DbUlc.lam fun _ _ => BetaUlc.lam

theorem rtgUlc_appL {M M' : DbUlc} (N : DbUlc) (h : ReflTransGen BetaUlc M M') :
    ReflTransGen BetaUlc (.app M N) (.app M' N) :=
  h.lift (fun M => DbUlc.app M N) fun _ _ => BetaUlc.appL N

theorem rtgUlc_appR (M : DbUlc) {N N' : DbUlc} (h : ReflTransGen BetaUlc N N') :
    ReflTransGen BetaUlc (.app M N) (.app M N') :=
  h.lift (DbUlc.app M) fun _ _ => BetaUlc.appR M

theorem rtgUlc_of_parUlc {M N : DbUlc} (h : ParUlc M N) : ReflTransGen BetaUlc M N := by
  induction h with
  | idx _ => exact .refl
  | fv _ => exact .refl
  | lam _ ih => exact rtgUlc_lam ih
  | app _ _ ihM ihN => exact (rtgUlc_appL _ ihM).trans (rtgUlc_appR _ ihN)
  | beta _ _ ihM ihN =>
    exact ((rtgUlc_appL _ (rtgUlc_lam ihM)).trans (rtgUlc_appR _ ihN)).tail (.beta _ _)

theorem parUlc_beta_of_eq {M M' N N' P : DbUlc} (hM : ParUlc M M') (hN : ParUlc N N')
    (e : P = sbUlc (consUlc N' DbUlc.idx) M') : ParUlc (.app (.lam M) N) P := by
  rw [e, ← betaContrUlc_eq]
  exact .beta hM hN

theorem parUlc_renUlc {M M' : DbUlc} (ρ : ℕ → ℕ) (h : ParUlc M M') :
    ParUlc (renUlc ρ M) (renUlc ρ M') := by
  induction h generalizing ρ with
  | idx _ => exact .idx _
  | fv _ => exact .fv _
  | lam _ ih => exact .lam (ih _)
  | app _ _ ihM ihN => exact .app (ihM ρ) (ihN ρ)
  | @beta M M' N N' _ _ ihM ihN =>
    refine parUlc_beta_of_eq (ihM (upRenUlc ρ)) (ihN ρ) ?_
    rw [betaContrUlc_eq, renUlc_sbUlc, sbUlc_renUlc]
    congr 1
    funext i
    cases i <;> rfl

theorem parUlc_sbUlc {M M' : DbUlc} {σ τ : ℕ → DbUlc} (h : ParUlc M M')
    (hστ : ∀ i, ParUlc (σ i) (τ i)) : ParUlc (sbUlc σ M) (sbUlc τ M') := by
  induction h generalizing σ τ with
  | idx i => exact hστ i
  | fv _ => exact .fv _
  | lam _ ih =>
    refine .lam (ih fun i => ?_)
    cases i with
    | zero => exact .idx 0
    | succ i => exact parUlc_renUlc _ (hστ i)
  | app _ _ ihM ihN => exact .app (ihM hστ) (ihN hστ)
  | @beta M M' N N' _ _ ihM ihN =>
    refine parUlc_beta_of_eq (ihM (σ := upUlc σ) (τ := upUlc τ) fun i => ?_) (ihN hστ) ?_
    · cases i with
      | zero => exact .idx 0
      | succ i => exact parUlc_renUlc _ (hστ i)
    · rw [betaContrUlc_eq]
      exact sbUlc_beta τ M' N'

/-- **Lemma (parallel reduction).**
1. `M ⇒ M` for every term `M`.
2. If `M →_β N`, then `M ⇒ N`. If `M ⇒ N`, then `M ↠_β N`.
3. If `M ⇒ M'` and `N ⇒ N'`, then `M[x := N] ⇒ M'[x := N']`.

In Lean: part 3 is for the substitution of a β-step, the contractum
`shift^{-1}_0(M[0 := shift¹₀(N)])` with indices.

Partial: Part 3 for the substitution of any variable `x` is left out: it is stated for the
contractum of a β-step, at the index `0`. -/
@[book "lem:ulc-parallel"]
theorem parallelUlc :
    (∀ M, ParUlc M M) ∧
    ((∀ M N, BetaUlc M N → ParUlc M N) ∧ ∀ M N, ParUlc M N → ReflTransGen BetaUlc M N) ∧
    ∀ M M' N N', ParUlc M M' → ParUlc N N' →
      ParUlc (betaContrUlc M N) (betaContrUlc M' N') := by
  refine ⟨parUlc_refl, ⟨fun _ _ => parUlc_of_betaUlc, fun _ _ => rtgUlc_of_parUlc⟩, ?_⟩
  intro M M' N N' hM hN
  rw [betaContrUlc_eq, betaContrUlc_eq]
  refine parUlc_sbUlc hM fun i => ?_
  cases i with
  | zero => exact hN
  | succ i => exact .idx i

/-- **Definition (complete development).** The complete development `M*` of a term: `x* = x`,
`(λx.M)* = λx.M*`, `((λx.M) N)* = M*[x := N*]`, and `(M N)* = M* N*` if `M` is not a
λ-abstraction. -/
@[book "def:ulc-development"]
def cdUlc : DbUlc → DbUlc
  | .idx i => .idx i
  | .fv x => .fv x
  | .lam M => .lam (cdUlc M)
  | .app (.lam M) N => betaContrUlc (cdUlc M) (cdUlc N)
  | .app M N => .app (cdUlc M) (cdUlc N)

theorem parUlc_lam_lam {M M' : DbUlc} (h : ParUlc (.lam M) (.lam M')) : ParUlc M M' := by
  cases h with
  | lam h => exact h

/-- **Theorem (triangle property).** If `M ⇒ N`, then `N ⇒ M*`. -/
@[book "thm:ulc-triangle"]
theorem triangleUlc {M N : DbUlc} (h : ParUlc M N) : ParUlc N (cdUlc M) := by
  induction h with
  | idx i => exact .idx i
  | fv x => exact .fv x
  | lam _ ih => exact .lam ih
  | @app M M' N N' hM _ ihM ihN =>
    cases M with
    | idx _ => exact .app ihM ihN
    | fv _ => exact .app ihM ihN
    | app _ _ => exact .app ihM ihN
    | lam P =>
      cases hM with
      | lam _ => exact .beta (parUlc_lam_lam ihM) ihN
  | beta _ _ ihM ihN => exact parallelUlc.2.2 _ _ _ _ ihM ihN

theorem rtgUlc_beta_of_par {M N : DbUlc} (h : ReflTransGen ParUlc M N) :
    ReflTransGen BetaUlc M N := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans (rtgUlc_of_parUlc h)

/-- **Theorem (Church and Rosser).** The relation `→_β` is confluent: if `M ↠_β N₁` and
`M ↠_β N₂`, then there is a term `P` with `N₁ ↠_β P` and `N₂ ↠_β P`. -/
@[book "thm:ulc-church-rosser"]
theorem churchRosserUlc : ConfluentUlc BetaUlc := by
  intro M N₁ N₂ h1 h2
  have hpar : ConfluentUlc ParUlc :=
    tilingUlc fun _ _ _ h1 h2 => ⟨_, triangleUlc h1, triangleUlc h2⟩
  obtain ⟨P, hP1, hP2⟩ := hpar (h1.lift id fun _ _ => parUlc_of_betaUlc)
    (h2.lift id fun _ _ => parUlc_of_betaUlc)
  exact ⟨P, rtgUlc_beta_of_par hP1, rtgUlc_beta_of_par hP2⟩

theorem eqvGenUlc_of_rtg {M N : DbUlc} (h : ReflTransGen BetaUlc M N) : EqvGen BetaUlc M N := by
  induction h with
  | refl => exact EqvGen.refl _
  | tail _ h ih => exact EqvGen.trans _ _ _ ih (EqvGen.rel _ _ h)

theorem eq_of_rtg_normalUlc {N P : DbUlc} (hN : NormalUlc N) (h : ReflTransGen BetaUlc N P) :
    N = P := by
  rcases h.cases_head with e | ⟨c, hc, -⟩
  · exact e
  · exact (hN c hc).elim

/-- **Proposition (consequences of confluence).**
1. `M =_β N` if and only if `M` and `N` have a common reduct.
2. A term has at most one normal form.
3. Two different normal forms are not β-equal. In particular `λx.λy.x ≠_β λx.λy.y`, so not all
terms are β-equal. -/
@[book "prop:ulc-unique-normal-form"]
theorem uniqueNormalFormUlc :
    (∀ M N, EqvGen BetaUlc M N ↔
      ∃ P, ReflTransGen BetaUlc M P ∧ ReflTransGen BetaUlc N P) ∧
    (∀ M N₁ N₂, ReflTransGen BetaUlc M N₁ → NormalUlc N₁ → ReflTransGen BetaUlc M N₂ →
      NormalUlc N₂ → N₁ = N₂) ∧
    (∀ N₁ N₂, NormalUlc N₁ → NormalUlc N₂ → N₁ ≠ N₂ → ¬ EqvGen BetaUlc N₁ N₂) ∧
    ¬ EqvGen BetaUlc (.lam (.lam (.idx 1))) (.lam (.lam (.idx 0))) := by
  have part1 : ∀ M N, EqvGen BetaUlc M N ↔
      ∃ P, ReflTransGen BetaUlc M P ∧ ReflTransGen BetaUlc N P := by
    intro M N
    constructor
    · intro h
      induction h with
      | rel x y h => exact ⟨y, .single h, .refl⟩
      | refl x => exact ⟨x, .refl, .refl⟩
      | symm _ _ _ ih =>
        obtain ⟨P, h1, h2⟩ := ih
        exact ⟨P, h2, h1⟩
      | trans _ _ _ _ _ ih1 ih2 =>
        obtain ⟨P, hxP, hyP⟩ := ih1
        obtain ⟨Q, hyQ, hzQ⟩ := ih2
        obtain ⟨R, hPR, hQR⟩ := churchRosserUlc hyP hyQ
        exact ⟨R, hxP.trans hPR, hzQ.trans hQR⟩
    · rintro ⟨P, h1, h2⟩
      exact EqvGen.trans _ _ _ (eqvGenUlc_of_rtg h1) (EqvGen.symm _ _ (eqvGenUlc_of_rtg h2))
  have part3 : ∀ N₁ N₂, NormalUlc N₁ → NormalUlc N₂ → N₁ ≠ N₂ → ¬ EqvGen BetaUlc N₁ N₂ := by
    intro N₁ N₂ h1 h2 hne h
    obtain ⟨P, hP1, hP2⟩ := (part1 N₁ N₂).1 h
    exact hne ((eq_of_rtg_normalUlc h1 hP1).trans (eq_of_rtg_normalUlc h2 hP2).symm)
  refine ⟨part1, ?_, part3, ?_⟩
  · intro M N₁ N₂ h1 hn1 h2 hn2
    obtain ⟨P, hP1, hP2⟩ := churchRosserUlc h1 h2
    exact (eq_of_rtg_normalUlc hn1 hP1).trans (eq_of_rtg_normalUlc hn2 hP2).symm
  · exact part3 _ _ (fun _ h => not_betaUlc_of_hasRedex h rfl)
      (fun _ h => not_betaUlc_of_hasRedex h rfl) (by decide)

/-- **Theorem (substitution lemma).** Let `x ≠ y` be variables with `x ∉ FV(L)`. Then
`M[x := N][y := L] = M[y := L][x := N[y := L]]`.

In Lean: for terms with indices, with `x` the index `0` of the contractum of a β-step and a
simultaneous substitution `τ` of the other indices in place of `[y := L]`; under the binder of
`x` the substitution is `upUlc τ`. -/
@[book "thm:ulc-substitution-lemma"]
theorem substitutionLemmaUlc (τ : ℕ → DbUlc) (M N : DbUlc) :
    sbUlc τ (betaContrUlc M N) = betaContrUlc (sbUlc (upUlc τ) M) (sbUlc τ N) := by
  rw [betaContrUlc_eq, betaContrUlc_eq]
  exact sbUlc_beta τ M N

/-! ### Capture-avoiding substitution on named terms -/

/-- The size of a named term. -/
def sizeTmUlc : TermUlc → ℕ
  | .var _ => 1
  | .app M N => sizeTmUlc M + sizeTmUlc N + 1
  | .lam _ M => sizeTmUlc M + 1

/-- The first of `y + 1, y + 2, …, y + b + 1` that is not in the finite set `s`. When `s` has at
most `b` elements, this is the first of `y + 1, y + 2, …` that is not in `s`. -/
def nextFreshUlc (y b : ℕ) (s : Finset ℕ) : ℕ :=
  y + 1 + ((List.range (b + 1)).find? fun k => decide (y + 1 + k ∉ s)).getD 0

/-- The substitution `M[x := N]` with a bound `n` on the depth of the recursion. -/
def substFuelUlc : ℕ → ℕ → TermUlc → TermUlc → TermUlc
  | 0, _, _, M => M
  | _ + 1, x, N, .var y => if y = x then N else .var y
  | n + 1, x, N, .app P Q => .app (substFuelUlc n x N P) (substFuelUlc n x N Q)
  | n + 1, x, N, .lam y P =>
    if y = x ∨ x ∉ fvUlc P then .lam y P
    else if y ∉ fvUlc N then .lam y (substFuelUlc n x N P)
    else
      .lam (nextFreshUlc y (sizeTmUlc P + sizeTmUlc N + 1) (insert x (fvUlc P ∪ fvUlc N)))
        (substFuelUlc n x N (substFuelUlc n y
          (.var (nextFreshUlc y (sizeTmUlc P + sizeTmUlc N + 1) (insert x (fvUlc P ∪ fvUlc N))))
          P))

/-- **Definition (capture-avoiding substitution).** Let `x` be a variable and `N` a term. For
each term `M` the term `M[x := N]` is defined by recursion on the size of `M`:
1. `x[x := N] = N`, and `y[x := N] = y` for each variable `y ≠ x`;
2. `(P Q)[x := N] = P[x := N] Q[x := N]`;
3. `(λy.P)[x := N] = λy.P` if `y = x` or `x ∉ FV(P)`;
4. `(λy.P)[x := N] = λy.(P[x := N])` if `y ≠ x`, `x ∈ FV(P)` and `y ∉ FV(N)`;
5. `(λy.P)[x := N] = λz.(P[y := z][x := N])` if `y ≠ x`, `x ∈ FV(P)` and `y ∈ FV(N)`, where `z`
   is the first of `y', y'', y''', …` that is not `x` and is not in `FV(P) ∪ FV(N)`.

In Lean: the variables are the natural numbers, and `y', y'', y''', …` are `y + 1, y + 2, …`.
The recursion on the size is a recursion on a bound on the size, started at the size of `M`; the
term `P[y := z]` of case 5 has the size of `P`. The search for `z` in case 5 looks at the first
`size(P) + size(N) + 2` candidates, and the set `{x} ∪ FV(P) ∪ FV(N)` has fewer elements. -/
@[book "def:ulc-substitution"]
def substTmUlc (x : ℕ) (N M : TermUlc) : TermUlc :=
  substFuelUlc (sizeTmUlc M) x N M

/-! ### Names and indices -/

theorem sizeTmUlc_renameUlc (x y : ℕ) (M : TermUlc) :
    sizeTmUlc (renameUlc x y M) = sizeTmUlc M := by
  induction M with
  | var z => by_cases h : z = x <;> simp [renameUlc, sizeTmUlc, h]
  | app M N ihM ihN => simp [renameUlc, sizeTmUlc, ihM, ihN]
  | lam z M ih => by_cases h : z = x <;> simp [renameUlc, sizeTmUlc, h, ih]

/-- The position of a name in a list, if it is there. -/
def lkUlc (Γ : List ℕ) (w : ℕ) : Option ℕ :=
  if w ∈ Γ then some (Γ.idxOf w) else none

theorem toDbUlc_var_some {Γ : List ℕ} {w i : ℕ} (h : lkUlc Γ w = some i) :
    toDbUlc Γ (.var w) = .idx i := by
  by_cases hw : w ∈ Γ
  · simp only [lkUlc, hw, ↓reduceIte, Option.some.injEq] at h
    simp [toDbUlc, hw, h]
  · simp [lkUlc, hw] at h

theorem toDbUlc_var_none {Γ : List ℕ} {w : ℕ} (h : lkUlc Γ w = none) :
    toDbUlc Γ (.var w) = .fv w := by
  by_cases hw : w ∈ Γ
  · simp [lkUlc, hw] at h
  · simp [toDbUlc, hw]

theorem lkUlc_cons_self (x : ℕ) (Γ : List ℕ) : lkUlc (x :: Γ) x = some 0 := by
  simp [lkUlc]

theorem lkUlc_cons_ne {x w : ℕ} (Γ : List ℕ) (h : w ≠ x) :
    lkUlc (x :: Γ) w = (lkUlc Γ w).map (· + 1) := by
  by_cases hw : w ∈ Γ
  · simp [lkUlc, hw, Ne.symm h]
  · simp [lkUlc, hw, h]

theorem lkUlc_mid {x z w : ℕ} (Δ Γ : List ℕ) (hx : w ≠ x) (hz : w ≠ z) :
    lkUlc (Δ ++ z :: Γ) w = lkUlc (Δ ++ x :: Γ) w := by
  induction Δ with
  | nil => simp only [List.nil_append, lkUlc_cons_ne Γ hx, lkUlc_cons_ne Γ hz]
  | cons a Δ ih =>
    by_cases ha : w = a
    · subst ha
      simp only [List.cons_append, lkUlc_cons_self]
    · simp only [List.cons_append, lkUlc_cons_ne _ ha, ih]

theorem lkUlc_mid_self {x z : ℕ} (Δ Γ : List ℕ) (hx : x ∉ Δ) (hz : z ∉ Δ) :
    lkUlc (Δ ++ z :: Γ) z = lkUlc (Δ ++ x :: Γ) x := by
  induction Δ with
  | nil => simp only [List.nil_append, lkUlc_cons_self]
  | cons a Δ ih =>
    simp only [List.mem_cons, not_or] at hx hz
    simp only [List.cons_append, lkUlc_cons_ne _ hx.1, lkUlc_cons_ne _ hz.1, ih hx.2 hz.2]

theorem lkUlc_of_mem {w : ℕ} {Γ : List ℕ} (h : w ∈ Γ) : lkUlc Γ w = some (Γ.idxOf w) := by
  simp [lkUlc, h]

theorem toDbUlc_congr (M : TermUlc) {Γ Γ' : List ℕ}
    (h : ∀ w ∈ varsUlc M, lkUlc Γ w = lkUlc Γ' w) : toDbUlc Γ M = toDbUlc Γ' M := by
  induction M generalizing Γ Γ' with
  | var w =>
    have hw := h w (by simp [varsUlc])
    cases e : lkUlc Γ w with
    | none =>
      rw [e] at hw
      rw [toDbUlc_var_none e, toDbUlc_var_none hw.symm]
    | some i =>
      rw [e] at hw
      rw [toDbUlc_var_some e, toDbUlc_var_some hw.symm]
  | app M N ihM ihN =>
    simp only [toDbUlc]
    rw [ihM fun w hw => h w (by simp [varsUlc, hw]), ihN fun w hw => h w (by simp [varsUlc, hw])]
  | lam x M ih =>
    simp only [toDbUlc]
    congr 1
    apply ih
    intro w hw
    by_cases hwx : w = x
    · subst hwx
      rw [lkUlc_cons_self, lkUlc_cons_self]
    · rw [lkUlc_cons_ne _ hwx, lkUlc_cons_ne _ hwx, h w (by simp [varsUlc, hw])]

theorem toDbUlc_renameUlc {x z : ℕ} (M : TermUlc) : z ∉ varsUlc M →
    ∀ (Δ Γ : List ℕ), x ∉ Δ → z ∉ Δ →
      toDbUlc (Δ ++ z :: Γ) (renameUlc x z M) = toDbUlc (Δ ++ x :: Γ) M := by
  induction M with
  | var w =>
    intro hzM Δ Γ hx hz
    have hwz : w ≠ z := by
      rintro rfl
      simp [varsUlc] at hzM
    by_cases hwx : w = x
    · subst hwx
      have h2 : lkUlc (Δ ++ w :: Γ) w = some ((Δ ++ w :: Γ).idxOf w) := lkUlc_of_mem (by simp)
      simp only [renameUlc, ↓reduceIte]
      rw [toDbUlc_var_some ((lkUlc_mid_self Δ Γ hx hz).trans h2), toDbUlc_var_some h2]
    · simp only [renameUlc, hwx, ↓reduceIte]
      refine toDbUlc_congr _ fun v hv => ?_
      simp only [varsUlc, Finset.mem_singleton] at hv
      subst hv
      exact lkUlc_mid Δ Γ hwx hwz
  | app M N ihM ihN =>
    intro hzM Δ Γ hx hz
    simp only [varsUlc, Finset.mem_union, not_or] at hzM
    simp only [renameUlc, toDbUlc, ihM hzM.1 Δ Γ hx hz, ihN hzM.2 Δ Γ hx hz]
  | lam w P ih =>
    intro hzM Δ Γ hx hz
    simp only [varsUlc, Finset.mem_insert, not_or] at hzM
    by_cases hwx : w = x
    · subst hwx
      rw [show renameUlc w z (.lam w P) = .lam w P by simp [renameUlc]]
      simp only [toDbUlc]
      congr 1
      refine toDbUlc_congr _ fun v hv => ?_
      by_cases hvw : v = w
      · subst hvw
        rw [lkUlc_cons_self, lkUlc_cons_self]
      · have hvz : v ≠ z := by
          rintro rfl
          exact hzM.2 hv
        rw [lkUlc_cons_ne _ hvw, lkUlc_cons_ne _ hvw, lkUlc_mid Δ Γ hvw hvz]
    · simp only [renameUlc, hwx, ↓reduceIte, toDbUlc]
      congr 1
      exact ih hzM.2 (w :: Δ) Γ (by simp [hx, Ne.symm hwx]) (by simp [hz, hzM.1])

theorem toDbUlc_of_alphaUlc {M N : TermUlc} (h : AlphaUlc M N) :
    ∀ Γ, toDbUlc Γ M = toDbUlc Γ N := by
  induction h with
  | var x => intro Γ; rfl
  | app _ _ ihM ihN => intro Γ; simp only [toDbUlc, ihM Γ, ihN Γ]
  | @lam x y z M N hzM hzN _ ih =>
    intro Γ
    have e1 := toDbUlc_renameUlc (x := x) M hzM [] Γ (by simp) (by simp)
    have e2 := toDbUlc_renameUlc (x := y) N hzN [] Γ (by simp) (by simp)
    simp only [List.nil_append] at e1 e2
    simp only [toDbUlc]
    rw [← e1, ← e2, ih (z :: Γ)]

theorem exists_gt_finsetUlc (s : Finset ℕ) : ∃ n, ∀ m ∈ s, m < n := by
  refine Finset.induction_on s ⟨0, by simp⟩ ?_
  intro a s _ ih
  obtain ⟨n, hn⟩ := ih
  refine ⟨max n (a + 1), fun m hm => ?_⟩
  rcases Finset.mem_insert.1 hm with rfl | hm
  · exact lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
  · exact lt_of_lt_of_le (hn m hm) (le_max_left _ _)

/-- A variable that is not in the finite set `s`. -/
noncomputable def pickFreshUlc (s : Finset ℕ) : ℕ := Classical.choose (exists_gt_finsetUlc s)

theorem pickFreshUlc_notMem (s : Finset ℕ) : pickFreshUlc s ∉ s := fun h =>
  lt_irrefl _ (Classical.choose_spec (exists_gt_finsetUlc s) _ h)

theorem alphaUlc_of_toDbUlc : ∀ (n : ℕ) (M : TermUlc), sizeTmUlc M ≤ n →
    ∀ (N : TermUlc) (Γ : List ℕ), toDbUlc Γ M = toDbUlc Γ N → AlphaUlc M N := by
  intro n
  induction n with
  | zero =>
    intro M hM
    cases M <;> simp [sizeTmUlc] at hM
  | succ n ih =>
    intro M hM N Γ h
    cases M with
    | var w =>
      cases N with
      | var w' =>
        have hww : w = w' := by
          by_cases hw : w ∈ Γ <;> by_cases hw' : w' ∈ Γ <;>
            simp only [toDbUlc, hw, hw', ↓reduceIte, DbUlc.idx.injEq, DbUlc.fv.injEq,
              reduceCtorEq] at h
          · exact (List.idxOf_inj hw).1 h
          · exact h
        subst hww
        exact .var w
      | app _ _ =>
        simp only [toDbUlc] at h
        split_ifs at h
      | lam _ _ =>
        simp only [toDbUlc] at h
        split_ifs at h
    | app P Q =>
      cases N with
      | app P' Q' =>
        simp only [toDbUlc, DbUlc.app.injEq] at h
        simp only [sizeTmUlc] at hM
        exact .app (ih P (by omega) P' Γ h.1) (ih Q (by omega) Q' Γ h.2)
      | var _ =>
        simp only [toDbUlc] at h
        split_ifs at h
      | lam _ _ => simp [toDbUlc] at h
    | lam x P =>
      cases N with
      | lam y Q =>
        simp only [toDbUlc, DbUlc.lam.injEq] at h
        simp only [sizeTmUlc] at hM
        have hz := pickFreshUlc_notMem (varsUlc P ∪ varsUlc Q)
        simp only [Finset.mem_union, not_or] at hz
        have e1 := toDbUlc_renameUlc (x := x) P hz.1 [] Γ (by simp) (by simp)
        have e2 := toDbUlc_renameUlc (x := y) Q hz.2 [] Γ (by simp) (by simp)
        simp only [List.nil_append] at e1 e2
        exact .lam hz.1 hz.2
          (ih _ (by rw [sizeTmUlc_renameUlc]; omega) _ _ (by rw [e1, e2, h]))
      | var _ =>
        simp only [toDbUlc] at h
        split_ifs at h
      | app _ _ => simp [toDbUlc] at h

theorem alphaUlc_iff_toDbUlc (M N : TermUlc) (Γ : List ℕ) :
    AlphaUlc M N ↔ toDbUlc Γ M = toDbUlc Γ N :=
  ⟨fun h => toDbUlc_of_alphaUlc h Γ, alphaUlc_of_toDbUlc _ M le_rfl N Γ⟩

/-- The named free variables of a term with indices. -/
def fvDbUlc : DbUlc → Finset ℕ
  | .idx _ => ∅
  | .fv x => {x}
  | .lam M => fvDbUlc M
  | .app M N => fvDbUlc M ∪ fvDbUlc N

theorem fvDbUlc_toDbUlc (Γ : List ℕ) (M : TermUlc) :
    fvDbUlc (toDbUlc Γ M) = fvUlc M \ Γ.toFinset := by
  induction M generalizing Γ with
  | var w =>
    ext v
    by_cases hw : w ∈ Γ <;> by_cases hv : v = w <;> simp_all [toDbUlc, fvDbUlc, fvUlc]
  | app M N ihM ihN => simp only [toDbUlc, fvDbUlc, fvUlc, ihM, ihN, Finset.union_sdiff_distrib]
  | lam x M ih =>
    simp only [toDbUlc, fvDbUlc, fvUlc, ih]
    ext v
    simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, Finset.mem_singleton]
    tauto

/-- The bound variables of a named term: the variables next to its `λ`s, from left to right. -/
def boundUlc : TermUlc → List ℕ
  | .var _ => []
  | .app M N => boundUlc M ++ boundUlc N
  | .lam x M => x :: boundUlc M

theorem boundUlc_renameUlc (x y : ℕ) (M : TermUlc) :
    boundUlc (renameUlc x y M) = boundUlc M := by
  induction M with
  | var z => by_cases h : z = x <;> simp [renameUlc, boundUlc, h]
  | app M N ihM ihN => simp [renameUlc, boundUlc, ihM, ihN]
  | lam z M ih => by_cases h : z = x <;> simp [renameUlc, boundUlc, h, ih]

theorem mem_varsUlc_of_mem_boundUlc {v : ℕ} {M : TermUlc} (h : v ∈ boundUlc M) :
    v ∈ varsUlc M := by
  induction M with
  | var z => simp [boundUlc] at h
  | app M N ihM ihN =>
    simp only [boundUlc, List.mem_append] at h
    simp only [varsUlc, Finset.mem_union]
    exact h.imp ihM ihN
  | lam z M ih =>
    simp only [boundUlc, List.mem_cons] at h
    simp only [varsUlc, Finset.mem_insert]
    exact h.imp id ih

/-- The term `M` with each binder renamed to a new variable that is not in `A`. -/
noncomputable def freshenUlc : TermUlc → Finset ℕ → TermUlc
  | .var x, _ => .var x
  | .app M N, A => .app (freshenUlc M A) (freshenUlc N (A ∪ varsUlc (freshenUlc M A)))
  | .lam x M, A =>
    .lam (pickFreshUlc (A ∪ varsUlc (freshenUlc M A)))
      (renameUlc x (pickFreshUlc (A ∪ varsUlc (freshenUlc M A))) (freshenUlc M A))

theorem toDbUlc_freshenUlc (M : TermUlc) : ∀ (A : Finset ℕ) (Γ : List ℕ),
    toDbUlc Γ (freshenUlc M A) = toDbUlc Γ M := by
  induction M with
  | var x => intro A Γ; rfl
  | app M N ihM ihN => intro A Γ; simp only [freshenUlc, toDbUlc, ihM, ihN]
  | lam x M ih =>
    intro A Γ
    have hz := pickFreshUlc_notMem (A ∪ varsUlc (freshenUlc M A))
    simp only [Finset.mem_union, not_or] at hz
    have e := toDbUlc_renameUlc (x := x) (freshenUlc M A) hz.2 [] Γ (by simp) (by simp)
    simp only [List.nil_append] at e
    simp only [freshenUlc, toDbUlc]
    rw [e, ih]

theorem boundUlc_freshenUlc (M : TermUlc) : ∀ A : Finset ℕ,
    (boundUlc (freshenUlc M A)).Nodup ∧ ∀ v ∈ boundUlc (freshenUlc M A), v ∉ A := by
  induction M with
  | var x => intro A; simp [freshenUlc, boundUlc]
  | app M N ihM ihN =>
    intro A
    obtain ⟨h1, h2⟩ := ihM A
    obtain ⟨h3, h4⟩ := ihN (A ∪ varsUlc (freshenUlc M A))
    simp only [freshenUlc, boundUlc, List.mem_append]
    refine ⟨List.Nodup.append h1 h3 fun a ha hb =>
      h4 a hb (Finset.mem_union_right _ (mem_varsUlc_of_mem_boundUlc ha)), ?_⟩
    rintro v (hv | hv)
    · exact h2 v hv
    · exact fun hA => h4 v hv (Finset.mem_union_left _ hA)
  | lam x M ih =>
    intro A
    obtain ⟨h1, h2⟩ := ih A
    have hz := pickFreshUlc_notMem (A ∪ varsUlc (freshenUlc M A))
    simp only [Finset.mem_union, not_or] at hz
    simp only [freshenUlc, boundUlc, boundUlc_renameUlc, List.nodup_cons, List.mem_cons]
    refine ⟨⟨fun h => hz.2 (mem_varsUlc_of_mem_boundUlc h), h1⟩, ?_⟩
    rintro v (rfl | hv)
    · exact hz.1
    · exact h2 v hv

/-- **Proposition (properties of α-equivalence).**
1. The relation `=_α` is an equivalence relation.
2. If `M =_α N`, then `FV(M) = FV(N)`.
3. For each term `M` and each finite set `X` of variables there is a term `N =_α M` whose bound
   variables are all different from each other and from the variables of `X`.

In Lean: the bound variables of `N` are the list `boundUlc N` of the variables next to its `λ`s,
and that they are all different is `List.Nodup`. -/
@[book "prop:ulc-alpha"]
theorem ulcAlphaProperties :
    Equivalence AlphaUlc ∧ (∀ M N : TermUlc, AlphaUlc M N → fvUlc M = fvUlc N) ∧
      ∀ (M : TermUlc) (X : Finset ℕ),
        ∃ N, AlphaUlc N M ∧ (boundUlc N).Nodup ∧ ∀ v ∈ boundUlc N, v ∉ X := by
  have ulcDeBruijn : ∀ M N : TermUlc, AlphaUlc M N ↔ toDbUlc [] M = toDbUlc [] N :=
    fun M N => alphaUlc_iff_toDbUlc M N []
  refine ⟨⟨fun M => ?_, fun h => ?_, fun h1 h2 => ?_⟩, fun M N h => ?_, fun M X => ?_⟩
  · exact (ulcDeBruijn M M).2 rfl
  · exact (ulcDeBruijn _ _).2 ((ulcDeBruijn _ _).1 h).symm
  · exact (ulcDeBruijn _ _).2 (((ulcDeBruijn _ _).1 h1).trans ((ulcDeBruijn _ _).1 h2))
  · have e := congrArg fvDbUlc ((ulcDeBruijn M N).1 h)
    simpa [fvDbUlc_toDbUlc] using e
  · exact ⟨freshenUlc M X, (ulcDeBruijn _ _).2 (toDbUlc_freshenUlc M X []),
      boundUlc_freshenUlc M X⟩

/-! ### Algorithms on terms with indices -/

/-- The three requests of the algorithm of shift and substitution: a shift `shift^d_c(M)`, a
substitution `M[j := N]`, or the contraction of a β-redex. -/
inductive SubstReqUlc : Type
  | shift (d : ℤ) (c : ℕ) (M : DbUlc)
  | subst (M : DbUlc) (j : ℕ) (N : DbUlc)
  | beta (M : DbUlc)

/-- **Algorithm (shift and substitute on indices).**
1. input: a term `M` with indices, and `d, c` for a shift, or `j, N` for a substitution;
2. shift: walk the tree of `M`; at an index `i ≥ c` write `i + d`; under a `λ` go on with
   `c + 1`;
3. substitute: walk the tree of `M`; at the index `j` write `N`; under a `λ` go on with `j + 1`
   and `shift¹₀(N)`;
4. β: for `(λ.M) N`, return `shift^{-1}_0(M[0 := shift¹₀(N)])`.

In Lean: the input is one of the three requests of `SubstReqUlc`; the walks of steps 2 and 3 are
`shiftUlc` and `substUlc`, and step 4 is `betaContrUlc`. A request of step 4 on a term that is not
a β-redex gives `none`. -/
@[book "alg:ulc-subst"]
def ulcSubstAlg : SubstReqUlc → Option DbUlc
  | .shift d c M => some (shiftUlc d c M)
  | .subst M j N => some (substUlc M j N)
  | .beta (.app (.lam M) N) => some (betaContrUlc M N)
  | .beta _ => none

/-- The step of normal order: the contraction of the leftmost redex, or `none` if there is no
redex. -/
def normalStepUlc : DbUlc → Option DbUlc
  | .idx _ => none
  | .fv _ => none
  | .lam M => (normalStepUlc M).map .lam
  | .app (.lam M) N => some (betaContrUlc M N)
  | .app M N =>
    match normalStepUlc M with
    | some M' => some (.app M' N)
    | none => (normalStepUlc N).map (.app M)

/-- The step of applicative order: the contraction of the leftmost innermost redex, or `none` if
there is no redex. -/
def applicativeStepUlc : DbUlc → Option DbUlc
  | .idx _ => none
  | .fv _ => none
  | .lam M => (applicativeStepUlc M).map .lam
  | .app M N =>
    match applicativeStepUlc M with
    | some M' => some (.app M' N)
    | none =>
      match applicativeStepUlc N with
      | some N' => some (.app M N')
      | none =>
        match M with
        | .lam P => some (betaContrUlc P N)
        | _ => none

/-- **Algorithm (normal order and applicative order).** Input: a term `M`, a strategy and a bound
`n` on the number of steps. Output: the terms of the reduction, and whether the last one is in
normal form.
1. If `M` has no redex, stop: `M` is in normal form.
2. In normal order, choose the leftmost redex. In applicative order, choose the leftmost innermost
   redex.
3. Contract the chosen redex, and go to step 1 with the new term, unless `n` steps are done.

In Lean: on the terms with indices; the strategy is `true` for normal order and `false` for
applicative order. The output is the list of the terms of the reduction, from `M` on, and `true`
if the last one is in normal form. -/
@[book "alg:ulc-reduce"]
def ulcReduceAlg (normal : Bool) : ℕ → DbUlc → List DbUlc × Bool
  | 0, M => ([M], (if normal then normalStepUlc M else applicativeStepUlc M).isNone)
  | n + 1, M =>
    match (if normal then normalStepUlc M else applicativeStepUlc M) with
    | none => ([M], true)
    | some M' => ((M :: (ulcReduceAlg normal n M').1), (ulcReduceAlg normal n M').2)

example : ulcReduceAlg true 5 (.app (.lam (.idx 0)) (.fv 3)) =
    ([.app (.lam (.idx 0)) (.fv 3), .fv 3], true) := by decide

/-! ### Confluence of η -/

theorem etaUlc_lam_inv {M N : DbUlc} (h : EtaUlc (.lam M) N) :
    (∃ P, M = .app (shiftUlc 1 0 P) (.idx 0) ∧ N = P) ∨ ∃ M', EtaUlc M M' ∧ N = .lam M' := by
  cases h with
  | eta _ => exact .inl ⟨_, rfl, rfl⟩
  | lam h => exact .inr ⟨_, h, rfl⟩

theorem etaUlc_app_inv {M N X : DbUlc} (h : EtaUlc (.app M N) X) :
    (∃ M', EtaUlc M M' ∧ X = .app M' N) ∨ ∃ N', EtaUlc N N' ∧ X = .app M N' := by
  cases h with
  | appL _ h => exact .inl ⟨_, h, rfl⟩
  | appR _ h => exact .inr ⟨_, h, rfl⟩

theorem etaUlc_idx_inv {i : ℕ} {X : DbUlc} (h : EtaUlc (.idx i) X) : False := by
  cases h

theorem renUlc_liftRenUlc_inv (A : DbUlc) : ∀ (R : DbUlc) (c d : ℕ), d ≤ c →
    renUlc (liftRenUlc (c + 1)) A = renUlc (liftRenUlc d) R →
    ∃ R', A = renUlc (liftRenUlc d) R' ∧ R = renUlc (liftRenUlc c) R' := by
  induction A with
  | idx i =>
    intro R c d hdc h
    cases R <;> simp only [renUlc, reduceCtorEq, DbUlc.idx.injEq] at h
    rename_i j
    refine ⟨.idx (if i < d then i else i - 1), ?_, ?_⟩ <;>
      simp only [renUlc, liftRenUlc, DbUlc.idx.injEq] at h ⊢ <;> split_ifs at h ⊢ <;> omega
  | fv x =>
    intro R c d hdc h
    cases R <;> simp only [renUlc, reduceCtorEq, DbUlc.fv.injEq] at h
    subst h
    exact ⟨.fv _, rfl, rfl⟩
  | lam A ih =>
    intro R c d hdc h
    cases R <;> simp only [renUlc, reduceCtorEq, DbUlc.lam.injEq] at h
    rw [upRenUlc_liftRenUlc, upRenUlc_liftRenUlc] at h
    obtain ⟨R', h1, h2⟩ := ih _ (c + 1) (d + 1) (by omega) h
    exact ⟨.lam R', by simp only [renUlc, upRenUlc_liftRenUlc, h1],
      by simp only [renUlc, upRenUlc_liftRenUlc, h2]⟩
  | app A B ihA ihB =>
    intro R c d hdc h
    cases R <;> simp only [renUlc, reduceCtorEq, DbUlc.app.injEq] at h
    obtain ⟨R1, h1, h2⟩ := ihA _ c d hdc h.1
    obtain ⟨R2, h3, h4⟩ := ihB _ c d hdc h.2
    exact ⟨.app R1 R2, by simp only [renUlc, h1, h3], by simp only [renUlc, h2, h4]⟩

theorem etaUlc_renUlc_inv (P : DbUlc) : ∀ (Q : DbUlc) (c : ℕ),
    EtaUlc (renUlc (liftRenUlc c) P) Q → ∃ P', Q = renUlc (liftRenUlc c) P' ∧ EtaUlc P P' := by
  induction P with
  | idx i => intro Q c h; exact (etaUlc_idx_inv h).elim
  | fv x => intro Q c h; cases h
  | app A B ihA ihB =>
    intro Q c h
    rcases etaUlc_app_inv h with ⟨A', hA, rfl⟩ | ⟨B', hB, rfl⟩
    · obtain ⟨A'', rfl, h2⟩ := ihA _ c hA
      exact ⟨.app A'' B, rfl, .appL _ h2⟩
    · obtain ⟨B'', rfl, h2⟩ := ihB _ c hB
      exact ⟨.app A B'', rfl, .appR _ h2⟩
  | lam A ih =>
    intro Q c h
    simp only [renUlc, upRenUlc_liftRenUlc] at h
    rcases etaUlc_lam_inv h with ⟨R, hR, rfl⟩ | ⟨A', hA, rfl⟩
    · cases A <;> simp only [renUlc, reduceCtorEq, DbUlc.app.injEq, shiftUlc_one] at hR
      rename_i A1 B1
      obtain ⟨hA1, hB1⟩ := hR
      cases B1 <;> simp only [renUlc, reduceCtorEq, DbUlc.idx.injEq] at hB1
      rename_i k
      have hk : k = 0 := by
        simp only [liftRenUlc] at hB1
        split_ifs at hB1
        omega
      subst hk
      obtain ⟨R', h1, h2⟩ := renUlc_liftRenUlc_inv A1 _ c 0 (Nat.zero_le _) hA1
      subst h1
      subst h2
      refine ⟨R', rfl, ?_⟩
      have := EtaUlc.eta R'
      rw [shiftUlc_one] at this
      exact this
    · obtain ⟨A'', rfl, h2⟩ := ih _ (c + 1) hA
      refine ⟨.lam A'', ?_, .lam h2⟩
      simp only [renUlc, upRenUlc_liftRenUlc]

theorem etaUlc_weak_diamond {M N₁ N₂ : DbUlc} (h1 : EtaUlc M N₁) (h2 : EtaUlc M N₂) :
    N₁ = N₂ ∨ ∃ P, EtaUlc N₁ P ∧ EtaUlc N₂ P := by
  induction h1 generalizing N₂ with
  | eta P =>
    rcases etaUlc_lam_inv h2 with ⟨R, hR, rfl⟩ | ⟨M', hM, rfl⟩
    · simp only [DbUlc.app.injEq, and_true] at hR
      left
      have := congrArg (shiftUlc (-1) 0) hR
      simpa only [shiftUlc_neg_one_shiftUlc_one] using this
    · rcases etaUlc_app_inv hM with ⟨A', hA, rfl⟩ | ⟨B', hB, rfl⟩
      · rw [shiftUlc_one] at hA
        obtain ⟨P', rfl, hP⟩ := etaUlc_renUlc_inv P A' 0 hA
        have := EtaUlc.eta P'
        rw [shiftUlc_one] at this
        exact .inr ⟨P', hP, this⟩
      · exact (etaUlc_idx_inv hB).elim
  | appL N h ih =>
    rcases etaUlc_app_inv h2 with ⟨M', hM, rfl⟩ | ⟨N', hN, rfl⟩
    · rcases ih hM with rfl | ⟨P, hP1, hP2⟩
      · exact .inl rfl
      · exact .inr ⟨.app P N, .appL _ hP1, .appL _ hP2⟩
    · exact .inr ⟨.app _ N', .appR _ hN, .appL _ h⟩
  | appR M h ih =>
    rcases etaUlc_app_inv h2 with ⟨M', hM, rfl⟩ | ⟨N', hN, rfl⟩
    · exact .inr ⟨.app M' _, .appL _ hM, .appR _ h⟩
    · rcases ih hN with rfl | ⟨P, hP1, hP2⟩
      · exact .inl rfl
      · exact .inr ⟨.app M P, .appR _ hP1, .appR _ hP2⟩
  | lam h ih =>
    rcases etaUlc_lam_inv h2 with ⟨R, rfl, rfl⟩ | ⟨M', hM, rfl⟩
    · rcases etaUlc_app_inv h with ⟨A', hA, rfl⟩ | ⟨B', hB, rfl⟩
      · rw [shiftUlc_one] at hA
        obtain ⟨P', rfl, hP⟩ := etaUlc_renUlc_inv _ A' 0 hA
        have := EtaUlc.eta P'
        rw [shiftUlc_one] at this
        exact .inr ⟨P', this, hP⟩
      · exact (etaUlc_idx_inv hB).elim
    · rcases ih hM with rfl | ⟨P, hP1, hP2⟩
      · exact .inl rfl
      · exact .inr ⟨.lam P, .lam hP1, .lam hP2⟩

/-- **Proposition (η is confluent).** If `M →_η N₁` and `M →_η N₂`, then `N₁ = N₂` or there is a
`P` with `N₁ →_η P` and `N₂ →_η P`. So `→_η` is confluent. -/
@[book "prop:ulc-eta-confluent"]
theorem ulcEtaConfluent :
    (∀ M N₁ N₂ : DbUlc, EtaUlc M N₁ → EtaUlc M N₂ → N₁ = N₂ ∨ ∃ P, EtaUlc N₁ P ∧ EtaUlc N₂ P) ∧
      ConfluentUlc EtaUlc := by
  refine ⟨fun _ _ _ h1 h2 => etaUlc_weak_diamond h1 h2, ?_⟩
  intro M N₁ N₂ h1 h2
  refine Relation.church_rosser (fun a b c hab hac => ?_) h1 h2
  rcases etaUlc_weak_diamond hab hac with rfl | ⟨P, hP1, hP2⟩
  · exact ⟨b, .refl, .refl⟩
  · exact ⟨P, .single hP1, .single hP2⟩

end Math3.F7
