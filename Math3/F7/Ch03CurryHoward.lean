/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch02SimpleTypes

/-!
# F7 Chapter 3: The Curry-Howard Correspondence

The statements of Chapter 3 of F7 Type Theory.

The formulas are `FmCuho`, with the atoms `atom n`, `⊥`, `A ∧ B` (`conj`), `A ∨ B` (`disj`) and
`A → B` (`imp`), and `¬A` is `negCuho A`. Natural deduction of F2 is `NdCuho cl Γ A`, with the
open assumptions in a list `Γ`: `NdCuho false Γ A` says `Γ ⊢ᵢ A`, and `NdCuho true Γ A`, with the
rule RAA, says `Γ ⊢ A` in classical logic. The derivations themselves are the type
`DerivCuho Γ A`, where an open assumption is labelled by a position in `Γ`.

The proof terms are `PtCuho`, in the style of Church, with indices for the variables as in
Chapter 2: the index `i` refers to the `i`-th entry of the context, and `Γ, x : A` is `A :: Γ`.
The typing judgement is `HasTypeCuho`. Simultaneous renamings and substitutions of indices are
`renCuho` and `sbCuho`, and `M[x := N]` is `sbCuho (consCuho N PtCuho.var) M`. The detours are
`DetourCuho`, a step is `StepCuho`, and `SNCuho` says that there is no infinite sequence of steps.
The proof of normalization is Tait's proof of Chapter 2, with the reducible terms `RedCuho A`
among the terms without `inl`, `inr` and `case` (`NoOrCuho`).

Kripke models are `KripkeCuho W`, with forcing `forcesCuho`. The negative translation is
`negTrCuho`.

The normalization theorem `thm:cuho-normalization` is stated for its first part, strong
normalization without `∨`; the normal forms of Prawitz in the second part are not stated.

These statements are not stated here: `lem:cuho-normal-shape`, `thm:cuho-subformula`,
`prop:cuho-disjunction`, `thm:cuho-inhabitation-decidable`, `thm:cuho-statman`,
`thm:cuho-kripke-complete`, `lem:cuho-prime` and `lem:cuho-truth`.
-/

namespace Math3.F7

/-! ### Formulas and natural deduction -/

/-- The formulas of propositional logic: the atoms `p_n`, `⊥`, `A ∧ B`, `A ∨ B` and `A → B`. -/
inductive FmCuho : Type
  | atom : ℕ → FmCuho
  | bot : FmCuho
  | conj : FmCuho → FmCuho → FmCuho
  | disj : FmCuho → FmCuho → FmCuho
  | imp : FmCuho → FmCuho → FmCuho
  deriving DecidableEq

/-- The negation `¬A`, the formula `A → ⊥`. -/
abbrev negCuho (A : FmCuho) : FmCuho := .imp A .bot

/-- **Definition (BHK interpretation).** A proof of `A ∧ B` is a pair of a proof of `A` and a
proof of `B`; a proof of `A ∨ B` is a proof of `A` or a proof of `B`, together with the
information which of the two it is; a proof of `A → B` is a method that turns each proof of `A`
into a proof of `B`; and there is no proof of `⊥`. A proof of an atomic formula is left open.

In Lean: the proofs of the atom `p_n` are the elements of a given type `P n`, a method is a Lean
function, and the proofs of `A` are the elements of the type `bhkCuho P A`. -/
@[book "def:cuho-bhk"]
def bhkCuho (P : ℕ → Type) : FmCuho → Type
  | .atom n => P n
  | .bot => Empty
  | .conj A B => bhkCuho P A × bhkCuho P B
  | .disj A B => bhkCuho P A ⊕ bhkCuho P B
  | .imp A B => bhkCuho P A → bhkCuho P B

/-- Natural deduction of F2 with the open assumptions in the list `Γ`. `NdCuho false Γ A` says
`Γ ⊢ᵢ A`, and `NdCuho true Γ A` says `Γ ⊢ A` in classical logic: the rule RAA needs `cl = true`. -/
inductive NdCuho (cl : Bool) : List FmCuho → FmCuho → Prop
  | hyp {Γ A} : A ∈ Γ → NdCuho cl Γ A
  | impI {Γ A B} : NdCuho cl (A :: Γ) B → NdCuho cl Γ (.imp A B)
  | impE {Γ A B} : NdCuho cl Γ (.imp A B) → NdCuho cl Γ A → NdCuho cl Γ B
  | andI {Γ A B} : NdCuho cl Γ A → NdCuho cl Γ B → NdCuho cl Γ (.conj A B)
  | andE1 {Γ A B} : NdCuho cl Γ (.conj A B) → NdCuho cl Γ A
  | andE2 {Γ A B} : NdCuho cl Γ (.conj A B) → NdCuho cl Γ B
  | orI1 {Γ A B} : NdCuho cl Γ A → NdCuho cl Γ (.disj A B)
  | orI2 {Γ A B} : NdCuho cl Γ B → NdCuho cl Γ (.disj A B)
  | orE {Γ A B C} : NdCuho cl Γ (.disj A B) → NdCuho cl (A :: Γ) C → NdCuho cl (B :: Γ) C →
      NdCuho cl Γ C
  | botE {Γ A} : NdCuho cl Γ .bot → NdCuho cl Γ A
  | raa {Γ A} : cl = true → NdCuho cl (negCuho A :: Γ) .bot → NdCuho cl Γ A

namespace NdCuho

variable {cl : Bool}

theorem mono {Γ Δ : List FmCuho} {A : FmCuho} (h : NdCuho cl Γ A) (hΓ : Γ ⊆ Δ) :
    NdCuho cl Δ A := by
  induction h generalizing Δ with
  | hyp h => exact .hyp (hΓ h)
  | impI _ ih => exact .impI (ih (List.cons_subset_cons _ hΓ))
  | impE _ _ ih1 ih2 => exact .impE (ih1 hΓ) (ih2 hΓ)
  | andI _ _ ih1 ih2 => exact .andI (ih1 hΓ) (ih2 hΓ)
  | andE1 _ ih => exact .andE1 (ih hΓ)
  | andE2 _ ih => exact .andE2 (ih hΓ)
  | orI1 _ ih => exact .orI1 (ih hΓ)
  | orI2 _ ih => exact .orI2 (ih hΓ)
  | orE _ _ _ ih1 ih2 ih3 =>
    exact .orE (ih1 hΓ) (ih2 (List.cons_subset_cons _ hΓ)) (ih3 (List.cons_subset_cons _ hΓ))
  | botE _ ih => exact .botE (ih hΓ)
  | raa hc _ ih => exact .raa hc (ih (List.cons_subset_cons _ hΓ))

theorem weak {Γ : List FmCuho} {A B : FmCuho} (h : NdCuho cl Γ A) : NdCuho cl (B :: Γ) A :=
  h.mono fun _ hx => List.mem_cons_of_mem _ hx

theorem hyp0 {Γ : List FmCuho} {A : FmCuho} : NdCuho cl (A :: Γ) A := .hyp (by simp)

theorem hyp1 {Γ : List FmCuho} {A B : FmCuho} : NdCuho cl (B :: A :: Γ) A := .hyp (by simp)

theorem hyp2 {Γ : List FmCuho} {A B C : FmCuho} : NdCuho cl (C :: B :: A :: Γ) A :=
  .hyp (by simp)

theorem cons_subst {Γ Δ : List FmCuho} {A : FmCuho} (hΔ : ∀ D ∈ Δ, NdCuho cl Γ D) :
    ∀ D ∈ A :: Δ, NdCuho cl (A :: Γ) D := by
  intro D hD
  rcases List.mem_cons.1 hD with rfl | hD
  · exact hyp0
  · exact (hΔ D hD).weak

/-- If `Δ ⊢ C` and `Γ ⊢ D` for each `D` in `Δ`, then `Γ ⊢ C`. -/
theorem subst {Γ Δ : List FmCuho} {C : FmCuho} (h : NdCuho cl Δ C)
    (hΔ : ∀ D ∈ Δ, NdCuho cl Γ D) : NdCuho cl Γ C := by
  induction h generalizing Γ with
  | hyp h => exact hΔ _ h
  | impI _ ih => exact .impI (ih (cons_subst hΔ))
  | impE _ _ ih1 ih2 => exact .impE (ih1 hΔ) (ih2 hΔ)
  | andI _ _ ih1 ih2 => exact .andI (ih1 hΔ) (ih2 hΔ)
  | andE1 _ ih => exact .andE1 (ih hΔ)
  | andE2 _ ih => exact .andE2 (ih hΔ)
  | orI1 _ ih => exact .orI1 (ih hΔ)
  | orI2 _ ih => exact .orI2 (ih hΔ)
  | orE _ _ _ ih1 ih2 ih3 => exact .orE (ih1 hΔ) (ih2 (cons_subst hΔ)) (ih3 (cons_subst hΔ))
  | botE _ ih => exact .botE (ih hΔ)
  | raa hc _ ih => exact .raa hc (ih (cons_subst hΔ))

/-- An intuitionistic derivation is a classical derivation. -/
theorem toCl {Γ : List FmCuho} {A : FmCuho} (h : NdCuho false Γ A) : NdCuho cl Γ A := by
  induction h with
  | hyp h => exact .hyp h
  | impI _ ih => exact .impI ih
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | andI _ _ ih1 ih2 => exact .andI ih1 ih2
  | andE1 _ ih => exact .andE1 ih
  | andE2 _ ih => exact .andE2 ih
  | orI1 _ ih => exact .orI1 ih
  | orI2 _ ih => exact .orI2 ih
  | orE _ _ _ ih1 ih2 ih3 => exact .orE ih1 ih2 ih3
  | botE _ ih => exact .botE ih
  | raa hc _ _ => exact absurd hc (by decide)

end NdCuho

/-! ### Proof terms -/

/-- **Definition (Proof term).** A proof term is a term in the style of Church whose types are
formulas, built by the grammar `M ::= x | λx:A.M | M N | ⟨M, N⟩ | fst M | snd M | inl_B M |
inr_A M | case M of inl x ⇒ N₁ | inr y ⇒ N₂ | abort_A M`.

In Lean: the variables are indices, as in Chapter 2, and the case term `caseOf C M N₁ N₂` carries
the type `C` of its branches, which the reduct of a detour of the kind `⊥` needs. -/
@[book "def:cuho-proof-term"]
inductive PtCuho : Type
  | var : ℕ → PtCuho
  | lam : FmCuho → PtCuho → PtCuho
  | app : PtCuho → PtCuho → PtCuho
  | pair : PtCuho → PtCuho → PtCuho
  | fst : PtCuho → PtCuho
  | snd : PtCuho → PtCuho
  | inl : FmCuho → PtCuho → PtCuho
  | inr : FmCuho → PtCuho → PtCuho
  | caseOf : FmCuho → PtCuho → PtCuho → PtCuho → PtCuho
  | abort : FmCuho → PtCuho → PtCuho

/-- **Definition (Proof term).** The typing rules are var, `→I` and `→E`, the rules for products
and sums with `A ∧ B` for `A × B` and `A ∨ B` for `A + B`, and the rule `⊥E`: from `Γ ⊢ M : ⊥`
infer `Γ ⊢ abort_A M : A`. A proof term of `A` in the context `Γ` is a term `M` with
`Γ ⊢ M : A`.

In Lean: a context is a list of formulas, and the index `i` has the type at position `i`. -/
@[book "def:cuho-proof-term"]
inductive HasTypeCuho : List FmCuho → PtCuho → FmCuho → Prop
  | var {Γ i A} : Γ[i]? = some A → HasTypeCuho Γ (.var i) A
  | lam {Γ A B M} : HasTypeCuho (A :: Γ) M B → HasTypeCuho Γ (.lam A M) (.imp A B)
  | app {Γ A B M N} : HasTypeCuho Γ M (.imp A B) → HasTypeCuho Γ N A → HasTypeCuho Γ (.app M N) B
  | pair {Γ A B M N} : HasTypeCuho Γ M A → HasTypeCuho Γ N B →
      HasTypeCuho Γ (.pair M N) (.conj A B)
  | fst {Γ A B M} : HasTypeCuho Γ M (.conj A B) → HasTypeCuho Γ (.fst M) A
  | snd {Γ A B M} : HasTypeCuho Γ M (.conj A B) → HasTypeCuho Γ (.snd M) B
  | inl {Γ A B M} : HasTypeCuho Γ M A → HasTypeCuho Γ (.inl B M) (.disj A B)
  | inr {Γ A B M} : HasTypeCuho Γ M B → HasTypeCuho Γ (.inr A M) (.disj A B)
  | caseOf {Γ A B C M N₁ N₂} : HasTypeCuho Γ M (.disj A B) → HasTypeCuho (A :: Γ) N₁ C →
      HasTypeCuho (B :: Γ) N₂ C → HasTypeCuho Γ (.caseOf C M N₁ N₂) C
  | abort {Γ A M} : HasTypeCuho Γ M .bot → HasTypeCuho Γ (.abort A M) A

/-- Each proof term has at most one type in a given context. -/
theorem uniqueTypeCuho {Γ : List FmCuho} {M : PtCuho} {A A' : FmCuho} (h : HasTypeCuho Γ M A)
    (h' : HasTypeCuho Γ M A') : A = A' := by
  induction h generalizing A' with
  | var h =>
    cases h' with
    | var h' =>
      rw [h] at h'
      exact Option.some.inj h'
  | lam _ ih =>
    cases h' with
    | lam h' => rw [ih h']
  | app _ _ ih _ =>
    cases h' with
    | app h' _ =>
      cases ih h'
      rfl
  | pair _ _ ih1 ih2 =>
    cases h' with
    | pair h1 h2 => rw [ih1 h1, ih2 h2]
  | fst _ ih =>
    cases h' with
    | fst h' =>
      cases ih h'
      rfl
  | snd _ ih =>
    cases h' with
    | snd h' =>
      cases ih h'
      rfl
  | inl _ ih =>
    cases h' with
    | inl h' => rw [ih h']
  | inr _ ih =>
    cases h' with
    | inr h' => rw [ih h']
  | caseOf =>
    cases h'
    rfl
  | abort =>
    cases h'
    rfl

/-- The derivations of natural deduction whose open assumptions are labelled by the positions in
`Γ`: a leaf `hyp i` is an open assumption with the label `i`, and `→I` and `∨E` discharge the
label `0` of the longer list. -/
inductive DerivCuho : List FmCuho → FmCuho → Type
  | hyp {Γ A} (i : ℕ) : Γ[i]? = some A → DerivCuho Γ A
  | impI {Γ A B} : DerivCuho (A :: Γ) B → DerivCuho Γ (.imp A B)
  | impE {Γ A B} : DerivCuho Γ (.imp A B) → DerivCuho Γ A → DerivCuho Γ B
  | andI {Γ A B} : DerivCuho Γ A → DerivCuho Γ B → DerivCuho Γ (.conj A B)
  | andE1 {Γ A B} : DerivCuho Γ (.conj A B) → DerivCuho Γ A
  | andE2 {Γ A B} : DerivCuho Γ (.conj A B) → DerivCuho Γ B
  | orI1 {Γ A B} : DerivCuho Γ A → DerivCuho Γ (.disj A B)
  | orI2 {Γ A B} : DerivCuho Γ B → DerivCuho Γ (.disj A B)
  | orE {Γ A B C} : DerivCuho Γ (.disj A B) → DerivCuho (A :: Γ) C → DerivCuho (B :: Γ) C →
      DerivCuho Γ C
  | botE {Γ A} : DerivCuho Γ .bot → DerivCuho Γ A

/-- The proof term of a derivation, as in the algorithm of the book: each rule becomes the term
former of the same name. -/
def termOfDerivCuho : {Γ : List FmCuho} → {A : FmCuho} → DerivCuho Γ A → PtCuho
  | _, _, .hyp i _ => .var i
  | _, _, @DerivCuho.impI _ A _ d => .lam A (termOfDerivCuho d)
  | _, _, .impE d e => .app (termOfDerivCuho d) (termOfDerivCuho e)
  | _, _, .andI d e => .pair (termOfDerivCuho d) (termOfDerivCuho e)
  | _, _, .andE1 d => .fst (termOfDerivCuho d)
  | _, _, .andE2 d => .snd (termOfDerivCuho d)
  | _, _, @DerivCuho.orI1 _ _ B d => .inl B (termOfDerivCuho d)
  | _, _, @DerivCuho.orI2 _ A _ d => .inr A (termOfDerivCuho d)
  | _, _, @DerivCuho.orE _ _ _ C d e f =>
    .caseOf C (termOfDerivCuho d) (termOfDerivCuho e) (termOfDerivCuho f)
  | _, _, @DerivCuho.botE _ A d => .abort A (termOfDerivCuho d)

theorem termOfDerivCuho_hasType {Γ : List FmCuho} {A : FmCuho} (d : DerivCuho Γ A) :
    HasTypeCuho Γ (termOfDerivCuho d) A := by
  induction d with
  | hyp i h => exact .var h
  | impI _ ih => exact .lam ih
  | impE _ _ ih1 ih2 => exact .app ih1 ih2
  | andI _ _ ih1 ih2 => exact .pair ih1 ih2
  | andE1 _ ih => exact .fst ih
  | andE2 _ ih => exact .snd ih
  | orI1 _ ih => exact .inl ih
  | orI2 _ ih => exact .inr ih
  | orE _ _ _ ih1 ih2 ih3 => exact .caseOf ih1 ih2 ih3
  | botE _ ih => exact .abort ih

theorem exists_derivCuho {Γ : List FmCuho} {M : PtCuho} {A : FmCuho} (h : HasTypeCuho Γ M A) :
    ∃ d : DerivCuho Γ A, termOfDerivCuho d = M := by
  induction h with
  | var h => exact ⟨.hyp _ h, rfl⟩
  | lam _ ih =>
    obtain ⟨d, rfl⟩ := ih
    exact ⟨.impI d, rfl⟩
  | app _ _ ih1 ih2 =>
    obtain ⟨d, rfl⟩ := ih1
    obtain ⟨e, rfl⟩ := ih2
    exact ⟨.impE d e, rfl⟩
  | pair _ _ ih1 ih2 =>
    obtain ⟨d, rfl⟩ := ih1
    obtain ⟨e, rfl⟩ := ih2
    exact ⟨.andI d e, rfl⟩
  | fst _ ih =>
    obtain ⟨d, rfl⟩ := ih
    exact ⟨.andE1 d, rfl⟩
  | snd _ ih =>
    obtain ⟨d, rfl⟩ := ih
    exact ⟨.andE2 d, rfl⟩
  | inl _ ih =>
    obtain ⟨d, rfl⟩ := ih
    exact ⟨.orI1 d, rfl⟩
  | inr _ ih =>
    obtain ⟨d, rfl⟩ := ih
    exact ⟨.orI2 d, rfl⟩
  | caseOf _ _ _ ih1 ih2 ih3 =>
    obtain ⟨d, rfl⟩ := ih1
    obtain ⟨e, rfl⟩ := ih2
    obtain ⟨f, rfl⟩ := ih3
    exact ⟨.orE d e f, rfl⟩
  | abort _ ih =>
    obtain ⟨d, rfl⟩ := ih
    exact ⟨.botE d, rfl⟩

theorem termOfDerivCuho_injective {Γ : List FmCuho} {A : FmCuho} (d₁ d₂ : DerivCuho Γ A)
    (e : termOfDerivCuho d₁ = termOfDerivCuho d₂) : d₁ = d₂ := by
  induction d₁ with
  | hyp i h =>
    cases d₂ with
    | hyp i' h' =>
      simp only [termOfDerivCuho, PtCuho.var.injEq] at e
      subst e
      rfl
    | _ => simp [termOfDerivCuho] at e
  | impI d ih =>
    cases d₂ with
    | impI d' =>
      simp only [termOfDerivCuho, PtCuho.lam.injEq, true_and] at e
      rw [ih _ e]
    | _ => simp [termOfDerivCuho] at e
  | impE d f ihd ihf =>
    cases d₂ with
    | impE d' f' =>
      simp only [termOfDerivCuho, PtCuho.app.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have h2 := termOfDerivCuho_hasType d'
      rw [← e1] at h2
      cases uniqueTypeCuho (termOfDerivCuho_hasType d) h2
      rw [ihd _ e1, ihf _ e2]
    | _ => simp [termOfDerivCuho] at e
  | andI d f ihd ihf =>
    cases d₂ with
    | andI d' f' =>
      simp only [termOfDerivCuho, PtCuho.pair.injEq] at e
      rw [ihd _ e.1, ihf _ e.2]
    | _ => simp [termOfDerivCuho] at e
  | andE1 d ih =>
    cases d₂ with
    | andE1 d' =>
      simp only [termOfDerivCuho, PtCuho.fst.injEq] at e
      have h2 := termOfDerivCuho_hasType d'
      rw [← e] at h2
      cases uniqueTypeCuho (termOfDerivCuho_hasType d) h2
      rw [ih _ e]
    | _ => simp [termOfDerivCuho] at e
  | andE2 d ih =>
    cases d₂ with
    | andE2 d' =>
      simp only [termOfDerivCuho, PtCuho.snd.injEq] at e
      have h2 := termOfDerivCuho_hasType d'
      rw [← e] at h2
      cases uniqueTypeCuho (termOfDerivCuho_hasType d) h2
      rw [ih _ e]
    | _ => simp [termOfDerivCuho] at e
  | orI1 d ih =>
    cases d₂ with
    | orI1 d' =>
      simp only [termOfDerivCuho, PtCuho.inl.injEq, true_and] at e
      rw [ih _ e]
    | _ => simp [termOfDerivCuho] at e
  | orI2 d ih =>
    cases d₂ with
    | orI2 d' =>
      simp only [termOfDerivCuho, PtCuho.inr.injEq, true_and] at e
      rw [ih _ e]
    | _ => simp [termOfDerivCuho] at e
  | orE d f g ihd ihf ihg =>
    cases d₂ with
    | orE d' f' g' =>
      simp only [termOfDerivCuho, PtCuho.caseOf.injEq] at e
      obtain ⟨-, e1, e2, e3⟩ := e
      have h2 := termOfDerivCuho_hasType d'
      rw [← e1] at h2
      cases uniqueTypeCuho (termOfDerivCuho_hasType d) h2
      rw [ihd _ e1, ihf _ e2, ihg _ e3]
    | _ => simp [termOfDerivCuho] at e
  | botE d ih =>
    cases d₂ with
    | botE d' =>
      simp only [termOfDerivCuho, PtCuho.abort.injEq, true_and] at e
      rw [ih _ e]
    | _ => simp [termOfDerivCuho] at e

/-- **Proposition (Derivations and terms).**
1. If `D` is an intuitionistic derivation of `A`, then the algorithm gives a term `M` and a
context `Δ` with `Δ ⊢ M : A`, and the formulas of `Δ` are the formulas of the open assumptions
of `D`.
2. If `Δ ⊢ M : A`, then the map back gives an intuitionistic derivation of `A` whose open
assumptions have formulas in `Δ`.
3. The two maps are inverse to each other, up to the names of the bound variables and the
numbers of the labels.

In Lean: a derivation is `DerivCuho Δ A`, whose open assumptions are labelled by the positions
in `Δ`, and its term is `termOfDerivCuho`. With labels and variables both given by positions,
part 3 says that the map to terms is injective, and part 2 that it reaches every term of `A`
in `Δ`. -/
@[book "prop:cuho-proof-to-term"]
theorem proofToTermCuho (Δ : List FmCuho) (A : FmCuho) :
    (∀ d : DerivCuho Δ A, HasTypeCuho Δ (termOfDerivCuho d) A) ∧
    (∀ M, HasTypeCuho Δ M A → ∃ d : DerivCuho Δ A, termOfDerivCuho d = M) ∧
    Function.Injective (termOfDerivCuho (Γ := Δ) (A := A)) :=
  ⟨termOfDerivCuho_hasType, fun _ h => exists_derivCuho h,
    fun d₁ d₂ e => termOfDerivCuho_injective d₁ d₂ e⟩

theorem ndCuho_iff_exists_hasType {Γ : List FmCuho} {A : FmCuho} :
    NdCuho false Γ A ↔ ∃ M, HasTypeCuho Γ M A := by
  constructor
  · intro h
    induction h with
    | hyp h =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
      exact ⟨_, .var hi⟩
    | impI _ ih =>
      obtain ⟨M, hM⟩ := ih
      exact ⟨_, .lam hM⟩
    | impE _ _ ih1 ih2 =>
      obtain ⟨M, hM⟩ := ih1
      obtain ⟨N, hN⟩ := ih2
      exact ⟨_, .app hM hN⟩
    | andI _ _ ih1 ih2 =>
      obtain ⟨M, hM⟩ := ih1
      obtain ⟨N, hN⟩ := ih2
      exact ⟨_, .pair hM hN⟩
    | andE1 _ ih =>
      obtain ⟨M, hM⟩ := ih
      exact ⟨_, .fst hM⟩
    | andE2 _ ih =>
      obtain ⟨M, hM⟩ := ih
      exact ⟨_, .snd hM⟩
    | orI1 _ ih =>
      obtain ⟨M, hM⟩ := ih
      exact ⟨_, .inl hM⟩
    | orI2 _ ih =>
      obtain ⟨M, hM⟩ := ih
      exact ⟨_, .inr hM⟩
    | orE _ _ _ ih1 ih2 ih3 =>
      obtain ⟨M, hM⟩ := ih1
      obtain ⟨N₁, h₁⟩ := ih2
      obtain ⟨N₂, h₂⟩ := ih3
      exact ⟨_, .caseOf hM h₁ h₂⟩
    | botE _ ih =>
      obtain ⟨M, hM⟩ := ih
      exact ⟨_, .abort hM⟩
    | raa hc _ _ => exact absurd hc (by decide)
  · rintro ⟨M, h⟩
    induction h with
    | var h => exact .hyp (List.mem_iff_getElem?.2 ⟨_, h⟩)
    | lam _ ih => exact .impI ih
    | app _ _ ih1 ih2 => exact .impE ih1 ih2
    | pair _ _ ih1 ih2 => exact .andI ih1 ih2
    | fst _ ih => exact .andE1 ih
    | snd _ ih => exact .andE2 ih
    | inl _ ih => exact .orI1 ih
    | inr _ ih => exact .orI2 ih
    | caseOf _ _ _ ih1 ih2 ih3 => exact .orE ih1 ih2 ih3
    | abort _ ih => exact .botE ih

/-- **Theorem (Curry-Howard correspondence).** Let `Γ = B₁, …, B_k` be formulas. Then
`Γ ⊢ᵢ A` if and only if there is a proof term `M` with `x₁ : B₁, …, x_k : B_k ⊢ M : A`. In
particular `⊢ᵢ A` if and only if `A`, read as a type, has a closed term.

In Lean: the variable `x_i` is the index of `B_i` in the list `Γ`. -/
@[book "thm:cuho-curry-howard"]
theorem curryHowardCuho (Γ : List FmCuho) (A : FmCuho) :
    (NdCuho false Γ A ↔ ∃ M, HasTypeCuho Γ M A) ∧
      (NdCuho false [] A ↔ ∃ M, HasTypeCuho [] M A) :=
  ⟨ndCuho_iff_exists_hasType, ndCuho_iff_exists_hasType⟩

/-- The Lean terms of the book for `A ∨ B → B ∨ A`, `(A → B) ∧ (B → C) → A → C`, `A → ¬A → B`
and `¬¬(A ∨ ¬A)`, with `Or.elim`, `Or.inl`, `Or.inr`, the projections of `And` and `absurd`. -/
theorem leanTermsCuho (A B C : Prop) :
    (A ∨ B → B ∨ A) ∧ ((A → B) ∧ (B → C) → A → C) ∧ (A → ¬A → B) ∧ ¬¬(A ∨ ¬A) :=
  ⟨fun h => h.elim (fun a => Or.inr a) (fun b => Or.inl b), fun h a => h.2 (h.1 a),
    fun a na => absurd a na, fun k => k (Or.inr (fun a => k (Or.inl a)))⟩

/-! ### Kripke models -/

/-- **Definition (Kripke model).** A Kripke model is a triple `(W, ≤, V)` of a nonempty set `W`
of worlds, a partial order `≤` on `W`, and a map `V` that gives each world `w` a set `V(w)` of
variables, such that `w ≤ v` implies `V(w) ⊆ V(v)`. The model is finite if `W` is finite.

In Lean: the partial order is an instance on the type `W`, the variable `p_n` is the number `n`,
and a finite model is one with `Finite W`. -/
@[book "def:cuho-kripke"]
structure KripkeCuho (W : Type) [PartialOrder W] where
  nonempty : Nonempty W
  V : W → Set ℕ
  mono : ∀ {w v : W}, w ≤ v → V w ⊆ V v

variable {W : Type} [PartialOrder W]

/-- **Definition (Forcing).** In a Kripke model, `w ⊩ p` if `p ∈ V(w)`; `w ⊩ ⊥` never;
`w ⊩ A ∧ B` if `w ⊩ A` and `w ⊩ B`; `w ⊩ A ∨ B` if `w ⊩ A` or `w ⊩ B`; and `w ⊩ A → B` if
`v ⊩ B` for every `v ≥ w` with `v ⊩ A`. -/
@[book "def:cuho-forcing"]
def forcesCuho (K : KripkeCuho W) : W → FmCuho → Prop
  | w, .atom n => n ∈ K.V w
  | _, .bot => False
  | w, .conj A B => forcesCuho K w A ∧ forcesCuho K w B
  | w, .disj A B => forcesCuho K w A ∨ forcesCuho K w B
  | w, .imp A B => ∀ v, w ≤ v → forcesCuho K v A → forcesCuho K v B

/-- **Lemma (Persistence).** If `w ⊩ A` and `w ≤ v`, then `v ⊩ A`. -/
@[book "lem:cuho-persistence"]
theorem persistenceCuho (K : KripkeCuho W) (A : FmCuho) {w v : W} (hwv : w ≤ v)
    (h : forcesCuho K w A) : forcesCuho K v A := by
  induction A generalizing w v with
  | atom n =>
    simp only [forcesCuho] at h ⊢
    exact K.mono hwv h
  | bot =>
    simp only [forcesCuho] at h
  | conj A B ihA ihB =>
    simp only [forcesCuho] at h ⊢
    obtain ⟨h1, h2⟩ := h
    exact ⟨ihA hwv h1, ihB hwv h2⟩
  | disj A B ihA ihB =>
    simp only [forcesCuho] at h ⊢
    rcases h with h | h
    · exact Or.inl (ihA hwv h)
    · exact Or.inr (ihB hwv h)
  | imp A B _ _ =>
    simp only [forcesCuho] at h ⊢
    exact fun u hvu hu => h u (hwv.trans hvu) hu

theorem forcesCuho_cons {K : KripkeCuho W} {w : W} {Γ : List FmCuho} {A : FmCuho}
    (hA : forcesCuho K w A) (hΓ : ∀ B ∈ Γ, forcesCuho K w B) :
    ∀ B ∈ A :: Γ, forcesCuho K w B := by
  intro B hB
  rcases List.mem_cons.1 hB with rfl | hB
  · exact hA
  · exact hΓ B hB

/-- **Proposition (Kripke soundness).** If `Γ ⊢ᵢ A`, then every world of every Kripke model that
forces all the formulas of `Γ` forces `A`. -/
@[book "prop:cuho-kripke-sound"]
theorem kripkeSoundCuho {Γ : List FmCuho} {A : FmCuho} (h : NdCuho false Γ A)
    (K : KripkeCuho W) (w : W) (hΓ : ∀ B ∈ Γ, forcesCuho K w B) : forcesCuho K w A := by
  induction h generalizing w with
  | hyp h => exact hΓ _ h
  | impI _ ih =>
    simp only [forcesCuho]
    intro v hwv hv
    exact ih v (forcesCuho_cons hv fun B hB => persistenceCuho K B hwv (hΓ B hB))
  | impE _ _ ih1 ih2 =>
    have h1 := ih1 w hΓ
    simp only [forcesCuho] at h1
    exact h1 w le_rfl (ih2 w hΓ)
  | andI _ _ ih1 ih2 =>
    simp only [forcesCuho]
    exact ⟨ih1 w hΓ, ih2 w hΓ⟩
  | andE1 _ ih =>
    have h1 := ih w hΓ
    simp only [forcesCuho] at h1
    exact h1.1
  | andE2 _ ih =>
    have h1 := ih w hΓ
    simp only [forcesCuho] at h1
    exact h1.2
  | orI1 _ ih =>
    simp only [forcesCuho]
    exact Or.inl (ih w hΓ)
  | orI2 _ ih =>
    simp only [forcesCuho]
    exact Or.inr (ih w hΓ)
  | orE _ _ _ ih1 ih2 ih3 =>
    have h1 := ih1 w hΓ
    simp only [forcesCuho] at h1
    rcases h1 with h1 | h1
    · exact ih2 w (forcesCuho_cons h1 hΓ)
    · exact ih3 w (forcesCuho_cons h1 hΓ)
  | botE _ ih =>
    have h1 := ih w hΓ
    simp only [forcesCuho] at h1
  | raa hc _ _ => cases hc

/-- The Kripke model with the two worlds `false ≤ true`, where only `p` holds, and only at
`true`. -/
def kripkeTwoCuho (p : ℕ) : KripkeCuho Bool where
  nonempty := ⟨false⟩
  V b := {n | b = true ∧ n = p}
  mono := by
    intro w v hwv n hn
    simp only [Set.mem_ofPred_eq] at hn ⊢
    obtain ⟨rfl, rfl⟩ := hn
    refine ⟨?_, rfl⟩
    cases v
    · exact absurd hwv (by decide)
    · rfl

/-- **Proposition (Consistency).** There is no closed proof term of type `⊥`. Hence `⊬ᵢ ⊥`.

In Lean: the proof uses Kripke soundness instead of normal forms. -/
@[book "prop:cuho-consistency"]
theorem consistencyCuho : ¬ (∃ M, HasTypeCuho [] M .bot) ∧ ¬ NdCuho false [] .bot := by
  have h2 : ¬ NdCuho false [] .bot := fun h => by
    have h1 := kripkeSoundCuho h (kripkeTwoCuho 0) false (by simp)
    simp only [forcesCuho] at h1
  exact ⟨fun hM => h2 (ndCuho_iff_exists_hasType.2 hM), h2⟩

theorem not_forces_peirceCuho {p q : ℕ} (hpq : p ≠ q) :
    ¬ forcesCuho (kripkeTwoCuho p) false
      (.imp (.imp (.imp (.atom p) (.atom q)) (.atom p)) (.atom p)) := by
  intro h
  have hp : ¬ forcesCuho (kripkeTwoCuho p) false (.atom p) := by
    simp [forcesCuho, kripkeTwoCuho]
  simp only [forcesCuho] at h hp
  apply hp
  refine h false le_rfl ?_
  intro u _ hu
  cases u
  · exfalso
    have h1 := hu true (by decide) (by simp [kripkeTwoCuho])
    simp [kripkeTwoCuho, Ne.symm hpq] at h1
  · simp [kripkeTwoCuho]

/-- **Proposition (Peirce's law).** For distinct variables `p` and `q`, the formula
`((p → q) → p) → p` has no closed proof term. Hence it is not derivable in intuitionistic
logic.

In Lean: the proof uses Kripke soundness, with a model of two worlds, instead of normal forms. -/
@[book "prop:cuho-peirce"]
theorem peirceCuho {p q : ℕ} (hpq : p ≠ q) :
    ¬ (∃ M, HasTypeCuho [] M (.imp (.imp (.imp (.atom p) (.atom q)) (.atom p)) (.atom p))) ∧
      ¬ NdCuho false [] (.imp (.imp (.imp (.atom p) (.atom q)) (.atom p)) (.atom p)) := by
  have h2 : ¬ NdCuho false [] (.imp (.imp (.imp (.atom p) (.atom q)) (.atom p)) (.atom p)) :=
    fun h => not_forces_peirceCuho hpq (kripkeSoundCuho h (kripkeTwoCuho p) false (by simp))
  exact ⟨fun hM => h2 (ndCuho_iff_exists_hasType.2 hM), h2⟩

/-! ### The negative translation -/

/-- **Definition (Negative translation).** The Gödel-Gentzen translation `A ↦ Aᴺ` is given by
`pᴺ = ¬¬p`, `⊥ᴺ = ⊥`, `(A ∧ B)ᴺ = Aᴺ ∧ Bᴺ`, `(A → B)ᴺ = Aᴺ → Bᴺ` and
`(A ∨ B)ᴺ = ¬(¬Aᴺ ∧ ¬Bᴺ)`. -/
@[book "def:cuho-negative"]
def negTrCuho : FmCuho → FmCuho
  | .atom n => negCuho (negCuho (.atom n))
  | .bot => .bot
  | .conj A B => .conj (negTrCuho A) (negTrCuho B)
  | .disj A B => negCuho (.conj (negCuho (negTrCuho A)) (negCuho (negTrCuho B)))
  | .imp A B => .imp (negTrCuho A) (negTrCuho B)

theorem subset_cons2_cuho {a b : FmCuho} {l : List FmCuho} : a :: l ⊆ a :: b :: l := by
  intro x hx
  simp only [List.mem_cons] at hx ⊢
  tauto

namespace NdCuho

variable {cl : Bool}

theorem nnn {Γ : List FmCuho} {C : FmCuho} (h : NdCuho cl Γ (negCuho (negCuho (negCuho C)))) :
    NdCuho cl Γ (negCuho C) :=
  .impI (.impE h.weak (.impI (.impE hyp0 hyp1)))

theorem nn_andE1 {Γ : List FmCuho} {X Y : FmCuho}
    (h : NdCuho cl Γ (negCuho (negCuho (.conj X Y)))) : NdCuho cl Γ (negCuho (negCuho X)) :=
  .impI (.impE h.weak (.impI (.impE hyp1 (.andE1 hyp0))))

theorem nn_andE2 {Γ : List FmCuho} {X Y : FmCuho}
    (h : NdCuho cl Γ (negCuho (negCuho (.conj X Y)))) : NdCuho cl Γ (negCuho (negCuho Y)) :=
  .impI (.impE h.weak (.impI (.impE hyp1 (.andE2 hyp0))))

theorem nn_imp {Γ : List FmCuho} {X Y : FmCuho}
    (h : NdCuho cl Γ (negCuho (negCuho (.imp X Y)))) : NdCuho cl (X :: Γ) (negCuho (negCuho Y)) :=
  .impI (.impE (h.weak.weak) (.impI (.impE hyp1 (.impE hyp0 hyp2))))

end NdCuho

theorem stableCuho_aux {cl : Bool} (A : FmCuho) : ∀ {Γ : List FmCuho},
    NdCuho cl Γ (negCuho (negCuho (negTrCuho A))) → NdCuho cl Γ (negTrCuho A) := by
  induction A with
  | atom n => exact fun h => NdCuho.nnn h
  | bot => exact fun h => .impE h (.impI NdCuho.hyp0)
  | conj A B ihA ihB =>
    exact fun h => .andI (ihA (NdCuho.nn_andE1 h)) (ihB (NdCuho.nn_andE2 h))
  | disj A B _ _ => exact fun h => NdCuho.nnn h
  | imp A B _ ihB => exact fun h => .impI (ihB (NdCuho.nn_imp h))

/-- **Lemma (Stability).** For every formula `A`, the translation `Aᴺ` is stable:
`⊢ᵢ ¬¬Aᴺ → Aᴺ`. -/
@[book "lem:cuho-stable"]
theorem stableCuho (A : FmCuho) :
    NdCuho false [] (.imp (negCuho (negCuho (negTrCuho A))) (negTrCuho A)) :=
  .impI (stableCuho_aux A NdCuho.hyp0)

theorem negTrCuho_of_cl {Γ : List FmCuho} {A : FmCuho} (h : NdCuho true Γ A) :
    NdCuho false (Γ.map negTrCuho) (negTrCuho A) := by
  induction h with
  | hyp h => exact .hyp (List.mem_map.2 ⟨_, h, rfl⟩)
  | impI _ ih => exact .impI ih
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | andI _ _ ih1 ih2 => exact .andI ih1 ih2
  | andE1 _ ih => exact .andE1 ih
  | andE2 _ ih => exact .andE2 ih
  | orI1 _ ih => exact .impI (.impE (.andE1 NdCuho.hyp0) ih.weak)
  | orI2 _ ih => exact .impI (.impE (.andE2 NdCuho.hyp0) ih.weak)
  | @orE Γ A B C _ _ _ ih1 ih2 ih3 =>
    refine stableCuho_aux C (.impI (.impE ih1.weak (.andI (.impI ?_) (.impI ?_))))
    · exact .impE NdCuho.hyp1 (ih2.mono subset_cons2_cuho)
    · exact .impE NdCuho.hyp1 (ih3.mono subset_cons2_cuho)
  | botE _ ih => exact .botE ih
  | @raa Γ A _ _ ih => exact stableCuho_aux A (.impI ih)

theorem negTrCuho_equiv (A : FmCuho) : ∀ {Γ : List FmCuho},
    (NdCuho true Γ A → NdCuho true Γ (negTrCuho A)) ∧
      (NdCuho true Γ (negTrCuho A) → NdCuho true Γ A) := by
  induction A with
  | atom n =>
    intro Γ
    exact ⟨fun h => .impI (.impE NdCuho.hyp0 h.weak),
      fun h => .raa rfl (.impE h.weak NdCuho.hyp0)⟩
  | bot =>
    intro Γ
    exact ⟨id, id⟩
  | conj A B ihA ihB =>
    intro Γ
    exact ⟨fun h => .andI (ihA.1 (.andE1 h)) (ihB.1 (.andE2 h)),
      fun h => .andI (ihA.2 (.andE1 h)) (ihB.2 (.andE2 h))⟩
  | disj A B ihA ihB =>
    intro Γ
    refine ⟨fun h => .impI (.orE h.weak ?_ ?_), fun h => .raa rfl (.impE h.weak (.andI ?_ ?_))⟩
    · exact .impE (.andE1 NdCuho.hyp1) (ihA.1 NdCuho.hyp0)
    · exact .impE (.andE2 NdCuho.hyp1) (ihB.1 NdCuho.hyp0)
    · exact .impI (.impE NdCuho.hyp1 (.orI1 (ihA.2 NdCuho.hyp0)))
    · exact .impI (.impE NdCuho.hyp1 (.orI2 (ihB.2 NdCuho.hyp0)))
  | imp A B ihA ihB =>
    intro Γ
    exact ⟨fun h => .impI (ihB.1 (.impE h.weak (ihA.2 NdCuho.hyp0))),
      fun h => .impI (ihB.2 (.impE h.weak (ihA.1 NdCuho.hyp0)))⟩

/-- **Proposition (Double negation translation).** For all `Γ` and `A`, `Γ ⊢ A` in classical
logic if and only if `Γᴺ ⊢ᵢ Aᴺ`, where `Γᴺ` is the translation of each formula of `Γ`. -/
@[book "prop:cuho-double-negation"]
theorem doubleNegationCuho (Γ : List FmCuho) (A : FmCuho) :
    NdCuho true Γ A ↔ NdCuho false (Γ.map negTrCuho) (negTrCuho A) := by
  refine ⟨negTrCuho_of_cl, fun h => (negTrCuho_equiv A).2 ?_⟩
  refine (NdCuho.toCl (cl := true) h).subst fun D hD => ?_
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hD
  exact (negTrCuho_equiv B).1 (.hyp hB)

/-! ### Renamings and substitutions of proof terms -/

/-- The simultaneous renaming of the free indices of a proof term by `ρ`. -/
def renCuho (ρ : ℕ → ℕ) : PtCuho → PtCuho
  | .var i => .var (ρ i)
  | .lam A M => .lam A (renCuho (upRenUlc ρ) M)
  | .app M N => .app (renCuho ρ M) (renCuho ρ N)
  | .pair M N => .pair (renCuho ρ M) (renCuho ρ N)
  | .fst M => .fst (renCuho ρ M)
  | .snd M => .snd (renCuho ρ M)
  | .inl B M => .inl B (renCuho ρ M)
  | .inr A M => .inr A (renCuho ρ M)
  | .caseOf C M N₁ N₂ =>
    .caseOf C (renCuho ρ M) (renCuho (upRenUlc ρ) N₁) (renCuho (upRenUlc ρ) N₂)
  | .abort A M => .abort A (renCuho ρ M)

/-- A substitution of proof terms for indices, moved under one binder. -/
def upCuho (σ : ℕ → PtCuho) : ℕ → PtCuho
  | 0 => .var 0
  | i + 1 => renCuho Nat.succ (σ i)

/-- The simultaneous substitution of `σ i` for each free index `i` of a proof term. -/
def sbCuho (σ : ℕ → PtCuho) : PtCuho → PtCuho
  | .var i => σ i
  | .lam A M => .lam A (sbCuho (upCuho σ) M)
  | .app M N => .app (sbCuho σ M) (sbCuho σ N)
  | .pair M N => .pair (sbCuho σ M) (sbCuho σ N)
  | .fst M => .fst (sbCuho σ M)
  | .snd M => .snd (sbCuho σ M)
  | .inl B M => .inl B (sbCuho σ M)
  | .inr A M => .inr A (sbCuho σ M)
  | .caseOf C M N₁ N₂ =>
    .caseOf C (sbCuho σ M) (sbCuho (upCuho σ) N₁) (sbCuho (upCuho σ) N₂)
  | .abort A M => .abort A (sbCuho σ M)

/-- The substitution that sends `0` to `N` and `i + 1` to `σ i`. -/
def consCuho (N : PtCuho) (σ : ℕ → PtCuho) : ℕ → PtCuho
  | 0 => N
  | i + 1 => σ i

theorem upRenUlc_comp_cuho (ρ τ : ℕ → ℕ) : upRenUlc ρ ∘ upRenUlc τ = upRenUlc (ρ ∘ τ) := by
  funext i
  cases i <;> rfl

theorem renCuho_renCuho (ρ τ : ℕ → ℕ) (M : PtCuho) :
    renCuho ρ (renCuho τ M) = renCuho (ρ ∘ τ) M := by
  induction M generalizing ρ τ <;>
    simp only [renCuho, upRenUlc_comp_cuho, Function.comp_apply, *]

theorem upCuho_comp_upRenUlc (σ : ℕ → PtCuho) (ρ : ℕ → ℕ) :
    upCuho σ ∘ upRenUlc ρ = upCuho (σ ∘ ρ) := by
  funext i
  cases i <;> rfl

theorem sbCuho_renCuho (σ : ℕ → PtCuho) (ρ : ℕ → ℕ) (M : PtCuho) :
    sbCuho σ (renCuho ρ M) = sbCuho (σ ∘ ρ) M := by
  induction M generalizing σ ρ <;>
    simp only [renCuho, sbCuho, upCuho_comp_upRenUlc, Function.comp_apply, *]

theorem renCuho_upCuho (ρ : ℕ → ℕ) (σ : ℕ → PtCuho) :
    renCuho (upRenUlc ρ) ∘ upCuho σ = upCuho (renCuho ρ ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change renCuho (upRenUlc ρ) (renCuho Nat.succ (σ i)) = renCuho Nat.succ (renCuho ρ (σ i))
    exact (renCuho_renCuho _ _ _).trans (renCuho_renCuho Nat.succ ρ (σ i)).symm

theorem renCuho_sbCuho (ρ : ℕ → ℕ) (σ : ℕ → PtCuho) (M : PtCuho) :
    renCuho ρ (sbCuho σ M) = sbCuho (renCuho ρ ∘ σ) M := by
  induction M generalizing ρ σ <;>
    simp only [renCuho, sbCuho, renCuho_upCuho, Function.comp_apply, *]

theorem sbCuho_upCuho (τ σ : ℕ → PtCuho) :
    sbCuho (upCuho τ) ∘ upCuho σ = upCuho (sbCuho τ ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (sbCuho_renCuho _ _ _).trans (renCuho_sbCuho _ _ _).symm

theorem sbCuho_sbCuho (τ σ : ℕ → PtCuho) (M : PtCuho) :
    sbCuho τ (sbCuho σ M) = sbCuho (sbCuho τ ∘ σ) M := by
  induction M generalizing τ σ <;> simp only [sbCuho, sbCuho_upCuho, Function.comp_apply, *]

theorem upCuho_var : upCuho PtCuho.var = PtCuho.var := by
  funext i
  cases i <;> rfl

theorem sbCuho_var (M : PtCuho) : sbCuho PtCuho.var M = M := by
  induction M <;> simp only [sbCuho, upCuho_var, *]

theorem sbCuho_cons_renCuho (N : PtCuho) (σ : ℕ → PtCuho) (M : PtCuho) :
    sbCuho (consCuho N σ) (renCuho Nat.succ M) = sbCuho σ M :=
  sbCuho_renCuho _ _ _

theorem sbCuho_beta (τ : ℕ → PtCuho) (M N : PtCuho) :
    sbCuho τ (sbCuho (consCuho N PtCuho.var) M) =
      sbCuho (consCuho (sbCuho τ N) PtCuho.var) (sbCuho (upCuho τ) M) := by
  rw [sbCuho_sbCuho, sbCuho_sbCuho]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (sbCuho_var _).symm.trans (sbCuho_cons_renCuho _ _ _).symm

theorem sbCuho_upCuho_renCuho_succ (σ : ℕ → PtCuho) (N : PtCuho) :
    sbCuho (upCuho σ) (renCuho Nat.succ N) = renCuho Nat.succ (sbCuho σ N) := by
  rw [sbCuho_renCuho, renCuho_sbCuho]
  rfl

theorem sbCuho_upCuho_upCuho_renCuho (σ : ℕ → PtCuho) (P : PtCuho) :
    sbCuho (upCuho (upCuho σ)) (renCuho (upRenUlc Nat.succ) P) =
      renCuho (upRenUlc Nat.succ) (sbCuho (upCuho σ) P) := by
  rw [sbCuho_renCuho, renCuho_sbCuho, upCuho_comp_upRenUlc, renCuho_upCuho]
  rfl

/-! ### Detours and normalization -/

/-- **Definition (Detour).** A detour is one of the following.
1. An elimination applied to the result of an introduction: `(λx:A.M) N ⇝ M[x := N]`,
`fst ⟨M, N⟩ ⇝ M`, `snd ⟨M, N⟩ ⇝ N`, `case inl_B M of inl x ⇒ N₁ | inr y ⇒ N₂ ⇝ N₁[x := M]`,
and `case inr_A M of inl x ⇒ N₁ | inr y ⇒ N₂ ⇝ N₂[y := M]`.
2. An elimination applied to an `abort`: `E[abort_B M] ⇝ abort_C M`, where `C` is the type of
`E[abort_B M]`.
3. An elimination applied to a `case`: `E[case M of inl x ⇒ N₁ | inr y ⇒ N₂]` reduces to
`case M of inl x ⇒ E[N₁] | inr y ⇒ E[N₂]`, after renaming the bound variables apart.

In Lean: the eliminations `E` are the application to a term, `fst`, `snd`, `case` and `abort`;
the type `C` of a reduct is read from the annotations of `abort` and `case`, and renaming apart
is a shift of the indices. -/
@[book "def:cuho-detour"]
inductive DetourCuho : PtCuho → PtCuho → Prop
  | beta (A : FmCuho) (M N : PtCuho) :
      DetourCuho (.app (.lam A M) N) (sbCuho (consCuho N .var) M)
  | fstPair (M N : PtCuho) : DetourCuho (.fst (.pair M N)) M
  | sndPair (M N : PtCuho) : DetourCuho (.snd (.pair M N)) N
  | caseInl (B C : FmCuho) (M N₁ N₂ : PtCuho) :
      DetourCuho (.caseOf C (.inl B M) N₁ N₂) (sbCuho (consCuho M .var) N₁)
  | caseInr (A C : FmCuho) (M N₁ N₂ : PtCuho) :
      DetourCuho (.caseOf C (.inr A M) N₁ N₂) (sbCuho (consCuho M .var) N₂)
  | appAbort (A B : FmCuho) (M N : PtCuho) :
      DetourCuho (.app (.abort (.imp A B) M) N) (.abort B M)
  | fstAbort (A B : FmCuho) (M : PtCuho) : DetourCuho (.fst (.abort (.conj A B) M)) (.abort A M)
  | sndAbort (A B : FmCuho) (M : PtCuho) : DetourCuho (.snd (.abort (.conj A B) M)) (.abort B M)
  | caseAbort (A B C : FmCuho) (M N₁ N₂ : PtCuho) :
      DetourCuho (.caseOf C (.abort (.disj A B) M) N₁ N₂) (.abort C M)
  | abortAbort (C : FmCuho) (M : PtCuho) : DetourCuho (.abort C (.abort .bot M)) (.abort C M)
  | appCase (A B : FmCuho) (M N₁ N₂ N : PtCuho) :
      DetourCuho (.app (.caseOf (.imp A B) M N₁ N₂) N)
        (.caseOf B M (.app N₁ (renCuho Nat.succ N)) (.app N₂ (renCuho Nat.succ N)))
  | fstCase (A B : FmCuho) (M N₁ N₂ : PtCuho) :
      DetourCuho (.fst (.caseOf (.conj A B) M N₁ N₂)) (.caseOf A M (.fst N₁) (.fst N₂))
  | sndCase (A B : FmCuho) (M N₁ N₂ : PtCuho) :
      DetourCuho (.snd (.caseOf (.conj A B) M N₁ N₂)) (.caseOf B M (.snd N₁) (.snd N₂))
  | caseCase (A B C : FmCuho) (M N₁ N₂ P₁ P₂ : PtCuho) :
      DetourCuho (.caseOf C (.caseOf (.disj A B) M N₁ N₂) P₁ P₂)
        (.caseOf C M
          (.caseOf C N₁ (renCuho (upRenUlc Nat.succ) P₁) (renCuho (upRenUlc Nat.succ) P₂))
          (.caseOf C N₂ (renCuho (upRenUlc Nat.succ) P₁) (renCuho (upRenUlc Nat.succ) P₂)))
  | abortCase (C : FmCuho) (M N₁ N₂ : PtCuho) :
      DetourCuho (.abort C (.caseOf .bot M N₁ N₂)) (.caseOf C M (.abort C N₁) (.abort C N₂))

/-- **Definition (Detour).** A reduction step replaces one detour, anywhere in a term, by its
reduct. -/
@[book "def:cuho-detour"]
inductive StepCuho : PtCuho → PtCuho → Prop
  | root {M M' : PtCuho} : DetourCuho M M' → StepCuho M M'
  | lam (A : FmCuho) {M M' : PtCuho} : StepCuho M M' → StepCuho (.lam A M) (.lam A M')
  | appL {M M' : PtCuho} (N : PtCuho) : StepCuho M M' → StepCuho (.app M N) (.app M' N)
  | appR (M : PtCuho) {N N' : PtCuho} : StepCuho N N' → StepCuho (.app M N) (.app M N')
  | pairL {M M' : PtCuho} (N : PtCuho) : StepCuho M M' → StepCuho (.pair M N) (.pair M' N)
  | pairR (M : PtCuho) {N N' : PtCuho} : StepCuho N N' → StepCuho (.pair M N) (.pair M N')
  | fst {M M' : PtCuho} : StepCuho M M' → StepCuho (.fst M) (.fst M')
  | snd {M M' : PtCuho} : StepCuho M M' → StepCuho (.snd M) (.snd M')
  | inl (B : FmCuho) {M M' : PtCuho} : StepCuho M M' → StepCuho (.inl B M) (.inl B M')
  | inr (A : FmCuho) {M M' : PtCuho} : StepCuho M M' → StepCuho (.inr A M) (.inr A M')
  | caseM (C : FmCuho) {M M' : PtCuho} (N₁ N₂ : PtCuho) :
      StepCuho M M' → StepCuho (.caseOf C M N₁ N₂) (.caseOf C M' N₁ N₂)
  | case1 (C : FmCuho) (M : PtCuho) {N₁ N₁' : PtCuho} (N₂ : PtCuho) :
      StepCuho N₁ N₁' → StepCuho (.caseOf C M N₁ N₂) (.caseOf C M N₁' N₂)
  | case2 (C : FmCuho) (M N₁ : PtCuho) {N₂ N₂' : PtCuho} :
      StepCuho N₂ N₂' → StepCuho (.caseOf C M N₁ N₂) (.caseOf C M N₁ N₂')
  | abort (A : FmCuho) {M M' : PtCuho} : StepCuho M M' → StepCuho (.abort A M) (.abort A M')

/-- **Definition (Detour).** A proof term is normal if it contains no detour. -/
@[book "def:cuho-detour"]
def NormalCuho (M : PtCuho) : Prop :=
  ∀ N, ¬ StepCuho M N

/-- A proof term is strongly normalizing if there is no infinite sequence of steps from it. -/
def SNCuho (M : PtCuho) : Prop :=
  ¬ ∃ f : ℕ → PtCuho, f 0 = M ∧ ∀ n, StepCuho (f n) (f (n + 1))

theorem snCuho_of_acc {M : PtCuho} (h : Acc (flip StepCuho) M) : SNCuho M := by
  induction h with
  | intro M _ ih =>
    rintro ⟨f, h0, hf⟩
    subst h0
    exact ih (f 1) (hf 0) ⟨fun n => f (n + 1), rfl, fun n => hf (n + 1)⟩

theorem acc_of_snCuho {M : PtCuho} (h : SNCuho M) : Acc (flip StepCuho) M := by
  by_contra hM
  have step : ∀ a : {a : PtCuho // ¬ Acc (flip StepCuho) a},
      ∃ b : {a : PtCuho // ¬ Acc (flip StepCuho) a}, StepCuho a.1 b.1 := by
    rintro ⟨a, ha⟩
    by_contra hb
    exact ha (Acc.intro a fun b hab => by_contra fun hb' => hb ⟨⟨b, hb'⟩, hab⟩)
  choose next hnext using step
  refine h ⟨fun n => (next^[n] ⟨M, hM⟩).1, rfl, fun n => ?_⟩
  change StepCuho (next^[n] ⟨M, hM⟩).1 (next^[n + 1] ⟨M, hM⟩).1
  rw [Function.iterate_succ_apply']
  exact hnext _

theorem detourCuho_sbCuho {P P' : PtCuho} (h : DetourCuho P P') (σ : ℕ → PtCuho) :
    DetourCuho (sbCuho σ P) (sbCuho σ P') := by
  cases h with
  | beta A M N =>
    rw [sbCuho_beta]
    exact .beta _ _ _
  | caseInl B C M N₁ N₂ =>
    rw [sbCuho_beta]
    exact .caseInl _ _ _ _ _
  | caseInr A C M N₁ N₂ =>
    rw [sbCuho_beta]
    exact .caseInr _ _ _ _ _
  | appCase A B M N₁ N₂ N =>
    simp only [sbCuho, sbCuho_upCuho_renCuho_succ]
    exact .appCase _ _ _ _ _ _
  | caseCase A B C M N₁ N₂ P₁ P₂ =>
    simp only [sbCuho, sbCuho_upCuho_upCuho_renCuho]
    exact .caseCase _ _ _ _ _ _ _ _
  | _ => constructor

theorem stepCuho_sbCuho {P P' : PtCuho} (h : StepCuho P P') (σ : ℕ → PtCuho) :
    StepCuho (sbCuho σ P) (sbCuho σ P') := by
  induction h generalizing σ with
  | root h => exact .root (detourCuho_sbCuho h σ)
  | lam A _ ih => exact .lam A (ih _)
  | appL N _ ih => exact .appL _ (ih σ)
  | appR M _ ih => exact .appR _ (ih σ)
  | pairL N _ ih => exact .pairL _ (ih σ)
  | pairR M _ ih => exact .pairR _ (ih σ)
  | fst _ ih => exact .fst (ih σ)
  | snd _ ih => exact .snd (ih σ)
  | inl B _ ih => exact .inl B (ih σ)
  | inr A _ ih => exact .inr A (ih σ)
  | caseM C N₁ N₂ _ ih => exact .caseM C _ _ (ih σ)
  | case1 C M N₂ _ ih => exact .case1 C _ _ (ih _)
  | case2 C M N₁ _ ih => exact .case2 C _ _ (ih _)
  | abort A _ ih => exact .abort A (ih σ)

theorem not_stepCuho_var (i : ℕ) (M : PtCuho) : ¬ StepCuho (.var i) M := by
  intro h
  cases h with
  | root hd => cases hd

/-- If `f` keeps steps, then a strongly normalizing `f M` has a strongly normalizing `M`. -/
theorem acc_of_acc_map_cuho (f : PtCuho → PtCuho)
    (hf : ∀ M M', StepCuho M M' → StepCuho (f M) (f M')) :
    ∀ Q, Acc (flip StepCuho) Q → ∀ M, f M = Q → Acc (flip StepCuho) M := by
  intro Q hQ
  induction hQ with
  | intro Q _ ih =>
    intro M e
    subst e
    exact Acc.intro M fun M' hs => ih _ (hf M M' hs) M' rfl

/-- The proof terms without `inl`, `inr` and `case`: the terms of the fragment without `∨`. -/
def NoOrCuho : PtCuho → Prop
  | .var _ => True
  | .lam _ M => NoOrCuho M
  | .app M N => NoOrCuho M ∧ NoOrCuho N
  | .pair M N => NoOrCuho M ∧ NoOrCuho N
  | .fst M => NoOrCuho M
  | .snd M => NoOrCuho M
  | .inl _ _ => False
  | .inr _ _ => False
  | .caseOf _ _ _ _ => False
  | .abort _ M => NoOrCuho M

theorem noOrCuho_renCuho (ρ : ℕ → ℕ) (M : PtCuho) :
    NoOrCuho M → NoOrCuho (renCuho ρ M) := by
  induction M generalizing ρ with
  | var => exact fun _ => trivial
  | lam _ _ ih | abort _ _ ih =>
    intro h
    simp only [renCuho, NoOrCuho] at h ⊢
    exact ih _ h
  | fst _ ih | snd _ ih =>
    intro h
    simp only [renCuho, NoOrCuho] at h ⊢
    exact ih _ h
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 =>
    intro h
    simp only [renCuho, NoOrCuho] at h ⊢
    exact ⟨ih1 _ h.1, ih2 _ h.2⟩
  | inl | inr | caseOf =>
    intro h
    simp only [NoOrCuho] at h

theorem noOrCuho_upCuho {σ : ℕ → PtCuho} (hσ : ∀ i, NoOrCuho (σ i)) :
    ∀ i, NoOrCuho (upCuho σ i)
  | 0 => trivial
  | i + 1 => noOrCuho_renCuho _ _ (hσ i)

theorem noOrCuho_consCuho {N : PtCuho} (hN : NoOrCuho N) :
    ∀ i, NoOrCuho (consCuho N PtCuho.var i)
  | 0 => hN
  | _ + 1 => trivial

theorem noOrCuho_sbCuho {σ : ℕ → PtCuho} (hσ : ∀ i, NoOrCuho (σ i)) (M : PtCuho) :
    NoOrCuho M → NoOrCuho (sbCuho σ M) := by
  induction M generalizing σ with
  | var i => exact fun _ => hσ i
  | lam _ _ ih =>
    intro h
    simp only [sbCuho, NoOrCuho] at h ⊢
    exact ih (noOrCuho_upCuho hσ) h
  | abort _ _ ih =>
    intro h
    simp only [sbCuho, NoOrCuho] at h ⊢
    exact ih hσ h
  | fst _ ih | snd _ ih =>
    intro h
    simp only [sbCuho, NoOrCuho] at h ⊢
    exact ih hσ h
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 =>
    intro h
    simp only [sbCuho, NoOrCuho] at h ⊢
    exact ⟨ih1 hσ h.1, ih2 hσ h.2⟩
  | inl | inr | caseOf =>
    intro h
    simp only [NoOrCuho] at h

theorem noOrCuho_detour {M M' : PtCuho} (h : NoOrCuho M) (hd : DetourCuho M M') :
    NoOrCuho M' := by
  cases hd with
  | beta A P N =>
    simp only [NoOrCuho] at h
    exact noOrCuho_sbCuho (noOrCuho_consCuho h.2) _ h.1
  | fstPair =>
    simp only [NoOrCuho] at h
    exact h.1
  | sndPair =>
    simp only [NoOrCuho] at h
    exact h.2
  | appAbort =>
    simp only [NoOrCuho] at h
    exact h.1
  | fstAbort => simpa only [NoOrCuho] using h
  | sndAbort => simpa only [NoOrCuho] using h
  | abortAbort => simpa only [NoOrCuho] using h
  | _ => simp only [NoOrCuho, false_and] at h

theorem noOrCuho_step {M M' : PtCuho} (hs : StepCuho M M') : NoOrCuho M → NoOrCuho M' := by
  induction hs with
  | root hd => exact fun h => noOrCuho_detour h hd
  | lam _ _ ih | abort _ _ ih =>
    intro h
    simp only [NoOrCuho] at h ⊢
    exact ih h
  | fst _ ih | snd _ ih =>
    intro h
    simp only [NoOrCuho] at h ⊢
    exact ih h
  | appL _ _ ih | pairL _ _ ih =>
    intro h
    simp only [NoOrCuho] at h ⊢
    exact ⟨ih h.1, h.2⟩
  | appR _ _ ih | pairR _ _ ih =>
    intro h
    simp only [NoOrCuho] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | inl _ _ _ | inr _ _ _ | caseM _ _ _ _ _ | case1 _ _ _ _ _ | case2 _ _ _ _ _ =>
    intro h
    simp only [NoOrCuho] at h

/-! ### Reducibility -/

/-- A proof term is neutral if it is not an abstraction, a pair, an `abort` or a `case`. -/
def NeutralCuho : PtCuho → Prop
  | .lam _ _ => False
  | .pair _ _ => False
  | .abort _ _ => False
  | .caseOf _ _ _ _ => False
  | _ => True

/-- The reducible terms of type `A`: the strongly normalizing terms for an atom, `⊥` and
`A ∨ B`; the terms `M` with `M N ∈ Red_B` for every `N ∈ Red_A` without `∨` for `A → B`; and the
terms `M` with `fst M ∈ Red_A` and `snd M ∈ Red_B` for `A ∧ B`. -/
def RedCuho : FmCuho → PtCuho → Prop
  | .atom _, M => Acc (flip StepCuho) M
  | .bot, M => Acc (flip StepCuho) M
  | .disj _ _, M => Acc (flip StepCuho) M
  | .conj A B, M => RedCuho A (.fst M) ∧ RedCuho B (.snd M)
  | .imp A B, M => ∀ N, NoOrCuho N → RedCuho A N → RedCuho B (.app M N)

theorem crAccCuho :
    (∀ M, Acc (flip StepCuho) M → Acc (flip StepCuho) M) ∧
    (∀ M M', Acc (flip StepCuho) M → StepCuho M M' → Acc (flip StepCuho) M') ∧
    ∀ M, NeutralCuho M → (∀ M', StepCuho M M' → Acc (flip StepCuho) M') →
      Acc (flip StepCuho) M :=
  ⟨fun _ h => h, fun _ _ h hs => h.inv hs, fun M _ h => Acc.intro M h⟩

/-- The properties CR1, CR2 and CR3 of the reducible terms. -/
theorem crCuho : ∀ A : FmCuho,
    (∀ M, RedCuho A M → Acc (flip StepCuho) M) ∧
    (∀ M M', RedCuho A M → StepCuho M M' → RedCuho A M') ∧
    ∀ M, NeutralCuho M → (∀ M', StepCuho M M' → RedCuho A M') → RedCuho A M
  | .atom _ => crAccCuho
  | .bot => crAccCuho
  | .disj _ _ => crAccCuho
  | .conj A B => by
    obtain ⟨a1, a2, a3⟩ := crCuho A
    obtain ⟨b1, b2, b3⟩ := crCuho B
    refine ⟨fun M hM => ?_, fun M M' hM hs => ?_, fun M hne hred => ?_⟩
    · exact acc_of_acc_map_cuho PtCuho.fst (fun _ _ h => StepCuho.fst h) _
        (a1 _ (And.left hM)) M rfl
    · exact And.intro (a2 _ _ (And.left hM) (.fst hs)) (b2 _ _ (And.right hM) (.snd hs))
    · refine And.intro (a3 _ trivial fun Q hs => ?_) (b3 _ trivial fun Q hs => ?_)
      · cases hs with
        | root hd => cases hd <;> exact False.elim hne
        | fst hs => exact And.left (hred _ hs)
      · cases hs with
        | root hd => cases hd <;> exact False.elim hne
        | snd hs => exact And.right (hred _ hs)
  | .imp A B => by
    obtain ⟨a1, a2, a3⟩ := crCuho A
    obtain ⟨b1, b2, b3⟩ := crCuho B
    have hvar : RedCuho A (.var 0) := a3 _ trivial fun M' h => absurd h (not_stepCuho_var 0 M')
    refine ⟨fun M hM => ?_, fun M M' hM hs N hNo hN => b2 _ _ (hM N hNo hN) (.appL N hs), ?_⟩
    · exact acc_of_acc_map_cuho (fun P : PtCuho => PtCuho.app P (.var 0))
        (fun _ _ h => StepCuho.appL _ h) _ (b1 _ (hM (.var 0) trivial hvar)) M rfl
    intro M hne hred N hNo hN
    have hacc := a1 N hN
    induction hacc with
    | intro N _ ih =>
      refine b3 _ trivial fun Q hs => ?_
      cases hs with
      | root hd => cases hd <;> exact False.elim hne
      | appL _ hs => exact hred _ hs N hNo hN
      | appR _ hs => exact ih _ hs (noOrCuho_step hs hNo) (a2 _ _ hN hs)

theorem redCuho_var (A : FmCuho) (i : ℕ) : RedCuho A (.var i) :=
  (crCuho A).2.2 _ trivial fun M' h => absurd h (not_stepCuho_var i M')

theorem redCuho_lam_aux {A B : FmCuho} (P : PtCuho) (hP : Acc (flip StepCuho) P) :
    ∀ N, Acc (flip StepCuho) N → NoOrCuho N → RedCuho A N →
      (∀ N, NoOrCuho N → RedCuho A N → RedCuho B (sbCuho (consCuho N .var) P)) →
        RedCuho B (.app (.lam A P) N) := by
  induction hP with
  | intro P _ ihP =>
    intro N hN
    induction hN with
    | intro N hNa ihN =>
      intro hNo hRN h
      refine (crCuho B).2.2 _ trivial fun Q hs => ?_
      cases hs with
      | root hd =>
        cases hd
        exact h N hNo hRN
      | appL _ hs =>
        cases hs with
        | root hd => cases hd
        | lam _ hs =>
          exact ihP _ hs N (Acc.intro N hNa) hNo hRN fun N hNo hN =>
            (crCuho B).2.1 _ _ (h N hNo hN) (stepCuho_sbCuho hs _)
      | appR _ hs => exact ihN _ hs (noOrCuho_step hs hNo) ((crCuho A).2.1 _ _ hRN hs) h

theorem abstractionCuho (A : FmCuho) {B : FmCuho} {P : PtCuho}
    (h : ∀ N, NoOrCuho N → RedCuho A N → RedCuho B (sbCuho (consCuho N .var) P)) :
    RedCuho (.imp A B) (.lam A P) := by
  have hP : Acc (flip StepCuho) P :=
    acc_of_acc_map_cuho (sbCuho (consCuho (.var 0) .var)) (fun _ _ hs => stepCuho_sbCuho hs _)
      _ ((crCuho B).1 _ (h (.var 0) trivial (redCuho_var A 0))) P rfl
  exact fun N hNo hN => redCuho_lam_aux P hP N ((crCuho A).1 N hN) hNo hN h

theorem redCuho_fst_pair {A : FmCuho} (M : PtCuho) (hM : Acc (flip StepCuho) M) :
    ∀ N, Acc (flip StepCuho) N → RedCuho A M → RedCuho A (.fst (.pair M N)) := by
  induction hM with
  | intro M _ ihM =>
    intro N hN
    induction hN with
    | intro N hNa ihN =>
      intro hRM
      refine (crCuho A).2.2 _ trivial fun Q hs => ?_
      cases hs with
      | root hd =>
        cases hd
        exact hRM
      | fst hs =>
        cases hs with
        | root hd => cases hd
        | pairL _ hs => exact ihM _ hs N (Acc.intro N hNa) ((crCuho A).2.1 _ _ hRM hs)
        | pairR _ hs => exact ihN _ hs hRM

theorem redCuho_snd_pair {B : FmCuho} (N : PtCuho) (hN : Acc (flip StepCuho) N) :
    ∀ M, Acc (flip StepCuho) M → RedCuho B N → RedCuho B (.snd (.pair M N)) := by
  induction hN with
  | intro N _ ihN =>
    intro M hM
    induction hM with
    | intro M hMa ihM =>
      intro hRN
      refine (crCuho B).2.2 _ trivial fun Q hs => ?_
      cases hs with
      | root hd =>
        cases hd
        exact hRN
      | snd hs =>
        cases hs with
        | root hd => cases hd
        | pairL _ hs => exact ihM _ hs hRN
        | pairR _ hs => exact ihN _ hs M (Acc.intro M hMa) ((crCuho B).2.1 _ _ hRN hs)

theorem redCuho_pair {A B : FmCuho} {M N : PtCuho} (hM : RedCuho A M) (hN : RedCuho B N) :
    RedCuho (.conj A B) (.pair M N) :=
  And.intro (redCuho_fst_pair M ((crCuho A).1 _ hM) N ((crCuho B).1 _ hN) hM)
    (redCuho_snd_pair N ((crCuho B).1 _ hN) M ((crCuho A).1 _ hM) hN)

/-- The steps of `abort_A P` inside `P`: a step of `P`, or the removal of an `abort_⊥`. -/
def abortRelCuho (P' P : PtCuho) : Prop :=
  StepCuho P P' ∨ P = .abort .bot P'

/-- The term `abort_⊥ (⋯ (abort_⊥ Q))` with `k` copies of `abort_⊥`. -/
def abortItCuho : ℕ → PtCuho → PtCuho
  | 0, Q => Q
  | k + 1, Q => abortItCuho k (.abort .bot Q)

theorem stepCuho_abortItCuho (k : ℕ) {Q Q' : PtCuho} (h : StepCuho Q Q') :
    StepCuho (abortItCuho k Q) (abortItCuho k Q') := by
  induction k generalizing Q Q' with
  | zero => exact h
  | succ k ih => exact ih (.abort _ h)

theorem acc_abortRelCuho_aux (P : PtCuho) (hP : Acc (flip StepCuho) P) :
    ∀ n k Q, sizeOf Q < n → abortItCuho k Q = P → Acc abortRelCuho Q := by
  induction hP with
  | intro P _ ihP =>
    intro n
    induction n with
    | zero =>
      intro k Q hn
      exact absurd hn (Nat.not_lt_zero _)
    | succ n ihn =>
      intro k Q hn e
      refine Acc.intro Q fun Q' hR => ?_
      rcases hR with hs | rfl
      · have hs' : StepCuho P (abortItCuho k Q') := by
          rw [← e]
          exact stepCuho_abortItCuho k hs
        exact ihP _ hs' (sizeOf Q' + 1) k Q' (Nat.lt_succ_self _) rfl
      · refine ihn (k + 1) Q' ?_ e
        simp only [PtCuho.abort.sizeOf_spec] at hn
        omega

theorem acc_abortRelCuho {P : PtCuho} (hP : Acc (flip StepCuho) P) : Acc abortRelCuho P :=
  acc_abortRelCuho_aux P hP (sizeOf P + 1) 0 P (Nat.lt_succ_self _) rfl

theorem acc_abortCuho {P : PtCuho} (hP : Acc abortRelCuho P) :
    NoOrCuho P → ∀ A, Acc (flip StepCuho) (.abort A P) := by
  induction hP with
  | intro P _ ih =>
    intro hPo A
    refine Acc.intro _ fun Q hs => ?_
    change StepCuho (.abort A P) Q at hs
    cases hs with
    | root hd =>
      cases hd with
      | abortAbort C M =>
        simp only [NoOrCuho] at hPo
        exact ih M (Or.inr rfl) hPo A
      | abortCase C M N₁ N₂ => simp only [NoOrCuho] at hPo
    | abort _ hs => exact ih _ (Or.inl hs) (noOrCuho_step hs hPo) A

theorem redCuho_abort_aux (A : FmCuho) :
    ∀ P, Acc abortRelCuho P → NoOrCuho P → RedCuho A (.abort A P) := by
  induction A with
  | atom n => exact fun P hP hPo => acc_abortCuho hP hPo _
  | bot => exact fun P hP hPo => acc_abortCuho hP hPo _
  | disj _ _ _ _ => exact fun P hP hPo => acc_abortCuho hP hPo _
  | conj A B ihA ihB =>
    intro P hP
    induction hP with
    | intro P hPa ih =>
      intro hPo
      refine And.intro ((crCuho A).2.2 _ trivial fun Q hs => ?_)
        ((crCuho B).2.2 _ trivial fun Q hs => ?_)
      · cases hs with
        | root hd =>
          cases hd
          exact ihA P (Acc.intro P hPa) hPo
        | fst hs =>
          cases hs with
          | root hd =>
            cases hd with
            | abortAbort C M =>
              simp only [NoOrCuho] at hPo
              exact And.left (ih M (Or.inr rfl) hPo)
            | abortCase => simp only [NoOrCuho] at hPo
          | abort _ hs => exact And.left (ih _ (Or.inl hs) (noOrCuho_step hs hPo))
      · cases hs with
        | root hd =>
          cases hd
          exact ihB P (Acc.intro P hPa) hPo
        | snd hs =>
          cases hs with
          | root hd =>
            cases hd with
            | abortAbort C M =>
              simp only [NoOrCuho] at hPo
              exact And.right (ih M (Or.inr rfl) hPo)
            | abortCase => simp only [NoOrCuho] at hPo
          | abort _ hs => exact And.right (ih _ (Or.inl hs) (noOrCuho_step hs hPo))
  | imp A B _ ihB =>
    intro P hP
    induction hP with
    | intro P hPa ihP =>
      intro hPo N hNo hN
      have hNacc := (crCuho A).1 N hN
      induction hNacc with
      | intro N _ ihN =>
        refine (crCuho B).2.2 _ trivial fun Q hs => ?_
        cases hs with
        | root hd =>
          cases hd
          exact ihB P (Acc.intro P hPa) hPo
        | appL _ hs =>
          cases hs with
          | root hd =>
            cases hd with
            | abortAbort C M =>
              simp only [NoOrCuho] at hPo
              exact ihP M (Or.inr rfl) hPo N hNo hN
            | abortCase => simp only [NoOrCuho] at hPo
          | abort _ hs => exact ihP _ (Or.inl hs) (noOrCuho_step hs hPo) N hNo hN
        | appR _ hs => exact ihN _ hs (noOrCuho_step hs hNo) ((crCuho A).2.1 _ _ hN hs)

/-- **Lemma (Abort).** In the fragment without `∨`, let `P ∈ SN` have type `⊥`. Then
`abort_A P ∈ Red_A` for every formula `A`.

In Lean: `Red_A` is `RedCuho A`, and the fragment without `∨` is `NoOrCuho P`; the type `⊥` of
`P` is not needed. -/
@[book "lem:cuho-abort"]
theorem abortCuho {P : PtCuho} (hPo : NoOrCuho P) (hP : SNCuho P) (A : FmCuho) :
    RedCuho A (.abort A P) :=
  redCuho_abort_aux A P (acc_abortRelCuho (acc_of_snCuho hP)) hPo

theorem taitCuho {Γ : List FmCuho} {M : PtCuho} {B : FmCuho} (h : HasTypeCuho Γ M B) :
    NoOrCuho M → ∀ σ : ℕ → PtCuho, (∀ i, NoOrCuho (σ i)) →
      (∀ i A, Γ[i]? = some A → RedCuho A (σ i)) → RedCuho B (sbCuho σ M) := by
  induction h with
  | var h => exact fun _ σ _ hσ => hσ _ _ h
  | @lam Γ A B P _ ih =>
    intro hM σ hσo hσ
    simp only [NoOrCuho] at hM
    refine abstractionCuho A fun N hNo hN => ?_
    have e : sbCuho (consCuho N .var) ∘ upCuho σ = consCuho N σ := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact (sbCuho_cons_renCuho _ _ _).trans (sbCuho_var _)
    rw [sbCuho_sbCuho, e]
    refine ih hM (consCuho N σ) (fun i => ?_) fun i C hi => ?_
    · cases i with
      | zero => exact hNo
      | succ i => exact hσo i
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact hN
      | succ i => exact hσ i C (by simpa using hi)
  | app _ _ ihM ihN =>
    intro hM σ hσo hσ
    simp only [NoOrCuho] at hM
    exact ihM hM.1 σ hσo hσ _ (noOrCuho_sbCuho hσo _ hM.2) (ihN hM.2 σ hσo hσ)
  | pair _ _ ihM ihN =>
    intro hM σ hσo hσ
    simp only [NoOrCuho] at hM
    exact redCuho_pair (ihM hM.1 σ hσo hσ) (ihN hM.2 σ hσo hσ)
  | fst _ ih =>
    intro hM σ hσo hσ
    simp only [NoOrCuho] at hM
    exact And.left (ih hM σ hσo hσ)
  | snd _ ih =>
    intro hM σ hσo hσ
    simp only [NoOrCuho] at hM
    exact And.right (ih hM σ hσo hσ)
  | inl | inr | caseOf =>
    intro hM
    simp only [NoOrCuho] at hM
  | abort _ ih =>
    intro hM σ hσo hσ
    simp only [NoOrCuho] at hM
    exact redCuho_abort_aux _ _
      (acc_abortRelCuho ((crCuho _).1 _ (ih hM σ hσo hσ))) (noOrCuho_sbCuho hσo _ hM)

/-- **Theorem (Normalization).**
1. In the fragment without `∨`, every proof term is strongly normalizing: there is no infinite
sequence of reduction steps from it.
2. Every proof term has a normal form.

In Lean: part 1, for the typed proof terms without `inl`, `inr` and `case`, by Tait's proof;
part 2, the normal forms of Prawitz with the detours of `∨`, is not stated. -/
@[book "thm:cuho-normalization"]
theorem normalizationCuho {Γ : List FmCuho} {M : PtCuho} {A : FmCuho} (h : HasTypeCuho Γ M A)
    (hM : NoOrCuho M) : SNCuho M := by
  have hR := taitCuho h hM PtCuho.var (fun _ => trivial) fun i A _ => redCuho_var A i
  rw [sbCuho_var] at hR
  exact snCuho_of_acc ((crCuho A).1 M hR)

end Math3.F7
