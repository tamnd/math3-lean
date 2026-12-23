/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Tactic.Abel
import Math3.F7.Ch03CurryHoward

/-!
# F7 Chapter 4: Cut Elimination

The statements of Chapter 4 of F7 Type Theory.

The formulas are the formulas `FmCuho` of Chapter 3. A sequent `Γ ⇒ C` is `SequentCutel`, with a
multiset `Γ : Multiset FmCuho` on the left, and `Γ, A` is `A ::ₘ Γ`. The derivations of `Γ ⇒ C`
are the type `DerivCutel wc Γ C`: with `wc = false` they are the derivations in LJ, and with
`wc = true` the cut rule is allowed as well, so that they are the derivations in LJ + Cut. Their
height and size are `heightCutel` and `sizeCutel`. The calculus G4ip is `G4Cutel`, and
`G4PremCutel P S` says that `P` is a premise of `S` in an instance of a rule of G4ip.

Natural deduction and the proof terms are those of Chapter 3: `NdCuho false Γ C` and
`HasTypeCuho Γ M C`, with a list `Γ` of assumptions.

The translation `thm:cutel-translation` is stated for its last sentence, in the two forms with
natural deduction and with proof terms; the number of cuts in part 1 and the normal terms in
part 2 are not stated. The disjunction property `prop:cutel-disjunction` is stated for LJ; for
LJ + Cut it needs the Hauptsatz. The termination of G4ip `thm:cutel-g4ip-terminates` is stated as
the decrease of the weight for every rule and the absence of an infinite branch; the search
algorithm and its finiteness by König's lemma are not stated.

These statements are not stated here: `thm:cutel-hauptsatz`, `lem:cutel-cut`,
`prop:cutel-growth`, `prop:cutel-decidable`, `thm:cutel-interpolation`,
`prop:cutel-g4ip-equivalent` and `thm:cutel-lk`.
-/

namespace Math3.F7

/-! ### Sequents and the calculus LJ -/

/-- **Definition (Sequent).** A sequent is a pair `Γ ⇒ C` of a finite multiset `Γ` of formulas,
its left side, and a formula `C`, its right side. We write `Γ, A` for `Γ` with one more copy of
`A`, `Γ, Δ` for the union of two multisets with the copies added, and `⇒ C` for a sequent whose
left side is empty.

In Lean: `Γ, A` is `A ::ₘ Γ`, `Γ, Δ` is `Γ + Δ` and the empty left side is `0`. -/
@[book "def:cutel-sequent"]
structure SequentCutel where
  /-- The left side of the sequent. -/
  left : Multiset FmCuho
  /-- The right side of the sequent. -/
  right : FmCuho

/-- **Definition (The calculus LJ).** The rules of the sequent calculus LJ are `Γ, p ⇒ p` (Ax),
`Γ, ⊥ ⇒ C` (L⊥), from `Γ ⇒ A` and `Γ ⇒ B` infer `Γ ⇒ A ∧ B` (R∧), from `Γ, A, B ⇒ C` infer
`Γ, A ∧ B ⇒ C` (L∧), from `Γ ⇒ A` infer `Γ ⇒ A ∨ B` (R∨₁), from `Γ ⇒ B` infer `Γ ⇒ A ∨ B` (R∨₂),
from `Γ, A ⇒ C` and `Γ, B ⇒ C` infer `Γ, A ∨ B ⇒ C` (L∨), from `Γ, A ⇒ B` infer `Γ ⇒ A → B`
(R→), and from `Γ, A → B ⇒ A` and `Γ, B ⇒ C` infer `Γ, A → B ⇒ C` (L→), where `p` is an atom.
A derivation is a finite tree of sequents built by the rules, and a sequent is derivable in LJ if
it has a derivation.

In Lean: `DerivCutel false Γ C` is the type of the derivations of `Γ ⇒ C` in LJ. The flag `wc`
allows the cut rule of `def:cutel-cut`, and `DerivCutel true Γ C` is the type of the
derivations in LJ + Cut. -/
@[book "def:cutel-lj"]
inductive DerivCutel (wc : Bool) : Multiset FmCuho → FmCuho → Type
  | ax (Γ : Multiset FmCuho) (p : ℕ) : DerivCutel wc (.atom p ::ₘ Γ) (.atom p)
  | botL (Γ : Multiset FmCuho) (C : FmCuho) : DerivCutel wc (.bot ::ₘ Γ) C
  | andR {Γ : Multiset FmCuho} {A B : FmCuho} :
      DerivCutel wc Γ A → DerivCutel wc Γ B → DerivCutel wc Γ (.conj A B)
  | andL {Γ : Multiset FmCuho} {A B C : FmCuho} :
      DerivCutel wc (A ::ₘ B ::ₘ Γ) C → DerivCutel wc (.conj A B ::ₘ Γ) C
  | orR1 {Γ : Multiset FmCuho} {A B : FmCuho} : DerivCutel wc Γ A → DerivCutel wc Γ (.disj A B)
  | orR2 {Γ : Multiset FmCuho} {A B : FmCuho} : DerivCutel wc Γ B → DerivCutel wc Γ (.disj A B)
  | orL {Γ : Multiset FmCuho} {A B C : FmCuho} :
      DerivCutel wc (A ::ₘ Γ) C → DerivCutel wc (B ::ₘ Γ) C → DerivCutel wc (.disj A B ::ₘ Γ) C
  | impR {Γ : Multiset FmCuho} {A B : FmCuho} :
      DerivCutel wc (A ::ₘ Γ) B → DerivCutel wc Γ (.imp A B)
  | impL {Γ : Multiset FmCuho} {A B C : FmCuho} :
      DerivCutel wc (.imp A B ::ₘ Γ) A → DerivCutel wc (B ::ₘ Γ) C →
        DerivCutel wc (.imp A B ::ₘ Γ) C
  | cut {Γ : Multiset FmCuho} {D C : FmCuho} :
      wc = true → DerivCutel wc Γ D → DerivCutel wc (D ::ₘ Γ) C → DerivCutel wc Γ C

/-- **Definition (Height and size).** The height of a derivation is the number of rules on its
longest branch, and its size is the number of its rules. An axiom Ax or L⊥ by itself has height
`1` and size `1`. -/
@[book "def:cutel-height"]
def heightCutel {wc : Bool} : {Γ : Multiset FmCuho} → {C : FmCuho} → DerivCutel wc Γ C → ℕ
  | _, _, .ax _ _ => 1
  | _, _, .botL _ _ => 1
  | _, _, .andR d e => max (heightCutel d) (heightCutel e) + 1
  | _, _, .andL d => heightCutel d + 1
  | _, _, .orR1 d => heightCutel d + 1
  | _, _, .orR2 d => heightCutel d + 1
  | _, _, .orL d e => max (heightCutel d) (heightCutel e) + 1
  | _, _, .impR d => heightCutel d + 1
  | _, _, .impL d e => max (heightCutel d) (heightCutel e) + 1
  | _, _, .cut _ d e => max (heightCutel d) (heightCutel e) + 1

/-- **Definition (Height and size).** The size of a derivation is the number of its rules. -/
@[book "def:cutel-height"]
def sizeCutel {wc : Bool} : {Γ : Multiset FmCuho} → {C : FmCuho} → DerivCutel wc Γ C → ℕ
  | _, _, .ax _ _ => 1
  | _, _, .botL _ _ => 1
  | _, _, .andR d e => sizeCutel d + sizeCutel e + 1
  | _, _, .andL d => sizeCutel d + 1
  | _, _, .orR1 d => sizeCutel d + 1
  | _, _, .orR2 d => sizeCutel d + 1
  | _, _, .orL d e => sizeCutel d + sizeCutel e + 1
  | _, _, .impR d => sizeCutel d + 1
  | _, _, .impL d e => sizeCutel d + sizeCutel e + 1
  | _, _, .cut _ d e => sizeCutel d + sizeCutel e + 1

/-- **Definition (Cut).** The cut rule infers `Γ ⇒ C` from `Γ ⇒ D` and `Γ, D ⇒ C`, for any
multiset `Γ` and formulas `D` and `C`. The formula `D` is the cut formula. LJ with the cut rule
is the calculus LJ + Cut.

In Lean: the cut rule is the constructor `DerivCutel.cut`, which needs the flag `wc = true`, so
that `DerivCutel true` is LJ + Cut. The function `cutCutel` applies the rule. -/
@[book "def:cutel-cut"]
def cutCutel {Γ : Multiset FmCuho} {D C : FmCuho} (d : DerivCutel true Γ D)
    (e : DerivCutel true (D ::ₘ Γ) C) : DerivCutel true Γ C :=
  .cut rfl d e

/-- A derivation of `Γ ⇒ C` as a derivation of `Δ ⇒ C`, for equal multisets `Γ` and `Δ`. -/
def castCutel {wc : Bool} {Γ Δ : Multiset FmCuho} {C : FmCuho} (h : Γ = Δ)
    (d : DerivCutel wc Γ C) : DerivCutel wc Δ C :=
  h ▸ d

theorem heightCutel_cast {wc : Bool} {Γ Δ : Multiset FmCuho} {C : FmCuho} (h : Γ = Δ)
    (d : DerivCutel wc Γ C) : heightCutel (castCutel h d) = heightCutel d := by
  subst h
  rfl

/-! ### Identity and weakening -/

theorem identityGenCutel (wc : Bool) (A : FmCuho) :
    ∀ Γ : Multiset FmCuho, Nonempty (DerivCutel wc (A ::ₘ Γ) A) := by
  induction A with
  | atom p => exact fun Γ => ⟨.ax Γ p⟩
  | bot => exact fun Γ => ⟨.botL Γ .bot⟩
  | conj B C ihB ihC =>
    intro Γ
    obtain ⟨d⟩ := ihB (C ::ₘ Γ)
    obtain ⟨e⟩ := ihC (B ::ₘ Γ)
    exact ⟨.andL (.andR d (castCutel (Multiset.cons_swap _ _ _) e))⟩
  | disj B C ihB ihC =>
    intro Γ
    obtain ⟨d⟩ := ihB Γ
    obtain ⟨e⟩ := ihC Γ
    exact ⟨.orL (.orR1 d) (.orR2 e)⟩
  | imp B C ihB ihC =>
    intro Γ
    obtain ⟨d⟩ := ihB (.imp B C ::ₘ Γ)
    obtain ⟨e⟩ := ihC (B ::ₘ Γ)
    exact ⟨.impR (castCutel (Multiset.cons_swap _ _ _)
      (.impL (castCutel (Multiset.cons_swap _ _ _) d) e))⟩

/-- **Lemma (Identity).** For every multiset `Γ` and formula `A`, the sequent `Γ, A ⇒ A` is
derivable in LJ. -/
@[book "lem:cutel-identity"]
theorem identityCutel (Γ : Multiset FmCuho) (A : FmCuho) :
    Nonempty (DerivCutel false (A ::ₘ Γ) A) :=
  identityGenCutel false A Γ

theorem idMemCutel {wc : Bool} {Γ : Multiset FmCuho} {A : FmCuho} (h : A ∈ Γ) :
    Nonempty (DerivCutel wc Γ A) := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h
  exact identityGenCutel wc A t

/-- **Lemma (Weakening).** If `Γ ⇒ C` has a derivation of height `h`, then `Γ, A ⇒ C` has a
derivation of height `h`, for every formula `A`.

In Lean: this holds in LJ and in LJ + Cut. -/
@[book "lem:cutel-weaken"]
theorem weakenCutel {wc : Bool} {Γ : Multiset FmCuho} {C : FmCuho} (A : FmCuho)
    (d : DerivCutel wc Γ C) :
    ∃ d' : DerivCutel wc (A ::ₘ Γ) C, heightCutel d' = heightCutel d := by
  induction d with
  | ax Γ p =>
    exact ⟨castCutel (Multiset.cons_swap _ _ _) (.ax (A ::ₘ Γ) p), by
      simp only [heightCutel_cast, heightCutel]⟩
  | botL Γ C =>
    exact ⟨castCutel (Multiset.cons_swap _ _ _) (.botL (A ::ₘ Γ) C), by
      simp only [heightCutel_cast, heightCutel]⟩
  | andR _ _ ih1 ih2 =>
    obtain ⟨d1, h1⟩ := ih1
    obtain ⟨d2, h2⟩ := ih2
    exact ⟨.andR d1 d2, by simp only [heightCutel, h1, h2]⟩
  | andL _ ih =>
    obtain ⟨d1, h1⟩ := ih
    exact ⟨castCutel (Multiset.cons_swap _ _ _)
      (.andL (castCutel (by simp only [← Multiset.singleton_add]; abel) d1)), by
        simp only [heightCutel_cast, heightCutel, h1]⟩
  | orR1 _ ih =>
    obtain ⟨d1, h1⟩ := ih
    exact ⟨.orR1 d1, by simp only [heightCutel, h1]⟩
  | orR2 _ ih =>
    obtain ⟨d1, h1⟩ := ih
    exact ⟨.orR2 d1, by simp only [heightCutel, h1]⟩
  | orL _ _ ih1 ih2 =>
    obtain ⟨d1, h1⟩ := ih1
    obtain ⟨d2, h2⟩ := ih2
    exact ⟨castCutel (Multiset.cons_swap _ _ _)
      (.orL (castCutel (Multiset.cons_swap _ _ _) d1) (castCutel (Multiset.cons_swap _ _ _) d2)),
        by simp only [heightCutel_cast, heightCutel, h1, h2]⟩
  | impR _ ih =>
    obtain ⟨d1, h1⟩ := ih
    exact ⟨.impR (castCutel (Multiset.cons_swap _ _ _) d1), by
      simp only [heightCutel_cast, heightCutel, h1]⟩
  | impL _ _ ih1 ih2 =>
    obtain ⟨d1, h1⟩ := ih1
    obtain ⟨d2, h2⟩ := ih2
    exact ⟨castCutel (Multiset.cons_swap _ _ _)
      (.impL (castCutel (Multiset.cons_swap _ _ _) d1) (castCutel (Multiset.cons_swap _ _ _) d2)),
        by simp only [heightCutel_cast, heightCutel, h1, h2]⟩
  | cut hc _ _ ih1 ih2 =>
    obtain ⟨d1, h1⟩ := ih1
    obtain ⟨d2, h2⟩ := ih2
    exact ⟨.cut hc d1 (castCutel (Multiset.cons_swap _ _ _) d2), by
      simp only [heightCutel_cast, heightCutel, h1, h2]⟩

theorem weakenAddCutel {wc : Bool} {Γ : Multiset FmCuho} {C : FmCuho} (Δ : Multiset FmCuho)
    (d : DerivCutel wc Γ C) :
    ∃ d' : DerivCutel wc (Δ + Γ) C, heightCutel d' = heightCutel d := by
  induction Δ using Multiset.induction_on with
  | empty => exact ⟨castCutel (zero_add Γ).symm d, heightCutel_cast _ _⟩
  | cons A Δ ih =>
    obtain ⟨d1, h1⟩ := ih
    obtain ⟨d2, h2⟩ := weakenCutel A d1
    exact ⟨castCutel (Multiset.cons_add A Δ Γ).symm d2, by rw [heightCutel_cast, h2, h1]⟩

/-! ### Inversion -/

theorem invLeftCutel {wc : Bool} (F : FmCuho) (Δ : Multiset FmCuho)
    (hat : ∀ p, F ≠ .atom p) (hbot : F ≠ .bot)
    (hand : ∀ (A B : FmCuho) (Γ : Multiset FmCuho) (C : FmCuho)
      (d : DerivCutel wc (A ::ₘ B ::ₘ Γ) C), F = .conj A B →
        ∃ d' : DerivCutel wc (Δ + Γ) C, heightCutel d' ≤ heightCutel d + 1)
    (hor : ∀ (A B : FmCuho) (Γ : Multiset FmCuho) (C : FmCuho)
      (d : DerivCutel wc (A ::ₘ Γ) C) (e : DerivCutel wc (B ::ₘ Γ) C), F = .disj A B →
        ∃ d' : DerivCutel wc (Δ + Γ) C,
          heightCutel d' ≤ max (heightCutel d) (heightCutel e) + 1)
    (himp : ∀ (A B : FmCuho) (Γ : Multiset FmCuho) (C : FmCuho)
      (d : DerivCutel wc (.imp A B ::ₘ Γ) A) (e : DerivCutel wc (B ::ₘ Γ) C), F = .imp A B →
        ∃ d' : DerivCutel wc (Δ + Γ) C,
          heightCutel d' ≤ max (heightCutel d) (heightCutel e) + 1)
    {Γ' : Multiset FmCuho} {C : FmCuho} (d : DerivCutel wc Γ' C) :
    ∀ Γ, Γ' = F ::ₘ Γ → ∃ d' : DerivCutel wc (Δ + Γ) C, heightCutel d' ≤ heightCutel d := by
  induction d with
  | ax Γ0 p =>
    intro Γ e
    rcases Multiset.cons_eq_cons.1 e with ⟨h, -⟩ | ⟨-, cs, -, h2⟩
    · exact absurd h.symm (hat p)
    · subst h2
      exact ⟨castCutel (Multiset.add_cons _ _ _).symm (.ax (Δ + cs) p),
        (heightCutel_cast _ _).le⟩
  | botL Γ0 C0 =>
    intro Γ e
    rcases Multiset.cons_eq_cons.1 e with ⟨h, -⟩ | ⟨-, cs, -, h2⟩
    · exact absurd h.symm hbot
    · subst h2
      exact ⟨castCutel (Multiset.add_cons _ _ _).symm (.botL (Δ + cs) C0),
        (heightCutel_cast _ _).le⟩
  | andR _ _ ih1 ih2 =>
    intro Γ e
    obtain ⟨d1, h1⟩ := ih1 Γ e
    obtain ⟨d2, h2⟩ := ih2 Γ e
    exact ⟨.andR d1 d2, by simp only [heightCutel]; omega⟩
  | @andL Γ0 A B C0 d ih =>
    intro Γ e
    rcases Multiset.cons_eq_cons.1 e with ⟨h, h'⟩ | ⟨-, cs, h1, h2⟩
    · subst h'
      exact hand A B Γ0 C0 d h.symm
    · subst h1 h2
      obtain ⟨d1, hd1⟩ := ih (A ::ₘ B ::ₘ cs) (by simp only [← Multiset.singleton_add]; abel)
      exact ⟨castCutel (Multiset.add_cons _ _ _).symm
        (.andL (castCutel (by simp only [← Multiset.singleton_add]; abel) d1)), by
          simp only [heightCutel_cast, heightCutel]; omega⟩
  | orR1 _ ih =>
    intro Γ e
    obtain ⟨d1, h1⟩ := ih Γ e
    exact ⟨.orR1 d1, by simp only [heightCutel]; omega⟩
  | orR2 _ ih =>
    intro Γ e
    obtain ⟨d1, h1⟩ := ih Γ e
    exact ⟨.orR2 d1, by simp only [heightCutel]; omega⟩
  | @orL Γ0 A B C0 d1 d2 ih1 ih2 =>
    intro Γ e
    rcases Multiset.cons_eq_cons.1 e with ⟨h, h'⟩ | ⟨-, cs, h1, h2⟩
    · subst h'
      exact hor A B Γ0 C0 d1 d2 h.symm
    · subst h1 h2
      obtain ⟨e1, he1⟩ := ih1 (A ::ₘ cs) (Multiset.cons_swap _ _ _)
      obtain ⟨e2, he2⟩ := ih2 (B ::ₘ cs) (Multiset.cons_swap _ _ _)
      exact ⟨castCutel (Multiset.add_cons _ _ _).symm
        (.orL (castCutel (Multiset.add_cons _ _ _) e1) (castCutel (Multiset.add_cons _ _ _) e2)),
          by simp only [heightCutel_cast, heightCutel]; omega⟩
  | @impR Γ0 A B d ih =>
    intro Γ e
    subst e
    obtain ⟨d1, h1⟩ := ih (A ::ₘ Γ) (Multiset.cons_swap _ _ _)
    exact ⟨.impR (castCutel (Multiset.add_cons _ _ _) d1), by
      simp only [heightCutel_cast, heightCutel]; omega⟩
  | @impL Γ0 A B C0 d1 d2 ih1 ih2 =>
    intro Γ e
    rcases Multiset.cons_eq_cons.1 e with ⟨h, h'⟩ | ⟨-, cs, h1, h2⟩
    · subst h'
      exact himp A B Γ0 C0 d1 d2 h.symm
    · subst h1 h2
      obtain ⟨e1, he1⟩ := ih1 (.imp A B ::ₘ cs) (Multiset.cons_swap _ _ _)
      obtain ⟨e2, he2⟩ := ih2 (B ::ₘ cs) (Multiset.cons_swap _ _ _)
      exact ⟨castCutel (Multiset.add_cons _ _ _).symm
        (.impL (castCutel (Multiset.add_cons _ _ _) e1) (castCutel (Multiset.add_cons _ _ _) e2)),
          by simp only [heightCutel_cast, heightCutel]; omega⟩
  | @cut Γ0 D C0 hc d1 d2 ih1 ih2 =>
    intro Γ e
    subst e
    obtain ⟨e1, he1⟩ := ih1 Γ rfl
    obtain ⟨e2, he2⟩ := ih2 (D ::ₘ Γ) (Multiset.cons_swap _ _ _)
    exact ⟨.cut hc e1 (castCutel (Multiset.add_cons _ _ _) e2), by
      simp only [heightCutel_cast, heightCutel]; omega⟩

theorem invRightCutel {wc : Bool} (G R : FmCuho) (Δ : Multiset FmCuho)
    (hat : ∀ p, G ≠ .atom p)
    (hand : ∀ (A B : FmCuho) (Γ : Multiset FmCuho) (d : DerivCutel wc Γ A)
      (e : DerivCutel wc Γ B), G = .conj A B →
        ∃ d' : DerivCutel wc (Δ + Γ) R,
          heightCutel d' ≤ max (heightCutel d) (heightCutel e) + 1)
    (hor1 : ∀ (A B : FmCuho) (Γ : Multiset FmCuho) (d : DerivCutel wc Γ A), G = .disj A B →
      ∃ d' : DerivCutel wc (Δ + Γ) R, heightCutel d' ≤ heightCutel d + 1)
    (hor2 : ∀ (A B : FmCuho) (Γ : Multiset FmCuho) (d : DerivCutel wc Γ B), G = .disj A B →
      ∃ d' : DerivCutel wc (Δ + Γ) R, heightCutel d' ≤ heightCutel d + 1)
    (himp : ∀ (A B : FmCuho) (Γ : Multiset FmCuho) (d : DerivCutel wc (A ::ₘ Γ) B),
      G = .imp A B → ∃ d' : DerivCutel wc (Δ + Γ) R, heightCutel d' ≤ heightCutel d + 1)
    {Γ : Multiset FmCuho} {C : FmCuho} (d : DerivCutel wc Γ C) :
    C = G → ∃ d' : DerivCutel wc (Δ + Γ) R, heightCutel d' ≤ heightCutel d := by
  induction d with
  | ax Γ0 p =>
    intro e
    exact absurd e.symm (hat p)
  | botL Γ0 C0 =>
    intro _
    exact ⟨castCutel (Multiset.add_cons _ _ _).symm (.botL (Δ + Γ0) R),
      (heightCutel_cast _ _).le⟩
  | @andR Γ0 A B d1 d2 _ _ =>
    intro e
    exact hand A B Γ0 d1 d2 e.symm
  | @orR1 Γ0 A B d1 _ =>
    intro e
    exact hor1 A B Γ0 d1 e.symm
  | @orR2 Γ0 A B d1 _ =>
    intro e
    exact hor2 A B Γ0 d1 e.symm
  | @impR Γ0 A B d1 _ =>
    intro e
    exact himp A B Γ0 d1 e.symm
  | @andL Γ0 A B C0 d1 ih =>
    intro e
    obtain ⟨e1, he1⟩ := ih e
    exact ⟨castCutel (Multiset.add_cons _ _ _).symm
      (.andL (castCutel (by simp only [← Multiset.singleton_add]; abel) e1)), by
        simp only [heightCutel_cast, heightCutel]; omega⟩
  | @orL Γ0 A B C0 d1 d2 ih1 ih2 =>
    intro e
    obtain ⟨e1, he1⟩ := ih1 e
    obtain ⟨e2, he2⟩ := ih2 e
    exact ⟨castCutel (Multiset.add_cons _ _ _).symm
      (.orL (castCutel (Multiset.add_cons _ _ _) e1) (castCutel (Multiset.add_cons _ _ _) e2)),
        by simp only [heightCutel_cast, heightCutel]; omega⟩
  | @impL Γ0 A B C0 d1 d2 _ ih2 =>
    intro e
    obtain ⟨e1, he1⟩ := weakenAddCutel Δ d1
    obtain ⟨e2, he2⟩ := ih2 e
    exact ⟨castCutel (Multiset.add_cons _ _ _).symm
      (.impL (castCutel (Multiset.add_cons _ _ _) e1) (castCutel (Multiset.add_cons _ _ _) e2)),
        by simp only [heightCutel_cast, heightCutel]; omega⟩
  | @cut Γ0 D C0 hc d1 d2 _ ih2 =>
    intro e
    obtain ⟨e1, he1⟩ := weakenAddCutel Δ d1
    obtain ⟨e2, he2⟩ := ih2 e
    exact ⟨.cut hc e1 (castCutel (Multiset.add_cons _ _ _) e2), by
      simp only [heightCutel_cast, heightCutel]; omega⟩

theorem invAndLCutel {wc : Bool} {Γ : Multiset FmCuho} {A B C : FmCuho}
    (d : DerivCutel wc (.conj A B ::ₘ Γ) C) :
    ∃ d' : DerivCutel wc (A ::ₘ B ::ₘ Γ) C, heightCutel d' ≤ heightCutel d := by
  obtain ⟨d', h⟩ := invLeftCutel (.conj A B) (A ::ₘ B ::ₘ 0) (fun _ h => by cases h)
    (fun h => by cases h)
    (fun _ _ _ _ e h => by
      cases h
      exact ⟨castCutel (by simp only [Multiset.cons_add, zero_add]) e, by
        rw [heightCutel_cast]; omega⟩)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h) d Γ rfl
  exact ⟨castCutel (by simp only [Multiset.cons_add, zero_add]) d', by
    rw [heightCutel_cast]; exact h⟩

theorem invOrLCutel {wc : Bool} {Γ : Multiset FmCuho} {A B C : FmCuho}
    (d : DerivCutel wc (.disj A B ::ₘ Γ) C) :
    (∃ d' : DerivCutel wc (A ::ₘ Γ) C, heightCutel d' ≤ heightCutel d) ∧
      ∃ d' : DerivCutel wc (B ::ₘ Γ) C, heightCutel d' ≤ heightCutel d := by
  constructor
  · obtain ⟨d', h⟩ := invLeftCutel (.disj A B) (A ::ₘ 0) (fun _ h => by cases h)
      (fun h => by cases h) (fun _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ e1 _ h => by
        cases h
        exact ⟨castCutel (by simp only [Multiset.cons_add, zero_add]) e1, by
          rw [heightCutel_cast]; omega⟩)
      (fun _ _ _ _ _ _ h => by cases h) d Γ rfl
    exact ⟨castCutel (by simp only [Multiset.cons_add, zero_add]) d', by
      rw [heightCutel_cast]; exact h⟩
  · obtain ⟨d', h⟩ := invLeftCutel (.disj A B) (B ::ₘ 0) (fun _ h => by cases h)
      (fun h => by cases h) (fun _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ e2 h => by
        cases h
        exact ⟨castCutel (by simp only [Multiset.cons_add, zero_add]) e2, by
          rw [heightCutel_cast]; omega⟩)
      (fun _ _ _ _ _ _ h => by cases h) d Γ rfl
    exact ⟨castCutel (by simp only [Multiset.cons_add, zero_add]) d', by
      rw [heightCutel_cast]; exact h⟩

theorem invImpLCutel {wc : Bool} {Γ : Multiset FmCuho} {A B C : FmCuho}
    (d : DerivCutel wc (.imp A B ::ₘ Γ) C) :
    ∃ d' : DerivCutel wc (B ::ₘ Γ) C, heightCutel d' ≤ heightCutel d := by
  obtain ⟨d', h⟩ := invLeftCutel (.imp A B) (B ::ₘ 0) (fun _ h => by cases h)
    (fun h => by cases h) (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ e2 h => by
      cases h
      exact ⟨castCutel (by simp only [Multiset.cons_add, zero_add]) e2, by
        rw [heightCutel_cast]; omega⟩) d Γ rfl
  exact ⟨castCutel (by simp only [Multiset.cons_add, zero_add]) d', by
    rw [heightCutel_cast]; exact h⟩

theorem invImpRCutel {wc : Bool} {Γ : Multiset FmCuho} {A B : FmCuho}
    (d : DerivCutel wc Γ (.imp A B)) :
    ∃ d' : DerivCutel wc (A ::ₘ Γ) B, heightCutel d' ≤ heightCutel d := by
  obtain ⟨d', h⟩ := invRightCutel (.imp A B) B (A ::ₘ 0) (fun _ h => by cases h)
    (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (fun _ _ _ e h => by
      cases h
      exact ⟨castCutel (by simp only [Multiset.cons_add, zero_add]) e, by
        rw [heightCutel_cast]; omega⟩) d rfl
  exact ⟨castCutel (by simp only [Multiset.cons_add, zero_add]) d', by
    rw [heightCutel_cast]; exact h⟩

theorem invAndRCutel {wc : Bool} {Γ : Multiset FmCuho} {A B : FmCuho}
    (d : DerivCutel wc Γ (.conj A B)) :
    (∃ d' : DerivCutel wc Γ A, heightCutel d' ≤ heightCutel d) ∧
      ∃ d' : DerivCutel wc Γ B, heightCutel d' ≤ heightCutel d := by
  constructor
  · obtain ⟨d', h⟩ := invRightCutel (.conj A B) A 0 (fun _ h => by cases h)
      (fun _ _ _ e1 _ h => by
        cases h
        exact ⟨castCutel (zero_add _).symm e1, by rw [heightCutel_cast]; omega⟩)
      (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) d rfl
    exact ⟨castCutel (zero_add Γ) d', by rw [heightCutel_cast]; exact h⟩
  · obtain ⟨d', h⟩ := invRightCutel (.conj A B) B 0 (fun _ h => by cases h)
      (fun _ _ _ _ e2 h => by
        cases h
        exact ⟨castCutel (zero_add _).symm e2, by rw [heightCutel_cast]; omega⟩)
      (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) d rfl
    exact ⟨castCutel (zero_add Γ) d', by rw [heightCutel_cast]; exact h⟩

/-- **Proposition (Inversion).** Let `h` be the height of a derivation of the sequent on the
left. Each sequent on the right has a derivation of height at most `h`.
1. From `Γ, A ∧ B ⇒ C`, the sequent `Γ, A, B ⇒ C`.
2. From `Γ, A ∨ B ⇒ C`, the sequents `Γ, A ⇒ C` and `Γ, B ⇒ C`.
3. From `Γ, A → B ⇒ C`, the sequent `Γ, B ⇒ C`.
4. From `Γ ⇒ A → B`, the sequent `Γ, A ⇒ B`.
5. From `Γ ⇒ A ∧ B`, the sequents `Γ ⇒ A` and `Γ ⇒ B`.

In Lean: this holds in LJ and in LJ + Cut. -/
@[book "prop:cutel-inversion"]
theorem inversionCutel {wc : Bool} (Γ : Multiset FmCuho) (A B C : FmCuho) :
    (∀ d : DerivCutel wc (.conj A B ::ₘ Γ) C,
      ∃ d' : DerivCutel wc (A ::ₘ B ::ₘ Γ) C, heightCutel d' ≤ heightCutel d) ∧
    (∀ d : DerivCutel wc (.disj A B ::ₘ Γ) C,
      (∃ d' : DerivCutel wc (A ::ₘ Γ) C, heightCutel d' ≤ heightCutel d) ∧
        ∃ d' : DerivCutel wc (B ::ₘ Γ) C, heightCutel d' ≤ heightCutel d) ∧
    (∀ d : DerivCutel wc (.imp A B ::ₘ Γ) C,
      ∃ d' : DerivCutel wc (B ::ₘ Γ) C, heightCutel d' ≤ heightCutel d) ∧
    (∀ d : DerivCutel wc Γ (.imp A B),
      ∃ d' : DerivCutel wc (A ::ₘ Γ) B, heightCutel d' ≤ heightCutel d) ∧
    (∀ d : DerivCutel wc Γ (.conj A B),
      (∃ d' : DerivCutel wc Γ A, heightCutel d' ≤ heightCutel d) ∧
        ∃ d' : DerivCutel wc Γ B, heightCutel d' ≤ heightCutel d) :=
  ⟨invAndLCutel, invOrLCutel, invImpLCutel, invImpRCutel, invAndRCutel⟩

/-! ### Admissibility of weakening and contraction -/

/-- Proves an equality of two multisets that have the same elements with the same counts. -/
local macro "cutel_perm" : tactic =>
  `(tactic| first | rfl | (simp only [← Multiset.singleton_add]; abel))

theorem heightPosCutel {wc : Bool} {Γ : Multiset FmCuho} {C : FmCuho} (d : DerivCutel wc Γ C) :
    0 < heightCutel d := by
  cases d <;> simp [heightCutel]

theorem consEqTwoCutel {F A : FmCuho} {Γ0 Γ : Multiset FmCuho} (e : F ::ₘ Γ0 = A ::ₘ A ::ₘ Γ) :
    (F = A ∧ Γ0 = A ::ₘ Γ) ∨ ∃ cs, Γ0 = A ::ₘ A ::ₘ cs ∧ Γ = F ::ₘ cs := by
  rcases Multiset.cons_eq_cons.1 e with ⟨h1, h2⟩ | ⟨hne, cs, h1, h2⟩
  · exact .inl ⟨h1, h2⟩
  · rcases Multiset.cons_eq_cons.1 h2 with ⟨h3, -⟩ | ⟨-, cs', h3, h4⟩
    · exact absurd h3.symm hne
    · exact .inr ⟨cs', by rw [h1, h4], h3⟩

theorem contractAuxCutel {wc : Bool} (n : ℕ) :
    ∀ {Γ' : Multiset FmCuho} {C : FmCuho} (d : DerivCutel wc Γ' C), heightCutel d ≤ n →
      ∀ (A : FmCuho) (Γ : Multiset FmCuho), Γ' = A ::ₘ A ::ₘ Γ →
        ∃ d' : DerivCutel wc (A ::ₘ Γ) C, heightCutel d' ≤ heightCutel d := by
  induction n with
  | zero =>
    intro Γ' C d hn
    exact absurd (lt_of_lt_of_le (heightPosCutel d) hn) (Nat.lt_irrefl 0)
  | succ m ih =>
    intro Γ' C d hn A Γ e
    cases d with
    | ax _ p =>
      rcases consEqTwoCutel e with ⟨rfl, rfl⟩ | ⟨cs, rfl, rfl⟩
      · exact ⟨.ax Γ p, Nat.le_refl 1⟩
      · exact ⟨castCutel (by cutel_perm) (.ax (A ::ₘ cs) p), by
          rw [heightCutel_cast]; exact Nat.le_refl 1⟩
    | botL _ _ =>
      rcases consEqTwoCutel e with ⟨rfl, rfl⟩ | ⟨cs, rfl, rfl⟩
      · exact ⟨.botL Γ _, Nat.le_refl 1⟩
      · exact ⟨castCutel (by cutel_perm) (.botL (A ::ₘ cs) _), by
          rw [heightCutel_cast]; exact Nat.le_refl 1⟩
    | andR d1 d2 =>
      simp only [heightCutel] at hn
      obtain ⟨f1, h1⟩ := ih d1 (by omega) A Γ e
      obtain ⟨f2, h2⟩ := ih d2 (by omega) A Γ e
      exact ⟨.andR f1 f2, by simp only [heightCutel]; omega⟩
    | @andL _ B1 B2 _ d0 =>
      simp only [heightCutel] at hn
      rcases consEqTwoCutel e with ⟨rfl, rfl⟩ | ⟨cs, rfl, rfl⟩
      · obtain ⟨d1, h1⟩ := invAndLCutel (Γ := B1 ::ₘ B2 ::ₘ Γ)
          (castCutel (Δ := .conj B1 B2 ::ₘ B1 ::ₘ B2 ::ₘ Γ) (by cutel_perm) d0)
        rw [heightCutel_cast] at h1
        obtain ⟨d2, h2⟩ := ih (castCutel (Δ := B1 ::ₘ B1 ::ₘ (B2 ::ₘ B2 ::ₘ Γ)) (by cutel_perm) d1)
          (by rw [heightCutel_cast]; omega) B1 (B2 ::ₘ B2 ::ₘ Γ) rfl
        rw [heightCutel_cast] at h2
        obtain ⟨d3, h3⟩ := ih (castCutel (Δ := B2 ::ₘ B2 ::ₘ (B1 ::ₘ Γ)) (by cutel_perm) d2)
          (by rw [heightCutel_cast]; omega) B2 (B1 ::ₘ Γ) rfl
        rw [heightCutel_cast] at h3
        exact ⟨.andL (castCutel (Δ := B1 ::ₘ B2 ::ₘ Γ) (by cutel_perm) d3), by
          simp only [heightCutel_cast, heightCutel]; omega⟩
      · obtain ⟨d1, h1⟩ := ih (castCutel (Δ := A ::ₘ A ::ₘ (B1 ::ₘ B2 ::ₘ cs)) (by cutel_perm) d0)
          (by rw [heightCutel_cast]; omega) A (B1 ::ₘ B2 ::ₘ cs) rfl
        rw [heightCutel_cast] at h1
        exact ⟨castCutel (by cutel_perm)
          (.andL (castCutel (Δ := B1 ::ₘ B2 ::ₘ A ::ₘ cs) (by cutel_perm) d1)), by
            simp only [heightCutel_cast, heightCutel]; omega⟩
    | orR1 d0 =>
      simp only [heightCutel] at hn
      obtain ⟨f, h⟩ := ih d0 (by omega) A Γ e
      exact ⟨.orR1 f, by simp only [heightCutel]; omega⟩
    | orR2 d0 =>
      simp only [heightCutel] at hn
      obtain ⟨f, h⟩ := ih d0 (by omega) A Γ e
      exact ⟨.orR2 f, by simp only [heightCutel]; omega⟩
    | @orL _ B1 B2 _ d1 d2 =>
      simp only [heightCutel] at hn
      rcases consEqTwoCutel e with ⟨rfl, rfl⟩ | ⟨cs, rfl, rfl⟩
      · obtain ⟨e1, h1⟩ := (invOrLCutel (Γ := B1 ::ₘ Γ)
          (castCutel (Δ := .disj B1 B2 ::ₘ B1 ::ₘ Γ) (by cutel_perm) d1)).1
        obtain ⟨e2, h2⟩ := (invOrLCutel (Γ := B2 ::ₘ Γ)
          (castCutel (Δ := .disj B1 B2 ::ₘ B2 ::ₘ Γ) (by cutel_perm) d2)).2
        rw [heightCutel_cast] at h1 h2
        obtain ⟨f1, k1⟩ := ih e1 (by omega) B1 Γ rfl
        obtain ⟨f2, k2⟩ := ih e2 (by omega) B2 Γ rfl
        exact ⟨.orL f1 f2, by simp only [heightCutel]; omega⟩
      · obtain ⟨f1, k1⟩ := ih (castCutel (Δ := A ::ₘ A ::ₘ (B1 ::ₘ cs)) (by cutel_perm) d1)
          (by rw [heightCutel_cast]; omega) A (B1 ::ₘ cs) rfl
        obtain ⟨f2, k2⟩ := ih (castCutel (Δ := A ::ₘ A ::ₘ (B2 ::ₘ cs)) (by cutel_perm) d2)
          (by rw [heightCutel_cast]; omega) A (B2 ::ₘ cs) rfl
        rw [heightCutel_cast] at k1 k2
        exact ⟨castCutel (by cutel_perm)
          (.orL (castCutel (Δ := B1 ::ₘ A ::ₘ cs) (by cutel_perm) f1)
            (castCutel (Δ := B2 ::ₘ A ::ₘ cs) (by cutel_perm) f2)), by
              simp only [heightCutel_cast, heightCutel]; omega⟩
    | @impR _ B1 _ d0 =>
      simp only [heightCutel] at hn
      subst e
      obtain ⟨f, h⟩ := ih (castCutel (Δ := A ::ₘ A ::ₘ (B1 ::ₘ Γ)) (by cutel_perm) d0)
        (by rw [heightCutel_cast]; omega) A (B1 ::ₘ Γ) rfl
      rw [heightCutel_cast] at h
      exact ⟨.impR (castCutel (Δ := B1 ::ₘ A ::ₘ Γ) (by cutel_perm) f), by
        simp only [heightCutel_cast, heightCutel]; omega⟩
    | @impL _ B1 B2 _ d1 d2 =>
      simp only [heightCutel] at hn
      rcases consEqTwoCutel e with ⟨rfl, rfl⟩ | ⟨cs, rfl, rfl⟩
      · obtain ⟨f1, k1⟩ := ih d1 (by omega) (.imp B1 B2) Γ rfl
        obtain ⟨e2, h2⟩ := invImpLCutel (Γ := B2 ::ₘ Γ)
          (castCutel (Δ := .imp B1 B2 ::ₘ B2 ::ₘ Γ) (by cutel_perm) d2)
        rw [heightCutel_cast] at h2
        obtain ⟨f2, k2⟩ := ih e2 (by omega) B2 Γ rfl
        exact ⟨.impL f1 f2, by simp only [heightCutel]; omega⟩
      · obtain ⟨f1, k1⟩ := ih (castCutel (Δ := A ::ₘ A ::ₘ (.imp B1 B2 ::ₘ cs)) (by cutel_perm) d1)
          (by rw [heightCutel_cast]; omega) A (.imp B1 B2 ::ₘ cs) rfl
        obtain ⟨f2, k2⟩ := ih (castCutel (Δ := A ::ₘ A ::ₘ (B2 ::ₘ cs)) (by cutel_perm) d2)
          (by rw [heightCutel_cast]; omega) A (B2 ::ₘ cs) rfl
        rw [heightCutel_cast] at k1 k2
        exact ⟨castCutel (by cutel_perm)
          (.impL (castCutel (Δ := .imp B1 B2 ::ₘ A ::ₘ cs) (by cutel_perm) f1)
            (castCutel (Δ := B2 ::ₘ A ::ₘ cs) (by cutel_perm) f2)), by
              simp only [heightCutel_cast, heightCutel]; omega⟩
    | @cut _ D _ hc d1 d2 =>
      simp only [heightCutel] at hn
      subst e
      obtain ⟨f1, k1⟩ := ih d1 (by omega) A Γ rfl
      obtain ⟨f2, k2⟩ := ih (castCutel (Δ := A ::ₘ A ::ₘ (D ::ₘ Γ)) (by cutel_perm) d2)
        (by rw [heightCutel_cast]; omega) A (D ::ₘ Γ) rfl
      rw [heightCutel_cast] at k2
      exact ⟨.cut hc f1 (castCutel (Δ := D ::ₘ A ::ₘ Γ) (by cutel_perm) f2), by
        simp only [heightCutel_cast, heightCutel]; omega⟩

/-- **Theorem (Weakening and contraction are admissible).** Weakening and contraction are
height-preserving admissible in LJ. A derivation of `Γ ⇒ C` of height `h` gives one of
`Γ, A ⇒ C` of height `h`, and a derivation of `Γ, A, A ⇒ C` of height `h` gives one of
`Γ, A ⇒ C` of height at most `h`.

In Lean: this holds in LJ and in LJ + Cut. -/
@[book "thm:cutel-admissible"]
theorem admissibleCutel {wc : Bool} :
    (∀ {Γ : Multiset FmCuho} {C : FmCuho} (A : FmCuho) (d : DerivCutel wc Γ C),
      ∃ d' : DerivCutel wc (A ::ₘ Γ) C, heightCutel d' = heightCutel d) ∧
    (∀ {Γ : Multiset FmCuho} {C : FmCuho} (A : FmCuho) (d : DerivCutel wc (A ::ₘ A ::ₘ Γ) C),
      ∃ d' : DerivCutel wc (A ::ₘ Γ) C, heightCutel d' ≤ heightCutel d) :=
  ⟨fun A d => weakenCutel A d, fun A d => contractAuxCutel _ d le_rfl A _ rfl⟩

/-! ### Natural deduction and LJ -/

theorem memConsCutel {Δ : Multiset FmCuho} {Γ : List FmCuho} (A : FmCuho)
    (h : ∀ X ∈ Δ, X ∈ Γ) : ∀ X ∈ A ::ₘ Δ, X ∈ A :: Γ := by
  intro X hX
  rcases Multiset.mem_cons.1 hX with rfl | hX
  · exact List.mem_cons.2 (Or.inl rfl)
  · exact List.mem_cons.2 (Or.inr (h X hX))

theorem ndCuho_of_derivCutel {Δ : Multiset FmCuho} {C : FmCuho} (d : DerivCutel true Δ C) :
    ∀ Γ : List FmCuho, (∀ X ∈ Δ, X ∈ Γ) → NdCuho false Γ C := by
  induction d with
  | ax Γ0 p =>
    intro Γ h
    exact .hyp (h _ (Multiset.mem_cons.2 (Or.inl rfl)))
  | botL Γ0 C0 =>
    intro Γ h
    exact .botE (.hyp (h _ (Multiset.mem_cons.2 (Or.inl rfl))))
  | andR _ _ ih1 ih2 =>
    intro Γ h
    exact .andI (ih1 Γ h) (ih2 Γ h)
  | @andL Γ0 A B C0 d ih =>
    intro Γ h
    have hc : NdCuho false Γ (.conj A B) := .hyp (h _ (Multiset.mem_cons.2 (Or.inl rfl)))
    have h1 := ih (A :: B :: Γ)
      (memConsCutel A (memConsCutel B fun X hX => h X (Multiset.mem_cons_of_mem hX)))
    exact .impE (.impE (.impI (.impI h1)) (.andE2 hc)) (.andE1 hc)
  | orR1 _ ih =>
    intro Γ h
    exact .orI1 (ih Γ h)
  | orR2 _ ih =>
    intro Γ h
    exact .orI2 (ih Γ h)
  | @orL Γ0 A B C0 d1 d2 ih1 ih2 =>
    intro Γ h
    have hs : ∀ X ∈ Γ0, X ∈ Γ := fun X hX => h X (Multiset.mem_cons_of_mem hX)
    exact .orE (.hyp (h _ (Multiset.mem_cons.2 (Or.inl rfl)))) (ih1 (A :: Γ) (memConsCutel A hs))
      (ih2 (B :: Γ) (memConsCutel B hs))
  | @impR Γ0 A B d ih =>
    intro Γ h
    exact .impI (ih (A :: Γ) (memConsCutel A h))
  | @impL Γ0 A B C0 d1 d2 ih1 ih2 =>
    intro Γ h
    have hs : ∀ X ∈ Γ0, X ∈ Γ := fun X hX => h X (Multiset.mem_cons_of_mem hX)
    have hab : NdCuho false Γ (.imp A B) := .hyp (h _ (Multiset.mem_cons.2 (Or.inl rfl)))
    exact .impE (.impI (ih2 (B :: Γ) (memConsCutel B hs))) (.impE hab (ih1 Γ h))
  | @cut Γ0 D C0 _ d1 d2 ih1 ih2 =>
    intro Γ h
    exact .impE (.impI (ih2 (D :: Γ) (memConsCutel D h))) (ih1 Γ h)

theorem derivCutel_of_ndCuho {Γ : List FmCuho} {C : FmCuho} (h : NdCuho false Γ C) :
    Nonempty (DerivCutel true (Γ : Multiset FmCuho) C) := by
  induction h with
  | hyp h => exact idMemCutel (Multiset.mem_coe.2 h)
  | @impI Γ A B _ ih =>
    obtain ⟨d⟩ := ih
    exact ⟨.impR (castCutel (Multiset.cons_coe A Γ).symm d)⟩
  | @impE Γ A B _ _ ih1 ih2 =>
    obtain ⟨d1⟩ := ih1
    obtain ⟨d2⟩ := ih2
    obtain ⟨d3, -⟩ := weakenCutel (.imp A B) d2
    obtain ⟨d4⟩ := identityGenCutel true B (Γ : Multiset FmCuho)
    exact ⟨.cut rfl d1 (.impL d3 d4)⟩
  | andI _ _ ih1 ih2 =>
    obtain ⟨d1⟩ := ih1
    obtain ⟨d2⟩ := ih2
    exact ⟨.andR d1 d2⟩
  | @andE1 Γ A B _ ih =>
    obtain ⟨d⟩ := ih
    obtain ⟨e⟩ := identityGenCutel true A (B ::ₘ (Γ : Multiset FmCuho))
    exact ⟨.cut rfl d (.andL e)⟩
  | @andE2 Γ A B _ ih =>
    obtain ⟨d⟩ := ih
    obtain ⟨e⟩ := identityGenCutel true B (A ::ₘ (Γ : Multiset FmCuho))
    exact ⟨.cut rfl d (.andL (castCutel (Multiset.cons_swap _ _ _) e))⟩
  | orI1 _ ih =>
    obtain ⟨d⟩ := ih
    exact ⟨.orR1 d⟩
  | orI2 _ ih =>
    obtain ⟨d⟩ := ih
    exact ⟨.orR2 d⟩
  | @orE Γ A B C _ _ _ ih ih1 ih2 =>
    obtain ⟨d⟩ := ih
    obtain ⟨d1⟩ := ih1
    obtain ⟨d2⟩ := ih2
    exact ⟨.cut rfl d (.orL (castCutel (Multiset.cons_coe A Γ).symm d1)
      (castCutel (Multiset.cons_coe B Γ).symm d2))⟩
  | @botE Γ A _ ih =>
    obtain ⟨d⟩ := ih
    exact ⟨.cut rfl d (.botL _ A)⟩
  | raa hc _ _ => cases hc

/-- **Theorem (Natural deduction and LJ).**
1. If `g ⊢ M : C`, then `Γ ⇒ C` has a derivation in LJ + Cut with one cut for each elimination
of `M` whose major part is not a variable.
2. If `Γ ⇒ C` has a derivation in LJ + Cut, then `g ⊢ M : C` for a proof term `M`, and if the
derivation has no cut, `M` is normal.

So `Γ ⇒ C` is derivable in LJ + Cut if and only if `C` has an intuitionistic derivation from
`Γ`.

In Lean: the last sentence, for a list `Γ` of assumptions, and the same with a proof term `M`
in place of the derivation, where the context `g` of `M` is the list `Γ`. The number of cuts in
part 1 and the normal term in part 2 are not stated. -/
@[book "thm:cutel-translation"]
theorem translationCutel (Γ : List FmCuho) (C : FmCuho) :
    (Nonempty (DerivCutel true (Γ : Multiset FmCuho) C) ↔ NdCuho false Γ C) ∧
      (Nonempty (DerivCutel true (Γ : Multiset FmCuho) C) ↔ ∃ M, HasTypeCuho Γ M C) := by
  have h : Nonempty (DerivCutel true (Γ : Multiset FmCuho) C) ↔ NdCuho false Γ C :=
    ⟨fun ⟨d⟩ => ndCuho_of_derivCutel d Γ fun _ hX => Multiset.mem_coe.1 hX,
      derivCutel_of_ndCuho⟩
  exact ⟨h, h.trans ndCuho_iff_exists_hasType⟩

/-! ### The subformula and disjunction properties -/

/-- `SubfmCutel A B` says that `A` is a subformula of `B`. -/
inductive SubfmCutel : FmCuho → FmCuho → Prop
  | refl (A : FmCuho) : SubfmCutel A A
  | conjL {A B C : FmCuho} : SubfmCutel A B → SubfmCutel A (.conj B C)
  | conjR {A B C : FmCuho} : SubfmCutel A C → SubfmCutel A (.conj B C)
  | disjL {A B C : FmCuho} : SubfmCutel A B → SubfmCutel A (.disj B C)
  | disjR {A B C : FmCuho} : SubfmCutel A C → SubfmCutel A (.disj B C)
  | impL {A B C : FmCuho} : SubfmCutel A B → SubfmCutel A (.imp B C)
  | impR {A B C : FmCuho} : SubfmCutel A C → SubfmCutel A (.imp B C)

theorem subfmCutel_trans {A B C : FmCuho} (h1 : SubfmCutel A B) (h2 : SubfmCutel B C) :
    SubfmCutel A C := by
  induction h2 with
  | refl => exact h1
  | conjL _ ih => exact .conjL ih
  | conjR _ ih => exact .conjR ih
  | disjL _ ih => exact .disjL ih
  | disjR _ ih => exact .disjR ih
  | impL _ ih => exact .impL ih
  | impR _ ih => exact .impR ih

/-- `occCutel d A` says that the formula `A` occurs in a sequent of the derivation `d`. -/
def occCutel {wc : Bool} {Γ : Multiset FmCuho} {C : FmCuho} (d : DerivCutel wc Γ C)
    (A : FmCuho) : Prop :=
  A ∈ Γ ∨ A = C ∨
    match d with
    | .ax _ _ => False
    | .botL _ _ => False
    | .andR d e => occCutel d A ∨ occCutel e A
    | .andL d => occCutel d A
    | .orR1 d => occCutel d A
    | .orR2 d => occCutel d A
    | .orL d e => occCutel d A ∨ occCutel e A
    | .impR d => occCutel d A
    | .impL d e => occCutel d A ∨ occCutel e A
    | .cut _ d e => occCutel d A ∨ occCutel e A

theorem subStepCutel {Γ Γp : Multiset FmCuho} {C Cp A : FmCuho}
    (hp : ∀ X, X ∈ Γp ∨ X = Cp → ∃ Y, (Y ∈ Γ ∨ Y = C) ∧ SubfmCutel X Y)
    (h : ∃ B, (B ∈ Γp ∨ B = Cp) ∧ SubfmCutel A B) :
    ∃ B, (B ∈ Γ ∨ B = C) ∧ SubfmCutel A B := by
  obtain ⟨B, hB, hAB⟩ := h
  obtain ⟨Y, hY, hBY⟩ := hp B hB
  exact ⟨Y, hY, subfmCutel_trans hAB hBY⟩

theorem subSameCutel {Γ : Multiset FmCuho} {C Cp : FmCuho} (hC : SubfmCutel Cp C) :
    ∀ X, X ∈ Γ ∨ X = Cp → ∃ Y, (Y ∈ Γ ∨ Y = C) ∧ SubfmCutel X Y := by
  intro X hX
  rcases hX with hX | rfl
  · exact ⟨X, Or.inl hX, .refl X⟩
  · exact ⟨C, Or.inr rfl, hC⟩

theorem subConsCutel {Γ : Multiset FmCuho} {C Cp A F : FmCuho} (hA : SubfmCutel A F)
    (hC : SubfmCutel Cp C) :
    ∀ X, X ∈ A ::ₘ Γ ∨ X = Cp → ∃ Y, (Y ∈ F ::ₘ Γ ∨ Y = C) ∧ SubfmCutel X Y := by
  intro X hX
  rcases hX with hX | rfl
  · rcases Multiset.mem_cons.1 hX with rfl | hX
    · exact ⟨F, Or.inl (Multiset.mem_cons.2 (Or.inl rfl)), hA⟩
    · exact ⟨X, Or.inl (Multiset.mem_cons_of_mem hX), .refl X⟩
  · exact ⟨C, Or.inr rfl, hC⟩

/-- **Proposition (Subformula property).** Every formula in a derivation in LJ is a subformula
of a formula of its end sequent. -/
@[book "prop:cutel-subformula"]
theorem subformulaCutel {Γ : Multiset FmCuho} {C : FmCuho} (d : DerivCutel false Γ C) :
    ∀ A, occCutel d A → ∃ B, (B ∈ Γ ∨ B = C) ∧ SubfmCutel A B := by
  induction d with
  | ax Γ0 p =>
    intro A h
    rcases h with h | h | h
    · exact ⟨A, Or.inl h, .refl A⟩
    · exact ⟨A, Or.inr h, .refl A⟩
    · cases h
  | botL Γ0 C0 =>
    intro A h
    rcases h with h | h | h
    · exact ⟨A, Or.inl h, .refl A⟩
    · exact ⟨A, Or.inr h, .refl A⟩
    · cases h
  | andR _ _ ih1 ih2 =>
    intro A h
    rcases h with h | h | h
    · exact ⟨A, Or.inl h, .refl A⟩
    · exact ⟨A, Or.inr h, .refl A⟩
    rcases h with h | h
    · exact subStepCutel (subSameCutel (.conjL (.refl _))) (ih1 A h)
    · exact subStepCutel (subSameCutel (.conjR (.refl _))) (ih2 A h)
  | @andL Γ0 A' B' C0 d ih =>
    intro A h
    rcases h with h | h | h
    · exact ⟨A, Or.inl h, .refl A⟩
    · exact ⟨A, Or.inr h, .refl A⟩
    refine subStepCutel (fun X hX => ?_) (ih A h)
    rcases hX with hX | rfl
    · rcases Multiset.mem_cons.1 hX with rfl | hX
      · exact ⟨_, Or.inl (Multiset.mem_cons.2 (Or.inl rfl)), .conjL (.refl _)⟩
      · rcases Multiset.mem_cons.1 hX with rfl | hX
        · exact ⟨_, Or.inl (Multiset.mem_cons.2 (Or.inl rfl)), .conjR (.refl _)⟩
        · exact ⟨X, Or.inl (Multiset.mem_cons_of_mem hX), .refl X⟩
    · exact ⟨X, Or.inr rfl, .refl X⟩
  | orR1 _ ih =>
    intro A h
    rcases h with h | h | h
    · exact ⟨A, Or.inl h, .refl A⟩
    · exact ⟨A, Or.inr h, .refl A⟩
    · exact subStepCutel (subSameCutel (.disjL (.refl _))) (ih A h)
  | orR2 _ ih =>
    intro A h
    rcases h with h | h | h
    · exact ⟨A, Or.inl h, .refl A⟩
    · exact ⟨A, Or.inr h, .refl A⟩
    · exact subStepCutel (subSameCutel (.disjR (.refl _))) (ih A h)
  | orL _ _ ih1 ih2 =>
    intro A h
    rcases h with h | h | h
    · exact ⟨A, Or.inl h, .refl A⟩
    · exact ⟨A, Or.inr h, .refl A⟩
    rcases h with h | h
    · exact subStepCutel (subConsCutel (.disjL (.refl _)) (.refl _)) (ih1 A h)
    · exact subStepCutel (subConsCutel (.disjR (.refl _)) (.refl _)) (ih2 A h)
  | @impR Γ0 A' B' d ih =>
    intro A h
    rcases h with h | h | h
    · exact ⟨A, Or.inl h, .refl A⟩
    · exact ⟨A, Or.inr h, .refl A⟩
    refine subStepCutel (fun X hX => ?_) (ih A h)
    rcases hX with hX | rfl
    · rcases Multiset.mem_cons.1 hX with rfl | hX
      · exact ⟨_, Or.inr rfl, .impL (.refl _)⟩
      · exact ⟨X, Or.inl hX, .refl X⟩
    · exact ⟨_, Or.inr rfl, .impR (.refl _)⟩
  | @impL Γ0 A' B' C0 d1 d2 ih1 ih2 =>
    intro A h
    rcases h with h | h | h
    · exact ⟨A, Or.inl h, .refl A⟩
    · exact ⟨A, Or.inr h, .refl A⟩
    rcases h with h | h
    · refine subStepCutel (fun X hX => ?_) (ih1 A h)
      rcases hX with hX | rfl
      · exact ⟨X, Or.inl hX, .refl X⟩
      · exact ⟨_, Or.inl (Multiset.mem_cons.2 (Or.inl rfl)), .impL (.refl _)⟩
    · exact subStepCutel (subConsCutel (.impR (.refl _)) (.refl _)) (ih2 A h)
  | cut hc _ _ _ _ => cases hc

theorem disjAuxCutel {A B : FmCuho} {Γ : Multiset FmCuho} {C : FmCuho}
    (d : DerivCutel false Γ C) (hΓ : Γ = 0) (hC : C = .disj A B) :
    Nonempty (DerivCutel false 0 A) ∨ Nonempty (DerivCutel false 0 B) := by
  cases d with
  | ax _ _ => exact absurd hΓ Multiset.cons_ne_zero
  | botL _ _ => exact absurd hΓ Multiset.cons_ne_zero
  | andR _ _ => cases hC
  | andL _ => exact absurd hΓ Multiset.cons_ne_zero
  | orR1 d =>
    cases hC
    subst hΓ
    exact Or.inl ⟨d⟩
  | orR2 d =>
    cases hC
    subst hΓ
    exact Or.inr ⟨d⟩
  | orL _ _ => exact absurd hΓ Multiset.cons_ne_zero
  | impR _ => cases hC
  | impL _ _ => exact absurd hΓ Multiset.cons_ne_zero
  | cut hc _ _ => cases hc

/-- **Proposition (Disjunction property).** If `⇒ A ∨ B` is derivable in LJ + Cut, then `⇒ A`
or `⇒ B` is derivable.

In Lean: stated for a derivation in LJ, that is without cuts; the step from LJ + Cut to LJ is
the Hauptsatz, which is not stated here. -/
@[book "prop:cutel-disjunction"]
theorem disjunctionCutel {A B : FmCuho} (d : DerivCutel false 0 (.disj A B)) :
    Nonempty (DerivCutel false 0 A) ∨ Nonempty (DerivCutel false 0 B) :=
  disjAuxCutel d rfl rfl

/-! ### The calculus G4ip -/

/-- **Definition (G4ip).** The calculus G4ip has the axiom, L⊥, the right rules and the rules
L∧ and L∨ of LJ. In place of L→ it has four rules, by the form of the formula on the left of the
implication, where `p` is an atom: from `Γ, p, E ⇒ C` infer `Γ, p, p → E ⇒ C` (L0→); from
`Γ, A → (B → E) ⇒ C` infer `Γ, (A ∧ B) → E ⇒ C` (L∧→); from `Γ, A → E, B → E ⇒ C` infer
`Γ, (A ∨ B) → E ⇒ C` (L∨→); and from `Γ, B → E ⇒ A → B` and `Γ, E ⇒ C` infer
`Γ, (A → B) → E ⇒ C` (L→→).

In Lean: `G4Cutel Γ C` says that `Γ ⇒ C` is derivable in G4ip. -/
@[book "def:cutel-g4ip"]
inductive G4Cutel : Multiset FmCuho → FmCuho → Prop
  | ax (Γ : Multiset FmCuho) (p : ℕ) : G4Cutel (.atom p ::ₘ Γ) (.atom p)
  | botL (Γ : Multiset FmCuho) (C : FmCuho) : G4Cutel (.bot ::ₘ Γ) C
  | andR {Γ : Multiset FmCuho} {A B : FmCuho} : G4Cutel Γ A → G4Cutel Γ B → G4Cutel Γ (.conj A B)
  | andL {Γ : Multiset FmCuho} {A B C : FmCuho} :
      G4Cutel (A ::ₘ B ::ₘ Γ) C → G4Cutel (.conj A B ::ₘ Γ) C
  | orR1 {Γ : Multiset FmCuho} {A B : FmCuho} : G4Cutel Γ A → G4Cutel Γ (.disj A B)
  | orR2 {Γ : Multiset FmCuho} {A B : FmCuho} : G4Cutel Γ B → G4Cutel Γ (.disj A B)
  | orL {Γ : Multiset FmCuho} {A B C : FmCuho} :
      G4Cutel (A ::ₘ Γ) C → G4Cutel (B ::ₘ Γ) C → G4Cutel (.disj A B ::ₘ Γ) C
  | impR {Γ : Multiset FmCuho} {A B : FmCuho} : G4Cutel (A ::ₘ Γ) B → G4Cutel Γ (.imp A B)
  | atomImpL {Γ : Multiset FmCuho} {p : ℕ} {E C : FmCuho} :
      G4Cutel (.atom p ::ₘ E ::ₘ Γ) C → G4Cutel (.atom p ::ₘ .imp (.atom p) E ::ₘ Γ) C
  | andImpL {Γ : Multiset FmCuho} {A B E C : FmCuho} :
      G4Cutel (.imp A (.imp B E) ::ₘ Γ) C → G4Cutel (.imp (.conj A B) E ::ₘ Γ) C
  | orImpL {Γ : Multiset FmCuho} {A B E C : FmCuho} :
      G4Cutel (.imp A E ::ₘ .imp B E ::ₘ Γ) C → G4Cutel (.imp (.disj A B) E ::ₘ Γ) C
  | impImpL {Γ : Multiset FmCuho} {A B E C : FmCuho} :
      G4Cutel (.imp B E ::ₘ Γ) (.imp A B) → G4Cutel (E ::ₘ Γ) C →
        G4Cutel (.imp (.imp A B) E ::ₘ Γ) C

/-- `G4PremCutel P S` says that `P` is a premise of `S` in an instance of a rule of G4ip. -/
inductive G4PremCutel : SequentCutel → SequentCutel → Prop
  | andR1 (Γ : Multiset FmCuho) (A B : FmCuho) : G4PremCutel ⟨Γ, A⟩ ⟨Γ, .conj A B⟩
  | andR2 (Γ : Multiset FmCuho) (A B : FmCuho) : G4PremCutel ⟨Γ, B⟩ ⟨Γ, .conj A B⟩
  | andL (Γ : Multiset FmCuho) (A B C : FmCuho) :
      G4PremCutel ⟨A ::ₘ B ::ₘ Γ, C⟩ ⟨.conj A B ::ₘ Γ, C⟩
  | orR1 (Γ : Multiset FmCuho) (A B : FmCuho) : G4PremCutel ⟨Γ, A⟩ ⟨Γ, .disj A B⟩
  | orR2 (Γ : Multiset FmCuho) (A B : FmCuho) : G4PremCutel ⟨Γ, B⟩ ⟨Γ, .disj A B⟩
  | orL1 (Γ : Multiset FmCuho) (A B C : FmCuho) : G4PremCutel ⟨A ::ₘ Γ, C⟩ ⟨.disj A B ::ₘ Γ, C⟩
  | orL2 (Γ : Multiset FmCuho) (A B C : FmCuho) : G4PremCutel ⟨B ::ₘ Γ, C⟩ ⟨.disj A B ::ₘ Γ, C⟩
  | impR (Γ : Multiset FmCuho) (A B : FmCuho) : G4PremCutel ⟨A ::ₘ Γ, B⟩ ⟨Γ, .imp A B⟩
  | atomImpL (Γ : Multiset FmCuho) (p : ℕ) (E C : FmCuho) :
      G4PremCutel ⟨.atom p ::ₘ E ::ₘ Γ, C⟩ ⟨.atom p ::ₘ .imp (.atom p) E ::ₘ Γ, C⟩
  | andImpL (Γ : Multiset FmCuho) (A B E C : FmCuho) :
      G4PremCutel ⟨.imp A (.imp B E) ::ₘ Γ, C⟩ ⟨.imp (.conj A B) E ::ₘ Γ, C⟩
  | orImpL (Γ : Multiset FmCuho) (A B E C : FmCuho) :
      G4PremCutel ⟨.imp A E ::ₘ .imp B E ::ₘ Γ, C⟩ ⟨.imp (.disj A B) E ::ₘ Γ, C⟩
  | impImpL1 (Γ : Multiset FmCuho) (A B E C : FmCuho) :
      G4PremCutel ⟨.imp B E ::ₘ Γ, .imp A B⟩ ⟨.imp (.imp A B) E ::ₘ Γ, C⟩
  | impImpL2 (Γ : Multiset FmCuho) (A B E C : FmCuho) :
      G4PremCutel ⟨E ::ₘ Γ, C⟩ ⟨.imp (.imp A B) E ::ₘ Γ, C⟩

/-- The weight of a formula: `w(p) = w(⊥) = 1`, `w(A ∧ B) = w(A) + w(B) + 2`,
`w(A ∨ B) = w(A) + w(B) + 1` and `w(A → B) = w(A) + w(B) + 1`. -/
def weightCutel : FmCuho → ℕ
  | .atom _ => 1
  | .bot => 1
  | .conj A B => weightCutel A + weightCutel B + 2
  | .disj A B => weightCutel A + weightCutel B + 1
  | .imp A B => weightCutel A + weightCutel B + 1

/-- The weight of a sequent `Γ ⇒ C`, the multiset of the weights of the formulas of `Γ` and
of `C`. -/
def seqWeightCutel (S : SequentCutel) : Multiset ℕ :=
  weightCutel S.right ::ₘ S.left.map weightCutel

theorem dmOneCutel {M N X Y : Multiset ℕ} {z : ℕ} (hM : M = Y + X) (hN : N = z ::ₘ X)
    (h : ∀ y ∈ Y, y < z) : Multiset.IsDershowitzMannaLT M N :=
  ⟨X, Y, {z}, by rw [Multiset.empty_eq_zero]; exact Multiset.singleton_ne_zero z,
    by rw [hM, add_comm], by rw [hN, ← Multiset.singleton_add, add_comm],
    fun y hy => ⟨z, Multiset.mem_singleton_self z, h y hy⟩⟩

theorem dmTwoCutel {M N X Y : Multiset ℕ} {c z : ℕ} (hM : M = Y + X) (hN : N = c ::ₘ z ::ₘ X)
    (h : ∀ y ∈ Y, y < z) : Multiset.IsDershowitzMannaLT M N :=
  ⟨X, Y, c ::ₘ {z}, by rw [Multiset.empty_eq_zero]; exact Multiset.cons_ne_zero,
    by rw [hM, add_comm], by rw [hN]; simp only [← Multiset.singleton_add]; abel,
    fun y hy => ⟨z, Multiset.mem_cons_of_mem (Multiset.mem_singleton_self z), h y hy⟩⟩

theorem memOneCutel {a z : ℕ} (h : a < z) : ∀ y ∈ a ::ₘ (0 : Multiset ℕ), y < z := by
  intro y hy
  rcases Multiset.mem_cons.1 hy with rfl | hy
  · exact h
  · simp at hy

theorem memTwoCutel {a b z : ℕ} (ha : a < z) (hb : b < z) :
    ∀ y ∈ a ::ₘ b ::ₘ (0 : Multiset ℕ), y < z := by
  intro y hy
  rcases Multiset.mem_cons.1 hy with rfl | hy
  · exact ha
  · exact memOneCutel hb y hy

theorem g4DecreaseCutel {P S : SequentCutel} (h : G4PremCutel P S) :
    Multiset.IsDershowitzMannaLT (seqWeightCutel P) (seqWeightCutel S) := by
  cases h with
  | andR1 Γ A B =>
    exact dmOneCutel (X := Γ.map weightCutel) (Y := weightCutel A ::ₘ 0)
      (z := weightCutel (.conj A B))
      (by simp only [seqWeightCutel, ← Multiset.singleton_add]; abel) rfl
      (memOneCutel (by change weightCutel A < weightCutel A + weightCutel B + 2; omega))
  | andR2 Γ A B =>
    exact dmOneCutel (X := Γ.map weightCutel) (Y := weightCutel B ::ₘ 0)
      (z := weightCutel (.conj A B))
      (by simp only [seqWeightCutel, ← Multiset.singleton_add]; abel) rfl
      (memOneCutel (by change weightCutel B < weightCutel A + weightCutel B + 2; omega))
  | andL Γ A B C =>
    exact dmOneCutel (X := weightCutel C ::ₘ Γ.map weightCutel)
      (Y := weightCutel A ::ₘ weightCutel B ::ₘ 0) (z := weightCutel (.conj A B))
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel)
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel)
      (memTwoCutel (by change weightCutel A < weightCutel A + weightCutel B + 2; omega)
        (by change weightCutel B < weightCutel A + weightCutel B + 2; omega))
  | orR1 Γ A B =>
    exact dmOneCutel (X := Γ.map weightCutel) (Y := weightCutel A ::ₘ 0)
      (z := weightCutel (.disj A B))
      (by simp only [seqWeightCutel, ← Multiset.singleton_add]; abel) rfl
      (memOneCutel (by change weightCutel A < weightCutel A + weightCutel B + 1; omega))
  | orR2 Γ A B =>
    exact dmOneCutel (X := Γ.map weightCutel) (Y := weightCutel B ::ₘ 0)
      (z := weightCutel (.disj A B))
      (by simp only [seqWeightCutel, ← Multiset.singleton_add]; abel) rfl
      (memOneCutel (by change weightCutel B < weightCutel A + weightCutel B + 1; omega))
  | orL1 Γ A B C =>
    exact dmOneCutel (X := weightCutel C ::ₘ Γ.map weightCutel) (Y := weightCutel A ::ₘ 0)
      (z := weightCutel (.disj A B))
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel)
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel)
      (memOneCutel (by change weightCutel A < weightCutel A + weightCutel B + 1; omega))
  | orL2 Γ A B C =>
    exact dmOneCutel (X := weightCutel C ::ₘ Γ.map weightCutel) (Y := weightCutel B ::ₘ 0)
      (z := weightCutel (.disj A B))
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel)
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel)
      (memOneCutel (by change weightCutel B < weightCutel A + weightCutel B + 1; omega))
  | impR Γ A B =>
    exact dmOneCutel (X := Γ.map weightCutel) (Y := weightCutel B ::ₘ weightCutel A ::ₘ 0)
      (z := weightCutel (.imp A B))
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel) rfl
      (memTwoCutel (by change weightCutel B < weightCutel A + weightCutel B + 1; omega)
        (by change weightCutel A < weightCutel A + weightCutel B + 1; omega))
  | atomImpL Γ p E C =>
    exact dmOneCutel (X := weightCutel C ::ₘ weightCutel (.atom p) ::ₘ Γ.map weightCutel)
      (Y := weightCutel E ::ₘ 0) (z := weightCutel (.imp (.atom p) E))
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel)
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel)
      (memOneCutel (by change weightCutel E < 1 + weightCutel E + 1; omega))
  | andImpL Γ A B E C =>
    exact dmOneCutel (X := weightCutel C ::ₘ Γ.map weightCutel)
      (Y := weightCutel (.imp A (.imp B E)) ::ₘ 0) (z := weightCutel (.imp (.conj A B) E))
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel)
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel)
      (memOneCutel (by
        change weightCutel A + (weightCutel B + weightCutel E + 1) + 1 <
          weightCutel A + weightCutel B + 2 + weightCutel E + 1
        omega))
  | orImpL Γ A B E C =>
    exact dmOneCutel (X := weightCutel C ::ₘ Γ.map weightCutel)
      (Y := weightCutel (.imp A E) ::ₘ weightCutel (.imp B E) ::ₘ 0)
      (z := weightCutel (.imp (.disj A B) E))
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel)
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel)
      (memTwoCutel
        (by
          change weightCutel A + weightCutel E + 1 <
            weightCutel A + weightCutel B + 1 + weightCutel E + 1
          omega)
        (by
          change weightCutel B + weightCutel E + 1 <
            weightCutel A + weightCutel B + 1 + weightCutel E + 1
          omega))
  | impImpL1 Γ A B E C =>
    exact dmTwoCutel (X := Γ.map weightCutel)
      (Y := weightCutel (.imp A B) ::ₘ weightCutel (.imp B E) ::ₘ 0) (c := weightCutel C)
      (z := weightCutel (.imp (.imp A B) E))
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel)
      (by simp only [seqWeightCutel, Multiset.map_cons])
      (memTwoCutel
        (by
          change weightCutel A + weightCutel B + 1 <
            weightCutel A + weightCutel B + 1 + weightCutel E + 1
          omega)
        (by
          change weightCutel B + weightCutel E + 1 <
            weightCutel A + weightCutel B + 1 + weightCutel E + 1
          omega))
  | impImpL2 Γ A B E C =>
    exact dmOneCutel (X := weightCutel C ::ₘ Γ.map weightCutel) (Y := weightCutel E ::ₘ 0)
      (z := weightCutel (.imp (.imp A B) E))
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel)
      (by
        simp only [seqWeightCutel, Multiset.map_cons]
        simp only [← Multiset.singleton_add]
        abel)
      (memOneCutel (by
        change weightCutel E < weightCutel A + weightCutel B + 1 + weightCutel E + 1
        omega))

/-- **Theorem (G4ip terminates).** For every rule of G4ip, the weight of each premise is smaller
in `≺` than the weight of the conclusion. So every branch of a derivation in G4ip, and every
branch of a search for one, is finite, and the search for a derivation of a sequent in G4ip
stops.

In Lean: the order `≺` is the order of Dershowitz and Manna,
`Multiset.IsDershowitzMannaLT`, and the finiteness of the branches is the well-foundedness of the
relation `G4PremCutel` between a premise and its conclusion. The search algorithm and the
finiteness of the search tree are not stated. -/
@[book "thm:cutel-g4ip-terminates"]
theorem g4ipTerminatesCutel :
    (∀ P S : SequentCutel, G4PremCutel P S →
      Multiset.IsDershowitzMannaLT (seqWeightCutel P) (seqWeightCutel S)) ∧
      WellFounded G4PremCutel :=
  ⟨fun _ _ h => g4DecreaseCutel h,
    Subrelation.wf (fun h => g4DecreaseCutel h)
      (InvImage.wf seqWeightCutel Multiset.wellFounded_isDershowitzMannaLT)⟩

end Math3.F7
