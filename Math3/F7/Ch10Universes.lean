/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Notation
import Mathlib.Order.Lattice
import Math3.Core

/-!
# F7 Chapter 10: Universes

The statements of Chapter 10 of F7 Type Theory.

Most statements of the chapter are about Lean itself, and they are stated with Lean's own sorts:
`ULift` and `PLift`, the rule of `imax` for Π-types, the impredicative `Prop`, proof irrelevance,
`Subsingleton.elim`, and the truncation of `∃`. The level expressions of the chapter are the
inductive type `LevelUniv` with its values at a valuation, next to Lean's own `Lean.Level`. The
test of subsingleton elimination is run on a summary of a declaration: whether it is in `Prop`,
and for each constructor the kind of each argument, a proof, an index or data.

Lean has no type of all types, so the paradox of Hurkens is stated in the Lean form of the
chapter: no type `V : Type` holds a code of each type of `Type` with a retraction. The proof is
the term of Hurkens with `El (code A)` in place of `A`, and it uses no axiom. The system λU⁻ of
the book is not modelled, so the theorem says nothing about λU⁻ itself, and nothing about normal
forms.

These statements are not stated here: `thm:univ-girard`, `thm:univ-level-decidable`,
`thm:univ-subsingleton`, `prop:univ-polymorphism`, `alg:univ-levels` and `alg:univ-hurkens`.
-/

namespace Math3.F7

universe u v w

/-! ### Cumulativity and lifting -/

/-- **Definition (cumulative universe).** A tower of universes `U_0 : U_1 : U_2 : ⋯` is
cumulative if each type of a universe is also a type of every universe above it: from
`Γ ⊢ A : U_i` and `i ≤ j` we may conclude `Γ ⊢ A : U_j`.

In Lean: a tower is given by the relation `inU i A`, which says that `A` is a type of `U_i`, with
the context taken into the type `T` of the judgements. Lean's own tower is not cumulative:
`ℕ : Type` and not `ℕ : Type 1`. -/
@[book "def:univ-cumulative"]
def CumulativeUniv {T : Type u} (inU : ℕ → T → Prop) : Prop :=
  ∀ (i j : ℕ) (A : T), inU i A → i ≤ j → inU j A

/-- **Proposition (lifting a type).** Let `α : Type u` and let `v` be a level. Then
`ULift.{v} α : Type (max u v)`, and the maps `ULift.up` and `ULift.down` are mutual inverses up
to definitional equality: `(ULift.up a).down ≡ a` for each `a : α`, and `ULift.up x.down ≡ x` for
each `x : ULift.{v} α`. The same holds for `PLift` with `α : Sort u` and the result in `Type u`.

In Lean: the universes are given by a type in `Type (max u v)` and one in `Type u` equal to the
lifts, and the four equations are proved by `rfl`, so they hold by definitional equality. -/
@[book "prop:univ-ulift"]
theorem uliftUniv (α : Type u) (β : Sort u) :
    (∃ T : Type (max u v), T = ULift.{v} α) ∧
    (∀ a : α, (ULift.up.{v} a).down = a) ∧ (∀ x : ULift.{v} α, ULift.up x.down = x) ∧
    (∃ T : Type u, T = PLift β) ∧
    (∀ b : β, (PLift.up b).down = b) ∧ ∀ x : PLift β, PLift.up x.down = x :=
  ⟨⟨_, rfl⟩, fun _ => rfl, fun _ => rfl, ⟨_, rfl⟩, fun _ => rfl, fun _ => rfl⟩

/-! ### Levels and imax -/

/-- **Definition (level expression).** A level expression is a term of the grammar
`l ::= 0 | u | l + 1 | max l l | imax l l`, where `u` ranges over level variables.

In Lean: a variable is `var n` for a natural number `n`. -/
@[book "def:univ-level"]
inductive LevelUniv : Type
  | zero : LevelUniv
  | var (n : ℕ) : LevelUniv
  | succ (l : LevelUniv) : LevelUniv
  | max (l m : LevelUniv) : LevelUniv
  | imax (l m : LevelUniv) : LevelUniv
  deriving DecidableEq

/-- **Definition (imax).** For natural numbers `a` and `b`, let `imax a b = 0` if `b = 0`, and
`imax a b = max a b` if `b ≥ 1`.

In Lean: the operation on natural numbers. -/
@[book "def:univ-imax"]
def imaxUniv (a b : ℕ) : ℕ :=
  if b = 0 then 0 else max a b

/-- **Definition (imax), the rule.** Lean types a Π-type by the rule: if `Γ ⊢ A : Sort u` and
`Γ, x : A ⊢ B : Sort v`, then `Γ ⊢ Πx:A.B : Sort (imax u v)`.

In Lean: the rule is Lean's own, and Lean accepts the Π-type of a family at the sort
`Sort (imax u v)`. -/
@[book "def:univ-imax"]
abbrev PiUniv (α : Sort u) (β : α → Sort v) : Sort (imax u v) :=
  (a : α) → β a

/-- **Definition (level expression), the value.** A valuation `ρ` sends each variable to a natural
number, and `⟦l⟧_ρ` is the value of `l`, with `max` and `imax` read as in the definition of
`imax`.

In Lean: `evalLevelUniv ρ l`. -/
@[book "def:univ-level"]
def evalLevelUniv (ρ : ℕ → ℕ) : LevelUniv → ℕ
  | .zero => 0
  | .var n => ρ n
  | .succ l => evalLevelUniv ρ l + 1
  | .max l m => max (evalLevelUniv ρ l) (evalLevelUniv ρ m)
  | .imax l m => imaxUniv (evalLevelUniv ρ l) (evalLevelUniv ρ m)

/-- **Definition (level expression), the order.** We write `l ≤ m` when `⟦l⟧_ρ ≤ ⟦m⟧_ρ` for every
valuation `ρ`.

In Lean: `LeLevelUniv l m`. -/
@[book "def:univ-level"]
def LeLevelUniv (l m : LevelUniv) : Prop :=
  ∀ ρ : ℕ → ℕ, evalLevelUniv ρ l ≤ evalLevelUniv ρ m

/-- **Definition (level expression), the equivalence.** We write `l ≡ m` when `l ≤ m` and
`m ≤ l`.

In Lean: `EqvLevelUniv l m`. -/
@[book "def:univ-level"]
def EqvLevelUniv (l m : LevelUniv) : Prop :=
  LeLevelUniv l m ∧ LeLevelUniv m l

/-- **Definition (level expression), in Lean.** Lean writes the universe of level `l` as
`Sort l`.

In Lean: the level expression as a term of Lean's own type `Lean.Level` of levels, with the
variable `var n` sent to the level parameter `u` followed by the digits of `n`. -/
@[book "def:univ-level"]
def toLeanLevelUniv : LevelUniv → Lean.Level
  | .zero => .zero
  | .var n => .param (.mkSimple ("u" ++ toString n))
  | .succ l => .succ (toLeanLevelUniv l)
  | .max l m => .max (toLeanLevelUniv l) (toLeanLevelUniv m)
  | .imax l m => .imax (toLeanLevelUniv l) (toLeanLevelUniv m)

/-- **Proposition (imax and propositions).** For all natural numbers `a` and `b`: `imax a b = 0` if
and only if `b = 0`; `imax a b = max a b` if `b ≥ 1`, and `imax a b ≤ max a b` in all cases.

In Lean: the three parts for `imaxUniv`. The consequence for Π-types is the rule of Lean, as in
`PiUniv`. -/
@[book "prop:univ-imax-prop"]
theorem imaxPropUniv (a b : ℕ) :
    (imaxUniv a b = 0 ↔ b = 0) ∧ (1 ≤ b → imaxUniv a b = max a b) ∧ imaxUniv a b ≤ max a b := by
  by_cases hb : b = 0
  · subst hb
    simp [imaxUniv]
  · have hm : max a b ≠ 0 := by
      intro h
      have h' : b ≤ max a b := le_max_right a b
      rw [h] at h'
      exact hb (Nat.le_zero.mp h')
    have e : imaxUniv a b = max a b := by simp [imaxUniv, hb]
    rw [e]
    exact ⟨⟨fun h => absurd h hm, fun h => absurd h hb⟩, fun _ => rfl, le_rfl⟩

/-! ### Prop is impredicative -/

/-- **Proposition (Prop is impredicative).** If `Γ ⊢ A : Sort u` and `Γ, x : A ⊢ B : Prop`, then
`Γ ⊢ Πx:A.B : Prop`, for every level `u`.

In Lean: Lean accepts the Π-type of a family of propositions over `A : Sort u` as a term of
`Prop`. -/
@[book "prop:univ-prop-impredicative"]
def PiPropUniv (A : Sort u) (B : A → Prop) : Prop :=
  ∀ x : A, B x

/-- **Proposition (Prop is impredicative), `PAnd`.** The proposition
`PAnd a b := ∀ c : Prop, (a → b → c) → c`.

In Lean: Lean accepts it in `Prop`, though the bound variable ranges over `Prop : Type`. -/
@[book "prop:univ-prop-impredicative"]
def PAndUniv (a b : Prop) : Prop :=
  ∀ c : Prop, (a → b → c) → c

/-- **Proposition (Prop is impredicative), the equivalence.** `∀ p : Prop, p → p` is a
proposition, and `PAnd a b ↔ a ∧ b` for all propositions `a` and `b`.

In Lean: the first part is a proposition `q` equal to `∀ p : Prop, p → p`. -/
@[book "prop:univ-prop-impredicative"]
theorem pAndUniv_iff :
    (∃ q : Prop, q = ∀ p : Prop, p → p) ∧ ∀ a b : Prop, PAndUniv a b ↔ a ∧ b :=
  ⟨⟨_, rfl⟩, fun a b => ⟨fun h => h (a ∧ b) And.intro, fun h _ k => k h.1 h.2⟩⟩

/-- **Theorem (no large elimination for `Or`).** Add to Lean a recursor for `Or` with a motive into
every sort, and with its two ι-rules. Then `true ≡ false` in `Bool`, and every type has a term.

In Lean: a recursor cannot be added, so it is a hypothesis `R` with a motive into `Type`, which is
all the proof needs, and the two ι-rules are equations. The conclusion is `true = false` and that
every type `α` is inhabited, as the proposition `Nonempty α`. The proof uses that the proofs
`Or.inl trivial` and `Or.inr trivial` of `True ∨ True` are equal by definition. -/
@[book "thm:univ-no-large-or"]
theorem noLargeOrUniv
    (R : ∀ (a b : Prop) (motive : a ∨ b → Type), (∀ h : a, motive (Or.inl h)) →
      (∀ h : b, motive (Or.inr h)) → ∀ t, motive t)
    (hl : ∀ (a b : Prop) (motive : a ∨ b → Type) (f : ∀ h : a, motive (Or.inl h))
      (g : ∀ h : b, motive (Or.inr h)) (h : a), R a b motive f g (Or.inl h) = f h)
    (hr : ∀ (a b : Prop) (motive : a ∨ b → Type) (f : ∀ h : a, motive (Or.inl h))
      (g : ∀ h : b, motive (Or.inr h)) (h : b), R a b motive f g (Or.inr h) = g h) :
    true = false ∧ ∀ α : Sort w, Nonempty α := by
  have e1 := hl True True (fun _ => Bool) (fun _ => true) (fun _ => false) trivial
  have e2 := hr True True (fun _ => Bool) (fun _ => true) (fun _ => false) trivial
  have h : true = false := e1.symm.trans e2
  refine ⟨h, fun _ => ?_⟩
  cases h

/-! ### The paradox of Hurkens -/

/-- **Theorem (Hurkens), the Lean form.** The proposition of the chapter: no type `V : Type`
holds a code `code A` of each type `A : Type`, with a decoding `El` and maps `enc` and `dec` with
`dec A (enc A a) = a`. -/
def HurkensStatementUniv : Prop :=
  ∀ (V : Type) (El : V → Type) (code : Type → V)
    (enc : ∀ A, A → El (code A)) (dec : ∀ A, El (code A) → A),
    (∀ A a, dec A (enc A a) = a) → False

/-- A universe à la Tarski with a code of each type of `Type`, and a retraction. -/
structure CodesUniv where
  /-- The codes. -/
  V : Type
  /-- The decoding of a code. -/
  El : V → Type
  /-- The code of a type. -/
  code : Type → V
  /-- The map into the decoding of the code. -/
  enc : ∀ A, A → El (code A)
  /-- The map back. -/
  dec : ∀ A, El (code A) → A
  dec_enc : ∀ A a, dec A (enc A a) = a

/-- The power `𝒫 X = X → Prop`. -/
abbrev PowUniv (X : Type) : Type := X → Prop

/-- The type `Π X : V. (𝒫 (𝒫 X) → X) → 𝒫 (𝒫 X)`, with `El X` for the type of the code `X`. -/
abbrev UTUniv (C : CodesUniv) : Type :=
  ∀ X : C.V, (PowUniv (PowUniv (C.El X)) → C.El X) → PowUniv (PowUniv (C.El X))

/-- The type `U`, the decoding of the code of `UTUniv C`. -/
abbrev UUniv (C : CodesUniv) : Type := C.El (C.code (UTUniv C))

/-- The map `τ : 𝒫 (𝒫 U) → U`. -/
def tauUniv (C : CodesUniv) (t : PowUniv (PowUniv (UUniv C))) : UUniv C :=
  C.enc _ (fun X f p => t (fun x => p (f (C.dec _ x X f))))

/-- The map `σ : U → 𝒫 (𝒫 U)`, `σ s = s U τ`. -/
def sigmaUniv (C : CodesUniv) (s : UUniv C) : PowUniv (PowUniv (UUniv C)) :=
  C.dec _ s (C.code (UTUniv C)) (tauUniv C)

/-- The equation `σ (τ t) p = t (λ y. p (τ (σ y)))`, here up to `dec_enc`. -/
theorem sigmaUniv_tauUniv (C : CodesUniv) (t : PowUniv (PowUniv (UUniv C)))
    (p : PowUniv (UUniv C)) :
    sigmaUniv C (tauUniv C t) p ↔ t (fun y => p (tauUniv C (sigmaUniv C y))) := by
  have h := congrArg (fun g : UTUniv C => g (C.code (UTUniv C)) (tauUniv C) p)
    (C.dec_enc (UTUniv C) (fun X f p => t (fun x => p (f (C.dec _ x X f)))))
  exact Eq.to_iff h

/-- The term `Ω = τ (λ p. Π x. σ x p → p x)`. -/
def OmegaUniv (C : CodesUniv) : UUniv C :=
  tauUniv C (fun p => ∀ x, sigmaUniv C x p → p x)

/-- The class `Δ = λ y. ¬ Π p. σ y p → p (τ (σ y))`. -/
def DeltaUniv (C : CodesUniv) : PowUniv (UUniv C) :=
  fun y => ¬ ∀ p, sigmaUniv C y p → p (tauUniv C (sigmaUniv C y))

/-- The term `ℓ₁`: `Ω` lies in each inductive class. -/
theorem omegaUniv_mem (C : CodesUniv) (p : PowUniv (UUniv C))
    (h₁ : ∀ x, sigmaUniv C x p → p x) : p (OmegaUniv C) :=
  h₁ (OmegaUniv C) ((sigmaUniv_tauUniv C (fun p => ∀ x, sigmaUniv C x p → p x) p).2
    (fun x hx => h₁ (tauUniv C (sigmaUniv C x)) ((sigmaUniv_tauUniv C (sigmaUniv C x) p).2 hx)))

/-- **Theorem (Hurkens).** In λU⁻, the terms `ℓ₁` and `ℓ₂` of the chapter have the types
`ℓ₁ : Πp:𝒫U. (Πx:U. σ x p → p x) → p Ω` and `ℓ₂ : ¬ Πp:𝒫U. (Πx:U. σ x p → p x) → p Ω`, so `ℓ₂ ℓ₁`
is a closed term of `⊥` in λU⁻.

In Lean: the Lean form of the chapter, `HurkensStatementUniv`. Lean has no `Type : Type`, so the
type `U` is `El (code UT)` for a type `V : Type` with a code of each type, and `σ (τ t)` meets
`t (λ y. p (τ (σ y)))` by the equation `dec_enc` and not by β. The proof is `ℓ₂ ℓ₁` with
`omegaUniv_mem` for `ℓ₁`, and it uses no axiom, as `#print axioms` shows below. The system λU⁻
is not modelled, so the statement on λU⁻ is not stated here. -/
@[book "thm:univ-hurkens"]
theorem hurkensUniv : HurkensStatementUniv := by
  intro V El code enc dec h
  let C : CodesUniv := ⟨V, El, code, enc, dec, h⟩
  exact omegaUniv_mem C (DeltaUniv C)
    (fun x h₂ h₃ => h₃ (DeltaUniv C) h₂ (fun p hp =>
      h₃ (fun y => p (tauUniv C (sigmaUniv C y))) ((sigmaUniv_tauUniv C (sigmaUniv C x) p).1 hp)))
    (fun p hp => omegaUniv_mem C (fun y => p (tauUniv C (sigmaUniv C y)))
      ((sigmaUniv_tauUniv C (fun p => ∀ x, sigmaUniv C x p → p x) p).1 hp))

/-- info: 'Math3.F7.hurkensUniv' does not depend on any axioms -/
#guard_msgs in
#print axioms hurkensUniv

/-! ### Proof irrelevance and subsingleton elimination -/

/-- **Proposition (proof irrelevance in Lean).** If `p : Prop` and `h₁ h₂ : p`, then
`rfl : h₁ = h₂`; the theorem `proof_irrel` states this. For each type `α` of the class
`Subsingleton α`, `Subsingleton.elim : ∀ (a b : α), a = b`, and each proposition is in this class.

In Lean: the first part is proved by `rfl` and by `proof_irrel`, the second by `Subsingleton.elim`,
and the instance for a proposition by `proof_irrel`. -/
@[book "prop:univ-irrelevance"]
theorem irrelevanceUniv :
    (∀ (p : Prop) (h₁ h₂ : p), h₁ = h₂) ∧ (∀ (p : Prop) (h₁ h₂ : p), h₁ = h₂) ∧
    (∀ (α : Sort u) [Subsingleton α] (a b : α), a = b) ∧ ∀ p : Prop, Subsingleton p :=
  ⟨fun _ _ _ => rfl, fun _ h₁ h₂ => proof_irrel h₁ h₂, fun _ _ a b => Subsingleton.elim a b,
    fun _ => ⟨fun a b => proof_irrel a b⟩⟩

/-- The kind of an argument of a constructor: a proof, an index of the result, or data. -/
inductive ArgKindUniv : Type
  | proof : ArgKindUniv
  | index : ArgKindUniv
  | data : ArgKindUniv
  deriving DecidableEq

/-- A summary of an inductive declaration, not part of a mutual block: whether it is in `Prop`,
and for each constructor the kinds of its arguments. -/
structure IndDeclUniv : Type where
  /-- Whether the declaration is in `Prop`. -/
  inProp : Bool
  /-- The kinds of the arguments of each constructor. -/
  ctors : List (List ArgKindUniv)

/-- **Definition (subsingleton elimination).** An inductive declaration in `Prop`, not part of a
mutual block, allows subsingleton elimination if it has no constructor, or if it has one
constructor whose arguments are all proofs or indices.

In Lean: on the summary `IndDeclUniv` of a declaration, which records the kinds of the arguments
and leaves out the mutual blocks. The recursor that Lean then gives is not modelled. -/
@[book "def:univ-subsingleton-elim"]
def SubsingletonElimUniv (d : IndDeclUniv) : Prop :=
  d.inProp = true ∧ (d.ctors = [] ∨ ∃ args, d.ctors = [args] ∧ ∀ k ∈ args, k ≠ .data)

/-- **Algorithm (the subsingleton test).** Whether a declaration may eliminate into every sort: if
it is not in `Prop`, yes; if it has no constructor, yes; if it has two or more, no; else yes when
each argument of the one constructor is a proof or an index.

In Lean: on the summary `IndDeclUniv`, which gives the kind of each argument, and with no reason
printed. -/
@[book "alg:univ-subsingleton"]
def largeElimUniv (d : IndDeclUniv) : Bool :=
  !d.inProp ||
    match d.ctors with
    | [] => true
    | [args] => args.all (fun k => k != .data)
    | _ => false

/-- On a declaration in `Prop`, the test answers yes exactly when the declaration allows
subsingleton elimination. -/
theorem largeElimUniv_iff (d : IndDeclUniv) (hd : d.inProp = true) :
    largeElimUniv d = true ↔ SubsingletonElimUniv d := by
  obtain ⟨b, cs⟩ := d
  simp only at hd
  subst hd
  match cs with
  | [] => simp [largeElimUniv, SubsingletonElimUniv]
  | [args] => simp [largeElimUniv, SubsingletonElimUniv]
  | _ :: _ :: _ => simp [largeElimUniv, SubsingletonElimUniv]

/-- The table of the chapter: `False`, `True`, `And`, `Eq` and `Acc` eliminate into every sort,
and `Or`, `Exists`, `Nonempty` and `Ev` into `Prop` only. -/
theorem largeElimUniv_table :
    largeElimUniv ⟨true, []⟩ = true ∧
    largeElimUniv ⟨true, [[]]⟩ = true ∧
    largeElimUniv ⟨true, [[.proof, .proof]]⟩ = true ∧
    largeElimUniv ⟨true, [[]]⟩ = true ∧
    largeElimUniv ⟨true, [[.index, .proof]]⟩ = true ∧
    largeElimUniv ⟨true, [[.proof], [.proof]]⟩ = false ∧
    largeElimUniv ⟨true, [[.data, .proof]]⟩ = false ∧
    largeElimUniv ⟨true, [[.data]]⟩ = false ∧
    largeElimUniv ⟨true, [[], [.data, .proof]]⟩ = false := by
  decide

/-- **Proposition (`Exists` hides its witness).** Let `α : Sort u`, `p : α → Prop` and
`β : Sort v`. Every `f : (∃ x, p x) → β` satisfies `f h₁ ≡ f h₂` for all `h₁ h₂ : ∃ x, p x`. So if
`p a` and `p b` hold with `a ≠ b`, no function `w : (∃ x, p x) → α` has `w ⟨x, h⟩ = x` for each
`x` and `h : p x`.

In Lean: the first part is proved by `rfl`, so it holds by definitional equality. -/
@[book "prop:univ-exists-truncated"]
theorem existsTruncatedUniv {α : Sort u} (p : α → Prop) :
    (∀ (β : Sort v) (f : (∃ x, p x) → β) (h₁ h₂ : ∃ x, p x), f h₁ = f h₂) ∧
    ∀ a b : α, p a → p b → a ≠ b → ¬ ∃ w : (∃ x, p x) → α, ∀ x (h : p x), w ⟨x, h⟩ = x :=
  ⟨fun _ _ _ _ => rfl, fun a b ha hb hab ⟨_, hw⟩ => hab ((hw a ha).symm.trans (hw b hb))⟩

end Math3.F7
