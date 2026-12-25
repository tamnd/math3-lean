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

The order of levels is decided by `leLevelUniv`. For each set `Z` of the variables, the
trace `traceUniv` sets the variables of `Z` to zero, writes both sides as a constant and one
offset for each variable, and compares them. The theorem `leLevelUniv_iff` proves that the test
is true exactly when `l ≤ m` holds at all valuations.

These statements are not stated here: `thm:univ-girard`, `thm:univ-subsingleton`,
`prop:univ-polymorphism` and `alg:univ-hurkens`.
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

In Lean: the three parts for `imaxUniv`.

Partial: The consequences for Π-types, that a Π-type is a proposition exactly when its codomain
is one and that otherwise it lives in the larger of the two universes, are left out; they are the
rule of Lean, as in `PiUniv`. -/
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
`omegaUniv_mem` for `ℓ₁`, and it uses no axiom, as `#print axioms` shows below. The system λU⁻ is
not modelled.

Partial: The statement on λU⁻ is left out. -/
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

In Lean: on the summary `IndDeclUniv` of a declaration, which records the kinds of the arguments.

Partial: The mutual blocks and the recursor that Lean then gives are left out. -/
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


/-! ### Comparing level expressions -/

/-- The variables of a level expression. -/
def varsUniv : LevelUniv → List ℕ
  | .zero => []
  | .var n => [n]
  | .succ l => varsUniv l
  | .max l m => varsUniv l ++ varsUniv m
  | .imax l m => varsUniv l ++ varsUniv m

/-- The list without its repeated entries. -/
def nubUniv : List ℕ → List ℕ
  | [] => []
  | a :: l => if a ∈ nubUniv l then nubUniv l else a :: nubUniv l

/-- The form `max(c, u + k, …)` of a level expression in one case of `alg:univ-levels`: the
constant `c` and, for each variable `u`, the offset `k` of the part `u + k`, or `none` when the
form has no part for `u`. -/
structure FormUniv where
  /-- The constant of the form. -/
  c : ℕ
  /-- The offset of the part of each variable, if there is one. -/
  p : ℕ → Option ℕ

/-- The larger of two offsets, where `none` is no part. -/
def maxOptUniv : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | some a, none => some a
  | some a, some b => some (max a b)

/-- The form of `max l m` from the forms of `l` and `m`: the larger part for each variable. -/
def maxFormUniv (a b : FormUniv) : FormUniv :=
  ⟨max a.c b.c, fun v => maxOptUniv (a.p v) (b.p v)⟩

/-- The form of a level expression in the case where the variables of `Z` are `0` and the others
are at least `1`, before the constant is dropped. -/
def formUniv (Z : List ℕ) : LevelUniv → FormUniv
  | .zero => ⟨0, fun _ => none⟩
  | .var u => if u ∈ Z then ⟨0, fun _ => none⟩ else ⟨0, fun v => if v = u then some 0 else none⟩
  | .succ l => ⟨(formUniv Z l).c + 1, fun v => ((formUniv Z l).p v).map (· + 1)⟩
  | .max l m => maxFormUniv (formUniv Z l) (formUniv Z m)
  | .imax l m =>
    if (formUniv Z m).c = 0 ∧ ∀ u ∈ varsUniv m, (formUniv Z m).p u = none then ⟨0, fun _ => none⟩
    else maxFormUniv (formUniv Z l) (formUniv Z m)

/-- Whether a part `u + k` covers the constant `c`, that is `k + 1 ≥ c`. -/
def coverUniv (c : ℕ) : Option ℕ → Bool
  | none => false
  | some k => decide (c ≤ k + 1)

/-- The form with its constant dropped (set to `0`) when some part `u + k` has `k + 1 ≥ c`. -/
def dropUniv (vs : List ℕ) (f : FormUniv) : FormUniv :=
  if vs.any (fun u => coverUniv f.c (f.p u)) then ⟨0, f.p⟩ else f

/-- The form of step 2 of `alg:univ-levels`, with the constant dropped. -/
def normUniv (Z : List ℕ) (l : LevelUniv) : FormUniv :=
  dropUniv (varsUniv l) (formUniv Z l)

/-- Whether the part of the first form for one variable has a part of the second form with an
offset at least as large. -/
def partOkUniv : Option ℕ → Option ℕ → Bool
  | none, _ => true
  | some _, none => false
  | some k, some k' => decide (k ≤ k')

/-- Step 3 of `alg:univ-levels`: each part `u + k` of `f` needs a part `u + k'` of `g` with
`k' ≥ k`, and the constant `c` of `f` needs `d ≥ c` for the constant `d` of `g`, or a part
`u + k'` of `g` with `k' + 1 ≥ c`. -/
def cmpUniv (vl vm : List ℕ) (f g : FormUniv) : Bool :=
  vl.all (fun u => partOkUniv (f.p u) (g.p u)) &&
    (decide (f.c ≤ g.c) || vm.any (fun u => coverUniv f.c (g.p u)))

/-- The subsets of a list of variables, as lists. -/
def subsetsUniv : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: l => subsetsUniv l ++ (subsetsUniv l).map (a :: ·)

/-- A form as a constant and a list of parts `(u, k)`, for the trace. -/
def showFormUniv (vs : List ℕ) (f : FormUniv) : ℕ × List (ℕ × ℕ) :=
  (f.c, vs.filterMap fun u => (f.p u).map fun k => (u, k))

/-- One line of the trace of `alg:univ-levels`: the set `Z` of the variables that are `0`, the
forms of `l` and `m`, and the result of the comparison. -/
structure LineUniv where
  /-- The variables that are `0` in this case. -/
  zeros : List ℕ
  /-- The form of `l`. -/
  formL : ℕ × List (ℕ × ℕ)
  /-- The form of `m`. -/
  formM : ℕ × List (ℕ × ℕ)
  /-- Whether step 3 succeeds in this case. -/
  ok : Bool

/-- **Algorithm (comparing level expressions), the trace.** One line for each set `Z` of the
variables of `l` and `m`.

In Lean: `traceUniv l m`, a list of `LineUniv`. -/
@[book "alg:univ-levels"]
def traceUniv (l m : LevelUniv) : List LineUniv :=
  (subsetsUniv (nubUniv (varsUniv l ++ varsUniv m))).map fun Z =>
    ⟨Z, showFormUniv (varsUniv l) (normUniv Z l), showFormUniv (varsUniv m) (normUniv Z m),
      cmpUniv (varsUniv l) (varsUniv m) (normUniv Z l) (normUniv Z m)⟩

/-- **Algorithm (comparing level expressions).** Input: level expressions `l` and `m` in the
variables `u₁, …, uₙ`. Output: whether `l ≤ m`, with one line of trace for each case. 1. For each
set `Z` of variables, take the case where the variables of `Z` are 0 and the others are at least
1. 2. In this case, write `l` and `m` as `max(c, u_{i₁} + k₁, …, u_{iᵣ} + kᵣ)` with distinct
`u_{iⱼ}` outside `Z`. A variable of `Z` gives the constant 0, `l + 1` adds 1 to each part and to
the constant, and `max` keeps the larger part for each variable. The expression `imax l m` is `0`
if the form of `m` is `0`, and `max l m` otherwise. Drop `c` when some part `u + k` has
`k + 1 ≥ c`. 3. Compare the forms `max(c, …)` of `l` and `max(d, …)` of `m`. Each part `u + k` of
the first needs a part `u + k'` of the second with `k' ≥ k`, and `c` needs `d ≥ c` or a part
`u + k'` of the second with `k' + 1 ≥ c`. 4. Return yes if step 3 succeeds in each case.

In Lean: `leLevelUniv l m`, which is `true` when each line of `traceUniv l m` succeeds. A dropped
constant is set to `0`. `leLevelUniv_iff` states that the answer is right. -/
@[book "alg:univ-levels"]
def leLevelUniv (l m : LevelUniv) : Bool :=
  (traceUniv l m).all (·.ok)

theorem mem_nubUniv {u : ℕ} : ∀ {l : List ℕ}, u ∈ nubUniv l ↔ u ∈ l
  | [] => Iff.rfl
  | a :: l => by
    by_cases h : a ∈ nubUniv l
    · simp only [nubUniv, h, ↓reduceIte, List.mem_cons]
      rw [mem_nubUniv]
      constructor
      · exact Or.inr
      · rintro (rfl | hu)
        · exact mem_nubUniv.1 h
        · exact hu
    · simp only [nubUniv, h, ↓reduceIte, List.mem_cons]
      rw [mem_nubUniv]

theorem filter_mem_subsetsUniv (P : ℕ → Bool) : ∀ l : List ℕ, l.filter P ∈ subsetsUniv l
  | [] => by simp [subsetsUniv]
  | a :: l => by
    by_cases h : P a = true
    · rw [List.filter_cons_of_pos h, subsetsUniv]
      exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨_, filter_mem_subsetsUniv P l, rfl⟩))
    · rw [List.filter_cons_of_neg h, subsetsUniv]
      exact List.mem_append.2 (Or.inl (filter_mem_subsetsUniv P l))

theorem maxOptUniv_some {a b : Option ℕ} {k : ℕ} (h : maxOptUniv a b = some k) :
    (∃ k', a = some k') ∨ ∃ k', b = some k' := by
  cases a with
  | none => exact Or.inr ⟨k, h⟩
  | some a => exact Or.inl ⟨a, rfl⟩

/-- A part of the form of `l` is for a variable of `l` outside `Z`. -/
theorem formUniv_supp (Z : List ℕ) (l : LevelUniv) :
    ∀ {u k : ℕ}, (formUniv Z l).p u = some k → u ∈ varsUniv l ∧ u ∉ Z := by
  induction l with
  | zero => intro u k h; simp [formUniv] at h
  | var n =>
    intro u k h
    by_cases hn : n ∈ Z
    · simp [formUniv, hn] at h
    · simp only [formUniv, hn, ↓reduceIte] at h
      by_cases hu : u = n
      · rw [hu]
        exact ⟨by simp [varsUniv], hn⟩
      · simp [hu] at h
  | succ l ih =>
    intro u k h
    simp only [formUniv] at h
    cases hp : (formUniv Z l).p u with
    | none => simp [hp] at h
    | some k' => exact ih hp
  | max l m ihl ihm =>
    intro u k h
    simp only [formUniv, maxFormUniv] at h
    rcases maxOptUniv_some h with ⟨k', hk⟩ | ⟨k', hk⟩
    · exact ⟨List.mem_append.2 (Or.inl (ihl hk).1), (ihl hk).2⟩
    · exact ⟨List.mem_append.2 (Or.inr (ihm hk).1), (ihm hk).2⟩
  | imax l m ihl ihm =>
    intro u k h
    simp only [formUniv] at h
    by_cases hz : (formUniv Z m).c = 0 ∧ ∀ u ∈ varsUniv m, (formUniv Z m).p u = none
    · rw [ite_eq_left hz] at h
      simp at h
    · rw [ite_eq_right hz] at h
      simp only [maxFormUniv] at h
      rcases maxOptUniv_some h with ⟨k', hk⟩ | ⟨k', hk⟩
      · exact ⟨List.mem_append.2 (Or.inl (ihl hk).1), (ihl hk).2⟩
      · exact ⟨List.mem_append.2 (Or.inr (ihm hk).1), (ihm hk).2⟩

theorem dropUniv_p (vs : List ℕ) (f : FormUniv) : (dropUniv vs f).p = f.p := by
  unfold dropUniv
  split_ifs <;> rfl

/-- The value `x` is the maximum of the form `f` at `ρ`: it is at least the constant and each
part, and it is the constant or one of the parts. -/
abbrev HoldsUniv (ρ : ℕ → ℕ) (f : FormUniv) (x : ℕ) : Prop :=
  (f.c ≤ x ∧ ∀ u k, f.p u = some k → ρ u + k ≤ x) ∧
    (x = f.c ∨ ∃ u k, f.p u = some k ∧ x = ρ u + k)

theorem maxFormUniv_holds {ρ : ℕ → ℕ} {a b : FormUniv} {x y : ℕ} (ha : HoldsUniv ρ a x)
    (hb : HoldsUniv ρ b y) : HoldsUniv ρ (maxFormUniv a b) (max x y) := by
  obtain ⟨⟨hac, hap⟩, hax⟩ := ha
  obtain ⟨⟨hbc, hbp⟩, hby⟩ := hb
  refine ⟨⟨by change max a.c b.c ≤ max x y; omega, fun u k hk => ?_⟩, ?_⟩
  · simp only [maxFormUniv] at hk
    cases hpa : a.p u with
    | none =>
      cases hpb : b.p u with
      | none => simp [hpa, hpb, maxOptUniv] at hk
      | some k2 =>
        simp only [hpa, hpb, maxOptUniv, Option.some.injEq] at hk
        subst hk
        have := hbp u _ hpb
        omega
    | some k1 =>
      cases hpb : b.p u with
      | none =>
        simp only [hpa, hpb, maxOptUniv, Option.some.injEq] at hk
        subst hk
        have := hap u _ hpa
        omega
      | some k2 =>
        simp only [hpa, hpb, maxOptUniv, Option.some.injEq] at hk
        subst hk
        have := hap u _ hpa
        have := hbp u _ hpb
        omega
  · rcases le_total y x with hyx | hxy
    · rw [max_eq_left hyx]
      rcases hax with hx | ⟨u, k, hk, hx⟩
      · left
        simp only [maxFormUniv]
        omega
      · right
        cases hpb : b.p u with
        | none => exact ⟨u, k, by simp [maxFormUniv, hk, hpb, maxOptUniv], hx⟩
        | some k2 =>
          have := hbp u _ hpb
          exact ⟨u, max k k2, by simp [maxFormUniv, hk, hpb, maxOptUniv], by omega⟩
    · rw [max_eq_right hxy]
      rcases hby with hy | ⟨u, k, hk, hy⟩
      · left
        simp only [maxFormUniv]
        omega
      · right
        cases hpa : a.p u with
        | none => exact ⟨u, k, by simp [maxFormUniv, hk, hpa, maxOptUniv], hy⟩
        | some k1 =>
          have := hap u _ hpa
          exact ⟨u, max k1 k, by simp [maxFormUniv, hk, hpa, maxOptUniv], by omega⟩

/-- In the case `Z`, the value of `l` at `ρ` is the maximum of the form of `l`. -/
theorem formUniv_holds (Z : List ℕ) (ρ : ℕ → ℕ) (hZ : ∀ u ∈ Z, ρ u = 0) :
    ∀ l : LevelUniv, (∀ u ∈ varsUniv l, u ∉ Z → 1 ≤ ρ u) →
      HoldsUniv ρ (formUniv Z l) (evalLevelUniv ρ l)
  | .zero, _ => ⟨⟨le_rfl, fun _ _ h => by simp [formUniv] at h⟩, Or.inl rfl⟩
  | .var n, _ => by
    by_cases hn : n ∈ Z
    · simp only [formUniv, hn, ↓reduceIte, evalLevelUniv]
      exact ⟨⟨Nat.zero_le _, fun _ _ h => by simp at h⟩, Or.inl (hZ n hn)⟩
    · simp only [formUniv, hn, ↓reduceIte, evalLevelUniv]
      refine ⟨⟨Nat.zero_le _, fun u k h => ?_⟩, Or.inr ⟨n, 0, by simp, rfl⟩⟩
      by_cases hu : u = n
      · subst hu
        simp at h
        omega
      · simp [hu] at h
  | .succ l, hp => by
    obtain ⟨⟨hc, hpp⟩, hx⟩ := formUniv_holds Z ρ hZ l hp
    simp only [formUniv, evalLevelUniv]
    refine ⟨⟨?_, fun u k hk => ?_⟩, ?_⟩
    · change (formUniv Z l).c + 1 ≤ evalLevelUniv ρ l + 1
      omega
    · cases hq : (formUniv Z l).p u with
      | none => simp [hq] at hk
      | some k' =>
        simp [hq] at hk
        have := hpp u _ hq
        omega
    · rcases hx with hx | ⟨u, k, hk, hx⟩
      · exact Or.inl (by change _ = (formUniv Z l).c + 1; omega)
      · exact Or.inr ⟨u, k + 1, by simp [hk], by omega⟩
  | .max l m, hp => by
    simp only [formUniv, evalLevelUniv]
    exact maxFormUniv_holds
      (formUniv_holds Z ρ hZ l fun u hu => hp u (List.mem_append.2 (Or.inl hu)))
      (formUniv_holds Z ρ hZ m fun u hu => hp u (List.mem_append.2 (Or.inr hu)))
  | .imax l m, hp => by
    have hl := formUniv_holds Z ρ hZ l fun u hu => hp u (List.mem_append.2 (Or.inl hu))
    have hm := formUniv_holds Z ρ hZ m fun u hu => hp u (List.mem_append.2 (Or.inr hu))
    simp only [formUniv, evalLevelUniv]
    split_ifs with hz
    · have h0 : evalLevelUniv ρ m = 0 := by
        rcases hm.2 with h | ⟨u, k, hk, _⟩
        · rw [h, hz.1]
        · exact absurd hk (by rw [hz.2 u (formUniv_supp Z m hk).1]; simp)
      rw [h0]
      exact ⟨⟨Nat.zero_le _, fun _ _ h => by simp at h⟩, Or.inl (by simp [imaxUniv])⟩
    · have h1 : evalLevelUniv ρ m ≠ 0 := by
        intro h0
        apply hz
        refine ⟨by have := hm.1.1; omega, fun u hu => ?_⟩
        cases hq : (formUniv Z m).p u with
        | none => rfl
        | some k =>
          have h2 := hm.1.2 u k hq
          have h3 := hp u (List.mem_append.2 (Or.inr hu)) (formUniv_supp Z m hq).2
          omega
      have e : imaxUniv (evalLevelUniv ρ l) (evalLevelUniv ρ m) =
          max (evalLevelUniv ρ l) (evalLevelUniv ρ m) := by simp [imaxUniv, h1]
      rw [e]
      exact maxFormUniv_holds hl hm

theorem dropUniv_holds {ρ : ℕ → ℕ} {f : FormUniv} {x : ℕ} (vs : List ℕ) (h : HoldsUniv ρ f x)
    (hpos : ∀ u k, f.p u = some k → 1 ≤ ρ u) : HoldsUniv ρ (dropUniv vs f) x := by
  unfold dropUniv
  split_ifs with hd
  · refine ⟨⟨Nat.zero_le _, h.1.2⟩, ?_⟩
    rcases h.2 with hx | hx
    · right
      obtain ⟨u, -, hu⟩ := List.any_eq_true.1 hd
      cases hq : f.p u with
      | none => simp [hq, coverUniv] at hu
      | some k =>
        simp only [hq, coverUniv, decide_eq_true_eq] at hu
        have h2 := h.1.2 u k hq
        have h3 := hpos u k hq
        exact ⟨u, k, hq, by omega⟩
    · exact Or.inr hx
  · exact h

/-- In the case `Z`, the value of `l` at `ρ` is the maximum of the form of step 2. -/
theorem normUniv_holds (Z : List ℕ) (ρ : ℕ → ℕ) (hZ : ∀ u ∈ Z, ρ u = 0) (l : LevelUniv)
    (hp : ∀ u ∈ varsUniv l, u ∉ Z → 1 ≤ ρ u) : HoldsUniv ρ (normUniv Z l) (evalLevelUniv ρ l) :=
  dropUniv_holds _ (formUniv_holds Z ρ hZ l hp) fun _ _ hk =>
    hp _ (formUniv_supp Z l hk).1 (formUniv_supp Z l hk).2

theorem normUniv_supp {Z : List ℕ} {l : LevelUniv} {u k : ℕ} (h : (normUniv Z l).p u = some k) :
    u ∈ varsUniv l ∧ u ∉ Z := by
  rw [normUniv, dropUniv_p] at h
  exact formUniv_supp Z l h

theorem cmpUniv_le {ρ : ℕ → ℕ} {f g : FormUniv} {x y : ℕ} {vl vm : List ℕ}
    (hf : HoldsUniv ρ f x) (hg : HoldsUniv ρ g y) (hfs : ∀ u k, f.p u = some k → u ∈ vl)
    (hgpos : ∀ u k, g.p u = some k → 1 ≤ ρ u) (h : cmpUniv vl vm f g = true) : x ≤ y := by
  simp only [cmpUniv, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hp, hc⟩ := h
  rcases hf.2 with hx | ⟨u, k, hu, hx⟩
  · rcases hc with hc | ⟨v, -, hv⟩
    · have := hg.1.1
      omega
    · cases hq : g.p v with
      | none => simp [hq, coverUniv] at hv
      | some k' =>
        simp only [hq, coverUniv, decide_eq_true_eq] at hv
        have h2 := hg.1.2 v k' hq
        have h3 := hgpos v k' hq
        omega
  · have h1 := hp u (hfs u k hu)
    rw [hu] at h1
    cases hq : g.p u with
    | none => simp [hq, partOkUniv] at h1
    | some k' =>
      simp only [hq, partOkUniv, decide_eq_true_eq] at h1
      have h2 := hg.1.2 u k' hq
      omega

/-- The valuation that is `0` on `Z`, `N` at `u` outside `Z`, and `1` elsewhere. -/
def valUniv (Z : List ℕ) (u N v : ℕ) : ℕ :=
  if v ∈ Z then 0 else if v = u then N else 1

theorem cmpUniv_false {Z : List ℕ} {l m : LevelUniv}
    (h : cmpUniv (varsUniv l) (varsUniv m) (normUniv Z l) (normUniv Z m) = false) :
    ∃ ρ : ℕ → ℕ, evalLevelUniv ρ m < evalLevelUniv ρ l := by
  have hZv : ∀ (u N : ℕ), ∀ v ∈ Z, valUniv Z u N v = 0 := fun u N v hv => by simp [valUniv, hv]
  have hp₁ : ∀ (n : LevelUniv), ∀ v ∈ varsUniv n, v ∉ Z → 1 ≤ valUniv Z 0 1 v :=
    fun _ v _ hv => by simp [valUniv, hv]
  have hl₁ := normUniv_holds Z (valUniv Z 0 1) (hZv 0 1) l (hp₁ l)
  have hm₁ := normUniv_holds Z (valUniv Z 0 1) (hZv 0 1) m (hp₁ m)
  by_cases hp : ∀ u ∈ varsUniv l, partOkUniv ((normUniv Z l).p u) ((normUniv Z m).p u) = true
  · by_cases hc : (normUniv Z l).c ≤ (normUniv Z m).c ∨
        ∃ u ∈ varsUniv m, coverUniv (normUniv Z l).c ((normUniv Z m).p u) = true
    · have : cmpUniv (varsUniv l) (varsUniv m) (normUniv Z l) (normUniv Z m) = true := by
        simp only [cmpUniv, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
          List.any_eq_true, decide_eq_true_eq]
        exact ⟨hp, hc⟩
      rw [h] at this
      exact absurd this Bool.false_ne_true
    · refine ⟨valUniv Z 0 1, ?_⟩
      have hc1 : (normUniv Z m).c < (normUniv Z l).c := by
        by_contra h'
        exact hc (Or.inl (by omega))
      have hl : (normUniv Z l).c ≤ evalLevelUniv (valUniv Z 0 1) l := hl₁.1.1
      rcases hm₁.2 with hy | ⟨v, k', hv, hy⟩
      · omega
      · have hcov : coverUniv (normUniv Z l).c ((normUniv Z m).p v) ≠ true :=
          fun h' => hc (Or.inr ⟨v, (normUniv_supp hv).1, h'⟩)
        rw [hv] at hcov
        have hk : ¬ (normUniv Z l).c ≤ k' + 1 := fun h' => hcov (decide_eq_true h')
        have hv1 : valUniv Z 0 1 v = 1 := by simp [valUniv, (normUniv_supp hv).2]
        have hy' : evalLevelUniv (valUniv Z 0 1) m = valUniv Z 0 1 v + k' := hy
        omega
  · obtain ⟨u, -, hu⟩ : ∃ u ∈ varsUniv l,
        partOkUniv ((normUniv Z l).p u) ((normUniv Z m).p u) ≠ true := by
      by_contra h'
      exact hp fun u hu => by
        by_contra h''
        exact h' ⟨u, hu, h''⟩
    cases hfu : (normUniv Z l).p u with
    | none => simp [hfu, partOkUniv] at hu
    | some k =>
      have huZ := (normUniv_supp hfu).2
      have hpN : ∀ (n : LevelUniv), ∀ v ∈ varsUniv n, v ∉ Z →
          1 ≤ valUniv Z u (evalLevelUniv (valUniv Z 0 1) m + 1) v := fun _ v _ hv => by
        by_cases hvu : v = u
        · rw [hvu]
          simp [valUniv, huZ]
        · simp [valUniv, hv, hvu]
      have hl := normUniv_holds Z _ (hZv u _) l (hpN l)
      have hm := normUniv_holds Z _ (hZv u _) m (hpN m)
      have hρu : valUniv Z u (evalLevelUniv (valUniv Z 0 1) m + 1) u =
          evalLevelUniv (valUniv Z 0 1) m + 1 := by simp [valUniv, huZ]
      have hlk := hl.1.2 u k hfu
      refine ⟨valUniv Z u (evalLevelUniv (valUniv Z 0 1) m + 1), ?_⟩
      rcases hm.2 with hy | ⟨v, k'', hv, hy⟩
      · have := hm₁.1.1
        omega
      · by_cases hvu : v = u
        · rw [hvu] at hv hy
          rw [hfu, hv] at hu
          have hk : ¬ k ≤ k'' := fun h' => hu (decide_eq_true h')
          omega
        · have hvZ := (normUniv_supp hv).2
          have h1 : valUniv Z u (evalLevelUniv (valUniv Z 0 1) m + 1) v = 1 := by
            simp [valUniv, hvZ, hvu]
          have h2 : valUniv Z 0 1 v = 1 := by simp [valUniv, hvZ]
          have h3 := hm₁.1.2 v k'' hv
          omega

/-- **Algorithm (comparing level expressions), the answer.** The answer of `alg:univ-levels` is
yes exactly when `l ≤ m`.

In Lean: `leLevelUniv l m = true` if and only if `LeLevelUniv l m`. -/
@[book "alg:univ-levels"]
theorem leLevelUniv_iff (l m : LevelUniv) : leLevelUniv l m = true ↔ LeLevelUniv l m := by
  constructor
  · intro h ρ
    unfold leLevelUniv traceUniv at h
    have hmem : ((nubUniv (varsUniv l ++ varsUniv m)).filter fun u => decide (ρ u = 0)) ∈
        subsetsUniv (nubUniv (varsUniv l ++ varsUniv m)) := filter_mem_subsetsUniv _ _
    generalize hZ' : (nubUniv (varsUniv l ++ varsUniv m)).filter (fun u => decide (ρ u = 0)) = Z
      at hmem
    have hZ : ∀ u ∈ Z, ρ u = 0 := fun u hu => by
      rw [← hZ'] at hu
      exact of_decide_eq_true (List.mem_filter.1 hu).2
    have hpos : ∀ (n : LevelUniv), (∀ u ∈ varsUniv n, u ∈ varsUniv l ++ varsUniv m) →
        ∀ u ∈ varsUniv n, u ∉ Z → 1 ≤ ρ u := fun _ hn u hu huZ => by
      by_contra h0
      apply huZ
      rw [← hZ']
      exact List.mem_filter.2 ⟨mem_nubUniv.2 (hn u hu), by simp only [decide_eq_true_eq]; omega⟩
    have hpl := hpos l fun u hu => List.mem_append.2 (Or.inl hu)
    have hpm := hpos m fun u hu => List.mem_append.2 (Or.inr hu)
    have hline := List.all_eq_true.1 h _ (List.mem_map.2 ⟨Z, hmem, rfl⟩)
    exact cmpUniv_le (normUniv_holds Z ρ hZ l hpl) (normUniv_holds Z ρ hZ m hpm)
      (fun _ _ hk => (normUniv_supp hk).1)
      (fun u _ hk => hpm u (normUniv_supp hk).1 (normUniv_supp hk).2) hline
  · intro h
    unfold leLevelUniv traceUniv
    refine List.all_eq_true.2 fun x hx => ?_
    obtain ⟨Z, -, rfl⟩ := List.mem_map.1 hx
    by_contra hc
    have hc' : cmpUniv (varsUniv l) (varsUniv m) (normUniv Z l) (normUniv Z m) = false :=
      Bool.eq_false_iff.2 hc
    obtain ⟨ρ, hρ⟩ := cmpUniv_false hc'
    exact absurd (h ρ) (Nat.not_le.2 hρ)

instance : DecidableRel LeLevelUniv := fun l m => decidable_of_iff _ (leLevelUniv_iff l m)

instance : DecidableRel EqvLevelUniv := fun l m =>
  inferInstanceAs (Decidable (LeLevelUniv l m ∧ LeLevelUniv m l))

/-- **Theorem (level constraints are decidable).** `alg:univ-levels` decides `l ≤ m`. So the
relations `l ≤ m` and `l ≡ m` between level expressions are decidable.

In Lean: the answer `leLevelUniv l m` is `true` exactly when `l ≤ m`, and also when `l ≡ m` for
the answers both ways; both relations have a `DecidableRel` instance. -/
@[book "thm:univ-level-decidable"]
theorem levelDecidableUniv :
    (∀ l m, leLevelUniv l m = true ↔ LeLevelUniv l m) ∧
    (∀ l m, (leLevelUniv l m && leLevelUniv m l) = true ↔ EqvLevelUniv l m) ∧
    Nonempty (DecidableRel LeLevelUniv) ∧ Nonempty (DecidableRel EqvLevelUniv) := by
  refine ⟨leLevelUniv_iff, fun l m => ?_, ⟨inferInstance⟩, ⟨inferInstance⟩⟩
  rw [Bool.and_eq_true, leLevelUniv_iff, leLevelUniv_iff]
  rfl

end Math3.F7
