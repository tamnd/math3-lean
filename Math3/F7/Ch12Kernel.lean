/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Lean.Util.FoldConsts
import Mathlib.Logic.Relation
import Math3.Core

/-!
# F7 Chapter 12: The Lean Kernel

The statements of Chapter 12 of F7 Type Theory.

The kernel expressions and the constants of an environment are the types `Lean.Expr` and
`Lean.ConstantInfo` of Lean itself. An environment is read as a map
`EnvLkern = Lean.Name → Option Lean.ConstantInfo`; the conditions on the order of the
declarations in `def:lkern-environment` are not stated. The quotient constants are `Quot`,
`Quot.mk`, `Quot.lift` and `Quot.ind`, and their ι-steps hold by `rfl`.

The checks of the kernel are not modelled: `def:lkern-defeq` and `prop:lkern-eta-structure` are
stated by instances of the equations that the check proves, each shown by `rfl`, and
`prop:lkern-proof-irrelevance` by its part 1, as an equation that holds by `rfl`. The theorems
on axioms are stated with the axioms as hypotheses: `thm:lkern-funext` from the statement of
`Quot.sound`, and `thm:lkern-diaconescu` from the statements of `Classical.choice`, `propext`
and function extensionality. The theorem `thm:lkern-axiom-closure` is stated for the sets of
constants: the declarations kept in `E'` include `d`, use only declarations kept in `E'`, and
have no axiom outside `D(d)`; that the kernel accepts `E'` is not stated.

These statements are not stated here: `def:lkern-whnf`, `thm:lkern-quot-sound`,
`thm:lkern-carneiro`, `prop:lkern-nat-literals`, `prop:lkern-em-classical`,
`prop:lkern-native-decide` and `prop:lkern-print-axioms`.
-/

namespace Math3.F7

open Relation

universe u v

/-! ### Expressions and environments -/

/-- **Definition (Kernel expression).** A kernel expression of Lean 4 is a value of the type
`Lean.Expr`, built by twelve constructors: `bvar i`, `fvar x`, `mvar m`, `sort u`, `const c us`,
`app f a`, `lam x A b bi`, `forallE x A B bi`, `letE x A v b nd`, `lit l`, `mdata d e` and
`proj S i e`.

In Lean: `ExprLkern` is `Lean.Expr`. -/
@[book "def:lkern-expression"]
abbrev ExprLkern : Type :=
  Lean.Expr

/-- **Definition (Environment of Lean).** The environment of the kernel maps names to constants.
Each constant has a name, a list of level parameters and a type, and is of one of eight kinds:
an axiom, a definition, a theorem, an opaque constant, one of the four constants of quotients,
an inductive type, a constructor or a recursor.

In Lean: a constant is a value of `Lean.ConstantInfo`, whose eight constructors are the eight
kinds. -/
@[book "def:lkern-environment"]
abbrev ConstantLkern : Type :=
  Lean.ConstantInfo

/-- **Definition (Environment of Lean).** The environment maps names to constants. A
declaration may use only the constants that are already in the environment, with the exception
of the types and constructors of one mutual inductive block, and a name is declared once.

In Lean: an environment is a map from names to constants.

Partial: The conditions that a declaration uses only constants that are already in the environment,
and that a name is declared once, are left out. -/
@[book "def:lkern-environment"]
abbrev EnvLkern : Type :=
  Lean.Name → Option Lean.ConstantInfo

/-! ### Definitional equality -/

/-- **Definition (The definitional equality check of Lean).** The kernel decides `t ≡ s` by the
first of these steps that gives an answer: (1) a quick test; (2) the path of `Bool.true` with
the weak head normal form; (3) `whnf_core` with no δ and the quick test again; (4) proof
irrelevance; (5) lazy δ, with arithmetic on literals first; (6) the same constant, free variable
or projection; (7) two applications with equal heads and arguments; (8) η for functions; (9) η
for structures; (10) the expansion of a string literal; (11) a structure with no fields.

In Lean: `DefEqLkern` is the conjunction of the seven examples of the book, for β, ζ with
arithmetic, step 2, η for structures, a structure with no fields, η for functions and proof
irrelevance; `defEqLkern` proves each by `rfl`.

Partial: The algorithm of the check is left out. Only seven examples are given. -/
def DefEqLkern : Prop :=
  (fun x : Nat => x) 3 = 3 ∧ (let y := 5; y + y) = 10 ∧ 2 + 2 = 4 ∧
    (∀ p : Nat × Nat, p = (p.1, p.2)) ∧ (∀ u v : Unit, u = v) ∧
      (∀ f : Nat → Nat, f = fun x => f x) ∧ ∀ (p : Prop) (h1 h2 : p), h1 = h2

/-- The seven examples of the check of definitional equality hold by `rfl`. -/
theorem defEqLkern : DefEqLkern :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- **Proposition (η for structures).** Let `S` be a structure with `n` fields. If `t : S p`,
then `t ≡ S.mk p (proj S 0 t) ... (proj S (n-1) t)`, and the check proves it. If `n = 0`, then
any two terms of `S p` are definitionally equal.

In Lean: for the structures `Prod` and `PProd` with two fields and `PUnit` with none, each equation
proved by `rfl`.

Partial: The rule for every other structure is left out. -/
@[book "prop:lkern-eta-structure"]
theorem etaStructureLkern :
    (∀ {α : Type u} {β : Type v} (t : α × β), t = (t.1, t.2)) ∧
      (∀ {α : Sort u} {β : Sort v} (t : PProd α β), t = ⟨t.1, t.2⟩) ∧
        ∀ s t : PUnit.{u}, s = t :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- **Proposition (Proof irrelevance in the kernel).** If `p` is a proposition and `h₁ h₂ : p`,
the check answers `h₁ ≡ h₂` at step 4, without looking at the proofs. If `h₁ : p` and `h₂ : q`
with `p ≢ q`, it answers that `h₁ ≢ h₂`.

In Lean: part 1, as the equation `h₁ = h₂` proved by `rfl`.

Partial: Part 2 is left out. -/
@[book "prop:lkern-proof-irrelevance"]
theorem proofIrrelevanceLkern (p : Prop) (h₁ h₂ : p) : h₁ = h₂ :=
  rfl

/-! ### Quotients -/

/-- **Definition (The quotient constants of Lean).** For `A : Sort u` and `r : A → A → Prop`,
the declaration `quotDecl` adds the constant `Quot r : Sort u`.

In Lean: `QuotLkern r` is `Quot r`. -/
@[book "def:lkern-quot"]
abbrev QuotLkern {α : Sort u} (r : α → α → Prop) : Sort u :=
  Quot r

/-- **Definition (The quotient constants of Lean).** The constant `Quot.mk r : A → Quot r`.

In Lean: `quotMkLkern r` is `Quot.mk r`. -/
@[book "def:lkern-quot"]
abbrev quotMkLkern {α : Sort u} (r : α → α → Prop) (a : α) : QuotLkern r :=
  Quot.mk r a

/-- **Definition (The quotient constants of Lean).** The constant
`Quot.lift : (f : A → B) → (∀ a b, r a b → f a = f b) → Quot r → B`, with the ι-step
`Quot.lift f h (Quot.mk r a) → f a`.

In Lean: `quotLiftLkern f h` is `Quot.lift f h`; the ι-step is `quotLiftLkern_mk`. -/
@[book "def:lkern-quot"]
abbrev quotLiftLkern {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β)
    (h : ∀ a b, r a b → f a = f b) : QuotLkern r → β :=
  Quot.lift f h

/-- The ι-step of `Quot.lift` holds by `rfl`. -/
theorem quotLiftLkern_mk {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β)
    (h : ∀ a b, r a b → f a = f b) (a : α) : quotLiftLkern f h (quotMkLkern r a) = f a :=
  rfl

/-- The constant `Quot.ind : (∀ a, P (Quot.mk r a)) → ∀ q : Quot r, P q`. -/
theorem quotIndLkern {α : Sort u} {r : α → α → Prop} {P : QuotLkern r → Prop}
    (h : ∀ a, P (quotMkLkern r a)) (q : QuotLkern r) : P q :=
  Quot.ind h q

/-- The axiom `Quot.sound : r a b → Quot.mk r a = Quot.mk r b`. -/
theorem quotSoundLkern {α : Sort u} {r : α → α → Prop} {a b : α} (h : r a b) :
    quotMkLkern r a = quotMkLkern r b :=
  Quot.sound h

/-- **Theorem (Function extensionality from quotients).** For functions `f, g : Π x : A, B x`, a
proof of `∀ x, f x = g x` gives a proof of `f = g` that uses the axiom `Quot.sound` and no other
axiom.

In Lean: the statement of `Quot.sound`, for the quotients of the type of `f`, is the hypothesis
`sound`, and the proof is the term of the book. That the kernel accepts it, with no axiom, is
shown by the declaration itself; `funextLkern` applies it to `Quot.sound`. -/
@[book "thm:lkern-funext"]
theorem funextOfSoundLkern {α : Sort u} {β : α → Sort v}
    (sound : ∀ {r : (∀ x, β x) → (∀ x, β x) → Prop} {f g : ∀ x, β x}, r f g →
      Quot.mk r f = Quot.mk r g)
    {f g : ∀ x, β x} (h : ∀ x, f x = g x) : f = g := by
  let eqv (f g : ∀ x, β x) : Prop := ∀ x, f x = g x
  let extfunApp (q : Quot eqv) (x : α) : β x :=
    Quot.liftOn q (fun f : ∀ x, β x => f x) (fun _ _ h => h x)
  exact congrArg extfunApp (sound (r := eqv) h)

/-- Function extensionality, from `Quot.sound`. -/
theorem funextLkern {α : Sort u} {β : α → Sort v} {f g : ∀ x, β x} (h : ∀ x, f x = g x) :
    f = g :=
  funextOfSoundLkern Quot.sound h

/-! ### Axioms -/

/-- **Theorem (Diaconescu).** In the type theory of Lean, with the axioms `Classical.choice` and
`propext` and with function extensionality, each proposition `p` satisfies `p ∨ ¬p`.

In Lean: the three principles are the hypotheses `choice`, for the types of `Type`, `propext'`
and `funext'`, for the functions `Prop → Prop`; the proof uses no axiom. -/
@[book "thm:lkern-diaconescu"]
theorem diaconescuLkern (choice : ∀ {α : Type}, Nonempty α → α)
    (propext' : ∀ {a b : Prop}, (a ↔ b) → a = b)
    (funext' : ∀ {f g : Prop → Prop}, (∀ x, f x = g x) → f = g) (p : Prop) : p ∨ ¬p := by
  have same : ∀ U V : Prop → Prop, U = V →
      ∀ (hU : Nonempty {x // U x}) (hV : Nonempty {x // V x}),
        (choice hU).1 = (choice hV).1 := by
    intro U V e
    subst e
    intro hU hV
    rfl
  have hU : Nonempty {x : Prop // x = True ∨ p} := ⟨⟨True, Or.inl rfl⟩⟩
  have hV : Nonempty {x : Prop // x = False ∨ p} := ⟨⟨False, Or.inl rfl⟩⟩
  have key : p → (choice hU).1 = (choice hV).1 := fun hp =>
    same _ _ (funext' fun _ => propext' ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩) hU hV
  rcases (choice hU).2 with hT | hp
  · rcases (choice hV).2 with hF | hp
    · exact Or.inr fun hp => cast (hT.symm.trans ((key hp).trans hF)) trivial
    · exact Or.inl hp
  · exact Or.inl hp

/-- **Theorem (Diaconescu).** Each proposition `p` satisfies `p ∨ ¬p`.

In Lean: this is `Classical.em`, whose proof is the one of the book. -/
@[book "thm:lkern-diaconescu"]
theorem emLkern (p : Prop) : p ∨ ¬p :=
  Classical.em p

/-- **Definition (The axioms of a declaration).** In an environment, a declaration `d` uses a
constant `c` if `c` occurs in the type of `d`. It also uses `c` if `d` is a definition, a
theorem or an opaque constant and `c` occurs in its value, or if `d` is an inductive type and
`c` is one of its constructors. A recursor uses only the constants of its type, and the four
constants of quotients use nothing.

In Lean: the constants that occur in an expression are given by `Lean.Expr.getUsedConstants`.
An axiom and a constructor use the constants of their types. -/
@[book "def:lkern-axiom-dependency"]
def UsesLkern (E : EnvLkern) (d c : Lean.Name) : Prop :=
  match E d with
  | none => False
  | some (.quotInfo _) => False
  | some (.defnInfo v) => c ∈ v.type.getUsedConstants ∨ c ∈ v.value.getUsedConstants
  | some (.thmInfo v) => c ∈ v.type.getUsedConstants ∨ c ∈ v.value.getUsedConstants
  | some (.opaqueInfo v) => c ∈ v.type.getUsedConstants ∨ c ∈ v.value.getUsedConstants
  | some (.inductInfo v) => c ∈ v.type.getUsedConstants ∨ c ∈ v.ctors
  | some i => c ∈ i.type.getUsedConstants

/-- A name `a` is an axiom of the environment `E`. -/
def IsAxiomLkern (E : EnvLkern) (a : Lean.Name) : Prop :=
  ∃ v, E a = some (.axiomInfo v)

/-- **Definition (The axioms of a declaration).** The axioms of a declaration `d`, written
`D(d)`, are the axioms reached from `d` by a chain of zero or more uses.

In Lean: `axiomsLkern E d` is a set of names. -/
@[book "def:lkern-axiom-dependency"]
def axiomsLkern (E : EnvLkern) (d : Lean.Name) : Set Lean.Name :=
  {a | IsAxiomLkern E a ∧ ReflTransGen (UsesLkern E) d a}

/-- The declarations `e` of `E` with `D(e) ⊆ D(d)`. -/
def keepLkern (E : EnvLkern) (d : Lean.Name) : Set Lean.Name :=
  {e | axiomsLkern E e ⊆ axiomsLkern E d}

/-- **Theorem (The axioms of a declaration are enough).** Let `E` be an environment that the
kernel accepts, and `d` a declaration of `E`. Remove from `E` every declaration `e` with
`D(e) ⊄ D(d)`, and call the result `E'`. Then `d` is in `E'`, and the kernel accepts `E'`, with
its declarations in the order of `E`. So `d` is a theorem of Lean with the axioms `D(d)` and no
other.

In Lean: `E'` is the set `keepLkern E d`. Stated are that `d` is in `E'`, that every constant used
by a declaration of `E'` is in `E'`, and that each axiom in `E'` is in `D(d)`.

Partial: That the kernel accepts `E'` is left out. -/
theorem axiomClosureLkern (E : EnvLkern) (d : Lean.Name) :
    d ∈ keepLkern E d ∧ (∀ e ∈ keepLkern E d, ∀ c, UsesLkern E e c → c ∈ keepLkern E d) ∧
      ∀ a ∈ keepLkern E d, IsAxiomLkern E a → a ∈ axiomsLkern E d := by
  refine ⟨fun _ h => h, ?_, ?_⟩
  · intro e he c hc a ha
    exact he ⟨ha.1, ReflTransGen.head hc ha.2⟩
  · intro a ha hax
    exact ha ⟨hax, ReflTransGen.refl⟩

end Math3.F7
