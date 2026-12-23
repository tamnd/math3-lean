/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch01Untyped
import Mathlib.Data.W.Constructions

/-!
# F7 Chapter 8: Inductive Types

The statements of Chapter 8 of F7 Type Theory.

System T and the calculus of the negative constructor `D.lam` are written with de Bruijn
indices, in the style of Chapter 1: `TmIndt` and `TmNegIndt`, with a renaming, a
substitution and one step of reduction in any position.

An inductive declaration is a signature `SigIndt`: a type of constructors, for each
constructor one type of its non-recursive arguments, a type of its recursive arguments, and
for each recursive argument the type of its binders `y⃗`. The type `TIndt D` it declares is a
W-type of Mathlib, and its recursor `recIndt` is built from `WType.rec`. W-types are
Mathlib's `WType`, and the other inductive types (families, the pair type, lists,
accessibility) are Lean's own.

The partial ties leave out the following. `def:indt-declaration`, `def:indt-recursor`,
`thm:indt-recursor-type` and `prop:indt-induction` are for declarations without parameters,
in the sort `Type u`, whose non-recursive arguments come in one type and do not depend on the
recursive ones, and whose recursive arguments take a single binder type. `def:indt-positive`
is a test on a syntax of argument types without dependent arrows, parameters or indices.
`def:indt-family` gives two examples of families, the general notion being Lean's own
`inductive`. `prop:indt-projection` is for a pair type, the case `m = 2`.

These statements are not stated here: `thm:indt-system-t-sn`, `thm:indt-system-t-pa`,
`prop:indt-iota`.
-/

namespace Math3.F7

universe u v w

/-! ## System T -/

/-- The types of System T: `ℕ` and `A → B`. -/
inductive TyIndt : Type
  | nat : TyIndt
  | arr : TyIndt → TyIndt → TyIndt
  deriving DecidableEq

/-- **Definition (System T), the terms.** The terms of the simply typed λ-calculus in the
style of Church, with the constants `0` and `S` and a recursor `R_A` for each type `A`, the
constants written with all their arguments.

In Lean: de Bruijn indices; `natrec A a g n` is `R_A a g n`. -/
@[book "def:indt-system-t"]
inductive TmIndt : Type
  | var : ℕ → TmIndt
  | lam : TyIndt → TmIndt → TmIndt
  | app : TmIndt → TmIndt → TmIndt
  | zero : TmIndt
  | succ : TmIndt → TmIndt
  | natrec : TyIndt → TmIndt → TmIndt → TmIndt → TmIndt
  deriving DecidableEq

/-- Renaming of the free variables of a System T term. -/
def renIndt (ρ : ℕ → ℕ) : TmIndt → TmIndt
  | .var i => .var (ρ i)
  | .lam A b => .lam A (renIndt (upRenUlc ρ) b)
  | .app f a => .app (renIndt ρ f) (renIndt ρ a)
  | .zero => .zero
  | .succ n => .succ (renIndt ρ n)
  | .natrec A a g n => .natrec A (renIndt ρ a) (renIndt ρ g) (renIndt ρ n)

/-- A substitution moved under a binder. -/
def upIndt (σ : ℕ → TmIndt) : ℕ → TmIndt
  | 0 => .var 0
  | i + 1 => renIndt Nat.succ (σ i)

/-- Parallel substitution in a System T term. -/
def sbIndt (σ : ℕ → TmIndt) : TmIndt → TmIndt
  | .var i => σ i
  | .lam A b => .lam A (sbIndt (upIndt σ) b)
  | .app f a => .app (sbIndt σ f) (sbIndt σ a)
  | .zero => .zero
  | .succ n => .succ (sbIndt σ n)
  | .natrec A a g n => .natrec A (sbIndt σ a) (sbIndt σ g) (sbIndt σ n)

/-- The substitution that sends `0` to `N` and `i + 1` to `σ i`. -/
def consIndt (N : TmIndt) (σ : ℕ → TmIndt) : ℕ → TmIndt
  | 0 => N
  | i + 1 => σ i

/-- **Definition (System T), the typing rules.** The rules of the simply typed λ-calculus,
with `Γ ⊢ 0 : ℕ`, `Γ ⊢ S n : ℕ` from `Γ ⊢ n : ℕ`, and `Γ ⊢ R_A a g n : A` from
`Γ ⊢ a : A`, `Γ ⊢ g : ℕ → A → A` and `Γ ⊢ n : ℕ`.

In Lean: the context is a list of types, the variable `i` having the type at position `i`. -/
@[book "def:indt-system-t"]
inductive HasTypeIndt : List TyIndt → TmIndt → TyIndt → Prop
  | var {Γ : List TyIndt} {i : ℕ} {A : TyIndt} : Γ[i]? = some A → HasTypeIndt Γ (.var i) A
  | lam {Γ : List TyIndt} {A B : TyIndt} {b : TmIndt} :
      HasTypeIndt (A :: Γ) b B → HasTypeIndt Γ (.lam A b) (.arr A B)
  | app {Γ : List TyIndt} {A B : TyIndt} {f a : TmIndt} :
      HasTypeIndt Γ f (.arr A B) → HasTypeIndt Γ a A → HasTypeIndt Γ (.app f a) B
  | zero {Γ : List TyIndt} : HasTypeIndt Γ .zero .nat
  | succ {Γ : List TyIndt} {n : TmIndt} : HasTypeIndt Γ n .nat → HasTypeIndt Γ (.succ n) .nat
  | natrec {Γ : List TyIndt} {A : TyIndt} {a g n : TmIndt} :
      HasTypeIndt Γ a A → HasTypeIndt Γ g (.arr .nat (.arr A A)) → HasTypeIndt Γ n .nat →
      HasTypeIndt Γ (.natrec A a g n) A

/-- **Definition (System T), the steps.** Beside the β-step there are two steps for the
recursor: `R_A a g 0 → a` and `R_A a g (S n) → g n (R_A a g n)`.

In Lean: each step at the root or inside one of the parts of a term. -/
@[book "def:indt-system-t"]
inductive StepIndt : TmIndt → TmIndt → Prop
  | beta {A : TyIndt} {b a : TmIndt} : StepIndt (.app (.lam A b) a) (sbIndt (consIndt a .var) b)
  | recZero {A : TyIndt} {a g : TmIndt} : StepIndt (.natrec A a g .zero) a
  | recSucc {A : TyIndt} {a g n : TmIndt} :
      StepIndt (.natrec A a g (.succ n)) (.app (.app g n) (.natrec A a g n))
  | lam {A : TyIndt} {b b' : TmIndt} : StepIndt b b' → StepIndt (.lam A b) (.lam A b')
  | appL {f f' a : TmIndt} : StepIndt f f' → StepIndt (.app f a) (.app f' a)
  | appR {f a a' : TmIndt} : StepIndt a a' → StepIndt (.app f a) (.app f a')
  | succ {n n' : TmIndt} : StepIndt n n' → StepIndt (.succ n) (.succ n')
  | recA {A : TyIndt} {a a' g n : TmIndt} :
      StepIndt a a' → StepIndt (.natrec A a g n) (.natrec A a' g n)
  | recG {A : TyIndt} {a g g' n : TmIndt} :
      StepIndt g g' → StepIndt (.natrec A a g n) (.natrec A a g' n)
  | recN {A : TyIndt} {a g n n' : TmIndt} :
      StepIndt n n' → StepIndt (.natrec A a g n) (.natrec A a g n')

/-- **Definition (System T), the numerals.** The numeral `k` is `S (S (⋯ (S 0)))` with `k`
symbols `S`.

In Lean: by recursion on `k`. -/
@[book "def:indt-system-t"]
def numIndt : ℕ → TmIndt
  | 0 => .zero
  | k + 1 => .succ (numIndt k)

theorem hasTypeIndt_num (Γ : List TyIndt) (k : ℕ) : HasTypeIndt Γ (numIndt k) .nat := by
  induction k with
  | zero => exact .zero
  | succ k ih => exact .succ ih

/-- The term `g (k - 1) (⋯ (g 1 (g 0 a)))` with `k` copies of `g`. -/
def iterIndt (g a : TmIndt) : ℕ → TmIndt
  | 0 => a
  | k + 1 => .app (.app g (numIndt k)) (iterIndt g a k)

theorem stepIndt_appR {f a a' : TmIndt} (h : Relation.ReflTransGen StepIndt a a') :
    Relation.ReflTransGen StepIndt (.app f a) (.app f a') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (.appR hs)

/-- The recursor on the numeral `k` unfolds once for each `S`. -/
theorem natrecIndt_num (A : TyIndt) (a g : TmIndt) (k : ℕ) :
    Relation.ReflTransGen StepIndt (.natrec A a g (numIndt k)) (iterIndt g a k) := by
  induction k with
  | zero => exact .single .recZero
  | succ k ih =>
    exact .head .recSucc (stepIndt_appR ih)

/-! ## Declarations and recursors -/

/-- **Definition (Inductive declaration).** An inductive declaration gives a name `T`,
parameters, a sort `s` and a list of constructors `c : (a₁ : A₁) → ⋯ → (aₘ : Aₘ) → T p⃗`, in
which each `A_l` may use `p⃗` and the earlier arguments. An argument is recursive if `T`
occurs in `A_l`, and then `A_l = (y₁ : B₁) → ⋯ → (y_r : B_r) → T p⃗` with `T` in no `B_j`.

In Lean: a declaration in the sort `Type u`. `C` is the type of the constructors, `A c` the type
of all non-recursive arguments of `c` together, `R c a` the type that lists its recursive
arguments, and `B c a r` the type of the binders `y⃗` of the recursive argument `r`, all in one
type. The recursive arguments come after the non-recursive ones and the later arguments do not
depend on them. -/
@[book "def:indt-declaration"]
structure SigIndt : Type (u + 1) where
  /-- The constructors. -/
  C : Type u
  /-- The non-recursive arguments of a constructor. -/
  A : C → Type u
  /-- The recursive arguments of a constructor. -/
  R : (c : C) → A c → Type u
  /-- The binders of a recursive argument. -/
  B : (c : C) → (a : A c) → R c a → Type u

/-- **Definition (Inductive declaration), the type.** The type `T` given by a declaration.

In Lean: the W-type whose labels are a constructor with its non-recursive arguments, and
whose branches at such a label are a recursive argument with values of its binders. -/
@[book "def:indt-declaration"]
abbrev TIndt (D : SigIndt.{u}) : Type u :=
  WType fun p : (Σ c : D.C, D.A c) => Σ r : D.R p.1 p.2, D.B p.1 p.2 r

/-- **Definition (Inductive declaration), the constructors.** The constructor `c` applied to
its non-recursive arguments `a` and its recursive arguments `g r`, each a function of its
binders.

In Lean: a node of the W-type.

Partial: The parameters of a declaration are left out, and so are the arguments whose type depends
on an earlier recursive argument. -/
@[book "def:indt-declaration"]
def mkIndt (D : SigIndt.{u}) (c : D.C) (a : D.A c) (g : (r : D.R c a) → D.B c a r → TIndt D) :
    TIndt D :=
  WType.mk ⟨c, a⟩ fun q => g q.1 q.2

/-- **Definition (Recursor), the minor premise.** For a motive `M` and a constructor `c`,
`M_c = (a⃗ : A⃗) → H_{l₁} → ⋯ → H_{l_q} → M (c a⃗)` with `H_l = (y⃗ : B⃗) → M (a_l y⃗)` for the
recursive arguments `a_l`.

In Lean: for the declarations of `SigIndt`, the minor premises of all constructors in one
function of the constructor, its non-recursive arguments `a`, its recursive arguments `g`,
and the hypotheses `H_l`, one for each recursive argument `r`. -/
@[book "def:indt-recursor"]
def MinorIndt (D : SigIndt.{u}) (M : TIndt D → Sort v) :=
  (c : D.C) → (a : D.A c) → (g : (r : D.R c a) → D.B c a r → TIndt D) →
    ((r : D.R c a) → (y : D.B c a r) → M (g r y)) → M (mkIndt D c a g)

/-- **Definition (Recursor).** The recursor `T.rec : {motive} → M_{c₁} → ⋯ → M_{cₙ} →
(t : T) → motive t`, with the step `T.rec f⃗ (c_j a⃗) → f_j a⃗ h_{l₁} ⋯ h_{l_q}` where
`h_l = λy⃗. T.rec f⃗ (a_l y⃗)`.

In Lean: for the declarations of `SigIndt`, built from `WType.rec`, with the cases in one
`MinorIndt`. -/
@[book "def:indt-recursor"]
noncomputable def recIndt {D : SigIndt.{u}} {M : TIndt D → Sort v} (f : MinorIndt D M)
    (t : TIndt D) : M t :=
  WType.rec (motive := M) (fun p k ih => f p.1 p.2 (fun r y => k ⟨r, y⟩) fun r y => ih ⟨r, y⟩) t

/-- **Theorem (Type of the recursor).** Each ι-rule keeps the type: if the left side has a
type, then the right side has the same type, `motive (c_j a⃗)`.

In Lean: for the declarations of `SigIndt`, the ι-rule as an equation between two terms of
the type `M (mkIndt D c a g)`, which Lean checks, and which holds by `rfl`. -/
@[book "thm:indt-recursor-type"]
theorem recIndt_iota {D : SigIndt.{u}} {M : TIndt D → Sort v} (f : MinorIndt D M) (c : D.C)
    (a : D.A c) (g : (r : D.R c a) → D.B c a r → TIndt D) :
    recIndt f (mkIndt D c a g) = f c a g fun r y => recIndt f (g r y) :=
  rfl

/-- **Proposition (Induction and uniqueness).**
1. For a motive `motive : T p⃗ → Prop`, the type of `T.rec` is the principle of structural
   induction for `T`.
2. A function `g : (t : T p⃗) → motive t` that satisfies the ι-rules as equations,
   `g (c_j a⃗) = f_j a⃗ (λy⃗. g (a_l y⃗))_l`, is `T.rec f⃗` at every `t`, given function
   extensionality.

In Lean: for the declarations of `SigIndt`. -/
@[book "prop:indt-induction"]
theorem inductionIndt (D : SigIndt.{u}) :
    (∀ M : TIndt D → Prop, MinorIndt D M → ∀ t, M t) ∧
    ∀ (M : TIndt D → Sort v) (f : MinorIndt D M) (h : (t : TIndt D) → M t),
      (∀ c a g, h (mkIndt D c a g) = f c a g fun r y => h (g r y)) →
      ∀ t, h t = recIndt f t := by
  refine ⟨fun M f t => recIndt f t, fun M f h hh t => ?_⟩
  induction t with
  | mk p k ih =>
    obtain ⟨c, a⟩ := p
    refine (hh c a fun r y => k ⟨r, y⟩).trans ?_
    exact congrArg (f c a fun r y => k ⟨r, y⟩) (funext fun r => funext fun y => ih ⟨r, y⟩)

/-! ## Strict positivity -/

/-- Argument types of a constructor: `self` is `T p⃗`, `atom n` a type in which `T` does not
occur, `arr B C` the arrow `B → C`, and `app F X` a type constructor `F` applied to `X`. -/
inductive ArgIndt : Type
  | self : ArgIndt
  | atom : ℕ → ArgIndt
  | arr : ArgIndt → ArgIndt → ArgIndt
  | app : ArgIndt → ArgIndt → ArgIndt
  deriving DecidableEq

/-- Whether `T` occurs in an argument type. -/
def occursIndt : ArgIndt → Bool
  | .self => true
  | .atom _ => false
  | .arr B C => occursIndt B || occursIndt C
  | .app F X => occursIndt F || occursIndt X

/-- Whether an argument type is `B₁ → ⋯ → B_k → T p⃗` with `T` in no `B_j`. -/
def spineIndt : ArgIndt → Bool
  | .self => true
  | .arr B C => !occursIndt B && spineIndt C
  | _ => false

/-- **Definition (Strict positivity).** A type `A` is strictly positive in `T` if `T` does
not occur in `A`, or if `A = (y₁ : B₁) → ⋯ → (y_k : B_k) → T p⃗ ı⃗` with `k ≥ 0`, where `T`
occurs in no `B_j` and in no index.

In Lean: for the argument types of `ArgIndt`. -/
@[book "def:indt-positive"]
def strictPosIndt (A : ArgIndt) : Bool :=
  !occursIndt A || spineIndt A

/-- **Definition (Strict positivity), of a declaration.** A declaration is strictly positive
if each argument type of each constructor is strictly positive in `T`.

In Lean: a declaration is the list of its constructors, each the list of its argument types;
with no indices, the condition on the type each constructor returns is empty.

Partial: The dependent arrows and the indices are left out. -/
@[book "def:indt-positive"]
def posDeclIndt (d : List (List ArgIndt)) : Bool :=
  d.all fun c => c.all strictPosIndt

/-- `ℕ`, with `zero : ℕ` and `succ : ℕ → ℕ`, is strictly positive. -/
theorem posDeclIndt_nat : posDeclIndt [[], [.self]] = true := rfl

/-- Trees with a constructor `(ℕ → T) → T` are strictly positive. -/
theorem posDeclIndt_tree : posDeclIndt [[], [.arr (.atom 0) .self]] = true := rfl

/-- `D` with `lam : (D → D) → D` is not strictly positive. -/
theorem posDeclIndt_lam : posDeclIndt [[.arr .self .self]] = false := rfl

/-- `Bad` with `mk : (Bad → False) → Bad` is not strictly positive. -/
theorem posDeclIndt_bad : posDeclIndt [[.arr .self (.atom 0)]] = false := rfl

/-! ## A negative constructor -/

/-- The types of the calculus with `D`: `D` and `A → B`. -/
inductive TyNegIndt : Type
  | D : TyNegIndt
  | arr : TyNegIndt → TyNegIndt → TyNegIndt
  deriving DecidableEq

/-- The terms of the calculus with `D`: `mk t` is `lam t`, the constructor of `D`, and
`drec F t` is `D.rec F t`. -/
inductive TmNegIndt : Type
  | var : ℕ → TmNegIndt
  | lam : TyNegIndt → TmNegIndt → TmNegIndt
  | app : TmNegIndt → TmNegIndt → TmNegIndt
  | mk : TmNegIndt → TmNegIndt
  | drec : TmNegIndt → TmNegIndt → TmNegIndt
  deriving DecidableEq

/-- Renaming of the free variables. -/
def renNegIndt (ρ : ℕ → ℕ) : TmNegIndt → TmNegIndt
  | .var i => .var (ρ i)
  | .lam A b => .lam A (renNegIndt (upRenUlc ρ) b)
  | .app f a => .app (renNegIndt ρ f) (renNegIndt ρ a)
  | .mk t => .mk (renNegIndt ρ t)
  | .drec F t => .drec (renNegIndt ρ F) (renNegIndt ρ t)

/-- A substitution moved under a binder. -/
def upNegIndt (σ : ℕ → TmNegIndt) : ℕ → TmNegIndt
  | 0 => .var 0
  | i + 1 => renNegIndt Nat.succ (σ i)

/-- Parallel substitution. -/
def sbNegIndt (σ : ℕ → TmNegIndt) : TmNegIndt → TmNegIndt
  | .var i => σ i
  | .lam A b => .lam A (sbNegIndt (upNegIndt σ) b)
  | .app f a => .app (sbNegIndt σ f) (sbNegIndt σ a)
  | .mk t => .mk (sbNegIndt σ t)
  | .drec F t => .drec (sbNegIndt σ F) (sbNegIndt σ t)

/-- The substitution that sends `0` to `N` and `i + 1` to `σ i`. -/
def consNegIndt (N : TmNegIndt) (σ : ℕ → TmNegIndt) : ℕ → TmNegIndt
  | 0 => N
  | i + 1 => σ i

/-- The right side `F a (λy:D. D.rec F (a y))` of the ι-rule for `D.rec F (lam a)`. -/
def iotaNegIndt (F a : TmNegIndt) : TmNegIndt :=
  .app (.app F a)
    (.lam .D (.drec (renNegIndt Nat.succ F) (.app (renNegIndt Nat.succ a) (.var 0))))

/-- The typing rules: those of the simply typed λ-calculus, `lam : (D → D) → D`, and the
recursor with the motive `λ_. D → D`, whose minor premise has the type
`(D → D) → (D → D → D) → D → D`. -/
inductive HasTypeNegIndt : List TyNegIndt → TmNegIndt → TyNegIndt → Prop
  | var {Γ : List TyNegIndt} {i : ℕ} {A : TyNegIndt} :
      Γ[i]? = some A → HasTypeNegIndt Γ (.var i) A
  | lam {Γ : List TyNegIndt} {A B : TyNegIndt} {b : TmNegIndt} :
      HasTypeNegIndt (A :: Γ) b B → HasTypeNegIndt Γ (.lam A b) (.arr A B)
  | app {Γ : List TyNegIndt} {A B : TyNegIndt} {f a : TmNegIndt} :
      HasTypeNegIndt Γ f (.arr A B) → HasTypeNegIndt Γ a A → HasTypeNegIndt Γ (.app f a) B
  | mk {Γ : List TyNegIndt} {t : TmNegIndt} :
      HasTypeNegIndt Γ t (.arr .D .D) → HasTypeNegIndt Γ (.mk t) .D
  | drec {Γ : List TyNegIndt} {F t : TmNegIndt} :
      HasTypeNegIndt Γ F (.arr (.arr .D .D) (.arr (.arr .D (.arr .D .D)) (.arr .D .D))) →
      HasTypeNegIndt Γ t .D → HasTypeNegIndt Γ (.drec F t) (.arr .D .D)

/-- The steps: β, the ι-rule `D.rec F (lam a) → F a (λy. D.rec F (a y))`, in any position. -/
inductive StepNegIndt : TmNegIndt → TmNegIndt → Prop
  | beta {A : TyNegIndt} {b a : TmNegIndt} :
      StepNegIndt (.app (.lam A b) a) (sbNegIndt (consNegIndt a .var) b)
  | iota {F a : TmNegIndt} : StepNegIndt (.drec F (.mk a)) (iotaNegIndt F a)
  | lam {A : TyNegIndt} {b b' : TmNegIndt} :
      StepNegIndt b b' → StepNegIndt (.lam A b) (.lam A b')
  | appL {f f' a : TmNegIndt} : StepNegIndt f f' → StepNegIndt (.app f a) (.app f' a)
  | appR {f a a' : TmNegIndt} : StepNegIndt a a' → StepNegIndt (.app f a) (.app f a')
  | mk {t t' : TmNegIndt} : StepNegIndt t t' → StepNegIndt (.mk t) (.mk t')
  | drecL {F F' t : TmNegIndt} : StepNegIndt F F' → StepNegIndt (.drec F t) (.drec F' t)
  | drecR {F t t' : TmNegIndt} : StepNegIndt t t' → StepNegIndt (.drec F t) (.drec F t')

/-- All one-step reducts of a term. -/
def stepsNegIndt : TmNegIndt → List TmNegIndt
  | .var _ => []
  | .lam A b => (stepsNegIndt b).map (TmNegIndt.lam A)
  | .app f a =>
    (match f with
      | .lam _ b => [sbNegIndt (consNegIndt a .var) b]
      | _ => []) ++
      ((stepsNegIndt f).map (fun f' => .app f' a) ++ (stepsNegIndt a).map (TmNegIndt.app f))
  | .mk t => (stepsNegIndt t).map TmNegIndt.mk
  | .drec F t =>
    (match t with
      | .mk a => [iotaNegIndt F a]
      | _ => []) ++
      ((stepsNegIndt F).map (fun F' => .drec F' t) ++ (stepsNegIndt t).map (TmNegIndt.drec F))

theorem stepsNegIndt_complete {t u : TmNegIndt} (h : StepNegIndt t u) : u ∈ stepsNegIndt t := by
  induction h with
  | beta => simp [stepsNegIndt]
  | iota => simp [stepsNegIndt]
  | lam _ ih => simp [stepsNegIndt, ih]
  | appL _ ih => simp [stepsNegIndt, ih]
  | appR _ ih => simp [stepsNegIndt, ih]
  | mk _ ih => simp [stepsNegIndt, ih]
  | drecL _ ih => simp [stepsNegIndt, ih]
  | drecR _ ih => simp [stepsNegIndt, ih]

/-- The case `λa:D→D. λh:D→D→D. a` of the recursor, so that `D.rec F (lam a) →* a`. -/
def fNegIndt : TmNegIndt :=
  .lam (.arr .D .D) (.lam (.arr .D (.arr .D .D)) (.var 1))

/-- The term `ω = λx:D. D.rec F x x`. -/
def omegaNegIndt : TmNegIndt :=
  .lam .D (.app (.drec fNegIndt (.var 0)) (.var 0))

/-- The term `δ = lam ω`. -/
def deltaNegIndt : TmNegIndt := .mk omegaNegIndt

/-- The term `Ω = ω δ` of type `D`. -/
def bigOmegaNegIndt : TmNegIndt := .app omegaNegIndt deltaNegIndt

/-- The term `λy:D. D.rec F (ω y)` made by the ι-step. -/
def hNegIndt : TmNegIndt := .lam .D (.drec fNegIndt (.app omegaNegIndt (.var 0)))

/-- The term `hNegIndt` after its β-step. -/
def hNegIndt₂ : TmNegIndt :=
  .lam .D (.drec fNegIndt (.app (.drec fNegIndt (.var 0)) (.var 0)))

/-- The six terms that `Ω` reduces to. -/
def LoopNegIndt (t : TmNegIndt) : Prop :=
  t = bigOmegaNegIndt ∨ t = .app (.drec fNegIndt deltaNegIndt) deltaNegIndt ∨
    t = .app (.app (.app fNegIndt omegaNegIndt) hNegIndt) deltaNegIndt ∨
    t = .app (.app (.app fNegIndt omegaNegIndt) hNegIndt₂) deltaNegIndt ∨
    t = .app (.app (.lam (.arr .D (.arr .D .D)) omegaNegIndt) hNegIndt) deltaNegIndt ∨
    t = .app (.app (.lam (.arr .D (.arr .D .D)) omegaNegIndt) hNegIndt₂) deltaNegIndt

instance : DecidablePred LoopNegIndt := fun t =>
  inferInstanceAs (Decidable (t = bigOmegaNegIndt ∨
    t = .app (.drec fNegIndt deltaNegIndt) deltaNegIndt ∨
    t = .app (.app (.app fNegIndt omegaNegIndt) hNegIndt) deltaNegIndt ∨
    t = .app (.app (.app fNegIndt omegaNegIndt) hNegIndt₂) deltaNegIndt ∨
    t = .app (.app (.lam (.arr .D (.arr .D .D)) omegaNegIndt) hNegIndt) deltaNegIndt ∨
    t = .app (.app (.lam (.arr .D (.arr .D .D)) omegaNegIndt) hNegIndt₂) deltaNegIndt))

theorem loopNegIndt_closed (t : TmNegIndt) (ht : LoopNegIndt t) :
    ∀ u ∈ stepsNegIndt t, LoopNegIndt u := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem loopNegIndt_step (t : TmNegIndt) (ht : LoopNegIndt t) : ∃ u, StepNegIndt t u := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, .beta⟩, ⟨_, .appL .iota⟩, ⟨_, .appL (.appL .beta)⟩, ⟨_, .appL (.appL .beta)⟩,
    ⟨_, .appL .beta⟩, ⟨_, .appL .beta⟩]

theorem loopNegIndt_reach {t : TmNegIndt}
    (h : Relation.ReflTransGen StepNegIndt bigOmegaNegIndt t) : LoopNegIndt t := by
  induction h with
  | refl => exact .inl rfl
  | tail _ hs ih => exact loopNegIndt_closed _ ih _ (stepsNegIndt_complete hs)

theorem hasTypeNegIndt_bigOmega : HasTypeNegIndt [] bigOmegaNegIndt .D := by
  have hF : HasTypeNegIndt [.D] fNegIndt
      (.arr (.arr .D .D) (.arr (.arr .D (.arr .D .D)) (.arr .D .D))) :=
    .lam (.lam (.var rfl))
  have hω : HasTypeNegIndt [] omegaNegIndt (.arr .D .D) :=
    .lam (.app (.drec hF (.var rfl)) (.var rfl))
  exact .app hω (.mk hω)

/-- **Theorem (Negative constructors).**
1. Add to the simply typed calculus the type `D`, the constructor `lam : (D → D) → D` and the
   recursor `D.rec` with the motive `λ_. D → D`. Then there is a closed term of type `D` with
   no normal form.
2. Add to Lean's logic a proposition `Bad` with a constructor `mk : (Bad → False) → Bad` and
   the case analysis `Bad.rec' : ((Bad → False) → C) → Bad → C` for each proposition `C`.
   Then `False` has a proof.

In Lean: in part 1 the calculus is `TmNegIndt`, the term is `Ω = ω (lam ω)` with
`ω = λx:D. D.rec F x x` and `F = λa. λh. a`, and "no normal form" says that each term `Ω`
reduces to has a step. In part 2, `Bad`, `mk` and `Bad.rec'` are hypotheses. -/
@[book "thm:indt-negative"]
theorem negativeIndt :
    (HasTypeNegIndt [] bigOmegaNegIndt .D ∧
      ¬ ∃ t, Relation.ReflTransGen StepNegIndt bigOmegaNegIndt t ∧ ¬ ∃ u, StepNegIndt t u) ∧
    ∀ Bad : Prop, ((Bad → False) → Bad) → (∀ C : Prop, ((Bad → False) → C) → Bad → C) →
      False := by
  refine ⟨⟨hasTypeNegIndt_bigOmega, ?_⟩, ?_⟩
  · rintro ⟨t, ht, hn⟩
    exact hn (loopNegIndt_step t (loopNegIndt_reach ht))
  · intro Bad mk rec'
    have notBad : Bad → False := fun b => rec' False (fun f => f b) b
    exact notBad (mk notBad)

/-! ## W-types -/

/-- **Definition (W-type).** For a type `A` and `B : A → Type`, the W-type `W_{a:A} B a` is the
inductive type with one constructor `sup : (a : A) → (B a → W) → W`.

In Lean: Mathlib's `WType B`. -/
@[book "def:indt-w-type"]
abbrev WIndt {A : Type u} (B : A → Type v) : Type (max u v) := WType B

/-- **Definition (W-type), the constructor.** `sup a f` is a node with the label `a` and a
subtree `f b` for each `b : B a`.

In Lean: `WType.mk`. -/
@[book "def:indt-w-type"]
def supIndt {A : Type u} {B : A → Type v} (a : A) (f : B a → WIndt B) : WIndt B :=
  WType.mk a f

/-- The map `to : ℕ → N` into the W-type of Mathlib's `WType.Natα` and `WType.Natβ`. -/
def toWIndt : ℕ → WIndt WType.Natβ
  | 0 => supIndt WType.Natα.zero Empty.elim
  | n + 1 => supIndt WType.Natα.succ fun _ => toWIndt n

/-- The map `from : N → ℕ`. -/
def fromWIndt : WType WType.Natβ → ℕ
  | WType.mk .zero _ => 0
  | WType.mk .succ f => fromWIndt (f ()) + 1

/-- **Proposition (ℕ as a W-type).** Let `N = W_{a : Natα} Natβ a`, with `to 0 = sup zero e`,
`to (n + 1) = sup succ (λ_. to n)`, `from (sup zero f) = 0` and
`from (sup succ f) = from (f ()) + 1`. Then `from (to n) = n` for every `n`, and with
function extensionality `to (from w) = w` for every `w`.

In Lean: `Natα` and `Natβ` are Mathlib's `WType.Natα` and `WType.Natβ`. -/
@[book "prop:indt-nat-w"]
theorem natWIndt : (∀ n, fromWIndt (toWIndt n) = n) ∧ ∀ w, toWIndt (fromWIndt w) = w := by
  refine ⟨fun n => ?_, fun w => ?_⟩
  · induction n with
    | zero => rfl
    | succ n ih => exact congrArg (· + 1) ih
  · induction w with
    | mk a f ih =>
      cases a with
      | zero =>
        obtain rfl : f = Empty.elim := funext fun e => nomatch e
        rfl
      | succ =>
        change WType.mk _ (fun _ => toWIndt (fromWIndt (f ()))) = _
        exact congrArg (WType.mk WType.Natα.succ) (funext fun u => by cases u; exact ih ())

/-- The map `h = W.rec (λa f r. c ⟨a, r⟩) : W → C`. -/
noncomputable def wHomIndt {A : Type u} {B : A → Type v} (C : Type w)
    (c : (Σ a : A, (B a → C)) → C) : WIndt B → C :=
  fun t => WType.rec (motive := fun _ => C) (fun a _ r => c ⟨a, r⟩) t

/-- **Theorem (W-types are initial).** For a type `C` and `c : (Σ_{a:A} (B a → C)) → C`,
`h = W.rec (λa f r. c ⟨a, r⟩)` satisfies `h (sup a f) = c ⟨a, h ∘ f⟩`, as a definitional
equality. With function extensionality, each `k : W → C` that satisfies the same equation is
equal to `h` at every tree.

In Lean: the definitional equality is a proof by `rfl`. -/
@[book "thm:indt-w-initial"]
theorem wInitialIndt {A : Type u} {B : A → Type v} (C : Type w)
    (c : (Σ a : A, (B a → C)) → C) :
    (∀ a f, wHomIndt C c (supIndt a f) = c ⟨a, wHomIndt C c ∘ f⟩) ∧
    ∀ k : WIndt B → C, (∀ a f, k (supIndt a f) = c ⟨a, k ∘ f⟩) →
      ∀ t, k t = wHomIndt C c t := by
  refine ⟨fun _ _ => rfl, fun k hk t => ?_⟩
  induction t with
  | mk a f ih => exact (hk a f).trans (congrArg (fun g => c ⟨a, g⟩) (funext ih))

/-- The branches of the binary trees: none at the label `none` of a leaf, and `Bool` at the
label `some a` of a node. -/
def TreeBIndt (α : Type) : Option α → Type
  | none => Empty
  | some _ => Bool

/-- The binary trees with a label in `α` at each node, as a W-type. -/
abbrev WTreeIndt (α : Type) : Type := WType (TreeBIndt α)

/-- The leaf. -/
def WTreeIndt.leaf {α : Type} : WTreeIndt α := ⟨none, Empty.elim⟩

/-- The node with the subtrees `l` and `r` and the label `a`. -/
def WTreeIndt.node {α : Type} (l : WTreeIndt α) (a : α) (r : WTreeIndt α) : WTreeIndt α :=
  ⟨some a, fun b : Bool => cond b r l⟩

/-! ## Inductive families -/

/-- **Definition (Inductive family).** A declaration `inductive T (p⃗ : P⃗) : (ı⃗ : I⃗) → Sort u`
whose constructors return `T p⃗ e⃗` for index terms `e⃗` that may differ from constructor to
constructor; the parameters are the same everywhere, and `T` does not occur in the indices.

In Lean: inductive families are Lean's own `inductive` with indices. This is the example of
vectors, with the parameter `α` and the index `n`. -/
@[book "def:indt-family"]
inductive VecIndt (α : Type u) : ℕ → Type u
  | nil : VecIndt α 0
  | cons {n : ℕ} : α → VecIndt α n → VecIndt α (n + 1)

/-- **Definition (Inductive family), a family of propositions.** The even numbers, with the
index `n` in `ℕ`.

In Lean: a second example of a family, in `Prop`, with no parameter. -/
@[book "def:indt-family"]
inductive EvenIndt : ℕ → Prop
  | zero : EvenIndt 0
  | add_two {n : ℕ} : EvenIndt n → EvenIndt (n + 2)

/-- The head of a vector of length `n + 1`; the index rules out the case `nil`. -/
def VecIndt.headIndt {α : Type u} {n : ℕ} : VecIndt α (n + 1) → α
  | .cons a _ => a

/-! ## Projections -/

/-- A type with one constructor `mk : (a : A) → B a → PairIndt A B`. -/
inductive PairIndt (A : Type u) (B : A → Type v) : Type (max u v)
  | mk (a : A) (b : B a) : PairIndt A B

/-- The first projection `proj₁ = λs. S.rec (λa b. a) s`. -/
noncomputable def PairIndt.proj1Indt {A : Type u} {B : A → Type v} (s : PairIndt A B) : A :=
  PairIndt.rec (motive := fun _ => A) (fun a _ => a) s

/-- The second projection `proj₂ = λs. S.rec (λa b. b) s : (s : S) → B (proj₁ s)`. -/
noncomputable def PairIndt.proj2Indt {A : Type u} {B : A → Type v} (s : PairIndt A B) :
    B s.proj1Indt :=
  PairIndt.rec (motive := fun s => B s.proj1Indt) (fun _ b => b) s

/-- **Proposition (Projections).** Let `S` have one constructor
`mk : (a₁ : A₁) → ⋯ → (aₘ : Aₘ) → S` with no recursive argument, and
`proj_j = λs. S.rec (λa₁ ⋯ aₘ. a_j) s`. Then the definition has a type,
`proj_j (mk a⃗) →ι a_j`, and `mk (proj₁ s) ⋯ (proj_m s) = s` for every `s : S`.

In Lean: the case `m = 2`, with `A₂ = B a₁`. That the projections have a type is that their
definitions typecheck; the ι-steps are proofs by `rfl`.

Partial: The projections for a general number `m` of components are left out. -/
theorem projectionIndt {A : Type u} {B : A → Type v} :
    (∀ (a : A) (b : B a), (PairIndt.mk a b).proj1Indt = a) ∧
    (∀ (a : A) (b : B a), (PairIndt.mk a b).proj2Indt = b) ∧
    ∀ s : PairIndt A B, PairIndt.mk s.proj1Indt s.proj2Indt = s := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun s => ?_⟩
  cases s
  rfl

/-! ## Structural recursion -/

/-- The function `go l = ⟨F l (go t), go t⟩` by `List.rec`. -/
noncomputable def goIndt {α : Type u} {motive : List α → Sort v}
    (F : (l : List α) → List.below (motive := motive) l → motive l) (l : List α) :
    motive l ×' List.below (motive := motive) l :=
  List.rec (motive := fun l => motive l ×' List.below (motive := motive) l)
    ⟨F [] PUnit.unit, PUnit.unit⟩ (fun x t ih => ⟨F (x :: t) ih, ih⟩) l

/-- The function `g l`, the first entry of `go l`. -/
noncomputable def gIndt {α : Type u} {motive : List α → Sort v}
    (F : (l : List α) → List.below (motive := motive) l → motive l) (l : List α) : motive l :=
  (goIndt F l).1

/-- The table `b_l` of the values of `g` on the tails of `l`. -/
noncomputable def bIndt {α : Type u} {motive : List α → Sort v}
    (F : (l : List α) → List.below (motive := motive) l → motive l) (l : List α) :
    List.below (motive := motive) l :=
  List.rec (motive := fun l => List.below (motive := motive) l) PUnit.unit
    (fun _ t ih => ⟨gIndt F t, ih⟩) l

/-- **Proposition (Structural recursion by the recursor).** For
`F : (l : List α) → List.below l → motive l`, let `go [] = ⟨F [] (), ()⟩`,
`go (x :: t) = ⟨F (x :: t) (go t), go t⟩` by `List.rec`, `g l` the first entry of `go l`,
`b_[] = ()` and `b_{x :: t} = ⟨g t, b_t⟩`. Then `go l` reduces to `⟨g l, b_l⟩` for each list
`l` given by constructors, and `g l ≡ F l b_l`.

In Lean: the pairs are `PProd`, and both equations are stated for every list `l`, as
propositional equalities; for a list given by constructors they hold by `rfl`. -/
@[book "prop:indt-compile"]
theorem compileIndt {α : Type u} {motive : List α → Sort v}
    (F : (l : List α) → List.below (motive := motive) l → motive l) :
    (∀ l, goIndt F l = ⟨gIndt F l, bIndt F l⟩) ∧ ∀ l, gIndt F l = F l (bIndt F l) := by
  have h₁ : ∀ l, goIndt F l = ⟨gIndt F l, bIndt F l⟩ := by
    intro l
    induction l with
    | nil => rfl
    | cons x t ih => exact congrArg (PProd.mk (F (x :: t) (goIndt F t))) ih
  refine ⟨h₁, fun l => ?_⟩
  cases l with
  | nil => rfl
  | cons x t => exact congrArg (F (x :: t)) (h₁ t)

/-! ## Accessibility -/

/-- The function `fix`, by `Acc.rec` with the case `λx h ih. F x ih`, applied to `wf x`. -/
noncomputable def fixIndt {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (wf : WellFounded r) (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) : C x :=
  Acc.rec (motive := fun x _ => C x) (fun x _ ih => F x ih) (wf.apply x)

/-- **Proposition (Recursion on accessibility).** Let `r : α → α → Prop` and `C : α → Sort v`.
1. If `Acc r x`, there is no sequence `x = x₀, x₁, x₂, …` with `r x_{i+1} x_i` for every `i`.
2. For `wf : WellFounded r` and `F : (x : α) → ((y : α) → r y x → C y) → C x`, the function
   `fix` given by `Acc.rec` with the case `λx h ih. F x ih`, applied to `wf x`, satisfies
   `fix x = F x (λy _. fix y)` for every `x`, as a propositional equality.

In Lean: the proof `wf x` is `wf.apply x`. -/
@[book "prop:indt-acc"]
theorem accIndt {α : Sort u} (r : α → α → Prop) (C : α → Sort v) :
    (∀ x, Acc r x → ¬ ∃ f : ℕ → α, f 0 = x ∧ ∀ i, r (f (i + 1)) (f i)) ∧
    ∀ (wf : WellFounded r) (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α),
      fixIndt wf F x = F x fun y _ => fixIndt wf F y := by
  refine ⟨fun x hx => ?_, fun wf F x => ?_⟩
  · induction hx with
    | intro x _ ih =>
      rintro ⟨f, h0, hf⟩
      subst h0
      exact ih (f 1) (hf 0) ⟨fun i => f (i + 1), rfl, fun i => hf (i + 1)⟩
  · unfold fixIndt
    generalize wf.apply x = hx
    cases hx
    rfl

end Math3.F7
