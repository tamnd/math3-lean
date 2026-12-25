/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.SetTheory.ZFC.Class
import Mathlib.SetTheory.ZFC.Ordinal
import Math3.Core

/-!
# F3 Chapter 1: paradoxes and axioms

This module states and proves the results of Chapter 1 of the volume F3.

* The formulas of set theory and classes.
* The axioms of ZFC, each one stated for a class `M` of sets, with the quantifiers bounded by `M`.
  The axiom itself is the case where `M` holds of all sets. The case `M = HF` is the statement
  that the axiom holds in the hereditarily finite sets.
* The empty set, intersections, and the paradox of Russell.
* Separation and pairing from replacement.
* Foundation: no set is a member of itself.
* The stages `H n`, the hereditarily finite sets, and the model `HF` of all axioms but infinity.

The sets are the type `ZFSet` of Mathlib, a model of ZFC in Lean. Each declaration that carries a
statement of the book quotes it in its docstring and has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Math3.F3

universe u

open ZFSet

/-! ### Formulas and classes -/

/-- **Definition (Formula of set theory).** The formulas of set theory are built by these rules.
For variables `x` and `y`, the strings `x ∈ y` and `x = y` are formulas, the atomic formulas. If
`φ` and `ψ` are formulas, then so are `¬ φ`, `(φ ∧ ψ)`, `(φ ∨ ψ)`, `(φ → ψ)` and `(φ ↔ ψ)`. If `φ`
is a formula and `x` is a variable, then `∀ x φ` and `∃ x φ` are formulas.

In Lean: the variables are the natural numbers. -/
@[book "def:zfc-formula"]
inductive Formula where
  /-- The atomic formula `x ∈ y`. -/
  | mem (x y : ℕ)
  /-- The atomic formula `x = y`. -/
  | eq (x y : ℕ)
  /-- The negation `¬ φ`. -/
  | neg (φ : Formula)
  /-- The conjunction `(φ ∧ ψ)`. -/
  | and (φ ψ : Formula)
  /-- The disjunction `(φ ∨ ψ)`. -/
  | or (φ ψ : Formula)
  /-- The implication `(φ → ψ)`. -/
  | imp (φ ψ : Formula)
  /-- The biconditional `(φ ↔ ψ)`. -/
  | iff (φ ψ : Formula)
  /-- The universal formula `∀ x φ`. -/
  | all (x : ℕ) (φ : Formula)
  /-- The existential formula `∃ x φ`. -/
  | ex (x : ℕ) (φ : Formula)

/-- **Definition (Class).** A class is a collection `{x : φ(x)}`. A class `C` is a set when there is
a set `c` with `∀ x (x ∈ c ↔ x ∈ C)`.

In Lean: a class is a predicate on sets. The parameters of the formula are free in the predicate. -/
@[book "def:zfc-class"]
def IsSetClass (C : ZFSet.{u} → Prop) : Prop :=
  ∃ c : ZFSet.{u}, ∀ x, x ∈ c ↔ C x

/-- **Definition (Class).** A class that is not a set is a proper class. -/
@[book "def:zfc-class"]
def IsProperClass (C : ZFSet.{u} → Prop) : Prop :=
  ¬IsSetClass C

/-- A class `M` is transitive when each element of a set of `M` is in `M`. -/
def IsTransClass (M : ZFSet.{u} → Prop) : Prop :=
  ∀ x, M x → ∀ y ∈ x, M y

/-! ### The axioms, relativized to a class -/

/-- **Definition (Axiom of extensionality).** Two sets with the same elements are equal:
`∀ a ∀ b (∀ x (x ∈ a ↔ x ∈ b) → a = b)`.

In Lean: the axiom with each quantifier bounded by the class `M`. -/
@[book "def:zfc-extensionality"]
def AxExtensionality (M : ZFSet.{u} → Prop) : Prop :=
  ∀ a, M a → ∀ b, M b → (∀ x, M x → (x ∈ a ↔ x ∈ b)) → a = b

/-- **Definition (Axiom schema of separation).** For each formula `φ(x, p₁, …, pₖ)` in which `b` is
not free: `∀ p₁ … ∀ pₖ ∀ A ∃ b ∀ x (x ∈ b ↔ (x ∈ A ∧ φ(x, p₁, …, pₖ)))`.

In Lean: the schema is one statement over all predicates `φ`, which hold the parameters, with each
quantifier bounded by `M`. -/
@[book "def:zfc-separation"]
def AxSeparation (M : ZFSet.{u} → Prop) : Prop :=
  ∀ φ : ZFSet.{u} → Prop, ∀ A, M A → ∃ b, M b ∧ ∀ x, M x → (x ∈ b ↔ x ∈ A ∧ φ x)

/-- **Definition (Axiom of pairing).** For any sets `a` and `b` there is a set that contains both:
`∀ a ∀ b ∃ c (a ∈ c ∧ b ∈ c)`. -/
@[book "def:zfc-pairing"]
def AxPairing (M : ZFSet.{u} → Prop) : Prop :=
  ∀ a, M a → ∀ b, M b → ∃ c, M c ∧ a ∈ c ∧ b ∈ c

/-- **Definition (Axiom of union).** For each set `A` there is a set that contains each element of
each element of `A`: `∀ A ∃ U ∀ Y ∀ x ((x ∈ Y ∧ Y ∈ A) → x ∈ U)`. -/
@[book "def:zfc-union"]
def AxUnion (M : ZFSet.{u} → Prop) : Prop :=
  ∀ A, M A → ∃ U, M U ∧ ∀ Y, M Y → ∀ x, M x → x ∈ Y → Y ∈ A → x ∈ U

/-- **Definition (Axiom of power set).** For each set `A` there is a set that contains each subset
of `A`: `∀ A ∃ P ∀ x (x ⊆ A → x ∈ P)`. -/
@[book "def:zfc-power-set"]
def AxPowerSet (M : ZFSet.{u} → Prop) : Prop :=
  ∀ A, M A → ∃ P, M P ∧ ∀ x, M x → (∀ z, M z → z ∈ x → z ∈ A) → x ∈ P

/-- **Definition (Inductive set).** A set `I` is inductive if `∅ ∈ I` and `S(x) ∈ I` for each
`x ∈ I`, where `S(x) = x ∪ {x}`.

In Lean: `S(x)` is `insert x x`, the set `{x} ∪ x`. -/
@[book "def:zfc-inductive"]
def IsInductive (I : ZFSet.{u}) : Prop :=
  ∅ ∈ I ∧ ∀ x ∈ I, insert x x ∈ I

/-- The set `e` has no element in the class `M`. -/
def IsEmptyIn (M : ZFSet.{u} → Prop) (e : ZFSet.{u}) : Prop :=
  ∀ z, M z → z ∉ e

/-- The set `s` is `x ∪ {x}` for the elements in the class `M`. -/
def IsSuccIn (M : ZFSet.{u} → Prop) (x s : ZFSet.{u}) : Prop :=
  ∀ z, M z → (z ∈ s ↔ z ∈ x ∨ z = x)

/-- **Definition (Axiom of infinity).** There is an inductive set:
`∃ I (∅ ∈ I ∧ ∀ x (x ∈ I → S(x) ∈ I))`.

In Lean: `∅` and `S(x)` are written out with the quantifiers bounded by `M`. -/
@[book "def:zfc-infinity"]
def AxInfinity (M : ZFSet.{u} → Prop) : Prop :=
  ∃ I, M I ∧ (∃ e, M e ∧ IsEmptyIn M e ∧ e ∈ I) ∧
    ∀ x, M x → x ∈ I → ∃ s, M s ∧ IsSuccIn M x s ∧ s ∈ I

/-- **Definition (Axiom schema of replacement).** For each formula `ψ(x, y, p₁, …, pₖ)`: if each
`x ∈ A` has exactly one `y` with `ψ(x, y, p₁, …, pₖ)`, then some set `B` contains this `y` for each
`x ∈ A`.

In Lean: one statement over all relations `ψ`, with each quantifier bounded by `M`. -/
@[book "def:zfc-replacement"]
def AxReplacement (M : ZFSet.{u} → Prop) : Prop :=
  ∀ ψ : ZFSet.{u} → ZFSet.{u} → Prop, ∀ A, M A → (∀ x, M x → x ∈ A → ∃! y, M y ∧ ψ x y) →
    ∃ B, M B ∧ ∀ x, M x → x ∈ A → ∃ y, M y ∧ y ∈ B ∧ ψ x y

/-- **Definition (Axiom of foundation).** Each nonempty set has an `∈`-minimal element:
`∀ x (x ≠ ∅ → ∃ y (y ∈ x ∧ y ∩ x = ∅))`. -/
@[book "def:zfc-foundation"]
def AxFoundation (M : ZFSet.{u} → Prop) : Prop :=
  ∀ x, M x → (∃ y, M y ∧ y ∈ x) → ∃ y, M y ∧ y ∈ x ∧ ∀ z, M z → ¬(z ∈ y ∧ z ∈ x)

/-- The set `p` is the pair `{{a}, {a, b}}`, written with the elements in the class `M`. -/
def IsPairIn (M : ZFSet.{u} → Prop) (p a b : ZFSet.{u}) : Prop :=
  ∀ z, M z → (z ∈ p ↔ (∀ w, M w → (w ∈ z ↔ w = a)) ∨ (∀ w, M w → (w ∈ z ↔ w = a ∨ w = b)))

/-- **Definition (Axiom of choice).** For each set `F` of nonempty sets there is a function `f`
with domain `F` such that `f(X) ∈ X` for each `X ∈ F`.

In Lean: a function is a set of pairs `(X, y)`, written out in the language of `∈`. The three
conditions say that each pair has `X ∈ F` and `y ∈ X`, that each `X ∈ F` has a pair, and that the
value is unique. -/
@[book "def:zfc-choice"]
def AxChoice (M : ZFSet.{u} → Prop) : Prop :=
  ∀ F, M F → (∀ X, M X → X ∈ F → ∃ y, M y ∧ y ∈ X) →
    ∃ f, M f ∧
      (∀ p, M p → p ∈ f → ∃ X, M X ∧ X ∈ F ∧ ∃ y, M y ∧ y ∈ X ∧ IsPairIn M p X y) ∧
      (∀ X, M X → X ∈ F → ∃ p, M p ∧ p ∈ f ∧ ∃ y, M y ∧ IsPairIn M p X y) ∧
      ∀ p p' X y y', M p → M p' → M X → M y → M y' → p ∈ f → p' ∈ f →
        IsPairIn M p X y → IsPairIn M p' X y' → y = y'

/-- **Definition (ZFC).** ZF is ZFC without choice: extensionality, separation, pairing, union,
power set, infinity, replacement and foundation. -/
@[book "def:zfc-zfc"]
def ZF (M : ZFSet.{u} → Prop) : Prop :=
  AxExtensionality M ∧ AxSeparation M ∧ AxPairing M ∧ AxUnion M ∧ AxPowerSet M ∧
    AxInfinity M ∧ AxReplacement M ∧ AxFoundation M

/-- **Definition (ZFC).** ZFC is the theory in the language `{∈}` with the axioms extensionality,
separation, pairing, union, power set, infinity, replacement, foundation and choice.

In Lean: the statement that all the axioms hold in the class `M`. -/
@[book "def:zfc-zfc"]
def ZFC (M : ZFSet.{u} → Prop) : Prop :=
  ZF M ∧ AxChoice M

/-! ### The axioms in a transitive class -/

section Relativize

variable {M : ZFSet.{u} → Prop}

theorem axExtensionality_of (hM : IsTransClass M) : AxExtensionality M := by
  intro a ha b hb h
  exact ZFSet.ext fun x =>
    ⟨fun hx => (h x (hM a ha x hx)).1 hx, fun hx => (h x (hM b hb x hx)).2 hx⟩

theorem axSeparation_of (hSub : ∀ A, M A → ∀ b, b ⊆ A → M b) : AxSeparation M := by
  intro φ A hA
  exact ⟨ZFSet.sep φ A, hSub A hA _ sep_subset, fun x _ => mem_sep⟩

theorem axPairing_of (hPair : ∀ a b, M a → M b → M {a, b}) : AxPairing M := by
  intro a ha b hb
  exact ⟨{a, b}, hPair a b ha hb, mem_pair.2 (Or.inl rfl), mem_pair.2 (Or.inr rfl)⟩

theorem axUnion_of (hUnion : ∀ A, M A → M (ZFSet.sUnion A)) : AxUnion M := by
  intro A hA
  exact ⟨ZFSet.sUnion A, hUnion A hA, fun Y _ x _ hx hY => mem_sUnion.2 ⟨Y, hY, hx⟩⟩

theorem axPowerSet_of (hM : IsTransClass M) (hPow : ∀ A, M A → M (powerset A)) :
    AxPowerSet M := by
  intro A hA
  refine ⟨powerset A, hPow A hA, fun x hx h => mem_powerset.2 fun z hz => ?_⟩
  exact h z (hM x hx z hz) hz

theorem axReplacement_of (hM : IsTransClass M)
    (hImg : ∀ A, M A → ∀ g : ZFSet.{u} → ZFSet.{u}, (∀ x ∈ A, M (g x)) →
      M (ZFSet.range fun x : A => g x)) : AxReplacement M := by
  intro ψ A hA h
  let g : ZFSet.{u} → ZFSet.{u} := fun x => Classical.epsilon fun y => M y ∧ ψ x y
  have hg : ∀ x ∈ A, M (g x) ∧ ψ x (g x) := fun x hx =>
    Classical.epsilon_spec (h x (hM A hA x hx) hx).exists
  refine ⟨ZFSet.range fun x : A => g x, hImg A hA g fun x hx => (hg x hx).1, ?_⟩
  intro x _ hx
  exact ⟨g x, (hg x hx).1, mem_range.2 ⟨⟨x, hx⟩, rfl⟩, (hg x hx).2⟩

theorem axFoundation_of (hM : IsTransClass M) : AxFoundation M := by
  rintro x hx ⟨y, -, hyx⟩
  have hne : x ≠ ∅ := by
    rintro rfl
    exact notMem_empty y hyx
  obtain ⟨z, hz, hzx⟩ := regularity x hne
  refine ⟨z, hM x hx z hz, hz, fun w _ hw => ?_⟩
  have : w ∈ x ∩ z := mem_inter.2 ⟨hw.2, hw.1⟩
  rw [hzx] at this
  exact notMem_empty w this

theorem singleton_eq_iff (hM : IsTransClass M) {z a : ZFSet.{u}} (hz : M z) (ha : M a) :
    (∀ w, M w → (w ∈ z ↔ w = a)) ↔ z = {a} := by
  constructor
  · intro h
    exact ZFSet.ext fun w => by
      rw [mem_singleton]
      exact ⟨fun hw => (h w (hM z hz w hw)).1 hw, fun hw => (h w (hw ▸ ha)).2 hw⟩
  · rintro rfl w _
    exact mem_singleton

theorem pair_eq_iff (hM : IsTransClass M) {z a b : ZFSet.{u}} (hz : M z) (ha : M a)
    (hb : M b) : (∀ w, M w → (w ∈ z ↔ w = a ∨ w = b)) ↔ z = {a, b} := by
  constructor
  · intro h
    refine ZFSet.ext fun w => ?_
    rw [mem_pair]
    refine ⟨fun hw => (h w (hM z hz w hw)).1 hw, fun hw => (h w ?_).2 hw⟩
    rcases hw with rfl | rfl
    exacts [ha, hb]
  · rintro rfl w _
    exact mem_pair

theorem isPairIn_iff (hM : IsTransClass M) (hPair : ∀ a b, M a → M b → M {a, b})
    {p a b : ZFSet.{u}} (hp : M p) (ha : M a) (hb : M b) :
    IsPairIn M p a b ↔ p = ZFSet.pair a b := by
  have hs : M {a} := by simpa using hPair a a ha ha
  have hab : M {a, b} := hPair a b ha hb
  constructor
  · intro h
    refine ZFSet.ext fun z => ?_
    rw [ZFSet.pair, mem_pair]
    constructor
    · intro hz
      have hMz := hM p hp z hz
      rcases (h z hMz).1 hz with h1 | h1
      · exact Or.inl ((singleton_eq_iff hM hMz ha).1 h1)
      · exact Or.inr ((pair_eq_iff hM hMz ha hb).1 h1)
    · rintro (rfl | rfl)
      · exact (h _ hs).2 (Or.inl ((singleton_eq_iff hM hs ha).2 rfl))
      · exact (h _ hab).2 (Or.inr ((pair_eq_iff hM hab ha hb).2 rfl))
  · rintro rfl z hz
    rw [ZFSet.pair, mem_pair, singleton_eq_iff hM hz ha, pair_eq_iff hM hz ha hb]

theorem axChoice_of (hM : IsTransClass M) (hPair : ∀ a b, M a → M b → M {a, b})
    (hImg : ∀ A, M A → ∀ g : ZFSet.{u} → ZFSet.{u}, (∀ x ∈ A, M (g x)) →
      M (ZFSet.range fun x : A => g x)) : AxChoice M := by
  intro F hF hne
  let c : ZFSet.{u} → ZFSet.{u} := fun X => Classical.epsilon fun y => M y ∧ y ∈ X
  have hc : ∀ X ∈ F, M (c X) ∧ c X ∈ X := fun X hX =>
    Classical.epsilon_spec (hne X (hM F hF X hX) hX)
  have hMpair : ∀ a b, M a → M b → M (ZFSet.pair a b) := fun a b ha hb => by
    have hs : M {a} := by simpa using hPair a a ha ha
    exact hPair _ _ hs (hPair a b ha hb)
  let g : ZFSet.{u} → ZFSet.{u} := fun X => ZFSet.pair X (c X)
  have hgM : ∀ X ∈ F, M (g X) := fun X hX => hMpair _ _ (hM F hF X hX) (hc X hX).1
  refine ⟨ZFSet.range fun X : F => g X, hImg F hF g hgM, ?_, ?_, ?_⟩
  · intro p hp hpf
    obtain ⟨⟨X, hX⟩, rfl⟩ := mem_range.1 hpf
    have hMX := hM F hF X hX
    exact ⟨X, hMX, hX, c X, (hc X hX).1, (hc X hX).2,
      (isPairIn_iff hM hPair hp hMX (hc X hX).1).2 rfl⟩
  · intro X hMX hX
    exact ⟨g X, hgM X hX, mem_range.2 ⟨⟨X, hX⟩, rfl⟩, c X, (hc X hX).1,
      (isPairIn_iff hM hPair (hgM X hX) hMX (hc X hX).1).2 rfl⟩
  · intro p p' X y y' hp hp' hX hy hy' hpf hpf' h h'
    obtain ⟨⟨X₁, hX₁⟩, rfl⟩ := mem_range.1 hpf
    obtain ⟨⟨X₂, hX₂⟩, rfl⟩ := mem_range.1 hpf'
    have e₁ := (pair_inj.1 ((isPairIn_iff hM hPair hp hX hy).1 h))
    have e₂ := (pair_inj.1 ((isPairIn_iff hM hPair hp' hX hy').1 h'))
    rw [← e₁.2, ← e₂.2, e₁.1, e₂.1]

end Relativize

/-! ### The axioms hold in all sets -/

/-- The set `ω` of Mathlib is inductive. -/
theorem isInductive_omega : IsInductive ZFSet.omega.{u} :=
  ⟨omega_zero, fun _ hx => omega_succ hx⟩

/-- All the axioms of ZFC hold in the class of all sets, that is, in `ZFSet`. -/
theorem zfc_univ : ZFC fun _ : ZFSet.{u} => True := by
  have hM : IsTransClass fun _ : ZFSet.{u} => True := fun _ _ _ _ => trivial
  refine ⟨⟨axExtensionality_of hM, axSeparation_of fun _ _ _ _ => trivial,
    axPairing_of fun _ _ _ _ => trivial, axUnion_of fun _ _ => trivial,
    axPowerSet_of hM fun _ _ => trivial, ?_, axReplacement_of hM fun _ _ _ _ => trivial,
    axFoundation_of hM⟩, axChoice_of hM (fun _ _ _ _ => trivial) fun _ _ _ _ => trivial⟩
  refine ⟨ZFSet.omega, trivial, ⟨∅, trivial, fun z _ => notMem_empty z, omega_zero⟩, ?_⟩
  intro x _ hx
  refine ⟨insert x x, trivial, fun z _ => ?_, omega_succ hx⟩
  rw [mem_insert_iff, or_comm]

/-! ### The empty set, intersections and Russell's paradox -/

/-- **Proposition (The empty set).** There is exactly one set with no elements. -/
@[book "prop:zfc-empty-unique"]
theorem existsUnique_empty : ∃! e : ZFSet.{u}, ∀ x, x ∉ e :=
  ⟨∅, fun x => notMem_empty x, fun e he => (eq_empty e).2 he⟩

/-- **Proposition (The intersection of a set of sets).** Let `F` be a nonempty set. Then the class
`⋂ F = {x : ∀ G ∈ F, x ∈ G}` is a set. -/
@[book "prop:zfc-intersection-set"]
theorem isSetClass_sInter (F : ZFSet.{u}) (hF : F.Nonempty) :
    IsSetClass fun x => ∀ G ∈ F, x ∈ G :=
  ⟨ZFSet.sInter F, fun _ => mem_sInter hF⟩

/-- **Theorem (No set of all sets).** For each set `A`, the set `{x ∈ A : x ∉ x}` is not an element
of `A`. So no set contains every set, and the class `V` of all sets is a proper class. -/
@[book "thm:zfc-no-universal-set"]
theorem no_universal_set :
    (∀ A : ZFSet.{u}, ZFSet.sep (fun x => x ∉ x) A ∉ A) ∧ (¬∃ V : ZFSet.{u}, ∀ x, x ∈ V) ∧
      IsProperClass fun _ : ZFSet.{u} => True := by
  have h1 : ∀ A : ZFSet.{u}, ZFSet.sep (fun x => x ∉ x) A ∉ A := by
    intro A hA
    set r := ZFSet.sep (fun x => x ∉ x) A
    have key : r ∈ r ↔ r ∉ r := ⟨fun h => (mem_sep.1 h).2, fun h => mem_sep.2 ⟨hA, h⟩⟩
    exact iff_not_self key
  have h2 : ¬∃ V : ZFSet.{u}, ∀ x, x ∈ V := fun ⟨V, hV⟩ => h1 V (hV _)
  exact ⟨h1, h2, fun ⟨c, hc⟩ => h2 ⟨c, fun x => (hc x).2 trivial⟩⟩

/-! ### Separation and pairing from replacement -/

open Classical in
/-- **Proposition (Separation from replacement).** Each axiom of separation follows from the
axioms of replacement and the existence of `∅`.

In Lean: the two cases of the proof. If no `x ∈ A` satisfies `φ`, then `{x ∈ A : φ(x)}` is `∅`.
Otherwise, for `a ∈ A` with `φ(a)`, it is the image of `A` under the function that maps `x` to `x`
if `φ(x)` and to `a` otherwise.

Partial: The derivation of the axioms of separation from the other axioms is left out: `ZFSet`
has separation already, and the theorem shows only that the set built in the proof is
`{x ∈ A : φ(x)}`. -/
@[book "prop:zfc-replacement-separation"]
theorem sep_eq_empty_or_range (φ : ZFSet.{u} → Prop) (A : ZFSet.{u}) :
    ((∀ x ∈ A, ¬φ x) → ZFSet.sep φ A = ∅) ∧
      ∀ a ∈ A, φ a → ZFSet.sep φ A = ZFSet.range fun x : A => if φ x.1 then x.1 else a := by
  refine ⟨fun h => (eq_empty _).2 fun x hx => ?_, fun a ha hφa => ZFSet.ext fun z => ?_⟩
  · rw [mem_sep] at hx
    exact h x hx.1 hx.2
  · rw [mem_sep, mem_range]
    constructor
    · rintro ⟨hz, hφz⟩
      exact ⟨⟨z, hz⟩, by simp [hφz]⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      by_cases h : φ x
      · simpa [h] using hx
      · simpa [h] using ⟨ha, hφa⟩

open Classical in
/-- **Proposition (Pairing from replacement).** The axiom of pairing follows from the axioms of
replacement, power set and the existence of `∅`.

In Lean: the pair `{a, b}` is the image of the set `𝒫(𝒫(∅)) = {∅, {∅}}` under the function that maps
`∅` to `a` and the other element to `b`.

Partial: The derivation of the axiom of pairing from the other axioms is left out: `ZFSet` has
pairing already, and the theorem shows only that the set built in the proof is `{a, b}`. -/
@[book "prop:zfc-pairing-from-replacement"]
theorem pair_eq_range (a b : ZFSet.{u}) :
    (ZFSet.range fun x : powerset (powerset (∅ : ZFSet.{u})) => if x.1 = ∅ then a else b) =
      {a, b} := by
  have h0 : (∅ : ZFSet.{u}) ∈ powerset (powerset ∅) := mem_powerset.2 (empty_subset _)
  have h1 : ({∅} : ZFSet.{u}) ∈ powerset (powerset ∅) := by
    refine mem_powerset.2 fun z hz => ?_
    rw [mem_singleton.1 hz]
    exact mem_powerset.2 (empty_subset _)
  have hne : ({∅} : ZFSet.{u}) ≠ ∅ := by
    intro h
    have h' : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.2 rfl
    rw [h] at h'
    exact notMem_empty _ h'
  refine ZFSet.ext fun z => ?_
  rw [mem_range, mem_pair]
  constructor
  · rintro ⟨⟨x, _⟩, rfl⟩
    by_cases h : x = ∅
    · simp [h]
    · simp [h]
  · rintro (rfl | rfl)
    · exact ⟨⟨∅, h0⟩, by simp⟩
    · exact ⟨⟨{∅}, h1⟩, by simp [hne]⟩

/-! ### Foundation -/

/-- **Theorem (No set is a member of itself).** Assume foundation. Then no set `a` satisfies
`a ∈ a`, and no sets `a, b` satisfy `a ∈ b` and `b ∈ a`.

In Lean: for a class `M` that is closed under pairs and satisfies foundation. In `ZFSet` these are
`ZFSet.mem_irrefl` and `ZFSet.mem_asymm`. -/
@[book "thm:zfc-no-self-member"]
theorem no_self_member {M : ZFSet.{u} → Prop} (hPair : ∀ a b, M a → M b → M {a, b})
    (hF : AxFoundation M) :
    (∀ a, M a → a ∉ a) ∧ ∀ a b, M a → M b → ¬(a ∈ b ∧ b ∈ a) := by
  have h2 : ∀ a b, M a → M b → ¬(a ∈ b ∧ b ∈ a) := by
    rintro a b ha hb ⟨hab, hba⟩
    obtain ⟨y, _, hy, hmin⟩ := hF {a, b} (hPair a b ha hb) ⟨a, ha, mem_pair.2 (Or.inl rfl)⟩
    rcases mem_pair.1 hy with h | h
    · rw [h] at hmin
      exact hmin b hb ⟨hba, mem_pair.2 (Or.inr rfl)⟩
    · rw [h] at hmin
      exact hmin a ha ⟨hab, mem_pair.2 (Or.inl rfl)⟩
  exact ⟨fun a ha haa => h2 a a ha ha ⟨haa, haa⟩, h2⟩

/-! ### Hereditarily finite sets -/

/-- The stages `H₀ = ∅` and `Hₙ₊₁ = 𝒫(Hₙ)`. -/
noncomputable def stage : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => powerset (stage n)

theorem mem_stage_succ {n : ℕ} {x : ZFSet.{u}} : x ∈ stage (n + 1) ↔ x ⊆ stage n :=
  mem_powerset

/-- **Lemma (The stages grow).** For each `n`: `Hₙ ⊆ Hₙ₊₁`; if `x ∈ Hₙ` and `y ∈ x`, then `y ∈ Hₙ`;
and if `x ⊆ Hₙ`, then `x ∈ Hₙ₊₁`. -/
@[book "lem:zfc-stages"]
theorem stages (n : ℕ) :
    stage.{u} n ⊆ stage (n + 1) ∧ (∀ x y : ZFSet.{u}, x ∈ stage n → y ∈ x → y ∈ stage n) ∧
      ∀ x : ZFSet.{u}, x ⊆ stage n → x ∈ stage (n + 1) := by
  refine ⟨?_, ?_, fun x hx => mem_stage_succ.2 hx⟩
  · induction n with
    | zero => exact fun x hx => absurd hx (notMem_empty x)
    | succ n ih => exact fun x hx => mem_stage_succ.2 ((mem_stage_succ.1 hx).trans ih)
  · induction n with
    | zero => exact fun x _ hx => absurd hx (notMem_empty x)
    | succ n ih =>
      intro x y hx hy
      have hsub : stage.{u} n ⊆ stage (n + 1) := by
        clear ih hx hy x y
        induction n with
        | zero => exact fun x hx => absurd hx (notMem_empty x)
        | succ n ih => exact fun x hx => mem_stage_succ.2 ((mem_stage_succ.1 hx).trans ih)
      exact hsub (mem_stage_succ.1 hx hy)

theorem stage_mono {m n : ℕ} (h : m ≤ n) : stage.{u} m ⊆ stage n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (stages n).1

/-- **Definition (Hereditarily finite set).** A set `x` is hereditarily finite if `x ∈ Hₙ` for some
natural number `n`. The class of these sets is `HF`. -/
@[book "def:zfc-hereditarily-finite"]
def IsHF (x : ZFSet.{u}) : Prop :=
  ∃ n, x ∈ stage n

theorem isHF_iff {x : ZFSet.{u}} : IsHF x ↔ ∃ n, x ⊆ stage n := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact absurd hn (notMem_empty x)
    | succ n => exact ⟨n, mem_stage_succ.1 hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, mem_stage_succ.2 hn⟩

theorem finite_stage (n : ℕ) : Finite (stage.{u} n) := by
  induction n with
  | zero =>
    have : IsEmpty (stage.{u} 0) := ⟨fun x => notMem_empty x.1 x.2⟩
    infer_instance
  | succ n ih =>
    have : Finite (stage.{u} n : Set ZFSet.{u}) := ih
    have h1 : (𝒫 (stage.{u} n : Set ZFSet.{u})).Finite :=
      Set.Finite.powerset (Set.toFinite (stage.{u} n : Set ZFSet.{u}))
    have : Finite (𝒫 (stage.{u} n : Set ZFSet.{u})) := h1
    exact Finite.of_equiv _ (powersetEquiv (stage.{u} n)).symm

theorem finite_of_subset_stage {A : ZFSet.{u}} {n : ℕ} (h : A ⊆ stage n) : Finite A := by
  have : Finite (stage.{u} n : Set ZFSet.{u}) := finite_stage n
  exact Finite.Set.subset (stage.{u} n : Set ZFSet.{u}) (coe_subset_coe.2 h)

theorem isTransClass_isHF : IsTransClass IsHF.{u} :=
  fun _ ⟨n, hn⟩ y hy => ⟨n, (stages n).2.1 _ y hn hy⟩

theorem isHF_pair (a b : ZFSet.{u}) (ha : IsHF a) (hb : IsHF b) : IsHF {a, b} := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  refine isHF_iff.2 ⟨max m n, fun z hz => ?_⟩
  rcases mem_pair.1 hz with rfl | rfl
  · exact stage_mono (le_max_left m n) hm
  · exact stage_mono (le_max_right m n) hn

theorem isHF_range (A : ZFSet.{u}) (hA : IsHF A) (g : ZFSet.{u} → ZFSet.{u})
    (hg : ∀ x ∈ A, IsHF (g x)) : IsHF (ZFSet.range fun x : A => g x) := by
  obtain ⟨n, hn⟩ := isHF_iff.1 hA
  have : Finite A := finite_of_subset_stage hn
  have := Fintype.ofFinite A
  choose m hm using fun x : A => hg x.1 x.2
  refine isHF_iff.2 ⟨Finset.univ.sup m, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := mem_range.1 hy
  exact stage_mono (Finset.le_sup (Finset.mem_univ x)) (hm x)

/-- The von Neumann numeral `k`: `0 = ∅` and `k + 1 = k ∪ {k}`. -/
noncomputable def vN : ℕ → ZFSet.{u}
  | 0 => ∅
  | k + 1 => insert (vN k) (vN k)

theorem vN_eq_toZFSet (k : ℕ) : vN.{u} k = Ordinal.toZFSet (k : Ordinal.{u}) := by
  induction k with
  | zero => simp [vN, Ordinal.toZFSet_zero]
  | succ k ih => rw [vN, ih, Nat.cast_succ, Ordinal.toZFSet_add_one]

theorem vN_injective : Function.Injective vN.{u} := by
  intro a b h
  rw [vN_eq_toZFSet, vN_eq_toZFSet] at h
  exact_mod_cast Ordinal.toZFSet_injective h

theorem not_axInfinity_isHF : ¬AxInfinity IsHF.{u} := by
  rintro ⟨I, hI, ⟨e, he, heE, heI⟩, hS⟩
  have hT := isTransClass_isHF.{u}
  have he0 : e = ∅ := (eq_empty e).2 fun z hz => heE z (hT e he z hz) hz
  have key : ∀ k, vN k ∈ I := by
    intro k
    induction k with
    | zero => rw [vN, ← he0]; exact heI
    | succ k ih =>
      have hk : IsHF (vN.{u} k) := hT I hI _ ih
      obtain ⟨s, hs, hsS, hsI⟩ := hS (vN k) hk ih
      have : s = insert (vN k) (vN k) := by
        refine ZFSet.ext fun z => ?_
        rw [mem_insert_iff]
        constructor
        · intro hz
          exact ((hsS z (hT s hs z hz)).1 hz).symm
        · intro hz
          have hMz : IsHF z := by
            rcases hz with rfl | hz
            exacts [hk, hT _ hk z hz]
          exact (hsS z hMz).2 hz.symm
      rw [vN, ← this]
      exact hsI
  obtain ⟨n, hn⟩ := isHF_iff.1 hI
  have : Finite I := finite_of_subset_stage hn
  exact not_injective_infinite_finite (fun k => (⟨vN k, key k⟩ : I))
    fun a b h => vN_injective (congrArg Subtype.val h)

/-- **Theorem (The hereditarily finite sets as a model).** Each axiom of ZFC except infinity holds
in `HF`. The negation of the axiom of infinity holds in `HF`. -/
@[book "thm:zfc-hf-model"]
theorem hf_model :
    (AxExtensionality IsHF.{u} ∧ AxSeparation IsHF.{u} ∧ AxPairing IsHF.{u} ∧
      AxUnion IsHF.{u} ∧ AxPowerSet IsHF.{u} ∧ AxReplacement IsHF.{u} ∧
      AxFoundation IsHF.{u} ∧ AxChoice IsHF.{u}) ∧ ¬AxInfinity IsHF.{u} := by
  have hT := isTransClass_isHF.{u}
  have hSub : ∀ A, IsHF A → ∀ b, b ⊆ A → IsHF b := by
    intro A hA b hb
    obtain ⟨n, hn⟩ := isHF_iff.1 hA
    exact isHF_iff.2 ⟨n, hb.trans hn⟩
  have hUnion : ∀ A, IsHF A → IsHF (ZFSet.sUnion A) := by
    intro A hA
    obtain ⟨n, hn⟩ := isHF_iff.1 hA
    refine isHF_iff.2 ⟨n, fun y hy => ?_⟩
    obtain ⟨Y, hY, hyY⟩ := mem_sUnion.1 hy
    exact (stages n).2.1 Y y (hn hY) hyY
  have hPow : ∀ A, IsHF A → IsHF (powerset A) := by
    intro A hA
    obtain ⟨n, hn⟩ := isHF_iff.1 hA
    exact isHF_iff.2 ⟨n + 1, fun z hz => mem_stage_succ.2 ((mem_powerset.1 hz).trans hn)⟩
  have hImg : ∀ A, IsHF A → ∀ g : ZFSet.{u} → ZFSet.{u}, (∀ x ∈ A, IsHF (g x)) →
      IsHF (ZFSet.range fun x : A => g x) := fun A hA g hg => isHF_range A hA g hg
  exact ⟨⟨axExtensionality_of hT, axSeparation_of hSub, axPairing_of isHF_pair,
    axUnion_of hUnion, axPowerSet_of hT hPow, axReplacement_of hT hImg, axFoundation_of hT,
    axChoice_of hT isHF_pair hImg⟩, not_axInfinity_isHF⟩

end Math3.F3
