/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Function
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Interval.Set.Defs
import Math3.Core

/-!
# F4 Formal Mathematics, Chapter 8: exercises

The Lean form of the exercises of Chapter 8 of F4 Formal Mathematics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.F4.Ch08SetsFunctionsQuotients`.

The definitions of Section 8.6 come first: the setoid `modRel n` of the remainders modulo `n`, its
quotient `IntMod n` (the type `F4.Mod n` of the book), the pairs `Frac` with a nonzero second
entry, the setoid `fracRel` of the cross product, and its quotient `Q`.
-/

namespace Math3.Exercises.F4

/-- The relation "same remainder modulo `n`" on the integers, `F4.modRel` of Section 8.6. -/
def modRel (n : ℤ) : Setoid ℤ where
  r a b := a % n = b % n
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The integers modulo `n` as a quotient, `F4.Mod n` of Section 8.6. -/
def IntMod (n : ℤ) : Type := Quotient (modRel n)

/-- The class of `a` in `IntMod n`, `F4.Mod.mk` of Section 8.6. -/
def IntMod.mk (n : ℤ) (a : ℤ) : IntMod n := Quotient.mk (modRel n) a

/-- A pair of integers with a nonzero second entry, `F4.Frac` of Section 8.6. -/
structure Frac where
  /-- The numerator. -/
  num : ℤ
  /-- The denominator. -/
  den : ℤ
  /-- The denominator is not zero. -/
  den_ne : den ≠ 0

/-- The relation of the cross product on pairs, `F4.fracRel` of Section 8.6. -/
def fracRel : Setoid Frac where
  r p q := p.num * q.den = q.num * p.den
  iseqv := by
    refine ⟨fun _ => rfl, fun h => h.symm, ?_⟩
    intro p q r h1 h2
    have hq := q.den_ne
    have h3 : (p.num * r.den) * q.den = (r.num * p.den) * q.den := by
      calc (p.num * r.den) * q.den = (p.num * q.den) * r.den := by
            rw [mul_assoc, mul_comm r.den, ← mul_assoc]
        _ = (q.num * p.den) * r.den := by rw [h1]
        _ = (q.num * r.den) * p.den := by
            rw [mul_assoc, mul_comm p.den, ← mul_assoc]
        _ = (r.num * q.den) * p.den := by rw [h2]
        _ = (r.num * p.den) * q.den := by
            rw [mul_assoc, mul_comm q.den, ← mul_assoc]
    exact mul_right_cancel₀ hq h3

/-- The rationals as classes of pairs, `F4.Q` of Section 8.6. -/
def Q : Type := Quotient fracRel

/-- The rule `a / b + c / d = (a * d + c * b) / (b * d)` on pairs. -/
def Frac.add (p q : Frac) : Frac :=
  ⟨p.num * q.den + q.num * p.den, p.den * q.den, mul_ne_zero p.den_ne q.den_ne⟩

/-- **Exercise (membership).** Prove each statement twice: once with a term or `intro`, and once
with `decide` or `simp` where they work: `6 ∈ {x : ℕ | x % 3 = 0}`; `7 ∉ {x : ℕ | x % 2 = 0}`;
`{x : ℕ | x < 3} ⊆ {x : ℕ | x < 5}`.

In Lean: the statement holds the three facts. -/
@[book "exr:sfq-membership"]
def SfqMembership : Prop :=
  (6 : ℕ) ∈ {x : ℕ | x % 3 = 0} ∧ (7 : ℕ) ∉ {x : ℕ | x % 2 = 0} ∧
    {x : ℕ | x < 3} ⊆ {x : ℕ | x < 5}

/-- Replace `sorry` by your proof. -/
theorem sfqMembership : SfqMembership := by
  sorry

/-- **Exercise (identities of sets).** For sets `s t : Set α`, prove `s ∩ (s ∪ t) = s` with `ext`
and `rintro`, without `simp`. Then prove `(s ∩ t)ᶜ = sᶜ ∪ tᶜ` and `s \ t = s ∩ tᶜ` in any way.

In Lean: the statement holds the three identities. -/
@[book "exr:sfq-set-identities"]
def SfqSetIdentities : Prop :=
  ∀ (α : Type) (s t : Set α), s ∩ (s ∪ t) = s ∧ (s ∩ t)ᶜ = sᶜ ∪ tᶜ ∧ s \ t = s ∩ tᶜ

/-- Replace `sorry` by your proof. -/
theorem sfqSetIdentities : SfqSetIdentities := by
  sorry

/-- **Exercise (evaluate finsets).** Guess what each line prints. Then run it and compare:
`#eval ({5, 1, 5, 2} : Finset ℕ)`; `#eval ({5, 1, 5, 2} : Finset ℕ).card`;
`#eval (Finset.range 6).filter (fun n => n % 2 = 1)`; `#eval ∑ i ∈ Finset.range 4, i ^ 2`;
`#eval (Finset.univ : Finset (Fin 3))`.

In Lean: the statement holds the five values that the lines print. -/
@[book "exr:sfq-finset-eval"]
def SfqFinsetEval : Prop :=
  ({5, 1, 5, 2} : Finset ℕ) = {1, 2, 5} ∧ ({5, 1, 5, 2} : Finset ℕ).card = 3 ∧
    (Finset.range 6).filter (fun n => n % 2 = 1) = {1, 3, 5} ∧
    ∑ i ∈ Finset.range 4, i ^ 2 = 14 ∧ (Finset.univ : Finset (Fin 3)) = {0, 1, 2}

/-- Replace `sorry` by your proof. -/
theorem sfqFinsetEval : SfqFinsetEval := by
  sorry

/-- **Exercise (laws of images).** Prove part 5 of the laws of images and preimages,
`f '' (s₁ ∩ s₂) ⊆ f '' s₁ ∩ f '' s₂`. Then prove `f '' s ⊆ t ↔ s ⊆ f ⁻¹' t`, and find its name in
Mathlib.

In Lean: the statement holds the two facts. -/
@[book "exr:sfq-image-laws"]
def SfqImageLaws : Prop :=
  ∀ (α β : Type) (f : α → β), (∀ s₁ s₂ : Set α, f '' (s₁ ∩ s₂) ⊆ f '' s₁ ∩ f '' s₂) ∧
    ∀ (s : Set α) (t : Set β), f '' s ⊆ t ↔ s ⊆ f ⁻¹' t

/-- Replace `sorry` by your proof. -/
theorem sfqImageLaws : SfqImageLaws := by
  sorry

/-- **Exercise (images of intervals).** Prove `(fun x : ℝ => x + 1) '' Set.Icc 0 1 = Set.Icc 1 2`.
Then prove `(fun x : ℝ => x ^ 2) '' Set.Icc (-1) 1 = Set.Icc 0 1`. For the second, the input of
`y` is `Real.sqrt y`, and you need `Real.sq_sqrt`, `Real.sqrt_nonneg` and `Real.sqrt_le_one`.

In Lean: the statement holds the two equations. -/
@[book "exr:sfq-interval-images"]
def SfqIntervalImages : Prop :=
  (fun x : ℝ => x + 1) '' Set.Icc 0 1 = Set.Icc 1 2 ∧
    (fun x : ℝ => x ^ 2) '' Set.Icc (-1) 1 = Set.Icc 0 1

/-- Replace `sorry` by your proof. -/
theorem sfqIntervalImages : SfqIntervalImages := by
  sorry

/-- **Exercise (composites).** Prove that a composite of surjections is surjective. Then prove
that `f` is injective when `g ∘ f` is injective, and give an example in words where `g ∘ f` is
injective and `g` is not.

In Lean: the statement holds the two facts and an example with `f : Unit → Bool` and
`g : Bool → Unit`. -/
@[book "exr:sfq-comp-injective"]
def SfqCompInjective : Prop :=
  (∀ (α β γ : Type) (f : α → β) (g : β → γ), Function.Surjective f → Function.Surjective g →
      Function.Surjective (g ∘ f)) ∧
    (∀ (α β γ : Type) (f : α → β) (g : β → γ), Function.Injective (g ∘ f) →
      Function.Injective f) ∧
    ∃ (f : Unit → Bool) (g : Bool → Unit), Function.Injective (g ∘ f) ∧ ¬Function.Injective g

/-- Replace `sorry` by your proof. -/
theorem sfqCompInjective : SfqCompInjective := by
  sorry

/-- **Exercise (an equivalence with `Fin 2`).** Build an equivalence `F4.boolFin : Bool ≃ Fin 2`
that sends `false` to `0` and `true` to `1`. Prove `left_inv` by cases on the Boolean, and
`right_inv` with `fin_cases`. Check `F4.boolFin true` and `F4.boolFin.symm 0` with `#eval`.

In Lean: the statement asks for the equivalence and its two values. -/
@[book "exr:sfq-bool-equiv"]
def SfqBoolEquiv : Prop :=
  ∃ e : Bool ≃ Fin 2, e false = 0 ∧ e true = 1

/-- Replace `sorry` by your proof. -/
theorem sfqBoolEquiv : SfqBoolEquiv := by
  sorry

/-- **Exercise (the sum of the odd numbers).** Prove
`∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2` by induction on `n`. -/
@[book "exr:sfq-odd-sum"]
def SfqOddSum : Prop :=
  ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2

/-- Replace `sorry` by your proof. -/
theorem sfqOddSum : SfqOddSum := by
  sorry

/-- **Exercise (a finite set).** Prove that the set `{n : ℕ | n ^ 2 < 50}` is finite. Show first
that it is a subset of `{n : ℕ | n < 8}`, and then use `Set.Finite.subset` with
`Set.finite_lt_nat`.

In Lean: the statement holds the inclusion and the finiteness. -/
@[book "exr:sfq-finite-set"]
def SfqFiniteSet : Prop :=
  {n : ℕ | n ^ 2 < 50} ⊆ {n : ℕ | n < 8} ∧ {n : ℕ | n ^ 2 < 50}.Finite

/-- Replace `sorry` by your proof. -/
theorem sfqFiniteSet : SfqFiniteSet := by
  sorry

/-- **Exercise (injective on a subset).** Prove `Set.InjOn (fun x : ℝ => x ^ 2) {x | x ≤ 0}` and
`Set.MapsTo (fun x : ℝ => x ^ 2) {x | x ≤ 0} {x | 0 ≤ x}`. Then explain why the first statement
does not follow from the example of Section 8.5 without a new proof.

In Lean: the statement holds the two facts. -/
@[book "exr:sfq-subtype-injon"]
def SfqSubtypeInjon : Prop :=
  Set.InjOn (fun x : ℝ => x ^ 2) {x | x ≤ 0} ∧
    Set.MapsTo (fun x : ℝ => x ^ 2) {x | x ≤ 0} {x | 0 ≤ x}

/-- Replace `sorry` by your proof. -/
theorem sfqSubtypeInjon : SfqSubtypeInjon := by
  sorry

/-- **Exercise (propositional extensionality).** Prove `(p ∨ False) = p` for `p : Prop` with
`propext`, and once more with `simp`. Check with `#print axioms` which axioms each proof uses.

In Lean: the statement is the equation. -/
@[book "exr:sfq-propext"]
def SfqPropext : Prop :=
  ∀ p : Prop, (p ∨ False) = p

/-- Replace `sorry` by your proof. -/
theorem sfqPropext : SfqPropext := by
  sorry

/-- **Exercise (addition and multiplication modulo `n`).** With the definitions of Section 8.6,
define `F4.Mod.add` and `F4.Mod.mul` with `Quotient.lift₂`. Prove that they are well defined with
`Int.ModEq.add` and `Int.ModEq.mul`. Then prove `F4.Mod.add (F4.Mod.mk 5 3) (F4.Mod.mk 5 4) =
F4.Mod.mk 5 2` and `F4.Mod.mul (F4.Mod.mk 5 3) (F4.Mod.mk 5 4) = F4.Mod.mk 5 2`.

In Lean: the statement holds the condition of `Quotient.lift₂` for the sum and the product, and
the two values, `3 + 4` and `3 * 4` in the class of `2` modulo `5`. -/
@[book "exr:sfq-mod-add"]
def SfqModAdd : Prop :=
  (∀ n a₁ b₁ a₂ b₂ : ℤ, (modRel n).r a₁ a₂ → (modRel n).r b₁ b₂ →
      IntMod.mk n (a₁ + b₁) = IntMod.mk n (a₂ + b₂) ∧
        IntMod.mk n (a₁ * b₁) = IntMod.mk n (a₂ * b₂)) ∧
    IntMod.mk 5 (3 + 4) = IntMod.mk 5 2 ∧ IntMod.mk 5 (3 * 4) = IntMod.mk 5 2

/-- Replace `sorry` by your proof. -/
theorem sfqModAdd : SfqModAdd := by
  sorry

/-- **Exercise (the sum of fractions).** With the definitions of Section 8.6, define the addition
`F4.Q.add` on `F4.Q` by the rule `a / b + c / d = (a * d + c * b) / (b * d)`, and prove that it is
well defined. Compare the proof with the proof of F1.

In Lean: the rule is `Frac.add`, and the statement is the condition of `Quotient.lift₂` for it. -/
@[book "exr:sfq-frac-add"]
def SfqFracAdd : Prop :=
  ∀ p₁ q₁ p₂ q₂ : Frac, fracRel.r p₁ p₂ → fracRel.r q₁ q₂ →
    fracRel.r (Frac.add p₁ q₁) (Frac.add p₂ q₂)

/-- Replace `sorry` by your proof. -/
theorem sfqFracAdd : SfqFracAdd := by
  sorry

/-- **Exercise (pigeonhole).** (a) Let `s : Finset ℕ` have 6 elements. Prove that there are
`x ≠ y` in `s` with `(5 : ℤ) ∣ (x : ℤ) - y`. (b) Show that 5 elements are not enough: prove that
no two different elements of `Finset.range 5` have the same remainder modulo 5. -/
@[book "exr:sfq-pigeonhole"]
def SfqPigeonhole : Prop :=
  (∀ s : Finset ℕ, s.card = 6 → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ (5 : ℤ) ∣ (x : ℤ) - y) ∧
    ¬∃ x ∈ Finset.range 5, ∃ y ∈ Finset.range 5, x ≠ y ∧ x % 5 = y % 5

/-- Replace `sorry` by your proof. -/
theorem sfqPigeonhole : SfqPigeonhole := by
  sorry

/-- **Exercise (parity as an equivalence).** With the definitions of Section 8.6, build an
equivalence `F4.Mod 2 ≃ Bool`. The map to `Bool` is a lift of `fun a => decide (a % 2 = 1)`, and
the inverse sends `false` to the class of `0` and `true` to the class of `1`. Use `Quotient.ind`
and `Int.emod_two_eq_zero_or_one` for `left_inv`.

In Lean: the statement asks for the equivalence with these values. -/
@[book "exr:sfq-parity-equiv"]
def SfqParityEquiv : Prop :=
  ∃ e : IntMod 2 ≃ Bool, (∀ a, e (IntMod.mk 2 a) = decide (a % 2 = 1)) ∧
    e.symm false = IntMod.mk 2 0 ∧ e.symm true = IntMod.mk 2 1

/-- Replace `sorry` by your proof. -/
theorem sfqParityEquiv : SfqParityEquiv := by
  sorry

/-- **Exercise (functions on multisets).** (a) Define the number of elements of a multiset,
`F4.mlen : Multiset ℕ → ℕ`, as a lift of `List.length`, and prove `F4.mlen [3, 1, 4] = 3`. (b) Show
that the first entry `List.head?` is not well defined on multisets: give two lists that are
permutations of each other and have different first entries.

In Lean: the statement asks for the function of (a) with its value, and holds the fact of (b). -/
@[book "exr:sfq-multiset-sum"]
def SfqMultisetSum : Prop :=
  (∃ mlen : Multiset ℕ → ℕ, (∀ l : List ℕ, mlen l = l.length) ∧
      mlen ([3, 1, 4] : Multiset ℕ) = 3) ∧
    ¬∀ l₁ l₂ : List ℕ, l₁.Perm l₂ → l₁.head? = l₂.head?

/-- Replace `sorry` by your proof. -/
theorem sfqMultisetSum : SfqMultisetSum := by
  sorry

/-- **Exercise (function extensionality from quotients).** Prove function extensionality from
`Quot.sound` in Lean, following the proof of the book. State it as `F4.funext'` for
`f g : (x : α) → β x` with `α : Type` and `β : α → Type`, and do not use `funext` or the tactic
`funext`. Check with `#print axioms` that your proof uses only `Quot.sound`.

In Lean: the statement is function extensionality. -/
@[book "exr:sfq-funext"]
def SfqFunext : Prop :=
  ∀ (α : Type) (β : α → Type) (f g : (x : α) → β x), (∀ x, f x = g x) → f = g

/-- Replace `sorry` by your proof. -/
theorem sfqFunext : SfqFunext := by
  sorry

/-- **Exercise (Cantor for types).** Prove the theorem of Cantor for types: no function
`f : α → Set α` is surjective. Use the set `{a | a ∉ f a}`. Then find the theorem in Mathlib, and
compare its statement with yours.

In Lean: the statement is the theorem. -/
@[book "exr:sfq-cantor"]
def SfqCantor : Prop :=
  ∀ (α : Type) (f : α → Set α), ¬Function.Surjective f

/-- Replace `sorry` by your proof. -/
theorem sfqCantor : SfqCantor := by
  sorry

end Math3.Exercises.F4
