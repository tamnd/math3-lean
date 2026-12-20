/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Math3.Exercises.F4.Ch08SetsFunctionsQuotients

/-!
# F4 Formal Mathematics, Chapter 8: solutions

The solutions of the exercises in `Math3.Exercises.F4.Ch08SetsFunctionsQuotients`. Each solution
is a theorem that proves the statement of the exercise, and carries the same label of the book.
-/

namespace Math3.Solutions.F4

open Math3.Exercises.F4

/-- Solution of the exercise `exr:sfq-membership`. Each membership unfolds to a fact about
numbers. -/
@[book "exr:sfq-membership"]
theorem sfqMembership : SfqMembership := by
  refine ⟨?_, ?_, ?_⟩
  · change (6 : ℕ) % 3 = 0
    rfl
  · intro h
    change (7 : ℕ) % 2 = 0 at h
    omega
  · intro x hx
    change x < 3 at hx
    change x < 5
    omega

/-- Solution of the exercise `exr:sfq-set-identities`. The first identity by `ext` and `rintro`,
the second from Mathlib, and the third holds by definition. -/
@[book "exr:sfq-set-identities"]
theorem sfqSetIdentities : SfqSetIdentities := by
  intro _ s t
  refine ⟨?_, Set.compl_inter s t, rfl⟩
  ext x
  constructor
  · rintro ⟨hs, -⟩
    exact hs
  · intro hs
    exact ⟨hs, Or.inl hs⟩

/-- Solution of the exercise `exr:sfq-finset-eval`. Each value is a computation. -/
@[book "exr:sfq-finset-eval"]
theorem sfqFinsetEval : SfqFinsetEval := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Solution of the exercise `exr:sfq-image-laws`. The inclusion is a direct proof, and the
equivalence is `Set.image_subset_iff`. -/
@[book "exr:sfq-image-laws"]
theorem sfqImageLaws : SfqImageLaws := by
  intro _ _ f
  refine ⟨?_, fun _ _ => Set.image_subset_iff⟩
  rintro s₁ s₂ _ ⟨x, ⟨h₁, h₂⟩, rfl⟩
  exact ⟨⟨x, h₁, rfl⟩, ⟨x, h₂, rfl⟩⟩

/-- Solution of the exercise `exr:sfq-interval-images`. The input of `y` is `y - 1` for the first
map and `Real.sqrt y` for the second map. -/
@[book "exr:sfq-interval-images"]
theorem sfqIntervalImages : SfqIntervalImages := by
  constructor
  · ext y
    constructor
    · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
      dsimp only
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨y - 1, ⟨by linarith, by linarith⟩, by ring⟩
  · ext y
    constructor
    · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
      dsimp only
      exact ⟨sq_nonneg x, by nlinarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨Real.sqrt y, ⟨?_, Real.sqrt_le_one.mpr h1⟩, Real.sq_sqrt h0⟩
      linarith [Real.sqrt_nonneg y]

/-- Solution of the exercise `exr:sfq-comp-injective`. In the example, `g ∘ f` has the domain
`Unit` and is injective, while `g` sends both Booleans to `()`. -/
@[book "exr:sfq-comp-injective"]
theorem sfqCompInjective : SfqCompInjective := by
  refine ⟨fun _ _ _ _ _ hf hg => hg.comp hf, fun _ _ _ _ _ h => h.of_comp, ?_⟩
  refine ⟨fun _ => true, fun _ => (), fun a b _ => Subsingleton.elim a b, fun h => ?_⟩
  exact absurd (@h false true rfl) (by decide)

/-- The equivalence `Bool ≃ Fin 2` of the exercise `exr:sfq-bool-equiv`. -/
def boolFin : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Solution of the exercise `exr:sfq-bool-equiv`. The equivalence is `boolFin`. -/
@[book "exr:sfq-bool-equiv"]
theorem sfqBoolEquiv : SfqBoolEquiv :=
  ⟨boolFin, rfl, rfl⟩

/-- Solution of the exercise `exr:sfq-odd-sum`. Induction on `n`. -/
@[book "exr:sfq-odd-sum"]
theorem sfqOddSum : SfqOddSum := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Solution of the exercise `exr:sfq-finite-set`. A number with `8 ≤ n` has `64 ≤ n ^ 2`. -/
@[book "exr:sfq-finite-set"]
theorem sfqFiniteSet : SfqFiniteSet := by
  have hsub : {n : ℕ | n ^ 2 < 50} ⊆ {n : ℕ | n < 8} := by
    intro n hn
    change n ^ 2 < 50 at hn
    change n < 8
    by_contra h
    have h8 : 8 ≤ n := Nat.le_of_not_lt h
    nlinarith
  exact ⟨hsub, (Set.finite_lt_nat 8).subset hsub⟩

/-- Solution of the exercise `exr:sfq-subtype-injon`. From `x ^ 2 = y ^ 2` we get `x = y` or
`x = -y`, and the second case with `x ≤ 0` and `y ≤ 0` gives `x = y = 0`. -/
@[book "exr:sfq-subtype-injon"]
theorem sfqSubtypeInjon : SfqSubtypeInjon := by
  refine ⟨?_, fun x _ => sq_nonneg x⟩
  intro x hx y hy hxy
  change x ≤ 0 at hx
  change y ≤ 0 at hy
  change x ^ 2 = y ^ 2 at hxy
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy with h | h
  · exact h
  · linarith

/-- Solution of the exercise `exr:sfq-propext`. The two sides are equivalent, so `propext` makes
them equal. -/
@[book "exr:sfq-propext"]
theorem sfqPropext : SfqPropext :=
  fun _ => propext ⟨fun h => h.elim id False.elim, Or.inl⟩

/-- Two integers with the same remainder modulo `n` have the same class in `IntMod n`. -/
theorem intMod_mk_eq {n a b : ℤ} (h : a % n = b % n) : IntMod.mk n a = IntMod.mk n b :=
  Quotient.sound (s := modRel n) h

/-- Solution of the exercise `exr:sfq-mod-add`. The relation `modRel n` is `Int.ModEq n`, so
`Int.ModEq.add` and `Int.ModEq.mul` give the conditions. -/
@[book "exr:sfq-mod-add"]
theorem sfqModAdd : SfqModAdd :=
  ⟨fun _ _ _ _ _ ha hb =>
      ⟨intMod_mk_eq (Int.ModEq.add ha hb), intMod_mk_eq (Int.ModEq.mul ha hb)⟩,
    intMod_mk_eq (by decide), intMod_mk_eq (by decide)⟩

/-- Solution of the exercise `exr:sfq-frac-add`. The equation is a linear combination of the two
hypotheses. -/
@[book "exr:sfq-frac-add"]
theorem sfqFracAdd : SfqFracAdd := by
  intro p₁ q₁ p₂ q₂ h1 h2
  change p₁.num * p₂.den = p₂.num * p₁.den at h1
  change q₁.num * q₂.den = q₂.num * q₁.den at h2
  change (p₁.num * q₁.den + q₁.num * p₁.den) * (p₂.den * q₂.den) =
    (p₂.num * q₂.den + q₂.num * p₂.den) * (p₁.den * q₁.den)
  linear_combination (q₁.den * q₂.den) * h1 + (p₁.den * p₂.den) * h2

/-- Solution of the exercise `exr:sfq-pigeonhole`. The map `x ↦ x % 5` sends the 6 elements into
the 5 elements of `Finset.range 5`. -/
@[book "exr:sfq-pigeonhole"]
theorem sfqPigeonhole : SfqPigeonhole := by
  constructor
  · intro s hs
    have hmaps : Set.MapsTo (fun a : ℕ => a % 5) s (Finset.range 5) :=
      fun a _ => Finset.mem_range.2 (Nat.mod_lt a (by decide))
    have hc : (Finset.range 5).card < s.card := by
      rw [hs, Finset.card_range]
      decide
    obtain ⟨x, hx, y, hy, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
    change x % 5 = y % 5 at hxy
    exact ⟨x, hx, y, hy, hne, by omega⟩
  · rintro ⟨x, hx, y, hy, hne, hxy⟩
    rw [Finset.mem_range] at hx hy
    omega

/-- The equivalence `IntMod 2 ≃ Bool` of the exercise `exr:sfq-parity-equiv`. -/
def parityEquiv : IntMod 2 ≃ Bool where
  toFun := Quotient.lift (s := modRel 2) (fun a : ℤ => decide (a % 2 = 1))
    (fun a b (h : a % 2 = b % 2) => congrArg (fun r : ℤ => decide (r = 1)) h)
  invFun b := if b then IntMod.mk 2 1 else IntMod.mk 2 0
  left_inv := by
    intro q
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    change (if decide (a % 2 = 1) then IntMod.mk 2 1 else IntMod.mk 2 0) = IntMod.mk 2 a
    rcases Int.emod_two_eq_zero_or_one a with h | h
    · rw [decide_eq_false (by omega), ite_eq_right Bool.false_ne_true]
      exact intMod_mk_eq (by omega)
    · rw [decide_eq_true h, ite_eq_left rfl]
      exact intMod_mk_eq (by omega)
  right_inv := by
    intro b
    cases b <;> rfl

/-- Solution of the exercise `exr:sfq-parity-equiv`. The equivalence is `parityEquiv`. -/
@[book "exr:sfq-parity-equiv"]
theorem sfqParityEquiv : SfqParityEquiv :=
  ⟨parityEquiv, fun _ => rfl, rfl, rfl⟩

/-- The number of elements of a multiset as a lift of `List.length`. -/
def mlen : Multiset ℕ → ℕ :=
  Quotient.lift List.length fun _ _ h => List.Perm.length_eq h

/-- Solution of the exercise `exr:sfq-multiset-sum`. Two lists that are permutations of each other
have the same length, so `mlen` is well defined. The lists `[1, 2]` and `[2, 1]` are permutations
of each other with different first entries. -/
@[book "exr:sfq-multiset-sum"]
theorem sfqMultisetSum : SfqMultisetSum := by
  refine ⟨⟨mlen, fun _ => rfl, rfl⟩, fun h => ?_⟩
  exact absurd (h [1, 2] [2, 1] (List.Perm.swap 2 1 [])) (by decide)

/-- Solution of the exercise `exr:sfq-funext`. The proof of the book: the evaluation at `x` is
constant on the classes of the relation `∀ x, f x = g x`, so it descends to the quotient, and
`Quot.sound` makes the classes of `f` and `g` equal. The proof uses no `funext`. -/
@[book "exr:sfq-funext"]
theorem sfqFunext : SfqFunext := by
  intro α β f g h
  let r : ((x : α) → β x) → ((x : α) → β x) → Prop := fun f g => ∀ x, f x = g x
  let app : Quot r → (x : α) → β x := fun q x => Quot.lift (fun k => k x) (fun _ _ hk => hk x) q
  have hq : Quot.mk r f = Quot.mk r g := Quot.sound h
  exact congrArg app hq

/-- Solution of the exercise `exr:sfq-cantor`. If `f a = {x | x ∉ f x}`, then `a ∈ f a` holds
exactly when it does not hold. Mathlib has the theorem as `Function.cantor_surjective`. -/
@[book "exr:sfq-cantor"]
theorem sfqCantor : SfqCantor := by
  intro _ f hf
  obtain ⟨a, ha⟩ := hf {x | x ∉ f x}
  have key : a ∈ f a ↔ a ∉ f a := by
    constructor
    · intro h
      rw [ha] at h
      exact h
    · intro h
      rw [ha]
      exact h
  exact iff_not_self key

end Math3.Solutions.F4
