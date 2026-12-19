/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import Math3.Core

/-!
# F4 Formal Mathematics, Chapter 4: exercises

The Lean form of the exercises of Chapter 4 of F4 Formal Mathematics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.F4.Ch04StructuresAndClasses`.

Many exercises of this chapter ask you to define a structure, a class or an instance. A statement
needs these definitions, so they are given here, with the names of the book, and the statement
holds the facts that the exercise asks you to prove or to check.
-/

namespace Math3.Exercises.F4

/-- A closed interval of `ℝ`: two ends, and a proof that the left end is at most the right end. -/
structure Interval where
  /-- The left end. -/
  lo : ℝ
  /-- The right end. -/
  hi : ℝ
  /-- The left end is at most the right end. -/
  le : lo ≤ hi

/-- The length `hi - lo` of an interval. -/
def Interval.length (I : Interval) : ℝ :=
  I.hi - I.lo

/-- A positive fraction: two natural numbers, with proofs that both are positive. -/
structure PFrac where
  /-- The numerator. -/
  num : ℕ
  /-- The denominator. -/
  den : ℕ
  /-- The numerator is positive. -/
  num_pos : 0 < num
  /-- The denominator is positive. -/
  den_pos : 0 < den

/-- **Exercise (intervals and fractions).** (a) Define a structure `F4.Interval` for the closed
intervals of `ℝ`: two real fields `lo` and `hi`, and a proof that `lo ≤ hi`. Build the interval
`[0, 1]`. Define the length `hi - lo` of an interval, and prove that it is never negative.
(b) Define a structure `F4.PFrac` for the positive fractions: two natural numbers `num` and `den`,
with proofs that both are positive. Write the fraction `3/4` in the three ways of Section 4.1.

In Lean: the structures and the length are `Interval`, `Interval.length` and `PFrac` above. -/
@[book "exr:cls-point-frac"]
def ClsPointFrac : Prop :=
  (∃ I : Interval, I.lo = 0 ∧ I.hi = 1) ∧ (∀ I : Interval, 0 ≤ I.length) ∧
    ∃ q : PFrac, q.num = 3 ∧ q.den = 4

/-- Replace `sorry` by your proof. -/
theorem clsPointFrac : ClsPointFrac := by
  sorry

/-- A vector of the plane with integer coordinates. -/
structure IVec where
  /-- The first coordinate. -/
  x : ℤ
  /-- The second coordinate. -/
  y : ℤ
  deriving Repr, DecidableEq

/-- The sum of two vectors, coordinate by coordinate. -/
instance : Add IVec :=
  ⟨fun v w => ⟨v.x + w.x, v.y + w.y⟩⟩

/-- The zero vector. -/
instance : Zero IVec :=
  ⟨⟨0, 0⟩⟩

/-- **Exercise (addition and zero).** Define a structure `F4.IVec` of vectors of the plane with
integer coordinates `x` and `y`, with `deriving Repr`. Give it instances of `Add` and `Zero`, and
evaluate the sum of `(1, 2)` and `(3, 4)` with `#eval`. Then prove `v + 0 = v` and
`v + w = w + v` for all vectors.

In Lean: the structure and the two instances are `IVec` and its instances above. -/
@[book "exr:cls-add-zero"]
def ClsAddZero : Prop :=
  IVec.mk 1 2 + IVec.mk 3 4 = IVec.mk 4 6 ∧ (∀ v : IVec, v + 0 = v) ∧
    ∀ v w : IVec, v + w = w + v

/-- Replace `sorry` by your proof. -/
theorem clsAddZero : ClsAddZero := by
  sorry

/-- **Exercise (five instances).** Run `#synth` on `Mul ℤ`, `LinearOrder ℝ`, `CommRing ℤ`,
`Fintype Bool` and `DecidableEq String`. For each instance, say what it gives, and name a tactic or
a command of this book that needs it.

In Lean: the statement says that the five instances exist. -/
@[book "exr:cls-synth-five"]
def ClsSynthFive : Prop :=
  Nonempty (Mul ℤ) ∧ Nonempty (LinearOrder ℝ) ∧ Nonempty (CommRing ℤ) ∧
    Nonempty (Fintype Bool) ∧ Nonempty (DecidableEq String)

/-- Replace `sorry` by your proof. -/
theorem clsSynthFive : ClsSynthFive := by
  sorry

/-- **Exercise (a function into a subtype).** Define a function `F4.double : ℕ → {k : ℕ // Even k}`
that sends `n` to `2n`, and evaluate the value of `F4.double 21`. Then explain why
`def F4.bad : {k : ℕ // Even k} := ⟨3, by decide⟩` is rejected.

In Lean: the statement holds a function with the values `2n`, and the fact that `3` is not
even. -/
@[book "exr:cls-subtype"]
def ClsSubtype : Prop :=
  (∃ double : ℕ → {k : ℕ // Even k}, ∀ n, (double n : ℕ) = 2 * n) ∧ ¬Even 3

/-- Replace `sorry` by your proof. -/
theorem clsSubtype : ClsSubtype := by
  sorry

/-- A complex number as a pair of real numbers. -/
@[ext]
structure Complex' where
  /-- The real part. -/
  re : ℝ
  /-- The imaginary part. -/
  im : ℝ

namespace Complex'

/-- The zero of `Complex'`. -/
instance : Zero Complex' :=
  ⟨⟨0, 0⟩⟩

/-- The one of `Complex'`. -/
instance : One Complex' :=
  ⟨⟨1, 0⟩⟩

/-- The sum of two complex numbers, part by part. -/
instance : Add Complex' :=
  ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩

/-- The negation of a complex number, part by part. -/
instance : Neg Complex' :=
  ⟨fun z => ⟨-z.re, -z.im⟩⟩

/-- The product `(a + bi)(c + di) = (ac - bd) + (ad + bc)i`. -/
instance : Mul Complex' :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

/-- The imaginary unit. -/
def i : Complex' :=
  ⟨0, 1⟩

end Complex'

/-- **Exercise (complex numbers).** Define a structure `F4.Complex'` with two real fields `re` and
`im`, and the attribute `@[ext]`. Give it instances of `Zero`, `One`, `Add`, `Neg` and `Mul`, with
the multiplication `(a + bi)(c + di) = (ac - bd) + (ad + bc)i`. Define `i` and prove `i * i = -1`.

In Lean: the structure, its instances and `i` are `Complex'` and its namespace above. -/
@[book "exr:cls-complex"]
def ClsComplex : Prop :=
  Complex'.i * Complex'.i = -1

/-- Replace `sorry` by your proof. -/
theorem clsComplex : ClsComplex := by
  sorry

/-- The group of five elements, written with a multiplication. -/
structure Z5 where
  /-- The element of `Fin 5`. -/
  val : Fin 5
  deriving DecidableEq, Fintype

/-- The multiplication of `Z5` is the addition of `Fin 5`. -/
instance : Mul Z5 :=
  ⟨fun a b => ⟨a.val + b.val⟩⟩

/-- The one of `Z5` is `0` of `Fin 5`. -/
instance : One Z5 :=
  ⟨⟨0⟩⟩

/-- The inverse of `Z5` is the negation of `Fin 5`. -/
instance : Inv Z5 :=
  ⟨fun a => ⟨-a.val⟩⟩

/-- **Exercise (a group of five elements).** Define `F4.Z5` as a structure with one field
`val : Fin 5`, with `deriving DecidableEq, Fintype`. Make the addition of `Fin 5` the
multiplication of `Z5`, with the one `⟨0⟩` and the inverse `⟨-a.val⟩`. Give an instance of
`Group Z5` with `Group.ofLeftAxioms`, and prove the three axioms by `decide`. Why does `decide`
work here?

In Lean: the structure and its operations are `Z5` and its instances above, and the statement
holds the three axioms of `Group.ofLeftAxioms`. -/
@[book "exr:cls-zmod5"]
def ClsZmod5 : Prop :=
  (∀ a b c : Z5, a * b * c = a * (b * c)) ∧ (∀ a : Z5, 1 * a = a) ∧ ∀ a : Z5, a⁻¹ * a = 1

/-- Replace `sorry` by your proof. -/
theorem clsZmod5 : ClsZmod5 := by
  sorry

/-- **Exercise (push_cast).** Prove for each `n : ℕ`, with `push_cast`, that
`(n : ℝ) * 2 = ((2 * n : ℕ) : ℝ)` and `(((n + 1) ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 + 2 * n + 1`. Then
say why the same method fails for `((n - 1 : ℕ) : ℝ) = n - 1`.

In Lean: the third part says that the last equation fails for some `n`. -/
@[book "exr:cls-push-cast"]
def ClsPushCast : Prop :=
  (∀ n : ℕ, (n : ℝ) * 2 = ((2 * n : ℕ) : ℝ)) ∧
    (∀ n : ℕ, (((n + 1) ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 + 2 * n + 1) ∧
    ¬∀ n : ℕ, ((n - 1 : ℕ) : ℝ) = n - 1

/-- Replace `sorry` by your proof. -/
theorem clsPushCast : ClsPushCast := by
  sorry

/-- The predicate `n < 10`, as a definition with no instance of `DecidablePred`. -/
def IsSmall (n : ℕ) : Prop :=
  n < 10

/-- **Exercise (a decidable predicate).** Define `F4.IsSmall (n : ℕ) : Prop := n < 10`. The term
`(List.range 15).filter F4.IsSmall` is rejected at first. Give an instance of
`DecidablePred F4.IsSmall` with `inferInstanceAs`, so that the filter runs, and prove
`F4.IsSmall 7` by `decide`.

In Lean: the statement says that an instance exists, that `IsSmall 7` holds, and that the filter
gives the numbers below `10` with each instance. -/
@[book "exr:cls-decidable-pred"]
def ClsDecidablePred : Prop :=
  Nonempty (DecidablePred IsSmall) ∧ IsSmall 7 ∧
    ∀ inst : DecidablePred IsSmall,
      (List.range 15).filter (fun n => @decide (IsSmall n) (inst n)) = List.range 10

/-- Replace `sorry` by your proof. -/
theorem clsDecidablePred : ClsDecidablePred := by
  sorry

/-- The affine map `x ↦ a x + b` of `ℝ`, by its two coefficients. -/
structure Affine where
  /-- The coefficient of `x`. -/
  a : ℝ
  /-- The constant term. -/
  b : ℝ

/-- An affine map acts as the function `x ↦ a x + b`. -/
instance : CoeFun Affine (fun _ => ℝ → ℝ) :=
  ⟨fun f x => f.a * x + f.b⟩

/-- **Exercise (a structure as a function).** Define a structure `F4.Affine` with two real fields
`a` and `b`, for the map `x ↦ ax + b`. Give an instance of `CoeFun`, so that `f 3` makes sense for
`f : F4.Affine`, and prove that the map with `a = 2` and `b = 1` sends `3` to `7`. Show the
coercion with `pp.coercions false`.

In Lean: the structure and its instance are `Affine` and its instance above. -/
@[book "exr:cls-coefun"]
def ClsCoefun : Prop :=
  (⟨2, 1⟩ : Affine) 3 = 7

/-- Replace `sorry` by your proof. -/
theorem clsCoefun : ClsCoefun := by
  sorry

/-- A class for the monoids, with an operation `op` and a unit `e`. -/
class MonoidC (M : Type) where
  /-- The operation. -/
  op : M → M → M
  /-- The unit. -/
  e : M
  /-- The operation is associative. -/
  op_assoc : ∀ a b c, op (op a b) c = op a (op b c)
  /-- The unit is a left unit. -/
  e_op : ∀ a, op e a = a
  /-- The unit is a right unit. -/
  op_e : ∀ a, op a e = a

/-- The lists form a monoid under `List.append`, with the empty list as unit. -/
instance (β : Type) : MonoidC (List β) where
  op := List.append
  e := []
  op_assoc := List.append_assoc
  e_op := List.nil_append
  op_e := List.append_nil

/-- **Exercise (a class of monoids).** Define a class `F4.MonoidC` with an operation `op`, a unit
`e`, and the three axioms of a monoid. Give an instance for `List β`, with `List.append` and the
empty list. Then prove once, for each type with an instance, that the unit is unique: if
`op f a = a` for each `a`, then `f = e`. Apply the lemma to lists of natural numbers.

In Lean: the class and the instance are `MonoidC` and its instance above. -/
@[book "exr:cls-monoid-class"]
def ClsMonoidClass : Prop :=
  (∀ (M : Type) [MonoidC M] (f : M), (∀ a, MonoidC.op f a = a) → f = MonoidC.e) ∧
    ∀ f : List ℕ, (∀ a, f ++ a = a) → f = []

/-- Replace `sorry` by your proof. -/
theorem clsMonoidClass : ClsMonoidClass := by
  sorry

/-- **Exercise (the module of pairs).** Build a value of `Module ℚ (Fin 2 → ℚ)` from the fields of
the class, with the scalar multiplication `fun i => c * v i`. Then compare it with the instance of
Mathlib: are the two values equal by `rfl`? What does this tell you about the instance of Mathlib?

In Lean: the statement asks for a module with this scalar multiplication that is equal to the
instance `Pi.Function.module` of Mathlib. -/
@[book "exr:cls-module-q2"]
def ClsModuleQ2 : Prop :=
  ∃ m : Module ℚ (Fin 2 → ℚ), (∀ (c : ℚ) (v : Fin 2 → ℚ), m.smul c v = fun i => c * v i) ∧
    m = Pi.Function.module (Fin 2) ℚ ℚ

/-- Replace `sorry` by your proof. -/
theorem clsModuleQ2 : ClsModuleQ2 := by
  sorry

/-- **Exercise (a diamond).** The type `ℤ` gets an instance of `Module ℤ ℤ` in two ways: from its
additive group, by `AddCommGroup.toIntModule`, and from its ring, by `Semiring.toModule`. Prove
that the two agree by `rfl`. Then find a reason that they must agree for each additive group, with
no computation.

In Lean: the second part says that two modules over `ℤ` on one additive group are equal. -/
@[book "exr:cls-diamond"]
def ClsDiamond : Prop :=
  AddCommGroup.toIntModule ℤ = Semiring.toModule ∧
    ∀ (M : Type) [AddCommGroup M] (m₁ m₂ : Module ℤ M), m₁ = m₂

/-- Replace `sorry` by your proof. -/
theorem clsDiamond : ClsDiamond := by
  sorry

/-- **Exercise (bundled and unbundled).** Prove that the sum of two linear maps of `ℝ` is linear
twice. In the unbundled form, `f g : ℝ → ℝ` with `IsLinearMap ℝ f` and `IsLinearMap ℝ g`, prove
`IsLinearMap ℝ (fun x => f x + g x)`. In the bundled form, `f g : ℝ →ₗ[ℝ] ℝ`, write the sum and
prove `(f + g) x = f x + g x`. Which form needs more work, and where did the work go? -/
@[book "exr:cls-bundled"]
def ClsBundled : Prop :=
  (∀ f g : ℝ → ℝ, IsLinearMap ℝ f → IsLinearMap ℝ g → IsLinearMap ℝ (fun x => f x + g x)) ∧
    ∀ (f g : ℝ →ₗ[ℝ] ℝ) (x : ℝ), (f + g) x = f x + g x

/-- Replace `sorry` by your proof. -/
theorem clsBundled : ClsBundled := by
  sorry

/-- **Exercise (forgetful inheritance).** The class `AddMonoid` has a field `nsmul : ℕ → M → M`
for the multiple `n • x`, with a default value that adds `x` to itself `n` times. Explain why
Mathlib puts this function in the class, with the diamond of `Module ℕ ℤ` as the example. Use the
lemma `nsmul_eq_mul`, and the fact that `Module ℕ ℤ` has one value.

In Lean: the statement holds the two facts that the explanation uses. -/
@[book "exr:cls-forgetful"]
def ClsForgetful : Prop :=
  (∀ (n : ℕ) (x : ℤ), n • x = n * x) ∧ ∀ m₁ m₂ : Module ℕ ℤ, m₁ = m₂

/-- Replace `sorry` by your proof. -/
theorem clsForgetful : ClsForgetful := by
  sorry

/-- A class for the types `C` whose values hold a list of elements of type `E`. The type `E` is an
output of the search. -/
class Container (C : Type) (E : outParam Type) where
  /-- The list of the elements. -/
  elems : C → List E

/-- A string holds its characters. -/
instance : Container String Char :=
  ⟨String.toList⟩

/-- **Exercise (an output parameter).** Define a class `F4.Container (C : Type) (E : outParam Type)`
with a field `elems : C → List E`, give an instance for `String` with the elements `Char`, and
evaluate `F4.Container.elems "abc"`. Then remove `outParam` and evaluate again. Explain the
difference with the third argument of `HAdd`, which is an `outParam` too.

In Lean: the class and the instance are `Container` and its instance above, and the statement is
the value that `#eval` prints. -/
@[book "exr:cls-outparam"]
def ClsOutparam : Prop :=
  Container.elems "abc" = ['a', 'b', 'c']

/-- Replace `sorry` by your proof. -/
theorem clsOutparam : ClsOutparam := by
  sorry

end Math3.Exercises.F4
