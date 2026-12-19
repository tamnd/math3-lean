/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Math3.Exercises.F4.Ch04StructuresAndClasses

/-!
# F4 Formal Mathematics, Chapter 4: solutions

The solutions of the Lean exercises of Chapter 4 of F4 Formal Mathematics, stated in
`Math3.Exercises.F4.Ch04StructuresAndClasses`. Each proof here is complete.
-/

namespace Math3.Solutions.F4

open Math3.Exercises.F4

/-- Solution of the exercise `exr:cls-point-frac`. The length is not negative by the field `le`,
and `3/4` is the structure with the two positive fields. -/
@[book "exr:cls-point-frac"]
theorem clsPointFrac : ClsPointFrac :=
  ⟨⟨⟨0, 1, zero_le_one⟩, rfl, rfl⟩, fun I => sub_nonneg.mpr I.le,
    ⟨⟨3, 4, by norm_num, by norm_num⟩, rfl, rfl⟩⟩

/-- Solution of the exercise `exr:cls-add-zero`. Each equation holds coordinate by coordinate. -/
@[book "exr:cls-add-zero"]
theorem clsAddZero : ClsAddZero := by
  refine ⟨rfl, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ ⟨c, d⟩ => ?_⟩
  · change IVec.mk (a + 0) (b + 0) = IVec.mk a b
    rw [add_zero, add_zero]
  · change IVec.mk (a + c) (b + d) = IVec.mk (c + a) (d + b)
    rw [add_comm a, add_comm b]

/-- Solution of the exercise `exr:cls-synth-five`. Instance search finds each instance. -/
@[book "exr:cls-synth-five"]
theorem clsSynthFive : ClsSynthFive :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-- Solution of the exercise `exr:cls-subtype`. The value `⟨2 * n, even_two_mul n⟩` holds the
proof that `2n` is even, and no such proof exists for `3`. -/
@[book "exr:cls-subtype"]
theorem clsSubtype : ClsSubtype :=
  ⟨⟨fun n => ⟨2 * n, even_two_mul n⟩, fun _ => rfl⟩, by decide⟩

/-- Solution of the exercise `exr:cls-complex`. Both parts are equations of real numbers. -/
@[book "exr:cls-complex"]
theorem clsComplex : ClsComplex := by
  ext
  · change (0 : ℝ) * 0 - 1 * 1 = -1
    norm_num
  · change (0 : ℝ) * 1 + 1 * 0 = -0
    norm_num

/-- Solution of the exercise `exr:cls-zmod5`, by `decide`. The type `Z5` has five values, so each
law is a finite check. -/
@[book "exr:cls-zmod5"]
theorem clsZmod5 : ClsZmod5 :=
  ⟨by decide, by decide, by decide⟩

/-- Solution of the exercise `exr:cls-push-cast`. The first two equations hold after `push_cast`.
The third fails at `n = 0`, since `0 - 1 = 0` in `ℕ`. -/
@[book "exr:cls-push-cast"]
theorem clsPushCast : ClsPushCast := by
  refine ⟨fun n => ?_, fun n => ?_, fun h => ?_⟩
  · push_cast
    ring
  · push_cast
    ring
  · have h0 := h 0
    norm_num at h0

/-- The instance of `DecidablePred IsSmall`, from the instance of `n < 10`. -/
instance : DecidablePred IsSmall :=
  fun n => inferInstanceAs (Decidable (n < 10))

/-- Solution of the exercise `exr:cls-decidable-pred`. Any two instances of `Decidable` are equal,
so the filter gives the same list with each instance. -/
@[book "exr:cls-decidable-pred"]
theorem clsDecidablePred : ClsDecidablePred := by
  refine ⟨⟨inferInstance⟩, by decide, fun inst => ?_⟩
  have h : inst = fun n => inferInstanceAs (Decidable (n < 10)) := Subsingleton.elim _ _
  subst h
  rfl

/-- Solution of the exercise `exr:cls-coefun`. The coercion gives `2 * 3 + 1`. -/
@[book "exr:cls-coefun"]
theorem clsCoefun : ClsCoefun := by
  change (2 : ℝ) * 3 + 1 = 7
  norm_num

/-- Solution of the exercise `exr:cls-monoid-class`. If `op f a = a` for each `a`, then at
`a = e` this gives `f = op f e = e`. For lists the operation is `++`. -/
@[book "exr:cls-monoid-class"]
theorem clsMonoidClass : ClsMonoidClass := by
  have key : ∀ (M : Type) [MonoidC M] (f : M), (∀ a, MonoidC.op f a = a) → f = MonoidC.e := by
    intro M _ f h
    have he := h MonoidC.e
    rw [MonoidC.op_e] at he
    exact he
  exact ⟨key, fun f h => key (List ℕ) f h⟩

/-- The module of pairs of rational numbers, built from the fields of the class. -/
@[instance_reducible]
def myModule : Module ℚ (Fin 2 → ℚ) where
  smul c v := fun i => c * v i
  one_smul v := by funext i; exact one_mul (v i)
  mul_smul c d v := by funext i; exact mul_assoc c d (v i)
  smul_zero c := by funext i; exact mul_zero c
  smul_add c v w := by funext i; exact mul_add c (v i) (w i)
  add_smul c d v := by funext i; exact add_mul c d (v i)
  zero_smul v := by funext i; exact zero_mul (v i)

/-- Solution of the exercise `exr:cls-module-q2`. The module `myModule` is equal to the instance of
Mathlib by `rfl`: the scalar multiplications are the same function, and two proofs of one
proposition are equal. -/
@[book "exr:cls-module-q2"]
theorem clsModuleQ2 : ClsModuleQ2 :=
  ⟨myModule, fun _ _ => rfl, rfl⟩

/-- Solution of the exercise `exr:cls-diamond`. The first part holds by `rfl`. The second holds
since a module over `ℤ` is fixed by its addition, which Mathlib has as the instance
`Subsingleton (Module ℤ M)`. -/
@[book "exr:cls-diamond"]
theorem clsDiamond : ClsDiamond :=
  ⟨rfl, fun _ _ _ _ => Subsingleton.elim _ _⟩

/-- Solution of the exercise `exr:cls-bundled`. In the unbundled form the two axioms need a proof;
in the bundled form the sum of Mathlib holds them already. -/
@[book "exr:cls-bundled"]
theorem clsBundled : ClsBundled := by
  refine ⟨fun f g hf hg => ⟨fun x y => ?_, fun c x => ?_⟩, fun f g x => LinearMap.add_apply f g x⟩
  · simp only [hf.map_add, hg.map_add]
    ring
  · simp only [hf.map_smul, hg.map_smul, smul_add]

/-- Solution of the exercise `exr:cls-forgetful`, with `nsmul_eq_mul` and the instance
`Subsingleton (Module ℕ M)` of Mathlib. -/
@[book "exr:cls-forgetful"]
theorem clsForgetful : ClsForgetful :=
  ⟨fun n x => nsmul_eq_mul n x, fun _ _ => Subsingleton.elim _ _⟩

/-- Solution of the exercise `exr:cls-outparam`. The value is the list of the characters. -/
@[book "exr:cls-outparam"]
theorem clsOutparam : ClsOutparam := by
  unfold ClsOutparam
  decide

end Math3.Solutions.F4
