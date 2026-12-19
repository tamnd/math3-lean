/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Math3.Exercises.F3.Ch11SetsInLean

/-!
# F3 Set Theory, Chapter 11: solutions

The solutions of the Lean exercises of Chapter 11 of F3 Set Theory, stated in
`Math3.Exercises.F3.Ch11SetsInLean`. Each proof here is complete.
-/

namespace Math3.Solutions.F3

open Cardinal Ordinal Math3.Exercises.F3

/-- Solution of the exercise `exr:stl-read`. The three statements are `A ∩ B ⊆ A`, the cardinal
`2^ℵ₀` of the power set of `ℕ`, and Cantor's theorem. -/
@[book "exr:stl-read"]
theorem stlRead : StlRead :=
  ⟨fun _ _ _ => Set.inter_subset_left, by rw [mk_set, mk_nat], cantor⟩

/-- Solution of the exercise `exr:stl-names`: `cantor`, `Function.Embedding.schroeder_bernstein`,
`mul_eq_self` and `not_small_ordinal`. -/
@[book "exr:stl-names"]
theorem stlNames : StlNames :=
  ⟨cantor, fun _ _ _ _ hf hg => Function.Embedding.schroeder_bernstein hf hg,
    fun _ h => mul_eq_self h, not_small_ordinal.{0, 0}⟩

/-- Solution of the exercise `exr:stl-set-ops`. A member of an intersection is a pair of proofs, and
a member of a union is a proof of one side. -/
@[book "exr:stl-set-ops"]
theorem stlSetOps : StlSetOps := by
  rintro threes rfl
  exact ⟨⟨rfl, rfl⟩, fun h => absurd (show 4 % 3 = 0 from h.2) (by decide), Or.inr rfl⟩

/-- Solution of the exercise `exr:stl-card-bool`. `simp` knows the cardinal of a finite type, and
`finTwoEquiv` is an equivalence between `Fin 2` and `Bool`. -/
@[book "exr:stl-card-bool"]
theorem stlCardBool : StlCardBool :=
  ⟨by simp, mk_congr finTwoEquiv⟩

/-- Solution of the exercise `exr:stl-set-ext`. After `ext x`, `simp only` turns the memberships
into "and" and "or", and `tauto` proves the law of logic that remains. -/
@[book "exr:stl-set-ext"]
theorem stlSetExt : StlSetExt := by
  intro α A B C
  constructor
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_union]
    tauto
  · ext x
    simp

/-- Solution of the exercise `exr:stl-set-diff`. A proof of `x ∈ A \ B` is a pair of a proof of
`x ∈ A` and a proof of `x ∉ B`. -/
@[book "exr:stl-set-diff"]
theorem stlSetDiff : StlSetDiff := by
  intro α A B
  refine ⟨fun _ hx => hx.1, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
  tauto

/-- Solution of the exercise `exr:stl-card-fin`. `simp` uses `mk_fin` and the cardinal of a
product. -/
@[book "exr:stl-card-fin"]
theorem stlCardFin : StlCardFin :=
  ⟨fun n => by simp, by simp⟩

/-- Solution of the exercise `exr:stl-aleph0`. The second part has two proofs: the lemma
`aleph0_mul_aleph0`, and `mul_eq_self le_rfl`, part 1 of the milestone. -/
@[book "exr:stl-aleph0"]
theorem stlAleph0 : StlAleph0 :=
  ⟨aleph0_add_aleph0, aleph0_mul_aleph0⟩

/-- The second proof of `ℵ₀ · ℵ₀ = ℵ₀`, with part 1 of the milestone. -/
theorem aleph0_mul_aleph0' : (ℵ₀ * ℵ₀ : Cardinal.{0}) = ℵ₀ :=
  mul_eq_self le_rfl

/-- Solution of the exercise `exr:stl-card-set-nat`. After `rw [mk_set]`, the second goal is
`#ℕ < 2^#ℕ`, which is Cantor's theorem. -/
@[book "exr:stl-card-set-nat"]
theorem stlCardSetNat : StlCardSetNat :=
  ⟨by rw [mk_set, mk_nat], by rw [mk_set]; exact cantor _⟩

/-- The cofinality of `ℵ_{ω+ω}` is `ℵ₀`. -/
theorem cof_aleph_omega_add : (ℵ_ (ω + ω) : Cardinal.{0}).ord.cof = ℵ₀ := by
  rw [ord_aleph, cof_omega (isSuccLimit_add ω isSuccLimit_omega0), cof_add _ omega0_ne_zero,
    cof_omega0]

/-- Solution of the exercise `exr:stl-continuum-omega-omega`. The ordinal `ω + ω` is a limit, so
`cf ω_{ω+ω} = cf (ω + ω) = cf ω = ℵ₀`. Then `ℵ₀ < cf 2^ℵ₀` rules out `2^ℵ₀ = ℵ_{ω+ω}`. -/
@[book "exr:stl-continuum-omega-omega"]
theorem stlContinuumOmegaOmega : StlContinuumOmegaOmega := by
  refine ⟨cof_aleph_omega_add, fun h => ?_⟩
  have key := lt_cof_ord_power (a := ℵ₀) (b := 2) le_rfl Cardinal.one_lt_two
  rw [h, cof_aleph_omega_add] at key
  exact lt_irrefl _ key

/-- Each member of the set of `PSet.ofNat n` is in `ZFSet.omega`. -/
theorem mem_ofNat_mem_omega (n : ℕ) (z : ZFSet.{0}) (hz : z ∈ ZFSet.mk (PSet.ofNat n)) :
    z ∈ ZFSet.omega := by
  induction n generalizing z with
  | zero => exact absurd hz (ZFSet.notMem_empty z)
  | succ n ih =>
    have e : ZFSet.mk (PSet.ofNat (n + 1)) =
        insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n)) := rfl
    rw [e, ZFSet.mem_insert_iff] at hz
    rcases hz with rfl | hz
    · exact ⟨⟨n⟩, PSet.Equiv.rfl⟩
    · exact ih z hz

/-- Solution of the exercise `exr:stl-omega-transitive`. A member `y` of `ZFSet.omega` is
extensionally equal to some `PSet.ofNat n`, so a member `z` of `y` is a member of that set. -/
@[book "exr:stl-omega-transitive"]
theorem stlOmegaTransitive : StlOmegaTransitive := by
  refine ⟨mem_ofNat_mem_omega, ?_⟩
  intro y hy z hz
  induction y using Quotient.inductionOn with
  | h x =>
    obtain ⟨⟨n⟩, h⟩ := hy
    rw [ZFSet.mk_eq, ZFSet.sound h] at hz
    exact mem_ofNat_mem_omega n z hz

/-- Solution of the exercise `exr:stl-not-small`. An equivalence with a type of `Type 0` makes
`Ordinal.{0}` small, by `Small.mk'`, which contradicts `not_small_ordinal`. -/
@[book "exr:stl-not-small"]
theorem stlNotSmall : StlNotSmall := by
  refine ⟨not_small_ordinal.{0, 0}, ?_⟩
  rintro ⟨α, ⟨e⟩⟩
  exact not_small_ordinal.{0, 0} (Small.mk' e)

/-- Solution of the exercise `exr:stl-pset-equal`. By extensionality, a set is a member of the left
side exactly when it is equal to `∅`; `ZFSet.sound` and `ZFSet.exact` go between `=` and `≈`. -/
@[book "exr:stl-pset-equal"]
theorem stlPsetEqual : StlPsetEqual := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_singleton]
  induction z using Quotient.inductionOn with
  | h x =>
    rw [ZFSet.mk_eq, ZFSet.mk_mem_iff]
    constructor
    · rintro ⟨b, h⟩
      exact ZFSet.sound h
    · intro h
      exact ⟨true, ZFSet.exact h⟩

/-- Solution of the exercise `exr:stl-axioms`: Cantor's theorem. `#print axioms` lists `propext`,
`Classical.choice` and `Quot.sound` for it. -/
@[book "exr:stl-axioms"]
theorem stlAxioms : StlAxioms :=
  (cantor ℵ₀).ne'

/-- Solution of the exercise `exr:stl-ch-formal`. The definition unfolds to the statement. -/
@[book "exr:stl-ch-formal"]
theorem stlChFormal : StlChFormal :=
  Iff.rfl

end Math3.Solutions.F3
