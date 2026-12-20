/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A3.Ch10SolvableNilpotent

/-!
# A3 Groups, Chapter 10: solutions

The solutions of the Lean exercises of Chapter 10 of A3 Groups, stated in
`Math3.Exercises.A3.Ch10SolvableNilpotent`. Each proof here is complete.
-/

namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

/-- Solution of the exercise `exr:solv-abelian-class`. Class at most 1 means `Z_1 = Z(G) = G`,
which says that `G` is abelian. Class 0 means `Z_0 = {e} = G`. -/
@[book "exr:solv-abelian-class"]
theorem solvAbelianClass : SolvAbelianClass := by
  intro G _ _
  refine ⟨Group.IsNilpotent.nilpotencyClass_le_one_iff.trans
    ⟨fun h a b => h.is_comm.comm a b, fun h => ⟨⟨h⟩⟩⟩, Group.nilpotencyClass_zero_iff_subsingleton⟩

/-- Solution of the exercise `exr:solv-maximal-normal`. Normalizers grow, so `N_G(M) ≠ M`, and
then `N_G(M) = G` because `M` is maximal. A nilpotent group has a maximal subgroup only of prime
index, and the index of `M` is the order of `G/M`. -/
@[book "exr:solv-maximal-normal"]
theorem solvMaximalNormal : SolvMaximalNormal := by
  intro G _ _ _ M hM
  refine ⟨Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM, ?_⟩
  rw [← Subgroup.index_eq_card]
  exact (Subgroup.isCoatom_iff_index_prime M).mp hM

/-- Solution of the exercise `exr:solv-every-order`. The group `G` is the product of its Sylow
subgroups, and each Sylow subgroup, a `p`-group, has a normal subgroup of each order `p^k`. The
product of these subgroups has order `d`. -/
@[book "exr:solv-every-order"]
theorem solvEveryOrder : SolvEveryOrder := by
  intro G _ _ _ d hd
  obtain ⟨H, hH, -⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hd
  exact ⟨H, hH⟩

end Math3.Solutions.A3
