/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Math3.Exercises.A3.Ch03HomomorphismsQuotients

/-!
# A3 Groups, Chapter 3: solutions

The solutions of the Lean exercises of Chapter 3 of A3 Groups, stated in
`Math3.Exercises.A3.Ch03HomomorphismsQuotients`. Each proof here is complete.
-/

namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

/-- Solution of the exercise `exr:hom-center-cyclic-quotient`. If `|G| = 8` and `|Z(G)| = 4`,
then `G/Z(G)` has order 2, so it is cyclic. Then `G` is abelian and `Z(G) = G`, which has
8 elements, not 4. -/
@[book "exr:hom-center-cyclic-quotient"]
theorem homCenterCyclicQuotient : HomCenterCyclicQuotient := by
  have h1 : ∀ (G : Type) [Group G], IsCyclic (G ⧸ Subgroup.center G) → IsAbelian G :=
    fun G _ _ a b => (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm a b
  refine ⟨h1, fun G _ h8 h4 => ?_⟩
  have hq : Nat.card (G ⧸ Subgroup.center G) = 2 := by
    have := (Subgroup.center G).card_eq_card_quotient_mul_card_subgroup
    rw [h8, h4] at this
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hab := h1 G (isCyclic_of_prime_card hq)
  have htop : Subgroup.center G = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rw [Subgroup.mem_center_iff]
    exact fun g => hab g z
  rw [htop, Subgroup.card_top, h8] at h4
  omega

/-- Solution of the exercise `exr:hom-inner-center`. The kernel of `g ↦ c_g` is the center, so
the first isomorphism theorem gives `G/Z(G) ≅ Inn(G)`. -/
@[book "exr:hom-inner-center"]
theorem homInnerCenter : HomInnerCenter := by
  intro G _
  have hker : (MulAut.conj : G →* MulAut G).ker = Subgroup.center G := by
    ext z
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff, DFunLike.ext_iff]
    refine forall_congr' fun g => ?_
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul, eq_comm]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivRange MulAut.conj)⟩

/-- Solution of the exercise `exr:hom-second-proof`, by the theorem
`Math3.A3.second_isomorphism`. -/
@[book "exr:hom-second-proof"]
theorem homSecondProof : HomSecondProof := fun _ _ H N _ =>
  ⟨(second_isomorphism H N).1, (second_isomorphism H N).2.2.2⟩

/-- Solution of the exercise `exr:hom-aut-cyclic-proof`, by the theorem `Math3.A3.aut_cyclic`. -/
@[book "exr:hom-aut-cyclic-proof"]
theorem homAutCyclicProof : HomAutCyclicProof :=
  aut_cyclic

end Math3.Solutions.A3
