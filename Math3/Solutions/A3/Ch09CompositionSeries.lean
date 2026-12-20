/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A3.Ch09CompositionSeries

/-!
# A3 Groups, Chapter 9: solutions

The solutions of the Lean exercises of Chapter 9 of A3 Groups, stated in
`Math3.Exercises.A3.Ch09CompositionSeries`. Each proof here is complete.
-/

namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

/-- Solution of the exercise `exr:jh-subgroup-series`. For `x ∈ H ∩ G_{i+1}` and
`g ∈ H ∩ G_i`, the conjugate `g x g⁻¹` is in `H`, and it is in `G_{i+1}` because `G_{i+1}` is
normal in `G_i`. -/
@[book "exr:jh-subgroup-series"]
theorem jhSubgroupSeries : JhSubgroupSeries := by
  intro G _ s H i
  constructor
  intro x hx g
  rw [Subgroup.mem_subgroupOf] at hx
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  obtain ⟨hxH, hxs⟩ := Subgroup.mem_inf.mp hx
  obtain ⟨hgH, hgs⟩ := Subgroup.mem_inf.mp g.2
  have hxi : (x : G) ∈ s.term i := (Subgroup.mem_inf.mp x.2).2
  have hn := (s.normal i).conj_mem ⟨x, hxi⟩ (Subgroup.mem_subgroupOf.mpr hxs) ⟨g, hgs⟩
  rw [Subgroup.mem_subgroupOf] at hn
  exact Subgroup.mem_inf.mpr ⟨H.mul_mem (H.mul_mem hgH hxH) (H.inv_mem hgH), by simpa using hn⟩

/-- Solution of the exercise `exr:jh-p-group-orders`. In the series `G_0 ⊇ ... ⊇ G_n` of normal
subgroups with `|G_i| = p^{n-i}`, the term `G_{n-k}` has order `p^k`. -/
@[book "exr:jh-p-group-orders"]
theorem jhPGroupOrders : JhPGroupOrders := by
  intro G _ _ p n _ h k hk
  obtain ⟨s, -, -, -, hsn, hsc⟩ := p_group_series h
  refine ⟨s (n - k), hsn _, ?_⟩
  rw [hsc _ (Nat.sub_le n k), Nat.sub_sub_self hk]

/-- Solution of the exercise `exr:jh-two-maximal`. The normal subgroup `NM` contains `M`, and it
is not `M`, since otherwise `N ⊆ M` and `N = M`. So `NM = G`, and the map `N → G/M` is onto with
kernel `M ∩ N`. -/
@[book "exr:jh-two-maximal"]
theorem jhTwoMaximal : JhTwoMaximal := by
  intro G _ M N _ _ hMN hM hN
  have hsup : N ⊔ M = ⊤ := by
    rcases hM.2 (N ⊔ M) inferInstance le_sup_right with h | h
    · exfalso
      have hNM : N ≤ M := le_sup_left.trans h.le
      rcases hN.2 M inferInstance hNM with h' | h'
      · exact hMN h'
      · exact hM.1 h'
    · exact h
  let f : N →* G ⧸ M := (QuotientGroup.mk' M).comp N.subtype
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : g ∈ N ⊔ M := by
      rw [hsup]
      exact Subgroup.mem_top g
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    refine ⟨⟨y, hy⟩, ?_⟩
    change ((y : G) : G ⧸ M) = ((y * z : G) : G ⧸ M)
    rw [QuotientGroup.eq]
    simpa using hz
  have hker : f.ker = M.subgroupOf N := by
    ext x
    simp [f, Subgroup.mem_subgroupOf]
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hker).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective (φ := f) hf)).symm⟩

end Math3.Solutions.A3
