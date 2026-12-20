/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Math3.Exercises.A3.Ch05Sylow

/-!
# A3 Groups, Chapter 5: solutions

The solutions of the Lean exercises of Chapter 5 of A3 Groups, stated in
`Math3.Exercises.A3.Ch05Sylow`. Each proof here is complete.
-/

namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

/-- Solution of the exercise `exr:syl-order-45`. By the third Sylow theorem, `n_3` divides 5 and
`n_3 ≡ 1 (mod 3)`, so `n_3 = 1`. Also `n_5` divides 9 and `n_5 ≡ 1 (mod 5)`, so `n_5 = 1`. -/
@[book "exr:syl-order-45"]
theorem sylOrder45 : SylOrder45 := by
  intro G _ hG
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 G))
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 5 G))
  obtain ⟨_, hP2, hP3⟩ := sylow_third (k := 2) (m := 5) (hG.trans (by norm_num)) (by norm_num) P
  obtain ⟨_, hQ2, hQ3⟩ := sylow_third (k := 1) (m := 3 ^ 2) (hG.trans (by norm_num)) (by norm_num) Q
  constructor
  · rcases (Nat.dvd_prime (by norm_num)).mp hP2 with h | h
    · exact h
    · rw [h] at hP3
      exact absurd hP3 (by decide)
  · obtain ⟨i, hi, h⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hQ2
    rw [h] at hQ3 ⊢
    interval_cases i
    · rfl
    · exact absurd hQ3 (by decide)
    · exact absurd hQ3 (by decide)

/-- Solution of the exercise `exr:syl-pq-examples`. The orders are `3 · 5`, `3 · 11` and `5 · 7`,
and `3 ∤ 4`, `3 ∤ 10` and `5 ∤ 6`, so `Math3.A3.order_pq_cyclic` applies. -/
@[book "exr:syl-pq-examples"]
theorem sylPqExamples : SylPqExamples := by
  intro G _ hG
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rcases hG with h | h | h
  · exact order_pq_cyclic (p := 3) (q := 5) (by norm_num) (by norm_num) (h.trans (by norm_num))
  · exact order_pq_cyclic (p := 3) (q := 11) (by norm_num) (by norm_num) (h.trans (by norm_num))
  · exact order_pq_cyclic (p := 5) (q := 7) (by norm_num) (by norm_num) (h.trans (by norm_num))

/-- Solution of the exercise `exr:syl-normalizer-overgroup`. Let `K = N_G(H)`. Then `H` is normal
in `K` and `P` is a Sylow subgroup of `H`, so the Frattini argument gives `K = N_K(P) H`. Since
`N_K(P) ⊆ N_G(P) ⊆ H`, this is `K = H`. -/
@[book "exr:syl-normalizer-overgroup"]
theorem sylNormalizerOvergroup : SylNormalizerOvergroup := by
  intro G _ _ p _ P H hH
  have hHK : H ≤ Subgroup.normalizer (H : Set G) := Subgroup.le_normalizer
  have hPH : (P : Subgroup G) ≤ H := Subgroup.le_normalizer.trans hH
  have hPK : (P : Subgroup G) ≤ Subgroup.normalizer (H : Set G) := hPH.trans hHK
  have hQ : ((P.subtype hPK : Sylow p _) : Subgroup _) ≤
      H.subgroupOf (Subgroup.normalizer (H : Set G)) := fun x hx => hPH hx
  have h : Subgroup.normalizer
      (((P : Subgroup G).subgroupOf (Subgroup.normalizer (H : Set G)) : Subgroup _) : Set _) ⊔
        H.subgroupOf (Subgroup.normalizer (H : Set G)) = ⊤ :=
    Sylow.normalizer_sup_eq_top' (P.subtype hPK) hQ
  have hle : (Subgroup.normalizer ((P : Subgroup G) : Set G)).subgroupOf
      (Subgroup.normalizer (H : Set G)) ≤ H.subgroupOf (Subgroup.normalizer (H : Set G)) :=
    fun x hx => hH hx
  rw [← Subgroup.subgroupOf_normalizer_eq hPK, sup_eq_right.mpr hle] at h
  exact le_antisymm (Subgroup.subgroupOf_eq_top.mp h) hHK

/-- Solution of the exercise `exr:syl-p-subgroup-normalizer`. In Mathlib,
`IsPGroup.inf_normalizer_sylow` says that `Q ∩ N_G(P) = Q ∩ P`. -/
@[book "exr:syl-p-subgroup-normalizer"]
theorem sylPSubgroupNormalizer : SylPSubgroupNormalizer := by
  intro G _ p P Q hQ hle
  have h : Q ⊓ Subgroup.normalizer ((P : Subgroup G) : Set G) = Q ⊓ P :=
    hQ.inf_normalizer_sylow P
  rw [inf_eq_left.mpr hle] at h
  exact h.le.trans inf_le_right

end Math3.Solutions.A3
