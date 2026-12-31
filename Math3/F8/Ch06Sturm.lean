/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch06Closed
import Mathlib.Algebra.Polynomial.Sturm.Sequence
import Mathlib.Data.List.SignVariations

/-!
# F8 Chapter 6: Sturm's theorem

* The number `rcfmVariations l x` of changes of sign of a list of polynomials at `x`.
* A Sturm chain of two coprime polynomials keeps its number of changes at a point where the first
  polynomial is not `0`, `rcfm_variations_stable`. At a root of the first polynomial it goes down by
  one, `rcfm_variations_left` and `rcfm_variations_right`.
* Division of `p` and `p'` by their greatest common divisor, `rcfm_reduced`, and Sturm's theorem,
  `rcfm_sturm`.
-/

namespace Math3.F8

open Polynomial

universe u

section Signs

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The number of changes of sign in the values at `x` of the polynomials of a list, after the
values `0` are removed. -/
noncomputable def rcfmVariations (l : List K[X]) (x : K) : ℕ :=
  (l.map (eval x)).signVariations

theorem rcfm_sign_cases (σ τ : SignType) (h1 : σ ≠ 0) (h2 : τ ≠ 0) :
    (if τ = -σ then 0 else 1) + (if σ = τ then 0 else 1) = 1 := by
  revert σ τ
  decide

omit [IsStrictOrderedRing K] in
/-- Two elements with opposite signs give one change, whatever stands between them. -/
theorem rcfm_variations_opposite {s t r : K} (l : List K) (hs : s ≠ 0)
    (hr : SignType.sign r = -SignType.sign s) :
    (s :: t :: r :: l).signVariations = (r :: l).signVariations + 1 := by
  have h1 : SignType.sign s ≠ 0 := sign_ne_zero.2 hs
  have hr0 : r ≠ 0 := by
    refine sign_ne_zero.1 ?_
    rw [hr]
    revert h1
    generalize SignType.sign s = σ
    revert σ
    decide
  by_cases ht : t = 0
  · have h2 : SignType.sign s ≠ SignType.sign r := by
      rw [hr]
      revert h1
      generalize SignType.sign s = σ
      revert σ
      decide
    rw [ht, List.signVariations_cons_zero_cons,
      List.signVariations_cons_cons_of_ne_zero l hs hr0, ite_eq_right h2]
  · rw [List.signVariations_cons_cons_of_ne_zero (r :: l) hs ht,
      List.signVariations_cons_cons_of_ne_zero l ht hr0, hr, add_assoc,
      rcfm_sign_cases _ _ h1 (sign_ne_zero.2 ht)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rcfm_coprime_step {p q : K[X]} (h : IsCoprime p q) : IsCoprime q (-p % q) := by
  have h1 : -p % q = -p + q * (-(-p / q)) := by
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    ring
  rw [h1]
  exact IsCoprime.add_mul_left_right h.symm.neg_right _

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- At a root of `q` the next member of the chain has the value `-p(c)`. -/
theorem rcfm_eval_step {p q : K[X]} {c : K} (h : q.eval c = 0) :
    (-p % q).eval c = -p.eval c := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, eval_sub, eval_mul, h, zero_mul, sub_zero, eval_neg]

theorem rcfm_coprime_eval {p q : K[X]} (h : IsCoprime p q) {c : K} (hp : p.eval c = 0) :
    q.eval c ≠ 0 := by
  obtain ⟨A, B, h1⟩ := h
  intro h2
  have h3 := congrArg (eval c) h1
  rw [eval_add, eval_mul, eval_mul, hp, h2, mul_zero, mul_zero, add_zero, eval_one] at h3
  exact zero_ne_one h3

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rcfm_ne_zero_of_eval {p : K[X]} {c : K} (h : p.eval c ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact h eval_zero

/-- The number of changes is the same at `c` and at `x` if the first polynomial is not `0` at `c`
and each member that is not `0` at `c` has the same sign at `x`. -/
theorem rcfm_variations_stable {c x : K} : ∀ (n : ℕ) (p q : K[X]),
    (sturmSeq p q).length = n → IsCoprime p q → p.eval c ≠ 0 →
    (∀ s ∈ sturmSeq p q, s.eval c ≠ 0 →
      SignType.sign (s.eval x) = SignType.sign (s.eval c)) →
    rcfmVariations (sturmSeq p q) x = rcfmVariations (sturmSeq p q) c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p q hn hcop hpc hs
  have hp : p ≠ 0 := rcfm_ne_zero_of_eval hpc
  rw [sturmSeq_cons hp] at hn hs ⊢
  have hpx : SignType.sign (p.eval x) = SignType.sign (p.eval c) :=
    hs p List.mem_cons_self hpc
  have hpx0 : p.eval x ≠ 0 := by
    rw [← sign_ne_zero, hpx, sign_ne_zero]
    exact hpc
  by_cases hq : q = 0
  · rw [hq, sturmSeq_zero_left]
    simp only [rcfmVariations, List.map_cons, List.map_nil, List.signVariations_singleton]
  have hcop1 := rcfm_coprime_step hcop
  by_cases hqc : q.eval c = 0
  · have hrc : (-p % q).eval c = -p.eval c := rcfm_eval_step hqc
    have hrc0 : (-p % q).eval c ≠ 0 := by
      rw [hrc]
      exact neg_ne_zero.2 hpc
    have hr : -p % q ≠ 0 := rcfm_ne_zero_of_eval hrc0
    have hcop2 := rcfm_coprime_step hcop1
    rw [sturmSeq_cons hq] at hn hs ⊢
    have h1 := ih _ (by rw [← hn]; simp only [List.length_cons]; omega) (-p % q)
      (-q % (-p % q)) rfl hcop2 hrc0
      (fun s h => hs s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    have h2 : SignType.sign ((-p % q).eval x) = SignType.sign ((-p % q).eval c) :=
      hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_sturmSeq_self hr))) hrc0
    rw [sturmSeq_cons hr] at h1 ⊢
    simp only [rcfmVariations, List.map_cons] at h1 ⊢
    rw [rcfm_variations_opposite _ hpx0, rcfm_variations_opposite _ hpc, h1]
    · rw [hrc, Left.sign_neg]
    · rw [h2, hrc, Left.sign_neg, hpx]
  · have h1 := ih _ (by rw [← hn]; simp only [List.length_cons]; omega) q (-p % q) rfl hcop1 hqc
      (fun s h => hs s (List.mem_cons_of_mem _ h))
    have h2 : SignType.sign (q.eval x) = SignType.sign (q.eval c) :=
      hs _ (List.mem_cons_of_mem _ (mem_sturmSeq_self hq)) hqc
    have h3 : q.eval x ≠ 0 := by
      rw [← sign_ne_zero, h2, sign_ne_zero]
      exact hqc
    rw [sturmSeq_cons hq] at h1 ⊢
    simp only [rcfmVariations, List.map_cons] at h1 ⊢
    rw [List.signVariations_cons_cons_of_ne_zero _ hpx0 h3,
      List.signVariations_cons_cons_of_ne_zero _ hpc hqc, h1, h2, hpx]

/-- The number of changes near a root `c` of the first polynomial. -/
theorem rcfm_variations_root {p q : K[X]} (hp : p ≠ 0) (hcop : IsCoprime p q) {c x : K}
    (hpc : p.eval c = 0) (hpx : p.eval x ≠ 0)
    (hs : ∀ s ∈ sturmSeq p q, s.eval c ≠ 0 →
      SignType.sign (s.eval x) = SignType.sign (s.eval c)) :
    rcfmVariations (sturmSeq p q) x = rcfmVariations (sturmSeq p q) c +
      if SignType.sign (p.eval x) = SignType.sign (q.eval c) then 0 else 1 := by
  have hqc := rcfm_coprime_eval hcop hpc
  have hq : q ≠ 0 := rcfm_ne_zero_of_eval hqc
  rw [sturmSeq_cons hp] at hs ⊢
  have h1 := rcfm_variations_stable _ q (-p % q) rfl (rcfm_coprime_step hcop) hqc
    (fun s h => hs s (List.mem_cons_of_mem _ h))
  have h2 : SignType.sign (q.eval x) = SignType.sign (q.eval c) :=
    hs _ (List.mem_cons_of_mem _ (mem_sturmSeq_self hq)) hqc
  have h3 : q.eval x ≠ 0 := by
    rw [← sign_ne_zero, h2, sign_ne_zero]
    exact hqc
  rw [sturmSeq_cons hq] at h1 ⊢
  simp only [rcfmVariations, List.map_cons] at h1 ⊢
  rw [hpc, List.signVariations_zero_cons, List.signVariations_cons_cons_of_ne_zero _ hpx h3, h1, h2]

/-! ### Division by the greatest common divisor -/

/-- Division of `p` and `p'` by a greatest common divisor. -/
theorem rcfm_reduced (p q : K[X]) (hp : p ≠ 0) :
    ∃ g q₀ q₁ : K[X], g ≠ 0 ∧ p = g * q₀ ∧ q = g * q₁ ∧ IsCoprime q₀ q₁ := by
  classical
  obtain ⟨g, hg1, hg2, A, B, h⟩ : ∃ g, g ∣ p ∧ g ∣ q ∧ ∃ A B, g = p * A + q * B :=
    ⟨_, EuclideanDomain.gcd_dvd_left p q, EuclideanDomain.gcd_dvd_right p q, _, _,
      EuclideanDomain.gcd_eq_gcd_ab p q⟩
  obtain ⟨q₀, h0⟩ := hg1
  obtain ⟨q₁, h1⟩ := hg2
  have hg : g ≠ 0 := by
    rintro rfl
    exact hp (by rw [h0, zero_mul])
  refine ⟨g, q₀, q₁, hg, h0, h1, A, B, mul_left_cancel₀ hg ?_⟩
  linear_combination -h - A * h0 - B * h1

/-- The two facts about the quotients `q₀ = p / g` and `q₁ = p' / g` at a point `c`: at a root `c`
of `q₀ = (x - c)v` the value `q₁(c)` is a positive multiple of `v(c)`, and each root of `p` is a
root of `q₀`. -/
theorem rcfm_reduced_root {g q₀ q₁ : K[X]} (hg : g ≠ 0) (h : derivative (g * q₀) = g * q₁)
    (c : K) :
    (∀ v, q₀ = (X - C c) * v → ∃ k : ℕ, q₁.eval c = (k + 1) * v.eval c) ∧
    ((g * q₀).eval c = 0 → q₀.eval c = 0) := by
  obtain ⟨k, w, hw, hwc⟩ : ∃ (k : ℕ) (w : K[X]), g = (X - C c) ^ k * w ∧ w.eval c ≠ 0 := by
    obtain ⟨w, h1, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg c
    exact ⟨_, w, h1, fun h3 => h2 (dvd_iff_isRoot.2 h3)⟩
  subst hw
  have hX : (X - C c) ^ k ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero c)
  have hd : (X - C c) * derivative ((X - C c) ^ k * w) =
      (X - C c) ^ k * (C (k : K) * w + (X - C c) * derivative w) := by
    rw [derivative_mul, derivative_X_sub_C_pow]
    rcases k with _ | n
    · simp
    · rw [Nat.add_sub_cancel]
      ring
  rw [derivative_mul] at h
  constructor
  · intro v hv
    refine ⟨k, mul_left_cancel₀ hwc ?_⟩
    have h5 : derivative ((X - C c) * v) = v + (X - C c) * derivative v := by
      rw [derivative_mul, derivative_X_sub_C, one_mul]
    rw [hv, h5] at h
    have h1 : w * q₁ = (C (k : K) * w + (X - C c) * derivative w) * v +
        w * (v + (X - C c) * derivative v) := by
      refine mul_left_cancel₀ hX ?_
      linear_combination -h + v * hd
    have h2 := congrArg (eval c) h1
    simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at h2
    linear_combination h2
  · intro h1
    by_contra h2
    have h3 : (C (k : K) * w + (X - C c) * derivative w) * q₀ +
        (X - C c) * (w * derivative q₀) = (X - C c) * (w * q₁) := by
      refine mul_left_cancel₀ hX ?_
      linear_combination (X - C c) * h - q₀ * hd
    have h4 := congrArg (eval c) h3
    simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at h4
    have h5 : (k : K) = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right h2)).resolve_right hwc
    have h6 : k = 0 := Nat.cast_eq_zero.1 h5
    subst h6
    rw [pow_zero, one_mul, eval_mul] at h1
    exact (mul_ne_zero hwc h2) h1

/-- A common factor `g` does not change the number of changes at a point with `g(c) ≠ 0`. -/
theorem rcfm_variations_mul {g : K[X]} (hg : g ≠ 0) (p q : K[X]) {c : K} (hc : g.eval c ≠ 0) :
    rcfmVariations (sturmSeq (g * p) (g * q)) c = rcfmVariations (sturmSeq p q) c := by
  have h1 : ((sturmSeq p q).map (g * ·)).map (eval c) =
      ((sturmSeq p q).map (eval c)).map (fun x => g.eval c * x) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun s _ => eval_mul
  rw [rcfmVariations, sturmSeq_mul_left hg, h1]
  rcases lt_or_gt_of_ne hc with h2 | h2
  · exact List.signVariations_map_of_sign_eq_neg
      (fun x => by rw [sign_mul, sign_neg h2, neg_one_mul]) _
  · exact List.signVariations_map (fun x => by rw [sign_mul, sign_pos h2, one_mul]) _

end Signs

section Count

variable {R : Type u} [Field R] [IsRealClosed R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The condition on `p` and `q` at the roots of `p`. -/
def RcfmGoodPair (p q : R[X]) : Prop :=
  ∀ (c : R) (v : R[X]), p = (X - C c) * v → ∃ k : ℕ, q.eval c = (k + 1) * v.eval c

omit [IsRealClosed R] in
theorem RcfmGoodPair.sign {p q : R[X]} (h : RcfmGoodPair p q) {c : R} {v : R[X]}
    (hv : p = (X - C c) * v) : SignType.sign (q.eval c) = SignType.sign (v.eval c) := by
  obtain ⟨k, hk⟩ := h c v hv
  rw [hk, sign_mul, sign_pos (by positivity : (0 : R) < k + 1), one_mul]

/-- On the right of `c` the number of changes is the number at `c`. -/
theorem rcfm_variations_right {p q : R[X]} (hp : p ≠ 0) (hcop : IsCoprime p q)
    (hg : RcfmGoodPair p q) {c y : R} (hcy : c < y)
    (hno : ∀ s ∈ sturmSeq p q, ∀ t ∈ Set.Ioc c y, s.eval t ≠ 0) :
    rcfmVariations (sturmSeq p q) y = rcfmVariations (sturmSeq p q) c := by
  have hs : ∀ s ∈ sturmSeq p q, s.eval c ≠ 0 →
      SignType.sign (s.eval y) = SignType.sign (s.eval c) := by
    intro s h1 h2
    refine (rcfm_sign_eq s hcy.le fun t ht => ?_).symm
    rcases ht.1.eq_or_lt with h3 | h3
    · exact h3 ▸ h2
    · exact hno s h1 t ⟨h3, ht.2⟩
  by_cases hpc : p.eval c = 0
  · have hpy : p.eval y ≠ 0 := hno p (mem_sturmSeq_self hp) y ⟨hcy, le_rfl⟩
    rw [rcfm_variations_root hp hcop hpc hpy hs, ite_eq_left, add_zero]
    obtain ⟨v, hv⟩ := dvd_iff_isRoot.2 hpc
    have hvc : v.eval c ≠ 0 := by
      rw [← sign_ne_zero, ← hg.sign hv, sign_ne_zero]
      exact rcfm_coprime_eval hcop hpc
    rw [hg.sign hv]
    have h1 : SignType.sign (v.eval c) = SignType.sign (v.eval y) := by
      refine rcfm_sign_eq v hcy.le fun t ht => ?_
      rcases ht.1.eq_or_lt with h3 | h3
      · exact h3 ▸ hvc
      · intro h4
        refine hno p (mem_sturmSeq_self hp) t ⟨h3, ht.2⟩ ?_
        rw [hv, eval_mul, h4, mul_zero]
    rw [h1, hv, eval_mul, eval_sub, eval_X, eval_C, sign_mul, sign_pos (sub_pos.2 hcy), one_mul]
  · exact rcfm_variations_stable _ p q rfl hcop hpc hs

/-- On the left of `c` the number of changes is the number at `c`, plus one if `c` is a root of the
first polynomial. -/
theorem rcfm_variations_left {p q : R[X]} (hp : p ≠ 0) (hcop : IsCoprime p q)
    (hg : RcfmGoodPair p q) {c x : R} (hxc : x < c)
    (hno : ∀ s ∈ sturmSeq p q, ∀ t ∈ Set.Ico x c, s.eval t ≠ 0) :
    rcfmVariations (sturmSeq p q) x = rcfmVariations (sturmSeq p q) c +
      if p.eval c = 0 then 1 else 0 := by
  have hs : ∀ s ∈ sturmSeq p q, s.eval c ≠ 0 →
      SignType.sign (s.eval x) = SignType.sign (s.eval c) := by
    intro s h1 h2
    refine rcfm_sign_eq s hxc.le fun t ht => ?_
    rcases ht.2.eq_or_lt with h3 | h3
    · exact h3 ▸ h2
    · exact hno s h1 t ⟨ht.1, h3⟩
  by_cases hpc : p.eval c = 0
  · have hpx : p.eval x ≠ 0 := hno p (mem_sturmSeq_self hp) x ⟨le_rfl, hxc⟩
    rw [rcfm_variations_root hp hcop hpc hpx hs, ite_eq_left hpc, ite_eq_right]
    obtain ⟨v, hv⟩ := dvd_iff_isRoot.2 hpc
    have hvc : v.eval c ≠ 0 := by
      rw [← sign_ne_zero, ← hg.sign hv, sign_ne_zero]
      exact rcfm_coprime_eval hcop hpc
    rw [hg.sign hv]
    have h1 : SignType.sign (v.eval x) = SignType.sign (v.eval c) := by
      refine rcfm_sign_eq v hxc.le fun t ht => ?_
      rcases ht.2.eq_or_lt with h3 | h3
      · exact h3 ▸ hvc
      · intro h4
        refine hno p (mem_sturmSeq_self hp) t ⟨ht.1, h3⟩ ?_
        rw [hv, eval_mul, h4, mul_zero]
    have h2 : SignType.sign (p.eval x) = -SignType.sign (v.eval c) := by
      rw [hv, eval_mul, eval_sub, eval_X, eval_C, sign_mul, sign_neg (sub_neg.2 hxc), h1,
        neg_one_mul]
    rw [h2]
    have h3 := sign_ne_zero.2 hvc
    revert h3
    generalize SignType.sign (v.eval c) = σ
    revert σ
    decide
  · rw [ite_eq_right hpc, add_zero]
    exact rcfm_variations_stable _ p q rfl hcop hpc hs

/-- The number of changes goes down by one at each root of the first polynomial. -/
theorem rcfm_variations_count {p q : R[X]} (hp : p ≠ 0) (hcop : IsCoprime p q)
    (hg : RcfmGoodPair p q) : ∀ (n : ℕ) (a b : R), a < b →
    ((sturmSeq p q).prod.roots.toFinset.filter fun r => a < r ∧ r < b).card = n →
    rcfmVariations (sturmSeq p q) a = rcfmVariations (sturmSeq p q) b +
      (p.roots.toFinset.filter fun r => a < r ∧ r ≤ b).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hab hn
  by_cases hno : ∃ c ∈ Set.Ioo a b, ∃ s ∈ sturmSeq p q, s.eval c = 0
  · obtain ⟨c, hc, s, hs, hsc⟩ := hno
    have h0 : (sturmSeq p q).prod ≠ 0 := List.prod_ne_zero (zero_notMem_sturmSeq p q)
    have hcm : c ∈ (sturmSeq p q).prod.roots.toFinset.filter fun r => a < r ∧ r < b := by
      rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots h0]
      exact ⟨IsRoot.dvd hsc (List.dvd_prod hs), hc.1, hc.2⟩
    have h1 : ((sturmSeq p q).prod.roots.toFinset.filter fun r => a < r ∧ r < c).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun r hr => ?_).2 ⟨c, hcm, ?_⟩)
      · rw [Finset.mem_filter] at hr ⊢
        exact ⟨hr.1, hr.2.1, hr.2.2.trans hc.2⟩
      · intro h
        exact lt_irrefl c (Finset.mem_filter.1 h).2.2
    have h2 : ((sturmSeq p q).prod.roots.toFinset.filter fun r => c < r ∧ r < b).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun r hr => ?_).2 ⟨c, hcm, ?_⟩)
      · rw [Finset.mem_filter] at hr ⊢
        exact ⟨hr.1, hc.1.trans hr.2.1, hr.2.2⟩
      · intro h
        exact lt_irrefl c (Finset.mem_filter.1 h).2.1
    rw [ih _ h1 a c hc.1 rfl, ih _ h2 c b hc.2 rfl, add_assoc, add_comm (Finset.card _)]
    congr 1
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext r
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩)
        · exact ⟨h, h3, h4.trans hc.2.le⟩
        · exact ⟨h, hc.1.trans h3, h4⟩
      · rintro ⟨h, h3, h4⟩
        rcases le_or_gt r c with h5 | h5
        · exact Or.inl ⟨h, h3, h5⟩
        · exact Or.inr ⟨h, h5, h4⟩
    · rw [Finset.disjoint_left]
      intro r h3 h4
      exact absurd (Finset.mem_filter.1 h3).2.2 (not_le.2 (Finset.mem_filter.1 h4).2.1)
  · push Not at hno
    obtain ⟨m, ham, hmb⟩ := exists_between hab
    have h1 := rcfm_variations_right hp hcop hg ham fun s hs t ht =>
      hno t ⟨ht.1, ht.2.trans_lt hmb⟩ s hs
    have h2 := rcfm_variations_left hp hcop hg hmb fun s hs t ht =>
      hno t ⟨ham.trans_le ht.1, ht.2⟩ s hs
    rw [← h1, h2]
    congr 1
    have h3 : ∀ r, r ∈ (p.roots.toFinset.filter fun r => a < r ∧ r ≤ b) ↔
        r = b ∧ p.eval b = 0 := by
      intro r
      rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp]
      constructor
      · rintro ⟨h4, h5, h6⟩
        rcases h6.eq_or_lt with h7 | h7
        · exact ⟨h7, h7 ▸ h4⟩
        · exact absurd h4 (hno r ⟨h5, h7⟩ p (mem_sturmSeq_self hp))
      · rintro ⟨rfl, h4⟩
        exact ⟨h4, hab, le_rfl⟩
    split_ifs with h4
    · have h5 : (p.roots.toFinset.filter fun r => a < r ∧ r ≤ b) = {b} := by
        ext r
        rw [h3, Finset.mem_singleton]
        exact and_iff_left h4
      rw [h5, Finset.card_singleton]
    · have h5 : (p.roots.toFinset.filter fun r => a < r ∧ r ≤ b) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun r hr => h4 ((h3 r).1 hr).2
      rw [h5, Finset.card_empty]

/-- The *Sturm chain* of `p`: `p₀ = p`, `p₁ = p'`, and `pᵢ₊₁` is the negative of the remainder of
`pᵢ₋₁` divided by `pᵢ`. The list ends with its last member that is not `0`. -/
noncomputable def rcfmSturmChain {K : Type u} [Field K] [DecidableEq K] (p : K[X]) : List K[X] :=
  sturmSeq p (derivative p)

/-- **Sturm's theorem.** "Let `R` be a real closed field, let `p ∈ R[x]` have degree `≥ 1`, and let
`a < b` in `R` with `p(a) ≠ 0` and `p(b) ≠ 0`. Then the number of different roots of `p` in the
interval `(a, b)` is `V(a) - V(b)`."

In Lean: `V(a)` is `rcfmVariations (rcfmSturmChain p) a`. The equation is one between integers. -/
@[book "thm:rcfm-sturm"]
theorem rcfm_sturm (p : R[X]) (hn : 1 ≤ p.natDegree) {a b : R} (hab : a < b)
    (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0) :
    ({r : R | r ∈ Set.Ioo a b ∧ p.eval r = 0}.ncard : ℤ) =
      rcfmVariations (rcfmSturmChain p) a - rcfmVariations (rcfmSturmChain p) b := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hn
  obtain ⟨g, q₀, q₁, hg, h0, h1, hcop⟩ := rcfm_reduced p (derivative p) hp
  have hq : q₀ ≠ 0 := by
    rintro rfl
    exact hp (by rw [h0, mul_zero])
  have hd : derivative (g * q₀) = g * q₁ := by rw [← h0, h1]
  have hgood : RcfmGoodPair q₀ q₁ := fun c v hv => (rcfm_reduced_root hg hd c).1 v hv
  have hV : ∀ c : R, p.eval c ≠ 0 →
      rcfmVariations (rcfmSturmChain p) c = rcfmVariations (sturmSeq q₀ q₁) c := by
    intro c hc
    have h2 : g.eval c ≠ 0 := by
      intro h3
      exact hc (by rw [h0, eval_mul, h3, zero_mul])
    rw [rcfmSturmChain, h1, h0]
    exact rcfm_variations_mul hg q₀ q₁ h2
  have h3 := rcfm_variations_count hq hcop hgood _ a b hab rfl
  have h4 : {r : R | r ∈ Set.Ioo a b ∧ p.eval r = 0} =
      ↑(q₀.roots.toFinset.filter fun r => a < r ∧ r ≤ b) := by
    ext r
    rw [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hq]
    constructor
    · rintro ⟨h5, h6⟩
      exact ⟨(rcfm_reduced_root hg hd r).2 (h0 ▸ h6), h5.1, h5.2.le⟩
    · rintro ⟨h5, h6, h7⟩
      have h8 : p.eval r = 0 := by
        have h9 : q₀.eval r = 0 := h5
        rw [h0, eval_mul, h9, mul_zero]
      exact ⟨⟨h6, lt_of_le_of_ne h7 fun h9 => hb (h9 ▸ h8)⟩, h8⟩
  rw [h4, Set.ncard_coe_finset, hV a ha, hV b hb, h3]
  push_cast
  ring

end Count

end Math3.F8
