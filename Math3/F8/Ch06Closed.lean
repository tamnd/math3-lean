/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch06Orderable
import Math3.F8.Ch06RootBound
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.TFAE

/-!
# F8 Chapter 6: real closed fields

* Real closed fields, `RcfmRealClosed`.
* The four equivalent conditions, `rcfm_equivalents`. The second one is the class `IsRealClosed` of
  Mathlib, and the later modules use this class, see `rcfm_realClosed_iff`.
* The one order of a real closed field and the intermediate values, `rcfm_intermediate`.

Inside of the proofs `R(i)` is `QuadraticAlgebra R (-1) 0`, whose elements are the pairs `(u, v)`
for `u + vi`. In the statement it is `R[x]/(x² + 1)`, as in the book.
-/

namespace Math3.F8

open Polynomial Module

universe u v

/-- **Real closed field.** "A field `R` is **real closed** if it is formally real and no algebraic
extension `L ≠ R` of `R` is formally real."

In Lean: an algebraic extension is a field `L` with an algebraic map from `R`, and `L = R` says that
the map is onto. The extensions `L` are in the universe of `R`. This is no restriction, see
`rcfm_surjective_of_formallyReal`. -/
@[book "def:rcfm-real-closed"]
def RcfmRealClosed (R : Type u) [Field R] : Prop :=
  RcfmFormallyReal R ∧ ∀ (L : Type u) [Field L] [Algebra R L] [Algebra.IsAlgebraic R L],
    RcfmFormallyReal L → Function.Surjective (algebraMap R L)

/-! ### From condition 1 to condition 2 -/

section OneTwo

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- In a real closed field each element `≥ 0` of an order is a square. -/
theorem RcfmRealClosed.isSquare (h : RcfmRealClosed R) {a : R} (ha : 0 ≤ a) : IsSquare a := by
  by_contra hs
  have : Fact (¬ IsSquare a) := ⟨hs⟩
  have fr : RcfmFormallyReal (QuadraticAlgebra R a 0) := by
    intro h1
    have h2 : ∀ z : QuadraticAlgebra R a 0, IsSumSq z → 0 ≤ z.re := by
      intro z hz
      induction hz with
      | zero => exact le_refl (0 : R)
      | sq_add x _ ih =>
        rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul]
        have h3 := mul_self_nonneg x.re
        have h4 := mul_nonneg ha (mul_self_nonneg x.im)
        rw [← mul_assoc] at h4
        linarith
    have h3 : (0 : R) ≤ -1 := h2 _ h1
    linarith
  obtain ⟨r, hr⟩ := h.2 (QuadraticAlgebra R a 0) fr QuadraticAlgebra.omega
  have h4 : (0 : R) = 1 := congrArg QuadraticAlgebra.im hr
  exact zero_ne_one h4

/-- In a real closed field each polynomial of odd degree has a root. -/
theorem RcfmRealClosed.exists_root (h : RcfmRealClosed R) (n : ℕ) :
    ∀ f : R[X], f.natDegree = n → Odd n → ∃ c, f.IsRoot c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf hn
    by_contra hno
    push Not at hno
    have f0 : f ≠ 0 := by
      rintro rfl
      rw [natDegree_zero] at hf
      rw [← hf] at hn
      exact absurd hn (by decide)
    have side : ∀ a b : R[X], f = a * b → b ≠ 0 → a.natDegree + b.natDegree = n →
        Odd a.natDegree → IsUnit b := by
      intro a b e hb h1 h2
      by_cases h3 : b.natDegree = 0
      · obtain ⟨x, rfl⟩ := natDegree_eq_zero.1 h3
        exact isUnit_C.2 (isUnit_iff_ne_zero.2 fun h4 => hb (by rw [h4, C_0]))
      · obtain ⟨c, hc⟩ := ih a.natDegree (by omega) a rfl h2
        refine absurd ?_ (hno c)
        rw [e]
        exact root_mul_right_of_isRoot _ hc
    have irr : Irreducible f := by
      refine irreducible_iff.2 ⟨fun hu => ?_, fun g k e => ?_⟩
      · rw [← hf, natDegree_eq_zero_of_isUnit hu] at hn
        exact absurd hn (by decide)
      · have g0 : g ≠ 0 := by
          rintro rfl
          exact f0 (by rw [e, zero_mul])
        have k0 : k ≠ 0 := by
          rintro rfl
          exact f0 (by rw [e, mul_zero])
        have e1 : g.natDegree + k.natDegree = n := by rw [← natDegree_mul g0 k0, ← e, hf]
        rcases Nat.even_or_odd g.natDegree with h1 | h1
        · have h2 : Odd k.natDegree := by
            rw [Nat.odd_iff] at hn ⊢
            rw [Nat.even_iff] at h1
            omega
          exact Or.inl (side k g (by rw [e, mul_comm]) g0 (by omega) h2)
        · exact Or.inr (side g k e k0 e1 h1)
    have : Fact (Irreducible f) := ⟨irr⟩
    have : Module.Finite R (AdjoinRoot f) := (AdjoinRoot.powerBasis f0).finite
    have nfr : ¬ RcfmFormallyReal (AdjoinRoot f) := fun h1 => by
      obtain ⟨c, hc⟩ := h.2 (AdjoinRoot f) h1 (AdjoinRoot.root f)
      refine hno c ?_
      have h2 : aeval (AdjoinRoot.root f) f = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      rw [← hc, aeval_algebraMap_apply_eq_algebraMap_eval] at h2
      exact (map_eq_zero _).1 h2
    have sq : IsSumSq (-1 : AdjoinRoot f) := not_not.1 nfr
    have nice : ∀ z : AdjoinRoot f, IsSumSq z → ∃ H : R[X], AdjoinRoot.mk f H = z ∧
        H.natDegree ≤ 2 * (n - 1) ∧ ∀ c, 0 ≤ H.eval c := by
      intro z hz
      induction hz with
      | zero => exact ⟨0, map_zero _, by simp, fun c => by simp⟩
      | sq_add x _ ih2 =>
        obtain ⟨H, h1, h2, h3⟩ := ih2
        obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
        have e : AdjoinRoot.mk f (g % f) = AdjoinRoot.mk f g :=
          AdjoinRoot.mk_eq_mk.2
            ⟨-(g / f), by linear_combination EuclideanDomain.div_add_mod g f⟩
        refine ⟨g % f * (g % f) + H, ?_, ?_, fun c => ?_⟩
        · rw [map_add, map_mul, e, h1]
        · have h4 : (g % f).natDegree < f.natDegree :=
            natDegree_mod_lt g (by rw [hf]; exact hn.pos.ne')
          have h5 : (g % f * (g % f)).natDegree ≤ _ := natDegree_mul_le
          exact (natDegree_add_le _ _).trans (max_le (by omega) h2)
        · rw [eval_add, eval_mul]
          exact add_nonneg (mul_self_nonneg _) (h3 c)
    obtain ⟨H, h1, h2, h3⟩ := nice _ sq
    obtain ⟨k, hk⟩ : f ∣ H + C 1 := AdjoinRoot.mk_eq_zero.1 (by
      rw [map_add, h1, C_1, map_one, neg_add_cancel])
    have h5 : ∀ c, 0 < (H + C 1).eval c := fun c => by
      rw [eval_add, eval_C]
      exact add_pos_of_nonneg_of_pos (h3 c) one_pos
    have h6 := rcfm_even_of_pos h5
    have k0 : k ≠ 0 := by
      rintro rfl
      have h7 := h5 0
      rw [hk, mul_zero, eval_zero] at h7
      exact lt_irrefl _ h7
    have d1 : (H + C 1).natDegree = n + k.natDegree := by rw [hk, natDegree_mul f0 k0, hf]
    have d2 : (H + C 1).natDegree ≤ 2 * (n - 1) := by
      rw [natDegree_add_C]
      exact h2
    have hn1 := hn.pos
    have h8 : Odd k.natDegree := by
      rw [Nat.even_iff] at h6
      rw [Nat.odd_iff] at hn ⊢
      omega
    obtain ⟨c, hc⟩ := ih k.natDegree (by omega) k rfl h8
    have h9 := h5 c
    have h10 : k.eval c = 0 := hc
    rw [hk, eval_mul, h10, mul_zero] at h9
    exact lt_irrefl _ h9

end OneTwo

/-- A real closed field satisfies condition 2, the class `IsRealClosed` of Mathlib. -/
theorem RcfmRealClosed.isRealClosed {R : Type u} [Field R] (h : RcfmRealClosed R) :
    IsRealClosed R := by
  obtain ⟨o, ho⟩ := (rcfm_orderable R).2 h.1
  exact IsRealClosed.of_linearOrderedField (fun h1 => h.isSquare h1)
    (fun hf => h.exists_root _ _ rfl hf)

/-! ### From condition 2 to condition 3 -/

section TwoThree

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- Each element of `R(i)` has a square root. -/
theorem rcfm_sqrt (z : QuadraticAlgebra R (-1) 0) : IsSquare z := by
  obtain ⟨r₀, hr₀⟩ := IsRealClosed.nonneg_iff_isSquare.1
    (add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im))
  obtain ⟨r, r0, hr⟩ : ∃ r : R, 0 ≤ r ∧ z.re * z.re + z.im * z.im = r * r :=
    ⟨|r₀|, abs_nonneg _, by rw [abs_mul_abs_self]; exact hr₀⟩
  have h1 : z.re ≤ r := by
    by_contra h
    push Not at h
    nlinarith [mul_self_nonneg z.im]
  have h2 : -r ≤ z.re := by
    by_contra h
    push Not at h
    nlinarith [mul_self_nonneg z.im]
  obtain ⟨x, hx⟩ := IsRealClosed.nonneg_iff_isSquare.1
    (show 0 ≤ (r + z.re) / 2 by linarith)
  obtain ⟨y, hy⟩ := IsRealClosed.nonneg_iff_isSquare.1
    (show 0 ≤ (r - z.re) / 2 by linarith)
  have h3 : 2 * x * y * (2 * x * y) = z.im * z.im := by
    have h4 : 2 * x * y * (2 * x * y) = 4 * (x * x) * (y * y) := by ring
    rw [h4, ← hx, ← hy]
    linear_combination -hr
  rcases mul_self_eq_mul_self_iff.1 h3 with h4 | h4
  · refine ⟨⟨x, y⟩, QuadraticAlgebra.ext ?_ ?_⟩
    · change z.re = x * x + -1 * y * y
      linear_combination hx - hy
    · change z.im = x * y + y * x + 0 * y * y
      linear_combination -h4
  · refine ⟨⟨x, -y⟩, QuadraticAlgebra.ext ?_ ?_⟩
    · change z.re = x * x + -1 * -y * -y
      linear_combination hx - hy
    · change z.im = x * -y + -y * x + 0 * -y * -y
      linear_combination h4

/-- A finite extension of odd degree of a real closed field is trivial. -/
theorem rcfm_finrank_odd (F : Type v) [Field F] [Algebra R F] [FiniteDimensional R F]
    (h : Odd (finrank R F)) : finrank R F = 1 := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element R F
  have hi : IsIntegral R α := IsIntegral.of_finite R α
  have e : (minpoly R α).natDegree = finrank R F := by
    rw [← IntermediateField.adjoin.finrank hi, hα, IntermediateField.finrank_top']
  obtain ⟨c, hc⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := minpoly R α)
    (by rw [e]; exact h)
  rw [← e]
  exact natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root (minpoly.irreducible hi) hc)

open IntermediateField in
/-- The degree of a finite extension of a real closed field is a power of `2`. -/
theorem rcfm_finrank_pow (E : Type v) [Field E] [Algebra R E] [FiniteDimensional R E] :
    ∃ n : ℕ, finrank R E = 2 ^ n := by
  have : Algebra.IsAlgebraic R (AlgebraicClosure E) := Algebra.IsAlgebraic.trans R E _
  have : IsAlgClosure R (AlgebraicClosure E) := ⟨inferInstance, inferInstance⟩
  have : Normal R (AlgebraicClosure E) := IsAlgClosure.normal R _
  have : IsGalois R (normalClosure R E (AlgebraicClosure E)) := ⟨⟩
  obtain ⟨Q, hQ, n, hn⟩ : ∃ Q : Subgroup Gal(normalClosure R E (AlgebraicClosure E)/R),
      Odd Q.index ∧ ∃ n : ℕ, Nat.card Q = 2 ^ n := by
    obtain ⟨P⟩ : Nonempty (Sylow 2 Gal(normalClosure R E (AlgebraicClosure E)/R)) :=
      inferInstance
    exact ⟨P.toSubgroup, Nat.not_even_iff_odd.1 fun h => P.not_dvd_index h.two_dvd,
      IsPGroup.iff_card.1 P.isPGroup⟩
  have h0 : finrank R (IntermediateField.fixedField Q) = Q.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField]
  have h1 : Odd (finrank R (IntermediateField.fixedField Q)) := h0 ▸ hQ
  have h2 := rcfm_finrank_odd _ h1
  rw [h0, Subgroup.index_eq_one] at h2
  have h3 : finrank R (normalClosure R E (AlgebraicClosure E)) = 2 ^ n := by
    rw [← IsGalois.card_aut_eq_finrank, ← hn, h2, Subgroup.card_top]
  have h4 : finrank R E ∣ 2 ^ n :=
    h3 ▸ Dvd.intro _ (finrank_mul_finrank R E (normalClosure R E (AlgebraicClosure E)))
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h4
  exact ⟨m, hm⟩

variable [Fact (¬ IsSquare (-1 : R))]

/-- Each polynomial of degree `2` over `R(i)` has a root. -/
theorem rcfm_quadratic (q : (QuadraticAlgebra R (-1) 0)[X]) (hq : q.natDegree = 2) :
    ∃ c, q.IsRoot c := by
  obtain ⟨s, hs⟩ := rcfm_sqrt (discrim (q.coeff 2) (q.coeff 1) (q.coeff 0))
  have q0 : q ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hq
    omega
  have h2 : q.coeff 2 ≠ 0 := by
    rw [← hq]
    exact leadingCoeff_ne_zero.2 q0
  obtain ⟨x, hx⟩ := exists_quadratic_eq_zero h2 ⟨s, hs⟩
  refine ⟨x, ?_⟩
  rw [IsRoot, eval_eq_sum_range, hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linear_combination hx

/-- The field `R(i)` of a real closed field `R` is algebraically closed. -/
theorem rcfm_algClosed : IsAlgClosed (QuadraticAlgebra R (-1) 0) := by
  refine IsAlgClosed.of_exists_root _ fun p hp irr => ?_
  have : FiniteDimensional R p.SplittingField :=
    Module.Finite.trans (QuadraticAlgebra R (-1) 0) _
  have : IsGalois (QuadraticAlgebra R (-1) 0) p.SplittingField :=
    IsGalois.of_separable_splitting_field (p := p) irr.separable
  obtain ⟨n, hn⟩ := rcfm_finrank_pow (R := R) p.SplittingField
  have h2 := finrank_mul_finrank R (QuadraticAlgebra R (-1) 0) p.SplittingField
  rw [QuadraticAlgebra.finrank_eq_two, hn] at h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    cases n with
    | zero =>
      rw [pow_zero] at h2
      omega
    | succ m => exact ⟨m, rfl⟩
  have h3 : finrank (QuadraticAlgebra R (-1) 0) p.SplittingField = 2 ^ m :=
    Nat.eq_of_mul_eq_mul_left two_pos (by rw [h2, pow_succ'])
  cases m with
  | zero =>
    obtain ⟨α, hα⟩ := (SplittingField.splits p).exists_eval_eq_zero (by
      rw [degree_map]
      exact irr.degree_pos.ne')
    obtain ⟨c, rfl⟩ := (Free.bijective_algebraMap_of_finrank_eq_one
      (by rw [h3, pow_zero])).2 α
    refine ⟨c, ?_⟩
    rw [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval] at hα
    exact (map_eq_zero _).1 hα
  | succ k =>
    exfalso
    have h4 : Nat.card Gal(p.SplittingField/QuadraticAlgebra R (-1) 0) = 2 ^ (k + 1) := by
      rw [IsGalois.card_aut_eq_finrank, h3]
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime
      (G := Gal(p.SplittingField/QuadraticAlgebra R (-1) 0)) 2 (n := k)
      (by rw [h4]; exact pow_dvd_pow _ (Nat.le_succ k))
    have h5 : H.index = 2 := by
      have h6 := H.card_mul_index
      rw [hH, h4, pow_succ] at h6
      exact Nat.eq_of_mul_eq_mul_left (pow_pos two_pos k) h6
    have h6 : finrank (QuadraticAlgebra R (-1) 0) (IntermediateField.fixedField H) = 2 := by
      rw [IntermediateField.finrank_eq_fixingSubgroup_index,
        IntermediateField.fixingSubgroup_fixedField, h5]
    obtain ⟨α, hα⟩ := Field.exists_primitive_element (QuadraticAlgebra R (-1) 0)
      (IntermediateField.fixedField H)
    have hi : IsIntegral (QuadraticAlgebra R (-1) 0) α := IsIntegral.of_finite _ α
    have e : (minpoly (QuadraticAlgebra R (-1) 0) α).natDegree = 2 := by
      rw [← IntermediateField.adjoin.finrank hi, hα, IntermediateField.finrank_top', h6]
    obtain ⟨c, hc⟩ := rcfm_quadratic _ e
    have h7 := natDegree_eq_of_degree_eq_some
      (degree_eq_one_of_irreducible_of_root (minpoly.irreducible hi) hc)
    exact absurd (h7.symm.trans e) (by norm_num)

end TwoThree

/-! ### Consequences of condition 3 -/

/-- The polynomial `(x - u)² + v²`. -/
noncomputable def rcfmQuad {R : Type u} [Field R] (u v : R) : R[X] :=
  X ^ 2 + (C (-(2 * u)) * X + C (u ^ 2 + v ^ 2))

section Quad

variable {R : Type u} [Field R] (u v : R)

theorem rcfm_quad_eval (t : R) : (rcfmQuad u v).eval t = (t - u) * (t - u) + v * v := by
  rw [rcfmQuad]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

theorem rcfm_quad_aeval {L : Type v} [Field L] [Algebra R L] (t : L) :
    aeval t (rcfmQuad u v) =
      algebraMap R L v * algebraMap R L v + (t - algebraMap R L u) * (t - algebraMap R L u) := by
  rw [rcfmQuad]
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_neg, map_ofNat]
  ring

theorem rcfm_quad_lt : degree (C (-(2 * u)) * X + C (u ^ 2 + v ^ 2) : R[X]) < (2 : ℕ) := by
  exact_mod_cast degree_linear_lt

theorem rcfm_quad_monic : (rcfmQuad u v).Monic := monic_X_pow_add (rcfm_quad_lt u v)

theorem rcfm_quad_degree : (rcfmQuad u v).degree = (2 : ℕ) := by
  rw [rcfmQuad, degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact rcfm_quad_lt u v

theorem rcfm_quad_natDegree : (rcfmQuad u v).natDegree = 2 :=
  natDegree_eq_of_degree_eq_some (rcfm_quad_degree u v)

end Quad

section Three

variable {R : Type u} [Field R] [Fact (¬ IsSquare (-1 : R))]
  [IsAlgClosed (QuadraticAlgebra R (-1) 0)]

/-- A nonconstant polynomial over `R` has a root in `R` or a factor `(x - u)² + v²`. -/
theorem rcfm_factor {q : R[X]} (hq : q.natDegree ≠ 0) :
    (∃ c, q.IsRoot c) ∨ ∃ u v : R, v ≠ 0 ∧ rcfmQuad u v ∣ q := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero (QuadraticAlgebra R (-1) 0) q
    fun h => hq (natDegree_eq_of_degree_eq_some h)
  by_cases hv : z.im = 0
  · refine Or.inl ⟨z.re, ?_⟩
    have e : z = algebraMap R (QuadraticAlgebra R (-1) 0) z.re := QuadraticAlgebra.ext rfl hv
    rw [e, aeval_algebraMap_apply_eq_algebraMap_eval] at hz
    exact QuadraticAlgebra.algebraMap_injective (hz.trans (map_zero _).symm)
  · refine Or.inr ⟨z.re, z.im, hv, ?_⟩
    have h1 : aeval z (rcfmQuad z.re z.im) = 0 := by
      rw [rcfm_quad_aeval]
      refine QuadraticAlgebra.ext ?_ ?_
      · change z.im * z.im + -1 * 0 * 0 +
          ((z.re - z.re) * (z.re - z.re) + -1 * (z.im - 0) * (z.im - 0)) = 0
        ring
      · change z.im * 0 + 0 * z.im + 0 * 0 * 0 +
          ((z.re - z.re) * (z.im - 0) + (z.im - 0) * (z.re - z.re) +
            0 * (z.im - 0) * (z.im - 0)) = 0
        ring
    refine (modByMonic_eq_zero_iff_dvd (rcfm_quad_monic z.re z.im)).1 ?_
    have h2 : aeval z (q %ₘ rcfmQuad z.re z.im) = 0 := by
      have h3 := congrArg (aeval z) (modByMonic_add_div q (rcfmQuad z.re z.im))
      rw [map_add, map_mul, h1, zero_mul, add_zero, hz] at h3
      exact h3
    have h3 : (q %ₘ rcfmQuad z.re z.im).degree ≤ 1 := by
      have h4 := degree_modByMonic_lt q (rcfm_quad_monic z.re z.im)
      rw [rcfm_quad_degree] at h4
      exact Order.le_of_lt_succ (by exact_mod_cast h4)
    have h4 := eq_X_add_C_of_degree_le_one h3
    generalize q %ₘ rcfmQuad z.re z.im = r at h2 h4
    rw [h4, map_add, map_mul, aeval_C, aeval_C, aeval_X] at h2
    have h5 : r.coeff 1 * z.im + 0 * z.re + 0 * 0 * z.im + 0 = 0 :=
      congrArg QuadraticAlgebra.im h2
    have h6 : r.coeff 1 * z.re + -1 * 0 * z.im + r.coeff 0 = 0 :=
      congrArg QuadraticAlgebra.re h2
    have h7 : r.coeff 1 = 0 :=
      (mul_eq_zero.1 (show r.coeff 1 * z.im = 0 by linear_combination h5)).resolve_right hv
    have h8 : r.coeff 0 = 0 := by linear_combination h6 - z.re * h7
    rw [h4, h7, h8, C_0, zero_mul, zero_add]

/-- A sum of squares in `R` is a square. -/
theorem rcfm_isSquare_of_sumSq {s : R} (hs : IsSumSq s) : IsSquare s := by
  induction hs with
  | zero => exact ⟨0, (mul_zero 0).symm⟩
  | sq_add a _ ih =>
    obtain ⟨t, rfl⟩ := ih
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨a, t⟩ : QuadraticAlgebra R (-1) 0) two_pos
    rw [sq] at hz
    have h1 : z.re * z.re + -1 * z.im * z.im = a := congrArg QuadraticAlgebra.re hz
    have h2 : z.re * z.im + z.im * z.re + 0 * z.im * z.im = t := congrArg QuadraticAlgebra.im hz
    refine ⟨z.re * z.re + z.im * z.im, ?_⟩
    rw [← h1, ← h2]
    ring

theorem rcfm_formallyReal_of_three : RcfmFormallyReal R := fun h =>
  Fact.out (p := ¬ IsSquare (-1 : R)) (rcfm_isSquare_of_sumSq h)

/-- A formally real algebraic extension of `R`, in any universe, is `R`. -/
theorem rcfm_surjective_of_three (L : Type v) [Field L] [Algebra R L] [Algebra.IsAlgebraic R L]
    (hL : RcfmFormallyReal L) : Function.Surjective (algebraMap R L) := by
  intro l
  have hi : IsIntegral R l := Algebra.IsIntegral.isIntegral l
  have irr := minpoly.irreducible hi
  rcases rcfm_factor (minpoly.natDegree_pos hi).ne' with ⟨c, hc⟩ | ⟨u, v, hv, hd⟩
  · have h1 : X - C c ∣ minpoly R l := dvd_iff_isRoot.2 hc
    obtain ⟨k, hk⟩ := ((irreducible_X_sub_C c).associated_of_dvd irr h1).symm.dvd
    have h2 : aeval l (X - C c) = 0 := by rw [hk, map_mul, minpoly.aeval, zero_mul]
    rw [map_sub, aeval_X, aeval_C] at h2
    exact ⟨c, (sub_eq_zero.1 h2).symm⟩
  · have h1 : ¬ IsUnit (rcfmQuad u v) := fun h => by
      have h2 := natDegree_eq_zero_of_isUnit h
      rw [rcfm_quad_natDegree] at h2
      omega
    obtain ⟨k, hk⟩ := ((irr.dvd_iff.1 hd).resolve_left h1).dvd
    have h2 : aeval l (rcfmQuad u v) = 0 := by rw [hk, map_mul, minpoly.aeval, zero_mul]
    rw [rcfm_quad_aeval] at h2
    exact absurd ((map_eq_zero _).1 (hL.eq_zero (IsSumSq.mul_self _) h2)) hv

/-- Condition 3 gives condition 1. -/
theorem rcfm_realClosed_of_three : RcfmRealClosed R :=
  ⟨rcfm_formallyReal_of_three, fun L _ _ _ hL => rcfm_surjective_of_three L hL⟩

/-- Condition 3 gives the intermediate value property in each order. -/
theorem rcfm_ivp_of_three [LinearOrder R] [IsStrictOrderedRing R] {a b : R} (hab : a < b) (n : ℕ) :
    ∀ p : R[X], p.natDegree = n → p.eval a * p.eval b < 0 →
      ∃ c ∈ Set.Ioo a b, p.eval c = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn hp
    have p0 : p ≠ 0 := by
      rintro rfl
      rw [eval_zero, zero_mul] at hp
      exact lt_irrefl _ hp
    have step : ∀ g q : R[X], p = g * q → 0 < g.natDegree → 0 ≤ g.eval a * g.eval b →
        ∃ c ∈ Set.Ioo a b, p.eval c = 0 := by
      intro g q e hg h1
      have g0 : g ≠ 0 := by
        rintro rfl
        exact p0 (by rw [e, zero_mul])
      have q0 : q ≠ 0 := by
        rintro rfl
        exact p0 (by rw [e, mul_zero])
      have d : g.natDegree + q.natDegree = n := by rw [← natDegree_mul g0 q0, ← e, hn]
      have h2 : q.eval a * q.eval b < 0 := by
        by_contra h3
        have h4 := mul_nonneg h1 (not_lt.1 h3)
        have h5 : p.eval a * p.eval b =
            g.eval a * g.eval b * (q.eval a * q.eval b) := by
          rw [e, eval_mul, eval_mul]
          ring
        rw [h5] at hp
        exact absurd hp (not_lt.2 h4)
      obtain ⟨c, hc, h3⟩ := ih q.natDegree (by omega) q rfl h2
      exact ⟨c, hc, by rw [e, eval_mul, h3, mul_zero]⟩
    by_cases h0 : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h0, eval_C, eval_C] at hp
      exact absurd hp (not_lt.2 (mul_self_nonneg _))
    · rcases rcfm_factor h0 with ⟨c, hc⟩ | ⟨u, v, hv, q, hq⟩
      · obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hc
        by_cases h1 : c ∈ Set.Ioo a b
        · exact ⟨c, h1, hc⟩
        · refine step _ q hq (by rw [natDegree_X_sub_C]; exact one_pos) ?_
          rw [eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C]
          by_cases h2 : a < c
          · have h3 : b ≤ c := not_lt.1 fun h => h1 ⟨h2, h⟩
            exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          · exact mul_nonneg (by linarith) (by linarith)
      · refine step _ q hq (by rw [rcfm_quad_natDegree]; exact two_pos) ?_
        rw [rcfm_quad_eval, rcfm_quad_eval]
        exact mul_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
          (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

end Three

/-! ### From condition 4 to condition 2 -/

/-- An ordered field with the intermediate value property satisfies condition 2. -/
theorem rcfm_isRealClosed_of_ivp {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (h : ∀ (p : R[X]) (a b : R), a < b → p.eval a < 0 → 0 < p.eval b →
      ∃ c ∈ Set.Ioo a b, p.eval c = 0) : IsRealClosed R := by
  refine IsRealClosed.of_linearOrderedField (fun {x} hx => ?_) fun {f} hf => ?_
  · rcases hx.eq_or_lt with h0 | h0
    · exact ⟨0, by rw [← h0, mul_zero]⟩
    · obtain ⟨c, -, hc⟩ := h (X ^ 2 - C x) 0 (x + 1) (by linarith)
        (by
          rw [eval_sub, eval_pow, eval_X, eval_C]
          linarith)
        (by
          rw [eval_sub, eval_pow, eval_X, eval_C]
          nlinarith)
      rw [eval_sub, eval_pow, eval_X, eval_C] at hc
      exact ⟨c, by linear_combination -hc⟩
  · obtain ⟨M, M0, h1⟩ := rcfm_odd_signs hf
    rcases mul_neg_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · obtain ⟨c, -, hc⟩ := h (-f) (-M) M (by linarith)
        (by
          rw [eval_neg]
          linarith)
        (by
          rw [eval_neg]
          linarith)
      rw [eval_neg, neg_eq_zero] at hc
      exact ⟨c, hc⟩
    · obtain ⟨c, -, hc⟩ := h f (-M) M (by linarith) h2 h3
      exact ⟨c, hc⟩

/-! ### The field `R[x]/(x² + 1)` -/

section Bridge

variable {R : Type u} [Field R]

/-- If `-1` is not a square, then `x² + 1` is irreducible. -/
theorem rcfm_irreducible (h : ¬ IsSquare (-1 : R)) : Irreducible (X ^ 2 + 1 : R[X]) := by
  have d : (X ^ 2 + 1 : R[X]).natDegree = 2 := by
    rw [← C_1]
    exact natDegree_X_pow_add_C
  refine (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 ?_
  refine Multiset.eq_zero_of_forall_notMem fun c hc => h ⟨c, ?_⟩
  have h1 := isRoot_of_mem_roots hc
  rw [IsRoot, eval_add, eval_pow, eval_X, eval_one] at h1
  linear_combination -h1

/-- The two forms of `R(i)`, as `R[x]/(x² + 1)` and as the pairs of elements of `R`. -/
theorem rcfm_adjoin_equiv [Fact (¬ IsSquare (-1 : R))] [Fact (Irreducible (X ^ 2 + 1 : R[X]))] :
    Nonempty (AdjoinRoot (X ^ 2 + 1 : R[X]) ≃+* QuadraticAlgebra R (-1) 0) := by
  have h : (X ^ 2 + 1 : R[X]).eval₂ (algebraMap R (QuadraticAlgebra R (-1) 0))
      QuadraticAlgebra.omega = 0 := by
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, sq]
    refine QuadraticAlgebra.ext ?_ ?_
    · change (0 * 0 + -1 * 1 * 1 + 1 : R) = 0
      ring
    · change (0 * 1 + 1 * 0 + 0 * 1 * 1 + 0 : R) = 0
      ring
  refine ⟨RingEquiv.ofBijective (AdjoinRoot.lift _ _ h) ⟨RingHom.injective _, fun z => ?_⟩⟩
  refine ⟨AdjoinRoot.of _ z.re + AdjoinRoot.of _ z.im * AdjoinRoot.root _, ?_⟩
  rw [map_add, map_mul, AdjoinRoot.lift_of, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
  refine QuadraticAlgebra.ext ?_ ?_
  · change z.re + (z.im * 0 + -1 * 0 * 1) = z.re
    ring
  · change 0 + (z.im * 1 + 0 * 0 + 0 * 0 * 1) = z.im
    ring

end Bridge

/-- **Real closed fields.** "For a field `R` the following are equivalent. 1. `R` is real closed.
2. `R` is formally real, for each `a ∈ R` one of `a` and `-a` is a square, and each polynomial of
odd degree over `R` has a root in `R`. 3. `-1` is not a square in `R`, and `R(i)` is algebraically
closed. 4. `R` has an order with the intermediate value property for polynomials: if `p ∈ R[x]`,
`a < b` and `p(a) < 0 < p(b)`, then `p(c) = 0` for some `c ∈ (a, b)`."

In Lean: `R(i)` is `AdjoinRoot (X ^ 2 + 1)`, which is a field since `X ^ 2 + 1` is irreducible. -/
@[book "thm:rcfm-equivalents"]
theorem rcfm_equivalents (R : Type u) [Field R] : List.TFAE [
    RcfmRealClosed R,
    RcfmFormallyReal R ∧ (∀ a : R, IsSquare a ∨ IsSquare (-a)) ∧
      ∀ p : R[X], Odd p.natDegree → ∃ c, p.eval c = 0,
    ¬ IsSquare (-1 : R) ∧ ∃ _ : Fact (Irreducible (X ^ 2 + 1 : R[X])),
      IsAlgClosed (AdjoinRoot (X ^ 2 + 1 : R[X])),
    ∃ _ : LinearOrder R, IsStrictOrderedRing R ∧ ∀ (p : R[X]) (a b : R), a < b →
      p.eval a < 0 → 0 < p.eval b → ∃ c ∈ Set.Ioo a b, p.eval c = 0] := by
  have three : (¬ IsSquare (-1 : R) ∧ ∃ _ : Fact (Irreducible (X ^ 2 + 1 : R[X])),
      IsAlgClosed (AdjoinRoot (X ^ 2 + 1 : R[X]))) →
      ∃ _ : Fact (¬ IsSquare (-1 : R)), IsAlgClosed (QuadraticAlgebra R (-1) 0) := by
    rintro ⟨h1, h2, h3⟩
    have h4 : Fact (¬ IsSquare (-1 : R)) := ⟨h1⟩
    obtain ⟨e⟩ := rcfm_adjoin_equiv (R := R)
    exact ⟨h4, IsAlgClosed.of_ringEquiv _ _ e⟩
  tfae_have 1 → 2 := fun h => by
    have h1 := h.isRealClosed
    exact ⟨h.1, IsRealClosed.isSquare_or_isSquare_neg,
      fun p hp => IsRealClosed.exists_isRoot_of_odd_natDegree hp⟩
  tfae_have 2 → 3 := fun ⟨h1, h2, h3⟩ => by
    have h4 : IsSemireal R := rcfm_formallyReal_iff.1 h1
    have h5 : IsRealClosed R :=
      { isSquare_or_isSquare_neg := h2
        exists_isRoot_of_odd_natDegree := fun {f} hf => h3 f hf }
    obtain ⟨o, ho⟩ := (rcfm_orderable R).2 h1
    have h6 : ¬ IsSquare (-1 : R) := fun h => h1 h.isSumSq
    have h7 : Fact (¬ IsSquare (-1 : R)) := ⟨h6⟩
    have h8 : Fact (Irreducible (X ^ 2 + 1 : R[X])) := ⟨rcfm_irreducible h6⟩
    obtain ⟨e⟩ := rcfm_adjoin_equiv (R := R)
    have h9 := rcfm_algClosed (R := R)
    exact ⟨h6, h8, IsAlgClosed.of_ringEquiv _ _ e.symm⟩
  tfae_have 3 → 1 := fun h => by
    obtain ⟨h1, h2⟩ := three h
    exact rcfm_realClosed_of_three
  tfae_have 3 → 4 := fun h => by
    obtain ⟨h1, h2⟩ := three h
    obtain ⟨o, ho⟩ := (rcfm_orderable R).2 rcfm_formallyReal_of_three
    exact ⟨o, ho, fun p a b hab ha hb =>
      rcfm_ivp_of_three hab _ p rfl (mul_neg_of_neg_of_pos ha hb)⟩
  tfae_have 4 → 2 := fun ⟨o, ho, h⟩ => by
    have h1 := rcfm_isRealClosed_of_ivp h
    exact ⟨rcfm_formallyReal_of_order, IsRealClosed.isSquare_or_isSquare_neg,
      fun p hp => IsRealClosed.exists_isRoot_of_odd_natDegree hp⟩
  tfae_finish

/-- The real closed fields of the book are the real closed fields of Mathlib. -/
theorem rcfm_realClosed_iff {R : Type u} [Field R] : RcfmRealClosed R ↔ IsRealClosed R := by
  refine ⟨fun h => h.isRealClosed, fun h => ((rcfm_equivalents R).out 1 2).2 ?_⟩
  exact ⟨rcfm_formallyReal_iff.2 inferInstance, IsRealClosed.isSquare_or_isSquare_neg,
    fun p hp => IsRealClosed.exists_isRoot_of_odd_natDegree hp⟩

/-! ### Real closed fields as a class -/

section RealClosed

variable {R : Type u} [Field R] [IsRealClosed R]

theorem rcfm_formallyReal : RcfmFormallyReal R := rcfm_formallyReal_iff.2 inferInstance

theorem rcfm_neg_one_not_isSquare : ¬ IsSquare (-1 : R) := fun h => rcfm_formallyReal h.isSumSq

/-- A real closed field satisfies condition 3, for `R(i)` as the pairs of elements of `R`. -/
theorem rcfm_three : ∃ _ : Fact (¬ IsSquare (-1 : R)), IsAlgClosed (QuadraticAlgebra R (-1) 0) := by
  obtain ⟨o, ho⟩ := (rcfm_orderable R).2 rcfm_formallyReal
  have h1 : Fact (¬ IsSquare (-1 : R)) := ⟨rcfm_neg_one_not_isSquare⟩
  exact ⟨h1, rcfm_algClosed⟩

/-- A real closed field has no proper formally real algebraic extension, in any universe. -/
theorem rcfm_surjective_of_formallyReal (L : Type v) [Field L] [Algebra R L]
    [Algebra.IsAlgebraic R L] (hL : RcfmFormallyReal L) :
    Function.Surjective (algebraMap R L) := by
  obtain ⟨h1, h2⟩ := rcfm_three (R := R)
  exact rcfm_surjective_of_three L hL

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- In a real closed field `x ≤ y` says that `y - x` is a square. -/
theorem rcfm_le_iff (x y : R) : x ≤ y ↔ IsSquare (y - x) := by
  rw [← sub_nonneg]
  exact IsRealClosed.nonneg_iff_isSquare

/-- The intermediate value property for two values with opposite signs. -/
theorem rcfm_ivp (p : R[X]) {a b : R} (hab : a < b) (h : p.eval a * p.eval b < 0) :
    ∃ c ∈ Set.Ioo a b, p.eval c = 0 := by
  obtain ⟨h1, h2⟩ := rcfm_three (R := R)
  exact rcfm_ivp_of_three hab _ p rfl h

/-- A polynomial without a root between `a` and `b` and at `a` and `b` has the same sign there. -/
theorem rcfm_sign_eq (p : R[X]) {a b : R} (hab : a ≤ b) (h : ∀ c ∈ Set.Icc a b, p.eval c ≠ 0) :
    SignType.sign (p.eval a) = SignType.sign (p.eval b) := by
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  have ha := h a ⟨le_rfl, hab.le⟩
  have hb := h b ⟨hab.le, le_rfl⟩
  have h1 : 0 < p.eval a * p.eval b := by
    refine lt_of_le_of_ne (not_lt.1 fun h2 => ?_) (mul_ne_zero ha hb).symm
    obtain ⟨c, hc, h3⟩ := rcfm_ivp p hab h2
    exact h c ⟨hc.1.le, hc.2.le⟩ h3
  rcases mul_pos_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [sign_pos h2, sign_pos h3]
  · rw [sign_neg h2, sign_neg h3]

/-- A field isomorphism between real closed fields preserves the order. -/
theorem rcfm_strictMono {S : Type v} [Field S] [LinearOrder S] [IsStrictOrderedRing S]
    (f : R →+* S) : StrictMono f := by
  refine Monotone.strictMono_of_injective (fun x y h => ?_) f.injective
  obtain ⟨z, hz⟩ := (rcfm_le_iff x y).1 h
  have h1 : f y - f x = f z * f z := by rw [← map_sub, hz, map_mul]
  exact sub_nonneg.1 (h1 ▸ mul_self_nonneg (f z))

end RealClosed

/-- **The order of a real closed field.** "Let `R` be real closed. 1. `R` has exactly one order. In
it `x ≥ 0` if and only if `x` is a square. Each isomorphism of fields between real closed fields
preserves the order. 2. If `p ∈ R[x]`, `a < b`, and `p(a)` and `p(b)` have opposite signs, then `p`
has a root in `(a, b)`. 3. If `p ∈ R[x]` has no root in an interval `I`, then `p` has the same sign
at all points of `I`."

In Lean: the class `IsRealClosed` is condition 2 of `rcfm_equivalents`. An interval is a set `I`
that contains with two points all points between them. -/
@[book "cor:rcfm-intermediate"]
theorem rcfm_intermediate (R : Type u) [Field R] [IsRealClosed R] :
    (∃! o : LinearOrder R, @IsStrictOrderedRing R _ o.toPartialOrder) ∧
    ∀ [LinearOrder R] [IsStrictOrderedRing R],
      (∀ x : R, 0 ≤ x ↔ IsSquare x) ∧
      (∀ (S : Type v) [Field S] [IsRealClosed S] [LinearOrder S] [IsStrictOrderedRing S]
        (e : R ≃+* S), StrictMono e) ∧
      (∀ (p : R[X]) (a b : R), a < b → p.eval a * p.eval b < 0 →
        ∃ c ∈ Set.Ioo a b, p.eval c = 0) ∧
      ∀ (p : R[X]) (I : Set R), I.OrdConnected → (∀ c ∈ I, p.eval c ≠ 0) →
        ∀ x ∈ I, ∀ y ∈ I, SignType.sign (p.eval x) = SignType.sign (p.eval y) := by
  constructor
  · obtain ⟨o, ho⟩ := (rcfm_orderable R).2 rcfm_formallyReal
    refine ⟨o, ho, fun o' ho' => LinearOrder.ext fun x y => ?_⟩
    exact (@rcfm_le_iff R _ _ o' ho' x y).trans (@rcfm_le_iff R _ _ o ho x y).symm
  · intro _ _
    refine ⟨fun x => IsRealClosed.nonneg_iff_isSquare, fun S _ _ _ _ e =>
      rcfm_strictMono (e : R →+* S), fun p a b hab h => rcfm_ivp p hab h,
      fun p I hI h x hx y hy => ?_⟩
    rcases le_total x y with h1 | h1
    · exact rcfm_sign_eq p h1 fun c hc => h c (hI.out hx hy hc)
    · exact (rcfm_sign_eq p h1 fun c hc => h c (hI.out hy hx hc)).symm

end Math3.F8
