/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch06Definable
import Math3.F8.Ch04Examples

/-!
# F8 Chapter 6: definable subsets of the line, and the growth of definable functions

* `rcfm_line`: a definable subset of a real closed field is a finite union of points and open
  intervals.
* `rcfm_growth`: a definable function on `(0, ∞)` grows at most like a power.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Polynomial Filter

universe w

/-! ### The line -/

/-- A point, or an open interval whose ends lie in `R` or are `±∞`. -/
def RcfmIsPiece {R : Type w} [LinearOrder R] (s : Set R) : Prop :=
  (∃ c, s = {c}) ∨ s = Set.univ ∨ (∃ a, s = Set.Iio a) ∨ (∃ a, s = Set.Ioi a) ∨
    ∃ a b, s = Set.Ioo a b

/-- Let a set `S` of a linear order change only at the points of a finite set `Z`. Then it is a
finite union of points and open intervals. -/
theorem rcfm_pieces {R : Type w} [LinearOrder R] (Z : Finset R) (S : Set R)
    (h : ∀ b d : R, b ≤ d → (∀ z ∈ Z, z ∉ Set.Icc b d) → (b ∈ S ↔ d ∈ S)) :
    ∃ P : Set (Set R), P.Finite ∧ (∀ s ∈ P, RcfmIsPiece s) ∧ S = ⋃₀ P := by
  classical
  let Q : Set (Set R) := ((fun c => {c}) '' (Z : Set R)) ∪ {Set.univ} ∪
    (Set.Iio '' (Z : Set R)) ∪ (Set.Ioi '' (Z : Set R)) ∪
      (Function.uncurry Set.Ioo '' ((Z : Set R) ×ˢ (Z : Set R)))
  have hZ : (Z : Set R).Finite := Z.finite_toSet
  have hQ : Q.Finite := ((((hZ.image _).union (Set.finite_singleton _)).union
    (hZ.image _)).union (hZ.image _)).union ((hZ.prod hZ).image _)
  refine ⟨{s ∈ Q | s ⊆ S}, hQ.subset fun s hs => hs.1, ?_, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
  · rintro s ⟨(((⟨c, _, rfl⟩ | h1) | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩) | ⟨⟨a, b⟩, _, rfl⟩, _⟩
    · exact Or.inl ⟨c, rfl⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩)))
  · by_cases hxZ : x ∈ Z
    · exact Set.mem_sUnion.2 ⟨{x}, ⟨Or.inl (Or.inl (Or.inl (Or.inl ⟨x, hxZ, rfl⟩))),
        Set.singleton_subset_iff.2 hx⟩, rfl⟩
    have key : ∀ y, (∀ z ∈ Z, z < x → z < y) → (∀ z ∈ Z, x < z → y < z) → y ∈ S := by
      intro y h1 h2
      have hne : ∀ z ∈ Z, z ≠ x := fun z hz h3 => hxZ (h3 ▸ hz)
      rcases le_total x y with h3 | h3
      · refine (h x y h3 fun z hz h4 => ?_).1 hx
        exact absurd h4.2 (not_le.2 (h2 z hz (lt_of_le_of_ne h4.1 (hne z hz).symm)))
      · refine (h y x h3 fun z hz h4 => ?_).2 hx
        exact absurd h4.1 (not_le.2 (h1 z hz (lt_of_le_of_ne h4.2 (hne z hz))))
    have hlo : (∀ z ∈ Z, ¬ z < x) ∨ ∃ a ∈ Z, a < x ∧ ∀ z ∈ Z, z < x → z ≤ a := by
      by_cases h1 : (Z.filter (· < x)).Nonempty
      · have h2 := Finset.mem_filter.1 (Finset.max'_mem _ h1)
        exact Or.inr ⟨_, h2.1, h2.2, fun z hz hzx =>
          Finset.le_max' _ z (Finset.mem_filter.2 ⟨hz, hzx⟩)⟩
      · exact Or.inl fun z hz hzx => h1 ⟨z, Finset.mem_filter.2 ⟨hz, hzx⟩⟩
    have hhi : (∀ z ∈ Z, ¬ x < z) ∨ ∃ b ∈ Z, x < b ∧ ∀ z ∈ Z, x < z → b ≤ z := by
      by_cases h1 : (Z.filter (x < ·)).Nonempty
      · have h2 := Finset.mem_filter.1 (Finset.min'_mem _ h1)
        exact Or.inr ⟨_, h2.1, h2.2, fun z hz hzx =>
          Finset.min'_le _ z (Finset.mem_filter.2 ⟨hz, hzx⟩)⟩
      · exact Or.inl fun z hz hzx => h1 ⟨z, Finset.mem_filter.2 ⟨hz, hzx⟩⟩
    rcases hlo with h1 | ⟨a, ha, hax, h1⟩ <;> rcases hhi with h2 | ⟨b, hb, hxb, h2⟩
    · exact Set.mem_sUnion.2 ⟨Set.univ, ⟨Or.inl (Or.inl (Or.inl (Or.inr rfl))), fun y _ =>
        key y (fun z hz h3 => absurd h3 (h1 z hz)) fun z hz h3 => absurd h3 (h2 z hz)⟩, trivial⟩
    · exact Set.mem_sUnion.2 ⟨Set.Iio b, ⟨Or.inl (Or.inl (Or.inr ⟨b, hb, rfl⟩)), fun y hy =>
        key y (fun z hz h3 => absurd h3 (h1 z hz)) fun z hz h3 => lt_of_lt_of_le hy (h2 z hz h3)⟩,
        hxb⟩
    · exact Set.mem_sUnion.2 ⟨Set.Ioi a, ⟨Or.inl (Or.inr ⟨a, ha, rfl⟩), fun y hy =>
        key y (fun z hz h3 => lt_of_le_of_lt (h1 z hz h3) hy) fun z hz h3 => absurd h3 (h2 z hz)⟩,
        hax⟩
    · exact Set.mem_sUnion.2 ⟨Set.Ioo a b, ⟨Or.inr ⟨(a, b), ⟨ha, hb⟩, rfl⟩, fun y hy =>
        key y (fun z hz h3 => lt_of_le_of_lt (h1 z hz h3) hy.1)
          fun z hz h3 => lt_of_lt_of_le hy.2 (h2 z hz h3)⟩, ⟨hax, hxb⟩⟩
  · exact Set.sUnion_subset fun s hs => hs.2

/-- **Corollary (Definable subsets of the line).** Let `R` be a real closed field. Each subset of
`R` that is definable with parameters is a finite union of points and open intervals. The ends of
the intervals lie in `R` or are `±∞`.

In Lean: `RcfmIsPiece s` says that `s` is a point, the line, `(-∞, a)`, `(a, ∞)` or `(a, b)`. -/
@[book "cor:rcfm-line"]
theorem rcfm_line {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (S : Set R) (hS : (Set.univ : Set R).Definable₁ rcfmOR S) :
    ∃ P : Set (Set R), P.Finite ∧ (∀ s ∈ P, RcfmIsPiece s) ∧ S = ⋃₀ P := by
  classical
  have _ : R ⊨ rcfmRCF := rcfm_model R
  obtain ⟨n, a, θ, hθ, h⟩ := qelm_definable_qf rcfm_tarski hS
  obtain ⟨s, hs, hs0, hsb⟩ := rcfm_breaks hθ (RingHom.id R) a
  refine rcfm_pieces (hs.toFinset.biUnion fun P => (P.map (RingHom.id R)).roots.toFinset) S
    fun b d hbd hz => ?_
  rw [h, h]
  refine hsb b d hbd fun P hP c hc h0 => hz c ?_ hc
  exact Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP,
    Multiset.mem_toFinset.2 ((mem_roots (hs0 P hP)).2 h0)⟩

/-! ### The growth of polynomials -/

section Growth

variable {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The function `h` grows at most like a power. -/
def RcfmBounded (h : R → R) : Prop := ∃ N : ℕ, ∀ᶠ x in atTop, |h x| ≤ x ^ N

theorem RcfmBounded.add {g h : R → R} (hg : RcfmBounded g) (hh : RcfmBounded h) :
    RcfmBounded fun x => g x + h x := by
  obtain ⟨M, hM⟩ := hg
  obtain ⟨N, hN⟩ := hh
  refine ⟨max M N + 1, ?_⟩
  filter_upwards [hM, hN, eventually_ge_atTop (2 : R)] with x h1 h2 h3
  have h4 : (1 : R) ≤ x := one_le_two.trans h3
  have h5 : x ^ M ≤ x ^ max M N := pow_le_pow_right₀ h4 (le_max_left _ _)
  have h6 : x ^ N ≤ x ^ max M N := pow_le_pow_right₀ h4 (le_max_right _ _)
  have h7 : 0 ≤ x ^ max M N := pow_nonneg (zero_le_one.trans h4) _
  calc |g x + h x| ≤ |g x| + |h x| := abs_add_le _ _
    _ ≤ x ^ max M N * 2 := by linarith
    _ ≤ x ^ max M N * x := mul_le_mul_of_nonneg_left h3 h7
    _ = x ^ (max M N + 1) := (pow_succ _ _).symm

theorem rcfm_bounded_sum (g : ℕ → R → R) (hg : ∀ k, RcfmBounded (g k)) (n : ℕ) :
    RcfmBounded fun x => ∑ k ∈ Finset.range n, |g k x| := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : R)] with x hx
    rw [Finset.range_zero, Finset.sum_empty, abs_zero, pow_one]
    exact hx
  | succ n ih =>
    have h1 : RcfmBounded fun x => |g n x| := by
      obtain ⟨N, hN⟩ := hg n
      refine ⟨N, ?_⟩
      filter_upwards [hN] with x hx
      rwa [abs_abs]
    have h2 := ih.add h1
    simp only [Finset.sum_range_succ]
    exact h2

/-- A polynomial grows at most like a power. -/
theorem rcfm_bounded_poly (p : R[X]) : RcfmBounded fun x => p.eval x := by
  have hC : ∀ a : R, RcfmBounded fun _ => a := fun a => by
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop |a|] with x hx
    rwa [pow_one]
  induction p using Polynomial.recOnHornerConst with
  | hC a => simpa only [eval_C] using hC a
  | ha p a _ _ _ ih => simpa only [eval_add, eval_C] using ih.add (hC a)
  | hX p _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, ?_⟩
    filter_upwards [hN, eventually_ge_atTop (0 : R)] with x h1 h2
    rw [eval_mul, eval_X, abs_mul, abs_of_nonneg h2, pow_succ]
    exact mul_le_mul_of_nonneg_right h1 h2

/-- A polynomial is constant, or its absolute value is large for all large `x`. -/
theorem rcfm_poly_large (p : R[X]) :
    (∃ a, p = C a) ∨ ∀ B : R, ∀ᶠ x in atTop, B ≤ |p.eval x| := by
  induction p using Polynomial.recOnHornerConst with
  | hC a => exact Or.inl ⟨a, rfl⟩
  | ha p a _ hdeg _ ih =>
    rcases ih with ⟨b, rfl⟩ | ih
    · exact absurd hdeg (by rw [natDegree_C]; exact lt_irrefl 0)
    · refine Or.inr fun B => ?_
      filter_upwards [ih (B + |a|)] with x hx
      rw [eval_add, eval_C]
      have h1 := abs_sub_abs_le_abs_sub (p.eval x) (-a)
      rw [abs_neg, sub_neg_eq_add] at h1
      linarith
  | hX p hp ih =>
    refine Or.inr fun B => ?_
    rcases ih with ⟨b, rfl⟩ | ih
    · have hb : 0 < |b| := abs_pos.2 fun h => hp (by rw [h, C_0])
      filter_upwards [eventually_ge_atTop (B / |b|), eventually_ge_atTop (0 : R)] with x h1 h2
      rw [eval_mul, eval_C, eval_X, abs_mul, abs_of_nonneg h2, mul_comm]
      exact (div_le_iff₀ hb).1 h1
    · filter_upwards [ih |B|, eventually_ge_atTop (1 : R)] with x h1 h2
      rw [eval_mul, eval_X, abs_mul, abs_of_nonneg (zero_le_one.trans h2)]
      calc B ≤ |B| := le_abs_self B
        _ ≤ |p.eval x| := h1
        _ = |p.eval x| * 1 := (mul_one _).symm
        _ ≤ |p.eval x| * x := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

/-- A polynomial that is not `0` is at least `1 / x` in absolute value for all large `x`. -/
theorem rcfm_poly_lower {p : R[X]} (hp : p ≠ 0) : ∀ᶠ x in atTop, 1 ≤ x * |p.eval x| := by
  rcases rcfm_poly_large p with ⟨a, rfl⟩ | h
  · have ha : 0 < |a| := abs_pos.2 fun h => hp (by rw [h, C_0])
    filter_upwards [eventually_ge_atTop (1 / |a|)] with x hx
    rw [eval_C]
    exact (div_le_iff₀ ha).1 hx
  · filter_upwards [h 1, eventually_ge_atTop (1 : R)] with x h1 h2
    exact one_le_mul_of_one_le_of_one_le h2 h1

/-- Let `P` be a polynomial in `y` whose coefficients are polynomials in `x`, and `P ≠ 0`. Then the
roots `y` of `P(x, y)` grow at most like a power of `x`. -/
theorem rcfm_root_growth {P : R[X][X]} (hP : P ≠ 0) :
    ∃ N : ℕ, ∀ᶠ x in atTop, ∀ y : R, (P.map (evalRingHom x)).eval y = 0 → |y| ≤ x ^ N := by
  obtain ⟨N, hN⟩ := rcfm_bounded_sum (fun k x => (P.coeff k).eval x)
    (fun k => rcfm_bounded_poly (P.coeff k)) P.natDegree
  refine ⟨N + 1, ?_⟩
  filter_upwards [hN, rcfm_poly_lower (leadingCoeff_ne_zero.2 hP),
    eventually_ge_atTop (1 : R)] with x h1 h2 h3 y hy
  have hx : 0 ≤ x := zero_le_one.trans h3
  rcases le_or_gt |y| 1 with h4 | h4
  · exact h4.trans (one_le_pow₀ h3)
  have hy0 : 0 < |y| := zero_lt_one.trans h4
  rw [eval_map, eval₂_eq_sum_range, Finset.sum_range_succ] at hy
  have h5 : |P.leadingCoeff.eval x| * |y| ^ P.natDegree ≤
      ∑ k ∈ Finset.range P.natDegree, |(P.coeff k).eval x| * |y| ^ k := by
    have h6 : P.leadingCoeff.eval x * y ^ P.natDegree =
        -∑ k ∈ Finset.range P.natDegree, (P.coeff k).eval x * y ^ k :=
      eq_neg_of_add_eq_zero_right hy
    rw [← abs_pow, ← abs_mul, h6, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_pow]
  have hl : 0 < |P.leadingCoeff.eval x| := by
    refine lt_of_le_of_ne (abs_nonneg _) fun h6 => ?_
    rw [← h6, mul_zero] at h2
    exact absurd h2 (not_le.2 zero_lt_one)
  generalize hd : P.natDegree = d at h1 h5
  cases d with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, pow_zero, mul_one] at h5
    exact absurd h5 (not_le.2 hl)
  | succ e =>
    have h6 : ∑ k ∈ Finset.range (e + 1), |(P.coeff k).eval x| * |y| ^ k ≤
        (∑ k ∈ Finset.range (e + 1), |(P.coeff k).eval x|) * |y| ^ e := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact pow_le_pow_right₀ h4.le (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
    have h7 : |P.leadingCoeff.eval x| * |y| ≤ x ^ N := by
      refine le_trans ?_ ((le_abs_self _).trans h1)
      refine le_of_mul_le_mul_right ?_ (pow_pos hy0 e)
      rw [mul_assoc, ← pow_succ']
      exact h5.trans h6
    calc |y| = 1 * |y| := (one_mul _).symm
      _ ≤ x * |P.leadingCoeff.eval x| * |y| := mul_le_mul_of_nonneg_right h2 hy0.le
      _ = x * (|P.leadingCoeff.eval x| * |y|) := mul_assoc _ _ _
      _ ≤ x * x ^ N := mul_le_mul_of_nonneg_left h7 hx
      _ = x ^ (N + 1) := (pow_succ' x N).symm

/-- A polynomial in two variables as a polynomial in the second variable, whose coefficients are
polynomials in the first one. -/
noncomputable def rcfmTwo : MvPolynomial (Fin 2) R →+* R[X][X] :=
  MvPolynomial.eval₂Hom (C.comp C) ![C X, X]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem rcfm_two_eval (x y : R) (F : MvPolynomial (Fin 2) R) :
    ((rcfmTwo F).map (evalRingHom x)).eval y = MvPolynomial.eval ![x, y] F := by
  have h : (evalRingHom y).comp ((mapRingHom (evalRingHom x)).comp rcfmTwo) =
      MvPolynomial.eval ![x, y] := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp [rcfmTwo]
    · fin_cases i <;> simp [rcfmTwo]
  exact RingHom.congr_fun h F

end Growth

/-- **Proposition (Definable functions grow at most like powers).** Let `R` be a real closed field,
and let `f : (0, ∞) → R` be a function whose graph is definable with parameters. Then there are an
integer `N ≥ 1` and `c ∈ R` such that `|f(x)| ≤ x ^ N` for all `x > c`. -/
@[book "prop:rcfm-growth"]
theorem rcfm_growth {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (f : Set.Ioi (0 : R) → R)
    (hf : (Set.univ : Set R).Definable rcfmOR
      {p : Fin 2 → R | ∃ h : 0 < p 0, f ⟨p 0, h⟩ = p 1}) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ c : R, ∀ x (h : 0 < x), c < x → |f ⟨x, h⟩| ≤ x ^ N := by
  classical
  obtain ⟨S, hS⟩ := rcfm_semialg_of_definable hf
  have hone : ∀ c ∈ S, ∃ N : ℕ, ∀ᶠ x in atTop, ∀ y : R,
      (MvPolynomial.eval ![x, y] c.1 = 0 ∧ ∀ g ∈ c.2, 0 < MvPolynomial.eval ![x, y] g) →
        |y| ≤ x ^ N := by
    intro c hc
    by_cases hP : rcfmTwo c.1 = 0
    · refine ⟨0, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : R)] with x hx y hy
      exfalso
      let G : MvPolynomial (Fin 2) R → R[X] := fun g => (rcfmTwo g).map (evalRingHom x)
      let hi : Finset R := (c.2.toFinset.biUnion fun g => (G g).roots.toFinset).filter (y < ·)
      obtain ⟨m, hm1, hm2⟩ := Order.exists_between_finsets {y} hi fun u hu v hv => by
        rw [Finset.mem_singleton.1 hu]
        exact (Finset.mem_filter.1 hv).2
      have hym : y < m := hm1 y (Finset.mem_singleton_self y)
      have h1 : ∀ g ∈ c.2, 0 < MvPolynomial.eval ![x, m] g := fun g hg => by
        have h2 := hy.2 g hg
        rw [← rcfm_two_eval] at h2 ⊢
        have h0 : G g ≠ 0 := fun h3 => by
          change 0 < (G g).eval y at h2
          rw [h3, eval_zero] at h2
          exact lt_irrefl _ h2
        have h3 := rcfm_sign_eq (G g) hym.le fun u hu h4 => by
          rcases hu.1.eq_or_lt with h5 | h5
          · rw [← h5] at h4
            exact h2.ne' h4
          · refine absurd (hm2 u (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2
              ⟨g, List.mem_toFinset.2 hg, ?_⟩, h5⟩)) (not_lt.2 hu.2)
            exact Multiset.mem_toFinset.2 ((mem_roots h0).2 h4)
        exact sign_eq_one_iff.1 (h3.symm.trans (sign_eq_one_iff.2 h2))
      obtain ⟨h2, h3⟩ := (hS ![x, y]).2 ⟨c, hc, hy⟩
      obtain ⟨h4, h5⟩ := (hS ![x, m]).2 ⟨c, hc, by rw [← rcfm_two_eval, hP]; simp, h1⟩
      exact hym.ne (h3.symm.trans h5)
    · obtain ⟨N, hN⟩ := rcfm_root_growth hP
      refine ⟨N, ?_⟩
      filter_upwards [hN] with x hx y hy
      exact hx y ((rcfm_two_eval x y c.1).trans hy.1)
  have hall : ∀ T : List (MvPolynomial (Fin 2) R × List (MvPolynomial (Fin 2) R)),
      (∀ c ∈ T, c ∈ S) → ∃ N : ℕ, ∀ᶠ x in atTop, ∀ y : R, (∃ c ∈ T,
        MvPolynomial.eval ![x, y] c.1 = 0 ∧ ∀ g ∈ c.2, 0 < MvPolynomial.eval ![x, y] g) →
          |y| ≤ x ^ N := by
    intro T
    induction T with
    | nil => exact fun _ => ⟨0, Eventually.of_forall fun x y ⟨_, h, _⟩ =>
        absurd h List.not_mem_nil⟩
    | cons c T ih =>
      intro hT
      obtain ⟨M, hM⟩ := hone c (hT c List.mem_cons_self)
      obtain ⟨N, hN⟩ := ih fun d hd => hT d (List.mem_cons_of_mem c hd)
      refine ⟨max M N, ?_⟩
      filter_upwards [hM, hN, eventually_ge_atTop (1 : R)] with x h1 h2 h3 y h4
      rcases (List.exists_mem_cons_iff _ _ _).1 h4 with h5 | h5
      · exact (h1 y h5).trans (pow_le_pow_right₀ h3 (le_max_left _ _))
      · exact (h2 y h5).trans (pow_le_pow_right₀ h3 (le_max_right _ _))
  obtain ⟨N, hN⟩ := hall S fun _ h => h
  obtain ⟨c, hc⟩ := eventually_atTop.1 (hN.and (eventually_ge_atTop (1 : R)))
  refine ⟨N + 1, Nat.le_add_left 1 N, c, fun x hx hcx => ?_⟩
  obtain ⟨h1, h2⟩ := hc x hcx.le
  exact (h1 _ ((hS ![x, f ⟨x, hx⟩]).1 ⟨hx, rfl⟩)).trans (pow_le_pow_right₀ h2 (Nat.le_succ N))

end Math3.F8
