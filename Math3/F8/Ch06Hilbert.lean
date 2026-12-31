/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch06Definable
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# F8 Chapter 6: Hilbert's seventeenth problem

* `rcfm_hilbert`: a polynomial that is nowhere negative over a real closed field is a sum of squares
  of rational functions.
* `rcfm_motzkin`: the polynomial of Motzkin is nowhere negative, and it is not a sum of squares of
  polynomials.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v w

/-! ### The theorem of Artin -/

/-- A ring homomorphism on polynomials is the evaluation at the images of the variables. -/
theorem rcfm_eval₂_hom {σ : Type v} {k : Type u} {S : Type w} [CommRing k] [CommRing S]
    (h : MvPolynomial σ k →+* S) (f : MvPolynomial σ k) :
    MvPolynomial.eval₂ (h.comp MvPolynomial.C) (fun i => h (MvPolynomial.X i)) f = h f := by
  have h1 : MvPolynomial.eval₂Hom (h.comp MvPolynomial.C) (fun i => h (MvPolynomial.X i)) = h :=
    MvPolynomial.ringHom_ext (fun r => MvPolynomial.eval₂_C _ _ r)
      fun i => MvPolynomial.eval₂_X _ _ i
  exact RingHom.congr_fun h1 f

/-- If a polynomial over `k` is nowhere negative in each real closed field over `k`, then it is a
sum of squares of rational functions. -/
theorem rcfm_sumSq_of_nonneg {k : Type u} [Field k] [CharZero k] {n : ℕ}
    (f : MvPolynomial (Fin n) k)
    (h : ∀ (S : Type u) [Field S] [LinearOrder S] [IsStrictOrderedRing S] [IsRealClosed S]
      (i : k →+* S) (y : Fin n → S), 0 ≤ MvPolynomial.eval₂ i y f) :
    IsSumSq (algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) f) := by
  let j := algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k))
  have hc : CharZero (FractionRing (MvPolynomial (Fin n) k)) :=
    charZero_of_injective_ringHom (j.comp MvPolynomial.C).injective
  have h2 : ringChar (FractionRing (MvPolynomial (Fin n) k)) ≠ 2 := by
    rw [ringChar.eq (FractionRing (MvPolynomial (Fin n) k)) 0]
    decide
  refine (rcfm_positive h2 _).2 ?_
  intro _ _
  by_contra h3
  obtain ⟨S, _, _, _, _, hS⟩ := rcfm_exists_closure (FractionRing (MvPolynomial (Fin n) k))
  have _ : IsRealClosed S := rcfm_realClosed_iff.1 hS.realClosed
  let g : MvPolynomial (Fin n) k →+* S := (algebraMap _ S).comp j
  have h4 := h S (g.comp MvPolynomial.C) fun i => g (MvPolynomial.X i)
  rw [rcfm_eval₂_hom] at h4
  have h5 := hS.strictMono (not_le.1 h3)
  rw [map_zero] at h5
  exact absurd h4 (not_le.2 h5)

/-- After the multiplication by a positive integer, a polynomial over `ℚ` has integer
coefficients. -/
theorem rcfm_clear {σ : Type v} (f : MvPolynomial σ ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ p : MvPolynomial σ ℤ, ∀ (S : Type w) [CommRing S] (i : ℚ →+* S)
      (x : σ → S), MvPolynomial.aeval x p = (m : S) * MvPolynomial.eval₂ i x f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c.den, c.den_pos, MvPolynomial.C c.num, fun S _ i x => ?_⟩
    rw [MvPolynomial.aeval_C, MvPolynomial.eval₂_C, eq_intCast, ← map_natCast i, ← map_mul,
      Rat.den_mul_eq_num, map_intCast]
  | add f g hf hg =>
    obtain ⟨a, ha, p, hp⟩ := hf
    obtain ⟨b, hb, q, hq⟩ := hg
    refine ⟨a * b, Nat.mul_pos ha hb, (b : MvPolynomial σ ℤ) * p + (a : MvPolynomial σ ℤ) * q,
      fun S _ i x => ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, hp S i, hq S i,
      MvPolynomial.eval₂_add, Nat.cast_mul]
    ring
  | mul_X f j hf =>
    obtain ⟨a, ha, p, hp⟩ := hf
    refine ⟨a, ha, p * MvPolynomial.X j, fun S _ i x => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, hp S i, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      mul_assoc]

/-- **Theorem (Artin).** Let `R` be a real closed field, and let `f ∈ R[x₁, …, xₙ]` satisfy
`f(a) ≥ 0` for all `a ∈ Rⁿ`. Then `f` is a sum of squares in the field `R(x₁, …, xₙ)` of rational
functions. If `R = ℝ` and `f` has rational coefficients, then `f` is a sum of squares in
`ℚ(x₁, …, xₙ)`.

In Lean: the field of rational functions is the field of fractions of the ring of polynomials. -/
@[book "thm:rcfm-hilbert"]
theorem rcfm_hilbert :
    (∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] (n : ℕ)
      (f : MvPolynomial (Fin n) R), (∀ a : Fin n → R, 0 ≤ MvPolynomial.eval a f) →
        IsSumSq (algebraMap (MvPolynomial (Fin n) R) (FractionRing (MvPolynomial (Fin n) R)) f)) ∧
    ∀ (n : ℕ) (f : MvPolynomial (Fin n) ℚ), (∀ a : Fin n → ℝ, 0 ≤ MvPolynomial.aeval a f) →
      IsSumSq (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) f) := by
  constructor
  · intro R _ _ _ _ n f hf
    have _ : CharZero R := inferInstance
    refine rcfm_sumSq_of_nonneg f fun S _ _ _ _ i y => ?_
    by_contra h
    obtain ⟨p, hp⟩ := rcfm_poly_params.{u, u, 0} f
    obtain ⟨t, ht⟩ := rcfm_poly_term.{u, u} p
    obtain ⟨e, he⟩ := (rcfm_decidable.{u, u}).2 R S i
    let ψ : rcfmOR.Formula R := (rcfmLtT t 0).iExs (Fin n)
    have h1 : ψ.Realize (e ∘ id) := by
      refine Formula.realize_iExs.2 ⟨y, (rcfm_realize_lt _ _ _).2 ?_⟩
      rw [ht, Function.comp_id, he, hp, rcfm_realize_zero]
      exact not_le.1 h
    obtain ⟨a, ha⟩ := Formula.realize_iExs.1 ((e.map_formula ψ id).1 h1)
    have h2 := (rcfm_realize_lt _ _ _).1 ha
    rw [ht, rcfm_realize_zero] at h2
    exact absurd (hf a) (not_le.2 ((hp R (RingHom.id R) a).symm.trans_lt h2))
  · intro n f hf
    refine rcfm_sumSq_of_nonneg f fun S _ _ _ _ i y => ?_
    by_contra h
    obtain ⟨m, hm, p, hp⟩ := rcfm_clear.{0, 0} f
    obtain ⟨t, ht⟩ := rcfm_poly_term.{0, 0} p
    have h1 : S ⊨ mstrEx (rcfmLtT t 0) := by
      refine (mstr_realize_ex S _).2 ⟨y, (rcfm_realize_lt _ _ _).2 ?_⟩
      rw [ht, hp S i, rcfm_realize_zero]
      exact mul_neg_of_pos_of_neg (Nat.cast_pos.2 hm) (not_le.1 h)
    have h2 := ((rcfm_decidable.{0, 0}).1.2 _ S).2 h1
    obtain ⟨a, ha⟩ := (mstr_realize_ex ℝ _).1 h2
    have h3 := (rcfm_realize_lt _ _ _).1 ha
    rw [ht, hp ℝ (algebraMap ℚ ℝ), rcfm_realize_zero] at h3
    exact absurd h3 (not_lt.2 (mul_nonneg (Nat.cast_nonneg m) (hf a)))

/-! ### Exponents of sums of squares -/

section Exponents

/-- The key of an exponent: the weight `u a + v b` of `x ^ a y ^ b`, and then `a`. -/
def rcfmKey (u v : ℤ) (e : Fin 2 →₀ ℕ) : ℤ ×ₗ ℤ := toLex (u * e 0 + v * e 1, (e 0 : ℤ))

theorem rcfm_key_add (u v : ℤ) (d e : Fin 2 →₀ ℕ) :
    rcfmKey u v (d + e) = rcfmKey u v d + rcfmKey u v e := by
  refine congrArg toLex (Prod.ext ?_ ?_)
  · change u * ((d 0 + e 0 : ℕ) : ℤ) + v * ((d 1 + e 1 : ℕ) : ℤ) =
      (u * d 0 + v * d 1) + (u * e 0 + v * e 1)
    push_cast
    ring
  · exact Nat.cast_add _ _

theorem rcfm_key_injective (u : ℤ) {v : ℤ} (hv : v ≠ 0) : Function.Injective (rcfmKey u v) := by
  intro d e h
  have h1 := Prod.ext_iff.1 (toLex.injective h)
  have h2 : (d 0 : ℤ) = e 0 := h1.2
  have h3 : u * (d 0 : ℤ) + v * d 1 = u * e 0 + v * e 1 := h1.1
  rw [h2] at h3
  have h4 : (d 1 : ℤ) = e 1 := mul_left_cancel₀ hv (add_left_cancel h3)
  refine Finsupp.ext fun i => ?_
  fin_cases i
  · exact Nat.cast_injective h2
  · exact Nat.cast_injective h4

theorem rcfm_key_le {u v : ℤ} {d e : Fin 2 →₀ ℕ} (h : rcfmKey u v d ≤ rcfmKey u v e) :
    u * d 0 + v * d 1 ≤ u * e 0 + v * e 1 :=
  Prod.Lex.monotone_fst _ _ h

/-- The coefficient of a square at twice the largest exponent. -/
theorem rcfm_coeff_top {u v : ℤ} (hv : v ≠ 0) (g : MvPolynomial (Fin 2) ℝ) (e : Fin 2 →₀ ℕ)
    (h : ∀ d ∈ g.support, rcfmKey u v d ≤ rcfmKey u v e) :
    (g * g).coeff (e + e) = g.coeff e * g.coeff e := by
  classical
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (e, e)]
  · rintro ⟨a, b⟩ hab hne
    have hab' : a + b = e + e := Finset.mem_antidiagonal.1 hab
    by_contra h0
    have ha := h a (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul h0))
    have hb := h b (MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul h0))
    have h1 : rcfmKey u v a + rcfmKey u v b = rcfmKey u v e + rcfmKey u v e := by
      rw [← rcfm_key_add, ← rcfm_key_add, hab']
    have h2 : a = e := rcfm_key_injective u hv
      (le_antisymm ha (not_lt.1 fun h2 => (add_lt_add_of_lt_of_le h2 hb).ne h1))
    subst h2
    exact hne (Prod.ext rfl (add_left_cancel hab'))
  · exact fun h1 => (h1 (Finset.mem_antidiagonal (a := (e, e)).2 rfl)).elim

theorem rcfm_coeff_sum (m e : Fin 2 →₀ ℕ) (l : List (MvPolynomial (Fin 2) ℝ))
    (h : ∀ g ∈ l, (g * g).coeff m =
      g.coeff e * g.coeff e) :
    (l.map fun g => g * g).sum.coeff m =
      (l.map fun g => g.coeff e * g.coeff e).sum := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, h g List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem _ hg)]

theorem rcfm_sum_nonneg {α : Type v} (c : α → ℝ) (l : List α) :
    0 ≤ (l.map fun g => c g * c g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons g l ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonneg (mul_self_nonneg _) ih

theorem rcfm_sum_pos {α : Type v} (c : α → ℝ) (l : List α) (h : ∃ g ∈ l, c g ≠ 0) :
    0 < (l.map fun g => c g * c g).sum := by
  induction l with
  | nil =>
    obtain ⟨g, hg, _⟩ := h
    exact absurd hg List.not_mem_nil
  | cons g l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases (List.exists_mem_cons_iff _ _ _).1 h with h1 | h1
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 h1) (rcfm_sum_nonneg c l)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (ih h1)

/-- An exponent of one of the polynomials is at most half of an exponent of the sum of their
squares, for the order of the keys. -/
theorem rcfm_half {u v : ℤ} (hv : v ≠ 0) (l : List (MvPolynomial (Fin 2) ℝ))
    {g : MvPolynomial (Fin 2) ℝ} (hg : g ∈ l) {d : Fin 2 →₀ ℕ} (hd : d ∈ g.support) :
    ∃ e : Fin 2 →₀ ℕ, u * d 0 + v * d 1 ≤ u * e 0 + v * e 1 ∧
      (l.map fun g => g * g).sum.coeff (e + e) ≠ 0 := by
  classical
  have hmem : ∀ {g d}, g ∈ l → d ∈ g.support →
      d ∈ l.toFinset.biUnion MvPolynomial.support := fun {g d} hg hd =>
    Finset.mem_biUnion.2 ⟨g, List.mem_toFinset.2 hg, hd⟩
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image (l.toFinset.biUnion MvPolynomial.support)
    (rcfmKey u v) ⟨d, hmem hg hd⟩
  obtain ⟨g₀, hg₀, he₀⟩ := Finset.mem_biUnion.1 he
  refine ⟨e, rcfm_key_le (hmax d (hmem hg hd)), ?_⟩
  rw [rcfm_coeff_sum (e + e) e l fun g hg =>
    rcfm_coeff_top hv g e fun d hd => hmax d (hmem hg hd)]
  exact (rcfm_sum_pos (fun g : MvPolynomial (Fin 2) ℝ => g.coeff e) l
    ⟨g₀, List.mem_toFinset.1 hg₀, MvPolynomial.mem_support_iff.1 he₀⟩).ne'

theorem rcfm_sumSq_list {S : Type v} [CommRing S] {a : S} (h : IsSumSq a) :
    ∃ l : List S, a = (l.map fun g => g * g).sum := by
  induction h with
  | zero => exact ⟨[], rfl⟩
  | sq_add b _ ih =>
    obtain ⟨l, rfl⟩ := ih
    exact ⟨b :: l, rfl⟩

end Exponents

/-! ### The polynomial of Motzkin -/

/-- The polynomial `x⁴y² + x²y⁴ - 3x²y² + 1` of Motzkin. -/
noncomputable def rcfmMotzkin (R : Type u) [CommRing R] : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 -
    MvPolynomial.C 3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + 1

theorem rcfm_motzkin_eval {R : Type u} [CommRing R] (a b : R) :
    MvPolynomial.eval ![a, b] (rcfmMotzkin R) = a ^ 4 * b ^ 2 + a ^ 2 * b ^ 4 -
      3 * a ^ 2 * b ^ 2 + 1 := by
  simp [rcfmMotzkin]

theorem rcfm_motzkin_nonneg {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) : 0 ≤ MvPolynomial.eval ![a, b] (rcfmMotzkin R) := by
  rw [rcfm_motzkin_eval]
  by_cases h : a = 0
  · subst h
    have h1 : (0 : R) ^ 4 * b ^ 2 + 0 ^ 2 * b ^ 4 - 3 * 0 ^ 2 * b ^ 2 + 1 = 1 := by ring
    rw [h1]
    exact zero_le_one
  have h1 : 0 < a ^ 2 + b ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg b)
  refine le_of_mul_le_mul_right ?_ (pow_pos h1 2)
  have h2 : (a ^ 4 * b ^ 2 + a ^ 2 * b ^ 4 - 3 * a ^ 2 * b ^ 2 + 1) * (a ^ 2 + b ^ 2) ^ 2 =
      a ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2 + 1) * (a ^ 2 + b ^ 2 - 2) ^ 2 + (a ^ 2 - b ^ 2) ^ 2 := by
    ring
  rw [zero_mul, h2]
  exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg b))
    (add_nonneg h1.le zero_le_one)) (sq_nonneg _)) (sq_nonneg _)

/-- The exponent of the monomial `x ^ a y ^ b`. -/
noncomputable def rcfmExp (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

theorem rcfm_exp_zero (a b : ℕ) : rcfmExp a b 0 = a := by simp [rcfmExp]

theorem rcfm_exp_one (a b : ℕ) : rcfmExp a b 1 = b := by simp [rcfmExp]

theorem rcfm_exp_eq {a b : ℕ} {e : Fin 2 →₀ ℕ} (h0 : e 0 = a) (h1 : e 1 = b) :
    e = rcfmExp a b := by
  refine Finsupp.ext fun i => ?_
  fin_cases i
  · exact h0.trans (rcfm_exp_zero a b).symm
  · exact h1.trans (rcfm_exp_one a b).symm

theorem rcfm_motzkin_coeff (e : Fin 2 →₀ ℕ) : (rcfmMotzkin ℝ).coeff e =
    (if rcfmExp 4 2 = e then 1 else 0) + (if rcfmExp 2 4 = e then 1 else 0) -
      (if rcfmExp 2 2 = e then 3 else 0) + if 0 = e then 1 else 0 := by
  classical
  rw [rcfmMotzkin, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_one, mul_one, mul_one, mul_one]
  rfl

theorem rcfm_motzkin_support {e : Fin 2 →₀ ℕ} (h : (rcfmMotzkin ℝ).coeff e ≠ 0) :
    (e 0 = 4 ∧ e 1 = 2) ∨ (e 0 = 2 ∧ e 1 = 4) ∨ (e 0 = 2 ∧ e 1 = 2) ∨ (e 0 = 0 ∧ e 1 = 0) := by
  by_contra h1
  rw [not_or, not_or, not_or] at h1
  obtain ⟨h2, h3, h4, h5⟩ := h1
  have key : ∀ a b, ¬ (e 0 = a ∧ e 1 = b) → ¬ rcfmExp a b = e := by
    rintro a b h6 rfl
    exact h6 ⟨rcfm_exp_zero a b, rcfm_exp_one a b⟩
  have h6 : ¬ (0 : Fin 2 →₀ ℕ) = e := by
    rintro rfl
    exact h5 ⟨rfl, rfl⟩
  refine h ?_
  rw [rcfm_motzkin_coeff, ite_eq_right (key 4 2 h2), ite_eq_right (key 2 4 h3),
    ite_eq_right (key 2 2 h4), ite_eq_right h6]
  norm_num

theorem rcfm_motzkin_not_sumSq : ¬ IsSumSq (rcfmMotzkin ℝ) := by
  classical
  intro h
  obtain ⟨l, hl⟩ := rcfm_sumSq_list h
  have hsupp : ∀ {u v : ℤ} (_ : v ≠ 0) {g}, g ∈ l → ∀ d ∈ MvPolynomial.support g,
      ∃ a b : ℕ, u * d 0 + v * d 1 ≤ u * a + v * b ∧
        ((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 0)) := by
    intro u v hv g hg d hd
    obtain ⟨e, h1, h2⟩ := rcfm_half (u := u) hv l hg hd
    rw [← hl] at h2
    have h3 := rcfm_motzkin_support h2
    rw [Finsupp.add_apply, Finsupp.add_apply] at h3
    exact ⟨e 0, e 1, h1, by omega⟩
  have hbound : ∀ {g}, g ∈ l → ∀ d ∈ MvPolynomial.support g,
      d 0 ≤ 2 * d 1 ∧ d 1 ≤ 2 * d 0 ∧ d 0 + d 1 ≤ 3 := by
    intro g hg d hd
    obtain ⟨a, b, h1, h2⟩ := hsupp (u := 1) (v := -2) (by decide) hg d hd
    obtain ⟨a', b', h3, h4⟩ := hsupp (u := -2) (v := 1) (by decide) hg d hd
    obtain ⟨a'', b'', h5, h6⟩ := hsupp (u := 1) (v := 1) (by decide) hg d hd
    refine ⟨by omega, by omega, by omega⟩
  have hsq : ∀ g ∈ l, (g * g).coeff (rcfmExp 2 2) =
      g.coeff (rcfmExp 1 1) * g.coeff (rcfmExp 1 1) := by
    intro g hg
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (rcfmExp 1 1, rcfmExp 1 1)]
    · rintro ⟨a, b⟩ hab hne
      have hab' : a + b = rcfmExp 2 2 := Finset.mem_antidiagonal.1 hab
      by_contra h0
      have ha := hbound hg a (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul h0))
      have hb := hbound hg b (MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul h0))
      have e0 : a 0 + b 0 = 2 := (DFunLike.congr_fun hab' 0).trans (rcfm_exp_zero 2 2)
      have e1 : a 1 + b 1 = 2 := (DFunLike.congr_fun hab' 1).trans (rcfm_exp_one 2 2)
      refine hne (Prod.ext (rcfm_exp_eq ?_ ?_) (rcfm_exp_eq ?_ ?_)) <;> dsimp only <;> omega
    · refine fun h1 => absurd (Finset.mem_antidiagonal.2 (rcfm_exp_eq ?_ ?_)) h1
      · rw [Finsupp.add_apply, rcfm_exp_zero]
      · rw [Finsupp.add_apply, rcfm_exp_one]
  have h1 := rcfm_coeff_sum (rcfmExp 2 2) (rcfmExp 1 1) l hsq
  have h2 := rcfm_sum_nonneg (fun g : MvPolynomial (Fin 2) ℝ => g.coeff (rcfmExp 1 1)) l
  rw [← h1, ← hl, rcfm_motzkin_coeff] at h2
  have key : ∀ a b, ¬ (2 = a ∧ 2 = b) → ¬ rcfmExp a b = rcfmExp 2 2 := by
    intro a b h3 h4
    have h5 := DFunLike.congr_fun h4 0
    have h6 := DFunLike.congr_fun h4 1
    rw [rcfm_exp_zero, rcfm_exp_zero] at h5
    rw [rcfm_exp_one, rcfm_exp_one] at h6
    exact h3 ⟨h5.symm, h6.symm⟩
  have h7 : ¬ (0 : Fin 2 →₀ ℕ) = rcfmExp 2 2 := fun h3 => by
    have h4 := DFunLike.congr_fun h3 0
    rw [rcfm_exp_zero] at h4
    exact absurd h4 (by decide)
  rw [ite_eq_right (key 4 2 (by decide)), ite_eq_right (key 2 4 (by decide)), ite_eq_left rfl,
    ite_eq_right h7] at h2
  norm_num at h2

/-- **Proposition (The polynomial of Motzkin).** Let `M = x⁴y² + x²y⁴ - 3x²y² + 1`. Then
`M(a, b) ≥ 0` for all `a, b` in a real closed field, but `M` is not a sum of squares in `ℝ[x, y]`.

In Lean: the first part holds in each ordered field. -/
@[book "prop:rcfm-motzkin"]
theorem rcfm_motzkin :
    (∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (a b : R),
      0 ≤ MvPolynomial.eval ![a, b] (rcfmMotzkin R)) ∧ ¬ IsSumSq (rcfmMotzkin ℝ) :=
  ⟨fun _ _ _ _ a b => rcfm_motzkin_nonneg a b, rcfm_motzkin_not_sumSq⟩

end Math3.F8
