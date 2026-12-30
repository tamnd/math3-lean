/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Math3.F8.Ch04Integers

/-!
# F8 Chapter 4: test points and definable sets of integers

This module proves the lemma on finitely many test points and the description of the definable
subsets of the integers, from Chapter 4 of the volume F8.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe w

/-! ### Test points -/

/-- A term `t` without `x`: a sum of the variables `y` with integer coefficients and of an
integer. -/
structure QelmLinear (n : ℕ) where
  /-- The coefficients of the variables. -/
  coef : Fin n → ℤ
  /-- The integer. -/
  const : ℤ

/-- A formula `φ(x, y)` that is built with `∧` and `∨` from formulas `t < x`, `x < t`, `D_m(x + t)`
and `¬ D_m(x + t)`, and from formulas without `x`. -/
inductive QelmTestForm (n : ℕ) : Type
  | low (t : QelmLinear n)
  | high (t : QelmLinear n)
  | dvd (m : ℕ) (hm : 2 ≤ m) (t : QelmLinear n)
  | notDvd (m : ℕ) (hm : 2 ≤ m) (t : QelmLinear n)
  | free (ψ : qelmIntLang.Formula (Fin n))
  | and (φ ψ : QelmTestForm n)
  | or (φ ψ : QelmTestForm n)

/-- The value of the term `t` at the tuple `a`. -/
def QelmLinear.value {n : ℕ} {M : Type w} [AddCommGroup M] [One M] (t : QelmLinear n)
    (a : Fin n → M) : M :=
  ∑ i, t.coef i • a i + t.const • (1 : M)

namespace QelmTestForm

variable {n : ℕ}

/-- The set `B` of the terms `t` in the parts `t < x`, as a list. -/
def bounds : QelmTestForm n → List (QelmLinear n)
  | low t => [t]
  | high _ => []
  | dvd _ _ _ => []
  | notDvd _ _ _ => []
  | free _ => []
  | and φ ψ => φ.bounds ++ ψ.bounds
  | or φ ψ => φ.bounds ++ ψ.bounds

/-- The numbers `m` that occur in the parts `D_m(x + t)` and `¬ D_m(x + t)`. -/
def moduli : QelmTestForm n → List ℕ
  | low _ => []
  | high _ => []
  | dvd m _ _ => [m]
  | notDvd m _ _ => [m]
  | free _ => []
  | and φ ψ => φ.moduli ++ ψ.moduli
  | or φ ψ => φ.moduli ++ ψ.moduli

/-- The formula `φ_{-∞}`: it has `⊥` in the place of each part `t < x` and `¬ ⊥` in the place of
each part `x < t`. -/
def atMinus : QelmTestForm n → QelmTestForm n
  | low _ => free ⊥
  | high _ => free (∼⊥)
  | dvd m hm t => dvd m hm t
  | notDvd m hm t => notDvd m hm t
  | free ψ => free ψ
  | and φ ψ => and φ.atMinus ψ.atMinus
  | or φ ψ => or φ.atMinus ψ.atMinus

variable {M : Type w} [AddCommGroup M] [LinearOrder M] [One M]

/-- The formula `φ(x, y)` is true in `M` at the element `x` and the tuple `a` for `y`. -/
def Holds : QelmTestForm n → (Fin n → M) → M → Prop
  | low t, a, x => t.value a < x
  | high t, a, x => x < t.value a
  | dvd m _ t, a, x => ∃ y, x + t.value a = m • y
  | notDvd m _ t, a, x => ¬ ∃ y, x + t.value a = m • y
  | free ψ, a, _ => ψ.Realize a
  | and φ ψ, a, x => φ.Holds a x ∧ ψ.Holds a x
  | or φ ψ, a, x => φ.Holds a x ∨ ψ.Holds a x

omit [LinearOrder M] [One M] in
/-- The parts `D_m(x + t)` do not change if `x` moves by a multiple of `Δ`. -/
theorem dvd_shift {m Δ : ℕ} (hm : m ∣ Δ) {x x' w : M} (hx : x = x' + (Δ : ℤ) • w) (t : M) :
    (∃ y, x + t = m • y) ↔ ∃ y, x' + t = m • y := by
  obtain ⟨j, rfl⟩ := hm
  have h1 : x + t = (m : ℤ) • ((j : ℤ) • w) + (x' + t) := by
    rw [hx, Nat.cast_mul, mul_smul]
    abel
  have h2 := qelm_dvd_add (m : ℤ) ((j : ℤ) • w) (x' + t)
  rw [← h1] at h2
  simpa only [natCast_zsmul] using h2

variable {a : Fin n → M} {Δ : ℕ} {x x' w : M}

theorem holds_move (φ : QelmTestForm n) (hd : ∀ m ∈ φ.moduli, m ∣ Δ)
    (hx : x = x' + (Δ : ℤ) • w) (hle : x' ≤ x)
    (hlow : ∀ t ∈ φ.bounds, t.value a < x → t.value a < x') (h : φ.Holds a x) :
    φ.Holds a x' := by
  induction φ with
  | low t => exact hlow t List.mem_cons_self h
  | high t => exact lt_of_le_of_lt hle h
  | dvd m _ t => exact (dvd_shift (hd m List.mem_cons_self) hx _).1 h
  | notDvd m _ t => exact fun h1 => h ((dvd_shift (hd m List.mem_cons_self) hx _).2 h1)
  | free ψ => exact h
  | and φ ψ ih₁ ih₂ =>
    exact ⟨ih₁ (fun m hm => hd m (List.mem_append_left _ hm))
      (fun t ht => hlow t (List.mem_append_left _ ht)) h.1,
      ih₂ (fun m hm => hd m (List.mem_append_right _ hm))
        (fun t ht => hlow t (List.mem_append_right _ ht)) h.2⟩
  | or φ ψ ih₁ ih₂ =>
    exact h.imp (ih₁ (fun m hm => hd m (List.mem_append_left _ hm))
      fun t ht => hlow t (List.mem_append_left _ ht))
      (ih₂ (fun m hm => hd m (List.mem_append_right _ hm))
        fun t ht => hlow t (List.mem_append_right _ ht))

theorem holds_atMinus (φ : QelmTestForm n) (hd : ∀ m ∈ φ.moduli, m ∣ Δ)
    (hx : x = x' + (Δ : ℤ) • w) (hlow : ∀ t ∈ φ.bounds, ¬ t.value a < x) (h : φ.Holds a x) :
    φ.atMinus.Holds a x' := by
  induction φ with
  | low t => exact absurd h (hlow t List.mem_cons_self)
  | high t => exact fun h1 => h1
  | dvd m _ t => exact (dvd_shift (hd m List.mem_cons_self) hx _).1 h
  | notDvd m _ t => exact fun h1 => h ((dvd_shift (hd m List.mem_cons_self) hx _).2 h1)
  | free ψ => exact h
  | and φ ψ ih₁ ih₂ =>
    exact ⟨ih₁ (fun m hm => hd m (List.mem_append_left _ hm))
      (fun t ht => hlow t (List.mem_append_left _ ht)) h.1,
      ih₂ (fun m hm => hd m (List.mem_append_right _ hm))
        (fun t ht => hlow t (List.mem_append_right _ ht)) h.2⟩
  | or φ ψ ih₁ ih₂ =>
    exact h.imp (ih₁ (fun m hm => hd m (List.mem_append_left _ hm))
      fun t ht => hlow t (List.mem_append_left _ ht))
      (ih₂ (fun m hm => hd m (List.mem_append_right _ hm))
        fun t ht => hlow t (List.mem_append_right _ ht))

/-- If `φ_{-∞}` is true at `x'`, then `φ` is true at each element that is small enough and differs
from `x'` by a multiple of `Δ`. -/
theorem holds_of_atMinus (hG : QelmIsZGroup M) (φ : QelmTestForm n)
    (hd : ∀ m ∈ φ.moduli, m ∣ Δ) (h : φ.atMinus.Holds a x') :
    ∃ z : M, ∀ x w : M, x = x' + (Δ : ℤ) • w → x ≤ z → φ.Holds a x := by
  have := hG.toIsOrderedAddMonoid
  induction φ with
  | low t => exact False.elim h
  | high t => exact ⟨t.value a - 1, fun x _ _ hx => lt_of_le_of_lt hx (sub_lt_self _ hG.one_pos)⟩
  | dvd m _ t => exact ⟨0, fun x _ hx _ => (dvd_shift (hd m List.mem_cons_self) hx _).2 h⟩
  | notDvd m _ t =>
    exact ⟨0, fun x _ hx _ h1 => h ((dvd_shift (hd m List.mem_cons_self) hx _).1 h1)⟩
  | free ψ => exact ⟨0, fun _ _ _ _ => h⟩
  | and φ ψ ih₁ ih₂ =>
    obtain ⟨z₁, h₁⟩ := ih₁ (fun m hm => hd m (List.mem_append_left _ hm)) h.1
    obtain ⟨z₂, h₂⟩ := ih₂ (fun m hm => hd m (List.mem_append_right _ hm)) h.2
    exact ⟨min z₁ z₂, fun x w hx hz => ⟨h₁ x w hx (hz.trans (min_le_left _ _)),
      h₂ x w hx (hz.trans (min_le_right _ _))⟩⟩
  | or φ ψ ih₁ ih₂ =>
    obtain h | h := h
    · obtain ⟨z, h₁⟩ := ih₁ (fun m hm => hd m (List.mem_append_left _ hm)) h
      exact ⟨z, fun x w hx hz => Or.inl (h₁ x w hx hz)⟩
    · obtain ⟨z, h₂⟩ := ih₂ (fun m hm => hd m (List.mem_append_right _ hm)) h
      exact ⟨z, fun x w hx hz => Or.inr (h₂ x w hx hz)⟩

end QelmTestForm

/-- Each element `x` is `r + Δ w` with `r` in `{1, ..., Δ}`, and `w ≥ 0` if `x > 0`. -/
theorem qelm_test_remainder {M : Type w} [AddCommGroup M] [LinearOrder M] [One M]
    (hG : QelmIsZGroup M) {Δ : ℕ} (hΔ : 1 ≤ Δ) (x : M) : ∃ (r : ℕ) (w : M), 1 ≤ r ∧ r ≤ Δ ∧
      x = r • (1 : M) + (Δ : ℤ) • w ∧ (0 < x → 0 ≤ w) := by
  have := hG.toIsOrderedAddMonoid
  have hΔ0 : (0 : ℤ) < Δ := by omega
  obtain ⟨w, s, hs0, hs, hw⟩ := hG.zdiv hΔ0 (x - 1)
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  refine ⟨j + 1, w, Nat.le_add_left 1 j, by omega, ?_, fun h => ?_⟩
  · rw [succ_nsmul, ← natCast_zsmul, ← sub_add_cancel x 1, hw]
    abel
  · exact hG.quotient_nonneg hΔ0 hs (hw ▸ sub_nonneg.2 (hG.one_le h))

/-- **Lemma (Finitely many test points).** Let `φ(x, y)` be built with `∧` and `∨` from formulas of
the forms `t < x`, `x < t`, `D_m(x + t)`, `¬ D_m(x + t)`, and from formulas without `x`. Let `B` be
the set of the terms `t` in the parts `t < x`. Let `Δ ≥ 1` be a common multiple of all `m` that
occur. Let `φ_{-∞}` be `φ` with `⊥` in the place of each part `t < x` and `¬ ⊥` in the place of each
part `x < t`. Then in each model of `T_ℤ`, for all values of `y`, there is an `x` with `φ(x, y)` if
and only if `φ_{-∞}(r, y)` is true for some `r` in `{1, ..., Δ}`, or `φ(t + r, y)` is true for some
`t` in `B` and some `r` in `{1, ..., Δ}`.

In Lean: the formulas `φ` are the elements of the type `QelmTestForm n`, since the terms `t` have
integer coefficients and `L_ℤ` has no minus sign. `Holds` is the truth of `φ`, `bounds` is `B`, and
`atMinus` is `φ_{-∞}`. The models of `T_ℤ` are the groups with `QelmIsZGroup`, by
`qelm_int_model`. -/
@[book "lem:qelm-test-points"]
theorem qelm_test_points {M : Type w} [AddCommGroup M] [LinearOrder M] [One M]
    (hG : QelmIsZGroup M) {n : ℕ} (φ : QelmTestForm n) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hd : ∀ m ∈ φ.moduli, m ∣ Δ) (a : Fin n → M) :
    (∃ x, φ.Holds a x) ↔
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ Δ ∧ φ.atMinus.Holds a (r • (1 : M))) ∨
        ∃ t ∈ φ.bounds, ∃ r : ℕ, 1 ≤ r ∧ r ≤ Δ ∧ φ.Holds a (t.value a + r • (1 : M)) := by
  have := hG.toIsOrderedAddMonoid
  constructor
  · rintro ⟨x, hx⟩
    by_cases hB : ∃ t ∈ φ.bounds, t.value a < x
    · obtain ⟨t, ⟨ht, htx⟩, hmax⟩ := Set.exists_max_image
        {t | t ∈ φ.bounds ∧ t.value a < x} (fun t => t.value a)
        ((List.finite_toSet φ.bounds).subset fun t h => h.1) hB
      obtain ⟨r, w, hr1, hr, hw, hw0⟩ := qelm_test_remainder hG hΔ (x - t.value a)
      have h1 : 0 ≤ (Δ : ℤ) • w := zsmul_nonneg (hw0 (sub_pos.2 htx)) (Int.natCast_nonneg Δ)
      have h2 : x = t.value a + r • (1 : M) + (Δ : ℤ) • w := by
        rw [add_assoc, ← hw, add_sub_cancel]
      refine Or.inr ⟨t, ht, r, hr1, hr, φ.holds_move hd h2 ?_ (fun s hs hsx => ?_) hx⟩
      · rw [h2]
        exact le_add_of_nonneg_right h1
      · refine lt_of_le_of_lt (hmax s ⟨hs, hsx⟩) (lt_add_of_pos_right _ ?_)
        exact nsmul_pos hG.one_pos (by omega)
    · obtain ⟨r, w, hr1, hr, hw, _⟩ := qelm_test_remainder hG hΔ x
      exact Or.inl ⟨r, hr1, hr, φ.holds_atMinus hd hw (fun t ht h => hB ⟨t, ht, h⟩) hx⟩
  · rintro (⟨r, _, _, h⟩ | ⟨t, _, r, _, _, h⟩)
    · obtain ⟨z, hz⟩ := φ.holds_of_atMinus hG hd h
      obtain ⟨w, s, hs0, _, hw⟩ := hG.zdiv (n := (Δ : ℤ)) (by omega) (z - r • (1 : M))
      refine ⟨r • (1 : M) + (Δ : ℤ) • w, hz _ w rfl ?_⟩
      rw [← sub_add_cancel z (r • (1 : M)), hw, add_comm (r • (1 : M))]
      exact add_le_add_left (le_add_of_nonneg_right (zsmul_nonneg hG.one_pos.le hs0)) _
    · exact ⟨_, h⟩

/-! ### Definable sets of integers -/

/-- A set `X` of integers is *periodic at both ends* if there are `N ≥ 0` and `p ≥ 1` such that
`x ∈ X` if and only if `x + p ∈ X`, for all `x > N` and for all `x < -N - p`. -/
def QelmPeriodicEnds (X : Set ℤ) : Prop :=
  ∃ N p : ℤ, 0 ≤ N ∧ 1 ≤ p ∧ ∀ x : ℤ, (N < x ∨ x < -N - p) → (x ∈ X ↔ x + p ∈ X)

/-- Far from `0` the sign of `m x + e` does not change. -/
theorem qelm_int_far {m e N p x : ℤ} (he : |e| ≤ N) (hp : 1 ≤ p) (hx : N < x ∨ x < -N - p) :
    QelmSameSign (m • x + e) (m • (x + p) + e) := by
  obtain ⟨h1, h2⟩ := abs_le.1 he
  have hN : 0 ≤ N := (abs_nonneg e).trans he
  rw [smul_eq_mul, smul_eq_mul]
  obtain hm | rfl | hm := lt_trichotomy m 0
  · have h3 : ∀ y, N < y → m * y + e < 0 := fun y hy => by
      nlinarith [mul_nonneg (by omega : 0 ≤ -m - 1) (by omega : 0 ≤ y)]
    have h4 : ∀ y, y < -N → 0 < m * y + e := fun y hy => by
      nlinarith [mul_nonneg (by omega : 0 ≤ -m - 1) (by omega : 0 ≤ -y)]
    obtain hx | hx := hx
    · exact qelm_sameSign_neg (h3 _ hx) (h3 _ (by omega))
    · exact qelm_sameSign_pos (h4 _ (by omega)) (h4 _ (by omega))
  · rw [zero_mul, zero_mul]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have h3 : ∀ y, N < y → 0 < m * y + e := fun y hy => by
      nlinarith [mul_nonneg (by omega : 0 ≤ m - 1) (by omega : 0 ≤ y)]
    have h4 : ∀ y, y < -N → m * y + e < 0 := fun y hy => by
      nlinarith [mul_nonneg (by omega : 0 ≤ m - 1) (by omega : 0 ≤ -y)]
    obtain hx | hx := hx
    · exact qelm_sameSign_pos (h3 _ hx) (h3 _ (by omega))
    · exact qelm_sameSign_neg (h4 _ (by omega)) (h4 _ (by omega))

/-- If `X` has the period `p` after `N`, then the elements of `X` in `(N, N + p]` determine the part
of `X` after `N`. -/
theorem qelm_int_right {X : Set ℤ} {N p : ℤ} (hp : 1 ≤ p)
    (h : ∀ x, N < x → (x ∈ X ↔ x + p ∈ X)) {x : ℤ} (hx : N < x) :
    x ∈ X ↔ ∃ r ∈ {r | (N < r ∧ r ≤ N + p) ∧ r ∈ X}, p ∣ x - r := by
  have h1 : ∀ (j : ℕ) (y : ℤ), N < y → (y ∈ X ↔ y + p * j ∈ X) := fun j y hy => by
    induction j with
    | zero => rw [Nat.cast_zero, mul_zero, add_zero]
    | succ j ih =>
      have h2 : 0 ≤ p * j := mul_nonneg (by omega) (Int.natCast_nonneg j)
      have h3 : y + p * ((j + 1 : ℕ) : ℤ) = y + p * j + p := by
        push_cast
        ring
      rw [h3]
      exact ih.trans (h _ (by omega))
  have h2 : ∀ y y' : ℤ, N < y → N < y' → y ≤ y' → p ∣ y' - y → (y ∈ X ↔ y' ∈ X) := by
    rintro y y' hy _ hle ⟨t, ht⟩
    have ht0 : 0 ≤ t := by
      by_contra ht1
      nlinarith
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
    have h3 : y' = y + p * j := by omega
    rw [h3]
    exact h1 j y hy
  constructor
  · intro hxX
    have hm0 := Int.emod_nonneg (x - N - 1) (by omega : p ≠ 0)
    have hm1 := Int.emod_lt_of_pos (x - N - 1) (by omega : 0 < p)
    have hm2 := Int.mul_ediv_add_emod (x - N - 1) p
    have hle : N + 1 + (x - N - 1) % p ≤ x := by
      have h3 := mul_nonneg (by omega : 0 ≤ p)
        (Int.ediv_nonneg (by omega : 0 ≤ x - N - 1) (by omega : 0 ≤ p))
      omega
    have hd : p ∣ x - (N + 1 + (x - N - 1) % p) := ⟨(x - N - 1) / p, by omega⟩
    exact ⟨N + 1 + (x - N - 1) % p, ⟨⟨by omega, by omega⟩,
      (h2 _ _ (by omega) hx hle hd).2 hxX⟩, hd⟩
  · rintro ⟨r, ⟨⟨hr1, _⟩, hrX⟩, hd⟩
    obtain hle | hle := le_total r x
    · exact (h2 r x hr1 hx hle hd).1 hrX
    · exact (h2 x r hx hr1 hle (dvd_sub_comm.1 hd)).2 hrX

theorem qelm_int_definable_lt (c : ℤ) : (Set.univ : Set ℤ).Definable₁ qelmIntLang {x | c < x} := by
  refine Set.definable_iff_exists_formula_sum.2 ⟨qelmLtT qelmIntLt
    (Term.var (Sum.inl ⟨c, trivial⟩)) (Term.var (Sum.inr 0)), Set.ext fun x => ?_⟩
  have h := (qelm_int_compat ℤ).ltT (Term.var (Sum.inl ⟨c, trivial⟩)) (Term.var (Sum.inr 0))
    (Sum.elim (fun m : (Set.univ : Set ℤ) => (m : ℤ)) x)
  exact h.symm

theorem qelm_int_definable_gt (c : ℤ) : (Set.univ : Set ℤ).Definable₁ qelmIntLang {x | x < c} := by
  refine Set.definable_iff_exists_formula_sum.2 ⟨qelmLtT qelmIntLt
    (Term.var (Sum.inr 0)) (Term.var (Sum.inl ⟨c, trivial⟩)), Set.ext fun x => ?_⟩
  have h := (qelm_int_compat ℤ).ltT (Term.var (Sum.inr 0)) (Term.var (Sum.inl ⟨c, trivial⟩))
    (Sum.elim (fun m : (Set.univ : Set ℤ) => (m : ℤ)) x)
  exact h.symm

theorem qelm_int_definable_dvd {p : ℤ} (hp : 1 ≤ p) (c : ℤ) :
    (Set.univ : Set ℤ).Definable₁ qelmIntLang {x | p ∣ x + c} := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p)
  obtain hk | hk := lt_or_ge k 2
  · have h1 : k = 1 := by omega
    subst h1
    have h2 : {x : Fin 1 → ℤ | x 0 ∈ {x : ℤ | ((1 : ℕ) : ℤ) ∣ x + c}} = Set.univ :=
      Set.eq_univ_of_forall fun x => one_dvd (x 0 + c)
    rw [Set.Definable₁, h2]
    exact Set.definable_univ
  · refine Set.definable_iff_exists_formula_sum.2 ⟨qelmDvdT k hk (qelmAddT qelmIntAdd
      (Term.var (Sum.inr 0)) (Term.var (Sum.inl ⟨c, trivial⟩))), Set.ext fun x => ?_⟩
    have h := (qelm_int_compat ℤ).dvdT k hk (qelmAddT qelmIntAdd
      (Term.var (Sum.inr 0)) (Term.var (Sum.inl ⟨c, trivial⟩)))
      (Sum.elim (fun m : (Set.univ : Set ℤ) => (m : ℤ)) x)
    refine Iff.trans ?_ h.symm
    rw [(qelm_int_compat ℤ).addT]
    simp only [nsmul_eq_mul]
    exact Iff.rfl

theorem qelm_definable_biUnion {L : Language} {M : Type*} [L.Structure M] {A : Set M} {ι : Type*}
    {t : Set ι} (ht : t.Finite) {f : ι → Set M} (hf : ∀ i ∈ t, A.Definable₁ L (f i)) :
    A.Definable₁ L (⋃ i ∈ t, f i) := by
  induction t, ht using Set.Finite.induction_on with
  | empty =>
    rw [Set.biUnion_empty]
    exact Set.definable_empty
  | insert _ _ ih =>
    rw [Set.biUnion_insert]
    exact (hf _ (Set.mem_insert _ _)).union (ih fun i hi => hf i (Set.mem_insert_of_mem _ hi))

/-- **Proposition (Definable subsets of the integers).** A set `X ⊆ ℤ` is *periodic at both ends* if
there are `N ≥ 0` and `p ≥ 1` such that `x ∈ X` if and only if `x + p ∈ X`, for all `x > N` and for
all `x < -N - p`. The sets that are definable in `ℤ` with parameters, in the language `L_ℤ`, are
exactly the sets that are periodic at both ends. -/
@[book "prop:qelm-integer-sets"]
theorem qelm_integer_sets (X : Set ℤ) :
    (Set.univ : Set ℤ).Definable₁ qelmIntLang X ↔ QelmPeriodicEnds X := by
  constructor
  · intro h
    obtain ⟨n, a, θ, hθ, hX⟩ := qelm_definable_qf qelm_presburger h
    obtain ⟨Q, hQf, hQa, hQ⟩ := qelm_atoms.{0, 0, 0, 0, 0} hθ
    have := hQf.to_subtype
    have := Fintype.ofFinite Q
    choose m k b c hk hmb using fun q : Q => qelm_int_atom.{0} (hQa q.1 q.2)
    refine ⟨∑ q, |(b q).realize a - (c q).realize a|, ∏ q, k q,
      Finset.sum_nonneg fun _ _ => abs_nonneg _, Finset.prod_pos fun q _ => hk q,
      fun x hx => ?_⟩
    refine (hX x).trans (Iff.trans (hQ ℤ ℤ _ _ _ _ fun q hq => ?_) (hX _).symm)
    refine hmb ⟨q, hq⟩ ℤ ℤ qelm_int_group qelm_int_group (qelm_int_compat ℤ) (qelm_int_compat ℤ)
      a x a _ (qelm_int_far ?_ (Finset.prod_pos fun q _ => hk q) hx) ?_
    · exact Finset.single_le_sum (f := fun q : Q => |(b q).realize a - (c q).realize a|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    · obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ (⟨q, hq⟩ : Q))
      generalize (⟨q, hq⟩ : Q) = q' at ht
      have h1 : m q' • (x + ∏ q, k q) + ((b q').realize a - (c q').realize a) =
          k q' • (m q' * t) + (m q' • x + ((b q').realize a - (c q').realize a)) := by
        rw [ht]
        simp only [smul_eq_mul]
        ring
      rw [h1, qelm_dvd_add]
  · rintro ⟨N, p, hN, hp, h⟩
    have h1 : ∀ x, N < x → (x ∈ X ↔ ∃ r ∈ {r | (N < r ∧ r ≤ N + p) ∧ r ∈ X}, p ∣ x - r) :=
      fun x hx => qelm_int_right hp (fun y hy => h y (Or.inl hy)) hx
    have h2 : ∀ x, N < x →
        (-x ∈ X ↔ ∃ r ∈ {r | (N < r ∧ r ≤ N + p) ∧ r ∈ {y | -y ∈ X}}, p ∣ x - r) := fun x hx =>
      qelm_int_right (X := {y | -y ∈ X}) hp (fun y hy => by
        have h3 := h (-(y + p)) (Or.inr (by omega))
        rw [neg_add, neg_add_cancel_right] at h3
        refine h3.symm.trans (iff_of_eq (congrArg (· ∈ X) ?_))
        exact (neg_add y p).symm) hx
    have hfin : ∀ Y : Set ℤ, {r | (N < r ∧ r ≤ N + p) ∧ r ∈ Y}.Finite := fun Y =>
      (Set.finite_Ioc N (N + p)).subset fun r hr => hr.1
    have h3 : X = ((⋃ r ∈ Set.Icc (-N) N ∩ X, {r}) ∪
        ({x | N < x} ∩ ⋃ r ∈ {r | (N < r ∧ r ≤ N + p) ∧ r ∈ X}, {x | p ∣ x + -r})) ∪
        ({x | x < -N} ∩ ⋃ r ∈ {r | (N < r ∧ r ≤ N + p) ∧ r ∈ {y | -y ∈ X}}, {x | p ∣ x + r}) := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, exists_prop,
        Set.mem_singleton_iff, exists_eq_right', Set.mem_Icc]
      obtain hx | hx := lt_or_ge N x
      · refine (h1 x hx).trans ⟨fun ⟨r, hr, hd⟩ => Or.inl (Or.inr ⟨hx, r, hr, hd⟩), ?_⟩
        rintro ((⟨⟨_, h4⟩, _⟩ | ⟨_, r, hr, hd⟩) | ⟨h4, _⟩)
        · exact absurd h4 (not_le.2 hx)
        · exact ⟨r, hr, hd⟩
        · exact absurd h4 (show ¬ x < -N by omega)
      · obtain hx' | hx' := lt_or_ge x (-N)
        · have h4 := h2 (-x) (by omega)
          rw [neg_neg] at h4
          refine h4.trans ⟨fun ⟨r, hr, hd⟩ => Or.inr ⟨hx', r, hr, ?_⟩, ?_⟩
          · have h5 := (dvd_neg (a := p)).2 hd
            rwa [neg_sub, sub_neg_eq_add, add_comm] at h5
          · rintro ((⟨⟨h5, _⟩, _⟩ | ⟨h5, _⟩) | ⟨_, r, hr, hd⟩)
            · exact absurd h5 (not_le.2 hx')
            · exact absurd h5 (show ¬ N < x by omega)
            · refine ⟨r, hr, ?_⟩
              have h5 := (dvd_neg (a := p)).2 (hd : p ∣ x + r)
              rwa [neg_add'] at h5
        · refine ⟨fun h4 => Or.inl (Or.inl ⟨⟨hx', hx⟩, h4⟩), ?_⟩
          rintro ((⟨_, h4⟩ | ⟨h5, _⟩) | ⟨h5, _⟩)
          · exact h4
          · exact absurd (h5 : N < x) (not_lt.2 hx)
          · exact absurd (h5 : x < -N) (not_lt.2 hx')
    rw [h3]
    refine ((qelm_definable_biUnion ((Set.finite_Icc (-N) N).subset Set.inter_subset_left)
      fun r _ => ?_).union (Set.Definable.inter (qelm_int_definable_lt N)
        (qelm_definable_biUnion (hfin _) fun r _ => qelm_int_definable_dvd hp _))).union
      (Set.Definable.inter (qelm_int_definable_gt _)
        (qelm_definable_biUnion (hfin _) fun r _ => qelm_int_definable_dvd hp _))
    exact Set.Definable.singleton_of_mem _ (Set.mem_univ r)

end Math3.F8
