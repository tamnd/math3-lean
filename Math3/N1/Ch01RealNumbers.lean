/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Archimedean.Hom
import Mathlib.Algebra.Order.CompleteField
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Analysis.Real.Cardinality
import Math3.Core

/-!
# N1 Chapter 1: The real numbers

This module states and proves the results of Chapter 1 of the volume N1.

* The gap in the rationals: the set `{q : ℚ | 0 < q ∧ q ^ 2 < 2}` has no largest element, its
  upper bounds have no smallest element, and so it has no least upper bound in `ℚ`.
* An ordered field is a Mathlib `Field` with a `LinearOrder` that is an `IsStrictOrderedRing`.
  `IsOrderedField` lists the two order rules (O3) and (O4) of the book, and each such field
  has them. The rules of order and of the absolute value, and the triangle inequality, hold in
  each ordered field.
* Bounds, the supremum and the infimum are defined as in the book and agree with Mathlib's
  `upperBounds`, `IsLUB` and `IsGLB`. A complete ordered field is one where each nonempty set
  that is bounded above has a supremum, and `ℝ` is one.
* The Archimedean property, small reciprocals, the integer part, the density of the rationals,
  `n`-th roots, intervals, nested intervals and the uncountability of `ℝ`.
* Dedekind cuts, and the uniqueness of the complete ordered field: between two of Mathlib's
  conditionally complete linear ordered fields there is exactly one bijection that keeps sums,
  products and the order.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open scoped Pointwise

/-! ### The gap in the rationals -/

/-- The set `A = {q ∈ ℚ : q > 0 and q² < 2}`. -/
def gapSet : Set ℚ :=
  {q | 0 < q ∧ q ^ 2 < 2}

/-- No rational number has the square 2. -/
theorem sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  have h' : ((|q| : ℚ) : ℝ) ^ 2 = 2 := by
    rw [← Rat.cast_pow, sq_abs, h]
    norm_num
  have hs : Real.sqrt 2 = ((|q| : ℚ) : ℝ) := by
    rw [← h', Real.sqrt_sq]
    exact_mod_cast abs_nonneg q
  exact irrational_sqrt_two ⟨|q|, hs.symm⟩

/-- The map `q ↦ (2q + 2)/(q + 2)` that improves an approximation. -/
def improve (q : ℚ) : ℚ :=
  (2 * q + 2) / (q + 2)

theorem improve_sub (q : ℚ) (hq : 0 < q) : improve q - q = (2 - q ^ 2) / (q + 2) := by
  unfold improve
  field_simp
  ring

theorem improve_sq_sub (q : ℚ) (hq : 0 < q) :
    improve q ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2 := by
  unfold improve
  field_simp
  ring

theorem improve_pos (q : ℚ) (hq : 0 < q) : 0 < improve q := by
  unfold improve
  positivity

/-- The set `A` of `gapSet` has no largest element, and the set of its upper bounds in `ℚ` has no
smallest element. So `A` has no least upper bound in `ℚ`. -/
@[book "prop:reals-rationals-gap"]
theorem rationals_gap :
    (¬∃ m ∈ gapSet, ∀ q ∈ gapSet, q ≤ m) ∧
    (¬∃ b ∈ upperBounds gapSet, ∀ c ∈ upperBounds gapSet, b ≤ c) ∧
    ¬∃ s, IsLUB gapSet s := by
  -- Above each element of `A` there is a larger one.
  have up : ∀ q ∈ gapSet, improve q ∈ gapSet ∧ q < improve q := by
    rintro q ⟨hq, h2⟩
    have hq2 : 0 < q + 2 := by linarith
    refine ⟨⟨improve_pos q hq, ?_⟩, ?_⟩
    · have := improve_sq_sub q hq
      have : 2 * (q ^ 2 - 2) / (q + 2) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith
    · have := improve_sub q hq
      have : 0 < (2 - q ^ 2) / (q + 2) := div_pos (by linarith) hq2
      linarith
  -- Below each upper bound of `A` there is a smaller one.
  have down : ∀ b ∈ upperBounds gapSet, improve b ∈ upperBounds gapSet ∧ improve b < b := by
    intro b hb
    have h1 : (1 : ℚ) ∈ gapSet := ⟨one_pos, by norm_num⟩
    have hb0 : 0 < b := lt_of_lt_of_le one_pos (hb h1)
    have hb2 : 2 < b ^ 2 := by
      rcases lt_trichotomy (b ^ 2) 2 with h | h | h
      · have := (up b ⟨hb0, h⟩).2
        exact absurd (hb (up b ⟨hb0, h⟩).1) (not_le.mpr this)
      · exact absurd h (sq_ne_two b)
      · exact h
    have hf0 := improve_pos b hb0
    have hf2 : 2 < improve b ^ 2 := by
      have := improve_sq_sub b hb0
      have : 0 < 2 * (b ^ 2 - 2) / (b + 2) ^ 2 := div_pos (by linarith) (by positivity)
      linarith
    refine ⟨fun a ha => ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have : improve b ^ 2 < a ^ 2 := by
        exact pow_lt_pow_left₀ hlt hf0.le two_ne_zero
      linarith [ha.2]
    · have := improve_sub b hb0
      have : (2 - b ^ 2) / (b + 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm, hmax⟩
    exact absurd (hmax _ (up m hm).1) (not_le.mpr (up m hm).2)
  · rintro ⟨b, hb, hmin⟩
    exact absurd (hmin _ (down b hb).1) (not_le.mpr (down b hb).2)
  · rintro ⟨s, hs, hmin⟩
    exact absurd (hmin (down s hs).1) (not_le.mpr (down s hs).2)

/-! ### Ordered fields -/

/-- An ordered field is a set `F` with `0 ≠ 1`, two operations `+` and `·`, and a relation `<`,
such that the field rules (A1) to (A3), (M1) to (M3) and (D) hold, and the order rules:
(O1) exactly one of `x < y`, `x = y`, `y < x` holds; (O2) if `x < y` and `y < z`, then `x < z`;
(O3) if `x < y`, then `x + z < y + z`; (O4) if `x < y` and `0 < z`, then `x z < y z`.

In Lean: the field rules are the class `Field F`, and (O1) and (O2) are the class
`LinearOrder F`. The predicate states (O3) and (O4). -/
@[book "def:reals-ordered-field"]
def IsOrderedField (F : Type*) [Field F] [LinearOrder F] : Prop :=
  (∀ x y z : F, x < y → x + z < y + z) ∧ ∀ x y z : F, x < y → 0 < z → x * z < y * z

/-- Each Mathlib ordered field satisfies the rules of the book. -/
theorem isOrderedField_of_isStrictOrderedRing (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] : IsOrderedField F :=
  ⟨fun _ _ _ h => add_lt_add_of_lt_of_le h le_rfl, fun _ _ _ h hz => mul_lt_mul_of_pos_right h hz⟩

theorem isOrderedField_real : IsOrderedField ℝ :=
  isOrderedField_of_isStrictOrderedRing ℝ

theorem isOrderedField_rat : IsOrderedField ℚ :=
  isOrderedField_of_isStrictOrderedRing ℚ

section OrderedField

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Rules of order. In an ordered field, for all `x`, `y`, `z`:

1. `0 · x = 0` and `(-1) x = -x`.
2. If `x < y`, then `-y < -x`. In particular `x > 0` if and only if `-x < 0`.
3. `x² ≥ 0`, with equality only for `x = 0`. In particular `1 > 0`.
4. If `x < y` and `z < 0`, then `x z > y z`.
5. If `0 < x < y`, then `0 < 1/y < 1/x`.
6. If `x ≤ y` and `u ≤ v`, then `x + u ≤ y + v`. -/
@[book "prop:reals-order-rules"]
theorem order_rules (x y z u v : F) :
    (0 * x = 0 ∧ (-1) * x = -x) ∧
    (x < y → -y < -x) ∧ (0 < x ↔ -x < 0) ∧
    (0 ≤ x ^ 2 ∧ (x ^ 2 = 0 ↔ x = 0)) ∧ (0 : F) < 1 ∧
    (x < y → z < 0 → y * z < x * z) ∧
    (0 < x → x < y → 0 < 1 / y ∧ 1 / y < 1 / x) ∧
    (x ≤ y → u ≤ v → x + u ≤ y + v) :=
  ⟨⟨zero_mul x, neg_one_mul x⟩, neg_lt_neg, neg_lt_zero.symm,
    ⟨sq_nonneg x, pow_eq_zero_iff two_ne_zero⟩, zero_lt_one,
    fun h hz => mul_lt_mul_of_neg_right h hz,
    fun hx hxy => ⟨one_div_pos.mpr (hx.trans hxy), one_div_lt_one_div_of_lt hx hxy⟩,
    add_le_add⟩

/-- The absolute value of `x` in an ordered field is `x` if `x ≥ 0`, and `-x` if `x < 0`. The
distance between `x` and `y` is `|x - y|`. -/
@[book "def:reals-absolute-value"]
def absVal (x : F) : F :=
  if 0 ≤ x then x else -x

theorem absVal_eq_abs (x : F) : absVal x = |x| := by
  unfold absVal
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · exact (abs_of_neg (not_le.mp h)).symm

/-- Rules of absolute value. For all `x`, `y` and each `a ≥ 0`:

1. `|x| ≥ 0`, with equality only for `x = 0`, and `|-x| = |x|`.
2. `-|x| ≤ x ≤ |x|`.
3. `|x y| = |x| |y|`.
4. `|x| ≤ a` if and only if `-a ≤ x ≤ a`. The same holds with `<` in both places.

In Lean: part 4 holds for each `a`. -/
@[book "prop:reals-abs-rules"]
theorem abs_rules (x y a : F) :
    (0 ≤ |x| ∧ (|x| = 0 ↔ x = 0) ∧ |-x| = |x|) ∧
    (-|x| ≤ x ∧ x ≤ |x|) ∧
    |x * y| = |x| * |y| ∧
    ((|x| ≤ a ↔ -a ≤ x ∧ x ≤ a) ∧ (|x| < a ↔ -a < x ∧ x < a)) :=
  ⟨⟨abs_nonneg x, abs_eq_zero, abs_neg x⟩, ⟨neg_abs_le x, le_abs_self x⟩, abs_mul x y,
    ⟨abs_le, abs_lt⟩⟩

/-- Triangle inequality: for all `x` and `y` in an ordered field, `|x + y| ≤ |x| + |y|`. -/
@[book "thm:reals-triangle"]
theorem triangle (x y : F) : |x + y| ≤ |x| + |y| :=
  abs_add_le x y

end OrderedField

/-! ### Bounds, supremum and infimum -/

section Bounds

variable {F : Type*} [LinearOrder F]

/-- A number `b` is an upper bound of `A` if `a ≤ b` for each `a ∈ A`. -/
@[book "def:reals-bounded"]
def IsUpperBound (A : Set F) (b : F) : Prop :=
  ∀ a ∈ A, a ≤ b

/-- A number `b` is a lower bound of `A` if `a ≥ b` for each `a ∈ A`. -/
@[book "def:reals-bounded"]
def IsLowerBound (A : Set F) (b : F) : Prop :=
  ∀ a ∈ A, b ≤ a

/-- The set `A` is bounded above if it has an upper bound, bounded below if it has a lower bound,
and a bounded set if it has both. -/
@[book "def:reals-bounded"]
def IsBounded (A : Set F) : Prop :=
  (∃ b, IsUpperBound A b) ∧ ∃ b, IsLowerBound A b

theorem isUpperBound_iff (A : Set F) (b : F) : IsUpperBound A b ↔ b ∈ upperBounds A :=
  Iff.rfl

theorem isLowerBound_iff (A : Set F) (b : F) : IsLowerBound A b ↔ b ∈ lowerBounds A :=
  Iff.rfl

theorem exists_isUpperBound_iff (A : Set F) : (∃ b, IsUpperBound A b) ↔ BddAbove A :=
  Iff.rfl

theorem isBounded_iff (A : Set F) : IsBounded A ↔ BddAbove A ∧ BddBelow A :=
  Iff.rfl

/-- A number `s` is the supremum of `A` if `s` is an upper bound of `A`, and `s ≤ b` for each
upper bound `b` of `A`. -/
@[book "def:reals-supremum"]
def IsSupremum (A : Set F) (s : F) : Prop :=
  IsUpperBound A s ∧ ∀ b, IsUpperBound A b → s ≤ b

theorem isSupremum_iff (A : Set F) (s : F) : IsSupremum A s ↔ IsLUB A s :=
  Iff.rfl

/-- A number `t` is the infimum of `A` if `t` is a lower bound of `A`, and `t ≥ b` for each lower
bound `b` of `A`. -/
@[book "def:reals-infimum"]
def IsInfimum (A : Set F) (t : F) : Prop :=
  IsLowerBound A t ∧ ∀ b, IsLowerBound A b → b ≤ t

theorem isInfimum_iff (A : Set F) (t : F) : IsInfimum A t ↔ IsGLB A t :=
  Iff.rfl

/-- An ordered field `F` is a complete ordered field if each nonempty subset of `F` that is
bounded above has a supremum in `F`.

In Lean: the predicate states the completeness of the order. -/
@[book "def:reals-complete-field"]
def IsComplete (F : Type*) [LinearOrder F] : Prop :=
  ∀ A : Set F, A.Nonempty → (∃ b, IsUpperBound A b) → ∃ s, IsSupremum A s

end Bounds

/-- The real number system `ℝ` is a complete ordered field. Its elements are the real numbers.

In Lean: Mathlib's `ℝ`, the Cauchy completion of `ℚ`. The theorems `isOrderedField_real` and
`isComplete_real` show that it is a complete ordered field. -/
@[book "def:reals-real-numbers"]
abbrev RealNumbers : Type :=
  ℝ

theorem isComplete_real : IsComplete RealNumbers :=
  fun A hne hb => ⟨sSup A, isLUB_csSup hne hb⟩

/-- Infima exist: each nonempty subset `A` of `ℝ` that is bounded below has an infimum, and
`inf A = -sup(-A)`, where `-A = {-a : a ∈ A}`. -/
@[book "prop:reals-inf-exists"]
theorem inf_exists (A : Set ℝ) (hne : A.Nonempty) (hb : BddBelow A) :
    IsInfimum A (-sSup (-A)) := by
  rw [← Real.sInf_def]
  exact isGLB_csInf hne hb

/-- Approximation property: let `A` be a nonempty subset of `ℝ` and let `s` be an upper bound of
`A`. Then `s = sup A` if and only if for each `ε > 0` there is an `a ∈ A` with `a > s - ε`. -/
@[book "prop:reals-sup-approx"]
theorem sup_approx (A : Set ℝ) (s : ℝ) (hs : IsUpperBound A s) :
    IsSupremum A s ↔ ∀ ε > 0, ∃ a ∈ A, s - ε < a := by
  constructor
  · intro h ε hε
    by_contra hno
    push Not at hno
    have := h.2 (s - ε) hno
    linarith
  · intro h
    refine ⟨hs, fun b hb => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨a, ha, hab⟩ := h (s - b) (by linarith)
    have := hb a ha
    linarith

/-! ### The Archimedean property -/

/-- Archimedean property: for each real number `x` there is a natural number `n` with `n > x`. -/
@[book "thm:reals-archimedean"]
theorem archimedean (x : ℝ) : ∃ n : ℕ, x < n :=
  exists_nat_gt x

/-- Small reciprocals: for each `ε > 0` there is a natural number `n ≥ 1` with `1/n < ε`. Then
`1/m < ε` for every `m ≥ n` as well. -/
@[book "cor:reals-one-over-n"]
theorem one_over_n {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ 1 / (n : ℝ) < ε ∧ ∀ m : ℕ, n ≤ m → 1 / (m : ℝ) < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k + 1, Nat.le_add_left 1 k, by exact_mod_cast hk, fun m hm => ?_⟩
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hm' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hm
  calc 1 / (m : ℝ) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le hpos hm'
    _ < ε := hk

/-- The integer part of a real number `x` is the largest integer `k` with `k ≤ x`. We write it
`⌊x⌋`. It is the unique integer with `⌊x⌋ ≤ x < ⌊x⌋ + 1`.

In Lean: Mathlib's `Int.floor`. -/
@[book "def:reals-integer-part"]
noncomputable def intPart (x : ℝ) : ℤ :=
  ⌊x⌋

theorem intPart_isGreatest (x : ℝ) : IsGreatest {k : ℤ | (k : ℝ) ≤ x} (intPart x) :=
  ⟨Int.floor_le x, fun _ hk => Int.le_floor.mpr hk⟩

theorem intPart_spec (x : ℝ) :
    (intPart x : ℝ) ≤ x ∧ x < intPart x + 1 ∧
      ∀ k : ℤ, (k : ℝ) ≤ x ∧ x < k + 1 → k = intPart x :=
  ⟨Int.floor_le x, Int.lt_floor_add_one x, fun _ hk => (Int.floor_eq_iff.mpr hk).symm⟩

/-- A subset `D` of `ℝ` is dense in `ℝ` if for all real `x < y` there is a `d ∈ D` with
`x < d < y`. -/
@[book "def:reals-dense"]
def IsDenseIn (D : Set ℝ) : Prop :=
  ∀ x y : ℝ, x < y → ∃ d ∈ D, x < d ∧ d < y

/-- Density of the rationals: the set `ℚ` is dense in `ℝ`, so for all real `x < y` there is a
rational `q` with `x < q < y`. -/
@[book "thm:reals-rationals-dense"]
theorem rationals_dense : IsDenseIn (Set.range ((↑) : ℚ → ℝ)) := by
  intro x y hxy
  obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
  exact ⟨q, ⟨q, rfl⟩, hxq, hqy⟩

/-! ### Roots -/

/-- Existence of `n`-th roots: let `x > 0` be a real number and `n ≥ 1` an integer. There is
exactly one real `y > 0` with `yⁿ = x`. -/
@[book "thm:reals-nth-root"]
theorem nth_root {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) : ∃! y : ℝ, 0 < y ∧ y ^ n = x := by
  have hn0 : n ≠ 0 := by omega
  refine ⟨x ^ ((n : ℝ)⁻¹), ⟨Real.rpow_pos_of_pos hx _, Real.rpow_inv_natCast_pow hx.le hn0⟩, ?_⟩
  rintro y ⟨hy, hyx⟩
  have h := Real.rpow_inv_natCast_pow hx.le hn0
  rw [← hyx] at h ⊢
  exact (pow_left_inj₀ hy.le (Real.rpow_nonneg (pow_nonneg hy.le n) _) hn0).mp h.symm

/-! ### Intervals -/

/-- The closed interval `[a, b] = {x : a ≤ x ≤ b}`. -/
@[book "def:reals-interval"]
def closedInterval (a b : ℝ) : Set ℝ :=
  {x | a ≤ x ∧ x ≤ b}

/-- The open interval `(a, b) = {x : a < x < b}`. -/
@[book "def:reals-interval"]
def openInterval (a b : ℝ) : Set ℝ :=
  {x | a < x ∧ x < b}

theorem closedInterval_eq (a b : ℝ) : closedInterval a b = Set.Icc a b :=
  rfl

theorem openInterval_eq (a b : ℝ) : openInterval a b = Set.Ioo a b :=
  rfl

/-- The half-open intervals and the rays of the book are Mathlib's `Set.Ico`, `Set.Ioc`,
`Set.Ici`, `Set.Ioi`, `Set.Iic` and `Set.Iio`. -/
theorem other_intervals (a b : ℝ) :
    Set.Ico a b = {x | a ≤ x ∧ x < b} ∧ Set.Ioc a b = {x | a < x ∧ x ≤ b} ∧
    Set.Ici a = {x | a ≤ x} ∧ Set.Ioi a = {x | a < x} ∧
    Set.Iic b = {x | x ≤ b} ∧ Set.Iio b = {x | x < b} :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Nested interval property: let `Iₙ = [aₙ, bₙ]` be closed bounded intervals with
`I₁ ⊇ I₂ ⊇ I₃ ⊇ ⋯`. Then the intersection of all `Iₙ` is not empty. It is the interval
`[supₙ aₙ, infₙ bₙ]`. If for each `ε > 0` some `Iₙ` has length less than `ε`, the intersection is
exactly one point.

In Lean: the intervals are numbered from 0. -/
@[book "prop:reals-nested-intervals"]
theorem nested_intervals (a b : ℕ → ℝ) (hab : ∀ n, a n ≤ b n)
    (hnest : ∀ n, Set.Icc (a (n + 1)) (b (n + 1)) ⊆ Set.Icc (a n) (b n)) :
    (⋂ n, Set.Icc (a n) (b n)).Nonempty ∧
    ⋂ n, Set.Icc (a n) (b n) = Set.Icc (⨆ n, a n) (⨅ n, b n) ∧
    ((∀ ε > 0, ∃ n, b n - a n < ε) → ∃ x, ⋂ n, Set.Icc (a n) (b n) = {x}) := by
  have step : ∀ n, a n ≤ a (n + 1) ∧ b (n + 1) ≤ b n := fun n =>
    (Set.Icc_subset_Icc_iff (hab (n + 1))).mp (hnest n)
  have ha : Monotone a := monotone_nat_of_le_succ fun n => (step n).1
  have hb : Antitone b := antitone_nat_of_succ_le fun n => (step n).2
  have hle : ∀ n m, a n ≤ b m := fun n m =>
    (ha (le_max_left n m)).trans ((hab _).trans (hb (le_max_right n m)))
  have hbddA : BddAbove (Set.range a) := ⟨b 0, by rintro _ ⟨n, rfl⟩; exact hle n 0⟩
  have hbddB : BddBelow (Set.range b) := ⟨a 0, by rintro _ ⟨n, rfl⟩; exact hle 0 n⟩
  have hsup_le : (⨆ n, a n) ≤ ⨅ n, b n :=
    ciSup_le fun n => le_ciInf fun m => hle n m
  have heq : ⋂ n, Set.Icc (a n) (b n) = Set.Icc (⨆ n, a n) (⨅ n, b n) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Icc]
    constructor
    · intro h
      exact ⟨ciSup_le fun n => (h n).1, le_ciInf fun n => (h n).2⟩
    · rintro ⟨h1, h2⟩ n
      exact ⟨(le_ciSup hbddA n).trans h1, h2.trans (ciInf_le hbddB n)⟩
  refine ⟨heq ▸ Set.nonempty_Icc.mpr hsup_le, heq, fun hε => ⟨⨆ n, a n, ?_⟩⟩
  rw [heq]
  have : (⨅ n, b n) ≤ ⨆ n, a n := by
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := hε _ (sub_pos.mpr hlt)
    have h1 := le_ciSup hbddA n
    have h2 := ciInf_le hbddB n
    linarith
  rw [le_antisymm hsup_le this, Set.Icc_self]

/-! ### The reals are uncountable -/

/-- The reals are uncountable: for each sequence `x₁, x₂, x₃, …` of real numbers there is a real
number in `[0, 1]` that is not a term of the sequence. So `[0, 1]` and `ℝ` are uncountable.

In Lean: the sequence is numbered from 0. -/
@[book "thm:reals-uncountable"]
theorem reals_uncountable :
    (∀ x : ℕ → ℝ, ∃ y ∈ Set.Icc (0 : ℝ) 1, ∀ n, x n ≠ y) ∧
    ¬(Set.Icc (0 : ℝ) 1).Countable ∧ ¬Countable ℝ := by
  have hI : ¬(Set.Icc (0 : ℝ) 1).Countable := by
    intro h
    have h1 := Cardinal.mk_Icc_real (zero_lt_one' ℝ)
    have h2 := (Set.countable_iff_exists_injective.mp h)
    rw [← Cardinal.le_aleph0_iff_set_countable] at h
    rw [h1] at h
    exact absurd h (not_le.mpr Cardinal.aleph0_lt_continuum)
  refine ⟨fun x => ?_, hI, fun h => hI (Set.to_countable _)⟩
  by_contra hno
  push Not at hno
  apply hI
  refine (Set.countable_range x).mono fun y hy => ?_
  obtain ⟨n, hn⟩ := hno y hy
  exact ⟨n, hn⟩

/-! ### Constructions of the real numbers -/

/-- A Dedekind cut is a subset `α` of `ℚ` such that: `α` is not empty and `α ≠ ℚ`; if `p ∈ α`
and `q < p` is rational, then `q ∈ α`; and `α` has no largest element. -/
@[book "def:reals-dedekind-cut"]
def IsDedekindCut (α : Set ℚ) : Prop :=
  (α.Nonempty ∧ α ≠ Set.univ) ∧ (∀ p ∈ α, ∀ q : ℚ, q < p → q ∈ α) ∧ ∀ p ∈ α, ∃ r ∈ α, p < r

/-- The rationals less than a rational `r` form a Dedekind cut. -/
theorem isDedekindCut_Iio (r : ℚ) : IsDedekindCut (Set.Iio r) := by
  refine ⟨⟨⟨r - 1, by simp⟩, fun h => ?_⟩, fun p hp q hq => lt_trans hq hp, fun p hp => ?_⟩
  · have : r ∈ Set.Iio r := h ▸ Set.mem_univ r
    exact lt_irrefl r this
  · exact ⟨(p + r) / 2, by simp only [Set.mem_Iio] at hp ⊢; linarith, by
      simp only [Set.mem_Iio] at hp; linarith⟩

open ConditionallyCompleteLinearOrderedField in
/-- Uniqueness of the complete ordered field: let `F` and `G` be complete ordered fields. There is
exactly one bijection `φ : F → G` such that `φ(x + y) = φ(x) + φ(y)`, `φ(x y) = φ(x) φ(y)`, and
`x < y` implies `φ(x) < φ(y)`.

In Lean: a complete ordered field is a `Field` with a `ConditionallyCompleteLinearOrder` that is
an `IsStrictOrderedRing`. -/
@[book "prop:reals-unique-field"]
theorem unique_field (F G : Type*) [Field F] [ConditionallyCompleteLinearOrder F]
    [IsStrictOrderedRing F] [Field G] [ConditionallyCompleteLinearOrder G]
    [IsStrictOrderedRing G] :
    ∃! φ : F → G, Function.Bijective φ ∧ (∀ x y, φ (x + y) = φ x + φ y) ∧
      (∀ x y, φ (x * y) = φ x * φ y) ∧ ∀ x y, x < y → φ x < φ y := by
  let e := inducedOrderRingIso F G
  refine ⟨e, ⟨e.toEquiv.bijective, map_add e, map_mul e, fun x y h => e.toOrderIso.strictMono h⟩,
    ?_⟩
  rintro φ ⟨hbij, hadd, hmul, hlt⟩
  have hmono : StrictMono φ := fun x y h => hlt x y h
  have h0 : φ 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    linear_combination -this
  have h1 : φ 1 = 1 := by
    obtain ⟨u, hu⟩ := hbij.2 1
    have := hmul 1 u
    rw [one_mul, hu, mul_one] at this
    exact this.symm
  let f : F →+*o G :=
    { toFun := φ
      map_zero' := h0
      map_one' := h1
      map_add' := hadd
      map_mul' := hmul
      monotone' := hmono.monotone }
  have : f = e.toOrderRingHom := Subsingleton.elim _ _
  funext x
  exact DFunLike.congr_fun this x

end Math3.N1
