/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Analysis.SpecificLimits.Basic
import Math3.F8.Ch03Ultraproducts

/-!
# F8 Chapter 3: infinitely small numbers

This module ties Section 3.9 of the volume F8: the standard part of a finite nonstandard real
number, the description of continuity and of uniform continuity with infinitely near points, and
the theorem of Heine and Cantor.

The nonstandard real numbers of an ultrafilter `U` on `ℕ` are the classes of the sequences of real
numbers, where two sequences have the same class when they agree at almost all indices. In Lean
this is the ordered field `Filter.Germ U ℝ`. Mathlib's type `ℝ*` is the special case of one chosen
ultrafilter, and here `U` is any nonprincipal ultrafilter on `ℕ`.
-/

namespace Math3.F8

open Filter

/-! ### The field of the nonstandard real numbers -/

section Field

/-- The nonstandard real numbers for the ultrafilter `U`. -/
abbrev UlprReal (U : Ultrafilter ℕ) : Type := Germ (U : Filter ℕ) ℝ

variable {U : Ultrafilter ℕ}

/-- The class of a sequence of real numbers. -/
abbrev ulprSeq (U : Ultrafilter ℕ) (a : ℕ → ℝ) : UlprReal U := (a : Germ (U : Filter ℕ) ℝ)

/-- The real numbers as a subset of the nonstandard real numbers, by the diagonal map. -/
def ulprConst (U : Ultrafilter ℕ) : ℝ →+* UlprReal U where
  toFun r := ulprSeq U fun _ => r
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The order of the classes: `[a] < [b]` when `a(i) < b(i)` for almost all `i`. -/
theorem ulpr_seq_lt {a b : ℕ → ℝ} :
    ulprSeq U a < ulprSeq U b ↔ ∀ᶠ i in (U : Filter ℕ), a i < b i :=
  Germ.coe_lt

theorem ulpr_const_strictMono : StrictMono (ulprConst U) := fun _ _ h =>
  ulpr_seq_lt.2 (Eventually.of_forall fun _ => h)

theorem ulpr_abs_const (r : ℝ) : |ulprConst U r| = ulprConst U |r| := by
  have h0 : ulprConst U 0 = 0 := map_zero _
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg]
    exact h0 ▸ ulpr_const_strictMono.monotone h
  · rw [abs_of_nonpos h, abs_of_nonpos, map_neg]
    exact h0 ▸ ulpr_const_strictMono.monotone h

/-- A nonstandard real number `x` is finite when `|x| < r` for some real number `r`. -/
def UlprIsFinite (x : UlprReal U) : Prop :=
  ∃ r : ℝ, |x| < ulprConst U r

/-- A nonstandard real number `x` is infinitely small when `|x| < r` for each real number
`r > 0`. -/
def UlprIsSmall (x : UlprReal U) : Prop :=
  ∀ r : ℝ, 0 < r → |x| < ulprConst U r

/-- Two nonstandard real numbers are infinitely near when their difference is infinitely small. -/
def UlprNear (x y : UlprReal U) : Prop :=
  UlprIsSmall (x - y)

theorem UlprIsSmall.add {x y : UlprReal U} (hx : UlprIsSmall x) (hy : UlprIsSmall y) :
    UlprIsSmall (x + y) := fun r hr => by
  have h1 := hx (r / 2) (half_pos hr)
  have h2 := hy (r / 2) (half_pos hr)
  have h3 : ulprConst U r = ulprConst U (r / 2) + ulprConst U (r / 2) := by
    rw [← map_add, add_halves]
  rw [h3]
  exact (abs_add_le x y).trans_lt (add_lt_add h1 h2)

theorem UlprIsFinite.mul_small {x y : UlprReal U} (hx : UlprIsFinite x) (hy : UlprIsSmall y) :
    UlprIsSmall (x * y) := fun r hr => by
  obtain ⟨s, hs⟩ := hx
  have hs0 : 0 < s := by
    have h1 : ulprConst U 0 < ulprConst U s := by
      rw [map_zero]
      exact (abs_nonneg x).trans_lt hs
    exact ulpr_const_strictMono.lt_iff_lt.1 h1
  have h2 := hy (r / s) (div_pos hr hs0)
  have h3 : ulprConst U r = ulprConst U s * ulprConst U (r / s) := by
    rw [← map_mul, mul_div_cancel₀ r hs0.ne']
  rw [h3, abs_mul]
  exact mul_lt_mul'' hs h2 (abs_nonneg x) (abs_nonneg y)

theorem UlprIsFinite.add {x y : UlprReal U} (hx : UlprIsFinite x) (hy : UlprIsFinite y) :
    UlprIsFinite (x + y) := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨s, hs⟩ := hy
  refine ⟨r + s, ?_⟩
  rw [map_add]
  exact (abs_add_le x y).trans_lt (add_lt_add hr hs)

theorem UlprIsFinite.mul {x y : UlprReal U} (hx : UlprIsFinite x) (hy : UlprIsFinite y) :
    UlprIsFinite (x * y) := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨s, hs⟩ := hy
  refine ⟨r * s, ?_⟩
  rw [map_mul, abs_mul]
  exact mul_lt_mul'' hr hs (abs_nonneg x) (abs_nonneg y)

theorem ulpr_finite_const (r : ℝ) : UlprIsFinite (ulprConst U r) :=
  ⟨|r| + 1, by rw [ulpr_abs_const]; exact ulpr_const_strictMono (lt_add_one _)⟩

theorem UlprIsSmall.finite {x : UlprReal U} (hx : UlprIsSmall x) : UlprIsFinite x :=
  ⟨1, hx 1 one_pos⟩

theorem UlprNear.symm {x y : UlprReal U} (h : UlprNear x y) : UlprNear y x := fun r hr => by
  rw [abs_sub_comm]
  exact h r hr

theorem UlprNear.trans {x y z : UlprReal U} (h : UlprNear x y) (h' : UlprNear y z) :
    UlprNear x z := by
  have h1 := UlprIsSmall.add h h'
  rwa [sub_add_sub_cancel] at h1

/-- Two real numbers that are infinitely near are equal. -/
theorem ulpr_near_const {r s : ℝ} (h : UlprNear (ulprConst U r) (ulprConst U s)) : r = s := by
  by_contra hne
  have h1 := h |r - s| (abs_pos.2 (sub_ne_zero.2 hne))
  rw [← map_sub, ulpr_abs_const] at h1
  exact lt_irrefl _ h1

/-- A finite nonstandard real number is infinitely near a real number. -/
theorem ulpr_exists_near {x : UlprReal U} (hx : UlprIsFinite x) :
    ∃ r : ℝ, UlprNear x (ulprConst U r) := by
  obtain ⟨r₀, hr₀⟩ := hx
  have hlt := abs_lt.1 hr₀
  let S : Set ℝ := {s | ulprConst U s ≤ x}
  have hne : S.Nonempty := ⟨-r₀, by
    change ulprConst U (-r₀) ≤ x
    rw [map_neg]
    exact hlt.1.le⟩
  have hbdd : BddAbove S := ⟨r₀, fun s hs =>
    (ulpr_const_strictMono.lt_iff_lt.1 (lt_of_le_of_lt hs hlt.2)).le⟩
  refine ⟨sSup S, fun t ht => ?_⟩
  have h1 : x < ulprConst U (sSup S + t) := by
    by_contra hcon
    have h2 : sSup S + t ≤ sSup S := le_csSup hbdd (not_lt.1 hcon)
    linarith
  obtain ⟨s, hs, hst⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) ht)
  have h3 : ulprConst U (sSup S - t) < x := (ulpr_const_strictMono hst).trans_le hs
  rw [map_add] at h1
  rw [map_sub] at h3
  exact abs_lt.2 ⟨by linarith, by linarith⟩

open Classical in
/-- The standard part of a nonstandard real number: the real number near it when it is finite, and
`0` otherwise. -/
noncomputable def ulprStd (x : UlprReal U) : ℝ :=
  if h : ∃ r : ℝ, UlprNear x (ulprConst U r) then h.choose else 0

theorem ulpr_near_std {x : UlprReal U} (hx : UlprIsFinite x) :
    UlprNear x (ulprConst U (ulprStd x)) := by
  have h := ulpr_exists_near hx
  rw [ulprStd, dite_eq_left h]
  exact h.choose_spec

theorem ulpr_std_eq {x : UlprReal U} {r : ℝ} (h : UlprNear x (ulprConst U r)) : ulprStd x = r := by
  have h1 : ∃ r : ℝ, UlprNear x (ulprConst U r) := ⟨r, h⟩
  rw [ulprStd, dite_eq_left h1]
  exact ulpr_near_const (h1.choose_spec.symm.trans h)

/-- **Proposition (Standard part).**

1. For each finite `x ∈ ℝ*` there is exactly one real number `r` with `x ≈ r`. It is called the
standard part of `x`, written `st(x)`.
2. Let `x` and `y` be finite. Then `x + y` and `x y` are finite, `st(x + y) = st(x) + st(y)` and
`st(x y) = st(x) st(y)`. If `x ≤ y`, then `st(x) ≤ st(y)`.

In Lean: `ulprStd x` is the standard part, and the second part of the first claim says that it is
the number `r`. The statement holds for each ultrafilter on `ℕ`. -/
@[book "prop:ulpr-standard-part"]
theorem ulpr_standard_part :
    (∀ x : UlprReal U, UlprIsFinite x →
      (∃! r : ℝ, UlprNear x (ulprConst U r)) ∧ UlprNear x (ulprConst U (ulprStd x))) ∧
    ∀ x y : UlprReal U, UlprIsFinite x → UlprIsFinite y →
      UlprIsFinite (x + y) ∧ UlprIsFinite (x * y) ∧ ulprStd (x + y) = ulprStd x + ulprStd y ∧
        ulprStd (x * y) = ulprStd x * ulprStd y ∧ (x ≤ y → ulprStd x ≤ ulprStd y) := by
  refine ⟨fun x hx => ⟨⟨ulprStd x, ulpr_near_std hx, fun r hr => (ulpr_std_eq hr).symm⟩,
    ulpr_near_std hx⟩, fun x y hx hy => ⟨hx.add hy, hx.mul hy, ?_, ?_, fun hxy => ?_⟩⟩
  · refine ulpr_std_eq ?_
    have h1 := UlprIsSmall.add (ulpr_near_std hx) (ulpr_near_std hy)
    rwa [← add_sub_add_comm, ← map_add] at h1
  · refine ulpr_std_eq ?_
    have h1 : UlprIsSmall (x * (y - ulprConst U (ulprStd y)) +
        ulprConst U (ulprStd y) * (x - ulprConst U (ulprStd x))) :=
      (hx.mul_small (ulpr_near_std hy)).add ((ulpr_finite_const _).mul_small (ulpr_near_std hx))
    have h2 : x * (y - ulprConst U (ulprStd y)) +
        ulprConst U (ulprStd y) * (x - ulprConst U (ulprStd x)) =
          x * y - ulprConst U (ulprStd x * ulprStd y) := by
      rw [map_mul]
      ring
    rwa [h2] at h1
  · by_contra hcon
    have h1 : 0 < (ulprStd x - ulprStd y) / 2 := half_pos (sub_pos.2 (not_le.1 hcon))
    have h2 := (abs_lt.1 (ulpr_near_std hx _ h1)).1
    have h3 := (abs_lt.1 (ulpr_near_std hy _ h1)).2
    have h4 : ulprConst U (ulprStd x) - ulprConst U ((ulprStd x - ulprStd y) / 2) =
        ulprConst U (ulprStd y) + ulprConst U ((ulprStd x - ulprStd y) / 2) := by
      rw [← map_sub, ← map_add]
      congr 1
      ring
    linarith

end Field

/-! ### The extension of a function -/

section Extension

variable (U : Ultrafilter ℕ) {A : Set ℝ}

/-- The set `*A` of the classes `[a]` with `a(i) ∈ A` for almost all `i`. -/
def ulprStar (A : Set ℝ) : Set (UlprReal U) :=
  {x | ∃ a : ℕ → ℝ, (∀ᶠ i in (U : Filter ℕ), a i ∈ A) ∧ ulprSeq U a = x}

variable {U}

/-- Each element of `*A` is the class of a sequence with all values in `A`. -/
theorem ulpr_exists_inside (x : ulprStar U A) :
    ∃ a : ℕ → A, ulprSeq U (fun i => (a i : ℝ)) = x := by
  classical
  obtain ⟨x, a, ha, rfl⟩ := x
  obtain ⟨i₀, hi₀⟩ := ha.exists
  refine ⟨fun i => if h : a i ∈ A then ⟨a i, h⟩ else ⟨a i₀, hi₀⟩, Germ.coe_eq.2 ?_⟩
  refine ha.mono fun i hi => ?_
  have hb : (if h : a i ∈ A then (⟨a i, h⟩ : A) else ⟨a i₀, hi₀⟩) = ⟨a i, hi⟩ := dite_eq_left hi
  exact congrArg Subtype.val hb

/-- The class of a sequence with all values in `A` is in `*A`. -/
theorem ulpr_seq_mem (a : ℕ → A) : ulprSeq U (fun i => (a i : ℝ)) ∈ ulprStar U A :=
  ⟨_, Eventually.of_forall fun i => (a i).2, rfl⟩

/-- The function `*f : *A → ℝ*` of a function `f : A → ℝ`. By `ulpr_starMap_seq` its value at
the class of `a` is the class of `i ↦ f(a(i))`. -/
noncomputable def ulprStarMap (f : A → ℝ) (x : ulprStar U A) : UlprReal U :=
  ulprSeq U fun i => f ((ulpr_exists_inside x).choose i)

/-- The value of `*f` at `[a]` is the class of `i ↦ f(a(i))`, for each sequence `a` in `A`. -/
theorem ulpr_starMap_seq (f : A → ℝ) (a : ℕ → A) :
    ulprStarMap f ⟨_, ulpr_seq_mem (U := U) a⟩ = ulprSeq U fun i => f (a i) := by
  have h1 := (ulpr_exists_inside (⟨_, ulpr_seq_mem (U := U) a⟩ : ulprStar U A)).choose_spec
  have h2 : ∀ᶠ i in (U : Filter ℕ),
      ((ulpr_exists_inside (⟨_, ulpr_seq_mem (U := U) a⟩ : ulprStar U A)).choose i : ℝ) = a i :=
    Germ.coe_eq.1 h1
  exact Germ.coe_eq.2 (h2.mono fun i hi => congrArg f (Subtype.ext hi))

/-- Two classes are infinitely near when for each real `r > 0` the difference is below `r` at
almost all indices. -/
theorem ulpr_near_seq {a b : ℕ → ℝ} : UlprNear (ulprSeq U a) (ulprSeq U b) ↔
    ∀ r : ℝ, 0 < r → ∀ᶠ i in (U : Filter ℕ), |a i - b i| < r := by
  refine forall_congr' fun r => imp_congr Iff.rfl ?_
  rw [Germ.abs_def]
  exact ulpr_seq_lt (a := fun i => |a i - b i|) (b := fun _ => r)

end Extension

/-! ### Continuity -/

section Continuity

variable {U : Ultrafilter ℕ} {A : Set ℝ}

/-- A nonprincipal ultrafilter contains each set of the form `{i : 1 / (i + 1) < r}` with
`r > 0`. -/
theorem ulpr_eventually_small (hU : UlprIsNonprincipal U) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i : ℕ in (U : Filter ℕ), 1 / ((i : ℝ) + 1) < r := by
  have h1 : (U : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ ulpr_nonprincipal_iff.1 hU
  exact h1 ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds hr))

/-- **Theorem (Continuity with infinitely near points).** Let `A ⊆ ℝ` be nonempty and `f : A → ℝ`.

1. `f` is continuous at `a ∈ A` if and only if `*f(x) ≈ f(a)` for each `x ∈ *A` with `x ≈ a`.
2. `f` is uniformly continuous on `A` if and only if `*f(x) ≈ *f(y)` for all `x, y ∈ *A` with
`x ≈ y`.

In Lean: `U` is any nonprincipal ultrafilter on `ℕ`. The set `A` can be empty. -/
@[book "thm:ulpr-continuity"]
theorem ulpr_continuity (hU : UlprIsNonprincipal U) (f : A → ℝ) :
    (∀ a : A, ContinuousAt f a ↔ ∀ x : ulprStar U A, UlprNear (x : UlprReal U) (ulprConst U a) →
      UlprNear (ulprStarMap f x) (ulprConst U (f a))) ∧
    (UniformContinuous f ↔ ∀ x y : ulprStar U A, UlprNear (x : UlprReal U) y →
      UlprNear (ulprStarMap f x) (ulprStarMap f y)) := by
  constructor
  · intro a
    rw [Metric.continuousAt_iff]
    constructor
    · intro h x hx
      obtain ⟨b, hb⟩ := ulpr_exists_inside x
      obtain rfl : x = ⟨_, ulpr_seq_mem b⟩ := Subtype.ext hb.symm
      rw [ulpr_starMap_seq]
      refine ulpr_near_seq.2 fun e he => ?_
      obtain ⟨d, hd, hdf⟩ := h e he
      exact (ulpr_near_seq.1 hx d hd).mono fun i hi => hdf hi
    · intro h
      by_contra hcon
      push Not at hcon
      obtain ⟨e, he, hcon⟩ := hcon
      choose b hb hbe using fun i : ℕ => hcon (1 / ((i : ℝ) + 1)) Nat.one_div_pos_of_nat
      have h1 := h ⟨_, ulpr_seq_mem b⟩ (ulpr_near_seq.2 fun r hr =>
        (ulpr_eventually_small hU hr).mono fun i hi => (hb i).trans hi)
      rw [ulpr_starMap_seq] at h1
      obtain ⟨i, hi⟩ := (ulpr_near_seq.1 h1 e he).exists
      exact absurd hi (not_lt.2 (hbe i))
  · rw [Metric.uniformContinuous_iff]
    constructor
    · intro h x y hxy
      obtain ⟨b, hb⟩ := ulpr_exists_inside x
      obtain rfl : x = ⟨_, ulpr_seq_mem b⟩ := Subtype.ext hb.symm
      obtain ⟨c, hc⟩ := ulpr_exists_inside y
      obtain rfl : y = ⟨_, ulpr_seq_mem c⟩ := Subtype.ext hc.symm
      rw [ulpr_starMap_seq, ulpr_starMap_seq]
      refine ulpr_near_seq.2 fun e he => ?_
      obtain ⟨d, hd, hdf⟩ := h e he
      exact (ulpr_near_seq.1 hxy d hd).mono fun i hi => hdf hi
    · intro h
      by_contra hcon
      push Not at hcon
      obtain ⟨e, he, hcon⟩ := hcon
      choose b c hb hbe using fun i : ℕ => hcon (1 / ((i : ℝ) + 1)) Nat.one_div_pos_of_nat
      have h1 := h ⟨_, ulpr_seq_mem b⟩ ⟨_, ulpr_seq_mem c⟩ (ulpr_near_seq.2 fun r hr =>
        (ulpr_eventually_small hU hr).mono fun i hi => (hb i).trans hi)
      rw [ulpr_starMap_seq, ulpr_starMap_seq] at h1
      obtain ⟨i, hi⟩ := (ulpr_near_seq.1 h1 e he).exists
      exact absurd hi (not_lt.2 (hbe i))

/-- **Corollary (Heine and Cantor).** A continuous function `f : [a, b] → ℝ` is uniformly
continuous.

In Lean: the proof is that of the book, with the standard part. -/
@[book "cor:ulpr-heine-cantor"]
theorem ulpr_heine_cantor {a b : ℝ} (f : Set.Icc a b → ℝ) (hf : Continuous f) :
    UniformContinuous f := by
  obtain ⟨U, hU, -⟩ := ulpr_exists_nonprincipal (Set.infinite_univ (α := ℕ))
  refine (ulpr_continuity hU f).2.2 fun x y hxy => ?_
  obtain ⟨c, hc⟩ := ulpr_exists_inside x
  have hfin : UlprIsFinite (x : UlprReal U) := by
    refine ⟨|a| + |b| + 1, ?_⟩
    rw [← hc, Germ.abs_def]
    refine ulpr_seq_lt (a := fun i => |(c i : ℝ)|) (b := fun _ => |a| + |b| + 1) |>.2
      (Eventually.of_forall fun i => abs_lt.2 ⟨?_, ?_⟩)
    · linarith [(c i).2.1, neg_abs_le a, abs_nonneg b]
    · linarith [(c i).2.2, le_abs_self b, abs_nonneg a]
  obtain ⟨r, hr⟩ := ulpr_exists_near hfin
  have hr' : ∀ e : ℝ, 0 < e → ∀ᶠ i in (U : Filter ℕ), |(c i : ℝ) - r| < e :=
    (ulpr_near_seq (b := fun _ => r)).1 (hc.symm ▸ hr)
  have hmem : r ∈ Set.Icc a b := by
    constructor
    · by_contra hcon
      obtain ⟨i, hi⟩ := (hr' (a - r) (sub_pos.2 (not_le.1 hcon))).exists
      linarith [(abs_lt.1 hi).2, (c i).2.1]
    · by_contra hcon
      obtain ⟨i, hi⟩ := (hr' (r - b) (sub_pos.2 (not_le.1 hcon))).exists
      linarith [(abs_lt.1 hi).1, (c i).2.2]
  have hcont := ((ulpr_continuity hU f).1 ⟨r, hmem⟩).1 hf.continuousAt
  exact (hcont x hr).trans (hcont y (hxy.symm.trans hr)).symm

end Continuity

end Math3.F8
