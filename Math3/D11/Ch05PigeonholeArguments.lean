/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Order.Interval.Finset.Nat
import Math3.Core

/-!
# D11 Chapter 5: pigeonhole arguments

This module states and proves the results of Chapter 5 of the volume D11.

* Two disjoint sets of two-digit numbers with the same sum (IMO 1972).
* The cycle lemma for integers around a circle with sum 1.
* Blichfeldt's lemma and Minkowski's theorem in the plane, from the geometry of numbers in
  Mathlib.
* The Erdős-Ginzburg-Ziv theorem, from Mathlib.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D11

open Finset

/-! ### Boxes -/

/-- **Proposition (IMO 1972, Problem 1).** From any set of ten distinct two-digit numbers, one
can select two disjoint nonempty subsets with the same sum. -/
@[book "prop:php-equal-sums"]
theorem php_equal_sums (S : Finset ℕ) (hS : S ⊆ Icc 10 99) (hc : #S = 10) :
    ∃ A ⊆ S, ∃ B ⊆ S, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      ∑ a ∈ A, a = ∑ b ∈ B, b := by
  have hmaps : ∀ X ∈ S.powerset, ∑ x ∈ X, x ∈ range 991 := by
    intro X hX
    rw [mem_powerset] at hX
    have h1 : ∑ x ∈ X, x ≤ ∑ x ∈ S, x := sum_le_sum_of_subset hX
    have h2 : ∑ x ∈ S, x ≤ ∑ _x ∈ S, 99 :=
      sum_le_sum fun x hx => (mem_Icc.1 (hS hx)).2
    rw [sum_const, hc, smul_eq_mul] at h2
    rw [mem_range]
    omega
  have hlt : #(range 991) < #S.powerset := by
    rw [card_range, card_powerset, hc]
    norm_num
  obtain ⟨X, hX, Y, hY, hXY, hsum⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (f := fun X => ∑ x ∈ X, x) hlt hmaps
  replace hsum : ∑ x ∈ X, x = ∑ x ∈ Y, x := hsum
  rw [mem_powerset] at hX hY
  have hsplit : ∀ U W : Finset ℕ, ∑ x ∈ U, x = ∑ x ∈ U \ W, x + ∑ x ∈ U ∩ W, x := by
    intro U W
    rw [← sum_sdiff (inter_subset_left : U ∩ W ⊆ U), sdiff_inter_self_left]
  have heq : ∑ x ∈ X \ Y, x = ∑ x ∈ Y \ X, x := by
    have h1 := hsplit X Y
    have h2 := hsplit Y X
    rw [inter_comm] at h2
    omega
  have hpos : ∀ U ⊆ S, ∑ x ∈ U, x = 0 → U = ∅ := by
    intro U hU h0
    rw [sum_eq_zero_iff] at h0
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have := (mem_Icc.1 (hS (hU hx))).1
    have := h0 x hx
    omega
  have hne : ∀ U W : Finset ℕ, U ⊆ S → W ⊆ S → U ≠ W → ∑ x ∈ U \ W, x = ∑ x ∈ W \ U, x →
      (U \ W).Nonempty := by
    intro U W hU hW hUW h
    rw [nonempty_iff_ne_empty]
    intro he
    rw [he, sum_empty] at h
    have h2 := hpos (W \ U) (sdiff_subset.trans hW) h.symm
    rw [sdiff_eq_empty_iff_subset] at he h2
    exact hUW (Subset.antisymm he h2)
  refine ⟨X \ Y, sdiff_subset.trans hX, Y \ X, sdiff_subset.trans hY,
    hne X Y hX hY hXY heq, hne Y X hY hX hXY.symm heq.symm, ?_, heq⟩
  rw [disjoint_left]
  intro x hx hx'
  exact (mem_sdiff.1 hx').2 (mem_sdiff.1 hx).1

/-! ### The cycle lemma -/

lemma php_window_sum (a : ℕ → ℤ) {n : ℕ} (hper : ∀ i, a (i + n) = a i) (m : ℕ) :
    ∑ i ∈ range n, a (m + i) = ∑ i ∈ range n, a i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih]
    have h := sum_range_succ (fun i => a (m + i)) n
    rw [sum_range_succ'] at h
    simp only [add_zero, hper m] at h
    have h' : ∑ i ∈ range n, a (m + (i + 1)) = ∑ i ∈ range n, a (m + 1 + i) :=
      sum_congr rfl fun i _ => by rw [show m + (i + 1) = m + 1 + i by omega]
    rw [h'] at h
    linarith

/-- **Lemma (The cycle lemma).** Let `a₀, a₁, …, a_{n-1}` be integers around a circle, with sum 1.
Then there is exactly one start `s` such that the `n` partial sums
`a_s, a_s + a_{s+1}, …, a_s + a_{s+1} + ⋯ + a_{s+n-1}` are all positive. Here the indices are
taken modulo `n`.

In Lean: the integers are a function `a` on `ℕ` with period `n`. -/
@[book "lem:php-cycle"]
theorem php_cycle (a : ℕ → ℤ) {n : ℕ} (hn : 0 < n) (hper : ∀ i, a (i + n) = a i)
    (hsum : ∑ i ∈ range n, a i = 1) :
    ∃! s, s < n ∧ ∀ k ∈ Icc 1 n, 0 < ∑ i ∈ range k, a (s + i) := by
  set S : ℕ → ℤ := fun m => ∑ i ∈ range m, a i with hS
  have hpart : ∀ s k, ∑ i ∈ range k, a (s + i) = S (s + k) - S s := by
    intro s k
    simp only [hS, sum_range_add]
    ring
  have hshift : ∀ m, S (m + n) = S m + 1 := by
    intro m
    simp only [hS, sum_range_add, php_window_sum a hper, hsum]
  simp only [hpart, sub_pos]
  -- the last place where `S` takes its least value on `0, …, n - 1`
  have hne : (range n).Nonempty := nonempty_range_iff.2 hn.ne'
  obtain ⟨t₀, ht₀, hmin⟩ := exists_min_image (range n) S hne
  set T := (range n).filter fun t => S t = S t₀ with hT
  have hTne : T.Nonempty := ⟨t₀, mem_filter.2 ⟨ht₀, rfl⟩⟩
  set s := T.max' hTne
  have hsT : s ∈ T := T.max'_mem hTne
  obtain ⟨hsn, hss⟩ := mem_filter.1 hsT
  rw [mem_range] at hsn
  have hafter : ∀ t, s < t → t < n → S s < S t := by
    intro t hst htn
    by_contra hle
    push Not at hle
    have hle' := hmin t (mem_range.2 htn)
    have hT : t ∈ T := mem_filter.2 ⟨mem_range.2 htn, le_antisymm (hle.trans hss.le) hle'⟩
    have hts : t ≤ s := T.le_max' t hT
    omega
  refine ⟨s, ⟨hsn, fun k hk => ?_⟩, fun s' ⟨hs'n, hs'⟩ => ?_⟩
  · obtain ⟨hk1, hkn⟩ := mem_Icc.1 hk
    rcases lt_or_ge (s + k) n with h | h
    · exact hafter _ (by omega) h
    · obtain ⟨t, ht⟩ : ∃ t, s + k = t + n := ⟨s + k - n, by omega⟩
      rw [ht, hshift]
      have := hmin t (mem_range.2 (by omega))
      omega
  · by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · -- `s' < s`: the start `s'` reaches `s`, and `s` comes back to `s' + n`
      have h1 := hs' (s - s') (mem_Icc.2 ⟨by omega, by omega⟩)
      rw [show s' + (s - s') = s by omega] at h1
      have h3 := hmin s' (mem_range.2 hs'n)
      omega
    · have h1 := hs' (s + n - s') (mem_Icc.2 ⟨by omega, by omega⟩)
      rw [show s' + (s + n - s') = s + n by omega, hshift] at h1
      have h2 := hafter s' h hs'n
      omega

/-! ### Area -/

/-- The integer points of the plane, as the `ℤ`-span of the standard basis of `ℝ²`. -/
noncomputable abbrev phpLattice : AddSubgroup (Fin 2 → ℝ) :=
  (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))).toAddSubgroup

instance : Countable phpLattice :=
  inferInstanceAs (Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))))

lemma php_mem_lattice {x : Fin 2 → ℝ} (hx : x ∈ phpLattice) : ∀ i, ∃ m : ℤ, x i = m := by
  intro i
  have := ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ x).1 hx i
  obtain ⟨m, hm⟩ := this
  exact ⟨m, by simpa using hm.symm⟩

lemma php_volume_fundamentalDomain :
    MeasureTheory.volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 2))) = 1 := by
  rw [ZSpan.fundamentalDomain_pi_basisFun, MeasureTheory.volume_pi_pi]
  simp

/-- **Theorem (Blichfeldt's lemma).** Let `R` be a bounded region of the plane with area more
than 1. Then `R` holds two different points `x` and `y` such that `x - y` is a lattice point.

In Lean: `R` is a measurable set of `ℝ²` with volume more than 1. It need not be bounded. -/
@[book "thm:php-blichfeldt"]
theorem php_blichfeldt {R : Set (Fin 2 → ℝ)} (hR : MeasureTheory.NullMeasurableSet R)
    (hvol : 1 < MeasureTheory.volume R) :
    ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ ∀ i, ∃ m : ℤ, x i - y i = m := by
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 2)) MeasureTheory.volume
  rw [← php_volume_fundamentalDomain] at hvol
  obtain ⟨u, v, huv, h⟩ := MeasureTheory.exists_pair_mem_lattice_not_disjoint_vadd fund hR hvol
  obtain ⟨_, ⟨x, hx, rfl⟩, z, hz, hzx⟩ := Set.not_disjoint_iff.1 h
  simp only [AddSubgroup.vadd_def, vadd_eq_add] at hzx
  refine ⟨z, hz, x, hx, fun hzx' => huv ?_, ?_⟩
  · subst hzx'
    exact Subtype.ext (add_right_cancel hzx).symm
  · have hmem : (u : Fin 2 → ℝ) - v ∈ phpLattice := phpLattice.sub_mem u.2 v.2
    intro i
    obtain ⟨m, hm⟩ := php_mem_lattice hmem i
    refine ⟨m, ?_⟩
    rw [← hm]
    have := congrFun hzx i
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    linarith

/-- **Theorem (Minkowski's theorem in the plane).** Let `R` be a bounded convex region of the
plane, symmetric about the origin, with area more than 4. Then `R` holds a lattice point other
than the origin.

In Lean: `R` is a convex set of `ℝ²`, symmetric about the origin, with volume more than 4. It
need not be bounded. -/
@[book "thm:php-minkowski"]
theorem php_minkowski {R : Set (Fin 2 → ℝ)} (h_symm : ∀ x ∈ R, -x ∈ R)
    (h_conv : Convex ℝ R) (hvol : 4 < MeasureTheory.volume R) :
    ∃ m : Fin 2 → ℤ, m ≠ 0 ∧ (fun i => (m i : ℝ)) ∈ R := by
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 2)) MeasureTheory.volume
  have h4 : MeasureTheory.volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 2))) *
      2 ^ Module.finrank ℝ (Fin 2 → ℝ) < MeasureTheory.volume R := by
    rw [php_volume_fundamentalDomain, Module.finrank_fin_fun]
    norm_num [hvol]
  obtain ⟨x, hx0, hxR⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm
      h_conv h4
  choose m hm using php_mem_lattice x.2
  refine ⟨m, fun h0 => hx0 ?_, ?_⟩
  · ext i
    simp [hm i, h0]
  · convert hxR using 1
    ext i
    exact (hm i).symm

/-! ### Remainders -/

/-- **Theorem (Erdős-Ginzburg-Ziv theorem).** Let `n ≥ 1`. Among any `2 n - 1` integers, there
are `n` whose sum is divisible by `n`.

In Lean: the integers are `a i` for `i` in a finite set `s` of at least `2 n - 1` indices. The
statement is `Int.erdos_ginzburg_ziv` of Mathlib, and it holds for `n = 0` too. -/
@[book "thm:php-egz"]
theorem php_egz {ι : Type*} {n : ℕ} {s : Finset ι} (a : ι → ℤ) (hs : 2 * n - 1 ≤ #s) :
    ∃ t ⊆ s, #t = n ∧ (n : ℤ) ∣ ∑ i ∈ t, a i :=
  Int.erdos_ginzburg_ziv a hs

end Math3.D11
