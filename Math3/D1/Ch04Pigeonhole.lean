/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Order.OrderIsoNat
import Math3.D1.Ch01Counting

/-!
# D1 Chapter 4: The pigeonhole principle

This module states and proves the results of Chapter 4 of the volume D1.

* The pigeonhole principle for a map between finite sets, from Mathlib's
  `Finset.exists_ne_map_eq_of_card_lt_of_maps_to`.
* The ceiling of a real number, Mathlib's `Int.ceil`, and the general pigeonhole principle with
  the bound `⌈m/n⌉`. Some number is at least the average, and some number is at most it.
* Three classic uses: a block with sum divisible by `n`, by the remainders of the partial sums;
  a divisor pair among `n + 1` numbers of `{1, ..., 2n}`, by the odd parts.
* Dirichlet's approximation theorem, from `Real.exists_int_int_abs_mul_sub_le`, and the
  infinitely many good fractions of an irrational number.
* The theorem of Erdős and Szekeres with the proof of Seidenberg, its corollary on monotone
  subsequences of length about `√N`, and patience sorting as a program that runs, with the proof
  that it finds a longest increasing subsequence.
* The infinite pigeonhole principle, constant subsequences, and infinite monotone subsequences.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D1

open Finset Function

/-! ### The principle -/

/-- Let `A` and `B` be finite sets with `|A| > |B|`, and let `f : A → B` be a function. Then there
are two elements `a ≠ a'` of `A` with `f(a) = f(a')`. In words: if more than `n` objects go into
`n` boxes, some box receives at least two objects.

In Lean: `A` and `B` are `Finset`s, and `f` is a map of the types that sends `A` into `B`. -/
@[book "thm:pigeonhole"]
theorem pig_pigeonhole {α β : Type*} (A : Finset α) (B : Finset β) (f : α → β)
    (hf : ∀ a ∈ A, f a ∈ B) (h : B.card < A.card) : ∃ a ∈ A, ∃ a' ∈ A, a ≠ a' ∧ f a = f a' :=
  Finset.exists_ne_map_eq_of_card_lt_of_maps_to h fun a ha => hf a ha

/-- The pigeonhole principle for finite types, Mathlib's `Fintype.exists_ne_map_eq_of_card_lt`. -/
theorem pig_pigeonhole_fintype {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (h : Fintype.card β < Fintype.card α) : ∃ a a', a ≠ a' ∧ f a = f a' :=
  Fintype.exists_ne_map_eq_of_card_lt f h

/-! ### The general form -/

/-- The ceiling `⌈x⌉` of a real number `x` is the smallest integer `c` with `c ≥ x`.

In Lean: this is Mathlib's `Int.ceil`; `pigCeil_isLeast` says that it is the smallest such
integer. -/
@[book "def:pig-ceiling"]
noncomputable def pigCeil (x : ℝ) : ℤ :=
  ⌈x⌉

/-- The ceiling is the smallest integer `c` with `c ≥ x`. -/
theorem pigCeil_isLeast (x : ℝ) : IsLeast {c : ℤ | x ≤ c} (pigCeil x) :=
  ⟨Int.le_ceil x, fun _ hc => Int.ceil_le.2 hc⟩

/-- The two facts of the book: `⌈x⌉ - 1 < x ≤ ⌈x⌉`, and `c ≥ x` exactly when `c ≥ ⌈x⌉` for an
integer `c`. -/
theorem pigCeil_facts (x : ℝ) :
    ((pigCeil x : ℝ) - 1 < x ∧ x ≤ pigCeil x) ∧ ∀ c : ℤ, x ≤ c ↔ pigCeil x ≤ c :=
  ⟨⟨by have := Int.ceil_lt_add_one x; unfold pigCeil; linarith, Int.le_ceil x⟩,
    fun _ => Int.ceil_le.symm⟩

/-- Let `f : A → B` be a function between finite sets, with `|A| = m` and `|B| = n ≥ 1`. Then
some `b ∈ B` has at least `⌈m/n⌉` elements `a` with `f(a) = b`. In words: if `m` objects go into
`n` boxes, some box receives at least `⌈m/n⌉` objects.

In Lean: `A` and `B` are `Finset`s, and the fiber of `b` is `A.filter (f · = b)`. -/
@[book "thm:pigeonhole-general"]
theorem pig_pigeonhole_general {α β : Type*} [DecidableEq β] (A : Finset α) (B : Finset β)
    (f : α → β) (hf : ∀ a ∈ A, f a ∈ B) (hB : 1 ≤ B.card) :
    ∃ b ∈ B, pigCeil ((A.card : ℝ) / B.card) ≤ ((A.filter fun a => f a = b).card : ℤ) := by
  have hB' : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨b, hb, h⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hf
    (Finset.card_pos.1 hB) (M := ℝ) (b := (A.card : ℝ) / B.card)
    (by rw [nsmul_eq_mul]; exact (mul_div_cancel₀ _ hB').le)
  refine ⟨b, hb, Int.ceil_le.2 ?_⟩
  rw [Int.cast_natCast]
  exact h

/-- Let `x₁, ..., xₙ` be real numbers with average `μ = (x₁ + ... + xₙ)/n`. Then `xᵢ ≥ μ` for
some `i`, and `xⱼ ≤ μ` for some `j`.

In Lean: the numbers are a map `x : Fin n → ℝ`, and `n ≥ 1` so that the average is defined. -/
@[book "prop:pig-average"]
theorem pig_average {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    (∃ i, (∑ k, x k) / n ≤ x i) ∧ ∃ j, x j ≤ (∑ k, x k) / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum : ∑ _k : Fin n, (∑ k, x k) / n = ∑ k, x k := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn']
  constructor
  · obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hne (f := fun _ => (∑ k, x k) / n)
      (g := x) hsum.le
    exact ⟨i, hi⟩
  · obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le hne (f := x)
      (g := fun _ => (∑ k, x k) / n) hsum.ge
    exact ⟨j, hj⟩

/-! ### Classic uses -/

/-- Let `a₁, ..., aₙ` be integers. Then there are indices `0 ≤ i < j ≤ n` such that the block
sum `a_{i+1} + a_{i+2} + ... + a_j` is divisible by `n`.

In Lean: the integers are a map `a : ℕ → ℤ`, of which only `a 1, ..., a n` matter, the block sum
is the sum over `Finset.Ioc i j`, and `n ≥ 1`. -/
@[book "prop:pig-block-sum"]
theorem pig_block_sum {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℤ) :
    ∃ i j, i < j ∧ j ≤ n ∧ (n : ℤ) ∣ ∑ k ∈ Finset.Ioc i j, a k := by
  let s : ℕ → ℤ := fun k => ∑ l ∈ Finset.Ioc 0 k, a l
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (n + 1)) (t := Finset.Ico (0 : ℤ) n) (f := fun k => s k % n)
    (by simp) (fun k _ => by
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩)
  have hi' : i < n + 1 := Finset.mem_range.1 hi
  have hj' : j < n + 1 := Finset.mem_range.1 hj
  have key : ∀ i j, i < j → s i % n = s j % n → (n : ℤ) ∣ ∑ k ∈ Finset.Ioc i j, a k := by
    intro i j hij h
    have hd : (n : ℤ) ∣ s j - s i := Int.ModEq.dvd h
    have hc := Finset.sum_Ioc_consecutive a (Nat.zero_le i) hij.le
    have : ∑ k ∈ Finset.Ioc i j, a k = s j - s i := by
      simp only [s]
      linarith
    rw [this]
    exact hd
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, by omega, key i j h heq⟩
  · exact ⟨j, i, h, by omega, key j i h heq.symm⟩

/-- Among any `n + 1` numbers from `{1, 2, ..., 2n}`, one divides another.

In Lean: the numbers form a `Finset` `S ⊆ {1, ..., 2n}` with `n + 1` elements. -/
@[book "prop:divisor-pair"]
theorem pig_divisor_pair {n : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * n))
    (hcard : S.card = n + 1) : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∣ y := by
  have hodd : ∀ x ∈ S, ¬ 2 ∣ ordCompl[2] x ∧ ordCompl[2] x ≤ 2 * n := by
    intro x hx
    have hx' := Finset.mem_Icc.1 (hS hx)
    exact ⟨Nat.not_dvd_ordCompl Nat.prime_two (by omega), (Nat.ordCompl_le x 2).trans hx'.2⟩
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := S) (t := Finset.range n) (f := fun x => ordCompl[2] x / 2) (by simp [hcard])
    (fun x hx => by
      have h := hodd x hx
      simp only [Finset.coe_range, Set.mem_Iio]
      generalize ordCompl[2] x = m at h
      omega)
  have hm : ordCompl[2] x = ordCompl[2] y := by
    have h1 := hodd x hx
    have h2 := hodd y hy
    generalize ordCompl[2] x = mx at h1 heq ⊢
    generalize ordCompl[2] y = my at h2 heq ⊢
    omega
  have hx' := Nat.ordProj_mul_ordCompl_eq_self x 2
  have hy' := Nat.ordProj_mul_ordCompl_eq_self y 2
  rcases le_total (x.factorization 2) (y.factorization 2) with hab | hab
  · refine ⟨x, hx, y, hy, hxy, ?_⟩
    calc x = 2 ^ x.factorization 2 * ordCompl[2] y := by rw [← hm, hx']
      _ ∣ 2 ^ y.factorization 2 * ordCompl[2] y :=
        Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hab) _
      _ = y := hy'
  · refine ⟨y, hy, x, hx, hxy.symm, ?_⟩
    calc y = 2 ^ y.factorization 2 * ordCompl[2] x := by rw [hm, hy']
      _ ∣ 2 ^ x.factorization 2 * ordCompl[2] x :=
        Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hab) _
      _ = x := hx'

/-! ### Dirichlet's approximation theorem -/

/-- Let `α` be a real number and `n ≥ 1` an integer. Then there are integers `p` and `q` with
`1 ≤ q ≤ n` and `|qα - p| ≤ 1/(n + 1)`.

In Lean: this is Mathlib's `Real.exists_int_int_abs_mul_sub_le`. -/
@[book "thm:dirichlet-approximation"]
theorem pig_dirichlet_approximation (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ p q : ℤ, 1 ≤ q ∧ q ≤ n ∧ |q * α - p| ≤ 1 / (n + 1) := by
  obtain ⟨p, q, hq, hqn, h⟩ := Real.exists_int_int_abs_mul_sub_le α (n := n) (by omega)
  exact ⟨p, q, by omega, hqn, h⟩

/-- Let `α` be an irrational number. Then there are infinitely many fractions `p/q`, with
integers `p` and `q ≥ 1`, such that `|α - p/q| < 1/q²`.

In Lean: the fractions are rational numbers `r`, in lowest terms with the denominator
`r.den ≥ 1`; this is Mathlib's `Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational`. -/
@[book "cor:pig-dirichlet-infinite"]
theorem pig_dirichlet_infinite {α : ℝ} (hα : Irrational α) :
    {r : ℚ | |α - r| < 1 / (r.den : ℝ) ^ 2}.Infinite :=
  Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα

/-! ### The theorem of Erdős and Szekeres -/

section ErdosSzekeres

variable {β : Type*} [LinearOrder β]

/-- The lengths of the increasing subsequences of `f` that end at the place `i`. -/
def pigIncEndSet {n : ℕ} (f : Fin n → β) (i : Fin n) : Set ℕ :=
  {k | ∃ t : Finset (Fin n), i ∈ t ∧ (∀ j ∈ t, j ≤ i) ∧ StrictMonoOn f t ∧ t.card = k}

/-- Seidenberg's label `uᵢ`: the length of a longest increasing subsequence of `f` that ends at
the place `i`. A subsequence is a set `t` of places, and it ends at `i` when `i` is its largest
place. -/
noncomputable def pigIncEnd {n : ℕ} (f : Fin n → β) (i : Fin n) : ℕ :=
  sSup (pigIncEndSet f i)

theorem pigIncEnd_bdd {n : ℕ} (f : Fin n → β) (i : Fin n) : BddAbove (pigIncEndSet f i) := by
  refine ⟨n, ?_⟩
  rintro k ⟨t, -, -, -, rfl⟩
  simpa using Finset.card_le_univ t

theorem pig_strictMonoOn_singleton {n : ℕ} (f : Fin n → β) (i : Fin n) :
    StrictMonoOn f (({i} : Finset (Fin n)) : Set (Fin n)) := by
  intro a ha b hb hab
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
  subst ha hb
  exact absurd hab (lt_irrefl _)

/-- A longest increasing subsequence that ends at `i` exists. -/
theorem pigIncEnd_spec {n : ℕ} (f : Fin n → β) (i : Fin n) :
    ∃ t : Finset (Fin n), i ∈ t ∧ (∀ j ∈ t, j ≤ i) ∧ StrictMonoOn f t ∧
      t.card = pigIncEnd f i := by
  have hne : (pigIncEndSet f i).Nonempty := by
    refine ⟨1, {i}, Finset.mem_singleton_self i, ?_, pig_strictMonoOn_singleton f i, rfl⟩
    intro j hj
    rw [Finset.mem_singleton.1 hj]
  exact Nat.sSup_mem hne (pigIncEnd_bdd f i)

/-- Each increasing subsequence that ends at `i` has length at most `uᵢ`. -/
theorem pigIncEnd_le {n : ℕ} (f : Fin n → β) (i : Fin n) (t : Finset (Fin n)) (hi : i ∈ t)
    (ht : ∀ j ∈ t, j ≤ i) (hmono : StrictMonoOn f t) : t.card ≤ pigIncEnd f i :=
  le_csSup (pigIncEnd_bdd f i) ⟨t, hi, ht, hmono, rfl⟩

theorem pigIncEnd_pos {n : ℕ} (f : Fin n → β) (i : Fin n) : 1 ≤ pigIncEnd f i := by
  have h := pigIncEnd_le f i ({i} : Finset (Fin n)) (Finset.mem_singleton_self i)
    (fun j hj => (Finset.mem_singleton.1 hj).le)
    (pig_strictMonoOn_singleton f i)
  simpa using h

/-- The key step of Seidenberg's proof: if `i < j` and `aᵢ < aⱼ`, then `uᵢ < uⱼ`. -/
theorem pigIncEnd_lt {n : ℕ} {f : Fin n → β} {i j : Fin n} (hij : i < j) (hf : f i < f j) :
    pigIncEnd f i < pigIncEnd f j := by
  obtain ⟨t, hit, hti, hmono, hcard⟩ := pigIncEnd_spec f i
  have hjt : j ∉ t := fun hj => absurd (hti j hj) (not_le.2 hij)
  have hle := pigIncEnd_le f j (insert j t) (Finset.mem_insert_self j t) ?_ ?_
  · rw [Finset.card_insert_of_notMem hjt, hcard] at hle
    omega
  · intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact le_rfl
    · exact (hti k hk).trans hij.le
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd hab (lt_irrefl _)
    · exact absurd ((hti b hb).trans hij.le) (not_le.2 hab)
    · exact lt_of_le_of_lt (hmono.monotoneOn ha hit (hti a ha)) hf
    · exact hmono ha hb hab

/-- The theorem of Erdős and Szekeres for `n > rs` terms, in the form of Mathlib's archive: a
sequence of more than `rs` distinct terms has an increasing subsequence of length `r + 1` or a
decreasing subsequence of length `s + 1`. -/
theorem pig_erdos_szekeres_of_lt {r s n : ℕ} {f : Fin n → β} (hf : Injective f)
    (hn : r * s < n) :
    (∃ t : Finset (Fin n), t.card = r + 1 ∧ StrictMonoOn f t) ∨
      ∃ t : Finset (Fin n), t.card = s + 1 ∧ StrictAntiOn f t := by
  let g : Fin n → βᵒᵈ := OrderDual.toDual ∘ f
  by_cases hu : ∃ i, r < pigIncEnd f i
  · left
    obtain ⟨i, hi⟩ := hu
    obtain ⟨t, -, -, hmono, hcard⟩ := pigIncEnd_spec f i
    obtain ⟨t', ht', hc'⟩ := Finset.exists_subset_card_eq (show r + 1 ≤ t.card by omega)
    exact ⟨t', hc', hmono.mono (Finset.coe_subset.2 ht')⟩
  by_cases hd : ∃ i, s < pigIncEnd g i
  · right
    obtain ⟨i, hi⟩ := hd
    obtain ⟨t, -, -, hmono, hcard⟩ := pigIncEnd_spec g i
    obtain ⟨t', ht', hc'⟩ := Finset.exists_subset_card_eq (show s + 1 ≤ t.card by omega)
    exact ⟨t', hc', strictMonoOn_toDual_comp_iff.1 (hmono.mono (Finset.coe_subset.2 ht'))⟩
  simp only [not_exists, not_lt] at hu hd
  exfalso
  obtain ⟨i, -, j, -, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.univ) (t := Finset.Icc 1 r ×ˢ Finset.Icc 1 s)
    (f := fun i => (pigIncEnd f i, pigIncEnd g i)) (by simpa using hn)
    (fun i _ => Finset.mem_product.2
      ⟨Finset.mem_Icc.2 ⟨pigIncEnd_pos f i, hu i⟩, Finset.mem_Icc.2 ⟨pigIncEnd_pos g i, hd i⟩⟩)
  simp only [Prod.mk.injEq] at heq
  have key : ∀ i j : Fin n, i < j → pigIncEnd f i = pigIncEnd f j →
      pigIncEnd g i = pigIncEnd g j → False := by
    intro i j h h1 h2
    rcases lt_or_gt_of_ne (hf.ne h.ne) with h' | h'
    · exact (pigIncEnd_lt h h').ne h1
    · exact (pigIncEnd_lt (f := g) h (OrderDual.toDual_lt_toDual.2 h')).ne h2
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h heq.1 heq.2
  · exact key j i h heq.1.symm heq.2.symm

/-- Let `r, s ≥ 1` be integers. Every sequence of `rs + 1` distinct real numbers has an
increasing subsequence of length `r + 1` or a decreasing subsequence of length `s + 1`.

In Lean: the sequence is an injective map `f : Fin (r * s + 1) → β` into a linear order, such as
`ℝ`, and a subsequence is a `Finset` of places on which `f` is strictly monotone or strictly
antitone. The proof is Seidenberg's; the hypothesis `r, s ≥ 1` is not needed. -/
@[book "thm:erdos-szekeres"]
theorem pig_erdos_szekeres {r s : ℕ} {f : Fin (r * s + 1) → β} (hf : Injective f) :
    (∃ t : Finset (Fin (r * s + 1)), t.card = r + 1 ∧ StrictMonoOn f t) ∨
      ∃ t : Finset (Fin (r * s + 1)), t.card = s + 1 ∧ StrictAntiOn f t :=
  pig_erdos_szekeres_of_lt hf (Nat.lt_succ_self _)

/-- Every sequence of `N` distinct real numbers has a monotone subsequence of length at least
`⌈√N⌉`.

In Lean: the sequence is an injective map `f : Fin N → β` into a linear order, monotone means
strictly increasing or strictly decreasing, and the ceiling is `Nat.ceil`. -/
@[book "cor:pig-monotone-sqrt"]
theorem pig_monotone_sqrt {N : ℕ} {f : Fin N → β} (hf : Injective f) :
    ∃ t : Finset (Fin N), ⌈Real.sqrt N⌉₊ ≤ t.card ∧ (StrictMonoOn f t ∨ StrictAntiOn f t) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨∅, by simp, Or.inl fun a ha => by simp at ha⟩
  have hpos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have h1 : 1 ≤ ⌈Real.sqrt N⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hpos).ne'
  have h2 : (⌈Real.sqrt N⌉₊ : ℝ) < Real.sqrt N + 1 := Nat.ceil_lt_add_one hpos.le
  have hr : ((⌈Real.sqrt N⌉₊ - 1 : ℕ) : ℝ) < Real.sqrt N := by
    rw [Nat.cast_sub h1, Nat.cast_one]
    linarith
  have hr2 : (⌈Real.sqrt N⌉₊ - 1) * (⌈Real.sqrt N⌉₊ - 1) < N := by
    have := (Real.lt_sqrt (Nat.cast_nonneg _)).1 hr
    rw [sq] at this
    exact_mod_cast this
  rcases pig_erdos_szekeres_of_lt hf hr2 with ⟨t, ht, hmono⟩ | ⟨t, ht, hanti⟩
  · exact ⟨t, by omega, Or.inl hmono⟩
  · exact ⟨t, by omega, Or.inr hanti⟩

end ErdosSzekeres

/-! ### Patience sorting -/

section Patience

variable {α : Type*} [LinearOrder α]

/-- The back link of a term put on pile `j`: for `j > 0`, the top of pile `j - 1` with its own
chain of back links, and for `j = 0`, no link. A pile is stored as its top with this chain. -/
def pigBackLink (piles : List (α × List α)) : ℕ → List α
  | 0 => []
  | i + 1 => match piles[i]? with
    | some p => p.1 :: p.2
    | none => []

/-- One deal of patience sorting: put `x` on the leftmost pile whose top is at least `x`, or on
a new pile on the right, and link it back to the top of the pile to its left. -/
def pigPatienceStep (piles : List (α × List α)) (x : α) : List (α × List α) :=
  let j := piles.findIdx fun p => decide (x ≤ p.1)
  if j < piles.length then piles.set j (x, pigBackLink piles j)
  else piles ++ [(x, pigBackLink piles j)]

/-- The piles at the end of the game, from left to right. -/
def pigPatiencePiles (a : List α) : List (α × List α) :=
  a.foldl pigPatienceStep []

/-- Patience sorting. Input: a sequence `a₁, ..., a_N` of numbers.
1. start with no piles
2. for `i` from 1 to `N`:
3. find the leftmost pile `j` whose top is at least `aᵢ`, by binary search on the tops
4. if there is none, start a new pile `j` on the right
5. put `aᵢ` on pile `j`; if `j > 0`, link `aᵢ` back to the top of pile `j - 1`
6. from the top of the last pile, follow the back links, and output the terms in reverse order

In Lean: a pile keeps only its top, with the chain of back links from it as a list; the terms
below the top are not needed for the output. The search for the pile is a linear search with
`List.findIdx`, not a binary search. -/
@[book "alg:patience-sorting"]
def pigPatienceSorting (a : List α) : List α :=
  match (pigPatiencePiles a).getLast? with
  | none => []
  | some p => (p.1 :: p.2).reverse

/-- The example of the book: six piles, and the back links give `1, 2, 3, 5, 8, 9`. -/
theorem pigPatienceSorting_example :
    pigPatienceSorting [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7] = [1, 2, 3, 5, 8, 9] := by
  decide

/-- What holds after each deal, for the terms dealt so far in reverse order `rev`: each pile `k`
holds a decreasing chain of `k + 1` terms read back from its top, the tops increase from left to
right, and each decreasing subsequence `v :: ms` of `rev` (an increasing one, read forward) has
a pile at place `ms.length` whose top is at most `v`. -/
structure PigPatienceInv (rev : List α) (piles : List (α × List α)) : Prop where
  chain : ∀ (k : ℕ) (p : α × List α), piles[k]? = some p →
    (p.1 :: p.2).Sublist rev ∧ (p.1 :: p.2).Pairwise (· > ·) ∧ p.2.length = k
  sorted : ∀ (a b : ℕ) (pa pb : α × List α), a < b → piles[a]? = some pa →
    piles[b]? = some pb → pa.1 < pb.1
  longest : ∀ (v : α) (ms : List α), (v :: ms).Sublist rev → (v :: ms).Pairwise (· > ·) →
    ∃ p : α × List α, piles[ms.length]? = some p ∧ p.1 ≤ v

theorem pig_lt_length_of_getElem? {γ : Type*} {l : List γ} {i : ℕ} {q : γ}
    (h : l[i]? = some q) : i < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

theorem pig_exists_getElem? {γ : Type*} {l : List γ} {i : ℕ} (hi : i < l.length) :
    ∃ q, l[i]? = some q :=
  ⟨l[i], List.getElem?_eq_getElem hi⟩

theorem pigPatienceStep_getElem? (piles : List (α × List α)) (x : α) (k : ℕ) :
    (pigPatienceStep piles x)[k]? =
      if k = piles.findIdx (fun p => decide (x ≤ p.1)) then
        some (x, pigBackLink piles (piles.findIdx fun p => decide (x ≤ p.1)))
      else piles[k]? := by
  unfold pigPatienceStep
  have hle : piles.findIdx (fun p => decide (x ≤ p.1)) ≤ piles.length := List.findIdx_le_length
  generalize piles.findIdx (fun p => decide (x ≤ p.1)) = j at hle ⊢
  by_cases h1 : j < piles.length
  · rw [ite_eq_left h1]
    by_cases h2 : k = j
    · subst h2
      simp [h1]
    · rw [ite_eq_right h2, List.getElem?_set_ne (Ne.symm h2)]
  · rw [ite_eq_right h1]
    have hj : j = piles.length := by omega
    subst hj
    by_cases h2 : k = piles.length
    · subst h2
      simp
    · rw [ite_eq_right h2]
      rcases Nat.lt_or_gt_of_ne h2 with h | h
      · rw [List.getElem?_append_left h]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem pigPatienceInv_nil : PigPatienceInv ([] : List α) [] where
  chain := by simp
  sorted := by simp
  longest := by simp

theorem pigPatienceInv_step {rev : List α} {piles : List (α × List α)}
    (h : PigPatienceInv rev piles) (x : α) :
    PigPatienceInv (x :: rev) (pigPatienceStep piles x) := by
  obtain ⟨j, hlt, hge, hjle, hG⟩ : ∃ j, (∀ k p, k < j → piles[k]? = some p → p.1 < x) ∧
      (∀ p, piles[j]? = some p → x ≤ p.1) ∧ j ≤ piles.length ∧
      ∀ k, (pigPatienceStep piles x)[k]? =
        if k = j then some (x, pigBackLink piles j) else piles[k]? := by
    refine ⟨_, fun k p hk hp => ?_, fun p hp => ?_, List.findIdx_le_length,
      pigPatienceStep_getElem? piles x⟩
    · obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hp
      have := List.not_of_lt_findIdx hk
      simpa using this
    · have := List.findIdx_of_getElem?_eq_some hp
      simpa using this
  generalize pigPatienceStep piles x = new at hG ⊢
  have hnew : (x :: pigBackLink piles j).Sublist (x :: rev) ∧
      (x :: pigBackLink piles j).Pairwise (· > ·) ∧ (pigBackLink piles j).length = j := by
    cases j with
    | zero => simp [pigBackLink]
    | succ i =>
      obtain ⟨q, hq⟩ := pig_exists_getElem? (l := piles) (i := i) (by omega)
      obtain ⟨hs, hp, hl⟩ := h.chain i q hq
      have hqx : q.1 < x := hlt i q (by omega) hq
      simp only [pigBackLink, hq]
      refine ⟨hs.cons_cons x, ?_, by simp [hl]⟩
      rw [List.pairwise_cons]
      refine ⟨?_, hp⟩
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hqx
      · exact lt_trans ((List.pairwise_cons.1 hp).1 m hm) hqx
  constructor
  · intro k p hp
    rw [hG] at hp
    split_ifs at hp with hk
    · cases hp
      exact ⟨hnew.1, hnew.2.1, hnew.2.2.trans hk.symm⟩
    · obtain ⟨hs, hpw, hl⟩ := h.chain k p hp
      exact ⟨hs.cons x, hpw, hl⟩
  · intro a b pa pb hab ha hb
    rw [hG] at ha hb
    split_ifs at ha hb with h1 h2 h2
    · omega
    · cases ha
      obtain ⟨q, hq⟩ := pig_exists_getElem? (l := piles) (i := j)
        (by have := pig_lt_length_of_getElem? hb; omega)
      exact lt_of_le_of_lt (hge q hq) (h.sorted j b q pb (h1 ▸ hab) hq hb)
    · cases hb
      exact hlt a pa (h2 ▸ hab) ha
    · exact h.sorted a b pa pb hab ha hb
  · intro v ms hsub hpw
    rcases List.sublist_cons_iff.1 hsub with hs | ⟨r, hr, hs⟩
    · obtain ⟨p, hp, hpv⟩ := h.longest v ms hs hpw
      rw [hG]
      split_ifs with hk
      · rw [hk] at hp
        exact ⟨_, rfl, (hge p hp).trans hpv⟩
      · exact ⟨p, hp, hpv⟩
    · obtain ⟨hv, hmsr⟩ := List.cons.inj hr
      subst v r
      have hall := (List.pairwise_cons.1 hpw).1
      have hms := (List.pairwise_cons.1 hpw).2
      have hlen : ms.length ≤ j := by
        cases ms with
        | nil => simp
        | cons w ms' =>
          obtain ⟨q, hq, hqw⟩ := h.longest w ms' hs hms
          have hwx : w < x := hall w List.mem_cons_self
          have hqlen := pig_lt_length_of_getElem? hq
          by_contra hc
          simp only [List.length_cons, not_le] at hc
          rcases Nat.lt_or_ge j ms'.length with hj | hj
          · obtain ⟨q', hq'⟩ := pig_exists_getElem? (l := piles) (i := j) (by omega)
            have h1 := h.sorted j ms'.length q' q hj hq' hq
            have h2 := hge q' hq'
            exact absurd (h2.trans_lt (h1.trans_le (hqw.trans hwx.le))) (lt_irrefl x)
          · have hj' : j = ms'.length := by omega
            rw [← hj'] at hq
            have := hge q hq
            exact absurd (lt_of_le_of_lt (this.trans hqw) hwx) (lt_irrefl _)
      rw [hG]
      split_ifs with hk
      · exact ⟨_, rfl, le_rfl⟩
      · obtain ⟨q, hq⟩ := pig_exists_getElem? (l := piles) (i := ms.length) (by omega)
        exact ⟨q, hq, (hlt _ q (by omega) hq).le⟩

theorem pigPatienceInv_foldl (a : List α) {rev : List α} {piles : List (α × List α)}
    (h : PigPatienceInv rev piles) :
    PigPatienceInv (a.reverse ++ rev) (a.foldl pigPatienceStep piles) := by
  induction a generalizing rev piles with
  | nil => simpa using h
  | cons x a ih =>
    rw [List.foldl_cons, List.reverse_cons, List.append_assoc]
    exact ih (pigPatienceInv_step h x)

/-- `alg:patience-sorting` outputs an increasing subsequence, and its length, the number of
piles, is the length of the longest increasing subsequence. It takes time `O(N log N)`.

In Lean: a subsequence is a `List.Sublist`, and increasing means `List.Pairwise (· < ·)`. The last
part says that no increasing subsequence is longer than the output. The program here searches the
piles in linear time.

Partial: The running time `O(N log N)` is left out. -/
@[book "prop:patience-sorting"]
theorem pig_patience_sorting (a : List α) :
    (pigPatienceSorting a).Sublist a ∧ (pigPatienceSorting a).Pairwise (· < ·) ∧
      (pigPatienceSorting a).length = (pigPatiencePiles a).length ∧
      ∀ l : List α, l.Sublist a → l.Pairwise (· < ·) →
        l.length ≤ (pigPatienceSorting a).length := by
  have h : PigPatienceInv a.reverse (pigPatiencePiles a) := by
    simpa [pigPatiencePiles] using pigPatienceInv_foldl a pigPatienceInv_nil
  have hbound : ∀ l : List α, l.Sublist a → l.Pairwise (· < ·) →
      l.length ≤ (pigPatiencePiles a).length := by
    intro l hl hpw
    cases hrev : l.reverse with
    | nil =>
      rw [List.reverse_eq_nil_iff] at hrev
      simp [hrev]
    | cons v ms =>
      have hs : (v :: ms).Sublist a.reverse := by
        rw [← hrev]
        exact hl.reverse
      have hp : (v :: ms).Pairwise (· > ·) := by
        rw [← hrev, List.pairwise_reverse]
        exact hpw
      obtain ⟨p, hp', -⟩ := h.longest v ms hs hp
      have := pig_lt_length_of_getElem? hp'
      have hlen : l.length = ms.length + 1 := by
        rw [← List.length_reverse, hrev, List.length_cons]
      omega
  have hout : (pigPatienceSorting a).Sublist a ∧ (pigPatienceSorting a).Pairwise (· < ·) ∧
      (pigPatienceSorting a).length = (pigPatiencePiles a).length := by
    unfold pigPatienceSorting
    rw [List.getLast?_eq_getElem?]
    cases hlast : (pigPatiencePiles a)[(pigPatiencePiles a).length - 1]? with
    | none =>
      have : (pigPatiencePiles a).length = 0 := by
        by_contra hc
        rw [List.getElem?_eq_getElem (by omega)] at hlast
        cases hlast
      simp [this]
    | some p =>
      obtain ⟨hs, hpw, hl⟩ := h.chain _ p hlast
      have hlen := pig_lt_length_of_getElem? hlast
      refine ⟨by simpa using hs.reverse, ?_, ?_⟩
      · rw [List.pairwise_reverse]
        exact hpw
      · simp only [List.length_reverse, List.length_cons, hl]
        omega
  exact ⟨hout.1, hout.2.1, hout.2.2, fun l hl hpw => hout.2.2 ▸ hbound l hl hpw⟩

end Patience

/-! ### The infinite pigeonhole principle -/

/-- Let `A` be an infinite set, `B` a finite set, and `f : A → B` a function. Then some fiber
`f⁻¹(b)` with `b ∈ B` is infinite.

In Lean: `A` and `B` are types; this is Mathlib's `Finite.exists_infinite_fiber`. -/
@[book "thm:pigeonhole-infinite"]
theorem pig_pigeonhole_infinite {α β : Type*} [Infinite α] [Finite β] (f : α → β) :
    ∃ b, (f ⁻¹' {b}).Infinite := by
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber f
  exact ⟨b, Set.infinite_coe_iff.1 hb⟩

/-- Let `(aₙ)` be a sequence that takes only finitely many values. Then `(aₙ)` has a constant
subsequence.

In Lean: the sequence is `a : ℕ → β`, indexed from `0`, and a subsequence is `a ∘ φ` for a
strictly increasing `φ : ℕ → ℕ`. -/
@[book "cor:pig-constant-subsequence"]
theorem pig_constant_subsequence {β : Type*} (a : ℕ → β) (ha : (Set.range a).Finite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, ∀ k, a (φ k) = v := by
  have : Finite (Set.range a) := ha
  obtain ⟨b, hb⟩ := pig_pigeonhole_infinite (Set.rangeFactorization a)
  have hS : {n | a n = (b : β)}.Infinite := by
    convert hb using 1
    ext n
    simp [Set.rangeFactorization, Subtype.ext_iff]
  exact ⟨Nat.nth fun n => a n = b, Nat.nth_strictMono hS, b,
    fun k => Nat.nth_mem_of_infinite hS k⟩

/-- Every sequence `(aₙ)` of real numbers has a subsequence that is strictly increasing or one
that does not increase.

In Lean: the terms lie in a linear order `β`, such as `ℝ`, the sequence is indexed from `0`, and
the proof is Mathlib's `exists_increasing_or_nonincreasing_subseq`. -/
@[book "prop:pig-infinite-monotone"]
theorem pig_infinite_monotone {β : Type*} [LinearOrder β] (a : ℕ → β) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (StrictMono (a ∘ φ) ∨ Antitone (a ∘ φ)) := by
  obtain ⟨g, h | h⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) a
  · exact ⟨g, g.strictMono, Or.inl fun m n hmn => h m n hmn⟩
  · refine ⟨g, g.strictMono, Or.inr fun m n hmn => ?_⟩
    rcases hmn.lt_or_eq with hmn | rfl
    · exact not_lt.1 (h m n hmn)
    · exact le_rfl

end Math3.D1
