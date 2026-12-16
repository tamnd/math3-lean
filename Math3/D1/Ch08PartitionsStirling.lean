/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Cycle
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Partition.Finpartition
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Math3.D1.Ch02PermutationsCombinations
import Math3.D1.Ch05InclusionExclusion

/-!
# D1 Chapter 8: Partitions and Stirling numbers

This module states and proves the results of Chapter 8 of the volume D1.

* Set partitions: a partition of `[n]` into `k` blocks is a Mathlib `Finpartition` of `Fin n`
  with `k` parts, and `S(n, k)` is `ptnStirlingSecond n k`, equal to Mathlib's
  `Nat.stirlingSecond n k`. The proof counts the partitions by the fibres of the surjections and
  uses `ie_stirling_formula` of Chapter 5. The recurrence for `S(n, k)` and the expansion of
  `x ^ n` in falling factorials.
* The Bell numbers: `ptnBell n` counts the partitions of `Fin n` and equals Mathlib's `Nat.bell n`.
  The recurrence `B_{n+1} = ∑ C(n, k) B_k` and the Bell triangle.
* Permutations by cycles: the cycle decomposition of a permutation is the finite set of its
  periodic orbits, each a `Cycle`, a list up to rotation. It is unique, and each partition with a
  cyclic order on each block comes from exactly one permutation. The number `c(n, k)` is
  `ptnStirlingFirst n k`, equal to Mathlib's `Nat.stirlingFirst n k`, with its recurrence and the
  expansion of the rising factorial.
* Integer partitions by the number of parts: the recurrence for `p_k(n)`, the conjugate of a
  partition through Mathlib's Young diagrams, and the counts that conjugation gives.
* The twelvefold way completed: the four counts of placements into identical boxes, as the number
  of classes of placements up to a permutation of the boxes.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D1

open Finset Function

/-! ### Set partitions and the numbers `S(n, k)` -/

/-- **Partitions of `[n]` into `k` blocks.** Let `n, k ≥ 0` be integers. A partition of `[n]`
into `k` blocks is a partition of `[n]` with exactly `k` blocks.

In Lean: `[n]` is `Fin n`, and a partition of it is Mathlib's `Finpartition` of the finset
`univ`, whose `parts` are the blocks: nonempty, pairwise disjoint finsets that cover `univ`. -/
@[book "def:set-partition"]
abbrev PtnSetPartition (n k : ℕ) : Type :=
  {P : Finpartition (univ : Finset (Fin n)) // #P.parts = k}

/-- **Stirling numbers of the second kind.** Let `n, k ≥ 0` be integers. The Stirling number of
the second kind `S(n, k)` is the number of partitions of `[n]` into `k` blocks.

In Lean: `ptnStirlingSecond_eq` shows that it is Mathlib's `Nat.stirlingSecond n k`, which
Mathlib defines by the recurrence. -/
@[book "def:stirling-second"]
def ptnStirlingSecond (n k : ℕ) : ℕ :=
  Fintype.card (PtnSetPartition n k)

section Fibres

variable {K N : Type*} [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N]

/-- The partition of `K` into the nonempty fibres `f⁻¹(y)` of a map `f : K → N`. -/
def ptnFibres (f : K → N) : Finpartition (univ : Finset K) :=
  @Finpartition.ofSetoid K _ _ (Setoid.ker f) (fun a b => (inferInstance : Decidable (f a = f b)))

omit [Fintype N] in
theorem ptn_mem_part_fibres (f : K → N) (a b : K) : b ∈ (ptnFibres f).part a ↔ f a = f b :=
  Finpartition.mem_part_ofSetoid_iff_rel

omit [Fintype N] in
theorem ptn_part_fibres (f : K → N) (a : K) :
    (ptnFibres f).part a = univ.filter (fun x => f x = f a) := by
  ext b
  simp [ptn_mem_part_fibres, eq_comm]

/-- The blocks of a partition of `univ` are the blocks of its elements. -/
theorem ptn_mem_parts_iff {P : Finpartition (univ : Finset K)} {t : Finset K} :
    t ∈ P.parts ↔ ∃ a, P.part a = t := by
  constructor
  · intro ht
    obtain ⟨a, -, h⟩ := P.part_surjOn (mem_coe.2 ht)
    exact ⟨a, h⟩
  · rintro ⟨a, rfl⟩
    exact P.part_mem.2 (mem_univ a)

/-- A partition of `univ` is determined by the block of each element. -/
theorem ptn_part_ext {P Q : Finpartition (univ : Finset K)} (h : ∀ a, P.part a = Q.part a) :
    P = Q := by
  refine Finpartition.ext (Finset.ext fun t => ?_)
  rw [ptn_mem_parts_iff, ptn_mem_parts_iff]
  simp only [h]

omit [Fintype N] in
theorem ptn_fibres_eq_iff (f g : K → N) :
    ptnFibres f = ptnFibres g ↔ ∀ a b, f a = f b ↔ g a = g b := by
  constructor
  · intro h a b
    rw [← ptn_mem_part_fibres, ← ptn_mem_part_fibres, h]
  · intro h
    refine ptn_part_ext fun a => Finset.ext fun b => ?_
    rw [ptn_mem_part_fibres, ptn_mem_part_fibres, h]

omit [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N] in
/-- Two maps with the same fibres differ by a permutation of the target. -/
theorem ptn_exists_perm_of_ker [Finite K] (f g : K → N) (h : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ π : Equiv.Perm N, g = π ∘ f := by
  classical
  let φ : {y // ∃ x, f x = y} → {y // ∃ x, g x = y} := fun y => ⟨g y.2.choose, _, rfl⟩
  have hφ : ∀ x, φ ⟨f x, x, rfl⟩ = ⟨g x, x, rfl⟩ := fun x =>
    Subtype.ext ((h _ _).1 (⟨x, rfl⟩ : ∃ x', f x' = f x).choose_spec)
  have hbij : Bijective φ := by
    constructor
    · rintro ⟨_, x, rfl⟩ ⟨_, x', rfl⟩ hxx
      rw [hφ, hφ] at hxx
      exact Subtype.ext ((h x x').2 (congrArg Subtype.val hxx))
    · rintro ⟨_, x, rfl⟩
      exact ⟨⟨f x, x, rfl⟩, hφ x⟩
  refine ⟨(Equiv.ofBijective φ hbij).extendSubtype, funext fun x => ?_⟩
  rw [comp_apply, Equiv.extendSubtype_apply_of_mem _ (f x) ⟨x, rfl⟩]
  exact (congrArg Subtype.val (hφ x)).symm

omit [Fintype N] in
theorem ptn_fibres_eq_iff_perm (f g : K → N) :
    ptnFibres f = ptnFibres g ↔ ∃ π : Equiv.Perm N, g = π ∘ f := by
  rw [ptn_fibres_eq_iff]
  constructor
  · exact ptn_exists_perm_of_ker f g
  · rintro ⟨π, rfl⟩ a b
    simp

theorem ptn_card_parts_fibres_le (f : K → N) : #(ptnFibres f).parts ≤ Fintype.card N := by
  calc #(ptnFibres f).parts ≤ #(univ.image fun y : N => univ.filter (fun x => f x = y)) := by
        apply card_le_card
        intro t ht
        obtain ⟨a, rfl⟩ := ptn_mem_parts_iff.1 ht
        rw [ptn_part_fibres]
        exact mem_image_of_mem _ (mem_univ (f a))
    _ ≤ #(univ : Finset N) := card_image_le
    _ = Fintype.card N := card_univ

theorem ptn_card_parts_fibres_of_surj {f : K → N} (hf : Surjective f) :
    #(ptnFibres f).parts = Fintype.card N := by
  have hparts : (ptnFibres f).parts = univ.image fun y : N => univ.filter (fun x => f x = y) := by
    ext t
    rw [ptn_mem_parts_iff, mem_image]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨f a, mem_univ _, (ptn_part_fibres f a).symm⟩
    · rintro ⟨y, -, rfl⟩
      obtain ⟨a, rfl⟩ := hf y
      exact ⟨a, ptn_part_fibres f a⟩
  rw [hparts, card_image_of_injective, card_univ]
  intro y y' hyy
  obtain ⟨a, rfl⟩ := hf y
  have hyy' : univ.filter (fun x => f x = f a) = univ.filter (fun x => f x = y') := hyy
  have : a ∈ univ.filter (fun x => f x = y') := by
    rw [← hyy']
    exact mem_filter.2 ⟨mem_univ a, rfl⟩
  exact (mem_filter.1 this).2

/-- The map that sends each element to the label of its block. -/
def ptnLabel (P : Finpartition (univ : Finset K)) (ι : P.parts → N) : K → N :=
  fun x => ι ⟨P.part x, P.part_mem.2 (mem_univ x)⟩

omit [Fintype N] in
theorem ptn_fibres_label (P : Finpartition (univ : Finset K)) {ι : P.parts → N}
    (hι : Injective ι) : ptnFibres (ptnLabel P ι) = P := by
  refine ptn_part_ext fun a => Finset.ext fun b => ?_
  rw [ptn_mem_part_fibres, ptnLabel, ptnLabel, hι.eq_iff, Subtype.mk.injEq,
    P.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a), eq_comm]

omit [Fintype N] [DecidableEq N] in
theorem ptn_label_surjective (P : Finpartition (univ : Finset K)) {ι : P.parts → N}
    (hι : Surjective ι) : Surjective (ptnLabel P ι) := by
  intro y
  obtain ⟨⟨t, ht⟩, rfl⟩ := hι y
  obtain ⟨a, rfl⟩ := ptn_mem_parts_iff.1 ht
  exact ⟨a, rfl⟩

/-- The surjections `K → N` with given fibres are the `|N|!` relabellings of one of them. -/
theorem ptn_card_surj_eq (K N : Type*) [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N] :
    Fintype.card {f : K → N // Surjective f} =
      #{P : Finpartition (univ : Finset K) | #P.parts = Fintype.card N} *
        (Fintype.card N).factorial := by
  classical
  rw [Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun f => ptnFibres f)
    (t := {P : Finpartition (univ : Finset K) | #P.parts = Fintype.card N})]
  · rw [sum_const_nat]
    intro P hP
    rw [mem_filter] at hP
    have hcard : Fintype.card P.parts = Fintype.card N := by
      rw [Fintype.card_coe]; exact hP.2
    let e : P.parts ≃ N := Fintype.equivOfCardEq hcard
    set f₀ := ptnLabel P e with hf₀
    have hf₀s : Surjective f₀ := ptn_label_surjective P e.surjective
    have hf₀P : ptnFibres f₀ = P := ptn_fibres_label P e.injective
    have hset : ({f ∈ univ.filter (fun f : K → N => Surjective f) | ptnFibres f = P}) =
        univ.image (fun π : Equiv.Perm N => π ∘ f₀) := by
      ext f
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨-, hfP⟩
        obtain ⟨π, hπ⟩ := (ptn_fibres_eq_iff_perm f₀ f).1 (hf₀P.trans hfP.symm)
        exact ⟨π, hπ.symm⟩
      · rintro ⟨π, rfl⟩
        refine ⟨π.surjective.comp hf₀s, ?_⟩
        rw [← hf₀P]
        exact ((ptn_fibres_eq_iff_perm f₀ (π ∘ f₀)).2 ⟨π, rfl⟩).symm
    rw [hset, card_image_of_injective, card_univ, Fintype.card_perm]
    intro π π' hππ
    ext y
    obtain ⟨x, rfl⟩ := hf₀s y
    exact congrArg (fun g => g x) hππ
  · intro f hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    exact ptn_card_parts_fibres_of_surj hf

/-- The partitions of a finite set `K` into `j` blocks number `S(|K|, j)`. -/
theorem ptn_card_blocks (K : Type*) [Fintype K] [DecidableEq K] (j : ℕ) :
    #{P : Finpartition (univ : Finset K) | #P.parts = j} =
      Nat.stirlingSecond (Fintype.card K) j := by
  have h1 := ptn_card_surj_eq K (Fin j)
  have h2 : Fintype.card {f : K → Fin j // Surjective f} = ieSur (Fintype.card K) j := by
    unfold ieSur
    refine Fintype.card_congr (Equiv.subtypeEquiv
      (Equiv.arrowCongr (Fintype.equivFin K) (Equiv.refl _)) fun f => ?_)
    change Surjective f ↔ Surjective (f ∘ (Fintype.equivFin K).symm)
    exact (Equiv.surjective_comp (Fintype.equivFin K).symm f).symm
  rw [h2, (ie_stirling_formula _ _).1, Fintype.card_fin] at h1
  have hpos := Nat.factorial_pos j
  rw [mul_comm] at h1
  exact (Nat.eq_of_mul_eq_mul_right hpos h1).symm

end Fibres

/-- The number of partitions of `[n]` into `k` blocks is Mathlib's `Nat.stirlingSecond n k`. -/
theorem ptnStirlingSecond_eq (n k : ℕ) : ptnStirlingSecond n k = Nat.stirlingSecond n k := by
  rw [ptnStirlingSecond, Fintype.card_subtype, ptn_card_blocks, Fintype.card_fin]

/-- **The recurrence for `S(n, k)`.** For all integers `n, k ≥ 1`,
`S(n, k) = k S(n - 1, k) + S(n - 1, k - 1)`. -/
@[book "thm:stirling-second-recurrence"]
theorem ptn_stirling_second_recurrence {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ptnStirlingSecond n k =
      k * ptnStirlingSecond (n - 1) k + ptnStirlingSecond (n - 1) (k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [ptnStirlingSecond_eq, Nat.add_sub_cancel]
  exact Nat.stirlingSecond_succ_succ n k

/-- The identity `x · x^(k) = x^(k+1) + k · x^(k)` for the falling factorials. -/
theorem ptn_mul_falling {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    x * ∏ i ∈ range k, (x - i) = ∏ i ∈ range (k + 1), (x - i) + k * ∏ i ∈ range k, (x - i) := by
  rw [prod_range_succ]
  ring

/-- **Powers by falling factorials.** For each integer `n ≥ 0` and each number `x`,
`x ^ n = ∑_{k=0}^{n} S(n, k) x^(k)`, where `x^(k) = x (x - 1) ⋯ (x - k + 1)` is the falling
factorial.

In Lean: `x` lies in any commutative ring `R`, and the falling factorial is written out as the
product `∏ i ∈ range k, (x - i)`. For `x : ℤ` it is `selFalling x k` of Chapter 2. -/
@[book "prop:powers-by-falling-factorials"]
theorem ptn_powers_by_falling {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    x ^ n = ∑ k ∈ range (n + 1), (ptnStirlingSecond n k : R) * ∏ i ∈ range k, (x - i) := by
  simp only [ptnStirlingSecond_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    set F : ℕ → R := fun k => ∏ i ∈ range k, (x - i) with hF
    have key : ∀ k, (Nat.stirlingSecond n k : R) * F k * x =
        Nat.stirlingSecond n k * F (k + 1) + ((k : R) * Nat.stirlingSecond n k) * F k := by
      intro k
      simp only [hF, prod_range_succ]
      ring
    have hshift : ∑ k ∈ range (n + 1), ((k : R) * Nat.stirlingSecond n k) * F k =
        ∑ k ∈ range (n + 1), (((k + 1 : ℕ) : R) * Nat.stirlingSecond n (k + 1)) * F (k + 1) := by
      rw [sum_range_succ', sum_range_succ (fun k => (((k + 1 : ℕ) : R) *
        Nat.stirlingSecond n (k + 1)) * F (k + 1)),
        Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp
    calc x ^ (n + 1) = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : R) * F k * x := by
          rw [pow_succ, ih, sum_mul]
      _ = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : R) * F (k + 1) +
            ∑ k ∈ range (n + 1), ((k : R) * Nat.stirlingSecond n k) * F k := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun k _ => key k
      _ = ∑ k ∈ range (n + 1 + 1), (Nat.stirlingSecond (n + 1) k : R) * F k := by
          rw [hshift, ← sum_add_distrib, sum_range_succ' _ (n + 1), Nat.stirlingSecond_succ_zero]
          simp only [Nat.cast_zero, zero_mul, add_zero, Nat.stirlingSecond_succ_succ]
          refine sum_congr rfl fun k _ => ?_
          push_cast
          ring

/-- The same identity for `x : ℤ` with `selFalling` of Chapter 2. -/
theorem ptn_powers_by_selFalling (n : ℕ) (x : ℤ) :
    x ^ n = ∑ k ∈ range (n + 1), (ptnStirlingSecond n k : ℤ) * selFalling x k :=
  ptn_powers_by_falling n x

/-! ### Bell numbers -/

/-- **Bell number.** For an integer `n ≥ 0`, the Bell number `B_n` is the number of partitions
of `[n]`. By the sum rule, `B_n = ∑_{k=0}^{n} S(n, k)`.

In Lean: the sum is `ptnBell_eq_sum`, and `ptnBell_eq_bell` shows that `B_n` is Mathlib's
`Nat.bell n`. -/
@[book "def:bell-number"]
def ptnBell (n : ℕ) : ℕ :=
  Fintype.card (Finpartition (univ : Finset (Fin n)))

/-- `B_n = ∑_{k=0}^{n} S(n, k)`. -/
theorem ptnBell_eq_sum (n : ℕ) : ptnBell n = ∑ k ∈ range (n + 1), ptnStirlingSecond n k := by
  rw [ptnBell, ← card_univ, card_eq_sum_card_fiberwise (f := fun P => #P.parts)
    (t := range (n + 1))]
  · refine sum_congr rfl fun k _ => ?_
    rw [ptnStirlingSecond, Fintype.card_subtype]
  · intro P _
    have := P.card_parts_le_card
    rw [card_univ, Fintype.card_fin] at this
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le this

/-- `S(n + 1, k + 1) = ∑_{i=0}^{n} C(n, i) S(i, k)`. -/
theorem ptn_stirlingSecond_succ_eq_sum (n k : ℕ) :
    Nat.stirlingSecond (n + 1) (k + 1) =
      ∑ i ∈ range (n + 1), n.choose i * Nat.stirlingSecond i k := by
  induction k generalizing n with
  | zero =>
    rw [Nat.stirlingSecond_one_right, sum_range_succ', Nat.choose_zero_right,
      Nat.stirlingSecond_zero]
    simp [Nat.stirlingSecond_succ_zero]
  | succ k ihk =>
    induction n with
    | zero => simp [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_zero_succ]
    | succ n ihn =>
      have hA : ∑ i ∈ range (n + 1), n.choose (i + 1) * Nat.stirlingSecond (i + 1) (k + 1) =
          ∑ i ∈ range (n + 1), n.choose i * Nat.stirlingSecond i (k + 1) := by
        have := sum_range_succ' (fun i => n.choose i * Nat.stirlingSecond i (k + 1)) (n + 1)
        rw [sum_range_succ, Nat.choose_succ_self, zero_mul, add_zero] at this
        rw [this, Nat.stirlingSecond_zero_succ, mul_zero, add_zero]
      have hB : ∑ i ∈ range (n + 1), n.choose i * Nat.stirlingSecond (i + 1) (k + 1) =
          (k + 1) * ∑ i ∈ range (n + 1), n.choose i * Nat.stirlingSecond i (k + 1) +
            ∑ i ∈ range (n + 1), n.choose i * Nat.stirlingSecond i k := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [Nat.stirlingSecond_succ_succ]
        ring
      rw [Nat.stirlingSecond_succ_succ, ihn, ihk n,
        sum_range_succ' (fun i => (n + 1).choose i * Nat.stirlingSecond i (k + 1)) (n + 1),
        Nat.stirlingSecond_zero_succ, mul_zero, add_zero]
      simp only [Nat.choose_succ_succ, add_mul, sum_add_distrib, hA, hB]
      ring

theorem ptn_sum_stirlingSecond_range {i m : ℕ} (h : i ≤ m) :
    ∑ k ∈ range (m + 1), Nat.stirlingSecond i k = ∑ k ∈ range (i + 1), Nat.stirlingSecond i k := by
  refine (sum_subset (fun x hx => by rw [mem_range] at hx ⊢; omega) fun k hk hk' => ?_).symm
  rw [mem_range] at hk hk'
  apply Nat.stirlingSecond_eq_zero_of_lt
  omega

/-- **The recurrence for `B_n`.** For each `n ≥ 0`, `B_{n+1} = ∑_{k=0}^{n} C(n, k) B_k`. -/
@[book "prop:ptn-bell-recurrence"]
theorem ptn_bell_recurrence (n : ℕ) :
    ptnBell (n + 1) = ∑ k ∈ range (n + 1), n.choose k * ptnBell k := by
  simp only [ptnBell_eq_sum, ptnStirlingSecond_eq]
  rw [sum_range_succ', Nat.stirlingSecond_succ_zero, add_zero]
  simp only [ptn_stirlingSecond_succ_eq_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum, ptn_sum_stirlingSecond_range (Nat.lt_succ_iff.1 (mem_range.1 hi)), mul_sum]

/-- The Bell numbers of this chapter are Mathlib's `Nat.bell`. -/
theorem ptnBell_eq_bell (n : ℕ) : ptnBell n = Nat.bell n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [ptnBell_eq_sum, ptnStirlingSecond_eq, Nat.stirlingSecond_zero, Nat.bell_zero]
    | succ n =>
      have hI : Finset.Iic n = range (n + 1) := by
        ext i
        simp
      rw [ptn_bell_recurrence, Nat.bell_succ, hI,
        ← sum_range_reflect (fun k => n.choose k * ptnBell k) (n + 1)]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have h1 : n + 1 - 1 - i = n - i := by omega
      simp only [h1]
      rw [Nat.choose_symm (by omega), ih (n - i) (by omega)]

/-- The Bell triangle. Row `0` is `1`. Row `n + 1` starts with the last entry `A(n, n)` of row
`n`, and each further entry is the entry to its left plus the entry above that one:
`A(n + 1, k + 1) = A(n + 1, k) + A(n, k)`. Entries with `k > n` are not used. -/
def ptnBellTriangle : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, 0 => ptnBellTriangle n n
  | n + 1, k + 1 => ptnBellTriangle (n + 1) k + ptnBellTriangle n k
termination_by n k => (n, k)

theorem ptn_pascal_sum (k : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (k + 1 + 1), (k + 1).choose j * f j =
      ∑ j ∈ range (k + 1), k.choose j * f (j + 1) + ∑ j ∈ range (k + 1), k.choose j * f j := by
  rw [sum_range_succ' (fun j => (k + 1).choose j * f j) (k + 1),
    sum_range_succ' (fun j => k.choose j * f j) k]
  simp only [Nat.choose_succ_succ, add_mul, sum_add_distrib, Nat.choose_zero_right]
  rw [sum_range_succ (fun j => k.choose (j + 1) * f (j + 1)) k, Nat.choose_succ_self, zero_mul,
    add_zero]
  ring

theorem ptn_bell_triangle_formula (n k : ℕ) (hk : k ≤ n) :
    ptnBellTriangle n k = ∑ j ∈ range (k + 1), k.choose j * ptnBell (n - k + j) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [ptnBellTriangle, ptnBell_eq_bell, Nat.bell_zero]
  | succ n ihn =>
    induction k with
    | zero =>
      rw [ptnBellTriangle, ihn n le_rfl]
      simp [ptn_bell_recurrence]
    | succ k ihk =>
      have h := ptn_pascal_sum k (fun j => ptnBell (n - k + j))
      beta_reduce at h
      rw [ptnBellTriangle, ihk (by omega), ihn k (by omega), Nat.add_sub_add_right, h]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [show n + 1 - k + j = n - k + (j + 1) by omega]

/-- **The Bell triangle.** For `0 ≤ k ≤ n`, `A(n, k) = ∑_{j=0}^{k} C(k, j) B_{n-k+j}`. In
particular `A(n, 0) = B_n` and `A(n, n) = B_{n+1}`.

In Lean: `A(n, k)` is `ptnBellTriangle n k` and `B_n` is `ptnBell n`. -/
@[book "prop:ptn-bell-triangle"]
theorem ptn_bell_triangle :
    (∀ n k, k ≤ n →
      ptnBellTriangle n k = ∑ j ∈ range (k + 1), k.choose j * ptnBell (n - k + j)) ∧
    ∀ n, ptnBellTriangle n 0 = ptnBell n ∧ ptnBellTriangle n n = ptnBell (n + 1) := by
  refine ⟨ptn_bell_triangle_formula, fun n => ⟨?_, ?_⟩⟩
  · rw [ptn_bell_triangle_formula n 0 (Nat.zero_le n)]
    simp
  · rw [ptn_bell_triangle_formula n n le_rfl]
    simp [ptn_bell_recurrence]

/-! ### Permutations by cycles -/

section PermCycles

open Equiv

section Cycles

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Cycles and the cycle decomposition.** Let `σ` be a permutation of a finite set `A`, let `a`
be in `A`, and let `ℓ ≥ 1` be the least integer with `σ^ℓ(a) = a`. The cycle of `σ` through `a` is
the list `(a σ(a) ⋯ σ^{ℓ-1}(a))`, and `ℓ` is its length. A cycle of length `1` is a fixed point of
`σ`. The cycle decomposition of `σ` is the list of its different cycles, written next to each
other.

In Lean: the cycle through `a` is Mathlib's `Function.periodicOrbit σ a`, the list
`(a, σ a, …, σ^[ℓ-1] a)` with `ℓ = Function.minimalPeriod σ a`, taken as a `Cycle α`; so two
lists that are rotations of each other give the same cycle (see `ptn_periodicOrbit_eq`). The
order of the cycles in the decomposition does not matter, so the decomposition is the finite set
of the different cycles. -/
@[book "def:cycle-decomposition"]
noncomputable def ptnCycleDecomposition (σ : Perm α) : Finset (Cycle α) :=
  univ.image fun a => periodicOrbit σ a

omit [Fintype α] [DecidableEq α] in
/-- The cycle through `a` is the list `(a, σ a, …, σ^{ℓ-1} a)` up to rotation. -/
theorem ptn_periodicOrbit_eq (σ : Perm α) (a : α) :
    periodicOrbit σ a = ((List.range (minimalPeriod σ a)).map fun i => (σ ^ i) a : List α) := by
  rw [periodicOrbit_def]
  simp only [Perm.coe_pow]

/-- The cycles of the decomposition are Mathlib's periodic orbits. -/
theorem ptn_mem_cycleDecomposition (σ : Perm α) (c : Cycle α) :
    c ∈ ptnCycleDecomposition σ ↔ ∃ a, periodicOrbit σ a = c := by
  simp [ptnCycleDecomposition]

omit [Fintype α] [DecidableEq α] in
theorem ptn_mem_periodicPts [Finite α] (σ : Perm α) (a : α) : a ∈ periodicPts σ := by
  refine mk_mem_periodicPts (orderOf_pos σ) ?_
  change σ^[orderOf σ] a = a
  rw [← Perm.coe_pow, pow_orderOf_eq_one]
  rfl

/-- A finite set of cycles whose sets of elements form a partition of `α`: no cycle repeats an
element or is empty, and each element lies on exactly one cycle. -/
def PtnCyclePartition (C : Finset (Cycle α)) : Prop :=
  (∀ c ∈ C, c.Nodup ∧ c ≠ Cycle.nil) ∧ ∀ a : α, ∃! c, c ∈ C ∧ a ∈ c

/-- The permutation `σ` maps each element of each cycle of `C` to the element after it on that
cycle, and so the last element of a list of the cycle to the first. -/
def PtnRunsAlong (σ : Perm α) (C : Finset (Cycle α)) : Prop :=
  ∀ c ∈ C, ∀ (hc : c.Nodup) (a : α) (ha : a ∈ c), σ a = c.next hc a ha

omit [Fintype α] in
theorem ptn_runs_of_getElem (σ : Perm α) (l : List α) (hl : l.Nodup)
    (hrun : ∀ i (hi : i < l.length), σ l[i] = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)))
    (x : α) (hx : x ∈ l) :
    σ x = l.next x hx := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.next_getElem l hl i hi]
  exact hrun i hi

omit [Fintype α] [DecidableEq α] in
theorem ptn_periodicOrbit_of_runs_getElem (σ : Perm α) (l : List α) (hl : l.Nodup)
    (h0 : 0 < l.length)
    (hrun : ∀ i (hi : i < l.length), σ l[i] = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) :
    periodicOrbit σ l[0] = l := by
  have hA : ∀ i (hi : i < l.length), σ^[i] l[0] = l[i] := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [iterate_succ_apply', ih (by omega), hrun i (by omega)]
      simp only [Nat.mod_eq_of_lt hi]
  have hB : ∀ m, m + 1 = l.length → σ^[m + 1] l[0] = l[0] := by
    intro m hm
    rw [iterate_succ_apply', hA m (by omega), hrun m (by omega)]
    simp [hm]
  have hper : IsPeriodicPt σ l.length l[0] := by
    have := hB (l.length - 1) (by omega)
    rwa [Nat.sub_add_cancel h0] at this
  have hmin : minimalPeriod σ l[0] = l.length := by
    refine le_antisymm (hper.minimalPeriod_le h0) ?_
    by_contra hlt
    rw [not_le] at hlt
    have hpos := hper.minimalPeriod_pos h0
    have h1 := hA _ hlt
    rw [iterate_minimalPeriod] at h1
    have := (List.Nodup.getElem_inj_iff hl).1 h1
    omega
  rw [periodicOrbit_def]
  congr 1
  refine List.ext_getElem (by simp [hmin]) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact hA i h2

omit [Fintype α] in
theorem ptn_periodicOrbit_of_runs (σ : Perm α) (l : List α) (hl : l.Nodup)
    (hrun : ∀ x (hx : x ∈ l), σ x = l.next x hx) (x : α) (hx : x ∈ l) :
    periodicOrbit σ x = l := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hrot : l.rotate j ~r l := List.IsRotated.forall l j
  have hl' : (l.rotate j).Nodup := List.nodup_rotate.2 hl
  have hlen : (l.rotate j).length = l.length := List.length_rotate l j
  have h0 : 0 < (l.rotate j).length := by omega
  have hfirst : (l.rotate j)[0] = l[j] := by
    rw [List.getElem_rotate]
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hj]
  have hrun' : ∀ i (hi : i < (l.rotate j).length),
      σ (l.rotate j)[i] =
        (l.rotate j)[(i + 1) % (l.rotate j).length]'(Nat.mod_lt _ (by omega)) := by
    intro i hi
    have hm : (l.rotate j)[i] ∈ l := List.mem_rotate.1 (List.getElem_mem hi)
    rw [hrun _ hm, List.isRotated_next_eq hrot.symm hl hm]
    exact List.next_getElem _ hl' i hi
  rw [← hfirst, ptn_periodicOrbit_of_runs_getElem σ _ hl' h0 hrun']
  exact Cycle.coe_eq_coe.2 hrot

omit [Fintype α] in
theorem ptn_runs_periodicOrbit (σ : Perm α) (b : α) (x : α)
    (hx : x ∈ ((List.range (minimalPeriod σ b)).map fun n => σ^[n] b)) :
    σ x = ((List.range (minimalPeriod σ b)).map fun n => σ^[n] b).next x hx := by
  refine ptn_runs_of_getElem σ _ ?_ ?_ x hx
  · exact Cycle.nodup_coe_iff.1 nodup_periodicOrbit
  · intro i hi
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [← iterate_succ_apply' σ i b, iterate_mod_minimalPeriod_eq]

omit [Fintype α] [DecidableEq α] in
theorem ptn_periodicOrbit_eq_of_mem [Finite α] (σ : Perm α) {a b : α} (h : b ∈ periodicOrbit σ a) :
    periodicOrbit σ b = periodicOrbit σ a := by
  obtain ⟨n, rfl⟩ := (mem_periodicOrbit_iff (ptn_mem_periodicPts σ a)).1 h
  exact periodicOrbit_apply_iterate_eq (ptn_mem_periodicPts σ a) n

theorem ptn_cyclePartition (σ : Perm α) : PtnCyclePartition (ptnCycleDecomposition σ) := by
  refine ⟨fun c hc => ?_, fun a => ⟨periodicOrbit σ a, ⟨?_, ?_⟩, ?_⟩⟩
  · obtain ⟨b, rfl⟩ := (ptn_mem_cycleDecomposition σ c).1 hc
    refine ⟨nodup_periodicOrbit, ?_⟩
    rw [Ne, periodicOrbit_eq_nil_iff_not_periodic_pt, not_not]
    exact ptn_mem_periodicPts σ b
  · exact (ptn_mem_cycleDecomposition σ _).2 ⟨a, rfl⟩
  · exact self_mem_periodicOrbit (ptn_mem_periodicPts σ a)
  · rintro c ⟨hc, hac⟩
    obtain ⟨b, rfl⟩ := (ptn_mem_cycleDecomposition σ c).1 hc
    exact (ptn_periodicOrbit_eq_of_mem σ hac).symm

theorem ptn_runsAlong_decomposition (σ : Perm α) : PtnRunsAlong σ (ptnCycleDecomposition σ) := by
  intro c hc hcn x hx
  obtain ⟨b, rfl⟩ := (ptn_mem_cycleDecomposition σ c).1 hc
  exact ptn_runs_periodicOrbit σ b x hx

omit [Fintype α] in
theorem ptn_periodicOrbit_of_runsAlong (σ : Perm α) {C : Finset (Cycle α)}
    (hC : PtnCyclePartition C) (hrun : PtnRunsAlong σ C) {c : Cycle α} (hc : c ∈ C) {x : α}
    (hx : x ∈ c) : periodicOrbit σ x = c := by
  obtain ⟨l, rfl⟩ : ∃ l : List α, (l : Cycle α) = c := Quot.exists_rep c
  have hl : l.Nodup := Cycle.nodup_coe_iff.1 (hC.1 _ hc).1
  exact ptn_periodicOrbit_of_runs σ l hl (fun y hy => hrun _ hc (Cycle.nodup_coe_iff.2 hl) y hy) x
    hx

theorem ptn_eq_decomposition (σ : Perm α) {C : Finset (Cycle α)} (hC : PtnCyclePartition C)
    (hrun : PtnRunsAlong σ C) : C = ptnCycleDecomposition σ := by
  ext c
  rw [ptn_mem_cycleDecomposition]
  constructor
  · intro hc
    obtain ⟨l, rfl⟩ : ∃ l : List α, (l : Cycle α) = c := Quot.exists_rep c
    have hne : l ≠ [] := fun h => (hC.1 _ hc).2 (by rw [h]; rfl)
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hne
    exact ⟨x, ptn_periodicOrbit_of_runsAlong σ hC hrun hc hx⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨c', ⟨hc', hbc'⟩, -⟩ := hC.2 b
    rwa [ptn_periodicOrbit_of_runsAlong σ hC hrun hc' hbc']

/-- The element after `a` on the cycle of `C` that holds `a`. -/
noncomputable def ptnNextIn {C : Finset (Cycle α)} (hC : PtnCyclePartition C) (a : α) : α :=
  (hC.2 a).choose.next (hC.1 _ (hC.2 a).choose_spec.1.1).1 a (hC.2 a).choose_spec.1.2

/-- The element before `a` on the cycle of `C` that holds `a`. -/
noncomputable def ptnPrevIn {C : Finset (Cycle α)} (hC : PtnCyclePartition C) (a : α) : α :=
  (hC.2 a).choose.prev (hC.1 _ (hC.2 a).choose_spec.1.1).1 a (hC.2 a).choose_spec.1.2

omit [Fintype α] in
theorem ptn_next_congr {c c' : Cycle α} (h : c = c') (hc : c.Nodup) (hc' : c'.Nodup) {a : α}
    (ha : a ∈ c) (ha' : a ∈ c') : c.next hc a ha = c'.next hc' a ha' := by
  subst h
  rfl

omit [Fintype α] in
theorem ptn_prev_congr {c c' : Cycle α} (h : c = c') (hc : c.Nodup) (hc' : c'.Nodup) {a : α}
    (ha : a ∈ c) (ha' : a ∈ c') : c.prev hc a ha = c'.prev hc' a ha' := by
  subst h
  rfl

omit [Fintype α] in
theorem ptn_nextIn_eq {C : Finset (Cycle α)} (hC : PtnCyclePartition C) {c : Cycle α}
    (hc : c ∈ C) {a : α} (ha : a ∈ c) : ptnNextIn hC a = c.next (hC.1 c hc).1 a ha :=
  ptn_next_congr ((hC.2 a).unique (hC.2 a).choose_spec.1 ⟨hc, ha⟩) _ _ _ _

omit [Fintype α] in
theorem ptn_prevIn_eq {C : Finset (Cycle α)} (hC : PtnCyclePartition C) {c : Cycle α}
    (hc : c ∈ C) {a : α} (ha : a ∈ c) : ptnPrevIn hC a = c.prev (hC.1 c hc).1 a ha :=
  ptn_prev_congr ((hC.2 a).unique (hC.2 a).choose_spec.1 ⟨hc, ha⟩) _ _ _ _

/-- The permutation that runs along the cycles of `C`. -/
noncomputable def ptnPermOfCycles {C : Finset (Cycle α)} (hC : PtnCyclePartition C) : Perm α where
  toFun := ptnNextIn hC
  invFun := ptnPrevIn hC
  left_inv a := by
    obtain ⟨c, ⟨hc, ha⟩, -⟩ := hC.2 a
    rw [ptn_nextIn_eq hC hc ha, ptn_prevIn_eq hC hc (Cycle.next_mem _ _ _ _), Cycle.prev_next]
  right_inv a := by
    obtain ⟨c, ⟨hc, ha⟩, -⟩ := hC.2 a
    rw [ptn_prevIn_eq hC hc ha, ptn_nextIn_eq hC hc (Cycle.prev_mem _ _ _ _), Cycle.next_prev]

/-- **Cycle decompositions are unique.** Let `σ` be a permutation of a finite set `A`.
1. The sets of elements of the cycles of `σ` form a partition of `A`. On each cycle
`(a_1 a_2 ⋯ a_ℓ)`, the permutation `σ` maps each `a_i` to `a_{i+1}` and `a_ℓ` to `a_1`.
2. The cycle decomposition of `σ` is unique up to the order of the cycles and a rotation of each
cycle.
3. Conversely, for each partition of `A` and each choice of a cyclic order on each block, there is
exactly one permutation of `A` whose cycles are these blocks in these orders.

In Lean: a cycle is a `Cycle α`, a list up to rotation, and the decomposition is a finite set of
cycles, so the order of the cycles and the rotations are already forgotten. A partition of `α`
with a cyclic order on each block is a set `C` of cycles with `PtnCyclePartition C`, and the rule
of part 1 is `PtnRunsAlong σ C`, where `Cycle.next` gives the element after `a`. Part 2 says that
the cycle through any `b` on the cycle through `a` is the same cycle, and that any set of cycles
that partitions `α` and along which `σ` runs is the cycle decomposition of `σ`. -/
@[book "thm:cycle-decomposition-unique"]
theorem ptn_cycle_decomposition_unique :
    (∀ σ : Perm α, PtnCyclePartition (ptnCycleDecomposition σ) ∧
      PtnRunsAlong σ (ptnCycleDecomposition σ)) ∧
    (∀ σ : Perm α, (∀ a b, b ∈ periodicOrbit σ a → periodicOrbit σ b = periodicOrbit σ a) ∧
      ∀ C : Finset (Cycle α), PtnCyclePartition C → PtnRunsAlong σ C →
        C = ptnCycleDecomposition σ) ∧
    ∀ C : Finset (Cycle α), PtnCyclePartition C → ∃! σ : Perm α, ptnCycleDecomposition σ = C := by
  refine ⟨fun σ => ⟨ptn_cyclePartition σ, ptn_runsAlong_decomposition σ⟩,
    fun σ => ⟨fun a b h => ptn_periodicOrbit_eq_of_mem σ h, fun C hC hrun =>
      ptn_eq_decomposition σ hC hrun⟩, fun C hC => ⟨ptnPermOfCycles hC, ?_, ?_⟩⟩
  · refine (ptn_eq_decomposition _ hC fun c hc hcn a ha => ?_).symm
    exact ptn_nextIn_eq hC hc ha
  · intro τ hτ
    ext a
    obtain ⟨c, ⟨hc, ha⟩, -⟩ := hC.2 a
    have hrun := ptn_runsAlong_decomposition τ
    rw [hτ] at hrun
    rw [hrun c hc (hC.1 c hc).1 a ha]
    exact (ptn_nextIn_eq hC hc ha).symm

/-! ### Counting the cycles -/

omit [Fintype α] [DecidableEq α] in
theorem ptn_sameCycle_iff_nat (σ : Perm α) [Finite α] (x y : α) :
    σ.SameCycle x y ↔ ∃ i : ℕ, (σ ^ i) x = y := by
  refine ⟨fun h => h.exists_nat_pow_eq, ?_⟩
  rintro ⟨i, rfl⟩
  exact ⟨i, by rw [zpow_natCast]⟩

omit [Fintype α] [DecidableEq α] in
theorem ptn_periodicOrbit_eq_iff [Finite α] (σ : Perm α) (a b : α) :
    periodicOrbit σ a = periodicOrbit σ b ↔ σ.SameCycle a b := by
  rw [ptn_sameCycle_iff_nat]
  constructor
  · intro h
    have hb := self_mem_periodicOrbit (ptn_mem_periodicPts σ b)
    rw [← h, mem_periodicOrbit_iff (ptn_mem_periodicPts σ a)] at hb
    obtain ⟨n, hn⟩ := hb
    exact ⟨n, by rw [Perm.coe_pow, hn]⟩
  · rintro ⟨n, rfl⟩
    rw [Perm.coe_pow, periodicOrbit_apply_iterate_eq (ptn_mem_periodicPts σ a)]

omit [Fintype α] [DecidableEq α] in
theorem ptn_card_image_pair {X Y Z : Type*} [Fintype X] [DecidableEq Y] [DecidableEq Z]
    (f : X → Y) (g : X → Z) (h : ∀ a b, f a = f b → g a = g b) :
    #(univ.image fun a => (f a, g a)) = #(univ.image f) := by
  rw [← card_image_of_injOn (f := Prod.fst) ?_, image_image]
  · rfl
  · rintro _ hp _ hq hpq
    obtain ⟨a, -, rfl⟩ := mem_image.1 hp
    obtain ⟨b, -, rfl⟩ := mem_image.1 hq
    simp only at hpq
    rw [hpq, h a b hpq]

omit [Fintype α] [DecidableEq α] in
/-- Two maps with the same equal values have images of the same size. -/
theorem ptn_card_image_congr {X Y Z : Type*} [Fintype X] [DecidableEq Y] [DecidableEq Z]
    (f : X → Y) (g : X → Z) (h : ∀ a b, f a = f b ↔ g a = g b) :
    #(univ.image f) = #(univ.image g) := by
  rw [← ptn_card_image_pair f g fun a b => (h a b).1,
    ← ptn_card_image_pair g f fun a b => (h a b).2, ← card_image_of_injective _ Prod.swap_injective,
    image_image]
  rfl

theorem ptn_card_decomposition_eq (σ : Perm α) {Z : Type*} [DecidableEq Z] (g : α → Z)
    (h : ∀ a b, σ.SameCycle a b ↔ g a = g b) : #(ptnCycleDecomposition σ) = #(univ.image g) :=
  ptn_card_image_congr _ _ fun a b => (ptn_periodicOrbit_eq_iff σ a b).trans (h a b)

/-- Adding `0` as a fixed point adds one cycle. -/
theorem ptn_card_decomposition_zero {n : ℕ} (τ : Perm (Fin n)) :
    #(ptnCycleDecomposition (Perm.decomposeFin.symm (0, τ))) = #(ptnCycleDecomposition τ) + 1 := by
  set σ := Perm.decomposeFin.symm (0, τ) with hσ
  have h0 : σ 0 = 0 := Perm.decomposeFin_symm_apply_zero 0 τ
  have hs : ∀ b, σ b.succ = (τ b).succ := fun b => by
    rw [hσ, Perm.decomposeFin_symm_apply_succ, swap_self, refl_apply]
  have hpow0 : ∀ i : ℕ, (σ ^ i) 0 = 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Perm.mul_apply, ih, h0]
  have hpow : ∀ (i : ℕ) b, (σ ^ i) b.succ = ((τ ^ i) b).succ := by
    intro i
    induction i with
    | zero => intro b; rfl
    | succ i ih => intro b; rw [pow_succ', Perm.mul_apply, ih, hs, pow_succ', Perm.mul_apply]
  let g : Fin (n + 1) → Option (Cycle (Fin n)) :=
    Fin.cases none fun b => some (periodicOrbit τ b)
  rw [ptn_card_decomposition_eq σ g]
  · have : univ.image g =
        insert none ((ptnCycleDecomposition τ).map ⟨some, Option.some_injective _⟩) := by
      ext o
      rw [mem_image, mem_insert, mem_map]
      constructor
      · rintro ⟨z, -, rfl⟩
        induction z using Fin.cases with
        | zero => exact Or.inl rfl
        | succ b =>
          exact Or.inr ⟨periodicOrbit τ b, (ptn_mem_cycleDecomposition τ _).2 ⟨b, rfl⟩, rfl⟩
      · rintro (rfl | ⟨c, hc, rfl⟩)
        · exact ⟨0, mem_univ _, rfl⟩
        · obtain ⟨b, rfl⟩ := (ptn_mem_cycleDecomposition τ c).1 hc
          exact ⟨b.succ, mem_univ _, rfl⟩
    rw [this, card_insert_of_notMem (by simp), card_map]
  · intro x y
    rw [ptn_sameCycle_iff_nat]
    induction x using Fin.cases with
    | zero =>
      induction y using Fin.cases with
      | zero => exact ⟨fun _ => rfl, fun _ => ⟨0, rfl⟩⟩
      | succ c =>
        simp only [hpow0, g, Fin.cases_zero, Fin.cases_succ, reduceCtorEq, iff_false]
        rintro ⟨i, hi⟩
        exact Fin.succ_ne_zero c hi.symm
    | succ b =>
      induction y using Fin.cases with
      | zero =>
        simp only [hpow, g, Fin.cases_zero, Fin.cases_succ, reduceCtorEq, iff_false]
        rintro ⟨i, hi⟩
        exact Fin.succ_ne_zero _ hi
      | succ c =>
        simp only [hpow, g, Fin.cases_succ, Option.some.injEq, Fin.succ_inj]
        rw [ptn_periodicOrbit_eq_iff, ptn_sameCycle_iff_nat]

/-- Putting `0` into a cycle of `τ` keeps the number of cycles. -/
theorem ptn_card_decomposition_succ {n : ℕ} (τ : Perm (Fin n)) (a : Fin n) :
    #(ptnCycleDecomposition (Perm.decomposeFin.symm (a.succ, τ))) =
      #(ptnCycleDecomposition τ) := by
  set σ := Perm.decomposeFin.symm (a.succ, τ) with hσ
  have h0 : σ 0 = a.succ := Perm.decomposeFin_symm_apply_zero _ τ
  have hs : ∀ b, σ b.succ = swap 0 a.succ (τ b).succ := fun b => by
    rw [hσ, Perm.decomposeFin_symm_apply_succ]
  let r : Fin (n + 1) → Fin n := Fin.cases a id
  have hstep : ∀ z, τ.SameCycle (r z) (r (σ z)) := by
    intro z
    induction z using Fin.cases with
    | zero => rw [h0]; exact Perm.SameCycle.refl _ _
    | succ b =>
      rw [hs]
      by_cases hb : τ b = a
      · rw [hb, swap_apply_right]
        change τ.SameCycle b a
        rw [← hb]
        exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
      · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => hb (Fin.succ_inj.1 h))]
        exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hfwd : ∀ (i : ℕ) z, τ.SameCycle (r z) (r ((σ ^ i) z)) := by
    intro i
    induction i with
    | zero => intro z; exact Perm.SameCycle.refl _ _
    | succ i ih =>
      intro z
      rw [pow_succ', Perm.mul_apply]
      exact (ih z).trans (hstep _)
  have hone : ∀ b, σ.SameCycle b.succ (τ b).succ := by
    intro b
    by_cases hb : τ b = a
    · refine ⟨2, ?_⟩
      rw [zpow_ofNat, pow_two, Perm.mul_apply, hs, hb, swap_apply_right, h0]
    · refine ⟨1, ?_⟩
      rw [zpow_one, hs, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun h => hb (Fin.succ_inj.1 h))]
  have hback : ∀ (i : ℕ) b, σ.SameCycle b.succ ((τ ^ i) b).succ := by
    intro i
    induction i with
    | zero => intro b; exact Perm.SameCycle.refl _ _
    | succ i ih =>
      intro b
      rw [pow_succ', Perm.mul_apply]
      exact (ih b).trans (hone _)
  have hlift : ∀ z, σ.SameCycle z (r z).succ := by
    intro z
    induction z using Fin.cases with
    | zero => exact ⟨1, by rw [zpow_one, h0]; rfl⟩
    | succ b => exact Perm.SameCycle.refl _ _
  rw [ptn_card_decomposition_eq σ (fun z => periodicOrbit τ (r z))]
  · have : univ.image (fun z => periodicOrbit τ (r z)) = ptnCycleDecomposition τ := by
      ext c
      rw [mem_image, ptn_mem_cycleDecomposition]
      constructor
      · rintro ⟨z, -, rfl⟩
        exact ⟨r z, rfl⟩
      · rintro ⟨b, rfl⟩
        exact ⟨b.succ, mem_univ _, rfl⟩
    rw [this]
  · intro x y
    rw [ptn_periodicOrbit_eq_iff]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := (ptn_sameCycle_iff_nat σ x y).1 h
      exact hfwd i x
    · intro h
      obtain ⟨i, hi⟩ := (ptn_sameCycle_iff_nat τ _ _).1 h
      refine (hlift x).trans ((hback i (r x)).trans ?_)
      rw [hi]
      exact (hlift y).symm

end Cycles

/-- **Stirling numbers of the first kind.** Let `n, k ≥ 0` be integers. The Stirling number of
the first kind `c(n, k)` is the number of permutations of `[n]` with exactly `k` cycles.

In Lean: `[n]` is `Fin n`, and the cycles of `σ` are the members of `ptnCycleDecomposition σ`.
By `ptnStirlingFirst_eq` this is Mathlib's `Nat.stirlingFirst n k`. -/
@[book "def:stirling-first"]
noncomputable def ptnStirlingFirst (n k : ℕ) : ℕ :=
  #{σ : Perm (Fin n) | #(ptnCycleDecomposition σ) = k}

theorem ptn_stirlingFirst_succ (n k : ℕ) :
    ptnStirlingFirst (n + 1) k =
      #{τ : Perm (Fin n) | #(ptnCycleDecomposition τ) + 1 = k} + n * ptnStirlingFirst n k := by
  let D := (Perm.decomposeFin (n := n)).symm
  have h1 : ptnStirlingFirst (n + 1) k =
      #{q : Fin (n + 1) × Perm (Fin n) | #(ptnCycleDecomposition (D q)) = k} := by
    refine card_nbij' (fun σ => D.symm σ) D ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      rw [Equiv.apply_symm_apply]
      exact hσ
    · intro q hq
      simpa using hq
    · intro σ _
      exact D.apply_symm_apply σ
    · intro q _
      exact D.symm_apply_apply q
  rw [h1, card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [D, ptn_card_decomposition_zero, ptn_card_decomposition_succ]
  rw [← card_filter, ← card_filter, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rfl

/-- The Stirling numbers of the first kind of this chapter are Mathlib's `Nat.stirlingFirst`. -/
theorem ptnStirlingFirst_eq (n k : ℕ) : ptnStirlingFirst n k = Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero =>
    have hc : ∀ σ : Perm (Fin 0), #(ptnCycleDecomposition σ) = 0 := fun σ => by
      simp [ptnCycleDecomposition, univ_eq_empty]
    cases k with
    | zero =>
      rw [ptnStirlingFirst, Nat.stirlingFirst_zero, filter_true_of_mem fun σ _ => hc σ,
        card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_zero]
    | succ k =>
      rw [ptnStirlingFirst, Nat.stirlingFirst_zero_succ, card_eq_zero, filter_eq_empty_iff]
      intro σ _ h
      rw [hc σ] at h
      exact Nat.zero_ne_add_one k h
  | succ n ih =>
    rw [ptn_stirlingFirst_succ, ih]
    cases k with
    | zero =>
      rw [Nat.stirlingFirst_succ_zero, card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ h =>
        Nat.add_one_ne_zero _ h)]
      cases n with
      | zero => simp
      | succ m => simp [Nat.stirlingFirst_succ_zero]
    | succ k =>
      simp only [Nat.add_right_cancel_iff]
      rw [← ptnStirlingFirst, ih, Nat.stirlingFirst_succ_succ]
      ring

/-- **The recurrence for `c(n, k)`.** For all integers `n, k ≥ 1`,
`c(n, k) = (n - 1) c(n - 1, k) + c(n - 1, k - 1)`. -/
@[book "thm:stirling-first-recurrence"]
theorem ptn_stirling_first_recurrence {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ptnStirlingFirst n k = (n - 1) * ptnStirlingFirst (n - 1) k +
      ptnStirlingFirst (n - 1) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [ptnStirlingFirst_eq, Nat.add_sub_cancel]
  exact Nat.stirlingFirst_succ_succ m j

/-! ### The rising factorial -/

/-- **Rising factorial.** For a number `x` and an integer `n ≥ 0`, the rising factorial is
`x^(n rising) = x (x + 1) ⋯ (x + n - 1)`, the product of `n` factors that start at `x` and go up
by `1`, with `x^(0 rising) = 1`.

In Lean: `x` lies in any commutative semiring `R`. By `ptnRising_eq_ascPochhammer` this is the
value at `x` of Mathlib's `ascPochhammer R n`. -/
@[book "def:rising-factorial"]
def ptnRising {R : Type*} [CommSemiring R] (x : R) (n : ℕ) : R :=
  ∏ i ∈ range n, (x + i)

theorem ptnRising_succ {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    ptnRising x (n + 1) = ptnRising x n * (x + n) :=
  prod_range_succ _ _

/-- The rising factorial is Mathlib's `ascPochhammer` at `x`. -/
theorem ptnRising_eq_ascPochhammer {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    ptnRising x n = (ascPochhammer R n).eval x := by
  induction n with
  | zero => simp [ptnRising]
  | succ n ih => rw [ptnRising_succ, ih, ascPochhammer_succ_eval]

theorem ptn_rising_stirlingFirst {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    ptnRising x n = ∑ k ∈ range (n + 1), (Nat.stirlingFirst n k : R) * x ^ k := by
  induction n with
  | zero => simp [ptnRising, Nat.stirlingFirst_zero]
  | succ n ih =>
    have hz : (Nat.stirlingFirst n 0 : R) * (n : R) = 0 := by
      cases n with
      | zero => simp
      | succ m => simp [Nat.stirlingFirst_succ_zero]
    have hshift : ∑ k ∈ range (n + 1), (Nat.stirlingFirst n k : R) * x ^ k =
        ∑ k ∈ range (n + 1), (Nat.stirlingFirst n (k + 1) : R) * x ^ (k + 1) +
          (Nat.stirlingFirst n 0 : R) := by
      rw [sum_range_succ' (fun k => (Nat.stirlingFirst n k : R) * x ^ k), sum_range_succ,
        Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp
    rw [ptnRising_succ, ih, mul_add]
    nth_rewrite 2 [hshift]
    rw [sum_range_succ' (fun k => (Nat.stirlingFirst (n + 1) k : R) * x ^ k) (n + 1)]
    simp only [Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_succ_zero, Nat.cast_add,
      Nat.cast_mul, Nat.cast_zero, zero_mul, add_zero, add_mul, sum_mul]
    rw [hz, add_zero, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring

/-- **The rising factorial and the cycles.** For each integer `n ≥ 0`,
`x^(n rising) = ∑_{k=0}^{n} c(n, k) x^k`.

In Lean: `x` lies in any commutative semiring `R`. -/
@[book "prop:ptn-rising-expansion"]
theorem ptn_rising_expansion {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    ptnRising x n = ∑ k ∈ range (n + 1), (ptnStirlingFirst n k : R) * x ^ k := by
  simp only [ptnStirlingFirst_eq]
  exact ptn_rising_stirlingFirst x n

end PermCycles

/-! ### Partitions of an integer into `k` parts -/

/-- The number `p_k(n)` of partitions of `n` into exactly `k` parts. -/
def ptnPartsInto (n k : ℕ) : ℕ :=
  #{p : n.Partition | Multiset.card p.parts = k}

theorem ptn_sum_map_sub_one (s : Multiset ℕ) (h : ∀ x ∈ s, 0 < x) :
    (s.map (· - 1)).sum + Multiset.card s = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have ha := h a (Multiset.mem_cons_self a s)
    have := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    omega

theorem ptn_sum_map_add_one (s : Multiset ℕ) :
    (s.map (· + 1)).sum = s.sum + Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    omega

/-- Remove a part `1` from a partition of `m + 1`. -/
def ptnEraseOne {m : ℕ} (p : (m + 1).Partition) (h : 1 ∈ p.parts) : m.Partition where
  parts := p.parts.erase 1
  parts_pos := fun hi => p.parts_pos (Multiset.mem_of_mem_erase hi)
  parts_sum := by
    have := Multiset.sum_erase h
    rw [p.parts_sum] at this
    omega

/-- Add a part `1` to a partition of `m`. -/
def ptnConsOne {m : ℕ} (q : m.Partition) : (m + 1).Partition where
  parts := 1 ::ₘ q.parts
  parts_pos := fun hi => by
    rcases Multiset.mem_cons.1 hi with rfl | hi
    · exact Nat.one_pos
    · exact q.parts_pos hi
  parts_sum := by
    rw [Multiset.sum_cons, q.parts_sum]
    omega

/-- Subtract `1` from each part of a partition without a part `1`. -/
def ptnShrink {n d : ℕ} (p : n.Partition) (h1 : 1 ∉ p.parts)
    (hd : n = d + Multiset.card p.parts) : d.Partition where
  parts := p.parts.map (· - 1)
  parts_pos := fun hi => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hi
    have := p.parts_pos hy
    have : y ≠ 1 := fun h => h1 (h ▸ hy)
    omega
  parts_sum := by
    have := ptn_sum_map_sub_one p.parts fun x hx => p.parts_pos hx
    rw [p.parts_sum] at this
    omega

/-- Add `1` to each part of a partition. -/
def ptnGrow {d n : ℕ} (q : d.Partition) (hd : n = d + Multiset.card q.parts) : n.Partition where
  parts := q.parts.map (· + 1)
  parts_pos := fun hi => by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hi
    omega
  parts_sum := by
    rw [ptn_sum_map_add_one, q.parts_sum, hd]

/-- **The recurrence for `p_k(n)`.** For all integers `n, k ≥ 1`,
`p_k(n) = p_{k-1}(n - 1) + p_k(n - k)`, where `p_k(m) = 0` for `m < 0`.

In Lean: `p_k(n)` is `ptnPartsInto n k`. The convention `p_k(m) = 0` for `m < 0` is written out:
the second term is `p_k(n - k)` when `k ≤ n` and `0` otherwise. -/
@[book "prop:ptn-parts-recurrence"]
theorem ptn_parts_recurrence {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ptnPartsInto n k =
      ptnPartsInto (n - 1) (k - 1) + if k ≤ n then ptnPartsInto (n - k) k else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  unfold ptnPartsInto
  rw [← card_filter_add_card_filter_not (s := {p : (m + 1).Partition |
    Multiset.card p.parts = j + 1}) (fun p => 1 ∈ p.parts), filter_filter, filter_filter]
  congr 1
  · refine card_bij' (fun p hp => ptnEraseOne p (mem_filter.1 hp).2.2)
      (fun q _ => ptnConsOne q) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_filter] at hp ⊢
      refine ⟨mem_univ _, ?_⟩
      change Multiset.card (p.parts.erase 1) = j
      rw [Multiset.card_erase_of_mem hp.2.2, hp.2.1]
      rfl
    · intro q hq
      rw [mem_filter] at hq ⊢
      refine ⟨mem_univ _, ?_, Multiset.mem_cons_self 1 _⟩
      change Multiset.card (1 ::ₘ q.parts) = j + 1
      rw [Multiset.card_cons, hq.2]
    · intro p hp
      exact Nat.Partition.ext (Multiset.cons_erase (mem_filter.1 hp).2.2)
    · intro q _
      exact Nat.Partition.ext (Multiset.erase_cons_head 1 q.parts)
  · split_ifs with h
    · have hd : ∀ p : (m + 1).Partition, Multiset.card p.parts = j + 1 →
          m + 1 = (m + 1 - (j + 1)) + Multiset.card p.parts := fun p hp => by omega
      have hd' : ∀ q : (m + 1 - (j + 1)).Partition, Multiset.card q.parts = j + 1 →
          m + 1 = (m + 1 - (j + 1)) + Multiset.card q.parts := fun q hq => by omega
      refine card_bij'
        (fun p hp => ptnShrink p (mem_filter.1 hp).2.2 (hd p (mem_filter.1 hp).2.1))
        (fun q hq => ptnGrow q (hd' q (mem_filter.1 hq).2)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [mem_filter] at hp ⊢
        refine ⟨mem_univ _, ?_⟩
        change Multiset.card (p.parts.map (· - 1)) = j + 1
        rw [Multiset.card_map, hp.2.1]
      · intro q hq
        rw [mem_filter] at hq ⊢
        refine ⟨mem_univ _, ?_, ?_⟩
        · change Multiset.card (q.parts.map (· + 1)) = j + 1
          rw [Multiset.card_map, hq.2]
        · change 1 ∉ q.parts.map (· + 1)
          intro h1
          obtain ⟨y, hy, hy1⟩ := Multiset.mem_map.1 h1
          have := q.parts_pos hy
          omega
      · intro p hp
        apply Nat.Partition.ext
        change (p.parts.map (· - 1)).map (· + 1) = p.parts
        rw [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id p.parts]
        refine Multiset.map_congr rfl fun x hx => ?_
        have := p.parts_pos hx
        simp only [comp_apply, id_eq]
        omega
      · intro q hq
        apply Nat.Partition.ext
        change (q.parts.map (· + 1)).map (· - 1) = q.parts
        rw [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id q.parts]
        exact Multiset.map_congr rfl fun x _ => by simp
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro p _ hp
      have hle := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1)
        fun x hx => p.parts_pos hx
      rw [smul_eq_mul, mul_one, p.parts_sum, hp.1] at hle
      exact h hle

/-! ### The conjugate partition -/

/-- The parts of the conjugate partition: entry `j` counts the parts larger than `j`. -/
def ptnConjugateParts {n : ℕ} (μ : n.Partition) : Multiset ℕ :=
  (Multiset.range μ.parts.sup).map fun j => Multiset.card (μ.parts.filter (j < ·))

theorem ptn_lt_sup_iff (s : Multiset ℕ) (c : ℕ) : c < s.sup ↔ ∃ x ∈ s, c < x := by
  constructor
  · intro h
    by_contra hne
    refine absurd (Multiset.sup_le.2 fun x hx => ?_) (not_le.2 h)
    exact not_lt.1 fun hcx => hne ⟨x, hx, hcx⟩
  · rintro ⟨x, hx, hcx⟩
    exact lt_of_lt_of_le hcx (Multiset.le_sup hx)

theorem ptn_card_filter_getD (w : List ℕ) (j : ℕ) :
    #{i ∈ range w.length | j < w.getD i 0} = w.countP (fun x => j < x) := by
  induction w with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, ← ih, card_filter, card_filter, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]

theorem ptn_conjugateParts_eq {n : ℕ} (μ : n.Partition) :
    ptnConjugateParts μ = μ.conjugate.parts := by
  set D := YoungDiagram.ofPartition μ with hD
  set w := μ.parts.sort (· ≥ ·) with hw
  have hmem : ∀ i j, (i, j) ∈ D ↔ ∃ h : i < w.length, j < w[i] := fun i j =>
    YoungDiagram.mem_ofRowLens
  have hwm : ∀ x, x ∈ w ↔ x ∈ μ.parts := fun x => Multiset.mem_sort _
  have hrow : D.rowLen 0 = μ.parts.sup := by
    refine eq_of_forall_lt_iff fun c => ?_
    rw [← YoungDiagram.mem_iff_lt_rowLen, ptn_lt_sup_iff]
    constructor
    · intro h
      obtain ⟨h0, hc⟩ := (hmem 0 c).1 h
      exact ⟨w[0], (hwm _).1 (List.getElem_mem h0), hc⟩
    · rintro ⟨x, hx, hcx⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hwm x).2 hx)
      exact D.up_left_mem (Nat.zero_le i) le_rfl ((hmem i c).2 ⟨hi, hcx⟩)
  have hcol : ∀ j, D.colLen j = Multiset.card (μ.parts.filter (j < ·)) := by
    intro j
    have h1 : range (D.colLen j) = {i ∈ range w.length | j < w.getD i 0} := by
      ext i
      rw [mem_range, mem_filter, mem_range, ← YoungDiagram.mem_iff_lt_colLen, hmem]
      constructor
      · rintro ⟨h, hj⟩
        refine ⟨h, ?_⟩
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      · rintro ⟨h, hj⟩
        refine ⟨h, ?_⟩
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some] at hj
    rw [← card_range (D.colLen j), h1, ptn_card_filter_getD, ← Multiset.countP_eq_card_filter,
      ← Multiset.sort_eq μ.parts (· ≥ ·), Multiset.coe_countP]
  change ptnConjugateParts μ = (D.transpose.rowLens : Multiset ℕ)
  rw [ptnConjugateParts, ← hrow, ← YoungDiagram.colLen_transpose, YoungDiagram.rowLens,
    ← Multiset.map_coe, Multiset.coe_range]
  exact Multiset.map_congr rfl fun j _ => by rw [YoungDiagram.rowLen_transpose, hcol]

/-- **Conjugate partition.** Let `λ = (λ_1, …, λ_ℓ)` be a partition of `n`. Its conjugate
partition `λ'` has the parts `λ'_j = the number of i with λ_i ≥ j`, for `j = 1, 2, …, λ_1`. Its
Ferrers diagram is the diagram of `λ` reflected in the diagonal from the top left corner, so that
rows become columns.

In Lean: a partition is Mathlib's `Nat.Partition n`, whose parts form a multiset, and `λ_1` is the
largest part `μ.parts.sup`. The index is shifted by one: for `j = 0, 1, …, λ_1 - 1` the entry `j`
counts the parts `> j`, which is the book's `λ'_{j+1}`. By `ptnConjugate_eq_conjugate` this is
Mathlib's `Nat.Partition.conjugate`, which transposes the Young diagram. -/
@[book "def:conjugate-partition"]
def ptnConjugate {n : ℕ} (μ : n.Partition) : n.Partition where
  parts := ptnConjugateParts μ
  parts_pos := fun hi => μ.conjugate.parts_pos (ptn_conjugateParts_eq μ ▸ hi)
  parts_sum := by rw [ptn_conjugateParts_eq]; exact μ.conjugate.parts_sum

/-- The conjugate partition is Mathlib's `Nat.Partition.conjugate`. -/
theorem ptnConjugate_eq_conjugate {n : ℕ} (μ : n.Partition) : ptnConjugate μ = μ.conjugate :=
  Nat.Partition.ext (ptn_conjugateParts_eq μ)

theorem ptn_card_conjugate {n : ℕ} (μ : n.Partition) :
    Multiset.card (ptnConjugate μ).parts = μ.parts.sup := by
  change Multiset.card (ptnConjugateParts μ) = _
  rw [ptnConjugateParts, Multiset.card_map, Multiset.card_range]

theorem ptn_sup_conjugate {n : ℕ} (μ : n.Partition) :
    (ptnConjugate μ).parts.sup = Multiset.card μ.parts := by
  change (ptnConjugateParts μ).sup = _
  have hall : μ.parts.filter (0 < ·) = μ.parts :=
    Multiset.filter_eq_self.2 fun x hx => μ.parts_pos hx
  rcases Nat.eq_zero_or_pos μ.parts.sup with h0 | hpos
  · have hz : μ.parts = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
      have := Multiset.le_sup hx
      have := μ.parts_pos hx
      omega
    rw [ptnConjugateParts, h0, hz]
    simp
  · refine le_antisymm (Multiset.sup_le.2 fun b hb => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hb
      exact Multiset.card_le_card (Multiset.filter_le _ _)
    · have : Multiset.card (μ.parts.filter (0 < ·)) ∈ ptnConjugateParts μ :=
        Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 hpos, rfl⟩
      rw [hall] at this
      exact Multiset.le_sup this

theorem ptn_conjugate_conjugate {n : ℕ} (μ : n.Partition) : ptnConjugate (ptnConjugate μ) = μ := by
  rw [ptnConjugate_eq_conjugate, ptnConjugate_eq_conjugate, Nat.Partition.conjugate_conjugate]

/-- **Conjugation.** Let `λ` be a partition of `n` with `ℓ` parts and largest part `λ_1`.
1. `λ'` is a partition of `n` with `λ_1` parts and largest part `ℓ`.
2. `(λ')' = λ`, so conjugation is a bijection from the partitions of `n` to themselves.
3. Let `n, k ≥ 0`. The partitions of `n` into exactly `k` parts are as many as the partitions of
`n` with largest part exactly `k`. The partitions of `n` into at most `k` parts are as many as
those with all parts at most `k`.

In Lean: `ℓ` is `Multiset.card μ.parts` and `λ_1` is `μ.parts.sup`, which is `0` for the empty
partition of `0`. That `λ'` is a partition of `n` is its type. -/
@[book "thm:conjugate-partition"]
theorem ptn_conjugate_partition :
    (∀ {n : ℕ} (μ : n.Partition), Multiset.card (ptnConjugate μ).parts = μ.parts.sup ∧
      (ptnConjugate μ).parts.sup = Multiset.card μ.parts) ∧
    (∀ {n : ℕ} (μ : n.Partition), ptnConjugate (ptnConjugate μ) = μ) ∧
    (∀ n : ℕ, Bijective (ptnConjugate (n := n))) ∧
    (∀ n k : ℕ, #{μ : n.Partition | Multiset.card μ.parts = k} =
        #{μ : n.Partition | μ.parts.sup = k} ∧
      #{μ : n.Partition | Multiset.card μ.parts ≤ k} =
        #{μ : n.Partition | ∀ x ∈ μ.parts, x ≤ k}) := by
  refine ⟨fun μ => ⟨ptn_card_conjugate μ, ptn_sup_conjugate μ⟩, ptn_conjugate_conjugate,
    fun n => Function.Involutive.bijective ptn_conjugate_conjugate, fun n k => ⟨?_, ?_⟩⟩
  · refine card_nbij' ptnConjugate ptnConjugate ?_ ?_ ?_ ?_
    · intro μ hμ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hμ ⊢
      rw [ptn_sup_conjugate, hμ]
    · intro μ hμ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hμ ⊢
      rw [ptn_card_conjugate, hμ]
    · intro μ _
      exact ptn_conjugate_conjugate μ
    · intro μ _
      exact ptn_conjugate_conjugate μ
  · refine card_nbij' ptnConjugate ptnConjugate ?_ ?_ ?_ ?_
    · intro μ hμ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hμ ⊢
      rw [← Multiset.sup_le, ptn_sup_conjugate]
      exact hμ
    · intro μ hμ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hμ ⊢
      rw [ptn_card_conjugate]
      exact Multiset.sup_le.2 hμ
    · intro μ _
      exact ptn_conjugate_conjugate μ
    · intro μ _
      exact ptn_conjugate_conjugate μ

/-! ### Identical boxes -/

/-- If `Φ` is onto and `x ≈ y` holds exactly when `Φ x = Φ y`, the classes match the values. -/
theorem ptn_card_quotient {X Y : Type*} (s : Setoid X) (Φ : X → Y)
    (h : ∀ x y, s.r x y ↔ Φ x = Φ y) (hΦ : Surjective Φ) : Nat.card (Quotient s) = Nat.card Y := by
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift Φ fun a b hab => (h a b).1 hab) ⟨?_, ?_⟩)
  · intro x y hxy
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact Quotient.sound ((h _ _).2 hxy)
  · intro y
    obtain ⟨x, rfl⟩ := hΦ y
    exact ⟨⟦x⟧, rfl⟩

/-- A placement of `k` identical balls into the boxes `N`: the box `y` gets `c y` balls. -/
abbrev PtnLoads (N : Type*) [Fintype N] (k : ℕ) : Type _ :=
  {c : N → ℕ // ∑ y, c y = k}

/-- Two placements are the same when the boxes are identical: a permutation of the boxes turns
one into the other. -/
def ptnLoadSetoid (N : Type*) [Fintype N] (k : ℕ) : Setoid (PtnLoads N k) where
  r c c' := ∃ π : Equiv.Perm N, c'.1 = c.1 ∘ π
  iseqv := by
    refine ⟨fun c => ⟨1, rfl⟩, fun {c c'} ⟨π, h⟩ => ⟨π⁻¹, ?_⟩, fun {c c' c''} ⟨π, h⟩ ⟨π', h'⟩ =>
      ⟨π * π', ?_⟩⟩
    · rw [h]
      ext y
      simp
    · rw [h', h]
      ext y
      simp

section Loads

variable {N : Type*} [Fintype N]

theorem ptn_sum_filter_ne_zero (s : Multiset ℕ) : (s.filter (· ≠ 0)).sum = s.sum := by
  conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) s]
  rw [Multiset.sum_add, Multiset.sum_eq_zero (s := Multiset.filter (fun a => ¬a ≠ 0) s)
    fun x hx => not_not.1 (Multiset.mem_filter.1 hx).2, add_zero]

/-- The partition of `k` given by the nonzero loads. -/
def ptnLoadPartition {k : ℕ} (c : PtnLoads N k) : k.Partition where
  parts := (univ.val.map c.1).filter (· ≠ 0)
  parts_pos := fun hi => Nat.pos_of_ne_zero (Multiset.mem_filter.1 hi).2
  parts_sum := by
    rw [ptn_sum_filter_ne_zero]
    exact c.2

theorem ptn_card_fibre (c : N → ℕ) (v : ℕ) :
    #{y | c y = v} = (univ.val.map c).count v := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

theorem ptn_card_ne_zero (c : N → ℕ) :
    #{y | ¬c y = 0} = Multiset.card ((univ.val.map c).filter (· ≠ 0)) := by
  rw [Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
  rfl

/-- Two load maps with the same number of boxes of each load differ by a permutation. -/
theorem ptn_exists_perm_of_fibres (c c' : N → ℕ) (h : ∀ v, #{y | c y = v} = #{y | c' y = v}) :
    ∃ π : Equiv.Perm N, c' = c ∘ π := by
  have e : ∀ v, {y // c' y = v} ≃ {y // c y = v} := fun v =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  refine ⟨(Equiv.sigmaFiberEquiv c').symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv c)), funext fun y => ?_⟩
  exact ((e (c' y) ⟨y, rfl⟩).2).symm

theorem ptn_loadPartition_eq_iff {k : ℕ} (c c' : PtnLoads N k) :
    ptnLoadPartition c = ptnLoadPartition c' ↔ ∃ π : Equiv.Perm N, c'.1 = c.1 ∘ π := by
  constructor
  · intro hcc
    have hm : (univ.val.map c.1).filter (· ≠ 0) = (univ.val.map c'.1).filter (· ≠ 0) :=
      congrArg Nat.Partition.parts hcc
    refine ptn_exists_perm_of_fibres c.1 c'.1 fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · have h1 := card_filter_add_card_filter_not (s := univ) (fun y => c.1 y = 0)
      have h2 := card_filter_add_card_filter_not (s := univ) (fun y => c'.1 y = 0)
      have h3 := ptn_card_ne_zero c.1
      have h4 := ptn_card_ne_zero c'.1
      rw [hm] at h3
      omega
    · rw [ptn_card_fibre, ptn_card_fibre,
        ← Multiset.count_filter_of_pos (p := fun x => x ≠ 0) (a := v) hv, hm,
        Multiset.count_filter_of_pos (p := fun x => x ≠ 0) (a := v) hv]
  · rintro ⟨π, h⟩
    apply Nat.Partition.ext
    change (univ.val.map c.1).filter (· ≠ 0) = (univ.val.map c'.1).filter (· ≠ 0)
    rw [h, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem ptn_exists_map_univ (m : Multiset ℕ) (hm : Multiset.card m = Fintype.card N) :
    ∃ c : N → ℕ, univ.val.map c = m := by
  set l := m.toList with hl
  have hlen : l.length = Fintype.card N := by rw [hl, Multiset.length_toList, hm]
  let e : Fin l.length ≃ N := (finCongr hlen).trans (Fintype.equivFin N).symm
  refine ⟨fun y => l[(e.symm y : ℕ)], ?_⟩
  have : univ.val.map (fun y => l[(e.symm y : ℕ)]) =
      (univ.val.map e.symm).map (fun i : Fin l.length => l[(i : ℕ)]) := by
    rw [Multiset.map_map]
    rfl
  rw [this, Multiset.map_univ_val_equiv, Fin.univ_val_map, List.ofFn_getElem, hl,
    Multiset.coe_toList]

theorem ptn_loadPartition_surj {k : ℕ} (p : k.Partition)
    (hp : Multiset.card p.parts ≤ Fintype.card N) :
    ∃ c : PtnLoads N k, ptnLoadPartition c = p ∧
      (Multiset.card p.parts = Fintype.card N → ∀ y, 0 < c.1 y) := by
  obtain ⟨c, hc⟩ := ptn_exists_map_univ (N := N)
    (p.parts + Multiset.replicate (Fintype.card N - Multiset.card p.parts) 0)
    (by rw [Multiset.card_add, Multiset.card_replicate]; omega)
  have hsum : ∑ y, c y = k := by
    change (univ.val.map c).sum = k
    rw [hc, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_zero, add_zero, p.parts_sum]
  refine ⟨⟨c, hsum⟩, ?_, fun hcard y => ?_⟩
  · apply Nat.Partition.ext
    change (univ.val.map c).filter (· ≠ 0) = p.parts
    rw [hc, Multiset.filter_add, Multiset.filter_eq_self.2 fun x hx => (p.parts_pos hx).ne',
      Multiset.filter_eq_nil.2 fun x hx => by simp [Multiset.eq_of_mem_replicate hx], add_zero]
  · have hy : c y ∈ univ.val.map c := Multiset.mem_map_of_mem c (mem_univ y)
    rw [hc, hcard, Nat.sub_self, Multiset.replicate_zero, add_zero] at hy
    exact p.parts_pos hy

theorem ptn_card_loadPartition_le {k : ℕ} (c : PtnLoads N k) :
    Multiset.card (ptnLoadPartition c).parts ≤ Fintype.card N := by
  change Multiset.card ((univ.val.map c.1).filter (· ≠ 0)) ≤ _
  calc _ ≤ Multiset.card (univ.val.map c.1) := Multiset.card_le_card (Multiset.filter_le _ _)
    _ = Fintype.card N := by rw [Multiset.card_map]; rfl

/-- Identical balls, identical boxes, no empty box: `p_n(k)` placements. -/
theorem ptn_card_loads_pos (k : ℕ) :
    Nat.card (Quotient ((ptnLoadSetoid N k).comap
      (Subtype.val : {c : PtnLoads N k // ∀ y, 0 < c.1 y} → PtnLoads N k))) =
      ptnPartsInto k (Fintype.card N) := by
  have hΦ : ∀ c : {c : PtnLoads N k // ∀ y, 0 < c.1 y},
      Multiset.card (ptnLoadPartition c.1).parts = Fintype.card N := by
    intro c
    change Multiset.card ((univ.val.map c.1.1).filter (· ≠ 0)) = _
    rw [Multiset.filter_eq_self.2 fun x hx => ?_, Multiset.card_map]
    · rfl
    · obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
      exact (c.2 y).ne'
  rw [ptn_card_quotient _ (fun c => (⟨ptnLoadPartition c.1, hΦ c⟩ :
      {p : k.Partition // Multiset.card p.parts = Fintype.card N}))
    (fun c c' => (ptn_loadPartition_eq_iff c.1 c'.1).symm.trans Subtype.mk_eq_mk.symm) ?_,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rfl
  · rintro ⟨p, hp⟩
    obtain ⟨c, hc, hpos⟩ := ptn_loadPartition_surj (N := N) p hp.le
    exact ⟨⟨c, hpos hp⟩, Subtype.ext hc⟩

/-- Identical balls, identical boxes, any placement: `∑_{j ≤ n} p_j(k)` placements. -/
theorem ptn_card_loads (k : ℕ) :
    Nat.card (Quotient (ptnLoadSetoid N k)) =
      ∑ j ∈ range (Fintype.card N + 1), ptnPartsInto k j := by
  rw [ptn_card_quotient _ (fun c => (⟨ptnLoadPartition c, ptn_card_loadPartition_le c⟩ :
      {p : k.Partition // Multiset.card p.parts ≤ Fintype.card N}))
    (fun c c' => (ptn_loadPartition_eq_iff c c').symm.trans Subtype.mk_eq_mk.symm) ?_,
    Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_eq_sum_card_fiberwise (f := fun p => Multiset.card p.parts)
      (t := range (Fintype.card N + 1))]
  · refine sum_congr rfl fun j hj => ?_
    rw [ptnPartsInto, filter_filter]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and]
    rw [mem_range] at hj
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by omega, h⟩
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at hp ⊢
    omega
  · rintro ⟨p, hp⟩
    obtain ⟨c, hc, -⟩ := ptn_loadPartition_surj (N := N) p hp
    exact ⟨c, Subtype.ext hc⟩

end Loads

/-- Two placements `f, g : K → N` of the balls `K` into the boxes `N` are the same when the
boxes are identical: a permutation of the boxes turns one into the other. -/
def ptnBoxSetoid (K N : Type*) : Setoid (K → N) where
  r f g := ∃ π : Equiv.Perm N, g = π ∘ f
  iseqv := by
    refine ⟨fun f => ⟨1, rfl⟩, fun {f g} ⟨π, h⟩ => ⟨π⁻¹, ?_⟩, fun {f g h} ⟨π, hg⟩ ⟨π', hh⟩ =>
      ⟨π' * π, ?_⟩⟩
    · rw [h]
      ext x
      simp
    · rw [hh, hg]
      rfl

section Boxes

variable {K N : Type*} [Fintype K] [Fintype N]

/-- Different balls, identical boxes, no empty box. -/
theorem ptn_card_boxes_surj :
    Nat.card (Quotient ((ptnBoxSetoid K N).comap
      (Subtype.val : {f : K → N // Surjective f} → K → N))) =
      ptnStirlingSecond (Fintype.card K) (Fintype.card N) := by
  classical
  rw [ptn_card_quotient _ (fun f => (⟨ptnFibres f.1, ptn_card_parts_fibres_of_surj f.2⟩ :
      {P : Finpartition (univ : Finset K) // #P.parts = Fintype.card N}))
    (fun f g => (ptn_fibres_eq_iff_perm f.1 g.1).symm.trans Subtype.mk_eq_mk.symm) ?_,
    Nat.card_eq_fintype_card, Fintype.card_subtype, ptn_card_blocks, ptnStirlingSecond_eq]
  rintro ⟨P, hP⟩
  have hcard : Fintype.card P.parts = Fintype.card N := by
    rw [Fintype.card_coe]
    exact hP
  let e : P.parts ≃ N := Fintype.equivOfCardEq hcard
  exact ⟨⟨ptnLabel P e, ptn_label_surjective P e.surjective⟩,
    Subtype.ext (ptn_fibres_label P e.injective)⟩

/-- Different balls, identical boxes, any placement. -/
theorem ptn_card_boxes :
    Nat.card (Quotient (ptnBoxSetoid K N)) =
      ∑ j ∈ range (Fintype.card N + 1), ptnStirlingSecond (Fintype.card K) j := by
  classical
  rw [ptn_card_quotient _ (fun f => (⟨ptnFibres f, ptn_card_parts_fibres_le f⟩ :
      {P : Finpartition (univ : Finset K) // #P.parts ≤ Fintype.card N}))
    (fun f g => (ptn_fibres_eq_iff_perm f g).symm.trans Subtype.mk_eq_mk.symm) ?_,
    Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_eq_sum_card_fiberwise (f := fun P => #P.parts) (t := range (Fintype.card N + 1))]
  · refine sum_congr rfl fun j hj => ?_
    rw [ptnStirlingSecond_eq, ← ptn_card_blocks, filter_filter]
    congr 1
    ext P
    simp only [mem_filter, mem_univ, true_and]
    rw [mem_range] at hj
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  · intro P hP
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at hP ⊢
    omega
  · rintro ⟨P, hP⟩
    have hcard : Fintype.card P.parts ≤ Fintype.card N := by
      rw [Fintype.card_coe]
      exact hP
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨ptnLabel P ι, Subtype.ext (ptn_fibres_label P ι.injective)⟩

end Boxes

/-- **Identical boxes.** Let `k, n ≥ 0`. Put `k` balls into `n` identical boxes.
1. With different balls and no empty box, there are `S(k, n)` placements.
2. With different balls and any placement, there are `∑_{j=0}^{n} S(k, j)` placements.
3. With identical balls and no empty box, there are `p_n(k)` placements.
4. With identical balls and any placement, there are `∑_{j=0}^{n} p_j(k)` placements, and this is
`p_{≤n}(k)`, the number of partitions of `k` into parts at most `n`.

In Lean: the balls form a finite type `K` with `k` elements and the boxes a finite type `N` with
`n` elements. A placement of different balls is a map `K → N`, and two of them are the same when
`ptnBoxSetoid K N` relates them; a placement of identical balls is a map `c : N → ℕ` with
`∑ c = k`, up to `ptnLoadSetoid N k`. The placements are the classes, counted by `Nat.card` of the
quotient; for parts 1 and 3 the quotient is taken among the placements with no empty box. -/
@[book "prop:ptn-identical-boxes"]
theorem ptn_identical_boxes (K N : Type*) [Fintype K] [Fintype N] (k : ℕ) :
    Nat.card (Quotient ((ptnBoxSetoid K N).comap
      (Subtype.val : {f : K → N // Surjective f} → K → N))) =
      ptnStirlingSecond (Fintype.card K) (Fintype.card N) ∧
    Nat.card (Quotient (ptnBoxSetoid K N)) =
      ∑ j ∈ range (Fintype.card N + 1), ptnStirlingSecond (Fintype.card K) j ∧
    Nat.card (Quotient ((ptnLoadSetoid N k).comap
      (Subtype.val : {c : PtnLoads N k // ∀ y, 0 < c.1 y} → PtnLoads N k))) =
      ptnPartsInto k (Fintype.card N) ∧
    Nat.card (Quotient (ptnLoadSetoid N k)) =
      ∑ j ∈ range (Fintype.card N + 1), ptnPartsInto k j ∧
    ∑ j ∈ range (Fintype.card N + 1), ptnPartsInto k j =
      #{p : k.Partition | ∀ x ∈ p.parts, x ≤ Fintype.card N} := by
  refine ⟨ptn_card_boxes_surj, ptn_card_boxes, ptn_card_loads_pos k, ptn_card_loads k, ?_⟩
  rw [← (ptn_conjugate_partition.2.2.2 k (Fintype.card N)).2,
    card_eq_sum_card_fiberwise (f := fun p => Multiset.card p.parts)
      (t := range (Fintype.card N + 1))]
  · refine sum_congr rfl fun j hj => ?_
    rw [ptnPartsInto, filter_filter]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and]
    rw [mem_range] at hj
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at hp ⊢
    omega

end Math3.D1
