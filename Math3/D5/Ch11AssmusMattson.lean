/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.Dimension.Constructions
import Math3.D5.Ch03HammingGolay

/-!
# D5 Chapter 11: designs from codes

This module states and proves results of Chapter 11 of the volume D5.

* The support of a codeword, and the sets of the supports of the words of each weight, computed
  from a generator matrix.
* The seven supports of the words of weight 3 of the `[7, 4]` Hamming code, which form the Fano
  plane.
* `t`-designs and Steiner systems, the number `λ_s` of blocks through an `s`-subset, the
  divisibility conditions, and the test for a design.
* Designs from a group of automorphisms that is `t`-homogeneous on the positions, and the
  2-designs of the cyclic `[7, 4]` code.
* The number of blocks that contain some points and avoid others, and Fisher's inequality.
* The Steiner systems `S(5, 8, 24)`, `S(4, 7, 23)` and `S(5, 6, 12)` from the Golay codes.

The designs are sets of blocks given as a `Finset (Finset α)` over a finite type `α` of points.
Mathlib has `IncidenceSystem` (in `Mathlib.Combinatorics.Design.Defs`), which takes sets of
points and has no notion of a `t`-design, and `Configuration.ProjectivePlane`, which is only for
planes. So we do not use them here: with finite sets of blocks the test for a design can run by
`decide`.

Not stated here: the theorem of Assmus and Mattson and the algorithm for its largest `t`, the
designs from codes over larger fields, the dodecads, the uniqueness of the Witt designs, and the
result of Lam, Thiel and Swiercz on the projective plane of order 10.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D5

open Finset

section Supports

/-- **Support.** The support of a codeword `c ∈ 𝔽_q^n` is the set
`supp(c) = {i : c_i ≠ 0}` of its nonzero positions.

In Lean: the positions are a finite type `ι`. -/
@[book "def:asm-support"]
def suppBook {F ι : Type*} [Zero F] [DecidableEq F] [Fintype ι] (c : ι → F) : Finset ι :=
  univ.filter (fun i => c i ≠ 0)

theorem mem_suppBook {F ι : Type*} [Zero F] [DecidableEq F] [Fintype ι] {c : ι → F} {i : ι} :
    i ∈ suppBook c ↔ c i ≠ 0 := by
  simp [suppBook]

theorem card_suppBook {F ι : Type*} [Zero F] [DecidableEq F] [Fintype ι] (c : ι → F) :
    (suppBook c).card = hammingNorm c :=
  rfl

theorem exists_vecMul_iff_mem_span_book {F ι : Type*} [Field F] {k : ℕ}
    (G : Matrix (Fin k) ι F) (c : ι → F) :
    (∃ m : Fin k → F, Matrix.vecMul m G = c) ↔ c ∈ Submodule.span F (Set.range G.row) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  simp only [Matrix.vecMul_eq_sum]
  rfl

/-- **The supports of a code.**

1. input: a generator matrix of a linear code of length `n`
2. for each codeword `c`: compute `supp(c)` and add it to a set `S_w`, where `w = wt(c)`; if it
   is there already, change nothing
3. output: the sets `S_0, ..., S_n`

In Lean: the codewords are the products `m G` for all messages `m`, and the function returns the
set `S_w` for the weight `w` given as an argument. `mem_supportsOfGenBook` shows that it holds
the supports of the words of weight `w` of the code spanned by the rows of `G`. -/
@[book "alg:asm-supports"]
def supportsOfGenBook {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    [DecidableEq ι] {k : ℕ} (G : Matrix (Fin k) ι F) (w : ℕ) : Finset (Finset ι) :=
  ((univ.image (fun m : Fin k → F => Matrix.vecMul m G)).filter
    (fun c => hammingNorm c = w)).image suppBook

theorem supportsOfGenBook_eq_filter {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] {k : ℕ} (G : Matrix (Fin k) ι F) (w : ℕ) :
    supportsOfGenBook G w = ((univ.image (fun m : Fin k → F => Matrix.vecMul m G)).image
      suppBook).filter (fun b => b.card = w) := by
  rw [supportsOfGenBook]
  conv_rhs => rw [filter_image]
  rfl

theorem mem_supportsOfGenBook {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    [DecidableEq ι] {k : ℕ} (G : Matrix (Fin k) ι F) (w : ℕ) (s : Finset ι) :
    s ∈ supportsOfGenBook G w ↔
      ∃ c ∈ Submodule.span F (Set.range G.row), hammingNorm c = w ∧ suppBook c = s := by
  simp only [supportsOfGenBook, mem_image, mem_filter, mem_univ, true_and,
    ← exists_vecMul_iff_mem_span_book]
  constructor
  · rintro ⟨c, ⟨hc, hw⟩, rfl⟩
    exact ⟨c, hc, hw, rfl⟩
  · rintro ⟨c, hc, hw, rfl⟩
    exact ⟨c, ⟨hc, hw⟩, rfl⟩

theorem mem_supportsOfGenBook_of_isGenerator {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] {k : ℕ} {G : Matrix (Fin k) ι F}
    {C : Submodule F (ι → F)} (hG : IsGeneratorBook G C) (w : ℕ) (s : Finset ι) :
    s ∈ supportsOfGenBook G w ↔ ∃ c ∈ C, hammingNorm c = w ∧ suppBook c = s := by
  rw [mem_supportsOfGenBook, hG.2]

/-- The set of the supports of the words of weight `w` of a code `C`. -/
noncomputable def weightSupportsBook {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (C : Submodule F (ι → F)) (w : ℕ) : Finset (Finset ι) :=
  haveI := Classical.decPred (· ∈ C)
  ((univ : Finset (ι → F)).filter (fun c => c ∈ C ∧ hammingNorm c = w)).image suppBook

theorem mem_weightSupportsBook {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] {C : Submodule F (ι → F)} {w : ℕ} {b : Finset ι} :
    b ∈ weightSupportsBook C w ↔ ∃ c ∈ C, hammingNorm c = w ∧ suppBook c = b := by
  simp only [weightSupportsBook, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨c, ⟨hc, hw⟩, rfl⟩
    exact ⟨c, hc, hw, rfl⟩
  · rintro ⟨c, hc, hw, rfl⟩
    exact ⟨c, ⟨hc, hw⟩, rfl⟩

end Supports

section Fano

/-- The check matrix of the `[7, 4]` Hamming code whose column `j` is the number `j + 1`
written in base 2, with the lowest bit in the first row. -/
def hamming7CheckBook : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  !![1, 0, 1, 0, 1, 0, 1; 0, 1, 1, 0, 0, 1, 1; 0, 0, 0, 1, 1, 1, 1]

/-- The seven sets `123, 145, 167, 246, 257, 347, 356`, with the positions `1, ..., 7` written
as `0, ..., 6`. -/
def fanoLinesBook : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

/-- The seven sets of `fanoLinesBook` are the supports of the words of weight 3 of the
`[7, 4]` Hamming code. -/
theorem weightSupportsBook_hamming7 :
    weightSupportsBook (hammingCodeBook hamming7CheckBook) 3 = fanoLinesBook := by
  have h : weightSupportsBook (hammingCodeBook hamming7CheckBook) 3 =
      ((univ : Finset (Fin 7 → ZMod 2)).filter (fun c =>
        (∀ r, Matrix.mulVec hamming7CheckBook c r = 0) ∧ hammingNorm c = 3)).image suppBook := by
    ext b
    simp only [mem_weightSupportsBook, mem_hammingCodeBook, mem_image, mem_filter, mem_univ,
      true_and, funext_iff, Pi.zero_apply]
    constructor
    · rintro ⟨c, h1, h2, h3⟩
      exact ⟨c, ⟨h1, h2⟩, h3⟩
    · rintro ⟨c, ⟨h1, h2⟩, h3⟩
      exact ⟨c, h1, h2, h3⟩
  rw [h]
  decide +kernel

/-- **Seven points and seven lines.** For the seven supports `123, 145, 167, 246, 257, 347,
356` of the words of weight 3 of the `[7, 4]` Hamming code:

1. two different supports have exactly one common position;
2. two different positions lie together in exactly one support.

In Lean: the positions `1, ..., 7` are `0, ..., 6`, and `weightSupportsBook_hamming7` shows
that the seven sets are the supports of the words of weight 3. -/
@[book "prop:asm-fano"]
theorem asm_fano_book :
    (∀ L ∈ fanoLinesBook, ∀ L' ∈ fanoLinesBook, L ≠ L' → (L ∩ L').card = 1) ∧
      ∀ i j : Fin 7, i ≠ j → (fanoLinesBook.filter (fun L => i ∈ L ∧ j ∈ L)).card = 1 := by
  decide +kernel

end Fano

section Designs

/-- **Design.** Let `0 ≤ t ≤ k ≤ v` and `λ ≥ 1` be integers, and let `X` be a set of `v`
elements, called points. A set of `k`-subsets of `X`, called blocks, is a `t`-`(v, k, λ)`
design when each `t`-subset of `X` lies in exactly `λ` blocks. We also call it a t-design.

In Lean: the points are a finite type `α` with `v` elements, and the blocks are a finite set
`B` of finite sets of points. -/
@[book "def:asm-design"]
structure IsDesignBook (α : Type*) [Fintype α] [DecidableEq α] (t v k lam : ℕ)
    (B : Finset (Finset α)) : Prop where
  card_points : Fintype.card α = v
  t_le_k : t ≤ k
  k_le_v : k ≤ v
  one_le_lam : 1 ≤ lam
  card_block : ∀ b ∈ B, b.card = k
  count : ∀ T : Finset α, T.card = t → (B.filter (fun b => T ⊆ b)).card = lam

/-- **Steiner system.** A Steiner system `S(t, k, v)` is a `t`-`(v, k, 1)` design. -/
@[book "def:asm-steiner"]
abbrev IsSteinerBook (α : Type*) [Fintype α] [DecidableEq α] (t k v : ℕ)
    (B : Finset (Finset α)) : Prop :=
  IsDesignBook α t v k 1 B

variable {α : Type*} [DecidableEq α]

/-- The number of the subsets of `U` with `t` elements that contain `S`. -/
theorem card_supsets_book (U S : Finset α) (hSU : S ⊆ U) {t : ℕ} (hst : S.card ≤ t) :
    (U.powerset.filter (fun T => S ⊆ T ∧ T.card = t)).card =
      (U.card - S.card).choose (t - S.card) := by
  rw [← card_sdiff_of_subset hSU, ← card_powersetCard]
  refine card_bij' (fun T _ => T \ S) (fun R _ => R ∪ S) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_filter, mem_powerset] at hT
    rw [mem_powersetCard]
    exact ⟨sdiff_subset_sdiff hT.1 (subset_refl S), by
      rw [card_sdiff_of_subset hT.2.1, hT.2.2]⟩
  · intro R hR
    rw [mem_powersetCard] at hR
    have hd : Disjoint R S := disjoint_of_subset_left hR.1 sdiff_disjoint
    simp only [mem_filter, mem_powerset]
    refine ⟨union_subset (hR.1.trans sdiff_subset) hSU, subset_union_right, ?_⟩
    rw [card_union_of_disjoint hd, hR.2]
    omega
  · intro T hT
    simp only [mem_filter, mem_powerset] at hT
    exact sdiff_union_of_subset hT.2.1
  · intro R hR
    rw [mem_powersetCard] at hR
    exact union_sdiff_cancel_right (disjoint_of_subset_left hR.1 sdiff_disjoint)

variable [Fintype α]

/-- Double counting of the pairs `(T, b)` with `S ⊆ T ⊆ b` and `|T| = t`. -/
theorem count_mul_choose_book {t v k lam : ℕ} {B : Finset (Finset α)}
    (h : IsDesignBook α t v k lam B) {S : Finset α} (hst : S.card ≤ t) :
    (B.filter (fun b => S ⊆ b)).card * (k - S.card).choose (t - S.card) =
      lam * (v - S.card).choose (t - S.card) := by
  set 𝒯 := (univ : Finset α).powerset.filter (fun T => S ⊆ T ∧ T.card = t) with h𝒯def
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := B.filter (fun b => S ⊆ b)) (t := 𝒯) (r := fun b T => T ⊆ b)
  have hL : ∀ b ∈ B.filter (fun b => S ⊆ b),
      (𝒯.bipartiteAbove (fun b T => T ⊆ b) b).card = (k - S.card).choose (t - S.card) := by
    intro b hb
    rw [mem_filter] at hb
    rw [← h.card_block b hb.1, ← card_supsets_book b S hb.2 hst]
    congr 1
    ext T
    simp only [bipartiteAbove, h𝒯def, mem_filter, mem_powerset, subset_univ, true_and]
    tauto
  have hR : ∀ T ∈ 𝒯,
      ((B.filter (fun b => S ⊆ b)).bipartiteBelow (fun b T => T ⊆ b) T).card = lam := by
    intro T hT
    simp only [h𝒯def, mem_filter, mem_powerset] at hT
    rw [← h.count T hT.2.2]
    congr 1
    ext b
    simp only [bipartiteBelow, mem_filter]
    exact ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, hT.2.1.trans h'.2⟩, h'.2⟩⟩
  have hcard : 𝒯.card = (v - S.card).choose (t - S.card) := by
    rw [h𝒯def, card_supsets_book _ S (subset_univ S) hst, card_univ, h.card_points]
  rw [sum_congr rfl hL, sum_congr rfl hR, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    hcard] at hdc
  rw [hdc, mul_comm]

/-- **Blocks through a smaller set.** Let a `t`-`(v, k, λ)` design be given, and let
`0 ≤ s ≤ t`. Each `s`-subset of points lies in exactly
`λ_s = λ C(v - s, t - s) / C(k - s, t - s)` blocks. So the design is also an
`s`-`(v, k, λ_s)` design.

In Lean: the first part gives the number of blocks through an `s`-subset multiplied by
`C(k - s, t - s)`, and the second part uses the division of natural numbers, which is exact
here. -/
@[book "thm:asm-lambda-s"]
theorem asm_lambda_s_book {t v k lam : ℕ} {B : Finset (Finset α)}
    (h : IsDesignBook α t v k lam B) {s : ℕ} (hs : s ≤ t) :
    (∀ S : Finset α, S.card = s →
      (B.filter (fun b => S ⊆ b)).card * (k - s).choose (t - s) =
        lam * (v - s).choose (t - s)) ∧
      IsDesignBook α s v k (lam * (v - s).choose (t - s) / (k - s).choose (t - s)) B := by
  have htk := h.t_le_k
  have hkv := h.k_le_v
  have hmul : ∀ S : Finset α, S.card = s →
      (B.filter (fun b => S ⊆ b)).card * (k - s).choose (t - s) =
        lam * (v - s).choose (t - s) := by
    intro S hS
    subst hS
    exact count_mul_choose_book h hs
  have hpos : 0 < (k - s).choose (t - s) := Nat.choose_pos (by omega)
  have hpos' : 0 < lam * (v - s).choose (t - s) :=
    Nat.mul_pos h.one_le_lam (Nat.choose_pos (by omega))
  have heq : ∀ S : Finset α, S.card = s →
      (B.filter (fun b => S ⊆ b)).card =
        lam * (v - s).choose (t - s) / (k - s).choose (t - s) :=
    fun S hS => Nat.eq_div_of_mul_eq_left hpos.ne' (hmul S hS)
  refine ⟨hmul, h.card_points, by omega, hkv, ?_, h.card_block, heq⟩
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := s)
    (by rw [card_univ, h.card_points]; omega)
  rw [← heq S hS]
  have := hmul S hS
  rcases Nat.eq_zero_or_pos (B.filter (fun b => S ⊆ b)).card with h0 | h0
  · rw [h0, zero_mul] at this
    omega
  · exact h0

/-- **Divisibility conditions.** If a `t`-`(v, k, λ)` design exists, then `C(k - s, t - s)`
divides `λ C(v - s, t - s)` for `0 ≤ s ≤ t`. -/
@[book "prop:asm-divisibility"]
theorem asm_divisibility_book {t v k lam : ℕ} {B : Finset (Finset α)}
    (h : IsDesignBook α t v k lam B) {s : ℕ} (hs : s ≤ t) :
    (k - s).choose (t - s) ∣ lam * (v - s).choose (t - s) := by
  have htk := h.t_le_k
  have hkv := h.k_le_v
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := s)
    (by rw [card_univ, h.card_points]; omega)
  exact Dvd.intro_left _ ((asm_lambda_s_book h hs).1 S hS)

/-- **Test for a design.**

1. input: a set of `k`-subsets of `{1, ..., v}`, and `t ≤ k`
2. for each `t`-subset `T`: count the blocks that contain `T`
3. if all counts are the same number `λ ≥ 1`, output `λ`; if not, report that the blocks do not
   form a `t`-design

In Lean: the points are `Fin v`, the output `some λ` means that the blocks form a design with
this `λ`, and `none` is the report. `checkDesignBook_eq_some_iff_isDesign` gives the
correctness. -/
@[book "alg:asm-check-design"]
def checkDesignBook (v t : ℕ) (B : Finset (Finset (Fin v))) : Option ℕ :=
  if 1 ≤ (univ.powersetCard t).sup (fun T => (B.filter (fun b => T ⊆ b)).card) ∧
      ∀ T ∈ (univ : Finset (Fin v)).powersetCard t, (B.filter (fun b => T ⊆ b)).card =
        (univ.powersetCard t).sup (fun T => (B.filter (fun b => T ⊆ b)).card) then
    some ((univ.powersetCard t).sup (fun T => (B.filter (fun b => T ⊆ b)).card))
  else none

theorem checkDesignBook_eq_some {v t : ℕ} (htv : t ≤ v) (B : Finset (Finset (Fin v)))
    (lam : ℕ) :
    checkDesignBook v t B = some lam ↔
      1 ≤ lam ∧ ∀ T : Finset (Fin v), T.card = t → (B.filter (fun b => T ⊆ b)).card = lam := by
  have hne : ((univ : Finset (Fin v)).powersetCard t).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using htv)
  unfold checkDesignBook
  split_ifs with hc
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨hc.1, fun T hT => hc.2 T (mem_powersetCard.2 ⟨subset_univ T, hT⟩)⟩
    · rintro ⟨-, h2⟩
      obtain ⟨T, hT⟩ := hne
      rw [← hc.2 T hT, h2 T (mem_powersetCard.1 hT).2]
  · refine iff_of_false (by simp) ?_
    rintro ⟨h1, h2⟩
    have hsup : (univ.powersetCard t).sup (fun T => (B.filter (fun b => T ⊆ b)).card) = lam := by
      rw [sup_congr rfl (fun T hT => h2 T (mem_powersetCard.1 hT).2), sup_const hne]
    exact hc (by rw [hsup]; exact ⟨h1, fun T hT => h2 T (mem_powersetCard.1 hT).2⟩)

theorem checkDesignBook_eq_some_iff_isDesign {v t k : ℕ} (htk : t ≤ k) (hkv : k ≤ v)
    (B : Finset (Finset (Fin v))) (hB : ∀ b ∈ B, b.card = k) (lam : ℕ) :
    checkDesignBook v t B = some lam ↔ IsDesignBook (Fin v) t v k lam B := by
  rw [checkDesignBook_eq_some (htk.trans hkv)]
  exact ⟨fun h => ⟨Fintype.card_fin v, htk, hkv, h.1, hB, h.2⟩,
    fun h => ⟨h.one_le_lam, h.count⟩⟩

end Designs

section Transitive

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

theorem suppBook_comp_perm_inv (c : ι → F) (g : Equiv.Perm ι) :
    suppBook (c ∘ ⇑g⁻¹) = (suppBook c).image g := by
  ext j
  simp only [mem_suppBook, mem_image, Function.comp_apply]
  constructor
  · intro h
    exact ⟨g⁻¹ j, h, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    simpa using hi

theorem image_mem_weightSupportsBook [Fintype F] {C : Submodule F (ι → F)}
    {G : Subgroup (Equiv.Perm ι)}
    (hG : G ≤ AutBook C) {g : Equiv.Perm ι} (hg : g ∈ G) {w : ℕ} {b : Finset ι}
    (hb : b ∈ weightSupportsBook C w) : b.image g ∈ weightSupportsBook C w := by
  rw [mem_weightSupportsBook] at hb ⊢
  obtain ⟨c, hc, hw, rfl⟩ := hb
  have hg' : g⁻¹ ∈ AutBook C := hG (G.inv_mem hg)
  rw [mem_AutBook] at hg'
  refine ⟨c ∘ ⇑g⁻¹, ?_, ?_, suppBook_comp_perm_inv c g⟩
  · have hmem : c ∘ ⇑g⁻¹ ∈ (fun c : ι → F => c ∘ ⇑g⁻¹) '' (C : Set (ι → F)) := ⟨c, hc, rfl⟩
    rw [hg'] at hmem
    exact hmem
  · rw [← card_suppBook, suppBook_comp_perm_inv, card_image_of_injective _ g.injective,
      card_suppBook, hw]

theorem count_image_book [Fintype F] {C : Submodule F (ι → F)} {G : Subgroup (Equiv.Perm ι)}
    (hG : G ≤ AutBook C) {g : Equiv.Perm ι} (hg : g ∈ G) (w : ℕ) (T : Finset ι) :
    ((weightSupportsBook C w).filter (fun b => T.image g ⊆ b)).card =
      ((weightSupportsBook C w).filter (fun b => T ⊆ b)).card := by
  have h1 : (⇑g⁻¹ ∘ ⇑g) = id := funext fun x => by simp
  have h2 : (⇑g ∘ ⇑g⁻¹) = id := funext fun x => by simp
  symm
  refine card_bij' (fun b _ => b.image g) (fun b _ => b.image ⇑g⁻¹) ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_filter] at hb ⊢
    exact ⟨image_mem_weightSupportsBook hG hg hb.1, image_subset_image hb.2⟩
  · intro b hb
    rw [mem_filter] at hb ⊢
    refine ⟨image_mem_weightSupportsBook hG (G.inv_mem hg) hb.1, ?_⟩
    have := image_subset_image (f := ⇑g⁻¹) hb.2
    rwa [image_image, h1, image_id] at this
  · intro b _
    rw [image_image, h1, image_id]
  · intro b _
    rw [image_image, h2, image_id]

/-- **Designs from a group.** Let `C` be a linear code of length `n` over `𝔽_q`, and let `G` be a
group of permutations of the `n` positions that map `C` onto itself. Let `1 ≤ t ≤ n`, and
suppose that for all `t`-subsets `T` and `T'` of the positions some `g ∈ G` maps `T` onto `T'`.
Then for each `w ≥ t` for which `C` has a word of weight `w`, the supports of the words of
weight `w` form a `t`-design.

In Lean: `G` is a subgroup of `AutBook C`, the positions are a finite type `ι` with `n`
elements, and the conditions `1 ≤ t` and `t ≤ n` are not needed. -/
@[book "thm:asm-transitive"]
theorem asm_transitive_book [Fintype F] (C : Submodule F (ι → F)) (G : Subgroup (Equiv.Perm ι))
    (hG : G ≤ AutBook C) {t : ℕ}
    (hhom : ∀ T T' : Finset ι, T.card = t → T'.card = t → ∃ g ∈ G, T.image g = T')
    {w : ℕ} (htw : t ≤ w) (hw : ∃ c ∈ C, hammingNorm c = w) :
    ∃ lam, IsDesignBook ι t (Fintype.card ι) w lam (weightSupportsBook C w) := by
  obtain ⟨c, hc, hcw⟩ := hw
  obtain ⟨T0, hT0s, hT0⟩ := exists_subset_card_eq (s := suppBook c) (n := t)
    (by rw [card_suppBook, hcw]; exact htw)
  refine ⟨((weightSupportsBook C w).filter (fun b => T0 ⊆ b)).card, rfl, htw, ?_, ?_, ?_, ?_⟩
  · rw [← hcw, ← card_suppBook]
    exact card_le_univ _
  · exact card_pos.mpr ⟨suppBook c,
      mem_filter.2 ⟨mem_weightSupportsBook.2 ⟨c, hc, hcw, rfl⟩, hT0s⟩⟩
  · intro b hb
    obtain ⟨c', -, hw', rfl⟩ := mem_weightSupportsBook.1 hb
    rw [card_suppBook, hw']
  · intro T hT
    obtain ⟨g, hg, rfl⟩ := hhom T0 T hT0 hT
    exact count_image_book hG hg w T0

end Transitive

section Hamming

/-- The generator matrix of the cyclic `[7, 4]` code with the generator polynomial
`1 + x + x^3`: its rows are the words of `x^i (1 + x + x^3)` for `i = 0, 1, 2, 3`. -/
def cyclic7GenBook : Matrix (Fin 4) (Fin 7) (ZMod 2) :=
  !![1, 1, 0, 1, 0, 0, 0; 0, 1, 1, 0, 1, 0, 0; 0, 0, 1, 1, 0, 1, 0; 0, 0, 0, 1, 1, 0, 1]

/-- The supports of the 16 words of the cyclic `[7, 4]` code. -/
theorem cyclic7Supports_book :
    (univ.image (fun m : Fin 4 → ZMod 2 => Matrix.vecMul m cyclic7GenBook)).image suppBook =
      {∅, {0, 1, 3}, {0, 2, 6}, {0, 4, 5}, {1, 2, 4}, {1, 5, 6}, {2, 3, 5}, {3, 4, 6},
        {0, 1, 2, 5}, {0, 1, 4, 6}, {0, 2, 3, 4}, {0, 3, 5, 6}, {1, 2, 3, 6}, {1, 3, 4, 5},
        {2, 4, 5, 6}, univ} := by
  decide +kernel

/-- A design check on `Fin v` that needs only the `t`-subsets in `powersetCard`. -/
theorem isDesignBook_fin_of_check {v t k lam : ℕ} (htk : t ≤ k) (hkv : k ≤ v) (hlam : 1 ≤ lam)
    (B : Finset (Finset (Fin v))) (hB : ∀ b ∈ B, b.card = k)
    (h : ∀ T ∈ (univ : Finset (Fin v)).powersetCard t, (B.filter (fun b => T ⊆ b)).card = lam) :
    IsDesignBook (Fin v) t v k lam B :=
  ⟨Fintype.card_fin v, htk, hkv, hlam, hB,
    fun T hT => h T (mem_powersetCard.2 ⟨subset_univ T, hT⟩)⟩

/-- **Designs in the Hamming code.**

1. The group of the 21 maps `i ↦ ai + c` with `a ∈ {1, 2, 4}` and `c ∈ ℤ/7` can map each pair
   of positions modulo 7 onto each other pair.
2. The supports of the words of weight 3, 4 and 7 of the cyclic `[7, 4]` code form 2-designs
   with `λ = 1`, `2` and `1`.

In Lean: the positions are `Fin 7`, with the arithmetic modulo 7. The cyclic code is spanned by
the rows of `cyclic7GenBook`, and `supportsOfGenBook` gives the supports of its words of each
weight (see `mem_supportsOfGenBook`). -/
@[book "prop:asm-hamming-designs"]
theorem asm_hamming_designs_book :
    (∀ P ∈ (univ : Finset (Fin 7)).powersetCard 2, ∀ P' ∈ (univ : Finset (Fin 7)).powersetCard 2,
      ∃ a ∈ ({1, 2, 4} : Finset (Fin 7)), ∃ c : Fin 7, P.image (fun i => a * i + c) = P') ∧
    IsDesignBook (Fin 7) 2 7 3 1 (supportsOfGenBook cyclic7GenBook 3) ∧
    IsDesignBook (Fin 7) 2 7 4 2 (supportsOfGenBook cyclic7GenBook 4) ∧
    IsDesignBook (Fin 7) 2 7 7 1 (supportsOfGenBook cyclic7GenBook 7) := by
  have hto : ∀ P ∈ (univ : Finset (Fin 7)).powersetCard 2, ∃ a ∈ ({1, 2, 4} : Finset (Fin 7)),
      ∃ c : Fin 7, P.image (fun i => a * i + c) = {0, 1} := by decide +kernel
  have hfrom : ∀ P ∈ (univ : Finset (Fin 7)).powersetCard 2, ∃ a ∈ ({1, 2, 4} : Finset (Fin 7)),
      ∃ c : Fin 7, ({0, 1} : Finset (Fin 7)).image (fun i => a * i + c) = P := by decide +kernel
  have hmul : ∀ a ∈ ({1, 2, 4} : Finset (Fin 7)), ∀ a' ∈ ({1, 2, 4} : Finset (Fin 7)),
      a' * a ∈ ({1, 2, 4} : Finset (Fin 7)) := by decide
  refine ⟨fun P hP P' hP' => ?_, ?_⟩
  · obtain ⟨a, ha, c, hc⟩ := hto P hP
    obtain ⟨a', ha', c', hc'⟩ := hfrom P' hP'
    refine ⟨a' * a, hmul a ha a' ha', a' * c + c', ?_⟩
    rw [← hc', ← hc, image_image]
    refine image_congr fun i _ => ?_
    simp only [Function.comp_apply]
    open Fin.CommRing in ring
  rw [supportsOfGenBook_eq_filter, supportsOfGenBook_eq_filter, supportsOfGenBook_eq_filter,
    cyclic7Supports_book]
  exact ⟨isDesignBook_fin_of_check (by norm_num) (by norm_num) le_rfl _ (by decide +kernel)
      (by decide +kernel),
    isDesignBook_fin_of_check (by norm_num) (by norm_num) (by norm_num) _ (by decide +kernel)
      (by decide +kernel),
    isDesignBook_fin_of_check (by norm_num) (by norm_num) le_rfl _ (by decide +kernel)
      (by decide +kernel)⟩

end Hamming

section AvoidFisher

variable {α : Type*} [DecidableEq α]

/-- The alternating sum of Pascal's rule. -/
theorem sum_alternating_choose_succ_book (g : ℕ → ℤ) (j : ℕ) :
    ∑ m ∈ range (j + 2), (-1) ^ m * ((j + 1).choose m : ℤ) * g m =
      ∑ m ∈ range (j + 1), (-1) ^ m * (j.choose m : ℤ) * g m -
        ∑ m ∈ range (j + 1), (-1) ^ m * (j.choose m : ℤ) * g (m + 1) := by
  have h : ∑ m ∈ range (j + 1), (-1) ^ m * (j.choose m : ℤ) * g m =
      ∑ m ∈ range (j + 1), (-1) ^ (m + 1) * (j.choose (m + 1) : ℤ) * g (m + 1) + g 0 := by
    have h1 := sum_range_succ (fun m => (-1) ^ m * (j.choose m : ℤ) * g m) (j + 1)
    rw [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero] at h1
    rw [← h1, sum_range_succ']
    simp
  rw [h, sum_range_succ', add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun m _ => ?_
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  · simp

variable [Fintype α]

/-- The number of the blocks that contain `I` and no point of `J`, from the numbers
`λ_s` of the blocks through an `s`-subset. -/
theorem card_avoid_book {t v k lam : ℕ} {B : Finset (Finset α)}
    (h : IsDesignBook α t v k lam B) (J : Finset α) :
    ∀ I : Finset α, Disjoint I J → I.card + J.card ≤ t →
      ((B.filter fun b => I ⊆ b ∧ Disjoint b J).card : ℤ) =
        ∑ m ∈ range (J.card + 1), (-1) ^ m * (J.card.choose m : ℤ) *
          ((lam * (v - (I.card + m)).choose (t - (I.card + m)) /
            (k - (I.card + m)).choose (t - (I.card + m)) : ℕ) : ℤ) := by
  induction J using Finset.induction_on with
  | empty =>
    intro I _ hI
    have hc := (asm_lambda_s_book h (s := I.card) (by simpa using hI)).2.count I rfl
    simpa using congrArg (Nat.cast : ℕ → ℤ) hc
  | insert a J ha ih =>
    intro I hIJ hcard
    rw [disjoint_insert_right] at hIJ
    rw [card_insert_of_notMem ha] at hcard ⊢
    have h1 := ih I hIJ.2 (by omega)
    have h2 := ih (insert a I) (disjoint_insert_left.2 ⟨ha, hIJ.2⟩)
      (by rw [card_insert_of_notMem hIJ.1]; omega)
    rw [card_insert_of_notMem hIJ.1] at h2
    have h3 : (B.filter fun b => I ⊆ b ∧ Disjoint b J).card =
        (B.filter fun b => I ⊆ b ∧ Disjoint b (insert a J)).card +
          (B.filter fun b => insert a I ⊆ b ∧ Disjoint b J).card := by
      rw [← card_union_of_disjoint]
      · congr 1
        ext b
        simp only [mem_union, mem_filter, disjoint_insert_right, insert_subset_iff]
        tauto
      · rw [disjoint_left]
        intro b hb hb'
        simp only [mem_filter, disjoint_insert_right, insert_subset_iff] at hb hb'
        exact hb.2.2.1 hb'.2.1.1
    rw [show J.card + 1 + 1 = J.card + 2 from rfl,
      sum_alternating_choose_succ_book (fun m =>
        ((lam * (v - (I.card + m)).choose (t - (I.card + m)) /
          (k - (I.card + m)).choose (t - (I.card + m)) : ℕ) : ℤ)), ← h1]
    have e : ∀ m, I.card + 1 + m = I.card + (m + 1) := fun m => by omega
    simp only [e] at h2
    rw [← h2, h3]
    push_cast
    ring

/-- **Blocks with prescribed points.** Let a `t`-`(v, k, λ)` design be given. Let `I` and `J` be
disjoint sets of `i` and `j` points with `i + j ≤ t`. The number of blocks that contain `I` and
no point of `J` is `∑_{m=0}^{j} (-1)^m C(j, m) λ_{i+m}`. If `v - k ≥ t`, the complements of the
blocks form a `t`-design with block size `v - k`.

In Lean: `λ_s = λ C(v - s, t - s) / C(k - s, t - s)`, as in `asm_lambda_s_book`, and the sum is a
sum of integers. -/
@[book "prop:asm-avoid"]
theorem asm_avoid_book {t v k lam : ℕ} {B : Finset (Finset α)}
    (h : IsDesignBook α t v k lam B) :
    (∀ I J : Finset α, Disjoint I J → I.card + J.card ≤ t →
      ((B.filter fun b => I ⊆ b ∧ Disjoint b J).card : ℤ) =
        ∑ m ∈ range (J.card + 1), (-1) ^ m * (J.card.choose m : ℤ) *
          ((lam * (v - (I.card + m)).choose (t - (I.card + m)) /
            (k - (I.card + m)).choose (t - (I.card + m)) : ℕ) : ℤ)) ∧
      (t ≤ v - k → ∃ lam', IsDesignBook α t v (v - k) lam' (B.image fun b => bᶜ)) := by
  refine ⟨fun I J => card_avoid_book h J I, fun hvk => ?_⟩
  have htk := h.t_le_k
  have hkv := h.k_le_v
  -- the blocks of the new design that contain `T` are the complements of the blocks that avoid `T`
  have hcount : ∀ T : Finset α, ((B.image fun b => bᶜ).filter fun b => T ⊆ b).card =
      (B.filter fun b => ∅ ⊆ b ∧ Disjoint b T).card := by
    intro T
    rw [filter_image, card_image_of_injective _ compl_injective]
    congr 1
    ext b
    simp only [mem_filter, empty_subset, true_and, subset_compl_iff_disjoint_left]
  have hall : ∀ T T' : Finset α, T.card = t → T'.card = t →
      (B.filter fun b => ∅ ⊆ b ∧ Disjoint b T).card =
        (B.filter fun b => ∅ ⊆ b ∧ Disjoint b T').card := by
    intro T T' hT hT'
    have h1 := card_avoid_book h T ∅ (disjoint_empty_left _) (by simp [hT])
    have h2 := card_avoid_book h T' ∅ (disjoint_empty_left _) (by simp [hT'])
    rw [hT] at h1
    rw [hT'] at h2
    exact_mod_cast h1.trans h2.symm
  -- there is a block
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := t)
    (by rw [card_univ, h.card_points]; omega)
  have hne : 0 < (B.filter fun b => T ⊆ b).card := by
    rw [h.count T hT]
    exact h.one_le_lam
  obtain ⟨b, hb⟩ := card_pos.1 hne
  have hbB := (mem_filter.1 hb).1
  obtain ⟨T₀, hT₀b, hT₀⟩ := exists_subset_card_eq (s := bᶜ) (n := t)
    (by rw [card_compl, h.card_points, h.card_block b hbB]; exact hvk)
  refine ⟨(B.filter fun b => ∅ ⊆ b ∧ Disjoint b T₀).card, h.card_points, hvk, Nat.sub_le _ _,
    ?_, ?_, ?_⟩
  · exact card_pos.2 ⟨b, mem_filter.2 ⟨hbB, empty_subset _,
      subset_compl_iff_disjoint_left.1 hT₀b⟩⟩
  · intro b' hb'
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hb'
    rw [card_compl, h.card_points, h.card_block c hc]
  · intro T' hT'
    rw [hcount, hall T' T₀ hT' hT₀]

/-- **Fisher's inequality.** A `2`-`(v, k, λ)` design with `2 ≤ k < v` has at least `v` blocks.

In Lean: the condition `2 ≤ k` is a part of the definition of a design. -/
@[book "thm:asm-fisher"]
theorem asm_fisher_book {v k lam : ℕ} {B : Finset (Finset α)}
    (h : IsDesignBook α 2 v k lam B) (hkv : k < v) : v ≤ B.card := by
  have h2k := h.t_le_k
  have hlam := h.one_le_lam
  obtain ⟨hmul, h1⟩ := asm_lambda_s_book h (s := 1) (by norm_num)
  set r := lam * (v - 1).choose (2 - 1) / (k - 1).choose (2 - 1) with hr
  have hrx : ∀ x : α, (B.filter fun b => x ∈ b).card = r := by
    intro x
    rw [← h1.count {x} (card_singleton x)]
    simp
  have hrlam : lam < r := by
    obtain ⟨x⟩ : Nonempty α := Fintype.card_pos_iff.1 (by rw [h.card_points]; omega)
    have h3 := hmul {x} (card_singleton x)
    rw [h1.count {x} (card_singleton x)] at h3
    simp only [Nat.add_one_sub_one, Nat.choose_one_right] at h3
    by_contra hle
    have h4 : r * (k - 1) ≤ lam * (k - 1) := Nat.mul_le_mul_right _ (not_lt.1 hle)
    have h5 : lam * (k - 1) < lam * (v - 1) := Nat.mul_lt_mul_of_pos_left (by omega) hlam
    omega
  have hpair : ∀ x y : α, x ≠ y → (B.filter fun b => x ∈ b ∧ y ∈ b).card = lam := by
    intro x y hxy
    rw [← h.count {x, y} (card_pair hxy)]
    simp [insert_subset_iff]
  -- the rows of the incidence matrix are linearly independent
  have hli : LinearIndependent ℚ fun (x : α) (b : B) => if x ∈ b.1 then (1 : ℚ) else 0 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hb : ∀ b ∈ B, ∑ x, (if x ∈ b then c x else 0) = 0 := by
      intro b hb
      have := congrFun hc ⟨b, hb⟩
      simpa [Finset.sum_apply] using this
    have hx : ∀ x, ((r : ℚ) - lam) * c x + lam * ∑ y, c y = 0 := by
      intro x
      have h3 : ∑ b ∈ B with x ∈ b, ∑ y, (if y ∈ b then c y else 0) = 0 :=
        sum_eq_zero fun b hb' => hb b (mem_filter.1 hb').1
      rw [sum_comm] at h3
      have h4 : ∀ y, ∑ b ∈ B with x ∈ b, (if y ∈ b then c y else 0) =
          lam * c y + if y = x then ((r : ℚ) - lam) * c x else 0 := by
        intro y
        rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
        by_cases hyx : y = x
        · subst hyx
          simp only [and_self, hrx, ite_true]
          ring
        · rw [hpair x y (Ne.symm hyx), ite_eq_right hyx, add_zero]
      rw [sum_congr rfl fun y _ => h4 y, sum_add_distrib, ← mul_sum, sum_ite_eq' univ x] at h3
      simp only [mem_univ, ite_true] at h3
      linarith
    have hpos : (0 : ℚ) < (r : ℚ) - lam := by
      have : (lam : ℚ) < r := by exact_mod_cast hrlam
      linarith
    have hS : ∑ y, c y = 0 := by
      have h3 := sum_congr (rfl : (univ : Finset α) = univ) fun x _ => hx x
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_const_zero] at h3
      have h4 : (((r : ℚ) - lam) + (univ : Finset α).card * lam) * ∑ y, c y = 0 := by
        linear_combination h3
      have h5 : (0 : ℚ) < ((r : ℚ) - lam) + (univ : Finset α).card * lam := by positivity
      exact (mul_eq_zero.1 h4).resolve_left h5.ne'
    intro x
    have h3 := hx x
    rw [hS, mul_zero, add_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left hpos.ne'
  have h3 := hli.fintype_card_le_finrank
  rwa [h.card_points, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h3

end AvoidFisher

section GolayDesigns

/-- A family of `k`-subsets in which two different members share fewer than `t` points, and
which is large enough, is a Steiner system. -/
theorem isSteinerBook_of_card {α : Type*} [Fintype α] [DecidableEq α] {t k v : ℕ}
    {B : Finset (Finset α)} (hv : Fintype.card α = v) (htk : t ≤ k) (hkv : k ≤ v)
    (hcard : ∀ b ∈ B, b.card = k) (hpair : ∀ b ∈ B, ∀ b' ∈ B, t ≤ (b ∩ b').card → b = b')
    (hcount : v.choose t ≤ B.card * k.choose t) : IsSteinerBook α t k v B := by
  have hle : ∀ T ∈ powersetCard t (univ : Finset α), (B.filter fun b => T ⊆ b).card ≤ 1 := by
    intro T hT
    rw [mem_powersetCard] at hT
    rw [card_le_one]
    intro b hb b' hb'
    rw [mem_filter] at hb hb'
    exact hpair b hb.1 b' hb'.1 (hT.2 ▸ card_le_card (subset_inter hb.2 hb'.2))
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := powersetCard t (univ : Finset α)) (t := B) (r := fun T b => T ⊆ b)
  have hR : ∀ b ∈ B, ((powersetCard t (univ : Finset α)).bipartiteBelow
      (fun T b => T ⊆ b) b).card = k.choose t := by
    intro b hb
    rw [← hcard b hb, ← card_powersetCard]
    congr 1
    ext T
    simp only [bipartiteBelow, mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  rw [sum_congr rfl hR, sum_const, smul_eq_mul] at hdc
  have hone : ∑ _T ∈ powersetCard t (univ : Finset α), 1 = v.choose t := by
    rw [sum_const, card_powersetCard, card_univ, hv, smul_eq_mul, mul_one]
  have heq : ∑ T ∈ powersetCard t (univ : Finset α), (B.filter fun b => T ⊆ b).card =
      ∑ _T ∈ powersetCard t (univ : Finset α), 1 :=
    le_antisymm (sum_le_sum hle) (by rw [hone]; exact hcount.trans hdc.ge)
  refine ⟨hv, htk, hkv, le_rfl, hcard, fun T hT => ?_⟩
  exact (sum_eq_sum_iff_of_le hle).1 heq T (mem_powersetCard.2 ⟨subset_univ T, hT⟩)

theorem card_block_weightSupportsBook {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] {C : Submodule F (ι → F)} {w : ℕ} :
    ∀ b ∈ weightSupportsBook C w, b.card = w := by
  intro b hb
  obtain ⟨c, -, hw, rfl⟩ := mem_weightSupportsBook.1 hb
  exact hw

/-- A binary word is determined by its support. -/
theorem suppBook_injective_zmod_two {ι : Type*} [Fintype ι] :
    Function.Injective (suppBook : (ι → ZMod 2) → Finset ι) := by
  intro c c' h
  ext i
  have hi : c i ≠ 0 ↔ c' i ≠ 0 := by rw [← mem_suppBook, h, mem_suppBook]
  rcases zmod_two_cases_book (c i) with h1 | h1 <;>
    rcases zmod_two_cases_book (c' i) with h2 | h2 <;> simp_all

theorem weightSupportsBook_eq_image {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (w : ℕ) : weightSupportsBook C w =
      ((codeWordsBook C).filter fun c => hammingNorm c = w).image suppBook := by
  ext b
  simp only [mem_weightSupportsBook, mem_image, mem_filter, mem_codeWordsBook, and_assoc]

theorem card_octads_book : (weightSupportsBook golay24Book 8).card = 759 := by
  rw [weightSupportsBook_eq_image, card_image_of_injective _ suppBook_injective_zmod_two,
    golay24_counts_book.1]

/-- The support of a sum lies in the union of the supports without the points where the words
cancel. -/
theorem card_supp_add_book {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (c c' : ι → F) (I : Finset ι) (hI : I ⊆ suppBook c ∩ suppBook c')
    (h : ∀ i ∈ I, c i + c' i = 0) :
    hammingNorm (c + c') + I.card + (suppBook c ∩ suppBook c').card ≤
      hammingNorm c + hammingNorm c' := by
  have h1 : suppBook (c + c') ⊆ (suppBook c ∪ suppBook c') \ I := by
    intro i hi
    rw [mem_suppBook, Pi.add_apply] at hi
    rw [mem_sdiff, mem_union, mem_suppBook, mem_suppBook]
    refine ⟨?_, fun hiI => hi (h i hiI)⟩
    by_contra hn
    push Not at hn
    rw [hn.1, hn.2, add_zero] at hi
    exact hi rfl
  have h2 := card_le_card h1
  have h3 : I ⊆ suppBook c ∪ suppBook c' := hI.trans inter_subset_union
  rw [card_sdiff_of_subset h3, card_suppBook] at h2
  have h4 := card_union_add_card_inter (suppBook c) (suppBook c')
  have h5 := card_le_card h3
  rw [card_suppBook, card_suppBook] at h4
  omega

theorem octads_steiner_book : IsSteinerBook (Fin 24) 5 8 24 (weightSupportsBook golay24Book 8) := by
  refine isSteinerBook_of_card (Fintype.card_fin 24) (by norm_num) (by norm_num)
    card_block_weightSupportsBook ?_ (by rw [card_octads_book]; decide +kernel)
  intro b hb b' hb' h5
  obtain ⟨c, hc, hw, rfl⟩ := mem_weightSupportsBook.1 hb
  obtain ⟨c', hc', hw', rfl⟩ := mem_weightSupportsBook.1 hb'
  have h := card_supp_add_book c c' _ (subset_refl _) fun i hi => by
    rw [mem_inter, mem_suppBook, mem_suppBook] at hi
    have h1 := (zmod_two_cases_book (c i)).resolve_left hi.1
    have h2 := (zmod_two_cases_book (c' i)).resolve_left hi.2
    rw [h1, h2]
    exact zmod_two_add_self_book 1
  by_contra hne
  have h0 : c + c' ≠ 0 := by
    intro h0
    refine hne (congrArg suppBook (funext fun i => zmod_two_add_eq_zero_book _ _ ?_))
    exact congrFun h0 i
  have := eight_le_golay24_book (golay24Book.add_mem hc hc') h0
  omega

theorem one_mem_golay24_book : (1 : Fin 24 → ZMod 2) ∈ golay24Book := by
  have h : 0 < #((codeWordsBook golay24Book).filter fun c => hammingNorm c = 24) := by
    rw [golay24_counts_book.2.2.2]
    exact one_pos
  obtain ⟨c, hc⟩ := card_pos.1 h
  rw [mem_filter, mem_codeWordsBook] at hc
  have hu : suppBook c = univ := by
    rw [← card_eq_iff_eq_univ, card_suppBook, hc.2, Fintype.card_fin]
  have h1 : c = 1 := by
    ext i
    have hi : i ∈ suppBook c := by rw [hu]; exact mem_univ i
    rw [mem_suppBook] at hi
    exact (zmod_two_cases_book (c i)).resolve_left hi
  exact h1 ▸ hc.1

theorem suppBook_add_one_zmod_two {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ZMod 2) :
    suppBook (c + 1) = (suppBook c)ᶜ := by
  ext i
  rw [mem_compl, mem_suppBook, mem_suppBook, Pi.add_apply, Pi.one_apply]
  rcases zmod_two_cases_book (c i) with h | h <;> rw [h] <;> decide

theorem weightSupports_sixteen_book :
    weightSupportsBook golay24Book 16 = (weightSupportsBook golay24Book 8).image fun b => bᶜ := by
  ext b
  rw [mem_image, mem_weightSupportsBook]
  constructor
  · rintro ⟨c, hc, hw, rfl⟩
    have h1 : c + 1 ∈ golay24Book := golay24Book.add_mem hc one_mem_golay24_book
    have h2 : hammingNorm (c + 1) = 8 := by
      rw [← card_suppBook, suppBook_add_one_zmod_two, card_compl, card_suppBook, hw,
        Fintype.card_fin]
    refine ⟨suppBook (c + 1), ?_, ?_⟩
    · rw [mem_weightSupportsBook]
      exact ⟨c + 1, h1, h2, rfl⟩
    · rw [suppBook_add_one_zmod_two, compl_compl]
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hw, rfl⟩ := mem_weightSupportsBook.1 hb
    refine ⟨c + 1, golay24Book.add_mem hc one_mem_golay24_book, ?_,
      suppBook_add_one_zmod_two c⟩
    rw [← card_suppBook, suppBook_add_one_zmod_two, card_compl, card_suppBook, hw,
      Fintype.card_fin]

/-- The number of the blocks of a design. -/
theorem card_blocks_book {α : Type*} [Fintype α] [DecidableEq α] {t v k lam : ℕ}
    {B : Finset (Finset α)} (h : IsDesignBook α t v k lam B) :
    B.card * k.choose t = lam * v.choose t := by
  have h0 := (asm_lambda_s_book h (Nat.zero_le t)).1 ∅ card_empty
  simpa using h0

/-- **The Steiner system `S(5, 8, 24)`.** The supports of the 759 words of weight 8 of `G_24`
form a Steiner system `S(5, 8, 24)`. The supports of the 759 words of weight 16 form a
`5`-`(24, 16, 78)` design.

In Lean: the points are the positions `0, …, 23`. -/
@[book "thm:asm-s5824"]
theorem asm_s5824_book :
    (weightSupportsBook golay24Book 8).card = 759 ∧
      IsSteinerBook (Fin 24) 5 8 24 (weightSupportsBook golay24Book 8) ∧
      (weightSupportsBook golay24Book 16).card = 759 ∧
      IsDesignBook (Fin 24) 5 24 16 78 (weightSupportsBook golay24Book 16) := by
  have h16 : (weightSupportsBook golay24Book 16).card = 759 := by
    rw [weightSupports_sixteen_book, card_image_of_injective _ compl_injective, card_octads_book]
  obtain ⟨lam, hlam⟩ := (asm_avoid_book octads_steiner_book).2 (by norm_num)
  rw [← weightSupports_sixteen_book] at hlam
  have h1 := card_blocks_book hlam
  rw [h16, show Nat.choose (24 - 8) 5 = 4368 by decide +kernel,
    show Nat.choose 24 5 = 42504 by decide +kernel] at h1
  obtain rfl : lam = 78 := by omega
  exact ⟨card_octads_book, octads_steiner_book, h16, hlam⟩

section Punctured

variable (x : Fin 24 → ZMod 2)

theorem mem_supp_puncture_book (i : Fin 23) :
    i ∈ suppBook (LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.last 23).succAbove x) ↔
      Fin.castSucc i ∈ suppBook x := by
  rw [mem_suppBook, mem_suppBook, LinearMap.funLeft_apply, Fin.succAbove_last]

theorem hammingNorm_puncture_eq_book :
    hammingNorm x = hammingNorm (LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.last 23).succAbove x) +
      if Fin.last 23 ∈ suppBook x then 1 else 0 := by
  rw [hammingNorm_castSucc_book x]
  simp only [mem_suppBook]
  congr 2
  ext i
  rw [LinearMap.funLeft_apply, Fin.succAbove_last]

end Punctured

theorem castSucc_mem_map_book (b : Finset (Fin 23)) (i : Fin 23) :
    Fin.castSucc i ∈ b.map Fin.castSuccEmb ↔ i ∈ b := by
  rw [mem_map]
  constructor
  · rintro ⟨j, hj, h⟩
    rwa [← Fin.castSucc_injective _ h]
  · exact fun h => ⟨i, h, rfl⟩

theorem last_notMem_map_book (b : Finset (Fin 23)) :
    Fin.last 23 ∉ b.map Fin.castSuccEmb := by
  rw [mem_map]
  rintro ⟨j, -, h⟩
  exact (Fin.castSucc_lt_last j).ne h

/-- The words of weight 7 of `G_23` come from the octads through the last position. -/
theorem mem_weight_seven_book (b : Finset (Fin 23)) :
    b ∈ weightSupportsBook golay23Book 7 ↔
      insert (Fin.last 23) (b.map Fin.castSuccEmb) ∈ weightSupportsBook golay24Book 8 := by
  rw [mem_weightSupportsBook, mem_weightSupportsBook]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hw, rfl⟩
    have h1 := hammingNorm_puncture_eq_book x
    rw [hw] at h1
    have h2 := golay24_weights_book hx
    have hl : Fin.last 23 ∈ suppBook x := by
      by_contra hl
      rw [ite_eq_right hl] at h1
      omega
    rw [ite_eq_left hl] at h1
    refine ⟨x, hx, h1, ?_⟩
    ext i
    induction i using Fin.lastCases with
    | last => exact iff_of_true hl (mem_insert_self _ _)
    | cast i =>
      rw [mem_insert, castSucc_mem_map_book, mem_supp_puncture_book,
        or_iff_right (Fin.castSucc_lt_last i).ne]
  · rintro ⟨x, hx, hw, hs⟩
    have h1 := hammingNorm_puncture_eq_book x
    rw [hs, ite_eq_left (mem_insert_self _ _), hw] at h1
    refine ⟨_, ⟨x, hx, rfl⟩, by omega, ?_⟩
    ext i
    rw [mem_supp_puncture_book, hs, mem_insert, castSucc_mem_map_book,
      or_iff_right (Fin.castSucc_lt_last i).ne]

/-- The words of weight 8 of `G_23` come from the octads that avoid the last position. -/
theorem mem_weight_eight_book (b : Finset (Fin 23)) :
    b ∈ weightSupportsBook golay23Book 8 ↔
      b.map Fin.castSuccEmb ∈ weightSupportsBook golay24Book 8 := by
  rw [mem_weightSupportsBook, mem_weightSupportsBook]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hw, rfl⟩
    have h1 := hammingNorm_puncture_eq_book x
    rw [hw] at h1
    have h2 := golay24_weights_book hx
    have hl : Fin.last 23 ∉ suppBook x := by
      intro hl
      rw [ite_eq_left hl] at h1
      omega
    rw [ite_eq_right hl] at h1
    refine ⟨x, hx, h1, ?_⟩
    ext i
    induction i using Fin.lastCases with
    | last => exact iff_of_false hl (last_notMem_map_book _)
    | cast i => rw [castSucc_mem_map_book, mem_supp_puncture_book]
  · rintro ⟨x, hx, hw, hs⟩
    have h1 := hammingNorm_puncture_eq_book x
    rw [hs, ite_eq_right (last_notMem_map_book b), hw] at h1
    refine ⟨_, ⟨x, hx, rfl⟩, by omega, ?_⟩
    ext i
    rw [mem_supp_puncture_book, hs, castSucc_mem_map_book]

theorem map_filter_castSucc_book (b : Finset (Fin 24)) :
    (univ.filter fun i : Fin 23 => Fin.castSucc i ∈ b).map Fin.castSuccEmb =
      b.erase (Fin.last 23) := by
  ext i
  induction i using Fin.lastCases with
  | last => exact iff_of_false (last_notMem_map_book _) (notMem_erase _ _)
  | cast i =>
    rw [castSucc_mem_map_book, mem_erase, mem_filter]
    exact ⟨fun h => ⟨(Fin.castSucc_lt_last i).ne, h.2⟩, fun h => ⟨mem_univ i, h.2⟩⟩

/-- **Designs in the Golay code of length 23.** The supports of the words of weight 7 of `G_23`
form a Steiner system `S(4, 7, 23)` with 253 blocks. Those of weight 8 form a `4`-`(23, 8, 4)`
design with 506 blocks. -/
@[book "prop:asm-s4723"]
theorem asm_s4723_book :
    (IsSteinerBook (Fin 23) 4 7 23 (weightSupportsBook golay23Book 7) ∧
      (weightSupportsBook golay23Book 7).card = 253) ∧
      IsDesignBook (Fin 23) 4 23 8 4 (weightSupportsBook golay23Book 8) ∧
      (weightSupportsBook golay23Book 8).card = 506 := by
  set B := weightSupportsBook golay24Book 8 with hB
  have hS : IsSteinerBook (Fin 24) 5 8 24 B := octads_steiner_book
  have h7 : ∀ T : Finset (Fin 23), T.card = 4 →
      ((weightSupportsBook golay23Book 7).filter fun b => T ⊆ b).card =
        (B.filter fun b => T.map Fin.castSuccEmb ⊆ b ∧ Fin.last 23 ∈ b).card := by
    intro T _
    refine card_bij (fun b _ => insert (Fin.last 23) (b.map Fin.castSuccEmb)) ?_ ?_ ?_
    · intro b hb
      rw [mem_filter] at hb ⊢
      exact ⟨(mem_weight_seven_book b).1 hb.1,
        (map_subset_map.2 hb.2).trans (subset_insert _ _), mem_insert_self _ _⟩
    · intro b _ b' _ h
      have h1 := congrArg (fun s : Finset (Fin 24) => s.erase (Fin.last 23)) h
      simp only [erase_insert (last_notMem_map_book _)] at h1
      exact map_injective _ h1
    · intro b hb
      rw [mem_filter] at hb
      have h1 : insert (Fin.last 23) ((univ.filter fun i : Fin 23 =>
          Fin.castSucc i ∈ b).map Fin.castSuccEmb) = b := by
        rw [map_filter_castSucc_book, insert_erase hb.2.2]
      refine ⟨univ.filter fun i : Fin 23 => Fin.castSucc i ∈ b, ?_, h1⟩
      rw [mem_filter, mem_weight_seven_book, h1]
      refine ⟨hb.1, fun i hi => mem_filter.2 ⟨mem_univ i, hb.2.1 ?_⟩⟩
      exact (castSucc_mem_map_book T i).2 hi
  have h8 : ∀ T : Finset (Fin 23), T.card = 4 →
      ((weightSupportsBook golay23Book 8).filter fun b => T ⊆ b).card =
        (B.filter fun b => T.map Fin.castSuccEmb ⊆ b ∧ Fin.last 23 ∉ b).card := by
    intro T _
    refine card_bij (fun b _ => b.map Fin.castSuccEmb) ?_ ?_ ?_
    · intro b hb
      rw [mem_filter] at hb ⊢
      exact ⟨(mem_weight_eight_book b).1 hb.1, map_subset_map.2 hb.2, last_notMem_map_book _⟩
    · intro b _ b' _ h
      exact map_injective _ h
    · intro b hb
      rw [mem_filter] at hb
      have h1 : (univ.filter fun i : Fin 23 => Fin.castSucc i ∈ b).map Fin.castSuccEmb = b := by
        rw [map_filter_castSucc_book, erase_eq_of_notMem hb.2.2]
      refine ⟨univ.filter fun i : Fin 23 => Fin.castSucc i ∈ b, ?_, h1⟩
      rw [mem_filter, mem_weight_eight_book, h1]
      refine ⟨hb.1, fun i hi => mem_filter.2 ⟨mem_univ i, hb.2.1 ?_⟩⟩
      exact (castSucc_mem_map_book T i).2 hi
  have hone : ∀ T : Finset (Fin 23), T.card = 4 →
      (B.filter fun b => T.map Fin.castSuccEmb ⊆ b ∧ Fin.last 23 ∈ b).card = 1 := by
    intro T hT
    refine Eq.trans ?_ (hS.count (insert (Fin.last 23) (T.map Fin.castSuccEmb))
      (by rw [card_insert_of_notMem (last_notMem_map_book T), card_map, hT]))
    congr 1
    ext b
    simp only [mem_filter, insert_subset_iff]
    tauto
  have hfour : ∀ T : Finset (Fin 23), T.card = 4 →
      (B.filter fun b => T.map Fin.castSuccEmb ⊆ b ∧ Fin.last 23 ∉ b).card = 4 := by
    intro T hT
    have h0 : (B.filter fun b => T.map Fin.castSuccEmb ⊆ b).card * Nat.choose (8 - 4) (5 - 4) =
        1 * Nat.choose (24 - 4) (5 - 4) :=
      (asm_lambda_s_book hS (s := 4) (by norm_num)).1 (T.map Fin.castSuccEmb)
        (by rw [card_map, hT])
    rw [show Nat.choose (8 - 4) (5 - 4) = 4 by decide +kernel,
      show Nat.choose (24 - 4) (5 - 4) = 20 by decide +kernel] at h0
    have h1 : (B.filter fun b => T.map Fin.castSuccEmb ⊆ b).card = 5 := by omega
    rw [← card_filter_add_card_filter_not (s := B.filter fun b => T.map Fin.castSuccEmb ⊆ b)
      (fun b => Fin.last 23 ∈ b), filter_filter, filter_filter, hone T hT] at h1
    omega
  have hd7 : IsSteinerBook (Fin 23) 4 7 23 (weightSupportsBook golay23Book 7) :=
    ⟨Fintype.card_fin 23, by norm_num, by norm_num, le_rfl, card_block_weightSupportsBook,
      fun T hT => (h7 T hT).trans (hone T hT)⟩
  have hd8 : IsDesignBook (Fin 23) 4 23 8 4 (weightSupportsBook golay23Book 8) :=
    ⟨Fintype.card_fin 23, by norm_num, by norm_num, by norm_num, card_block_weightSupportsBook,
      fun T hT => (h8 T hT).trans (hfour T hT)⟩
  have hc7 := card_blocks_book hd7
  have hc8 := card_blocks_book hd8
  rw [show Nat.choose 7 4 = 35 by decide +kernel,
    show Nat.choose 23 4 = 8855 by decide +kernel] at hc7
  rw [show Nat.choose 8 4 = 70 by decide +kernel,
    show Nat.choose 23 4 = 8855 by decide +kernel] at hc8
  exact ⟨⟨hd7, by omega⟩, hd8, by omega⟩

theorem zmod_three_add_or_sub_book :
    ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a + b = 0 ∨ a + -b = 0 := by
  decide

/-- Two words of weight 6 of `G_12` whose supports share 5 points are equal up to the sign. -/
theorem hexads_eq_or_neg_book {c c' : Fin 12 → ZMod 3} (hc : c ∈ golay12Book)
    (hc' : c' ∈ golay12Book) (hw : hammingNorm c = 6) (hw' : hammingNorm c' = 6)
    (h5 : 5 ≤ (suppBook c ∩ suppBook c').card) : c' = -c ∨ c' = c := by
  set I := suppBook c ∩ suppBook c' with hI
  have hs : suppBook (-c') = suppBook c' := by
    ext i
    simp [mem_suppBook]
  have hw2 : hammingNorm (-c') = 6 := by rw [← card_suppBook, hs, card_suppBook, hw']
  have hsplit : I.card ≤ (I.filter fun i => c i + c' i = 0).card +
      (I.filter fun i => c i + -c' i = 0).card := by
    rw [← card_union_add_card_inter]
    refine le_trans (card_le_card fun i hi => ?_) (Nat.le_add_right _ _)
    have hi' := hi
    rw [hI, mem_inter, mem_suppBook, mem_suppBook] at hi'
    rw [mem_union, mem_filter, mem_filter]
    exact (zmod_three_add_or_sub_book _ _ hi'.1 hi'.2).imp (fun h => ⟨hi, h⟩) fun h => ⟨hi, h⟩
  rcases le_or_gt 3 (I.filter fun i => c i + c' i = 0).card with h3 | h3
  · left
    have h := card_supp_add_book c c' (I.filter fun i => c i + c' i = 0) (filter_subset _ _)
      fun i hi => (mem_filter.1 hi).2
    rw [← hI] at h
    by_contra hne
    have := six_le_golay12_book (golay12Book.add_mem hc hc')
      fun h0 => hne (eq_neg_of_add_eq_zero_right h0)
    omega
  · right
    have h := card_supp_add_book c (-c') (I.filter fun i => c i + -c' i = 0)
      (by rw [hs]; exact filter_subset _ _) fun i hi => (mem_filter.1 hi).2
    rw [hs, ← hI] at h
    by_contra hne
    have := six_le_golay12_book (golay12Book.add_mem hc (golay12Book.neg_mem hc'))
      fun h0 => hne (by simpa using (eq_neg_of_add_eq_zero_right h0))
    omega

/-- The code `G_12` has 264 words of weight 6. -/
theorem card_golay12_six_book :
    #((codeWordsBook golay12Book).filter fun c => hammingNorm c = 6) = 264 :=
  golay12_counts_book.1

/-- **The Steiner system `S(5, 6, 12)`.** The supports of the words of weight 6 of the ternary
code `G_12` form a Steiner system `S(5, 6, 12)` with 132 blocks. -/
@[book "prop:asm-s5612"]
theorem asm_s5612_book :
    IsSteinerBook (Fin 12) 5 6 12 (weightSupportsBook golay12Book 6) ∧
      (weightSupportsBook golay12Book 6).card = 132 := by
  have h264 : 264 ≤ 2 * (weightSupportsBook golay12Book 6).card := by
    rw [weightSupportsBook_eq_image, ← card_golay12_six_book]
    refine card_le_mul_card_image _ 2 fun b hb => ?_
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hb
    rw [mem_filter, mem_codeWordsBook] at hc
    refine (card_le_card (t := {-c, c}) fun c' hc' => ?_).trans card_le_two
    rw [mem_filter, mem_filter, mem_codeWordsBook] at hc'
    rw [mem_insert, mem_singleton]
    exact hexads_eq_or_neg_book hc.1 hc'.1.1 hc.2 hc'.1.2
      (by rw [hc'.2, inter_self, card_suppBook, hc.2]; norm_num)
  have h : IsSteinerBook (Fin 12) 5 6 12 (weightSupportsBook golay12Book 6) := by
    refine isSteinerBook_of_card (Fintype.card_fin 12) (by norm_num) (by norm_num)
      card_block_weightSupportsBook ?_ ?_
    · intro b hb b' hb' h5
      obtain ⟨c, hc, hw, rfl⟩ := mem_weightSupportsBook.1 hb
      obtain ⟨c', hc', hw', rfl⟩ := mem_weightSupportsBook.1 hb'
      rcases hexads_eq_or_neg_book hc hc' hw hw' h5 with rfl | rfl
      · ext i
        simp [mem_suppBook]
      · rfl
    · rw [show Nat.choose 12 5 = 792 by decide +kernel, show Nat.choose 6 5 = 6 by decide +kernel]
      omega
  have h1 := card_blocks_book h
  rw [show Nat.choose 12 5 = 792 by decide +kernel,
    show Nat.choose 6 5 = 6 by decide +kernel] at h1
  exact ⟨h, by omega⟩

end GolayDesigns

end Math3.D5
