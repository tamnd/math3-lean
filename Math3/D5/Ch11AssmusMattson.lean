/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Enumerative.DoubleCounting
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

The designs are sets of blocks given as a `Finset (Finset α)` over a finite type `α` of points.
Mathlib has `IncidenceSystem` (in `Mathlib.Combinatorics.Design.Defs`), which takes sets of
points and has no notion of a `t`-design, and `Configuration.ProjectivePlane`, which is only for
planes. So we do not use them here: with finite sets of blocks the test for a design can run by
`decide`.

Not stated here: the number of blocks that contain some given points and avoid others, Fisher's
inequality, the theorem of Assmus and Mattson and the algorithm for its largest `t`, the designs
from codes over larger fields, the Steiner systems `S(5, 8, 24)`, `S(4, 7, 23)` and
`S(5, 6, 12)` from the Golay codes, the dodecads, the uniqueness of the Witt designs, and the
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

end Math3.D5
