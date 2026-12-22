/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.List.MinMax
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Math3.D5.Ch01Codes

/-!
# D5 Chapter 2: linear codes

This module states and proves results of Chapter 2 of the volume D5.

* Linear codes as subspaces of `F^n`; the minimum distance of a linear code is its least
  nonzero weight.
* Generator matrices, information sets, equivalent codes, the automorphism group and the search
  for automorphisms by the rows of a generator matrix.
* Parity check matrices: the check matrix `[-Aᵀ | I]` of the systematic generator `[I | A]`,
  the existence of a check matrix, and the minimum distance read from dependent columns.
* The dual code, its dimension, the exchange of generator and check matrices, the double dual,
  self-orthogonal and self-dual codes, and the weights of binary self-orthogonal codes.
* Syndromes, coset leaders, syndrome decoding and the table of leaders.
* The count behind a random generator matrix: for `m ≠ 0`, each word is `m G` for the same
  number of matrices `G`.

Not stated here: the systematic form of a generator matrix after a permutation of the
positions and the elimination that finds it, the number of linear codes of given length and
dimension and the chance that a random code contains a given word, information set decoding and
its expected work, and the hardness of decoding general linear codes.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D5

open Finset Matrix Module

variable {F : Type*} [Field F]

section Basic

variable {n : ℕ}

/-- **Linear code.** A linear code of length `n` over `F_q` is a subspace `C` of `F_q^n`. If `C`
has dimension `k`, we call it an `[n, k]_q` code. If `C ≠ {0}` has the minimum distance `d`, it
is an `[n, k, d]_q` code. For `q = 2` we omit the index and write `[n, k]` and `[n, k, d]`.

In Lean: `F` may be any field. The dimension is `Module.finrank`; the notation `[n, k, d]_q` is
not defined. -/
@[book "def:lcod-linear-code"]
abbrev LinearCodeBook (F : Type*) [Field F] (n : ℕ) : Type _ :=
  Submodule F (Fin n → F)

/-- The codewords of a linear code over a finite field, as a `Finset`. -/
noncomputable def codeWordsBook [Fintype F] (C : Submodule F (Fin n → F)) :
    Finset (Fin n → F) := by
  classical exact univ.filter (· ∈ C)

theorem mem_codeWordsBook [Fintype F] {C : Submodule F (Fin n → F)} {x : Fin n → F} :
    x ∈ codeWordsBook C ↔ x ∈ C := by
  classical
  simp [codeWordsBook]

theorem hammingDist_eq_hammingNorm_sub_book [DecidableEq F] (x y : Fin n → F) :
    hammingDist x y = hammingNorm (x - y) := by
  unfold hammingDist hammingNorm
  congr 1
  exact filter_congr fun i _ => by rw [Pi.sub_apply, sub_ne_zero]

/-- **Minimum distance and minimum weight.** Let `C ≠ {0}` be a linear code. Then
`d(C) = min {wt(c) : c ∈ C, c ≠ 0}`.

In Lean: the hypothesis `C ≠ {0}` is not needed, since both sides are `0` for `C = {0}` by the
convention of `minDistBook`. -/
@[book "thm:lcod-min-weight"]
theorem lcod_min_weight_book [Fintype F] [DecidableEq F] (C : Submodule F (Fin n → F)) :
    minDistBook (codeWordsBook C) = sInf {w | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w} := by
  unfold minDistBook
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, mem_codeWordsBook]
  constructor
  · rintro ⟨c, hc, c', hc', hne, rfl⟩
    exact ⟨c - c', C.sub_mem hc hc', sub_ne_zero.2 hne,
      (hammingDist_eq_hammingNorm_sub_book c c').symm⟩
  · rintro ⟨c, hc, hne, rfl⟩
    exact ⟨c, hc, 0, C.zero_mem, hne, hammingDist_zero_right c⟩

end Basic

section Matrices

variable {ι : Type*}

/-- **Automorphism group.** The automorphism group of a code `C` over `F_2` of length `n` is
the group `Aut(C)` of the permutations of the `n` positions that map `C` onto itself.

In Lean: `F` may be any field and the positions any finite type. The permutation `π` sends the
word `c` to `c ∘ π`, whose entry at `i` is `c_{π(i)}`, as in the definition of equivalent codes.
-/
@[book "def:lcod-automorphism"]
def AutBook (C : Submodule F (ι → F)) : Subgroup (Equiv.Perm ι) where
  carrier := {π | (fun c : ι → F => c ∘ π) '' C = C}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Equiv.Perm.coe_one, Function.comp_id, Set.image_id']
  mul_mem' := by
    intro π σ hπ hσ
    simp only [Set.mem_ofPred_eq] at hπ hσ ⊢
    rw [Equiv.Perm.coe_mul]
    have : (fun c : ι → F => c ∘ (⇑π ∘ ⇑σ)) = (fun c => c ∘ ⇑σ) ∘ (fun c => c ∘ ⇑π) := rfl
    rw [this, Set.image_comp, hπ, hσ]
  inv_mem' := by
    intro π hπ
    simp only [Set.mem_ofPred_eq] at hπ ⊢
    conv_lhs => rw [← hπ]
    rw [← Set.image_comp]
    have : ((fun c : ι → F => c ∘ ⇑π⁻¹) ∘ fun c => c ∘ ⇑π) = id := by
      funext c i
      simp
    rw [this, Set.image_id]

theorem mem_AutBook {C : Submodule F (ι → F)} {π : Equiv.Perm ι} :
    π ∈ AutBook C ↔ (fun c : ι → F => c ∘ π) '' C = C :=
  Iff.rfl

variable [Fintype ι]

/-- **Generator matrix.** A generator matrix of an `[n, k]_q` code `C` with `k ≥ 1` is a
`k × n` matrix `G` over `F_q` whose rows form a basis of `C`.

In Lean: the positions are a finite type `ι`, and `k ≥ 1` is not required. -/
@[book "def:lcod-generator"]
def IsGeneratorBook {k : ℕ} (G : Matrix (Fin k) ι F) (C : Submodule F (ι → F)) : Prop :=
  LinearIndependent F G.row ∧ Submodule.span F (Set.range G.row) = C

/-- **Information set.** Let `C` be an `[n, k]_q` code with the generator matrix `G`. A set `I`
of `k` positions is an information set of `C` when `G_I` is invertible.

In Lean: the `k` positions are listed by an embedding `I : Fin k ↪ ι`, and `G_I` is the
`k × k` submatrix of `G` on these columns, in this order. -/
@[book "def:lcod-information-set"]
def IsInfoSetBook {k : ℕ} (G : Matrix (Fin k) ι F) (I : Fin k ↪ ι) : Prop :=
  IsUnit (G.submatrix id I)

/-- **Equivalent codes.** Two linear codes `C` and `C'` of length `n` over `F_q` are equivalent
codes when `C'` is the set of the words `(a_1 c_{π(1)}, …, a_n c_{π(n)})` with `c ∈ C`. Here
`π` is one fixed permutation of `{1, …, n}`, and `a_1, …, a_n ∈ F_q` are fixed and nonzero. -/
@[book "def:lcod-equivalent"]
def AreEquivalentBook {n : ℕ} (C C' : Submodule F (Fin n → F)) : Prop :=
  ∃ (π : Equiv.Perm (Fin n)) (a : Fin n → F), (∀ i, a i ≠ 0) ∧
    (C' : Set (Fin n → F)) = (fun (c : Fin n → F) i => a i * c (π i)) '' C

/-- **Automorphisms by search.** Input: a generator matrix `G` and a parity check matrix `H` of
a binary code of length `n`.

1. for each permutation `π` of the `n` positions
2. | for each row `g` of `G`, let `g'` be `g` with its entries moved by `π`
3. | if `H g'ᵀ = 0` for all rows, output `π`

In Lean: the output is the `Finset` of the permutations found. The row `g` is moved to `g ∘ π`,
as in `AutBook`, and the field may be any field with decidable equality. -/
@[book "alg:lcod-automorphisms"]
def autListBook [DecidableEq ι] [DecidableEq F] {k m : ℕ} (G : Matrix (Fin k) ι F)
    (H : Matrix (Fin m) ι F) :
    Finset (Equiv.Perm ι) :=
  univ.filter fun π => ∀ i, H *ᵥ (G i ∘ π) = 0

/-- The search finds exactly the automorphism group, when `G` generates `C` and `C` is the
kernel of `H`. -/
theorem autListBook_spec [DecidableEq ι] [DecidableEq F] {k m : ℕ} (G : Matrix (Fin k) ι F)
    (H : Matrix (Fin m) ι F) (C : Submodule F (ι → F)) (hG : IsGeneratorBook G C)
    (hH : ∀ x, x ∈ C ↔ H *ᵥ x = 0) (π : Equiv.Perm ι) :
    π ∈ autListBook G H ↔ π ∈ AutBook C := by
  simp only [autListBook, mem_filter, mem_univ, true_and, mem_AutBook]
  let e : (ι → F) ≃ₗ[F] (ι → F) := LinearEquiv.funCongrLeft F F π
  have he : ∀ c, e c = c ∘ π := fun c => rfl
  constructor
  · intro h
    have hle : C.map (e : (ι → F) →ₗ[F] (ι → F)) ≤ C := by
      rw [← hG.2, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, hG.2, hH]
      exact h i
    have heq := Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq e C)
    have hs := congrArg (fun S : Submodule F (ι → F) => (S : Set (ι → F))) heq
    simp only [Submodule.map_coe] at hs
    have hfe : (fun c : ι → F => c ∘ π) = ⇑(e : (ι → F) →ₗ[F] (ι → F)) :=
      funext fun c => rfl
    rw [hfe]
    exact hs
  · intro h i
    have hi : G i ∈ C := by
      rw [← hG.2]
      exact Submodule.subset_span ⟨i, rfl⟩
    have : G i ∘ π ∈ (fun c : ι → F => c ∘ π) '' C := ⟨G i, hi, rfl⟩
    rw [h] at this
    exact (hH _).1 this

/-- **Parity check matrix.** A parity check matrix of an `[n, k]_q` code `C` with `k < n` is an
`(n - k) × n` matrix `H` over `F_q` of rank `n - k` with `C = {x ∈ F_q^n : H xᵀ = 0}`.

In Lean: `H` has `m` rows with `m + k = n`, where `k` is the dimension of `C`; the condition
`k < n` is not required. The positions are a finite type `ι`. -/
@[book "def:lcod-parity-check"]
def IsCheckBook {m : ℕ} (C : Submodule F (ι → F)) (H : Matrix (Fin m) ι F) : Prop :=
  m + finrank F C = Fintype.card ι ∧ H.rank = m ∧ ∀ x, x ∈ C ↔ H *ᵥ x = 0

/-- **Dual code.** The dual code of a linear code `C ⊆ F_q^n` is the set `C^⊥` of all
`x ∈ F_q^n` with `x · c = 0` for every `c ∈ C`. -/
@[book "def:lcod-dual"]
def dualBook (C : Submodule F (ι → F)) : Submodule F (ι → F) where
  carrier := {x | ∀ c ∈ C, x ⬝ᵥ c = 0}
  add_mem' := by
    intro x y hx hy c hc
    rw [add_dotProduct, hx c hc, hy c hc, add_zero]
  zero_mem' := by
    intro c _
    exact zero_dotProduct c
  smul_mem' := by
    intro a x hx c hc
    rw [smul_dotProduct, hx c hc, smul_zero]

theorem mem_dualBook {C : Submodule F (ι → F)} {x : ι → F} :
    x ∈ dualBook C ↔ ∀ c ∈ C, x ⬝ᵥ c = 0 :=
  Iff.rfl

/-- The dot product as a bilinear form. -/
abbrev dotBilinBook : LinearMap.BilinForm F (ι → F) :=
  dotProductBilin F F

theorem dualBook_eq_orthogonal (C : Submodule F (ι → F)) :
    dualBook C = (dotBilinBook : LinearMap.BilinForm F (ι → F)).orthogonal C := by
  ext x
  change (∀ c ∈ C, x ⬝ᵥ c = 0) ↔ ∀ c ∈ C, c ⬝ᵥ x = 0
  simp only [dotProduct_comm x]

theorem dotBilinBook_nondegenerate :
    (dotBilinBook : LinearMap.BilinForm F (ι → F)).Nondegenerate := by
  classical
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · funext i
    have := hx (Pi.single i 1)
    change x ⬝ᵥ Pi.single i 1 = 0 at this
    simpa [dotProduct_single] using this
  · funext i
    have := hy (Pi.single i 1)
    change Pi.single i 1 ⬝ᵥ y = 0 at this
    simpa [single_dotProduct] using this

theorem dotBilinBook_isRefl : (dotBilinBook : LinearMap.BilinForm F (ι → F)).IsRefl := by
  intro x y h
  change y ⬝ᵥ x = 0
  rw [dotProduct_comm]
  exact h

theorem finrank_add_finrank_dualBook (C : Submodule F (ι → F)) :
    finrank F C + finrank F (dualBook C) = Fintype.card ι := by
  have h := LinearMap.BilinForm.finrank_orthogonal dotBilinBook_nondegenerate C
  have hle := Submodule.finrank_le C
  rw [dualBook_eq_orthogonal, h]
  rw [Module.finrank_fintype_fun_eq_card] at hle ⊢
  omega

theorem isCheckBook_dual_of_isGeneratorBook {k : ℕ} {G : Matrix (Fin k) ι F}
    {C : Submodule F (ι → F)} (hG : IsGeneratorBook G C) : IsCheckBook (dualBook C) G := by
  have hk : finrank F C = k := by
    rw [← hG.2, finrank_span_eq_card hG.1, Fintype.card_fin]
  refine ⟨?_, ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have := finrank_add_finrank_dualBook C
    omega
  · rw [rank_eq_finrank_span_row, hG.2, hk]
  · funext i
    rw [mulVec, Pi.zero_apply, dotProduct_comm]
    apply hx
    rw [← hG.2]
    exact Submodule.subset_span ⟨i, rfl⟩
  · intro c hc
    rw [← hG.2] at hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨i, rfl⟩ := hc
      rw [dotProduct_comm]
      exact congrFun hx i
    | zero => exact dotProduct_zero x
    | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
    | smul a c _ hc => rw [dotProduct_smul, hc, smul_zero]

theorem isGeneratorBook_dual_of_isCheckBook {m : ℕ} {H : Matrix (Fin m) ι F}
    {C : Submodule F (ι → F)} (hH : IsCheckBook C H) : IsGeneratorBook H (dualBook C) := by
  have hr : finrank F (Submodule.span F (Set.range H.row)) = m := by
    rw [← rank_eq_finrank_span_row, hH.2.1]
  have hli : LinearIndependent F H.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    exact hr.symm
  refine ⟨hli, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩ c hc
    exact congrFun ((hH.2.2 c).1 hc) i
  · have := finrank_add_finrank_dualBook C
    have := hH.1
    omega

/-- **Dimension of the dual code.** Let `C` be an `[n, k]_q` code. Then `dim C^⊥ = n - k`. For
`1 ≤ k < n`, a generator matrix of `C` is a parity check matrix of `C^⊥`, and a parity check
matrix of `C` is a generator matrix of `C^⊥`.

In Lean: the condition `1 ≤ k < n` is not needed. -/
@[book "thm:lcod-dual-dimension"]
theorem lcod_dual_dimension_book (C : Submodule F (ι → F)) :
    finrank F (dualBook C) = Fintype.card ι - finrank F C ∧
      (∀ {k : ℕ} (G : Matrix (Fin k) ι F), IsGeneratorBook G C → IsCheckBook (dualBook C) G) ∧
      (∀ {m : ℕ} (H : Matrix (Fin m) ι F), IsCheckBook C H →
        IsGeneratorBook H (dualBook C)) := by
  refine ⟨?_, fun G hG => isCheckBook_dual_of_isGeneratorBook hG,
    fun H hH => isGeneratorBook_dual_of_isCheckBook hH⟩
  have := finrank_add_finrank_dualBook C
  omega

/-- **The dual of the dual.** Let `C` be a linear code. Then `(C^⊥)^⊥ = C`. -/
@[book "prop:lcod-double-dual"]
theorem lcod_double_dual_book (C : Submodule F (ι → F)) : dualBook (dualBook C) = C := by
  rw [dualBook_eq_orthogonal, dualBook_eq_orthogonal]
  exact LinearMap.BilinForm.orthogonal_orthogonal dotBilinBook_nondegenerate
    dotBilinBook_isRefl C

/-- **Check matrix from the systematic form.** Let `C` be an `[n, k]_q` code with
`1 ≤ k < n` and the generator matrix `G = [I_k | A]`. Then `H = [-Aᵀ | I_{n-k}]` is a parity
check matrix of `C`. Every `[n, k]_q` code with `k < n` has a parity check matrix.

In Lean: in the first part the positions are `Fin k ⊕ Fin r` with `r = n - k`, the first `k`
and the last `n - k` positions. The conditions `1 ≤ k < n` are not needed; for `k = n` the check
matrix of the second part has no rows. -/
@[book "prop:lcod-parity-from-generator"]
theorem lcod_parity_from_generator_book :
    (∀ {k r : ℕ} (A : Matrix (Fin k) (Fin r) F) (C : Submodule F (Fin k ⊕ Fin r → F)),
      IsGeneratorBook (fromCols 1 A) C → IsCheckBook C (fromCols (-Aᵀ) 1)) ∧
    ∀ C : Submodule F (ι → F), ∃ m, ∃ H : Matrix (Fin m) ι F, IsCheckBook C H := by
  refine ⟨fun {k r} A C hG => ?_, fun C => ?_⟩
  · set H : Matrix (Fin r) (Fin k ⊕ Fin r) F := fromCols (-Aᵀ) 1
    have hD := isCheckBook_dual_of_isGeneratorBook hG
    have hli : LinearIndependent F H.row := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have := congrFun hg (Sum.inr j)
      simpa [H, Finset.sum_apply, Matrix.one_apply] using this
    have hle : Submodule.span F (Set.range H.row) ≤ dualBook C := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, hD.2.2]
      funext i
      simp [H, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    have hgen : IsGeneratorBook H (dualBook C) := by
      refine ⟨hli, Submodule.eq_of_le_of_finrank_eq hle ?_⟩
      rw [finrank_span_eq_card hli, Fintype.card_fin]
      have h1 := finrank_add_finrank_dualBook C
      have h2 := hD.1
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1 h2
      omega
    have := isCheckBook_dual_of_isGeneratorBook hgen
    rwa [lcod_double_dual_book] at this
  · let b := Module.finBasis F (dualBook C)
    let H : Matrix (Fin (finrank F (dualBook C))) ι F := Matrix.of fun i => (b i : ι → F)
    have hrow : H.row = (dualBook C).subtype ∘ b := rfl
    have hgen : IsGeneratorBook H (dualBook C) := by
      refine ⟨?_, ?_⟩
      · rw [hrow]
        exact b.linearIndependent.map' _ (Submodule.ker_subtype _)
      · rw [hrow, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
    refine ⟨_, H, ?_⟩
    have := isCheckBook_dual_of_isGeneratorBook hgen
    rwa [lcod_double_dual_book] at this

/-- **Self-orthogonal and self-dual codes.** A linear code `C` is a self-orthogonal code when
`C ⊆ C^⊥`, that is, when `c · c' = 0` for all `c, c' ∈ C`. -/
@[book "def:lcod-self-dual"]
def IsSelfOrthogonalBook (C : Submodule F (ι → F)) : Prop :=
  C ≤ dualBook C

/-- **Self-orthogonal and self-dual codes.** A linear code `C` is a self-dual code when
`C = C^⊥`. -/
@[book "def:lcod-self-dual"]
def IsSelfDualBook (C : Submodule F (ι → F)) : Prop :=
  C = dualBook C

theorem zmod_two_cases_book (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem natCast_hammingNorm_zmod_two_book (x : ι → ZMod 2) :
    (hammingNorm x : ZMod 2) = x ⬝ᵥ x := by
  unfold hammingNorm
  rw [natCast_card_filter, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rcases zmod_two_cases_book (x i) with h | h <;> simp [h]

theorem natCast_card_overlap_zmod_two_book (x y : ι → ZMod 2) :
    (#(univ.filter fun i => x i ≠ 0 ∧ y i ≠ 0) : ZMod 2) = x ⬝ᵥ y := by
  rw [natCast_card_filter, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rcases zmod_two_cases_book (x i) with h | h <;>
    rcases zmod_two_cases_book (y i) with h' | h' <;> simp [h, h']

theorem hammingNorm_add_zmod_two_book (x y : ι → ZMod 2) :
    hammingNorm (x + y) + 2 * #(univ.filter fun i => x i ≠ 0 ∧ y i ≠ 0) =
      hammingNorm x + hammingNorm y := by
  unfold hammingNorm
  simp only [card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply]
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod_two_cases_book (x i) with h | h <;>
    rcases zmod_two_cases_book (y i) with h' | h' <;> simp [h, h', h11]

/-- **Weights of binary self-orthogonal codes.** Let `C` be a binary self-orthogonal code.

1. Every codeword has even weight.
2. If `C` has a generator matrix whose rows all have weights divisible by 4, then every codeword
   has weight divisible by 4. -/
@[book "prop:lcod-even-weights"]
theorem lcod_even_weights_book (C : Submodule (ZMod 2) (ι → ZMod 2))
    (hC : IsSelfOrthogonalBook C) :
    (∀ c ∈ C, 2 ∣ hammingNorm c) ∧
      ∀ {k : ℕ} (G : Matrix (Fin k) ι (ZMod 2)), IsGeneratorBook G C →
        (∀ i, 4 ∣ hammingNorm (G i)) → ∀ c ∈ C, 4 ∣ hammingNorm c := by
  refine ⟨fun c hc => ?_, fun {k} G hG h4 c hc => ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff, natCast_hammingNorm_zmod_two_book]
    exact hC hc c hc
  · rw [← hG.2] at hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨i, rfl⟩ := hc
      exact h4 i
    | zero => simp
    | add a b ha hb iha ihb =>
      rw [hG.2] at ha hb
      have h1 := hammingNorm_add_zmod_two_book a b
      have h2 : 2 ∣ #(univ.filter fun i => a i ≠ 0 ∧ b i ≠ 0) := by
        rw [← ZMod.natCast_eq_zero_iff, natCast_card_overlap_zmod_two_book]
        exact hC ha b hb
      omega
    | smul a c _ hc =>
      rcases zmod_two_cases_book a with rfl | rfl
      · simp
      · simpa using hc

/-- **Syndrome.** Let `H` be a parity check matrix of an `[n, k]_q` code `C`. The syndrome of a
word `y ∈ F_q^n` is the column `s(y) = H yᵀ` in `F_q^{n-k}`.

In Lean: `H` may be any matrix with `n` columns. -/
@[book "def:lcod-syndrome"]
def syndromeBook {m : ℕ} (H : Matrix (Fin m) ι F) (y : ι → F) : Fin m → F :=
  H *ᵥ y

/-- **Coset leader.** A coset leader of a coset of `C` is a word of least weight in the coset.
When a coset has several words of least weight, we choose one of them and keep the choice fixed.
The leader of `C` itself is `0`.

In Lean: the predicate that `e` has least weight in its coset `e + C`. The fixed choice of one
leader for each coset is a function, as in `lcod_syndrome_decoding_book`. -/
@[book "def:lcod-coset-leader"]
def IsCosetLeaderBook [DecidableEq F] (C : Submodule F (ι → F)) (e : ι → F) : Prop :=
  ∀ c ∈ C, hammingNorm e ≤ hammingNorm (e + c)

/-- **Table of leaders.** Input: a parity check matrix `H` of an `[n, k]_q` code. Output: a
leader `e(s)` for each syndrome `s`.

1. mark all `q^{n-k}` syndromes as empty
2. for `w = 0, 1, 2, …` until no syndrome is empty
3. | for each word `e` of weight `w`
4. | | compute `s = H eᵀ`
5. | | if `s` is empty, set `e(s) ← e` and mark `s` as filled
6. return the table

In Lean: the words of `F_q^n` are given as a list, and the table is the function that sends `s`
to a word of least weight with syndrome `s` in this list (`List.argmin`), or `none` when there is
no such word. -/
@[book "alg:lcod-syndrome-table"]
def leaderTableBook [DecidableEq F] {m : ℕ} (H : Matrix (Fin m) ι F) (words : List (ι → F))
    (s : Fin m → F) : Option (ι → F) :=
  (words.filter fun e => H *ᵥ e = s).argmin hammingNorm

/-- When the list holds every word, the table has an entry `e` for each syndrome `H yᵀ`; it has
this syndrome and the least weight among such words, and it is a coset leader of the kernel of
`H`. -/
theorem leaderTableBook_spec [DecidableEq F] {m : ℕ} (H : Matrix (Fin m) ι F)
    (words : List (ι → F)) (hw : ∀ x, x ∈ words) (y : ι → F) :
    ∃ e, leaderTableBook H words (H *ᵥ y) = some e ∧ H *ᵥ e = H *ᵥ y ∧
      (∀ x, H *ᵥ x = H *ᵥ y → hammingNorm e ≤ hammingNorm x) ∧
      ∀ C : Submodule F (ι → F), (∀ x, x ∈ C ↔ H *ᵥ x = 0) → IsCosetLeaderBook C e := by
  have hy : y ∈ words.filter fun e => H *ᵥ e = H *ᵥ y := by simp [hw y]
  obtain ⟨e, he⟩ : ∃ e, leaderTableBook H words (H *ᵥ y) = some e := by
    rw [← Option.ne_none_iff_exists']
    rw [leaderTableBook, Ne, List.argmin_eq_none]
    exact List.ne_nil_of_mem hy
  have hmem := List.argmin_mem he
  simp only [List.mem_filter, decide_eq_true_eq] at hmem
  have hmin : ∀ x, H *ᵥ x = H *ᵥ y → hammingNorm e ≤ hammingNorm x := by
    intro x hx
    exact List.le_of_mem_argmin (by simp [hw x, hx]) he
  refine ⟨e, he, hmem.2, hmin, fun C hC c hc => hmin _ ?_⟩
  rw [mulVec_add, (hC c).1 hc, add_zero, hmem.2]

end Matrices

section Decoding

variable {n : ℕ}

/-- **Minimum distance and dependent columns.** Let `C ≠ {0}` be a linear code with the parity
check matrix `H`. The minimum distance of `C` is the least number `d` such that some `d`
columns of `H` are linearly dependent.

In Lean: of the parity check matrix only `C = {x : H xᵀ = 0}` is used. The columns on a set `S`
of positions are linearly dependent when they are as a family indexed by `S`. -/
@[book "thm:lcod-columns"]
theorem lcod_columns_book [Fintype F] [DecidableEq F] {m : ℕ} (C : Submodule F (Fin n → F))
    (hC : C ≠ ⊥) (H : Matrix (Fin m) (Fin n) F) (hH : ∀ x, x ∈ C ↔ H *ᵥ x = 0) :
    minDistBook (codeWordsBook C) =
      sInf {d | ∃ S : Finset (Fin n), #S = d ∧ ¬ LinearIndepOn F H.col (S : Set (Fin n))} := by
  rw [lcod_min_weight_book]
  set W := {w | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w}
  set D := {d | ∃ S : Finset (Fin n), #S = d ∧ ¬ LinearIndepOn F H.col (S : Set (Fin n))}
  have hcol : ∀ (g : Fin n → F) (S : Finset (Fin n)) (i : Fin m),
      (∑ j ∈ S, g j • H.col j) i = ∑ j ∈ S, H i j * g j := by
    intro g S i
    rw [Finset.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    simp [Matrix.col, mul_comm]
  have h1 : ∀ c ∈ C, c ≠ 0 → hammingNorm c ∈ D := by
    intro c hc hne
    refine ⟨univ.filter fun j => c j ≠ 0, rfl, fun hli => hne ?_⟩
    rw [linearIndepOn_finset_iff] at hli
    funext j
    by_contra hj
    refine hj (hli c ?_ j (by simpa using hj))
    funext i
    rw [hcol, Pi.zero_apply]
    have := congrFun ((hH c).1 hc) i
    rw [mulVec, dotProduct, Pi.zero_apply] at this
    exact (sum_filter_of_ne fun j _ h => right_ne_zero_of_mul h).trans this
  have h2 : ∀ d ∈ D, ∃ w ∈ W, w ≤ d := by
    rintro d ⟨S, rfl, hS⟩
    rw [linearIndepOn_finset_iff] at hS
    simp only [not_forall, exists_prop] at hS
    obtain ⟨g, hg, j, hj, hgj⟩ := hS
    set c : Fin n → F := fun j => if j ∈ S then g j else 0
    have hcC : c ∈ C := by
      rw [hH]
      funext i
      have := congrFun hg i
      rw [hcol, Pi.zero_apply] at this
      rw [mulVec, dotProduct, Pi.zero_apply, ← this]
      simp only [c, mul_ite, mul_zero]
      rw [sum_ite_mem, univ_inter]
    have hc0 : c ≠ 0 := fun h => hgj (by simpa [c, hj] using congrFun h j)
    refine ⟨hammingNorm c, ⟨c, hcC, hc0, rfl⟩, ?_⟩
    unfold hammingNorm
    refine card_le_card fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and, c] at hi
    by_contra hiS
    simp [hiS] at hi
  obtain ⟨c0, hc0, hne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hW : W.Nonempty := ⟨_, c0, hc0, hne0, rfl⟩
  have hD : D.Nonempty := ⟨_, h1 c0 hc0 hne0⟩
  apply le_antisymm
  · obtain ⟨w, hw, hwle⟩ := h2 _ (Nat.sInf_mem hD)
    exact (Nat.sInf_le hw).trans hwle
  · obtain ⟨c, hc, hne, hcw⟩ := Nat.sInf_mem hW
    rw [← hcw]
    exact Nat.sInf_le (h1 c hc hne)

/-- **Syndrome decoding.** Let `C` be an `[n, k]_q` code with `k < n`, and let `e(s)` be the
chosen leader of the coset with the syndrome `s`. The decoder maps `y` to
`D(y) = y - e(s(y))`.

1. For every `y ∈ F_q^n` the word `D(y)` is a codeword nearest to `y`.
2. If `c ∈ C` is sent and the error is `e`, then `D(c + e) = c` exactly when `e` is one of the
   chosen leaders.
3. If `C ≠ {0}` has the minimum distance `d` and `2t + 1 ≤ d`, then every word of weight at most
   `t` is the only leader of its coset. So `D` corrects `t` errors.

In Lean: `C` is the kernel of a matrix `H`, and the chosen leaders are a function `L` of the
syndrome with `H L(H yᵀ)ᵀ = H yᵀ` whose values are coset leaders. The chosen leaders are the
words `L(H yᵀ)`. -/
@[book "thm:lcod-syndrome-decoding"]
theorem lcod_syndrome_decoding_book [Fintype F] [DecidableEq F] {m : ℕ}
    (C : Submodule F (Fin n → F)) (H : Matrix (Fin m) (Fin n) F)
    (hH : ∀ x, x ∈ C ↔ H *ᵥ x = 0) (L : (Fin m → F) → Fin n → F)
    (hL : ∀ y, H *ᵥ L (H *ᵥ y) = H *ᵥ y ∧ IsCosetLeaderBook C (L (H *ᵥ y))) :
    (∀ y, IsNearestBook (codeWordsBook C) y (y - L (H *ᵥ y))) ∧
      (∀ c ∈ C, ∀ e, c + e - L (H *ᵥ (c + e)) = c ↔ ∃ y, L (H *ᵥ y) = e) ∧
      (∀ t, 2 * t + 1 ≤ minDistBook (codeWordsBook C) → ∀ e, hammingNorm e ≤ t →
        (∀ e', e' - e ∈ C → IsCosetLeaderBook C e' → e' = e) ∧
          ∀ c ∈ C, c + e - L (H *ᵥ (c + e)) = c) := by
  have hDC : ∀ y, y - L (H *ᵥ y) ∈ C := by
    intro y
    rw [hH, mulVec_sub, (hL y).1, sub_self]
  have part2 : ∀ c ∈ C, ∀ e, c + e - L (H *ᵥ (c + e)) = c ↔ ∃ y, L (H *ᵥ y) = e := by
    intro c hc e
    rw [mulVec_add, (hH c).1 hc, zero_add, add_sub_assoc, add_eq_left, sub_eq_zero]
    constructor
    · intro h
      exact ⟨e, h.symm⟩
    · rintro ⟨y, rfl⟩
      rw [(hL y).1]
  refine ⟨fun y => ⟨mem_codeWordsBook.2 (hDC y), fun c' hc' => ?_⟩, part2, ?_⟩
  · rw [mem_codeWordsBook] at hc'
    rw [hammingDist_eq_hammingNorm_sub_book, hammingDist_eq_hammingNorm_sub_book,
      sub_sub_cancel]
    have := (hL y).2 (y - L (H *ᵥ y) - c') (C.sub_mem (hDC y) hc')
    rwa [show L (H *ᵥ y) + (y - L (H *ᵥ y) - c') = y - c' by abel] at this
  · intro t ht e he
    have uniq : ∀ e', e' - e ∈ C → IsCosetLeaderBook C e' → e' = e := by
      intro e' hd hl
      have hw : hammingNorm e' ≤ hammingNorm e := by
        have := hl (e - e') (by rw [← neg_sub]; exact C.neg_mem hd)
        rwa [add_sub_cancel] at this
      by_contra hne
      have h1 := minDistBook_le (mem_codeWordsBook.2 hd) (mem_codeWordsBook.2 C.zero_mem)
        (sub_ne_zero.2 hne)
      rw [hammingDist_zero_right, ← hammingDist_eq_hammingNorm_sub_book] at h1
      have h2 := hammingDist_triangle e' 0 e
      rw [hammingDist_zero_right, hammingDist_zero_left] at h2
      omega
    refine ⟨uniq, fun c hc => (part2 c hc e).2 ⟨e, uniq _ ?_ (hL e).2⟩⟩
    rw [hH, mulVec_sub, (hL e).1, sub_self]

end Decoding

section Random

/-- **A random generator matrix.** Let `G` be a uniformly random `k × n` matrix over `F_q`, and
let `m ∈ F_q^k` be nonzero. Then `mG` is uniform on `F_q^n`: we have `P(mG = x) = q^{-n}` for
every `x ∈ F_q^n`.

In Lean: the statement is a count. For every `x`, exactly `q^{(k-1) n}` of the `q^{kn}` matrices
`G` have `mG = x`. -/
@[book "prop:lcod-random-generator"]
theorem lcod_random_generator_book [Fintype F] [DecidableEq F] {k n : ℕ} (m : Fin k → F)
    (hm : m ≠ 0) (x : Fin n → F) :
    #(univ.filter fun G : Matrix (Fin k) (Fin n) F => m ᵥ* G = x) =
      Fintype.card F ^ ((k - 1) * n) := by
  classical
  let f : Matrix (Fin k) (Fin n) F →ₗ[F] (Fin n → F) :=
    { toFun := fun G => m ᵥ* G
      map_add' := fun G G' => vecMul_add G G' m
      map_smul' := fun a G => vecMul_smul m a G }
  have hf : ∀ G, f G = m ᵥ* G := fun G => rfl
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hm
  rw [Pi.zero_apply] at hi
  have hsurj : Function.Surjective f := by
    intro z
    refine ⟨Matrix.of fun l j => if l = i then (m i)⁻¹ * z j else 0, ?_⟩
    funext j
    simp [hf, vecMul, dotProduct, hi]
  obtain ⟨G0, hG0⟩ := hsurj x
  have h1 : #(univ.filter fun G : Matrix (Fin k) (Fin n) F => m ᵥ* G = x) =
      Fintype.card (LinearMap.ker f) := by
    rw [Fintype.card_subtype]
    refine card_equiv (Equiv.subRight G0) fun G => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.subRight_apply, LinearMap.mem_ker,
      map_sub, ← hf, hG0, sub_eq_zero]
  have h2 : finrank F (LinearMap.ker f) = (k - 1) * n := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, finrank_self,
      mul_one] at this
    rw [Nat.sub_one_mul]
    omega
  rw [h1, Module.card_eq_pow_finrank (K := F), h2]

end Random

end Math3.D5
