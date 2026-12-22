/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Basic
import Math3.D5.Ch04Bounds
import Math3.D5.Ch06Cyclic

/-!
# D5 Chapter 7: Reed-Solomon and BCH codes

This module states and proves results of Chapter 7 of the volume D5.

* Evaluation codes, the Reed-Solomon codes `RS_q[n, k]` and the generalized Reed-Solomon codes;
  encoding by evaluation with the rule of Horner.
* The Reed-Solomon codes are MDS codes with the parameters `[n, k, n - k + 1]`.
* The Vandermonde determinant.
* The BCH bound and the BCH codes; subfield subcodes.
* Concatenated codes, their parameters and their encoding.
* Interleaved codes and interleaving.

Not stated here: the dual of a generalized Reed-Solomon code (thm:rsb-grs-dual), the cyclic
Reed-Solomon codes (thm:rsb-cyclic-rs, alg:rsb-encode-cyclic), the dimension of BCH codes
(prop:rsb-bch-dimension), the construction of BCH codes (alg:rsb-bch), the Hamming codes as BCH
codes (prop:rsb-hamming-bch), the dimension of subfield subcodes (prop:rsb-subfield-dimension),
BCH codes as subfield subcodes (prop:rsb-bch-subfield), the theorem of Delsarte
(thm:rsb-delsarte), the Zyablov bound (prop:rsb-zyablov), the Justesen codes
(prop:rsb-justesen) and the parameters of interleaved codes (prop:rsb-interleave).

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D5

open Polynomial Finset

variable {F : Type*} [Field F] {n : ℕ}

/-! ### Evaluation codes and Reed-Solomon codes -/

/-- The evaluation map `f ↦ (f(α_1), ..., f(α_n))`. -/
noncomputable def evalMapBook (α : Fin n → F) : F[X] →ₗ[F] (Fin n → F) :=
  LinearMap.pi fun i => leval (α i)

theorem evalMapBook_apply (α : Fin n → F) (f : F[X]) (i : Fin n) :
    evalMapBook α f i = f.eval (α i) := by
  simp [evalMapBook]

/-- **Definition (Evaluation code).** Let `α_1, ..., α_n ∈ F_q` be distinct and let `L` be a
subspace of `F_q[x]`. The evaluation code of `L` at these points is
`{(f(α_1), ..., f(α_n)) : f ∈ L}`.

In Lean: the field `F` is any field, and the definition does not need distinct points. -/
@[book "def:rsb-evaluation"]
noncomputable def evalCodeBook (α : Fin n → F) (L : Submodule F F[X]) : LinearCodeBook F n :=
  L.map (evalMapBook α)

/-- **Definition (Reed-Solomon code).** Let `1 ≤ k ≤ n ≤ q` and let `α_1, ..., α_n ∈ F_q` be
distinct. The Reed-Solomon code `RS_q[n, k]` is the evaluation code of the polynomials of degree
less than `k`.

In Lean: the polynomials of degree less than `k` are `degreeLT F k`; the conditions on `k`, `n`
and the points are hypotheses of the theorems. -/
@[book "def:rsb-rs"]
noncomputable def rsCodeBook (α : Fin n → F) (k : ℕ) : LinearCodeBook F n :=
  evalCodeBook α (degreeLT F k)

/-- The map `f ↦ (v_1 f(α_1), ..., v_n f(α_n))`. -/
noncomputable def grsMapBook (α v : Fin n → F) : F[X] →ₗ[F] (Fin n → F) :=
  LinearMap.pi fun i => v i • leval (α i)

theorem grsMapBook_apply (α v : Fin n → F) (f : F[X]) (i : Fin n) :
    grsMapBook α v f i = v i * f.eval (α i) := by
  simp [grsMapBook]

/-- **Definition (Generalized Reed-Solomon code).** Let `α_1, ..., α_n ∈ F_q` be distinct and
let `v_1, ..., v_n ∈ F_q` be nonzero. The generalized Reed-Solomon code is
`GRS = {(v_1 f(α_1), ..., v_n f(α_n)) : deg f < k}`.

In Lean: the conditions on the points and the multipliers are not needed for the definition. -/
@[book "def:rsb-grs"]
noncomputable def grsCodeBook (α v : Fin n → F) (k : ℕ) : LinearCodeBook F n :=
  (degreeLT F k).map (grsMapBook α v)

theorem foldr_horner_book (x : F) :
    ∀ {k : ℕ} (m : Fin k → F),
      (List.ofFn m).foldr (fun mj y => y * x + mj) 0 = ∑ j, m j * x ^ (j : ℕ)
  | 0, m => by simp
  | k + 1, m => by
    rw [List.ofFn_succ, List.foldr_cons, foldr_horner_book x, Fin.sum_univ_succ, sum_mul]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_assoc]
    exact add_comm _ _

/-- **Algorithm (Encoding by evaluation).**
1. input: points `α_1, ..., α_n`, nonzero multipliers `v_1, ..., v_n` and a message
   `m_0, ..., m_{k-1}`
2. for `i = 1, ..., n`:
3. set `y ← 0`, then `y ← y α_i + m_j` for `j = k - 1, ..., 0`
4. `c_i ← v_i y`
5. output: `c`

In Lean: the message is the list `[m_0, ..., m_{k-1}]`, and step 3 is a right fold. -/
@[book "alg:rsb-encode"]
def rsEncodeBook (α v : Fin n → F) (m : List F) : Fin n → F :=
  fun i => v i * m.foldr (fun mj y => y * α i + mj) 0

/-- **Algorithm (Encoding by evaluation), output.** The output is
`(v_1 m(α_1), ..., v_n m(α_n))` for `m(x) = m_0 + m_1 x + ... + m_{k-1} x^{k-1}`, a codeword of
the generalized Reed-Solomon code. -/
@[book "alg:rsb-encode"]
theorem rsEncodeBook_spec (α v : Fin n → F) {k : ℕ} (m : Fin k → F) :
    (∀ i, rsEncodeBook α v (List.ofFn m) i =
      v i * (∑ j, C (m j) * X ^ (j : ℕ)).eval (α i)) ∧
      rsEncodeBook α v (List.ofFn m) ∈ grsCodeBook α v k := by
  have h : ∀ i, rsEncodeBook α v (List.ofFn m) i =
      v i * (∑ j, C (m j) * X ^ (j : ℕ)).eval (α i) := by
    intro i
    simp only [rsEncodeBook, foldr_horner_book, eval_finsetSum, eval_mul, eval_C, eval_pow,
      eval_X]
  refine ⟨h, ⟨∑ j, C (m j) * X ^ (j : ℕ), mem_degreeLT.mpr (degree_sum_fin_lt m), ?_⟩⟩
  funext i
  rw [grsMapBook_apply, h]

theorem rsEncodeBook_one_mem (α : Fin n → F) {k : ℕ} (m : Fin k → F) :
    rsEncodeBook α 1 (List.ofFn m) ∈ rsCodeBook α k := by
  refine ⟨∑ j, C (m j) * X ^ (j : ℕ), mem_degreeLT.mpr (degree_sum_fin_lt m), ?_⟩
  funext i
  rw [evalMapBook_apply, (rsEncodeBook_spec α 1 m).1 i, Pi.one_apply, one_mul]

/-- A nonzero polynomial is zero at no more of the distinct points `α_i` than its degree. -/
theorem card_zeros_le_book [DecidableEq F] {α : Fin n → F} (hα : Function.Injective α)
    {f : F[X]} (hf : f ≠ 0) : #{i | f.eval (α i) = 0} ≤ f.natDegree := by
  calc #{i | f.eval (α i) = 0} ≤ #f.roots.toFinset := by
        refine card_le_card_of_injOn α (fun i hi => ?_) hα.injOn
        rw [mem_coe, mem_filter] at hi
        rw [mem_coe, Multiset.mem_toFinset, mem_roots hf, IsRoot.def]
        exact hi.2
    _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := card_roots' f

/-- **Theorem (Reed-Solomon codes are MDS).** Let `1 ≤ k ≤ n ≤ q`. Then `RS_q[n, k]` is an
`[n, k, n - k + 1]_q` code. So it is an MDS code.

In Lean: the points are distinct, which gives `n ≤ q`. -/
@[book "thm:rsb-rs-mds"]
theorem rs_mds_book [Fintype F] [DecidableEq F] {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {α : Fin n → F} (hα : Function.Injective α) :
    Module.finrank F (rsCodeBook α k) = k ∧
      minDistBook (codeWordsBook (rsCodeBook α k)) = n - k + 1 ∧
      IsMDSBook (codeWordsBook (rsCodeBook α k)) := by
  have hinj : ∀ f ∈ degreeLT F k, evalMapBook α f = 0 → f = 0 := by
    intro f hf h0
    rcases eq_or_ne f 0 with rfl | hne
    · rfl
    · refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero f hα
        (fun i => by rw [← evalMapBook_apply, h0, Pi.zero_apply]) ?_
      rw [Fintype.card_fin]
      have := (natDegree_lt_iff_degree_lt hne).mpr (mem_degreeLT.mp hf)
      omega
  have hinj' : Function.Injective ((evalMapBook α).comp (degreeLT F k).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact Subtype.ext (hinj f f.2 hf)
  have hdim : Module.finrank F (rsCodeBook α k) = k := by
    have hr : rsCodeBook α k = LinearMap.range ((evalMapBook α).comp (degreeLT F k).subtype) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
      rfl
    rw [hr, LinearMap.finrank_range_of_inj hinj', (degreeLTEquiv F k).finrank_eq,
      Module.finrank_fin_fun]
  have hwt : ∀ c ∈ rsCodeBook α k, c ≠ 0 → n - k + 1 ≤ hammingNorm c := by
    rintro c ⟨f, hf, rfl⟩ hc
    have hf0 : f ≠ 0 := by
      rintro rfl
      exact hc (map_zero _)
    have hnd : f.natDegree < k := (natDegree_lt_iff_degree_lt hf0).mpr (mem_degreeLT.mp hf)
    have hz := card_zeros_le_book hα hf0
    have hsplit : #{i | f.eval (α i) = 0} + #{i | ¬ f.eval (α i) = 0} = n := by
      simpa only [card_univ, Fintype.card_fin] using
        card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
          (fun i : Fin n => f.eval (α i) = 0)
    have hham : hammingNorm (evalMapBook α f) = #{i | ¬ f.eval (α i) = 0} := by
      unfold hammingNorm
      congr 1
    rw [hham]
    omega
  have hk1 : 1 ≤ Module.finrank F (rsCodeBook α k) := by
    rw [hdim]
    exact hk
  obtain ⟨hd1, -, -⟩ := minDistBook_codeWordsBook _ hk1
  have hS := singleton_linear_book _ hk1
  have hge : n - k + 1 ≤ minDistBook (codeWordsBook (rsCodeBook α k)) := by
    rw [lcod_min_weight_book] at hd1 ⊢
    exact le_csInf (Nat.nonempty_of_pos_sInf hd1) (by
      rintro w ⟨c, hc, hc0, rfl⟩
      exact hwt c hc hc0)
  have hd : minDistBook (codeWordsBook (rsCodeBook α k)) = n - k + 1 := by omega
  exact ⟨hdim, hd, (isMDSBook_codeWordsBook_iff _ hk1).mpr (by rw [hd, hdim])⟩

/-- **Proposition (Vandermonde determinant).** Let `F` be a field, `k ≥ 1` and
`α_1, ..., α_k ∈ F`. The matrix `V` with the entry `α_i^j` in column `i` and row
`j = 0, ..., k - 1` has the determinant `det V = ∏_{1 ≤ i < j ≤ k} (α_j - α_i)`. So `V` is
invertible exactly when the `α_i` are distinct.

In Lean: the indices run from `0` to `k - 1`, and `k ≥ 1` is not needed. -/
@[book "prop:rsb-vandermonde"]
theorem vandermonde_book {k : ℕ} (α : Fin k → F) :
    (Matrix.of fun (j i : Fin k) => α i ^ (j : ℕ)).det = ∏ i, ∏ j ∈ Ioi i, (α j - α i) ∧
      (IsUnit (Matrix.of fun (j i : Fin k) => α i ^ (j : ℕ)) ↔ Function.Injective α) := by
  have h : (Matrix.of fun (j i : Fin k) => α i ^ (j : ℕ)) = (Matrix.vandermonde α).transpose := by
    ext j i
    simp [Matrix.vandermonde_apply]
  refine ⟨by rw [h, Matrix.det_transpose, Matrix.det_vandermonde], ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, h, Matrix.det_transpose, isUnit_iff_ne_zero,
    Matrix.det_vandermonde_ne_zero_iff]

/-! ### The BCH bound and BCH codes -/

/-- The BCH bound for one word: a nonzero word `c` with `c(α^{b+s}) = 0` for `s < δ - 1`, where
`α` has order `n`, has at least `δ` nonzero letters. -/
theorem bch_bound_word_book [DecidableEq F] {K : Type*} [Field K] [Algebra F K] {α : K}
    (hα : orderOf α = n) {b δ : ℕ} {c : Fin n → F} (hc : c ≠ 0)
    (hz : ∀ s < δ - 1, wordEvalBook (α ^ (b + s)) c = 0) : δ ≤ hammingNorm c := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact i₀.elim0
  have hα0 : α ≠ 0 := by
    rintro rfl
    have h1 := pow_orderOf_eq_one (0 : K)
    rw [hα, zero_pow hn0] at h1
    exact zero_ne_one h1
  have hfin : IsOfFinOrder α := orderOf_pos_iff.mp (by rw [hα]; exact Nat.pos_of_ne_zero hn0)
  set S : Finset (Fin n) := univ.filter fun i => c i ≠ 0 with hS
  have hw : #S = hammingNorm c := rfl
  let e : Fin #S ≃ S := S.equivFin.symm
  let x : Fin #S → K := fun l => α ^ ((e l : Fin n) : ℕ)
  let y : Fin #S → K := fun l => algebraMap F K (c (e l)) * x l ^ b
  have hxinj : Function.Injective x := by
    intro l l' h
    have h2 := hfin.pow_inj_mod.mp h
    rw [hα, Nat.mod_eq_of_lt (e l : Fin n).2, Nat.mod_eq_of_lt (e l' : Fin n).2] at h2
    exact e.injective (Subtype.ext (Fin.ext h2))
  have hV : (Matrix.vandermonde x).transpose.mulVec y = 0 := by
    funext s
    have h0 := hz s (by omega)
    simp only [wordEvalBook, LinearMap.coe_mk, AddHom.coe_mk] at h0
    rw [← sum_subset (subset_univ S) (fun j _ hj => by
      simp only [hS, mem_filter, mem_univ, true_and, not_not] at hj
      rw [hj, map_zero, zero_mul]), ← sum_coe_sort S, ← e.sum_comp] at h0
    rw [Pi.zero_apply, ← h0]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, x, y]
    refine sum_congr rfl fun l _ => ?_
    ring
  have hdet : (Matrix.vandermonde x).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hxinj
  have hy := Matrix.eq_zero_of_mulVec_eq_zero hdet hV
  have hi : i₀ ∈ S := by simpa [hS] using hi₀
  have hyl := congrFun hy (S.equivFin ⟨i₀, hi⟩)
  simp only [y, x, e, Equiv.symm_apply_apply, Pi.zero_apply] at hyl
  rcases mul_eq_zero.mp hyl with h | h
  · exact hi₀ ((map_eq_zero_iff _ (algebraMap F K).injective).mp h)
  · exact pow_ne_zero _ (pow_ne_zero _ hα0) h

/-- **Theorem (BCH bound).** Let `gcd(n, q) = 1` and let `α` be an element of order `n` in an
extension of `F_q`. Let `C ≠ {0}` be a cyclic code whose defining set `T` contains
`b, b + 1, ..., b + δ - 2` mod `n`, where `2 ≤ δ ≤ n`. Then the minimum distance of `C` is at
least `δ`.

In Lean: the cyclic code with the defining set `T` is `zerosCodeBook n α T`, the code of the
words `c` with `c(α^i) = 0` for `i ∈ T`, as in Chapter 6. The conditions `gcd(n, q) = 1` and
`2 ≤ δ ≤ n` are not needed. The theorem `bch_bound_word_book` states the bound for one word. -/
@[book "thm:rsb-bch-bound"]
theorem bch_bound_book [Fintype F] [DecidableEq F] {K : Type*} [Field K] [Algebra F K] {α : K}
    (hα : orderOf α = n) {b δ : ℕ} {T : Set ℕ} (hT : ∀ s < δ - 1, b + s ∈ T)
    (hC : zerosCodeBook (F := F) n α T ≠ ⊥) :
    δ ≤ minDistBook (codeWordsBook (zerosCodeBook (F := F) n α T)) := by
  rw [lcod_min_weight_book]
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  refine le_csInf ⟨_, c, hc, hc0, rfl⟩ ?_
  rintro w ⟨c, hc, hc0, rfl⟩
  exact bch_bound_word_book hα hc0 fun s hs => mem_zerosCodeBook.mp hc _ (hT s hs)

/-- **Definition (BCH code).** Let `gcd(n, q) = 1` and let `α` be an element of order `n` in an
extension of `F_q`. The BCH code of length `n` with the designed distance `δ` and the start `b`
is the cyclic code with the defining set `K_b ∪ K_{b+1} ∪ ... ∪ K_{b+δ-2}`, where `K_s` is the
cyclotomic coset of `q` modulo `n` that contains `s`.

In Lean: the cyclic code with a defining set `T` is `zerosCodeBook n α T`, `q` is the number of
elements of `F`, and `K_s` is `cycCosetBook q n s` of Chapter 5. -/
@[book "def:rsb-bch"]
def bchCodeBook {K : Type*} [Field K] [Algebra F K] (n : ℕ) (α : K) (δ b : ℕ) :
    LinearCodeBook F n :=
  zerosCodeBook n α
    {i | ∃ s < δ - 1, (i : ZMod n) ∈ cycCosetBook (Nat.card F) n ((b + s : ℕ) : ZMod n)}

/-- A nonzero BCH code with the designed distance `δ` has minimum distance at least `δ`. -/
theorem bchCodeBook_minDist [Fintype F] [DecidableEq F] [NeZero n] {K : Type*} [Field K]
    [Algebra F K] {α : K} (hα : orderOf α = n) {δ b : ℕ} (hC : bchCodeBook (F := F) n α δ b ≠ ⊥) :
    δ ≤ minDistBook (codeWordsBook (bchCodeBook (F := F) n α δ b)) :=
  bch_bound_book hα (fun s hs => ⟨s, hs, self_mem_cycCosetBook _⟩) hC

/-- **Definition (Subfield subcode).** Let `C` be a code of length `n` over `F_{q^m}`. Its
subfield subcode is `C|_{F_q} = C ∩ F_q^n`.

In Lean: `F` is a subfield of `K` through an algebra map, and a word over `F` lies in the
subfield subcode when its image in `K^n` lies in `C`. -/
@[book "def:rsb-subfield-subcode"]
def subfieldSubcodeBook {K : Type*} [Field K] [Algebra F K] (C : Submodule K (Fin n → K)) :
    LinearCodeBook F n :=
  (C.restrictScalars F).comap (LinearMap.compLeft (Algebra.linearMap F K) (Fin n))

theorem mem_subfieldSubcodeBook {K : Type*} [Field K] [Algebra F K]
    {C : Submodule K (Fin n → K)} {c : Fin n → F} :
    c ∈ subfieldSubcodeBook C ↔ (fun i => algebraMap F K (c i)) ∈ C :=
  Iff.rfl

/-! ### Concatenated codes -/

/-- The map `c ↦ (φ(c_1), ..., φ(c_N))`; the block `i` takes the positions `i n, ..., i n + n - 1`
through `finProdFinEquiv`. -/
def concatMapBook {K : Type*} [Field K] [Algebra F K] {N : ℕ} (φ : K →ₗ[F] (Fin n → F)) :
    (Fin N → K) →ₗ[F] (Fin (N * n) → F) where
  toFun c p := φ (c (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2
  map_add' c c' := by
    funext p
    simp only [Pi.add_apply, map_add]
  map_smul' r c := by
    funext p
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

/-- **Definition (Concatenated code).** Let `C_out` be an `[N, K, D]` code over `F_{q^m}`, the
outer code. Let `C_in` be an `[n, m, d]` code over `F_q`, the inner code, and let
`φ : F_{q^m} → C_in` be an `F_q`-linear bijection. The concatenated code is
`{(φ(c_1), φ(c_2), ..., φ(c_N)) : c ∈ C_out} ⊆ F_q^{Nn}`.

In Lean: `φ` is an `F`-linear map `K → F^n`, and the inner code is its range. A word of length
`N n` is a function on `Fin (N * n)`. -/
@[book "def:rsb-concatenated"]
def concatCodeBook {K : Type*} [Field K] [Algebra F K] {N : ℕ} (Cout : Submodule K (Fin N → K))
    (φ : K →ₗ[F] (Fin n → F)) : LinearCodeBook F (N * n) :=
  (Cout.restrictScalars F).map (concatMapBook φ)

/-- **Theorem (Parameters of a concatenated code).** The concatenated code of an `[N, K, D]`
code over `F_{q^m}` and an `[n, m, d]` code over `F_q` is an `[Nn, Km]` code over `F_q`. Its
minimum distance is at least `dD`.

In Lean: the inner code is the range of the one to one map `φ`, `m` is the dimension of `K`
over `F`, and `d` and `D` are lower bounds for the minimum distances. -/
@[book "thm:rsb-concatenated"]
theorem concatenated_book [Fintype F] [DecidableEq F] {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] {N : ℕ} (Cout : Submodule K (Fin N → K))
    {φ : K →ₗ[F] (Fin n → F)} (hφ : Function.Injective φ) {d D : ℕ}
    (hd : d ≤ minDistBook (codeWordsBook (LinearMap.range φ)))
    (hD : D ≤ minDistBook (codeWordsBook Cout)) :
    Module.finrank F (concatCodeBook Cout φ) = Module.finrank K Cout * Module.finrank F K ∧
      d * D ≤ minDistBook (codeWordsBook (concatCodeBook Cout φ)) := by
  have hinj : Function.Injective (concatMapBook (N := N) φ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext i
    apply hφ
    funext j
    have h : φ (c i) j = 0 := by
      simpa only [concatMapBook, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
        Pi.zero_apply] using congrFun hc (finProdFinEquiv (i, j))
    rw [h]
    simp
  have hdim : Module.finrank F (concatCodeBook Cout φ) =
      Module.finrank K Cout * Module.finrank F K := by
    rw [concatCodeBook, ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _),
      LinearEquiv.finrank_eq
        ((Submodule.restrictScalarsEquiv F K (Fin N → K) Cout).restrictScalars F), mul_comm]
    exact (Module.finrank_mul_finrank F K Cout).symm
  refine ⟨hdim, ?_⟩
  have hwN : ∀ c : Fin N → K,
      hammingNorm (concatMapBook φ c) = ∑ i, hammingNorm (φ (c i)) := by
    intro c
    simp only [hammingNorm, card_filter]
    refine (Fintype.sum_equiv finProdFinEquiv.symm _
      (fun q : Fin N × Fin n => if φ (c q.1) q.2 ≠ 0 then 1 else 0) (fun p => rfl)).trans ?_
    exact Fintype.sum_prod_type _
  have hin : ∀ x : K, x ≠ 0 → d ≤ hammingNorm (φ x) := by
    intro x hx
    refine hd.trans ?_
    rw [lcod_min_weight_book]
    exact Nat.sInf_le ⟨φ x, LinearMap.mem_range_self φ x,
      fun h => hx (hφ (by rw [h, map_zero])), rfl⟩
  have hout : ∀ c ∈ Cout, c ≠ 0 → D ≤ hammingNorm c := by
    intro c hc hc0
    refine hD.trans ?_
    rw [lcod_min_weight_book]
    exact Nat.sInf_le ⟨c, hc, hc0, rfl⟩
  have hw : ∀ c ∈ Cout, c ≠ 0 → d * D ≤ hammingNorm (concatMapBook φ c) := by
    intro c hc hc0
    rw [hwN]
    calc d * D ≤ d * hammingNorm c := Nat.mul_le_mul_left d (hout c hc hc0)
      _ = ∑ i, if c i ≠ 0 then d else 0 := by
        rw [hammingNorm, card_filter, mul_sum]
        simp only [mul_ite, mul_one, mul_zero]
      _ ≤ ∑ i, hammingNorm (φ (c i)) := sum_le_sum fun i _ => by
        split_ifs with h
        · exact hin _ h
        · exact Nat.zero_le _
  rw [lcod_min_weight_book]
  rcases Set.eq_empty_or_nonempty
      {w | ∃ c ∈ concatCodeBook Cout φ, c ≠ 0 ∧ hammingNorm c = w} with hE | hE
  · have hE' : {w | ∃ c ∈ Cout, c ≠ 0 ∧ hammingNorm c = w} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro w ⟨c, hc, hc0, -⟩
      have h : hammingNorm (concatMapBook φ c) ∈
          {w | ∃ c ∈ concatCodeBook Cout φ, c ≠ 0 ∧ hammingNorm c = w} :=
        ⟨_, Submodule.mem_map_of_mem hc, fun h => hc0 (hinj (by rw [h, map_zero])), rfl⟩
      rw [hE] at h
      exact h
    have h := hD
    rw [lcod_min_weight_book, hE', Nat.sInf_empty, Nat.le_zero] at h
    rw [h, mul_zero]
    exact Nat.zero_le _
  · refine le_csInf hE ?_
    rintro w ⟨_, ⟨c, hc, rfl⟩, hc0, rfl⟩
    exact hw c hc fun h => hc0 (by rw [h, map_zero])

/-- The inner map `x ↦ z A`, where `z` are the coordinates of `x` in the basis `β`. -/
noncomputable def innerMapBook {K : Type*} [Field K] [Algebra F K] {m : ℕ}
    (β : Module.Basis (Fin m) F K) (A : Matrix (Fin m) (Fin n) F) : K →ₗ[F] (Fin n → F) :=
  (Matrix.vecMulLinear A).comp β.equivFun.toLinearMap

/-- **Algorithm (Encoding with a concatenated code).**
1. input: the message `m_0, ..., m_{K-1} ∈ F_{q^m}`, the points of the outer code, and an
   `m × n` generator matrix `A` of the inner code
2. `c ←` the outer codeword, by the encoding by evaluation
3. for `i = 1, ..., N`: write `c_i = ∑_s z_s β_s` in the basis `β_1, ..., β_m`, and output the
   row `z A`

In Lean: the basis `β` is an input, the outer code is a Reed-Solomon code with all multipliers
`1`, and the output rows are put together into one word of length `N n`. -/
@[book "alg:rsb-concat"]
noncomputable def concatEncodeBook {K : Type*} [Field K] [Algebra F K] {m N : ℕ}
    (β : Module.Basis (Fin m) F K) (A : Matrix (Fin m) (Fin n) F) (α : Fin N → K) (msg : List K) :
    Fin (N * n) → F :=
  fun p => Matrix.vecMul (β.equivFun (rsEncodeBook α 1 msg (finProdFinEquiv.symm p).1)) A
    (finProdFinEquiv.symm p).2

/-- **Algorithm (Encoding with a concatenated code), output.** The output is the word of the
concatenated code of the Reed-Solomon outer code and the inner map `x ↦ z A` that belongs to
the outer codeword of the message. -/
@[book "alg:rsb-concat"]
theorem concatEncodeBook_spec {K : Type*} [Field K] [Algebra F K] {m N k : ℕ}
    (β : Module.Basis (Fin m) F K) (A : Matrix (Fin m) (Fin n) F) (α : Fin N → K)
    (msg : Fin k → K) :
    concatEncodeBook β A α (List.ofFn msg) =
        concatMapBook (innerMapBook β A) (rsEncodeBook α 1 (List.ofFn msg)) ∧
      concatEncodeBook β A α (List.ofFn msg) ∈
        concatCodeBook (rsCodeBook α k) (innerMapBook β A) := by
  have h : concatEncodeBook β A α (List.ofFn msg) =
      concatMapBook (innerMapBook β A) (rsEncodeBook α 1 (List.ofFn msg)) := by
    funext p
    rfl
  refine ⟨h, ?_⟩
  rw [h]
  exact Submodule.mem_map_of_mem (rsEncodeBook_one_mem α msg)

/-! ### Interleaving -/

/-- The row number `i` of a word of length `n I` read as an `I × n` matrix column by column:
the letters at the positions `j I + i`. -/
def deinterleaveBook {I : ℕ} (i : Fin I) : (Fin (n * I) → F) →ₗ[F] (Fin n → F) :=
  LinearMap.funLeft F F fun j => finProdFinEquiv (j, i)

/-- **Definition (Interleaved code).** Let `C` be an `[n, k]_q` code and let `I ≥ 1`. Write `I`
codewords `c^{(0)}, ..., c^{(I-1)}` of `C` as the rows of an `I × n` matrix, and read the matrix
column by column. The words of length `I n` that we get form the interleaved code of `C` with
the depth of interleaving `I`.

In Lean: the position `j I + i` is `finProdFinEquiv (j, i)`, and a word lies in the interleaved
code when each of its `I` rows is a codeword. -/
@[book "def:rsb-interleaved"]
def interleavedCodeBook (C : LinearCodeBook F n) (I : ℕ) : LinearCodeBook F (n * I) :=
  ⨅ i : Fin I, C.comap (deinterleaveBook i)

/-- **Algorithm (Interleaving).**
1. input: codewords `c^{(0)}, ..., c^{(I-1)}` of length `n`
2. for `j = 0, ..., n - 1` and `i = 0, ..., I - 1`: `w_{jI + i} ← c^{(i)}_j`
3. output: `w` -/
@[book "alg:rsb-interleave"]
def interleaveBook {I : ℕ} (c : Fin I → Fin n → F) : Fin (n * I) → F :=
  fun p => c (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1

/-- **Algorithm (Interleaving), output.** The position `finProdFinEquiv (j, i)` is `j I + i`,
the letter there is `c^{(i)}_j`, and the output lies in the interleaved code when the inputs
are codewords. -/
@[book "alg:rsb-interleave"]
theorem interleaveBook_spec {I : ℕ} (c : Fin I → Fin n → F) :
    (∀ (j : Fin n) (i : Fin I), ((finProdFinEquiv (j, i) : Fin (n * I)) : ℕ) = j * I + i ∧
      interleaveBook c (finProdFinEquiv (j, i)) = c i j) ∧
    ∀ C : LinearCodeBook F n, (∀ i, c i ∈ C) → interleaveBook c ∈ interleavedCodeBook C I := by
  have h : ∀ (j : Fin n) (i : Fin I), interleaveBook c (finProdFinEquiv (j, i)) = c i j := by
    intro j i
    simp [interleaveBook]
  refine ⟨fun j i => ⟨by rw [finProdFinEquiv_apply_val]; ring, h j i⟩, fun C hC => ?_⟩
  rw [interleavedCodeBook, Submodule.mem_iInf]
  intro i
  rw [Submodule.mem_comap]
  convert hC i using 1
  funext j
  exact h j i

end Math3.D5
