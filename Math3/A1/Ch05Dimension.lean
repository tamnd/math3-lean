/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Math3.A1.Ch04Spaces

/-!
# A1 Chapter 5: Independence, basis and dimension

This module states and proves the results of Chapter 5 of the volume A1.

* `LinIndep K v` says that only the trivial combination of the list `v` gives zero. It is
  Mathlib's `LinearIndependent` for a list indexed by `Fin n`.
* `exchange` is the exchange lemma: an independent list inside the span of `n` vectors has at
  most `n` vectors. The proof goes through Mathlib's `finrank`.
* `IsBasis K v` says that `v` is independent and spans the space. Two bases have the same length
  (`dimension_well_defined`), and that length is `dim K V`, which is Mathlib's `Module.finrank`.
* `IsFiniteDim K V` says that a finite list spans `V`; it is Mathlib's `Module.Finite`.
* `coords b x` lists the coordinates of `x` in the basis `b`.
* `rowSpace A` and `leftNullSpace A` complete the four subspaces of a matrix. The row space and
  the column space have the same dimension (`row_rank_eq_column_rank`).
* `stdBasis K n` is the list of the vectors `e i` of `K^n`.
* The dimension of a sum, the subspace bound and the count of `n` vectors in an `n`-dimensional
  space are Mathlib's results in the words of the book.
* `oddtown` is the Oddtown theorem of the exercises, proved by independence over `ZMod 2`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Module Submodule

namespace Math3.A1

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ### Linear independence -/

variable (K) in
/-- The vectors `v 0, ..., v (n-1)` are linearly independent when the only combination
`c 0 v 0 + ... + c (n-1) v (n-1)` that equals `0` is the one with all `c i = 0`. -/
@[book "def:linearly-independent"]
def LinIndep {n : ℕ} (v : Fin n → V) : Prop :=
  ∀ c : Fin n → K, ∑ i, c i • v i = 0 → ∀ i, c i = 0

/-- The definition of the book is Mathlib's `LinearIndependent`. -/
theorem linIndep_iff {n : ℕ} (v : Fin n → V) : LinIndep K v ↔ LinearIndependent K v :=
  (Fintype.linearIndependent_iff).symm

/-- The vectors `v 0, ..., v (n-1)` are linearly dependent exactly when one of them is a
combination of the others. -/
@[book "prop:independence-criterion"]
theorem independence_criterion {n : ℕ} (v : Fin n → V) :
    ¬ LinIndep K v ↔ ∃ i, v i ∈ Submodule.span K (v '' (Set.univ \ {i})) := by
  rw [linIndep_iff, linearIndependent_iff_notMem_span]
  simp only [not_forall, not_not]

/-- If `v 0, ..., v (k-1)` are linearly independent and `w` is not in their span, then
`v 0, ..., v (k-1), w` are linearly independent. -/
@[book "prop:add-vector"]
theorem add_vector {k : ℕ} {v : Fin k → V} {w : V} (hv : LinIndep K v)
    (hw : w ∉ Submodule.span K (Set.range v)) :
    LinIndep K (Fin.snoc v w : Fin (k + 1) → V) :=
  (linIndep_iff _).mpr (linearIndependent_finSnoc.mpr ⟨(linIndep_iff v).mp hv, hw⟩)

/-- The combination of the columns of `A` with the weights `c` is `A c`. -/
theorem sum_smul_col {m k : ℕ} (A : Matrix (Fin m) (Fin k) K) (c : Fin k → K) :
    ∑ j, c j • A.col j = A.mulVec c := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- The columns of an `m × k` matrix `A` are linearly independent exactly when the null space of
`A` is `{0}`, that is, when `A` has rank `k` and each column of `A` is a pivot column.

Partial: The two equivalences with the null space and with the rank are proved. The statement
that each column is a pivot column is left out, since elimination and pivots are not defined
here. -/
@[book "prop:independence-test"]
theorem independence_test {m k : ℕ} (A : Matrix (Fin m) (Fin k) K) :
    (LinIndep K A.col ↔ nullSpace A = ⊥) ∧ (LinIndep K A.col ↔ A.rank = k) := by
  constructor
  · constructor
    · intro h
      rw [eq_bot_iff]
      intro x hx
      rw [mem_nullSpace_iff] at hx
      rw [Submodule.mem_bot]
      funext j
      exact h x (by rw [sum_smul_col]; exact hx) j
    · intro h c hc j
      have hmem : c ∈ nullSpace A := by
        rw [mem_nullSpace_iff, ← sum_smul_col]
        exact hc
      rw [h, Submodule.mem_bot] at hmem
      simp [hmem]
  · rw [linIndep_iff, linearIndependent_iff_card_eq_finrank_span, Matrix.rank_eq_finrank_span_cols,
      Fintype.card_fin]
    exact eq_comm

/-! ### The exchange lemma -/

/-- If `m` linearly independent vectors lie in the span of `n` vectors, then `m ≤ n`. -/
@[book "thm:exchange"]
theorem exchange {m n : ℕ} (u : Fin m → V) (w : Fin n → V) (hu : LinIndep K u)
    (hw : ∀ i, u i ∈ Submodule.span K (Set.range w)) : m ≤ n := by
  classical
  have h := linearIndependent_le_span' u ((linIndep_iff u).mp hu) (Set.range w)
    (Set.range_subset_iff.mpr hw)
  rw [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le] at h
  exact h.trans ((Fintype.card_range_le w).trans (Fintype.card_fin n).le)

/-! ### Bases -/

variable (K) in
/-- A basis of `V` is a list of vectors that is linearly independent and spans `V`. -/
@[book "def:basis"]
def IsBasis {n : ℕ} (v : Fin n → V) : Prop :=
  LinIndep K v ∧ Submodule.span K (Set.range v) = ⊤

/-- A basis in the sense of the book gives a Mathlib `Basis`. -/
theorem IsBasis.exists_basis {n : ℕ} {v : Fin n → V} (h : IsBasis K v) :
    ∃ b : Basis (Fin n) K V, ⇑b = v :=
  ⟨Basis.mk ((linIndep_iff v).mp h.1) h.2.ge, Basis.coe_mk _ _⟩

variable (K V) in
/-- A vector space is finite-dimensional when a finite list of vectors spans it. -/
@[book "def:finite-dimensional"]
def IsFiniteDim : Prop :=
  ∃ (n : ℕ) (v : Fin n → V), Submodule.span K (Set.range v) = ⊤

/-- The definition of the book is Mathlib's `Module.Finite`. -/
theorem isFiniteDim_iff : IsFiniteDim K V ↔ Module.Finite K V := by
  rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
  rfl

/-- A list `v 0, ..., v (n-1)` is a basis of `V` exactly when each vector `x` of `V` is a
combination `c 0 v 0 + ... + c (n-1) v (n-1)` for exactly one list of weights `c`. -/
@[book "prop:unique-combination"]
theorem unique_combination {n : ℕ} (v : Fin n → V) :
    IsBasis K v ↔ ∀ x : V, ∃! c : Fin n → K, ∑ i, c i • v i = x := by
  constructor
  · rintro ⟨hli, hsp⟩ x
    have hx : x ∈ Submodule.span K (Set.range v) := hsp ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    refine ⟨c, hc, fun d hd => ?_⟩
    funext i
    have h := hli (d - c) (by simp [sub_smul, Finset.sum_sub_distrib, hc, hd]) i
    simpa [sub_eq_zero] using h
  · intro h
    refine ⟨fun c hc i => ?_, ?_⟩
    · obtain ⟨c0, -, huniq⟩ := h 0
      have hc0 : c = 0 := (huniq c hc).trans (huniq 0 (by simp)).symm
      simp [hc0]
    · rw [eq_top_iff]
      intro x _
      obtain ⟨c, hc, -⟩ := h x
      exact (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨c, hc⟩

/-- In a vector space, every spanning set contains a basis, and every independent set extends to
a basis. Here a basis is a set `b` that is independent and spans `V`. -/
@[book "thm:basis-exists"]
theorem basis_exists :
    (∀ s : Set V, Submodule.span K s = ⊤ → ∃ b ⊆ s,
        LinearIndepOn K id b ∧ Submodule.span K b = ⊤) ∧
    (∀ s : Set V, LinearIndepOn K id s → ∃ b, s ⊆ b ∧
        LinearIndepOn K id b ∧ Submodule.span K b = ⊤) := by
  constructor
  · intro s hs
    obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent K s
    exact ⟨b, hbs, hli, hspan.trans hs⟩
  · intro s hs
    obtain ⟨b, -, hsb, hub, hli⟩ := exists_linearIndepOn_id_extension hs (Set.subset_univ s)
    refine ⟨b, hsb, hli, eq_top_iff.mpr ?_⟩
    rw [← Submodule.span_univ]
    exact Submodule.span_le.mpr hub

/-! ### Dimension -/

/-- Any two bases of a vector space have the same number of vectors. -/
@[book "thm:dimension-well-defined"]
theorem dimension_well_defined {m n : ℕ} (u : Fin m → V) (w : Fin n → V) (hu : IsBasis K u)
    (hw : IsBasis K w) : m = n :=
  le_antisymm (exchange u w hu.1 fun i => by rw [hw.2]; exact Submodule.mem_top)
    (exchange w u hw.1 fun i => by rw [hu.2]; exact Submodule.mem_top)

variable (K V) in
/-- The dimension of a finite-dimensional vector space is the number of vectors in a basis. -/
@[book "def:dimension"]
noncomputable def dim : ℕ :=
  finrank K V

/-- The dimension is the length of each basis. -/
theorem dim_eq_of_isBasis {n : ℕ} {v : Fin n → V} (h : IsBasis K v) : dim K V = n := by
  obtain ⟨b, -⟩ := h.exists_basis
  simp [dim, finrank_eq_card_basis b]

/-- A subspace `W` of a finite-dimensional space `V` has `dim W ≤ dim V`, with equality only
when `W = V`. -/
@[book "prop:subspace-dimension"]
theorem subspace_dimension [FiniteDimensional K V] (W : Submodule K V) :
    dim K W ≤ dim K V ∧ (dim K W = dim K V → W = ⊤) :=
  ⟨Submodule.finrank_le W, Submodule.eq_top_of_finrank_eq⟩

/-- In a space of dimension `n`, a list of `n` independent vectors is a basis, and so is a list
of `n` vectors that spans the space. -/
@[book "cor:n-vectors-basis"]
theorem n_vectors_basis [FiniteDimensional K V] {n : ℕ} (hV : dim K V = n) (v : Fin n → V) :
    (LinIndep K v → IsBasis K v) ∧ (Submodule.span K (Set.range v) = ⊤ → IsBasis K v) := by
  have hc : Fintype.card (Fin n) = finrank K V := by simp [← hV, dim]
  constructor
  · intro h
    refine ⟨h, ?_⟩
    exact ((linIndep_iff v).mp h).span_eq_top_of_card_eq_finrank' hc
  · intro h
    refine ⟨(linIndep_iff v).mpr ?_, h⟩
    exact linearIndependent_of_top_le_span_of_card_eq_finrank h.ge hc

/-! ### Coordinates -/

/-- The coordinates of `x` in the basis `b` are the numbers `c i` with
`x = c 0 b 0 + ... + c (n-1) b (n-1)`. -/
@[book "def:coordinates"]
noncomputable def coords {n : ℕ} (b : Basis (Fin n) K V) (x : V) : Fin n → K :=
  fun i => b.repr x i

/-- The coordinates rebuild the vector, and they are the only numbers that do. -/
theorem coords_spec {n : ℕ} (b : Basis (Fin n) K V) (x : V) :
    ∑ i, coords b x i • b i = x ∧ ∀ c : Fin n → K, ∑ i, c i • b i = x → c = coords b x := by
  refine ⟨b.sum_repr x, fun c hc => ?_⟩
  funext i
  rw [coords, ← hc, map_sum]
  simp [Finsupp.single_apply]

/-- The coordinates of a sum are the sums of the coordinates, and the coordinates of `c x` are `c`
times the coordinates of `x`. Each list `c` in `K^n` is the coordinate vector of exactly one
vector of `V`. -/
@[book "prop:coordinates-linear"]
theorem coordinates_linear {n : ℕ} (b : Basis (Fin n) K V) (x y : V) (c : K) :
    (coords b (x + y) = coords b x + coords b y ∧ coords b (c • x) = c • coords b x) ∧
      ∀ d : Fin n → K, ∃! z : V, coords b z = d := by
  refine ⟨⟨?_, ?_⟩, fun d => ?_⟩
  · funext i; simp [coords]
  · funext i; simp [coords]
  · refine ⟨∑ i, d i • b i, ((coords_spec b _).2 d rfl).symm, fun y hy => ?_⟩
    rw [← (coords_spec b y).1, hy]

/-! ### The standard basis -/

variable (K) in
/-- The standard basis of `K^n` is the list `e 0, ..., e (n-1)`, where `e i` has the entry `1` at
place `i` and `0` elsewhere. -/
@[book "def:standard-basis"]
def stdBasis (n : ℕ) : Fin n → (Fin n → K) :=
  fun i => Pi.single i 1

/-- The standard basis is a basis, so `K^n` has dimension `n`. -/
theorem stdBasis_isBasis (n : ℕ) : IsBasis K (stdBasis K n) := by
  have h : stdBasis K n = ⇑(Pi.basisFun K (Fin n)) := by
    funext i
    simp [stdBasis]
  rw [h]
  exact ⟨(linIndep_iff _).mpr (Pi.basisFun K (Fin n)).linearIndependent,
    (Pi.basisFun K (Fin n)).span_eq⟩

theorem dim_fin_fun (n : ℕ) : dim K (Fin n → K) = n :=
  dim_eq_of_isBasis (stdBasis_isBasis n)

/-! ### The four subspaces -/

variable {m n : ℕ}

/-- The row space of an `m × n` matrix `A` is the span of its rows in `K^n`. -/
@[book "def:row-space"]
def rowSpace (A : Matrix (Fin m) (Fin n) K) : Submodule K (Fin n → K) :=
  Submodule.span K (Set.range A)

/-- The row space of `A` is the column space of the transpose. -/
theorem rowSpace_eq (A : Matrix (Fin m) (Fin n) K) : rowSpace A = columnSpace A.transpose := by
  simp [rowSpace, columnSpace, Matrix.col_def]

/-- The left null space of an `m × n` matrix `A` is the set of the `y` in `K^m` with
`Aᵀ y = 0`. -/
@[book "def:left-null-space"]
def leftNullSpace (A : Matrix (Fin m) (Fin n) K) : Submodule K (Fin m → K) :=
  nullSpace A.transpose

theorem mem_leftNullSpace_iff (A : Matrix (Fin m) (Fin n) K) (y : Fin m → K) :
    y ∈ leftNullSpace A ↔ Matrix.vecMul y A = 0 := by
  simp [leftNullSpace, mem_nullSpace_iff, Matrix.mulVec_transpose]

/-- The row space and the column space of a matrix have the same dimension, the rank. -/
@[book "thm:row-rank-column-rank"]
theorem row_rank_eq_column_rank (A : Matrix (Fin m) (Fin n) K) :
    finrank K (rowSpace A) = finrank K (columnSpace A) ∧
      finrank K (columnSpace A) = A.rank := by
  have hc : finrank K (columnSpace A) = A.rank := by
    rw [Matrix.rank, (mem_columnSpace_iff A 0).2]
  refine ⟨?_, hc⟩
  rw [hc, rowSpace_eq, ← A.rank_transpose]
  rw [Matrix.rank, (mem_columnSpace_iff A.transpose 0).2]

/-- The dimensions of the four subspaces of an `m × n` matrix of rank `r`: the column space and
the row space have dimension `r`, the null space `n - r` and the left null space `m - r`. -/
theorem four_subspaces (A : Matrix (Fin m) (Fin n) K) :
    finrank K (rowSpace A) = A.rank ∧ finrank K (columnSpace A) = A.rank ∧
      A.rank + finrank K (nullSpace A) = n ∧ A.rank + finrank K (leftNullSpace A) = m := by
  obtain ⟨h1, h2⟩ := row_rank_eq_column_rank A
  refine ⟨h1.trans h2, h2, ?_, ?_⟩
  · exact rank_add_finrank_ker A
  · rw [← A.rank_transpose]
    exact rank_add_finrank_ker A.transpose

/-! ### The dimension of a sum -/

/-- For subspaces `U` and `W` of a finite-dimensional space,
`dim (U + W) = dim U + dim W - dim (U ∩ W)`. Exercise `exr:dimension-of-sum-proof` of the book
gives a second proof by the null space of `[A B]`. -/
@[book "thm:dimension-of-sum"]
theorem dimension_of_sum [FiniteDimensional K V] (U W : Submodule K V) :
    dim K ↥(U ⊔ W) + dim K ↥(U ⊓ W) = dim K U + dim K W :=
  Submodule.finrank_sup_add_finrank_inf_eq U W

/-- Exercise `exr:rank-of-sum` of the book: the column space of `A + B` lies in `C(A) + C(B)`, so
`rank (A + B) ≤ rank A + rank B`. -/
theorem matrix_rank_add_le (A B : Matrix (Fin m) (Fin n) K) :
    (A + B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  unfold Matrix.rank
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-! ### Oddtown -/

/-- Exercise `exr:oddtown` of the book, the Oddtown theorem: in a town of `n` people, if each of
`m` clubs has an odd number of members and each two clubs share an even number of members, then
`m ≤ n`. -/
theorem oddtown (club : Fin m → Finset (Fin n)) (hodd : ∀ i, (club i).card % 2 = 1)
    (heven : ∀ i j, i ≠ j → (club i ∩ club j).card % 2 = 0) : m ≤ n := by
  classical
  let v : Fin m → (Fin n → ZMod 2) := fun i k => if k ∈ club i then 1 else 0
  have hdot : ∀ i j, ∑ k, v i k * v j k = ((club i ∩ club j).card : ZMod 2) := by
    intro i j
    simp only [v, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    congr 2
    ext a
    simp
  have hcast : ∀ k : ℕ, (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) := fun k => by
    rw [ZMod.natCast_mod]
  have hli : LinIndep (ZMod 2) v := by
    intro c hc j
    have h := congrArg (fun x : Fin n → ZMod 2 => ∑ k, x k * v j k) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero] at h
    simp only [Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    simp only [mul_assoc, ← Finset.mul_sum, hdot] at h
    rw [Finset.sum_eq_single j] at h
    · rw [hcast, Finset.inter_self, hodd] at h
      simpa using h
    · intro i _ hij
      rw [hcast, heven i j hij]
      simp
    · simp
  have := exchange v (stdBasis (ZMod 2) n) hli fun i => by
    rw [(stdBasis_isBasis n).2]
    exact Submodule.mem_top
  exact this

end Math3.A1
