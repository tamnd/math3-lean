/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.ZMod
import Math3.A1.Ch01Vectors
import Math3.A1.Ch03Matrices

/-!
# A1 Chapter 4: Vector spaces and subspaces

This module states and proves the results of Chapter 4 of the volume A1.

* `RealVectorSpace V` is the definition of the book: a set with an addition and a scalar
  multiple by real numbers that obey the eight rules of Chapter 1, in the order of the book.
  `RealVectorSpace.toModule` turns it into a Mathlib `Module ℝ V`, and
  `RealVectorSpace.ofModule` turns a module back into the eight rules. The first consequences
  (one zero, one negative, `0 v = 0`, `c 0 = 0`, `(-1) v = -v`) follow from the eight rules alone.
* `IsSubspace K S` says that the set `S` is the carrier of a Mathlib submodule. The subspace test
  turns this into three conditions: `0 ∈ S`, and `S` is closed under sums and multiples.
* `spanOf K w` is the set of the combinations of the vectors `w i`. It is `Submodule.span`, the
  smallest subspace that holds the vectors.
* `columnSpace A` and `nullSpace A` are the span of the columns and the kernel of `mulVecLin`.
* `FieldRules F` lists the rules of a field, and each Mathlib field obeys them.
* `subspaceSum U W` is the set of the sums `u + w`, which is `U ⊔ W`. The intersection is
  `U ⊓ W`. `IsDirectSum U W` says that each vector of `U + W` splits in one way only, and the
  criterion says that this holds when `U ⊓ W = ⊥`.
* Over the field `ZMod 2`, the Hamming code is the null space of a `3 × 7` matrix whose columns
  are the seven nonzero vectors of `(ZMod 2)³`. One error shows up as the column at its place.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix Finset

namespace Math3.A1

/-! ### The axioms -/

/-- A real vector space is a set `V` with an addition `u + v`, a multiple `c v` for each real
number `c`, a zero vector `0` and a negative `-v` for each `v`, such that the eight rules of
Chapter 1 hold for all `u`, `v`, `w` in `V` and all real `c`, `d`:
`u + v = v + u`, `(u + v) + w = u + (v + w)`, `v + 0 = v`, `v + (-v) = 0`, `1 v = v`,
`(c d) v = c (d v)`, `c (u + v) = c u + c v`, `(c + d) v = c v + d v`. -/
@[book "def:vector-space"]
structure RealVectorSpace (V : Type*) where
  /-- The addition of the space. -/
  add : V → V → V
  /-- The scalar multiple of the space. -/
  smul : ℝ → V → V
  /-- The zero vector. -/
  zero : V
  /-- The negative of a vector. -/
  neg : V → V
  add_comm : ∀ u v, add u v = add v u
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_zero : ∀ v, add v zero = v
  add_neg : ∀ v, add v (neg v) = zero
  one_smul : ∀ v, smul 1 v = v
  mul_smul : ∀ (c d : ℝ) v, smul (c * d) v = smul c (smul d v)
  smul_add : ∀ (c : ℝ) u v, smul c (add u v) = add (smul c u) (smul c v)
  add_smul : ∀ (c d : ℝ) v, smul (c + d) v = add (smul c v) (smul d v)

namespace RealVectorSpace

variable {V : Type*} (S : RealVectorSpace V)

theorem zero_add (v : V) : S.add S.zero v = v := by
  rw [S.add_comm, S.add_zero]

/-- A vector `u` with `u + u = u` is the zero vector. -/
theorem eq_zero_of_add_self {u : V} (h : S.add u u = u) : u = S.zero := by
  calc u = S.add u (S.add u (S.neg u)) := by rw [S.add_neg, S.add_zero]
    _ = S.add (S.add u u) (S.neg u) := (S.add_assoc u u (S.neg u)).symm
    _ = S.zero := by rw [h, S.add_neg]

/-- In a vector space there is one zero vector: if `v + z = v` for each `v`, then `z = 0`. Each
vector `v` has one negative: if `v + w = 0`, then `w = -v`. -/
@[book "prop:zero-unique"]
theorem zero_unique {z : V} (hz : ∀ v, S.add v z = v) : z = S.zero ∧
    ∀ v w, S.add v w = S.zero → w = S.neg v := by
  refine ⟨?_, fun v w h => ?_⟩
  · calc z = S.add S.zero z := (S.zero_add z).symm
      _ = S.zero := hz S.zero
  · calc w = S.add w (S.add v (S.neg v)) := by rw [S.add_neg, S.add_zero]
      _ = S.add (S.add w v) (S.neg v) := (S.add_assoc w v (S.neg v)).symm
      _ = S.add (S.add v w) (S.neg v) := by rw [S.add_comm w v]
      _ = S.neg v := by rw [h, S.zero_add]

/-- For each vector `v` and each number `c`: `0 v = 0`, `c 0 = 0` and `(-1) v = -v`. -/
@[book "prop:scalar-rules"]
theorem scalar_rules (c : ℝ) (v : V) :
    S.smul 0 v = S.zero ∧ S.smul c S.zero = S.zero ∧ S.smul (-1) v = S.neg v := by
  have h0 : S.smul 0 v = S.zero := by
    apply S.eq_zero_of_add_self
    rw [← S.add_smul, _root_.add_zero]
  refine ⟨h0, ?_, ?_⟩
  · apply S.eq_zero_of_add_self
    rw [← S.smul_add, S.add_zero]
  · apply (S.zero_unique (z := S.zero) S.add_zero).2 v
    calc S.add v (S.smul (-1) v) = S.add (S.smul 1 v) (S.smul (-1) v) := by rw [S.one_smul]
      _ = S.zero := by rw [← S.add_smul, add_neg_cancel, h0]

/-- The eight rules make `V` an additive commutative group. -/
@[reducible]
def toAddCommGroup : AddCommGroup V :=
  letI : Zero V := ⟨S.zero⟩
  letI : Add V := ⟨S.add⟩
  letI : Neg V := ⟨S.neg⟩
  { add_assoc := S.add_assoc
    zero_add := S.zero_add
    add_zero := S.add_zero
    add_comm := S.add_comm
    neg_add_cancel := fun v => by
      change S.add (S.neg v) v = S.zero
      rw [S.add_comm, S.add_neg]
    nsmul := nsmulRec
    zsmul := zsmulRec }

/-- The eight rules make `V` a Mathlib module over `ℝ`, with the same addition and the same
multiples. -/
@[reducible]
def toModule : @Module ℝ V _ S.toAddCommGroup.toAddCommMonoid :=
  letI := S.toAddCommGroup
  { smul := S.smul
    one_smul := S.one_smul
    mul_smul := S.mul_smul
    smul_zero := fun c => (S.scalar_rules c S.zero).2.1
    smul_add := S.smul_add
    add_smul := S.add_smul
    zero_smul := fun v => (S.scalar_rules 0 v).1 }

/-- A Mathlib module over `ℝ` obeys the eight rules. -/
def ofModule (V : Type*) [AddCommGroup V] [Module ℝ V] : RealVectorSpace V where
  add := (· + ·)
  smul := (· • ·)
  zero := 0
  neg := (- ·)
  add_comm := _root_.add_comm
  add_assoc := _root_.add_assoc
  add_zero := _root_.add_zero
  add_neg := add_neg_cancel
  one_smul := _root_.one_smul ℝ
  mul_smul c d v := (smul_smul c d v).symm
  smul_add := _root_.smul_add
  add_smul := _root_.add_smul

/-- The two ways agree: the module of `toModule` has the addition and the multiples of `S`, and
`ofModule` keeps the addition and the multiples of the module. -/
theorem toModule_ofModule :
    (letI := S.toAddCommGroup; letI := S.toModule
      ∀ (c : ℝ) (u v : V), u + v = S.add u v ∧ c • v = S.smul c v) ∧
    ∀ (W : Type*) [AddCommGroup W] [Module ℝ W] (c : ℝ) (u v : W),
      (ofModule W).add u v = u + v ∧ (ofModule W).smul c v = c • v :=
  ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- For each set `S`, the functions from `S` to `ℝ` form a vector space, with the sum
`(f + g)(s) = f(s) + g(s)` and the multiple `(c f)(s) = c f(s)`, taken at each point. -/
@[book "prop:function-space"]
theorem function_space (S : Type*) :
    ∃ T : RealVectorSpace (S → ℝ), ∀ (c : ℝ) (f g : S → ℝ),
      T.add f g = (fun s => f s + g s) ∧ T.smul c f = fun s => c * f s :=
  ⟨ofModule (S → ℝ), fun _ _ _ => ⟨rfl, rfl⟩⟩

end RealVectorSpace

/-! ### Subspaces -/

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable (K) in
/-- A subspace of `V` is a subset `S` of `V` that is itself a vector space under the addition
and the scalar multiples of `V`. In Mathlib terms: `S` is the carrier of a submodule. -/
@[book "def:subspace"]
def IsSubspace (S : Set V) : Prop :=
  ∃ W : Submodule K V, (W : Set V) = S

/-- The subspace test: a subset `S` of `V` is a subspace if and only if it holds `0`, it holds
`u + v` for all `u` and `v` in `S`, and it holds `c v` for each `v` in `S` and each scalar `c`. -/
@[book "thm:subspace-test"]
theorem isSubspace_iff {S : Set V} :
    IsSubspace K S ↔ (0 : V) ∈ S ∧ (∀ u ∈ S, ∀ v ∈ S, u + v ∈ S) ∧
      ∀ (c : K), ∀ v ∈ S, c • v ∈ S := by
  constructor
  · rintro ⟨W, rfl⟩
    exact ⟨W.zero_mem, fun _ hu _ hv => W.add_mem hu hv, fun c _ hv => W.smul_mem c hv⟩
  · rintro ⟨h0, hadd, hsmul⟩
    exact ⟨{ carrier := S
             add_mem' := fun hu hv => hadd _ hu _ hv
             zero_mem' := h0
             smul_mem' := fun c _ hv => hsmul c _ hv }, rfl⟩

/-- Exercise `exr:union-of-two` of the book: a union of two subspaces is a subspace only when one
of them holds the other. -/
theorem union_isSubspace_iff (U W : Submodule K V) :
    IsSubspace K ((U : Set V) ∪ W) ↔ U ≤ W ∨ W ≤ U := by
  constructor
  · intro h
    obtain ⟨-, hadd, -⟩ := isSubspace_iff.mp h
    by_contra hne
    rw [not_or] at hne
    obtain ⟨u, huU, huW⟩ := IsConcreteLE.not_le_iff_exists.mp hne.1
    obtain ⟨w, hwW, hwU⟩ := IsConcreteLE.not_le_iff_exists.mp hne.2
    rcases hadd u (Or.inl huU) w (Or.inr hwW) with hs | hs
    · apply hwU
      simpa using U.sub_mem hs huU
    · apply huW
      simpa using W.sub_mem hs hwW
  · rintro (h | h)
    · exact ⟨W, (Set.union_eq_self_of_subset_left h).symm⟩
    · exact ⟨U, (Set.union_eq_self_of_subset_right h).symm⟩

/-- Exercise `exr:union-of-two` of the book, second part: a vector space is never the union of
two subspaces that are both smaller than the whole space. -/
theorem union_ne_univ (U W : Submodule K V) (hU : U ≠ ⊤) (hW : W ≠ ⊤) :
    (U : Set V) ∪ W ≠ Set.univ := by
  intro h
  have hs : IsSubspace K ((U : Set V) ∪ W) := ⟨⊤, by rw [h, Submodule.top_coe]⟩
  have hall : ∀ x : V, x ∈ U ∨ x ∈ W := fun x => by
    have hx : x ∈ (U : Set V) ∪ W := by rw [h]; exact Set.mem_univ x
    exact hx
  rcases (union_isSubspace_iff U W).mp hs with hle | hle
  · exact hW (eq_top_iff.mpr fun x _ => (hall x).elim (fun hx => hle hx) id)
  · exact hU (eq_top_iff.mpr fun x _ => (hall x).elim id (fun hx => hle hx))

/-! ### Span -/

variable (K) in
/-- The span of the vectors `w_1, ..., w_k` of `V` is the set of their linear combinations
`c_1 w_1 + ... + c_k w_k`. -/
@[book "def:span-subspace"]
def spanOf {ι : Type*} [Fintype ι] (w : ι → V) : Set V :=
  {v | ∃ c : ι → K, ∑ i, c i • w i = v}

/-- The span of the book is the Mathlib span of the set of the vectors. -/
theorem spanOf_eq_span {ι : Type*} [Fintype ι] (w : ι → V) :
    spanOf K w = Submodule.span K (Set.range w) := by
  ext v
  exact (Submodule.mem_span_range_iff_exists_fun K).symm

/-- The span of `w_1, ..., w_k` is a subspace that holds each `w_i`, and it lies inside each
subspace that holds each `w_i`. It is the smallest subspace that holds the vectors. -/
@[book "thm:span-smallest"]
theorem span_smallest {ι : Type*} (w : ι → V) :
    (∀ i, w i ∈ Submodule.span K (Set.range w)) ∧
      ∀ W : Submodule K V, (∀ i, w i ∈ W) → Submodule.span K (Set.range w) ≤ W :=
  ⟨fun i => Submodule.subset_span ⟨i, rfl⟩,
    fun _ hW => Submodule.span_le.mpr (Set.range_subset_iff.mpr hW)⟩

/-! ### The column space and the null space -/

variable {m n : ℕ}

/-- The column space of an `m × n` matrix `A` is the span of its columns in `K^m`. -/
@[book "def:column-space"]
def columnSpace (A : Matrix (Fin m) (Fin n) K) : Submodule K (Fin m → K) :=
  Submodule.span K (Set.range A.col)

/-- A vector `b` is in the column space of `A` exactly when `A x = b` has a solution, and the
column space is the range of the map of `A`. -/
theorem mem_columnSpace_iff (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    (b ∈ columnSpace A ↔ ∃ x, A *ᵥ x = b) ∧ columnSpace A = LinearMap.range A.mulVecLin := by
  have h : columnSpace A = LinearMap.range A.mulVecLin := (Matrix.range_mulVecLin A).symm
  refine ⟨?_, h⟩
  rw [h]
  simp

/-- The null space of an `m × n` matrix `A` is the set of the solutions `x` of `A x = 0`. -/
@[book "def:null-space"]
def nullSpace (A : Matrix (Fin m) (Fin n) K) : Submodule K (Fin n → K) :=
  LinearMap.ker A.mulVecLin

theorem mem_nullSpace_iff (A : Matrix (Fin m) (Fin n) K) (x : Fin n → K) :
    x ∈ nullSpace A ↔ A *ᵥ x = 0 := by
  simp [nullSpace]

/-- The null space of an `m × n` matrix is a subspace of `K^n`, and its column space is a
subspace of `K^m`. -/
@[book "thm:null-space-subspace"]
theorem nullSpace_columnSpace_isSubspace (A : Matrix (Fin m) (Fin n) K) :
    IsSubspace K {x | A *ᵥ x = 0} ∧ IsSubspace K {b | ∃ x, A *ᵥ x = b} := by
  refine ⟨⟨LinearMap.ker A.mulVecLin, ?_⟩, ⟨LinearMap.range A.mulVecLin, ?_⟩⟩
  · ext x
    simp
  · ext b
    simp

/-! ### Sums and intersections -/

/-- The sum `U + W` of two subspaces is the set of the vectors `u + w` with `u` in `U` and `w` in
`W`. -/
@[book "def:subspace-sum"]
def subspaceSum (U W : Submodule K V) : Set V :=
  {v | ∃ u ∈ U, ∃ w ∈ W, u + w = v}

/-- The sum of the book is the Mathlib supremum `U ⊔ W`. -/
theorem subspaceSum_eq_sup (U W : Submodule K V) : subspaceSum U W = ↑(U ⊔ W) := by
  ext v
  simp [subspaceSum, Submodule.mem_sup]

/-- The sum `U + W` and the intersection `U ∩ W` of two subspaces are subspaces. The sum is the
smallest subspace that holds `U` and `W`, and the intersection is the largest subspace inside
both. -/
@[book "prop:sum-intersection"]
theorem sum_intersection (U W : Submodule K V) :
    IsSubspace K (subspaceSum U W) ∧ IsSubspace K ((U : Set V) ∩ W) ∧
      (∀ X : Submodule K V, U ≤ X → W ≤ X → U ⊔ W ≤ X) ∧
      ∀ X : Submodule K V, X ≤ U → X ≤ W → X ≤ U ⊓ W := by
  exact ⟨⟨U ⊔ W, (subspaceSum_eq_sup U W).symm⟩, ⟨U ⊓ W, rfl⟩, fun _ hU hW => sup_le hU hW,
    fun _ hU hW => le_inf hU hW⟩

/-- The sum `U + W` is direct when each vector of `U + W` is `u + w` with `u` in `U` and `w` in
`W` in one way only. -/
@[book "def:direct-sum-two"]
def IsDirectSum (U W : Submodule K V) : Prop :=
  ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ w₁ ∈ W, ∀ w₂ ∈ W, u₁ + w₁ = u₂ + w₂ → u₁ = u₂ ∧ w₁ = w₂

/-- The sum `U + W` is direct if and only if `U ∩ W = {0}`. Then `V = U ⊕ W` when moreover
`U + W = V`. -/
@[book "thm:direct-sum-criterion"]
theorem isDirectSum_iff (U W : Submodule K V) :
    (IsDirectSum U W ↔ U ⊓ W = ⊥) ∧ (IsCompl U W ↔ U ⊓ W = ⊥ ∧ U ⊔ W = ⊤) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    have := h x hx.1 0 U.zero_mem 0 W.zero_mem x hx.2 (by simp)
    exact this.1
  · intro u₁ hu₁ u₂ hu₂ w₁ hw₁ w₂ hw₂ hsum
    have hx : u₁ - u₂ ∈ U ⊓ W := by
      refine Submodule.mem_inf.mpr ⟨U.sub_mem hu₁ hu₂, ?_⟩
      have : u₁ - u₂ = w₂ - w₁ := by
        rw [sub_eq_sub_iff_add_eq_add, hsum, add_comm]
      rw [this]
      exact W.sub_mem hw₂ hw₁
    rw [h, Submodule.mem_bot, sub_eq_zero] at hx
    subst hx
    exact ⟨rfl, add_left_cancel hsum⟩
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff]

/-! ### Other fields -/

/-- A field is a set `F` with an addition and a multiplication such that both are commutative
and associative, the multiplication distributes over the addition, there are numbers `0` and
`1` with `0 ≠ 1`, `a + 0 = a` and `1 a = a`, each `a` has a negative `-a` with `a + (-a) = 0`,
and each `a ≠ 0` has an inverse `a⁻¹` with `a a⁻¹ = 1`. -/
@[book "def:field"]
def FieldRules (F : Type*) [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F] : Prop :=
  (∀ a b : F, a + b = b + a) ∧ (∀ a b c : F, (a + b) + c = a + (b + c)) ∧
    (∀ a b : F, a * b = b * a) ∧ (∀ a b c : F, (a * b) * c = a * (b * c)) ∧
    (∀ a b c : F, a * (b + c) = a * b + a * c) ∧ (0 : F) ≠ 1 ∧
    (∀ a : F, a + 0 = a) ∧ (∀ a : F, 1 * a = a) ∧ (∀ a : F, a + -a = 0) ∧
    ∀ a : F, a ≠ 0 → a * a⁻¹ = 1

/-- Each Mathlib field obeys the rules of the book. -/
theorem fieldRules_of_field (F : Type*) [Field F] : FieldRules F :=
  ⟨add_comm, add_assoc, mul_comm, mul_assoc, mul_add, zero_ne_one, add_zero, one_mul,
    add_neg_cancel, fun _ ha => mul_inv_cancel₀ ha⟩

/-- The two numbers `0` and `1` with `1 + 1 = 0` form a field. -/
theorem fieldRules_zmod_two : FieldRules (ZMod 2) ∧ (1 : ZMod 2) + 1 = 0 :=
  ⟨fieldRules_of_field _, rfl⟩

/-- The parity check matrix of the Hamming code. Column `j` is the number `j + 1` in base two,
with the lowest digit in the first row. -/
def hammingCheck : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j => if (j.val + 1).testBit i.val then 1 else 0

/-- The Hamming code puts four data bits at the places 3, 5, 6, 7 of a word `c`, sets the check
bits at the places 1, 2, 4, sends `c`, computes the syndrome `H r` of the received word `r`,
changes the bit whose place is the syndrome read in base two, and returns the bits at the places
3, 5, 6, 7.

In Lean: the code is the null space of the parity check matrix `H`, so it is a subspace of
`(ZMod 2)^7`. If a code word `c` has one error, at place `j`, then its syndrome `H (c + e_j)` is
the column `j` of `H`. The seven columns differ and none is zero, so the syndrome names the place
of the error.

Partial: The steps that place the data bits, compute the check bits and read the data bits back
are not written as functions, and the run of the algorithm is not shown to return the data
bits. The syndrome step, which finds the place of one error, is proved. -/
@[book "alg:hamming"]
theorem hamming_syndrome :
    IsSubspace (ZMod 2) {c : Fin 7 → ZMod 2 | hammingCheck *ᵥ c = 0} ∧
      (∀ c : Fin 7 → ZMod 2, hammingCheck *ᵥ c = 0 →
        ∀ j, hammingCheck *ᵥ (c + Pi.single j 1) = hammingCheck.col j) ∧
      Function.Injective hammingCheck.col ∧ ∀ j, hammingCheck.col j ≠ 0 := by
  refine ⟨(nullSpace_columnSpace_isSubspace hammingCheck).1, fun c hc j => ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_add, hc, zero_add, Matrix.mulVec_single_one]
  · decide
  · decide

end Math3.A1
