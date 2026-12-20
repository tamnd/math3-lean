/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma
import Math3.G1.Ch06CountabilitySeparation

/-!
# G1 Chapter 7: Urysohn and Tietze

The statements of Chapter 7 of G1 Topology. A normal space of the book is `T₁`. The lemma of
Urysohn, the extension theorem of Tietze, the shrinking lemma and the partitions of unity do not
use the `T₁` axiom, so here they ask only for `NormalSpace X`. A completely regular space of the
book is `T1Space X ∧ CompletelyRegularSpace X`.

These statements are not stated here: the lemma `lem:ury-family` that makes a continuous function
from a family of open sets, the embedding of a compact manifold `thm:ury-manifold-embedding`, and
the embedding in a cube `thm:ury-cube-embedding`.
-/

universe u

namespace Math3.G1

open Set Topology

variable {X : Type*} [TopologicalSpace X]

/-! ### The lemma of Urysohn -/

/-- **Urysohn's lemma.** Two disjoint closed sets `A` and `B` of a normal space have a continuous
function `f : X → [0, 1]` with `f = 0` on `A` and `f = 1` on `B`. -/
@[book "thm:ury-urysohn"]
theorem urysohn [NormalSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ A, f x = 0) ∧
      ∀ x ∈ B, f x = 1 := by
  obtain ⟨f, h0, h1, hI⟩ := exists_continuous_zero_one_of_isClosed hA hB hd
  exact ⟨f, f.continuous, hI, fun x hx => h0 hx, fun x hx => h1 hx⟩

/-- A `T₁` space in which each two disjoint closed sets have a separating function to `[0, 1]` is
normal. -/
@[book "prop:ury-converse"]
theorem urysohn_converse [T1Space X]
    (h : ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
      ∃ f : X → ℝ, Continuous f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ A, f x = 0) ∧
        ∀ x ∈ B, f x = 1) :
    IsNormalBook X := by
  refine ⟨inferInstance, fun A B hA hB hd => ?_⟩
  obtain ⟨f, hf, -, h0, h1⟩ := h A B hA hB hd
  refine ⟨f ⁻¹' Iio (1 / 2), f ⁻¹' Ioi (1 / 2), isOpen_Iio.preimage hf,
    isOpen_Ioi.preimage hf, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · change f x < 1 / 2
    rw [h0 x hx]
    norm_num
  · change 1 / 2 < f x
    rw [h1 x hx]
    norm_num
  · exact disjoint_left.mpr fun x (a : f x < 1 / 2) (b : 1 / 2 < f x) => lt_asymm a b

/-! ### The extension theorem of Tietze -/

/-- **Tietze's extension theorem.** A continuous function `f : A → [-1, 1]` on a closed set `A`
of a normal space extends to a continuous function `F : X → [-1, 1]`. -/
@[book "thm:ury-tietze"]
theorem tietze [NormalSpace X] {A : Set X} (hA : IsClosed A) (f : C(A, ℝ))
    (hf : ∀ x, f x ∈ Icc (-1 : ℝ) 1) :
    ∃ F : C(X, ℝ), (∀ x, F x ∈ Icc (-1 : ℝ) 1) ∧ ∀ x : A, F x = f x := by
  obtain ⟨g, hg, hgf⟩ :=
    ContinuousMap.exists_restrict_eq_forall_mem_of_closed f hf ⟨0, by norm_num, by norm_num⟩ hA
  exact ⟨g, hg, fun x => DFunLike.congr_fun hgf x⟩

/-- A continuous real function on a closed set `A` of a normal space extends to a continuous real
function on `X`. -/
@[book "thm:ury-tietze-unbounded"]
theorem tietze_unbounded [NormalSpace X] {A : Set X} (hA : IsClosed A) (f : C(A, ℝ)) :
    ∃ F : C(X, ℝ), ∀ x : A, F x = f x := by
  obtain ⟨g, -, hgf⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed f (t := univ)
    (fun _ => mem_univ _) univ_nonempty hA
  exact ⟨g, fun x => DFunLike.congr_fun hgf x⟩

/-- A continuous function `f : A → (-1, 1)` on a closed set `A` of a normal space extends to a
continuous function `F : X → (-1, 1)`. -/
@[book "thm:ury-tietze-unbounded"]
theorem tietze_unbounded_Ioo [NormalSpace X] {A : Set X} (hA : IsClosed A) (f : C(A, ℝ))
    (hf : ∀ x, f x ∈ Ioo (-1 : ℝ) 1) :
    ∃ F : C(X, ℝ), (∀ x, F x ∈ Ioo (-1 : ℝ) 1) ∧ ∀ x : A, F x = f x := by
  obtain ⟨g, hg, hgf⟩ :=
    ContinuousMap.exists_restrict_eq_forall_mem_of_closed f hf ⟨0, by norm_num, by norm_num⟩ hA
  exact ⟨g, hg, fun x => DFunLike.congr_fun hgf x⟩

/-! ### Partitions of unity -/

/-- The support of a function `f : X → ℝ` is the closure of the set where `f` is not zero. -/
@[book "def:ury-support"]
def supportBook (f : X → ℝ) : Set X :=
  closure {x | f x ≠ 0}

/-- The support of the book is `tsupport` of Mathlib. -/
theorem supportBook_eq_tsupport (f : X → ℝ) : supportBook f = tsupport f :=
  rfl

/-- A partition of unity on `X` is a finite family of continuous functions `φ i : X → [0, 1]`
with sum `1` at each point. -/
@[book "def:ury-partition-of-unity"]
def IsPartitionOfUnityBook {n : ℕ} (φ : Fin n → X → ℝ) : Prop :=
  (∀ i, Continuous (φ i)) ∧ (∀ i x, φ i x ∈ Icc (0 : ℝ) 1) ∧ ∀ x, ∑ i, φ i x = 1

/-- A family `φ` is dominated by a cover `U` when the support of `φ i` is a subset of `U i` for
each `i`. -/
@[book "def:ury-partition-of-unity"]
def IsDominatedBook {n : ℕ} (φ : Fin n → X → ℝ) (U : Fin n → Set X) : Prop :=
  ∀ i, supportBook (φ i) ⊆ U i

/-- **The shrinking lemma.** A finite open cover `U` of a normal space has an open cover `V` with
`closure (V i) ⊆ U i` for each `i`. -/
@[book "lem:ury-shrinking"]
theorem shrinking [NormalSpace X] {n : ℕ} (U : Fin n → Set X) (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = univ) :
    ∃ V : Fin n → Set X, (∀ i, IsOpen (V i)) ∧ ⋃ i, V i = univ ∧ ∀ i, closure (V i) ⊆ U i := by
  obtain ⟨V, hV, ho, hc⟩ := exists_iUnion_eq_closure_subset hU (fun _ => toFinite _) hcov
  exact ⟨V, ho, hV, hc⟩

/-- A finite open cover of a normal space has a partition of unity dominated by it. -/
@[book "thm:ury-partition"]
theorem partition_of_unity [NormalSpace X] {n : ℕ} (U : Fin n → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    ∃ φ : Fin n → X → ℝ, IsPartitionOfUnityBook φ ∧ IsDominatedBook φ U := by
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ U hU
    (locallyFinite_of_finite U) hcov.ge
  refine ⟨fun i => ⇑(f i), ⟨fun i => (f i).continuous, fun i x => ⟨f.nonneg i x, f.le_one i x⟩,
    fun x => ?_⟩, fun i => hf i⟩
  rw [← finsum_eq_sum_of_fintype]
  exact f.sum_eq_one (mem_univ x)

/-! ### Manifolds -/

/-- A topological manifold of dimension `n` is a Hausdorff second countable space in which each
point has an open neighbourhood `U` with an open embedding `h : U → ℝⁿ`. An open embedding is a
homeomorphism onto an open set. -/
@[book "def:ury-manifold"]
def IsTopManifoldBook (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧
    ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ h : U → EuclideanSpace ℝ (Fin n), IsOpenEmbedding h

/-! ### Completely regular spaces -/

/-- A `T₁` space `X` is completely regular when for each closed set `F` and each point `x ∉ F`
there is a continuous `f : X → [0, 1]` with `f x = 0` and `f = 1` on `F`. -/
@[book "def:ury-completely-regular"]
def IsCompletelyRegularBook (X : Type*) [TopologicalSpace X] : Prop :=
  T1Space X ∧ ∀ (x : X) (F : Set X), IsClosed F → x ∉ F →
    ∃ f : X → ℝ, Continuous f ∧ (∀ y, f y ∈ Icc (0 : ℝ) 1) ∧ f x = 0 ∧ ∀ y ∈ F, f y = 1

/-- A completely regular space of the book is a `T₁` space with `CompletelyRegularSpace`. -/
theorem isCompletelyRegularBook_iff :
    IsCompletelyRegularBook X ↔ T1Space X ∧ CompletelyRegularSpace X := by
  refine and_congr_right fun _ => ⟨fun h => ⟨fun x K hK hx => ?_⟩, fun h x F hF hx => ?_⟩
  · obtain ⟨f, hf, hI, h0, h1⟩ := h x K hK hx
    exact ⟨fun y => ⟨f y, hI y⟩, hf.subtype_mk hI, Subtype.ext h0,
      fun y hy => Subtype.ext (h1 y hy)⟩
  · obtain ⟨f, hf, h0, h1⟩ := h.completely_regular x F hF hx
    exact ⟨fun y => (f y : ℝ), continuous_subtype_val.comp hf, fun y => (f y).2,
      congrArg Subtype.val h0, fun y hy => congrArg Subtype.val (h1 hy)⟩

/-- 1. A normal space is completely regular. 2. A completely regular space is regular.
3. A subspace of a completely regular space is completely regular, and a product of completely
regular spaces is completely regular. -/
@[book "prop:ury-hierarchy"]
theorem hierarchy :
    (∀ (X : Type u) [TopologicalSpace X], IsNormalBook X → IsCompletelyRegularBook X) ∧
    (∀ (X : Type u) [TopologicalSpace X], IsCompletelyRegularBook X → IsRegularBook X) ∧
    (∀ (X : Type u) [TopologicalSpace X] (S : Set X),
      IsCompletelyRegularBook X → IsCompletelyRegularBook S) ∧
    ∀ (ι : Type u) (X : ι → Type u) [∀ i, TopologicalSpace (X i)],
      (∀ i, IsCompletelyRegularBook (X i)) → IsCompletelyRegularBook (∀ i, X i) := by
  refine ⟨fun X _ h => ?_, fun X _ h => ?_, fun X _ S h => ?_, fun ι X _ h => ?_⟩
  · obtain ⟨h1, h2⟩ := isNormalBook_iff.mp h
    exact isCompletelyRegularBook_iff.mpr ⟨h1, inferInstance⟩
  · obtain ⟨h1, h2⟩ := isCompletelyRegularBook_iff.mp h
    exact isRegularBook_iff.mpr ⟨h1, inferInstance⟩
  · obtain ⟨h1, h2⟩ := isCompletelyRegularBook_iff.mp h
    exact isCompletelyRegularBook_iff.mpr ⟨inferInstance, inferInstance⟩
  · have h1 : ∀ i, T1Space (X i) := fun i => (isCompletelyRegularBook_iff.mp (h i)).1
    have h2 : ∀ i, CompletelyRegularSpace (X i) := fun i =>
      (isCompletelyRegularBook_iff.mp (h i)).2
    exact isCompletelyRegularBook_iff.mpr ⟨inferInstance, inferInstance⟩

end Math3.G1
