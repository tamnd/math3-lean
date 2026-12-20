/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UniformSpace.Pi
import Math3.G1.Ch09Tychonoff

/-!
# G1 Chapter 10: Metrization

The statements of Chapter 10 of G1 Topology. A metrizable space of the book is a space with
`MetrizableSpace X` in Mathlib, a locally finite family is a family with `LocallyFinite`, and a
paracompact space is a space with `ParacompactSpace X`. A regular space of the book is
`IsRegularBook X` of Chapter 6, and a normal space is `IsNormalBook X`.

These statements are not stated here: the embedding lemma `lem:metz-embedding`, the products
with an uncountable index `prop:metz-uncountable-product`, the σ-locally finite basis of a
metric space `prop:metz-metric-basis`, the theorems of Nagata and Smirnov `thm:metz-nagata-smirnov`
and of Bing `thm:metz-bing`, and the long line `prop:metz-long-line`.
-/

universe u

namespace Math3.G1

open Set Topology TopologicalSpace
open scoped BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X]

/-! ### Metrizable spaces -/

/-- A space is metrizable when there is a metric `m` on `X` whose open sets are the open sets of
the topology `t` of `X`. -/
@[book "def:metz-metrizable"]
def IsMetrizableBook (X : Type*) [t : TopologicalSpace X] : Prop :=
  ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t

/-- The metrizable spaces of the book are the spaces with `MetrizableSpace X` in Mathlib. -/
theorem isMetrizableBook_iff : IsMetrizableBook X ↔ MetrizableSpace X := by
  constructor
  · rintro ⟨m, rfl⟩
    infer_instance
  · intro _
    exact ⟨metrizableSpaceMetric X, rfl⟩

/-- A metrizable space is Hausdorff, normal and first countable. For a metrizable space these
three properties are equivalent: second countable, separable and Lindelöf. -/
@[book "prop:metz-necessary"]
theorem necessary [MetrizableSpace X] :
    T2Space X ∧ IsNormalBook X ∧ FirstCountableTopology X ∧
      (SecondCountableTopology X ↔ SeparableSpace X) ∧
      (SecondCountableTopology X ↔ LindelofSpace X) := by
  let _ := metrizableSpaceMetric X
  exact ⟨inferInstance, isNormalBook_iff.mpr ⟨inferInstance, inferInstance⟩, inferInstance,
    ⟨fun _ => inferInstance, fun _ => inferInstance⟩,
    ⟨fun _ => inferInstance, fun _ => inferInstance⟩⟩

/-! ### The metrization theorem of Urysohn -/

/-- **The metrization theorem of Urysohn.** A regular second countable space `X` embeds in a
metric space, and so it is metrizable. Here the metric space is `ℓ^∞ = ℕ →ᵇ ℝ`. The embedding
in the cube `[0, 1]^ℕ` of the book is not stated. -/
@[book "thm:metz-urysohn"]
theorem urysohn_metrization (hX : IsRegularBook X) [SecondCountableTopology X] :
    (∃ f : X → ℕ →ᵇ ℝ, IsEmbedding f) ∧ MetrizableSpace X := by
  obtain ⟨_, _⟩ := isRegularBook_iff.mp hX
  have : T3Space X := ⟨⟩
  exact ⟨exists_embedding_l_infty X, inferInstance⟩

/-- A regular space is second countable exactly when it is metrizable and separable. The third
property of the book, an embedding in `[0, 1]^ℕ`, is not stated. -/
@[book "cor:metz-separable"]
theorem secondCountable_iff (hX : IsRegularBook X) :
    SecondCountableTopology X ↔ MetrizableSpace X ∧ SeparableSpace X := by
  obtain ⟨_, _⟩ := isRegularBook_iff.mp hX
  have : T3Space X := ⟨⟩
  refine ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ => ?_⟩
  let _ := metrizableSpaceMetric X
  infer_instance

/-- A countable product of metrizable spaces is metrizable. The metric `D` of the book is not
stated here. In Mathlib it is `PiCountable.dist`. -/
@[book "thm:metz-countable-product"]
theorem countable_product {ι : Type*} [Countable ι] {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, MetrizableSpace (Y i)] : MetrizableSpace (∀ i, Y i) := by
  let _ := fun i => metrizableSpaceMetric (Y i)
  infer_instance

/-! ### Locally finite families and paracompact spaces -/

/-- A family `A` of sets is locally finite when each point has a neighbourhood `N` that meets
`A i` for only finitely many `i`. -/
@[book "def:metz-locally-finite"]
def IsLocallyFiniteBook {ι : Type*} (A : ι → Set X) : Prop :=
  ∀ x, ∃ N ∈ 𝓝 x, {i | (A i ∩ N).Nonempty}.Finite

/-- The locally finite families of the book are the families with `LocallyFinite` in Mathlib. -/
theorem isLocallyFiniteBook_iff {ι : Type*} (A : ι → Set X) :
    IsLocallyFiniteBook A ↔ LocallyFinite A :=
  Iff.rfl

/-- For a locally finite family `A`, the family of the closures is locally finite, and the closure
of the union is the union of the closures. So a union of a locally finite family of closed sets is
closed. -/
@[book "lem:metz-closure-union"]
theorem closure_union {ι : Type*} {A : ι → Set X} (h : IsLocallyFiniteBook A) :
    IsLocallyFiniteBook (fun i => closure (A i)) ∧ closure (⋃ i, A i) = ⋃ i, closure (A i) ∧
      ((∀ i, IsClosed (A i)) → IsClosed (⋃ i, A i)) :=
  ⟨LocallyFinite.closure h, LocallyFinite.closure_iUnion h,
    fun hc => LocallyFinite.isClosed_iUnion h hc⟩

omit [TopologicalSpace X] in
/-- A family `V` of sets is a refinement of the cover `U` when `V` covers `X` and each set `V k`
lies in some set `U i`. -/
@[book "def:metz-refinement"]
def IsRefinementBook {ι κ : Type*} (V : κ → Set X) (U : ι → Set X) : Prop :=
  ⋃ k, V k = univ ∧ ∀ k, ∃ i, V k ⊆ U i

/-- An open refinement is a refinement whose sets are open. -/
@[book "def:metz-refinement"]
def IsOpenRefinementBook {ι κ : Type*} (V : κ → Set X) (U : ι → Set X) : Prop :=
  (∀ k, IsOpen (V k)) ∧ IsRefinementBook V U

/-- A space is paracompact when each open cover has a locally finite open refinement. The index
types are in the universe of `X`. -/
@[book "def:metz-paracompact"]
def IsParacompactBook (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → ⋃ i, U i = univ →
    ∃ (κ : Type u) (V : κ → Set X), IsOpenRefinementBook V U ∧ IsLocallyFiniteBook V

/-- The paracompact spaces of the book are the spaces with `ParacompactSpace X` in Mathlib. -/
theorem isParacompactBook_iff (X : Type u) [TopologicalSpace X] :
    IsParacompactBook X ↔ ParacompactSpace X := by
  constructor
  · intro h
    refine ⟨fun α s hs hu => ?_⟩
    obtain ⟨β, t, ⟨ht, hcov, hsub⟩, hlf⟩ := h α s hs hu
    exact ⟨β, t, ht, hcov, hlf, hsub⟩
  · intro h ι U hU hcov
    obtain ⟨β, t, ht, htc, hlf, hsub⟩ := h.locallyFinite_refinement ι U hU hcov
    exact ⟨β, t, ⟨ht, htc, hsub⟩, hlf⟩

/-- **The theorem of Dieudonné.** A paracompact Hausdorff space is normal. -/
@[book "thm:metz-paracompact-normal"]
theorem paracompact_normal [T2Space X] [ParacompactSpace X] : IsNormalBook X :=
  isNormalBook_iff.mpr ⟨inferInstance, inferInstance⟩

/-- An open cover `U` of a paracompact Hausdorff space has a partition of unity `φ` dominated by
`U`: the functions `φ i` are continuous with values in `[0, 1]`, their supports are a locally
finite family, the sum of the values at each point is `1`, and the support of `φ i` lies in
`U i`. -/
@[book "thm:metz-partition"]
theorem partition [T2Space X] [ParacompactSpace X] {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    ∃ φ : ι → X → ℝ, (∀ i, Continuous (φ i)) ∧ (∀ i x, φ i x ∈ Icc (0 : ℝ) 1) ∧
      IsLocallyFiniteBook (fun i => supportBook (φ i)) ∧ (∀ x, ∑ᶠ i, φ i x = 1) ∧
      ∀ i, supportBook (φ i) ⊆ U i := by
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU hcov.ge
  exact ⟨fun i => ⇑(f i), fun i => (f i).continuous, fun i x => ⟨f.nonneg i x, f.le_one i x⟩,
    f.locallyFinite_tsupport, fun x => f.sum_eq_one (mem_univ x), fun i => hf i⟩

/-- **The theorem of Stone.** Each metrizable space is paracompact. -/
@[book "thm:metz-stone"]
theorem stone [MetrizableSpace X] : ParacompactSpace X := by
  let _ := metrizableSpaceMetric X
  infer_instance

/-- A family `A` is σ-locally finite when it is the union of countably many locally finite
families. Here the label `c i` gives the family of `A i`. -/
@[book "def:metz-sigma-locally-finite"]
def IsSigmaLocallyFiniteBook {ι : Type*} (A : ι → Set X) : Prop :=
  ∃ c : ι → ℕ, ∀ n, IsLocallyFiniteBook (fun i : {i // c i = n} => A i)

/-- A space is locally metrizable when each point has an open neighbourhood that is metrizable as
a subspace. -/
@[book "def:metz-locally-metrizable"]
def IsLocallyMetrizableBook (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsMetrizableBook U

/-- **The theorem of Smirnov**, one direction. A metrizable space is Hausdorff, paracompact and
locally metrizable. The converse, that a paracompact Hausdorff space that is locally metrizable is
metrizable, is not stated. -/
@[book "thm:metz-smirnov"]
theorem smirnov_of_metrizable [MetrizableSpace X] :
    T2Space X ∧ ParacompactSpace X ∧ IsLocallyMetrizableBook X :=
  ⟨inferInstance, stone, fun x =>
    ⟨univ, isOpen_univ, mem_univ x, isMetrizableBook_iff.mpr inferInstance⟩⟩

end Math3.G1
