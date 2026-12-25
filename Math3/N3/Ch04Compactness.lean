/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Sequences
import Math3.Core

/-!
# N3 Chapter 4: Compactness

The statements of Chapter 4 of N3 Real Analysis. A compact set is `IsCompact`, a sequentially
compact set is `IsSeqCompact` and a totally bounded set is `TotallyBounded`. The Cantor set is
`cantorSet`.

These statements are not stated here:

* `prop:cpt-greedy-net`, which is about the output of an algorithm;
* `prop:cpt-l2-ball` and `prop:cpt-hilbert-cube`, on compact sets of `ℓ^2`;
* `thm:cpt-countable-product`, on the product metric of a sequence of metric spaces;
* `thm:cpt-cantor-set`, on the isolated points and the cardinality of the Cantor set.
-/

universe u

namespace Math3.N3

open Filter Topology Metric Set

variable {X : Type u} [MetricSpace X]

/-! ### Compact sets -/

/-- Let `A ⊆ X`. A family `(U_i)` of open sets of `X` is an open cover of `A` when
`A ⊆ ⋃ U_i`. A subcover is a subfamily that is still an open cover of `A`. -/
@[book "def:cpt-open-cover"]
def IsOpenCover {ι : Type*} (A : Set X) (U : ι → Set X) : Prop :=
  (∀ i, IsOpen (U i)) ∧ A ⊆ ⋃ i, U i

/-- A set `K ⊆ X` is compact when each open cover of `K` has a finite subcover.

In Lean: by `isCompactSet_iff`, this is `IsCompact K`. -/
@[book "def:cpt-compact"]
def IsCompactSet (K : Set X) : Prop :=
  ∀ (ι : Type u) (U : ι → Set X), IsOpenCover K U → ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i

/-- The compact sets of the book are the compact sets of Mathlib. -/
theorem isCompactSet_iff (K : Set X) : IsCompactSet K ↔ IsCompact K := by
  rw [isCompact_iff_finite_subcover]
  exact ⟨fun h ι U hU hK => h ι U ⟨hU, hK⟩, fun h ι U hU => h U hU.1 hU.2⟩

/-- Each compact set `K` of a metric space `X` is closed and bounded. -/
@[book "prop:cpt-closed-bounded"]
theorem closed_bounded {K : Set X} (hK : IsCompact K) : IsClosed K ∧ Bornology.IsBounded K :=
  ⟨hK.isClosed, hK.isBounded⟩

/-- Let `K` be a compact set of `X`, and let `F ⊆ K` be a closed set of `X`. Then `F` is
compact. -/
@[book "prop:cpt-closed-subset"]
theorem closed_subset {K F : Set X} (hK : IsCompact K) (hF : IsClosed F) (hFK : F ⊆ K) :
    IsCompact F :=
  hK.of_isClosed_subset hF hFK

/-- A set `K ⊆ X` is a compact set of `X` exactly when the metric space `K` is compact. -/
@[book "prop:cpt-intrinsic"]
theorem intrinsic (K : Set X) : IsCompact K ↔ CompactSpace K :=
  isCompact_iff_compactSpace

/-! ### Sequential compactness -/

/-- A set `K ⊆ X` is sequentially compact when each sequence of points of `K` has a subsequence
that converges to a point of `K`.

In Lean: by `isSeqCompactSet_iff`, this is `IsSeqCompact K`. -/
@[book "def:cpt-sequentially-compact"]
def IsSeqCompactSet (K : Set X) : Prop :=
  ∀ x : ℕ → X, (∀ n, x n ∈ K) → ∃ a ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)

/-- The sequentially compact sets of the book are those of Mathlib. -/
theorem isSeqCompactSet_iff (K : Set X) : IsSeqCompactSet K ↔ IsSeqCompact K :=
  ⟨fun h _ hx => h _ hx, fun h _ hx => h hx⟩

/-- Each closed bounded subset `K` of `ℝ^m`, with any of the metrics `d_1`, `d_2` and `d_∞`, is
sequentially compact. -/
@[book "prop:cpt-rm-sequential"]
theorem rm_sequential (m : ℕ) :
    (∀ K : Set (PiLp 1 fun _ : Fin m => ℝ), IsClosed K → Bornology.IsBounded K →
      IsSeqCompact K) ∧
    (∀ K : Set (EuclideanSpace ℝ (Fin m)), IsClosed K → Bornology.IsBounded K →
      IsSeqCompact K) ∧
    ∀ K : Set (Fin m → ℝ), IsClosed K → Bornology.IsBounded K → IsSeqCompact K :=
  ⟨fun _ hc hb => (isCompact_of_isClosed_isBounded hc hb).isSeqCompact,
    fun _ hc hb => (isCompact_of_isClosed_isBounded hc hb).isSeqCompact,
    fun _ hc hb => (isCompact_of_isClosed_isBounded hc hb).isSeqCompact⟩

/-- Each sequentially compact set `K` of a metric space `X` is closed and bounded. -/
@[book "prop:cpt-sequential-closed-bounded"]
theorem sequential_closed_bounded {K : Set X} (hK : IsSeqCompact K) :
    IsClosed K ∧ Bornology.IsBounded K :=
  closed_bounded hK.isCompact

/-- Let `(x_n)` be a sequence in `X` and let `a ∈ X`. Some subsequence of `(x_n)` converges to `a`
exactly when each ball `B(a, r)` contains `x_n` for infinitely many indices `n`. -/
@[book "lem:cpt-cluster"]
theorem cluster (x : ℕ → X) (a : X) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)) ↔
      ∀ r > 0, {n | x n ∈ ball a r}.Infinite := by
  constructor
  · rintro ⟨φ, hφ, h⟩ r hr
    rw [← Nat.frequently_atTop_iff_infinite]
    exact hφ.tendsto_atTop.frequently (h.eventually (ball_mem_nhds a hr)).frequently
  · intro h
    have hc : MapClusterPt a atTop x := by
      rw [mapClusterPt_iff_frequently]
      intro s hs
      obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
      exact (Nat.frequently_atTop_iff_infinite.mpr (h r hr)).mono fun n hn => hrs hn
    exact hc.tendsto_subseq

/-- Each sequentially compact metric space is complete. In particular, each sequentially compact
set of a metric space is complete with the subspace metric. -/
@[book "prop:cpt-sequential-complete"]
theorem sequential_complete :
    (IsSeqCompact (univ : Set X) → CompleteSpace X) ∧
    ∀ K : Set X, IsSeqCompact K → CompleteSpace K := by
  refine ⟨fun h => ?_, fun K h => ?_⟩
  · have : CompactSpace X := isCompact_univ_iff.mp h.isCompact
    infer_instance
  · have : CompactSpace K := isCompact_iff_compactSpace.mp h.isCompact
    infer_instance

/-! ### Totally bounded sets -/

/-- Let `A ⊆ X` and `ε > 0`. A set `S ⊆ X` is an `ε`-net of `A` when each point of `A` lies at
distance less than `ε` from some point of `S`, so `A ⊆ ⋃_{s ∈ S} B(s, ε)`. -/
@[book "def:cpt-epsilon-net"]
def IsEpsNet (A : Set X) (ε : ℝ) (S : Set X) : Prop :=
  A ⊆ ⋃ s ∈ S, ball s ε

/-- A set `A` is totally bounded when for each `ε > 0` it has a finite `ε`-net.

In Lean: by `isTotallyBounded_iff`, this is `TotallyBounded A`. -/
@[book "def:cpt-totally-bounded"]
def IsTotallyBounded (A : Set X) : Prop :=
  ∀ ε > 0, ∃ S : Set X, S.Finite ∧ IsEpsNet A ε S

/-- The totally bounded sets of the book are those of Mathlib. -/
theorem isTotallyBounded_iff (A : Set X) : IsTotallyBounded A ↔ TotallyBounded A :=
  Metric.totallyBounded_iff.symm

/-- If `A` has a finite `ε`-net with `n` points, then `A` has a `2ε`-net with at most `n` points,
all of them points of `A`. So `A` is totally bounded exactly when for each `ε > 0` it has a
finite `ε`-net that consists of points of `A`. -/
@[book "prop:cpt-net-inside"]
theorem net_inside (A : Set X) :
    (∀ (ε : ℝ) (S : Finset X), IsEpsNet A ε S →
      ∃ T : Finset X, ↑T ⊆ A ∧ T.card ≤ S.card ∧ IsEpsNet A (2 * ε) T) ∧
    (TotallyBounded A ↔ ∀ ε > 0, ∃ S ⊆ A, S.Finite ∧ IsEpsNet A ε S) := by
  classical
  have key : ∀ (ε : ℝ) (S : Finset X), IsEpsNet A ε S →
      ∃ T : Finset X, ↑T ⊆ A ∧ T.card ≤ S.card ∧ IsEpsNet A (2 * ε) T := by
    intro ε S hS
    let f : X → X := fun s => if h : (ball s ε ∩ A).Nonempty then h.some else s
    refine ⟨(S.filter fun s => (ball s ε ∩ A).Nonempty).image f, ?_, ?_, ?_⟩
    · intro y hy
      simp only [Finset.coe_image, Finset.coe_filter, mem_image, mem_ofPred_eq] at hy
      obtain ⟨s, ⟨-, hs⟩, rfl⟩ := hy
      simp only [f, hs, ↓reduceDIte]
      exact hs.some_mem.2
    · exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp (hS hx)
      have hne : (ball s ε ∩ A).Nonempty := ⟨x, hxs, hx⟩
      refine mem_iUnion₂.mpr ⟨f s, ?_, ?_⟩
      · exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hs, hne⟩)
      · simp only [f, hne, ↓reduceDIte]
        have h1 : dist x s < ε := hxs
        have h2 : dist hne.some s < ε := hne.some_mem.1
        rw [mem_ball]
        linarith [dist_triangle_right x hne.some s]
  refine ⟨key, ⟨fun h ε hε => ?_, fun h => ?_⟩⟩
  · obtain ⟨S, hS, hnet⟩ := Metric.totallyBounded_iff.mp h (ε / 2) (half_pos hε)
    obtain ⟨T, hTA, -, hT⟩ := key (ε / 2) hS.toFinset (by simpa [IsEpsNet] using hnet)
    refine ⟨T, hTA, T.finite_toSet, ?_⟩
    rwa [mul_div_cancel₀ _ two_ne_zero] at hT
  · rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨S, -, hS, hnet⟩ := h ε hε
    exact ⟨S, hS, hnet⟩

/-- Each bounded subset of `ℝ^m`, with any of the metrics `d_1`, `d_2` and `d_∞`, is totally
bounded. -/
@[book "prop:cpt-rm-totally-bounded"]
theorem rm_totally_bounded (m : ℕ) :
    (∀ A : Set (PiLp 1 fun _ : Fin m => ℝ), Bornology.IsBounded A → TotallyBounded A) ∧
    (∀ A : Set (EuclideanSpace ℝ (Fin m)), Bornology.IsBounded A → TotallyBounded A) ∧
    ∀ A : Set (Fin m → ℝ), Bornology.IsBounded A → TotallyBounded A :=
  ⟨fun _ hb => hb.isCompact_closure.totallyBounded.subset subset_closure,
    fun _ hb => hb.isCompact_closure.totallyBounded.subset subset_closure,
    fun _ hb => hb.isCompact_closure.totallyBounded.subset subset_closure⟩

/-! ### Lebesgue numbers and the equivalence theorem -/

/-- Let `(U_i)` be an open cover of a set `K`. A number `δ > 0` is a Lebesgue number of the cover
when for each `x ∈ K` the ball `B(x, δ)` lies inside some `U_i`. -/
@[book "def:cpt-lebesgue-number"]
def IsLebesgueNumber {ι : Type*} (K : Set X) (U : ι → Set X) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ x ∈ K, ∃ i, ball x δ ⊆ U i

/-- Let `K` be a sequentially compact set of `X`. Then each open cover of `K` has a Lebesgue
number. -/
@[book "thm:cpt-lebesgue-number"]
theorem lebesgue_number {K : Set X} (hK : IsSeqCompact K) {ι : Type*} (U : ι → Set X)
    (hU : IsOpenCover K U) : ∃ δ, IsLebesgueNumber K U δ := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric hK.isCompact hU.1 hU.2
  exact ⟨δ, hδ, h⟩

/-- For a subset `K` of a metric space `X`, the following are equivalent.

1. `K` is compact.
2. `K` is sequentially compact.
3. `K` is complete with the subspace metric and totally bounded.

In Lean: `IsComplete K` says that `K` is complete with the subspace metric. -/
@[book "thm:cpt-sequential-equivalence"]
theorem sequential_equivalence (K : Set X) :
    List.TFAE [IsCompact K, IsSeqCompact K, IsComplete K ∧ TotallyBounded K] := by
  tfae_have 1 ↔ 2 := isCompact_iff_isSeqCompact
  tfae_have 1 ↔ 3 := isCompact_iff_totallyBounded_isComplete.trans and_comm
  tfae_finish

/-- In a complete metric space, a set is compact exactly when it is closed and totally bounded. -/
@[book "cor:cpt-closed-totally-bounded"]
theorem closed_totally_bounded [CompleteSpace X] (K : Set X) :
    IsCompact K ↔ IsClosed K ∧ TotallyBounded K := by
  rw [isCompact_iff_totallyBounded_isComplete]
  exact ⟨fun h => ⟨h.2.isClosed, h.1⟩, fun h => ⟨h.2, h.1.isComplete⟩⟩

/-- Each compact metric space `K` is separable. -/
@[book "prop:cpt-separable"]
theorem compact_separable [CompactSpace X] : TopologicalSpace.SeparableSpace X :=
  inferInstance

/-- A subset of `ℝ^m`, with any of the metrics `d_1`, `d_2` and `d_∞`, is compact exactly when it
is closed and bounded. -/
@[book "thm:cpt-heine-borel"]
theorem heine_borel (m : ℕ) :
    (∀ K : Set (PiLp 1 fun _ : Fin m => ℝ), IsCompact K ↔ IsClosed K ∧ Bornology.IsBounded K) ∧
    (∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K ↔ IsClosed K ∧ Bornology.IsBounded K) ∧
    ∀ K : Set (Fin m → ℝ), IsCompact K ↔ IsClosed K ∧ Bornology.IsBounded K :=
  ⟨fun _ => isCompact_iff_isClosed_bounded, fun _ => isCompact_iff_isClosed_bounded,
    fun _ => isCompact_iff_isClosed_bounded⟩

/-- The Hilbert cube is the set of the `x ∈ ℓ^2` with `0 ≤ x_n ≤ 1/n` for each `n ≥ 1`, with the
metric `d_2` of `ℓ^2`.

In Lean: the sequences of `ℓ^2` start at the index `0`, so the condition is
`0 ≤ x n ≤ 1 / (n + 1)`. -/
@[book "def:cpt-hilbert-cube"]
def hilbertCube : Set (lp (fun _ : ℕ => ℝ) 2) :=
  {x | ∀ n : ℕ, 0 ≤ x n ∧ x n ≤ 1 / ((n : ℝ) + 1)}

/-! ### The finite intersection property -/

/-- A family `(F_i)` of sets has the finite intersection property when each finite subfamily has
a nonempty intersection. -/
@[book "def:cpt-fip"]
def HasFIP {ι : Type*} (F : ι → Set X) : Prop :=
  ∀ t : Finset ι, (⋂ i ∈ t, F i).Nonempty

/-- A metric space `X` is compact exactly when each family of closed sets of `X` with the finite
intersection property has a nonempty intersection. -/
@[book "prop:cpt-fip"]
theorem compact_fip :
    CompactSpace X ↔
      ∀ (ι : Type u) (F : ι → Set X), (∀ i, IsClosed (F i)) → HasFIP F → (⋂ i, F i).Nonempty := by
  constructor
  · intro _ ι F hF hfip
    simpa using isCompact_univ.inter_iInter_nonempty F hF fun t => by simpa using hfip t
  · intro h
    rw [← isCompact_univ_iff]
    refine isCompact_of_finite_subfamily_closed fun {ι} t ht hempty => ?_
    by_contra hne
    have hfip : HasFIP t := fun u => by
      by_contra h'
      rw [not_nonempty_iff_eq_empty] at h'
      exact hne ⟨u, by rw [h']; exact disjoint_empty _⟩
    obtain ⟨x, hx⟩ := h ι t ht hfip
    exact hempty.ne_of_mem (mem_univ x) hx rfl

/-- Let `K_1 ⊇ K_2 ⊇ ⋯` be nonempty compact sets of `X`. Then `⋂ K_n` is nonempty and compact. -/
@[book "cor:cpt-nested-compact"]
theorem nested_compact (K : ℕ → Set X) (hanti : Antitone K) (hne : ∀ n, (K n).Nonempty)
    (hK : ∀ n, IsCompact (K n)) : (⋂ n, K n).Nonempty ∧ IsCompact (⋂ n, K n) :=
  ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun n => hanti (Nat.le_succ n)) hne (hK 0) fun n => (hK n).isClosed,
    (hK 0).of_isClosed_subset (isClosed_iInter fun n => (hK n).isClosed) (iInter_subset _ 0)⟩

/-- If `X` and `Y` are compact metric spaces, then `X × Y` is compact for each of the three
product metrics.

In Lean: `X × Y` has the metric `d_∞`.

Partial: Compactness for the metrics `d_1` and `d_2` is left out. These metrics give the same open
sets as `d_∞`, but this fact is not proved here. -/
@[book "prop:cpt-product-two"]
theorem product_two {Y : Type*} [MetricSpace Y] [CompactSpace X] [CompactSpace Y] :
    CompactSpace (X × Y) :=
  inferInstance

/-! ### The Cantor set -/

/-- The Cantor set is the set `C = ⋂_{n ≥ 0} C_n`, where `C_0 = [0, 1]` and `C_{n+1}` is made from
`C_n` by the removal of the open middle third of each of its intervals.

In Lean: `C_n` is `preCantorSet n`, the union of the images of `C_{n-1}` under `x ↦ x / 3` and
`x ↦ (2 + x) / 3`. -/
@[book "def:cpt-cantor-set"]
noncomputable def cantor : Set ℝ :=
  ⋂ n, preCantorSet n

/-- The Cantor set of the book is the Cantor set of Mathlib. -/
theorem cantor_eq : cantor = cantorSet :=
  rfl

/-- 1. For each `n`, the set `C_n` is the union of the `2^n` intervals `I_w`, with `w` a word of
length `n` in the digits 0 and 2, and these intervals are disjoint.
2. A number `x` lies in `C` exactly when `x = ∑ a_k 3^{-k}` with each `a_k ∈ {0, 2}`. For `x ∈ C`
this sequence of digits is unique.

In Lean: part 2. The digits are a sequence `a : ℕ → Fin 3` with no digit `1`, and `Real.ofDigits a`
is the sum of the series.

Partial: Part 1, that `C_n` is the union of the `2^n` disjoint intervals `I_w`, is left out. -/
@[book "prop:cpt-cantor-digits"]
theorem cantor_digits :
    (∀ x : ℝ, x ∈ cantor ↔ ∃ a : ℕ → Fin 3, (∀ k, a k ≠ 1) ∧ Real.ofDigits a = x) ∧
    ∀ a b : ℕ → Fin 3, (∀ k, a k ≠ 1) → (∀ k, b k ≠ 1) → Real.ofDigits a = Real.ofDigits b →
      a = b := by
  refine ⟨fun x => ?_, fun a b ha hb h => ofDigits_zero_two_sequence_unique ha hb h⟩
  rw [cantor_eq, cantorSet_eq_zero_two_ofDigits]
  rfl

end Math3.N3
