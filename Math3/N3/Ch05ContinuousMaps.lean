/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Math3.Core

/-!
# N3 Chapter 5: Continuous Maps

The statements of Chapter 5 of N3 Real Analysis. Continuity at a point is `ContinuousAt`, a
continuous map is `Continuous`, a homeomorphism is `IsHomeomorph` (or a `Homeomorph`), and a
uniformly continuous map is `UniformContinuous`.

These statements are not stated here: `cor:mcont-equivalent-metrics`, which compares the
continuity of one map for two pairs of metrics on the same sets.
-/

universe u

namespace Math3.N3

open Filter Topology Metric Set

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-! ### Continuity -/

/-- A map `f : X → Y` is continuous at `x ∈ X` when for each `ε > 0` there is a `δ > 0` with
`d_Y(f(x'), f(x)) < ε` for all `x'` with `d_X(x', x) < δ`. The map `f` is a continuous map when it
is continuous at each point of `X`.

In Lean: by `continuousAtPt_iff`, this is `ContinuousAt f x`. By `continuous_iff_forall`, a map
that is continuous at each point is `Continuous f`. -/
@[book "def:mcont-continuous"]
def ContinuousAtPt (f : X → Y) (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x', dist x' x < δ → dist (f x') (f x) < ε

/-- Continuity at a point in the book is continuity at a point in Mathlib. -/
theorem continuousAtPt_iff (f : X → Y) (x : X) : ContinuousAtPt f x ↔ ContinuousAt f x :=
  (Metric.continuousAt_iff).symm

/-- A map is continuous exactly when it is continuous at each point. -/
theorem continuous_iff_forall (f : X → Y) : (∀ x, ContinuousAtPt f x) ↔ Continuous f := by
  simp only [continuousAtPt_iff, continuous_iff_continuousAt]

/-- A map `f : X → Y` is continuous at `x ∈ X` exactly when `f(x_n) → f(x)` for each sequence
`(x_n)` of `X` with `x_n → x`. -/
@[book "prop:mcont-sequential"]
theorem sequential (f : X → Y) (x : X) :
    ContinuousAt f x ↔
      ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 (f x)) :=
  tendsto_nhds_iff_seq_tendsto

/-- 1. Let `f : X → Y` be continuous at `x` and let `g : Y → Z` be continuous at `f(x)`. Then
`g ∘ f` is continuous at `x`. So the composition of two continuous maps is continuous.
2. Let `f, g : X → ℝ` be continuous at `x`. Then `f + g`, `f g`, `max(f, g)` and `min(f, g)` are
continuous at `x`, and so is `f / g` when `g` has no zero. -/
@[book "prop:mcont-composition"]
theorem composition {Z : Type*} [MetricSpace Z] :
    (∀ (f : X → Y) (g : Y → Z) (x : X), ContinuousAt f x → ContinuousAt g (f x) →
      ContinuousAt (g ∘ f) x) ∧
    (∀ (f : X → Y) (g : Y → Z), Continuous f → Continuous g → Continuous (g ∘ f)) ∧
    ∀ (f g : X → ℝ) (x : X), ContinuousAt f x → ContinuousAt g x →
      ContinuousAt (f + g) x ∧ ContinuousAt (f * g) x ∧
      ContinuousAt (fun y => max (f y) (g y)) x ∧ ContinuousAt (fun y => min (f y) (g y)) x ∧
      (g x ≠ 0 → ContinuousAt (fun y => f y / g y) x) :=
  ⟨fun _ _ _ hf hg => hg.comp hf, fun _ _ hf hg => hg.comp hf,
    fun _ _ _ hf hg => ⟨hf.add hg, hf.mul hg, hf.max hg, hf.min hg, fun h0 => hf.div hg h0⟩⟩

/-- For a map `f : X → Y` between metric spaces, these are equivalent.

1. The map `f` is continuous.
2. For each open set `V` of `Y`, the preimage `f⁻¹(V)` is open in `X`.
3. For each closed set `F` of `Y`, the preimage `f⁻¹(F)` is closed in `X`. -/
@[book "thm:mcont-open-preimage"]
theorem open_preimage (f : X → Y) :
    List.TFAE [Continuous f, ∀ V : Set Y, IsOpen V → IsOpen (f ⁻¹' V),
      ∀ F : Set Y, IsClosed F → IsClosed (f ⁻¹' F)] := by
  tfae_have 1 ↔ 2 := continuous_def
  tfae_have 1 ↔ 3 := continuous_iff_isClosed
  tfae_finish

/-! ### Homeomorphisms -/

/-- A homeomorphism from `X` to `Y` is a bijection `f : X → Y` such that `f` and its inverse map
are both continuous. Two metric spaces are homeomorphic when there is a homeomorphism from one to
the other.

In Lean: the inverse map is a `g : Y → X` with `g ∘ f = id` and `f ∘ g = id`. By
`isHomeomorphism_iff`, this is `IsHomeomorph f`. -/
@[book "def:mcont-homeomorphism"]
def IsHomeomorphism (f : X → Y) : Prop :=
  ∃ g : Y → X, Function.LeftInverse g f ∧ Function.RightInverse g f ∧ Continuous f ∧ Continuous g

/-- The homeomorphisms of the book are the homeomorphisms of Mathlib. -/
theorem isHomeomorphism_iff (f : X → Y) : IsHomeomorphism f ↔ IsHomeomorph f := by
  rw [isHomeomorph_iff_exists_inverse]
  constructor
  · rintro ⟨g, hl, hr, hf, hg⟩
    exact ⟨hf, g, hl, hr, hg⟩
  · rintro ⟨hf, g, hl, hr, hg⟩
    exact ⟨g, hl, hr, hf, hg⟩

/-- A property of metric spaces is a topological property when each metric space homeomorphic to
a space with the property has the property too.

In Lean: a property is a predicate on the metric spaces in one universe. -/
@[book "def:mcont-topological-property"]
def IsTopologicalProperty (P : ∀ (S : Type u) [MetricSpace S], Prop) : Prop :=
  ∀ (S T : Type u) [MetricSpace S] [MetricSpace T], (S ≃ₜ T) → P S → P T

/-- Let `f : X → Y` be a homeomorphism. Then:

1. a sequence `x_n` converges to `x` exactly when `f(x_n)` converges to `f(x)`;
2. a set `A` is open, or closed, or dense in `X` exactly when `f(A)` is open, or closed, or dense
   in `Y`, and `f` maps the closure of `A` onto the closure of `f(A)`;
3. a point `x` is isolated in `X` exactly when `f(x)` is isolated in `Y`;
4. `X` is separable exactly when `Y` is separable;
5. `X` is compact exactly when `Y` is compact.

In Lean: a point `x` is isolated in `X` when the set `{x}` is open. -/
@[book "prop:mcont-topological"]
theorem topological (f : X ≃ₜ Y) :
    (∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) ↔ Tendsto (f ∘ u) atTop (𝓝 (f x))) ∧
    (∀ A : Set X, (IsOpen A ↔ IsOpen (f '' A)) ∧ (IsClosed A ↔ IsClosed (f '' A)) ∧
      (Dense A ↔ Dense (f '' A)) ∧ f '' closure A = closure (f '' A)) ∧
    (∀ x : X, IsOpen ({x} : Set X) ↔ IsOpen ({f x} : Set Y)) ∧
    (TopologicalSpace.SeparableSpace X ↔ TopologicalSpace.SeparableSpace Y) ∧
    (CompactSpace X ↔ CompactSpace Y) := by
  have hdense : ∀ A : Set X, Dense A ↔ Dense (f '' A) := fun A => by
    rw [dense_iff_closure_eq, dense_iff_closure_eq, ← f.image_closure]
    constructor
    · intro h
      rw [h, image_univ, f.surjective.range_eq]
    · intro h
      rw [← f.injective.preimage_image (closure A), h, preimage_univ]
  refine ⟨fun u x => f.isInducing.tendsto_nhds_iff, fun A => ⟨f.isOpen_image.symm,
    f.isClosed_image.symm, hdense A, f.image_closure A⟩, fun x => ?_, ?_, ?_⟩
  · rw [← f.isOpen_image, image_singleton]
  · exact ⟨fun _ => f.surjective.denseRange.separableSpace f.continuous,
      fun _ => f.symm.surjective.denseRange.separableSpace f.symm.continuous⟩
  · exact ⟨fun _ => f.compactSpace, fun _ => f.symm.compactSpace⟩

/-! ### Continuous maps on compact sets -/

/-- Let `f : X → Y` be continuous, and let `K ⊆ X` be compact. Then `f(K)` is compact. -/
@[book "thm:mcont-compact-image"]
theorem compact_image {f : X → Y} (hf : Continuous f) {K : Set X} (hK : IsCompact K) :
    IsCompact (f '' K) :=
  hK.image hf

/-- Let `K` be a nonempty compact metric space and let `f : K → ℝ` be continuous. Then `f` is
bounded, and there are points `p, q ∈ K` with `f(p) ≤ f(x) ≤ f(q)` for all `x ∈ K`. -/
@[book "thm:mcont-extreme-value"]
theorem extreme_value [CompactSpace X] [Nonempty X] {f : X → ℝ} (hf : Continuous f) :
    Bornology.IsBounded (range f) ∧ ∃ p q : X, ∀ x, f p ≤ f x ∧ f x ≤ f q := by
  refine ⟨(isCompact_range hf).isBounded, ?_⟩
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  exact ⟨p, q, fun x => ⟨hp (mem_univ x), hq (mem_univ x)⟩⟩

/-- 1. Let `K` be a nonempty compact set of `X` and let `p ∈ X`. Then some `k ∈ K` has
`d(p, k) = d(p, K)`.
2. A nonempty compact set `K` has two points `x` and `y` with `d(x, y) = diam K`.
3. Let `K` be compact and `F` closed in `X`, both nonempty, with `K ∩ F = ∅`. Then there is an
`r > 0` with `d(x, y) ≥ r` for all `x ∈ K` and `y ∈ F`. -/
@[book "cor:mcont-nearest-point"]
theorem nearest_point {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) :
    (∀ p : X, ∃ k ∈ K, dist p k = infDist p K) ∧
    (∃ x ∈ K, ∃ y ∈ K, dist x y = diam K) ∧
    ∀ F : Set X, IsClosed F → F.Nonempty → Disjoint K F →
      ∃ r > 0, ∀ x ∈ K, ∀ y ∈ F, r ≤ dist x y := by
  refine ⟨fun p => ?_, ?_, fun F hF hFne hKF => ?_⟩
  · obtain ⟨k, hk, h⟩ := hK.exists_infDist_eq_dist hne p
    exact ⟨k, hk, h.symm⟩
  · obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ :=
      (hK.prod hK).exists_isMaxOn (hne.prod hne) continuous_dist.continuousOn
    refine ⟨x, hx, y, hy, le_antisymm (dist_le_diam_of_mem hK.isBounded hx hy) ?_⟩
    exact diam_le_of_forall_dist_le dist_nonneg fun a ha b hb => hmax (mk_mem_prod ha hb)
  · obtain ⟨k, hk, hmin⟩ := hK.exists_isMinOn hne (continuous_infDist_pt F).continuousOn
    have hpos : 0 < infDist k F :=
      (hF.notMem_iff_infDist_pos hFne).mp (Set.disjoint_left.mp hKF hk)
    exact ⟨infDist k F, hpos, fun x hx y hy =>
      (hmin hx).trans (infDist_le_dist_of_mem hy)⟩

/-- Let `K` be a compact metric space and let `f : K → Y` be a continuous bijection onto a metric
space `Y`. Then `f` is a homeomorphism. -/
@[book "thm:mcont-compact-bijection"]
theorem compact_bijection [CompactSpace X] {f : X → Y} (hf : Continuous f)
    (hb : Function.Bijective f) : IsHomeomorph f :=
  isHomeomorph_iff_continuous_bijective.mpr ⟨hf, hb⟩

/-! ### Uniform continuity -/

/-- A map `f : X → Y` is uniformly continuous when for each `ε > 0` there is a `δ > 0` with
`d_Y(f(x), f(y)) < ε` for all `x, y ∈ X` with `d_X(x, y) < δ`.

In Lean: by `isUniformlyContinuous_iff`, this is `UniformContinuous f`. -/
@[book "def:mcont-uniformly-continuous"]
def IsUniformlyContinuous (f : X → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y, dist x y < δ → dist (f x) (f y) < ε

/-- The uniformly continuous maps of the book are those of Mathlib. -/
theorem isUniformlyContinuous_iff (f : X → Y) : IsUniformlyContinuous f ↔ UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  exact Iff.rfl

/-- Let `K` be a compact metric space. Each continuous map `f : K → Y` is uniformly continuous. -/
@[book "thm:mcont-heine-cantor"]
theorem heine_cantor [CompactSpace X] {f : X → Y} (hf : Continuous f) : UniformContinuous f :=
  CompactSpace.uniformContinuous_of_continuous hf

/-- A map `f : X → Y` is a Lipschitz map when there is an `L ≥ 0` with
`d_Y(f(x), f(y)) ≤ L d_X(x, y)` for all `x, y ∈ X`.

In Lean: by `isLipschitz_iff`, this says `LipschitzWith K f` for some `K : ℝ≥0`. -/
@[book "def:mcont-lipschitz"]
def IsLipschitz (f : X → Y) : Prop :=
  ∃ L ≥ 0, ∀ x y, dist (f x) (f y) ≤ L * dist x y

/-- The Lipschitz maps of the book are the Lipschitz maps of Mathlib. -/
theorem isLipschitz_iff (f : X → Y) : IsLipschitz f ↔ ∃ K, LipschitzWith K f := by
  constructor
  · rintro ⟨L, hL, h⟩
    exact ⟨⟨L, hL⟩, lipschitzWith_iff_dist_le_mul.mpr h⟩
  · rintro ⟨K, hK⟩
    exact ⟨K, K.2, lipschitzWith_iff_dist_le_mul.mp hK⟩

/-- Let `0 < α ≤ 1`. A map `f : X → Y` is Hölder continuous with exponent `α` when there is a
`C ≥ 0` with `d_Y(f(x), f(y)) ≤ C d_X(x, y)^α` for all `x, y ∈ X`. -/
@[book "def:mcont-holder"]
def IsHolder (α : ℝ) (f : X → Y) : Prop :=
  ∃ C ≥ 0, ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ α

/-- The modulus of continuity of a map `f : X → Y` is the function
`ω_f(δ) = sup {d_Y(f(x), f(y)) : d_X(x, y) ≤ δ}` for `δ ≥ 0`. Its values lie in `[0, ∞]`.

In Lean: the values are in `ℝ≥0∞`, and the distances are the extended distances `edist`. -/
@[book "def:mcont-modulus"]
noncomputable def modulus (f : X → Y) (δ : ℝ) : ENNReal :=
  ⨆ (x : X) (y : X) (_ : dist x y ≤ δ), edist (f x) (f y)

/-- Each distance `d(f(x), f(y))` with `d(x, y) ≤ δ` is at most `ω_f(δ)`. -/
theorem edist_le_modulus (f : X → Y) {x y : X} {δ : ℝ} (h : dist x y ≤ δ) :
    edist (f x) (f y) ≤ modulus f δ :=
  le_iSup₂_of_le x y (le_iSup_of_le h le_rfl)

/-- Let `f : X → Y`.

1. The map `f` is uniformly continuous exactly when `ω_f(δ) → 0` as `δ → 0+`.
2. The map `f` is Hölder continuous with exponent `α` and constant `C` exactly when
   `ω_f(δ) ≤ C δ^α` for all `δ ≥ 0`. In particular, `f` is Lipschitz with the constant `L`
   exactly when `ω_f(δ) ≤ L δ`. -/
@[book "prop:mcont-modulus"]
theorem modulus_props (f : X → Y) :
    (UniformContinuous f ↔ Tendsto (modulus f) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ α C : ℝ, 0 < α → 0 ≤ C →
      ((∀ x y, dist (f x) (f y) ≤ C * dist x y ^ α) ↔
        ∀ δ ≥ 0, modulus f δ ≤ ENNReal.ofReal (C * δ ^ α))) ∧
    ∀ L : ℝ, 0 ≤ L →
      ((∀ x y, dist (f x) (f y) ≤ L * dist x y) ↔
        ∀ δ ≥ 0, modulus f δ ≤ ENNReal.ofReal (L * δ)) := by
  have holder : ∀ α C : ℝ, 0 < α → 0 ≤ C →
      ((∀ x y, dist (f x) (f y) ≤ C * dist x y ^ α) ↔
        ∀ δ ≥ 0, modulus f δ ≤ ENNReal.ofReal (C * δ ^ α)) := by
    intro α C hα hC
    constructor
    · intro h δ _
      refine iSup₂_le fun x y => iSup_le fun hxy => ?_
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ((h x y).trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxy hα.le) hC
    · intro h x y
      have h1 := (edist_le_modulus f (le_refl (dist x y))).trans (h _ dist_nonneg)
      rw [edist_dist] at h1
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hC (Real.rpow_nonneg dist_nonneg _))).mp h1
  refine ⟨?_, holder, fun L hL => by simpa using holder 1 L one_pos hL⟩
  rw [Metric.uniformContinuous_iff, ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε hε
    obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | hne
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hne, (ENNReal.ofReal_toReal hne).le⟩
    obtain ⟨δ, hδ, hδr⟩ := h r hr
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    refine (iSup₂_le fun x y => iSup_le fun hxy => ?_).trans hr'
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hδr (hxy.trans_lt ht.2)).le
  · intro h ε hε
    have hev := h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
    obtain ⟨δ, hδ, hδ0⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨δ, hδ0, fun {x y} hxy => ?_⟩
    have h1 := (edist_le_modulus f hxy.le).trans hδ
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (half_pos hε).le] at h1
    linarith

/-! ### Distance functions and closed sets -/

/-- Let `A` and `B` be disjoint nonempty closed sets of `X`, and put
`g(x) = d(x, A) / (d(x, A) + d(x, B))`. Then `g` is a continuous map from `X` to `[0, 1]`, with
`g(x) = 0` exactly when `x ∈ A` and `g(x) = 1` exactly when `x ∈ B`. -/
@[book "prop:mcont-urysohn"]
theorem urysohn {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAne : A.Nonempty)
    (hBne : B.Nonempty) (hAB : Disjoint A B) :
    let g := fun x => infDist x A / (infDist x A + infDist x B)
    Continuous g ∧ (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, g x = 0 ↔ x ∈ A) ∧
      ∀ x, g x = 1 ↔ x ∈ B := by
  intro g
  have hpos : ∀ x, 0 < infDist x A + infDist x B := by
    intro x
    by_cases hx : x ∈ A
    · have : x ∉ B := Set.disjoint_left.mp hAB hx
      exact add_pos_of_nonneg_of_pos infDist_nonneg ((hB.notMem_iff_infDist_pos hBne).mp this)
    · exact add_pos_of_pos_of_nonneg ((hA.notMem_iff_infDist_pos hAne).mp hx) infDist_nonneg
  refine ⟨?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact (continuous_infDist_pt A).div ((continuous_infDist_pt A).add (continuous_infDist_pt B))
      fun x => (hpos x).ne'
  · refine ⟨div_nonneg infDist_nonneg (hpos x).le, ?_⟩
    rw [div_le_one (hpos x)]
    linarith [infDist_nonneg (x := x) (s := B)]
  · simp only [g, div_eq_zero_iff, (hpos x).ne', or_false]
    exact (hA.mem_iff_infDist_zero hAne).symm
  · simp only [g, div_eq_one_iff_eq (hpos x).ne']
    rw [hB.mem_iff_infDist_zero hBne]
    constructor <;> intro h <;> linarith

/-- Let `X` be a metric space.

1. Each closed set `A` of `X` is the zero set `{x : f(x) = 0}` of a continuous function
   `f : X → [0, ∞)`.
2. Each closed set `A` is the intersection of the countably many open sets
   `U_n = {x : d(x, A) < 1/n}`.
3. Two disjoint closed sets `A` and `B` lie in disjoint open sets `U ⊇ A` and `V ⊇ B`.

In Lean: part 2 needs `A` nonempty, since `d(x, ∅) = 0` in Mathlib. The index `n` starts at `0`,
so the sets are `{x : d(x, A) < 1/(n+1)}`. -/
@[book "cor:mcont-closed-sets"]
theorem closed_sets :
    (∀ A : Set X, IsClosed A →
      ∃ f : X → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧ {x | f x = 0} = A) ∧
    (∀ A : Set X, IsClosed A → A.Nonempty →
      (∀ n : ℕ, IsOpen {x | infDist x A < 1 / ((n : ℝ) + 1)}) ∧
      A = ⋂ n : ℕ, {x | infDist x A < 1 / ((n : ℝ) + 1)}) ∧
    ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V := by
  refine ⟨fun A hA => ?_, fun A hA hne => ⟨fun n => ?_, ?_⟩, fun A B hA hB hAB => ?_⟩
  · rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, by simp⟩
    · refine ⟨fun x => infDist x A, continuous_infDist_pt A, fun _ => infDist_nonneg, ?_⟩
      ext x
      exact (hA.mem_iff_infDist_zero hne).symm
  · exact isOpen_lt (continuous_infDist_pt A) continuous_const
  · ext x
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hx n
      rw [infDist_zero_of_mem hx]
      positivity
    · intro h
      rw [hA.mem_iff_infDist_zero hne]
      refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) infDist_nonneg
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      simpa using (h n).trans hn
  · exact normal_separation hA hB hAB

end Math3.N3
