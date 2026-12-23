/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Order.LiminfLimsup
import Math3.Core

/-!
# N3 Chapter 9: The Baire Category Theorem

The statements of Chapter 9 of N3 Real Analysis. Mathlib has `IsNowhereDense s`, `IsMeagre s`,
the filter `residual X` of the residual sets, `IsGδ s` and the class `BaireSpace X`. A complete
metric space is a Baire space by an instance of Mathlib.

These statements are not stated here: `prop:baire-weierstrass-function` and
`thm:baire-nowhere-differentiable` on functions with a derivative at no point, the theorem on the
functions of Baire class one (`thm:baire-class-one`, `cor:baire-derivative`), the theorem of
Osgood (`prop:baire-osgood`), and the Fourier series (`prop:baire-lebesgue-constants`,
`cor:baire-fourier-divergence`).
-/

namespace Math3.N3

open Filter Topology Set

variable {X : Type*} [MetricSpace X]

/-! ### Nowhere dense and meagre sets -/

/-- Let `X` be a metric space. A set `A ⊆ X` is a nowhere dense set of `X` when its closure has an
empty interior: `int (closure A) = ∅`. -/
@[book "def:baire-nowhere-dense"]
def IsNowhereDenseBook (A : Set X) : Prop :=
  interior (closure A) = ∅

/-- A nowhere dense set in the sense of the book is `IsNowhereDense` of Mathlib. -/
theorem isNowhereDenseBook_iff (A : Set X) : IsNowhereDenseBook A ↔ IsNowhereDense A :=
  Iff.rfl

/-- Let `A` and `A'` be subsets of a metric space `X`.
1. The set `A` is nowhere dense exactly when each nonempty open set `U` of `X` contains a nonempty
   open set `V` with `V ∩ A = ∅`.
2. The set `A` is nowhere dense exactly when the open set `X \ closure A` is dense in `X`.
3. If `A` and `A'` are nowhere dense, then `A ∪ A'` and each subset of `A` are nowhere dense. -/
@[book "prop:baire-nowhere-dense-balls"]
theorem nowhere_dense_balls (A A' : Set X) :
    (IsNowhereDense A ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ V ∩ A = ∅) ∧
    (IsNowhereDense A ↔ Dense (closure A)ᶜ) ∧
    (IsNowhereDense A → IsNowhereDense A' →
      IsNowhereDense (A ∪ A') ∧ ∀ B ⊆ A, IsNowhereDense B) := by
  refine ⟨⟨fun hA U hU hne => ?_, fun h => ?_⟩, interior_eq_empty_iff_dense_compl,
    fun hA hA' => ⟨hA.union hA', fun B hB => hA.mono hB⟩⟩
  · refine ⟨U \ closure A, sdiff_subset, hU.sdiff isClosed_closure, ?_,
      eq_empty_iff_forall_notMem.2 fun x hx => hx.1.2 (subset_closure hx.2)⟩
    by_contra h
    have hsub : U ⊆ closure A := fun x hx => by_contra fun hx' => h ⟨x, hx, hx'⟩
    obtain ⟨x, hx⟩ := hne
    have hx' : x ∈ interior (closure A) := interior_maximal hsub hU hx
    have hA' : interior (closure A) = ∅ := hA
    rw [hA'] at hx'
    exact hx'
  · by_contra hA
    have hne : (interior (closure A)).Nonempty := nonempty_iff_ne_empty.2 hA
    obtain ⟨V, hVU, hV, ⟨v, hv⟩, hVA⟩ := h _ isOpen_interior hne
    have hvc : v ∈ closure A := interior_subset (hVU hv)
    obtain ⟨a, haV, haA⟩ := _root_.mem_closure_iff.1 hvc V hV hv
    exact eq_empty_iff_forall_notMem.1 hVA a ⟨haV, haA⟩

/-- Let `X` be a metric space. A set `M ⊆ X` is a meagre set of `X` when it is a countable union
`M = ⋃ A_n` of nowhere dense sets `A_n` of `X`. -/
@[book "def:baire-meagre"]
def IsMeagreBook (M : Set X) : Prop :=
  ∃ A : ℕ → Set X, (∀ n, IsNowhereDense (A n)) ∧ M = ⋃ n, A n

/-- A meagre set in the sense of the book is meagre in the sense of Mathlib. -/
theorem IsMeagreBook.isMeagre {M : Set X} (h : IsMeagreBook M) : IsMeagre M := by
  obtain ⟨A, hA, rfl⟩ := h
  exact isMeagre_iff_countable_union_isNowhereDense.2
    ⟨range A, forall_mem_range.2 hA, countable_range A, (sUnion_range A).symm.subset⟩

/-- Let `X` be a metric space. A set `R ⊆ X` is a residual set of `X` when its complement
`X \ R` is meagre in `X`. -/
@[book "def:baire-residual"]
def IsResidualBook (R : Set X) : Prop :=
  IsMeagreBook Rᶜ

/-- A residual set in the sense of the book lies in the filter `residual X` of Mathlib. -/
theorem IsResidualBook.mem_residual {R : Set X} (h : IsResidualBook R) : R ∈ residual X := by
  have := IsMeagreBook.isMeagre h
  rwa [IsMeagre, compl_compl] at this

/-- A set `R` of a metric space `X` is residual exactly when it contains the intersection of
countably many dense open sets of `X`. -/
@[book "prop:baire-residual-dense-open"]
theorem residual_dense_open (R : Set X) :
    R ∈ residual X ↔
      ∃ S : Set (Set X), (∀ U ∈ S, IsOpen U ∧ Dense U) ∧ S.Countable ∧ ⋂₀ S ⊆ R :=
  mem_countableGenerate_iff

/-- A set of a metric space `X` is a `G_δ` set when it is the intersection of countably many open
sets of `X`. -/
@[book "def:baire-g-delta"]
def IsGdeltaBook (s : Set X) : Prop :=
  ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ s = ⋂ n, U n

/-- A `G_δ` set in the sense of the book is `IsGδ` in the sense of Mathlib. -/
theorem IsGdeltaBook.isGδ {s : Set X} (h : IsGdeltaBook s) : IsGδ s := by
  obtain ⟨U, hU, rfl⟩ := h
  exact IsGδ.iInter_of_isOpen hU

/-- A set of a metric space `X` is an `F_σ` set when it is the union of countably many closed sets
of `X`. -/
@[book "def:baire-f-sigma"]
def IsFsigmaBook (s : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n

/-- A set is an `F_σ` set exactly when its complement is a `G_δ` set. -/
theorem isFsigmaBook_iff_compl (s : Set X) : IsFsigmaBook s ↔ IsGdeltaBook sᶜ := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact ⟨fun n => (F n)ᶜ, fun n => (hF n).isOpen_compl, compl_iUnion F⟩
  · rintro ⟨U, hU, h⟩
    refine ⟨fun n => (U n)ᶜ, fun n => (hU n).isClosed_compl, ?_⟩
    rw [← compl_iInter, ← h, compl_compl]

/-! ### The theorem of Baire -/

/-- **The Baire category theorem.** Let `X` be a complete metric space, and let `U₁, U₂, U₃, …` be
dense open sets of `X`. Then the intersection `⋂ U_n` is dense in `X`. -/
@[book "thm:baire-category"]
theorem baire_category [CompleteSpace X] (U : ℕ → Set X) (ho : ∀ n, IsOpen (U n))
    (hd : ∀ n, Dense (U n)) : Dense (⋂ n, U n) :=
  dense_iInter_of_isOpen_nat ho hd

/-- Let `X` be a nonempty complete metric space.
1. Each residual set of `X` is dense in `X`. In particular it is nonempty.
2. No nonempty open set of `X` is meagre in `X`.
3. If `X = ⋃ F_n` with each `F_n` closed, then the open set `⋃ int F_n` is dense in `X`. In
   particular some `F_n` has a nonempty interior. -/
@[book "cor:baire-category"]
theorem baire_category_cor [CompleteSpace X] [Nonempty X] :
    (∀ R : Set X, R ∈ residual X → Dense R ∧ R.Nonempty) ∧
      (∀ U : Set X, IsOpen U → U.Nonempty → ¬ IsMeagre U) ∧
      ∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) → ⋃ n, F n = univ →
        Dense (⋃ n, interior (F n)) ∧ ∃ n, (interior (F n)).Nonempty :=
  ⟨fun _ hR => ⟨dense_of_mem_residual hR, (dense_of_mem_residual hR).nonempty⟩,
    fun _ hU hne => not_isMeagre_of_isOpen hU hne,
    fun _ hF hU =>
      ⟨dense_iUnion_interior_of_closed hF hU, nonempty_interior_of_iUnion_of_closed hF hU⟩⟩

/-- A metric space `X` is a Baire space when each countable intersection of dense open sets of `X`
is dense in `X`. -/
@[book "def:baire-space"]
def IsBaireBook (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ U : ℕ → Set Y, (∀ n, IsOpen (U n)) → (∀ n, Dense (U n)) → Dense (⋂ n, U n)

/-- A Baire space in the sense of the book is `BaireSpace` of Mathlib. -/
theorem isBaireBook_iff (Y : Type*) [TopologicalSpace Y] : IsBaireBook Y ↔ BaireSpace Y :=
  ⟨fun h => ⟨h⟩, fun h => h.baire_property⟩

/-- Let `X` be a nonempty complete metric space in which no point is isolated. Then `X` is
uncountable. -/
@[book "prop:baire-perfect-uncountable"]
theorem perfect_uncountable [CompleteSpace X] [Nonempty X] (h : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    ¬ Countable X := by
  intro hc
  obtain ⟨x, y, hy⟩ := nonempty_interior_of_iUnion_of_closed (f := fun x : X => ({x} : Set X))
    (fun _ => isClosed_singleton) (iUnion_of_singleton X)
  have hyx : y = x := interior_subset hy
  subst hyx
  have he : interior {y} = ({y} : Set X) := interior_subset.antisymm (singleton_subset_iff.2 hy)
  exact h y (he ▸ isOpen_interior)

/-- The set `ℚ` is not a `G_δ` set of `ℝ`. So the set of the irrational numbers is not an `F_σ`
set of `ℝ`. -/
@[book "prop:baire-rationals"]
theorem rationals :
    ¬ IsGδ (range ((↑) : ℚ → ℝ)) ∧ ¬ IsFsigmaBook {x : ℝ | Irrational x} := by
  have h1 : ¬ IsGδ (range ((↑) : ℚ → ℝ)) := fun h => by
    obtain ⟨x, hx1, hx2⟩ :=
      (Dense.inter_of_Gδ h IsGδ.setOfPred_irrational Rat.denseRange_cast dense_irrational).nonempty
    exact hx2 hx1
  refine ⟨h1, fun h => h1 ?_⟩
  have h2 : {x : ℝ | Irrational x}ᶜ = range ((↑) : ℚ → ℝ) := by
    ext x
    simp [Irrational]
  rw [← h2]
  exact ((isFsigmaBook_iff_compl _).1 h).isGδ

/-! ### Points of continuity -/

/-- Let `f : X → Y` be a map between metric spaces. The set of the points of continuity of `f` is a
`G_δ` set of `X`.

In Lean: the last part.

Partial: That each set `G_n` is open and that `f` is continuous exactly at the points of `⋂_n G_n`
is left out. -/
@[book "thm:baire-continuity-points"]
theorem continuity_points {Y : Type*} [MetricSpace Y] (f : X → Y) :
    IsGδ {x | ContinuousAt f x} :=
  IsGδ.setOfPred_continuousAt f

/-- There is no map `f : ℝ → Y`, to any metric space `Y`, that is continuous at each rational point
and discontinuous at each irrational point. -/
@[book "cor:baire-no-rational-continuity"]
theorem no_rational_continuity (Y : Type*) [MetricSpace Y] :
    ¬ ∃ f : ℝ → Y, ∀ x, ContinuousAt f x ↔ x ∈ range ((↑) : ℚ → ℝ) := by
  rintro ⟨f, hf⟩
  have h := IsGδ.setOfPred_continuousAt f
  rw [show {x | ContinuousAt f x} = range ((↑) : ℚ → ℝ) from Set.ext hf] at h
  exact rationals.1 h

/-- Let `0 < a < 1` and `b > 1`. The Weierstrass function with the constants `a` and `b` is
`W(x) = ∑ a^k cos(b^k π x)`. -/
@[book "def:baire-weierstrass-function"]
noncomputable def weierstrassFn (a b x : ℝ) : ℝ :=
  ∑' k : ℕ, a ^ k * Real.cos (b ^ k * Real.pi * x)

/-- Let `X` be a metric space. A function `f : X → ℝ` is of Baire class one when there are
continuous functions `f_n : X → ℝ` with `f_n(x) → f(x)` for each `x ∈ X`. -/
@[book "def:baire-class-one"]
def IsBaireClassOne (f : X → ℝ) : Prop :=
  ∃ F : ℕ → X → ℝ, (∀ n, Continuous (F n)) ∧ ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))

/-! ### The uniform boundedness principle -/

section Linear

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **The uniform boundedness principle.** Let `V` be a Banach space, let `W` be a normed space,
and let `(T_i)` be a family of bounded linear maps `V → W`. If `sup_i ‖T_i x‖ < ∞` for each
`x ∈ V`, then `sup_i ‖T_i‖ < ∞`.

In Lean: part 1.

Partial: Part 2, that the points `x` with `sup_i ‖T_i x‖ = ∞` form a residual set when
`sup_i ‖T_i‖ = ∞`, is left out. -/
@[book "thm:baire-uniform-boundedness"]
theorem uniform_boundedness [CompleteSpace V] {ι : Type*} (T : ι → V →L[ℝ] W)
    (h : ∀ x, ∃ C, ∀ i, ‖T i x‖ ≤ C) : ∃ C, ∀ i, ‖T i‖ ≤ C :=
  banach_steinhaus h

/-- Let `V` be a Banach space, `W` a normed space, and `T_k : V → W` bounded linear maps such that
`T x = lim T_k x` exists for each `x ∈ V`. Then `T` is a bounded linear map, and
`‖T‖ ≤ sup_k ‖T_k‖ < ∞`. -/
@[book "cor:baire-pointwise-limit"]
theorem pointwise_limit [CompleteSpace V] (g : ℕ → V →L[ℝ] W) (f : V → W)
    (h : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (f x))) :
    (∃ C, ∀ k, ‖g k‖ ≤ C) ∧
      ∃ T : V →L[ℝ] W, ⇑T = f ∧ ∀ C, (∀ k, ‖g k‖ ≤ C) → ‖T‖ ≤ C := by
  refine ⟨banach_steinhaus fun x => ?_, continuousLinearMapOfTendsto g (tendsto_pi_nhds.2 h), rfl,
    fun C hC => ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC 0)) fun x => ?_⟩
  · obtain ⟨C, hC⟩ := (h x).norm.bddAbove_range
    exact ⟨C, fun k => hC ⟨k, rfl⟩⟩
  · exact le_of_tendsto' (h x).norm fun k =>
      ((g k).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg x))

end Linear

end Math3.N3
