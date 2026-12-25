/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Math3.P1.Ch03RandomVariables
import Math3.P1.Ch04Expectation

/-!
# P1 Chapter 7: Joint distributions

This module states and proves the results of Chapter 7 of the volume P1. A probability space is a
measurable space `Ω` with a measure `P` and `[IsProbabilityMeasure P]`, and a random variable is a
measurable function `X : Ω → ℝ`.

* Random vectors `jdRandomVector` and random pairs `jdPair`, the joint distribution
  `jdJointDistribution`, the joint distribution functions `jdJointCdf` and `jdJointCdfN`, their
  properties, and the fact that the joint distribution function fixes the joint law.
* The joint probability mass function `jdJointPmf`, the marginals `jdMarginal`, joint densities
  (`JdIsJointDensity`, `JdIsJointDensityN` and the law form `JdHasJointDensity`), the marginal
  pmfs and densities, and the expectation of a function of two variables.
* Independent random variables (`JdIndependent`, `JdIndependentFamily`), the criterion with
  distribution functions, products of pmfs and densities, and functions of independent variables.
* Sums: the convolutions `jdConvZ` and `jdConv`, the pmf of a sum, sums of Poisson variables and
  the density of a sum.
* The expectation of a product, the covariance `jdCovariance`, the variance of a sum, the
  correlation `jdCorrelation`, the inequality of Cauchy and Schwarz and the bounds of the
  correlation.
* The change of variables in the plane, and the bivariate normal law `JdStdBivariateNormal`,
  `JdBivariateNormal` with its properties.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Math3.P1

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Random vectors and joint distribution functions -/

/-- **Random vector.** Let `X_1, ..., X_n` be random variables on one probability space
`(Ω, 𝓕, P)`. The map `ω ↦ (X_1(ω), ..., X_n(ω))` from `Ω` to `ℝⁿ` is a random vector. We write
it `(X_1, ..., X_n)`.

In Lean: the variables are indexed by a type `ι`, and `ℝⁿ` is the space `ι → ℝ`. -/
@[book "def:random-vector"]
def jdRandomVector {ι : Type*} (X : ι → Ω → ℝ) : Ω → ι → ℝ := fun ω i => X i ω

/-- **Random vector.** For `n = 2` we write `(X, Y)` and speak of a random pair.

In Lean: the pair takes its values in `ℝ × ℝ`. -/
@[book "def:random-vector"]
abbrev jdPair (X Y : Ω → ℝ) : Ω → ℝ × ℝ := fun ω => (X ω, Y ω)

theorem jdRandomVector_measurable {ι : Type*} {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable (jdRandomVector X) :=
  Measurable.of_eval hX

theorem jdPair_measurable {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (jdPair X Y) :=
  hX.prodMk hY

/-- The joint distribution `μ_{X,Y}` of `X` and `Y`, the law of the pair `(X, Y)`. -/
noncomputable def jdJointDistribution (P : Measure Ω) (X Y : Ω → ℝ) : Measure (ℝ × ℝ) :=
  P.map (jdPair X Y)

/-- **Events of a random vector.** Let `(X, Y)` be a random vector and `B ⊆ ℝ²` a Borel set. Then
`{(X, Y) ∈ B}` is an event. The function `μ_{X,Y}(B) = P((X, Y) ∈ B)` is a probability measure on
`(ℝ², 𝓑(ℝ²))`, the joint distribution of `X` and `Y`.

In Lean: the Borel sets of the plane are the measurable sets of `ℝ × ℝ`. -/
@[book "prop:jd-vector-events"]
theorem jd_vector_events (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    MeasurableSet (jdPair X Y ⁻¹' B) ∧ IsProbabilityMeasure (jdJointDistribution P X Y) ∧
      jdJointDistribution P X Y B = P (jdPair X Y ⁻¹' B) :=
  ⟨jdPair_measurable hX hY hB, by unfold jdJointDistribution; infer_instance,
    Measure.map_apply (jdPair_measurable hX hY) hB⟩

/-- **Joint distribution function.** The joint distribution function of a random vector `(X, Y)`
is the function `F_{X,Y} : ℝ² → [0, 1]`, `F_{X,Y}(x, y) = P(X ≤ x, Y ≤ y)`.

In Lean: the values are real numbers, given by `P.real`. -/
@[book "def:joint-cdf"]
noncomputable def jdJointCdf (P : Measure Ω) (X Y : Ω → ℝ) (x y : ℝ) : ℝ :=
  P.real {ω | X ω ≤ x ∧ Y ω ≤ y}

/-- **Joint distribution function.** For a random vector `(X_1, ..., X_n)` it is
`F(x_1, ..., x_n) = P(X_1 ≤ x_1, ..., X_n ≤ x_n)`.

In Lean: the variables are indexed by a type `ι`. -/
@[book "def:joint-cdf"]
noncomputable def jdJointCdfN {ι : Type*} (P : Measure Ω) (X : ι → Ω → ℝ) (x : ι → ℝ) : ℝ :=
  P.real {ω | ∀ i, X i ω ≤ x i}

/-- The joint distribution function is the joint distribution of the quadrants. -/
theorem jdJointCdf_eq (P : Measure Ω) {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (x y : ℝ) : jdJointCdf P X Y x y = (jdJointDistribution P X Y).real (Iic x ×ˢ Iic y) := by
  rw [jdJointDistribution, map_measureReal_apply (jdPair_measurable hX hY)
    (measurableSet_Iic.prod measurableSet_Iic)]
  rfl

section JointCdf

variable (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}

theorem jd_measurableSet_le_le (hX : Measurable X) (hY : Measurable Y) (x y : ℝ) :
    MeasurableSet {ω | X ω ≤ x ∧ Y ω ≤ y} :=
  (hX measurableSet_Iic).inter (hY measurableSet_Iic)

/-- The probability of a strip `u < X ≤ v, Y ≤ y`. -/
theorem jd_prob_strip (hX : Measurable X) (hY : Measurable Y) {u v : ℝ} (huv : u ≤ v) (y : ℝ) :
    P.real {ω | (u < X ω ∧ X ω ≤ v) ∧ Y ω ≤ y} = jdJointCdf P X Y v y - jdJointCdf P X Y u y := by
  have hsub : {ω | X ω ≤ u ∧ Y ω ≤ y} ⊆ {ω | X ω ≤ v ∧ Y ω ≤ y} :=
    fun ω h => ⟨h.1.trans huv, h.2⟩
  have heq : {ω | (u < X ω ∧ X ω ≤ v) ∧ Y ω ≤ y} =
      {ω | X ω ≤ v ∧ Y ω ≤ y} \ {ω | X ω ≤ u ∧ Y ω ≤ y} := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, h3⟩, fun h => (not_le.2 h1) h.1⟩
    · rintro ⟨⟨h2, h3⟩, h4⟩
      exact ⟨⟨not_le.1 fun h => h4 ⟨h, h3⟩, h2⟩, h3⟩
  rw [heq, measureReal_sdiff hsub (jd_measurableSet_le_le hX hY u y)]
  rfl

/-- The lower bound `F_X(x) + F_Y(y) - 1 ≤ F(x, y)`. -/
theorem jd_jointCdf_lower (hY : Measurable Y) (x y : ℝ) :
    rvCdf P X x + rvCdf P Y y - 1 ≤ jdJointCdf P X Y x y := by
  have h : P.real ({ω | X ω ≤ x} ∪ {ω | Y ω ≤ y}) + P.real ({ω | X ω ≤ x} ∩ {ω | Y ω ≤ y}) =
      P.real {ω | X ω ≤ x} + P.real {ω | Y ω ≤ y} :=
    measureReal_union_add_inter (hY measurableSet_Iic)
  have h1 : P.real ({ω | X ω ≤ x} ∪ {ω | Y ω ≤ y}) ≤ 1 := measureReal_le_one
  have h2 : jdJointCdf P X Y x y = P.real ({ω | X ω ≤ x} ∩ {ω | Y ω ≤ y}) := rfl
  rw [h2]
  unfold rvCdf
  linarith

/-- The upper bound used for the continuity from the right. -/
theorem jd_jointCdf_le_add (hX : Measurable X) (hY : Measurable Y) {x y h k : ℝ} (hh : 0 ≤ h)
    (hk : 0 ≤ k) :
    jdJointCdf P X Y (x + h) (y + k) ≤ jdJointCdf P X Y x y + (rvCdf P X (x + h) - rvCdf P X x) +
      (rvCdf P Y (y + k) - rvCdf P Y y) := by
  have hsX : {ω | X ω ≤ x} ⊆ {ω | X ω ≤ x + h} :=
    fun ω (hω : X ω ≤ x) => le_trans hω (le_add_of_nonneg_right hh)
  have hsY : {ω | Y ω ≤ y} ⊆ {ω | Y ω ≤ y + k} :=
    fun ω (hω : Y ω ≤ y) => le_trans hω (le_add_of_nonneg_right hk)
  have hsub : {ω | X ω ≤ x + h ∧ Y ω ≤ y + k} ⊆
      ({ω | X ω ≤ x ∧ Y ω ≤ y} ∪ ({ω | X ω ≤ x + h} \ {ω | X ω ≤ x})) ∪
        ({ω | Y ω ≤ y + k} \ {ω | Y ω ≤ y}) := by
    rintro ω ⟨h1, h2⟩
    by_cases hx : X ω ≤ x
    · by_cases hy : Y ω ≤ y
      · exact Or.inl (Or.inl ⟨hx, hy⟩)
      · exact Or.inr ⟨h2, hy⟩
    · exact Or.inl (Or.inr ⟨h1, hx⟩)
  calc jdJointCdf P X Y (x + h) (y + k)
      ≤ P.real (({ω | X ω ≤ x ∧ Y ω ≤ y} ∪ ({ω | X ω ≤ x + h} \ {ω | X ω ≤ x})) ∪
          ({ω | Y ω ≤ y + k} \ {ω | Y ω ≤ y})) := measureReal_mono hsub
    _ ≤ P.real ({ω | X ω ≤ x ∧ Y ω ≤ y} ∪ ({ω | X ω ≤ x + h} \ {ω | X ω ≤ x})) +
          P.real ({ω | Y ω ≤ y + k} \ {ω | Y ω ≤ y}) := measureReal_union_le _ _
    _ ≤ P.real {ω | X ω ≤ x ∧ Y ω ≤ y} + P.real ({ω | X ω ≤ x + h} \ {ω | X ω ≤ x}) +
          P.real ({ω | Y ω ≤ y + k} \ {ω | Y ω ≤ y}) := by
        gcongr
        exact measureReal_union_le _ _
    _ = _ := by
        rw [measureReal_sdiff hsX (hX measurableSet_Iic),
          measureReal_sdiff hsY (hY measurableSet_Iic)]
        rfl

/-- A distribution function shifted by a nonnegative continuous amount is continuous from the
right. -/
theorem jd_tendsto_cdf_shift (hX : Measurable X) (x : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ)
    (h0 : φ 0 = 0) (hpos : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 → 0 ≤ φ p) :
    Tendsto (fun p => rvCdf P X (x + φ p)) (𝓝[Ici 0 ×ˢ Ici 0] 0) (𝓝 (rvCdf P X x)) := by
  have hc : ContinuousWithinAt (rvCdf P X) (Ici x) x := by
    rw [rvCdf_eq_cdf P hX]
    exact (cdf _).right_continuous x
  refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have : Tendsto (fun p : ℝ × ℝ => x + φ p) (𝓝 0) (𝓝 (x + φ 0)) :=
      (continuous_const.add hφ).tendsto 0
    rw [h0, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · exact eventually_mem_nhdsWithin.mono fun p hp =>
      show x ≤ x + φ p from le_add_of_nonneg_right (hpos p hp.1 hp.2)

end JointCdf

/-- **Properties of a joint distribution function.** Let `F = F_{X,Y}`. Then:
1. for `a < b` and `c < d`, `P(a < X ≤ b, c < Y ≤ d) = F(b, d) - F(a, d) - F(b, c) + F(a, c)`,
   and this number is at least 0;
2. `F` is nondecreasing in each variable;
3. `F(x, y) → 0` as `x → -∞` (for fixed `y`), and also as `y → -∞` (for fixed `x`);
4. `F(x, y) → F_X(x)` as `y → ∞`, and `F(x, y) → F_Y(y)` as `x → ∞`;
5. `F(x + h, y + k) → F(x, y)` as `h, k → 0` with `h, k ≥ 0`.

In Lean: part 5 is a limit of the function of `p = (h, k)` along the neighbourhoods of `0` in the
quadrant `h ≥ 0, k ≥ 0`. -/
@[book "thm:jd-joint-cdf-properties"]
theorem jd_joint_cdf_properties (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    (∀ a b c d : ℝ, a < b → c < d →
      P.real {ω | (a < X ω ∧ X ω ≤ b) ∧ (c < Y ω ∧ Y ω ≤ d)} =
          jdJointCdf P X Y b d - jdJointCdf P X Y a d - jdJointCdf P X Y b c +
            jdJointCdf P X Y a c ∧
        0 ≤ jdJointCdf P X Y b d - jdJointCdf P X Y a d - jdJointCdf P X Y b c +
            jdJointCdf P X Y a c) ∧
    ((∀ y, Monotone fun x => jdJointCdf P X Y x y) ∧
      ∀ x, Monotone fun y => jdJointCdf P X Y x y) ∧
    ((∀ y, Tendsto (fun x => jdJointCdf P X Y x y) atBot (𝓝 0)) ∧
      ∀ x, Tendsto (fun y => jdJointCdf P X Y x y) atBot (𝓝 0)) ∧
    ((∀ x, Tendsto (fun y => jdJointCdf P X Y x y) atTop (𝓝 (rvCdf P X x))) ∧
      ∀ y, Tendsto (fun x => jdJointCdf P X Y x y) atTop (𝓝 (rvCdf P Y y))) ∧
    ∀ x y, Tendsto (fun p : ℝ × ℝ => jdJointCdf P X Y (x + p.1) (y + p.2))
      (𝓝[Ici 0 ×ˢ Ici 0] 0) (𝓝 (jdJointCdf P X Y x y)) := by
  have hrect : ∀ a b c d : ℝ, a < b → c < d →
      P.real {ω | (a < X ω ∧ X ω ≤ b) ∧ (c < Y ω ∧ Y ω ≤ d)} =
        jdJointCdf P X Y b d - jdJointCdf P X Y a d - jdJointCdf P X Y b c +
          jdJointCdf P X Y a c := by
    intro a b c d _ hcd
    have hsub : {ω | (a < X ω ∧ X ω ≤ b) ∧ Y ω ≤ c} ⊆ {ω | (a < X ω ∧ X ω ≤ b) ∧ Y ω ≤ d} :=
      fun ω h => ⟨h.1, h.2.trans hcd.le⟩
    have heq : {ω | (a < X ω ∧ X ω ≤ b) ∧ (c < Y ω ∧ Y ω ≤ d)} =
        {ω | (a < X ω ∧ X ω ≤ b) ∧ Y ω ≤ d} \ {ω | (a < X ω ∧ X ω ≤ b) ∧ Y ω ≤ c} := by
      ext ω
      simp only [mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h3⟩, fun h => (not_le.2 h2) h.2⟩
      · rintro ⟨⟨h1, h3⟩, h4⟩
        exact ⟨h1, not_le.1 fun h => h4 ⟨h1, h⟩, h3⟩
    have hm : MeasurableSet {ω | (a < X ω ∧ X ω ≤ b) ∧ Y ω ≤ c} :=
      ((hX measurableSet_Ioc).inter (hY measurableSet_Iic) :)
    rw [heq, measureReal_sdiff hsub hm, jd_prob_strip P hX hY _ d,
      jd_prob_strip P hX hY _ c]
    · ring
    · linarith
    · linarith
  refine ⟨fun a b c d hab hcd => ⟨hrect a b c d hab hcd, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [← hrect a b c d hab hcd]
    exact measureReal_nonneg
  · intro y x x' hxx'
    exact measureReal_mono fun ω (h : X ω ≤ x ∧ Y ω ≤ y) => ⟨h.1.trans hxx', h.2⟩
  · intro x y y' hyy'
    exact measureReal_mono fun ω (h : X ω ≤ x ∧ Y ω ≤ y) => ⟨h.1, h.2.trans hyy'⟩
  · intro y
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (rvCdf_tendsto_atBot P hX) (fun _ => measureReal_nonneg) fun x => ?_
    exact measureReal_mono fun ω (h : X ω ≤ x ∧ Y ω ≤ y) => h.1
  · intro x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (rvCdf_tendsto_atBot P hY) (fun _ => measureReal_nonneg) fun y => ?_
    exact measureReal_mono fun ω (h : X ω ≤ x ∧ Y ω ≤ y) => h.2
  · intro x
    have hlow : Tendsto (fun y => rvCdf P X x + rvCdf P Y y - 1) atTop (𝓝 (rvCdf P X x)) := by
      simpa using (tendsto_const_nhds.add (rvCdf_tendsto_atTop P hY)).sub_const 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun y => jd_jointCdf_lower P hY x y) fun y => ?_
    exact measureReal_mono fun ω (h : X ω ≤ x ∧ Y ω ≤ y) => h.1
  · intro y
    have hlow : Tendsto (fun x => rvCdf P X x + rvCdf P Y y - 1) atTop (𝓝 (rvCdf P Y y)) := by
      simpa using ((rvCdf_tendsto_atTop P hX).add tendsto_const_nhds).sub_const 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun x => jd_jointCdf_lower P hY x y) fun x => ?_
    exact measureReal_mono fun ω (h : X ω ≤ x ∧ Y ω ≤ y) => h.2
  · intro x y
    have h1 := jd_tendsto_cdf_shift P hX x continuous_fst Prod.fst_zero fun _ h _ => h
    have h2 := jd_tendsto_cdf_shift P hY y continuous_snd Prod.snd_zero fun _ _ h => h
    have hup : Tendsto (fun p : ℝ × ℝ => jdJointCdf P X Y x y +
        (rvCdf P X (x + p.1) - rvCdf P X x) + (rvCdf P Y (y + p.2) - rvCdf P Y y))
        (𝓝[Ici 0 ×ˢ Ici 0] 0) (𝓝 (jdJointCdf P X Y x y)) := by
      simpa using (tendsto_const_nhds.add (h1.sub_const (rvCdf P X x))).add
        (h2.sub_const (rvCdf P Y y))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · exact eventually_mem_nhdsWithin.mono fun p hp => measureReal_mono
        fun ω (h : X ω ≤ x ∧ Y ω ≤ y) =>
          ⟨h.1.trans (le_add_of_nonneg_right hp.1), h.2.trans (le_add_of_nonneg_right hp.2)⟩
    · exact eventually_mem_nhdsWithin.mono fun p hp => jd_jointCdf_le_add P hX hY hp.1 hp.2

/-- The half-lines `(-∞, x]` span the line by a countable family. -/
theorem jd_isCountablySpanning_Iic : IsCountablySpanning (range (Iic : ℝ → Set ℝ)) :=
  ⟨fun n : ℕ => Iic (n : ℝ), fun _ => mem_range_self _,
    iUnion_eq_univ_iff.2 fun x => ⟨⌈x⌉₊, Nat.le_ceil x⟩⟩

/-- The quadrants generate the Borel sets of the plane. -/
theorem jd_prod_eq_generateFrom_Iic :
    (inferInstance : MeasurableSpace (ℝ × ℝ)) =
      MeasurableSpace.generateFrom (image2 (· ×ˢ ·) (range (Iic : ℝ → Set ℝ)) (range Iic)) := by
  have hR : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (range (Iic : ℝ → Set ℝ)) := by
    rw [← borel_eq_generateFrom_Iic]
    exact BorelSpace.measurable_eq
  rw [← generateFrom_prod_eq jd_isCountablySpanning_Iic jd_isCountablySpanning_Iic, ← hR]

/-- Two finite measures on the plane with the same mass and the same values on the quadrants are
equal. -/
theorem jd_measure_eq_of_quadrant {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (huniv : μ univ = ν univ) (h : ∀ x y, μ (Iic x ×ˢ Iic y) = ν (Iic x ×ˢ Iic y)) : μ = ν := by
  refine ext_of_generate_finite _ jd_prod_eq_generateFrom_Iic
    (isPiSystem_Iic.prod isPiSystem_Iic) ?_ huniv
  rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  exact h x y

/-- **A joint distribution function determines the joint distribution.** If two random vectors
`(X, Y)` and `(X', Y')` have the same joint distribution function, then
`P((X, Y) ∈ B) = P((X', Y') ∈ B)` for each Borel set `B ⊆ ℝ²`.

In Lean: the two vectors may live on two probability spaces. -/
@[book "thm:jd-joint-cdf-determines"]
theorem jd_joint_cdf_determines {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω)
    [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P'] {X Y : Ω → ℝ}
    {X' Y' : Ω' → ℝ} (hX : Measurable X) (hY : Measurable Y) (hX' : Measurable X')
    (hY' : Measurable Y') (h : ∀ x y, jdJointCdf P X Y x y = jdJointCdf P' X' Y' x y)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    P (jdPair X Y ⁻¹' B) = P' (jdPair X' Y' ⁻¹' B) := by
  have hp := jdPair_measurable hX hY
  have hp' := jdPair_measurable hX' hY'
  have hmap : P.map (jdPair X Y) = P'.map (jdPair X' Y') := by
    refine jd_measure_eq_of_quadrant ?_ fun x y => ?_
    · rw [Measure.map_apply hp MeasurableSet.univ, Measure.map_apply hp' MeasurableSet.univ,
        preimage_univ, preimage_univ, measure_univ, measure_univ]
    · rw [Measure.map_apply hp (measurableSet_Iic.prod measurableSet_Iic),
        Measure.map_apply hp' (measurableSet_Iic.prod measurableSet_Iic)]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 (h x y)
  rw [← Measure.map_apply hp hB, hmap, Measure.map_apply hp' hB]

/-! ### Joint probability mass functions and joint densities -/

/-- **Joint probability mass function.** A random vector `(X, Y)` is discrete if it takes its
values in a countable set `S ⊆ ℝ²`.

In Lean: the vector takes its values in `S` with the probability 1, and `X`, `Y` are
measurable. -/
@[book "def:jd-joint-pmf"]
def JdDiscretePair (P : Measure Ω) (X Y : Ω → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  Measurable X ∧ Measurable Y ∧ S.Countable ∧ ∀ᵐ ω ∂P, jdPair X Y ω ∈ S

/-- **Joint probability mass function.** The joint probability mass function, or joint pmf, of
`(X, Y)` is `p_{X,Y}(x, y) = P(X = x, Y = y)` for `(x, y) ∈ ℝ²`. -/
@[book "def:jd-joint-pmf"]
noncomputable def jdJointPmf (P : Measure Ω) (X Y : Ω → ℝ) (x y : ℝ) : ℝ :=
  P.real {ω | X ω = x ∧ Y ω = y}

theorem jdJointPmf_eq (P : Measure Ω) (X Y : Ω → ℝ) (z : ℝ × ℝ) :
    jdJointPmf P X Y z.1 z.2 = P.real (jdPair X Y ⁻¹' {z}) := by
  unfold jdJointPmf
  congr 1
  ext ω
  simp [Prod.ext_iff]

/-- **Marginal distribution.** Let `(X_1, ..., X_n)` be a random vector. The marginals of
`(X_1, ..., X_n)` are the distributions of the coordinates `X_i`; for a pair `(X, Y)` they are
the distributions of `X` and of `Y`.

In Lean: the marginal number `i` is the image of the law of the vector under the coordinate
map, and `jdMarginal_eq` shows that it is the law of `X_i`. -/
@[book "def:marginal"]
noncomputable def jdMarginal {ι : Type*} (P : Measure Ω) (X : ι → Ω → ℝ) (i : ι) : Measure ℝ :=
  (P.map (jdRandomVector X)).map fun x => x i

theorem jdMarginal_eq {ι : Type*} (P : Measure Ω) {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (i : ι) : jdMarginal P X i = rvDistribution P (X i) := by
  rw [jdMarginal, Measure.map_map (measurable_pi_apply i) (jdRandomVector_measurable hX)]
  rfl

/-- The sum of the probabilities of `A ∩ {Y = y}` over the values `y` of `Y` is `P(A)`. -/
theorem jd_hasSum_fiber (P : Measure Ω) [IsFiniteMeasure P] {A : Set Ω} (hA : MeasurableSet A)
    {Y : Ω → ℝ} (hY : Measurable Y) {S : Set ℝ} (hS : S.Countable) (h0 : ∀ᵐ ω ∂P, Y ω ∈ S) :
    HasSum (fun y : S => P.real (A ∩ Y ⁻¹' {(y : ℝ)})) (P.real A) := by
  have : Countable S := hS.to_subtype
  have hU : (⋃ y : S, A ∩ Y ⁻¹' {(y : ℝ)}) = A ∩ Y ⁻¹' S := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨y, hA', hy⟩
      exact ⟨hA', hy ▸ y.2⟩
    · rintro ⟨hA', hy⟩
      exact ⟨⟨Y ω, hy⟩, hA', rfl⟩
  have hsum : ∑' y : S, P (A ∩ Y ⁻¹' {(y : ℝ)}) = P A := by
    rw [← measure_iUnion (fun i j hij => Disjoint.mono inter_subset_right inter_subset_right
        (exIsDiscrete_disjoint Y S hij)) (fun y => hA.inter (hY (measurableSet_singleton _))), hU,
      measure_inter_conull (t := Y ⁻¹' S) (ae_iff.1 h0)]
  have hne : ∑' y : S, P (A ∩ Y ⁻¹' {(y : ℝ)}) ≠ ∞ := by
    rw [hsum]
    exact measure_ne_top _ _
  have h1 := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), hsum] at h1
  exact h1

/-- **Marginal pmfs.** Let `(X, Y)` be discrete with the values in `S_1 × S_2`. Then
`p_X(x) = ∑_{y ∈ S_2} p_{X,Y}(x, y)` and `p_Y(y) = ∑_{x ∈ S_1} p_{X,Y}(x, y)`.

In Lean: the vector takes its values in `S_1 × S_2` with the probability 1, and the sums are
`HasSum` statements over the countable sets. -/
@[book "prop:jd-marginal-pmf"]
theorem jd_marginal_pmf (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) {S₁ S₂ : Set ℝ} (hS₁ : S₁.Countable)
    (hS₂ : S₂.Countable) (h : ∀ᵐ ω ∂P, X ω ∈ S₁ ∧ Y ω ∈ S₂) :
    (∀ x, HasSum (fun y : S₂ => jdJointPmf P X Y x y) (rvPmf P X x)) ∧
      ∀ y, HasSum (fun x : S₁ => jdJointPmf P X Y x y) (rvPmf P Y y) := by
  refine ⟨fun x => jd_hasSum_fiber P (hX (measurableSet_singleton x)) hY hS₂
    (h.mono fun _ hω => hω.2), fun y => ?_⟩
  have h1 := jd_hasSum_fiber P (hY (measurableSet_singleton y)) hX hS₁ (h.mono fun _ hω => hω.1)
  have e : (fun x : S₁ => jdJointPmf P X Y x y) =
      fun x : S₁ => P.real (Y ⁻¹' {y} ∩ X ⁻¹' {(x : ℝ)}) := by
    funext x
    unfold jdJointPmf
    congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact and_comm
  rw [e]
  exact h1

/-- **Joint density.** A joint density of a random vector `(X, Y)` is a piecewise continuous
function `f : ℝ² → [0, ∞)` such that `P(a < X ≤ b, c < Y ≤ d) = ∫_a^b ∫_c^d f(x, y) dy dx` for
all `a < b` and `c < d`.

In Lean: `f` is any nonnegative function that is integrable on the rectangles, and the double
integral is the integral over the rectangle `(a, b] × (c, d]` of the plane. -/
@[book "def:joint-density"]
def JdIsJointDensity (P : Measure Ω) (X Y : Ω → ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  (∀ z, 0 ≤ f z) ∧ ∀ a b c d : ℝ, a < b → c < d →
    IntegrableOn f (Ioc a b ×ˢ Ioc c d) ∧
      P.real {ω | (a < X ω ∧ X ω ≤ b) ∧ (c < Y ω ∧ Y ω ≤ d)} = ∫ z in Ioc a b ×ˢ Ioc c d, f z

/-- **Joint density.** A joint density of `(X_1, ..., X_n)` is defined in the same way with boxes
in `ℝⁿ`.

In Lean: the variables are indexed by a finite type `ι`, and a box is a product of the intervals
`(a_i, b_i]`. -/
@[book "def:joint-density"]
def JdIsJointDensityN {ι : Type*} [Fintype ι] (P : Measure Ω) (X : ι → Ω → ℝ)
    (f : (ι → ℝ) → ℝ) : Prop :=
  (∀ z, 0 ≤ f z) ∧ ∀ a b : ι → ℝ, (∀ i, a i < b i) →
    IntegrableOn f (univ.pi fun i => Ioc (a i) (b i)) ∧
      P.real {ω | ∀ i, a i < X i ω ∧ X i ω ≤ b i} = ∫ z in univ.pi fun i => Ioc (a i) (b i), f z

/-- The law form of a joint density: the law of `(X, Y)` has the density `f` with respect to
the area. -/
def JdHasJointDensity (P : Measure Ω) (X Y : Ω → ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  Measurable X ∧ Measurable Y ∧ Measurable f ∧ (∀ z, 0 ≤ f z) ∧
    P.map (jdPair X Y) = volume.withDensity fun z => ENNReal.ofReal (f z)

/-- The half-open intervals of the line. -/
def jdIocSets : Set (Set ℝ) := {S | ∃ l u, l < u ∧ Ioc l u = S}

theorem jd_iUnion_Ioc_nat : (⋃ n : ℕ, Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) = univ := by
  refine iUnion_eq_univ_iff.2 fun x => ⟨⌈|x|⌉₊, ?_, ?_⟩
  · have h1 := neg_abs_le x
    have h2 := Nat.le_ceil |x|
    linarith
  · have h1 := le_abs_self x
    have h2 := Nat.le_ceil |x|
    linarith

theorem jd_isCountablySpanning_Ioc : IsCountablySpanning jdIocSets :=
  ⟨fun n : ℕ => Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1),
    fun n => ⟨_, _, by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)], rfl⟩, jd_iUnion_Ioc_nat⟩

/-- The rectangles `(a, b] × (c, d]` generate the Borel sets of the plane. -/
theorem jd_prod_eq_generateFrom_Ioc :
    (inferInstance : MeasurableSpace (ℝ × ℝ)) =
      MeasurableSpace.generateFrom (image2 (· ×ˢ ·) jdIocSets jdIocSets) := by
  have hR : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom jdIocSets := by
    rw [jdIocSets, ← borel_eq_generateFrom_Ioc ℝ]
    exact BorelSpace.measurable_eq
  rw [← generateFrom_prod_eq jd_isCountablySpanning_Ioc jd_isCountablySpanning_Ioc, ← hR]

/-- A joint density in the sense of the book is the density of the law of the pair, when `X`,
`Y` and `f` are measurable. -/
theorem jdHasJointDensity_iff (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    {f : ℝ × ℝ → ℝ} :
    JdHasJointDensity P X Y f ↔
      Measurable X ∧ Measurable Y ∧ Measurable f ∧ JdIsJointDensity P X Y f := by
  constructor
  · rintro ⟨hX, hY, hf, hf0, hmap⟩
    have hp := jdPair_measurable hX hY
    refine ⟨hX, hY, hf, hf0, fun a b c d _ _ => ?_⟩
    have hR : MeasurableSet (Ioc a b ×ˢ Ioc c d) := measurableSet_Ioc.prod measurableSet_Ioc
    have hlaw : P (jdPair X Y ⁻¹' (Ioc a b ×ˢ Ioc c d)) =
        ∫⁻ z in Ioc a b ×ˢ Ioc c d, ENNReal.ofReal (f z) := by
      rw [← Measure.map_apply hp hR, hmap, withDensity_apply _ hR]
    refine ⟨⟨hf.aestronglyMeasurable, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0), ← hlaw]
      exact measure_lt_top _ _
    · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable, ← hlaw]
      rfl
  · rintro ⟨hX, hY, hf, hd⟩
    have hp := jdPair_measurable hX hY
    refine ⟨hX, hY, hf, hd.1, ?_⟩
    refine Measure.ext_of_generateFrom_of_iUnion _
      (fun n : ℕ => Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1))
      jd_prod_eq_generateFrom_Ioc ((isPiSystem_Ioc id id).prod (isPiSystem_Ioc id id)) ?_
      (fun n => ⟨_, ⟨_, _, by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)], rfl⟩, _,
        ⟨_, _, by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)], rfl⟩, rfl⟩)
      (fun _ => measure_ne_top _ _) ?_
    · rw [← univ_prod_univ, ← jd_iUnion_Ioc_nat]
      have hsub := subset_iUnion (fun n : ℕ => Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1))
      refine Subset.antisymm (iUnion_subset fun n => prod_mono (hsub n) (hsub n)) ?_
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨m, hm⟩ := mem_iUnion.1 hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      refine mem_iUnion.2 ⟨max m k, ⟨?_, ?_⟩⟩
      · have h1 : (m : ℝ) ≤ (max m k : ℕ) := by exact_mod_cast le_max_left m k
        exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
      · have h1 : (k : ℝ) ≤ (max m k : ℕ) := by exact_mod_cast le_max_right m k
        exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    · rintro _ ⟨_, ⟨a, b, hab, rfl⟩, _, ⟨c, d, hcd, rfl⟩, rfl⟩
      have hR : MeasurableSet (Ioc a b ×ˢ Ioc c d) := measurableSet_Ioc.prod measurableSet_Ioc
      obtain ⟨hint, heq⟩ := hd.2 a b c d hab hcd
      rw [Measure.map_apply hp hR, withDensity_apply _ hR,
        ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => hd.1 z), ← heq]
      exact (ofReal_measureReal (measure_ne_top _ _)).symm

/-- For a nonnegative `f` of finite integral on the plane, the slices `y ↦ f(x, y)` are
integrable for almost every `x`, and the integral of a slice agrees with its lower integral. -/
theorem jd_slice_ofReal_integral {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hfin : ∫⁻ z, ENNReal.ofReal (f z) ≠ ∞) :
    ∀ᵐ x, ENNReal.ofReal (∫ y, f (x, y)) = ∫⁻ y, ENNReal.ofReal (f (x, y)) := by
  have hm : Measurable fun x => ∫⁻ y, ENNReal.ofReal (f (x, y)) :=
    hf.ennreal_ofReal.lintegral_prod_right'
  have htot : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f (x, y)) ≠ ∞ := by
    rwa [Measure.volume_eq_prod, lintegral_prod _ hf.ennreal_ofReal.aemeasurable] at hfin
  filter_upwards [ae_lt_top hm htot] with x hx
  have hint : Integrable (fun y => f (x, y)) := by
    refine ⟨(hf.comp measurable_prodMk_left).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => hf0 _)]
    exact hx
  exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => hf0 _)

/-- The same with the roles of the two variables exchanged. -/
theorem jd_slice_ofReal_integral' {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hfin : ∫⁻ z, ENNReal.ofReal (f z) ≠ ∞) :
    ∀ᵐ y, ENNReal.ofReal (∫ x, f (x, y)) = ∫⁻ x, ENNReal.ofReal (f (x, y)) := by
  have hm : Measurable fun y => ∫⁻ x, ENNReal.ofReal (f (x, y)) :=
    hf.ennreal_ofReal.lintegral_prod_left'
  have htot : ∫⁻ y, ∫⁻ x, ENNReal.ofReal (f (x, y)) ≠ ∞ := by
    rwa [Measure.volume_eq_prod, lintegral_prod_symm _ hf.ennreal_ofReal.aemeasurable] at hfin
  filter_upwards [ae_lt_top hm htot] with y hy
  have hint : Integrable (fun x => f (x, y)) := by
    refine ⟨(hf.comp measurable_prodMk_right).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => hf0 _)]
    exact hy
  exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => hf0 _)

/-- A density of a probability law has the total mass 1. -/
theorem jd_lintegral_density_eq_one (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    {f : ℝ × ℝ → ℝ} (h : JdHasJointDensity P X Y f) : ∫⁻ z, ENNReal.ofReal (f z) = 1 := by
  obtain ⟨hX, hY, -, -, hmap⟩ := h
  have h1 : (P.map (jdPair X Y)) univ = 1 := by
    rw [Measure.map_apply (jdPair_measurable hX hY) MeasurableSet.univ, preimage_univ,
      measure_univ]
  rwa [hmap, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1

/-- **Marginal densities.** Let `(X, Y)` have the joint density `f`. Then `X` and `Y` have
densities, and `f_X(x) = ∫ f(x, y) dy`, `f_Y(y) = ∫ f(x, y) dx` are densities of `X` and `Y`.

In Lean: the joint density is in the law form `JdHasJointDensity`, and the densities are in the
sense `ExHasDensity` of Chapter 4. -/
@[book "prop:jd-marginal-density"]
theorem jd_marginal_density (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    {f : ℝ × ℝ → ℝ} (h : JdHasJointDensity P X Y f) :
    ExHasDensity P X (fun x => ∫ y, f (x, y)) ∧ ExHasDensity P Y (fun y => ∫ x, f (x, y)) := by
  have hone := jd_lintegral_density_eq_one P h
  obtain ⟨hX, hY, hf, hf0, hmap⟩ := h
  have hp := jdPair_measurable hX hY
  have hfin : ∫⁻ z, ENNReal.ofReal (f z) ≠ ∞ := by
    rw [hone]
    exact ENNReal.one_ne_top
  refine ⟨⟨hX, hf.stronglyMeasurable.integral_prod_right'.measurable,
    fun x => integral_nonneg fun y => hf0 _, ?_⟩,
    ⟨hY, hf.stronglyMeasurable.integral_prod_left'.measurable,
    fun y => integral_nonneg fun x => hf0 _, ?_⟩⟩
  · ext A hA
    have hpre : X ⁻¹' A = jdPair X Y ⁻¹' (A ×ˢ univ) := by
      ext ω
      simp
    rw [Measure.map_apply hX hA, withDensity_apply _ hA, hpre,
      ← Measure.map_apply hp (hA.prod MeasurableSet.univ), hmap,
      withDensity_apply _ (hA.prod MeasurableSet.univ), Measure.volume_eq_prod,
      setLIntegral_prod _ hf.ennreal_ofReal.aemeasurable]
    simp only [Measure.restrict_univ]
    exact lintegral_congr_ae (ae_restrict_of_ae
      ((jd_slice_ofReal_integral hf hf0 hfin).mono fun _ hx => hx.symm))
  · ext A hA
    have hpre : Y ⁻¹' A = jdPair X Y ⁻¹' (univ ×ˢ A) := by
      ext ω
      simp
    rw [Measure.map_apply hY hA, withDensity_apply _ hA, hpre,
      ← Measure.map_apply hp (MeasurableSet.univ.prod hA), hmap,
      withDensity_apply _ (MeasurableSet.univ.prod hA), Measure.volume_eq_prod,
      setLIntegral_prod_symm _ hf.ennreal_ofReal.aemeasurable]
    simp only [Measure.restrict_univ]
    exact lintegral_congr_ae (ae_restrict_of_ae
      ((jd_slice_ofReal_integral' hf hf0 hfin).mono fun _ hx => hx.symm))

section DiscreteVector

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω}
  {Z : Ω → α} {S : Set α}

/-- The lower integral of `g(Z)` for a discrete `Z` is a sum over the values of `Z`. -/
theorem jd_lintegral_discrete (hZ : Measurable Z) (hS : S.Countable) (h0 : ∀ᵐ ω ∂P, Z ω ∈ S)
    (g : α → ℝ≥0∞) : ∫⁻ ω, g (Z ω) ∂P = ∑' z : S, g z * P (Z ⁻¹' {(z : α)}) := by
  have : Countable S := hS.to_subtype
  have hU : (⋃ z : S, Z ⁻¹' {(z : α)}) = Z ⁻¹' S := by
    ext ω
    simp
  have hres : P.restrict (⋃ z : S, Z ⁻¹' {(z : α)}) = P := by
    rw [hU]
    exact Measure.restrict_eq_self_of_ae_mem h0
  have hdisj : Pairwise (Function.onFun Disjoint fun z : S => Z ⁻¹' {(z : α)}) :=
    fun _ _ hxy => (Set.disjoint_singleton.2 fun h => hxy (Subtype.ext h)).preimage Z
  calc ∫⁻ ω, g (Z ω) ∂P = ∫⁻ ω in ⋃ z : S, Z ⁻¹' {(z : α)}, g (Z ω) ∂P := by rw [hres]
    _ = ∑' z : S, ∫⁻ ω in Z ⁻¹' {(z : α)}, g (Z ω) ∂P :=
        lintegral_iUnion (fun _ => hZ (measurableSet_singleton _)) hdisj _
    _ = ∑' z : S, g z * P (Z ⁻¹' {(z : α)}) := by
        congr 1
        ext z
        rw [setLIntegral_congr_fun (g := fun _ => g z) (hZ (measurableSet_singleton _))
          (fun ω hω => by simp only [mem_preimage, mem_singleton_iff] at hω; rw [hω]),
          setLIntegral_const]

/-- The integral of `g(Z)` for a discrete `Z` is a sum over the values of `Z`. -/
theorem jd_integral_discrete (hZ : Measurable Z) (hS : S.Countable) (h0 : ∀ᵐ ω ∂P, Z ω ∈ S)
    (g : α → ℝ) (hg : Integrable (fun ω => g (Z ω)) P) :
    ∫ ω, g (Z ω) ∂P = ∑' z : S, g z * P.real (Z ⁻¹' {(z : α)}) := by
  have : Countable S := hS.to_subtype
  have hU : (⋃ z : S, Z ⁻¹' {(z : α)}) = Z ⁻¹' S := by
    ext ω
    simp
  have hres : P.restrict (⋃ z : S, Z ⁻¹' {(z : α)}) = P := by
    rw [hU]
    exact Measure.restrict_eq_self_of_ae_mem h0
  have hdisj : Pairwise (Function.onFun Disjoint fun z : S => Z ⁻¹' {(z : α)}) :=
    fun _ _ hxy => (Set.disjoint_singleton.2 fun h => hxy (Subtype.ext h)).preimage Z
  calc ∫ ω, g (Z ω) ∂P = ∫ ω in ⋃ z : S, Z ⁻¹' {(z : α)}, g (Z ω) ∂P := by rw [hres]
    _ = ∑' z : S, ∫ ω in Z ⁻¹' {(z : α)}, g (Z ω) ∂P :=
        integral_iUnion (fun _ => hZ (measurableSet_singleton _)) hdisj hg.integrableOn
    _ = ∑' z : S, g z * P.real (Z ⁻¹' {(z : α)}) := by
        congr 1
        ext z
        rw [setIntegral_congr_fun (g := fun _ => g z) (hZ (measurableSet_singleton _))
          (fun ω hω => by simp only [mem_preimage, mem_singleton_iff] at hω; rw [hω]),
          setIntegral_const, smul_eq_mul, mul_comm]

end DiscreteVector

/-- **Expectation of a function of two variables, part 1.** Let `(X, Y)` be a random vector and
`g : ℝ² → ℝ` a function such that `g(X, Y)` is a random variable. If `(X, Y)` is discrete with
the values in `S`, then `g(X, Y)` is integrable exactly when
`∑_{(x, y) ∈ S} |g(x, y)| p_{X,Y}(x, y) < ∞`, and then
`E[g(X, Y)] = ∑_{(x, y) ∈ S} g(x, y) p_{X,Y}(x, y)`.

In Lean: the sum of `|g(x, y)| p_{X,Y}(x, y)` is taken in `[0, ∞]`. -/
@[book "thm:jd-lotus"]
theorem jd_lotus_discrete {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    {S : Set (ℝ × ℝ)} (hXY : JdDiscretePair P X Y S) (g : ℝ × ℝ → ℝ)
    (hg : Measurable fun ω => g (X ω, Y ω)) :
    (Integrable (fun ω => g (X ω, Y ω)) P ↔
        ∑' z : S, ENNReal.ofReal |g z| *
          ENNReal.ofReal (jdJointPmf P X Y (z : ℝ × ℝ).1 (z : ℝ × ℝ).2) < ∞) ∧
      (Integrable (fun ω => g (X ω, Y ω)) P →
        ∫ ω, g (X ω, Y ω) ∂P = ∑' z : S, g z * jdJointPmf P X Y (z : ℝ × ℝ).1 (z : ℝ × ℝ).2) := by
  obtain ⟨hX, hY, hS, h0⟩ := hXY
  have hZ := jdPair_measurable hX hY
  have e : ∀ z : S, ENNReal.ofReal (jdJointPmf P X Y (z : ℝ × ℝ).1 (z : ℝ × ℝ).2) =
      P (jdPair X Y ⁻¹' {(z : ℝ × ℝ)}) := fun z => by
    rw [jdJointPmf_eq]
    exact ofReal_measureReal
  simp_rw [e, jdJointPmf_eq]
  refine ⟨?_, jd_integral_discrete hZ hS h0 g⟩
  have hlin : ∫⁻ ω, ENNReal.ofReal |g (X ω, Y ω)| ∂P =
      ∑' z : S, ENNReal.ofReal |g z| * P (jdPair X Y ⁻¹' {(z : ℝ × ℝ)}) :=
    jd_lintegral_discrete hZ hS h0 fun z => ENNReal.ofReal |g z|
  rw [← hlin, Integrable, hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, hg.aestronglyMeasurable, true_and]

/-- **Expectation of a function of two variables, part 2.** If `(X, Y)` has the joint density `f`
and `g` is piecewise continuous, then `g(X, Y)` is integrable exactly when `∬ |g| f < ∞`, and
then `E[g(X, Y)] = ∬_{ℝ²} g(x, y) f(x, y) dx dy`.

In Lean: `g` is any measurable function, the joint density is in the law form
`JdHasJointDensity`, and the integral of `|g| f` is taken in `[0, ∞]`. -/
@[book "thm:jd-lotus"]
theorem jd_lotus_density {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    {f : ℝ × ℝ → ℝ} (h : JdHasJointDensity P X Y f) (g : ℝ × ℝ → ℝ) (hg : Measurable g) :
    (Integrable (fun ω => g (X ω, Y ω)) P ↔ ∫⁻ z, ENNReal.ofReal (|g z| * f z) < ∞) ∧
      (Integrable (fun ω => g (X ω, Y ω)) P → ∫ ω, g (X ω, Y ω) ∂P = ∫ z, g z * f z) := by
  obtain ⟨hX, hY, hfm, hf0, hmap⟩ := h
  have hXY := jdPair_measurable hX hY
  have hgX : Measurable fun ω => g (X ω, Y ω) := hg.comp hXY
  refine ⟨?_, fun _ => ?_⟩
  · have hlin : ∫⁻ ω, ENNReal.ofReal |g (X ω, Y ω)| ∂P =
        ∫⁻ z, ENNReal.ofReal (|g z| * f z) := by
      have hm : Measurable fun z => ENNReal.ofReal |g z| :=
        (continuous_abs.measurable.comp hg).ennreal_ofReal
      rw [← lintegral_map hm hXY, hmap,
        lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal hm]
      refine lintegral_congr fun z => ?_
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (hf0 z), mul_comm]
    rw [← hlin, Integrable, hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs, hgX.aestronglyMeasurable, true_and]
  · rw [← integral_map hXY.aemeasurable hg.aestronglyMeasurable, hmap,
      integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ENNReal.toReal_ofReal (hf0 z), smul_eq_mul, mul_comm]

/-! ### Independence -/

/-- **Independent random variables.** Random variables `X_1, ..., X_n` on one probability space
are independent random variables if
`P(X_1 ∈ B_1, ..., X_n ∈ B_n) = P(X_1 ∈ B_1) ⋯ P(X_n ∈ B_n)` for all Borel sets
`B_1, ..., B_n ⊆ ℝ`.

In Lean: the variables are indexed by a finite type `ι`. -/
@[book "def:independent-random-variables"]
def JdIndependent {ι : Type*} [Fintype ι] (P : Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  ∀ B : ι → Set ℝ, (∀ i, MeasurableSet (B i)) → P (⋂ i, X i ⁻¹' B i) = ∏ i, P (X i ⁻¹' B i)

/-- **Independent random variables.** An infinite family of random variables is independent if
each finite subfamily is independent.

In Lean: the family is indexed by any type `ι`, and a finite subfamily by a `Finset ι`. -/
@[book "def:independent-random-variables"]
def JdIndependentFamily {ι : Type*} (P : Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  ∀ (S : Finset ι) (B : ι → Set ℝ), (∀ i ∈ S, MeasurableSet (B i)) →
    P (⋂ i ∈ S, X i ⁻¹' B i) = ∏ i ∈ S, P (X i ⁻¹' B i)

/-- The independence of a family is the independence `iIndepFun` of Mathlib. -/
theorem jdIndependentFamily_iff {ι : Type*} (P : Measure Ω) (X : ι → Ω → ℝ) :
    JdIndependentFamily P X ↔ iIndepFun X P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  exact ⟨fun h S _ hB => h S _ hB, fun h S _ hB => h S hB⟩

/-- For finitely many variables, the independence is the independence `iIndepFun` of Mathlib. -/
theorem jdIndependent_iff {ι : Type*} [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) : JdIndependent P X ↔ iIndepFun X P := by
  classical
  rw [← jdIndependentFamily_iff]
  constructor
  · intro h S B hB
    have h1 := h (fun i => if i ∈ S then B i else univ) fun i => by
      split_ifs with hi
      · exact hB i hi
      · exact MeasurableSet.univ
    have e1 : (⋂ i, X i ⁻¹' (if i ∈ S then B i else univ)) = ⋂ i ∈ S, X i ⁻¹' B i := by
      ext ω
      simp only [mem_iInter, mem_preimage]
      constructor
      · intro hω i hi
        simpa [hi] using hω i
      · intro hω i
        split_ifs with hi
        · exact hω i hi
        · exact mem_univ _
    rw [e1] at h1
    rw [h1]
    calc ∏ i, P (X i ⁻¹' (if i ∈ S then B i else univ))
        = ∏ i ∈ S, P (X i ⁻¹' (if i ∈ S then B i else univ)) :=
          (Finset.prod_subset (Finset.subset_univ S) fun i _ hi => by simp [hi]).symm
      _ = ∏ i ∈ S, P (X i ⁻¹' B i) := Finset.prod_congr rfl fun i hi => by simp [hi]
  · intro h B hB
    have h1 := h Finset.univ B fun i _ => hB i
    simpa using h1

/-- The half-lines `(-∞, n]` as spanning sets of finite measure for a finite measure on the
line. -/
noncomputable def jdSpanIic (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.FiniteSpanningSetsIn (range (Iic : ℝ → Set ℝ)) where
  set n := Iic (n : ℝ)
  set_mem _ := mem_range_self _
  finite _ := measure_lt_top _ _
  spanning := iUnion_eq_univ_iff.2 fun x => ⟨⌈x⌉₊, Nat.le_ceil x⟩

/-- **Independence from distribution functions.** Random variables `X_1, ..., X_n` are
independent exactly when their joint distribution function is the product of the marginal
ones: `P(X_1 ≤ x_1, ..., X_n ≤ x_n) = F_{X_1}(x_1) ⋯ F_{X_n}(x_n)` for all `x_1, ..., x_n ∈ ℝ`.

In Lean: the variables are indexed by a finite type `ι`. -/
@[book "thm:jd-independence-criterion"]
theorem jd_independence_criterion {ι : Type*} [Fintype ι] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    JdIndependent P X ↔ ∀ x : ι → ℝ, jdJointCdfN P X x = ∏ i, rvCdf P (X i) (x i) := by
  constructor
  · intro h x
    have h1 := h (fun i => Iic (x i)) fun i => measurableSet_Iic
    have e : {ω | ∀ i, X i ω ≤ x i} = ⋂ i, X i ⁻¹' Iic (x i) := by
      ext ω
      simp
    rw [jdJointCdfN, e, measureReal_def, h1, ENNReal.toReal_prod]
    rfl
  · intro h
    classical
    rw [jdIndependent_iff, iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable]
    refine (Measure.pi_eq_generateFrom (C := fun _ => range (Iic : ℝ → Set ℝ))
      (fun _ => ?_) (fun _ => isPiSystem_Iic) (fun _ => jdSpanIic _) ?_).symm
    · rw [← borel_eq_generateFrom_Iic]
      exact BorelSpace.measurable_eq.symm
    · intro s hs
      choose x hx using hs
      obtain rfl : s = fun i => Iic (x i) := funext fun i => (hx i).symm
      have hm : Measurable fun ω i => X i ω := Measurable.of_eval hX
      have e : (fun ω i => X i ω) ⁻¹' univ.pi (fun i => Iic (x i)) = {ω | ∀ i, X i ω ≤ x i} := by
        ext ω
        simp [Pi.le_def]
      rw [Measure.map_apply hm (MeasurableSet.univ_pi fun _ => measurableSet_Iic), e]
      simp_rw [Measure.map_apply (hX _) measurableSet_Iic]
      have h1 := h x
      rw [jdJointCdfN, measureReal_def] at h1
      simp only [rvCdf, measureReal_def] at h1
      rw [← ENNReal.toReal_prod] at h1
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _)).1 h1

/-- Two measures that are carried by a countable set and agree on its points are equal. -/
theorem jd_measure_eq_of_countable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ ν : Measure α} {S : Set α} (hS : S.Countable) (hμ : μ Sᶜ = 0) (hν : ν Sᶜ = 0)
    (h : ∀ z ∈ S, μ {z} = ν {z}) : μ = ν := by
  ext A hA
  have key : ∀ ρ : Measure α, ρ Sᶜ = 0 → ρ A = ∑' z : ↥(A ∩ S), ρ {(z : α)} := by
    intro ρ hρ
    rw [← measure_inter_conull hρ]
    have hAS : (A ∩ S).Countable := hS.mono inter_subset_right
    have h1 := tsum_measure_preimage_singleton (μ := ρ) hAS (f := id)
      fun y _ => measurableSet_singleton y
    simpa using h1.symm
  rw [key μ hμ, key ν hν]
  exact tsum_congr fun z => h z z.2.2

/-- **Independence and the product of marginals, part 1.** Discrete random variables `X` and `Y`
are independent exactly when `p_{X,Y}(x, y) = p_X(x) p_Y(y)` for all `x` and `y`.

In Lean: the independence is `IndepFun` of Mathlib. -/
@[book "thm:independence-product-density"]
theorem jd_independent_iff_pmf {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    {S₁ S₂ : Set ℝ} (hdX : ExIsDiscrete P X S₁) (hdY : ExIsDiscrete P Y S₂) :
    IndepFun X Y P ↔ ∀ x y, jdJointPmf P X Y x y = rvPmf P X x * rvPmf P Y y := by
  obtain ⟨hX, hS₁, hd1⟩ := hdX
  obtain ⟨hY, hS₂, hd2⟩ := hdY
  constructor
  · intro h x y
    have h1 := (indepFun_iff_measure_inter_preimage_eq_mul.1 h) {x} {y}
      (measurableSet_singleton x) (measurableSet_singleton y)
    change (P (X ⁻¹' {x} ∩ Y ⁻¹' {y})).toReal =
      (P (X ⁻¹' {x})).toReal * (P (Y ⁻¹' {y})).toReal
    rw [h1, ENNReal.toReal_mul]
  · intro h
    rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    have n1 : P (X ⁻¹' S₁ᶜ) = 0 := ae_iff.1 hd1
    have n2 : P (Y ⁻¹' S₂ᶜ) = 0 := ae_iff.1 hd2
    refine jd_measure_eq_of_countable (hS₁.prod hS₂) ?_ ?_ ?_
    · rw [Measure.map_apply (hX.prodMk hY) (hS₁.prod hS₂).measurableSet.compl]
      exact ae_iff.1 (hd1.and hd2)
    · rw [compl_prod_eq_union]
      refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, Measure.map_apply hX hS₁.measurableSet.compl, n1, zero_mul]
      · rw [Measure.prod_prod, Measure.map_apply hY hS₂.measurableSet.compl, n2, mul_zero]
    · rintro ⟨x, y⟩ -
      have hsing : ({(x, y)} : Set (ℝ × ℝ)) = {x} ×ˢ {y} := singleton_prod_singleton.symm
      rw [Measure.map_apply (hX.prodMk hY) (measurableSet_singleton _), hsing, Measure.prod_prod,
        Measure.map_apply hX (measurableSet_singleton _),
        Measure.map_apply hY (measurableSet_singleton _)]
      have h1 := h x y
      change (P (X ⁻¹' {x} ∩ Y ⁻¹' {y})).toReal =
        (P (X ⁻¹' {x})).toReal * (P (Y ⁻¹' {y})).toReal at h1
      rw [← ENNReal.toReal_mul] at h1
      change P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = P (X ⁻¹' {x}) * P (Y ⁻¹' {y})
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 h1

/-- **Independence and the product of marginals, part 2.** Let `X` and `Y` have the densities
`f_X` and `f_Y`. If `X` and `Y` are independent, then `f(x, y) = f_X(x) f_Y(y)` is a joint density
of `(X, Y)`.

In Lean: the joint density is in the law form `JdHasJointDensity`. -/
@[book "thm:independence-product-density"]
theorem jd_independent_density_mul {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    {fX fY : ℝ → ℝ} (h : IndepFun X Y P) (hdX : ExHasDensity P X fX)
    (hdY : ExHasDensity P Y fY) : JdHasJointDensity P X Y fun z => fX z.1 * fY z.2 := by
  obtain ⟨hX, hfX, hfX0, hmX⟩ := hdX
  obtain ⟨hY, hfY, hfY0, hmY⟩ := hdY
  refine ⟨hX, hY, (hfX.comp measurable_fst).mul (hfY.comp measurable_snd),
    fun z => mul_nonneg (hfX0 _) (hfY0 _), ?_⟩
  change P.map (fun ω => (X ω, Y ω)) = _
  rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 h, hmX, hmY,
    prod_withDensity hfX.ennreal_ofReal hfY.ennreal_ofReal, ← Measure.volume_eq_prod]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (hfX0 _)).symm

theorem jd_ne_of_mul_eq_one {a b : ℝ≥0∞} (h : a * b = 1) : a ≠ 0 ∧ a ≠ ∞ ∧ b ≠ 0 ∧ b ≠ ∞ := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact zero_ne_one h
  have hb : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h
    exact zero_ne_one h
  refine ⟨ha, ?_, hb, ?_⟩
  · rintro rfl
    rw [ENNReal.mul_eq_top.2 (Or.inr ⟨rfl, hb⟩)] at h
    exact ENNReal.top_ne_one h
  · rintro rfl
    rw [ENNReal.mul_eq_top.2 (Or.inl ⟨ha, rfl⟩)] at h
    exact ENNReal.top_ne_one h

/-- A random variable whose law is a multiple `a` of the law with the density `g` has the
density `a g`. -/
theorem jd_exHasDensity_smul {P : Measure Ω} {X : Ω → ℝ} (hX : Measurable X) {g : ℝ → ℝ}
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {a : ℝ≥0∞} (ha : a ≠ ∞)
    (h : P.map X = a • volume.withDensity fun x => ENNReal.ofReal (g x)) :
    ExHasDensity P X fun x => a.toReal * g x := by
  refine ⟨hX, hg.const_mul _, fun x => mul_nonneg ENNReal.toReal_nonneg (hg0 x), ?_⟩
  rw [h, ← withDensity_smul _ hg.ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ha]

/-- **Independence and the product of marginals, part 3.** If `(X, Y)` has a joint density of
the form `f(x, y) = g(x) h(y)` with `g, h ≥ 0`, then `X` and `Y` are independent, and
`f_X = c g`, `f_Y = h / c` for a constant `c > 0`.

In Lean: `g` and `h` are measurable, and the joint density is in the law form
`JdHasJointDensity`. -/
@[book "thm:independence-product-density"]
theorem jd_density_mul_independent {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h) (hg0 : ∀ x, 0 ≤ g x)
    (hh0 : ∀ y, 0 ≤ h y) (hd : JdHasJointDensity P X Y fun z => g z.1 * h z.2) :
    IndepFun X Y P ∧ ∃ c : ℝ, 0 < c ∧ ExHasDensity P X (fun x => c * g x) ∧
      ExHasDensity P Y (fun y => h y / c) := by
  have hone := jd_lintegral_density_eq_one P hd
  obtain ⟨hX, hY, -, -, hmap⟩ := hd
  have hp := jdPair_measurable hX hY
  have hprod : P.map (jdPair X Y) = (volume.withDensity fun x => ENNReal.ofReal (g x)).prod
      (volume.withDensity fun y => ENNReal.ofReal (h y)) := by
    rw [hmap, prod_withDensity hg.ennreal_ofReal hh.ennreal_ofReal, ← Measure.volume_eq_prod]
    congr 1
    funext z
    exact ENNReal.ofReal_mul (hg0 _)
  have hGH : (∫⁻ x, ENNReal.ofReal (g x)) * ∫⁻ y, ENNReal.ofReal (h y) = 1 := by
    rw [← lintegral_prod_mul hg.ennreal_ofReal.aemeasurable hh.ennreal_ofReal.aemeasurable,
      ← Measure.volume_eq_prod, ← hone]
    exact lintegral_congr fun z => (ENNReal.ofReal_mul (hg0 _)).symm
  obtain ⟨G, hG⟩ : ∃ G, ∫⁻ x, ENNReal.ofReal (g x) = G := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, ∫⁻ y, ENNReal.ofReal (h y) = H := ⟨_, rfl⟩
  rw [hG, hH] at hGH
  obtain ⟨hG0, hGt, hH0, hHt⟩ := jd_ne_of_mul_eq_one hGH
  have hmX : P.map X = H • volume.withDensity fun x => ENNReal.ofReal (g x) := by
    have e : P.map X = (P.map (jdPair X Y)).map Prod.fst := by
      rw [Measure.map_map measurable_fst hp]
      rfl
    rw [e, hprod, Measure.map_fst_prod, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hH]
  have hmY : P.map Y = G • volume.withDensity fun y => ENNReal.ofReal (h y) := by
    have e : P.map Y = (P.map (jdPair X Y)).map Prod.snd := by
      rw [Measure.map_map measurable_snd hp]
      rfl
    rw [e, hprod, Measure.map_snd_prod, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hG]
  have hc : G.toReal * H.toReal = 1 := by
    rw [← ENNReal.toReal_mul, hGH, ENNReal.toReal_one]
  have hcpos : 0 < H.toReal := ENNReal.toReal_pos hH0 hHt
  refine ⟨(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).2 ?_,
    H.toReal, hcpos, jd_exHasDensity_smul hX hg hg0 hHt hmX, ?_⟩
  · change P.map (jdPair X Y) = _
    rw [hmX, hmY, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, mul_comm H G, hGH,
      one_smul, hprod]
  · have e : (fun y => h y / H.toReal) = fun y => G.toReal * h y := by
      funext y
      rw [div_eq_iff hcpos.ne']
      linear_combination -(h y) * hc
    rw [e]
    exact jd_exHasDensity_smul hY hh hh0 hGt hmY

/-- **Functions of independent variables, part 1.** Let `X_1, ..., X_n` be independent, and let
`g_1, ..., g_n : ℝ → ℝ` be functions such that each `g_i⁻¹(B)` is a Borel set when `B` is. Then
`g_1(X_1), ..., g_n(X_n)` are independent.

In Lean: the functions `g_i` are measurable. -/
@[book "prop:jd-functions-independent"]
theorem jd_functions_independent {ι : Type*} [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (h : JdIndependent P X) {g : ι → ℝ → ℝ} (hg : ∀ i, Measurable (g i)) :
    JdIndependent P fun i => g i ∘ X i := by
  rw [jdIndependent_iff] at h ⊢
  exact h.comp g hg

/-- **Functions of independent variables, part 2.** If the variables are discrete, then also,
for `1 ≤ k < n`, any function of `(X_1, ..., X_k)` is independent of any function of
`(X_{k+1}, ..., X_n)`.

In Lean: the two blocks are any two disjoint sets `S` and `T` of indices, the variables need not
be discrete, and the functions `G` and `H` of the blocks are measurable.

Partial: For discrete variables the book allows any functions of the two blocks, and here the
functions must be measurable. -/
@[book "prop:jd-functions-independent"]
theorem jd_functions_independent_blocks {ι : Type*} [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (h : JdIndependent P X)
    (hX : ∀ i, Measurable (X i)) {S T : Finset ι} (hST : Disjoint S T) {G : (S → ℝ) → ℝ}
    {H : (T → ℝ) → ℝ} (hG : Measurable G) (hH : Measurable H) :
    IndepFun (fun ω => G fun i : S => X i ω) (fun ω => H fun i : T => X i ω) P := by
  rw [jdIndependent_iff] at h
  exact (h.indepFun_finset S T hST hX).comp hG hH

/-! ### Sums of independent variables -/

/-- **Convolution.** Let `p` and `q` be functions on the integers `ℤ` with `∑_j |p(j)| < ∞` and
`∑_j |q(j)| < ∞`. Their convolution is the function `(p * q)(k) = ∑_{j ∈ ℤ} p(j) q(k - j)`.

In Lean: the sum is the sum `tsum`, which is 0 when the family is not summable. -/
@[book "def:jd-convolution"]
noncomputable def jdConvZ (p q : ℤ → ℝ) (k : ℤ) : ℝ :=
  ∑' j, p j * q (k - j)

/-- **Convolution.** Let `f` and `g` be piecewise continuous functions on `ℝ` with `∫ |f| < ∞` and
`∫ |g| < ∞`. Their convolution is the function `(f * g)(s) = ∫ f(x) g(s - x) dx`, at each `s`
where the integral converges.

In Lean: `f` and `g` are any functions, and the integral is the Lebesgue integral, which is 0 at
the points where it does not converge. -/
@[book "def:jd-convolution"]
noncomputable def jdConv (f g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x, f x * g (s - x)

/-- **The pmf of a sum.** Let `X` and `Y` be independent random variables with values in `ℤ`.
Then `X + Y` has the pmf `p_{X+Y} = p_X * p_Y`:
`P(X + Y = k) = ∑_{j ∈ ℤ} P(X = j) P(Y = k - j)`.

In Lean: the variables are functions `Ω → ℤ`, and the independence is `IndepFun`. -/
@[book "prop:jd-convolution-pmf"]
theorem jd_convolution_pmf {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℤ}
    (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y P) (k : ℤ) :
    P.real {ω | X ω + Y ω = k} =
      jdConvZ (fun j => P.real {ω | X ω = j}) (fun j => P.real {ω | Y ω = j}) k := by
  have hU : {ω | X ω + Y ω = k} = ⋃ j : ℤ, (X ⁻¹' {j} ∩ Y ⁻¹' {k - j}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · intro hω
      exact ⟨X ω, rfl, by omega⟩
    · rintro ⟨j, rfl, hj⟩
      omega
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℤ => X ⁻¹' {j} ∩ Y ⁻¹' {k - j}) :=
    fun _ _ hij => Disjoint.mono inter_subset_left inter_subset_left
      ((Set.disjoint_singleton.2 hij).preimage X)
  have hm : ∀ j : ℤ, MeasurableSet (X ⁻¹' {j} ∩ Y ⁻¹' {k - j}) :=
    fun j => (hX (measurableSet_singleton _)).inter (hY (measurableSet_singleton _))
  have hP : P {ω | X ω + Y ω = k} = ∑' j : ℤ, P (X ⁻¹' {j}) * P (Y ⁻¹' {k - j}) := by
    rw [hU, measure_iUnion hdisj hm]
    congr 1
    funext j
    exact (indepFun_iff_measure_inter_preimage_eq_mul.1 h) _ _ (measurableSet_singleton _)
      (measurableSet_singleton _)
  unfold jdConvZ
  rw [measureReal_def, hP, ENNReal.tsum_toReal_eq fun j =>
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  congr 1
  funext j
  rw [ENNReal.toReal_mul]
  rfl

/-- **Sums of independent Poisson variables, part 1.** Let `X ~ Poisson(λ)` and
`Y ~ Poisson(μ)` be independent. Then `X + Y ~ Poisson(λ + μ)`.

In Lean: the variables are functions `Ω → ℕ`, the rates are in `ℝ≥0`, and the Poisson law is
`poissonMeasure` of Mathlib. -/
@[book "thm:jd-poisson-sum"]
theorem jd_poisson_sum {P : Measure Ω} {X Y : Ω → ℕ} {r₁ r₂ : ℝ≥0} (h : IndepFun X Y P)
    (hX : HasLaw X (poissonMeasure r₁) P) (hY : HasLaw Y (poissonMeasure r₂) P) :
    HasLaw (X + Y) (poissonMeasure (r₁ + r₂)) P :=
  h.hasLaw_add_poissonMeasure hX hY

/-- **Sums of independent Poisson variables, part 2.** If `X_1, ..., X_n` are independent and
`X_i ~ Poisson(λ_i)`, then `X_1 + ⋯ + X_n ~ Poisson(λ_1 + ⋯ + λ_n)`.

In Lean: the variables are a family `X : ι → Ω → ℕ` with the independence `iIndepFun`, and the
sum is over a nonempty `Finset ι`. -/
@[book "thm:jd-poisson-sum"]
theorem jd_poisson_sum_finset {ι : Type*} {P : Measure Ω} {X : ι → Ω → ℕ} {r : ι → ℝ≥0}
    (h : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (hX : ∀ i, HasLaw (X i) (poissonMeasure (r i)) P) (s : Finset ι) (hs : s.Nonempty) :
    HasLaw (∑ i ∈ s, X i) (poissonMeasure (∑ i ∈ s, r i)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hX i
    · rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (h.indepFun_finsetSum_of_notMem hm hi).symm.hasLaw_add_poissonMeasure (hX i) (ih hne)

/-- **Convolution of densities.** Let `X` and `Y` be independent, with the densities `f_X` and
`f_Y`. Then `X + Y` has the density `f_X * f_Y`: `f_{X+Y}(s) = ∫ f_X(x) f_Y(s - x) dx`.

In Lean: the densities are in the sense `ExHasDensity` of Chapter 4, and the independence is
`IndepFun`. -/
@[book "thm:convolution-density"]
theorem jd_convolution_density {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    {fX fY : ℝ → ℝ} (h : IndepFun X Y P) (hdX : ExHasDensity P X fX)
    (hdY : ExHasDensity P Y fY) : ExHasDensity P (X + Y) (jdConv fX fY) := by
  obtain ⟨hX, hfX, hfX0, hmX⟩ := hdX
  obtain ⟨hY, hfY, hfY0, hmY⟩ := hdY
  have hconv : P.map (X + Y) = volume.withDensity
      ((fun x => ENNReal.ofReal (fX x)) ⋆ₗ[volume] fun y => ENNReal.ofReal (fY y)) := by
    rw [h.map_add_eq_map_conv_map hX hY, hmX, hmY,
      conv_withDensity_eq_lconvolution hfX.ennreal_ofReal hfY.ennreal_ofReal]
  have hone : ∫⁻ s, ((fun x => ENNReal.ofReal (fX x)) ⋆ₗ[volume]
      fun y => ENNReal.ofReal (fY y)) s = 1 := by
    have h1 : (P.map (X + Y)) univ = 1 := by
      rw [Measure.map_apply (hX.add hY) MeasurableSet.univ, preimage_univ, measure_univ]
    rwa [hconv, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hmeas : Measurable
      ((fun x => ENNReal.ofReal (fX x)) ⋆ₗ[volume] fun y => ENNReal.ofReal (fY y)) := by
    have hm : Measurable fun p : ℝ × ℝ =>
        ENNReal.ofReal (fX p.2) * ENNReal.ofReal (fY (-p.2 + p.1)) :=
      (hfX.comp measurable_snd).ennreal_ofReal.mul
        (hfY.comp (measurable_snd.neg.add measurable_fst)).ennreal_ofReal
    exact hm.lintegral_prod_right'
  have hae : ∀ᵐ s, ((fun x => ENNReal.ofReal (fX x)) ⋆ₗ[volume]
      fun y => ENNReal.ofReal (fY y)) s = ENNReal.ofReal (jdConv fX fY s) := by
    filter_upwards [ae_lt_top hmeas (by rw [hone]; exact ENNReal.one_ne_top)] with s hs
    have e2 : ∀ x, ENNReal.ofReal (fX x) * ENNReal.ofReal (fY (-x + s)) =
        ENNReal.ofReal (fX x * fY (s - x)) := fun x => by
      rw [ENNReal.ofReal_mul (hfX0 _), neg_add_eq_sub]
    rw [lconvolution_def] at hs ⊢
    simp_rw [e2] at hs ⊢
    have hint : Integrable (fun x => fX x * fY (s - x)) := by
      refine ⟨(hfX.mul (hfY.comp (measurable_const.sub measurable_id))).aestronglyMeasurable,
        ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => mul_nonneg (hfX0 _) (hfY0 _))]
      exact hs
    rw [jdConv, ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => mul_nonneg (hfX0 _) (hfY0 _))]
  have hcm : Measurable (jdConv fX fY) := by
    have hm : Measurable fun p : ℝ × ℝ => fX p.2 * fY (p.1 - p.2) :=
      (hfX.comp measurable_snd).mul (hfY.comp (measurable_fst.sub measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨hX.add hY, hcm, fun s => integral_nonneg fun x => mul_nonneg (hfX0 _) (hfY0 _), ?_⟩
  rw [hconv]
  exact withDensity_congr_ae hae

/-! ### Covariance and correlation -/

/-- **Expectation of a product of independent variables.** Let `X` and `Y` be independent and
integrable. Then `XY` is integrable, and `E[XY] = E[X] E[Y]`.

In Lean: the independence is `IndepFun` of Mathlib. -/
@[book "thm:expectation-product-independent"]
theorem jd_expectation_product {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (h : IndepFun X Y P) (hX : Integrable X P) (hY : Integrable Y P) :
    Integrable (X * Y) P ∧ P[X * Y] = P[X] * P[Y] :=
  ⟨h.integrable_mul hX hY,
    h.integral_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable⟩

/-- **Expectation of a product of independent variables.** The same holds for `X, Y ≥ 0` without
the condition of integrability, with values in `[0, ∞]`.

In Lean: the variables take their values in `ℝ≥0∞`, and the expectation is the integral `∫⁻`. -/
@[book "thm:expectation-product-independent"]
theorem jd_expectation_product_nonneg {P : Measure Ω} {X Y : Ω → ℝ≥0∞} (h : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    ∫⁻ ω, X ω * Y ω ∂P = (∫⁻ ω, X ω ∂P) * ∫⁻ ω, Y ω ∂P :=
  lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hX hY h

/-- **Covariance.** Let `X` and `Y` have finite second moments, `E[X²] < ∞` and `E[Y²] < ∞`. The
covariance of `X` and `Y` is `Cov(X, Y) = E[(X - E[X])(Y - E[Y])]`.

In Lean: the number is defined for all `X` and `Y`, and the finite second moments `MemLp X 2 P`
are hypotheses of the results. It is `cov[X, Y; P]` of Mathlib (`jdCovariance_eq`). -/
@[book "def:covariance"]
noncomputable def jdCovariance (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - P[X]) * (Y ω - P[Y]) ∂P

/-- **Covariance.** If `Cov(X, Y) = 0`, the variables are uncorrelated. -/
@[book "def:covariance"]
def JdUncorrelated (P : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  jdCovariance P X Y = 0

theorem jdCovariance_eq (P : Measure Ω) (X Y : Ω → ℝ) : jdCovariance P X Y = cov[X, Y; P] :=
  rfl

/-- **Rules for the covariance.** Let `X`, `Y`, `Z` have finite second moments, and let
`a, b, c ∈ ℝ`. Then:
1. `Cov(X, Y) = E[XY] - E[X] E[Y]`;
2. `Cov(X, Y) = Cov(Y, X)` and `Cov(X, X) = Var(X)`;
3. `Cov(aX + bY + c, Z) = a Cov(X, Z) + b Cov(Y, Z)`;
4. if `X` and `Y` are independent, then `Cov(X, Y) = 0`. -/
@[book "prop:jd-covariance-rules"]
theorem jd_covariance_rules {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) (a b c : ℝ) :
    jdCovariance P X Y = P[X * Y] - P[X] * P[Y] ∧
      (jdCovariance P X Y = jdCovariance P Y X ∧ jdCovariance P X X = exVariance P X) ∧
      jdCovariance P (fun ω => a * X ω + b * Y ω + c) Z =
        a * jdCovariance P X Z + b * jdCovariance P Y Z ∧
      (IndepFun X Y P → jdCovariance P X Y = 0) := by
  simp only [jdCovariance_eq]
  refine ⟨covariance_eq_sub hX hY, ⟨covariance_comm _ _, ?_⟩, ?_,
    fun h => h.covariance_eq_zero hX hY⟩
  · rw [covariance_self hX.aemeasurable, exVariance_eq_variance hX.aemeasurable]
  · have haX : MemLp (fun ω => a * X ω) 2 P := hX.const_mul a
    have hbY : MemLp (fun ω => b * Y ω) 2 P := hY.const_mul b
    have hI : Integrable (fun ω => a * X ω + b * Y ω) P := (haX.add hbY).integrable (by norm_num)
    rw [covariance_add_const_left hI c]
    have e : (fun ω => a * X ω + b * Y ω) = (fun ω => a * X ω) + fun ω => b * Y ω := rfl
    rw [e, covariance_add_left haX hbY hZ, covariance_const_mul_left, covariance_const_mul_left]

/-- A double sum of a symmetric array is the sum of the diagonal and twice the sum above it. -/
theorem jd_sum_sum_symm {n : ℕ} (c : Fin n → Fin n → ℝ) (hc : ∀ i j, c i j = c j i) :
    ∑ i, ∑ j, c i j = ∑ i, c i i + 2 * ∑ i, ∑ j ∈ Finset.Ioi i, c i j := by
  have hsplit : ∀ i j, c i j = (if i < j then c i j else 0) + (if j < i then c i j else 0) +
      (if i = j then c i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have hIoi : ∀ i, ∑ j ∈ Finset.Ioi i, c i j = ∑ j, if i < j then c i j else 0 := by
    intro i
    rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]
  have hlow : ∑ i, ∑ j, (if j < i then c i j else 0) = ∑ i, ∑ j, if i < j then c i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hc]
  calc ∑ i, ∑ j, c i j
      = ∑ i, ∑ j, ((if i < j then c i j else 0) + (if j < i then c i j else 0) +
          (if i = j then c i j else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = ∑ i, ∑ j, (if i < j then c i j else 0) + ∑ i, ∑ j, (if j < i then c i j else 0) +
          ∑ i, ∑ j, (if i = j then c i j else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ i, c i i + 2 * ∑ i, ∑ j ∈ Finset.Ioi i, c i j := by
        rw [hlow]
        simp only [hIoi, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring

/-- **Variance of a sum.** Let `X_1, ..., X_n` have finite second moments. Then
`Var(X_1 + ... + X_n) = ∑_{i=1}^n Var(X_i) + 2 ∑_{1 ≤ i < j ≤ n} Cov(X_i, X_j)`.

In Lean: the variables are indexed by `Fin n`. -/
@[book "thm:variance-of-sum"]
theorem jd_variance_of_sum {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) :
    exVariance P (∑ i, X i) =
      ∑ i, exVariance P (X i) + 2 * ∑ i, ∑ j ∈ Finset.Ioi i, jdCovariance P (X i) (X j) := by
  have hS : MemLp (∑ i, X i) 2 P := memLp_finsetSum' _ fun i _ => hX i
  simp only [jdCovariance_eq]
  rw [exVariance_eq_variance hS.aemeasurable, variance_sum hX,
    jd_sum_sum_symm _ fun i j => covariance_comm _ _]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariance_self (hX i).aemeasurable, exVariance_eq_variance (hX i).aemeasurable]

/-- **Variance of a sum.** If the `X_i` are pairwise uncorrelated, then
`Var(X_1 + ... + X_n) = Var(X_1) + ... + Var(X_n)`. -/
@[book "thm:variance-of-sum"]
theorem jd_variance_of_sum_uncorrelated {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (hc : ∀ i j, i ≠ j → JdUncorrelated P (X i) (X j)) :
    exVariance P (∑ i, X i) = ∑ i, exVariance P (X i) := by
  rw [jd_variance_of_sum hX]
  have h0 : ∑ i, ∑ j ∈ Finset.Ioi i, jdCovariance P (X i) (X j) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj =>
      hc i j (Finset.mem_Ioi.1 hj).ne
  rw [h0, mul_zero, add_zero]

/-- **Variance of a sum.** In particular, if the `X_i` are independent, then
`Var(X_1 + ... + X_n) = Var(X_1) + ... + Var(X_n)`.

In Lean: pairwise independence is enough. -/
@[book "thm:variance-of-sum"]
theorem jd_variance_of_sum_indep {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (h : ∀ i j, i ≠ j → IndepFun (X i) (X j) P) :
    exVariance P (∑ i, X i) = ∑ i, exVariance P (X i) :=
  jd_variance_of_sum_uncorrelated hX fun i j hij =>
    (h i j hij).covariance_eq_zero (hX i) (hX j)

/-- **Correlation.** Let `X` and `Y` have finite second moments and positive variances. The
correlation coefficient of `X` and `Y`, or their correlation, is
`ρ(X, Y) = Cov(X, Y) / √(Var(X) Var(Y))`.

In Lean: the number is defined for all `X` and `Y`; the conditions are hypotheses of the
results. -/
@[book "def:correlation"]
noncomputable def jdCorrelation (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  jdCovariance P X Y / Real.sqrt (exVariance P X * exVariance P Y)

theorem jd_integral_sq_expand {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (t : ℝ) :
    ∫ ω, (t * X ω - Y ω) ^ 2 ∂P = t ^ 2 * ∫ ω, X ω ^ 2 ∂P - 2 * t * ∫ ω, X ω * Y ω ∂P +
      ∫ ω, Y ω ^ 2 ∂P := by
  have hXX : Integrable (fun ω => X ω ^ 2) P := hX.integrable_sq
  have hYY : Integrable (fun ω => Y ω ^ 2) P := hY.integrable_sq
  have hXY : Integrable (fun ω => X ω * Y ω) P := hX.integrable_mul hY
  have e : (fun ω => (t * X ω - Y ω) ^ 2) =
      fun ω => (t ^ 2 * X ω ^ 2 - 2 * t * (X ω * Y ω)) + Y ω ^ 2 := by
    ext ω; ring
  have hI : Integrable (fun ω => t ^ 2 * X ω ^ 2 - 2 * t * (X ω * Y ω)) P :=
    (hXX.const_mul _).sub (hXY.const_mul _)
  rw [e, integral_add hI hYY, integral_sub (hXX.const_mul _) (hXY.const_mul _),
    integral_const_mul, integral_const_mul]

/-- **Cauchy-Schwarz inequality.** Let `X` and `Y` have finite second moments. Then
`E[XY]² ≤ E[X²] E[Y²]`. -/
@[book "thm:cauchy-schwarz-expectation"]
theorem jd_cauchy_schwarz {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (∫ ω, X ω * Y ω ∂P) ^ 2 ≤ (∫ ω, X ω ^ 2 ∂P) * ∫ ω, Y ω ^ 2 ∂P := by
  have h := discrim_le_zero (a := ∫ ω, X ω ^ 2 ∂P) (b := -2 * ∫ ω, X ω * Y ω ∂P)
    (c := ∫ ω, Y ω ^ 2 ∂P) fun t => by
      have e : (∫ ω, X ω ^ 2 ∂P) * (t * t) + -2 * (∫ ω, X ω * Y ω ∂P) * t +
          ∫ ω, Y ω ^ 2 ∂P = ∫ ω, (t * X ω - Y ω) ^ 2 ∂P := by
        rw [jd_integral_sq_expand hX hY t]; ring
      rw [e]
      exact integral_nonneg fun ω => sq_nonneg _
  rw [discrim] at h
  nlinarith [h]

/-- **Cauchy-Schwarz inequality.** Equality holds exactly when `P(aX = bY) = 1` for some numbers
`a` and `b`, not both 0.

In Lean: the event of probability 1 is an almost sure statement. -/
@[book "thm:cauchy-schwarz-expectation"]
theorem jd_cauchy_schwarz_eq_iff {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (∫ ω, X ω * Y ω ∂P) ^ 2 = (∫ ω, X ω ^ 2 ∂P) * ∫ ω, Y ω ^ 2 ∂P ↔
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ᵐ ω ∂P, a * X ω = b * Y ω := by
  have hXX : Integrable (fun ω => X ω ^ 2) P := hX.integrable_sq
  constructor
  · intro h
    by_cases hA : ∫ ω, X ω ^ 2 ∂P = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      have h0 : (fun ω => X ω ^ 2) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X ω)) hXX).1 hA
      filter_upwards [h0] with ω hω
      have hω' : X ω ^ 2 = 0 := hω
      simp [pow_eq_zero_iff two_ne_zero |>.1 hω']
    · set t := (∫ ω, X ω * Y ω ∂P) / ∫ ω, X ω ^ 2 ∂P with ht
      have hq : ∫ ω, (t * X ω - Y ω) ^ 2 ∂P = 0 := by
        rw [jd_integral_sq_expand hX hY t, ht]
        field_simp
        linear_combination -h
      have hint : Integrable (fun ω => (t * X ω - Y ω) ^ 2) P :=
        ((hX.const_mul t).sub hY).integrable_sq
      have h0 : (fun ω => (t * X ω - Y ω) ^ 2) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint).1 hq
      refine ⟨t, 1, Or.inr one_ne_zero, ?_⟩
      filter_upwards [h0] with ω hω
      have hω' : (t * X ω - Y ω) ^ 2 = 0 := hω
      have := pow_eq_zero_iff two_ne_zero |>.1 hω'
      linarith
  · rintro ⟨a, b, hab, hae⟩
    by_cases hb : b = 0
    · have ha : a ≠ 0 := hab.resolve_right fun h => h hb
      have hX0 : ∀ᵐ ω ∂P, X ω = 0 := by
        filter_upwards [hae] with ω hω
        rw [hb, zero_mul] at hω
        exact (mul_eq_zero.1 hω).resolve_left ha
      have hA0 : ∫ ω, X ω ^ 2 ∂P = 0 := integral_eq_zero_of_ae (by
        filter_upwards [hX0] with ω hω
        simp [hω])
      have hB0 : ∫ ω, X ω * Y ω ∂P = 0 := integral_eq_zero_of_ae (by
        filter_upwards [hX0] with ω hω
        simp [hω])
      rw [hA0, hB0]; ring
    · have hYt : ∀ᵐ ω ∂P, Y ω = a / b * X ω := by
        filter_upwards [hae] with ω hω
        field_simp
        linarith
      have hB : ∫ ω, X ω * Y ω ∂P = a / b * ∫ ω, X ω ^ 2 ∂P := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hYt] with ω hω
        rw [hω]; ring
      have hC : ∫ ω, Y ω ^ 2 ∂P = (a / b) ^ 2 * ∫ ω, X ω ^ 2 ∂P := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hYt] with ω hω
        rw [hω]; ring
      rw [hB, hC]; ring

/-- **Bounds for the correlation.** Let `X` and `Y` have finite second moments and positive
variances. Then `-1 ≤ ρ(X, Y) ≤ 1`. -/
@[book "prop:correlation-bounds"]
theorem jd_correlation_bounds {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hVX : 0 < exVariance P X)
    (hVY : 0 < exVariance P Y) :
    -1 ≤ jdCorrelation P X Y ∧ jdCorrelation P X Y ≤ 1 := by
  have hX' : MemLp (fun ω => X ω - P[X]) 2 P := hX.sub (memLp_const _)
  have hY' : MemLp (fun ω => Y ω - P[Y]) 2 P := hY.sub (memLp_const _)
  have hcs : jdCovariance P X Y ^ 2 ≤ exVariance P X * exVariance P Y :=
    jd_cauchy_schwarz hX' hY'
  have hpos : 0 < Real.sqrt (exVariance P X * exVariance P Y) :=
    Real.sqrt_pos.2 (mul_pos hVX hVY)
  have habs := abs_le.1 (Real.abs_le_sqrt hcs)
  unfold jdCorrelation
  constructor
  · rw [le_div_iff₀ hpos]; linarith [habs.1]
  · rw [div_le_one hpos]; exact habs.2

/-- The correlation of `X` and `aX + b`. -/
theorem jd_correlation_of_linear {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hVX : 0 < exVariance P X) {a b : ℝ}
    (hae : ∀ᵐ ω ∂P, Y ω = a * X ω + b) : jdCorrelation P X Y = a / |a| := by
  have hXi : Integrable X P := hX.integrable (by norm_num)
  have hEY : P[Y] = a * P[X] + b := by
    rw [integral_congr_ae hae, integral_add (hXi.const_mul a) (integrable_const b),
      integral_const_mul, integral_const]
    simp
  have hcov : jdCovariance P X Y = a * exVariance P X := by
    unfold jdCovariance exVariance
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [hEY, hω]; ring
  have hVY : exVariance P Y = a ^ 2 * exVariance P X := by
    unfold exVariance
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [hEY, hω]; ring
  have hsq : Real.sqrt (exVariance P X * exVariance P Y) = |a| * exVariance P X := by
    rw [hVY, show exVariance P X * (a ^ 2 * exVariance P X) = (|a| * exVariance P X) ^ 2 by
      rw [mul_pow, sq_abs]; ring]
    exact Real.sqrt_sq (mul_nonneg (abs_nonneg a) hVX.le)
  rw [jdCorrelation, hcov, hsq, mul_div_mul_right _ _ hVX.ne']

/-- If `|ρ(X, Y)| = 1`, then `Y` is a linear function of `X` with the probability 1. -/
theorem jd_linear_of_abs_correlation {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hVX : 0 < exVariance P X)
    (hVY : 0 < exVariance P Y) (h : |jdCorrelation P X Y| = 1) :
    ∃ t : ℝ, ∀ᵐ ω ∂P, Y ω = t * X ω + (P[Y] - t * P[X]) := by
  have hX' : MemLp (fun ω => X ω - P[X]) 2 P := hX.sub (memLp_const _)
  have hY' : MemLp (fun ω => Y ω - P[Y]) 2 P := hY.sub (memLp_const _)
  have hpos : 0 < Real.sqrt (exVariance P X * exVariance P Y) :=
    Real.sqrt_pos.2 (mul_pos hVX hVY)
  have hcov : jdCovariance P X Y =
      jdCorrelation P X Y * Real.sqrt (exVariance P X * exVariance P Y) := by
    rw [jdCorrelation, div_mul_cancel₀ _ hpos.ne']
  have heq : jdCovariance P X Y ^ 2 = exVariance P X * exVariance P Y := by
    rw [hcov, mul_pow, ← sq_abs (jdCorrelation P X Y), h, one_pow, one_mul,
      Real.sq_sqrt (mul_pos hVX hVY).le]
  obtain ⟨a, b, hab, hae⟩ := (jd_cauchy_schwarz_eq_iff hX' hY').1 heq
  have hb : b ≠ 0 := by
    rintro rfl
    have ha : a ≠ 0 := hab.resolve_right fun h => h rfl
    have h0 : exVariance P X = 0 := by
      unfold exVariance
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω
      rw [zero_mul] at hω
      simp [(mul_eq_zero.1 hω).resolve_left ha]
    exact hVX.ne' h0
  refine ⟨a / b, ?_⟩
  filter_upwards [hae] with ω hω
  field_simp
  linarith

/-- **Bounds for the correlation.** Moreover `ρ(X, Y) = 1` exactly when `Y = aX + b` with the
probability 1 for some `a > 0` and `b`, and `ρ(X, Y) = -1` exactly when this holds with some
`a < 0`. -/
@[book "prop:correlation-bounds"]
theorem jd_correlation_eq_one_iff {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hVX : 0 < exVariance P X)
    (hVY : 0 < exVariance P Y) :
    (jdCorrelation P X Y = 1 ↔ ∃ a b : ℝ, 0 < a ∧ ∀ᵐ ω ∂P, Y ω = a * X ω + b) ∧
      (jdCorrelation P X Y = -1 ↔ ∃ a b : ℝ, a < 0 ∧ ∀ᵐ ω ∂P, Y ω = a * X ω + b) := by
  have hsign : ∀ t : ℝ, (t / |t| = 1 → 0 < t) ∧ (t / |t| = -1 → t < 0) := by
    intro t
    rcases lt_trichotomy t 0 with ht | ht | ht
    · rw [abs_of_neg ht]
      refine ⟨fun h => ?_, fun _ => ht⟩
      rw [div_neg, div_self ht.ne] at h
      norm_num at h
    · subst ht; simp
    · rw [abs_of_pos ht]
      refine ⟨fun _ => ht, fun h => ?_⟩
      rw [div_self ht.ne'] at h
      norm_num at h
  constructor
  · constructor
    · intro h
      obtain ⟨t, ht⟩ := jd_linear_of_abs_correlation hX hY hVX hVY (by rw [h, abs_one])
      have := jd_correlation_of_linear hX hVX ht
      exact ⟨t, _, (hsign t).1 (this ▸ h), ht⟩
    · rintro ⟨a, b, ha, hae⟩
      rw [jd_correlation_of_linear hX hVX hae, abs_of_pos ha, div_self ha.ne']
  · constructor
    · intro h
      obtain ⟨t, ht⟩ := jd_linear_of_abs_correlation hX hY hVX hVY (by rw [h, abs_neg, abs_one])
      have := jd_correlation_of_linear hX hVX ht
      exact ⟨t, _, (hsign t).2 (this ▸ h), ht⟩
    · rintro ⟨a, b, ha, hae⟩
      rw [jd_correlation_of_linear hX hVX hae, abs_of_neg ha, div_neg, div_self ha.ne]

/-! ### Functions of two variables -/

/-- **Change of variables in the plane.** Let `(X, Y)` have a joint density `f` that is 0 outside
`D`, and let `T : D → E` be a bijection with the inverse `S : E → D`, where `T` and `S` have
continuous partial derivatives. Then `(U, V) = T(X, Y)` has the joint density
`g(u, v) = f(S(u, v)) |J_S(u, v)|` for `(u, v) ∈ E`, and `g = 0` outside `E`.

In Lean: the density is in the law form `JdHasJointDensity`. The set `E` is measurable, `S` has
the derivative `S' z` within `E` at each `z ∈ E` and maps `E` onto `D`, and `T` is measurable
with `T (S z) = z` for `z ∈ E`. The Jacobian `J_S(u, v)` is the determinant of `S' (u, v)`, and
the conclusion says that the law of `T(X, Y)` has the density `g`. -/
@[book "thm:jd-change-of-variables"]
theorem jd_change_of_variables {P : Measure Ω} {X Y : Ω → ℝ} {f : ℝ × ℝ → ℝ}
    (hd : JdHasJointDensity P X Y f) {D E : Set (ℝ × ℝ)} (hf0 : ∀ z ∉ D, f z = 0)
    (hE : MeasurableSet E) {S T : ℝ × ℝ → ℝ × ℝ} {S' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)}
    (hS' : ∀ z ∈ E, HasFDerivWithinAt S (S' z) E z) (hSE : S '' E = D) (hT : Measurable T)
    (hTS : ∀ z ∈ E, T (S z) = z) :
    P.map (fun ω => T (X ω, Y ω)) =
      volume.withDensity (E.indicator fun z => ENNReal.ofReal (f (S z) * |(S' z).det|)) := by
  obtain ⟨hX, hY, -, hfnn, hlaw⟩ := hd
  have hinj : InjOn S E := fun z hz w hw h => by rw [← hTS z hz, ← hTS w hw, h]
  have hD : MeasurableSet D := hSE ▸ measurable_image_of_fderivWithin hE hS' hinj
  have hg : (fun z => ENNReal.ofReal (f z)) = D.indicator fun z => ENNReal.ofReal (f z) := by
    ext z
    by_cases hz : z ∈ D
    · simp [hz]
    · simp [hz, hf0 z hz]
  ext B hB
  have hset : D ∩ T ⁻¹' B = S '' (E ∩ B) := by
    ext x
    constructor
    · rintro ⟨hxD, hxB⟩
      rw [← hSE] at hxD
      obtain ⟨z, hz, rfl⟩ := hxD
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      rw [mem_preimage, hTS z hz] at hxB
      exact hxB
    · rintro ⟨z, ⟨hzE, hzB⟩, rfl⟩
      refine ⟨by rw [← hSE]; exact mem_image_of_mem S hzE, ?_⟩
      rw [mem_preimage, hTS z hzE]
      exact hzB
  have hEB : MeasurableSet (E ∩ B) := hE.inter hB
  have hmap : P.map (fun ω => T (X ω, Y ω)) = (P.map (jdPair X Y)).map T := by
    rw [Measure.map_map hT (jdPair_measurable hX hY)]
    rfl
  rw [hmap, hlaw, Measure.map_apply hT hB, withDensity_apply _ (hT hB), withDensity_apply _ hB,
    lintegral_indicator hE, Measure.restrict_restrict hE, hg, lintegral_indicator hD,
    Measure.restrict_restrict hD, hset,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hEB
      (fun z hz => (hS' z hz.1).mono inter_subset_left) (hinj.mono inter_subset_left)]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (hfnn _), mul_comm]

/-! ### The bivariate normal law -/

/-- **Bivariate normal distribution.** Let `-1 < ρ < 1`. The density of the standard bivariate
normal distribution with the correlation `ρ` is
`f_ρ(x, y) = 1 / (2π √(1 - ρ²)) exp(-(x² - 2ρxy + y²) / (2(1 - ρ²)))`. -/
@[book "def:bivariate-normal"]
noncomputable def jdBivariateNormalDensity (ρ : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 / (2 * Real.pi * √(1 - ρ ^ 2)) *
    Real.exp (-(z.1 ^ 2 - 2 * ρ * z.1 * z.2 + z.2 ^ 2) / (2 * (1 - ρ ^ 2)))

/-- **Bivariate normal distribution.** Let `-1 < ρ < 1`. A random vector `(X, Y)` has the
standard bivariate normal distribution with the correlation `ρ` if it has the joint density
`f_ρ`.

In Lean: the joint density is in the law form `JdHasJointDensity`. -/
@[book "def:bivariate-normal"]
def JdStdBivariateNormal (P : Measure Ω) (X Y : Ω → ℝ) (ρ : ℝ) : Prop :=
  -1 < ρ ∧ ρ < 1 ∧ JdHasJointDensity P X Y (jdBivariateNormalDensity ρ)

/-- The standard bivariate normal law with the correlation `ρ`, the measure with the density
`f_ρ`. -/
noncomputable def jdStdBivariateNormalLaw (ρ : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun z => ENNReal.ofReal (jdBivariateNormalDensity ρ z)

/-- **Bivariate normal distribution.** More generally, for `μ_1, μ_2 ∈ ℝ` and `σ_1, σ_2 > 0`, the
vector `(μ_1 + σ_1 X, μ_2 + σ_2 Y)` has the bivariate normal distribution with the means
`μ_1, μ_2`, the standard deviations `σ_1, σ_2` and the correlation `ρ`.

In Lean: `(U, V)` has this distribution when its law is the image of the standard law under
`(x, y) ↦ (μ_1 + σ_1 x, μ_2 + σ_2 y)`, that is, the law of `(μ_1 + σ_1 X, μ_2 + σ_2 Y)`. -/
@[book "def:bivariate-normal"]
def JdBivariateNormal (P : Measure Ω) (U V : Ω → ℝ) (μ₁ μ₂ σ₁ σ₂ ρ : ℝ) : Prop :=
  Measurable U ∧ Measurable V ∧ -1 < ρ ∧ ρ < 1 ∧ 0 < σ₁ ∧ 0 < σ₂ ∧
    P.map (jdPair U V) =
      (jdStdBivariateNormalLaw ρ).map fun z => (μ₁ + σ₁ * z.1, μ₂ + σ₂ * z.2)

theorem jd_gaussianPDFReal_scale (m : ℝ) {s : ℝ} (hs : 0 < s) (y : ℝ) :
    gaussianPDFReal m (s ^ 2).toNNReal y = 1 / s * gaussianPDFReal 0 1 ((y - m) / s) := by
  simp only [gaussianPDFReal, NNReal.coe_one, Real.coe_toNNReal _ (sq_nonneg s), mul_one,
    sub_zero]
  rw [Real.sqrt_mul (x := 2 * Real.pi) (by positivity) (s ^ 2), Real.sqrt_sq hs.le]
  have hE : -((y - m) / s) ^ 2 / 2 = -(y - m) ^ 2 / (2 * s ^ 2) := by
    field_simp
  rw [hE]
  have ha : 0 < √(2 * Real.pi) := by positivity
  field_simp

theorem jd_bvn_density_eq {ρ : ℝ} (h1 : -1 < ρ) (h2 : ρ < 1) (x y : ℝ) :
    jdBivariateNormalDensity ρ (x, y) = gaussianPDFReal 0 1 x *
      (1 / √(1 - ρ ^ 2) * gaussianPDFReal 0 1 ((y - ρ * x) / √(1 - ρ ^ 2))) := by
  have hpos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 hpos
  have hs2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hpos.le
  have hE : -(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)) =
      -x ^ 2 / 2 + -((y - ρ * x) / √(1 - ρ ^ 2)) ^ 2 / 2 := by
    rw [div_pow, hs2]
    field_simp
    ring
  simp only [jdBivariateNormalDensity, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [hE, Real.exp_add]
  have ha : 0 < √(2 * Real.pi) := by positivity
  have haa : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  generalize √(1 - ρ ^ 2) = s at hs ⊢
  generalize √(2 * Real.pi) = a at ha haa ⊢
  rw [← haa]
  field_simp

/-- The image of two independent standard normal variables under
`(z_1, z_2) ↦ (z_1, ρ z_1 + √(1 - ρ²) z_2)` is the standard bivariate normal law. -/
theorem jd_bvn_law {ρ : ℝ} (h1 : -1 < ρ) (h2 : ρ < 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun z : ℝ × ℝ => (z.1, ρ * z.1 + √(1 - ρ ^ 2) * z.2)) = jdStdBivariateNormalLaw ρ := by
  have hpos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 hpos
  have hv0 : (√(1 - ρ ^ 2) ^ 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact pow_pos hs 2
  have hmap : ∀ x : ℝ, (gaussianReal 0 1).map (fun y => ρ * x + √(1 - ρ ^ 2) * y) =
      gaussianReal (ρ * x) (√(1 - ρ ^ 2) ^ 2).toNNReal := by
    intro x
    have e : (fun y => ρ * x + √(1 - ρ ^ 2) * y) =
        (fun y => y + ρ * x) ∘ (fun y => √(1 - ρ ^ 2) * y) := by
      ext y
      simp only [Function.comp_apply]
      ring
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const, mul_zero, zero_add, mul_one]
    congr 1
    ext
    simp
  have hout : ∀ F : ℝ → ℝ≥0∞,
      ∫⁻ x, F x ∂(gaussianReal 0 1) = ∫⁻ x, gaussianPDF 0 1 x * F x := fun F => by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    rfl
  have hL : Measurable (fun z : ℝ × ℝ => (z.1, ρ * z.1 + √(1 - ρ ^ 2) * z.2)) := by fun_prop
  have hg : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (jdBivariateNormalDensity ρ z) := by
    unfold jdBivariateNormalDensity
    fun_prop
  ext B hB
  rw [Measure.map_apply hL hB, Measure.prod_apply (hL hB), jdStdBivariateNormalLaw,
    withDensity_apply _ hB, ← lintegral_indicator hB, Measure.volume_eq_prod,
    lintegral_prod _ (hg.indicator hB).aemeasurable, hout]
  refine lintegral_congr fun x => ?_
  have hA : MeasurableSet (Prod.mk x ⁻¹' B) := measurable_prodMk_left hB
  have hm : Measurable fun y : ℝ => ρ * x + √(1 - ρ ^ 2) * y := by fun_prop
  have e1 : (gaussianReal 0 1) (Prod.mk x ⁻¹'
      ((fun z : ℝ × ℝ => (z.1, ρ * z.1 + √(1 - ρ ^ 2) * z.2)) ⁻¹' B)) =
      gaussianReal (ρ * x) (√(1 - ρ ^ 2) ^ 2).toNNReal (Prod.mk x ⁻¹' B) := by
    rw [← hmap x, Measure.map_apply hm hA]
    rfl
  rw [e1, gaussianReal_apply _ hv0, ← lintegral_indicator hA,
    ← lintegral_const_mul' _ _ gaussianPDF_ne_top]
  refine lintegral_congr fun y => ?_
  by_cases hy : (x, y) ∈ B
  · have hy' : y ∈ Prod.mk x ⁻¹' B := hy
    simp only [indicator_of_mem hy', indicator_of_mem hy]
    rw [jd_bvn_density_eq h1 h2, ← jd_gaussianPDFReal_scale _ hs,
      ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    rfl
  · have hy' : y ∉ Prod.mk x ⁻¹' B := hy
    simp only [indicator_of_notMem hy', indicator_of_notMem hy, mul_zero]

/-- **Properties of the bivariate normal law, part 1.** Let `-1 < ρ < 1` and `s = √(1 - ρ²)`.
Then `f_ρ(x, y) = φ(x) · (1/s) φ((y - ρx)/s)`, and `f_ρ` is a joint density.

In Lean: `φ` is `gaussianPDFReal 0 1`, and a joint density is a measurable function `≥ 0` with
the integral 1 over the plane. -/
@[book "prop:jd-bivariate-normal"]
theorem jd_bivariate_normal_density {ρ : ℝ} (h1 : -1 < ρ) (h2 : ρ < 1) :
    (∀ x y, jdBivariateNormalDensity ρ (x, y) = gaussianPDFReal 0 1 x *
      (1 / √(1 - ρ ^ 2) * gaussianPDFReal 0 1 ((y - ρ * x) / √(1 - ρ ^ 2)))) ∧
      Measurable (jdBivariateNormalDensity ρ) ∧ (∀ z, 0 ≤ jdBivariateNormalDensity ρ z) ∧
      ∫⁻ z, ENNReal.ofReal (jdBivariateNormalDensity ρ z) = 1 := by
  refine ⟨jd_bvn_density_eq h1 h2, by unfold jdBivariateNormalDensity; fun_prop,
    fun z => by unfold jdBivariateNormalDensity; positivity, ?_⟩
  have hP : IsProbabilityMeasure (jdStdBivariateNormalLaw ρ) := by
    rw [← jd_bvn_law h1 h2]
    infer_instance
  have h := hP.measure_univ
  rwa [jdStdBivariateNormalLaw, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

/-- The covariance of the two coordinates of the standard bivariate normal law, computed on the
product of two standard normal laws. -/
theorem jd_bvn_cov {ρ : ℝ} :
    cov[fun z : ℝ × ℝ => z.1, fun z => ρ * z.1 + √(1 - ρ ^ 2) * z.2;
      (gaussianReal 0 1).prod (gaussianReal 0 1)] = ρ := by
  have hm : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  have h1' : MemLp (fun z : ℝ × ℝ => z.1) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hm.comp_fst _
  have h2' : MemLp (fun z : ℝ × ℝ => z.2) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hm.comp_snd _
  have h12 : cov[fun z : ℝ × ℝ => z.1, fun z => z.2;
      (gaussianReal 0 1).prod (gaussianReal 0 1)] = 0 := by
    have h := covariance_fst_snd_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (X := id) (Y := id) hm hm
    exact h
  have hvar : Var[fun z : ℝ × ℝ => z.1; (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 := by
    have h := (measurePreserving_fst (μ := gaussianReal 0 1)
      (ν := gaussianReal 0 1)).variance_fun_comp (f := id) measurable_id.aemeasurable
    simp only [id] at h
    rw [h, variance_id_gaussianReal, NNReal.coe_one]
  have e : (fun z : ℝ × ℝ => ρ * z.1 + √(1 - ρ ^ 2) * z.2) =
      (fun z : ℝ × ℝ => ρ * z.1) + fun z => √(1 - ρ ^ 2) * z.2 := rfl
  rw [e, covariance_add_right h1' (h1'.const_mul ρ) (h2'.const_mul _),
    covariance_const_mul_right, covariance_const_mul_right, h12,
    covariance_self h1'.aemeasurable, hvar]
  ring

/-- The law of the standard normal coordinate `ρ z_1 + √(1 - ρ²) z_2`. -/
theorem jd_bvn_snd_law {ρ : ℝ} (h1 : -1 < ρ) (h2 : ρ < 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun z : ℝ × ℝ => ρ * z.1 + √(1 - ρ ^ 2) * z.2) = gaussianReal 0 1 := by
  have hpos : 0 < 1 - ρ ^ 2 := by nlinarith
  have e : (fun z : ℝ × ℝ => ρ * z.1 + √(1 - ρ ^ 2) * z.2) =
      (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map (fun x => ρ * x) fun y => √(1 - ρ ^ 2) * y :=
    rfl
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_mul, ← Measure.conv,
    gaussianReal_conv_gaussianReal]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt hpos.le]

/-- **Properties of the bivariate normal law, part 2.** If `(X, Y)` has the density `f_ρ`, then
`X` and `Y` are standard normal, and `Cov(X, Y) = ρ(X, Y) = ρ`.

In Lean: the standard normal law is `gaussianReal 0 1`. -/
@[book "prop:jd-bivariate-normal"]
theorem jd_bivariate_normal_moments {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    {ρ : ℝ} (h : JdStdBivariateNormal P X Y ρ) :
    P.map X = gaussianReal 0 1 ∧ P.map Y = gaussianReal 0 1 ∧ jdCovariance P X Y = ρ ∧
      jdCorrelation P X Y = ρ := by
  obtain ⟨h1, h2, hX, hY, -, -, hlaw⟩ := h
  have hpair : Measurable (jdPair X Y) := jdPair_measurable hX hY
  have hL : Measurable (fun z : ℝ × ℝ => (z.1, ρ * z.1 + √(1 - ρ ^ 2) * z.2)) := by fun_prop
  have hlaw' : P.map (jdPair X Y) = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun z : ℝ × ℝ => (z.1, ρ * z.1 + √(1 - ρ ^ 2) * z.2)) := by
    rw [hlaw, jd_bvn_law h1 h2]
    rfl
  have hmX : P.map X = gaussianReal 0 1 := by
    have e : P.map X = (P.map (jdPair X Y)).map Prod.fst := by
      rw [Measure.map_map measurable_fst hpair]
      rfl
    rw [e, hlaw', Measure.map_map measurable_fst hL]
    change Measure.map Prod.fst _ = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmY : P.map Y = gaussianReal 0 1 := by
    have e : P.map Y = (P.map (jdPair X Y)).map Prod.snd := by
      rw [Measure.map_map measurable_snd hpair]
      rfl
    rw [e, hlaw', Measure.map_map measurable_snd hL]
    exact jd_bvn_snd_law h1 h2
  have hcov : jdCovariance P X Y = ρ := by
    have e : cov[X, Y; P] = cov[Prod.fst, Prod.snd; P.map (jdPair X Y)] :=
      (covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
        hpair.aemeasurable).symm
    rw [jdCovariance_eq, e, hlaw', covariance_map measurable_fst.aestronglyMeasurable
      measurable_snd.aestronglyMeasurable hL.aemeasurable]
    exact jd_bvn_cov
  have hvar : ∀ Z : Ω → ℝ, Measurable Z → P.map Z = gaussianReal 0 1 → exVariance P Z = 1 := by
    intro Z hZ hmZ
    rw [exVariance_eq_variance hZ.aemeasurable,
      show variance Z P = Var[id; P.map Z] from
        (variance_map measurable_id.aemeasurable hZ.aemeasurable).symm,
      hmZ, variance_id_gaussianReal, NNReal.coe_one]
  refine ⟨hmX, hmY, hcov, ?_⟩
  rw [jdCorrelation, hcov, hvar X hX hmX, hvar Y hY hmY]
  simp

/-- **Properties of the bivariate normal law, part 3.** If `Z_1` and `Z_2` are independent and
standard normal, then `(Z_1, ρ Z_1 + s Z_2)` has the density `f_ρ`. -/
@[book "prop:jd-bivariate-normal"]
theorem jd_bivariate_normal_of_indep {P : Measure Ω} [IsProbabilityMeasure P] {Z₁ Z₂ : Ω → ℝ}
    {ρ : ℝ} (h1 : -1 < ρ) (h2 : ρ < 1) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (h : IndepFun Z₁ Z₂ P) (hm₁ : P.map Z₁ = gaussianReal 0 1)
    (hm₂ : P.map Z₂ = gaussianReal 0 1) :
    JdStdBivariateNormal P Z₁ (fun ω => ρ * Z₁ ω + √(1 - ρ ^ 2) * Z₂ ω) ρ := by
  have hd := jd_bivariate_normal_density h1 h2
  refine ⟨h1, h2, hZ₁, by fun_prop, hd.2.1, hd.2.2.1, ?_⟩
  have hL : Measurable (fun z : ℝ × ℝ => (z.1, ρ * z.1 + √(1 - ρ ^ 2) * z.2)) := by fun_prop
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hZ₁.aemeasurable hZ₂.aemeasurable).1 h
  rw [hm₁, hm₂] at hprod
  have e : P.map (jdPair Z₁ fun ω => ρ * Z₁ ω + √(1 - ρ ^ 2) * Z₂ ω) =
      (P.map fun ω => (Z₁ ω, Z₂ ω)).map
        (fun z : ℝ × ℝ => (z.1, ρ * z.1 + √(1 - ρ ^ 2) * z.2)) := by
    rw [Measure.map_map hL (hZ₁.prodMk hZ₂)]
    rfl
  rw [e, hprod, jd_bvn_law h1 h2]
  rfl

/-- The law of a bivariate normal pair as an image of two independent standard normal laws. -/
theorem jd_bvn_law_general {P : Measure Ω} {U V : Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ ρ : ℝ}
    (h : JdBivariateNormal P U V μ₁ μ₂ σ₁ σ₂ ρ) :
    P.map (jdPair U V) = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun z : ℝ × ℝ => (μ₁ + σ₁ * z.1, μ₂ + σ₂ * (ρ * z.1 + √(1 - ρ ^ 2) * z.2))) := by
  obtain ⟨-, -, h1, h2, -, -, hlaw⟩ := h
  rw [hlaw, ← jd_bvn_law h1 h2, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **Independence in the bivariate normal law.** Let `(X, Y)` have a bivariate normal
distribution with the correlation `ρ`. Then `X` and `Y` are independent exactly when `ρ = 0`. -/
@[book "thm:jd-bivariate-normal-independence"]
theorem jd_bivariate_normal_independence {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    {μ₁ μ₂ σ₁ σ₂ ρ : ℝ} (h : JdBivariateNormal P U V μ₁ μ₂ σ₁ σ₂ ρ) :
    IndepFun U V P ↔ ρ = 0 := by
  have hlaw := jd_bvn_law_general h
  obtain ⟨hU, hV, h1, h2, hσ₁, hσ₂, -⟩ := h
  set ν := gaussianReal 0 1
  set A : ℝ × ℝ → ℝ × ℝ :=
    fun z => (μ₁ + σ₁ * z.1, μ₂ + σ₂ * (ρ * z.1 + √(1 - ρ ^ 2) * z.2)) with hA
  have hAm : Measurable A := by rw [hA]; fun_prop
  have hpair : Measurable (jdPair U V) := jdPair_measurable hU hV
  constructor
  · intro hind
    have hm : MemLp (id : ℝ → ℝ) 2 ν := memLp_id_gaussianReal' 2 (by norm_num)
    have h1' : MemLp (fun z : ℝ × ℝ => z.1) 2 (ν.prod ν) := hm.comp_fst _
    have h2' : MemLp (fun z : ℝ × ℝ => z.2) 2 (ν.prod ν) := hm.comp_snd _
    have hmem : ∀ g : ℝ × ℝ → ℝ, Measurable g → MemLp (g ∘ A) 2 (ν.prod ν) →
        MemLp (fun ω => g (U ω, V ω)) 2 P := by
      intro g hg hgA
      have h' : MemLp g 2 (P.map (jdPair U V)) := by
        rw [hlaw, memLp_map_measure_iff hg.aestronglyMeasurable hAm.aemeasurable]
        exact hgA
      exact (memLp_map_measure_iff hg.aestronglyMeasurable hpair.aemeasurable).1 h'
    have hUm : MemLp U 2 P := hmem Prod.fst measurable_fst
      ((memLp_const μ₁).add (h1'.const_mul σ₁))
    have hVm : MemLp V 2 P := hmem Prod.snd measurable_snd
      ((memLp_const μ₂).add (((h1'.const_mul ρ).add (h2'.const_mul _)).const_mul σ₂))
    have h0 := hind.covariance_eq_zero hUm hVm
    have e : cov[U, V; P] = cov[Prod.fst, Prod.snd; P.map (jdPair U V)] :=
      (covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
        hpair.aemeasurable).symm
    have hI1 : Integrable (fun z : ℝ × ℝ => σ₁ * z.1) (ν.prod ν) :=
      (h1'.const_mul σ₁).integrable (by norm_num)
    have hI2 : Integrable (fun z : ℝ × ℝ => σ₂ * (ρ * z.1 + √(1 - ρ ^ 2) * z.2)) (ν.prod ν) :=
      (((h1'.const_mul ρ).add (h2'.const_mul _)).const_mul σ₂).integrable (by norm_num)
    rw [e, hlaw, covariance_map measurable_fst.aestronglyMeasurable
      measurable_snd.aestronglyMeasurable hAm.aemeasurable] at h0
    change cov[fun z : ℝ × ℝ => μ₁ + σ₁ * z.1,
      fun z => μ₂ + σ₂ * (ρ * z.1 + √(1 - ρ ^ 2) * z.2); ν.prod ν] = 0 at h0
    rw [covariance_const_add_left hI1, covariance_const_add_right hI2,
      covariance_const_mul_left, covariance_const_mul_right, jd_bvn_cov] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hσ₁.ne'
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hσ₂.ne'
      · exact h
  · intro hρ
    subst hρ
    have eA : A = Prod.map (fun x => μ₁ + σ₁ * x) fun y => μ₂ + σ₂ * y := by
      ext z <;> simp [hA]
    rw [eA, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)] at hlaw
    have hmU : P.map U = ν.map fun x => μ₁ + σ₁ * x := by
      have e : P.map U = (P.map (jdPair U V)).map Prod.fst := by
        rw [Measure.map_map measurable_fst hpair]
        rfl
      rw [e, hlaw, Measure.map_fst_prod, measure_univ, one_smul]
    have hmV : P.map V = ν.map fun y => μ₂ + σ₂ * y := by
      have e : P.map V = (P.map (jdPair U V)).map Prod.snd := by
        rw [Measure.map_map measurable_snd hpair]
        rfl
      rw [e, hlaw, Measure.map_snd_prod, measure_univ, one_smul]
    rw [indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable, hmU, hmV]
    exact hlaw

end Math3.P1
