/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Math3.Core

/-!
# N2 Chapter 10: multiple integrals

This module states and proves the results of Chapter 10 of the volume N2.

* Boxes `Set.Icc a b` and their volume `multBoxVol`, with its link to the Lebesgue measure.
* Sets of content zero `MultContentZero`, which have measure zero, and Jordan measurable sets
  `MultJordan`.
* The integrability of continuous functions on a box and the properties of the integral.
* The integral over a region `multRegionIntegral`, the integrability of bounded functions that
  are continuous inside a Jordan measurable set, and the additivity over regions.
* Fubini's theorem on a box and on a region between two graphs.
* The centre of mass `multCentre` and the moment of inertia `multInertia`.

The space `ℝ^n` is `Fin n → ℝ` with the Lebesgue measure `volume`, and a box is `Set.Icc a b` for
`a ≤ b`. The integral of Mathlib is the integral of Lebesgue (`rem:mult-lebesgue`), and
"integrable" means integrable in the sense of Lebesgue. For the bounded functions of this chapter
that are continuous outside a set of content zero, it has the value of the Riemann integral of the
book.

Not stated here: partitions of a box (`def:box-partition`) and their lemmas
(`lem:mult-volume-sum`, `lem:mult-refinement`), the Riemann integral by lower and upper sums
(`def:riemann-integral-box`) with Riemann's criterion (`prop:mult-riemann-criterion`), graphs of
content zero (`prop:content-zero-graph`), integrability with discontinuities of content zero
(`thm:mult-integrable-content-zero`), iterated integrals in `n` variables (`cor:mult-iterated`), and
the error of the midpoint rule (`prop:mult-midpoint-error`).

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open MeasureTheory Set Filter Topology

variable {n : ℕ}

/-! ### Boxes and content zero -/

/-- Box: a box in `ℝ^n` is a set `Q = [a_1, b_1] × [a_2, b_2] × ... × [a_n, b_n]`, the points `x`
with `a_i ≤ x_i ≤ b_i` for each `i`, with `a_i < b_i` for each `i`. Its volume is the product of the
lengths of its sides, `v(Q) = (b_1 - a_1)(b_2 - a_2) ... (b_n - a_n)`.

In Lean: the box is `Set.Icc a b`, and `multBoxVol_eq` links its volume to the Lebesgue measure. -/
@[book "def:box"]
def multBoxVol (a b : Fin n → ℝ) : ℝ :=
  ∏ i, (b i - a i)

/-- The volume of a box is its Lebesgue measure. -/
theorem multBoxVol_eq {a b : Fin n → ℝ} (h : a ≤ b) :
    (volume (Icc a b)).toReal = multBoxVol a b :=
  Real.volume_Icc_pi_toReal h

/-- The volume of a box is not negative. -/
theorem multBoxVol_nonneg {a b : Fin n → ℝ} (h : a ≤ b) : 0 ≤ multBoxVol a b :=
  Finset.prod_nonneg fun i _ => sub_nonneg.2 (h i)

/-- The Lebesgue measure of a box, as an extended number. -/
theorem multBox_volume {a b : Fin n → ℝ} (h : a ≤ b) :
    volume (Icc a b) = ENNReal.ofReal (multBoxVol a b) := by
  rw [← multBoxVol_eq h, ENNReal.ofReal_toReal isCompact_Icc.measure_lt_top.ne]

/-- Content zero: a set `Z ⊆ ℝ^n` has content zero if for each `ε > 0` there are finitely many
boxes `B_1, ..., B_k` with `Z ⊆ B_1 ∪ ... ∪ B_k` and `v(B_1) + ... + v(B_k) < ε`. -/
@[book "def:content-zero"]
def MultContentZero (Z : Set (Fin n → ℝ)) : Prop :=
  ∀ ε > 0, ∃ (k : ℕ) (a b : Fin k → Fin n → ℝ), (∀ j, a j ≤ b j) ∧
    Z ⊆ ⋃ j, Icc (a j) (b j) ∧ ∑ j, multBoxVol (a j) (b j) < ε

/-- A set of content zero has Lebesgue measure zero. -/
theorem MultContentZero.volume_eq_zero {Z : Set (Fin n → ℝ)} (h : MultContentZero Z) :
    volume Z = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  obtain ⟨k, a, b, hab, hZ, hs⟩ := h ε (NNReal.coe_pos.2 hε)
  rw [zero_add]
  calc volume Z ≤ volume (⋃ j, Icc (a j) (b j)) := measure_mono hZ
    _ ≤ ∑ j, volume (Icc (a j) (b j)) := measure_iUnion_fintype_le _ _
    _ = ENNReal.ofReal (∑ j, multBoxVol (a j) (b j)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => multBoxVol_nonneg (hab j)]
        exact Finset.sum_congr rfl fun j _ => multBox_volume (hab j)
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hs.le
    _ = ε := ENNReal.ofReal_coe_nnreal

/-- A subset of a set of content zero has content zero. -/
theorem MultContentZero.mono {Z W : Set (Fin n → ℝ)} (h : MultContentZero Z) (hW : W ⊆ Z) :
    MultContentZero W := fun ε hε => by
  obtain ⟨k, a, b, hab, hZ, hs⟩ := h ε hε
  exact ⟨k, a, b, hab, hW.trans hZ, hs⟩

/-- The union of two sets of content zero has content zero. -/
theorem MultContentZero.union {Z W : Set (Fin n → ℝ)} (hZ : MultContentZero Z)
    (hW : MultContentZero W) : MultContentZero (Z ∪ W) := fun ε hε => by
  obtain ⟨k, a, b, hab, hZs, hs⟩ := hZ (ε / 2) (by linarith)
  obtain ⟨l, c, d, hcd, hWs, ht⟩ := hW (ε / 2) (by linarith)
  refine ⟨k + l, Fin.append a c, Fin.append b d, fun j => ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hab i
    · simpa using hcd i
  · rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hZs hx)
      exact mem_iUnion.2 ⟨Fin.castAdd l i, by simpa using hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hWs hx)
      exact mem_iUnion.2 ⟨Fin.natAdd k i, by simpa using hi⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    linarith

/-- Jordan measurable set: a bounded set `D ⊆ ℝ^n` is Jordan measurable if its boundary `∂D` has
content zero. -/
@[book "def:jordan-measurable"]
def MultJordan (D : Set (Fin n → ℝ)) : Prop :=
  Bornology.IsBounded D ∧ MultContentZero (frontier D)

/-- A Jordan measurable set is measurable for the Lebesgue measure, up to a set of measure zero. -/
theorem MultJordan.nullMeasurableSet {D : Set (Fin n → ℝ)} (h : MultJordan D) :
    NullMeasurableSet D volume :=
  nullMeasurableSet_of_null_frontier h.2.volume_eq_zero

/-! ### The integral over a box -/

/-- Continuous functions on a box are integrable: let `Q` be a box in `ℝ^n` and let `f : Q → ℝ` be
continuous. Then `f` is integrable on `Q`.

In Lean: integrable in the sense of Lebesgue.

Partial: The bound `U(f, P) - L(f, P) ≤ ε v(Q)` for all partitions into boxes of small diameter is
left out. -/
@[book "thm:continuous-integrable-box"]
theorem continuous_integrable_box {a b : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (Icc a b)) : IntegrableOn f (Icc a b) :=
  hf.integrableOn_compact isCompact_Icc

/-- Properties of the integral over a box: let `f` and `g` be integrable on the box `Q`, and let
`c` be a real number.

1. The functions `f + g` and `cf` are integrable, and `∫_Q (f + g) = ∫_Q f + ∫_Q g` and
   `∫_Q cf = c ∫_Q f`.
2. If `f ≤ g` on `Q`, then `∫_Q f ≤ ∫_Q g`.
3. The function `|f|` is integrable, and `|∫_Q f| ≤ ∫_Q |f|`.
4. If `m ≤ f ≤ M` on `Q`, then `m v(Q) ≤ ∫_Q f ≤ M v(Q)`.
5. If `P` is a partition of `Q`, then `f` is integrable on each sub-box `R` of `P`, and
   `∫_Q f = ∑_R ∫_R f`.

In Lean: the parts 1 to 4, for the integral of Lebesgue.

Partial: Part 5, that the integral over `Q` is the sum of the integrals over the boxes of a
partition, is left out. -/
@[book "thm:mult-integral-properties"]
theorem mult_integral_properties {a b : Fin n → ℝ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b)) (c : ℝ) :
    (∫ x in Icc a b, (f x + g x) = (∫ x in Icc a b, f x) + ∫ x in Icc a b, g x) ∧
    (∫ x in Icc a b, c * f x = c * ∫ x in Icc a b, f x) ∧
    ((∀ x ∈ Icc a b, f x ≤ g x) → ∫ x in Icc a b, f x ≤ ∫ x in Icc a b, g x) ∧
    |∫ x in Icc a b, f x| ≤ ∫ x in Icc a b, |f x| ∧
    ∀ m M : ℝ, a ≤ b → (∀ x ∈ Icc a b, m ≤ f x ∧ f x ≤ M) →
      m * multBoxVol a b ≤ ∫ x in Icc a b, f x ∧ ∫ x in Icc a b, f x ≤ M * multBoxVol a b := by
  have hconst : ∀ C : ℝ, a ≤ b → ∫ _x in Icc a b, C = C * multBoxVol a b := by
    intro C hab
    rw [setIntegral_const, Measure.real, multBoxVol_eq hab, smul_eq_mul, mul_comm]
  have hCi : ∀ C : ℝ, IntegrableOn (fun _ => C) (Icc a b) :=
    fun C => continuousOn_const.integrableOn_compact isCompact_Icc
  refine ⟨integral_add hf hg, integral_const_mul c f, fun h => setIntegral_mono_on hf hg
    measurableSet_Icc h, ?_, fun m M hab h => ⟨?_, ?_⟩⟩
  · simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  · rw [← hconst m hab]
    exact setIntegral_mono_on (hCi m) hf measurableSet_Icc fun x hx => (h x hx).1
  · rw [← hconst M hab]
    exact setIntegral_mono_on hf (hCi M) measurableSet_Icc fun x hx => (h x hx).2

/-! ### Integrals over regions -/

/-- Integral over a region: let `D ⊆ ℝ^n` be Jordan measurable and let `f : D → ℝ` be bounded.
Choose a box `Q` that contains `D`, and let `f_D : Q → ℝ` be `f` on `D` and 0 on `Q \ D`. If `f_D`
is integrable on `Q`, then `f` is integrable on `D` and `∫_D f = ∫_Q f_D`. The volume of `D` is
`v(D) = ∫_D 1`.

In Lean: `f_D` is the indicator `D.indicator f`, and by `multRegionIntegral_eq` the integral is the
integral `∫ x in D, f x` of Mathlib. -/
@[book "def:integral-over-region"]
noncomputable def multRegionIntegral (a b : Fin n → ℝ) (D : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ x in Icc a b, D.indicator f x

/-- The integral over a region does not depend on the box. -/
theorem multRegionIntegral_eq {a b : Fin n → ℝ} {D : Set (Fin n → ℝ)} (hD : MeasurableSet D)
    (hDQ : D ⊆ Icc a b) (f : (Fin n → ℝ) → ℝ) :
    multRegionIntegral a b D f = ∫ x in D, f x := by
  rw [multRegionIntegral, setIntegral_indicator hD, inter_eq_right.2 hDQ]

/-- Additivity over regions: let `D_1` and `D_2` be Jordan measurable, and suppose that
`D_1 ∩ D_2` has content zero. Then `D_1 ∪ D_2` is Jordan measurable. If `f` is bounded on
`D_1 ∪ D_2` and integrable on `D_1` and on `D_2`, then `∫_{D_1 ∪ D_2} f = ∫_{D_1} f + ∫_{D_2} f`.
In particular, `v(D_1 ∪ D_2) = v(D_1) + v(D_2)`.

In Lean: the volume of a set is its Lebesgue measure as a real number. -/
@[book "prop:volume-additive"]
theorem volume_additive {D₁ D₂ : Set (Fin n → ℝ)} (h₁ : MultJordan D₁) (h₂ : MultJordan D₂)
    (h₁₂ : MultContentZero (D₁ ∩ D₂)) :
    MultJordan (D₁ ∪ D₂) ∧
    (∀ f : (Fin n → ℝ) → ℝ, IntegrableOn f D₁ → IntegrableOn f D₂ →
      ∫ x in D₁ ∪ D₂, f x = (∫ x in D₁, f x) + ∫ x in D₂, f x) ∧
    volume.real (D₁ ∪ D₂) = volume.real D₁ + volume.real D₂ := by
  have hd : AEDisjoint volume D₁ D₂ := h₁₂.volume_eq_zero
  refine ⟨⟨h₁.1.union h₂.1, (h₁.2.union h₂.2).mono ((frontier_union_subset D₁ D₂).trans
    (union_subset_union inter_subset_left inter_subset_right))⟩,
    fun f hf₁ hf₂ => setIntegral_union₀ hd h₂.nullMeasurableSet hf₁ hf₂, ?_⟩
  exact measureReal_union₀ h₂.nullMeasurableSet hd h₁.1.measure_lt_top.ne
    h₂.1.measure_lt_top.ne

/-- Continuous functions on regions: let `D` be Jordan measurable and let `f` be bounded on `D` and
continuous at each interior point of `D`. Then `f` is integrable on `D`. In particular, `v(D)` is
defined.

In Lean: integrable in the sense of Lebesgue, and `v(D)` is the finite measure `volume D`. The
continuity is continuity on the interior of `D`. -/
@[book "prop:mult-continuous-region"]
theorem mult_continuous_region {D : Set (Fin n → ℝ)} (hD : MultJordan D)
    {f : (Fin n → ℝ) → ℝ} {M : ℝ} (hM : ∀ x ∈ D, |f x| ≤ M) (hf : ContinuousOn f (interior D)) :
    IntegrableOn f D ∧ volume D < ⊤ := by
  have hfin : volume D < ⊤ := hD.1.measure_lt_top
  have he : volume.restrict D = volume.restrict (interior D) :=
    (Measure.restrict_congr_set (interior_ae_eq_of_null_frontier hD.2.volume_eq_zero)).symm
  refine ⟨?_, hfin⟩
  change Integrable f (volume.restrict D)
  rw [he]
  refine ⟨hf.aestronglyMeasurable isOpen_interior.measurableSet,
    HasFiniteIntegral.restrict_of_bounded M ((measure_mono interior_subset).trans_lt hfin) ?_⟩
  refine (ae_restrict_iff' isOpen_interior.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs]
  exact hM x (interior_subset hx)

/-! ### Fubini's theorem -/

/-- Fubini's theorem on a box: let `A ⊆ ℝ^m` and `B ⊆ ℝ^k` be boxes, and let `f : A × B → ℝ` be
integrable. Suppose that for each `x` in `A` the function `y ↦ f(x, y)` is integrable on `B`, and
let `F(x) = ∫_B f(x, y) dy`. Then `F` is integrable on `A`, and
`∫_{A × B} f = ∫_A F = ∫_A (∫_B f(x, y) dy) dx`.

In Lean: the first statement of the theorem. The integral is the one of Lebesgue, so the
condition on the functions `y ↦ f(x, y)` is not needed: it holds for almost all `x`. -/
@[book "thm:fubini-box"]
theorem fubini_box_integrable {m k : ℕ} {a b : Fin m → ℝ} {c d : Fin k → ℝ}
    {f : (Fin m → ℝ) × (Fin k → ℝ) → ℝ}
    (hf : IntegrableOn f (Icc a b ×ˢ Icc c d) (volume.prod volume)) :
    IntegrableOn (fun x => ∫ y in Icc c d, f (x, y)) (Icc a b) ∧
      ∫ z in Icc a b ×ˢ Icc c d, f z ∂(volume.prod volume) =
        ∫ x in Icc a b, ∫ y in Icc c d, f (x, y) := by
  refine ⟨?_, setIntegral_prod f hf⟩
  rw [IntegrableOn, ← Measure.prod_restrict] at hf
  exact hf.integral_prod_left

/-- If `f` is continuous on `A × B`, then `F(x) = ∫_B f(x, y) dy` is continuous on `A`. -/
theorem fubini_box_continuousOn {m k : ℕ} {a b : Fin m → ℝ} {c d : Fin k → ℝ}
    {f : (Fin m → ℝ) × (Fin k → ℝ) → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun x => ∫ y in Icc c d, f (x, y)) (Icc a b) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  refine continuousOn_of_dominated (bound := fun _ => M) (fun x hx => ?_) (fun x hx => ?_)
    (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_
  · exact (hf.comp (by fun_prop) fun y hy => ⟨hx, hy⟩).aestronglyMeasurable measurableSet_Icc
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun y hy => hM _ ⟨hx, hy⟩)
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun y hy =>
      hf.comp (by fun_prop) fun x hx => ⟨hx, hy⟩)

/-- Fubini's theorem on a box: let `A ⊆ ℝ^m` and `B ⊆ ℝ^k` be boxes, and let `f : A × B → ℝ` be
integrable. Suppose that for each `x` in `A` the function `y ↦ f(x, y)` is integrable on `B`, and
let `F(x) = ∫_B f(x, y) dy`. Then `F` is integrable on `A`, and
`∫_{A × B} f = ∫_A F = ∫_A (∫_B f(x, y) dy) dx`. If `f` is continuous, the hypotheses hold, `F` is
continuous, and the same holds with the roles of `x` and `y` exchanged.

In Lean: the last statement, for a function `f` that is continuous on `A × B`: `f` is integrable
on `A × B`, each `y ↦ f(x, y)` is integrable on `B`, the two inner integrals are continuous, and
the integral over `A × B` is equal to the two iterated integrals. The first statement is
`fubini_box_integrable`. The proof uses `MeasureTheory.setIntegral_prod` and
`MeasureTheory.integral_integral_swap` of Mathlib. -/
@[book "thm:fubini-box"]
theorem fubini_box {m k : ℕ} {a b : Fin m → ℝ} {c d : Fin k → ℝ}
    {f : (Fin m → ℝ) × (Fin k → ℝ) → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    IntegrableOn f (Icc a b ×ˢ Icc c d) (volume.prod volume) ∧
      (∀ x ∈ Icc a b, IntegrableOn (fun y => f (x, y)) (Icc c d)) ∧
      ContinuousOn (fun x => ∫ y in Icc c d, f (x, y)) (Icc a b) ∧
      ContinuousOn (fun y => ∫ x in Icc a b, f (x, y)) (Icc c d) ∧
      ∫ z in Icc a b ×ˢ Icc c d, f z ∂(volume.prod volume) =
        ∫ x in Icc a b, ∫ y in Icc c d, f (x, y) ∧
      ∫ x in Icc a b, ∫ y in Icc c d, f (x, y) = ∫ y in Icc c d, ∫ x in Icc a b, f (x, y) := by
  have hi : IntegrableOn f (Icc a b ×ˢ Icc c d) (volume.prod volume) :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hsw : ContinuousOn (fun q : (Fin k → ℝ) × (Fin m → ℝ) => f (q.2, q.1))
      (Icc c d ×ˢ Icc a b) :=
    hf.comp (f := fun q : (Fin k → ℝ) × (Fin m → ℝ) => (q.2, q.1)) (by fun_prop)
      fun q hq => ⟨hq.2, hq.1⟩
  have hx : ∀ x ∈ Icc a b, IntegrableOn (fun y => f (x, y)) (Icc c d) := fun x hx =>
    ContinuousOn.integrableOn_compact isCompact_Icc
      (hf.comp (f := fun y : Fin k → ℝ => (x, y)) (by fun_prop) fun y hy => ⟨hx, hy⟩)
  have hy : ContinuousOn (fun y => ∫ x in Icc a b, f (x, y)) (Icc c d) :=
    fubini_box_continuousOn (f := fun q : (Fin k → ℝ) × (Fin m → ℝ) => f (q.2, q.1)) hsw
  refine ⟨hi, hx, fubini_box_continuousOn hf, hy, setIntegral_prod f hi, ?_⟩
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  exact integral_integral_swap hi

/-- The region `{(x, y) : a ≤ x ≤ b, g(x) ≤ y ≤ h(x)}` of the first type. -/
def multRegionOne (a b : ℝ) (g h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ g p.1 ≤ p.2 ∧ p.2 ≤ h p.1}

/-- Regions of the two types: let `g, h : [a, b] → ℝ` be continuous with `g ≤ h`. The set
`D = {(x, y) : a ≤ x ≤ b, g(x) ≤ y ≤ h(x)}` is a region of the first type. Let
`p, q : [c, d] → ℝ` be continuous with `p ≤ q`. The set `D = {(x, y) : c ≤ y ≤ d, p(y) ≤ x ≤ q(y)}`
is a region of the second type.

In Lean: the regions of the first type are `multRegionOne`. -/
@[book "def:mult-region-types"]
def multRegionTwo (c d : ℝ) (p q : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | z.2 ∈ Icc c d ∧ p z.2 ≤ z.1 ∧ z.1 ≤ q z.2}

/-- Fubini's theorem on regions between graphs: let `f` be continuous on a region `D` of the first
type. Then `∬_D f dA = ∫_a^b (∫_{g(x)}^{h(x)} f(x, y) dy) dx`. If `D` is of the second type, then
`∬_D f dA = ∫_c^d ∫_{p(y)}^{q(y)} f(x, y) dx dy`.

In Lean: the first type, with `f`, `g` and `h` continuous on all of their spaces, and the inner and
outer integrals over the sets `[g(x), h(x)]` and `[a, b]`.

Partial: The regions of the second type, and a function `f` that is continuous only on `D`, are left
out. -/
theorem fubini_region {a b : ℝ} {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ p in multRegionOne a b g h, f p ∂(volume.prod volume) =
      ∫ x in Icc a b, ∫ y in Icc (g x) (h x), f (x, y) := by
  set D := multRegionOne a b g h with hDdef
  have hDc : IsClosed D :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hg.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (hh.comp continuous_fst)))
  obtain ⟨m, hm⟩ := (isCompact_Icc.image hg : IsCompact (g '' Icc a b)).bddBelow
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hh : IsCompact (h '' Icc a b)).bddAbove
  have hsub : D ⊆ Icc a b ×ˢ Icc m M := fun p hp =>
    ⟨hp.1, (hm (mem_image_of_mem g hp.1)).trans hp.2.1,
      hp.2.2.trans (hM (mem_image_of_mem h hp.1))⟩
  have hDk : IsCompact D := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hDc hsub
  have hint : IntegrableOn f D (volume.prod volume) := hf.continuousOn.integrableOn_compact hDk
  rw [← integral_indicator hDc.measurableSet,
    integral_prod _ ((integrable_indicator_iff hDc.measurableSet).2 hint),
    ← integral_indicator measurableSet_Icc]
  congr 1
  ext x
  by_cases hx : x ∈ Icc a b
  · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Icc]
    congr 1
    ext y
    by_cases hy : y ∈ Icc (g x) (h x)
    · rw [indicator_of_mem hy, indicator_of_mem (show (x, y) ∈ D from ⟨hx, hy.1, hy.2⟩)]
    · rw [indicator_of_notMem hy,
        indicator_of_notMem (show (x, y) ∉ D from fun hD => hy ⟨hD.2.1, hD.2.2⟩)]
  · rw [indicator_of_notMem hx]
    have h0 : ∀ y, D.indicator f (x, y) = 0 := fun y =>
      indicator_of_notMem (fun (hD : (x, y) ∈ D) => hx hD.1) _
    simp [h0]

/-! ### Mass, centre of mass and moment of inertia -/

/-- The mass `m = ∫_D ρ` of the region `D` with the density `ρ`. -/
noncomputable def multMass (D : Set (Fin n → ℝ)) (ρ : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ x in D, ρ x

/-- Centre of mass: let `D ⊆ ℝ^n` be Jordan measurable with `v(D) > 0`, and let `ρ` be continuous
and positive on the closure of `D`. The mass of `D` with the density `ρ` is `m = ∫_D ρ`. The centre
of mass of `D` is the point `x̄` with the coordinates `x̄_i = (1/m) ∫_D x_i ρ(x) dx`. When `ρ` is
constant, `x̄` does not depend on `ρ`, and it is the centroid of `D`.

In Lean: the mass is `multMass`, and `multCentre_const` is the last claim. -/
@[book "def:centre-of-mass"]
noncomputable def multCentre (D : Set (Fin n → ℝ)) (ρ : (Fin n → ℝ) → ℝ) : Fin n → ℝ :=
  fun i => (multMass D ρ)⁻¹ * ∫ x in D, x i * ρ x

/-- For a constant density, the centre of mass does not depend on the density. -/
theorem multCentre_const (D : Set (Fin n → ℝ)) {c : ℝ} (hc : c ≠ 0) :
    multCentre D (fun _ => c) = multCentre D (fun _ => 1) := by
  funext i
  simp only [multCentre, multMass, setIntegral_const, smul_eq_mul, mul_one, integral_mul_const]
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hc, mul_one]

/-- Moment of inertia: let `D` and `ρ` be as in `def:centre-of-mass`, and let `r(x)` be the
distance from `x` to a fixed line, the axis. The moment of inertia of `D` about the axis is
`I = ∫_D r(x)^2 ρ(x) dx`.

In Lean: the distance to the axis is a function `r`. -/
@[book "def:moment-of-inertia"]
noncomputable def multInertia (D : Set (Fin n → ℝ)) (ρ r : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ x in D, r x ^ 2 * ρ x

end Math3.N2
