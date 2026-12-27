/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Math3.Core

/-!
# P3 Chapter 3: Independence and the 0-1 laws

This module states and proves results of Chapter 3 of the volume P3.

* Independent σ-algebras, classes of events and random elements, and their link to Mathlib's
  `iIndep`, `iIndepSets` and `iIndepFun`.
* Independence is checked on π-systems, and the grouping lemma for a family of disjoint blocks.
* Independence as a product law, and the mean of a product.
* Kolmogorov's extension theorem for a consistent sequence of laws on the spaces `ℝ^n`.
* The pairwise independent family of `k` bits, and the sum of variances under pairwise
  independence.
* The tail σ-algebra, Kolmogorov's 0-1 law and constant tail variables.
* The exchangeable σ-algebra and the approximation of an event by a finite part.

Not stated here: the Borel-Cantelli lemma for pairwise independent events, the runs of heads, the
radius of a random power series, the Hewitt-Savage 0-1 law, the 0-1 laws for a random walk, and the
algorithms of the chapter.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter Topology Function
open scoped ENNReal

universe u

section Definitions

variable {Ω ι : Type*} [m0 : MeasurableSpace Ω]

/-- The product rule for classes of events: for each finite set `J` and each choice
`A_j ∈ C_j`, the probability of the intersection is the product of the probabilities. -/
def IndepClasses (C : ι → Set (Set Ω)) (P : Measure Ω) : Prop :=
  ∀ (J : Finset ι) {A : ι → Set Ω}, (∀ j ∈ J, A j ∈ C j) → P (⋂ j ∈ J, A j) = ∏ j ∈ J, P (A j)

/-- **Definition (independent σ-algebras).** Let `(Ω, F, P)` be a probability space and let
`(F_i)_{i ∈ I}` be a family of sub-σ-algebras of `F`. The family is a family of independent
σ-algebras when for each finite set `J ⊆ I` and each choice of events `A_j ∈ F_j` for `j ∈ J`,
`P(⋂_{j ∈ J} A_j) = ∏_{j ∈ J} P(A_j)`. Random elements `(X_i)` are independent when the
σ-algebras `σ(X_i)` are independent. Classes of events `(C_i)` are independent when the product
rule holds for each finite `J` and each choice `A_j ∈ C_j`.

In Lean: the product rule for the classes of events is `IndepClasses`; the σ-algebras are
independent when their classes of measurable sets are, and random elements by
`IndepElements`. The three notions are Mathlib's `iIndepSets`, `iIndep` and `iIndepFun`
(`indepClasses_iff`, `indepSigmaAlgebras_iff`, `indepElements_iff`). -/
@[book "def:indep-sigma-algebras"]
def IndepSigmaAlgebras (F : ι → MeasurableSpace Ω) (P : Measure Ω) : Prop :=
  IndepClasses (fun i ↦ {s | MeasurableSet[F i] s}) P

/-- Random elements are independent when the σ-algebras `σ(X_i)` are independent. -/
def IndepElements {β : ι → Type*} [m : ∀ i, MeasurableSpace (β i)] (X : ∀ i, Ω → β i)
    (P : Measure Ω) : Prop :=
  IndepSigmaAlgebras (fun i ↦ (m i).comap (X i)) P

theorem indepClasses_iff (C : ι → Set (Set Ω)) (P : Measure Ω) :
    IndepClasses C P ↔ iIndepSets C P :=
  (iIndepSets_iff C P).symm

theorem indepSigmaAlgebras_iff (F : ι → MeasurableSpace Ω) (P : Measure Ω) :
    IndepSigmaAlgebras F P ↔ iIndep F P :=
  (iIndep_iff F P).symm

theorem indepElements_iff {β : ι → Type*} [m : ∀ i, MeasurableSpace (β i)] (X : ∀ i, Ω → β i)
    (P : Measure Ω) : IndepElements X P ↔ iIndepFun X P :=
  (indepSigmaAlgebras_iff _ P).trans (iIndepFun_iff_iIndep m X P).symm

variable {P : Measure Ω}

/-- **Theorem (independence is checked on π-systems).** Let `(P_i)_{i ∈ I}` be classes of
events, each a π-system. If the classes `P_i` are independent, then the σ-algebras `σ(P_i)` are
independent.

In Lean: by Mathlib's `iIndepSets.iIndep`. The classes consist of measurable sets. -/
@[book "thm:indep-pi-system"]
theorem indep_pi_system [IsProbabilityMeasure P] (C : ι → Set (Set Ω))
    (hC : ∀ i, IsPiSystem (C i)) (hCm : ∀ i, ∀ s ∈ C i, MeasurableSet s)
    (h : IndepClasses C P) : IndepSigmaAlgebras (fun i ↦ generateFrom (C i)) P :=
  (indepSigmaAlgebras_iff _ P).2 <|
    iIndepSets.iIndep (m := fun i ↦ generateFrom (C i)) (fun i ↦ generateFrom_le (hCm i)) C hC
      (fun _ ↦ rfl) ((indepClasses_iff C P).1 h)

/-- **Theorem (grouping lemma).** Let `(F_i)_{i ∈ I}` be independent σ-algebras, and let
`(I_k)_{k ∈ K}` be disjoint subsets of `I`. Put `G_k = σ(⋃_{i ∈ I_k} F_i)`. Then the σ-algebras
`(G_k)_{k ∈ K}` are independent.

In Lean: `G_k` is the supremum `⨆ i ∈ I_k, F_i`. The proof is an induction on the finite set of
blocks, with Mathlib's `indep_iSup_of_disjoint` for two blocks at each step. -/
@[book "thm:indep-grouping"]
theorem indep_grouping [IsProbabilityMeasure P] {K : Type*} (F : ι → MeasurableSpace Ω)
    (hF : ∀ i, F i ≤ m0) (h : IndepSigmaAlgebras F P) (I : K → Set ι)
    (hI : Pairwise (Disjoint on I)) : IndepSigmaAlgebras (fun k ↦ ⨆ i ∈ I k, F i) P := by
  classical
  rw [indepSigmaAlgebras_iff] at h ⊢
  rw [iIndep_iff]
  intro J
  induction J using Finset.induction_on with
  | empty => intro A _; simp
  | insert a J haJ ih =>
    intro A hA
    rw [Finset.set_biInter_insert, Finset.prod_insert haJ,
      ← ih (f := A) (fun k hk ↦ hA k (Finset.mem_insert_of_mem hk))]
    have hdis : Disjoint (I a) (⋃ k ∈ J, I k) := by
      simp only [Set.disjoint_iUnion_right]
      intro k hk
      exact hI (by rintro rfl; exact haJ hk)
    have hind := indep_iSup_of_disjoint hF h hdis
    refine (Indep_iff _ _ _).1 hind _ _ (hA a (Finset.mem_insert_self a J)) ?_
    refine Finset.measurableSet_biInter J (fun k hk ↦ ?_)
    have hle : (⨆ i ∈ I k, F i) ≤ ⨆ i ∈ ⋃ k ∈ J, I k, F i :=
      biSup_mono (fun i hi ↦ Set.mem_iUnion₂.2 ⟨k, hk, hi⟩)
    exact hle _ (hA k (Finset.mem_insert_of_mem hk))

end Definitions

section Products

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Proposition (independence is a product law).** The random elements `X` and `Y` are
independent if and only if `μ_{(X, Y)} = μ_X ⊗ μ_Y` on `E ⊗ G`. The same holds for `n` random
elements `X_1, …, X_n` and the product of their `n` laws.

In Lean: by Mathlib's `indepFun_iff_map_prod_eq_prod_map_map` and
`iIndepFun_iff_map_fun_eq_pi_map`. -/
@[book "prop:indep-product-law"]
theorem indep_product_law [IsProbabilityMeasure P] {E G : Type*} [MeasurableSpace E]
    [MeasurableSpace G] {X : Ω → E} {Y : Ω → G} (hX : Measurable X) (hY : Measurable Y) :
    (X ⟂ᵢ[P] Y ↔ P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y)) ∧
      ∀ {n : ℕ} {E' : Fin n → Type u} [∀ i, MeasurableSpace (E' i)] (Z : ∀ i, Ω → E' i),
        (∀ i, Measurable (Z i)) →
          (iIndepFun Z P ↔ P.map (fun ω i ↦ Z i ω) = Measure.pi (fun i ↦ P.map (Z i))) :=
  ⟨indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    fun _ hZ ↦ iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hZ i).aemeasurable)⟩

/-- **Proposition (the mean of a product).** Let `X` and `Y` be independent real random
variables.
1. If `X, Y ≥ 0`, then `E[XY] = E[X] E[Y]`, with values in `[0, ∞]`.
2. If `X` and `Y` are integrable, then `XY` is integrable and `E[XY] = E[X] E[Y]`.
3. If `f` and `g` are Borel functions with `f(X)` and `g(Y)` integrable, then
   `E[f(X) g(Y)] = E[f(X)] E[g(Y)]`.

In Lean: part 1 with the lower Lebesgue integral of `ENNReal.ofReal`, by Mathlib's
`lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun`; part 2 by `IndepFun.integrable_mul` and
`IndepFun.integral_mul_eq_mul_integral`; part 3 by `IndepFun.integral_fun_comp_mul_comp`. -/
@[book "prop:indep-mean-product"]
theorem indep_mean_product [IsProbabilityMeasure P] :
    (∀ X Y : Ω → ℝ, Measurable X → Measurable Y → (∀ ω, 0 ≤ X ω) → (∀ ω, 0 ≤ Y ω) →
      X ⟂ᵢ[P] Y → ∫⁻ ω, ENNReal.ofReal (X ω * Y ω) ∂P =
        (∫⁻ ω, ENNReal.ofReal (X ω) ∂P) * ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P) ∧
    (∀ X Y : Ω → ℝ, X ⟂ᵢ[P] Y → Integrable X P → Integrable Y P →
      Integrable (X * Y) P ∧ P[X * Y] = P[X] * P[Y]) ∧
    (∀ (X Y : Ω → ℝ) (f g : ℝ → ℝ), X ⟂ᵢ[P] Y → Measurable X → Measurable Y →
      Measurable f → Measurable g → Integrable (f ∘ X) P → Integrable (g ∘ Y) P →
      ∫ ω, f (X ω) * g (Y ω) ∂P = (∫ ω, f (X ω) ∂P) * ∫ ω, g (Y ω) ∂P) := by
  refine ⟨fun X Y hX hY hX0 _ h ↦ ?_, fun X Y h hX hY ↦
    ⟨h.integrable_mul hX hY, h.integral_mul_eq_mul_integral hX.1 hY.1⟩,
    fun X Y f g h hX hY hf hg _ _ ↦ h.integral_fun_comp_mul_comp hX.aemeasurable hY.aemeasurable
      hf.aestronglyMeasurable hg.aestronglyMeasurable⟩
  have h' := h.comp ENNReal.measurable_ofReal ENNReal.measurable_ofReal
  simp_rw [ENNReal.ofReal_mul (hX0 _)]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (ENNReal.measurable_ofReal.comp hX) (ENNReal.measurable_ofReal.comp hY) h'

end Products

section Extension

/-- The largest element of a finite set of indices, plus one. -/
def indepTop (J : Finset ℕ) : ℕ := J.sup (· + 1)

theorem indep_lt_top {J : Finset ℕ} {j : ℕ} (hj : j ∈ J) : j < indepTop J :=
  Nat.lt_of_succ_le (Finset.le_sup (f := fun i ↦ i + 1) hj)

/-- The first `n` coordinates of a point of `ℝ^m`, for `n ≤ m`. -/
def indepTrunc {n m : ℕ} (h : n ≤ m) (x : Fin m → ℝ) : Fin n → ℝ := fun i ↦ x (Fin.castLE h i)

theorem measurable_indepTrunc {n m : ℕ} (h : n ≤ m) : Measurable (indepTrunc h) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- A consistent sequence of laws is consistent along each truncation `ℝ^m → ℝ^n`. -/
theorem indep_map_trunc (ν : ∀ n, Measure (Fin n → ℝ))
    (hν : ∀ n (B : Set (Fin n → ℝ)), MeasurableSet B → ν (n + 1) {x | Fin.init x ∈ B} = ν n B)
    {n m : ℕ} (h : n ≤ m) : (ν m).map (indepTrunc h) = ν n := by
  induction m, h using Nat.le_induction with
  | base =>
    have e : ∀ h' : n ≤ n, indepTrunc h' = id := fun _ ↦ by funext x i; rfl
    rw [e, Measure.map_id]
  | succ m hnm ih =>
    have hmi : Measurable (fun x : Fin (m + 1) → ℝ ↦ Fin.init x) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hinit : (ν (m + 1)).map (fun x : Fin (m + 1) → ℝ ↦ Fin.init x) = ν m := by
      ext B hB
      rw [Measure.map_apply hmi hB]
      exact hν m B hB
    have e : ∀ h' : n ≤ m + 1,
        indepTrunc h' = indepTrunc hnm ∘ (fun x : Fin (m + 1) → ℝ ↦ Fin.init x) :=
      fun _ ↦ by funext x i; rfl
    rw [e, ← Measure.map_map (measurable_indepTrunc hnm) hmi, hinit, ih]

/-- The coordinates in `J` of a point of `ℝ^{max J + 1}`. -/
def indepRead (J : Finset ℕ) (x : Fin (indepTop J) → ℝ) : J → ℝ :=
  fun j ↦ x ⟨j.1, indep_lt_top j.2⟩

theorem measurable_indepRead (J : Finset ℕ) : Measurable (indepRead J) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- The finite-dimensional laws on the spaces `ℝ^J` given by a sequence of laws on `ℝ^n`. -/
noncomputable def indepFamily (ν : ∀ n, Measure (Fin n → ℝ)) (J : Finset ℕ) : Measure (J → ℝ) :=
  (ν (indepTop J)).map (indepRead J)

theorem indepFamily_projective (ν : ∀ n, Measure (Fin n → ℝ))
    (hν : ∀ n (B : Set (Fin n → ℝ)), MeasurableSet B → ν (n + 1) {x | Fin.init x ∈ B} = ν n B) :
    IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ ℝ) (indepFamily ν) := by
  intro I J hJI
  have hle : indepTop J ≤ indepTop I := Finset.sup_mono hJI
  have e : Finset.restrict₂ (π := fun _ : ℕ ↦ ℝ) hJI ∘ indepRead I =
      indepRead J ∘ indepTrunc hle := by
    funext x j; rfl
  unfold indepFamily
  symm
  calc ((ν (indepTop I)).map (indepRead I)).map (Finset.restrict₂ (π := fun _ : ℕ ↦ ℝ) hJI)
      = (ν (indepTop I)).map (Finset.restrict₂ (π := fun _ : ℕ ↦ ℝ) hJI ∘ indepRead I) :=
        Measure.map_map (Finset.measurable_restrict₂ _) (measurable_indepRead I)
    _ = (ν (indepTop I)).map (indepRead J ∘ indepTrunc hle) := by rw [e]
    _ = ((ν (indepTop I)).map (indepTrunc hle)).map (indepRead J) :=
        (Measure.map_map (measurable_indepRead J) (measurable_indepTrunc hle)).symm
    _ = (ν (indepTop J)).map (indepRead J) := by rw [indep_map_trunc ν hν hle]

/-- **Theorem (Kolmogorov's extension theorem).** For each `n ≥ 1` let `ν_n` be a probability on
`ℝ^n` with the Borel sets. Suppose that the family is consistent: for each `n` and each Borel
set `B ⊆ ℝ^n`, `ν_{n+1}(B × ℝ) = ν_n(B)`. Then there is exactly one probability `ν` on `ℝ^ℕ`
with the product σ-algebra such that `ν(B × ℝ × ℝ × ⋯) = ν_n(B)` for each `n` and each Borel
set `B ⊆ ℝ^n`.

In Lean: the set `B × ℝ` is `{x | Fin.init x ∈ B}`, and `B × ℝ × ℝ × ⋯` is the set of
sequences whose first `n` terms lie in `B`. The sequence starts at `n = 0`, where the condition
holds for each probability. The law `ν` is Mathlib's `projectiveLimit` of the laws on the spaces
`ℝ^J` for finite `J ⊆ ℕ`, and it is unique by `IsProjectiveLimit.unique`. -/
@[book "thm:indep-kolmogorov-extension"]
theorem indep_kolmogorov_extension (ν : ∀ n, Measure (Fin n → ℝ))
    [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n (B : Set (Fin n → ℝ)), MeasurableSet B → ν (n + 1) {x | Fin.init x ∈ B} = ν n B) :
    ∃! μ : Measure (ℕ → ℝ), IsProbabilityMeasure μ ∧
      ∀ n (B : Set (Fin n → ℝ)), MeasurableSet B → μ {x | (fun i : Fin n ↦ x i) ∈ B} = ν n B := by
  have hP := indepFamily_projective ν hν
  haveI : ∀ J, IsProbabilityMeasure (indepFamily ν J) :=
    fun J ↦ (Measure.isProbabilityMeasure_map_iff (measurable_indepRead J).aemeasurable).2
      inferInstance
  have hfirst : ∀ n, Measurable (fun (x : ℕ → ℝ) (i : Fin n) ↦ x i) :=
    fun n ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have key : ∀ μ : Measure (ℕ → ℝ), (∀ n (B : Set (Fin n → ℝ)), MeasurableSet B →
      μ {x | (fun i : Fin n ↦ x i) ∈ B} = ν n B) ↔
        ∀ n, μ.map (fun (x : ℕ → ℝ) (i : Fin n) ↦ x i) = ν n := by
    intro μ
    refine ⟨fun h n ↦ ?_, fun h n B hB ↦ ?_⟩
    · ext B hB
      rw [Measure.map_apply (hfirst n) hB]
      exact h n B hB
    · have e := Measure.map_apply (μ := μ) (hfirst n) hB
      rw [h n] at e
      exact e.symm
  refine ⟨projectiveLimit (indepFamily ν) hP, ⟨inferInstance, (key _).2 fun n ↦ ?_⟩, ?_⟩
  · have hn : n ≤ indepTop (Finset.range n) := by
      cases n with
      | zero => exact Nat.zero_le _
      | succ n => exact indep_lt_top (Finset.mem_range.2 (Nat.lt_succ_self n))
    have hg : Measurable (fun (y : Finset.range n → ℝ) (i : Fin n) ↦
        y ⟨i, Finset.mem_range.2 i.2⟩) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hr : Measurable (Finset.restrict (π := fun _ : ℕ ↦ ℝ) (Finset.range n)) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hfac : (fun (x : ℕ → ℝ) (i : Fin n) ↦ x i) =
        (fun (y : Finset.range n → ℝ) (i : Fin n) ↦ y ⟨i, Finset.mem_range.2 i.2⟩) ∘
          Finset.restrict (π := fun _ : ℕ ↦ ℝ) (Finset.range n) := by
      funext x i; rfl
    have e : (fun (y : Finset.range n → ℝ) (i : Fin n) ↦ y ⟨i, Finset.mem_range.2 i.2⟩) ∘
        indepRead (Finset.range n) = indepTrunc hn := by
      funext x i; rfl
    rw [hfac, ← Measure.map_map hg hr, isProjectiveLimit_projectiveLimit hP (Finset.range n),
      indepFamily, Measure.map_map hg (measurable_indepRead _), e, indep_map_trunc ν hν hn]
  · rintro μ ⟨_, h⟩
    have h' := (key μ).1 h
    have hlim : IsProjectiveLimit μ (indepFamily ν) := by
      intro J
      have e : Finset.restrict (π := fun _ : ℕ ↦ ℝ) J =
          indepRead J ∘ (fun (x : ℕ → ℝ) (i : Fin (indepTop J)) ↦ x i) := by
        funext x j; rfl
      rw [e, ← Measure.map_map (measurable_indepRead J) (hfirst _), h']
      rfl
    exact hlim.unique (isProjectiveLimit_projectiveLimit hP)

end Extension

section Pairwise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}

/-- **Definition (the pairwise independent family of `k` bits).** Let `B_1, …, B_k` be
independent fair bits. For each nonempty set `S ⊆ {1, …, k}` put `Y_S = ∑_{i ∈ S} B_i mod 2`.
The `2^k - 1` bits `Y_S` are the pairwise independent family of `k` bits. For `k = 2` they are
`B_1`, `B_2` and `B_1 ⊕ B_2`.

In Lean: the bits take values in `Fin 2`, where the sum is the sum mod 2. The bit `Y_S` is
defined for each set `S`; the family uses the nonempty sets. -/
@[book "def:indep-pairwise-family"]
def indepXorBit (B : Fin k → Ω → Fin 2) (S : Finset (Fin k)) (ω : Ω) : Fin 2 :=
  ∑ i ∈ S, B i ω

/-- A fair bit `U` plus a function of an independent random element `Z` is a fair bit, and it
stays fair on each event of `Z`. -/
theorem indep_xor_aux {β : Type*} [MeasurableSpace β] {U : Ω → Fin 2} {Z : Ω → β}
    (hU : ∀ a, P (U ⁻¹' {a}) = 2⁻¹) (hUm : Measurable U) (hUZ : U ⟂ᵢ[P] Z)
    (hZ : Measurable Z) {w : β → Fin 2} (hw : Measurable w) (a : Fin 2) {T : Set β}
    (hT : MeasurableSet T) :
    P ({ω | U ω + w (Z ω) = a} ∩ Z ⁻¹' T) = 2⁻¹ * P (Z ⁻¹' T) := by
  have key : ∀ u c b : Fin 2, (u + c = b ↔ (u = b - 0 ∧ c = 0) ∨ (u = b - 1 ∧ c = 1)) := by
    decide
  have h01 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  have hE : ∀ c, MeasurableSet (T ∩ w ⁻¹' {c}) := fun c ↦ hT.inter (hw (measurableSet_singleton c))
  have hsplit : {ω | U ω + w (Z ω) = a} ∩ Z ⁻¹' T =
      (U ⁻¹' {a - 0} ∩ Z ⁻¹' (T ∩ w ⁻¹' {0})) ∪ (U ⁻¹' {a - 1} ∩ Z ⁻¹' (T ∩ w ⁻¹' {1})) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union,
      Set.mem_singleton_iff]
    rw [key]
    tauto
  have hT' : Z ⁻¹' T = Z ⁻¹' (T ∩ w ⁻¹' {0}) ∪ Z ⁻¹' (T ∩ w ⁻¹' {1}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff]
    have := h01 (w (Z ω))
    tauto
  have hdis : ∀ A A' : Set Ω, Disjoint (A ∩ Z ⁻¹' (T ∩ w ⁻¹' {0})) (A' ∩ Z ⁻¹' (T ∩ w ⁻¹' {1})) :=
    fun A A' ↦ Set.disjoint_left.2 fun ω h0 h1 ↦ by
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at h0 h1
      exact absurd (h0.2.2.symm.trans h1.2.2) (by decide)
  have hdis' : Disjoint (Z ⁻¹' (T ∩ w ⁻¹' {0})) (Z ⁻¹' (T ∩ w ⁻¹' {1})) := by
    simpa using hdis univ univ
  rw [hsplit, measure_union (hdis _ _) ((hUm (measurableSet_singleton _)).inter (hZ (hE 1))),
    hUZ.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) (hE 0),
    hUZ.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) (hE 1), hU, hU, ← mul_add,
    hT', measure_union hdis' (hZ (hE 1))]

/-- The parts of `indep_xor` for given sets `S` and `T`. The proof writes `Y_S` as `B_j` plus a
function of the other bits, for a `j` in one set and not in the other. -/
theorem indep_xor_parts [IsProbabilityMeasure P] (B : Fin k → Ω → Fin 2)
    (hB : ∀ i, Measurable (B i)) (hind : iIndepFun B P) (hfair : ∀ i a, P (B i ⁻¹' {a}) = 2⁻¹) :
    (∀ S : Finset (Fin k), S.Nonempty → ∀ a, P (indepXorBit B S ⁻¹' {a}) = 2⁻¹) ∧
    (∀ S T : Finset (Fin k), S.Nonempty → T.Nonempty → S ≠ T →
      indepXorBit B S ⟂ᵢ[P] indepXorBit B T) ∧
    (∀ S T : Finset (Fin k), S.Nonempty → T.Nonempty → S ≠ T →
      indepXorBit B (symmDiff S T) = indepXorBit B S + indepXorBit B T ∧
      P (indepXorBit B S ⁻¹' {1} ∩ indepXorBit B T ⁻¹' {1} ∩
        indepXorBit B (symmDiff S T) ⁻¹' {1}) = 0 ∧
      P (indepXorBit B S ⁻¹' {1} ∩ indepXorBit B T ⁻¹' {1} ∩
        indepXorBit B (symmDiff S T) ⁻¹' {1}) ≠
        P (indepXorBit B S ⁻¹' {1}) * P (indepXorBit B T ⁻¹' {1}) *
          P (indepXorBit B (symmDiff S T) ⁻¹' {1})) := by
  classical
  -- the bits outside a set `R`, masked to `0`
  let Zm : Finset (Fin k) → Ω → Fin k → Fin 2 := fun R ω i ↦ if i ∈ R then B i ω else 0
  have hvec : Measurable (fun ω i ↦ B i ω) := Measurable.of_eval hB
  have hZm : ∀ R, Measurable (Zm R) := fun R ↦
    (measurable_of_finite (fun (v : Fin k → Fin 2) (i : Fin k) ↦ if i ∈ R then v i else 0)).comp
      hvec
  have hY : ∀ S, Measurable (indepXorBit B S) := fun S ↦
    (measurable_of_finite (fun v : Fin k → Fin 2 ↦ ∑ i ∈ S, v i)).comp hvec
  have hmask : ∀ R S : Finset (Fin k), S ⊆ R → ∀ ω, ∑ i ∈ S, Zm R ω i = indepXorBit B S ω :=
    fun R S hS ω ↦ Finset.sum_congr rfl fun i hi ↦ ite_eq_left (hS hi)
  -- the bit `B_j` is independent of the bits outside `j`
  have hindep : ∀ (j : Fin k) (R : Finset (Fin k)), j ∉ R → B j ⟂ᵢ[P] Zm R := by
    intro j R hj
    have h1 := (hind.indepFun_finset {j} R (Finset.disjoint_singleton_left.2 hj) hB).comp
      (measurable_pi_apply (⟨j, Finset.mem_singleton_self j⟩ : ({j} : Finset (Fin k))))
      (measurable_of_finite (fun (v : R → Fin 2) (i : Fin k) ↦
        if h : i ∈ R then v ⟨i, h⟩ else 0))
    have e : Zm R = (fun (v : R → Fin 2) (i : Fin k) ↦ if h : i ∈ R then v ⟨i, h⟩ else 0) ∘
        (fun ω (i : R) ↦ B i ω) := by
      funext ω i
      simp only [Zm, Function.comp_apply, dite_eq_ite]
    rw [e]
    exact h1
  -- the split `Y_S = B_j + Y_{S \ {j}}`
  have hsplit : ∀ (S R : Finset (Fin k)) (j : Fin k), j ∈ S → S.erase j ⊆ R → ∀ a,
      {ω | B j ω + (fun v : Fin k → Fin 2 ↦ ∑ i ∈ S.erase j, v i) (Zm R ω) = a} =
        indepXorBit B S ⁻¹' {a} := by
    intro S R j hj hR a
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, hmask R _ hR ω,
      indepXorBit]
    rw [Finset.add_sum_erase S (fun i ↦ B i ω) hj]
  have part1 : ∀ S : Finset (Fin k), S.Nonempty → ∀ a, P (indepXorBit B S ⁻¹' {a}) = 2⁻¹ := by
    rintro S ⟨j, hj⟩ a
    have h := indep_xor_aux (hfair j) (hB j) (hindep j (S.erase j) (Finset.notMem_erase j S))
      (hZm _) (measurable_of_finite (fun v : Fin k → Fin 2 ↦ ∑ i ∈ S.erase j, v i)) a
      MeasurableSet.univ
    rw [hsplit S (S.erase j) j hj subset_rfl a, Set.preimage_univ, Set.inter_univ, measure_univ,
      mul_one] at h
    exact h
  have part2 : ∀ S T : Finset (Fin k), ∀ j ∈ S, j ∉ T → indepXorBit B S ⟂ᵢ[P] indepXorBit B T := by
    intro S T j hjS hjT
    rw [indepFun_iff_map_prod_eq_prod_map_map (hY S).aemeasurable (hY T).aemeasurable]
    refine Measure.ext_iff_singleton.2 fun p ↦ ?_
    obtain ⟨a, b⟩ := p
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.map_apply ((hY S).prodMk (hY T))
        ((measurableSet_singleton a).prod (measurableSet_singleton b)),
      Set.mk_preimage_prod, Measure.map_apply (hY S) (measurableSet_singleton a),
      Measure.map_apply (hY T) (measurableSet_singleton b), part1 S ⟨j, hjS⟩ a]
    have hjR : j ∉ S.erase j ∪ T := by
      simp only [Finset.mem_union, Finset.notMem_erase j S, false_or]
      exact hjT
    have h := indep_xor_aux (hfair j) (hB j) (hindep j _ hjR) (hZm _)
      (measurable_of_finite (fun v : Fin k → Fin 2 ↦ ∑ i ∈ S.erase j, v i)) a
      (Set.toFinite {v : Fin k → Fin 2 | ∑ i ∈ T, v i = b}).measurableSet
    have hTset : Zm (S.erase j ∪ T) ⁻¹' {v | ∑ i ∈ T, v i = b} = indepXorBit B T ⁻¹' {b} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        hmask _ T Finset.subset_union_right ω]
    rw [hsplit S _ j hjS Finset.subset_union_left a, hTset] at h
    exact h
  refine ⟨part1, fun S T _ _ hST ↦ ?_, fun S T hS hT hST ↦ ?_⟩
  · by_cases h : S ⊆ T
    · have hTS : ¬ T ⊆ S := fun h' ↦ hST (Finset.Subset.antisymm h h')
      obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.1 hTS
      exact (part2 T S j hjT hjS).symm
    · obtain ⟨j, hjS, hjT⟩ := Finset.not_subset.1 h
      exact part2 S T j hjS hjT
  · have hadd : ∀ c : Fin 2, c + c = 0 := by decide
    have hid : indepXorBit B (symmDiff S T) = indepXorBit B S + indepXorBit B T := by
      funext ω
      have e : ∀ U : Finset (Fin k), ∑ i ∈ U, B i ω = ∑ i, if i ∈ U then B i ω else 0 :=
        fun U ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
      simp only [indepXorBit, Pi.add_apply]
      rw [e (symmDiff S T), e S, e T, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [Finset.mem_symmDiff, hS, hT, hadd]
    have hU : (symmDiff S T).Nonempty := Finset.symmDiff_nonempty.2 hST
    have hempty : indepXorBit B S ⁻¹' {1} ∩ indepXorBit B T ⁻¹' {1} ∩
        indepXorBit B (symmDiff S T) ⁻¹' {1} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨h1, h2⟩ h3
      rw [hid, Pi.add_apply, h1, h2] at h3
      exact absurd h3 (by decide)
    refine ⟨hid, by rw [hempty, measure_empty], ?_⟩
    rw [hempty, measure_empty, part1 S hS 1, part1 T hT 1, part1 _ hU 1]
    exact (by simp : (2⁻¹ * 2⁻¹ * 2⁻¹ : ℝ≥0∞) ≠ 0).symm

/-- **Proposition (the family is pairwise independent).**
1. Each `Y_S` is a fair bit.
2. For distinct nonempty sets `S` and `T`, the bits `Y_S` and `Y_T` are independent.
3. For `k ≥ 2` the family is not mutually independent: for distinct nonempty `S` and `T` with
   `U = S △ T`, `Y_U = Y_S ⊕ Y_T`, and `P(Y_S = Y_T = Y_U = 1) = 0`.

In Lean: the bits `B_i` are measurable, independent (`iIndepFun`) and fair. Part 3 also states
that the product rule fails for the three bits `Y_S`, `Y_T`, `Y_U`. The last claim is that the
bits `Y_S` for the nonempty sets `S` are not independent when `k ≥ 2`. -/
@[book "prop:indep-xor"]
theorem indep_xor [IsProbabilityMeasure P] (B : Fin k → Ω → Fin 2) (hB : ∀ i, Measurable (B i))
    (hind : iIndepFun B P) (hfair : ∀ i a, P (B i ⁻¹' {a}) = 2⁻¹) :
    (∀ S : Finset (Fin k), S.Nonempty → ∀ a, P (indepXorBit B S ⁻¹' {a}) = 2⁻¹) ∧
    (∀ S T : Finset (Fin k), S.Nonempty → T.Nonempty → S ≠ T →
      indepXorBit B S ⟂ᵢ[P] indepXorBit B T) ∧
    (∀ S T : Finset (Fin k), S.Nonempty → T.Nonempty → S ≠ T →
      indepXorBit B (symmDiff S T) = indepXorBit B S + indepXorBit B T ∧
      P (indepXorBit B S ⁻¹' {1} ∩ indepXorBit B T ⁻¹' {1} ∩
        indepXorBit B (symmDiff S T) ⁻¹' {1}) = 0 ∧
      P (indepXorBit B S ⁻¹' {1} ∩ indepXorBit B T ⁻¹' {1} ∩
        indepXorBit B (symmDiff S T) ⁻¹' {1}) ≠
        P (indepXorBit B S ⁻¹' {1}) * P (indepXorBit B T ⁻¹' {1}) *
          P (indepXorBit B (symmDiff S T) ⁻¹' {1})) ∧
    (2 ≤ k → ¬ iIndepFun (fun S : {S : Finset (Fin k) // S.Nonempty} ↦ indepXorBit B S) P) := by
  obtain ⟨h1, h2, h3⟩ := indep_xor_parts B hB hind hfair
  refine ⟨h1, h2, h3, fun hk h ↦ ?_⟩
  let S : Finset (Fin k) := {⟨0, by omega⟩}
  let T : Finset (Fin k) := {⟨1, by omega⟩}
  have hS : S.Nonempty := Finset.singleton_nonempty _
  have hT : T.Nonempty := Finset.singleton_nonempty _
  have hST : S ≠ T := fun e ↦ by simpa [S, T] using e
  have hU : (symmDiff S T).Nonempty := Finset.symmDiff_nonempty.2 hST
  have hSU : S ≠ symmDiff S T := fun e ↦ hT.ne_empty (symmDiff_eq_left.1 e.symm)
  have hTU : T ≠ symmDiff S T := fun e ↦ hS.ne_empty (symmDiff_eq_right.1 e.symm)
  refine (h3 S T hS hT hST).2.2 ?_
  have e := h.measure_inter_preimage_eq_mul
    {⟨S, hS⟩, ⟨T, hT⟩, ⟨symmDiff S T, hU⟩} (sets := fun _ ↦ {1})
    (fun _ _ ↦ measurableSet_singleton _)
  have n1 : (⟨S, hS⟩ : {S : Finset (Fin k) // S.Nonempty}) ∉
      ({⟨T, hT⟩, ⟨symmDiff S T, hU⟩} : Finset {S : Finset (Fin k) // S.Nonempty}) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
    exact ⟨hST, hSU⟩
  have n2 : (⟨T, hT⟩ : {S : Finset (Fin k) // S.Nonempty}) ∉
      ({⟨symmDiff S T, hU⟩} : Finset {S : Finset (Fin k) // S.Nonempty}) := by
    simp only [Finset.mem_singleton, Subtype.mk.injEq]
    exact hTU
  rw [Finset.prod_insert n1, Finset.prod_insert n2, Finset.prod_singleton,
    Finset.set_biInter_insert, Finset.set_biInter_insert, Finset.set_biInter_singleton,
    ← Set.inter_assoc, ← mul_assoc] at e
  exact e

/-- **Proposition (variances add under pairwise independence).** Let `X_1, …, X_n` be pairwise
independent with finite variances. Then `Var(X_1 + ⋯ + X_n) = Var(X_1) + ⋯ + Var(X_n)`.

In Lean: finite variance is `MemLp (X i) 2`; the proof is Mathlib's `IndepFun.variance_sum`. -/
@[book "prop:indep-variance-pairwise"]
theorem indep_variance_pairwise [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 P) (h : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    variance (∑ i, X i) P = ∑ i, variance (X i) P :=
  IndepFun.variance_sum (fun i _ ↦ hX i) (fun _ _ _ _ hij ↦ h hij)

end Pairwise

section Tail

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}

/-- The tail σ-algebra `⋂_n σ(⋃_{k > n} F_k)` of a sequence of σ-algebras. -/
@[instance_reducible]
def indepTailOf (F : ℕ → MeasurableSpace Ω) : MeasurableSpace Ω := ⨅ n, ⨆ k > n, F k

/-- **Definition (the tail σ-algebra).** The tail σ-algebra of the sequence `X_1, X_2, …` is
`T = ⋂_{n ≥ 1} σ(X_{n+1}, X_{n+2}, …)`. An event of `T` is a tail event, and a random variable
with values in `[-∞, ∞]` that is measurable for `T` is a tail variable. For a sequence of
σ-algebras `F_1, F_2, …` the tail σ-algebra is `⋂_n σ(⋃_{k > n} F_k)`.

In Lean: the sequence is indexed by `ℕ`; the tail σ-algebra of σ-algebras is `indepTailOf`, and
it is Mathlib's `limsup F atTop` (`indepTailOf_eq_limsup`). -/
@[book "def:indep-tail", instance_reducible]
def indepTail {β : Type*} [mβ : MeasurableSpace β] (X : ℕ → Ω → β) : MeasurableSpace Ω :=
  indepTailOf fun k ↦ mβ.comap (X k)

omit m0 in
theorem indepTailOf_eq_limsup (F : ℕ → MeasurableSpace Ω) : indepTailOf F = limsup F atTop := by
  rw [limsup_eq_iInf_iSup_of_nat]
  unfold indepTailOf
  apply le_antisymm
  · exact le_iInf fun n ↦ (iInf_le _ n).trans (iSup₂_mono' fun k hk ↦ ⟨k, le_of_lt hk, le_rfl⟩)
  · exact le_iInf fun n ↦ (iInf_le _ (n + 1)).trans (iSup₂_mono' fun k hk ↦ ⟨k, hk, le_rfl⟩)

/-- **Theorem (Kolmogorov's 0-1 law).** Let `X_1, X_2, …` be independent random elements. Then
each tail event `A` has `P(A) = 0` or `P(A) = 1`. The same holds for the tail σ-algebra of
independent σ-algebras `F_1, F_2, …`.

In Lean: by Mathlib's `measure_zero_or_one_of_measurableSet_limsup_atTop`. -/
@[book "thm:indep-kolmogorov-01"]
theorem indep_kolmogorov_01 [IsProbabilityMeasure P] :
    (∀ {β : Type u} [MeasurableSpace β] (X : ℕ → Ω → β), (∀ n, Measurable (X n)) →
      iIndepFun X P → ∀ A, MeasurableSet[indepTail X] A → P A = 0 ∨ P A = 1) ∧
    (∀ F : ℕ → MeasurableSpace Ω, (∀ n, F n ≤ m0) → iIndep F P →
      ∀ A, MeasurableSet[indepTailOf F] A → P A = 0 ∨ P A = 1) := by
  have h2 : ∀ F : ℕ → MeasurableSpace Ω, (∀ n, F n ≤ m0) → iIndep F P →
      ∀ A, MeasurableSet[indepTailOf F] A → P A = 0 ∨ P A = 1 := by
    intro F hF h A hA
    rw [indepTailOf_eq_limsup] at hA
    exact measure_zero_or_one_of_measurableSet_limsup_atTop hF h hA
  exact ⟨fun X hX h A hA ↦ h2 _ (fun n ↦ (hX n).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 h) A hA,
    h2⟩

/-- **Proposition (tail variables are constant).** Let `Y` be a tail variable of an independent
sequence, with values in `[-∞, ∞]`. Then there is a constant `c ∈ [-∞, ∞]` with `Y = c` almost
surely.

In Lean: `[-∞, ∞]` is `EReal`. Each event `{Y ∈ U}` has probability 0 or 1, and Mathlib's
`exists_eventuallyEq_const_of_forall_separating` gives the constant. -/
@[book "prop:indep-tail-constant"]
theorem indep_tail_constant [IsProbabilityMeasure P] {β : Type u} [MeasurableSpace β]
    (X : ℕ → Ω → β) (hX : ∀ n, Measurable (X n)) (h : iIndepFun X P) (Y : Ω → EReal)
    (hY : Measurable[indepTail X] Y) : ∃ c : EReal, Y =ᵐ[P] fun _ ↦ c := by
  have h01 := (indep_kolmogorov_01 (P := P)).1 X hX h
  have hle : indepTail X ≤ m0 := iInf_le_of_le 0 (iSup₂_le fun k _ ↦ (hX k).comap_le)
  have hsep : ∀ U : Set EReal, MeasurableSet U →
      (∀ᵐ ω ∂P, Y ω ∈ U) ∨ (∀ᵐ ω ∂P, Y ω ∉ U) := by
    intro U hU
    have hA : MeasurableSet[indepTail X] (Y ⁻¹' U) := hY hU
    rcases h01 _ hA with h0 | h1
    · right
      rw [ae_iff]
      have e : {a | ¬ Y a ∉ U} = Y ⁻¹' U := by
        ext a
        simp
      rw [e]
      exact h0
    · left
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff (hle _ hA)).2 h1
  obtain ⟨c, hc⟩ := exists_eventuallyEq_const_of_forall_separating (l := ae P) (f := Y)
    MeasurableSet hsep
  exact ⟨c, hc⟩

/-- A finite permutation of `ℕ`: it moves only finitely many points. -/
def IndepFinitePerm (π : Equiv.Perm ℕ) : Prop := {i | π i ≠ i}.Finite

/-- A set of sequences is symmetric when it is invariant under each finite permutation. -/
def IndepSymmetric (B : Set (ℕ → ℝ)) : Prop :=
  ∀ π : Equiv.Perm ℕ, IndepFinitePerm π → ∀ x, x ∘ π ∈ B ↔ x ∈ B

/-- The σ-algebra of the symmetric sets of the product σ-algebra. -/
@[instance_reducible]
def indepSymmetricSigma : MeasurableSpace (ℕ → ℝ) where
  MeasurableSet' B := MeasurableSet B ∧ IndepSymmetric B
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ _ ↦ Iff.rfl⟩
  measurableSet_compl B hB := ⟨hB.1.compl, fun π hπ x ↦ not_congr (hB.2 π hπ x)⟩
  measurableSet_iUnion f hf := ⟨MeasurableSet.iUnion fun i ↦ (hf i).1, fun π hπ x ↦ by
    simp only [Set.mem_iUnion]
    exact exists_congr fun i ↦ (hf i).2 π hπ x⟩

/-- **Definition (the exchangeable σ-algebra).** Let `X = (X_1, X_2, …)` be a sequence of real
random variables, a random element of `ℝ^ℕ` with the product σ-algebra. A set `B` of the product
σ-algebra is symmetric when `x ∘ π ∈ B` exactly when `x ∈ B`, for each finite permutation `π`
and each `x ∈ ℝ^ℕ`. An event `{X ∈ B}` with a symmetric set `B` is an exchangeable event. These
events form the exchangeable σ-algebra of `X`.

In Lean: the preimage under `X` of the σ-algebra `indepSymmetricSigma` of the symmetric sets;
its events are the exchangeable events (`indepExchangeable_measurableSet_iff`). -/
@[book "def:indep-exchangeable", instance_reducible]
def indepExchangeable (X : Ω → ℕ → ℝ) : MeasurableSpace Ω := indepSymmetricSigma.comap X

omit m0 in
theorem indepExchangeable_measurableSet_iff (X : Ω → ℕ → ℝ) (A : Set Ω) :
    MeasurableSet[indepExchangeable X] A ↔
      ∃ B, MeasurableSet B ∧ IndepSymmetric B ∧ X ⁻¹' B = A := by
  unfold indepExchangeable
  rw [MeasurableSpace.measurableSet_comap]
  exact ⟨fun ⟨B, hB, e⟩ ↦ ⟨B, hB.1, hB.2, e⟩, fun ⟨B, h1, h2, e⟩ ↦ ⟨B, ⟨h1, h2⟩, e⟩⟩

/-- **Lemma (approximation by a finite part).** Let `F_1 ⊆ F_2 ⊆ ⋯` be σ-algebras, and let
`A ∈ σ(⋃_n F_n)`. For each `ε > 0` there are `n` and `A_n ∈ F_n` with `P(A △ A_n) < ε`.

In Lean: the union of the `F_n` is a ring of sets, and the proof is Mathlib's
`exists_measure_symmDiff_lt_of_generateFrom_isSetRing` for the restriction of `P` to
`σ(⋃_n F_n)`. -/
@[book "lem:indep-approximation"]
theorem indep_approximation [IsProbabilityMeasure P] (F : ℕ → MeasurableSpace Ω)
    (hmono : Monotone F) (hF : ∀ n, F n ≤ m0) {A : Set Ω}
    (hA : MeasurableSet[generateFrom (⋃ n, {s | MeasurableSet[F n] s})] A) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ n, ∃ An, MeasurableSet[F n] An ∧ P (symmDiff A An) < ε := by
  set C : Set (Set Ω) := ⋃ n, {s | MeasurableSet[F n] s}
  have hle : generateFrom C ≤ m0 := generateFrom_le fun s hs ↦ by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
    exact hF n _ hn
  have hC : IsSetRing C := by
    refine ⟨Set.mem_iUnion.2 ⟨0, @MeasurableSet.empty _ (F 0)⟩, fun s t hs ht ↦ ?_,
      fun s t hs ht ↦ ?_⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ht
      exact Set.mem_iUnion.2 ⟨max n m,
        (hmono (le_max_left n m) _ hn).union (hmono (le_max_right n m) _ hm)⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ht
      exact Set.mem_iUnion.2 ⟨max n m,
        (hmono (le_max_left n m) _ hn).diff (hmono (le_max_right n m) _ hm)⟩
  have h'C : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ C ∧ P.trim hle (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.2 (Set.mem_iUnion.2 ⟨0, MeasurableSet.univ⟩), by simp⟩
  obtain ⟨t, htC, ht⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (mα := generateFrom C) (μ := P.trim hle) hC h'C rfl hA hε
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 htC
  refine ⟨n, t, hn, ?_⟩
  rw [trim_measurableSet_eq hle ((measurableSet_generateFrom htC).symmDiff hA)] at ht
  rwa [symmDiff_comm] at ht

end Tail

end Math3.P3
