/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Tactic.LinearCombination
import Math3.Core

/-!
# N3 Chapter 3: Complete Spaces

The statements of Chapter 3 of N3 Real Analysis. A Cauchy sequence is `CauchySeq` and a complete
space is `CompleteSpace`. The completion of a metric space is `UniformSpace.Completion`, and the
field of the `p`-adic numbers is `ℚ_[p]`.

These statements are not stated here: `prop:cmpl-l1-incomplete`, which needs a sequence of
continuous functions with no continuous limit for the `L^1` distance.
-/

namespace Math3.N3

open Filter Topology Metric Set
open scoped BoundedContinuousFunction

variable {X : Type*} [MetricSpace X]

/-! ### Cauchy sequences -/

/-- A sequence `(x_n)` in `X` is a Cauchy sequence when for each `ε > 0` there is an `N` with
`d(x_m, x_n) < ε` for all `m, n ≥ N`.

In Lean: by `isCauchy_iff`, this is `CauchySeq x`. -/
@[book "def:cmpl-cauchy"]
def IsCauchy (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (x m) (x n) < ε

/-- The Cauchy sequences of the book are the Cauchy sequences of Mathlib. -/
theorem isCauchy_iff (x : ℕ → X) : IsCauchy x ↔ CauchySeq x :=
  Metric.cauchySeq_iff.symm

/-- Let `(x_n)` be a sequence in `X`.

1. If `(x_n)` converges, then it is a Cauchy sequence.
2. If `(x_n)` is a Cauchy sequence, then the set of its terms is bounded.
3. If `(x_n)` is a Cauchy sequence and a subsequence of it converges to `x`, then `x_n → x`. -/
@[book "prop:cmpl-cauchy-bounded"]
theorem cauchy_bounded (x : ℕ → X) :
    (∀ a, Tendsto x atTop (𝓝 a) → CauchySeq x) ∧
    (CauchySeq x → Bornology.IsBounded (range x)) ∧
    ∀ (φ : ℕ → ℕ) (a : X), CauchySeq x → StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 a) →
      Tendsto x atTop (𝓝 a) :=
  ⟨fun _ h => h.cauchySeq, fun h => h.isBounded_range,
    fun _ _ hx hφ h => tendsto_nhds_of_cauchySeq_of_subseq hx hφ.tendsto_atTop h⟩

/-- Let `C ≥ 0` and `0 ≤ r < 1`, and let `d(x_n, x_{n+1}) ≤ C r^n` for each `n`. Then `(x_n)` is a
Cauchy sequence, and `d(x_n, x_m) ≤ C r^n / (1 - r)` for `m > n`. -/
@[book "prop:cmpl-geometric-steps"]
theorem geometric_steps (x : ℕ → X) {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ n, dist (x n) (x (n + 1)) ≤ C * r ^ n) :
    CauchySeq x ∧ ∀ n m, n < m → dist (x n) (x m) ≤ C * r ^ n / (1 - r) := by
  refine ⟨cauchySeq_of_le_geometric r C hr1 h, fun n m hnm => ?_⟩
  calc dist (x n) (x m) ≤ ∑ i ∈ Finset.Ico n m, dist (x i) (x (i + 1)) :=
        dist_le_Ico_sum_dist x hnm.le
    _ ≤ ∑ i ∈ Finset.Ico n m, C * r ^ i := Finset.sum_le_sum fun i _ => h i
    _ = C * ∑ i ∈ Finset.Ico n m, r ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (r ^ n / (1 - r)) := mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 hr1) hC
    _ = C * r ^ n / (1 - r) := (mul_div_assoc _ _ _).symm

/-! ### Complete spaces -/

/-- A metric space `X` is complete when each Cauchy sequence in `X` converges to a point of `X`.

In Lean: by `isComplete_iff`, this is `CompleteSpace X`. -/
@[book "def:cmpl-complete"]
def IsCompleteMetric (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : ℕ → X, CauchySeq x → ∃ a, Tendsto x atTop (𝓝 a)

/-- The complete spaces of the book are the complete spaces of Mathlib. -/
theorem isComplete_iff : IsCompleteMetric X ↔ CompleteSpace X :=
  ⟨Metric.complete_of_cauchySeq_tendsto, fun _ _ hx => cauchySeq_tendsto_of_complete hx⟩

/-- The space `ℝ^m` is complete for each of the metrics `d_1`, `d_2` and `d_∞`.

In Lean: the three spaces are `PiLp 1`, `EuclideanSpace` and the product `Fin m → ℝ`. -/
@[book "prop:cmpl-rm-complete"]
theorem rm_complete (m : ℕ) :
    CompleteSpace (PiLp 1 fun _ : Fin m => ℝ) ∧ CompleteSpace (EuclideanSpace ℝ (Fin m)) ∧
    CompleteSpace (Fin m → ℝ) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Let `Y` be a subset of a metric space `X`, with the subspace metric.

1. If `Y` is complete, then `Y` is a closed set of `X`.
2. If `X` is complete and `Y` is a closed set of `X`, then `Y` is complete.

In Lean: the space `Y` is the subtype of the set. -/
@[book "thm:cmpl-closed-subspace"]
theorem closed_subspace (Y : Set X) :
    (CompleteSpace Y → IsClosed Y) ∧ (CompleteSpace X → IsClosed Y → CompleteSpace Y) := by
  refine ⟨fun h => ?_, fun _ h => h.completeSpace_coe⟩
  exact (completeSpace_coe_iff_isComplete.mp h).isClosed

/-- For each set `X`, the space `B(X)` of the bounded functions `X → ℝ` with the uniform distance
`d_∞` is complete.

In Lean: `X` has the discrete topology, so each bounded function is a bounded continuous function
`X →ᵇ ℝ`. -/
@[book "thm:cmpl-bounded-functions"]
theorem bounded_functions (S : Type*) [TopologicalSpace S] [DiscreteTopology S] :
    CompleteSpace (S →ᵇ ℝ) :=
  inferInstance

/-- The space `C[a, b]` with the uniform distance `d_∞` is complete. -/
@[book "cor:cmpl-continuous-functions"]
theorem continuous_functions (a b : ℝ) : CompleteSpace C(Icc a b, ℝ) :=
  inferInstance

/-- The space `ℓ^2` of the square summable sequences with the metric `d_2` is complete. -/
@[book "prop:cmpl-l2-complete"]
theorem l2_complete : CompleteSpace (lp (fun _ : ℕ => ℝ) 2) :=
  inferInstance

/-- Let `X` be a complete metric space, and let `F_1 ⊇ F_2 ⊇ ⋯` be nonempty closed sets of `X`
with `diam F_n → 0`. Then the intersection `⋂ F_n` consists of exactly one point.

In Lean: the sets are bounded, so that `diam F_n` is the diameter of the book. -/
@[book "thm:cmpl-cantor-intersection"]
theorem cantor_intersection [CompleteSpace X] (F : ℕ → Set X) (hanti : Antitone F)
    (hne : ∀ n, (F n).Nonempty) (hcl : ∀ n, IsClosed (F n))
    (hb : ∀ n, Bornology.IsBounded (F n)) (hdiam : Tendsto (fun n => diam (F n)) atTop (𝓝 0)) :
    ∃! x, x ∈ ⋂ n, F n := by
  have hN : ∀ N, (⋂ n ≤ N, F n).Nonempty := fun N => by
    obtain ⟨x, hx⟩ := hne N
    exact ⟨x, mem_iInter₂.mpr fun n hn => hanti hn hx⟩
  obtain ⟨x, hx⟩ := nonempty_iInter_of_nonempty_biInter hcl hb hN hdiam
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [mem_iInter] at hx hy
  have h0 : dist y x ≤ 0 :=
    ge_of_tendsto' hdiam fun n => dist_le_diam_of_mem (hb n) (hy n) (hx n)
  exact dist_le_zero.mp h0

/-! ### Completion -/

/-- A completion of a metric space `X` is a complete metric space `Y` together with an isometric
embedding `ι : X → Y` whose image is dense in `Y`. -/
@[book "def:cmpl-completion"]
def IsCompletion {Y : Type*} [MetricSpace Y] (ι : X → Y) : Prop :=
  CompleteSpace Y ∧ Isometry ι ∧ DenseRange ι

/-- If `(x_n)` and `(y_n)` are Cauchy sequences in `X`, then the real numbers `d(x_n, y_n)` form a
Cauchy sequence, so they have a limit. -/
@[book "lem:cmpl-distance-limit"]
theorem distance_limit {x y : ℕ → X} (hx : CauchySeq x) (hy : CauchySeq y) :
    CauchySeq (fun n => dist (x n) (y n)) ∧ ∃ L, Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 L) :=
  have h : CauchySeq (fun n => dist (x n) (y n)) :=
    uniformContinuous_dist.comp_cauchySeq (hx.prodMk hy)
  ⟨h, cauchySeq_tendsto_of_complete h⟩

open UniformSpace.Completion in
/-- Let `X` be a metric space.

1. The completion `X̂` with the map `ι` is a completion of `X`.
2. If `(Y, j)` is a second completion of `X`, then there is exactly one isometry `φ` from `X̂`
   onto `Y` with `φ ∘ ι = j`.

In Lean: `X̂` is `UniformSpace.Completion X`, built from the Cauchy filters of `X`. -/
@[book "thm:cmpl-completion-exists"]
theorem completion_exists :
    IsCompletion ((↑) : X → UniformSpace.Completion X) ∧
    ∀ {Y : Type*} [MetricSpace Y] (j : X → Y), IsCompletion j →
      ∃! φ : UniformSpace.Completion X → Y,
        Isometry φ ∧ Function.Surjective φ ∧ φ ∘ (↑) = j := by
  refine ⟨⟨inferInstance, coe_isometry, denseRange_coe⟩, fun {Y} _ j ⟨hY, hj, hd⟩ => ?_⟩
  have hu : UniformContinuous j := hj.uniformContinuous
  have hext : ∀ a : X, UniformSpace.Completion.extension j (a : UniformSpace.Completion X) = j a :=
    extension_coe hu
  have hiso : Isometry (UniformSpace.Completion.extension j) := by
    refine Isometry.of_dist_eq fun a b => induction_on₂ a b ?_ fun a b => ?_
    · exact isClosed_eq ((continuous_extension.comp continuous_fst).dist
        (continuous_extension.comp continuous_snd)) (continuous_fst.dist continuous_snd)
    · rw [hext, hext, UniformSpace.Completion.dist_eq, hj.dist_eq]
  refine ⟨UniformSpace.Completion.extension j, ⟨hiso, ?_, funext hext⟩, ?_⟩
  · have hcl : IsClosed (range (UniformSpace.Completion.extension j)) :=
      hiso.isClosedEmbedding.isClosed_range
    have hdense : Dense (range (UniformSpace.Completion.extension j)) :=
      hd.mono (by rintro _ ⟨a, rfl⟩; exact ⟨a, hext a⟩)
    rw [← range_eq_univ, ← hcl.closure_eq, hdense.closure_eq]
  · rintro ψ ⟨hψ, -, hψj⟩
    funext a
    refine induction_on a (isClosed_eq hψ.continuous continuous_extension) fun a => ?_
    rw [hext, ← hψj]
    rfl

/-- Let `A` be a dense subset of a metric space `X`, let `Y` be a complete metric space, and let
`f : A → Y` be uniformly continuous. Then there is exactly one uniformly continuous map
`g : X → Y` with `g(a) = f(a)` for each `a ∈ A`. For each `x ∈ X` and each sequence `a_n ∈ A` with
`a_n → x`, `g(x) = lim f(a_n)`. -/
@[book "thm:cmpl-extension"]
theorem extension {Y : Type*} [MetricSpace Y] [CompleteSpace Y] {A : Set X} (hA : Dense A)
    (f : A → Y) (hf : UniformContinuous f) :
    ∃ g : X → Y, (UniformContinuous g ∧ ∀ a : A, g a = f a) ∧
      (∀ g' : X → Y, UniformContinuous g' → (∀ a : A, g' a = f a) → g' = g) ∧
      ∀ (x : X) (a : ℕ → A), Tendsto (fun n => (a n : X)) atTop (𝓝 x) →
        Tendsto (fun n => f (a n)) atTop (𝓝 (g x)) := by
  have hui : IsUniformInducing (Subtype.val : A → X) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have hdr : DenseRange (Subtype.val : A → X) := hA.denseRange_val
  set g := (hui.isDenseInducing hdr).extend f
  have hgu : UniformContinuous g := uniformContinuous_uniformly_extend hui hdr hf
  have hgf : ∀ a : A, g a = f a := uniformly_extend_of_ind hui hdr hf
  refine ⟨g, ⟨hgu, hgf⟩, fun g' hg'u hg'f => ?_, fun x a ha => ?_⟩
  · refine hg'u.continuous.ext_on hA hgu.continuous fun x hx => ?_
    rw [hg'f ⟨x, hx⟩, hgf ⟨x, hx⟩]
  · have := (hgu.continuous.tendsto x).comp ha
    simpa [Function.comp_def, hgf] using this

/-! ### The p-adic numbers -/

/-- The completion of `ℚ` for the `p`-adic distance is the space `ℚ_p` of the `p`-adic numbers.
The closed unit ball `ℤ_p = {ξ ∈ ℚ_p : |ξ|_p ≤ 1}` is the set of the `p`-adic integers.

In Lean: `ℚ_p` is `ℚ_[p]`, built as the completion of `ℚ` for `padicNorm p`. The set of the
`p`-adic integers is `padicIntegers p`; by `padic_completion`, `ℚ_[p]` is a completion of `ℚ`. -/
@[book "def:cmpl-p-adic-numbers"]
abbrev PadicNumbers (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p]

/-- The `p`-adic integers, the closed unit ball of `ℚ_[p]`. -/
def padicIntegers (p : ℕ) [Fact p.Prime] : Set (PadicNumbers p) :=
  {ξ | ‖ξ‖ ≤ 1}

/-- The space `ℚ_[p]` is complete, the image of `ℚ` is dense in it, and the norm of `ℚ_[p]` agrees
with `padicNorm p` on `ℚ`. -/
theorem padic_completion (p : ℕ) [Fact p.Prime] :
    CompleteSpace (PadicNumbers p) ∧ DenseRange ((↑) : ℚ → PadicNumbers p) ∧
    ∀ q : ℚ, ‖(q : PadicNumbers p)‖ = padicNorm p q :=
  ⟨inferInstance, Padic.denseRange_ratCast p, fun q => by simp [Padic.eq_padicNorm]⟩

/-- The number `5` is prime. -/
local instance factPrimeFive : Fact (Nat.Prime 5) :=
  ⟨Nat.prime_five⟩

/-- There are integers `x_1 = 2`, `x_2 = 7`, `x_3 = 57`, `x_4 = 182`, ... with
`x_k^2 + 1 ≡ 0 (mod 5^k)` and `x_{k+1} ≡ x_k (mod 5^k)` for each `k`. They form a Cauchy sequence
for the 5-adic distance, and its limit `ξ ∈ ℤ_5` satisfies `ξ^2 = -1`.

In Lean: the congruences are checked for the four terms of the book. The limit is a `ξ ∈ ℤ_[5]`
with `ξ^2 = -1` and `|ξ - 2|_5 < 1`, from Hensel's lemma.

Partial: The sequence `x_k` for each `k` is left out. Only the four terms of the book are checked.
The claim that the sequence is a Cauchy sequence for the 5-adic distance, and that `ξ` is its
limit, are also left out. -/
@[book "prop:cmpl-hensel-five"]
theorem hensel_five :
    (2 ^ 2 + 1 ≡ 0 [ZMOD 5] ∧ 7 ^ 2 + 1 ≡ 0 [ZMOD 5 ^ 2] ∧ 57 ^ 2 + 1 ≡ 0 [ZMOD 5 ^ 3] ∧
      182 ^ 2 + 1 ≡ 0 [ZMOD 5 ^ 4]) ∧
    (7 ≡ 2 [ZMOD 5] ∧ 57 ≡ 7 [ZMOD 5 ^ 2] ∧ 182 ≡ 57 [ZMOD 5 ^ 3]) ∧
    ∃ ξ : ℤ_[5], ξ ^ 2 = -1 ∧ ‖ξ - 2‖ < 1 := by
  refine ⟨by decide, by decide, ?_⟩
  have h5 : ‖(5 : ℤ_[5])‖ = 5⁻¹ := by
    simpa using (PadicInt.norm_p (p := 5))
  have h4 : ‖(4 : ℤ_[5])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => ?_)
    have := (PadicInt.norm_int_lt_one_iff_dvd (p := 5) 4).mp (by exact_mod_cast h)
    omega
  have hF : Polynomial.aeval (2 : ℤ_[5]) (Polynomial.X ^ 2 + 1 : Polynomial ℤ_[5]) = 5 := by
    simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
    norm_num
  have hF' : Polynomial.aeval (2 : ℤ_[5])
      (Polynomial.derivative (Polynomial.X ^ 2 + 1 : Polynomial ℤ_[5])) = 4 := by
    rw [Polynomial.derivative_add, Polynomial.derivative_X_sq, Polynomial.derivative_one,
      add_zero]
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply]
    norm_num
  obtain ⟨z, hz, hza, -, -⟩ := hensels_lemma (p := 5)
    (F := (Polynomial.X ^ 2 + 1 : Polynomial ℤ_[5])) (a := 2) (by
      rw [hF, hF', h5, h4]
      norm_num)
  refine ⟨z, ?_, ?_⟩
  · simp only [map_add, map_pow, Polynomial.aeval_X, map_one] at hz
    linear_combination hz
  · rw [hF', h4] at hza
    exact hza

end Math3.N3
