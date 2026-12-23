/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Math3.Core

/-!
# P4 Chapter 5: Poisson point processes

This module states and proves results of Chapter 5 of the volume P4.

* The counts `N(A) = ∑_{i ≤ κ} 1_A(X_i)` of a point process, and the intensity measure.
* Poisson point processes, with the Poisson law on `[0, ∞]`.
* The sum of two independent Poisson variables.
* The restriction of a Poisson point process to a set and its image under a map.
* Campbell's formula for a function `f ≥ 0`.
* The thinning of a list of points by coins, and the level `n ln(n/s)` of the change point fit.
* Compound Poisson processes and Lévy processes.

Not stated here: the law of a point process and its Laplace functional, the existence and the
uniqueness of Poisson point processes, the sampling algorithm, the conditional law given
`N(B) = n`, the characterization by the Laplace functional, the independence of restrictions to
disjoint sets and the sum of independent processes, the thinning and marking theorems, the
parts 2 to 4 of Campbell's theorem, the time change, the laws of compound Poisson processes, the
Lévy and Khintchine formula and the probability of ruin.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P4

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section PointProcess

variable {Ω E F : Type*} {m : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace F]

open scoped Classical in
/-- The counts `A ↦ ∑_{i < κ} 1_A(X_i)` of the points `X_0, X_1, …` up to the number `κ`, as a
measure for each `ω`. -/
noncomputable def countsBook (κ : Ω → ℕ∞) (X : ℕ → Ω → E) (ω : Ω) : Measure E :=
  Measure.sum fun i : ℕ ↦ if (i : ℕ∞) < κ ω then Measure.dirac (X i ω) else 0

/-- **Definition (point process).** Let `S` be a nonempty Polish space with the Borel sets
`𝓑(S)`. Let `κ` be a random variable with values in `{0, 1, 2, …} ∪ {∞}`, and let
`X_1, X_2, …` be random elements of `S` on the same probability space. Put
`N(A) = ∑_{i=1}^κ 1_A(X_i)` for `A ∈ 𝓑(S)`. Suppose that there are Borel sets
`S_1 ⊆ S_2 ⊆ ⋯` with `⋃_n S_n = S` and `N(S_n) < ∞` almost surely for each `n`. Then the
family `N = (N(A))_{A ∈ 𝓑(S)}` is a point process on `S`, and `X_1, …, X_κ` are its points.

In Lean: `E` is any measurable space, the points are indexed from `0`, and `N` is
`countsBook κ X`. That `κ` is a random variable is written as the measurability of the sets
`{n < κ}` for `n : ℕ`. -/
@[book "def:ppp-point-process"]
def IsPointProcessBook (μ : Measure Ω) (κ : Ω → ℕ∞) (X : ℕ → Ω → E) : Prop :=
  (∀ n : ℕ, MeasurableSet {ω | (n : ℕ∞) < κ ω}) ∧ (∀ i, Measurable (X i)) ∧
    ∃ S : ℕ → Set E, Monotone S ∧ (∀ n, MeasurableSet (S n)) ∧ (⋃ n, S n) = Set.univ ∧
      ∀ n, ∀ᵐ ω ∂μ, countsBook κ X ω (S n) < ⊤

/-- **Definition (intensity measure).** The intensity measure of a point process `N` on `S` is
`Λ(A) = E[N(A)] ∈ [0, ∞]`, for `A ∈ 𝓑(S)`.

In Lean: `N` is a map `Ω → Measure E`, and the intensity is the measure `μ.bind N`. For a
measurable `N` its value at a measurable `A` is `∫⁻ ω, N ω A ∂μ` (`intensityBook_apply`). -/
@[book "def:ppp-intensity"]
noncomputable def intensityBook (μ : Measure Ω) (N : Ω → Measure E) : Measure E := μ.bind N

theorem intensityBook_apply {μ : Measure Ω} {N : Ω → Measure E} (hN : Measurable N)
    {A : Set E} (hA : MeasurableSet A) : intensityBook μ N A = ∫⁻ ω, N ω A ∂μ :=
  Measure.bind_apply hA hN.aemeasurable

/-- **Theorem (Campbell's theorem).** Let `N` be a point process on `S` with the intensity `Λ`
and the points `X_i`, and let `f : S → ℝ` be measurable. 1. If `f ≥ 0` or
`∫ |f| dΛ < ∞`, then `E[∑_i f(X_i)] = ∫ f dΛ`. In the second case the sum converges absolutely
almost surely. (Parts 2 to 4 give the variance, the characteristic function and the Laplace
functional of `∑_i f(X_i)` for a Poisson point process.)

In Lean: partial. Only part 1 for `f ≥ 0` is proved, with `f` in `[0, ∞]` and the sum
`∑_i f(X_i)` written as the integral `∫⁻ x, f x ∂N ω`. The integrable case and parts 2 to 4 are
not stated. -/
@[book "thm:ppp-campbell"]
theorem campbell_book {μ : Measure Ω} {N : Ω → Measure E} (hN : Measurable N) {f : E → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂μ = ∫⁻ x, f x ∂intensityBook μ N :=
  (Measure.lintegral_bind hN.aemeasurable hf.aemeasurable).symm

/-- The image of the points under a measurable map has the image intensity. -/
theorem intensityBook_map {μ : Measure Ω} {N : Ω → Measure E} (hN : Measurable N) {f : E → F}
    (hf : Measurable f) :
    intensityBook μ (fun ω ↦ (N ω).map f) = (intensityBook μ N).map f := by
  have hN' : Measurable fun ω ↦ (N ω).map f := (Measure.measurable_map f hf).comp hN
  ext B hB
  rw [Measure.map_apply hf hB, intensityBook_apply hN' hB, intensityBook_apply hN (hf hB)]
  exact lintegral_congr fun ω ↦ Measure.map_apply hf hB

end PointProcess

section Poisson

variable {Ω E F : Type*} {m : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace F]

/-- The Poisson law with the mean `m ∈ [0, ∞]` on `[0, ∞]`: the image of `Poisson(m)` for a
finite `m`, and the point mass at `∞` for `m = ∞`. -/
noncomputable def poissonENNBook (m : ℝ≥0∞) : Measure ℝ≥0∞ :=
  if m = ⊤ then Measure.dirac ⊤ else (poissonMeasure m.toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞))

/-- **Definition (Poisson point process).** Let `Λ` be a σ-finite measure on the Borel sets of a
Polish space `S`. A point process `N` on `S` is a Poisson point process with the intensity `Λ`
if 1. `N(A) ∼ Poisson(Λ(A))` for each `A ∈ 𝓑(S)`; 2. `N(A_1), …, N(A_k)` are independent for
all disjoint `A_1, …, A_k ∈ 𝓑(S)`.

In Lean: `N` is a map `Ω → Measure E` on a measurable space `E`, and the law `Poisson(Λ(A))` is
`poissonENNBook (Λ A)`, which is the point mass at `∞` if `Λ(A) = ∞`. That `Λ` is σ-finite and
that `N` comes from points as in `def:ppp-point-process` is not part of the definition. -/
@[book "def:ppp-poisson"]
def IsPoissonBook (μ : Measure Ω) (N : Ω → Measure E) (Λ : Measure E) : Prop :=
  (∀ A, MeasurableSet A → HasLaw (fun ω ↦ N ω A) (poissonENNBook (Λ A)) μ) ∧
    ∀ (k : ℕ) (A : Fin k → Set E), (∀ i, MeasurableSet (A i)) →
      Pairwise (Function.onFun Disjoint A) →
      iIndepFun (fun i ω ↦ N ω (A i)) μ

/-- **Lemma (sum of Poisson variables).** Let `Z_1, Z_2, …` be independent with
`Z_j ∼ Poisson(m_j)`, `m_j ∈ [0, ∞]`. Then `∑_j Z_j ∼ Poisson(∑_j m_j)`.

In Lean: partial. The case of two independent variables with finite means `r₁` and `r₂` is
proved, from `IndepFun.hasLaw_add_poissonMeasure` of Mathlib. Countable sums and infinite means
are not stated. -/
@[book "lem:ppp-poisson-sum"]
theorem poisson_sum_book {μ : Measure Ω} {X Y : Ω → ℕ} {r₁ r₂ : ℝ≥0} (hXY : IndepFun X Y μ)
    (hX : HasLaw X (poissonMeasure r₁) μ) (hY : HasLaw Y (poissonMeasure r₂) μ) :
    HasLaw (X + Y) (poissonMeasure (r₁ + r₂)) μ :=
  hXY.hasLaw_add_poissonMeasure hX hY

/-- **Proposition (restriction and superposition).** 1. Let `N` be a Poisson point process with
the intensity `Λ`, and let `B_1, B_2, …` be disjoint Borel sets. The restrictions
`N(· ∩ B_1), N(· ∩ B_2), …` are independent Poisson point processes with the intensities
`Λ(· ∩ B_j)`. 2. Let `N_1, N_2, …` be independent Poisson point processes on `S` with the
intensities `Λ_1, Λ_2, …`, and let `Λ = ∑_j Λ_j` be σ-finite. Then `∑_j N_j` is a Poisson
point process with the intensity `Λ`.

In Lean: partial. For one measurable set `B`, the restriction `N(· ∩ B)` is a Poisson point
process with the intensity `Λ(· ∩ B)`, in the sense of `IsPoissonBook`. The independence of the
restrictions to disjoint sets and part 2 are not stated. -/
@[book "prop:ppp-restriction"]
theorem restriction_book {μ : Measure Ω} {N : Ω → Measure E} {Λ : Measure E}
    (h : IsPoissonBook μ N Λ) {B : Set E} (hB : MeasurableSet B) :
    IsPoissonBook μ (fun ω ↦ (N ω).restrict B) (Λ.restrict B) := by
  refine ⟨fun A hA ↦ ?_, fun k A hA hd ↦ ?_⟩
  · change HasLaw (fun ω ↦ (N ω).restrict B A) (poissonENNBook (Λ.restrict B A)) μ
    have e : (fun ω ↦ (N ω).restrict B A) = fun ω ↦ N ω (A ∩ B) :=
      funext fun ω ↦ Measure.restrict_apply hA
    rw [e, Measure.restrict_apply hA]
    exact h.1 _ (hA.inter hB)
  · change iIndepFun (fun i ω ↦ (N ω).restrict B (A i)) μ
    have e : (fun i ω ↦ (N ω).restrict B (A i)) = fun i ω ↦ N ω (A i ∩ B) :=
      funext fun i ↦ funext fun ω ↦ Measure.restrict_apply (hA i)
    rw [e]
    exact h.2 k (fun i ↦ A i ∩ B) (fun i ↦ (hA i).inter hB) fun i j hij ↦
      (hd hij).mono Set.inter_subset_left Set.inter_subset_left

/-- **Theorem (mapping theorem).** Let `N` be a Poisson point process on `S` with the points
`X_i` and the intensity `Λ`, and let `f : S → S'` be Borel measurable. Suppose that the image
measure `Λ' = Λ ∘ f⁻¹` is σ-finite. Then the points `f(X_i)` form a Poisson point process on
`S'` with the intensity `Λ'`. If `Λ'({y}) = 0` for each `y ∈ S'`, then almost surely the points
`f(X_i)` are distinct.

In Lean: partial. The process of the points `f(X_i)` is the image measure `(N ω).map f`, and
it is a Poisson point process with the intensity `Λ.map f`, in the sense of `IsPoissonBook`.
The σ-finiteness is not needed for this. The claim on distinct points is not stated. -/
@[book "thm:ppp-mapping"]
theorem mapping_book {μ : Measure Ω} {N : Ω → Measure E} {Λ : Measure E}
    (h : IsPoissonBook μ N Λ) {f : E → F} (hf : Measurable f) :
    IsPoissonBook μ (fun ω ↦ (N ω).map f) (Λ.map f) := by
  refine ⟨fun B hB ↦ ?_, fun k A hA hd ↦ ?_⟩
  · change HasLaw (fun ω ↦ (N ω).map f B) (poissonENNBook (Λ.map f B)) μ
    have e : (fun ω ↦ (N ω).map f B) = fun ω ↦ N ω (f ⁻¹' B) :=
      funext fun ω ↦ Measure.map_apply hf hB
    rw [e, Measure.map_apply hf hB]
    exact h.1 _ (hf hB)
  · change iIndepFun (fun i ω ↦ (N ω).map f (A i)) μ
    have e : (fun i ω ↦ (N ω).map f (A i)) = fun i ω ↦ N ω (f ⁻¹' A i) :=
      funext fun i ↦ funext fun ω ↦ Measure.map_apply hf (hA i)
    rw [e]
    exact h.2 k (fun i ↦ f ⁻¹' A i) (fun i ↦ hf (hA i)) fun i j hij ↦ (hd hij).preimage f

end Poisson

section Algorithms

variable {E : Type*}

/-- **Algorithm (thinning by coins).** `Thin` splits a list of points by independent coins:
the point `x` goes to `kept` with the probability `p(x)`, and to `rest` otherwise.

In Lean: partial. The coins are a given list of numbers `u`, read as uniform on `[0, 1)`, and
the point `x` with the coin `u` goes to the first list if `u < p(x)` and to the second list
otherwise. The random numbers are not drawn. Both lists together hold one point for each coin
(`length_thinBook`). -/
@[book "alg:ppp-thin"]
noncomputable def thinBook (p : E → ℝ) : List E → List ℝ → List E × List E
  | x :: xs, u :: us =>
    if u < p x then (x :: (thinBook p xs us).1, (thinBook p xs us).2)
    else ((thinBook p xs us).1, x :: (thinBook p xs us).2)
  | _, _ => ([], [])

theorem length_thinBook (p : E → ℝ) : ∀ (xs : List E) (us : List ℝ),
    (thinBook p xs us).1.length + (thinBook p xs us).2.length = min xs.length us.length
  | [], _ => by simp [thinBook]
  | _ :: _, [] => by simp [thinBook]
  | x :: xs, u :: us => by
    have ih := length_thinBook p xs us
    by_cases h : u < p x <;> simp [thinBook, h] <;> omega

/-- The level `n ln(n/s)`, with the value `0` for `n = 0`. -/
noncomputable def levelBook (n : ℕ) (s : ℝ) : ℝ :=
  if n = 0 then 0 else n * Real.log (n / s)

/-- **Algorithm (the change point of a rate).** `level` returns `n ln(n/s)`, the largest value
of `n ln(r) - r s + n` over `r`. `FitTwoLevel` maximizes the likelihood of a two-level rate on
`[a, b]` for sorted points `x` inside `(a, b)`. It tries each `x[i]` as the change time, with
`x[i]` counted after the change or before it.

In Lean: partial. `levelBook` is the function `level`, and the claim of its comment is proved:
for `s > 0` and each rate `r > 0`, `n ln(r) - r s + n ≤ levelBook n s`. The loop of
`FitTwoLevel` over the change times is not given. -/
@[book "alg:ppp-changepoint"]
theorem level_book (n : ℕ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    n * Real.log r - r * s + n ≤ levelBook n s := by
  have hrs := mul_pos hr hs
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [levelBook, ite_eq_left rfl]
    simp only [Nat.cast_zero, zero_mul, zero_sub, add_zero]
    linarith
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have key := Real.log_le_sub_one_of_pos (div_pos hrs hn)
  rw [Real.log_div hrs.ne' hn.ne', Real.log_mul hr.ne' hs.ne'] at key
  rw [levelBook, ite_eq_right hn0.ne', Real.log_div hn.ne' hs.ne']
  have hn' : (n : ℝ) ≠ 0 := hn.ne'
  have h2 : (n : ℝ) * (r * s / n) = r * s := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left key hn.le]

end Algorithms

section Processes

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- **Definition (compound Poisson process).** Let `(N_t)` be a Poisson process of rate
`λ > 0`, and let `ξ_1, ξ_2, …` be independent real variables with one law `ρ`, independent of
`(N_t)`. The process `X_t = ∑_{i=1}^{N_t} ξ_i`, `t ≥ 0`, is a compound Poisson process with the
rate `λ` and the jump law `ρ`.

In Lean: partial. The process is `X_t(ω) = ∑_{i < N_t(ω)} ξ_i(ω)`, with the jumps indexed from
`0` and the time in `ℝ≥0`. The conditions on the laws of `N` and of the `ξ_i` are not part of
the definition. -/
@[book "def:ppp-compound"]
def compoundBook (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (N t ω), ξ i ω

/-- **Definition (Lévy process).** A real process `(X_t)_{t ≥ 0}` is a Lévy process if
1. `X_0 = 0` almost surely; 2. for `0 ≤ t_0 < t_1 < ⋯ < t_k` the increments
`X_{t_1} - X_{t_0}, …, X_{t_k} - X_{t_{k-1}}` are independent; 3. `X_t - X_s` has the law of
`X_{t-s}` for `s < t`; 4. for almost every `ω`, the path `t ↦ X_t(ω)` is continuous from the
right and has limits from the left.

In Lean: the time is in `ℝ≥0`. Part 2 is `HasIndepIncrements` of Mathlib, which takes
`t_0 ≤ t_1 ≤ ⋯ ≤ t_k`; the equal times give zero increments. Part 3 compares the images of the
measure `μ`. Part 4 asks for each `t` the continuity on `[t, ∞)` at `t` and a limit along
`(·, t)`. -/
@[book "def:ppp-levy"]
def IsLevyBook (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂μ, X 0 ω = 0) ∧ HasIndepIncrements X μ ∧
    (∀ s t, s < t → μ.map (fun ω ↦ X t ω - X s ω) = μ.map (X (t - s))) ∧
    ∀ᵐ ω ∂μ, ∀ t, ContinuousWithinAt (fun r ↦ X r ω) (Set.Ici t) t ∧
      ∃ l, Filter.Tendsto (fun r ↦ X r ω) (nhdsWithin t (Set.Iio t)) (nhds l)

end Processes

end Math3.P4
