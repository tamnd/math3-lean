/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Probability.Moments.Covariance
import Math3.P1.Ch05DiscreteDistributions
import Math3.P1.Ch06ContinuousDistributions
import Math3.P1.Ch10LawsOfLargeNumbers
import Math3.P1.Ch11CentralLimitTheorem
import Math3.P1.Ch12MarkovChains

/-!
# P1 Chapter 13: Simulation

This module states and proves the results of Chapter 13 of the volume P1. A uniform random
number on `(0, 1)` is a random variable `U` whose distribution is the Lebesgue measure on
`(0, 1)`, as in Chapter 3. The algorithms are Lean functions that take the uniform numbers as
input, as a list or as a sequence.

* A pseudorandom generator is a step map on a finite set of states with an output map. Each
  generator repeats; the generator RANDU puts its triples on 15 planes.
* The inverse transform turns a uniform number into a sample of a given distribution function,
  and `F(X)` is uniform when `F` is continuous.
* The alias method builds a table for a law on `{0, ..., n - 1}` and samples from it.
* Rejection sampling, the Box-Muller transform, the Monte Carlo estimator with its error,
  antithetic pairs and the Metropolis algorithm.
* The chi-squared statistic and the Kolmogorov-Smirnov distance, used to test a generator.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace Math3.P1

/-! ## Pseudorandom generators -/

section Generator

/-- **Definition (Pseudorandom generator).** A pseudorandom generator consists of a finite set
`Σ` of states, a map `f : Σ → Σ`, the step, and a map `g : Σ → [0, 1)`, the output. From a
state `s_0`, the seed, it computes the states `s_{k+1} = f(s_k)` and returns the numbers
`u_k = g(s_k)` for `k = 1, 2, ...`. -/
@[book "def:pseudorandom-generator"]
structure SimGenerator (σ : Type*) [Fintype σ] where
  /-- The step `f`. -/
  step : σ → σ
  /-- The output `g`. -/
  out : σ → ℝ
  out_mem : ∀ s, out s ∈ Ico (0 : ℝ) 1

variable {σ : Type*} [Fintype σ]

/-- The state `s_k = f^k(s_0)` of a generator with the seed `s_0`. -/
def SimGenerator.state (G : SimGenerator σ) (s₀ : σ) (k : ℕ) : σ :=
  G.step^[k] s₀

/-- The number `u_k = g(s_k)` of a generator with the seed `s_0`. -/
def SimGenerator.output (G : SimGenerator σ) (s₀ : σ) (k : ℕ) : ℝ :=
  G.out (G.state s₀ k)

/-- **Proposition (Every generator repeats).** Let a generator have `|Σ| = N` states. Then for
each seed there are integers `0 ≤ μ < μ + λ ≤ N` with `s_{k + λ} = s_k` for all `k ≥ μ`. So
the output is periodic from the time `μ` on, with a period `λ ≤ N`. -/
@[book "prop:sim-period"]
theorem sim_period (G : SimGenerator σ) (s₀ : σ) :
    ∃ μ l : ℕ, 0 < l ∧ μ + l ≤ Fintype.card σ ∧
      (∀ k, μ ≤ k → G.state s₀ (k + l) = G.state s₀ k) ∧
      ∀ k, μ ≤ k → G.output s₀ (k + l) = G.output s₀ k := by
  have key : ∀ a b : ℕ, a < b → b ≤ Fintype.card σ → G.state s₀ a = G.state s₀ b →
      ∃ μ l : ℕ, 0 < l ∧ μ + l ≤ Fintype.card σ ∧
        (∀ k, μ ≤ k → G.state s₀ (k + l) = G.state s₀ k) ∧
        ∀ k, μ ≤ k → G.output s₀ (k + l) = G.output s₀ k := by
    intro a b hab hb he
    have hstate : ∀ k, a ≤ k → G.state s₀ (k + (b - a)) = G.state s₀ k := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 : a + d + (b - a) = d + b := by omega
      have h2 : a + d = d + a := by omega
      simp only [SimGenerator.state] at he ⊢
      rw [h1, h2, Function.iterate_add_apply, Function.iterate_add_apply, he]
    refine ⟨a, b - a, by omega, by omega, hstate, fun k hk => ?_⟩
    simp only [SimGenerator.output, hstate k hk]
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card σ + 1) => G.state s₀ i) (by simp)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key i j h (Nat.lt_succ_iff.1 j.2) heq
  · exact key j i h (Nat.lt_succ_iff.1 i.2) heq.symm

/-- The linear congruential generator `x_{k+1} = (a x_k + c) mod m`, `u_k = x_k / m`. -/
noncomputable def simLcg (a c m : ℕ) [NeZero m] : SimGenerator (Fin m) where
  step x := ⟨(a * x + c) % m, Nat.mod_lt _ (NeZero.pos m)⟩
  out x := (x : ℝ) / m
  out_mem x := ⟨by positivity, by
    rw [div_lt_one (by exact_mod_cast NeZero.pos m)]
    exact_mod_cast x.2⟩

/-- A linear congruential generator has a period of at most `m`. -/
theorem sim_lcg_period (a c m : ℕ) [NeZero m] (s₀ : Fin m) :
    ∃ μ l : ℕ, 0 < l ∧ μ + l ≤ m ∧
      ∀ k, μ ≤ k → (simLcg a c m).state s₀ (k + l) = (simLcg a c m).state s₀ k := by
  obtain ⟨μ, l, hl, hle, h, -⟩ := sim_period (simLcg a c m) s₀
  exact ⟨μ, l, hl, by simpa using hle, h⟩

end Generator

/-! ## The generator RANDU -/

section Randu

/-- One step `x ↦ 65539 x mod 2^31` of RANDU. -/
def simRanduStep (x : ℕ) : ℕ :=
  65539 * x % 2 ^ 31

/-- The state `x_k` of RANDU with the seed `x_0`. -/
def simRanduState (x₀ k : ℕ) : ℕ :=
  simRanduStep^[k] x₀

/-- **Algorithm (The generator RANDU).** Input: an odd seed `x_0 < 2^31`. Output: the numbers
`u_1, u_2, ...` in `(0, 1)`. For `k = 0, 1, 2, ...`, set `x_{k+1} = 65539 x_k mod 2^31` and
return `u_{k+1} = x_{k+1} / 2^31`.

In Lean: the function returns the first `n` numbers `u_1, ..., u_n` as rationals. -/
@[book "alg:randu"]
def simRandu (x₀ n : ℕ) : List ℚ :=
  (List.range n).map fun k => (simRanduState x₀ (k + 1) : ℚ) / 2 ^ 31

theorem simRanduState_succ (x₀ k : ℕ) :
    simRanduState x₀ (k + 1) = 65539 * simRanduState x₀ k % 2147483648 := by
  simp only [simRanduState, Function.iterate_succ_apply', simRanduStep]
  norm_num

/-- The states of RANDU are below `2^31`, and they stay odd for an odd seed. -/
theorem simRanduState_odd {x₀ : ℕ} (hx : x₀ % 2 = 1) (k : ℕ) :
    simRanduState x₀ (k + 1) % 2 = 1 ∧ simRanduState x₀ (k + 1) < 2147483648 := by
  induction k with
  | zero =>
    rw [simRanduState_succ]
    simp only [simRanduState, Function.iterate_zero, id_eq]
    omega
  | succ k ih =>
    rw [simRanduState_succ]
    omega

/-- For an odd seed, RANDU returns numbers in `(0, 1)`. -/
theorem simRandu_mem {x₀ : ℕ} (hx : x₀ % 2 = 1) (n : ℕ) :
    ∀ u ∈ simRandu x₀ n, 0 < u ∧ u < 1 := by
  intro u hu
  simp only [simRandu, List.mem_map, List.mem_range] at hu
  obtain ⟨k, -, rfl⟩ := hu
  obtain ⟨h1, h2⟩ := simRanduState_odd hx k
  have h0 : 0 < simRanduState x₀ (k + 1) := by omega
  have h2' : (simRanduState x₀ (k + 1) : ℚ) < 2147483648 := by exact_mod_cast h2
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    calc (simRanduState x₀ (k + 1) : ℚ) < 2147483648 := h2'
      _ = 2 ^ 31 := by norm_num

/-- The flaw of RANDU: `9 u_k - 6 u_{k+1} + u_{k+2}` is an integer between `-5` and `9`, so all
the triples `(u_k, u_{k+1}, u_{k+2})` lie on 15 parallel planes. -/
theorem sim_randu_planes (x₀ k : ℕ) (hx : x₀ < 2147483648) :
    ∃ c : ℤ, -5 ≤ c ∧ c ≤ 9 ∧
      9 * ((simRanduState x₀ k : ℚ) / 2 ^ 31) - 6 * ((simRanduState x₀ (k + 1) : ℚ) / 2 ^ 31) +
        (simRanduState x₀ (k + 2) : ℚ) / 2 ^ 31 = c := by
  have ha : simRanduState x₀ k < 2147483648 := by
    cases k with
    | zero => simpa [simRanduState] using hx
    | succ k => rw [simRanduState_succ]; omega
  have hb := simRanduState_succ x₀ k
  have hc := simRanduState_succ x₀ (k + 1)
  generalize simRanduState x₀ k = a at ha hb hc ⊢
  generalize simRanduState x₀ (k + 1) = b at hb hc ⊢
  generalize simRanduState x₀ (k + 1 + 1) = c at hc ⊢
  have hd : (9 * a - 6 * b + c : ℤ) = 2147483648 * ((9 * a - 6 * b + c : ℤ) / 2147483648) := by
    omega
  refine ⟨(9 * a - 6 * b + c : ℤ) / 2147483648, by omega, by omega, ?_⟩
  have hq : (9 * a - 6 * b + c : ℚ) =
      2147483648 * (((9 * a - 6 * b + c : ℤ) / 2147483648 : ℤ) : ℚ) := by
    exact_mod_cast hd
  rw [← sub_eq_zero]
  have : (9 * ((a : ℚ) / 2 ^ 31) - 6 * ((b : ℚ) / 2 ^ 31) + (c : ℚ) / 2 ^ 31) =
      (9 * a - 6 * b + c : ℚ) / 2147483648 := by ring
  rw [this, hq]
  ring

end Randu

/-! ## The inverse transform -/

section Inverse

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If `F` is a continuous distribution function of `X`, then `F(X)` is uniform on `(0, 1)`. -/
theorem sim_cdf_comp_uniform (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (hF : Continuous (rvCdf P X)) :
    rvDistribution P (fun ω => rvCdf P X (X ω)) = volume.restrict (Ioo 0 1) := by
  have hFm : Monotone (rvCdf P X) := rvCdf_mono P hX
  have hY : Measurable fun ω => rvCdf P X (X ω) := hF.measurable.comp hX
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [rvDistribution, Measure.map_apply hY measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  have hPX : ∀ q, P {ω | X ω ≤ q} = ENNReal.ofReal (rvCdf P X q) := fun q => by
    rw [rvCdf, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rcases lt_or_ge a 0 with ha | ha
  · have h1 : (fun ω => rvCdf P X (X ω)) ⁻¹' Iic a = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact ha.trans_le (rvCdf_nonneg P _)
    have h2 : Iic a ∩ Ioo 0 1 = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩
      linarith
    rw [h1, h2, measure_empty, measure_empty]
  rcases le_or_gt 1 a with ha1 | ha1
  · have h1 : (fun ω => rvCdf P X (X ω)) ⁻¹' Iic a = univ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (rvCdf_le_one P _).trans ha1
    have h2 : Iic a ∩ Ioo 0 1 = Ioo 0 1 := inter_eq_right.2 fun u hu => hu.2.le.trans ha1
    rw [h1, h2, measure_univ, Real.volume_Ioo]
    simp
  have h2 : Iic a ∩ Ioo 0 1 = Ioc 0 a := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.trans_lt ha1⟩
  rw [h2, Real.volume_Ioc, sub_zero]
  by_cases hS : {x | rvCdf P X x ≤ a}.Nonempty
  · have hbdd : BddAbove {x | rvCdf P X x ≤ a} := by
      obtain ⟨b, hb⟩ :=
        ((rvCdf_tendsto_atTop P hX).eventually (lt_mem_nhds ha1)).exists_forall_of_atTop
      refine ⟨b, fun x hx => ?_⟩
      by_contra hxb
      exact absurd (hb x (not_le.1 hxb).le) (not_lt.2 hx)
    have hclosed : IsClosed {x | rvCdf P X x ≤ a} := isClosed_le hF continuous_const
    have hqS := hclosed.csSup_mem hS hbdd
    have hFq : rvCdf P X (sSup {x | rvCdf P X x ≤ a}) = a := by
      refine le_antisymm hqS ?_
      have hgt : ∀ x, sSup {x | rvCdf P X x ≤ a} < x → a < rvCdf P X x := fun x hx => by
        by_contra h
        exact absurd (le_csSup hbdd (not_lt.1 h)) (not_le.2 hx)
      have ht : Tendsto (rvCdf P X) (𝓝[>] (sSup {x | rvCdf P X x ≤ a}))
          (𝓝 (rvCdf P X (sSup {x | rvCdf P X x ≤ a}))) :=
        hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun x hx => (hgt x hx).le)
    have hset : (fun ω => rvCdf P X (X ω)) ⁻¹' Iic a =
        {ω | X ω ≤ sSup {x | rvCdf P X x ≤ a}} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
      constructor
      · intro h
        exact le_csSup hbdd h
      · intro h
        exact (hFm h).trans hFq.le
    rw [hset, hPX, hFq]
  · have ha0 : a = 0 := by
      refine le_antisymm ?_ ha
      by_contra hpos
      obtain ⟨x, hx⟩ :=
        ((rvCdf_tendsto_atBot P hX).eventually (gt_mem_nhds (not_le.1 hpos))).exists
      exact hS ⟨x, hx.le⟩
    have hset : (fun ω => rvCdf P X (X ω)) ⁻¹' Iic a = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      exact fun h => hS ⟨X ω, h⟩
    rw [hset, measure_empty, ha0, ENNReal.ofReal_zero]

/-- **Theorem (The inverse transform).** Let `F` be a distribution function.

1. If `U` is uniform on `(0, 1)`, then `X = F⁻¹(U)` has the distribution function `F`.
2. If `X` has the distribution function `F` and `F` is continuous, then `F(X)` is uniform on
   `(0, 1)`.

In Lean: a distribution function is a function with the properties of `RvCdfLike`, and
`F⁻¹` is the quantile function `rvQuantile F` of Chapter 3. -/
@[book "thm:inverse-transform"]
theorem sim_inverse_transform (P : Measure Ω) [IsProbabilityMeasure P] {F : ℝ → ℝ}
    (hF : RvCdfLike F) :
    (∀ {U : Ω → ℝ}, Measurable U → rvDistribution P U = volume.restrict (Ioo 0 1) →
      Measurable (fun ω => rvQuantile F (U ω)) ∧ rvCdf P (fun ω => rvQuantile F (U ω)) = F) ∧
    (∀ {X : Ω → ℝ}, Measurable X → rvCdf P X = F → Continuous F →
      rvDistribution P (fun ω => F (X ω)) = volume.restrict (Ioo 0 1)) := by
  refine ⟨fun hU hUnif => rv_quantile_transform P hF hU hUnif, fun hX hXF hc => ?_⟩
  subst hXF
  exact sim_cdf_comp_uniform P hX hc

/-- **Algorithm (Inverse transform sampling).** Input: the quantile function `F⁻¹` of a law.
Output: one sample of the law. Draw `U` uniform on `(0, 1)`; if the generator returned `0`,
draw again. Return `F⁻¹(U)`.

In Lean: the draws are the list `us`; the result is `none` if every draw is `0`. -/
@[book "alg:inverse-transform"]
def simInverseTransform {R α : Type*} [Zero R] [DecidableEq R] (Finv : R → α) (us : List R) :
    Option α :=
  (us.find? fun u => u ≠ 0).map Finv

/-- With a first draw `u ≠ 0`, inverse transform sampling returns `F⁻¹(u)`. -/
theorem simInverseTransform_cons {R α : Type*} [Zero R] [DecidableEq R] (Finv : R → α)
    {u : R} (hu : u ≠ 0) (us : List R) : simInverseTransform Finv (u :: us) = some (Finv u) := by
  simp [simInverseTransform, hu]

/-- If `U` is uniform on `(0, 1)`, the sample `F⁻¹(U)` of inverse transform sampling has the
distribution function `F`. -/
theorem simInverseTransform_cdf (P : Measure Ω) [IsProbabilityMeasure P] {F : ℝ → ℝ}
    (hF : RvCdfLike F) {U : Ω → ℝ} (hU : Measurable U)
    (hUnif : rvDistribution P U = volume.restrict (Ioo 0 1)) :
    (∀ ω, U ω ≠ 0 → simInverseTransform (rvQuantile F) [U ω] = some (rvQuantile F (U ω))) ∧
      rvCdf P (fun ω => rvQuantile F (U ω)) = F :=
  ⟨fun _ hω => simInverseTransform_cons _ hω [], (rv_quantile_transform P hF hU hUnif).2⟩

end Inverse

/-! ## The alias method -/

section Alias

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The law `q` of an alias table with the columns `Prob` and `Alias`:
`q(j) = (Prob(j) + ∑_{i : Alias(i) = j} (1 - Prob(i))) / n`. -/
@[book "def:alias-table"]
def simAliasLaw {n : ℕ} (prob : Fin n → K) (al : Fin n → Fin n) (j : Fin n) : K :=
  (prob j + ∑ i ∈ Finset.univ.filter (fun i => al i = j), (1 - prob i)) / n

/-- **Definition (Alias table).** An alias table with `n` columns is a pair of lists
`Prob(0), ..., Prob(n - 1)` in `[0, 1]` and `Alias(0), ..., Alias(n - 1)` in
`{0, ..., n - 1}`. It gives the law
`q(j) = (1 / n) (Prob(j) + ∑_{i : Alias(i) = j} (1 - Prob(i)))` for `j = 0, ..., n - 1`.
The table is an alias table for the law `p` if `q = p`.

In Lean: the columns are indexed by `Fin n`, and the law `q` is `simAliasLaw`. -/
@[book "def:alias-table"]
def SimIsAliasTable {n : ℕ} (p prob : Fin n → K) (al : Fin n → Fin n) : Prop :=
  (∀ i, 0 ≤ prob i ∧ prob i ≤ 1) ∧ ∀ j, simAliasLaw prob al j = p j

/-- The state of the levelling: the heights `h`, the aliases so far, and the lists `Small` and
`Large`. -/
structure SimAliasState (K : Type*) (n : ℕ) where
  /-- The heights `h(i)`. -/
  h : Fin n → K
  /-- The aliases set so far. -/
  al : Fin n → Fin n
  /-- The list `Small`. -/
  small : List (Fin n)
  /-- The list `Large`. -/
  large : List (Fin n)

/-- Step 1 of the alias method: `h(i) = n p(i)`, and each `i` goes to `Small` or `Large`. -/
def simAliasInit {n : ℕ} (p : Fin n → K) : SimAliasState K n where
  h i := n * p i
  al := id
  small := (List.finRange n).filter fun i => n * p i < 1
  large := (List.finRange n).filter fun i => ¬ n * p i < 1

/-- Steps 3 and 4 of the alias method: take `s` from `Small` and `l` from `Large`, set
`Alias(s) = l` and `h(l) = h(l) - (1 - h(s))`, and move `l` to `Small` if `h(l) < 1`. If one
list is empty, the state does not change. -/
def simAliasStep {n : ℕ} (st : SimAliasState K n) : SimAliasState K n :=
  match st.small, st.large with
  | s :: sm, l :: lg =>
    { h := Function.update st.h l (st.h l - (1 - st.h s))
      al := Function.update st.al s l
      small := if st.h l - (1 - st.h s) < 1 then l :: sm else sm
      large := if st.h l - (1 - st.h s) < 1 then lg else l :: lg }
  | _, _ => st

/-- Step 5 of the alias method: each column left in `Small` or `Large` gets `Prob(i) = 1` and
`Alias(i) = i`; each other column `i` gets `Prob(i) = h(i)`. -/
def simAliasFinish {n : ℕ} (st : SimAliasState K n) : (Fin n → K) × (Fin n → Fin n) :=
  (fun i => if i ∈ st.small ∨ i ∈ st.large then 1 else st.h i,
    fun i => if i ∈ st.small ∨ i ∈ st.large then i else st.al i)

/-- **Algorithm (The alias method).** Input: a law `p` on `{0, ..., n - 1}`. Output: an alias
table. Set `h(i) = n p(i)` and put `i` in `Small` if `h(i) < 1`, in `Large` otherwise. While
both lists are not empty, take `s` from `Small` and `l` from `Large`, set `Prob(s) = h(s)` and
`Alias(s) = l`, set `h(l) = h(l) - (1 - h(s))`, and move `l` to `Small` if `h(l) < 1`. Each
column left in a list gets `Prob(i) = 1` and `Alias(i) = i`.

In Lean: the loop runs `n` times; it stops early, as `sim_alias_correct` shows. -/
@[book "alg:alias-method"]
def simAliasBuild {n : ℕ} (p : Fin n → K) : (Fin n → K) × (Fin n → Fin n) :=
  simAliasFinish (simAliasStep^[n] (simAliasInit p))

/-- **Algorithm (The alias method), step 6.** To sample, draw `I` uniform on `{0, ..., n - 1}`
and `V` uniform on `[0, 1)`. Return `I` if `V < Prob(I)`, else `Alias(I)`. -/
@[book "alg:alias-method"]
def simAliasSample {n : ℕ} (t : (Fin n → K) × (Fin n → Fin n)) (i : Fin n) (v : K) : Fin n :=
  if v < t.1 i then i else t.2 i

variable {n : ℕ}

/-- The columns still in `Small` or `Large`. -/
def SimAliasState.pending (st : SimAliasState K n) : List (Fin n) :=
  st.small ++ st.large

/-- The invariant of the levelling for the law `p`. -/
structure SimAliasInv (p : Fin n → K) (st : SimAliasState K n) : Prop where
  nodup : st.pending.Nodup
  small : ∀ i ∈ st.small, 0 ≤ st.h i ∧ st.h i < 1
  large : ∀ i ∈ st.large, 1 ≤ st.h i
  done : ∀ i, i ∉ st.pending → 0 ≤ st.h i ∧ st.h i ≤ 1
  law : ∀ j, (n : K) * p j =
    st.h j + ∑ i, if i ∉ st.pending ∧ st.al i = j then 1 - st.h i else 0
  sum : ∑ i ∈ st.pending.toFinset, st.h i = st.pending.length
  ne : st.pending ≠ []

theorem simAlias_init_inv {p : Fin n → K} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    SimAliasInv p (simAliasInit p) := by
  have hall : ∀ i, i ∈ (simAliasInit p).pending := fun i => by
    by_cases h : (n : K) * p i < 1
    · simp [SimAliasState.pending, simAliasInit, h]
    · simp [SimAliasState.pending, simAliasInit, h, not_lt.1 h]
  have hnodup : (simAliasInit p).pending.Nodup := by
    simp only [SimAliasState.pending, simAliasInit]
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange n).filter _, (List.nodup_finRange n).filter _, ?_⟩
    intro a ha b hb hab
    subst hab
    simp only [List.mem_filter, decide_eq_true_eq, decide_not] at ha hb
    simp [ha.2] at hb
  have huniv : (simAliasInit p).pending.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.2 (hall i)
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hp1
  refine ⟨hnodup, fun i hi => ?_, fun i hi => ?_, fun i hi => absurd (hall i) hi,
    fun j => ?_, ?_, List.ne_nil_of_mem (hall ⟨0, Nat.pos_of_ne_zero hn⟩)⟩
  · simp only [simAliasInit, List.mem_filter, decide_eq_true_eq] at hi
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (hp0 i), hi.2⟩
  · simp only [simAliasInit, List.mem_filter, decide_eq_true_eq] at hi
    exact not_lt.1 hi.2
  · have : ∀ i, ¬ (i ∉ (simAliasInit p).pending ∧ (simAliasInit p).al i = j) :=
      fun i h => h.1 (hall i)
    simp only [this, ite_false, Finset.sum_const_zero, add_zero]
    rfl
  · rw [huniv, ← List.toFinset_card_of_nodup hnodup, huniv, Finset.card_univ,
      Fintype.card_fin]
    simp only [simAliasInit]
    rw [← Finset.mul_sum, hp1, mul_one]

omit [IsStrictOrderedRing K] in
theorem simAliasStep_of_nil {st : SimAliasState K n} (h : st.small = [] ∨ st.large = []) :
    simAliasStep st = st := by
  rcases hs : st.small with _ | ⟨s, sm⟩
  · simp [simAliasStep, hs]
  · rcases h with h | h
    · simp [hs] at h
    · simp [simAliasStep, hs, h]

theorem simAlias_step_inv {p : Fin n → K} {st : SimAliasState K n} (hinv : SimAliasInv p st)
    {s l : Fin n} {sm lg : List (Fin n)} (hs : st.small = s :: sm) (hl : st.large = l :: lg) :
    SimAliasInv p (simAliasStep st) ∧
      (simAliasStep st).pending.length + 1 = st.pending.length := by
  set c := st.h l - (1 - st.h s) with hc
  have hstep : simAliasStep st =
      { h := Function.update st.h l c
        al := Function.update st.al s l
        small := if c < 1 then l :: sm else sm
        large := if c < 1 then lg else l :: lg } := by
    simp only [simAliasStep, hs, hl, hc]
  have hpend : st.pending = s :: (sm ++ l :: lg) := by
    simp [SimAliasState.pending, hs, hl]
  have hnd := hinv.nodup
  rw [hpend, List.nodup_cons] at hnd
  obtain ⟨hsL, hLnd⟩ := hnd
  have hLnd' := hLnd
  rw [List.nodup_append] at hLnd'
  have hlsm : l ∉ sm := fun h => hLnd'.2.2 l h l (List.mem_cons_self) rfl
  have hllg : l ∉ lg := (List.nodup_cons.1 hLnd'.2.1).1
  have hsl : s ≠ l := fun h => hsL (h ▸ List.mem_append_right _ List.mem_cons_self)
  have hperm : (simAliasStep st).pending.Perm (sm ++ l :: lg) := by
    rw [hstep]
    simp only [SimAliasState.pending]
    split_ifs
    · exact List.perm_middle.symm
    · exact List.Perm.refl _
  have hmem : ∀ i, i ∈ (simAliasStep st).pending ↔ i ∈ sm ∨ i = l ∨ i ∈ lg := fun i => by
    rw [hperm.mem_iff]
    simp
  have hsmall : ∀ i ∈ sm, 0 ≤ st.h i ∧ st.h i < 1 := fun i hi =>
    hinv.small i (by rw [hs]; exact List.mem_cons_of_mem _ hi)
  have hlarge : ∀ i ∈ lg, 1 ≤ st.h i := fun i hi =>
    hinv.large i (by rw [hl]; exact List.mem_cons_of_mem _ hi)
  have hs01 := hinv.small s (by rw [hs]; exact List.mem_cons_self)
  have hl1 := hinv.large l (by rw [hl]; exact List.mem_cons_self)
  have hold : ∀ i, i ∈ st.pending ↔ i = s ∨ i ∈ sm ∨ i = l ∨ i ∈ lg := fun i => by
    rw [hpend]
    simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hperm.nodup_iff.2 hLnd
  · rw [hstep]
    intro i hi
    simp only at hi ⊢
    split_ifs at hi with hcl
    · rcases List.mem_cons.1 hi with rfl | hi
      · simp only [Function.update_self]
        exact ⟨by rw [hc]; linarith [hs01.1], hcl⟩
      · have hil : i ≠ l := fun h => hlsm (h ▸ hi)
        rw [Function.update_of_ne hil]
        exact hsmall i hi
    · have hil : i ≠ l := fun h => hlsm (h ▸ hi)
      rw [Function.update_of_ne hil]
      exact hsmall i hi
  · rw [hstep]
    intro i hi
    simp only at hi ⊢
    split_ifs at hi with hcl
    · have hil : i ≠ l := fun h => hllg (h ▸ hi)
      rw [Function.update_of_ne hil]
      exact hlarge i hi
    · rcases List.mem_cons.1 hi with rfl | hi
      · simp only [Function.update_self]
        exact not_lt.1 hcl
      · have hil : i ≠ l := fun h => hllg (h ▸ hi)
        rw [Function.update_of_ne hil]
        exact hlarge i hi
  · intro i hi
    rw [hmem] at hi
    simp only [not_or] at hi
    have hil : i ≠ l := hi.2.1
    rw [hstep]
    simp only [Function.update_of_ne hil]
    by_cases his : i = s
    · subst his
      exact ⟨hs01.1, hs01.2.le⟩
    · exact hinv.done i (by rw [hold]; tauto)
  · intro j
    rw [hinv.law j]
    have hh : (simAliasStep st).h = Function.update st.h l c := by rw [hstep]
    have hal : (simAliasStep st).al = Function.update st.al s l := by rw [hstep]
    have hterm : ∀ i, (if i ∉ (simAliasStep st).pending ∧ (simAliasStep st).al i = j then
        1 - (simAliasStep st).h i else 0) =
        (if i ∉ st.pending ∧ st.al i = j then 1 - st.h i else 0) +
          (if i = s then (if l = j then 1 - st.h s else 0) else 0) := fun i => by
      simp only [hmem, hold, hh, hal]
      by_cases his : i = s
      · subst his
        have h1 : i ∉ sm := fun h => hsL (List.mem_append_left _ h)
        have h2 : i ∉ lg := fun h => hsL (List.mem_append_right _ (List.mem_cons_of_mem _ h))
        simp [h1, h2, hsl]
      · by_cases hil : i = l
        · subst hil
          simp [his]
        · simp [his, hil]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    rw [hh]
    by_cases hjl : j = l
    · subst hjl
      simp only [Function.update_self, ite_true]
      ring
    · rw [Function.update_of_ne hjl, ite_eq_right (Ne.symm hjl)]
      ring
  · have hfs : (simAliasStep st).pending.toFinset = (sm ++ l :: lg).toFinset :=
      List.toFinset_eq_of_perm _ _ hperm
    have hlen : (simAliasStep st).pending.length = (sm ++ l :: lg).length := hperm.length_eq
    have hsum := hinv.sum
    rw [hpend, List.toFinset_cons, Finset.sum_insert (fun h => hsL (List.mem_toFinset.1 h)),
      List.length_cons] at hsum
    have hlmem : l ∈ (sm ++ l :: lg).toFinset := by simp
    rw [hfs, hlen, hstep]
    simp only
    rw [Finset.sum_update_of_mem hlmem, ← Finset.sum_erase_add _ _ hlmem] at *
    rw [Finset.sdiff_singleton_eq_erase]
    push_cast at hsum ⊢
    linarith
  · intro h
    have : l ∈ (simAliasStep st).pending := (hmem l).2 (Or.inr (Or.inl rfl))
    rw [h] at this
    exact List.not_mem_nil this
  · rw [hperm.length_eq, hpend]
    simp

theorem simAlias_iterate {p : Fin n → K} {st : SimAliasState K n} (hinv : SimAliasInv p st)
    (m : ℕ) : SimAliasInv p (simAliasStep^[m] st) ∧
      (simAliasStep (simAliasStep^[m] st) = simAliasStep^[m] st ∨
        (simAliasStep^[m] st).pending.length + m = st.pending.length) := by
  induction m with
  | zero => exact ⟨hinv, Or.inr rfl⟩
  | succ m ih =>
    obtain ⟨hi, hfix | hlen⟩ := ih
    · rw [Function.iterate_succ_apply', hfix]
      exact ⟨hi, Or.inl hfix⟩
    · rw [Function.iterate_succ_apply']
      rcases hs : (simAliasStep^[m] st).small with _ | ⟨s, sm⟩
      · have := simAliasStep_of_nil (Or.inl hs)
        rw [this]
        exact ⟨hi, Or.inl this⟩
      rcases hl : (simAliasStep^[m] st).large with _ | ⟨l, lg⟩
      · have := simAliasStep_of_nil (Or.inr hl)
        rw [this]
        exact ⟨hi, Or.inl this⟩
      obtain ⟨h1, h2⟩ := simAlias_step_inv hi hs hl
      exact ⟨h1, Or.inr (by omega)⟩

/-- **Proposition (Every law has an alias table).** Let `p` be a law on `{0, ..., n - 1}`.
Then `p` has an alias table, and the levelling below builds one in `O(n)` steps. At most
`n - 1` columns of the table have `Prob(i) < 1`.

In Lean: the table is `simAliasBuild p`; after `n` rounds the loop has stopped, that is, one
more round does not change the state. -/
@[book "prop:alias-correct"]
theorem sim_alias_correct (p : Fin n → K) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    SimIsAliasTable p (simAliasBuild p).1 (simAliasBuild p).2 ∧
    simAliasStep (simAliasStep^[n] (simAliasInit p)) = simAliasStep^[n] (simAliasInit p) ∧
    (Finset.univ.filter fun i => (simAliasBuild p).1 i < 1).card ≤ n - 1 := by
  have h0 := simAlias_init_inv hp0 hp1
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hp1
  have hlen0 : (simAliasInit p).pending.length = n := by
    rw [← List.toFinset_card_of_nodup h0.nodup]
    have : (simAliasInit p).pending.toFinset = Finset.univ := Finset.eq_univ_of_forall
      fun i => List.mem_toFinset.2 (by
        by_cases h : (n : K) * p i < 1
        · simp [SimAliasState.pending, simAliasInit, h]
        · simp [SimAliasState.pending, simAliasInit, h, not_lt.1 h])
    rw [this, Finset.card_univ, Fintype.card_fin]
  obtain ⟨hinv, hfix⟩ := simAlias_iterate h0 n
  set st := simAliasStep^[n] (simAliasInit p) with hst
  have hfix : simAliasStep st = st := by
    rcases hfix with h | h
    · exact h
    · have := List.length_pos_of_ne_nil hinv.ne
      omega
  have hone : ∀ i ∈ st.pending, st.h i = 1 := by
    rcases hs : st.small with _ | ⟨s, sm⟩
    · have hpl : st.pending = st.large := by simp [SimAliasState.pending, hs]
      have hcard := List.toFinset_card_of_nodup hinv.nodup
      have hsum := hinv.sum
      have hz : ∑ i ∈ st.pending.toFinset, (st.h i - 1) = 0 := by
        rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, mul_one, hcard,
          sub_self]
      have hnn : ∀ i ∈ st.pending.toFinset, 0 ≤ st.h i - 1 := fun i hi => by
        rw [List.mem_toFinset, hpl] at hi
        linarith [hinv.large i hi]
      intro i hi
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz i (List.mem_toFinset.2 hi)
      linarith
    rcases hl : st.large with _ | ⟨l, lg⟩
    · exfalso
      have hpl : st.pending = st.small := by simp [SimAliasState.pending, hl]
      have hcard := List.toFinset_card_of_nodup hinv.nodup
      have hne : st.pending.toFinset.Nonempty := by
        rw [List.toFinset_nonempty_iff]
        exact hinv.ne
      have hlt : ∑ i ∈ st.pending.toFinset, st.h i < ∑ i ∈ st.pending.toFinset, (1 : K) :=
        Finset.sum_lt_sum_of_nonempty hne fun i hi => by
          rw [List.mem_toFinset, hpl] at hi
          exact (hinv.small i hi).2
      rw [hinv.sum, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hlt
      exact lt_irrefl _ hlt
    · obtain ⟨-, h2⟩ := simAlias_step_inv hinv hs hl
      rw [hfix] at h2
      omega
  have hpm : ∀ i, (i ∈ st.small ∨ i ∈ st.large) ↔ i ∈ st.pending := fun i =>
    List.mem_append.symm
  have hb1 : ∀ i, (simAliasBuild p).1 i = if i ∈ st.pending then 1 else st.h i := fun i => by
    simp only [simAliasBuild, simAliasFinish, ← hst, hpm]
  have hb2 : ∀ i, (simAliasBuild p).2 i = if i ∈ st.pending then i else st.al i := fun i => by
    simp only [simAliasBuild, simAliasFinish, ← hst, hpm]
  refine ⟨⟨fun i => ?_, fun j => ?_⟩, hfix, ?_⟩
  · rw [hb1]
    split_ifs with hi
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hinv.done i hi
  · have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [simAliasLaw, div_eq_iff hnK, mul_comm, hinv.law j, Finset.sum_filter]
    congr 1
    · rw [hb1]
      split_ifs with hj
      · exact (hone j hj).symm
      · rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb1, hb2]
      by_cases hi : i ∈ st.pending
      · simp [hi]
      · simp [hi]
  · have hsub : (Finset.univ.filter fun i => (simAliasBuild p).1 i < 1) ⊆
        Finset.univ \ st.pending.toFinset := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb1] at hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset]
      intro h
      rw [ite_eq_left h] at hi
      exact lt_irrefl _ hi
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_univ_sdiff, Fintype.card_fin, List.toFinset_card_of_nodup hinv.nodup]
    have := List.length_pos_of_ne_nil hinv.ne
    omega

end Alias

/-! ## Monte Carlo estimates -/

section MonteCarlo

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Definition (Monte Carlo estimator).** Let `X₁, X₂, …` be independent with the law of `X`,
and let `h` be a function with `E[h(X)²] < ∞`. The Monte Carlo estimator of `θ = E[h(X)]` from
`n` samples is `θ̂ₙ = (1/n) (h(X₁) + ⋯ + h(Xₙ))`.

In Lean: the samples are indexed from `0`; the estimator is the sample mean of Chapter 10 of the
variables `h(Xₖ)`. -/
@[book "def:monte-carlo-estimator"]
noncomputable def simMcEstimate {α : Type*} (h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  llnSampleMean (fun k ω => h (X k ω)) n ω

/-- **Definition (Monte Carlo estimator).** With the sample variance
`sₙ² = (1/(n - 1)) ∑ (h(Xₖ) - θ̂ₙ)²`, the number `sₙ / √n` is the standard error of the
estimate. -/
@[book "def:monte-carlo-estimator"]
noncomputable def simStdError {α : Type*} (h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  √((∑ k ∈ Finset.range n, (h (X k ω) - simMcEstimate h X n ω) ^ 2) / (n - 1)) / √n

/-- For the standard normal law, `P(-z ≤ Z ≤ z) = 2 Φ(z) - 1` when `z ≥ 0`. -/
theorem sim_gaussianReal_Icc {z : ℝ} (hz : 0 ≤ z) :
    (gaussianReal 0 1).real (Icc (-z) z) = 2 * clPhi z - 1 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  set μ := gaussianReal 0 1 with hμ
  have h1 : μ.real (Icc (-z) z) = clPhi z - clPhi (-z) := by
    have hI := StieltjesFunction.measure_Ioc (cdf μ) (-z) z
    rw [measure_cdf] at hI
    rw [← measureReal_congr (Ioc_ae_eq_Icc (μ := μ)), clPhi_eq_cdf, clPhi_eq_cdf, Measure.real,
      hI, ENNReal.toReal_ofReal]
    exact sub_nonneg.2 (monotone_cdf μ (by linarith))
  have h2 : clPhi (-z) = 1 - clPhi z := by
    have hneg : μ.map (fun x => -x) = μ := by rw [hμ, gaussianReal_map_neg, neg_zero]
    rw [clPhi_eq_cdf, clPhi_eq_cdf, cdf_eq_real, cdf_eq_real]
    have h3 : μ.real (Iic (-z)) = μ.real (Ici z) := by
      conv_lhs => rw [← hneg]
      rw [map_measureReal_apply measurable_neg measurableSet_Iic]
      congr 1
      ext x
      simp only [mem_preimage, mem_Iic, mem_Ici, neg_le_neg_iff]
    rw [h3, ← measureReal_congr (Ioi_ae_eq_Ici (μ := μ)), ← compl_Iic,
      measureReal_compl measurableSet_Iic, probReal_univ]
  rw [h1, h2]
  ring

/-- `-z ≤ s a / σ ≤ z` exactly when `|a| ≤ z σ / s`, for `s, σ > 0`. -/
theorem sim_abs_le_iff {s σ z a : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    (-z ≤ s * a / σ ∧ s * a / σ ≤ z) ↔ |a| ≤ z * σ / s := by
  have h1 : s * a / σ ≤ z ↔ a ≤ z * σ / s := by
    rw [div_le_iff₀ hσ, le_div_iff₀ hs, mul_comm s a]
  have h2 : -z ≤ s * a / σ ↔ -(z * σ / s) ≤ a := by
    rw [le_div_iff₀ hσ, neg_le, le_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  rw [abs_le, h1, h2]

/-- **Theorem (the error of a Monte Carlo estimate).** Let `θ̂ₙ` be the Monte Carlo estimator of
`θ = E[h(X)]`, and let `σ² = Var(h(X))`. Then:
1. `E[θ̂ₙ] = θ` and `Var(θ̂ₙ) = σ² / n`.
2. `θ̂ₙ → θ` almost surely as `n → ∞`.
3. If `σ > 0`, then for each `z > 0`, `P(|θ̂ₙ - θ| ≤ z σ / √n) → 2 Φ(z) - 1` as `n → ∞`.

In Lean: part 1 is for `n ≥ 1`. The samples `X₀, X₁, …` are independent and have the law of
`X₀`. -/
@[book "thm:monte-carlo-error"]
theorem sim_monte_carlo_error (P : Measure Ω) [IsProbabilityMeasure P] {α : Type*}
    [MeasurableSpace α] {X : ℕ → Ω → α} (hind : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {h : α → ℝ} (hh : Measurable h)
    (h2 : MemLp (fun ω => h (X 0 ω)) 2 P) :
    (∀ n : ℕ, 0 < n → P[simMcEstimate h X n] = P[fun ω => h (X 0 ω)] ∧
        Var[simMcEstimate h X n; P] = Var[fun ω => h (X 0 ω); P] / n) ∧
      LlnConvAS P (simMcEstimate h X) (fun _ => P[fun ω => h (X 0 ω)]) ∧
      (0 < Var[fun ω => h (X 0 ω); P] → ∀ z : ℝ, 0 < z →
        Tendsto (fun n : ℕ => P.real {ω | |simMcEstimate h X n ω - P[fun ω => h (X 0 ω)]| ≤
          z * √(Var[fun ω => h (X 0 ω); P]) / √n}) atTop (𝓝 (2 * clPhi z - 1))) := by
  set Y : ℕ → Ω → ℝ := fun k ω => h (X k ω) with hY
  have hYind : iIndepFun Y P := hind.comp (fun _ => h) (fun _ => hh)
  have hYident : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k => (hident k).comp hh
  have hYm : ∀ k, MemLp (Y k) 2 P := fun k => (hYident k).symm.memLp_snd h2
  have hest : ∀ n, simMcEstimate h X n =
      fun ω => (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, Y k) ω := by
    intro n
    funext ω
    simp only [simMcEstimate, llnSampleMean, Finset.sum_apply, hY]
    rw [div_eq_inv_mul]
  refine ⟨fun n hn => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [hest, integral_const_mul]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ => (hYm k).integrable one_le_two,
      Finset.sum_congr rfl fun k _ => (hYident k).integral_eq, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [hest, variance_const_mul,
      IndepFun.variance_sum (fun k _ => hYm k) fun a _ b _ hab => hYind.indepFun hab,
      Finset.sum_congr rfl fun k _ => (hYident k).variance_eq, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp
    rfl
  · exact lln_strong_law P hYind hYident ((hYm 0).integrable one_le_two)
  · intro hV z hz
    have hσ : 0 < √(Var[Y 0; P]) := Real.sqrt_pos.2 hV
    have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hclt := (clt_central_limit (hYm 0) hYind hYident rfl hσ (Real.sq_sqrt hV.le).symm
      hZ).1
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have hlim := clt_tendsto_measureReal_of_frontier hclt (measurableSet_Icc (a := -z) (b := z))
      (by
        rw [hZ.map_eq, frontier_Icc (by linarith), Set.insert_eq]
        exact measure_union_null (measure_singleton _) (measure_singleton _))
    rw [preimage_id, sim_gaussianReal_Icc hz.le] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 1
    ext ω
    simp only [mem_preimage, mem_Icc, mem_ofPred_eq]
    rw [cltStandardizedSum_eq_mean Y _ _ (by omega) ω]
    exact sim_abs_le_iff (Real.sqrt_pos.2 (by exact_mod_cast hn)) hσ

end MonteCarlo

/-! ## The chi-squared test -/

section ChiSquared

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Definition (chi-squared statistic).** The chi-squared statistic of the counts
`O₁, …, O_k` against the probabilities `p₁, …, p_k` is `X² = ∑ (Oᵢ - Eᵢ)² / Eᵢ`, where
`Eᵢ = n pᵢ`. -/
@[book "def:sim-chi-squared"]
def simChiSquared {ι K : Type*} [Fintype ι] [Field K] (n : K) (p O : ι → K) : K :=
  ∑ i, (O i - n * p i) ^ 2 / (n * p i)

/-- The count `Oᵢ` of the values `X₀, …, X_{n-1}` that fall in the cell `i`. -/
noncomputable def simCount {ι : Type*} [DecidableEq ι] {n : ℕ} (X : Fin n → Ω → ι) (i : ι)
    (ω : Ω) : ℝ :=
  ((Finset.univ.filter fun k => X k ω = i).card : ℝ)

/-- If `n` independent values fall in the cell `i` with the probability `q` each, then
`E[(Oᵢ - n q)²] = n q (1 - q)`. -/
theorem sim_count_sq (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*} [Countable ι]
    [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}
    {X : Fin n → Ω → ι} (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P) {i : ι} {q : ℝ}
    (hlaw : ∀ k, P.real {ω | X k ω = i} = q) :
    Integrable (fun ω => (simCount X i ω - n * q) ^ 2) P ∧
      P[fun ω => (simCount X i ω - n * q) ^ 2] = n * q * (1 - q) := by
  set g : ι → ℝ := fun b => if b = i then 1 else 0 with hg
  have hgm : Measurable g := measurable_of_countable g
  set I : Fin n → Ω → ℝ := fun k ω => g (X k ω) with hI
  have hIm : ∀ k, Measurable (I k) := fun k => hgm.comp (hX k)
  have hIind : iIndepFun I P := hind.comp (fun _ => g) (fun _ => hgm)
  have hIL : ∀ k, MemLp (I k) 2 P := fun k =>
    MemLp.of_bound (hIm k).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      simp only [hI, hg]
      split_ifs <;> simp)
  have hIE : ∀ k, P[I k] = q := by
    intro k
    have : I k = {ω | X k ω = i}.indicator 1 := by
      funext ω
      simp only [hI, hg, Set.indicator, mem_ofPred_eq, Pi.one_apply]
    rw [this]
    exact (integral_indicator_one ((hX k) (measurableSet_singleton i))).trans (hlaw k)
  have hIV : ∀ k, Var[I k; P] = q * (1 - q) := by
    intro k
    have hsq : I k ^ 2 = I k := by
      funext ω
      simp only [Pi.pow_apply, hI, hg]
      split_ifs <;> norm_num
    rw [variance_eq_sub (hIL k), hsq, hIE k]
    ring
  have hO : (fun ω => simCount X i ω) = ∑ k, I k := by
    funext ω
    simp only [simCount, Finset.sum_apply, hI, hg, Finset.natCast_card_filter]
  have hOL : MemLp (∑ k, I k) 2 P := memLp_finsetSum' _ fun k _ => hIL k
  have hOE : P[∑ k, I k] = n * q := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ => (hIL k).integrable one_le_two]
    simp [hIE]
  have hOV : Var[∑ k, I k; P] = n * (q * (1 - q)) := by
    rw [IndepFun.variance_sum (fun k _ => hIL k) fun a _ b _ hab => hIind.indepFun hab]
    simp [hIV]
  have hfun : (fun ω => (simCount X i ω - n * q) ^ 2) =
      fun ω => ((∑ k, I k) ω - P[∑ k, I k]) ^ 2 := by
    funext ω
    rw [hOE, ← hO]
  rw [hfun]
  refine ⟨(hOL.sub (memLp_const _)).integrable_sq, ?_⟩
  rw [← variance_eq_integral hOL.aemeasurable, hOV]
  ring

/-- **Proposition (the mean of the statistic).** If the `n` values are independent and each
falls in the cell `i` with the probability `pᵢ > 0`, then `E[X²] = k - 1`.

In Lean: the cells form a finite type with `k` elements, the values are `X₀, …, X_{n-1}`, and
`n ≥ 1`, so that the probabilities `pᵢ` add up to `1`. -/
@[book "prop:sim-chi-squared-mean"]
theorem sim_chi_squared_mean (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ι} (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hlaw : ∀ k i, P.real {ω | X k ω = i} = p i) :
    P[fun ω => simChiSquared (n : ℝ) p fun i => simCount X i ω] = (Fintype.card ι : ℝ) - 1 := by
  have hsum : ∑ i, p i = 1 := by
    have h := sum_measureReal_preimage_singleton (μ := P) Finset.univ
      (f := X ⟨0, hn⟩) fun y _ => (hX _) (measurableSet_singleton y)
    simp only [Finset.coe_univ, preimage_univ, probReal_univ] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => (hlaw _ i).symm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm := fun i => sim_count_sq P hX hind (fun k => hlaw k i)
  have hterm : ∀ i, P[fun ω => (simCount X i ω - n * p i) ^ 2 / (n * p i)] = 1 - p i := by
    intro i
    have hne : (n : ℝ) * p i ≠ 0 := (mul_pos hn' (hp i)).ne'
    rw [integral_div, (hm i).2, mul_comm ((n : ℝ) * p i), mul_div_assoc, div_self hne, mul_one]
  simp only [simChiSquared]
  rw [integral_finsetSum _ fun i _ => (hm i).1.div_const _, Finset.sum_congr rfl fun i _ =>
    hterm i, Finset.sum_sub_distrib, hsum]
  simp

end ChiSquared

/-! ## Antithetic pairs -/

section Antithetic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The correlation `Cov(X, Y) / (σ_X σ_Y)` of two random variables. It is `0` when one of the
variances is `0`. -/
noncomputable def simCorr (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  cov[X, Y; P] / (√(Var[X; P]) * √(Var[Y; P]))

/-- For each constant `c`, `Cov(X, Y) = E[(X - c) (Y - E[Y])]`. -/
theorem sim_covariance_eq_integral (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (c : ℝ) :
    cov[X, Y; P] = ∫ ω, (X ω - c) * (Y ω - P[Y]) ∂P := by
  have hXY : Integrable (X * Y) P := hX.integrable_mul hY
  have hX1 := hX.integrable one_le_two
  have hY1 := hY.integrable one_le_two
  have e : (fun ω => (X ω - c) * (Y ω - P[Y])) =
      fun ω => ((X * Y) ω - P[Y] * X ω) - (c * Y ω - c * P[Y]) := by
    funext ω
    simp only [Pi.mul_apply]
    ring
  have h1 : Integrable (fun ω => (X * Y) ω - P[Y] * X ω) P := hXY.sub (hX1.const_mul _)
  have h2 : Integrable (fun ω => c * Y ω - c * P[Y]) P := (hY1.const_mul c).sub (integrable_const _)
  have i1 : ∫ ω, ((X * Y) ω - P[Y] * X ω) - (c * Y ω - c * P[Y]) ∂P =
      ∫ ω, ((X * Y) ω - P[Y] * X ω) ∂P - ∫ ω, (c * Y ω - c * P[Y]) ∂P := integral_sub h1 h2
  have i2 : ∫ ω, ((X * Y) ω - P[Y] * X ω) ∂P = ∫ ω, (X * Y) ω ∂P - ∫ ω, P[Y] * X ω ∂P :=
    integral_sub hXY (hX1.const_mul _)
  have i3 : ∫ ω, (c * Y ω - c * P[Y]) ∂P = ∫ ω, c * Y ω ∂P - ∫ _, c * P[Y] ∂P :=
    integral_sub (hY1.const_mul c) (integrable_const _)
  rw [covariance_eq_sub hX hY, e, i1, i2, i3, integral_const_mul, integral_const_mul,
    integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

/-- If `f` is monotone and `g` antitone on `(0, 1)`, and `U ∈ (0, 1)` almost surely, then
`Cov(f(U), g(U)) ≤ 0`. -/
theorem sim_covariance_nonpos (P : Measure Ω) [IsProbabilityMeasure P] {U : Ω → ℝ}
    (hU : ∀ᵐ ω ∂P, U ω ∈ Ioo (0 : ℝ) 1) {f g : ℝ → ℝ} (hf : MonotoneOn f (Ioo 0 1))
    (hg : AntitoneOn g (Ioo 0 1)) (hfL : MemLp (fun ω => f (U ω)) 2 P)
    (hgL : MemLp (fun ω => g (U ω)) 2 P) :
    cov[fun ω => f (U ω), fun ω => g (U ω); P] ≤ 0 := by
  set m := P[fun ω => g (U ω)] with hm
  have hY1 := hgL.integrable one_le_two
  have hint0 : ∫ ω, (g (U ω) - m) ∂P = 0 := by
    rw [integral_sub hY1 (integrable_const _), integral_const]
    simp [hm]
  -- If `g(U) - m` keeps one sign, it is `0` almost surely.
  have hzero : (∀ᵐ ω ∂P, g (U ω) - m = 0) → cov[fun ω => f (U ω), fun ω => g (U ω); P] ≤ 0 := by
    intro hz
    rw [sim_covariance_eq_integral P hfL hgL 0]
    refine le_of_eq (integral_eq_zero_of_ae ?_)
    filter_upwards [hz] with ω hω
    simp only [Pi.zero_apply]
    rw [← hm, hω, mul_zero]
  by_cases hA : ∀ u ∈ Ioo (0 : ℝ) 1, m ≤ g u
  · apply hzero
    have hnn : 0 ≤ᵐ[P] fun ω => g (U ω) - m := by
      filter_upwards [hU] with ω hω
      exact sub_nonneg.2 (hA _ hω)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn
      (hY1.sub (integrable_const m))).1 hint0] with ω hω
    exact hω
  by_cases hB : ∀ u ∈ Ioo (0 : ℝ) 1, g u ≤ m
  · apply hzero
    have hnn : 0 ≤ᵐ[P] fun ω => m - g (U ω) := by
      filter_upwards [hU] with ω hω
      exact sub_nonneg.2 (hB _ hω)
    have hint1 : ∫ ω, (m - g (U ω)) ∂P = 0 := by
      rw [integral_sub (integrable_const _) hY1, integral_const]
      simp [hm]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn
      ((integrable_const m).sub hY1)).1 hint1] with ω hω
    simp only [Pi.zero_apply] at hω
    linarith
  simp only [not_forall, not_le, exists_prop] at hA hB
  obtain ⟨a, ha, hga⟩ := hA
  obtain ⟨b, hb, hgb⟩ := hB
  set S := {u | u ∈ Ioo (0 : ℝ) 1 ∧ m ≤ g u} with hS
  have hbS : b ∈ S := ⟨hb, hgb.le⟩
  have hSa : ∀ u ∈ S, u ≤ a := fun u hu => by
    by_contra hlt
    have := hg ha hu.1 (not_le.1 hlt).le
    linarith [hu.2]
  have hbdd : BddAbove S := ⟨a, hSa⟩
  have hbt : b ≤ sSup S := le_csSup hbdd hbS
  have hta : sSup S ≤ a := csSup_le ⟨b, hbS⟩ hSa
  have ht : sSup S ∈ Ioo (0 : ℝ) 1 := ⟨hb.1.trans_le hbt, hta.trans_lt ha.2⟩
  rw [sim_covariance_eq_integral P hfL hgL (f (sSup S))]
  refine integral_nonpos_of_ae ?_
  filter_upwards [hU] with ω hω
  simp only [Pi.zero_apply]
  rw [← hm]
  rcases lt_trichotomy (U ω) (sSup S) with hut | hut | hut
  · obtain ⟨s, hs, hus⟩ := exists_lt_of_lt_csSup ⟨b, hbS⟩ hut
    have hgu : g s ≤ g (U ω) := hg hω hs.1 hus.le
    have hfu : f (U ω) ≤ f (sSup S) := hf hω ht hut.le
    exact mul_nonpos_iff.2 (Or.inr ⟨by linarith, by linarith [hs.2]⟩)
  · rw [hut, sub_self, zero_mul]
  · have hgu : g (U ω) < m := by
      by_contra h
      exact absurd (le_csSup hbdd ⟨hω, not_lt.1 h⟩) (not_le.2 hut)
    have hfu : f (sSup S) ≤ f (U ω) := hf ht hω hut.le
    exact mul_nonpos_iff.2 (Or.inl ⟨by linarith, by linarith⟩)

/-- If `U` is uniform on `(0, 1)`, then so is `1 - U`. -/
theorem sim_identDistrib_one_sub (P : Measure Ω) {U : Ω → ℝ} (hU : Measurable U)
    (hUnif : rvDistribution P U = volume.restrict (Ioo 0 1)) :
    IdentDistrib U (fun ω => 1 - U ω) P P := by
  refine ⟨hU.aemeasurable, (measurable_const.sub hU).aemeasurable, ?_⟩
  have hmp := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  have hpre : (fun x : ℝ => 1 - x) ⁻¹' Ioo 0 1 = Ioo 0 1 := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
  rw [hpre] at hmp
  have e : P.map (fun ω => 1 - U ω) = (P.map U).map (fun x => 1 - x) :=
    (Measure.map_map (measurable_const.sub measurable_id) hU).symm
  rw [e]
  change rvDistribution P U = (rvDistribution P U).map (fun x => 1 - x)
  rw [hUnif, hmp.map_eq]

/-- **Proposition (antithetic pairs).** Let `U` be uniform on `(0, 1)`, let `h` be a function
with `E[h(U)²] < ∞`, `σ² = Var(h(U))`, and let `ρ` be the correlation of `h(U)` and `h(1 - U)`.
Then the pair mean `A = (h(U) + h(1 - U)) / 2` has `Var(A) = (σ² / 2) (1 + ρ)`. If `h` is
monotone, then `ρ ≤ 0`, so `Var(A) ≤ σ² / 2`.

In Lean: `h` is measurable, monotone means monotone or antitone on `(0, 1)`, and the correlation
is `simCorr`, read as `0` when `σ = 0`. -/
@[book "prop:sim-antithetic"]
theorem sim_antithetic (P : Measure Ω) [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : Measurable U)
    (hUnif : rvDistribution P U = volume.restrict (Ioo 0 1)) {h : ℝ → ℝ} (hh : Measurable h)
    (h2 : MemLp (fun ω => h (U ω)) 2 P) :
    Var[fun ω => (h (U ω) + h (1 - U ω)) / 2; P] = Var[fun ω => h (U ω); P] / 2 *
        (1 + simCorr P (fun ω => h (U ω)) (fun ω => h (1 - U ω))) ∧
      (MonotoneOn h (Ioo 0 1) ∨ AntitoneOn h (Ioo 0 1) →
        simCorr P (fun ω => h (U ω)) (fun ω => h (1 - U ω)) ≤ 0 ∧
          Var[fun ω => (h (U ω) + h (1 - U ω)) / 2; P] ≤ Var[fun ω => h (U ω); P] / 2) := by
  set X : Ω → ℝ := fun ω => h (U ω) with hXd
  set Y : Ω → ℝ := fun ω => h (1 - U ω) with hYd
  have hid : IdentDistrib X Y P P := (sim_identDistrib_one_sub P hU hUnif).comp hh
  have hYL : MemLp Y 2 P := hid.memLp_snd h2
  have hVY : Var[Y; P] = Var[X; P] := hid.variance_eq.symm
  have hVA : Var[fun ω => (X ω + Y ω) / 2; P] = Var[X; P] / 2 + cov[X, Y; P] / 2 := by
    have e : (fun ω => (X ω + Y ω) / 2) = fun ω => 2⁻¹ * (X + Y) ω := by
      funext ω
      simp only [Pi.add_apply]
      ring
    rw [e, variance_const_mul, variance_add h2 hYL, hVY]
    ring
  have hσσ : √(Var[X; P]) * √(Var[Y; P]) = Var[X; P] := by
    rw [hVY]
    exact Real.mul_self_sqrt (variance_nonneg _ _)
  have hρ : Var[X; P] / 2 * (1 + simCorr P X Y) = Var[X; P] / 2 + cov[X, Y; P] / 2 := by
    rw [simCorr, hσσ]
    rcases eq_or_ne (Var[X; P]) 0 with h0 | h0
    · have hX0 : ∀ᵐ ω ∂P, X ω - P[X] = 0 := by
        have hi : Integrable (fun ω => (X ω - P[X]) ^ 2) P :=
          (h2.sub (memLp_const _)).integrable_sq
        rw [variance_eq_integral h2.aemeasurable] at h0
        filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun ω => sq_nonneg _) hi).1 h0] with ω hω
        exact (pow_eq_zero_iff two_ne_zero).1 hω
      have hc : cov[X, Y; P] = 0 := by
        rw [sim_covariance_eq_integral P h2 hYL P[X]]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hX0] with ω hω
        rw [Pi.zero_apply, hω, zero_mul]
      rw [h0, hc]
      ring
    · field_simp
  refine ⟨hVA.trans hρ.symm, fun hmono => ?_⟩
  have hU01 : ∀ᵐ ω ∂P, U ω ∈ Ioo (0 : ℝ) 1 := by
    refine ae_of_ae_map hU.aemeasurable ?_
    change ∀ᵐ x ∂rvDistribution P U, x ∈ Ioo (0 : ℝ) 1
    rw [hUnif]
    exact ae_restrict_mem measurableSet_Ioo
  have hcov : cov[X, Y; P] ≤ 0 := by
    rcases hmono with hm | hm
    · refine sim_covariance_nonpos P hU01 hm (g := fun u => h (1 - u)) ?_ h2 hYL
      intro a ha b hb hab
      exact hm ⟨by linarith [hb.2], by linarith [hb.1]⟩ ⟨by linarith [ha.2], by linarith [ha.1]⟩
        (by linarith)
    · rw [covariance_comm]
      refine sim_covariance_nonpos P hU01 (f := fun u => h (1 - u)) ?_ hm hYL h2
      intro a ha b hb hab
      exact hm ⟨by linarith [hb.2], by linarith [hb.1]⟩ ⟨by linarith [ha.2], by linarith [ha.1]⟩
        (by linarith)
  refine ⟨?_, ?_⟩
  · rw [simCorr, hσσ]
    exact div_nonpos_of_nonpos_of_nonneg hcov (variance_nonneg _ _)
  · rw [hVA]
    linarith

end Antithetic

/-! ## The Metropolis algorithm -/

section Metropolis

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Step 3 of the Metropolis algorithm: from the state `i` with the proposal `j` and the uniform
number `v`, accept `j` if `v π(i) < π(j)`, and stay at `i` otherwise. -/
def simMetropolisStep {S K : Type*} [Mul K] [LinearOrder K] (π : S → K) (i j : S) (v : K) : S :=
  if v * π i < π j then j else i

/-- **Algorithm (the Metropolis algorithm).** Input: a law `π` on `S`, known up to a constant
factor, a symmetric proposal `Q`, a start `x₀` and a number `n` of steps. Output: a path
`x₀, x₁, …, xₙ`.
1. For `t = 1, 2, …, n`:
2. Let `i = x_{t-1}`. Draw a proposal `j` from the row `Q(i, ·)`.
3. Draw `V` uniform on `[0, 1)`. If `V π(i) < π(j)`, accept: `x_t = j`.
4. Otherwise reject: `x_t = i`.
5. Return `x₀, x₁, …, xₙ`.

In Lean: the random draws are part of the input. The proposal from `i` is `propose i (W t)`,
which has the law `Q(i, ·)` when `W t` is drawn at random, and `V t` is the uniform number of
the step `t`. -/
@[book "alg:metropolis"]
def simMetropolis {S K γ : Type*} [Mul K] [LinearOrder K] (π : S → K) (propose : S → γ → S)
    (x₀ : S) (W : ℕ → γ) (V : ℕ → K) (n : ℕ) : List S :=
  (List.range n).scanl (fun x t => simMetropolisStep π x (propose x (W (t + 1))) (V (t + 1))) x₀

theorem simMetropolis_length {S K γ : Type*} [Mul K] [LinearOrder K] (π : S → K)
    (propose : S → γ → S) (x₀ : S) (W : ℕ → γ) (V : ℕ → K) (n : ℕ) :
    (simMetropolis π propose x₀ W V n).length = n + 1 := by
  simp [simMetropolis]

/-- The path `X₀ = x₀`, `X_{t+1} = F(X_t, D_{t+1})` driven by the draws `D₁, D₂, …`. -/
def simDrivenPath {S β : Type*} (F : S → β → S) (x₀ : S) (D : ℕ → Ω → β) : ℕ → Ω → S
  | 0, _ => x₀
  | t + 1, ω => F (simDrivenPath F x₀ D t ω) (D (t + 1) ω)

/-- The path of the Metropolis algorithm as random variables: the draw of the step `t` is the
pair `(W t, V t)`. -/
def simMetropolisPath {S K γ : Type*} [Mul K] [LinearOrder K] (π : S → K)
    (propose : S → γ → S) (x₀ : S) (W : ℕ → Ω → γ) (V : ℕ → Ω → K) : ℕ → Ω → S :=
  simDrivenPath (fun i d => simMetropolisStep π i (propose i d.1) d.2) x₀
    fun t ω => (W t ω, V t ω)

/-- The transition matrix of the Metropolis chain: `P(i, j) = Q(i, j) min(1, π(j) / π(i))` for
`j ≠ i`, and `P(i, i) = 1 - ∑_{j ≠ i} P(i, j)`. -/
noncomputable def simMetropolisMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (Q : S → S → ℝ≥0∞) (π : S → ℝ) (i j : S) : ℝ≥0∞ :=
  if j = i then 1 - ∑ k ∈ Finset.univ.erase i, Q i k * ENNReal.ofReal (min 1 (π k / π i))
  else Q i j * ENNReal.ofReal (min 1 (π j / π i))

theorem simMetropolisMatrix_of_ne {S : Type*} [Fintype S] [DecidableEq S] (Q : S → S → ℝ≥0∞)
    (π : S → ℝ) {i j : S} (h : j ≠ i) :
    simMetropolisMatrix Q π i j = Q i j * ENNReal.ofReal (min 1 (π j / π i)) := by
  simp [simMetropolisMatrix, h]

theorem simMetropolisMatrix_self {S : Type*} [Fintype S] [DecidableEq S] (Q : S → S → ℝ≥0∞)
    (π : S → ℝ) (i : S) : simMetropolisMatrix Q π i i =
      1 - ∑ k ∈ Finset.univ.erase i, Q i k * ENNReal.ofReal (min 1 (π k / π i)) := by
  simp [simMetropolisMatrix]

/-- A path driven by independent draws, `X₀ = x₀` and `X_{t+1} = F(X_t, D_{t+1})`, is a Markov
chain whose matrix is the law of one step: `T(i, j) = P(F(i, D_{t+1}) = j)`. -/
theorem sim_drivenPath_chain {S β : Type*} [Countable S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : S → β → S} (hF : ∀ i, Measurable (F i)) (x₀ : S) {D : ℕ → Ω → β}
    (hD : ∀ t, Measurable (D t)) (hind : iIndepFun D P) {T : S → S → ℝ≥0∞}
    (hT : ∀ t i j, P {ω | F i (D (t + 1) ω) = j} = T i j) :
    McChain P (simDrivenPath F x₀ D) (mcDelta x₀) T := by
  set X := simDrivenPath F x₀ D with hXdef
  have hX0 : ∀ ω, X 0 ω = x₀ := fun ω => rfl
  have hXs : ∀ t ω, X (t + 1) ω = F (X t ω) (D (t + 1) ω) := fun t ω => rfl
  set m : ℕ → MeasurableSpace Ω := fun t => MeasurableSpace.comap (D t) inferInstance with hm
  have hmle : ∀ t, m t ≤ ‹MeasurableSpace Ω› := fun t => (hD t).comap_le
  have hiI : iIndep m P := (iIndepFun_iff_iIndep _ _ _).1 hind
  have hpast : ∀ n t, t ≤ n → ∀ i, MeasurableSet[⨆ k ∈ Iic n, m k] {ω | X t ω = i} := by
    intro n t
    induction t with
    | zero =>
      intro _ i
      exact MeasurableSet.const (x₀ = i)
    | succ t ih =>
      intro ht j
      have hDm : ∀ A : Set β, MeasurableSet A →
          MeasurableSet[⨆ k ∈ Iic n, m k] (D (t + 1) ⁻¹' A) := fun A hA =>
        le_iSup₂ (f := fun k (_ : k ∈ Iic n) => m k) (t + 1) (mem_Iic.2 ht) _ ⟨A, hA, rfl⟩
      have e : {ω | X (t + 1) ω = j} = ⋃ i, {ω | X t ω = i} ∩ D (t + 1) ⁻¹' (F i ⁻¹' {j}) := by
        ext ω
        simp only [hXs, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage,
          mem_singleton_iff]
        exact ⟨fun h => ⟨X t ω, rfl, h⟩, fun ⟨i, hi, h⟩ => by rw [hi]; exact h⟩
      rw [e]
      exact MeasurableSet.iUnion fun i =>
        (ih (by omega) i).inter (hDm _ ((hF i) (measurableSet_singleton j)))
  have hle : ∀ n, (⨆ k ∈ Iic n, m k) ≤ ‹MeasurableSpace Ω› := fun n => iSup₂_le fun k _ => hmle k
  refine ⟨fun t => ?_, fun i => ?_, fun n y j hB => ?_⟩
  · exact measurable_to_countable' fun i => hle t _ (hpast t t le_rfl i)
  · by_cases h : i = x₀
    · subst h
      simp [hX0, mcDelta]
    · have e : {ω | X 0 ω = i} = ∅ := by
        ext ω
        simp only [hX0, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact Ne.symm h
      rw [e, measure_empty]
      simp only [mcDelta, h, ↓reduceIte]
  · set B := mcPath X n ⁻¹' {y} with hBdef
    have hBeq : B = ⋂ k : Fin (n + 1), {ω | X k ω = y k} := by
      ext ω
      simp only [hBdef, mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq, mcPath,
        funext_iff]
    have hBm : MeasurableSet[⨆ k ∈ Iic n, m k] B := by
      rw [hBeq]
      exact MeasurableSet.iInter fun k => hpast n k (Nat.lt_succ_iff.1 k.is_lt) (y k)
    have hA : MeasurableSet[⨆ k ∈ ({n + 1} : Set ℕ), m k]
        (D (n + 1) ⁻¹' (F (y (Fin.last n)) ⁻¹' {j})) :=
      le_iSup₂ (f := fun k (_ : k ∈ ({n + 1} : Set ℕ)) => m k) (n + 1) rfl _
        ⟨_, (hF _) (measurableSet_singleton j), rfl⟩
    have hindep := indep_iSup_of_disjoint hmle hiI (S := Iic n) (T := {n + 1}) (by simp)
    have hset : B ∩ {ω | X (n + 1) ω = j} = B ∩ D (n + 1) ⁻¹' (F (y (Fin.last n)) ⁻¹' {j}) := by
      ext ω
      simp only [mem_inter_iff, hBdef, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      refine and_congr_right fun hy => ?_
      have hl : X n ω = y (Fin.last n) := by
        have := congrFun hy (Fin.last n)
        simpa [mcPath] using this
      rw [hXs, hl]
    have hT' : P (D (n + 1) ⁻¹' (F (y (Fin.last n)) ⁻¹' {j})) = T (y (Fin.last n)) j :=
      hT n _ j
    rw [cond_apply (hle n _ hBm), hset, (Indep_iff _ _ P).1 hindep _ _ hBm hA, hT', ← mul_assoc,
      ENNReal.inv_mul_cancel hB (measure_ne_top P B), one_mul]

/-- One step of the Metropolis algorithm from `i` goes to `j` with the probability
`P(i, j)` of `simMetropolisMatrix`. -/
theorem sim_metropolis_step_law {S γ : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace γ] (P : Measure Ω) [IsProbabilityMeasure P]
    {Q : S → S → ℝ≥0∞} {π : S → ℝ} (hπ0 : ∀ i, 0 < π i) {propose : S → γ → S}
    (hprop : ∀ i, Measurable (propose i)) {W : Ω → γ} {V : Ω → ℝ} (hW : Measurable W)
    (hV : Measurable V) (hWV : IndepFun W V P)
    (hQlaw : ∀ i k, P {ω | propose i (W ω) = k} = Q i k)
    (hVlaw : rvDistribution P V = volume.restrict (Ico 0 1)) (i j : S) :
    P {ω | simMetropolisStep π i (propose i (W ω)) (V ω) = j} = simMetropolisMatrix Q π i j := by
  set f : Ω → S := fun ω => simMetropolisStep π i (propose i (W ω)) (V ω) with hf
  have hfm : Measurable f := by
    simp only [hf, simMetropolisStep]
    exact Measurable.ite (measurableSet_lt (hV.mul_const _)
      ((measurable_of_countable π).comp ((hprop i).comp hW))) ((hprop i).comp hW)
      measurable_const
  have hoff : ∀ k, k ≠ i → P (f ⁻¹' {k}) = Q i k * ENNReal.ofReal (min 1 (π k / π i)) := by
    intro k hk
    have e : f ⁻¹' {k} = W ⁻¹' (propose i ⁻¹' {k}) ∩ V ⁻¹' Iio (π k / π i) := by
      ext ω
      simp only [hf, simMetropolisStep, mem_preimage, mem_singleton_iff, mem_inter_iff, mem_Iio]
      rw [lt_div_iff₀ (hπ0 i)]
      split_ifs with h
      · constructor
        · intro hk'
          refine ⟨hk', ?_⟩
          rw [← hk']
          exact h
        · exact fun h' => h'.1
      · constructor
        · intro hk'
          exact absurd hk'.symm hk
        · rintro ⟨hk', h'⟩
          rw [← hk'] at h'
          exact absurd h' h
    have hV' : P (V ⁻¹' Iio (π k / π i)) = ENNReal.ofReal (min 1 (π k / π i)) := by
      rw [← Measure.map_apply hV measurableSet_Iio]
      change rvDistribution P V (Iio _) = _
      rw [hVlaw, Measure.restrict_apply measurableSet_Iio]
      have ha : 0 < π k / π i := div_pos (hπ0 k) (hπ0 i)
      have e2 : Iio (π k / π i) ∩ Ico 0 1 = Ico 0 (min 1 (π k / π i)) := by
        ext x
        simp only [mem_inter_iff, mem_Iio, mem_Ico, lt_min_iff]
        tauto
      rw [e2, Real.volume_Ico, sub_zero]
    rw [e, hWV.measure_inter_preimage_eq_mul _ _ ((hprop i) (measurableSet_singleton k))
      measurableSet_Iio, hV']
    rw [← hQlaw i k]
    rfl
  change P (f ⁻¹' {j}) = _
  by_cases hji : j = i
  · subst hji
    have h1 := sum_measure_preimage_singleton (μ := P) Finset.univ
      (fun k _ => hfm (measurableSet_singleton k))
    rw [Finset.coe_univ, preimage_univ, measure_univ,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sum_congr rfl fun k hk => hoff k (Finset.ne_of_mem_erase hk)] at h1
    rw [simMetropolisMatrix_self]
    exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
      (le_add_self.trans_eq h1)) h1
  · rw [simMetropolisMatrix_of_ne Q π hji]
    exact hoff j hji

/-- **Theorem (the Metropolis chain has the stationary law π).** The path of the Metropolis
algorithm is a Markov chain with the transition matrix `P(i, j) = Q(i, j) min(1, π(j) / π(i))`
for `j ≠ i` and `P(i, i) = 1 - ∑_{j ≠ i} P(i, j)`. The law `π` satisfies detailed balance for
`P`, so it is stationary. If `Q` is irreducible, then `P` is irreducible, and the averages along
the path converge to the means under `π`. If moreover `P(i, i) > 0` for some `i`, then the law
of `xₙ` converges to `π`.

In Lean: `S` is finite and `π(i) > 0` with `∑ π(i) = 1`. The draws `(W t, V t)` of the steps
are independent, `W t` and `V t` are independent, the proposal `propose i (W t)` has the law
`Q(i, ·)`, and `V t` is uniform on `[0, 1)`. The averages are those of the ergodic theorem of
Chapter 12 in its weaker form: the Cesàro means of `E[f(X_t)]` tend to `∑ π(i) f(i)`. That form
needs an aperiodic chain, so it is stated under the hypothesis `P(i, i) > 0` for some `i`.

Partial: That the averages along the path converge with probability `1` to the means under `π`, for
each irreducible `Q`, is left out. -/
@[book "thm:metropolis-stationary"]
theorem sim_metropolis_stationary {S γ : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace γ] (P : Measure Ω) [IsProbabilityMeasure P]
    {Q : S → S → ℝ≥0∞} (hQ : McTransition Q) (hsym : ∀ i j, Q i j = Q j i) {π : S → ℝ}
    (hπ0 : ∀ i, 0 < π i) (hπ1 : ∑ i, π i = 1) {propose : S → γ → S}
    (hprop : ∀ i, Measurable (propose i)) {W : ℕ → Ω → γ} {V : ℕ → Ω → ℝ}
    (hW : ∀ t, Measurable (W t)) (hV : ∀ t, Measurable (V t))
    (hind : iIndepFun (fun t ω => (W t ω, V t ω)) P) (hWV : ∀ t, IndepFun (W t) (V t) P)
    (hQlaw : ∀ t i k, P {ω | propose i (W t ω) = k} = Q i k)
    (hVlaw : ∀ t, rvDistribution P (V t) = volume.restrict (Ico 0 1)) (x₀ : S) :
    McChain P (simMetropolisPath π propose x₀ W V) (mcDelta x₀) (simMetropolisMatrix Q π) ∧
      McTransition (simMetropolisMatrix Q π) ∧
      McDetailedBalance (simMetropolisMatrix Q π) (fun i => ENNReal.ofReal (π i)) ∧
      McStationary (simMetropolisMatrix Q π) (fun i => ENNReal.ofReal (π i)) ∧
      (McIrreducible Q → McIrreducible (simMetropolisMatrix Q π)) ∧
      (McIrreducible Q → (∃ i, simMetropolisMatrix Q π i i ≠ 0) →
        (∀ f : S → ℝ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          ∑ i, P.real {ω | simMetropolisPath π propose x₀ W V t ω = i} * f i) atTop
            (𝓝 (∑ i, π i * f i))) ∧
        ∀ j, Tendsto (fun n => P {ω | simMetropolisPath π propose x₀ W V n ω = j}) atTop
          (𝓝 (ENNReal.ofReal (π j)))) := by
  set T := simMetropolisMatrix Q π with hTdef
  have hQfin : ∀ i, ∑ k, Q i k = 1 := fun i => by
    have h := hQ i
    rwa [tsum_fintype] at h
  have hTt : McTransition T := by
    intro i
    rw [tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hle : ∑ k ∈ Finset.univ.erase i, Q i k * ENNReal.ofReal (min 1 (π k / π i)) ≤ 1 :=
      calc _ ≤ ∑ k ∈ Finset.univ.erase i, Q i k := Finset.sum_le_sum fun k _ =>
            mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (min_le_left _ _))
        _ ≤ ∑ k, Q i k := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
        _ = 1 := hQfin i
    rw [Finset.sum_congr rfl fun k hk =>
      simMetropolisMatrix_of_ne Q π (Finset.ne_of_mem_erase hk)]
    change simMetropolisMatrix Q π i i + _ = 1
    rw [simMetropolisMatrix_self]
    exact tsub_add_cancel_of_le hle
  have hdb : McDetailedBalance T (fun i => ENNReal.ofReal (π i)) := by
    intro i j
    by_cases hij : j = i
    · subst hij
      rfl
    · have key : ∀ a b : S, π a * min 1 (π b / π a) = min (π a) (π b) := fun a b => by
        have := (hπ0 a).ne'
        rw [mul_min_of_nonneg _ _ (hπ0 a).le, mul_one]
        congr 1
        field_simp
      simp only [hTdef]
      rw [simMetropolisMatrix_of_ne Q π hij, simMetropolisMatrix_of_ne Q π (Ne.symm hij),
        hsym i j, mul_left_comm, mul_left_comm (ENNReal.ofReal (π j)),
        ← ENNReal.ofReal_mul (hπ0 i).le, ← ENNReal.ofReal_mul (hπ0 j).le, key, key, min_comm]
  have hπsum : ∑' i, ENNReal.ofReal (π i) = 1 := by
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun i _ => (hπ0 i).le, hπ1,
      ENNReal.ofReal_one]
  have hstat : McStationary T (fun i => ENNReal.ofReal (π i)) := ⟨hπsum, fun j => by
    calc ∑' i, ENNReal.ofReal (π i) * T i j = ∑' i, ENNReal.ofReal (π j) * T j i :=
          tsum_congr fun i => hdb i j
      _ = ENNReal.ofReal (π j) := by rw [ENNReal.tsum_mul_left, hTt j, mul_one]⟩
  have hD : ∀ t, Measurable fun ω => (W t ω, V t ω) := fun t => (hW t).prodMk (hV t)
  have hF : ∀ i, Measurable fun d : γ × ℝ => simMetropolisStep π i (propose i d.1) d.2 := by
    intro i
    simp only [simMetropolisStep]
    exact Measurable.ite (measurableSet_lt (measurable_snd.mul_const _)
      ((measurable_of_countable π).comp ((hprop i).comp measurable_fst)))
      ((hprop i).comp measurable_fst) measurable_const
  have hchain : McChain P (simMetropolisPath π propose x₀ W V) (mcDelta x₀) T :=
    sim_drivenPath_chain P hF x₀ hD hind fun t i j =>
      sim_metropolis_step_law P hπ0 hprop (hW (t + 1)) (hV (t + 1)) (hWV (t + 1))
        (hQlaw (t + 1)) (hVlaw (t + 1)) i j
  have hpos : ∀ i j, j ≠ i → Q i j ≠ 0 → T i j ≠ 0 := by
    intro i j hij hq
    rw [hTdef, simMetropolisMatrix_of_ne Q π hij]
    exact mul_ne_zero hq (ENNReal.ofReal_pos.2 (lt_min one_pos (div_pos (hπ0 j) (hπ0 i)))).ne'
  have hacc : ∀ n i j, 0 < mcPow Q n i j → McAccessible T i j := by
    intro n
    induction n with
    | zero =>
      intro i j h
      rw [mcPow_zero] at h
      by_cases hij : i = j
      · rw [hij]
        exact McAccessible.refl T j
      · simp [hij] at h
    | succ n ih =>
      intro i j h
      rw [mcPow_succ] at h
      obtain ⟨k, hk⟩ : ∃ k, mcPow Q n i k * Q k j ≠ 0 := by
        by_contra hne
        simp only [not_exists, not_not] at hne
        simp [hne] at h
      obtain ⟨hk1, hk2⟩ := mul_ne_zero_iff.1 hk
      by_cases hkj : j = k
      · rw [hkj]
        exact ih i k (pos_iff_ne_zero.2 hk1)
      · exact (ih i k (pos_iff_ne_zero.2 hk1)).trans
          ⟨1, by rw [mcPow_one]; exact pos_iff_ne_zero.2 (hpos k j hkj hk2)⟩
  have hirrT : McIrreducible Q → McIrreducible T := fun hQi i j => by
    obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := hQi i j
    exact ⟨hacc n i j hn, hacc m j i hm⟩
  refine ⟨hchain, hTt, hdb, hstat, hirrT, fun hQi hii => ?_⟩
  have hirr := hirrT hQi
  have hap : McAperiodic T := by
    obtain ⟨i, hi⟩ := hii
    intro j
    have h1 : mcPeriod T i = 1 := Nat.dvd_one.1 (Nat.setGcd_dvd_of_mem
      ⟨le_rfl, by rw [mcPow_one]; exact pos_iff_ne_zero.2 hi⟩)
    rw [(mc_period_class T).2 hirr j i, h1]
  refine ⟨fun f => ?_, fun j => ?_⟩
  · have e : ∀ i, (ENNReal.ofReal (π i)).toReal = π i := fun i =>
      ENNReal.toReal_ofReal (hπ0 i).le
    simpa only [e] using (mc_ergodic hTt hirr hap hstat hchain f).1
  · refine ((mc_convergence hTt hirr hap hstat).2 x₀ j).congr fun n => ?_
    rw [hchain.law n j, tsum_mcDelta_mul]

end Metropolis

/-! ## The Kolmogorov-Smirnov distance -/

section KS

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The empirical distribution function `F_n(x) = #{k : x_k ≤ x} / n` of a sample
`x_1, …, x_n`. -/
noncomputable def simEcdf {n : ℕ} (x : Fin n → ℝ) (y : ℝ) : ℝ :=
  ((Finset.univ.filter fun k => x k ≤ y).card : ℝ) / n

/-- The distance `D_n = sup_x |F_n(x) - F(x)|` of a sample from a distribution function `F`. -/
noncomputable def simKsDistance {n : ℕ} (F : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ⨆ y, |simEcdf x y - F y|

/-- The distance `sup_{0 ≤ t ≤ 1} |G_n(t) - t|` of a sample from the uniform law on `(0, 1)`. -/
noncomputable def simKsUniform {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  ⨆ t : Icc (0 : ℝ) 1, |simEcdf u t - t|

theorem simEcdf_eq_sum {n : ℕ} (x : Fin n → ℝ) (y : ℝ) :
    simEcdf x y = (∑ k, if x k ≤ y then (1 : ℝ) else 0) / n := by
  rw [simEcdf, Finset.natCast_card_filter]

theorem simEcdf_nonneg {n : ℕ} (x : Fin n → ℝ) (y : ℝ) : 0 ≤ simEcdf x y :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem simEcdf_le_one {n : ℕ} (x : Fin n → ℝ) (y : ℝ) : simEcdf x y ≤ 1 := by
  rw [simEcdf]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

theorem sim_abs_ecdf_sub_le {n : ℕ} (x : Fin n → ℝ) {y t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |simEcdf x y - t| ≤ 1 :=
  abs_sub_le_iff.2 ⟨by linarith [simEcdf_le_one x y], by linarith [simEcdf_nonneg x y]⟩

/-- For a continuous `F` with values in `[0, 1]`, the distance `D_n` is a measurable function of
the sample: it is the supremum over the rational points. -/
theorem sim_ksDistance_measurable {n : ℕ} {F : ℝ → ℝ} (hF0 : ∀ y, 0 ≤ F y)
    (hF1 : ∀ y, F y ≤ 1) (hF : Continuous F) : Measurable (simKsDistance (n := n) F) := by
  have hq : simKsDistance (n := n) F = fun x => ⨆ q : ℚ, |simEcdf x q - F q| := by
    funext x
    have hB : BddAbove (range fun y => |simEcdf x y - F y|) :=
      ⟨1, by rintro _ ⟨y, rfl⟩; exact sim_abs_ecdf_sub_le x (hF0 y) (hF1 y)⟩
    have hBq : BddAbove (range fun q : ℚ => |simEcdf x q - F q|) :=
      ⟨1, by rintro _ ⟨q, rfl⟩; exact sim_abs_ecdf_sub_le x (hF0 q) (hF1 q)⟩
    refine le_antisymm (ciSup_le fun y => ?_) (ciSup_le fun q => le_ciSup hB (q : ℝ))
    have hev : ∀ᶠ z in 𝓝[>] y, simEcdf x z = simEcdf x y := by
      have h : ∀ᶠ z in 𝓝[>] y, ∀ k, (x k ≤ z ↔ x k ≤ y) := by
        rw [Filter.eventually_all]
        intro k
        by_cases hk : x k ≤ y
        · exact eventually_nhdsWithin_of_forall fun z hz =>
            ⟨fun _ => hk, fun _ => hk.trans (le_of_lt hz)⟩
        · have h' : ∀ᶠ z in 𝓝[>] y, z < x k :=
            nhdsWithin_le_nhds (gt_mem_nhds (not_le.1 hk))
          exact h'.mono fun z hz => ⟨fun h => absurd (h.trans_lt hz) (lt_irrefl _),
            fun h => absurd h hk⟩
      exact h.mono fun z hz => by rw [simEcdf, simEcdf, Finset.filter_congr fun k _ => hz k]
    have ht : Tendsto (fun z => |simEcdf x z - F z|) (𝓝[>] y) (𝓝 |simEcdf x y - F y|) := by
      have h1 : Tendsto (fun z => |simEcdf x y - F z|) (𝓝[>] y) (𝓝 |simEcdf x y - F y|) :=
        ((continuous_const.sub hF).abs.tendsto y).mono_left nhdsWithin_le_nhds
      exact h1.congr' (hev.mono fun z hz => by change _ = |simEcdf x z - F z|; rw [hz])
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (ht.eventually (lt_mem_nhds hlt))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (mem_Ioi.1 hb)
    exact absurd (le_ciSup hBq q) (not_le.2 (hsub ⟨hq1, hq2⟩))
  rw [hq]
  refine Measurable.iSup fun q => ?_
  have he : (fun x : Fin n → ℝ => simEcdf x q) =
      fun x => (∑ k, if x k ≤ (q : ℝ) then (1 : ℝ) else 0) / n :=
        funext fun x => simEcdf_eq_sum x q
  have hm : Measurable fun x : Fin n → ℝ => simEcdf x q := by
    rw [he]
    refine (Finset.measurable_sum _ fun k _ => ?_).div_const _
    exact Measurable.ite (measurableSet_le (measurable_pi_apply k) measurable_const)
      measurable_const measurable_const
  exact continuous_abs.measurable.comp (hm.sub_const _)

/-- For a sample `u` in `(0, 1)`, the distance of the sample `F⁻¹(u_k)` from `F` is the distance
of `u` from the uniform law: `F_n(x) = G_n(F(x))`. -/
theorem sim_ksDistance_quantile {n : ℕ} (hn : 0 < n) {F : ℝ → ℝ} (hFc : RvCdfLike F)
    (hF : Continuous F) {u : Fin n → ℝ} (hu : ∀ k, u k ∈ Ioo 0 1) :
    simKsDistance F (fun k => rvQuantile F (u k)) = simKsUniform u := by
  have he : ∀ y, simEcdf (fun k => rvQuantile F (u k)) y = simEcdf u (F y) := fun y => by
    rw [simEcdf, simEcdf, Finset.filter_congr fun k _ => rvQuantile_le_iff hFc (hu k) y]
  have hB1 : BddAbove (range fun y => |simEcdf u (F y) - F y|) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; exact sim_abs_ecdf_sub_le u (hFc.nonneg y) (hFc.le_one y)⟩
  have hB2 : BddAbove (range fun t : Icc (0 : ℝ) 1 => |simEcdf u t - t|) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact sim_abs_ecdf_sub_le u t.2.1 t.2.2⟩
  unfold simKsDistance simKsUniform
  simp only [he]
  have h0 : 0 ≤ ⨆ y, |simEcdf u (F y) - F y| := le_ciSup_of_le hB1 0 (abs_nonneg _)
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  refine le_antisymm (ciSup_le fun y => le_ciSup_of_le hB2 ⟨F y, hFc.nonneg y, hFc.le_one y⟩
    le_rfl) (ciSup_le fun t => ?_)
  obtain ⟨t, ht0, ht1⟩ := t
  rcases ht0.eq_or_lt with h | h
  · subst h
    have e : simEcdf u 0 = 0 := by
      rw [simEcdf, Finset.filter_false_of_mem fun k _ => not_le.2 (hu k).1]
      simp
    change |simEcdf u 0 - 0| ≤ _
    rw [e, sub_zero, abs_zero]
    exact h0
  rcases ht1.eq_or_lt with h' | h'
  · subst h'
    have e : simEcdf u 1 = 1 := by
      rw [simEcdf, Finset.filter_true_of_mem fun k _ => (hu k).2.le, Finset.card_fin,
        div_self (by exact_mod_cast hn.ne')]
    change |simEcdf u 1 - 1| ≤ _
    rw [e, sub_self, abs_zero]
    exact h0
  obtain ⟨y, rfl⟩ := mem_range_of_exists_le_of_exists_ge hF
    (((hFc.2.2.1).eventually (gt_mem_nhds h)).exists.imp fun _ hx => hx.le)
    (((hFc.2.2.2).eventually (lt_mem_nhds h')).exists.imp fun _ hx => hx.le)
  exact le_ciSup hB1 y

/-- **Proposition (The law of the distance does not depend on F).** Let `X_1, …, X_n` be
independent with a continuous distribution function `F`. Then the law of `D_n` is the same for
all such `F`: it is the law of `sup_{0 ≤ t ≤ 1} |G_n(t) - t|`, where `G_n` is the empirical
distribution function of `n` independent uniform variables on `(0, 1)`.

In Lean: `n ≥ 1`, and the uniform variables `U_1, …, U_n` may live on another probability
space. -/
@[book "prop:sim-ks-free"]
theorem sim_ks_free (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P) {F : ℝ → ℝ}
    (hlaw : ∀ k, rvCdf P (X k) = F) (hF : Continuous F)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {U : Fin n → Ω' → ℝ} (hU : ∀ k, Measurable (U k)) (hUind : iIndepFun U P')
    (hUlaw : ∀ k, rvDistribution P' (U k) = volume.restrict (Ioo 0 1)) :
    rvDistribution P (fun ω => simKsDistance F fun k => X k ω) =
      rvDistribution P' (fun ω => simKsUniform fun k => U k ω) := by
  have hFc : RvCdfLike F := hlaw ⟨0, hn⟩ ▸ rvCdf_cdfLike P (hX _)
  have hQm : Measurable (rvQuantile F) := rvQuantile_measurable hFc
  have hD : Measurable (simKsDistance (n := n) F) :=
    sim_ksDistance_measurable hFc.nonneg hFc.le_one hF
  have hXv : Measurable fun ω k => X k ω := measurable_pi_iff.2 hX
  have hYv : Measurable fun ω k => rvQuantile F (U k ω) :=
    measurable_pi_iff.2 fun k => hQm.comp (hU k)
  have hlawX : P.map (fun ω k => X k ω) = Measure.pi fun k => P.map (X k) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun k => (hX k).aemeasurable).1 hind
  have hlawY : P'.map (fun ω k => rvQuantile F (U k ω)) =
      Measure.pi fun k => P'.map (fun ω => rvQuantile F (U k ω)) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun k => (hQm.comp (hU k)).aemeasurable).1
      (hUind.comp (fun _ => rvQuantile F) fun _ => hQm)
  have hk : ∀ k, P.map (X k) = P'.map (fun ω => rvQuantile F (U k ω)) := fun k => by
    have h2 := (rv_quantile_transform P' hFc (hU k) (hUlaw k)).2
    ext B hB
    rw [Measure.map_apply (hX k) hB,
      Measure.map_apply (f := fun ω => rvQuantile F (U k ω)) (hQm.comp (hU k)) hB]
    exact rv_cdf_determines_distribution P P' (Y := fun ω => rvQuantile F (U k ω)) (hX k)
      (hQm.comp (hU k)) (fun x => by rw [hlaw k, h2]) B hB
  have hae : ∀ᵐ ω ∂P', ∀ k, U k ω ∈ Ioo 0 1 := by
    rw [ae_all_iff]
    intro k
    have h : ∀ᵐ x ∂(P'.map (U k)), x ∈ Ioo (0 : ℝ) 1 := by
      have h' := hUlaw k
      rw [rvDistribution] at h'
      rw [h']
      exact ae_restrict_mem measurableSet_Ioo
    exact ae_of_ae_map (hU k).aemeasurable h
  have hKD : (fun ω => simKsUniform fun k => U k ω) =ᵐ[P']
      fun ω => simKsDistance F fun k => rvQuantile F (U k ω) :=
    hae.mono fun ω hω => (sim_ksDistance_quantile hn hFc hF hω).symm
  rw [rvDistribution, rvDistribution, Measure.map_congr hKD]
  change P.map (simKsDistance F ∘ fun ω k => X k ω) =
    P'.map (simKsDistance F ∘ fun ω k => rvQuantile F (U k ω))
  rw [← Measure.map_map hD hXv, ← Measure.map_map hD hYv, hlawX, hlawY]
  simp only [hk]

end KS

/-! ## Rejection sampling -/

section Rejection

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Definition (Rejection sampler).** Let `f ≤ M g`. The rejection sampler for `f` with the
proposal `g` repeats these steps: draw `Y` with the density `g` and `V` uniform on `[0, 1]`,
independent of `Y` and of all earlier draws. If `V M g(Y) ≤ f(Y)`, the sampler accepts and
returns `X = Y`. Otherwise it rejects and starts again. Its cost `N` is the number of rounds up
to the first acceptance.

In Lean: the draws of the round `k = 1, 2, …` are `Y k` and `V k`. The cost is the first `k ≥ 1`
whose round accepts, and it is `0` if no round accepts. -/
@[book "def:rejection-sampler"]
noncomputable def simRejectCost (f g : ℝ → ℝ) (M : ℝ) (Y V : ℕ → Ω → ℝ) (ω : Ω) : ℕ :=
  sInf {k | 1 ≤ k ∧ V k ω * M * g (Y k ω) ≤ f (Y k ω)}

/-- The output `X = Y_N` of the rejection sampler. -/
@[book "def:rejection-sampler"]
noncomputable def simRejectOutput (f g : ℝ → ℝ) (M : ℝ) (Y V : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  Y (simRejectCost f g M Y V ω) ω

/-- **Algorithm (Rejection sampling).** Input: the target density `f`, a proposal density `g`
with a sampler, and `M` with `f ≤ M g`. Output: one sample of `f`, and the number of rounds.
1. For `k = 1, 2, …`:
2. Draw `Y` from `g` and `V` uniform on `[0, 1)`.
3. If `V M g(Y) ≤ f(Y)`, return `Y` and `k`.

In Lean: the draws `(Y, V)` of the rounds are the list `ds`; the result is `none` if no round
accepts. -/
@[book "alg:rejection"]
def simRejection {K : Type*} [Mul K] [LinearOrder K] (f g : K → K) (M : K) :
    List (K × K) → Option (K × ℕ)
  | [] => none
  | (y, v) :: ds =>
    if v * M * g y ≤ f y then some (y, 1) else (simRejection f g M ds).map fun r => (r.1, r.2 + 1)

theorem sim_sInf_eq_zero_iff {p : ℕ → Prop} :
    sInf {j | 1 ≤ j ∧ p j} = 0 ↔ ∀ j, 1 ≤ j → ¬ p j := by
  rw [Nat.sInf_eq_zero]
  constructor
  · rintro (⟨h, -⟩ | h) j hj hp
    · exact absurd h (by norm_num)
    · exact (eq_empty_iff_forall_notMem.1 h j) ⟨hj, hp⟩
  · intro h
    exact Or.inr (eq_empty_iff_forall_notMem.2 fun j hj => h j hj.1 hj.2)

theorem sim_sInf_eq_succ_iff {p : ℕ → Prop} (m : ℕ) :
    sInf {j | 1 ≤ j ∧ p j} = m + 1 ↔ p (m + 1) ∧ ∀ j, 1 ≤ j → j < m + 1 → ¬ p j := by
  constructor
  · intro h
    have hne : {j | 1 ≤ j ∧ p j}.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, Nat.sInf_empty] at h
      exact absurd h (by omega)
    have hm := Nat.sInf_mem hne
    rw [h] at hm
    refine ⟨hm.2, fun j hj hjm hp => ?_⟩
    exact absurd (h ▸ Nat.sInf_le ⟨hj, hp⟩ : m + 1 ≤ j) (by omega)
  · rintro ⟨hp, hlt⟩
    refine le_antisymm (Nat.sInf_le ⟨by omega, hp⟩) (le_csInf ⟨m + 1, by omega, hp⟩ ?_)
    rintro j ⟨hj, hpj⟩
    by_contra hjm
    exact hlt j hj (by omega) hpj

/-- **Theorem (Rejection sampling is correct).** Let `f ≤ M g`, and run the rejection sampler.
Then:
1. Each round accepts with the probability `1 / M`, and `N` is geometric with the parameter
   `1 / M`. So `E[N] = M`.
2. The output `X` has the density `f`.
3. `X` and `N` are independent.

In Lean: `f` and `g` are measurable functions `≥ 0` with integral `1`. The draw `Y k` has the law
with the density `g`, `V k` has the uniform law on `[0, 1]`, `Y k` and `V k` are independent,
and the pairs `(Y k, V k)` are independent. -/
@[book "thm:rejection-correct"]
theorem sim_rejection_correct (P : Measure Ω) [IsProbabilityMeasure P] {f g : ℝ → ℝ} {M : ℝ}
    (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫⁻ x, ENNReal.ofReal (f x) = 1)
    (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∫⁻ x, ENNReal.ofReal (g x) = 1)
    (henv : ∀ x, f x ≤ M * g x) {Y V : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k))
    (hV : ∀ k, Measurable (V k))
    (hYlaw : ∀ k, rvDistribution P (Y k) = volume.withDensity fun y => ENNReal.ofReal (g y))
    (hVlaw : ∀ k, rvDistribution P (V k) = volume.restrict (Icc 0 1))
    (hYV : ∀ k, IndepFun (Y k) (V k) P) (hind : iIndepFun (fun k ω => (Y k ω, V k ω)) P) :
    ((∀ k, P.real {ω | V k ω * M * g (Y k ω) ≤ f (Y k ω)} = 1 / M) ∧
      DlGeometric P (simRejectCost f g M Y V) (1 / M) ∧
      ∫ ω, (simRejectCost f g M Y V ω : ℝ) ∂P = M) ∧
    RvIsDensity P (simRejectOutput f g M Y V) f ∧
    IndepFun (simRejectCost f g M Y V) (simRejectOutput f g M Y V) P := by
  set N := simRejectCost f g M Y V with hNdef
  set X := simRejectOutput f g M Y V with hXdef
  set D : ℕ → Ω → ℝ × ℝ := fun k ω => (Y k ω, V k ω) with hDdef
  have hDm : ∀ k, Measurable (D k) := fun k => (hY k).prodMk (hV k)
  -- `M ≥ 1`
  have hM1 : 1 ≤ M := by
    have h : ∫⁻ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal M := by
      calc ∫⁻ x, ENNReal.ofReal (f x) ≤ ∫⁻ x, ENNReal.ofReal M * ENNReal.ofReal (g x) :=
            lintegral_mono fun x => by
              rw [← ENNReal.ofReal_mul' (hg0 x)]
              exact ENNReal.ofReal_le_ofReal (henv x)
        _ = ENNReal.ofReal M := by rw [lintegral_const_mul _ hgm.ennreal_ofReal, hg1, mul_one]
    rw [hf1] at h
    exact ENNReal.one_le_ofReal.1 h
  have hM : 0 < M := by linarith
  set a : ℝ≥0∞ := (ENNReal.ofReal M)⁻¹ with ha
  have ha1 : a ≤ 1 := ENNReal.inv_le_one.2 (ENNReal.one_le_ofReal.2 hM1)
  have ha0 : a ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have hatop : a ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hM).ne'
  -- The sets of one round
  set R : Set (ℝ × ℝ) := {d | d.2 * M * g d.1 ≤ f d.1} with hR
  have hRm : MeasurableSet R :=
    measurableSet_le ((measurable_snd.mul_const M).mul (hgm.comp measurable_fst))
      (hfm.comp measurable_fst)
  have hround : ∀ j (A : Set ℝ), MeasurableSet A →
      P (D j ⁻¹' ({d : ℝ × ℝ | d.1 ∈ A} ∩ R)) = a * ∫⁻ y in A, ENNReal.ofReal (f y) := by
    intro j A hA
    have hS : MeasurableSet ({d : ℝ × ℝ | d.1 ∈ A} ∩ R) := (measurable_fst hA).inter hRm
    have hYl : P.map (Y j) = volume.withDensity fun y => ENNReal.ofReal (g y) := hYlaw j
    have hVl : P.map (V j) = volume.restrict (Icc 0 1) := hVlaw j
    rw [← Measure.map_apply (hDm j) hS, (indepFun_iff_map_prod_eq_prod_map_map
      (hY j).aemeasurable (hV j).aemeasurable).1 (hYV j), Measure.prod_apply hS, hYl, hVl,
      lintegral_withDensity_eq_lintegral_mul _ hgm.ennreal_ofReal
        (measurable_measure_prodMk_left hS), ← lintegral_const_mul _ hfm.ennreal_ofReal,
      ← lintegral_indicator hA]
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      have hsl : Prod.mk y ⁻¹' ({d : ℝ × ℝ | d.1 ∈ A} ∩ R) = {v | v * M * g y ≤ f y} := by
        ext v
        simp [hR, hy]
      rw [hsl]
      by_cases hgy : g y = 0
      · have hfy : f y = 0 := le_antisymm (by simpa [hgy] using henv y) (hf0 y)
        simp [hgy, hfy]
      · have hgp : 0 < g y := lt_of_le_of_ne (hg0 y) (Ne.symm hgy)
        have hMg : 0 < M * g y := mul_pos hM hgp
        set c := f y / (M * g y) with hc
        have hc0 : 0 ≤ c := div_nonneg (hf0 y) hMg.le
        have hc1 : c ≤ 1 := (div_le_one hMg).2 (henv y)
        have e1 : {v : ℝ | v * M * g y ≤ f y} = Iic c := by
          ext v
          simp only [mem_ofPred_eq, mem_Iic, hc, le_div_iff₀ hMg, mul_assoc]
        have e2 : Iic c ∩ Icc 0 1 = Icc 0 c := by
          ext v
          simp only [mem_inter_iff, mem_Iic, mem_Icc]
          constructor
          · rintro ⟨h1, h2, -⟩
            exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h2, h1, h2.trans hc1⟩
        rw [e1, Measure.restrict_apply measurableSet_Iic, e2, Real.volume_Icc, sub_zero,
          ← ENNReal.ofReal_mul (hg0 y), ha, ← ENNReal.ofReal_inv_of_pos hM,
          ← ENNReal.ofReal_mul (inv_nonneg.2 hM.le)]
        congr 1
        rw [hc]
        field_simp
    · rw [indicator_of_notMem hy]
      have hsl : Prod.mk y ⁻¹' ({d : ℝ × ℝ | d.1 ∈ A} ∩ R) = ∅ := by
        ext v
        simp [hy]
      rw [hsl, measure_empty, mul_zero]
  have hacc : ∀ j, P (D j ⁻¹' R) = a := fun j => by
    have h := hround j univ MeasurableSet.univ
    simp only [mem_univ, ofPred_true, univ_inter, Measure.restrict_univ, hf1, mul_one] at h
    exact h
  have hrej : ∀ j, P (D j ⁻¹' Rᶜ) = 1 - a := fun j => by
    rw [preimage_compl, prob_compl_eq_one_sub (hDm j hRm), hacc]
  -- The events `N = k`
  have hN0 : ∀ ω, N ω = 0 ↔ ∀ j, 1 ≤ j → D j ω ∉ R := fun ω => sim_sInf_eq_zero_iff
  have hNs : ∀ m ω, N ω = m + 1 ↔ D (m + 1) ω ∈ R ∧ ∀ j, 1 ≤ j → j < m + 1 → D j ω ∉ R :=
    fun m ω => sim_sInf_eq_succ_iff m
  set Z : ℕ → Set ℝ → ℕ → Set (ℝ × ℝ) := fun m A j =>
    if j = m + 1 then {d : ℝ × ℝ | d.1 ∈ A} ∩ R else Rᶜ with hZ
  have hZm : ∀ m A, MeasurableSet A → ∀ j, MeasurableSet (Z m A j) := fun m A hA j => by
    simp only [hZ]
    split_ifs
    · exact (measurable_fst hA).inter hRm
    · exact hRm.compl
  have hEset : ∀ m (A : Set ℝ), N ⁻¹' {m + 1} ∩ X ⁻¹' A =
      ⋂ j ∈ Finset.Ico 1 (m + 2), D j ⁻¹' Z m A j := by
    intro m A
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iInter, Finset.mem_Ico, hZ]
    rw [hNs]
    constructor
    · rintro ⟨⟨hm, hlt⟩, hA⟩ j ⟨hj1, hj2⟩
      split_ifs with hjm
      · subst hjm
        have hXω : X ω = Y (m + 1) ω := by
          simp only [hXdef, simRejectOutput]
          rw [← hNdef, (hNs m ω).2 ⟨hm, hlt⟩]
        exact ⟨show Y (m + 1) ω ∈ A by rw [← hXω]; exact hA, hm⟩
      · exact hlt j hj1 (by omega)
    · intro h
      have hm := h (m + 1) ⟨by omega, by omega⟩
      simp only [↓reduceIte] at hm
      have hlt : ∀ j, 1 ≤ j → j < m + 1 → D j ω ∉ R := fun j hj1 hj2 => by
        have := h j ⟨hj1, by omega⟩
        simpa only [show j ≠ m + 1 by omega, ↓reduceIte, mem_compl_iff] using this
      refine ⟨⟨hm.2, hlt⟩, ?_⟩
      have hXω : X ω = Y (m + 1) ω := by
        simp only [hXdef, simRejectOutput]
        rw [← hNdef, (hNs m ω).2 ⟨hm.2, hlt⟩]
      rw [hXω]
      exact hm.1
  have hE : ∀ m (A : Set ℝ), MeasurableSet A →
      P (N ⁻¹' {m + 1} ∩ X ⁻¹' A) = (1 - a) ^ m * (a * ∫⁻ y in A, ENNReal.ofReal (f y)) := by
    intro m A hA
    rw [hEset, hind.measure_inter_preimage_eq_mul _ fun j _ => hZm m A hA j,
      Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1)]
    have h1 : ∏ j ∈ Finset.Ico 1 (m + 1), P (D j ⁻¹' Z m A j) = (1 - a) ^ m := by
      rw [Finset.prod_congr rfl fun j hj => (show P (D j ⁻¹' Z m A j) = 1 - a by
        have hj' := Finset.mem_Ico.1 hj
        rw [show Z m A j = Rᶜ by simp only [hZ, show j ≠ m + 1 by omega, ↓reduceIte]]
        exact hrej j)]
      simp
    rw [h1]
    congr 1
    rw [show Z m A (m + 1) = {d : ℝ × ℝ | d.1 ∈ A} ∩ R by simp only [hZ, ↓reduceIte]]
    exact hround (m + 1) A hA
  -- Measurability
  have hNsm : ∀ k, MeasurableSet (N ⁻¹' {k}) := by
    intro k
    cases k with
    | zero =>
      have e : N ⁻¹' {0} = ⋂ j, {ω | 1 ≤ j → D j ω ∉ R} := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
        exact hN0 ω
      rw [e]
      refine MeasurableSet.iInter fun j => ?_
      by_cases hj : 1 ≤ j
      · simp only [hj, true_implies]
        exact hDm j hRm.compl
      · simp only [hj, false_implies, ofPred_true, MeasurableSet.univ]
    | succ m =>
      have h := hEset m univ
      rw [preimage_univ, inter_univ] at h
      rw [h]
      exact Finset.measurableSet_biInter _ fun j _ => hDm j (hZm m univ MeasurableSet.univ j)
  have hNm : Measurable N := measurable_to_countable' hNsm
  have hXpre : ∀ A, X ⁻¹' A = ⋃ k, N ⁻¹' {k} ∩ Y k ⁻¹' A := by
    intro A
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨N ω, rfl, h⟩, fun ⟨k, hk, h⟩ => by
      simp only [hXdef, simRejectOutput]; rw [← hNdef, hk]; exact h⟩
  have hXm : Measurable X := fun A hA => by
    rw [hXpre]
    exact MeasurableSet.iUnion fun k => (hNsm k).inter (hY k hA)
  -- Splitting along the values of `N`
  have hsplit : ∀ B, MeasurableSet B → P B = ∑' k, P (N ⁻¹' {k} ∩ B) := fun B hB => by
    have h := measure_iUnion (μ := P.restrict B) (f := fun k => N ⁻¹' {k})
      (fun i j hij => (disjoint_singleton.2 hij).preimage N) hNsm
    have hU : ⋃ k, N ⁻¹' {k} = univ := by
      ext ω
      simp
    rw [hU, Measure.restrict_apply_univ] at h
    rw [h]
    exact tsum_congr fun k => Measure.restrict_apply (hNsm k)
  have hgeo : ∑' m, (1 - a) ^ m * a = 1 := by
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top ha1, ENNReal.inv_mul_cancel ha0 hatop]
  have hNsucc : ∀ m, P (N ⁻¹' {m + 1}) = (1 - a) ^ m * a := fun m => by
    have h := hE m univ MeasurableSet.univ
    rw [preimage_univ, inter_univ, Measure.restrict_univ, hf1, mul_one] at h
    exact h
  have hNzero : P (N ⁻¹' {0}) = 0 := by
    have h := hsplit univ MeasurableSet.univ
    simp only [inter_univ, measure_univ] at h
    rw [tsum_eq_zero_add' CompleteLattice.summable] at h
    simp only [hNsucc, hgeo] at h
    have h' : P (N ⁻¹' {0}) + 1 = 0 + 1 := by rw [← h, zero_add]
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 h'
  have hXlaw : ∀ A, MeasurableSet A → P (X ⁻¹' A) = ∫⁻ y in A, ENNReal.ofReal (f y) := by
    intro A hA
    rw [hsplit _ (hXm hA), tsum_eq_zero_add' CompleteLattice.summable,
      measure_mono_null inter_subset_left hNzero, zero_add,
      show (∑' m, P (N ⁻¹' {m + 1} ∩ X ⁻¹' A)) =
        ∑' m, (1 - a) ^ m * (a * ∫⁻ y in A, ENNReal.ofReal (f y)) from
        tsum_congr fun m => hE m A hA]
    simp_rw [← mul_assoc]
    rw [ENNReal.tsum_mul_right, hgeo, one_mul]
  have hprod : ∀ k (t : Set ℝ), MeasurableSet t →
      P (N ⁻¹' {k} ∩ X ⁻¹' t) = P (N ⁻¹' {k}) * P (X ⁻¹' t) := by
    intro k t ht
    cases k with
    | zero =>
      rw [hNzero, zero_mul]
      exact measure_mono_null inter_subset_left hNzero
    | succ m => rw [hE m t ht, hNsucc, hXlaw t ht, mul_assoc]
  have hindep : IndepFun N X P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    rw [hsplit _ ((hNm hs).inter (hXm ht)), hsplit _ (hNm hs), ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    by_cases hk : k ∈ s
    · have e1 : N ⁻¹' {k} ∩ (N ⁻¹' s ∩ X ⁻¹' t) = N ⁻¹' {k} ∩ X ⁻¹' t := by
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
        constructor
        · rintro ⟨h1, -, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨h1, h1 ▸ hk, h3⟩
      have e2 : N ⁻¹' {k} ∩ N ⁻¹' s = N ⁻¹' {k} := inter_eq_left.2 fun ω h => by
        rw [mem_preimage, mem_singleton_iff] at h
        rw [mem_preimage, h]
        exact hk
      rw [e1, e2, hprod k t ht]
    · have e1 : N ⁻¹' {k} ∩ (N ⁻¹' s ∩ X ⁻¹' t) = ∅ :=
        eq_empty_iff_forall_notMem.2 fun ω ⟨h1, h2, _⟩ => hk (by
          rw [mem_preimage, mem_singleton_iff] at h1
          rw [mem_preimage, h1] at h2
          exact h2)
      have e2 : N ⁻¹' {k} ∩ N ⁻¹' s = ∅ :=
        eq_empty_iff_forall_notMem.2 fun ω ⟨h1, h2⟩ => hk (by
          rw [mem_preimage, mem_singleton_iff] at h1
          rw [mem_preimage, h1] at h2
          exact h2)
      rw [e1, e2, measure_empty, zero_mul]
  have hp0 : (0 : ℝ) < 1 / M := by positivity
  have hp1 : 1 / M ≤ 1 := (div_le_one hM).2 hM1
  have hatr : a.toReal = 1 / M := by
    rw [ha, ENNReal.toReal_inv, ENNReal.toReal_ofReal hM.le, one_div]
  have hgeom : DlGeometric P N (1 / M) := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e : {ω | N ω = m + 1} = N ⁻¹' {m + 1} := rfl
    rw [measureReal_def, e, hNsucc, dlGeometricPmf, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le ha1 ENNReal.one_ne_top, ENNReal.toReal_one, hatr,
      Nat.add_sub_cancel]
  refine ⟨⟨fun k => ?_, hgeom, ?_⟩, ?_, hindep⟩
  · have e : {ω | V k ω * M * g (Y k ω) ≤ f (Y k ω)} = D k ⁻¹' R := rfl
    rw [measureReal_def, e, hacc, hatr]
  · rw [hgeom.integral_eq hNm hp0 hp1, one_div_one_div]
  · refine (rvIsDensity_iff P hXm.aemeasurable hf0 hfm).2 ?_
    ext A hA
    rw [Measure.map_apply hXm hA, withDensity_apply _ hA, hXlaw A hA]

end Rejection

/-! ## The Box-Muller transform -/

section BoxMuller

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Algorithm (The Box-Muller transform).** Input: a source of uniform numbers. Output: two
independent standard normal samples.
1. Draw `U₁` uniform on `(0, 1]` and `U₂` uniform on `[0, 1)`.
2. Set `R = √(-2 ln U₁)` and `Θ = 2π U₂`.
3. Return `R cos Θ` and `R sin Θ`.

In Lean: the uniform numbers `u₁` and `u₂` are the input. -/
@[book "alg:box-muller"]
noncomputable def simBoxMuller (u₁ u₂ : ℝ) : ℝ × ℝ :=
  (√(-2 * Real.log u₁) * Real.cos (2 * Real.pi * u₂),
    √(-2 * Real.log u₁) * Real.sin (2 * Real.pi * u₂))

theorem simBoxMuller_measurable : Measurable fun p : ℝ × ℝ => simBoxMuller p.1 p.2 := by
  unfold simBoxMuller
  fun_prop

/-- The density of the pair of independent standard normal variables, in polar form. -/
theorem sim_gaussianPDF_mul_polar (r φ : ℝ) :
    gaussianPDF 0 1 (-(r * Real.cos φ)) * gaussianPDF 0 1 (-(r * Real.sin φ)) =
      ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  congr 2
  have hsc := Real.sin_sq_add_cos_sq φ
  linear_combination (-r ^ 2 / 2) * hsc

/-- The substitution `u = exp(-r² / 2)` maps `(0, ∞)` onto `(0, 1)`. -/
theorem sim_image_exp_neg_sq :
    (fun r : ℝ => Real.exp (-r ^ 2 / 2)) '' Ioi 0 = Ioo 0 1 := by
  ext u
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have : 0 < r ^ 2 := by positivity
    refine ⟨Real.exp_pos _, ?_⟩
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  · rintro ⟨h0, h1⟩
    have hl : Real.log u < 0 := Real.log_neg h0 h1
    refine ⟨√(-2 * Real.log u), Real.sqrt_pos.2 (by linarith), ?_⟩
    rw [Real.sq_sqrt (by linarith), show -(-2 * Real.log u) / 2 = Real.log u by ring,
      Real.exp_log h0]

/-- The substitution `u = (φ + π) / (2π)` maps `(-π, π)` onto `(0, 1)`. -/
theorem sim_image_angle :
    (fun φ : ℝ => (φ + Real.pi) / (2 * Real.pi)) '' Ioo (-Real.pi) Real.pi = Ioo 0 1 := by
  have hπ := Real.pi_pos
  ext u
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨φ, ⟨h1, h2⟩, rfl⟩
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨2 * Real.pi * u - Real.pi, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    field_simp
    ring

/-- The Box-Muller map in polar coordinates: for `r > 0`, it sends
`(exp(-r² / 2), (φ + π) / (2π))` to `(-r cos φ, -r sin φ)`. -/
theorem simBoxMuller_polar {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    simBoxMuller (Real.exp (-r ^ 2 / 2)) ((φ + Real.pi) / (2 * Real.pi)) =
      (-(r * Real.cos φ), -(r * Real.sin φ)) := by
  have hπ := Real.pi_pos
  have h1 : √(-2 * Real.log (Real.exp (-r ^ 2 / 2))) = r := by
    rw [Real.log_exp, show -2 * (-r ^ 2 / 2) = r ^ 2 by ring, Real.sqrt_sq hr.le]
  have h2 : 2 * Real.pi * ((φ + Real.pi) / (2 * Real.pi)) = φ + Real.pi := by
    field_simp
  simp only [simBoxMuller, h1, h2, Real.cos_add_pi, Real.sin_add_pi, mul_neg]

/-- The law of the pair `(Z₁, Z₂)` of the Box-Muller transform of a uniform point of the
square `(0, 1)²` is the law of two independent standard normal variables. -/
theorem sim_box_muller_map :
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).map
        (fun p : ℝ × ℝ => simBoxMuller p.1 p.2) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hπ := Real.pi_pos
  have hT := simBoxMuller_measurable
  set ρ : ℝ × ℝ → ℝ≥0∞ := fun z => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2 with hρ
  have hρm : Measurable ρ := by
    simp only [hρ]
    exact ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  have hG : (gaussianReal 0 1).prod (gaussianReal 0 1) = volume.withDensity ρ := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity (measurable_gaussianPDF 0 1)
      (measurable_gaussianPDF 0 1), ← Measure.volume_eq_prod]
  rw [hG]
  ext s hs
  set c : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * Real.pi)) with hc
  set ψ : ℝ → ℝ → ℝ≥0∞ := fun r φ =>
    s.indicator (fun _ => (1 : ℝ≥0∞)) (-(r * Real.cos φ), -(r * Real.sin φ)) with hψ
  -- The left side as an iterated integral in the variables `r` and `φ`
  have hL : ∫⁻ p, s.indicator (fun _ => (1 : ℝ≥0∞)) (simBoxMuller p.1 p.2)
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) =
      ∫⁻ r in Ioi 0, ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)) * ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        c * ψ r φ := by
    have hfm : Measurable fun p : ℝ × ℝ =>
        s.indicator (fun _ => (1 : ℝ≥0∞)) (simBoxMuller p.1 p.2) :=
      (measurable_const.indicator hs).comp hT
    have hd1 : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ => Real.exp (-r ^ 2 / 2))
        (Real.exp (-r ^ 2 / 2) * -r) (Ioi 0) r := by
      intro r _
      have h : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-r) r := by
        convert ((hasDerivAt_pow 2 r).neg).div_const 2 using 1
        norm_num
        ring
      exact h.exp.hasDerivWithinAt
    have hi1 : InjOn (fun r : ℝ => Real.exp (-r ^ 2 / 2)) (Ioi 0) := by
      refine StrictAntiOn.injOn fun x hx y hy hxy => ?_
      have hx' : 0 < x := hx
      change Real.exp (-y ^ 2 / 2) < Real.exp (-x ^ 2 / 2)
      exact Real.exp_lt_exp.2 (by nlinarith)
    have hd2 : ∀ φ ∈ Ioo (-Real.pi) Real.pi,
        HasDerivWithinAt (fun φ : ℝ => (φ + Real.pi) / (2 * Real.pi)) (1 / (2 * Real.pi))
          (Ioo (-Real.pi) Real.pi) φ := fun φ _ =>
      ((hasDerivAt_id' φ).add_const Real.pi).div_const (2 * Real.pi) |>.hasDerivWithinAt
    have hi2 : InjOn (fun φ : ℝ => (φ + Real.pi) / (2 * Real.pi)) (Ioo (-Real.pi) Real.pi) := by
      intro x _ y _ hxy
      have := (div_left_inj₀ (by positivity : 2 * Real.pi ≠ 0)).1 hxy
      linarith
    rw [lintegral_prod _ hfm.aemeasurable, ← sim_image_exp_neg_sq,
      lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd1 hi1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : 0 < r := hr
    rw [abs_of_nonpos (by nlinarith [Real.exp_pos (-r ^ 2 / 2)]),
      show -(Real.exp (-r ^ 2 / 2) * -r) = r * Real.exp (-r ^ 2 / 2) by ring]
    congr 1
    rw [sim_image_exp_neg_sq, ← sim_image_angle,
      lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd2 hi2]
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    dsimp only
    rw [hc, hψ, abs_of_pos (by positivity), simBoxMuller_polar hr']
  -- The right side as the same iterated integral
  have hR : volume.withDensity ρ s =
      ∫⁻ r in Ioi 0, ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)) * ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        c * ψ r φ := by
    rw [withDensity_apply _ hs, ← lintegral_indicator hs,
      ← lintegral_neg_eq_self, ← lintegral_comp_polarCoord_symm, polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr' : 0 < r := hr
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun φ => ?_
      simp only [polarCoord_symm_apply, Prod.neg_mk, smul_eq_mul]
      rw [ENNReal.ofReal_mul hr'.le]
      by_cases hmem : (-(r * Real.cos φ), -(r * Real.sin φ)) ∈ s
      · simp only [hψ, indicator_of_mem hmem, hρ, sim_gaussianPDF_mul_polar, hc]
        ring
      · simp only [hψ, indicator_of_notMem hmem, mul_zero]
    · have hps : Measurable fun p : ℝ × ℝ => -(polarCoord.symm p) := by
        have h : (fun p : ℝ × ℝ => -(polarCoord.symm p)) =
            fun p => (-(p.1 * Real.cos p.2), -(p.1 * Real.sin p.2)) := by
          funext p
          simp [polarCoord_symm_apply]
        rw [h]
        fun_prop
      exact ((ENNReal.measurable_ofReal.comp measurable_fst).smul
        ((hρm.indicator hs).comp hps)).aemeasurable
  rw [Measure.map_apply (simBoxMuller_measurable) hs, ← lintegral_indicator_one (hT hs), hR,
    ← hL]
  rfl

/-- **Theorem (Box-Muller).** If `U₁` and `U₂` are independent and uniform on `(0, 1)`, then
`Z₁ = √(-2 ln U₁) cos(2π U₂)` and `Z₂ = √(-2 ln U₁) sin(2π U₂)` are independent standard normal
variables.

In Lean: both uniforms are taken on the open interval `(0, 1)`, which has the same law as
`(0, 1]` and `[0, 1)`. -/
@[book "thm:box-muller"]
theorem sim_box_muller (P : Measure Ω) [IsProbabilityMeasure P] {U₁ U₂ : Ω → ℝ}
    (h₁ : Measurable U₁) (h₂ : Measurable U₂)
    (hU₁ : rvDistribution P U₁ = volume.restrict (Ioo 0 1))
    (hU₂ : rvDistribution P U₂ = volume.restrict (Ioo 0 1)) (hind : IndepFun U₁ U₂ P) :
    IndepFun (fun ω => (simBoxMuller (U₁ ω) (U₂ ω)).1)
        (fun ω => (simBoxMuller (U₁ ω) (U₂ ω)).2) P ∧
      rvDistribution P (fun ω => (simBoxMuller (U₁ ω) (U₂ ω)).1) = gaussianReal 0 1 ∧
      rvDistribution P (fun ω => (simBoxMuller (U₁ ω) (U₂ ω)).2) = gaussianReal 0 1 := by
  have hT := simBoxMuller_measurable
  set Z : Ω → ℝ × ℝ := fun ω => simBoxMuller (U₁ ω) (U₂ ω) with hZdef
  have hZm : Measurable Z := by
    have h := hT.comp (h₁.prodMk h₂)
    exact h
  have hpair : P.map (fun ω => (U₁ ω, U₂ ω)) =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable).1 hind]
    simp only [rvDistribution] at hU₁ hU₂
    rw [hU₁, hU₂]
  have hZ : P.map Z = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [← sim_box_muller_map, ← hpair, Measure.map_map hT (h₁.prodMk h₂)]
    rfl
  have hZ1 : P.map (fun ω => (Z ω).1) = gaussianReal 0 1 := by
    rw [show (fun ω => (Z ω).1) = Prod.fst ∘ Z from rfl, ← Measure.map_map measurable_fst hZm,
      hZ, Measure.map_fst_prod, measure_univ, one_smul]
  have hZ2 : P.map (fun ω => (Z ω).2) = gaussianReal 0 1 := by
    rw [show (fun ω => (Z ω).2) = Prod.snd ∘ Z from rfl, ← Measure.map_map measurable_snd hZm,
      hZ, Measure.map_snd_prod, measure_univ, one_smul]
  have hprod : P.map (fun ω => ((Z ω).1, (Z ω).2)) =
      (P.map fun ω => (Z ω).1).prod (P.map fun ω => (Z ω).2) := by
    rw [hZ1, hZ2]
    exact hZ
  exact ⟨(indepFun_iff_map_prod_eq_prod_map_map hZm.fst.aemeasurable
    hZm.snd.aemeasurable).2 hprod, hZ1, hZ2⟩

end BoxMuller

end Math3.P1
