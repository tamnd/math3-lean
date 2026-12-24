/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.UniformSpace.Completion
import Mathlib.RingTheory.LaurentSeries
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Math3.Core

/-!
# T5 Local Fields, Chapter 2: completions

This file states the chapter on completions and local fields. It covers:

* the unique continuous extension of an isometric embedding to the completion;
* series in a complete nonarchimedean field: they converge exactly when the terms tend to `0`,
  and their sums do not depend on the order;
* double series and the product of two series;
* the field of formal Laurent series as the completion of `k(t)`;
* locally compact nonarchimedean fields, local fields and the normalized absolute value;
* open and closed subgroups of a topological group;
* global fields;
* the step of Newton's method for the inverse of a unit.

Not stated here: the value group and the residue field of the completion, the recognition of a
completion, the expansion in a uniformizer, the ring of integers as an inverse limit, rational
series, solutions modulo all powers, the structure of `K^×`, the bound `ef ≤ n` and its
corollary, the completions of global fields, and the normalized absolute value as a factor of
Haar measure. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Filter Topology

namespace Math3.T5

/-- **Extension of an embedding.** Let $K$ and $L$ be fields with absolute values, and let $L$
be complete. Let $\sigma \colon K \to L$ be a homomorphism of fields with
$\lvert \sigma(x) \rvert = \lvert x \rvert$ for all $x \in K$. Then there is exactly one
continuous map $\hat\sigma \colon \hat K \to L$ that extends $\sigma$.

In Lean: `K` and `L` are normed fields, `K̂` is `UniformSpace.Completion K`, and the map is
Mathlib's `UniformSpace.Completion.extension`.

Partial: That it is an isometric homomorphism with the closure of `σ(K)` as its image is left
out. -/
@[book "prop:lcmp-extension"]
theorem lcmp_extension {K L : Type*} [NormedField K] [NormedField L] [CompleteSpace L]
    (σ : K →+* L) (hσ : ∀ x, ‖σ x‖ = ‖x‖) :
    ∃! g : UniformSpace.Completion K → L, Continuous g ∧ ∀ x : K, g x = σ x := by
  have hu : UniformContinuous σ := (AddMonoidHomClass.isometry_of_norm σ hσ).uniformContinuous
  refine ⟨UniformSpace.Completion.extension σ, ⟨UniformSpace.Completion.continuous_extension,
    UniformSpace.Completion.extension_coe hu⟩, fun g ⟨hg, hgσ⟩ => ?_⟩
  exact UniformSpace.Completion.ext hg UniformSpace.Completion.continuous_extension
    fun x => by rw [hgσ, UniformSpace.Completion.extension_coe hu]

/-- **Series with terms that go to 0.** Let $K$ be complete with a nonarchimedean absolute
value, and let $a_0, a_1, a_2, \ldots \in K$. (1) The series $\sum a_n$ converges exactly when
$a_n \to 0$. (2) If the series converges and $n \mapsto \sigma(n)$ is a bijection of the
indices, then $\sum a_{\sigma(n)}$ converges to the same sum.

In Lean: convergence is Mathlib's `Summable`, which does not depend on the order of the terms and
gives the convergence of the partial sums.

Partial: The bound $\lvert \sum a_n \rvert \leq \max_n \lvert a_n \rvert$ is left out. -/
@[book "prop:lcmp-series"]
theorem lcmp_series {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (a : ℕ → K) :
    (Summable a ↔ Tendsto a atTop (𝓝 0)) ∧
      ∀ σ : ℕ ≃ ℕ, Summable a → Summable (a ∘ σ) ∧ ∑' n, a (σ n) = ∑' n, a n := by
  refine ⟨?_, fun σ h => ⟨σ.summable_iff.2 h, σ.tsum_eq a⟩⟩
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]

/-- **Double series.** Let $K$ be complete with a nonarchimedean absolute value. For
$i, j \geq 0$ let $b_{ij} \in K$, and suppose that for each $\varepsilon > 0$ only finitely
many pairs $(i, j)$ have $\lvert b_{ij} \rvert > \varepsilon$. Then the series
$\sum_j b_{ij}$ for each $i$, the series $\sum_i b_{ij}$ for each $j$, and the series of these
sums converge, and $\sum_i \sum_j b_{ij} = \sum_j \sum_i b_{ij}$.

In Lean: the hypothesis is that `b` tends to `0` along the cofinite filter of `ℕ × ℕ`.

Partial: The convergence of the two series of the sums is not stated separately. It follows from
the sum over all pairs. -/
@[book "lem:lcmp-double-series"]
theorem lcmp_double_series {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (b : ℕ → ℕ → K) (h : Tendsto (Function.uncurry b) cofinite (𝓝 0)) :
    (∀ i, Summable (b i)) ∧ (∀ j, Summable fun i => b i j) ∧
      ∑' i, ∑' j, b i j = ∑' j, ∑' i, b i j := by
  have hs : Summable (Function.uncurry b) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero h
  exact ⟨fun i => hs.prod_factor i, fun j => hs.prod_symm.prod_factor j, hs.tsum_comm.symm⟩

/-- **Product of two series.** Let $K$ be as in the lemma, and let $a_n \to 0$ and
$b_n \to 0$. Then
$(\sum_i a_i)(\sum_j b_j) = \sum_{n \geq 0} \sum_{i + j = n} a_ib_j$.

In Lean: the inner sum runs over `k` from `0` to `n`, with `i = k` and `j = n - k`. From
Mathlib's `Summable.tsum_mul_tsum_eq_tsum_sum_range` and
`Summable.mul_of_nonarchimedean`. -/
@[book "cor:lcmp-product"]
theorem lcmp_product {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (a b : ℕ → K) (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    (∑' i, a i) * (∑' j, b j) =
      ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by
  have ha' : Summable a := ((lcmp_series a).1).2 ha
  have hb' : Summable b := ((lcmp_series b).1).2 hb
  have : NonarchimedeanRing K :=
    { (inferInstance : IsTopologicalRing K) with
      is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  exact ha'.tsum_mul_tsum_eq_tsum_sum_range hb' (ha'.mul_of_nonarchimedean hb')

/-- **The field of formal Laurent series.** $k((t))$ is a complete field with a discrete
valuation. Its ring of integers is $k[[t]]$, its residue field is $k$, and $t$ is a
uniformizer. It is the completion of the field $k(t)$ of rational functions at the place of
$t$.

In Lean: Mathlib's `LaurentSeries.LaurentSeriesRingEquiv`, a ring isomorphism of `k((t))` with the
completion `RatFuncAdicCompl k` of `k(t)` at the place of `t`, and the instance that `k[[t]]` is a
discrete valuation ring.

Partial: The residue field and the uniformizer are left out. -/
@[book "prop:lcmp-laurent-field"]
theorem lcmp_laurent_field (k : Type*) [Field k] :
    Nonempty (LaurentSeries k ≃+* LaurentSeries.RatFuncAdicCompl k) ∧
      IsDiscreteValuationRing (PowerSeries k) :=
  ⟨⟨LaurentSeries.LaurentSeriesRingEquiv k⟩, inferInstance⟩

open scoped Valued in
open Valued.integer in
/-- **Locally compact fields.** Let $K$ be a field with a nontrivial nonarchimedean absolute
value. The following are equivalent. (1) $K$ is locally compact. (2) $\mathcal{O}_K$ is
compact. (3) $K$ is complete, its valuation is discrete, and its residue field is finite.

In Lean: `K` is a field with a valuation of rank one, `Valued K Γ₀`, and the norm that the
valuation gives. `𝒪[K]` is its ring of integers and `𝓀[K]` its residue field. The field is
locally compact in the form `ProperSpace K`, which says that the closed balls are compact; for a
nontrivially normed field this is the same. The valuation is discrete when `𝒪[K]` is a discrete
valuation ring. From the lemmas of Mathlib's namespace `Valued.integer`:
`properSpace_iff_compactSpace_integer` and
`properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField`. -/
@[book "thm:lcmp-locally-compact"]
theorem lcmp_locally_compact {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    [Valued K Γ₀] [(Valued.v : Valuation K Γ₀).RankOne] :
    (ProperSpace K ↔ CompactSpace 𝒪[K]) ∧
      (ProperSpace K ↔ CompleteSpace K ∧ IsDiscreteValuationRing 𝒪[K] ∧ Finite 𝓀[K]) :=
  ⟨properSpace_iff_compactSpace_integer,
    properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField⟩

/-- **Local field.** A **local field** is a field $K$ with a nontrivial nonarchimedean
absolute value that satisfies the conditions of the theorem on locally compact fields.

In Lean: a nontrivially normed field `K` whose norm is ultrametric and which is locally
compact. Mathlib has the form `IsNonarchimedeanLocalField` for a field with a valuative
relation. -/
@[book "def:lcmp-local-field"]
def IsLocalFieldBook (K : Type*) [NontriviallyNormedField K] : Prop :=
  IsUltrametricDist K ∧ LocallyCompactSpace K

/-- **Normalized absolute value.** Let $K$ be a local field whose residue field has $q$
elements. The **normalized absolute value** of $K$ is $\lvert x \rvert_K = q^{-v_K(x)}$ for
$x \neq 0$, and $\lvert 0 \rvert_K = 0$.

In Lean: for a number `q` and a function `vK : K → ℤ`, the normalized valuation of `K`. -/
@[book "def:lcmp-normalized"]
noncomputable def normalizedAbsBook {K : Type*} [Field K] [DecidableEq K] (q : ℕ) (vK : K → ℤ)
    (x : K) : ℝ :=
  if x = 0 then 0 else (q : ℝ) ^ (-vK x)

/-- **Open subgroups and closed subgroups.** Let $G$ be a topological group and $H$ a
subgroup. (1) If $H$ is open, then $H$ is closed. If also $G$ is compact, then $H$ has finite
index. (2) If $H$ is closed and has finite index, then $H$ is open. -/
@[book "lem:lcmp-open-subgroups"]
theorem lcmp_open_subgroups {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) :
    (IsOpen (H : Set G) → IsClosed (H : Set G)) ∧
      (IsOpen (H : Set G) → CompactSpace G → H.FiniteIndex) ∧
      (IsClosed (H : Set G) → H.FiniteIndex → IsOpen (H : Set G)) := by
  refine ⟨fun h => H.isClosed_of_isOpen h, fun ho _ => ?_, fun hc _ =>
    H.isOpen_of_isClosed_of_finiteIndex hc⟩
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology_iff.2 ho
  have : Finite (G ⧸ H) := finite_of_compact_of_discrete
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **Global field.** A **global field** is a number field or a finite extension of the field
$\mathbb{F}_q(t)$ for a finite field $\mathbb{F}_q$.

In Lean: a field of characteristic `0` that is finite over `ℚ`, or a field that is finite over
`𝔽_p(t)` for a prime `p`. A finite extension of `𝔽_q(t)` is a finite extension of `𝔽_p(t)`. -/
@[book "def:lcmp-global-field"]
def IsGlobalFieldBook (K : Type*) [Field K] : Prop :=
  NumberField K ∨ ∃ p : ℕ, p.Prime ∧
    ∃ _ : Algebra (RatFunc (ZMod p)) K, Module.Finite (RatFunc (ZMod p)) K

/-- **The number of digits doubles.** If $uw \equiv 1 \pmod{\pi^n}$, then
$w' = w(2 - uw)$ satisfies $uw' \equiv 1 \pmod{\pi^{2n}}$.

In Lean: in any commutative ring, with the congruences as divisibility.

Partial: The count of the steps of the algorithm is left out. -/
@[book "prop:lcmp-inverse"]
theorem lcmp_inverse {R : Type*} [CommRing R] (π u w : R) (n : ℕ) (h : π ^ n ∣ u * w - 1) :
    π ^ (2 * n) ∣ u * (w * (2 - u * w)) - 1 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨-c ^ 2, ?_⟩
  have : u * (w * (2 - u * w)) - 1 = -(u * w - 1) ^ 2 := by ring
  rw [this, hc]
  ring

end Math3.T5
