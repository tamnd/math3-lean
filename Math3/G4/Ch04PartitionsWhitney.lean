/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Compactness.SigmaCompact
import Math3.G4.Ch03SubmersionsImmersions

/-!
# G4 Manifolds, Chapter 4: Partitions of unity, Sard and Whitney

This file states the chapter on bump functions, partitions of unity and their uses. It covers:

* the flat function `g` and the smooth step `h` built from it;
* bump functions, smooth partitions of unity and their existence, and compact exhaustions;
* the extension of smooth functions from closed sets;
* exhaustion functions and their existence, and closed sets as zero sets of smooth functions;
* sets of measure zero in `ℝ^n` and in a manifold, their images under `C¹` maps, and compact sets
  with null slices;
* the image of a manifold of lower dimension has measure zero;
* the embedding of a compact manifold in some `ℝ^N`;
* smooth homotopies and transverse maps.

Not stated here: the easy case and the full form of Sard's theorem, Whitney's embedding theorem in
`ℝ^(2n+1)`, the embedding of the projective plane in `ℝ^4`, the transversality theorem and its
parametric form, the approximation of continuous maps, the classification of compact
`1`-manifolds, the stack of records, the homotopy count, the homogeneity lemma, the degree mod
`2` and its invariance, the retraction theorem, Brouwer's fixed point theorem, the identity of the
sphere, and triangulations. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G4.Ch04PartitionsWhitney`.
-/

namespace Math3.G4

open Set Module Function Filter MeasureTheory
open scoped Manifold ContDiff Topology

/-! ### The flat function and the smooth step -/

/-- **A smooth function with all derivatives 0 at 0.** The function $g$, with
$g(t) = e^{-1/t}$ for $t > 0$ and $g(t) = 0$ for $t \le 0$, is smooth on $\mathbb{R}$, and
$g^{(k)}(0) = 0$ for all $k \ge 0$.

In Lean: Mathlib's `expNegInvGlue` is the function `g`, and `expNegInvGlue.contDiff` gives the
smoothness. Each derivative `g^(k)` is `0` on the open set `t < 0`, and it is continuous, so it is
`0` at `0` too.

Partial: The formula `g^(k)(t) = p_k(1/t) e^(-1/t)` for `t > 0`, with the polynomials `p_k` of
degree `2k`, is left out. -/
@[book "lem:pou-flat"]
theorem flat_function :
    (∀ t : ℝ, 0 < t → expNegInvGlue t = Real.exp (-t⁻¹)) ∧ (∀ t : ℝ, t ≤ 0 → expNegInvGlue t = 0) ∧
      ContDiff ℝ ∞ expNegInvGlue ∧ ∀ k : ℕ, iteratedDeriv k expNegInvGlue 0 = 0 := by
  refine ⟨fun t ht => ?_, fun t ht => expNegInvGlue.zero_of_nonpos ht, expNegInvGlue.contDiff,
    fun k => ?_⟩
  · rw [expNegInvGlue, ite_eq_right_iff.mpr]
    intro h
    exact absurd ht (not_lt.mpr h)
  have hneg : ∀ k : ℕ, ∀ x : ℝ, x < 0 → iteratedDeriv k expNegInvGlue x = 0 := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [iteratedDeriv_zero]
      exact expNegInvGlue.zero_of_nonpos hx.le
    | succ k ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      have h : iteratedDeriv k expNegInvGlue =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        eventually_of_mem (Iio_mem_nhds hx) fun y hy => ih y hy
      rw [h.deriv_eq, deriv_const]
  have hcl : IsClosed {x : ℝ | iteratedDeriv k expNegInvGlue x = 0} :=
    isClosed_eq ((expNegInvGlue.contDiff (n := ⊤)).continuous_iteratedDeriv k
      (by exact_mod_cast le_top)) continuous_const
  have hsub : closure (Iio (0 : ℝ)) ⊆ {x : ℝ | iteratedDeriv k expNegInvGlue x = 0} :=
    hcl.closure_subset_iff.2 fun x hx => hneg k x hx
  rw [closure_Iio] at hsub
  exact hsub (mem_Iic.2 le_rfl)

/-- **A smooth step.** Let $h(t) = g(t) / (g(t) + g(1 - t))$. Then $h$ is smooth on
$\mathbb{R}$, $h(t) = 0$ for $t \le 0$, $h(t) = 1$ for $t \ge 1$, and $0 < h(t) < 1$ for
$0 < t < 1$. Moreover $h(t) + h(1 - t) = 1$ for all $t$, and $h$ is increasing.

In Lean: Mathlib's `Real.smoothTransition` is the function `h`, with its lemmas for each part. The
sum `h(t) + h(1 - t)` is `1` since the two fractions have the same denominator. -/
@[book "lem:pou-step"]
theorem smooth_step :
    (∀ t, Real.smoothTransition t =
      expNegInvGlue t / (expNegInvGlue t + expNegInvGlue (1 - t))) ∧
    ContDiff ℝ ∞ Real.smoothTransition ∧ (∀ t ≤ 0, Real.smoothTransition t = 0) ∧
    (∀ t, 1 ≤ t → Real.smoothTransition t = 1) ∧
    (∀ t, 0 < t → t < 1 → 0 < Real.smoothTransition t ∧ Real.smoothTransition t < 1) ∧
    (∀ t, Real.smoothTransition t + Real.smoothTransition (1 - t) = 1) ∧
    Monotone Real.smoothTransition := by
  refine ⟨fun t => rfl, Real.smoothTransition.contDiff,
    fun t ht => Real.smoothTransition.zero_of_nonpos ht,
    fun t ht => Real.smoothTransition.one_of_one_le ht,
    fun t h0 h1 => ⟨Real.smoothTransition.pos_of_pos h0, Real.smoothTransition.lt_one_of_lt_one h1⟩,
    fun t => ?_, Real.smoothTransition.monotone⟩
  have hd := Real.smoothTransition.pos_denom t
  change expNegInvGlue t / (expNegInvGlue t + expNegInvGlue (1 - t)) +
    expNegInvGlue (1 - t) / (expNegInvGlue (1 - t) + expNegInvGlue (1 - (1 - t))) = 1
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - t)), ← add_div]
  exact div_self hd.ne'

/-! ### Bump functions and partitions of unity -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Bump function.** Let $M$ be a smooth manifold, let $A \subseteq M$ be a closed set, and let
$U \supseteq A$ be open. A bump function for $A$ supported in $U$ is a smooth function
$\psi \colon M \to [0, 1]$ with $\psi = 1$ on $A$ and $\operatorname{supp} \psi \subseteq U$.

In Lean: the support of the book is the closed support `tsupport ψ`. -/
@[book "def:pou-bump"]
def IsBumpFunction (A U : Set M) (ψ : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ x, ψ x ∈ Icc 0 1) ∧ EqOn ψ 1 A ∧ tsupport ψ ⊆ U

/-- **Smooth partition of unity.** Let $(U_\alpha)_{\alpha \in A}$ be an open cover of a smooth
manifold $M$. A smooth partition of unity subordinate to $(U_\alpha)$ is a family
$(\psi_\alpha)_{\alpha \in A}$ of smooth functions $\psi_\alpha \colon M \to [0, 1]$ such that
$\operatorname{supp} \psi_\alpha \subseteq U_\alpha$ for each $\alpha$, the family of supports is
locally finite, and $\sum_\alpha \psi_\alpha(p) = 1$ for each $p \in M$.

In Lean: the supports are the closed supports `tsupport`, and the sum is the sum `finsum` of the
values that are not `0`. Mathlib's structure `SmoothPartitionOfUnity` with `IsSubordinate` says
the same in another form. -/
@[book "def:pou-partition"]
def IsSmoothPartitionOfUnity {ι : Type*} (U : ι → Set M) (ψ : ι → M → ℝ) : Prop :=
  (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ψ i)) ∧ (∀ i x, ψ i x ∈ Icc 0 1) ∧
    (∀ i, tsupport (ψ i) ⊆ U i) ∧ LocallyFinite (fun i => tsupport (ψ i)) ∧
    ∀ p, ∑ᶠ i, ψ i p = 1

/-- **Compact exhaustion.** Each topological manifold $M$ has compact sets $K_1, K_2, \dots$
with $K_j \subseteq \operatorname{int} K_{j+1}$ for each $j$ and $\bigcup_j K_j = M$.

In Lean: `M` is second countable with an atlas into `ℝ^n`, so it is locally compact and
sigma-compact, and Mathlib's `CompactExhaustion.choice` gives the sets. The index starts at
`0`. -/
@[book "lem:pou-compact-exhaustion"]
theorem exists_compact_exhaustion {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SecondCountableTopology M] :
    ∃ K : ℕ → Set M, (∀ j, IsCompact (K j)) ∧ (∀ j, K j ⊆ interior (K (j + 1))) ∧
      ⋃ j, K j = univ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let K := CompactExhaustion.choice M
  exact ⟨K, K.isCompact, K.subset_interior_succ, K.iUnion_eq⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Existence of smooth partitions of unity.** Let $M$ be a smooth manifold and
$(U_\alpha)_{\alpha \in A}$ an open cover of $M$. Then there is a smooth partition of unity
$(\psi_\alpha)_{\alpha \in A}$ subordinate to $(U_\alpha)$.

In Lean: Mathlib's `SmoothPartitionOfUnity.exists_isSubordinate`. The manifold is Hausdorff and
sigma-compact, which holds for a second countable manifold of finite dimension. -/
@[book "thm:pou-partition-exists"]
theorem exists_smoothPartitionOfUnity {ι : Type*} (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = univ) : ∃ ψ : ι → M → ℝ, IsSmoothPartitionOfUnity I U ψ := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU hcov.ge
  exact ⟨fun i => f i, fun i => (f i).contMDiff, fun i x => ⟨f.nonneg i x, f.le_one i x⟩, hf,
    f.locallyFinite.closure, fun p => f.sum_eq_one (mem_univ p)⟩

/-- **Bump functions exist.** Let $M$ be a smooth manifold, $A \subseteq M$ closed and
$U \supseteq A$ open. Then there is a bump function for $A$ supported in $U$. In particular, if
$A$ and $B$ are disjoint closed sets, there is a smooth $\psi \colon M \to [0, 1]$ with
$\psi = 1$ on $A$ and $\psi = 0$ on $B$.

In Lean: an open `V` with `A ⊆ V` and `closure V ⊆ U` exists since `M` is normal. Mathlib's
`exists_contMDiffMap_zero_one_of_isClosed` gives a function that is `0` off `V` and `1` on `A`;
its closed support lies in `closure V`. The second part is the same lemma. -/
@[book "prop:pou-cutoff"]
theorem exists_bumpFunction {A U : Set M} (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) :
    (∃ ψ, IsBumpFunction I A U ψ) ∧
      ∀ B : Set M, IsClosed B → Disjoint A B →
        ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ x, ψ x ∈ Icc 0 1) ∧ EqOn ψ 1 A ∧
          EqOn ψ 0 B := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : NormalSpace M := inferInstance
  refine ⟨?_, fun B hB hAB => ?_⟩
  · obtain ⟨V, hVo, hAV, hVU⟩ := normal_exists_closure_subset hA hU hAU
    obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := ⊤)
      hVo.isClosed_compl hA (disjoint_compl_left_iff_subset.2 hAV)
    refine ⟨f, f.contMDiff, hf, hf1, ?_⟩
    refine (closure_mono fun x hx => ?_).trans hVU
    by_contra hxV
    exact hx (hf0 hxV)
  · obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := ⊤)
      hB hA hAB.symm
    exact ⟨f, f.contMDiff, hf, hf1, hf0⟩

/-- **Exhaustion function.** A continuous function $f \colon M \to \mathbb{R}$ is an exhaustion
function when each of its sublevel sets $f^{-1}((-\infty, c])$ is compact. -/
@[book "def:pou-exhaustion"]
def IsExhaustionFunction {M : Type*} [TopologicalSpace M] (f : M → ℝ) : Prop :=
  Continuous f ∧ ∀ c : ℝ, IsCompact (f ⁻¹' Iic c)

/-- **Closed sets are zero sets.** Let $A$ be a closed subset of a smooth manifold $M$. Then
there is a smooth function $f \colon M \to [0, 1]$ with $f^{-1}(0) = A$.

In Lean: Mathlib's `exists_contMDiff_zero_iff_one_iff_of_isClosed`, with the empty set as the
second closed set. -/
@[book "prop:pou-zero-set"]
theorem exists_zero_set {A : Set M} (hA : IsClosed A) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ range f ⊆ Icc 0 1 ∧ f ⁻¹' {0} = A := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨f, hf, hr, h0, -⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed I (n := ⊤) hA
    isClosed_empty (disjoint_empty A)
  exact ⟨f, hf, hr, ext fun x => (h0 x).symm⟩

/-- **Extension of smooth functions.** Let $A \subseteq M$ be closed, let
$f \colon A \to \mathbb{R}^k$ be smooth on $A$, and let $U \supseteq A$ be open. Then there is a
smooth $F \colon M \to \mathbb{R}^k$ with $F = f$ on $A$ and $\operatorname{supp} F \subseteq U$.

In Lean: `ℝ^k` may be any real normed space `F`. The map `f` is smooth on `A` when each point
`p ∈ A` has an open neighbourhood `W` and a map `g` that is smooth on `W` and agrees with `f` on
`A ∩ W`. The proof takes an open `V` with `A ⊆ V` and `closure V ⊆ U`, and asks for a value in
the convex set `{f y}` at `y ∈ A`, any value at the other points of `V`, and the value `0` off
`V`. Mathlib's `exists_contMDiffMap_forall_mem_convex_of_local` glues the local maps with a
smooth partition of unity. -/
@[book "prop:pou-extension"]
theorem exists_smooth_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A U : Set M} (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) (f : A → F)
    (hf : ∀ p ∈ A, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ g : M → F,
      ContMDiffOn I 𝓘(ℝ, F) ∞ g W ∧ ∀ y (hy : y ∈ A), y ∈ W → g y = f ⟨y, hy⟩) :
    ∃ G : M → F, ContMDiff I 𝓘(ℝ, F) ∞ G ∧ (∀ y : A, G y = f y) ∧ tsupport G ⊆ U := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨V, hVo, hAV, hVU⟩ := normal_exists_closure_subset hA hU hAU
  let t : M → Set F := fun y => if h : y ∈ A then {f ⟨y, h⟩} else if y ∈ V then univ else {0}
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y
    simp only [t]
    split_ifs
    exacts [convex_singleton _, convex_univ, convex_singleton _]
  have hloc : ∀ x : M, ∃ W ∈ 𝓝 x, ∃ g : M → F, ContMDiffOn I 𝓘(ℝ, F) ∞ g W ∧
      ∀ y ∈ W, g y ∈ t y := by
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨W, hWo, hxW, g, hg, hgf⟩ := hf x hx
      refine ⟨W ∩ V, inter_mem (hWo.mem_nhds hxW) (hVo.mem_nhds (hAV hx)), g,
        hg.mono inter_subset_left, fun y hy => ?_⟩
      simp only [t]
      split_ifs with h1 h2
      · exact mem_singleton_iff.2 (hgf y h1 hy.1)
      · exact mem_univ _
      · exact absurd hy.2 h2
    · refine ⟨Aᶜ, hA.isOpen_compl.mem_nhds hx, 0, contMDiffOn_const, fun y hy => ?_⟩
      simp only [t]
      split_ifs with h1 h2
      · exact absurd h1 hy
      · exact mem_univ _
      · exact mem_singleton_iff.2 rfl
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local I (n := ⊤) ht hloc
  refine ⟨g, g.contMDiff, fun y => ?_, ?_⟩
  · have h := hg y
    simp only [t, dite_eq_left y.2, mem_singleton_iff] at h
    exact h
  · refine (closure_mono fun y hy => ?_).trans hVU
    by_contra hyV
    have h := hg y
    simp only [t, dite_eq_right (fun h => hyV (hAV h)), ite_eq_right hyV, mem_singleton_iff] at h
    exact hy h

/-- **Exhaustion functions exist.** Each smooth manifold $M$ has a smooth exhaustion function
$f \colon M \to [1, \infty)$.

In Lean: the proof takes a compact exhaustion `K` of `M` and asks for a value at least
`find y + 1` at each point `y`, where `find y` is the first index `j` with `y ∈ K j`. Near a point
`x` the constant `find x + 2` is such a value, because `x` lies in the interior of
`K (find x + 1)`. Mathlib's `exists_contMDiffMap_forall_mem_convex_of_local_const` glues these
constants. The sublevel set `f ≤ c` is closed and lies in the compact set `K ⌈c⌉₊`. -/
@[book "prop:pou-exhaustion"]
theorem exists_exhaustionFunction :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, 1 ≤ f x) ∧ IsExhaustionFunction f := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  have hloc : ∀ x : M, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ Ici ((K.find y : ℝ) + 1) := by
    intro x
    refine ⟨(K.find x : ℝ) + 2, ?_⟩
    filter_upwards [mem_interior_iff_mem_nhds.1 (K.subset_interior_succ _ (K.mem_find x))]
      with y hy
    have h : K.find y ≤ K.find x + 1 := K.mem_iff_find_le.1 hy
    have h' : (K.find y : ℝ) ≤ K.find x + 1 := by exact_mod_cast h
    rw [mem_Ici]
    linarith
  obtain ⟨g, hg⟩ :=
    exists_contMDiffMap_forall_mem_convex_of_local_const I (n := ⊤)
      (fun _ => convex_Ici _) hloc
  refine ⟨g, g.contMDiff, fun x => ?_, g.contMDiff.continuous, fun c => ?_⟩
  · have h := hg x
    have h0 : (0 : ℝ) ≤ K.find x := Nat.cast_nonneg _
    rw [mem_Ici] at h
    linarith
  · refine (K.isCompact ⌈c⌉₊).of_isClosed_subset
      (isClosed_Iic.preimage g.contMDiff.continuous) fun y hy => ?_
    rw [K.mem_iff_find_le]
    have h := hg y
    rw [mem_Ici] at h
    rw [mem_preimage, mem_Iic] at hy
    have h' : (K.find y : ℝ) ≤ ⌈c⌉₊ := by linarith [Nat.le_ceil c]
    exact_mod_cast h'

end Manifold

/-! ### Measure zero -/

/-- **Measure zero.** A set $A \subseteq \mathbb{R}^n$ has measure zero when for each
$\varepsilon > 0$ there are countably many closed cubes that cover $A$ with a total volume less
than $\varepsilon$.

In Lean: the Lebesgue measure `volume A` is `0`. The Lebesgue outer measure is the infimum of the
total volumes of the countable covers by boxes, and boxes can be cut into cubes, so this is the
condition of the book. -/
@[book "def:pou-measure-zero"]
def HasMeasureZero {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  volume A = 0

/-- **Measure zero.** A subset $A$ of a smooth $n$-manifold $M$ has measure zero in $M$ when
$\varphi(A \cap U)$ has measure zero in $\mathbb{R}^n$ for each smooth chart $(U, \varphi)$ of
$M$.

In Lean: the smooth charts are the charts of the maximal atlas for the model `𝓡 n`. -/
@[book "def:pou-measure-zero"]
def HasMeasureZeroIn {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (A : Set M) : Prop :=
  ∀ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, HasMeasureZero (e '' (A ∩ e.source))

/-- **C¹ maps keep measure zero.** Let $U \subseteq \mathbb{R}^n$ be open, let
$F \colon U \to \mathbb{R}^n$ be of class $C^1$, and let $A \subseteq U$ have measure zero. Then
$F(A)$ has measure zero.

In Lean: `F` is a map on `ℝ^n` that is `C¹` on `U`. Mathlib's
`addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero` needs only that `F` is
differentiable on `A`. -/
@[book "prop:pou-measure-zero-invariant"]
theorem hasMeasureZero_image {n : ℕ} {U A : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiffOn ℝ 1 F U)
    (hAU : A ⊆ U) (hA : HasMeasureZero A) : HasMeasureZero (F '' A) :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((hF.differentiableOn one_ne_zero).mono hAU) hA

/-- **Slices of measure zero.** Let $K \subseteq \mathbb{R} \times \mathbb{R}^{n-1}$ be compact,
and suppose that each slice $K_t = \{ \mathbf{y} : (t, \mathbf{y}) \in K \}$ has measure zero in
$\mathbb{R}^{n-1}$. Then $K$ has measure zero in $\mathbb{R}^n$.

In Lean: the measure on `ℝ × ℝ^m` is the product of the Lebesgue measures, which is the Lebesgue
measure of `ℝ^(m+1)` in these coordinates. Mathlib's `Measure.measure_prod_null_of_ae_null`
gives the result; a compact set is closed, so it is measurable. -/
@[book "lem:pou-fubini"]
theorem measure_zero_of_slices {m : ℕ} {K : Set (ℝ × EuclideanSpace ℝ (Fin m))}
    (hK : IsCompact K) (h : ∀ t : ℝ, HasMeasureZero {y | (t, y) ∈ K}) : volume K = 0 := by
  rw [Measure.volume_eq_prod]
  exact Measure.measure_prod_null_of_ae_null hK.isClosed.measurableSet
    (Eventually.of_forall fun t => h t)

/-- **Images of manifolds of lower dimension.** If $m < n$ and $G \colon \mathbb{R}^m \to
\mathbb{R}^n$ is differentiable on $A$, then $G(A)$ has measure zero. This is the first step of
the proof of `hasMeasureZeroIn_range`.

In Lean: `ℝ^n` is identified with `ℝ^m × ℝ^(n-m)`, and `G` is the restriction of the map
`(x, y) ↦ G x` to the subspace `ℝ^m × 0`, which has measure zero. -/
theorem hasMeasureZero_image_of_lt {m n : ℕ} (hmn : m < n) {A : Set (EuclideanSpace ℝ (Fin m))}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hG : DifferentiableOn ℝ G A) :
    HasMeasureZero (G '' A) := by
  have hrank : finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      finrank ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m))) := by
    rw [Module.finrank_prod]
    simp only [finrank_euclideanSpace_fin]
    omega
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m)) :=
    (LinearEquiv.ofFinrankEq _ _ hrank).toContinuousLinearEquiv
  let J : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    L.symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _
  have hJ : ∀ a, L (J a) = (a, 0) := fun a => L.apply_symm_apply (a, 0)
  have hne : LinearMap.range J ≠ ⊤ := by
    intro h
    let v : EuclideanSpace ℝ (Fin (n - m)) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have hv : v ≠ 0 := by
      intro h0
      have := congrArg (fun u : EuclideanSpace ℝ (Fin (n - m)) => u ⟨0, by omega⟩) h0
      simp [v] at this
    obtain ⟨a, ha⟩ :=
      LinearMap.mem_range.1 (h ▸ Submodule.mem_top : L.symm (0, v) ∈ LinearMap.range J)
    have := congrArg L ha
    rw [hJ, L.apply_symm_apply] at this
    exact hv (congrArg Prod.snd this).symm
  have hS : volume (J '' A) = 0 :=
    measure_mono_null (image_subset_range _ _) (Measure.addHaar_submodule volume _ hne)
  let G' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    G ∘ (ContinuousLinearMap.fst ℝ _ _ ∘L L.toContinuousLinearMap)
  have himage : G' '' (J '' A) = G '' A := by
    rw [image_image]
    refine image_congr fun a _ => ?_
    simp only [G', comp_apply, ContinuousLinearMap.comp_apply]
    change G (L (J a)).1 = G a
    rw [hJ]
  have hG' : DifferentiableOn ℝ G' (J '' A) := by
    rintro _ ⟨a, ha, rfl⟩
    have hP : (ContinuousLinearMap.fst ℝ _ _ ∘L L.toContinuousLinearMap) (J a) = a := by
      change (L (J a)).1 = a
      rw [hJ]
    refine DifferentiableWithinAt.comp (J a) (hP ▸ hG a ha)
      (ContinuousLinearMap.differentiableWithinAt _) ?_
    rintro _ ⟨b, hb, rfl⟩
    change (L (J b)).1 ∈ A
    rw [hJ]
    exact hb
  rw [HasMeasureZero, ← himage]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hG' hS

/-- **Images of manifolds of lower dimension.** Let $M$ be a smooth $m$-manifold and $N$ a smooth
$n$-manifold with $m < n$, and let $F \colon M \to N$ be smooth. Then $F(M)$ has measure zero in
$N$.

In Lean: `M` and `N` have the models `𝓡 m` and `𝓡 n`, and `M` is second countable, as the
manifolds of the book are. Countably many chart domains of `M` cover `M`, and on each of them the
local representative of `F` in a chart of `N` is a smooth map from `ℝ^m` to `ℝ^n`, so
`hasMeasureZero_image_of_lt` applies. -/
@[book "prop:pou-mini-sard"]
theorem hasMeasureZeroIn_range {m n : ℕ} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [SecondCountableTopology M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (hmn : m < n) {F : M → N} (hF : ContMDiff (𝓡 m) (𝓡 n) ∞ F) :
    HasMeasureZeroIn (n := n) (range F) := by
  intro e he
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds fun x : M =>
    (chartAt (EuclideanSpace ℝ (Fin m)) x).open_source.mem_nhds
      (mem_chart_source (EuclideanSpace ℝ (Fin m)) x)
  have hsub : e '' (range F ∩ e.source) ⊆ ⋃ x ∈ s,
      (e ∘ F ∘ (chartAt (EuclideanSpace ℝ (Fin m)) x).symm) ''
        ((chartAt (EuclideanSpace ℝ (Fin m)) x) ''
          ((chartAt (EuclideanSpace ℝ (Fin m)) x).source ∩ F ⁻¹' e.source)) := by
    rintro _ ⟨_, ⟨⟨q, rfl⟩, hq⟩, rfl⟩
    have hq' : q ∈ ⋃ x ∈ s, (chartAt (EuclideanSpace ℝ (Fin m)) x).source := hcov ▸ mem_univ q
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 hq'
    refine mem_iUnion₂.2 ⟨x, hx, chartAt (EuclideanSpace ℝ (Fin m)) x q,
      ⟨q, ⟨hqx, hq⟩, rfl⟩, ?_⟩
    simp [(chartAt (EuclideanSpace ℝ (Fin m)) x).left_inv hqx]
  refine measure_mono_null hsub ((measure_biUnion_null_iff hs).2 fun x _ => ?_)
  refine hasMeasureZero_image_of_lt hmn ?_
  set φ := chartAt (EuclideanSpace ℝ (Fin m)) x
  have hA : φ '' (φ.source ∩ F ⁻¹' e.source) ⊆ φ.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact φ.map_source hq.1
  have hmaps : MapsTo (F ∘ φ.symm) (φ '' (φ.source ∩ F ⁻¹' e.source)) e.source := by
    rintro _ ⟨q, hq, rfl⟩
    simpa [φ.left_inv hq.1] using hq.2
  have hφ : ContMDiffOn (𝓡 m) (𝓡 m) ∞ φ.symm φ.target := contMDiffOn_chart_symm
  have h := (contMDiffOn_of_mem_maximalAtlas he).comp (hF.comp_contMDiffOn (hφ.mono hA)) hmaps
  exact (contMDiffOn_iff_contDiffOn.1 h).differentiableOn (by simp)

/-! ### Embeddings, homotopies and transversality -/

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- **Compact manifolds embed.** Let $M$ be a compact smooth $n$-manifold. Then there is a smooth
embedding $F \colon M \to \mathbb{R}^N$ for some $N$.

In Lean: Mathlib's `exists_embedding_euclidean_of_compact` gives a smooth closed embedding with
injective derivatives, a smooth embedding in the sense of `IsSmoothEmbedding`. -/
@[book "prop:pou-compact-embedding"]
theorem exists_smoothEmbedding_of_compact [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] :
    ∃ (N : ℕ) (F : M → EuclideanSpace ℝ (Fin N)), IsSmoothEmbedding I (𝓡 N) F := by
  obtain ⟨N, F, hF, he, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  exact ⟨N, F, ⟨hF, hinj⟩, he.isEmbedding⟩

/-- **Smooth homotopy.** Let $F, G \colon M \to N$ be smooth maps. A smooth homotopy from $F$ to
$G$ is a smooth map $H \colon M \times \mathbb{R} \to N$ with $H(p, 0) = F(p)$ and
$H(p, 1) = G(p)$ for all $p \in M$.

In Lean: `M × ℝ` has the product model `I.prod 𝓘(ℝ, ℝ)`. -/
@[book "def:pou-smooth-homotopy"]
def IsSmoothHomotopy (F G : M → N) (Φ : M × ℝ → N) : Prop :=
  ContMDiff (I.prod 𝓘(ℝ, ℝ)) I' ∞ Φ ∧ ∀ p, Φ (p, 0) = F p ∧ Φ (p, 1) = G p

/-- **Smooth homotopy.** The maps $F$ and $G$ are smoothly homotopic when there is a smooth
homotopy from $F$ to $G$. -/
@[book "def:pou-smooth-homotopy"]
def SmoothlyHomotopic (F G : M → N) : Prop :=
  ∃ Φ : M × ℝ → N, IsSmoothHomotopy I I' F G Φ

/-- **Transverse map.** A smooth map $F \colon M \to N$ is transverse to an embedded submanifold
$Z \subseteq N$ when $dF_p(T_pM) + T_{F(p)}Z = T_{F(p)}N$ for each $p \in F^{-1}(Z)$.

In Lean: `Z` has an atlas into `ℝ^k`, and its tangent space at `q` is the range of the derivative
of the inclusion `Subtype.val` at `q`, a subspace of the tangent space of `N`. -/
@[book "def:pou-transverse"]
def IsTransverse {k : ℕ} (F : M → N) (Z : Set N) [ChartedSpace (EuclideanSpace ℝ (Fin k)) Z] :
    Prop :=
  ∀ p (hp : F p ∈ Z), LinearMap.range (mfderiv I I' F p).toLinearMap ⊔
    LinearMap.range (mfderiv (𝓡 k) I' (Subtype.val : Z → N) ⟨F p, hp⟩).toLinearMap = ⊤

/-- **Transverse map.** Two embedded submanifolds $M, Z$ of $N$ are transverse when the
inclusion of $M$ is transverse to $Z$, that is, $T_qM + T_qZ = T_qN$ at each $q \in M \cap Z$. -/
@[book "def:pou-transverse"]
def AreTransverse {j k : ℕ} (S Z : Set N) [ChartedSpace (EuclideanSpace ℝ (Fin j)) S]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) Z] : Prop :=
  IsTransverse (k := k) (𝓡 j) I' (Subtype.val : S → N) Z

end Maps

end Math3.G4
