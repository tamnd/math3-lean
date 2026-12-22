/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.ContinuousMap.Weierstrass
import Math3.Core
import Math3.N7.Ch01BanachSpaces

/-!
# N7 Chapter 2: Hilbert spaces and orthogonal projection

The statements of Chapter 2 of N7 Functional Analysis. The field `𝕂` of the book, which is `ℝ` or
`ℂ`, is a field `𝕜` with `RCLike 𝕜`. A Hilbert space is an `InnerProductSpace 𝕜 H` with
`CompleteSpace H`. As in the book, the inner product is conjugate linear in the first variable.
All the statements of the chapter with a label are stated here.
-/

namespace Math3.N7

open Filter Topology Submodule
open scoped InnerProductSpace ENNReal

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]

/-! ### The parallelogram law -/

/-- The norm of a normed space `X` satisfies the parallelogram law if
`‖x + y‖² + ‖x - y‖² = 2 ‖x‖² + 2 ‖y‖²` for all `x` and `y` in `X`. -/
@[book "def:hilb-parallelogram-law"]
def HilbParallelogramLaw (X : Type v) [NormedAddCommGroup X] : Prop :=
  ∀ x y : X, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2

/-- A function `ip` of two variables is an inner product on `X` that gives the norm of `X`: it is
linear in the second variable, `ip y x` is the conjugate of `ip x y`, and `ip x x = ‖x‖²`. -/
structure HilbIsInner (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (ip : X → X → 𝕜) : Prop where
  conj_symm : ∀ x y, starRingEnd 𝕜 (ip y x) = ip x y
  add_right : ∀ x y z, ip x (y + z) = ip x y + ip x z
  smul_right : ∀ (c : 𝕜) x y, ip x (c • y) = c * ip x y
  self : ∀ x, ip x x = ((‖x‖ ^ 2 : ℝ) : 𝕜)

/-- **Theorem (Jordan and von Neumann).** Let `X` be a normed space over `𝕂`. There is an inner
product on `X` with `⟨x, x⟩ = ‖x‖²` for all `x` if and only if the norm satisfies the parallelogram
law. The inner product is then given by the polarization formulas.

In Lean: the polarization formulas for `ℝ` and `ℂ` are one formula, since `RCLike.I` is `0` for `ℝ`
and `i` for `ℂ`. -/
@[book "thm:hilb-jordan-von-neumann"]
theorem hilb_jordan_von_neumann (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    ((∃ ip : X → X → 𝕜, HilbIsInner 𝕜 ip) ↔ HilbParallelogramLaw X) ∧
    ∀ ip : X → X → 𝕜, HilbIsInner 𝕜 ip → ∀ x y, ip x y =
      ((‖x + y‖ : 𝕜) ^ 2 - (‖x - y‖ : 𝕜) ^ 2 +
        ((‖x - (RCLike.I : 𝕜) • y‖ : 𝕜) ^ 2 - (‖x + (RCLike.I : 𝕜) • y‖ : 𝕜) ^ 2) *
          (RCLike.I : 𝕜)) / 4 := by
  have key : ∀ ip : X → X → 𝕜, HilbIsInner 𝕜 ip →
      ∃ I : InnerProductSpace 𝕜 X, I.toNormedSpace = ‹NormedSpace 𝕜 X› ∧ I.inner = ip := by
    intro ip h
    refine ⟨{ ‹NormedSpace 𝕜 X› with
      inner := ip
      norm_sq_eq_re_inner := fun x => by rw [h.self, RCLike.ofReal_re]
      conj_inner_symm := h.conj_symm
      add_left := fun x y z => by
        rw [← h.conj_symm, h.add_right, map_add, h.conj_symm, h.conj_symm]
      smul_left := fun x y r => by
        rw [← h.conj_symm, h.smul_right, map_mul, h.conj_symm] }, rfl, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨ip, h⟩ x y
    obtain ⟨I, -, -⟩ := key ip h
    have := parallelogram_law_with_norm 𝕜 x y
    linarith
  · intro h
    let I : InnerProductSpace 𝕜 X := InnerProductSpace.ofNorm 𝕜 fun x y => by
      have := h x y
      linarith
    exact ⟨I.inner, fun x y => I.conj_inner_symm x y, fun x y z => inner_add_right x y z,
      fun c x y => inner_smul_right x y c, fun x => by
        rw [RCLike.ofReal_pow]
        exact inner_self_eq_norm_sq_to_K x⟩
  · intro ip h x y
    obtain ⟨I, hI, rfl⟩ := key ip h
    subst hI
    exact inner_eq_sum_norm_sq_div_four x y

/-! ### Orthogonal projection -/

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Theorem (orthogonal decomposition).** Let `M` be a closed subspace of a Hilbert space `H`.
Then `Mᗮ` is a closed subspace, and each `x` in `H` has exactly one form `x = m + z` with `m` in `M`
and `z` in `Mᗮ`. The vector `m` is the point of `M` nearest to `x`, and `‖x‖² = ‖m‖² + ‖z‖²`.

In Lean: that `m` is the nearest point is written as `‖x - m‖ < ‖x - m'‖` for every other point `m'`
of `M`. -/
@[book "thm:hilb-decomposition"]
theorem hilb_decomposition [CompleteSpace H] (M : Submodule 𝕜 H) (hM : IsClosed (M : Set H)) :
    IsClosed (Mᗮ : Set H) ∧
    (∀ x : H, ∃! p : H × H, p.1 ∈ M ∧ p.2 ∈ Mᗮ ∧ x = p.1 + p.2) ∧
    ∀ x m z : H, m ∈ M → z ∈ Mᗮ → x = m + z →
      (∀ m' ∈ M, m' ≠ m → ‖x - m‖ < ‖x - m'‖) ∧ ‖x‖ ^ 2 = ‖m‖ ^ 2 + ‖z‖ ^ 2 := by
  have : CompleteSpace M := hM.completeSpace_coe
  have pyth : ∀ m z : H, m ∈ M → z ∈ Mᗮ → ‖m + z‖ ^ 2 = ‖m‖ ^ 2 + ‖z‖ ^ 2 := by
    intro m z hm hz
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) m z (hz m hm)
    simpa only [sq] using this
  refine ⟨M.isClosed_orthogonal, fun x => ?_, ?_⟩
  · refine ⟨(M.starProjection x, x - M.starProjection x), ⟨M.starProjection_apply_mem x,
      M.sub_starProjection_mem_orthogonal x, by simp⟩, ?_⟩
    rintro ⟨m, z⟩ ⟨hm, hz, h⟩
    have h1 : M.starProjection x = m := by
      refine eq_starProjection_of_mem_orthogonal hm ?_
      rw [h, add_sub_cancel_left]
      exact hz
    rw [h1, h, add_sub_cancel_left]
  · rintro x m z hm hz rfl
    refine ⟨fun m' hm' hne => ?_, pyth m z hm hz⟩
    have h1 := pyth (m - m') z (M.sub_mem hm hm') hz
    rw [show m - m' + z = m + z - m' by abel] at h1
    have h2 : 0 < ‖m - m'‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) 2
    rw [add_sub_cancel_left]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

/-- **Proposition (properties of the projection).** Let `M ≠ 0` be a closed subspace of a Hilbert
space `H`, and `P = P_M`.

1. `P` is linear, `P² = P`, the range of `P` is `M` and the kernel of `P` is `Mᗮ`.
2. `‖P x‖ ≤ ‖x‖` for all `x`, with equality for `x` in `M`. So `P` is bounded, and its norm is `1`.
3. `⟨P x, y⟩ = ⟨x, P y⟩` for all `x` and `y`.
4. `Mᗮ` is closed, and `I - P` is the projection on `Mᗮ`.

In Lean: `P_M` is Mathlib's `Submodule.starProjection`, a continuous linear map of `H` into `H`. A
closed subspace of a Hilbert space is a subspace that is complete. -/
@[book "prop:hilb-projection-operator"]
theorem hilb_projection_operator (M : Submodule 𝕜 H) [CompleteSpace M] (hM : M ≠ ⊥) :
    (M.starProjection ∘L M.starProjection = M.starProjection ∧
      M.starProjection.range = M ∧ M.starProjection.ker = Mᗮ) ∧
    ((∀ x, ‖M.starProjection x‖ ≤ ‖x‖) ∧ (∀ x ∈ M, ‖M.starProjection x‖ = ‖x‖) ∧
      ‖M.starProjection‖ = 1) ∧
    (∀ x y : H, ⟪M.starProjection x, y⟫_𝕜 = ⟪x, M.starProjection y⟫_𝕜) ∧
    IsClosed (Mᗮ : Set H) ∧ ContinuousLinearMap.id 𝕜 H - M.starProjection = Mᗮ.starProjection := by
  refine ⟨⟨M.isIdempotentElem_starProjection, M.range_starProjection, M.ker_starProjection⟩,
    ⟨M.norm_starProjection_apply_le, fun x hx => M.norm_starProjection_apply hx, ?_⟩,
    M.inner_starProjection_left_eq_right, M.isClosed_orthogonal, M.starProjection_orthogonal.symm⟩
  refine le_antisymm M.starProjection_norm_le ?_
  obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff M).mp hM
  have h1 := M.starProjection.le_opNorm x
  rw [M.norm_starProjection_apply hx] at h1
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.mpr h0)

/-- **Proposition (the double complement).** Let `M` be a subspace of a Hilbert space `H`, closed or
not. Then `Mᗮᗮ` is the closure of `M`. In particular, `M` is dense in `H` if and only if
`Mᗮ = 0`. -/
@[book "prop:hilb-perp-perp"]
theorem hilb_perp_perp [CompleteSpace H] (M : Submodule 𝕜 H) :
    ((Mᗮᗮ : Submodule 𝕜 H) : Set H) = closure (M : Set H) ∧
      (Dense (M : Set H) ↔ Mᗮ = ⊥) := by
  refine ⟨by rw [M.orthogonal_orthogonal_eq_closure, M.topologicalClosure_coe], ?_⟩
  rw [← M.topologicalClosure_eq_top_iff, Submodule.dense_iff_topologicalClosure_eq_top]

/-! ### The functionals of a Hilbert space -/

/-- **Theorem (Riesz and Fréchet).** Let `H` be a Hilbert space and `f` a bounded linear functional
on `H`. Then there is exactly one `y` in `H` with `f(x) = ⟨y, x⟩` for all `x` in `H`, and
`‖f‖ = ‖y‖`. -/
@[book "thm:hilb-riesz-frechet"]
theorem hilb_riesz_frechet [CompleteSpace H] (f : StrongDual 𝕜 H) :
    (∃! y : H, ∀ x, f x = ⟪y, x⟫_𝕜) ∧ ∀ y : H, (∀ x, f x = ⟪y, x⟫_𝕜) → ‖f‖ = ‖y‖ := by
  refine ⟨⟨(InnerProductSpace.toDual 𝕜 H).symm f,
    fun x => InnerProductSpace.toDual_symm_apply.symm, fun y hy => ?_⟩, fun y hy => ?_⟩
  · rw [LinearIsometryEquiv.eq_symm_apply]
    exact ContinuousLinearMap.ext fun x => (hy x).symm
  · have h : f = InnerProductSpace.toDual 𝕜 H y := ContinuousLinearMap.ext hy
    rw [h, LinearIsometryEquiv.norm_map]

/-- **Corollary (the functionals of a Hilbert space).** Let `H` be a Hilbert space, and let `J` map
`y` to the functional `⟨y, ·⟩`. Then `J` is a bijection from `H` onto the bounded linear functionals
on `H`. It is conjugate linear, and `‖J y‖ = ‖y‖` for all `y`. -/
@[book "cor:hilb-dual"]
theorem hilb_dual [CompleteSpace H] (J : H → StrongDual 𝕜 H) (hJ : ∀ y x, J y x = ⟪y, x⟫_𝕜) :
    Function.Bijective J ∧
    (∀ (a b : 𝕜) (y y' : H),
      J (a • y + b • y') = starRingEnd 𝕜 a • J y + starRingEnd 𝕜 b • J y') ∧
    ∀ y, ‖J y‖ = ‖y‖ := by
  have h : J = InnerProductSpace.toDual 𝕜 H := funext fun y => ContinuousLinearMap.ext (hJ y)
  subst h
  refine ⟨(InnerProductSpace.toDual 𝕜 H).bijective, fun a b y y' => ?_,
    (InnerProductSpace.toDual 𝕜 H).norm_map⟩
  rw [map_add, map_smulₛₗ, map_smulₛₗ]

/-- **Proposition (extension with the same norm).** Let `M` be a closed subspace of a Hilbert space
`H`, and let `g` be a bounded linear functional on `M`. Then exactly one bounded linear functional
`F` on `H` has `F = g` on `M` and `‖F‖ = ‖g‖`. It is `F = g ∘ P_M`.

In Lean: a closed subspace of a Hilbert space is a subspace that is complete, and `P_M` with values
in `M` is `Submodule.orthogonalProjectionOnto`. -/
@[book "prop:hilb-extension"]
theorem hilb_extension [CompleteSpace H] (M : Submodule 𝕜 H) [CompleteSpace M]
    (g : StrongDual 𝕜 M) (F : StrongDual 𝕜 H) :
    ((∀ m : M, F m = g m) ∧ ‖F‖ = ‖g‖) ↔ F = g ∘L M.orthogonalProjectionOnto := by
  have hG : ∀ m : M, (g ∘L M.orthogonalProjectionOnto) m = g m := fun m => by
    rw [ContinuousLinearMap.comp_apply, orthogonalProjectionOnto_mem_subspace_eq_self]
  have hle : ∀ F : StrongDual 𝕜 H, (∀ m : M, F m = g m) → ‖g‖ ≤ ‖F‖ := fun F hF =>
    g.opNorm_le_bound (norm_nonneg F) fun m => by
      rw [← hF m]
      exact F.le_opNorm m
  have hn : ‖g ∘L M.orthogonalProjectionOnto‖ = ‖g‖ := by
    refine le_antisymm ((g.opNorm_comp_le _).trans ?_) (hle _ hG)
    exact mul_le_of_le_one_right (norm_nonneg g) M.orthogonalProjectionOnto_norm_le
  constructor
  · rintro ⟨hF, hFn⟩
    let J := InnerProductSpace.toDual 𝕜 H
    let z : H := J.symm (g ∘L M.orthogonalProjectionOnto)
    let y : H := J.symm F
    have hz : ∀ x, ⟪z, x⟫_𝕜 = g (M.orthogonalProjectionOnto x) := fun x =>
      InnerProductSpace.toDual_symm_apply
    have hy : ∀ x, ⟪y, x⟫_𝕜 = F x := fun x => InnerProductSpace.toDual_symm_apply
    have hzM : z ∈ M := by
      rw [← M.orthogonal_orthogonal, Submodule.mem_orthogonal']
      intro x hx
      rw [hz, orthogonalProjectionOnto_eq_zero_iff.mpr hx, map_zero]
    have h0 : ⟪z, y - z⟫_𝕜 = 0 := by
      rw [← inner_conj_symm, inner_sub_left, hy, hz, hF ⟨z, hzM⟩, ← hG ⟨z, hzM⟩]
      simp
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) z (y - z) h0
    have h2 : ‖y‖ = ‖z‖ := by
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hFn, hn]
    rw [add_sub_cancel, h2] at h1
    have h3 : ‖y - z‖ = 0 := mul_self_eq_zero.mp (by linarith)
    exact J.symm.injective (sub_eq_zero.mp (norm_eq_zero.mp h3))
  · rintro rfl
    exact ⟨hG, hn⟩

/-! ### Orthonormal families -/

variable {ι : Type w}

/-- **Proposition (Bessel's inequality for families).** Let `(e_i)` be an orthonormal family in an
inner product space `H`. For each `x` in `H`, `∑ |⟨e_i, x⟩|² ≤ ‖x‖²`. So at most countably many of
the numbers `⟨e_i, x⟩` are nonzero.

In Lean: the sum of a family that is not summable is `0` by convention, so the statement also says
that the family is summable. -/
@[book "prop:hilb-bessel"]
theorem hilb_bessel {e : ι → H} (he : Orthonormal 𝕜 e) (x : H) :
    (Summable fun i => ‖⟪e i, x⟫_𝕜‖ ^ 2) ∧ ∑' i, ‖⟪e i, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 ∧
      {i | ⟪e i, x⟫_𝕜 ≠ 0}.Countable := by
  refine ⟨he.inner_products_summable x, he.tsum_inner_products_le x, ?_⟩
  refine (he.inner_products_summable x).countable_support.mono fun i hi => ?_
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)

private theorem hilb_norm_sum {e : ι → H} (he : Orthonormal 𝕜 e) (c : ι → 𝕜) (s : Finset ι) :
    ‖∑ i ∈ s, c i • e i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  have h := he.inner_sum c c s
  rw [inner_self_eq_norm_sq_to_K] at h
  have h1 : ((‖∑ i ∈ s, c i • e i‖ ^ 2 : ℝ) : 𝕜) = ((∑ i ∈ s, ‖c i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_pow, h, RCLike.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [RCLike.conj_mul, RCLike.ofReal_pow]
  exact RCLike.ofReal_injective h1

/-- **Lemma (orthogonal series).** Let `(e_k)` be an orthonormal sequence in a Hilbert space `H`,
and `(c_k)` a sequence of scalars. The series `∑ c_k e_k` converges in `H` if and only if
`∑ |c_k|² < ∞`. Then `‖∑ c_k e_k‖² = ∑ |c_k|²`, and the sum does not change if the terms are put in
another order.

In Lean: the sequences start at `0`. That a series converges means that its partial sums have a
limit, and `HasSum` says that the sum is the same in each order. -/
@[book "lem:hilb-series"]
theorem hilb_series [CompleteSpace H] {e : ℕ → H} (he : Orthonormal 𝕜 e) (c : ℕ → 𝕜) :
    ((∃ s, Tendsto (fun n => ∑ k ∈ Finset.range n, c k • e k) atTop (𝓝 s)) ↔
      Summable fun k => ‖c k‖ ^ 2) ∧
    ∀ s, Tendsto (fun n => ∑ k ∈ Finset.range n, c k • e k) atTop (𝓝 s) →
      ‖s‖ ^ 2 = ∑' k, ‖c k‖ ^ 2 ∧ HasSum (fun k => c k • e k) s := by
  have h1 : ∀ s, Tendsto (fun n => ∑ k ∈ Finset.range n, c k • e k) atTop (𝓝 s) →
      Tendsto (fun n => ∑ k ∈ Finset.range n, ‖c k‖ ^ 2) atTop (𝓝 (‖s‖ ^ 2)) := fun s hs =>
    ((hs.norm.pow 2).congr fun n => hilb_norm_sum he c _)
  have h2 : ∀ s, Tendsto (fun n => ∑ k ∈ Finset.range n, c k • e k) atTop (𝓝 s) →
      HasSum (fun k => ‖c k‖ ^ 2) (‖s‖ ^ 2) := fun s hs =>
    (hasSum_iff_tendsto_nat_of_nonneg (fun k => sq_nonneg _) _).mpr (h1 s hs)
  have h3 : (Summable fun k => ‖c k‖ ^ 2) → Summable fun k => c k • e k := fun h =>
    (he.orthogonalFamily.summable_iff_norm_sq_summable c).mpr h
  refine ⟨⟨fun ⟨s, hs⟩ => (h2 s hs).summable, fun h => ⟨_, (h3 h).hasSum.tendsto_sum_nat⟩⟩,
    fun s hs => ⟨(h2 s hs).tsum_eq.symm, ?_⟩⟩
  have h4 := (h3 (h2 s hs).summable).hasSum
  rwa [tendsto_nhds_unique h4.tendsto_sum_nat hs] at h4

/-- An orthonormal family `(e_i)` in a Hilbert space `H` is a complete orthonormal system if the
only vector orthogonal to each `e_i` is `0`. -/
@[book "def:hilb-complete-system"]
structure HilbCompleteSystem (𝕜 : Type u) [RCLike 𝕜] {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (e : ι → H) : Prop where
  orthonormal : Orthonormal 𝕜 e
  eq_zero : ∀ x, (∀ i, ⟪e i, x⟫_𝕜 = 0) → x = 0

/-- A complete orthonormal system is a Hilbert basis in the sense of Mathlib. -/
theorem HilbCompleteSystem.exists_basis [CompleteSpace H] {e : ι → H}
    (h : HilbCompleteSystem 𝕜 e) : ∃ b : HilbertBasis ι 𝕜 H, ⇑b = e := by
  have h1 : (span 𝕜 (Set.range e))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact h.eq_zero x fun i => hx (e i) (subset_span ⟨i, rfl⟩)
  exact ⟨.mkOfOrthogonalEqBot h.orthonormal h1, HilbertBasis.coe_mkOfOrthogonalEqBot _ _⟩

/-- A Hilbert basis in the sense of Mathlib is a complete orthonormal system. -/
theorem hilb_completeSystem_of_basis (b : HilbertBasis ι 𝕜 H) : HilbCompleteSystem 𝕜 b := by
  refine ⟨b.orthonormal, fun x hx => ?_⟩
  have h := b.hasSum_repr x
  refine h.unique ?_
  convert hasSum_zero with i
  rw [b.repr_apply_apply, hx i, zero_smul]

/-- **Theorem (Parseval's identity).** Let `(e_i)` be an orthonormal family in a Hilbert space `H`.
The following are equivalent.

1. The family is complete.
2. Each `x` in `H` is the sum `x = ∑ ⟨e_i, x⟩ e_i`.
3. Each `x` in `H` has `‖x‖² = ∑ |⟨e_i, x⟩|²`.
4. Each `x` and `y` in `H` have `⟨x, y⟩ = ∑ conj ⟨e_i, x⟩ ⟨e_i, y⟩`. -/
@[book "thm:hilb-parseval"]
theorem hilb_parseval [CompleteSpace H] {e : ι → H} (he : Orthonormal 𝕜 e) :
    List.TFAE [HilbCompleteSystem 𝕜 e,
      ∀ x, HasSum (fun i => ⟪e i, x⟫_𝕜 • e i) x,
      ∀ x, HasSum (fun i => ‖⟪e i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2),
      ∀ x y, HasSum (fun i => starRingEnd 𝕜 ⟪e i, x⟫_𝕜 * ⟪e i, y⟫_𝕜) ⟪x, y⟫_𝕜] := by
  tfae_have 1 → 2 := by
    intro h x
    obtain ⟨b, rfl⟩ := h.exists_basis
    simpa only [b.repr_apply_apply] using b.hasSum_repr x
  tfae_have 2 → 4 := by
    intro h x y
    have h1 := (h y).mapL (innerSL 𝕜 x)
    refine h1.congr_fun fun i => ?_
    rw [innerSL_apply_apply, inner_smul_right, inner_conj_symm, mul_comm]
  tfae_have 4 → 3 := by
    intro h x
    have h1 := (h x x).mapL (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)
    rw [RCLike.reCLM_apply, inner_self_eq_norm_sq] at h1
    refine h1.congr_fun fun i => ?_
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow]
    exact (RCLike.ofReal_re _).symm
  tfae_have 3 → 1 := by
    intro h
    refine ⟨he, fun x hx => ?_⟩
    have h1 := h x
    simp only [hx, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (h1.unique hasSum_zero))
  tfae_finish

/-- **Proposition (existence of complete systems).** Each orthonormal family in a Hilbert space `H`
is part of a complete orthonormal system. In particular, each Hilbert space `H ≠ 0` has a complete
orthonormal system.

In Lean: the complete system is a set `w` of vectors, which contains all vectors of the family. For
`H ≠ 0` this set is not empty. -/
@[book "prop:hilb-zorn"]
theorem hilb_zorn [CompleteSpace H] :
    (∀ e : ι → H, Orthonormal 𝕜 e →
      ∃ w : Set H, Set.range e ⊆ w ∧ HilbCompleteSystem 𝕜 ((↑) : w → H)) ∧
    (Nontrivial H → ∃ w : Set H, w.Nonempty ∧ HilbCompleteSystem 𝕜 ((↑) : w → H)) := by
  refine ⟨fun e he => ?_, fun hH => ?_⟩
  · obtain ⟨w, b, hw, hb⟩ := he.toSubtypeRange.exists_hilbertBasis_extension
    exact ⟨w, hw, hb ▸ hilb_completeSystem_of_basis b⟩
  · obtain ⟨w, b, hb⟩ := exists_hilbertBasis 𝕜 H
    have h := hb ▸ hilb_completeSystem_of_basis b
    refine ⟨w, Set.nonempty_iff_ne_empty.mpr fun h0 => ?_, h⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact hx (h.eq_zero x fun i => (Set.eq_empty_iff_forall_notMem.mp h0 i i.2).elim)

private theorem hilb_countable [TopologicalSpace.SeparableSpace H] {e : ι → H}
    (he : Orthonormal 𝕜 e) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (e i) (1 / 2)) ?_
    (fun i => Metric.isOpen_ball) fun i => ⟨e i, Metric.mem_ball_self (by norm_num)⟩
  intro i j hij
  refine Metric.ball_disjoint_ball ?_
  have h1 := norm_sub_sq (𝕜 := 𝕜) (e i) (e j)
  rw [he.1 i, he.1 j, he.2 hij, map_zero] at h1
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (e i - e j)]

/-- **Theorem (separable Hilbert spaces).** Let `H` be a Hilbert space. Then `H` is separable if and
only if it has a countable complete orthonormal system. In this case there is a unitary map from `H`
onto `𝕂ⁿ` for some `n`, or onto `ℓ²`.

In Lean: the system is a countable set `w` of vectors, a unitary map is a `LinearIsometryEquiv`, and
`𝕂ⁿ` with its inner product is `EuclideanSpace 𝕜 (Fin n)`. -/
@[book "thm:hilb-separable"]
theorem hilb_separable [CompleteSpace H] :
    (TopologicalSpace.SeparableSpace H ↔
      ∃ w : Set H, w.Countable ∧ HilbCompleteSystem 𝕜 ((↑) : w → H)) ∧
    (TopologicalSpace.SeparableSpace H →
      (∃ n : ℕ, Nonempty (H ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin n))) ∨
        Nonempty (H ≃ₗᵢ[𝕜] lp (fun _ : ℕ => 𝕜) 2)) := by
  refine ⟨⟨fun h => ?_, ?_⟩, fun h => ?_⟩
  · obtain ⟨w, b, hb⟩ := exists_hilbertBasis 𝕜 H
    have h1 := hb ▸ hilb_completeSystem_of_basis b
    exact ⟨w, Set.countable_coe_iff.mp (hilb_countable h1.orthonormal), h1⟩
  · rintro ⟨w, hw, h⟩
    obtain ⟨b, hb⟩ := h.exists_basis
    have h1 := b.dense_span
    rw [hb, Subtype.range_coe] at h1
    have h2 : TopologicalSpace.IsSeparable (closure (span 𝕜 w : Set H)) :=
      (hw.isSeparable.span (R := 𝕜)).closure
    rw [← Submodule.topologicalClosure_coe, h1, Submodule.top_coe] at h2
    exact TopologicalSpace.isSeparable_univ_iff.mp h2
  · obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 H
    have hc : Countable w := hilb_countable b.orthonormal
    rcases finite_or_infinite w with hf | hi
    · have := Fintype.ofFinite w
      have h1 : FiniteDimensional 𝕜 H := b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
      exact .inl ⟨_, ⟨(stdOrthonormalBasis 𝕜 H).repr⟩⟩
    · obtain ⟨f⟩ := nonempty_equiv_of_countable (α := ℕ) (β := w)
      have h1 : ⊤ ≤ (span 𝕜 (Set.range (b ∘ f))).topologicalClosure := by
        rw [f.surjective.range_comp, b.dense_span]
      exact .inr ⟨(HilbertBasis.mk (b.orthonormal.comp f f.injective) h1).repr⟩

/-- **Proposition (the sum of the inverse squares).** `∑ 1 / n² = π² / 6`, with `n = 1, 2, 3, …`.

In Lean: the terms are numbered from `0`. -/
@[book "prop:hilb-basel"]
theorem hilb_basel : HasSum (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa using h

/-! ### The Lax-Milgram theorem -/

section LaxMilgram

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Let `H` be a real Hilbert space and `a` a bilinear form on `H`. The form is bounded with the
constant `C` if `|a(u, v)| ≤ C ‖u‖ ‖v‖` for all `u` and `v`. -/
@[book "def:hilb-coercive"]
def HilbFormBounded (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (C : ℝ) : Prop :=
  ∀ u v, |a u v| ≤ C * ‖u‖ * ‖v‖

/-- A bounded bilinear form `a` is a coercive bilinear form with the constant `α > 0` if
`a(u, u) ≥ α ‖u‖²` for all `u` in `H`.

In Lean: the constants `C` and `α` of the book are parameters, since the later statements use them.
That the form is bounded is a separate condition. -/
@[book "def:hilb-coercive"]
def HilbCoercive (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ u, α * ‖u‖ ^ 2 ≤ a u u

/-- **Theorem (Lax and Milgram).** Let `H` be a real Hilbert space, `a` a coercive bilinear form on
`H` with the constants `C` and `α`, and `ℓ` a bounded linear functional on `H`. Then there is
exactly one `u` in `H` with `a(u, v) = ℓ(v)` for all `v` in `H`, and `‖u‖ ≤ ‖ℓ‖ / α`. -/
@[book "thm:hilb-lax-milgram"]
theorem hilb_lax_milgram [CompleteSpace H] {a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} {C α : ℝ}
    (hC : HilbFormBounded a C) (hα : HilbCoercive a α) (l : StrongDual ℝ H) :
    (∃! u, ∀ v, a u v = l v) ∧ ∀ u, (∀ v, a u v = l v) → ‖u‖ ≤ ‖l‖ / α := by
  let B : H →L[ℝ] H →L[ℝ] ℝ := a.mkContinuous₂ C hC
  have hB : IsCoercive B := ⟨α, hα.1, fun u => by
    have h := hα.2 u
    rw [sq, ← mul_assoc] at h
    exact h⟩
  refine ⟨⟨hB.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ H).symm l),
    fun v => ?_, fun u hu => ?_⟩, fun u hu => ?_⟩
  · have h := hB.continuousLinearEquivOfBilin_apply
      (hB.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ H).symm l)) v
    rw [ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply] at h
    exact h.symm
  · rw [ContinuousLinearEquiv.eq_symm_apply]
    refine (hB.unique_continuousLinearEquivOfBilin fun w => ?_).symm
    rw [InnerProductSpace.toDual_symm_apply]
    exact (hu w).symm
  · rw [le_div_iff₀ hα.1]
    rcases (norm_nonneg u).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact norm_nonneg l
    · refine le_of_mul_le_mul_right ?_ h0
      calc ‖u‖ * α * ‖u‖ = α * ‖u‖ ^ 2 := by ring
        _ ≤ l u := hu u ▸ hα.2 u
        _ ≤ ‖l‖ * ‖u‖ := (le_abs_self _).trans (l.le_opNorm u)

/-- **Proposition (the Galerkin method).** Let `H`, `a` and `ℓ` be as in the theorem of Lax and
Milgram, with the solution `u`, and let `V` be a subspace of `H` of finite dimension.

1. There is exactly one `u_V` in `V` with `a(u_V, v) = ℓ(v)` for all `v` in `V`.
2. `a(u - u_V, v) = 0` for all `v` in `V`.
3. `‖u - u_V‖ ≤ (C / α) dist(u, V)`.

In Lean: the distance from `u` to `V` is the infimum of `‖u - v‖` over `v` in `V`. -/
@[book "prop:hilb-galerkin"]
theorem hilb_galerkin {a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} {C α : ℝ}
    (hC : HilbFormBounded a C) (hα : HilbCoercive a α) (l : StrongDual ℝ H) {u : H}
    (hu : ∀ v, a u v = l v) (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    (∃! uV : V, ∀ v : V, a uV v = l v) ∧
    ∀ uV : V, (∀ v : V, a uV v = l v) →
      (∀ v : V, a (u - uV) v = 0) ∧ ‖u - uV‖ ≤ C / α * ⨅ v : V, ‖u - v‖ := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  refine ⟨(hilb_lax_milgram (a := a.domRestrict₁₂ V V) (C := C) (α := α) (fun x y => hC x y)
    ⟨hα.1, fun x => hα.2 x⟩ (l ∘L V.subtypeL)).1, fun uV huV => ?_⟩
  have h0 : ∀ v : V, a (u - uV) v = 0 := fun v => by
    rw [map_sub, LinearMap.sub_apply, hu, huV, sub_self]
  refine ⟨h0, ?_⟩
  rw [← V.starProjection_minimal u]
  let p : V := V.orthogonalProjectionOnto u
  have hp : V.starProjection u = p := rfl
  rw [hp, div_mul_eq_mul_div, le_div_iff₀ hα.1]
  have h1 : a (u - uV) (u - uV) = a (u - uV) (u - p) := by
    have h2 : (u - uV : H) = (u - p) + ((p - uV : V) : H) := by
      rw [Submodule.coe_sub]
      abel
    conv_lhs => rw [h2, map_add (a _), ← h2, h0, add_zero]
  rcases (norm_nonneg (u - uV : H)).eq_or_lt with h2 | h2
  · rw [← h2, zero_mul]
    have h3 := hC (u - p) (u - p)
    rcases (norm_nonneg (u - p : H)).eq_or_lt with h4 | h4
    · rw [← h4, mul_zero]
    · exact (pos_of_mul_pos_left ((mul_pos hα.1 (pow_pos h4 2)).trans_le
        ((hα.2 _).trans ((le_abs_self _).trans h3))) h4.le).le
  · refine le_of_mul_le_mul_right ?_ h2
    calc ‖(u - uV : H)‖ * α * ‖(u - uV : H)‖ = α * ‖(u - uV : H)‖ ^ 2 := by ring
      _ ≤ a (u - uV) (u - p) := h1 ▸ hα.2 _
      _ ≤ C * ‖(u - uV : H)‖ * ‖(u - p : H)‖ := (le_abs_self _).trans (hC _ _)
      _ = C * ‖(u - p : H)‖ * ‖(u - uV : H)‖ := by ring

end LaxMilgram

/-! ### The space `H₀¹` -/

section SpaceH01

open MeasureTheory Set

private theorem hilb_Lp_interval {E : Type v} [NormedAddCommGroup E] (f : Lp E 2 unitVol) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) : IntervalIntegrable f volume x y := by
  have h1 : IntegrableOn f (Icc 0 1) volume := (Lp.memLp f).integrable one_le_two
  rw [intervalIntegrable_iff]
  exact h1.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hx hy))

private theorem hilb_prim_deriv {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Lp E 2 unitVol) :
    ∀ᵐ x ∂unitVol, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, f y) (f x) x := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(hilb_Lp_interval f (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)).ae_hasDerivAt_integral] with x h1 h2
  rw [uIcc_of_le zero_le_one] at h1
  exact h1 h2 0 (left_mem_Icc.mpr zero_le_one)

private theorem hilb_ae_Ioo : ∀ᵐ x ∂unitVol, x ∈ Ioo (0 : ℝ) 1 := by
  have h3 : unitVol = (volume : Measure ℝ).restrict (Ioo 0 1) :=
    (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
  rw [h3]
  exact ae_restrict_mem measurableSet_Ioo

private theorem hilb_unit_interval (g : ℝ → ℝ) : ∫ x, g x ∂unitVol = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private theorem hilb_real_inner (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by
  simp [mul_comm]

private theorem hilb_ac_diff {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1) :
    ∀ᵐ x ∂unitVol, DifferentiableAt ℝ f x := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have h := hf.ae_differentiableAt
  rwa [uIcc_of_le zero_le_one] at h

/-- The space `H₀¹` as a subspace of the functions `ℝ → ℝ`: the functions that are absolutely
continuous on `[0, 1]`, with the derivative in `L²[0, 1]` and with the value `0` at `0` and at `1`.
Outside `[0, 1]` the function is `0`, so an element is given by its values on `[0, 1]`. -/
def hilbH01Sub : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | AbsolutelyContinuousOnInterval f 0 1 ∧ MemLp (deriv f) 2 unitVol ∧
    f 0 = 0 ∧ f 1 = 0 ∧ ∀ x ∉ Icc (0 : ℝ) 1, f x = 0}
  add_mem' := by
    rintro f g ⟨f1, f2, f3, f4, f5⟩ ⟨g1, g2, g3, g4, g5⟩
    refine ⟨f1.add g1, (f2.add g2).ae_eq ?_, ?_, ?_, fun x hx => ?_⟩
    · filter_upwards [hilb_ac_diff f1, hilb_ac_diff g1] with x h1 h2
      exact (deriv_add h1 h2).symm
    · rw [Pi.add_apply, f3, g3, add_zero]
    · rw [Pi.add_apply, f4, g4, add_zero]
    · rw [Pi.add_apply, f5 x hx, g5 x hx, add_zero]
  zero_mem' := by
    have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ => (0 : ℝ)) 0 1 :=
      (contDiff_const.contDiffOn).absolutelyContinuousOnInterval
    have h2 : deriv (0 : ℝ → ℝ) = 0 := funext fun x => deriv_const x 0
    exact ⟨h1, by rw [h2]; exact MemLp.zero, rfl, rfl, fun x _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨f1, f2, f3, f4, f5⟩
    have h2 : deriv (c • f) = fun x => c * deriv f x := funext fun x => deriv_const_mul_field c
    refine ⟨f1.const_mul c, h2 ▸ f2.const_mul c, ?_, ?_, fun x hx => ?_⟩
    · rw [Pi.smul_apply, f3, smul_zero]
    · rw [Pi.smul_apply, f4, smul_zero]
    · rw [Pi.smul_apply, f5 x hx, smul_zero]

/-- The space `H₀¹` of the absolutely continuous functions `f` on `[0, 1]` with `f' ∈ L²[0, 1]` and
`f(0) = f(1) = 0`. It gets the inner product `⟨f, g⟩ = ∫₀¹ f' g'` below. -/
def HilbH01 : Type := hilbH01Sub

instance : AddCommGroup HilbH01 := inferInstanceAs (AddCommGroup hilbH01Sub)

instance : Module ℝ HilbH01 := inferInstanceAs (Module ℝ hilbH01Sub)

/-- The function of an element of `H₀¹`. -/
def HilbH01.toFun (f : HilbH01) : ℝ → ℝ := Subtype.val (p := fun g => g ∈ hilbH01Sub) f

instance : CoeFun HilbH01 fun _ => ℝ → ℝ := ⟨HilbH01.toFun⟩

theorem HilbH01.mem (f : HilbH01) : f.toFun ∈ hilbH01Sub :=
  Subtype.property (p := fun g => g ∈ hilbH01Sub) f

/-- The map `f ↦ f'` from `H₀¹` to `L²[0, 1]`. -/
noncomputable def hilbH01Deriv : HilbH01 →ₗ[ℝ] Lp ℝ 2 unitVol where
  toFun f := f.mem.2.1.toLp (deriv f)
  map_add' f g := by
    refine (MemLp.toLp_congr _ (f.mem.2.1.add g.mem.2.1) ?_).trans (MemLp.toLp_add _ _)
    filter_upwards [hilb_ac_diff f.mem.1, hilb_ac_diff g.mem.1] with x h1 h2
    exact deriv_add h1 h2
  map_smul' c f := by
    refine (MemLp.toLp_congr _ (f.mem.2.1.const_smul c) (ae_of_all _ fun x => ?_)).trans
      (MemLp.toLp_const_smul _ _)
    exact deriv_const_mul_field c

private theorem hilb_h01_coe (f : HilbH01) : hilbH01Deriv f =ᵐ[unitVol] deriv f :=
  f.mem.2.1.coeFn_toLp

private theorem hilb_h01_prim (f : HilbH01) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..x, hilbH01Deriv f y = f x := by
  have h1 : uIcc 0 x ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hx.2
  have h2 := (f.mem.1.mono h1).integral_deriv_eq_sub
  have h3 : ∫ y in (0 : ℝ)..x, hilbH01Deriv f y = ∫ y in (0 : ℝ)..x, deriv f y := by
    refine intervalIntegral.integral_congr_ae ?_
    have h4 := hilb_h01_coe f
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at h4
    filter_upwards [h4] with y h5 h6
    rw [uIoc_of_le hx.1] at h6
    exact h5 ⟨h6.1.le, h6.2.trans hx.2⟩
  have h4 : f.toFun 0 = 0 := f.mem.2.2.1
  rw [h3, h2, h4, sub_zero]

private theorem hilb_h01_injective {f : HilbH01} (hf : hilbH01Deriv f = 0) : f = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  change f.toFun x = 0
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [← hilb_h01_prim f hx, hf]
    have h1 : ∫ y in (0 : ℝ)..x, (0 : Lp ℝ 2 unitVol) y = ∫ y in (0 : ℝ)..x, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h4 := Lp.coeFn_zero ℝ 2 unitVol
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at h4
      filter_upwards [h4] with y h5 h6
      rw [uIoc_of_le hx.1] at h6
      exact h5 ⟨h6.1.le, h6.2.trans hx.2⟩
    rw [h1, intervalIntegral.integral_zero]
  · exact f.mem.2.2.2.2 x hx

/-- The inner product `⟨f, g⟩ = ∫₀¹ f' g'` of `H₀¹`, as the inner product of `f'` and `g'` in
`L²[0, 1]`. -/
@[reducible] noncomputable def hilbH01Core : InnerProductSpace.Core ℝ HilbH01 where
  inner f g := ⟪hilbH01Deriv f, hilbH01Deriv g⟫_ℝ
  conj_inner_symm f g := inner_conj_symm _ _
  re_inner_nonneg f := inner_self_nonneg
  add_left f g h := by rw [map_add, inner_add_left]
  smul_left f g c := by rw [map_smul, inner_smul_left]
  definite f hf := hilb_h01_injective (inner_self_eq_zero.mp hf)

noncomputable instance : NormedAddCommGroup HilbH01 := hilbH01Core.toNormedAddCommGroup

noncomputable instance : InnerProductSpace ℝ HilbH01 := InnerProductSpace.ofCore hilbH01Core.toCore

private theorem hilb_h01_inner (f g : HilbH01) :
    ⟪f, g⟫_ℝ = ⟪hilbH01Deriv f, hilbH01Deriv g⟫_ℝ := rfl

private theorem hilb_h01_norm (f : HilbH01) : ‖hilbH01Deriv f‖ = ‖f‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hilb_h01_inner]

/-- The function `1` in `L²[0, 1]`. -/
private noncomputable def hilbUnitOne : Lp ℝ 2 unitVol :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top unitVol _) (1 : ℝ)

private theorem hilb_unit_one_inner (g : Lp ℝ 2 unitVol) :
    ⟪hilbUnitOne, g⟫_ℝ = ∫ x in (0 : ℝ)..1, g x := by
  rw [hilbUnitOne, L2.inner_indicatorConstLp_one, Measure.restrict_univ, hilb_unit_interval]

private theorem hilb_h01_range :
    range hilbH01Deriv = {g : Lp ℝ 2 unitVol | ⟪hilbUnitOne, g⟫_ℝ = 0} := by
  ext g
  change g ∈ range hilbH01Deriv ↔ ⟪hilbUnitOne, g⟫_ℝ = 0
  rw [hilb_unit_one_inner]
  constructor
  · rintro ⟨f, rfl⟩
    rw [hilb_h01_prim f (right_mem_Icc.mpr zero_le_one)]
    exact f.mem.2.2.2.1
  · intro hg
    set F : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun x => ∫ y in (0 : ℝ)..x, g y with hF
    have e1 : EqOn (fun x => ∫ y in (0 : ℝ)..x, g y) F (Icc 0 1) := fun x hx =>
      (indicator_of_mem hx fun x => ∫ y in (0 : ℝ)..x, g y).symm
    have d1 : g =ᵐ[unitVol] deriv F := by
      filter_upwards [hilb_prim_deriv g, hilb_ae_Ioo] with x h1 h2
      have h3 : F =ᶠ[𝓝 x] fun x => ∫ y in (0 : ℝ)..x, g y :=
        (e1.eventuallyEq_of_mem (Icc_mem_nhds h2.1 h2.2)).symm
      exact (h1.congr_of_eventuallyEq h3).deriv.symm
    have m1 : F ∈ hilbH01Sub := by
      refine ⟨?_, (Lp.memLp g).ae_eq d1, ?_, ?_, fun x hx => indicator_of_notMem hx _⟩
      · refine ((hilb_Lp_interval g (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr
          zero_le_one)).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).congr ?_
        rwa [uIcc_of_le zero_le_one]
      · rw [← e1 (left_mem_Icc.mpr zero_le_one)]
        exact intervalIntegral.integral_same
      · rw [← e1 (right_mem_Icc.mpr zero_le_one)]
        exact hg
    let f : HilbH01 := ⟨F, m1⟩
    exact ⟨f, Lp.ext ((hilb_h01_coe f).trans d1.symm)⟩

/-- The function `1` on `[0, a]` and `0` on `(a, 1]`, minus its mean value `a`. -/
private theorem hilb_h01_step {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : ∃ h : Lp ℝ 2 unitVol,
    ‖h‖ ^ 2 = a * (1 - a) ∧ ∀ f : HilbH01, ⟪h, hilbH01Deriv f⟫_ℝ = f a := by
  set A : Lp ℝ 2 unitVol :=
    indicatorConstLp 2 (measurableSet_Icc (a := 0) (b := a)) (measure_ne_top unitVol _) (1 : ℝ)
    with hA
  have s1 : Icc 0 a ∩ Icc (0 : ℝ) 1 = Icc 0 a :=
    inter_eq_left.mpr (Icc_subset_Icc_right ha.2)
  have r1 : unitVol.real (Icc 0 a) = a := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Icc, s1, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal ha.1]
  have r2 : unitVol.real univ = 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one]
  have n1 : ⟪A, A⟫_ℝ = a := by
    rw [hA, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_self, r1]
  have n2 : ⟪A, hilbUnitOne⟫_ℝ = a := by
    rw [hA, hilbUnitOne, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_univ, r1]
  have n3 : ⟪hilbUnitOne, hilbUnitOne⟫_ℝ = 1 := by
    rw [hilbUnitOne, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_self, r2]
  refine ⟨A - a • hilbUnitOne, ?_, fun f => ?_⟩
  · rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, n1,
      inner_smul_right, inner_smul_left, inner_smul_right, n2, n3, RCLike.conj_to_real]
    ring
  · have h1 : ⟪hilbUnitOne, hilbH01Deriv f⟫_ℝ = 0 := by
      have h2 : hilbH01Deriv f ∈ range hilbH01Deriv := ⟨f, rfl⟩
      rwa [hilb_h01_range] at h2
    rw [inner_sub_left, inner_smul_left, h1, mul_zero, sub_zero, hA, L2.inner_indicatorConstLp_one,
      Measure.restrict_restrict_of_subset (Icc_subset_Icc_right ha.2),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.1, hilb_h01_prim f ha]

/-- **Proposition (the space `H₀¹`).** Let `H₀¹` be the space of the absolutely continuous functions
`f` on `[0, 1]` with `f' ∈ L²[0, 1]` and `f(0) = f(1) = 0`.

1. The form `⟨f, g⟩ = ∫₀¹ f' g'` is an inner product on `H₀¹`.
2. For each `f ∈ H₀¹` and `a ∈ [0, 1]`, `|f(a)| ≤ √(a (1 - a)) ‖f‖`, and `∫₀¹ f² ≤ ‖f‖² / 6`.
3. `H₀¹` is complete, so it is a real Hilbert space.

In Lean: the space is the type `HilbH01` with the instance `InnerProductSpace ℝ HilbH01`, and the
first part gives the formula for its inner product. -/
@[book "prop:hilb-h01"]
theorem hilb_h01 :
    (∀ f g : HilbH01, ⟪f, g⟫_ℝ = ∫ x in (0 : ℝ)..1, deriv f x * deriv g x) ∧
    (∀ f : HilbH01, (∀ a ∈ Icc (0 : ℝ) 1, |f a| ≤ √(a * (1 - a)) * ‖f‖) ∧
      ∫ x in (0 : ℝ)..1, f x ^ 2 ≤ 1 / 6 * ‖f‖ ^ 2) ∧
    CompleteSpace HilbH01 := by
  have key : ∀ f : HilbH01, ∀ a ∈ Icc (0 : ℝ) 1, |f a| ≤ √(a * (1 - a)) * ‖f‖ := by
    intro f a ha
    obtain ⟨h, h1, h2⟩ := hilb_h01_step ha
    rw [← h2 f, ← h1, Real.sqrt_sq (norm_nonneg h), ← hilb_h01_norm f]
    exact abs_real_inner_le_norm _ _
  refine ⟨fun f g => ?_, fun f => ⟨key f, ?_⟩, ?_⟩
  · rw [hilb_h01_inner, L2.inner_def, ← hilb_unit_interval]
    refine integral_congr_ae ?_
    filter_upwards [hilb_h01_coe f, hilb_h01_coe g] with x h1 h2
    rw [h1, h2, hilb_real_inner]
  · have c1 : ContinuousOn f.toFun (uIcc 0 1) := f.mem.1.continuousOn
    have h1 : ∫ x in (0 : ℝ)..1, f x ^ 2 ≤ ∫ x in (0 : ℝ)..1, (x - x ^ 2) * ‖f‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on zero_le_one (c1.pow 2).intervalIntegrable
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
      have h2 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (key f x hx) 2
      rw [sq_abs, mul_pow, Real.sq_sqrt h2] at h3
      calc f x ^ 2 ≤ x * (1 - x) * ‖f‖ ^ 2 := h3
        _ = (x - x ^ 2) * ‖f‖ ^ 2 := by ring
    refine h1.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id, integral_pow]
    norm_num
  · let D : HilbH01 →ₗᵢ[ℝ] Lp ℝ 2 unitVol := ⟨hilbH01Deriv, hilb_h01_norm⟩
    refine D.isometry.isUniformInducing.completeSpace (IsClosed.isComplete ?_)
    have h1 : range D = {g : Lp ℝ 2 unitVol | ⟪hilbUnitOne, g⟫_ℝ = 0} := hilb_h01_range
    rw [h1]
    exact isClosed_eq (by fun_prop) continuous_const

/-- **Weak solution.** Let `f ∈ L²[0, 1]`. A weak solution of `-u'' + u = f` with `u(0) = u(1) = 0`
is a function `u ∈ H₀¹` with `∫₀¹ (u' v' + u v) = ∫₀¹ f v` for all `v ∈ H₀¹`. -/
@[book "def:hilb-weak-solution"]
def HilbWeakSolution (f : Lp ℝ 2 unitVol) (u : HilbH01) : Prop :=
  ∀ v : HilbH01, ∫ x in (0 : ℝ)..1, (deriv u x * deriv v x + u x * v x) =
    ∫ x in (0 : ℝ)..1, f x * v x

end SpaceH01

/-! ### The trigonometric system -/

section Trigonometric

open MeasureTheory Set

/-- The measure `dx / (2π)` on the interval `[-π, π]`, which gives `L²[-π, π]` the inner product
`⟨f, g⟩ = (1 / 2π) ∫ conj f g`. -/
noncomputable abbrev hilbTrigVol : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)

private theorem hilb_two_pi_pos : 0 < 2 * Real.pi := by positivity

private theorem hilb_trig_restrict : (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi) =
    (volume : Measure ℝ).restrict (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) := by
  have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h1]
  exact (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm

section

local instance hilbTrigFact : Fact (0 < 2 * Real.pi) := ⟨hilb_two_pi_pos⟩

attribute [local instance] Measure.Subtype.measureSpace in
/-- The quotient map from the interval to the circle and the map back preserve the measures. -/
private theorem hilb_trig_maps :
    MeasurePreserving ((↑) : ℝ → AddCircle (2 * Real.pi)) hilbTrigVol AddCircle.haarAddCircle ∧
    MeasurePreserving (fun z : AddCircle (2 * Real.pi) =>
      (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) z : ℝ)) AddCircle.haarAddCircle hilbTrigVol := by
  have h0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr hilb_two_pi_pos).ne'
  have h1 : (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
      ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_smul]
  rw [h1, hilbTrigVol, hilb_trig_restrict]
  refine ⟨(AddCircle.measurePreserving_mk _ _).smul_measure _, MeasurePreserving.smul_measure ?_ _⟩
  exact (measurePreserving_subtype_coe measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc (2 * Real.pi))

end

/-- **Theorem (the trigonometric system).** The functions `e_n(x) = exp(i n x)`, `n ∈ ℤ`, form a
complete orthonormal system of `L²[-π, π]` with the inner product
`⟨f, g⟩ = (1 / 2π) ∫ conj f g`, where the integral is over `[-π, π]`.

In Lean: `hilbTrigVol` is the measure `dx / (2π)` on `[-π, π]`, and the first part gives the inner
product of its space `L²`. -/
@[book "thm:hilb-trig-complete"]
theorem hilb_trig_complete :
    (∀ f g : Lp ℂ 2 hilbTrigVol, ⟪f, g⟫_ℂ =
      1 / (2 * Real.pi) * ∫ x in (-Real.pi)..Real.pi, starRingEnd ℂ (f x) * g x) ∧
    ∃ e : ℤ → Lp ℂ 2 hilbTrigVol,
      (∀ n, e n =ᵐ[hilbTrigVol] fun x : ℝ => Complex.exp (Complex.I * n * x)) ∧
      HilbCompleteSystem ℂ e := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨hilb_two_pi_pos⟩
  obtain ⟨p1, p2⟩ := hilb_trig_maps
  refine ⟨fun f g => ?_, ?_⟩
  · have h1 : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    rw [L2.inner_def, integral_smul_measure, intervalIntegral.integral_of_le h1,
      ← integral_Icc_eq_integral_Ioc, ENNReal.toReal_inv, ENNReal.toReal_ofReal hilb_two_pi_pos.le]
    have h2 : ∀ x : ℝ, ⟪f x, g x⟫_ℂ = starRingEnd ℂ (f x) * g x := fun x => by
      rw [RCLike.inner_apply, mul_comm]
    simp only [h2]
    rw [Complex.real_smul]
    push_cast
    rw [one_div]
  · let U := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ p1
    let V := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ p2
    have hU : ∀ f, U f =ᵐ[hilbTrigVol] fun x : ℝ => f (x : AddCircle (2 * Real.pi)) := fun f =>
      Lp.coeFn_compMeasurePreserving f p1
    have hUV : ∀ x, U (V x) = x := fun x => Lp.ext <| by
      have h1 : V x =ᵐ[AddCircle.haarAddCircle] fun z =>
          x (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) z : ℝ) :=
        Lp.coeFn_compMeasurePreserving x p2
      have h2 := p1.quasiMeasurePreserving.ae_eq_comp h1
      have h3 : ∀ᵐ t ∂hilbTrigVol, t ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
        refine Measure.ae_smul_measure ?_ _
        rw [hilb_trig_restrict]
        exact ae_restrict_mem measurableSet_Ioc
      filter_upwards [hU (V x), h2, h3] with t h4 h5 h6
      rw [h4]
      refine h5.trans ?_
      change x (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (t : AddCircle (2 * Real.pi)) : ℝ) = x t
      rw [AddCircle.equivIoc_coe_eq h6]
    refine ⟨fun n => U (fourierLp 2 n), fun n => ?_, ?_, fun x hx => ?_⟩
    · have h1 := p1.quasiMeasurePreserving.ae_eq_comp (coeFn_fourierLp (T := 2 * Real.pi) 2 n)
      filter_upwards [hU (fourierLp 2 n), h1] with x h2 h3
      rw [h2]
      refine h3.trans ?_
      change fourier n (x : AddCircle (2 * Real.pi)) = _
      rw [fourier_coe_apply]
      congr 1
      have h4 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hilb_two_pi_pos.ne'
      push_cast at h4 ⊢
      field_simp
    · exact orthonormal_fourier.comp_linearIsometry U
    · have h1 : V x = 0 := by
        have h2 := hilb_completeSystem_of_basis (fourierBasis (T := 2 * Real.pi))
        refine h2.eq_zero _ fun n => ?_
        rw [coe_fourierBasis, ← U.inner_map_map, hUV]
        exact hx n
      rw [← hUV x, h1, map_zero]

end Trigonometric

/-! ### The Legendre system -/

section Legendre

open MeasureTheory Set

/-- The Lebesgue measure of the interval `[-1, 1]`. -/
noncomputable abbrev hilbSymVol : Measure ℝ :=
  (volume : Measure ℝ).restrict (Icc (-1 : ℝ) 1)

private theorem hilb_mono_memLp (𝕜 : Type u) [RCLike 𝕜] (n : ℕ) :
    MemLp (fun x : ℝ => (x : 𝕜) ^ n) 2 hilbSymVol := by
  refine MemLp.of_bound (RCLike.continuous_ofReal.pow n).aestronglyMeasurable 1 ?_
  refine (ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_
  rw [norm_pow, RCLike.norm_ofReal]
  exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)

/-- The function `x ↦ xⁿ` in `L²[-1, 1]`. -/
noncomputable def hilbMono (𝕜 : Type u) [RCLike 𝕜] (n : ℕ) : Lp 𝕜 2 hilbSymVol :=
  (hilb_mono_memLp 𝕜 n).toLp _

private theorem hilb_mono_coe (n : ℕ) :
    hilbMono 𝕜 n =ᵐ[hilbSymVol] fun x : ℝ => (x : 𝕜) ^ n := MemLp.coeFn_toLp _

private theorem hilb_mono_independent : LinearIndependent 𝕜 (hilbMono 𝕜) := by
  refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
  set p : Polynomial 𝕜 := ∑ j ∈ s, Polynomial.monomial j (g j) with hp
  have h1 : ∀ᵐ x : ℝ ∂hilbSymVol, p.eval (x : 𝕜) = 0 := by
    have h2 := Lp.coeFn_fun_finsetSum s fun j => g j • hilbMono 𝕜 j
    have h3 : ∀ᵐ x : ℝ ∂hilbSymVol, ∀ j, (g j • hilbMono 𝕜 j : Lp 𝕜 2 hilbSymVol) x =
        g j * (x : 𝕜) ^ j := ae_all_iff.mpr fun j => by
      filter_upwards [Lp.coeFn_smul (g j) (hilbMono 𝕜 j), hilb_mono_coe (𝕜 := 𝕜) j] with x h4 h5
      rw [h4, Pi.smul_apply, h5, smul_eq_mul]
    rw [hg] at h2
    filter_upwards [h2, h3, Lp.coeFn_zero 𝕜 2 hilbSymVol] with x h4 h5 h6
    rw [h6, Pi.zero_apply] at h4
    rw [hp, Polynomial.eval_finsetSum, h4]
    exact Finset.sum_congr rfl fun j _ => by rw [h5, Polynomial.eval_monomial]
  have h2 : p = 0 := by
    refine p.eq_zero_of_infinite_isRoot fun hf => ?_
    have h3 : ({x : ℝ | p.IsRoot (x : 𝕜)}).Finite :=
      hf.preimage (RCLike.ofReal_injective (K := 𝕜)).injOn
    have h4 : ∀ᵐ x : ℝ ∂hilbSymVol, x ∉ {x : ℝ | p.IsRoot (x : 𝕜)} :=
      measure_eq_zero_iff_ae_notMem.mp (h3.measure_zero _)
    have h5 : hilbSymVol ≠ 0 := by
      intro h
      have h6 : hilbSymVol univ = 0 := by rw [h]; rfl
      rw [Measure.restrict_apply_univ, Real.volume_Icc] at h6
      norm_num at h6
    have h6 : (ae hilbSymVol).NeBot := ae_neBot.mpr h5
    obtain ⟨x, h7, h8⟩ := (h1.and h4).exists
    exact h8 h7
  have h3 : p.coeff i = g i := by
    rw [hp, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_left rfl]
    · intro j _ hj
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right hj]
    · exact fun h => (h hi).elim
  rw [← h3, h2, Polynomial.coeff_zero]

private theorem hilb_poly_mem (p : Polynomial ℝ) (c : 𝕜) : ∃ b ∈ span 𝕜 (range (hilbMono 𝕜)),
    b =ᵐ[hilbSymVol] fun x : ℝ => c * ((p.eval x : ℝ) : 𝕜) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨b, h1, h2⟩ := hp
    obtain ⟨d, h3, h4⟩ := hq
    refine ⟨b + d, add_mem h1 h3, ?_⟩
    filter_upwards [Lp.coeFn_add b d, h2, h4] with x h5 h6 h7
    rw [h5, Pi.add_apply, h6, h7, Polynomial.eval_add, RCLike.ofReal_add, mul_add]
  | monomial n a =>
    refine ⟨(c * (a : 𝕜)) • hilbMono 𝕜 n, smul_mem _ _ (subset_span ⟨n, rfl⟩), ?_⟩
    filter_upwards [Lp.coeFn_smul (c * (a : 𝕜)) (hilbMono 𝕜 n), hilb_mono_coe (𝕜 := 𝕜) n]
      with x h1 h2
    rw [h1, Pi.smul_apply, h2, Polynomial.eval_monomial, RCLike.ofReal_mul, RCLike.ofReal_pow,
      smul_eq_mul, mul_assoc]

private theorem hilb_norm_I_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
  rw [RCLike.norm_I]
  split_ifs <;> norm_num

private theorem hilb_mono_dense : (span 𝕜 (range (hilbMono 𝕜))).topologicalClosure = ⊤ := by
  refine Submodule.dense_iff_topologicalClosure_eq_top.mp (dense_iff_closure_eq.mpr ?_)
  refine eq_univ_of_univ_subset ?_
  rw [← (BoundedContinuousFunction.toLp_denseRange 𝕜 hilbSymVol 𝕜 (p := 2)
    ENNReal.ofNat_ne_top).closure_range]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨g, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  set K : ℝ := (measureUnivNNReal hilbSymVol : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  set δ : ℝ := ε / (2 * (K + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun x => RCLike.re (g x))
    (RCLike.continuous_re.comp g.continuous).continuousOn (δ / 2) (by positivity)
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun x => RCLike.im (g x))
    (RCLike.continuous_im.comp g.continuous).continuousOn (δ / 2) (by positivity)
  obtain ⟨b, b1, b2⟩ := hilb_poly_mem P (1 : 𝕜)
  obtain ⟨d, d1, d2⟩ := hilb_poly_mem Q (RCLike.I : 𝕜)
  refine ⟨b + d, add_mem b1 d1, ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖BoundedContinuousFunction.toLp 2 hilbSymVol 𝕜 g - (b + d)‖ ≤ K * δ := by
    refine Lp.norm_le_of_ae_bound hδ0.le ?_
    filter_upwards [Lp.coeFn_sub (BoundedContinuousFunction.toLp 2 hilbSymVol 𝕜 g) (b + d),
      Lp.coeFn_add b d, BoundedContinuousFunction.coeFn_toLp 2 hilbSymVol 𝕜 g, b2, d2,
      ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, h5]
    have e1 : g x - (1 * ((P.eval x : ℝ) : 𝕜) + RCLike.I * ((Q.eval x : ℝ) : 𝕜)) =
        ((RCLike.re (g x) - P.eval x : ℝ) : 𝕜) +
          ((RCLike.im (g x) - Q.eval x : ℝ) : 𝕜) * RCLike.I := by
      conv_lhs => rw [← RCLike.re_add_im (g x)]
      rw [RCLike.ofReal_sub, RCLike.ofReal_sub]
      ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_sub_comm, abs_sub_comm _ (Q.eval x)]
    have h7 := mul_le_mul_of_nonneg_left (hilb_norm_I_le (𝕜 := 𝕜))
      (abs_nonneg (Q.eval x - RCLike.im (g x)))
    linarith [hP x h6, hQ x h6]
  refine h1.trans_lt ?_
  rw [hδ, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

/-- **Proposition (the Legendre system is complete).** Let `v_0, v_1, v_2, …` be the vectors that
the Gram-Schmidt process makes from `1, x, x², …` in `L²[-1, 1]`. The functions `q_n = v_n / ‖v_n‖`,
`n ≥ 0`, form a complete orthonormal system of `L²[-1, 1]`.

In Lean: `hilbMono 𝕜 n` is the function `xⁿ` in `L²[-1, 1]`, and `gramSchmidt` is the process
without the division by the norm. -/
@[book "prop:hilb-legendre"]
theorem hilb_legendre (v : ℕ → Lp 𝕜 2 hilbSymVol)
    (hv : v = InnerProductSpace.gramSchmidt 𝕜 (hilbMono 𝕜)) :
    HilbCompleteSystem 𝕜 fun n => (‖v n‖ : 𝕜)⁻¹ • v n := by
  subst hv
  change HilbCompleteSystem 𝕜 (InnerProductSpace.gramSchmidtNormed 𝕜 (hilbMono 𝕜))
  refine ⟨InnerProductSpace.gramSchmidtNormed_orthonormal hilb_mono_independent, fun x hx => ?_⟩
  have h1 := InnerProductSpace.span_gramSchmidtNormed (𝕜 := 𝕜) (hilbMono 𝕜) univ
  rw [image_univ, image_univ, InnerProductSpace.span_gramSchmidt] at h1
  have h2 := Submodule.topologicalClosure_eq_top_iff.mp (hilb_mono_dense (𝕜 := 𝕜))
  rw [← h1] at h2
  refine (Submodule.eq_bot_iff _).mp h2 x fun u hu => ?_
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨n, rfl⟩ := hu
    exact hx n
  | zero => exact inner_zero_left _
  | add u w _ _ h3 h4 => rw [inner_add_left, h3, h4, add_zero]
  | smul c u _ h3 => rw [inner_smul_left, h3, mul_zero]

end Legendre

/-! ### The Haar system -/

section Haar

open MeasureTheory Set

/-- The dyadic interval `[m / 2ⁿ, (m + 1) / 2ⁿ)`. -/
noncomputable def hilbDyadic (n m : ℕ) : Set ℝ := Ico ((m : ℝ) / 2 ^ n) (((m : ℝ) + 1) / 2 ^ n)

private theorem hilb_dyadic_mem {n m : ℕ} {x : ℝ} :
    x ∈ hilbDyadic n m ↔ (m : ℝ) ≤ 2 ^ n * x ∧ 2 ^ n * x < m + 1 := by
  have h : (0 : ℝ) < 2 ^ n := by positivity
  rw [hilbDyadic, mem_Ico, div_le_iff₀ h, lt_div_iff₀ h, mul_comm x]

private theorem hilb_dyadic_measurable (n m : ℕ) : MeasurableSet (hilbDyadic n m) :=
  measurableSet_Ico

private theorem hilb_dyadic_subset {n m : ℕ} (hm : m < 2 ^ n) : hilbDyadic n m ⊆ Icc 0 1 := by
  intro x hx
  have h : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : (m : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hm
  refine ⟨le_trans (by positivity) hx.1, hx.2.le.trans ?_⟩
  rw [div_le_one h]
  exact h1

private theorem hilb_dyadic_real {n m k : ℕ} (hm : m < 2 ^ n) :
    unitVol.real (hilbDyadic n m ∩ hilbDyadic n k) = if m = k then 1 / 2 ^ n else 0 := by
  split_ifs with h
  · subst h
    rw [inter_self, measureReal_def, Measure.restrict_apply (hilb_dyadic_measurable n m),
      inter_eq_left.mpr (hilb_dyadic_subset hm), hilbDyadic, Real.volume_Ico, ← sub_div,
      add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity)]
  · have h1 : hilbDyadic n m ∩ hilbDyadic n k = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => h ?_
      obtain ⟨h1, h2⟩ := hilb_dyadic_mem.mp hx.1
      obtain ⟨h3, h4⟩ := hilb_dyadic_mem.mp hx.2
      have h5 : m < k + 1 := by exact_mod_cast h1.trans_lt h4
      have h6 : k < m + 1 := by exact_mod_cast h3.trans_lt h2
      omega
    rw [h1, measureReal_empty]

/-- The step function that is `1` on `[m / 2ⁿ, (m + 1) / 2ⁿ)` and `0` elsewhere, in `L²[0, 1]`. -/
noncomputable def hilbStep (𝕜 : Type u) [RCLike 𝕜] (n m : ℕ) : Lp 𝕜 2 unitVol :=
  indicatorConstLp 2 (hilb_dyadic_measurable n m) (measure_ne_top unitVol _) (1 : 𝕜)

private theorem hilb_step_coe (n m : ℕ) :
    hilbStep 𝕜 n m =ᵐ[unitVol] (hilbDyadic n m).indicator fun _ => (1 : 𝕜) :=
  indicatorConstLp_coeFn

private theorem hilb_step_inner {n m k : ℕ} (hm : m < 2 ^ n) :
    ⟪hilbStep 𝕜 n m, hilbStep 𝕜 n k⟫_𝕜 = if m = k then ((1 / 2 ^ n : ℝ) : 𝕜) else 0 := by
  rw [hilbStep, hilbStep, L2.inner_indicatorConstLp_one_indicatorConstLp_one, hilb_dyadic_real hm]
  split_ifs
  · rfl
  · exact RCLike.ofReal_zero

private theorem hilb_step_split (n m : ℕ) :
    hilbStep 𝕜 n m = hilbStep 𝕜 (n + 1) (2 * m) + hilbStep 𝕜 (n + 1) (2 * m + 1) := by
  refine Lp.ext ?_
  filter_upwards [hilb_step_coe (𝕜 := 𝕜) n m, hilb_step_coe (𝕜 := 𝕜) (n + 1) (2 * m),
    hilb_step_coe (𝕜 := 𝕜) (n + 1) (2 * m + 1),
    Lp.coeFn_add (hilbStep 𝕜 (n + 1) (2 * m)) (hilbStep 𝕜 (n + 1) (2 * m + 1))] with x h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]
  have e1 : (2 : ℝ) ^ (n + 1) * x = 2 * (2 ^ n * x) := by ring
  have e2 : x ∈ hilbDyadic n m ↔
      x ∈ hilbDyadic (n + 1) (2 * m) ∨ x ∈ hilbDyadic (n + 1) (2 * m + 1) := by
    rw [hilb_dyadic_mem, hilb_dyadic_mem, hilb_dyadic_mem, e1]
    push_cast
    constructor
    · rintro ⟨h5, h6⟩
      rcases lt_or_ge (2 * (2 ^ n * x)) (2 * m + 1) with h7 | h7
      · exact .inl ⟨by linarith, h7⟩
      · exact .inr ⟨h7, by linarith⟩
    · rintro (⟨h5, h6⟩ | ⟨h5, h6⟩)
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
  have e3 : ¬ (x ∈ hilbDyadic (n + 1) (2 * m) ∧ x ∈ hilbDyadic (n + 1) (2 * m + 1)) := by
    rw [hilb_dyadic_mem, hilb_dyadic_mem]
    push_cast
    rintro ⟨⟨_, h5⟩, ⟨h6, _⟩⟩
    linarith
  by_cases h5 : x ∈ hilbDyadic (n + 1) (2 * m)
  · have h6 : x ∉ hilbDyadic (n + 1) (2 * m + 1) := fun h => e3 ⟨h5, h⟩
    rw [indicator_of_mem h5, indicator_of_notMem h6, indicator_of_mem (e2.mpr (.inl h5)), add_zero]
  · by_cases h6 : x ∈ hilbDyadic (n + 1) (2 * m + 1)
    · rw [indicator_of_notMem h5, indicator_of_mem h6, indicator_of_mem (e2.mpr (.inr h6)),
        zero_add]
    · rw [indicator_of_notMem h5, indicator_of_notMem h6,
        indicator_of_notMem fun h => (e2.mp h).elim h5 h6, add_zero]

/-- The space `V_n` of the step functions that are constant on each interval
`[m / 2ⁿ, (m + 1) / 2ⁿ)`: the linear combinations of the functions that are `1` on one of these
intervals and `0` elsewhere. -/
noncomputable def hilbStepSpace (𝕜 : Type u) [RCLike 𝕜] (n : ℕ) : Submodule 𝕜 (Lp 𝕜 2 unitVol) :=
  span 𝕜 (range fun m : Fin (2 ^ n) => hilbStep 𝕜 n m)

instance (n : ℕ) : FiniteDimensional 𝕜 (hilbStepSpace 𝕜 n) :=
  FiniteDimensional.span_of_finite 𝕜 (finite_range _)

private theorem hilb_step_mem {n m : ℕ} (hm : m < 2 ^ n) : hilbStep 𝕜 n m ∈ hilbStepSpace 𝕜 n :=
  subset_span ⟨⟨m, hm⟩, rfl⟩

private theorem hilb_step_mono : Monotone (hilbStepSpace 𝕜) := by
  refine monotone_nat_of_le_succ fun n => span_le.mpr ?_
  rintro _ ⟨m, rfl⟩
  have h1 := m.2
  change hilbStep 𝕜 n m ∈ hilbStepSpace 𝕜 (n + 1)
  rw [hilb_step_split]
  exact add_mem (hilb_step_mem (by rw [pow_succ]; omega)) (hilb_step_mem (by rw [pow_succ]; omega))

/-- A vector that is orthogonal to a set is orthogonal to its span. -/
private theorem hilb_perp_span {s : Set (Lp 𝕜 2 unitVol)} {x : Lp 𝕜 2 unitVol}
    (h : ∀ u ∈ s, ⟪u, x⟫_𝕜 = 0) : ∀ u ∈ span 𝕜 s, ⟪u, x⟫_𝕜 = 0 := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero => exact inner_zero_left _
  | add u w _ _ h3 h4 => rw [inner_add_left, h3, h4, add_zero]
  | smul c u _ h3 => rw [inner_smul_left, h3, mul_zero]

/-- The function `ψ`: it is `1` on `[0, 1/2)`, `-1` on `[1/2, 1)`, and `0` elsewhere. -/
noncomputable def hilbPsi (x : ℝ) : ℝ :=
  (Ico (0 : ℝ) (1 / 2)).indicator (fun _ => 1) x - (Ico (1 / 2 : ℝ) 1).indicator (fun _ => 1) x

/-- The Haar system: the constant `1`, and the functions `ψ_{j,k}` for `j ≥ 0` and
`0 ≤ k < 2 ^ j`. -/
noncomputable def hilbHaar (𝕜 : Type u) [RCLike 𝕜] :
    Option (Σ j : ℕ, Fin (2 ^ j)) → Lp 𝕜 2 unitVol
  | none => hilbStep 𝕜 0 0
  | some ⟨j, k⟩ => ((√2 ^ j : ℝ) : 𝕜) •
      (hilbStep 𝕜 (j + 1) (2 * k) - hilbStep 𝕜 (j + 1) (2 * k + 1))

private theorem hilb_haar_none : hilbHaar 𝕜 none =ᵐ[unitVol] fun _ => 1 := by
  filter_upwards [hilb_step_coe (𝕜 := 𝕜) 0 0, hilb_ae_Ioo] with x h1 h2
  refine h1.trans (indicator_of_mem (hilb_dyadic_mem.mpr ?_) _)
  rw [pow_zero, one_mul, Nat.cast_zero, zero_add]
  exact ⟨h2.1.le, h2.2⟩

private theorem hilb_haar_some (j : ℕ) (k : Fin (2 ^ j)) :
    hilbHaar 𝕜 (some ⟨j, k⟩) =ᵐ[unitVol]
      fun x => ((√2 ^ j * hilbPsi (2 ^ j * x - (k : ℕ)) : ℝ) : 𝕜) := by
  filter_upwards [hilb_step_coe (𝕜 := 𝕜) (j + 1) (2 * k),
    hilb_step_coe (𝕜 := 𝕜) (j + 1) (2 * k + 1),
    Lp.coeFn_sub (hilbStep 𝕜 (j + 1) (2 * k)) (hilbStep 𝕜 (j + 1) (2 * k + 1)),
    Lp.coeFn_smul ((√2 ^ j : ℝ) : 𝕜)
      (hilbStep 𝕜 (j + 1) (2 * k) - hilbStep 𝕜 (j + 1) (2 * k + 1))] with x h1 h2 h3 h4
  refine h4.trans ?_
  rw [Pi.smul_apply, h3, Pi.sub_apply, h1, h2, smul_eq_mul, RCLike.ofReal_mul]
  congr 1
  have e1 : (2 : ℝ) ^ (j + 1) * x = 2 * (2 ^ j * x) := by ring
  have a1 : x ∈ hilbDyadic (j + 1) (2 * k) ↔ 2 ^ j * x - (k : ℕ) ∈ Ico (0 : ℝ) (1 / 2) := by
    rw [hilb_dyadic_mem, e1, mem_Ico]
    push_cast
    constructor <;> rintro ⟨h5, h6⟩ <;> constructor <;> linarith
  have a2 : x ∈ hilbDyadic (j + 1) (2 * k + 1) ↔ 2 ^ j * x - (k : ℕ) ∈ Ico (1 / 2 : ℝ) 1 := by
    rw [hilb_dyadic_mem, e1, mem_Ico]
    push_cast
    constructor <;> rintro ⟨h5, h6⟩ <;> constructor <;> linarith
  rw [hilbPsi, RCLike.ofReal_sub]
  congr 1
  · by_cases h : x ∈ hilbDyadic (j + 1) (2 * k)
    · rw [indicator_of_mem h, indicator_of_mem (a1.mp h), RCLike.ofReal_one]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h5 => h (a1.mpr h5), RCLike.ofReal_zero]
  · by_cases h : x ∈ hilbDyadic (j + 1) (2 * k + 1)
    · rw [indicator_of_mem h, indicator_of_mem (a2.mp h), RCLike.ofReal_one]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h5 => h (a2.mpr h5), RCLike.ofReal_zero]

private theorem hilb_haar_mem {n j : ℕ} (hj : j < n) (k : Fin (2 ^ j)) :
    hilbHaar 𝕜 (some ⟨j, k⟩) ∈ hilbStepSpace 𝕜 n := by
  have h1 := k.2
  refine hilb_step_mono hj (smul_mem _ _ (sub_mem (hilb_step_mem ?_) (hilb_step_mem ?_))) <;>
  · rw [pow_succ]
    omega

private theorem hilb_haar_mem_none (n : ℕ) : hilbHaar 𝕜 none ∈ hilbStepSpace 𝕜 n :=
  hilb_step_mono n.zero_le (hilb_step_mem (by norm_num))

/-- The functions `ψ_{n,k}` are orthogonal to `V_n`. -/
private theorem hilb_haar_perp {n : ℕ} (k : Fin (2 ^ n)) :
    ∀ u ∈ hilbStepSpace 𝕜 n, ⟪u, hilbHaar 𝕜 (some ⟨n, k⟩)⟫_𝕜 = 0 := by
  refine hilb_perp_span ?_
  rintro _ ⟨m, rfl⟩
  have h1 := m.2
  have h2 : 2 * (m : ℕ) < 2 ^ (n + 1) := by rw [pow_succ]; omega
  have h3 : 2 * (m : ℕ) + 1 < 2 ^ (n + 1) := by rw [pow_succ]; omega
  change ⟪hilbStep 𝕜 n m, ((√2 ^ n : ℝ) : 𝕜) •
      (hilbStep 𝕜 (n + 1) (2 * k) - hilbStep 𝕜 (n + 1) (2 * k + 1))⟫_𝕜 = 0
  rw [inner_smul_right, inner_sub_right, hilb_step_split n m, inner_add_left, inner_add_left,
    hilb_step_inner h2, hilb_step_inner h3, hilb_step_inner h2, hilb_step_inner h3]
  have e1 : ¬ 2 * (m : ℕ) + 1 = 2 * (k : ℕ) := by omega
  have e2 : ¬ 2 * (m : ℕ) = 2 * (k : ℕ) + 1 := by omega
  rw [ite_eq_right e1, ite_eq_right e2, add_zero, zero_add]
  by_cases h : (m : ℕ) = k
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), sub_self, mul_zero]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero]

private theorem hilb_haar_level {n : ℕ} (k l : Fin (2 ^ n)) :
    ⟪hilbHaar 𝕜 (some ⟨n, k⟩), hilbHaar 𝕜 (some ⟨n, l⟩)⟫_𝕜 = if k = l then 1 else 0 := by
  have h1 := k.2
  have h2 : 2 * (k : ℕ) < 2 ^ (n + 1) := by rw [pow_succ]; omega
  have h3 : 2 * (k : ℕ) + 1 < 2 ^ (n + 1) := by rw [pow_succ]; omega
  change ⟪((√2 ^ n : ℝ) : 𝕜) •
      (hilbStep 𝕜 (n + 1) (2 * k) - hilbStep 𝕜 (n + 1) (2 * k + 1)), ((√2 ^ n : ℝ) : 𝕜) •
      (hilbStep 𝕜 (n + 1) (2 * l) - hilbStep 𝕜 (n + 1) (2 * l + 1))⟫_𝕜 = _
  rw [inner_smul_right, inner_smul_left, inner_sub_right, inner_sub_left, inner_sub_left,
    hilb_step_inner h2, hilb_step_inner h3, hilb_step_inner h2, hilb_step_inner h3,
    RCLike.conj_ofReal]
  have e1 : ¬ 2 * (k : ℕ) + 1 = 2 * (l : ℕ) := by omega
  have e2 : ¬ 2 * (k : ℕ) = 2 * (l : ℕ) + 1 := by omega
  rw [ite_eq_right e1, ite_eq_right e2]
  by_cases h : k = l
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    have h5 : √2 ^ n * √2 ^ n = 2 ^ n := by
      rw [← mul_pow, Real.mul_self_sqrt zero_le_two]
    have h6 : √2 ^ n * (√2 ^ n * (1 / 2 ^ (n + 1) - 0 - (0 - 1 / 2 ^ (n + 1)))) = (1 : ℝ) := by
      rw [← mul_assoc, h5, pow_succ]
      field_simp
      norm_num
    exact_mod_cast congrArg (RCLike.ofReal : ℝ → 𝕜) h6
  · have h5 : (k : ℕ) ≠ l := fun h6 => h (Fin.ext h6)
    rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega), sub_self,
      mul_zero, mul_zero]

private theorem hilb_haar_orthonormal : Orthonormal 𝕜 (hilbHaar 𝕜) := by
  have h0 : ⟪hilbHaar 𝕜 none, hilbHaar 𝕜 none⟫_𝕜 = 1 := by
    change ⟪hilbStep 𝕜 0 0, hilbStep 𝕜 0 0⟫_𝕜 = 1
    rw [hilb_step_inner (by norm_num), ite_eq_left rfl, pow_zero, div_one, RCLike.ofReal_one]
  have h1 : ∀ j j' : ℕ, j < j' → ∀ (k : Fin (2 ^ j)) (k' : Fin (2 ^ j')),
      ⟪hilbHaar 𝕜 (some ⟨j, k⟩), hilbHaar 𝕜 (some ⟨j', k'⟩)⟫_𝕜 = 0 := fun j j' h k k' =>
    hilb_haar_perp k' _ (hilb_haar_mem h k)
  refine ⟨fun p => ?_, fun p q hpq => ?_⟩
  · have h2 : ⟪hilbHaar 𝕜 p, hilbHaar 𝕜 p⟫_𝕜 = 1 := by
      rcases p with - | ⟨j, k⟩
      · exact h0
      · rw [hilb_haar_level, ite_eq_left rfl]
    rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), h2, RCLike.one_re, Real.sqrt_one]
  · rcases p with - | ⟨j, k⟩ <;> rcases q with - | ⟨j', k'⟩
    · exact (hpq rfl).elim
    · exact hilb_haar_perp k' _ (hilb_haar_mem_none j')
    · rw [inner_eq_zero_symm]
      exact hilb_haar_perp k _ (hilb_haar_mem_none j)
    · rcases lt_trichotomy j j' with h | h | h
      · exact h1 _ _ h _ _
      · subst h
        rw [hilb_haar_level, ite_eq_right fun h2 => hpq (by rw [h2])]
      · rw [inner_eq_zero_symm]
        exact h1 _ _ h _ _

private theorem hilb_haar_span (n : ℕ) : hilbStepSpace 𝕜 n =
    span 𝕜 (insert (hilbHaar 𝕜 none) {v | ∃ j < n, ∃ k, v = hilbHaar 𝕜 (some ⟨j, k⟩)}) := by
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr (insert_subset (hilb_haar_mem_none n) ?_))
  · rintro _ ⟨m, rfl⟩
    change hilbStep 𝕜 n m ∈ _
    obtain ⟨m, hm⟩ := m
    change hilbStep 𝕜 n m ∈ _
    induction n generalizing m with
    | zero =>
      have h1 : m = 0 := by rw [pow_zero] at hm; omega
      subst h1
      exact subset_span (mem_insert _ _)
    | succ n ih =>
      set W := span 𝕜 (insert (hilbHaar 𝕜 none)
        {v | ∃ j < n + 1, ∃ k, v = hilbHaar 𝕜 (some ⟨j, k⟩)}) with hW
      have h1 : m / 2 < 2 ^ n := by rw [pow_succ] at hm; omega
      have h2 : hilbStep 𝕜 n (m / 2) ∈ W := by
        refine span_mono (insert_subset_insert ?_) (ih (m / 2) h1)
        rintro v ⟨j, hj, k, hk⟩
        exact ⟨j, hj.trans n.lt_succ_self, k, hk⟩
      have h3 : hilbHaar 𝕜 (some ⟨n, ⟨m / 2, h1⟩⟩) ∈ W :=
        subset_span (mem_insert_of_mem _ ⟨n, n.lt_succ_self, _, rfl⟩)
      have h4 : ((√2 ^ n : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (by positivity)
      have h5 : hilbStep 𝕜 (n + 1) (2 * (m / 2)) - hilbStep 𝕜 (n + 1) (2 * (m / 2) + 1) ∈ W :=
        (smul_mem_iff _ h4).mp h3
      rw [hilb_step_split] at h2
      have h6 : (2 : 𝕜) ≠ 0 := two_ne_zero
      rcases Nat.even_or_odd m with h | h
      · have h7 : 2 * (m / 2) = m := Nat.two_mul_div_two_of_even h
        have h8 := add_mem h2 h5
        rw [add_add_sub_cancel, ← two_smul 𝕜, smul_mem_iff _ h6, h7] at h8
        exact h8
      · have h7 : 2 * (m / 2) + 1 = m := Nat.two_mul_div_two_add_one_of_odd h
        have h8 := sub_mem h2 h5
        rw [add_sub_sub_cancel, ← two_smul 𝕜, smul_mem_iff _ h6, h7] at h8
        exact h8
  · rintro _ ⟨j, hj, k, rfl⟩
    exact hilb_haar_mem hj k

private theorem hilb_step_integral {n m : ℕ} (hm : m < 2 ^ n) (f : Lp 𝕜 2 unitVol) :
    ⟪hilbStep 𝕜 n m, f⟫_𝕜 = ∫ x in hilbDyadic n m, f x := by
  rw [hilbStep, L2.inner_indicatorConstLp_one,
    Measure.restrict_restrict_of_subset (hilb_dyadic_subset hm)]

private theorem hilb_step_projection (n : ℕ) (f : Lp 𝕜 2 unitVol) :
    (hilbStepSpace 𝕜 n).starProjection f =
      ∑ m : Fin (2 ^ n), (2 ^ n * ∫ x in hilbDyadic n m, f x) • hilbStep 𝕜 n m := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (sum_mem fun m _ => smul_mem _ _ (hilb_step_mem m.2)) ?_
  refine (Submodule.mem_orthogonal _ _).mpr (hilb_perp_span ?_)
  rintro _ ⟨m, rfl⟩
  change ⟪hilbStep 𝕜 n m, _⟫_𝕜 = 0
  rw [inner_sub_right, inner_sum, Finset.sum_eq_single m]
  · rw [inner_smul_right, hilb_step_inner m.2, ite_eq_left rfl, hilb_step_integral m.2]
    have h1 : (2 : 𝕜) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2 : ((1 / 2 ^ n : ℝ) : 𝕜) = 1 / 2 ^ n := by
      rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_pow, RCLike.ofReal_ofNat]
    rw [h2, mul_right_comm, mul_one_div_cancel h1, one_mul, sub_self]
  · intro l _ hl
    rw [inner_smul_right, hilb_step_inner m.2,
      ite_eq_right fun h => hl (Fin.ext h.symm), mul_zero]
  · exact fun h => (h (Finset.mem_univ m)).elim

/-- A function of `L²[0, 1]` with the integral `0` on each dyadic interval is `0`. -/
private theorem hilb_dyadic_zero {f : Lp 𝕜 2 unitVol}
    (h : ∀ n m : ℕ, m < 2 ^ n → ∫ x in hilbDyadic n m, f x = 0) : f = 0 := by
  have hI : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → IntervalIntegrable f volume 0 t := fun ht =>
    hilb_Lp_interval f (left_mem_Icc.mpr zero_le_one) ht
  have h1 : ∀ n m : ℕ, m ≤ 2 ^ n → ∫ y in (0 : ℝ)..(m / 2 ^ n), f y = 0 := by
    intro n m
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have hu : ∀ k : ℕ, k ≤ 2 ^ n → (k : ℝ) / 2 ^ n ∈ Icc (0 : ℝ) 1 := fun k hk =>
      ⟨by positivity, (div_le_one hp).mpr (by exact_mod_cast hk)⟩
    induction m with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_div, intervalIntegral.integral_same]
    | succ m ih =>
      intro hm
      have h2 := h n m hm
      have h3 : (m : ℝ) / 2 ^ n ≤ ((m + 1 : ℕ) : ℝ) / 2 ^ n := by
        gcongr
        exact m.le_succ
      rw [hilbDyadic, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← Nat.cast_succ, ← intervalIntegral.integral_of_le h3] at h2
      rw [← intervalIntegral.integral_add_adjacent_intervals (hI (hu m (Nat.le_of_succ_le hm)))
        (hilb_Lp_interval f (hu m (Nat.le_of_succ_le hm)) (hu _ hm)), h2, add_zero]
      exact ih (Nat.le_of_succ_le hm)
  have h2 : ContinuousOn (fun t => ∫ y in (0 : ℝ)..t, f y) (Icc 0 1) := by
    have h3 := intervalIntegral.continuousOn_primitive_interval'
      (hI (right_mem_Icc.mpr zero_le_one)) left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at h3
  have h3 : ∀ t ∈ Ioo (0 : ℝ) 1, ∫ y in (0 : ℝ)..t, f y = 0 := by
    intro t ht
    have hp : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
    have l1 : ∀ n : ℕ, (⌊2 ^ n * t⌋₊ : ℝ) / 2 ^ n ≤ t := fun n => by
      rw [div_le_iff₀ (hp n), mul_comm t]
      exact Nat.floor_le (mul_nonneg (hp n).le ht.1.le)
    have l2 : ∀ n : ℕ, t - (1 / 2) ^ n ≤ (⌊2 ^ n * t⌋₊ : ℝ) / 2 ^ n := fun n => by
      rw [le_div_iff₀ (hp n), sub_mul, ← mul_pow, one_div, inv_mul_cancel₀ two_ne_zero, one_pow,
        mul_comm t]
      exact (sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)).le
    have l3 : Tendsto (fun n : ℕ => (⌊2 ^ n * t⌋₊ : ℝ) / 2 ^ n) atTop (𝓝 t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds l2 l1
      have l4 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_sub t
      rwa [sub_zero] at l4
    have l4 : Tendsto (fun n : ℕ => (⌊2 ^ n * t⌋₊ : ℝ) / 2 ^ n) atTop (𝓝[Icc 0 1] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨l3, Eventually.of_forall fun n =>
        ⟨by positivity, (l1 n).trans ht.2.le⟩⟩
    have l5 := (h2 t ⟨ht.1.le, ht.2.le⟩).tendsto.comp l4
    refine tendsto_nhds_unique l5 (tendsto_const_nhds.congr fun n => (h1 n _ ?_).symm)
    have l6 : (⌊2 ^ n * t⌋₊ : ℝ) ≤ 2 ^ n := by
      have l7 := (div_le_iff₀ (hp n)).mp ((l1 n).trans ht.2.le)
      rwa [one_mul] at l7
    exact_mod_cast l6
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [hilb_prim_deriv f, hilb_ae_Ioo] with x h4 h5
  have h6 : (fun t => ∫ y in (0 : ℝ)..t, f y) =ᶠ[𝓝 x] fun _ => (0 : 𝕜) := by
    filter_upwards [Ioo_mem_nhds h5.1 h5.2] with t ht
    exact h3 t ht
  exact h4.unique ((hasDerivAt_const x (0 : 𝕜)).congr_of_eventuallyEq h6)

/-- **Proposition (the Haar system is complete).** The Haar system is the constant `1` with the
functions `ψ_{j,k}(x) = 2^(j/2) ψ(2ʲ x - k)` for `j ≥ 0` and `0 ≤ k < 2ʲ`, where `ψ` is `1` on
`[0, 1/2)` and `-1` on `[1/2, 1)`. It is a complete orthonormal system of `L²[0, 1]`. For each `n`,
let `V_n` be the space of the step functions that are constant on each interval
`[m 2⁻ⁿ, (m + 1) 2⁻ⁿ)`. It is the span of `1` and the `ψ_{j,k}` with `j < n`, and the projection of
`f` on `V_n` takes the mean value of `f` on each of these intervals.

In Lean: `2^(j/2)` is `√2 ^ j`, and `V_n` is `hilbStepSpace 𝕜 n`. -/
@[book "prop:hilb-haar-complete"]
theorem hilb_haar_complete :
    (hilbHaar 𝕜 none =ᵐ[unitVol] fun _ => 1) ∧
    (∀ (j : ℕ) (k : Fin (2 ^ j)), hilbHaar 𝕜 (some ⟨j, k⟩) =ᵐ[unitVol]
      fun x => ((√2 ^ j * hilbPsi (2 ^ j * x - (k : ℕ)) : ℝ) : 𝕜)) ∧
    HilbCompleteSystem 𝕜 (hilbHaar 𝕜) ∧
    ∀ n : ℕ, hilbStepSpace 𝕜 n =
        span 𝕜 (insert (hilbHaar 𝕜 none) {v | ∃ j < n, ∃ k, v = hilbHaar 𝕜 (some ⟨j, k⟩)}) ∧
      ∀ f : Lp 𝕜 2 unitVol, ∀ᵐ x ∂unitVol, ∀ m < 2 ^ n, x ∈ hilbDyadic n m →
        (hilbStepSpace 𝕜 n).starProjection f x = 2 ^ n * ∫ y in hilbDyadic n m, f y := by
  refine ⟨hilb_haar_none, hilb_haar_some, ⟨hilb_haar_orthonormal, fun x hx => ?_⟩,
    fun n => ⟨hilb_haar_span n, fun f => ?_⟩⟩
  · refine hilb_dyadic_zero fun n m hm => ?_
    rw [← hilb_step_integral hm]
    have h1 := hilb_step_mem (𝕜 := 𝕜) hm
    rw [hilb_haar_span] at h1
    refine hilb_perp_span ?_ _ h1
    rintro u (rfl | ⟨j, _, k, rfl⟩)
    · exact hx none
    · exact hx _
  · rw [hilb_step_projection]
    have h1 := Lp.coeFn_fun_finsetSum Finset.univ fun m : Fin (2 ^ n) =>
      (2 ^ n * ∫ x in hilbDyadic n m, f x) • hilbStep 𝕜 n m
    have h2 : ∀ᵐ x ∂unitVol, ∀ m : Fin (2 ^ n),
        ((2 ^ n * ∫ y in hilbDyadic n m, f y) • hilbStep 𝕜 n m : Lp 𝕜 2 unitVol) x =
          (2 ^ n * ∫ y in hilbDyadic n m, f y) *
            (hilbDyadic n m).indicator (fun _ => (1 : 𝕜)) x := ae_all_iff.mpr fun m => by
      filter_upwards [Lp.coeFn_smul (2 ^ n * ∫ y in hilbDyadic n m, f y) (hilbStep 𝕜 n m),
        hilb_step_coe (𝕜 := 𝕜) n m] with x h3 h4
      rw [h3, Pi.smul_apply, h4, smul_eq_mul]
    filter_upwards [h1, h2] with x h3 h4 m hm hx
    rw [h3, Finset.sum_eq_single ⟨m, hm⟩]
    · rw [h4, indicator_of_mem hx, mul_one]
    · intro l _ hl
      rw [h4, indicator_of_notMem, mul_zero]
      intro h5
      obtain ⟨h6, h7⟩ := hilb_dyadic_mem.mp hx
      obtain ⟨h8, h9⟩ := hilb_dyadic_mem.mp h5
      have g1 : m < (l : ℕ) + 1 := by exact_mod_cast h6.trans_lt h9
      have g2 : (l : ℕ) < m + 1 := by exact_mod_cast h8.trans_lt h7
      exact hl (Fin.ext (by change (l : ℕ) = m; omega))
    · exact fun h => (h (Finset.mem_univ _)).elim

end Haar

end Math3.N7
