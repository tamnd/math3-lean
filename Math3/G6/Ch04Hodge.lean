/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Math3.N5.Ch08Harmonic
import Math3.G6.Ch03DifferentialForms

/-!
# G6 Chapter 4: The Hodge decomposition

This module states and proves results of Chapter 4 of the volume G6.

* Harmonic functions on a compact Riemann surface are constant.
* The projection theorem in a complete inner product space.
* The dimension of the space of discrete harmonic `1`-forms on a surface glued from squares.
* Differentials of the second and of the third kind.
* The Dirichlet energy of a function on the unit disc.

A function `u` on `X` is harmonic when `u ∘ φ⁻¹` is harmonic near `φ(p)` for the chart `φ` at
each point `p`, with Mathlib's `InnerProductSpace.HarmonicAt`.

Not stated here: harmonic differentials, their local form and their splitting into holomorphic
and antiholomorphic parts, the harmonic differentials on a torus, square integrable `1`-forms
and the embedding of smooth forms, the closures of exact and coexact forms and their
orthogonality, Weyl's lemma, the Poisson equation for the logarithmic potential, the smooth parts
of the decomposition, the exact forms, the Hodge decomposition and its consequences for closed
forms, the dimension of the space of harmonic differentials, the `∂̄` equation, differentials with
prescribed singularities, the existence of meromorphic functions and their separation of
points, Dirichlet's principle in the disc, and the relaxation method. Mathlib has no differential
forms on manifolds, no star operator and no `L²` spaces of forms, and Weyl's lemma and Green's
formula on the disc are not in Mathlib.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G6

open scoped Manifold Topology ContDiff
open Filter Set

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A real harmonic function on a compact Riemann surface is constant. The function `u` is
harmonic when `u ∘ φ⁻¹` is harmonic at `φ(p)` for the chart `φ` at each point `p`. The proof
follows the book: `u` attains its maximum, the set where `u` equals it is closed, and it is open
by N5's maximum principle `harmonic_eventually_eq_of_isLocalMax` in a chart. -/
theorem harmonic_constant_book [RiemannSurfaceBook X] [CompactSpace X] {u : X → ℝ}
    (hu : ∀ p, InnerProductSpace.HarmonicAt (u ∘ (extChartAt 𝓘(ℂ) p).symm)
      (extChartAt 𝓘(ℂ) p p)) :
    ∃ c, ∀ x, u x = c := by
  have hcont : Continuous u := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have h1 : ContinuousAt (u ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) :=
      (hu p).1.continuousAt
    refine (ContinuousAt.comp (f := extChartAt 𝓘(ℂ) p) h1
      (continuousAt_extChartAt (I := 𝓘(ℂ)) p)).congr ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ)) p] with x hx
    simp only [Function.comp_apply, (extChartAt 𝓘(ℂ) p).left_inv hx]
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  have hmax : ∀ x, u x ≤ u p := fun x => hp (mem_univ x)
  have hS : IsClopen {x | u x = u p} := by
    refine ⟨isClosed_eq hcont continuous_const, isOpen_iff_mem_nhds.mpr fun q hq => ?_⟩
    have hq' : u q = u p := hq
    have hqq := (extChartAt 𝓘(ℂ) q).left_inv (mem_extChartAt_source (I := 𝓘(ℂ)) q)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hu q).eventually
    have hloc : IsLocalMax (u ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) :=
      Eventually.of_forall fun z => by
        change u ((extChartAt 𝓘(ℂ) q).symm z) ≤ u ((extChartAt 𝓘(ℂ) q).symm _)
        rw [hqq, hq']
        exact hmax _
    have h3 := Math3.N5.harmonic_eventually_eq_of_isLocalMax hε hball hloc
    have h4 := (continuousAt_extChartAt (I := 𝓘(ℂ)) q).tendsto.eventually h3
    filter_upwards [h4, extChartAt_source_mem_nhds (I := 𝓘(ℂ)) q] with x hx hxs
    have h5 : u x = u q := by
      simpa only [Function.comp_apply, (extChartAt 𝓘(ℂ) q).left_inv hxs, hqq] using hx
    exact h5.trans hq'
  have hU := hS.eq_univ ⟨p, show u p = u p from rfl⟩
  refine ⟨u p, fun x => ?_⟩
  have hx : x ∈ {x | u x = u p} := by rw [hU]; exact mem_univ x
  exact hx

/-- **Lemma (harmonic functions on a compact surface).** A harmonic function on a compact
Riemann surface is constant.

In Lean: `u` has complex values, and it is harmonic when `u ∘ φ⁻¹` is harmonic at `φ(p)` for the
chart `φ` at each point `p`. As in the book, the real and imaginary parts are harmonic, and they
are constant by `harmonic_constant_book`. -/
@[book "lem:hodg-harmonic-constant"]
theorem harmonic_constant_complex_book [RiemannSurfaceBook X] [CompactSpace X] {u : X → ℂ}
    (hu : ∀ p, InnerProductSpace.HarmonicAt (u ∘ (extChartAt 𝓘(ℂ) p).symm)
      (extChartAt 𝓘(ℂ) p p)) :
    ∃ c, ∀ x, u x = c := by
  obtain ⟨a, ha⟩ := harmonic_constant_book (X := X) (u := fun x => (u x).re) fun p =>
    (hu p).comp_CLM Complex.reCLM
  obtain ⟨b, hb⟩ := harmonic_constant_book (X := X) (u := fun x => (u x).im) fun p =>
    (hu p).comp_CLM Complex.imCLM
  exact ⟨⟨a, b⟩, fun x => Complex.ext (ha x) (hb x)⟩

/-- **Definition (differential of the second kind).** A differential of the second kind on a
Riemann surface is a meromorphic differential that has at least one pole and whose residues are
all `0`.

In Lean: a pole is a point where the order `ordDiffBook` is negative, and the residues are
`resDiffBook`. -/
@[book "def:hodg-second-kind"]
def IsSecondKindBook (η : (x : X) → TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ) : Prop :=
  IsMeromorphicDiffBook η ∧ (∃ p, ordDiffBook η p < 0) ∧ ∀ p, resDiffBook η p = 0

/-- **Definition (differential of the third kind).** A differential of the third kind on a
Riemann surface is a meromorphic differential with at least one residue that is not `0`.

In Lean: the residues are `resDiffBook`. -/
@[book "def:hodg-third-kind"]
def IsThirdKindBook (η : (x : X) → TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ) : Prop :=
  IsMeromorphicDiffBook η ∧ ∃ p, resDiffBook η p ≠ 0

end Surface

/-- **Theorem (projection theorem).** Let `V` be a complete inner product space over `ℝ` or `ℂ`,
and let `K` be a closed subspace.

1. For each `x ∈ V` there is exactly one `k ∈ K` with `‖x - k‖ ≤ ‖x - k'‖` for all `k' ∈ K`.
2. This `k` is the only element of `K` with `x - k ∈ Kᗮ`. So `V = K ⊕ Kᗮ`.

In Lean: the scalars are an `RCLike` field. The second part says that an element `k` of `K` is
the nearest point exactly when `x - k ∈ Kᗮ`, and `V = K ⊕ Kᗮ` is `IsCompl K Kᗮ`. The nearest
point is Mathlib's orthogonal projection `K.starProjection x`. -/
@[book "thm:hodg-projection"]
theorem projection_book {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] (K : Submodule 𝕜 V) (hK : IsClosed (K : Set V))
    (x : V) :
    (∃! k, k ∈ K ∧ ∀ k' ∈ K, ‖x - k‖ ≤ ‖x - k'‖) ∧
    (∀ k ∈ K, (∀ k' ∈ K, ‖x - k‖ ≤ ‖x - k'‖) ↔ x - k ∈ Kᗮ) ∧ IsCompl K Kᗮ := by
  have : CompleteSpace K := hK.completeSpace_coe
  have key : ∀ k ∈ K, x - k ∈ Kᗮ → ∀ k' ∈ K,
      ‖x - k'‖ ^ 2 = ‖x - k‖ ^ 2 + ‖k - k'‖ ^ 2 := by
    intro k hk ho k' hk'
    have hi := inner_eq_zero_symm.mp (ho (k - k') (K.sub_mem hk hk'))
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x - k) (k - k') hi
    rw [show x - k + (k - k') = x - k' by abel] at this
    rw [sq, sq, sq]; exact this
  have hPK : K.starProjection x ∈ K := K.starProjection_apply_mem x
  have hPo : x - K.starProjection x ∈ Kᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (K := K) x
  have near : ∀ k ∈ K, (∀ k' ∈ K, ‖x - k‖ ≤ ‖x - k'‖) → k = K.starProjection x := by
    intro k hk hmin
    have h1 := key _ hPK hPo k hk
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hmin _ hPK) 2
    have h4 : ‖K.starProjection x - k‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h4))).symm
  have hPmin : ∀ k' ∈ K, ‖x - K.starProjection x‖ ≤ ‖x - k'‖ := fun k' hk' => by
    have := key _ hPK hPo k' hk'
    nlinarith [norm_nonneg (x - K.starProjection x), norm_nonneg (x - k'),
      sq_nonneg ‖K.starProjection x - k'‖]
  refine ⟨⟨_, ⟨hPK, hPmin⟩, fun k hk => near k hk.1 hk.2⟩,
    fun k hk => ⟨fun hmin => ?_, fun ho k' hk' => ?_⟩, Submodule.isCompl_orthogonal (K := K)⟩
  · rw [near k hk hmin]; exact hPo
  · have := key k hk ho k' hk'
    nlinarith [norm_nonneg (x - k), norm_nonneg (x - k'), sq_nonneg ‖k - k'‖]

open Classical in
/-- **Algorithm (discrete harmonic `1`-forms).** Input: a surface glued from squares, given by
the four directed sides of each square and the two ends of each edge. Output: the dimension of
the space of discrete harmonic `1`-forms.

1. Build the matrices `d₀` of size `N₁ × N₀` and `d₁` of size `N₂ × N₁`, and check that
   `d₁ d₀ = 0`.
2. Stack `d₁` on `d₀ᵀ` to a matrix `M` with `N₁` columns.
3. Compute the rank `r` of `M` by elimination with exact fractions. Return `N₁ - r`.

In Lean: The input is the pair of matrices `d₀` and `d₁` over `ℚ`. The output is `none` when
`d₁ d₀ ≠ 0`, and the rank is Mathlib's `Matrix.rank` in place of the elimination.

Partial: Building the two matrices from the squares is left out. -/
@[book "alg:hodg-discrete-hodge"]
noncomputable def discreteHodgeBook {N₀ N₁ N₂ : ℕ} (d₀ : Matrix (Fin N₁) (Fin N₀) ℚ)
    (d₁ : Matrix (Fin N₂) (Fin N₁) ℚ) : Option ℕ :=
  if d₁ * d₀ = 0 then some (N₁ - (Matrix.fromRows d₁ d₀.transpose).rank) else none

/-- **Algorithm (discrete harmonic `1`-forms), correctness.** When `d₁ d₀ = 0` the output
`N₁ - r` is the dimension of the space of discrete harmonic `1`-forms, the `1`-cochains `a` with
`d₁ a = 0` and `d₀ᵀ a = 0`.

In Lean: the output is the dimension over `ℚ` of the intersection of the kernels of `d₁` and
`d₀ᵀ`, by the rank nullity theorem. -/
@[book "alg:hodg-discrete-hodge"]
theorem discreteHodgeBook_spec {N₀ N₁ N₂ : ℕ} (d₀ : Matrix (Fin N₁) (Fin N₀) ℚ)
    (d₁ : Matrix (Fin N₂) (Fin N₁) ℚ) (h : d₁ * d₀ = 0) :
    discreteHodgeBook d₀ d₁ = some (Module.finrank ℚ
      ↥(LinearMap.ker d₁.mulVecLin ⊓ LinearMap.ker d₀.transpose.mulVecLin)) := by
  have hk : LinearMap.ker (Matrix.fromRows d₁ d₀.transpose).mulVecLin =
      LinearMap.ker d₁.mulVecLin ⊓ LinearMap.ker d₀.transpose.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec,
      Submodule.mem_inf]
    constructor
    · intro hv
      exact ⟨funext fun i => congrFun hv (Sum.inl i), funext fun i => congrFun hv (Sum.inr i)⟩
    · rintro ⟨h1, h2⟩
      funext i
      cases i with
      | inl i => exact congrFun h1 i
      | inr i => exact congrFun h2 i
  have hr := LinearMap.finrank_range_add_finrank_ker (Matrix.fromRows d₁ d₀.transpose).mulVecLin
  rw [hk, Module.finrank_fin_fun] at hr
  simp only [discreteHodgeBook, h, ↓reduceIte, Option.some.injEq, Matrix.rank]
  omega

/-- **Definition (Dirichlet energy).** Let `u` be a smooth real function on the closed unit disc,
that is, the restriction of a smooth function on a larger disc. Its energy is
`E(u) = ∫_𝔻 (u_x² + u_y²) dx dy = ∫_𝔻 du ∧ ⋆du`.

In Lean: the first formula. The partial derivatives `u_x` and `u_y` are the derivative of `u` at `z`
applied to `1` and to `i`, and the integral is over the open unit disc in `ℂ` for the Lebesgue
measure.

Partial: The second formula `∫ du ∧ ⋆du` is left out, since Mathlib has no differential forms. The
smoothness of `u` is not built into the definition. -/
@[book "def:hodg-energy"]
noncomputable def energyBook (u : ℂ → ℝ) : ℝ :=
  ∫ z in Metric.ball (0 : ℂ) 1, fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z Complex.I ^ 2

end Math3.G6
