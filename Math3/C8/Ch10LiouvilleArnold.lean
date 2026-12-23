/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.UrysohnsLemma
import Math3.Core
import Math3.C8.Ch01NewtonTwoBody
import Math3.C8.Ch05SymmetryNoether
import Math3.C8.Ch07HamiltonianMechanics
import Math3.C8.Ch08CanonicalTransformations
import Math3.C8.Ch09HamiltonJacobi
import Math3.C8.Flow
import Math3.C8.Stability

/-!
# C8 Chapter 10: The Liouville-Arnold theorem

The statements of Chapter 10 of C8 Classical Mechanics. The chapter studies a system with `n`
integrals in involution. The flows of the integrals commute, and a compact regular component of a
level set is a torus with a quasi-periodic motion. Then the chapter compares time averages and space
averages, defines the actions, and computes them for the pendulum and for the Kepler problem. The
last part is about resonant tori and the frequency map.

In Lean the phase space is the image of a chart, as in Chapter 7, and the torus `Tⁿ` is the space
`Fin n → Real.Angle`. The action of `ℝⁿ` on a component is built from solutions of Hamilton's
equations, whose smooth dependence on the start is proved in `Math3.C8.Flow`.

Not stated here:

* `lem:larn-neighbor-tori`, `lem:larn-actions-independent` and `thm:larn-action-angle` (action-angle
  variables near a torus): the proof needs a family of tori that depends smoothly on the values of
  the integrals, and the homotopy invariance of closed forms on this family. Mathlib has neither.
  The definition `def:larn-action-angle` is here, and the statements about given action-angle
  variables use it.
* `prop:larn-central-frequencies` (frequencies of a central field): it takes the action-angle
  variables of the system from this theorem.
-/

namespace Math3.C8

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

/-! ### Independent covectors -/

section Covectors

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}

/-- Independent covectors `l₁, …, lₙ` give a map `(l₁, …, lₙ)` onto `ℝⁿ`. -/
theorem surjective_pi_of_linearIndependent {l : Fin n → Z →L[ℝ] ℝ} (h : LinearIndependent ℝ l) :
    Function.Surjective (ContinuousLinearMap.pi l) := by
  by_contra hs
  have hne : LinearMap.range (ContinuousLinearMap.pi l : Z →ₗ[ℝ] Fin n → ℝ) ≠ ⊤ := fun h1 =>
    hs (LinearMap.range_eq_top.mp h1)
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  refine hf (LinearMap.ext fun x => ?_)
  have hf' : ∀ x : Fin n → ℝ, f x = ∑ i, x i * f (fun j => if i = j then 1 else 0) := fun x =>
    LinearMap.pi_apply_eq_sum_univ f x
  have h1 : ∑ i, f (fun j => if i = j then 1 else 0) • l i = 0 := by
    ext z
    have h2 : f (fun i => l i z) = 0 := hle ⟨z, rfl⟩
    rw [hf'] at h2
    rw [sum_apply, zero_apply]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h2
    rw [smul_apply, smul_eq_mul, mul_comm]
  have h3 := Fintype.linearIndependent_iff.mp h _ h1
  rw [hf', LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [h3 i, mul_zero]

end Covectors

/-! ### Integrals in involution -/

section Involution

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {P : Set Z} {n : ℕ}

/-- Smooth functions `F₁, …, Fₙ` are **integrals in involution** of the Hamiltonian function `H` if
`{Fᵢ, H} = 0` and `{Fᵢ, Fⱼ} = 0` for all `i, j`.

In Lean: the phase space `P` is an open set, the image of a chart.

Partial: Phase spaces that are not the image of one chart are left out. -/
@[book "def:larn-involution"]
structure InInvolution (σ : SymplecticForm P) (H : Z → ℝ) (F : Fin n → Z → ℝ) : Prop where
  smoothH : ContDiffOn ℝ ∞ H P
  smooth : ∀ i, ContDiffOn ℝ ∞ (F i) P
  integral : ∀ i, ∀ z ∈ P, σ.bracket (F i) H z = 0
  involution : ∀ i j, ∀ z ∈ P, σ.bracket (F i) (F j) z = 0

/-- The points of `P` at which `dF₁, …, dFₙ` are independent. -/
def regularSet (P : Set Z) (F : Fin n → Z → ℝ) : Set Z :=
  {z | z ∈ P ∧ LinearIndependent ℝ fun i => fderiv ℝ (F i) z}

/-- The system `(P, σ, H)` is a **Liouville integrable system** if `H` has `n` integrals in
involution `F₁, …, Fₙ`, with `2n = dim P`, such that the set of the points where `dF₁, …, dFₙ` are
linearly dependent has measure zero.

In Lean: measure zero is meant for each Haar measure of the space of the chart.

Partial: Phase spaces that are not the image of one chart are left out. -/
@[book "def:larn-integrable"]
def IsIntegrableSystem [MeasurableSpace Z] (σ : SymplecticForm P) (H : Z → ℝ) (n : ℕ) : Prop :=
  Module.finrank ℝ Z = 2 * n ∧ ∃ F : Fin n → Z → ℝ, InInvolution σ H F ∧
    ∀ μ : Measure Z, μ.IsAddHaarMeasure → μ (P \ regularSet P F) = 0

/-- The level set `M_f` of the point `f`. -/
def levelSet (P : Set Z) (F : Fin n → Z → ℝ) (f : Fin n → ℝ) : Set Z :=
  {z | z ∈ P ∧ ∀ i, F i z = f i}

/-- A **regular component** of `M_f` is a connected component `T` of `M_f` such that
`dF₁, …, dFₙ` are independent at each point of `T`.

Partial: Phase spaces that are not the image of one chart are left out. -/
@[book "def:larn-regular-component"]
structure IsRegularComponent (P : Set Z) (F : Fin n → Z → ℝ) (f : Fin n → ℝ) (T : Set Z) :
    Prop where
  component : ∃ x ∈ levelSet P F f, T = connectedComponentIn (levelSet P F f) x
  indep : ∀ x ∈ T, LinearIndependent ℝ fun i => fderiv ℝ (F i) x

/-- The kernel of `dF_z = (dF₁, …, dFₙ)`, the common kernel of the differentials at `z`. -/
noncomputable def kerF (F : Fin n → Z → ℝ) (z : Z) : Submodule ℝ Z :=
  LinearMap.ker (ContinuousLinearMap.pi (fun i => fderiv ℝ (F i) z) : Z →ₗ[ℝ] Fin n → ℝ)

theorem mem_kerF {F : Fin n → Z → ℝ} {z v : Z} : v ∈ kerF F z ↔ ∀ i, fderiv ℝ (F i) z v = 0 := by
  rw [kerF, LinearMap.mem_ker]
  exact funext_iff

theorem isOpen_regularSet (hP : IsOpen P) {F : Fin n → Z → ℝ}
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) P) : IsOpen (regularSet P F) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have h1 : ContinuousAt (fun w i => fderiv ℝ (F i) w) z :=
    tendsto_pi_nhds.mpr fun i =>
      (((hF i).contDiffAt (hP.mem_nhds hz.1)).fderiv_right (m := ∞) (by simp)).continuousAt
  filter_upwards [hP.mem_nhds hz.1, h1.eventually hz.2.eventually] with w h2 h3 using ⟨h2, h3⟩

theorem hasFDerivAt_all (hP : IsOpen P) {F : Fin n → Z → ℝ} (hF : ∀ i, ContDiffOn ℝ ∞ (F i) P)
    {z : Z} (hz : z ∈ P) : HasFDerivAt (fun w i => F i w)
      (ContinuousLinearMap.pi fun i => fderiv ℝ (F i) z) z :=
  hasFDerivAt_pi.mpr fun i =>
    (((hF i).differentiableOn (by simp)).differentiableAt (hP.mem_nhds hz)).hasFDerivAt

variable [FiniteDimensional ℝ Z]

theorem finrank_kerF {F : Fin n → Z → ℝ} {z : Z}
    (h : LinearIndependent ℝ fun i => fderiv ℝ (F i) z) :
    n + Module.finrank ℝ (kerF F z) = Module.finrank ℝ Z := by
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (ContinuousLinearMap.pi (fun i => fderiv ℝ (F i) z) : Z →ₗ[ℝ] Fin n → ℝ)
  rwa [LinearMap.range_eq_top.mpr (surjective_pi_of_linearIndependent h), finrank_top,
    Module.finrank_fin_fun] at h1

omit [FiniteDimensional ℝ Z] in
/-- A diffeomorphism restricts to the preimage of a smaller open set. -/
theorem IsDiffeo.restrict_image {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {φ : Z → W}
    {G : W → Z} {U : Set Z} {V B : Set W} (D : IsDiffeo φ G U V) (hB : IsOpen B) (hBV : B ⊆ V) :
    IsDiffeo φ G (U ∩ φ ⁻¹' B) B where
  isOpen := D.smooth.continuousOn.isOpen_inter_preimage D.isOpen hB
  isOpen' := hB
  smooth := D.smooth.mono inter_subset_left
  smooth' := D.smooth'.mono hBV
  mapsTo := fun _ hz => hz.2
  mapsTo' := fun y hy => ⟨D.mapsTo' (hBV hy), by
    have h1 : φ (G y) = y := D.right_inv (hBV hy)
    rw [mem_preimage, h1]
    exact hy⟩
  left_inv := fun _ hz => D.left_inv hz.1
  right_inv := fun _ hy => D.right_inv (hBV hy)

/-- Coordinates near a regular point `x`: the values of `F₁, …, Fₙ` and a projection to the kernel
of `dF_x`. They map an open set `U` onto the product of two balls. -/
theorem exists_straight (hP : IsOpen P) {F : Fin n → Z → ℝ} (hF : ∀ i, ContDiffOn ℝ ∞ (F i) P)
    {x : Z} (hx : x ∈ regularSet P F) :
    ∃ π : Z →L[ℝ] kerF F x, (∀ v : kerF F x, π v = v) ∧ ∃ r > 0, ∃ U ⊆ regularSet P F, x ∈ U ∧
      ∃ G, IsDiffeo (fun z => (fun i => F i z, π z)) G U
        (ball (fun i => F i x) r ×ˢ ball (π x) r) := by
  obtain ⟨g, hg⟩ := (kerF F x).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hπ : ∀ v : kerF F x, LinearMap.toContinuousLinearMap g v = v := fun v =>
    LinearMap.congr_fun hg v
  obtain ⟨π, hπ'⟩ : ∃ π : Z →L[ℝ] kerF F x, π = LinearMap.toContinuousLinearMap g := ⟨_, rfl⟩
  rw [← hπ'] at hπ
  refine ⟨π, hπ, ?_⟩
  have hO := isOpen_regularSet hP hF
  have hOP : regularSet P F ⊆ P := fun z hz => hz.1
  have hd := (hasFDerivAt_all hP hF hx.1).prodMk (π.hasFDerivAt (x := x))
  obtain ⟨e, he⟩ := exists_equiv_of_injective
    ((ContinuousLinearMap.pi fun i => fderiv ℝ (F i) x).prod π)
    (fun a ha => by
      have h1 : ContinuousLinearMap.pi (fun i => fderiv ℝ (F i) x) a = 0 := congrArg Prod.fst ha
      have h2 : π a = 0 := congrArg Prod.snd ha
      have h3 : a ∈ kerF F x := h1
      have h4 := hπ ⟨a, h3⟩
      rw [h2] at h4
      exact (congrArg Subtype.val h4).symm)
    (by rw [Module.finrank_prod, Module.finrank_fin_fun, finrank_kerF hx.2])
  have hsm : ContDiffOn ℝ ∞ (fun z => (fun i => F i z, π z)) (regularSet P F) :=
    (contDiffOn_pi.mpr fun i => (hF i).mono hOP).prodMk π.contDiff.contDiffOn
  obtain ⟨U, hU, hxU, hUO, G, D⟩ := exists_local_isDiffeo_equiv hO hsm hx e
    (he.trans hd.fderiv.symm)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp D.isOpen' _ (D.mapsTo hxU)
  rw [← ball_prod_same] at hball
  have hB : IsOpen (ball (fun i => F i x) r ×ˢ ball (π x) r) := isOpen_ball.prod isOpen_ball
  have hxB : ((fun i => F i x, π x) : (Fin n → ℝ) × kerF F x) ∈
      ball (fun i => F i x) r ×ˢ ball (π x) r := ⟨mem_ball_self hr, mem_ball_self hr⟩
  exact ⟨r, hr, U ∩ (fun z => (fun i => F i z, π z)) ⁻¹'
    (ball (fun i => F i x) r ×ˢ ball (π x) r), fun z hz => hUO hz.1, ⟨hxU, hxB⟩, G,
    D.restrict_image hB hball⟩

/-! ### Regular components -/

/-- `v` is a tangent vector of the set `T` at `x`: the velocity of a curve in `T` through `x`. -/
def IsTangent (T : Set Z) (x v : Z) : Prop :=
  ∃ γ : ℝ → Z, γ 0 = x ∧ (∀ᶠ t in 𝓝 0, γ t ∈ T) ∧ HasDerivAt γ v 0

namespace IsRegularComponent

variable {F : Fin n → Z → ℝ} {f : Fin n → ℝ} {T : Set Z}

omit [FiniteDimensional ℝ Z] in
theorem subset (h : IsRegularComponent P F f T) : T ⊆ levelSet P F f := by
  obtain ⟨x, -, rfl⟩ := h.component
  exact connectedComponentIn_subset _ _

omit [FiniteDimensional ℝ Z] in
theorem isConnected (h : IsRegularComponent P F f T) : IsConnected T := by
  obtain ⟨x, hx, rfl⟩ := h.component
  exact isConnected_connectedComponentIn_iff.mpr hx

omit [FiniteDimensional ℝ Z] in
/-- A connected subset of the level set that meets `T` is a part of `T`. -/
theorem subset_of_isPreconnected (h : IsRegularComponent P F f T) {S : Set Z}
    (hS : IsPreconnected S) (hSM : S ⊆ levelSet P F f) {x : Z} (hx : x ∈ T) (hxS : x ∈ S) :
    S ⊆ T := by
  obtain ⟨y, -, rfl⟩ := h.component
  rw [connectedComponentIn_eq hx]
  exact hS.subset_connectedComponentIn hxS hSM

omit [FiniteDimensional ℝ Z] in
theorem mem_regularSet (h : IsRegularComponent P F f T) {x : Z} (hx : x ∈ T) :
    x ∈ regularSet P F := ⟨(h.subset hx).1, h.indep x hx⟩

omit [FiniteDimensional ℝ Z] in
/-- In the coordinates of `exists_straight`, the set `T` is the slice `F = f`. -/
theorem inter_eq (h : IsRegularComponent P F f T) {x : Z} (hx : x ∈ T) {π : Z →L[ℝ] kerF F x}
    {r : ℝ} (hr : 0 < r) {U : Set Z} (hU : U ⊆ regularSet P F) (hxU : x ∈ U)
    {G : (Fin n → ℝ) × kerF F x → Z}
    (D : IsDiffeo (fun z => (fun i => F i z, π z)) G U
      (ball (fun i => F i x) r ×ˢ ball (π x) r)) :
    T ∩ U = {z | z ∈ U ∧ ∀ i, F i z = f i} := by
  have hfx : (fun i => F i x) = f := funext (h.subset hx).2
  refine Subset.antisymm (fun z hz => ⟨hz.2, (h.subset hz.1).2⟩) fun z hz => ⟨?_, hz.1⟩
  have hS : IsPreconnected (G '' ({f} ×ˢ ball (π x) r)) := by
    refine (isPreconnected_singleton.prod (convex_ball _ _).isPreconnected).image _
      (D.smooth'.continuousOn.mono ?_)
    rintro ⟨y, k⟩ ⟨hy, hk⟩
    refine ⟨?_, hk⟩
    rw [mem_singleton_iff.mp hy, ← hfx]
    exact mem_ball_self hr
  have hmem : ∀ w ∈ U, (∀ i, F i w = f i) → w ∈ G '' ({f} ×ˢ ball (π x) r) := fun w hw hwf =>
    ⟨(fun i => F i w, π w), ⟨funext hwf, (D.mapsTo hw).2⟩, D.left_inv hw⟩
  refine h.subset_of_isPreconnected hS ?_ hx (hmem x hxU (h.subset hx).2) (hmem z hz.1 hz.2)
  rintro _ ⟨⟨y, k⟩, ⟨hy, hk⟩, rfl⟩
  have hy' : y = f := hy
  have hyk : (y, k) ∈ ball (fun i => F i x) r ×ˢ ball (π x) r := by
    refine ⟨?_, hk⟩
    rw [hy', ← hfx]
    exact mem_ball_self hr
  refine ⟨(hU (D.mapsTo' hyk)).1, fun i => ?_⟩
  have h1 := congrArg (fun p : (Fin n → ℝ) × kerF F x => p.1 i) (D.right_inv hyk)
  change F i (G (y, k)) = y i at h1
  rw [h1, hy']

/-- A regular component `T` of `M_f` is a connected embedded submanifold of `P`. It is open and
closed in `M_f`, and the tangent space `T_xT` is `ker dF_x`, of dimension `n`.

In Lean: near each point of `T` there are smooth coordinates `(F₁, …, Fₙ, π)` of `P` in which `T` is
the slice `F = f`. The tangent vectors are the velocities of the curves in `T`.

Partial: Phase spaces that are not the image of one chart are left out. -/
@[book "lem:larn-regular-component"]
theorem isSubmanifold (h : IsRegularComponent P F f T) (hP : IsOpen P)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) P) :
    IsConnected T ∧ (∃ O, IsOpen O ∧ T = levelSet P F f ∩ O) ∧
    (∃ C, IsClosed C ∧ T = levelSet P F f ∩ C) ∧
    (∀ x ∈ T, ∃ π : Z →L[ℝ] kerF F x, ∃ r > 0, ∃ U G, x ∈ U ∧
      IsDiffeo (fun z => (fun i => F i z, π z)) G U
        (ball (fun i => F i x) r ×ˢ ball (π x) r) ∧
      T ∩ U = {z | z ∈ U ∧ ∀ i, F i z = f i}) ∧
    ∀ x ∈ T, (∀ v, IsTangent T x v ↔ v ∈ kerF F x) ∧
      (Module.finrank ℝ Z = 2 * n → Module.finrank ℝ (kerF F x) = n) := by
  have hstr : ∀ x ∈ T, ∃ π : Z →L[ℝ] kerF F x, (∀ v : kerF F x, π v = v) ∧
      ∃ r > 0, ∃ U ⊆ regularSet P F, x ∈ U ∧ ∃ G, IsDiffeo (fun z => (fun i => F i z, π z)) G U
        (ball (fun i => F i x) r ×ˢ ball (π x) r) := fun x hx =>
    exists_straight hP hF (h.mem_regularSet hx)
  refine ⟨h.isConnected, ?_, ⟨closure T, isClosed_closure, ?_⟩, ?_, ?_⟩
  · choose! π hπ r hr U hUO hxU G D using hstr
    refine ⟨⋃ x ∈ T, U x, isOpen_biUnion fun x hx => (D x hx).isOpen, ?_⟩
    refine Subset.antisymm (fun z hz => ⟨h.subset hz, mem_iUnion₂.mpr ⟨z, hz, hxU z hz⟩⟩) ?_
    rintro z ⟨hz, hzU⟩
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hzU
    have h1 : z ∈ {z | z ∈ U x ∧ ∀ i, F i z = f i} := ⟨hzx, hz.2⟩
    rw [← h.inter_eq hx (hr x hx) (hUO x hx) (hxU x hx) (D x hx)] at h1
    exact h1.1
  · refine Subset.antisymm (fun z hz => ⟨h.subset hz, subset_closure hz⟩) ?_
    obtain ⟨x, hx⟩ := h.isConnected.nonempty
    refine h.subset_of_isPreconnected (h.isConnected.isPreconnected.subset_closure
      (fun z hz => ⟨h.subset hz, subset_closure hz⟩) inter_subset_right) inter_subset_left hx
      ⟨h.subset hx, subset_closure hx⟩
  · intro x hx
    obtain ⟨π, -, r, hr, U, hUO, hxU, G, D⟩ := hstr x hx
    exact ⟨π, r, hr, U, G, hxU, D, h.inter_eq hx hr hUO hxU D⟩
  · intro x hx
    refine ⟨fun v => ⟨?_, fun hv => ?_⟩, fun hdim => ?_⟩
    · rintro ⟨γ, h0, hγ, hd⟩
      refine mem_kerF.mpr fun i => ?_
      have h1 : HasFDerivAt (F i) (fderiv ℝ (F i) x) (γ 0) := by
        rw [h0]
        exact (((hF i).differentiableOn (by simp)).differentiableAt
          (hP.mem_nhds (h.subset hx).1)).hasFDerivAt
      have h2 := h1.comp_hasDerivAt 0 hd
      have h3 : (fun t => F i (γ t)) =ᶠ[𝓝 0] fun _ => f i := by
        filter_upwards [hγ] with t ht using (h.subset ht).2 i
      exact (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_const (0 : ℝ) (f i))
    · obtain ⟨π, hπ, r, hr, U, hUO, hxU, G, D⟩ := hstr x hx
      have hB := D.isOpen'.mem_nhds (D.mapsTo hxU)
      have hG : HasFDerivAt G (fderiv ℝ G (fun i => F i x, π x)) (fun i => F i x, π x) :=
        ((D.smooth'.differentiableOn (by simp)).differentiableAt hB).hasFDerivAt
      have hΦ := (hasFDerivAt_all hP hF (h.subset hx).1).prodMk (π.hasFDerivAt (x := x))
      have h1 := HasFDerivAt.comp (g := G) x hG hΦ
      have h2 := (h1.congr_of_eventuallyEq (f₁ := fun z => z) (by
        filter_upwards [D.isOpen.mem_nhds hxU] with z hz using (D.left_inv hz).symm)).unique
        (hasFDerivAt_id x)
      have h3 : fderiv ℝ G (fun i => F i x, π x)
          (ContinuousLinearMap.pi (fun i => fderiv ℝ (F i) x) v, π v) = v :=
        congrArg (fun l : Z →L[ℝ] Z => l v) h2
      have h4 : ContinuousLinearMap.pi (fun i => fderiv ℝ (F i) x) v = 0 := hv
      have hγ : HasDerivAt (fun t : ℝ => ((fun i => F i x, π x + t • π v) :
          (Fin n → ℝ) × kerF F x)) (0, π v) 0 := by
        have h5 : HasDerivAt (fun t : ℝ => π x + t • π v) (π v) 0 := by
          have h6 := ((hasDerivAt_id (0 : ℝ)).smul_const (π v)).const_add (π x)
          rwa [one_smul] at h6
        exact (hasDerivAt_const (0 : ℝ) (fun i => F i x)).prodMk h5
      have h0 : ((fun i => F i x, π x + (0 : ℝ) • π v) : (Fin n → ℝ) × kerF F x) =
          (fun i => F i x, π x) := by rw [zero_smul, add_zero]
      refine ⟨fun t => G (fun i => F i x, π x + t • π v), ?_, ?_, ?_⟩
      · change G _ = x
        rw [h0]
        exact D.left_inv hxU
      · have h5 := hγ.continuousAt.eventually (p := fun p => p ∈
          ball (fun i => F i x) r ×ˢ ball (π x) r) (by
            beta_reduce
            rw [h0]
            exact hB)
        filter_upwards [h5] with t ht
        have h6 : G (fun i => F i x, π x + t • π v) ∈ {z | z ∈ U ∧ ∀ i, F i z = f i} := by
          refine ⟨D.mapsTo' ht, fun i => ?_⟩
          have h7 := congrArg (fun p : (Fin n → ℝ) × kerF F x => p.1 i) (D.right_inv ht)
          exact Eq.trans h7 ((h.subset hx).2 i)
        rw [← h.inter_eq hx hr hUO hxU D] at h6
        exact h6.1
      · have hG' : HasFDerivAt G (fderiv ℝ G (fun i => F i x, π x))
            (fun i => F i x, π x + (0 : ℝ) • π v) := by
          rw [h0]
          exact hG
        have h5 := hG'.comp_hasDerivAt 0 hγ
        rw [h4] at h3
        rw [h3] at h5
        exact h5
    · have h1 := finrank_kerF (h.indep x hx)
      lia

end IsRegularComponent

end Involution

/-! ### The Hamiltonian fields of the integrals -/

section Fields

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {P : Set Z}
  {n : ℕ} {σ : SymplecticForm P} {H : Z → ℝ} {F : Fin n → Z → ℝ}

namespace SymplecticForm

/-- A sum of Hamiltonian fields, paired with a vector. -/
theorem form_sum_field (σ : SymplecticForm P) {z : Z} (hz : z ∈ P) (F : Fin n → Z → ℝ)
    (c : Fin n → ℝ) (b : Z) :
    σ.form z (∑ i, c i • σ.field (F i) z) b = ∑ i, c i * fderiv ℝ (F i) z b := by
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_apply, σ.form_field hz, smul_eq_mul]

theorem linearIndependent_field (σ : SymplecticForm P) {z : Z} (hz : z ∈ regularSet P F) :
    LinearIndependent ℝ fun i => σ.field (F i) z := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  refine Fintype.linearIndependent_iff.mp hz.2 c (ContinuousLinearMap.ext fun b => ?_)
  have h1 := σ.form_sum_field hz.1 F c b
  rw [hc, map_zero, zero_apply] at h1
  rw [sum_apply, zero_apply, h1]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- At a regular point the fields of `n` functions in involution are a basis of `ker dF`, if the
dimension is `2n`. -/
theorem span_field (σ : SymplecticForm P) (hdim : Module.finrank ℝ Z = 2 * n)
    (hinv : ∀ i j, ∀ z ∈ P, σ.bracket (F i) (F j) z = 0) {z : Z} (hz : z ∈ regularSet P F) :
    Submodule.span ℝ (range fun i => σ.field (F i) z) = kerF F z := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    refine mem_kerF.mpr fun j => ?_
    rw [← σ.bracket_eq hz.1]
    exact hinv j i z hz.1
  · rw [finrank_span_eq_card (σ.linearIndependent_field hz), Fintype.card_fin]
    have h1 := finrank_kerF hz.2
    lia

theorem mem_kerF_iff (σ : SymplecticForm P) (hdim : Module.finrank ℝ Z = 2 * n)
    (hinv : ∀ i j, ∀ z ∈ P, σ.bracket (F i) (F j) z = 0) {z : Z} (hz : z ∈ regularSet P F) {v : Z} :
    v ∈ kerF F z ↔ ∃ c : Fin n → ℝ, ∑ i, c i • σ.field (F i) z = v := by
  rw [← σ.span_field hdim hinv hz, Submodule.mem_span_range_iff_exists_fun]

/-- At a regular point the differential of a function in involution with all `Fᵢ` is a combination
of `dF₁, …, dFₙ`, and so is its field. -/
theorem exists_combination (σ : SymplecticForm P) (hdim : Module.finrank ℝ Z = 2 * n)
    (hinv : ∀ i j, ∀ z ∈ P, σ.bracket (F i) (F j) z = 0) {z : Z} (hz : z ∈ regularSet P F)
    {G : Z → ℝ} (hG : ∀ i, σ.bracket G (F i) z = 0) :
    ∃ c : Fin n → ℝ, σ.field G z = ∑ i, c i • σ.field (F i) z ∧
      fderiv ℝ G z = ∑ i, c i • fderiv ℝ (F i) z := by
  have h1 : σ.field G z ∈ kerF F z := mem_kerF.mpr fun i => by
    rw [← σ.bracket_eq hz.1, σ.bracket_skew hz.1, hG, neg_zero]
  obtain ⟨c, hc⟩ := (σ.mem_kerF_iff hdim hinv hz).mp h1
  refine ⟨c, hc.symm, ContinuousLinearMap.ext fun b => ?_⟩
  rw [← σ.form_field hz.1, ← hc, σ.form_sum_field hz.1, sum_apply]
  exact Finset.sum_congr rfl fun i _ => rfl

end SymplecticForm

/-- Let `T` be a regular component of `M_f`. Then `σ_x(u, w) = 0` for all `x ∈ T` and
`u, w ∈ T_xT`. A vector `u` with `σ_x(u, w) = 0` for all `w ∈ T_xT` is itself in `T_xT`. At a
regular point, a smooth function `G` with `{G, Fᵢ} = 0` for all `i` has a differential `dG` that is
a linear combination of `dF₁, …, dFₙ`.

In Lean: `T_xT` is the kernel of `dF_x`, see `IsRegularComponent.isSubmanifold`.

Partial: Phase spaces that are not the image of one chart are left out. -/
@[book "prop:larn-lagrangian"]
theorem InInvolution.lagrangian (h : InInvolution σ H F) (hdim : Module.finrank ℝ Z = 2 * n) :
    (∀ (f : Fin n → ℝ) (T : Set Z), IsRegularComponent P F f T → ∀ x ∈ T,
      (∀ u ∈ kerF F x, ∀ w ∈ kerF F x, σ.form x u w = 0) ∧
      ∀ u, (∀ w ∈ kerF F x, σ.form x u w = 0) → u ∈ kerF F x) ∧
    ∀ x ∈ regularSet P F, ∀ G : Z → ℝ, ContDiffOn ℝ ∞ G P → (∀ i, σ.bracket G (F i) x = 0) →
      ∃ c : Fin n → ℝ, fderiv ℝ G x = ∑ i, c i • fderiv ℝ (F i) x := by
  refine ⟨fun f T hT x hx => ?_, fun x hx G _ hG => ?_⟩
  · have hr := hT.mem_regularSet hx
    refine ⟨fun u hu w hw => ?_, fun u hu => mem_kerF.mpr fun i => ?_⟩
    · obtain ⟨c, rfl⟩ := (σ.mem_kerF_iff hdim h.involution hr).mp hu
      rw [σ.form_sum_field hr.1]
      exact Finset.sum_eq_zero fun i _ => by rw [mem_kerF.mp hw i, mul_zero]
    · have h1 : σ.field (F i) x ∈ kerF F x := by
        rw [← σ.span_field hdim h.involution hr]
        exact Submodule.subset_span ⟨i, rfl⟩
      rw [← σ.form_field hr.1, σ.skew x hr.1, hu _ h1, neg_zero]
  · obtain ⟨c, -, hc⟩ := σ.exists_combination hdim h.involution hx hG
    exact ⟨c, hc⟩

theorem InInvolution.field_mem (h : InInvolution σ H F) (hdim : Module.finrank ℝ Z = 2 * n) {z : Z}
    (hz : z ∈ regularSet P F) (i : Fin n) : σ.field (F i) z ∈ kerF F z := by
  rw [← σ.span_field hdim h.involution hz]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The fields of functions in involution commute. -/
theorem InInvolution.lieBracket_eq_zero (h : InInvolution σ H F) (i j : Fin n) {z : Z}
    (hz : z ∈ P) : VectorField.lieBracket ℝ (σ.field (F i)) (σ.field (F j)) z = 0 := by
  rw [lieBracket_field σ (h.smooth i) (h.smooth j) hz, neg_eq_zero, SymplecticForm.field]
  have h1 : σ.bracket (F i) (F j) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [σ.isOpen.mem_nhds hz] with w hw using h.involution i j w hw
  rw [h1.fderiv_eq, fderiv_fun_const]
  exact map_zero _

/-- If `dK` is a combination of the `dFᵢ` and the `Fᵢ` are constant along `g`, then the
derivative of `K` along `g` is zero. -/
theorem hasFDerivAt_zero_along {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} {F : Fin n → Z → ℝ} {K : Z → ℝ} {g : W → Z}
    {k : W} {y : Fin n → ℝ} (hg : DifferentiableAt ℝ g k)
    (hF : ∀ i, DifferentiableAt ℝ (F i) (g k)) (hK : DifferentiableAt ℝ K (g k))
    (hy : ∀ i, ∀ᶠ k' in 𝓝 k, F i (g k') = y i)
    (hc : ∃ c : Fin n → ℝ, fderiv ℝ K (g k) = ∑ i, c i • fderiv ℝ (F i) (g k)) :
    HasFDerivAt (fun k => K (g k)) (0 : W →L[ℝ] ℝ) k := by
  have h4 := HasFDerivAt.comp (g := K) (f := g) k hK.hasFDerivAt hg.hasFDerivAt
  refine h4.congr_fderiv (ContinuousLinearMap.ext fun b => ?_)
  obtain ⟨c, hc⟩ := hc
  have h5 : ∀ i, fderiv ℝ (F i) (g k) (fderiv ℝ g k b) = 0 := fun i => by
    have h7 := HasFDerivAt.comp (g := F i) (f := g) k (hF i).hasFDerivAt hg.hasFDerivAt
    have h8 : (fun _ => y i) =ᶠ[𝓝 k] F i ∘ g := by
      filter_upwards [hy i] with k' hk' using hk'.symm
    exact congrArg (fun l : W →L[ℝ] ℝ => l b)
      ((h7.congr_of_eventuallyEq h8).unique (hasFDerivAt_const (y i) k))
  change fderiv ℝ K (g k) (fderiv ℝ g k b) = 0
  rw [hc, sum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_apply, h5, smul_zero]

/-- Let the `Fᵢ` be a part of coordinates on `U`. If `dK` is a combination of the `dFᵢ` on `U`, then
`K` does not depend on the other coordinates. -/
theorem eq_of_combination {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} {F : Fin n → Z → ℝ} {K : Z → ℝ} {φ : Z → W}
    {G : (Fin n → ℝ) × W → Z} {U : Set Z} {a : Fin n → ℝ} {b : W} {r : ℝ} (hr : 0 < r)
    (D : IsDiffeo (fun z => (fun i => F i z, φ z)) G U (ball a r ×ˢ ball b r))
    (hF : ∀ i, ∀ w ∈ U, DifferentiableAt ℝ (F i) w) (hK : ∀ w ∈ U, DifferentiableAt ℝ K w)
    (hc : ∀ w ∈ U, ∃ c : Fin n → ℝ, fderiv ℝ K w = ∑ i, c i • fderiv ℝ (F i) w) {z : Z}
    (hz : z ∈ U) : K z = K (G (fun i => F i z, b)) := by
  obtain ⟨y, hy⟩ : ∃ y, y = fun i => F i z := ⟨_, rfl⟩
  have hzB := D.mapsTo hz
  have hyB : y ∈ ball a r := by
    rw [hy]
    exact hzB.1
  have hslice : ∀ k ∈ ball b r, HasFDerivAt (fun k => K (G (y, k))) (0 : W →L[ℝ] ℝ) k := by
    intro k hk
    have hyk : (y, k) ∈ ball a r ×ˢ ball b r := ⟨hyB, hk⟩
    have hw : G (y, k) ∈ U := D.mapsTo' hyk
    have h1 : DifferentiableAt ℝ G (y, k) :=
      (D.smooth'.differentiableOn (by simp)).differentiableAt (D.isOpen'.mem_nhds hyk)
    have h2 : DifferentiableAt ℝ (fun k => G (y, k)) k :=
      (HasFDerivAt.comp (g := G) (f := fun k => (y, k)) k h1.hasFDerivAt
        (hasFDerivAt_prodMk_right y k)).differentiableAt
    refine hasFDerivAt_zero_along (F := F) (y := y) h2 (fun i => hF i _ hw) (hK _ hw)
      (fun i => ?_) (hc _ hw)
    filter_upwards [isOpen_ball.mem_nhds hk] with k' hk'
    have hyk' : (y, k') ∈ ball a r ×ˢ ball b r := ⟨hyB, hk'⟩
    exact congrFun (Prod.ext_iff.mp (D.right_inv hyk')).1 i
  have h1 := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball b r).isPreconnected
    (fun k hk => (hslice k hk).differentiableAt.differentiableWithinAt)
    (fun k hk => (hslice k hk).fderiv) hzB.2 (mem_ball_self hr)
  have h2 : G (y, φ z) = z := by
    rw [hy]
    exact D.left_inv hz
  change K (G (y, φ z)) = K (G (y, b)) at h1
  rw [h2] at h1
  rw [h1, hy]

/-- Near a regular point, a function that is in involution with all `Fᵢ` is a function of
`F₁, …, Fₙ`. -/
theorem InInvolution.exists_function (h : InInvolution σ H F)
    (hdim : Module.finrank ℝ Z = 2 * n) {x : Z} (hx : x ∈ regularSet P F) {K : Z → ℝ}
    (hK : ContDiffOn ℝ ∞ K P) (hKF : ∀ i, ∀ z ∈ P, σ.bracket K (F i) z = 0) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ regularSet P F ∧ ∃ r > 0, ∃ k : (Fin n → ℝ) → ℝ,
      ContDiffOn ℝ ∞ k (ball (fun i => F i x) r) ∧
      ∀ z ∈ U, (fun i => F i z) ∈ ball (fun i => F i x) r ∧ K z = k fun i => F i z := by
  obtain ⟨π, -, r, hr, U, hUO, hxU, G, D⟩ := exists_straight σ.isOpen h.smooth hx
  have hcen : π x ∈ ball (π x) r := mem_ball_self hr
  refine ⟨U, D.isOpen, hxU, hUO, r, hr, fun y => K (G (y, π x)), ?_, fun z hz =>
    ⟨(D.mapsTo hz).1, ?_⟩⟩
  · have h1 : ContDiffOn ℝ ∞ (fun y : Fin n → ℝ => G (y, π x)) (ball (fun i => F i x) r) :=
      D.smooth'.comp (contDiffOn_id.prodMk contDiffOn_const) fun y hy => ⟨hy, hcen⟩
    exact hK.comp h1 fun y hy => (hUO (D.mapsTo' ⟨hy, hcen⟩)).1
  exact eq_of_combination hr D
    (fun i w hw => ((h.smooth i).differentiableOn (by simp)).differentiableAt
      (σ.isOpen.mem_nhds (hUO hw).1))
    (fun w hw => (hK.differentiableOn (by simp)).differentiableAt (σ.isOpen.mem_nhds (hUO hw).1))
    (fun w hw => by
      obtain ⟨c, -, hc⟩ := σ.exists_combination hdim h.involution (hUO hw)
        fun i => hKF i _ (hUO hw).1
      exact ⟨c, hc⟩) hz

/-- Let `T` be a regular component of `M_f`.
1. The fields `X_{F₁}, …, X_{Fₙ}` are tangent to `T`, and at each point they form a basis of its
   tangent space.
2. `[X_{Fᵢ}, X_{Fⱼ}] = 0` on `P` for all `i, j`.

In Lean: these are parts 1 and 2, and the tangent space is the kernel of `dF_x`.

Partial: Phase spaces that are not the image of one chart are left out. -/
@[book "prop:larn-commuting"]
theorem InInvolution.commuting_fields (h : InInvolution σ H F)
    (hdim : Module.finrank ℝ Z = 2 * n) :
    (∀ (f : Fin n → ℝ) (T : Set Z), IsRegularComponent P F f T → ∀ x ∈ T,
      (∀ i, IsTangent T x (σ.field (F i) x)) ∧ LinearIndependent ℝ (fun i => σ.field (F i) x) ∧
      Submodule.span ℝ (range fun i => σ.field (F i) x) = kerF F x) ∧
    ∀ i j, ∀ z ∈ P, VectorField.lieBracket ℝ (σ.field (F i)) (σ.field (F j)) z = 0 := by
  refine ⟨fun f T hT x hx => ?_, fun i j z hz => h.lieBracket_eq_zero i j hz⟩
  have hr := hT.mem_regularSet hx
  exact ⟨fun i => (((hT.isSubmanifold σ.isOpen h.smooth).2.2.2.2 x hx).1 _).mpr
    (h.field_mem hdim hr i), σ.linearIndependent_field hr, σ.span_field hdim h.involution hr⟩

/-- On a regular component `T` we have `X_H = ∑ aᵢ X_{Fᵢ}` with constants `a₁, …, aₙ`. This is
part 4.

Partial: Phase spaces that are not the image of one chart are left out. -/
@[book "prop:larn-commuting"]
theorem InInvolution.exists_constants (h : InInvolution σ H F)
    (hdim : Module.finrank ℝ Z = 2 * n) {f : Fin n → ℝ} {T : Set Z}
    (hT : IsRegularComponent P F f T) :
    ∃ a : Fin n → ℝ, ∀ x ∈ T, σ.field H x = ∑ i, a i • σ.field (F i) x := by
  have hH : ∀ i, ∀ z ∈ P, σ.bracket H (F i) z = 0 := fun i z hz => by
    rw [σ.bracket_skew hz, h.integral i z hz, neg_zero]
  have hex : ∀ x ∈ T, ∃ a : Fin n → ℝ, σ.field H x = ∑ i, a i • σ.field (F i) x := fun x hx => by
    obtain ⟨c, hc, -⟩ := σ.exists_combination hdim h.involution (hT.mem_regularSet hx)
      fun i => hH i x (hT.subset hx).1
    exact ⟨c, hc⟩
  choose! a ha using hex
  -- the coefficients do not change near a point
  have hloc : ∀ x ∈ T, ∀ᶠ y in 𝓝[T] x, a x = a y := by
    intro x hx
    obtain ⟨U, hU, hxU, hUO, r, hr, k, hk, hKk⟩ := h.exists_function hdim (hT.mem_regularSet hx)
      h.smoothH hH
    have hval : ∀ y ∈ T, (fun i => F i y) = f := fun y hy => funext (hT.subset hy).2
    have hcoef : ∀ y ∈ T, y ∈ U → a y = fun i => fderiv ℝ k f (Pi.single i 1) := by
      intro y hy hyU
      have hyP := (hT.subset hy).1
      have h1 : HasFDerivAt k (fderiv ℝ k fun i => F i y) (fun i => F i y) :=
        ((hk.differentiableOn (by simp)).differentiableAt
          (isOpen_ball.mem_nhds (hKk y hyU).1)).hasFDerivAt
      have h2 := HasFDerivAt.comp (g := k) y h1 (hasFDerivAt_all σ.isOpen h.smooth hyP)
      have h3 : HasFDerivAt H ((fderiv ℝ k fun i => F i y).comp
          (ContinuousLinearMap.pi fun i => fderiv ℝ (F i) y)) y := by
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [hU.mem_nhds hyU] with w hw using (hKk w hw).2
      have h4 : ∑ i, (a y i - fderiv ℝ k f (Pi.single i 1)) • fderiv ℝ (F i) y = 0 := by
        ext b
        have h5 := σ.form_field hyP H b
        rw [ha y hy, σ.form_sum_field hyP, h3.fderiv, hval y hy] at h5
        have h6 : (fderiv ℝ k f) (fun i => fderiv ℝ (F i) y b) =
            ∑ i, fderiv ℝ (F i) y b * fderiv ℝ k f (Pi.single i 1) := by
          have h7 : (fun i => fderiv ℝ (F i) y b) =
              ∑ i, fderiv ℝ (F i) y b • (Pi.single i 1 : Fin n → ℝ) :=
            pi_eq_sum_univ' fun i => fderiv ℝ (F i) y b
          conv_lhs => rw [h7]
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        have h8 : ∑ i, a y i * fderiv ℝ (F i) y b =
            ∑ i, fderiv ℝ (F i) y b * fderiv ℝ k f (Pi.single i 1) := h5.trans h6
        rw [sum_apply, zero_apply, ← sub_eq_zero.mpr h8, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_apply, smul_eq_mul]
        ring
      exact funext fun i => sub_eq_zero.mp
        (Fintype.linearIndependent_iff.mp (hT.indep y hy) _ h4 i)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)] with y hy hyU
    rw [hcoef x hx hxU, hcoef y hy hyU]
  obtain ⟨x₀, hx₀⟩ := hT.isConnected.nonempty
  refine ⟨a x₀, fun x hx => ?_⟩
  have h1 : a x₀ = a x := hT.isConnected.isPreconnected.induction₂ (fun x y => a x = a y) hloc
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm) hx₀ hx
  rw [h1]
  exact ha x hx

end Fields

end

section

open Filter Set Topology Metric
open scoped ContDiff Manifold

/-! ### The composition of `n` commuting flows -/

section Action

variable {Y : Type*}

/-- The map `g^τ = g₁^{τ₁} ∘ g₂^{τ₂} ∘ ⋯ ∘ gₙ^{τₙ}`. -/
def composeFlows : {n : ℕ} → (Fin n → ℝ → Y → Y) → (Fin n → ℝ) → Y → Y
  | 0, _, _, y => y
  | _ + 1, φ, τ, y => φ 0 (τ 0) (composeFlows (fun i => φ i.succ) (fun i => τ i.succ) y)

theorem composeFlows_zero : ∀ {n : ℕ} (φ : Fin n → ℝ → Y → Y), (∀ i y, φ i 0 y = y) →
    ∀ y, composeFlows φ 0 y = y
  | 0, _, _, _ => rfl
  | _ + 1, φ, h, y => (h 0 _).trans (composeFlows_zero (fun i => φ i.succ) (fun i => h i.succ) y)

/-- A map that commutes with all flows commutes with their composition. -/
theorem composeFlows_commute {ψ : Y → Y} : ∀ {n : ℕ} (φ : Fin n → ℝ → Y → Y),
    (∀ i s y, ψ (φ i s y) = φ i s (ψ y)) →
    ∀ τ y, ψ (composeFlows φ τ y) = composeFlows φ τ (ψ y)
  | 0, _, _, _, _ => rfl
  | _ + 1, φ, h, τ, y => by
    refine (h 0 _ _).trans (congrArg (φ 0 (τ 0)) ?_)
    exact composeFlows_commute (fun i => φ i.succ) (fun i => h i.succ) _ y

theorem composeFlows_add : ∀ {n : ℕ} (φ : Fin n → ℝ → Y → Y),
    (∀ i s t y, φ i (s + t) y = φ i s (φ i t y)) →
    (∀ i j s t y, φ i s (φ j t y) = φ j t (φ i s y)) →
    ∀ τ σ y, composeFlows φ (τ + σ) y = composeFlows φ τ (composeFlows φ σ y)
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, φ, h, hc, τ, σ, y => by
    refine (h 0 _ _ _).trans (congrArg (φ 0 (τ 0)) ?_)
    have h1 := composeFlows_add (fun i => φ i.succ) (fun i => h i.succ)
      (fun i j => hc i.succ j.succ) (fun i => τ i.succ) (fun i => σ i.succ) y
    refine (congrArg (φ 0 (σ 0)) h1).trans ?_
    exact composeFlows_commute (fun i => φ i.succ) (fun i s y => hc 0 i.succ _ s y) _ _

theorem composeFlows_single : ∀ {n : ℕ} (φ : Fin n → ℝ → Y → Y), (∀ i y, φ i 0 y = y) →
    ∀ (i : Fin n) (s : ℝ) (y : Y), composeFlows φ (Pi.single i s) y = φ i s y
  | 0, _, _, i, _, _ => i.elim0
  | n + 1, φ, h, i, s, y => by
    refine Fin.cases ?_ (fun j => ?_) i
    · have h1 : (fun j : Fin n => (Pi.single 0 s : Fin (n + 1) → ℝ) j.succ) = 0 :=
        funext fun j => Pi.single_eq_of_ne (Fin.succ_ne_zero j) s
      change φ 0 ((Pi.single 0 s : Fin (n + 1) → ℝ) 0) (composeFlows (fun i => φ i.succ)
        (fun j : Fin n => (Pi.single 0 s : Fin (n + 1) → ℝ) j.succ) y) = φ 0 s y
      rw [h1, composeFlows_zero _ (fun i => h i.succ), Pi.single_eq_same]
    · have h1 : (fun k : Fin n => (Pi.single j.succ s : Fin (n + 1) → ℝ) k.succ) =
          Pi.single j s := by
        funext k
        rcases eq_or_ne k j with rfl | hk
        · rw [Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hk,
            Pi.single_eq_of_ne fun h2 => hk (Fin.succ_injective _ h2)]
      change φ 0 ((Pi.single j.succ s : Fin (n + 1) → ℝ) 0) (composeFlows (fun i => φ i.succ)
        (fun k : Fin n => (Pi.single j.succ s : Fin (n + 1) → ℝ) k.succ) y) = φ j.succ s y
      rw [h1, composeFlows_single _ (fun i => h i.succ), Pi.single_eq_of_ne, h]
      exact (Fin.succ_ne_zero j).symm

end Action

/-! ### Commuting flows on a manifold -/

section OnManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace E Y] {n : ℕ}

theorem contMDiff_composeFlows : ∀ {n : ℕ} (φ : Fin n → ℝ → Y → Y),
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × Y => φ i p.1 p.2) →
    ContMDiff (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      fun p : (Fin n → ℝ) × Y => composeFlows φ p.1 p.2
  | 0, _, _ => contMDiff_snd
  | n + 1, φ, h => by
    have h0 : ContMDiff (𝓘(ℝ, Fin (n + 1) → ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        fun p : (Fin (n + 1) → ℝ) × Y => p.1 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).contMDiff.comp
        contMDiff_fst
    have h1 : ContMDiff (𝓘(ℝ, Fin (n + 1) → ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin n → ℝ) ∞
        fun p : (Fin (n + 1) → ℝ) × Y => fun i : Fin n => p.1 i.succ :=
      (ContinuousLinearMap.pi fun i : Fin n => ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) => ℝ) i.succ).contMDiff.comp contMDiff_fst
    have h2 := (contMDiff_composeFlows (fun i => φ i.succ) fun i => h i.succ).comp
      (h1.prodMk contMDiff_snd)
    exact (h 0).comp (h0.prodMk h2)

/-- Complete commuting smooth fields `X₁, …, Xₙ` on a manifold `Y`, given by their flows
`g₁, …, gₙ`.

In Lean: the hypothesis `[Xᵢ, Xⱼ] = 0` of the book is used only through the theorem that then the
flows commute. So here the data are the commuting flows, and `CommutingFlows.field` gives back the
fields. -/
structure CommutingFlows (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (Y : Type*)
    [TopologicalSpace Y] [ChartedSpace E Y] (n : ℕ) where
  /-- The flow `gᵢ` of the field `Xᵢ`. -/
  flow : Fin n → ℝ → Y → Y
  smooth : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × Y => flow i p.1 p.2
  zero : ∀ i y, flow i 0 y = y
  add : ∀ i s t y, flow i (s + t) y = flow i s (flow i t y)
  comm : ∀ i j s t y, flow i s (flow j t y) = flow j t (flow i s y)

namespace CommutingFlows

variable (A : CommutingFlows E Y n)

/-- The field `Xᵢ`: the velocity of the flow `gᵢ` at the time `0`. -/
noncomputable def field (i : Fin n) (y : Y) : E :=
  der (E := ℝ) (F := E) (fun s => A.flow i s y) 0 1

/-- The map `g^τ`. -/
def act (τ : Fin n → ℝ) (y : Y) : Y := composeFlows A.flow τ y

theorem act_zero (y : Y) : A.act 0 y = y := composeFlows_zero _ A.zero y

theorem act_add (τ σ : Fin n → ℝ) (y : Y) : A.act (τ + σ) y = A.act τ (A.act σ y) :=
  composeFlows_add _ A.add A.comm τ σ y

theorem act_single (i : Fin n) (s : ℝ) (y : Y) : A.act (Pi.single i s) y = A.flow i s y :=
  composeFlows_single _ A.zero i s y

theorem contMDiff_act : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
    fun p : (Fin n → ℝ) × Y => A.act p.1 p.2 :=
  contMDiff_composeFlows _ A.smooth

/-- The orbit map `Θ(τ) = g^τ(y)` is smooth. -/
theorem contMDiff_orbit (y : Y) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) ∞ fun τ => A.act τ y :=
  A.contMDiff_act.comp (contMDiff_id.prodMk contMDiff_const)

theorem mdifferentiableAt_orbit (y : Y) (τ : Fin n → ℝ) :
    MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) (fun τ => A.act τ y) τ :=
  (A.contMDiff_orbit y).contMDiffAt.mdifferentiableAt (by simp)

/-- The differential of the orbit map at `0` carries `eᵢ` to `Xᵢ(y)`. -/
theorem der_orbit_single (y : Y) (i : Fin n) :
    der (E := Fin n → ℝ) (F := E) (fun τ => A.act τ y) 0 (Pi.single i 1) = A.field i y := by
  have h1 : (fun s : ℝ => A.flow i s y) =
      fun s : ℝ => (fun τ => A.act τ y) ((fun s : ℝ => s • (Pi.single i 1 : Fin n → ℝ)) s) := by
    funext s
    have h2 : s • (Pi.single i 1 : Fin n → ℝ) = Pi.single i s := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    change _ = A.act (s • (Pi.single i 1 : Fin n → ℝ)) y
    rw [h2, A.act_single]
  have h3 : HasFDerivAt (fun s : ℝ => s • (Pi.single i 1 : Fin n → ℝ))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i 1 : Fin n → ℝ)) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const _
  rw [field, h1, der_comp (F := Fin n → ℝ) (A.mdifferentiableAt_orbit y _)
    h3.differentiableAt.mdifferentiableAt, der_eq_fderiv, h3.fderiv]
  change _ = der (E := Fin n → ℝ) (F := E) (fun τ => A.act τ y)
    ((0 : ℝ) • (Pi.single i 1 : Fin n → ℝ)) ((1 : ℝ) • (Pi.single i 1 : Fin n → ℝ))
  rw [zero_smul, one_smul]

/-- The differential of the orbit map `Θ(τ) = g^τ(y)` at `τ` carries `a` to
`∑ᵢ aᵢ Xᵢ(Θ(τ))`. -/
theorem der_orbit (y : Y) (τ a : Fin n → ℝ) :
    der (E := Fin n → ℝ) (F := E) (fun τ => A.act τ y) τ a =
      ∑ i, a i • A.field i (A.act τ y) := by
  have h1 : (fun σ => A.act σ y) =
      fun σ => (fun ρ => A.act ρ (A.act τ y)) ((fun σ => σ - τ) σ) := by
    funext σ
    change _ = A.act (σ - τ) (A.act τ y)
    rw [← A.act_add, sub_add_cancel]
  have h2 : HasFDerivAt (fun σ : Fin n → ℝ => σ - τ)
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)) τ := (hasFDerivAt_id τ).sub_const τ
  have h3 : der (E := Fin n → ℝ) (F := E) (fun σ => A.act σ y) τ a =
      der (E := Fin n → ℝ) (F := E) (fun ρ => A.act ρ (A.act τ y)) (τ - τ) a := by
    rw [h1, der_comp (F := Fin n → ℝ) (A.mdifferentiableAt_orbit _ _)
      h2.differentiableAt.mdifferentiableAt, der_eq_fderiv, h2.fderiv]
    rfl
  rw [h3, sub_self]
  conv_lhs => rw [pi_eq_sum_univ' a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, A.der_orbit_single]

/-- **Proposition (the action of `ℝⁿ`).** The map `(τ, x) ↦ g^τ(x)` is a smooth action of the group
`ℝⁿ` on `Y`: `g⁰ = id` and `g^{τ + σ} = g^τ ∘ g^σ`. For `a ∈ ℝⁿ` the curve `s ↦ g^{sa}(x)` is the
integral curve of `∑ᵢ aᵢXᵢ` through `x`.

In Lean: the velocity of a curve and the fields are read in the tangent space of Mathlib, the model
space `E`. -/
@[book "prop:larn-action"]
theorem action : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : (Fin n → ℝ) × Y => A.act p.1 p.2) ∧
    (∀ y, A.act 0 y = y) ∧ (∀ τ σ y, A.act (τ + σ) y = A.act τ (A.act σ y)) ∧
    ∀ (a : Fin n → ℝ) (x : Y), ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s : ℝ => A.act (s • a) x) ∧
      ∀ s : ℝ, der (E := ℝ) (F := E) (fun s : ℝ => A.act (s • a) x) s 1 =
        ∑ i, a i • A.field i (A.act (s • a) x) := by
  refine ⟨A.contMDiff_act, A.act_zero, A.act_add, fun a x => ⟨?_, fun s => ?_⟩⟩
  · have h1 : ContDiff ℝ ∞ fun s : ℝ => s • a := contDiff_id.smul contDiff_const
    exact (A.contMDiff_orbit x).comp h1.contMDiff
  · have h3 : HasFDerivAt (fun s : ℝ => s • a) ((ContinuousLinearMap.id ℝ ℝ).smulRight a) s :=
      (hasFDerivAt_id s).smul_const a
    have h4 := der_comp (E := ℝ) (F := Fin n → ℝ) (H := E) (g := fun τ => A.act τ x)
      (f := fun s : ℝ => s • a) (A.mdifferentiableAt_orbit x _)
      h3.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [h4, der_eq_fderiv, h3.fderiv]
    change der (E := Fin n → ℝ) (F := E) (fun τ => A.act τ x) (s • a) ((1 : ℝ) • a) = _
    rw [one_smul, A.der_orbit]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Y]

/-- If the fields are independent, the orbit map is a local homeomorphism at `0`, by the inverse
function theorem in a chart. -/
theorem local_homeo (hdim : Module.finrank ℝ E = n)
    (hind : ∀ y, LinearIndependent ℝ fun i => A.field i y) (y : Y) :
    map (fun τ => A.act τ y) (𝓝 0) = 𝓝 y ∧
      ∃ r > 0, ∀ τ ∈ ball (0 : Fin n → ℝ) r, A.act τ y = y → τ = 0 := by
  have hφ : chartAt E y ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Y :=
    IsManifold.chart_mem_maximalAtlas y
  have hy : y ∈ (chartAt E y).source := mem_chart_source E y
  have h0 : A.act 0 y = y := A.act_zero y
  have hc : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) ∞ (fun τ => chartAt E y (A.act τ y)) 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E y) (A.act 0 y) := by
      rw [h0]
      exact contMDiffAt_of_mem_maximalAtlas hφ hy
    exact ContMDiffAt.comp (0 : Fin n → ℝ) h1 (A.contMDiff_orbit y).contMDiffAt
  have hd : ContDiffAt ℝ ∞ (fun τ => chartAt E y (A.act τ y)) 0 := contMDiffAt_iff_contDiffAt.mp hc
  have hder : ∀ a, fderiv ℝ (fun τ => chartAt E y (A.act τ y)) 0 a =
      der (E := E) (F := E) (chartAt E y) y (∑ i, a i • A.field i y) := fun a => by
    have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y) (A.act 0 y) := by
      rw [h0]
      exact mdifferentiableAt_chart hφ hy
    have h2 := der_comp (E := Fin n → ℝ) (F := E) (H := E) (g := chartAt E y)
      (f := fun τ => A.act τ y) h1 (A.mdifferentiableAt_orbit y 0) a
    rw [← der_eq_fderiv, h2, A.der_orbit, h0]
  obtain ⟨e, he⟩ := exists_equiv_of_injective
    (fderiv ℝ (fun τ => chartAt E y (A.act τ y)) 0) (fun a ha => by
      rw [hder] at ha
      have h3 := der_symm_der hφ hy (∑ i, a i • A.field i y)
      rw [ha, map_zero] at h3
      exact funext (Fintype.linearIndependent_iff.mp (hind y) a h3.symm))
    (by rw [hdim, Module.finrank_fin_fun])
  have hs : HasStrictFDerivAt (fun τ => chartAt E y (A.act τ y))
      (e : (Fin n → ℝ) →L[ℝ] E) 0 := by
    rw [he]
    exact hd.hasStrictFDerivAt (hd.differentiableAt (by simp)).hasFDerivAt (by simp)
  constructor
  · have h1 := hs.map_nhds_eq_of_equiv
    rw [h0] at h1
    have h2 : (fun τ => A.act τ y) =ᶠ[𝓝 0]
        (chartAt E y).symm ∘ fun τ => chartAt E y (A.act τ y) := by
      have h3 : ContinuousAt (fun τ => A.act τ y) 0 :=
        (A.contMDiff_orbit y).continuous.continuousAt
      have h4 : ∀ᶠ τ in 𝓝 0, A.act τ y ∈ (chartAt E y).source :=
        h3 ((chartAt E y).open_source.mem_nhds (by
          change A.act 0 y ∈ (chartAt E y).source
          rwa [h0]))
      filter_upwards [h4] with τ hτ using ((chartAt E y).left_inv hτ).symm
    rw [map_congr h2, ← Filter.map_map, h1, (chartAt E y).symm_map_nhds_eq hy]
  · obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
      ((hs.toOpenPartialHomeomorph _).open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source)
    refine ⟨r, hr, fun τ hτ h => ?_⟩
    refine (hs.toOpenPartialHomeomorph _).injOn (hb hτ) (hb (mem_ball_self hr)) ?_
    change chartAt E y (A.act τ y) = chartAt E y (A.act 0 y)
    rw [h, h0]

end CommutingFlows

end OnManifold

/-! ### Transitive actions with a discrete stabilizer -/

section Topological

variable {V : Type*} [NormedAddCommGroup V] {Y : Type*} [TopologicalSpace Y]

/-- An action `g` of a normed space `V` on a space `Y` whose orbit maps `Θ(τ) = g^τ(y)` are
homeomorphisms from a neighborhood of `0` to a neighborhood of `y`. This is what the proofs of
the next statements use. -/
structure IsLocallyFreeAction (g : V → Y → Y) : Prop where
  zero : ∀ y, g 0 y = y
  add : ∀ τ σ y, g (τ + σ) y = g τ (g σ y)
  nhds : ∀ y, map (fun τ => g τ y) (𝓝 0) = 𝓝 y
  inj : ∀ y, ∃ r > 0, ∀ τ ∈ ball (0 : V) r, g τ y = y → τ = 0

namespace IsLocallyFreeAction

variable {g : V → Y → Y}

theorem neg_apply (h : IsLocallyFreeAction g) (τ : V) (y : Y) : g (-τ) (g τ y) = y := by
  rw [← h.add, neg_add_cancel, h.zero]

theorem apply_comm (h : IsLocallyFreeAction g) (τ σ : V) (y : Y) :
    g τ (g σ y) = g σ (g τ y) := by
  rw [← h.add, ← h.add, add_comm]

/-- The stabilizer `Γ = {τ | g^τ(x) = x}`. -/
def stabilizer (h : IsLocallyFreeAction g) (x : Y) : AddSubgroup V where
  carrier := {τ | g τ x = x}
  zero_mem' := h.zero x
  add_mem' := fun {τ σ} hτ hσ => by
    change g (τ + σ) x = x
    rw [h.add, show g σ x = x from hσ, show g τ x = x from hτ]
  neg_mem' := fun {τ} hτ => by
    have h1 := h.neg_apply τ x
    rwa [show g τ x = x from hτ] at h1

theorem mem_stabilizer (h : IsLocallyFreeAction g) {x : Y} {τ : V} :
    τ ∈ h.stabilizer x ↔ g τ x = x := Iff.rfl

theorem apply_eq_iff (h : IsLocallyFreeAction g) {x : Y} {τ σ : V} :
    g τ x = g σ x ↔ g (τ - σ) x = x := by
  constructor
  · intro h1
    rw [sub_eq_neg_add, h.add, h1, h.neg_apply]
  · intro h1
    calc g τ x = g (σ + (τ - σ)) x := by rw [add_sub_cancel]
      _ = g σ x := by rw [h.add, h1]

theorem map_nhds (h : IsLocallyFreeAction g) (x : Y) (τ : V) :
    map (fun σ => g σ x) (𝓝 τ) = 𝓝 (g τ x) := by
  have h1 : (fun σ => g σ x) = (fun ρ => g ρ (g τ x)) ∘ fun σ => σ - τ := by
    funext σ
    change _ = g (σ - τ) (g τ x)
    rw [← h.add, sub_add_cancel]
  have h2 : map (fun σ => σ - τ) (𝓝 τ) = 𝓝 (0 : V) := by
    have h3 : map (fun σ => σ + -τ) (𝓝 τ) = 𝓝 (τ + -τ) := (Homeomorph.addRight (-τ)).map_nhds_eq τ
    rw [add_neg_cancel] at h3
    simp only [sub_eq_add_neg]
    exact h3
  rw [h1, ← Filter.map_map, h2, h.nhds]

theorem continuous_orbit (h : IsLocallyFreeAction g) (x : Y) : Continuous fun τ => g τ x :=
  continuous_iff_continuousAt.mpr fun τ => (h.map_nhds x τ).le

theorem isOpenMap_orbit (h : IsLocallyFreeAction g) (x : Y) : IsOpenMap fun τ => g τ x :=
  isOpenMap_iff_nhds_le.mpr fun τ => (h.map_nhds x τ).ge

/-- Each orbit is open and closed, so on a connected space the action is transitive. -/
theorem surjective_orbit [PreconnectedSpace Y] (h : IsLocallyFreeAction g) (x : Y) :
    Function.Surjective fun τ => g τ x := by
  have h1 : IsClopen (range fun τ => g τ x) := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y hy => ?_),
      (h.isOpenMap_orbit x).isOpen_range⟩
    have h2 : range (fun τ => g τ y) ∈ 𝓝 y :=
      (h.isOpenMap_orbit y).isOpen_range.mem_nhds ⟨0, h.zero y⟩
    filter_upwards [h2]
    rintro z ⟨τ, rfl⟩ ⟨σ, hσ⟩
    refine hy ⟨-τ + σ, ?_⟩
    change g (-τ + σ) x = y
    rw [h.add, show g σ x = g τ y from hσ, h.neg_apply]
  exact range_eq_univ.mp (h1.eq_univ ⟨x, 0, h.zero x⟩)

theorem isOpenQuotientMap_orbit [PreconnectedSpace Y] (h : IsLocallyFreeAction g) (x : Y) :
    IsOpenQuotientMap fun τ => g τ x :=
  ⟨h.surjective_orbit x, h.continuous_orbit x, h.isOpenMap_orbit x⟩

theorem stabilizer_eq [PreconnectedSpace Y] (h : IsLocallyFreeAction g) (x y : Y) :
    h.stabilizer x = h.stabilizer y := by
  obtain ⟨σ, rfl⟩ := h.surjective_orbit x y
  ext τ
  rw [h.mem_stabilizer, h.mem_stabilizer]
  constructor
  · intro h1
    change g τ (g σ x) = g σ x
    rw [h.apply_comm, h1]
  · intro h1
    have h2 : g σ (g τ x) = g σ x := by
      rw [h.apply_comm]
      exact h1
    rw [← h.neg_apply σ (g τ x), h2, h.neg_apply]

theorem discreteTopology_stabilizer (h : IsLocallyFreeAction g) (x : Y) :
    DiscreteTopology (h.stabilizer x) := by
  obtain ⟨r, hr, h1⟩ := h.inj x
  refine discreteTopology_of_isOpen_singleton_zero ?_
  refine isOpen_induced_iff.mpr ⟨ball 0 r, isOpen_ball, ?_⟩
  ext ⟨τ, hτ⟩
  constructor
  · intro h2
    exact Subtype.ext (h1 τ h2 hτ)
  · intro h2
    have h3 : τ = 0 := congrArg Subtype.val h2
    change τ ∈ ball (0 : V) r
    rw [h3]
    exact mem_ball_self hr

end IsLocallyFreeAction

variable [NormedSpace ℝ V]

/-! ### Discrete subgroups -/

/-- **Proposition (discrete subgroups).** Let `Γ` be a discrete subgroup of `ℝⁿ`. Then there are
linearly independent vectors `v₁, …, v_d ∈ Γ`, with `0 ≤ d ≤ n`, such that
`Γ = ℤv₁ + ⋯ + ℤv_d`.

In Lean: for each normed space `V` of finite dimension in place of `ℝⁿ`. -/
@[book "prop:larn-discrete-subgroups"]
theorem discrete_subgroup_basis [FiniteDimensional ℝ V] (Γ : AddSubgroup V) [DiscreteTopology Γ] :
    ∃ d ≤ Module.finrank ℝ V, ∃ v : Fin d → V, LinearIndependent ℝ v ∧ (∀ j, v j ∈ Γ) ∧
      ∀ τ, τ ∈ Γ ↔ ∃ m : Fin d → ℤ, τ = ∑ j, (m j : ℝ) • v j := by
  let L : Submodule ℤ V := AddSubgroup.toIntSubmodule Γ
  have hL : DiscreteTopology L := inferInstanceAs (DiscreteTopology Γ)
  let b := Module.finBasis ℤ L
  have hspan : Submodule.span ℤ (range fun j => (b j : V)) = L := by
    have h1 : (range fun j => (b j : V)) = L.subtype '' range b := range_comp _ _
    rw [h1, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have hli : LinearIndependent ℝ fun j => (b j : V) := by
    refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
    have h1 : DiscreteTopology (Submodule.span ℤ (range fun j => (b j : V))) := by
      rw [hspan]
      exact hL
    rw [Real.finrank_eq_int_finrank_of_discrete h1, Set.finrank, hspan, Fintype.card_fin]
  refine ⟨Module.finrank ℤ L, ?_, fun j => (b j : V), hli, fun j => (b j).2, fun τ => ?_⟩
  · have h1 := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin] at h1
  · have h1 : τ ∈ Γ ↔ τ ∈ Submodule.span ℤ (range fun j => (b j : V)) := by
      rw [hspan]
      exact Iff.rfl
    rw [h1, Submodule.mem_span_range_iff_exists_fun]
    refine exists_congr fun m => ?_
    have h2 : ∑ j, (m j : ℝ) • (b j : V) = ∑ j, m j • (b j : V) :=
      Finset.sum_congr rfl fun j _ => Int.cast_smul_eq_zsmul ℝ (m j) (b j : V)
    rw [h2]
    exact eq_comm

/-- Independent vectors `v₁, …, v_d` can be completed to a basis. -/
theorem exists_completion [FiniteDimensional ℝ V] {d : ℕ} {v : Fin d → V}
    (hv : LinearIndependent ℝ v) :
    ∃ (k : ℕ) (b : Module.Basis (Fin d ⊕ Fin k) ℝ V), ∀ j, b (Sum.inl j) = v j := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Submodule.span ℝ (range v))
  refine ⟨_, ((Module.Basis.span hv).prod (Module.finBasis ℝ C)).map
    (Submodule.prodEquivOfIsCompl _ _ hC), fun j => ?_⟩
  rw [Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inl_fst,
    Module.Basis.prod_apply_inl_snd, Module.Basis.span_apply, Submodule.coe_zero, add_zero]

/-! ### Tori -/

/-- Two open quotient maps with the same fibers have homeomorphic images. -/
theorem exists_homeomorph_of_fibers {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {q : A → B} {p : A → C} (hq : IsOpenQuotientMap q)
    (hp : IsOpenQuotientMap p) (h : ∀ a a', q a = q a' ↔ p a = p a') :
    ∃ Ψ : B ≃ₜ C, ∀ a, Ψ (q a) = p a := by
  have h1 : ∀ a, p (Function.surjInv hq.surjective (q a)) = p a := fun a =>
    (h _ _).mp (Function.surjInv_eq hq.surjective (q a))
  have hbij : Function.Bijective fun b => p (Function.surjInv hq.surjective b) := by
    constructor
    · intro b b' hb
      have h2 := (h _ _).mpr hb
      rwa [Function.surjInv_eq hq.surjective, Function.surjInv_eq hq.surjective] at h2
    · intro c
      obtain ⟨a, rfl⟩ := hp.surjective c
      exact ⟨q a, h1 a⟩
  have hc : Continuous fun b => p (Function.surjInv hq.surjective b) := by
    refine hq.isQuotientMap.continuous_iff.mpr ?_
    have h2 : (fun b => p (Function.surjInv hq.surjective b)) ∘ q = p := funext h1
    rw [h2]
    exact hp.continuous
  have ho : IsOpenMap fun b => p (Function.surjInv hq.surjective b) := by
    intro U hU
    have h2 : (fun b => p (Function.surjInv hq.surjective b)) '' U = p '' (q ⁻¹' U) := by
      ext c
      constructor
      · rintro ⟨b, hb, rfl⟩
        refine ⟨_, ?_, rfl⟩
        rwa [mem_preimage, Function.surjInv_eq hq.surjective]
      · rintro ⟨a, ha, rfl⟩
        exact ⟨q a, ha, h1 a⟩
    rw [h2]
    exact hp.isOpenMap _ (hU.preimage hq.continuous)
  exact ⟨(Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen hc ho, h1⟩

theorem isOpenQuotientMap_angle : IsOpenQuotientMap fun t : ℝ => (t : Real.Angle) :=
  QuotientAddGroup.isOpenQuotientMap_mk

theorem compactSpace_angle : CompactSpace Real.Angle := by
  have h1 : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The vector `τ(φ, y) = ∑_{j ≤ d} (φⱼ/2π)vⱼ + ∑_{j > d} yⱼvⱼ`. -/
noncomputable def torusParam (b : Module.Basis (ι ⊕ κ) ℝ V) (z : (ι → ℝ) × (κ → ℝ)) : V :=
  ∑ j, (z.1 j / (2 * Real.pi)) • b (Sum.inl j) + ∑ k, z.2 k • b (Sum.inr k)

theorem torusParam_eq (b : Module.Basis (ι ⊕ κ) ℝ V) (z : (ι → ℝ) × (κ → ℝ)) :
    torusParam b z = ∑ i, Sum.elim (fun j => z.1 j / (2 * Real.pi)) z.2 i • b i := by
  rw [Fintype.sum_sum_type]
  rfl

theorem repr_torusParam (b : Module.Basis (ι ⊕ κ) ℝ V) (z : (ι → ℝ) × (κ → ℝ)) :
    ⇑(b.repr (torusParam b z)) = Sum.elim (fun j => z.1 j / (2 * Real.pi)) z.2 := by
  rw [torusParam_eq, b.repr_sum_self]

theorem torusParam_add (b : Module.Basis (ι ⊕ κ) ℝ V) (z w : (ι → ℝ) × (κ → ℝ)) :
    torusParam b (z + w) = torusParam b z + torusParam b w := by
  rw [torusParam_eq, torusParam_eq, torusParam_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul]
  congr 1
  rcases i with j | k
  · exact add_div _ _ _
  · rfl

theorem torusParam_smul (b : Module.Basis (ι ⊕ κ) ℝ V) (c : ℝ) (z : (ι → ℝ) × (κ → ℝ)) :
    torusParam b (c • z) = c • torusParam b z := by
  rw [torusParam_eq, torusParam_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  congr 1
  rcases i with j | k
  · exact mul_div_assoc _ _ _
  · rfl

/-- The linear isomorphism `(φ, y) ↦ τ(φ, y)`, as a linear map. -/
noncomputable def torusLin (b : Module.Basis (ι ⊕ κ) ℝ V) : (ι → ℝ) × (κ → ℝ) →ₗ[ℝ] V where
  toFun := torusParam b
  map_add' := torusParam_add b
  map_smul' := torusParam_smul b

theorem torusParam_injective (b : Module.Basis (ι ⊕ κ) ℝ V) :
    Function.Injective (torusParam b) := by
  intro z w h
  have h1 : Sum.elim (fun j => z.1 j / (2 * Real.pi)) z.2 =
      Sum.elim (fun j => w.1 j / (2 * Real.pi)) w.2 := by
    rw [← repr_torusParam b z, h, repr_torusParam]
  refine Prod.ext (funext fun j => ?_) (funext fun k => congrFun h1 (Sum.inr k))
  exact (div_left_inj₀ Real.two_pi_pos.ne').mp (congrFun h1 (Sum.inl j))

theorem torusParam_surjective (b : Module.Basis (ι ⊕ κ) ℝ V) :
    Function.Surjective (torusParam b) := by
  intro τ
  refine ⟨(fun j => 2 * Real.pi * b.repr τ (Sum.inl j), fun k => b.repr τ (Sum.inr k)), ?_⟩
  conv_rhs => rw [← b.sum_repr τ, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) rfl
  change (2 * Real.pi * b.repr τ (Sum.inl j) / (2 * Real.pi)) • _ = _
  rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

theorem isOpenQuotientMap_torusParam [FiniteDimensional ℝ V] (b : Module.Basis (ι ⊕ κ) ℝ V) :
    IsOpenQuotientMap (torusParam b) :=
  ⟨torusParam_surjective b, (torusLin b).continuous_of_finiteDimensional,
    (torusLin b).isOpenMap_of_finiteDimensional (torusParam_surjective b)⟩

/-- The map that takes the first coordinates modulo `2π`. -/
noncomputable def toAngles (z : (ι → ℝ) × (κ → ℝ)) : (ι → Real.Angle) × (κ → ℝ) :=
  (fun j => (z.1 j : Real.Angle), z.2)

omit [Fintype ι] [Fintype κ] in
theorem isOpenQuotientMap_toAngles : IsOpenQuotientMap (toAngles (ι := ι) (κ := κ)) :=
  IsOpenQuotientMap.prodMap (IsOpenQuotientMap.piMap fun _ : ι => isOpenQuotientMap_angle)
    IsOpenQuotientMap.id

omit [Fintype ι] [Fintype κ] in
theorem toAngles_eq_iff {z w : (ι → ℝ) × (κ → ℝ)} :
    toAngles z = toAngles w ↔ ∃ m : ι → ℤ, z - w = (fun j => 2 * Real.pi * m j, 0) := by
  constructor
  · intro h
    have h1 : ∀ j, ∃ k : ℤ, z.1 j - w.1 j = 2 * Real.pi * k := fun j =>
      Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (congrFun (congrArg Prod.fst h) j)
    choose m hm using h1
    have h2 : (toAngles z).2 = (toAngles w).2 := congrArg Prod.snd h
    have h3 : z.2 - w.2 = 0 := sub_eq_zero.mpr h2
    exact ⟨m, Prod.ext (funext hm) h3⟩
  · rintro ⟨m, hm⟩
    have h2 : z.2 - w.2 = 0 := congrArg Prod.snd hm
    refine Prod.ext (funext fun j => ?_) (sub_eq_zero.mp h2)
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr ⟨m j, congrFun (congrArg Prod.fst hm) j⟩

theorem torusParam_int (b : Module.Basis (ι ⊕ κ) ℝ V) (m : ι → ℤ) :
    torusParam b (fun j => 2 * Real.pi * m j, 0) = ∑ j, (m j : ℝ) • b (Sum.inl j) := by
  have h1 : ∑ k, (0 : κ → ℝ) k • b (Sum.inr k) = 0 :=
    Finset.sum_eq_zero fun k _ => zero_smul ℝ _
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) h1).trans (add_zero _)
  change (2 * Real.pi * (m j : ℝ) / (2 * Real.pi)) • _ = _
  rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

namespace IsLocallyFreeAction

variable [FiniteDimensional ℝ V] [PreconnectedSpace Y] {g : V → Y → Y}

omit [PreconnectedSpace Y] in
/-- There is a basis of `V` whose first vectors are a basis of the stabilizer. -/
theorem exists_basis (h : IsLocallyFreeAction g) (x₀ : Y) :
    ∃ (d k : ℕ) (b : Module.Basis (Fin d ⊕ Fin k) ℝ V),
      ∀ τ, g τ x₀ = x₀ ↔ ∃ m : Fin d → ℤ, τ = ∑ j, (m j : ℝ) • b (Sum.inl j) := by
  have h1 := h.discreteTopology_stabilizer x₀
  obtain ⟨d, -, v, hv, -, hΓ⟩ := discrete_subgroup_basis (h.stabilizer x₀)
  obtain ⟨k, b, hb⟩ := exists_completion hv
  refine ⟨d, k, b, fun τ => ?_⟩
  rw [← h.mem_stabilizer, hΓ]
  simp only [hb]

/-- The map `Ψ(φ, y) = g^{τ(φ, y)}(x₀)` is a homeomorphism from `T^d × ℝ^{n - d}` to `Y`. -/
theorem exists_homeomorph (h : IsLocallyFreeAction g) (x₀ : Y) (b : Module.Basis (ι ⊕ κ) ℝ V)
    (hb : ∀ τ, g τ x₀ = x₀ ↔ ∃ m : ι → ℤ, τ = ∑ j, (m j : ℝ) • b (Sum.inl j)) :
    ∃ Ψ : (ι → Real.Angle) × (κ → ℝ) ≃ₜ Y, ∀ z, Ψ (toAngles z) = g (torusParam b z) x₀ := by
  refine exists_homeomorph_of_fibers isOpenQuotientMap_toAngles
    ((h.isOpenQuotientMap_orbit x₀).comp (isOpenQuotientMap_torusParam b)) fun z w => ?_
  have h1 : torusParam b z - torusParam b w = torusParam b (z - w) := by
    rw [sub_eq_iff_eq_add, ← torusParam_add, sub_add_cancel]
  change _ ↔ g (torusParam b z) x₀ = g (torusParam b w) x₀
  rw [h.apply_eq_iff, h1, hb, toAngles_eq_iff]
  refine exists_congr fun m => ?_
  rw [← torusParam_int b m]
  exact (torusParam_injective b).eq_iff.symm

omit [Fintype κ] in
/-- `Y` is compact exactly when there is no factor `ℝ`. -/
theorem compactSpace_iff [Finite κ] (h : IsLocallyFreeAction g) (x₀ : Y)
    (b : Module.Basis (ι ⊕ κ) ℝ V)
    (hb : ∀ τ, g τ x₀ = x₀ ↔ ∃ m : ι → ℤ, τ = ∑ j, (m j : ℝ) • b (Sum.inl j)) :
    CompactSpace Y ↔ IsEmpty κ := by
  have hf := Fintype.ofFinite κ
  obtain ⟨Ψ, -⟩ := h.exists_homeomorph x₀ b hb
  constructor
  · intro hY
    by_contra hne
    have h1 : Nonempty κ := not_isEmpty_iff.mp hne
    have h2 : CompactSpace ((ι → Real.Angle) × (κ → ℝ)) := Ψ.symm.compactSpace
    have h3 : IsCompact (univ : Set (κ → ℝ)) := by
      have h4 := (isCompact_univ (X := (ι → Real.Angle) × (κ → ℝ))).image continuous_snd
      rwa [image_univ, range_eq_univ.mpr Prod.snd_surjective] at h4
    exact noncompact_univ (κ → ℝ) h3
  · intro hκ
    have h1 := compactSpace_angle
    exact Ψ.compactSpace

end IsLocallyFreeAction

end Topological

/-! ### Manifolds with `n` commuting fields -/

section Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y] {n : ℕ}

theorem CommutingFlows.isLocallyFreeAction (A : CommutingFlows E Y n)
    (hdim : Module.finrank ℝ E = n) (hind : ∀ y, LinearIndependent ℝ fun i => A.field i y) :
    IsLocallyFreeAction A.act :=
  ⟨A.act_zero, A.act_add, fun y => (A.local_homeo hdim hind y).1,
    fun y => (A.local_homeo hdim hind y).2⟩

/-- **Lemma (one orbit).** The action is transitive: the orbit map `Θ(τ) = g^τ(x₀)` is
surjective. -/
@[book "lem:larn-open-orbit"]
theorem CommutingFlows.transitive [PreconnectedSpace Y] (A : CommutingFlows E Y n)
    (hdim : Module.finrank ℝ E = n) (hind : ∀ y, LinearIndependent ℝ fun i => A.field i y)
    (x₀ : Y) : Function.Surjective fun τ => A.act τ x₀ :=
  (A.isLocallyFreeAction hdim hind).surjective_orbit x₀

/-- **Lemma (the stabilizer is discrete).** The set `Γ = {τ | g^τ(x₀) = x₀}` is a closed subgroup
of `ℝⁿ` that does not depend on the point `x₀ ∈ Y`. It is discrete: some ball about `0` contains no
element of `Γ` except `0`. -/
@[book "lem:larn-stabilizer-discrete"]
theorem CommutingFlows.stabilizer_discrete [T1Space Y] [PreconnectedSpace Y]
    (A : CommutingFlows E Y n) (hdim : Module.finrank ℝ E = n)
    (hind : ∀ y, LinearIndependent ℝ fun i => A.field i y) :
    ∃ Γ : AddSubgroup (Fin n → ℝ), (∀ x₀ τ, τ ∈ Γ ↔ A.act τ x₀ = x₀) ∧
      IsClosed (Γ : Set (Fin n → ℝ)) ∧ ∃ r > 0, ∀ τ ∈ ball (0 : Fin n → ℝ) r, τ ∈ Γ → τ = 0 := by
  have h := A.isLocallyFreeAction hdim hind
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨x⟩⟩
  · refine ⟨⊥, fun x₀ => hY.elim x₀, ?_, 1, one_pos, fun τ _ hτ => hτ⟩
    rw [AddSubgroup.coe_bot]
    exact isClosed_singleton
  · refine ⟨h.stabilizer x, fun x₀ τ => ?_, ?_, ?_⟩
    · rw [h.stabilizer_eq x x₀, h.mem_stabilizer]
    · exact isClosed_singleton.preimage (h.continuous_orbit x)
    · obtain ⟨r, hr, h1⟩ := h.inj x
      exact ⟨r, hr, h1⟩

/-- **Theorem (manifolds with `n` commuting fields).** Let `Y` be a connected manifold of dimension
`n` with complete commuting fields `X₁, …, Xₙ` that are independent at each point. Let
`v₁, …, v_d` be a basis of `Γ`, and let `v_{d+1}, …, vₙ` complete it to a basis of `ℝⁿ`. Then
`Ψ(φ, y) = g^{τ(φ, y)}(x₀)` with `τ(φ, y) = ∑_{j ≤ d} (φⱼ/2π)vⱼ + ∑_{j > d} yⱼvⱼ` is a
well-defined diffeomorphism from `T^d × ℝ^{n-d}` to `Y`. In the coordinates `(φ, y)` each `Xᵢ` has
constant components. `Y` is compact if and only if `d = n`, and then `Y` is diffeomorphic to `Tⁿ`.

In Lean: such a basis exists for each `x₀`. The map `Ψ` is a homeomorphism, and as a map of
`(φ, y) ∈ ℝ^d × ℝ^{n-d}` it is smooth with a bijective differential at each point. The components
are constant: with `a = τ(w)`, the flow of `∑ᵢ aᵢXᵢ` moves the coordinates with the constant
velocity `w`, and each `a` has this form. -/
@[book "thm:larn-tori"]
theorem CommutingFlows.tori [ConnectedSpace Y] (A : CommutingFlows E Y n)
    (hdim : Module.finrank ℝ E = n) (hind : ∀ y, LinearIndependent ℝ fun i => A.field i y)
    (x₀ : Y) :
    (∃ (d k : ℕ) (b : Module.Basis (Fin d ⊕ Fin k) ℝ (Fin n → ℝ)),
      ∀ τ, A.act τ x₀ = x₀ ↔ ∃ m : Fin d → ℤ, τ = ∑ j, (m j : ℝ) • b (Sum.inl j)) ∧
    ∀ (d k : ℕ) (b : Module.Basis (Fin d ⊕ Fin k) ℝ (Fin n → ℝ)),
      (∀ τ, A.act τ x₀ = x₀ ↔ ∃ m : Fin d → ℤ, τ = ∑ j, (m j : ℝ) • b (Sum.inl j)) →
      (∃ Ψ : (Fin d → Real.Angle) × (Fin k → ℝ) ≃ₜ Y,
        (∀ z, Ψ (toAngles z) = A.act (torusParam b z) x₀) ∧
        ContMDiff 𝓘(ℝ, (Fin d → ℝ) × (Fin k → ℝ)) 𝓘(ℝ, E) ∞ (fun z => Ψ (toAngles z)) ∧
        (∀ z, Function.Bijective (der (E := (Fin d → ℝ) × (Fin k → ℝ)) (F := E)
          (fun z => Ψ (toAngles z)) z)) ∧
        ∀ w z (t : ℝ), A.act (t • torusParam b w) (Ψ (toAngles z)) = Ψ (toAngles (z + t • w))) ∧
      (∀ a, ∃ w, torusParam b w = a) ∧ (CompactSpace Y ↔ d = n) := by
  have h := A.isLocallyFreeAction hdim hind
  refine ⟨h.exists_basis x₀, fun d k b hb => ⟨?_, torusParam_surjective b, ?_⟩⟩
  · obtain ⟨Ψ, hΨ⟩ := h.exists_homeomorph x₀ b hb
    let T : (Fin d → ℝ) × (Fin k → ℝ) →L[ℝ] Fin n → ℝ :=
      LinearMap.toContinuousLinearMap (torusLin b)
    have hT : ∀ z, T z = torusParam b z := fun z => rfl
    have h1 : (fun z => Ψ (toAngles z)) = fun z => (fun τ => A.act τ x₀) (T z) := funext hΨ
    refine ⟨Ψ, hΨ, ?_, fun z => ?_, fun w z t => ?_⟩
    · rw [h1]
      exact (A.contMDiff_orbit x₀).comp T.contMDiff
    · have h2 : ∀ a, der (E := (Fin d → ℝ) × (Fin k → ℝ)) (F := E)
          (fun z => Ψ (toAngles z)) z a = ∑ i, T a i • A.field i (A.act (T z) x₀) := fun a => by
        rw [h1, der_comp (F := Fin n → ℝ) (A.mdifferentiableAt_orbit x₀ _)
          T.differentiableAt.mdifferentiableAt, der_eq_fderiv, T.fderiv, A.der_orbit]
      have hli := hind (A.act (T z) x₀)
      constructor
      · refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
        rw [h2] at ha
        have h3 : T a = 0 := funext (Fintype.linearIndependent_iff.mp hli _ ha)
        exact torusParam_injective b (h3.trans (map_zero T).symm)
      · intro v
        have h3 : v ∈ Submodule.span ℝ (range fun i => A.field i (A.act (T z) x₀)) := by
          rw [hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hdim])]
          exact Submodule.mem_top
        obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp h3
        obtain ⟨a, ha⟩ := torusParam_surjective b c
        refine ⟨a, ?_⟩
        rw [h2, hT, ha]
        exact hc
    · rw [hΨ, hΨ, torusParam_add, torusParam_smul, add_comm, h.add]
  · rw [h.compactSpace_iff x₀ b hb]
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
    rw [← Fintype.card_eq_zero_iff, Fintype.card_fin]
    omega

end Manifolds

end

section

open Set Filter Metric
open scoped Topology ContDiff

/-! ### The common flow of commuting fields of a vector space -/

section Combine

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}

/-- The combination `∑ᵢ aᵢXᵢ` of the fields `X₁, …, Xₙ`. -/
def combine (X : Fin n → Z → Z) (a : Fin n → ℝ) (z : Z) : Z := ∑ i, a i • X i z

theorem combine_smul (X : Fin n → Z → Z) (t : ℝ) (a : Fin n → ℝ) (z : Z) :
    combine X (t • a) z = t • combine X a z := by
  rw [combine, combine, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _

theorem combine_add (X : Fin n → Z → Z) (a b : Fin n → ℝ) (z : Z) :
    combine X (a + b) z = combine X a z + combine X b z := by
  rw [combine, combine, combine, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => add_smul _ _ _

theorem contDiff_combine {X : Fin n → Z → Z} (hX : ∀ i, ContDiff ℝ ∞ (X i)) :
    ContDiff ℝ ∞ fun p : (Fin n → ℝ) × Z => combine X p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : (Fin n → ℝ) × Z => ∑ i, p.1 i • X i p.2 :=
    ContDiff.sum fun i _ => by
      have h2 : ContDiff ℝ ∞ fun p : (Fin n → ℝ) × Z => p.1 i := by fun_prop
      exact h2.smul ((hX i).comp contDiff_snd)
  exact h1

/-- The linear map `a ↦ ∑ᵢ aᵢXᵢ(z)`. -/
noncomputable def combineLin (X : Fin n → Z → Z) (z : Z) : (Fin n → ℝ) →L[ℝ] Z :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight (X i z)

theorem combineLin_apply (X : Fin n → Z → Z) (z : Z) (a : Fin n → ℝ) :
    combineLin X z a = combine X a z := by
  rw [combineLin, sum_apply, combine]
  exact Finset.sum_congr rfl fun i _ => rfl

theorem hasFDerivAt_combine {X : Fin n → Z → Z} (hX : ∀ i, ContDiff ℝ ∞ (X i)) (a : Fin n → ℝ)
    (z : Z) : HasFDerivAt (combine X a) (∑ i, a i • fderiv ℝ (X i) z) z := by
  have h1 : HasFDerivAt (fun z => ∑ i, a i • X i z) (∑ i, a i • fderiv ℝ (X i) z) z :=
    HasFDerivAt.fun_sum fun i _ =>
      (((hX i).differentiable (by simp)).differentiableAt.hasFDerivAt).const_smul (a i)
  exact h1

/-- Smooth fields `X₁, …, Xₙ` of a vector space that are `0` outside a compact set `K`, that
commute at the points of a set `T`, and whose combinations have solutions that stay in `T`. -/
structure CommutingFields (X : Fin n → Z → Z) (K T : Set Z) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (X i)
  compact : IsCompact K
  zero : ∀ i, ∀ z ∉ K, X i z = 0
  comm : ∀ i j, ∀ z ∈ T, fderiv ℝ (X i) z (X j z) = fderiv ℝ (X j) z (X i z)
  stays : ∀ (a : Fin n → ℝ) (x : ℝ → Z), (∀ t, HasDerivAt x (combine X a (x t)) t) → x 0 ∈ T →
    ∀ t : ℝ, x t ∈ T

namespace CommutingFields

variable {X : Fin n → Z → Z} {K T : Set Z}

theorem contDiff (h : CommutingFields X K T) (a : Fin n → ℝ) : ContDiff ℝ ∞ (combine X a) :=
  (contDiff_combine h.smooth).comp (contDiff_const.prodMk contDiff_id)

theorem comm_combine (h : CommutingFields X K T) (a b : Fin n → ℝ) {z : Z} (hz : z ∈ T) :
    fderiv ℝ (combine X a) z (combine X b z) = fderiv ℝ (combine X b) z (combine X a z) := by
  have h1 : ∀ a b : Fin n → ℝ, fderiv ℝ (combine X a) z (combine X b z) =
      ∑ i, ∑ j, a i • b j • fderiv ℝ (X i) z (X j z) := fun a b => by
    rw [(hasFDerivAt_combine h.smooth a z).fderiv, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, combine, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]
  rw [h1, h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm, h.comm j i z hz]

variable [FiniteDimensional ℝ Z]

theorem unique (h : CommutingFields X K T) (a : Fin n → ℝ) {x y : ℝ → Z}
    (hx : ∀ t, HasDerivAt x (combine X a (x t)) t) (hy : ∀ t, HasDerivAt y (combine X a (y t)) t)
    (h0 : x 0 = y 0) (t : ℝ) : x t = y t := by
  have : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  exact ode_unique isPreconnected_univ
    (fun s _ => ((h.contDiff a).of_le ENat.LEInfty.out).contDiffAt) isOpen_univ
    (fun s _ => hx s) (fun s _ => hy s) (mem_univ 0) h0 t (mem_univ t)

theorem exists_flow (h : CommutingFields X K T) (a : Fin n → ℝ) (z : Z) :
    ∃ x : ℝ → Z, x 0 = z ∧ ∀ t, HasDerivAt x (combine X a (x t)) t := by
  have : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  have hV : ∀ x, ContDiffAt ℝ 1 (combine X a) x := fun x =>
    ((h.contDiff a).of_le ENat.LEInfty.out).contDiffAt
  refine exists_global_solution hV (h.compact.insert z) ?_
  intro I x hI hIc h0 hx0 hx t ht
  by_cases hK : x t ∈ K
  · exact mem_insert_of_mem _ hK
  · have hz : combine X a (x t) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [h.zero i _ hK, smul_zero]
    have hc : ∀ s ∈ I, HasDerivAt (fun _ : ℝ => x t) (combine X a ((fun _ : ℝ => x t) s)) s := by
      intro s _
      change HasDerivAt (fun _ : ℝ => x t) (combine X a (x t)) s
      rw [hz]
      exact hasDerivAt_const s (x t)
    have h1 : x 0 = x t := ode_unique hIc.isPreconnected (fun s _ => hV (x s)) hI hx hc ht rfl 0 h0
    exact mem_insert_iff.mpr (Or.inl (h1.symm.trans hx0))

/-- The flow of the field `∑ᵢ aᵢXᵢ`. -/
noncomputable def flow (h : CommutingFields X K T) (a : Fin n → ℝ) (t : ℝ) (z : Z) : Z :=
  (h.exists_flow a z).choose t

theorem flow_zero (h : CommutingFields X K T) (a : Fin n → ℝ) (z : Z) : h.flow a 0 z = z :=
  (h.exists_flow a z).choose_spec.1

theorem hasDerivAt_flow (h : CommutingFields X K T) (a : Fin n → ℝ) (z : Z) (t : ℝ) :
    HasDerivAt (fun t => h.flow a t z) (combine X a (h.flow a t z)) t :=
  (h.exists_flow a z).choose_spec.2 t

/-- The map `g^a`, the flow of `∑ᵢ aᵢXᵢ` at the time `1`. -/
noncomputable def act (h : CommutingFields X K T) (a : Fin n → ℝ) (z : Z) : Z := h.flow a 1 z

theorem act_smul (h : CommutingFields X K T) (t : ℝ) (a : Fin n → ℝ) (z : Z) :
    h.act (t • a) z = h.flow a t z := by
  have h1 : ∀ s, HasDerivAt (fun s => h.flow a (s * t) z)
      (combine X (t • a) (h.flow a (s * t) z)) s := fun s => by
    have h2 := (h.hasDerivAt_flow a z (s * t)).scomp s ((hasDerivAt_id s).mul_const t)
    rw [one_mul] at h2
    rw [combine_smul]
    exact h2
  have h3 := h.unique (t • a) (h.hasDerivAt_flow (t • a) z) h1
    (by rw [zero_mul, h.flow_zero, h.flow_zero]) 1
  rwa [one_mul] at h3

theorem act_zero (h : CommutingFields X K T) (z : Z) : h.act 0 z = z := by
  have h1 := h.act_smul 0 0 z
  rwa [zero_smul, h.flow_zero] at h1

theorem act_mem (h : CommutingFields X K T) (a : Fin n → ℝ) {z : Z} (hz : z ∈ T) :
    h.act a z ∈ T :=
  h.stays a (fun t => h.flow a t z) (h.hasDerivAt_flow a z) (by rwa [h.flow_zero]) 1

theorem hasDerivAt_act (h : CommutingFields X K T) (a : Fin n → ℝ) (z : Z) (t : ℝ) :
    HasDerivAt (fun t : ℝ => h.act (t • a) z) (combine X a (h.act (t • a) z)) t := by
  have h1 : (fun t : ℝ => h.act (t • a) z) = fun t => h.flow a t z :=
    funext fun t => h.act_smul t a z
  rw [h1, h.act_smul]
  exact h.hasDerivAt_flow a z t

/-- The map `(a, z) ↦ g^a(z)` is differentiable. -/
theorem exists_hasFDerivAt (h : CommutingFields X K T) (p : (Fin n → ℝ) × Z) :
    ∃ D : (Fin n → ℝ) × Z →L[ℝ] Z, HasFDerivAt (fun p : (Fin n → ℝ) × Z => h.act p.1 p.2) D p := by
  have : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  have hV : ContDiff ℝ ∞ fun q : ℝ × ((Fin n → ℝ) × Z) =>
      ((0 : Fin n → ℝ), combine X q.2.1 q.2.2) :=
    contDiff_const.prodMk ((contDiff_combine h.smooth).comp contDiff_snd)
  obtain ⟨Y, -, -, hY⟩ := hasFDerivAt_flow (E := (Fin n → ℝ) × Z)
    (V := fun q : ℝ × ((Fin n → ℝ) × Z) => ((0 : Fin n → ℝ), combine X q.2.1 q.2.2))
    isOpen_univ (hV.of_le ENat.LEInfty.out).contDiffOn (s := 0) (t := 1)
    (Φ := fun τ q => (q.1, h.flow q.1 τ q.2)) (W := univ) (z₀ := p) univ_mem
    (fun z _ => Prod.ext rfl (h.flow_zero _ _)) (fun _ _ => mem_univ _)
    (fun z _ τ _ => ((hasDerivAt_const τ z.1).prodMk
      (h.hasDerivAt_flow z.1 z.2 τ)).hasDerivWithinAt)
  exact ⟨_, (hY 1 right_mem_uIcc).snd⟩

/-- The differential of `g^a` at a point `z ∈ T` carries the field `∑ᵢ bᵢXᵢ` to itself. This is the
use of the hypothesis that the fields commute: both sides solve the variational equation. -/
theorem variational (h : CommutingFields X K T) (a : Fin n → ℝ) {z : Z} (hz : z ∈ T) :
    ∃ L : Z →L[ℝ] Z, HasFDerivAt (fun y => h.act a y) L z ∧
      ∀ b, L (combine X b z) = combine X b (h.act a z) := by
  have : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  have hVd : ∀ (a : Fin n → ℝ) y, HasFDerivAt (combine X a) (fderiv ℝ (combine X a) y) y :=
    fun a y => ((h.contDiff a).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hV : ContDiff ℝ ∞ fun q : ℝ × Z => combine X a q.2 := (h.contDiff a).comp contDiff_snd
  obtain ⟨Y, hY0, hYd, hY⟩ := hasFDerivAt_flow (V := fun q : ℝ × Z => combine X a q.2)
    isOpen_univ (hV.of_le ENat.LEInfty.out).contDiffOn (s := 0) (t := 1)
    (Φ := fun τ q => h.flow a τ q) (W := univ) (z₀ := z) univ_mem
    (fun z _ => h.flow_zero _ _) (fun _ _ => mem_univ _)
    (fun z _ τ _ => (h.hasDerivAt_flow a z τ).hasDerivWithinAt)
  refine ⟨Y 1, hY 1 right_mem_uIcc, fun b => ?_⟩
  rw [uIcc_comm (0 : ℝ) 1] at hYd
  have hV2 : ContDiff ℝ ∞ fun q : ℝ × (Z × Z) =>
      (combine X a q.2.1, fderiv ℝ (combine X a) q.2.1 q.2.2) :=
    ((h.contDiff a).comp (contDiff_fst.comp contDiff_snd)).prodMk
      (((contDiff_infty_iff_fderiv.mp (h.contDiff a)).2.comp
        (contDiff_fst.comp contDiff_snd)).clm_apply (contDiff_snd.comp contDiff_snd))
  have hlin : ∀ τ w, linPart (fun q : ℝ × Z => combine X a q.2) (fun r => h.flow a r z) τ w =
      fderiv ℝ (combine X a) (h.flow a τ z) w := fun τ w => by
    have h1 := HasFDerivAt.comp (g := combine X a) (f := fun q : ℝ × Z => q.2)
      (τ, h.flow a τ z) (hVd a (h.flow a τ z)) hasFDerivAt_snd
    have h2 : fderiv ℝ (fun q : ℝ × Z => combine X a q.2) (τ, h.flow a τ z) = _ := h1.fderiv
    rw [linPart_apply, h2]
    rfl
  have h1 := solution_unique (E := Z × Z) (V := fun q : ℝ × (Z × Z) =>
      (combine X a q.2.1, fderiv ℝ (combine X a) q.2.1 q.2.2)) isOpen_univ
    (hV2.of_le ENat.LEInfty.out).contDiffOn (s := 1) (t := 0)
    (x := fun τ => (h.flow a τ z, Y τ (combine X b z)))
    (y := fun τ => (h.flow a τ z, combine X b (h.flow a τ z)))
    (fun τ hτ => by
      have h2 := (hYd τ hτ).clm_apply (hasDerivWithinAt_const τ (uIcc 1 0) (combine X b z))
      refine ((h.hasDerivAt_flow a z τ).hasDerivWithinAt.prodMk h2).congr_deriv ?_
      refine Prod.ext rfl ?_
      change linPart (fun q : ℝ × Z => combine X a q.2) (fun r => h.flow a r z) τ
        (Y τ (combine X b z)) + Y τ 0 = _
      rw [hlin, map_zero, add_zero])
    (fun _ _ => mem_univ _)
    (fun τ hτ => by
      have hT : h.flow a τ z ∈ T := h.stays a (fun t => h.flow a t z) (h.hasDerivAt_flow a z)
        (by rwa [h.flow_zero]) τ
      have h2 := HasFDerivAt.comp_hasDerivAt τ (l := combine X b) (f := fun t => h.flow a t z)
        (hVd b (h.flow a τ z)) (h.hasDerivAt_flow a z τ)
      refine ((h.hasDerivAt_flow a z τ).prodMk h2).hasDerivWithinAt.congr_deriv ?_
      exact Prod.ext rfl (h.comm_combine b a hT))
    (by
      rw [hY0, h.flow_zero]
      rfl)
  exact (congrArg Prod.snd h1).symm

/-- On `T` the maps `g^a` are an action of `ℝⁿ`. -/
theorem act_add (h : CommutingFields X K T) (a b : Fin n → ℝ) {z : Z} (hz : z ∈ T) :
    h.act (a + b) z = h.act a (h.act b z) := by
  have hc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => h.act (t • a) (h.act (t • b) z))
      (combine X (a + b) (h.act (t • a) (h.act (t • b) z))) t := by
    intro t
    have hy : h.act (t • b) z ∈ T := h.act_mem _ hz
    obtain ⟨D, hD⟩ := h.exists_hasFDerivAt (t • a, h.act (t • b) z)
    have h1 := h.hasDerivAt_act b z t
    have h2 : HasDerivAt (fun t : ℝ => t • a) a t := by
      have h3 := (hasDerivAt_id t).smul_const a
      rwa [one_smul] at h3
    have h3 := HasFDerivAt.comp_hasDerivAt t (l := fun p : (Fin n → ℝ) × Z => h.act p.1 p.2)
      (f := fun t : ℝ => (t • a, h.act (t • b) z)) hD (h2.prodMk h1)
    refine h3.congr_deriv ?_
    have h4 : D (a, 0) = combine X a (h.act (t • a) (h.act (t • b) z)) := by
      have h5 := HasFDerivAt.comp_hasDerivAt t (l := fun p : (Fin n → ℝ) × Z => h.act p.1 p.2)
        (f := fun s : ℝ => (s • a, h.act (t • b) z)) hD (h2.prodMk (hasDerivAt_const t _))
      exact h5.unique (h.hasDerivAt_act a (h.act (t • b) z) t)
    have h6 : D (0, combine X b (h.act (t • b) z)) =
        combine X b (h.act (t • a) (h.act (t • b) z)) := by
      obtain ⟨L, hL, hLb⟩ := h.variational (t • a) hy
      have h7 := HasFDerivAt.comp (g := fun p : (Fin n → ℝ) × Z => h.act p.1 p.2)
        (f := fun y => (t • a, y)) (h.act (t • b) z) hD
        (hasFDerivAt_prodMk_right (t • a) (h.act (t • b) z))
      have h8 := h7.unique hL
      rw [← hLb b, ← h8]
      rfl
    have h9 : ((a, combine X b (h.act (t • b) z)) : (Fin n → ℝ) × Z) =
        (a, 0) + (0, combine X b (h.act (t • b) z)) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [h9, map_add, h4, h6, combine_add]
  have h1 := h.unique (a + b) (h.hasDerivAt_flow (a + b) z) hc (by
    rw [h.flow_zero, zero_smul, zero_smul, h.act_zero, h.act_zero]) 1
  rw [one_smul, one_smul] at h1
  exact h1

/-- The differential of the orbit map `a ↦ g^a(z)`. -/
theorem hasFDerivAt_orbit (h : CommutingFields X K T) {z : Z} (hz : z ∈ T) (τ : Fin n → ℝ) :
    HasFDerivAt (fun τ => h.act τ z) (combineLin X (h.act τ z)) τ := by
  obtain ⟨D, hD⟩ := h.exists_hasFDerivAt (τ, z)
  have h1 := HasFDerivAt.comp (g := fun p : (Fin n → ℝ) × Z => h.act p.1 p.2)
    (f := fun τ => (τ, z)) τ hD (hasFDerivAt_prodMk_left τ z)
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
  have h2 : HasDerivAt (fun s : ℝ => τ + s • a) a 0 := by
    have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add τ
    rwa [one_smul] at h3
  have h0 : τ + (0 : ℝ) • a = τ := by rw [zero_smul, add_zero]
  have h3 : HasFDerivAt (fun τ => h.act τ z)
      (D.comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) Z)) (τ + (0 : ℝ) • a) := by
    rw [h0]
    exact h1
  have h4 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fun τ => h.act τ z)
    (f := fun s : ℝ => τ + s • a) h3 h2
  have h5 : (fun s : ℝ => h.act (τ + s • a) z) = fun s : ℝ => h.act (s • a) (h.act τ z) :=
    funext fun s => by rw [add_comm, h.act_add _ _ hz]
  have h6 := h.hasDerivAt_act a (h.act τ z) 0
  rw [← h5, zero_smul, h.act_zero] at h6
  rw [combineLin_apply]
  exact h4.unique h6

/-- The orbit map of a point of `T` is smooth. -/
theorem contDiff_orbit (h : CommutingFields X K T) {z : Z} (hz : z ∈ T) :
    ContDiff ℝ ∞ fun τ => h.act τ z := by
  refine contDiff_infty.mpr fun m => ?_
  induction m with
  | zero =>
    have h1 : Continuous fun τ => h.act τ z :=
      continuous_iff_continuousAt.mpr fun τ => (h.hasFDerivAt_orbit hz τ).continuousAt
    exact_mod_cast contDiff_zero.mpr h1
  | succ m ih =>
    have h1 : ContDiff ℝ m fun τ => combineLin X (h.act τ z) := by
      have h2 : ContDiff ℝ m fun τ => ∑ i, (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n => ℝ) i).smulRight (X i (h.act τ z)) :=
        ContDiff.sum fun i _ => contDiff_const.smulRight
          ((contDiff_infty.mp (h.smooth i) m).comp ih)
      exact h2
    have h2 : ContDiff ℝ (m + 1) fun τ => h.act τ z :=
      contDiff_succ_iff_hasFDerivAt.mpr ⟨_, h1, h.hasFDerivAt_orbit hz⟩
    exact_mod_cast h2

/-- The action on the set `T`. -/
noncomputable def actOn (h : CommutingFields X K T) (τ : Fin n → ℝ) (y : T) : T :=
  ⟨h.act τ y, h.act_mem τ y.2⟩

end CommutingFields

end Combine

/-! ### A compact regular component -/

section Component

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {P : Set Z}
  {n : ℕ} {σ : SymplecticForm P} {H : Z → ℝ} {F : Fin n → Z → ℝ} {f : Fin n → ℝ} {T : Set Z}

/-- A smooth function that is `1` near the compact set `T` and `0` outside a compact part of the
open set `P`. -/
theorem exists_cutoff (hT : IsCompact T) (hP : IsOpen P) (hTP : T ⊆ P) :
    ∃ χ : Z → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z ∈ T, ∀ᶠ w in 𝓝 z, χ w = 1) ∧
      ∃ L, IsCompact L ∧ L ⊆ P ∧ ∀ z ∉ L, χ z = 0 := by
  have : ProperSpace Z := FiniteDimensional.proper ℝ Z
  obtain ⟨L₁, hL₁, hTL, hLP₁⟩ := exists_compact_between hT hP hTP
  obtain ⟨L₂, hL₂, hLL, hLP₂⟩ := exists_compact_between hL₁ hP hLP₁
  obtain ⟨χ, hχ, -, h0, h1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    isOpen_interior.isClosed_compl hL₁.isClosed (disjoint_compl_left_iff_subset.mpr hLL)
  refine ⟨χ, hχ, fun z hz => ?_, L₂, hL₂, hLP₂, fun z hz =>
    (h0 z).mp fun h2 => hz (interior_subset h2)⟩
  filter_upwards [isOpen_interior.mem_nhds (hTL hz)] with w hw using (h1 w).mp (interior_subset hw)

omit [FiniteDimensional ℝ Z] in
theorem contDiff_cutoff {χ : Z → ℝ} {X : Z → Z} {L : Set Z} (hP : IsOpen P)
    (hχ : ContDiff ℝ ∞ χ) (hL : IsCompact L) (hLP : L ⊆ P) (h0 : ∀ z ∉ L, χ z = 0)
    (hX : ContDiffOn ℝ ∞ X P) : ContDiff ℝ ∞ fun z => χ z • X z := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z ∈ P
  · exact hχ.contDiffAt.smul (hX.contDiffAt (hP.mem_nhds hz))
  · refine (contDiffAt_const (c := (0 : Z))).congr_of_eventuallyEq ?_
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h1 => hz (hLP h1)] with w hw
    rw [h0 w hw, zero_smul]

omit [FiniteDimensional ℝ Z] in
/-- A curve in `P` whose velocity is in the kernel of `dF` stays in the regular component. -/
theorem IsRegularComponent.stays (hT : IsRegularComponent P F f T) (hP : IsOpen P)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) P) {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x v : ℝ → Z} (hxP : ∀ t ∈ I, x t ∈ P) (hx : ∀ t ∈ I, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ I, ∀ i, fderiv ℝ (F i) (x t) (v t) = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h0 : x t₀ ∈ T) :
    ∀ t ∈ I, x t ∈ T := by
  have h1 : ∀ i, ∀ t ∈ I, F i (x t) = f i := fun i t ht => by
    refine Eq.trans ?_ ((hT.subset h0).2 i)
    refine eq_of_hasDerivAt_zero (f := fun t => F i (x t)) hI hIc (fun s hs => ?_) ht ht₀
    have h2 : HasFDerivAt (F i) (fderiv ℝ (F i) (x s)) (x s) :=
      (((hF i).differentiableOn (by simp)).differentiableAt (hP.mem_nhds (hxP s hs))).hasFDerivAt
    have h3 := h2.comp_hasDerivAt s (hx s hs)
    rw [hv s hs i] at h3
    exact h3
  have h2 : x '' I ⊆ T := by
    refine hT.subset_of_isPreconnected
      (hIc.image x fun t ht => (hx t ht).continuousAt.continuousWithinAt) ?_ h0 ⟨t₀, ht₀, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hxP t ht, fun i => h1 i t ht⟩
  exact fun t ht => h2 ⟨t, ht, rfl⟩

/-- The fields of the integrals, cut off outside a neighborhood of `T`, are commuting fields with
flows for all times. -/
theorem InInvolution.exists_commutingFields (h : InInvolution σ H F)
    (hT : IsRegularComponent P F f T) (hc : IsCompact T) :
    ∃ (X : Fin n → Z → Z) (K : Set Z), CommutingFields X K T ∧
      ∀ i, ∀ z ∈ T, X i z = σ.field (F i) z := by
  have hTP : T ⊆ P := fun z hz => (hT.subset hz).1
  obtain ⟨χ, hχ, h1, L, hL, hLP, h0⟩ := exists_cutoff hc σ.isOpen hTP
  have hXF : ∀ i, ∀ z ∈ T, (fun z => χ z • σ.field (F i) z) =ᶠ[𝓝 z] σ.field (F i) :=
    fun i z hz => by
      filter_upwards [h1 z hz] with w hw
      rw [hw, one_smul]
  have hsm : ∀ i, ContDiff ℝ ∞ fun z => χ z • σ.field (F i) z := fun i =>
    contDiff_cutoff σ.isOpen hχ hL hLP h0 (σ.contDiffOn_field_slice (h.smooth i))
  have hXz : ∀ i, ∀ z ∉ L, χ z • σ.field (F i) z = 0 := fun i z hz => by
    rw [h0 z hz, zero_smul]
  refine ⟨fun i z => χ z • σ.field (F i) z, L, ⟨hsm, hL, hXz, fun i j z hz => ?_,
    fun a x hx hx0 t => ?_⟩, fun i z hz => (hXF i z hz).eq_of_nhds⟩
  · have h2 := h.lieBracket_eq_zero i j (hTP hz)
    have h3 : fderiv ℝ (σ.field (F j)) z (σ.field (F i) z) -
        fderiv ℝ (σ.field (F i)) z (σ.field (F j) z) = 0 := h2
    change fderiv ℝ (fun z => χ z • σ.field (F i) z) z (χ z • σ.field (F j) z) =
      fderiv ℝ (fun z => χ z • σ.field (F j) z) z (χ z • σ.field (F i) z)
    rw [(hXF i z hz).fderiv_eq, (hXF j z hz).fderiv_eq, (h1 z hz).self_of_nhds, one_smul, one_smul]
    exact (sub_eq_zero.mp h3).symm
  · have : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
    have hxP : ∀ t, x t ∈ P := by
      intro t
      by_contra hxt
      have hz : combine (fun i z => χ z • σ.field (F i) z) a (x t) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          change a i • χ (x t) • σ.field (F i) (x t) = 0
          rw [hXz i _ fun h2 => hxt (hLP h2), smul_zero]
      have hV : ContDiff ℝ ∞ (combine (fun i z => χ z • σ.field (F i) z) a) :=
        (contDiff_combine hsm).comp (contDiff_const.prodMk contDiff_id)
      have hcst : ∀ s ∈ (univ : Set ℝ), HasDerivAt (fun _ : ℝ => x t)
          (combine (fun i z => χ z • σ.field (F i) z) a ((fun _ : ℝ => x t) s)) s := by
        intro s _
        change HasDerivAt (fun _ : ℝ => x t)
          (combine (fun i z => χ z • σ.field (F i) z) a (x t)) s
        rw [hz]
        exact hasDerivAt_const s (x t)
      have h2 : x 0 = x t := ode_unique isPreconnected_univ
        (fun s _ => (hV.of_le ENat.LEInfty.out).contDiffAt) isOpen_univ (fun s _ => hx s) hcst
        (mem_univ t) rfl 0 (mem_univ 0)
      exact hxt (h2 ▸ hTP hx0)
    refine hT.stays σ.isOpen h.smooth isOpen_univ isPreconnected_univ (fun t _ => hxP t)
      (fun t _ => hx t) (fun t _ i => ?_) (mem_univ 0) hx0 t (mem_univ t)
    rw [combine, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    change fderiv ℝ (F i) (x t) (a j • χ (x t) • σ.field (F j) (x t)) = 0
    rw [map_smul, map_smul, ← σ.bracket_eq (hxP t), h.involution i j _ (hxP t), smul_zero,
      smul_zero]

/-- On a compact regular component the action of `ℝⁿ` is locally free: near `0` the orbit map is a
homeomorphism to a neighborhood of the point in `T`. -/
theorem InInvolution.isLocallyFreeAction (h : InInvolution σ H F)
    (hdim : Module.finrank ℝ Z = 2 * n) (hT : IsRegularComponent P F f T) {X : Fin n → Z → Z}
    {K : Set Z} (hX : CommutingFields X K T) (hXF : ∀ i, ∀ z ∈ T, X i z = σ.field (F i) z) :
    IsLocallyFreeAction hX.actOn := by
  have hker : ∀ z ∈ T, ∀ a, combine X a z ∈ kerF F z := fun z hz a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (by
      rw [hXF i z hz]
      exact h.field_mem hdim (hT.mem_regularSet hz) i)
  have hinj : ∀ z ∈ T, ∀ a, combine X a z = 0 → a = 0 := fun z hz a ha => by
    have h1 : ∑ i, a i • σ.field (F i) z = 0 := by
      rw [← ha]
      exact Finset.sum_congr rfl fun i _ => by rw [hXF i z hz]
    exact funext (Fintype.linearIndependent_iff.mp
      (σ.linearIndependent_field (hT.mem_regularSet hz)) a h1)
  have hz0 : ∀ y : T, hX.actOn 0 y = y := fun y => Subtype.ext (hX.act_zero y)
  have hcont : ∀ y : T, Continuous fun τ => hX.actOn τ y := fun y =>
    (hX.contDiff_orbit y.2).continuous.subtype_mk _
  have key : ∀ y : T, ∃ U : Set Z, IsOpen U ∧ (y : Z) ∈ U ∧ ∃ π : Z →L[ℝ] kerF F (y : Z),
      (∀ z ∈ T, ∀ w ∈ T, z ∈ U → w ∈ U → π z = π w → z = w) ∧
      ∃ e : (Fin n → ℝ) ≃L[ℝ] kerF F (y : Z), HasStrictFDerivAt (fun τ => π (hX.act τ y))
        (e : (Fin n → ℝ) →L[ℝ] kerF F (y : Z)) 0 := by
    rintro ⟨x, hx⟩
    have hr := hT.mem_regularSet hx
    obtain ⟨π, hπ, r, hr0, U, hUO, hxU, G, D⟩ := exists_straight σ.isOpen h.smooth hr
    refine ⟨U, D.isOpen, hxU, π, fun z hz w hw hzU hwU hzw => ?_, ?_⟩
    · have h1 : ((fun i => F i z, π z) : (Fin n → ℝ) × kerF F x) = (fun i => F i w, π w) :=
        Prod.ext (funext fun i => ((hT.subset hz).2 i).trans ((hT.subset hw).2 i).symm) hzw
      have h2 := congrArg G h1
      rwa [D.left_inv hzU, D.left_inv hwU] at h2
    · have hd : HasFDerivAt (fun τ => π (hX.act τ x)) (π.comp (combineLin X x)) 0 := by
        have h1 := hX.hasFDerivAt_orbit hx 0
        have h2 := HasFDerivAt.comp (g := π) (f := fun τ => hX.act τ x) (0 : Fin n → ℝ)
          (π.hasFDerivAt (x := hX.act 0 x)) h1
        rw [hX.act_zero] at h2
        exact h2
      obtain ⟨e, he⟩ := exists_equiv_of_injective (π.comp (combineLin X x)) (fun a ha => by
          have h1 : π (combine X a x) = 0 := by
            rw [← combineLin_apply]
            exact ha
          have h2 := hπ ⟨combine X a x, hker x hx a⟩
          rw [h1] at h2
          exact hinj x hx a (congrArg Subtype.val h2).symm)
        (by
          have h1 := finrank_kerF hr.2
          rw [Module.finrank_fin_fun]
          lia)
      refine ⟨e, ?_⟩
      rw [he]
      have h1 : ContDiffAt ℝ ∞ (fun τ => π (hX.act τ x)) 0 :=
        (π.contDiff.comp (hX.contDiff_orbit hx)).contDiffAt
      exact h1.hasStrictFDerivAt hd (by simp)
  refine ⟨hz0, fun τ ρ y => Subtype.ext (hX.act_add τ ρ y.2), fun y => ?_, fun y => ?_⟩
  · obtain ⟨U, hU, hyU, π, hπ, e, he⟩ := key y
    have hact : hX.act 0 (y : Z) = y := hX.act_zero y
    refine le_antisymm ?_ fun S hS => ?_
    · have h1 := (hcont y).continuousAt (x := 0)
      rw [ContinuousAt, hz0] at h1
      exact h1
    · have hUn : ∀ᶠ τ in 𝓝 (0 : Fin n → ℝ), hX.act τ y ∈ U :=
        (hX.contDiff_orbit y.2).continuous.continuousAt.eventually
          (p := fun z => z ∈ U) (by
            beta_reduce
            rw [hact]
            exact hU.mem_nhds hyU)
      have h1 : {τ | hX.actOn τ y ∈ S ∧ hX.act τ y ∈ U} ∈ 𝓝 (0 : Fin n → ℝ) :=
        (show ∀ᶠ τ in 𝓝 (0 : Fin n → ℝ), hX.actOn τ y ∈ S from hS).and hUn
      have h2 : (fun τ => π (hX.act τ y)) '' {τ | hX.actOn τ y ∈ S ∧ hX.act τ y ∈ U} ∈
          𝓝 (π (y : Z)) := by
        have h3 := he.map_nhds_eq_of_equiv
        rw [hact] at h3
        rw [← h3]
        exact image_mem_map h1
      have h4 : ∀ᶠ z : T in 𝓝 y, π (z : Z) ∈
          (fun τ => π (hX.act τ y)) '' {τ | hX.actOn τ y ∈ S ∧ hX.act τ y ∈ U} :=
        (π.continuous.comp continuous_subtype_val).continuousAt.eventually h2
      have h5 : ∀ᶠ z : T in 𝓝 y, (z : Z) ∈ U :=
        continuous_subtype_val.continuousAt.eventually (hU.mem_nhds hyU)
      filter_upwards [h4, h5] with z hz hzU
      obtain ⟨τ, ⟨hτS, hτU⟩, hτ⟩ := hz
      have h6 : hX.actOn τ y = z :=
        Subtype.ext (hπ _ (hX.act_mem τ y.2) _ z.2 hτU hzU hτ)
      rwa [← h6]
  · obtain ⟨U, hU, hyU, π, hπ, e, he⟩ := key y
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
      ((he.toOpenPartialHomeomorph _).open_source.mem_nhds he.mem_toOpenPartialHomeomorph_source)
    refine ⟨r, hr, fun τ hτ h1 => ?_⟩
    refine (he.toOpenPartialHomeomorph _).injOn (hb hτ) (hb (mem_ball_self hr)) ?_
    change π (hX.act τ y) = π (hX.act 0 y)
    have h2 : hX.act τ (y : Z) = y := congrArg Subtype.val h1
    rw [h2, hX.act_zero]

end Component

end

section

open Set Filter Metric Matrix
open scoped Topology ContDiff

/-! ### Angles of a lattice basis -/

section Angles

variable {n : ℕ}

/-- The point of the torus `Tⁿ` with the angles `φ` modulo `2π`. -/
noncomputable def toAngle (φ : Fin n → ℝ) : Fin n → Real.Angle := fun j => (φ j : Real.Angle)

theorem isOpenQuotientMap_toAngle : IsOpenQuotientMap (toAngle (n := n)) :=
  IsOpenQuotientMap.piMap fun _ : Fin n => isOpenQuotientMap_angle

theorem toAngle_eq_iff {φ ψ : Fin n → ℝ} :
    toAngle φ = toAngle ψ ↔ ∃ m : Fin n → ℤ, φ - ψ = fun j => 2 * Real.pi * m j := by
  constructor
  · intro h
    have h1 : ∀ j, ∃ k : ℤ, φ j - ψ j = 2 * Real.pi * k := fun j =>
      Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (congrFun h j)
    choose m hm using h1
    exact ⟨m, funext hm⟩
  · rintro ⟨m, hm⟩
    exact funext fun j => Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr ⟨m j, congrFun hm j⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The linear map `φ ↦ ∑ⱼ (φⱼ/2π)vⱼ` of a basis `v₁, …, vₙ`. -/
noncomputable def angleLin (v : Module.Basis (Fin n) ℝ V) : (Fin n → ℝ) →ₗ[ℝ] V where
  toFun φ := ∑ j, (φ j / (2 * Real.pi)) • v j
  map_add' φ ψ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul, ← add_div]
    rfl
  map_smul' c φ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, RingHom.id_apply, ← mul_div_assoc]
    rfl

theorem angleLin_apply (v : Module.Basis (Fin n) ℝ V) (φ : Fin n → ℝ) :
    angleLin v φ = ∑ j, (φ j / (2 * Real.pi)) • v j := rfl

theorem angleLin_injective (v : Module.Basis (Fin n) ℝ V) : Function.Injective (angleLin v) := by
  intro φ ψ h
  have h1 : ∀ χ : Fin n → ℝ, ⇑(v.repr (angleLin v χ)) = fun j => χ j / (2 * Real.pi) := fun χ => by
    rw [angleLin_apply, v.repr_sum_self]
  have h2 : (fun j => φ j / (2 * Real.pi)) = fun j => ψ j / (2 * Real.pi) := by
    rw [← h1, h, h1]
  exact funext fun j => (div_left_inj₀ Real.two_pi_pos.ne').mp (congrFun h2 j)

theorem angleLin_surjective (v : Module.Basis (Fin n) ℝ V) :
    Function.Surjective (angleLin v) := by
  intro τ
  refine ⟨fun j => 2 * Real.pi * v.repr τ j, ?_⟩
  rw [angleLin_apply]
  conv_rhs => rw [← v.sum_repr τ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

theorem angleLin_int (v : Module.Basis (Fin n) ℝ V) (m : Fin n → ℤ) :
    angleLin v (fun j => 2 * Real.pi * m j) = ∑ j, (m j : ℝ) • v j := by
  rw [angleLin_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- Two bases with `vⱼ = ∑ᵢ Mᵢⱼ v'ᵢ` give `τ(φ) = τ'(Mφ)`. -/
theorem angleLin_mulVec {v v' : Module.Basis (Fin n) ℝ V} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ j, v j = ∑ i, M i j • v' i) (φ : Fin n → ℝ) :
    angleLin v φ = angleLin v' (M *ᵥ φ) := by
  rw [angleLin_apply, angleLin_apply]
  have h1 : ∀ j, (φ j / (2 * Real.pi)) • v j
      = ∑ i, (M i j * φ j / (2 * Real.pi)) • v' i := fun j => by
    rw [hM j, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_div]
  rfl

/-- The vectors `v₁, …, vₙ` are a basis of the lattice `Γ = {τ | g^τ(x₀) = x₀}`. -/
def IsLatticeBasis {Y : Type*} (g : V → Y → Y) (x₀ : Y) (v : Module.Basis (Fin n) ℝ V) : Prop :=
  ∀ τ, g τ x₀ = x₀ ↔ ∃ m : Fin n → ℤ, τ = ∑ j, (m j : ℝ) • v j

theorem IsLatticeBasis.apply_eq {Y : Type*} {g : V → Y → Y} {x₀ : Y}
    {v : Module.Basis (Fin n) ℝ V} (hv : IsLatticeBasis g x₀ v) (j : Fin n) :
    g (v j) x₀ = x₀ := by
  refine (hv (v j)).mpr ⟨Pi.single j 1, ?_⟩
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, Int.cast_one, one_smul]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, Int.cast_zero, zero_smul]
  · exact fun hj => absurd (Finset.mem_univ j) hj

namespace IsLocallyFreeAction

variable {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {g : V → Y → Y}

theorem exists_latticeBasis [FiniteDimensional ℝ V] [CompactSpace Y] (h : IsLocallyFreeAction g)
    (hn : Module.finrank ℝ V = n) (x₀ : Y) :
    ∃ v : Module.Basis (Fin n) ℝ V, IsLatticeBasis g x₀ v := by
  obtain ⟨d, k, b, hb⟩ := h.exists_basis x₀
  have hk : IsEmpty (Fin k) := (h.compactSpace_iff x₀ b hb).mp inferInstance
  have hd : d = n := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Fintype.card_sum, Fintype.card_eq_zero (α := Fin k), Fintype.card_fin, hn] at h1
    exact h1.symm
  subst hd
  refine ⟨b.reindex (Equiv.sumEmpty _ _), fun τ => ?_⟩
  have h1 : ∀ j, b.reindex (Equiv.sumEmpty _ _) j = b (Sum.inl j) := fun j => by
    rw [Module.Basis.reindex_apply]
    rfl
  rw [hb]
  simp only [h1]

/-- The map `φ ↦ g^{τ(φ)}(x₀)` is a homeomorphism from the torus `Tⁿ`. -/
theorem exists_torus [FiniteDimensional ℝ V] (h : IsLocallyFreeAction g) {x₀ : Y}
    {v : Module.Basis (Fin n) ℝ V} (hv : IsLatticeBasis g x₀ v) :
    ∃ Ψ : (Fin n → Real.Angle) ≃ₜ Y, ∀ φ, Ψ (toAngle φ) = g (angleLin v φ) x₀ := by
  have h0 : IsOpenQuotientMap (angleLin v) :=
    ⟨angleLin_surjective v, (angleLin v).continuous_of_finiteDimensional,
      (angleLin v).isOpenMap_of_finiteDimensional (angleLin_surjective v)⟩
  refine exists_homeomorph_of_fibers isOpenQuotientMap_toAngle
    ((h.isOpenQuotientMap_orbit x₀).comp h0) fun φ ψ => ?_
  rw [h.apply_eq_iff, ← map_sub, hv, toAngle_eq_iff]
  refine exists_congr fun m => ?_
  rw [← angleLin_int v m]
  exact (angleLin_injective v).eq_iff.symm

/-- Another basis and another point give the angles `φ' = Aφ + c` with `A ∈ GLₙ(ℤ)`. -/
theorem change_basis (h : IsLocallyFreeAction g) {x₀ x₁ : Y} {v v' : Module.Basis (Fin n) ℝ V}
    (hv : IsLatticeBasis g x₀ v) (hv' : IsLatticeBasis g x₁ v') :
    ∃ (A : GL (Fin n) ℤ) (c : Fin n → ℝ),
      (∀ φ, g (angleLin v φ) x₀
        = g (angleLin v' (A.val.map (Int.cast : ℤ → ℝ) *ᵥ φ + c)) x₁) ∧
      ∀ ν, angleLin v ν = angleLin v' (A.val.map (Int.cast : ℤ → ℝ) *ᵥ ν) := by
  have hst : ∀ τ, g τ x₀ = x₀ ↔ g τ x₁ = x₁ := fun τ => by
    rw [← h.mem_stabilizer, ← h.mem_stabilizer, h.stabilizer_eq x₀ x₁]
  have h1 : ∀ j, ∃ m : Fin n → ℤ, v j = ∑ i, (m i : ℝ) • v' i := fun j =>
    (hv' _).mp ((hst _).mp (hv.apply_eq j))
  have h2 : ∀ j, ∃ m : Fin n → ℤ, v' j = ∑ i, (m i : ℝ) • v i := fun j =>
    (hv _).mp ((hst _).mpr (hv'.apply_eq j))
  choose A hA using h1
  choose B hB using h2
  let A' : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => A j i
  let B' : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => B j i
  have h3 : ∀ φ, angleLin v φ = angleLin v' (A'.map (Int.cast : ℤ → ℝ) *ᵥ φ) :=
    angleLin_mulVec hA
  have h4 : ∀ φ, angleLin v' φ = angleLin v (B'.map (Int.cast : ℤ → ℝ) *ᵥ φ) :=
    angleLin_mulVec hB
  have h5 : B'.map (Int.cast : ℤ → ℝ) * A'.map (Int.cast : ℤ → ℝ) = 1 := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← mulVec_mulVec, one_mulVec]
    exact (angleLin_injective v ((h3 _).trans (h4 _))).symm
  have h6 : B' * A' = 1 := by
    refine Matrix.map_injective (f := (Int.cast : ℤ → ℝ)) Int.cast_injective ?_
    change (B' * A').map (Int.castRingHom ℝ)
      = (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact h5
  obtain ⟨ρ, hρ⟩ := h.surjective_orbit x₁ x₀
  obtain ⟨c, hc⟩ := angleLin_surjective v' ρ
  refine ⟨⟨A', B', mul_eq_one_comm.mp h6, h6⟩, c, fun φ => ?_, h3⟩
  rw [map_add, hc, h.add]
  change _ = g (angleLin v' (A'.map (Int.cast : ℤ → ℝ) *ᵥ φ)) ((fun τ => g τ x₁) ρ)
  rw [hρ, h3]

end IsLocallyFreeAction

end Angles

/-! ### The Liouville-Arnold theorem -/

section Arnold

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {P : Set Z} {n : ℕ}
  {σ : SymplecticForm P} {H : Z → ℝ} {F : Fin n → Z → ℝ} {f : Fin n → ℝ} {T : Set Z}

/-- The map `Ψ` gives angles `φ₁, …, φₙ` modulo `2π` on the set `T`: `φ` are the angles of the point
`Ψ(φ)`. The map is smooth with independent partial derivatives, and `t ↦ Ψ(φ + tν)` is a solution
of Hamilton's equations for each `φ`. -/
structure IsAngleChart (σ : SymplecticForm P) (H : Z → ℝ) (T : Set Z)
    (Ψ : (Fin n → Real.Angle) ≃ₜ T) (ν : Fin n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ fun φ => (Ψ (toAngle φ) : Z)
  injective : ∀ φ, Function.Injective (fderiv ℝ (fun φ => (Ψ (toAngle φ) : Z)) φ)
  motion : ∀ φ (t : ℝ), HasDerivAt (fun s : ℝ => (Ψ (toAngle (φ + s • ν)) : Z))
    (σ.field H (Ψ (toAngle (φ + t • ν)))) t

variable [FiniteDimensional ℝ Z]

/-- Each motion on a set with angles is `φ(t) = φ(0) + tν`. -/
theorem IsAngleChart.eq_motion {Ψ : (Fin n → Real.Angle) ≃ₜ T} {ν : Fin n → ℝ}
    (hΨ : IsAngleChart σ H T Ψ ν) (hH : ContDiffOn ℝ ∞ H P) {I : Set ℝ} (hI : IsOpen I)
    (hc : IsPreconnected I) (h0 : (0 : ℝ) ∈ I) {x : ℝ → Z}
    (hx : σ.IsMotion (fun p => H p.2) I x) {φ₀ : Fin n → ℝ} (hx0 : x 0 = Ψ (toAngle φ₀)) :
    ∀ t ∈ I, x t = Ψ (toAngle (φ₀ + t • ν)) := by
  have : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  refine ode_unique (V := σ.field H) hc (fun t ht => ?_) hI (fun t ht => (hx t ht).2)
    (fun t _ => hΨ.motion φ₀ t) h0 ?_
  · exact ((σ.contDiffOn_field_slice hH).contDiffAt (σ.isOpen.mem_nhds (hx t ht).1)).of_le
      ENat.LEInfty.out
  · rw [zero_smul, add_zero]
    exact hx0

/-- The level sets of integrals are invariant, and so are their components. -/
theorem InInvolution.invariant (h : InInvolution σ H F) (hT : IsRegularComponent P F f T)
    {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I) {x : ℝ → Z}
    (hx : σ.IsMotion (fun p => H p.2) I x) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h0 : x t₀ ∈ T) :
    ∀ t ∈ I, x t ∈ T := by
  refine hT.stays (v := fun t => σ.field H (x t)) σ.isOpen h.smooth hI hc
    (fun t ht => (hx t ht).1) (fun t ht => (hx t ht).2) (fun t ht i => ?_) ht₀ h0
  rw [← σ.bracket_eq (hx t ht).1]
  exact h.integral i _ (hx t ht).1

/-- **Proposition (the fields of the integrals), part 3.** If `T` is compact, then the restrictions
of the fields `X_{F₁}, …, X_{Fₙ}` to `T` are complete, and their flows commute.

Partial: Phase spaces that are not the image of one chart are left out. -/
@[book "prop:larn-commuting"]
theorem InInvolution.complete_flows (h : InInvolution σ H F) (hT : IsRegularComponent P F f T)
    (hc : IsCompact T) : ∃ g : Fin n → ℝ → T → T, (∀ i y, g i 0 y = y) ∧
      (∀ i y t, HasDerivAt (fun s => (g i s y : Z)) (σ.field (F i) (g i t y)) t) ∧
      ∀ i j s t y, g i s (g j t y) = g j t (g i s y) := by
  obtain ⟨X, K, hX, hXF⟩ := h.exists_commutingFields hT hc
  refine ⟨fun i t => hX.actOn (t • Pi.single i 1), fun i y => Subtype.ext ?_, fun i y t => ?_,
    fun i j s t y => Subtype.ext ?_⟩
  · change hX.act ((0 : ℝ) • Pi.single i 1) y = y
    rw [zero_smul, hX.act_zero]
  · have h1 := hX.hasDerivAt_act (Pi.single i 1) y t
    have hy := hX.act_mem (t • Pi.single i 1) y.2
    have h2 : combine X (Pi.single i 1) (hX.act (t • Pi.single i 1) y)
        = σ.field (F i) (hX.act (t • Pi.single i 1) y) := by
      rw [combine, Finset.sum_eq_single i, Pi.single_eq_same, one_smul, hXF i _ hy]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, zero_smul]
      · exact fun hi => absurd (Finset.mem_univ i) hi
    rw [h2] at h1
    exact h1
  · change hX.act (s • Pi.single i 1) (hX.act (t • Pi.single j 1) y)
      = hX.act (t • Pi.single j 1) (hX.act (s • Pi.single i 1) y)
    rw [← hX.act_add _ _ y.2, ← hX.act_add _ _ y.2, add_comm]

/-- **Theorem (Liouville-Arnold theorem).** Let `F₁, …, Fₙ` be integrals in involution of `H` on a
symplectic manifold of dimension `2n`, and let `T` be a compact regular component of a level set.
1. `T` is an embedded submanifold (this is the lemma on regular components), it is invariant under
the flow of `H`, and it is diffeomorphic to the torus `Tⁿ`.
2. There are angles `φ` modulo `2π` on `T` and a vector `ν ∈ ℝⁿ` such that every motion on `T` is
`φ(t) = φ(0) + tν`.
3. The angles come from a basis of the lattice `Γ` and a point `x₀`. Another basis and another point
give the angles `φ' = Aφ + c` with `A ∈ GLₙ(ℤ)` and a constant `c`, and the vector `ν' = Aν`.

In Lean: `g^τ` is the common flow of the fields `X_{Fᵢ}` on `T`, and `a` are the constants with
`X_H = ∑ᵢ aᵢX_{Fᵢ}`. The symplectic manifold is the open set `P` of a vector space.

Partial: Phase spaces that are not the image of one chart are left out. -/
@[book "thm:larn-liouville-arnold"]
theorem InInvolution.liouville_arnold (h : InInvolution σ H F)
    (hdim : Module.finrank ℝ Z = 2 * n) (hT : IsRegularComponent P F f T) (hc : IsCompact T) :
    (∀ (I : Set ℝ) (x : ℝ → Z), IsOpen I → IsPreconnected I → σ.IsMotion (fun p => H p.2) I x →
      ∀ t₀ ∈ I, x t₀ ∈ T → ∀ t ∈ I, x t ∈ T) ∧
    ∃ (g : (Fin n → ℝ) → T → T) (a : Fin n → ℝ), IsLocallyFreeAction g ∧
      (∀ (y : T) (b : Fin n → ℝ) (t : ℝ), HasDerivAt (fun s : ℝ => (g (s • b) y : Z))
        (∑ i, b i • σ.field (F i) (g (t • b) y)) t) ∧
      (∀ x ∈ T, σ.field H x = ∑ i, a i • σ.field (F i) x) ∧
      (∀ x₀ : T, ∃ v : Module.Basis (Fin n) ℝ (Fin n → ℝ), IsLatticeBasis g x₀ v) ∧
      (∀ (x₀ : T) (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)), IsLatticeBasis g x₀ v →
        ∃ (Ψ : (Fin n → Real.Angle) ≃ₜ T) (ν : Fin n → ℝ),
          (∀ φ, Ψ (toAngle φ) = g (angleLin v φ) x₀) ∧ angleLin v ν = a ∧
          IsAngleChart σ H T Ψ ν ∧
          ∀ (I : Set ℝ) (x : ℝ → Z), IsOpen I → IsPreconnected I → (0 : ℝ) ∈ I →
            σ.IsMotion (fun p => H p.2) I x → x 0 ∈ T →
            ∃ φ₀, ∀ t ∈ I, x t = Ψ (toAngle (φ₀ + t • ν))) ∧
      ∀ (x₀ x₁ : T) (v v' : Module.Basis (Fin n) ℝ (Fin n → ℝ)), IsLatticeBasis g x₀ v →
        IsLatticeBasis g x₁ v' → ∃ (A : GL (Fin n) ℤ) (c : Fin n → ℝ),
          (∀ φ, g (angleLin v φ) x₀
            = g (angleLin v' (A.val.map (Int.cast : ℤ → ℝ) *ᵥ φ + c)) x₁) ∧
          ∀ ν ν', angleLin v ν = a → angleLin v' ν' = a →
            ν' = A.val.map (Int.cast : ℤ → ℝ) *ᵥ ν := by
  refine ⟨fun I x hI hIc hx t₀ ht₀ h0 => h.invariant hT hI hIc hx ht₀ h0, ?_⟩
  obtain ⟨X, K, hX, hXF⟩ := h.exists_commutingFields hT hc
  obtain ⟨a, ha⟩ := h.exists_constants hdim hT
  have hfree := h.isLocallyFreeAction hdim hT hX hXF
  have hTc : CompactSpace T := isCompact_iff_compactSpace.mp hc
  have hTp : PreconnectedSpace T := Subtype.preconnectedSpace hT.isConnected.isPreconnected
  have hcomb : ∀ b, ∀ z ∈ T, combine X b z = ∑ i, b i • σ.field (F i) z := fun b z hz =>
    Finset.sum_congr rfl fun i _ => by rw [hXF i z hz]
  refine ⟨hX.actOn, a, hfree, fun y b t => ?_, ha,
    hfree.exists_latticeBasis (Module.finrank_fin_fun ℝ), fun x₀ v hv => ?_,
    fun x₀ x₁ v v' hv hv' => ?_⟩
  · have h1 := hX.hasDerivAt_act b y t
    rw [hcomb b _ (hX.act_mem _ y.2)] at h1
    exact h1
  · obtain ⟨Ψ, hΨ⟩ := hfree.exists_torus hv
    obtain ⟨ν, hν⟩ := angleLin_surjective v a
    let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (angleLin v)
    have hΨL : (fun φ => (Ψ (toAngle φ) : Z)) = fun φ => hX.act (L φ) x₀ :=
      funext fun φ => congrArg Subtype.val (hΨ φ)
    have hchart : IsAngleChart σ H T Ψ ν := by
      refine ⟨?_, fun φ => ?_, fun φ t => ?_⟩
      · rw [hΨL]
        exact (hX.contDiff_orbit x₀.2).comp L.contDiff
      · have h1 : HasFDerivAt (fun φ => hX.act (L φ) x₀)
            ((combineLin X (hX.act (L φ) x₀)).comp L) φ :=
          HasFDerivAt.comp φ (g := fun τ => hX.act τ x₀) (f := L)
            (hX.hasFDerivAt_orbit x₀.2 (L φ)) L.hasFDerivAt
        rw [hΨL, h1.fderiv]
        refine (injective_iff_map_eq_zero _).mpr fun b hb => ?_
        have hz := hX.act_mem (L φ) x₀.2
        have h2 : ∑ i, L b i • σ.field (F i) (hX.act (L φ) x₀) = 0 := by
          rw [← hcomb _ _ hz, ← combineLin_apply]
          exact hb
        have h3 : L b = 0 := funext (Fintype.linearIndependent_iff.mp
          (σ.linearIndependent_field (hT.mem_regularSet hz)) _ h2)
        exact angleLin_injective v (h3.trans (map_zero (angleLin v)).symm)
      · have h1 : ∀ s : ℝ, (Ψ (toAngle (φ + s • ν)) : Z)
            = hX.act (s • a) (hX.act (L φ) x₀) := fun s => by
          rw [congrFun hΨL (φ + s • ν), map_add, map_smul, add_comm, hX.act_add _ _ x₀.2]
          exact congrArg (fun b => hX.act (s • b) (hX.act (L φ) x₀)) hν
        have hz := hX.act_mem (L φ) x₀.2
        have h2 := hX.hasDerivAt_act a (hX.act (L φ) x₀) t
        rw [hcomb a _ (hX.act_mem _ hz), ← ha _ (hX.act_mem _ hz)] at h2
        rw [funext h1, h1 t]
        exact h2
    refine ⟨Ψ, ν, hΨ, hν, hchart, fun I x hI hIc h0 hx hx0 => ?_⟩
    obtain ⟨φ₀, hφ₀⟩ := isOpenQuotientMap_toAngle.surjective (Ψ.symm ⟨x 0, hx0⟩)
    refine ⟨φ₀, hchart.eq_motion h.smoothH hI hIc h0 hx ?_⟩
    rw [hφ₀, Ψ.apply_symm_apply]
  · obtain ⟨A, c, h1, h2⟩ := hfree.change_basis hv hv'
    refine ⟨A, c, h1, fun ν ν' hν hν' => ?_⟩
    exact angleLin_injective v' (hν'.trans (hν.symm.trans (h2 ν)))

end Arnold

/-! ### Quasi-periodic motions -/

section QuasiPeriodic

variable {n : ℕ}

/-- **Definition (quasi-periodic motion).** A motion `x(t)` is a quasi-periodic motion with the
frequencies `ν₁, …, ν_m` if `x(t) = u(ν₁t, …, ν_m t)` for all `t`, with a continuous map `u` on the
torus `T^m`. -/
@[book "def:larn-quasi-periodic"]
def IsQuasiPeriodic {X : Type*} [TopologicalSpace X] (x : ℝ → X) (ν : Fin n → ℝ) : Prop :=
  ∃ u : (Fin n → Real.Angle) → X, Continuous u ∧ ∀ t : ℝ, x t = u (toAngle (t • ν))

/-- A vector `ν ∈ ℝⁿ` is **nonresonant** if `⟨z, ν⟩ ≠ 0` for all `z ∈ ℤⁿ` with `z ≠ 0`. -/
@[book "def:larn-quasi-periodic"]
def IsNonresonant (ν : Fin n → ℝ) : Prop := ∀ z : Fin n → ℤ, z ≠ 0 → ∑ j, (z j : ℝ) * ν j ≠ 0

/-- A vector that is not nonresonant is **resonant**: `⟨z, ν⟩ = 0` for some `z ∈ ℤⁿ` with
`z ≠ 0`. -/
@[book "def:larn-quasi-periodic"]
def IsResonant (ν : Fin n → ℝ) : Prop := ∃ z : Fin n → ℤ, z ≠ 0 ∧ ∑ j, (z j : ℝ) * ν j = 0

theorem isResonant_iff {ν : Fin n → ℝ} : IsResonant ν ↔ ¬ IsNonresonant ν := by
  rw [IsResonant, IsNonresonant]
  push Not
  exact Iff.rfl

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {P : Set Z}

/-- The motions on a set with angles are quasi-periodic with the frequencies `ν`. -/
theorem IsAngleChart.isQuasiPeriodic {σ : SymplecticForm P} {H : Z → ℝ} {T : Set Z}
    {Ψ : (Fin n → Real.Angle) ≃ₜ T} {ν : Fin n → ℝ} (_ : IsAngleChart σ H T Ψ ν)
    (φ₀ : Fin n → ℝ) : IsQuasiPeriodic (fun t : ℝ => (Ψ (toAngle (φ₀ + t • ν)) : Z)) ν := by
  have h2 : Continuous fun θ : Fin n → Real.Angle => toAngle φ₀ + θ :=
    continuous_const_add (toAngle φ₀)
  refine ⟨fun θ => Ψ (toAngle φ₀ + θ), continuous_subtype_val.comp (Ψ.continuous.comp h2),
    fun t => ?_⟩
  have h1 : toAngle (φ₀ + t • ν) = toAngle φ₀ + toAngle (t • ν) :=
    funext fun j => Real.Angle.coe_add _ _
  exact congrArg (fun θ => (Ψ θ : Z)) h1

/-- **Definition (resonant torus).** An invariant torus is a resonant torus if its frequency vector
is resonant: `⟨z, ν⟩ = 0` for some `z ∈ ℤⁿ` with `z ≠ 0`. In Lean the frequency vector belongs to
angles on the torus. -/
@[book "def:larn-resonant"]
def IsResonantTorus (σ : SymplecticForm P) (H : Z → ℝ) (T : Set Z) (n : ℕ) : Prop :=
  ∃ (Ψ : (Fin n → Real.Angle) ≃ₜ T) (ν : Fin n → ℝ), IsAngleChart σ H T Ψ ν ∧ IsResonant ν

end QuasiPeriodic

end

section

open Set Filter Metric MeasureTheory
open scoped Topology

/-! ### Time average and space average -/

section Weyl

variable {n : ℕ}

/-- The box `[0, 2π]ⁿ`. -/
noncomputable def angleBox (n : ℕ) : Set (Fin n → ℝ) := Icc 0 fun _ => 2 * Real.pi

/-- The time average of `U` on the line `t ↦ φ + tν` from `0` to `T`. -/
noncomputable def timeMean (ν : Fin n → ℝ) (U : (Fin n → ℝ) → ℂ) (T : ℝ) (φ : Fin n → ℝ) : ℂ :=
  T⁻¹ • ∫ t in (0 : ℝ)..T, U (φ + t • ν)

/-- The average of `U` on the box `[0, 2π]ⁿ`. -/
noncomputable def spaceMean (U : (Fin n → ℝ) → ℂ) : ℂ :=
  ((2 * Real.pi) ^ n)⁻¹ • ∫ φ in angleBox n, U φ

/-- The time averages converge to the space average, uniformly in the initial point. -/
def MeansAgree (ν : Fin n → ℝ) (U : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ ε > 0, ∃ T₀ > 0, ∀ T ≥ T₀, ∀ φ, ‖timeMean ν U T φ - spaceMean U‖ ≤ ε

theorem volume_angleBox : (volume (angleBox n)).toReal = (2 * Real.pi) ^ n := by
  have h1 : (0 : Fin n → ℝ) ≤ fun _ => 2 * Real.pi := fun _ => Real.two_pi_pos.le
  rw [angleBox, Real.volume_Icc_pi_toReal h1]
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem isCompact_angleBox : IsCompact (angleBox n) := isCompact_Icc

theorem continuous_line {U : (Fin n → ℝ) → ℂ} (hU : Continuous U) (ν φ : Fin n → ℝ) :
    Continuous fun t : ℝ => U (φ + t • ν) :=
  hU.comp (by fun_prop : Continuous fun t : ℝ => φ + t • ν)

theorem timeMean_add {U W : (Fin n → ℝ) → ℂ} (hU : Continuous U) (hW : Continuous W)
    (ν : Fin n → ℝ) (T : ℝ) (φ : Fin n → ℝ) :
    timeMean ν (fun φ => U φ + W φ) T φ = timeMean ν U T φ + timeMean ν W T φ := by
  rw [timeMean, timeMean, timeMean, intervalIntegral.integral_add
    ((continuous_line hU ν φ).intervalIntegrable _ _)
    ((continuous_line hW ν φ).intervalIntegrable _ _), smul_add]

theorem timeMean_smul (c : ℂ) (U : (Fin n → ℝ) → ℂ) (ν : Fin n → ℝ) (T : ℝ) (φ : Fin n → ℝ) :
    timeMean ν (fun φ => c * U φ) T φ = c * timeMean ν U T φ := by
  rw [timeMean, timeMean, intervalIntegral.integral_const_mul, mul_smul_comm]

theorem spaceMean_add {U W : (Fin n → ℝ) → ℂ} (hU : Continuous U) (hW : Continuous W) :
    spaceMean (fun φ => U φ + W φ) = spaceMean U + spaceMean W := by
  rw [spaceMean, spaceMean, spaceMean, integral_add
    (hU.continuousOn.integrableOn_compact isCompact_angleBox)
    (hW.continuousOn.integrableOn_compact isCompact_angleBox), smul_add]

theorem spaceMean_smul (c : ℂ) (U : (Fin n → ℝ) → ℂ) :
    spaceMean (fun φ => c * U φ) = c * spaceMean U := by
  rw [spaceMean, spaceMean, integral_const_mul, mul_smul_comm]

theorem norm_timeMean_le {U : (Fin n → ℝ) → ℂ} {C : ℝ} (hC : ∀ φ, ‖U φ‖ ≤ C) (ν : Fin n → ℝ)
    {T : ℝ} (hT : 0 < T) (φ : Fin n → ℝ) : ‖timeMean ν U T φ‖ ≤ C := by
  have h1 : ‖∫ t in (0 : ℝ)..T, U (φ + t • ν)‖ ≤ C * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hC _
  rw [sub_zero, abs_of_pos hT] at h1
  rw [timeMean, norm_smul, norm_inv, Real.norm_of_nonneg hT.le, inv_mul_le_iff₀ hT, mul_comm]
  exact h1

theorem norm_spaceMean_le {U : (Fin n → ℝ) → ℂ} {C : ℝ} (hC : ∀ φ, ‖U φ‖ ≤ C) :
    ‖spaceMean U‖ ≤ C := by
  have h0 : 0 < (2 * Real.pi) ^ n := pow_pos Real.two_pi_pos n
  have h1 : ‖∫ φ in angleBox n, U φ‖ ≤ C * volume.real (angleBox n) :=
    norm_setIntegral_le_of_norm_le_const isCompact_angleBox.measure_lt_top fun φ _ => hC φ
  rw [Measure.real, volume_angleBox] at h1
  rw [spaceMean, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0, mul_comm]
  exact h1

theorem MeansAgree.add {ν : Fin n → ℝ} {U W : (Fin n → ℝ) → ℂ} (hU : Continuous U)
    (hW : Continuous W) (h1 : MeansAgree ν U) (h2 : MeansAgree ν W) :
    MeansAgree ν fun φ => U φ + W φ := by
  intro ε hε
  obtain ⟨T₁, hT₁, h1⟩ := h1 (ε / 2) (half_pos hε)
  obtain ⟨T₂, hT₂, h2⟩ := h2 (ε / 2) (half_pos hε)
  refine ⟨max T₁ T₂, lt_max_of_lt_left hT₁, fun T hT φ => ?_⟩
  have h3 := h1 T ((le_max_left T₁ T₂).trans hT) φ
  have h4 := h2 T ((le_max_right T₁ T₂).trans hT) φ
  rw [timeMean_add hU hW, spaceMean_add hU hW, add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith)

theorem MeansAgree.smul {ν : Fin n → ℝ} {U : (Fin n → ℝ) → ℂ} (h1 : MeansAgree ν U) (c : ℂ) :
    MeansAgree ν fun φ => c * U φ := by
  intro ε hε
  have hc : 0 < ‖c‖ + 1 := by positivity
  obtain ⟨T₁, hT₁, h1⟩ := h1 (ε / (‖c‖ + 1)) (div_pos hε hc)
  refine ⟨T₁, hT₁, fun T hT φ => ?_⟩
  rw [timeMean_smul, spaceMean_smul, ← mul_sub, norm_mul]
  calc ‖c‖ * ‖timeMean ν U T φ - spaceMean U‖ ≤ (‖c‖ + 1) * (ε / (‖c‖ + 1)) :=
        mul_le_mul (by linarith) (h1 T hT φ) (norm_nonneg _) hc.le
    _ = ε := mul_div_cancel₀ _ hc.ne'

/-- A uniform limit of functions whose means agree has this property too. -/
theorem MeansAgree.of_approx {ν : Fin n → ℝ} {U : (Fin n → ℝ) → ℂ} (hU : Continuous U)
    (h : ∀ ε > 0, ∃ W : (Fin n → ℝ) → ℂ, Continuous W ∧ MeansAgree ν W ∧
      ∀ φ, ‖U φ - W φ‖ ≤ ε) : MeansAgree ν U := by
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨W, hW, h1, h2⟩ := h (ε / 3) hε3
  obtain ⟨T₁, hT₁, h1⟩ := h1 (ε / 3) hε3
  refine ⟨T₁, hT₁, fun T hT φ => ?_⟩
  have hD : Continuous fun φ => U φ - W φ := hU.sub hW
  have hUW : U = fun φ => (U φ - W φ) + W φ := funext fun φ => (sub_add_cancel _ _).symm
  have h3 := h1 T hT φ
  have h4 := norm_timeMean_le h2 ν (hT₁.trans_le hT) φ
  have h5 := norm_spaceMean_le h2
  have h6 : timeMean ν U T φ - spaceMean U
      = (timeMean ν (fun φ => U φ - W φ) T φ - spaceMean fun φ => U φ - W φ)
        + (timeMean ν W T φ - spaceMean W) := by
    rw [← add_sub_add_comm, ← timeMean_add hD hW, ← spaceMean_add hD hW, ← hUW]
  rw [h6]
  refine (norm_add_le _ _).trans ?_
  have h7 := norm_sub_le (timeMean ν (fun φ => U φ - W φ) T φ) (spaceMean fun φ => U φ - W φ)
  linarith

/-- The character `φ ↦ e^{i⟨z, φ⟩}`. -/
noncomputable def character (z : Fin n → ℤ) (φ : Fin n → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((∑ j, (z j : ℝ) * φ j : ℝ) : ℂ))

theorem continuous_character (z : Fin n → ℤ) : Continuous (character z) := by
  unfold character
  fun_prop

theorem character_zero (φ : Fin n → ℝ) : character 0 φ = 1 := by
  rw [character]
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero]

theorem character_line (z : Fin n → ℤ) (φ ν : Fin n → ℝ) (t : ℝ) :
    character z (φ + t • ν)
      = character z φ * Complex.exp (Complex.I * ((∑ j, (z j : ℝ) * ν j : ℝ) : ℂ) * t) := by
  have h1 : ∑ j, (z j : ℝ) * (φ + t • ν) j
      = ∑ j, (z j : ℝ) * φ j + (∑ j, (z j : ℝ) * ν j) * t := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (z j : ℝ) * (φ j + t * ν j) = _
    ring
  rw [character, character, h1, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_character (z : Fin n → ℤ) (φ : Fin n → ℝ) : ‖character z φ‖ = 1 := by
  rw [character, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- One factor of the space average of a character is `0`. -/
theorem integral_exp_int {k : ℤ} (hk : k ≠ 0) :
    ∫ x in Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * k * x) = 0 := by
  have hc : Complex.I * (k : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_exp_mul_complex hc]
  have h1 : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = k * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h1, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    sub_self, zero_div]

theorem spaceMean_character {z : Fin n → ℤ} (hz : z ≠ 0) : spaceMean (character z) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  have h1 : ∀ φ : Fin n → ℝ, character z φ = ∏ i, Complex.exp (Complex.I * z i * φ i) := by
    intro φ
    rw [character, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have h2 : ∫ φ in angleBox n, character z φ = 0 := by
    have h3 : angleBox n = univ.pi fun _ : Fin n => Icc (0 : ℝ) (2 * Real.pi) :=
      (pi_univ_Icc (0 : Fin n → ℝ) fun _ => 2 * Real.pi).symm
    rw [h3, volume_pi, Measure.restrict_pi_pi, funext h1, integral_fintype_prod_eq_prod
      (f := fun i (x : ℝ) => Complex.exp (Complex.I * z i * x))]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (integral_exp_int hj)
  rw [spaceMean, h2, smul_zero]

theorem meansAgree_character {ν : Fin n → ℝ} (hν : IsNonresonant ν) (z : Fin n → ℤ) :
    MeansAgree ν (character z) := by
  intro ε hε
  rcases eq_or_ne z 0 with rfl | hz
  · refine ⟨1, one_pos, fun T hT φ => ?_⟩
    have hT0 : T ≠ 0 := (one_pos.trans_le hT).ne'
    have h0 : (2 * Real.pi) ^ n ≠ 0 := (pow_pos Real.two_pi_pos n).ne'
    have h1 : timeMean ν (character 0) T φ = 1 := by
      rw [timeMean]
      simp only [character_zero]
      rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hT0, one_smul]
    have h2 : spaceMean (character (0 : Fin n → ℤ)) = 1 := by
      rw [spaceMean]
      simp only [character_zero]
      rw [setIntegral_const, Measure.real, volume_angleBox, smul_smul, inv_mul_cancel₀ h0,
        one_smul]
    rw [h1, h2, sub_self, norm_zero]
    exact hε.le
  · obtain ⟨c, hc⟩ : ∃ c, c = ∑ j, (z j : ℝ) * ν j := ⟨_, rfl⟩
    have hc0 : c ≠ 0 := by
      rw [hc]
      exact hν z hz
    have hcpos : 0 < |c| := abs_pos.mpr hc0
    have hIc : Complex.I * (c : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc0)
    refine ⟨2 / (|c| * ε), by positivity, fun T hT φ => ?_⟩
    have hTpos : 0 < T := (by positivity : (0 : ℝ) < 2 / (|c| * ε)).trans_le hT
    have h1 : ∫ t in (0 : ℝ)..T, character z (φ + t • ν)
        = character z φ * ((Complex.exp (Complex.I * c * T) - 1) / (Complex.I * c)) := by
      simp only [character_line, ← hc]
      rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hIc, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero]
    have h2 : ‖Complex.exp (Complex.I * c * T) - 1‖ ≤ 2 := by
      have h3 : Complex.I * (c : ℂ) * T = ((c * T : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h3]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp_ofReal_mul_I, norm_one]
      norm_num
    rw [spaceMean_character hz, sub_zero, timeMean, h1, norm_smul, norm_mul, norm_character,
      one_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_inv,
      Real.norm_of_nonneg hTpos.le, Real.norm_eq_abs, inv_mul_le_iff₀ hTpos,
      div_le_iff₀ hcpos]
    refine h2.trans ?_
    have h4 := (div_le_iff₀ (by positivity : 0 < |c| * ε)).mp hT
    linarith

/-- A continuous function on `Tⁿ` as a function on the torus with the period `1`. -/
theorem exists_unitTorus {u : (Fin n → Real.Angle) → ℂ} (hu : Continuous u) :
    ∃ w : C(UnitAddTorus (Fin n), ℂ),
      ∀ φ : Fin n → ℝ, u (toAngle φ) = w fun j => ((φ j / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
  let e : UnitAddCircle ≃ₜ AddCircle (2 * Real.pi) :=
    AddCircle.homeomorphAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero Real.two_pi_pos.ne'
  have he : Continuous fun (x : UnitAddTorus (Fin n)) (j : Fin n) => (e (x j) : Real.Angle) :=
    continuous_pi fun j => e.continuous.comp (continuous_apply j)
  refine ⟨⟨fun x => u fun j => e (x j), hu.comp he⟩, fun φ => ?_⟩
  change u (toAngle φ) = u fun j => e ((φ j / (2 * Real.pi) : ℝ) : UnitAddCircle)
  congr 1
  funext j
  have h1 : e ((φ j / (2 * Real.pi) : ℝ) : UnitAddCircle)
      = ((φ j / (2 * Real.pi) * (1⁻¹ * (2 * Real.pi)) : ℝ) : AddCircle (2 * Real.pi)) :=
    AddCircle.homeomorphAddCircle_apply_mk _ _ _ _ _
  rw [h1, inv_one, one_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne']
  rfl

theorem mFourier_eq_character (z : Fin n → ℤ) (φ : Fin n → ℝ) :
    UnitAddTorus.mFourier z (fun j => ((φ j / (2 * Real.pi) : ℝ) : UnitAddCircle))
      = character z φ := by
  change ∏ j, fourier (z j) ((φ j / (2 * Real.pi) : ℝ) : UnitAddCircle) = _
  rw [character]
  simp only [fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem meansAgree_of_continuous {ν : Fin n → ℝ} (hν : IsNonresonant ν)
    {u : (Fin n → Real.Angle) → ℂ} (hu : Continuous u) :
    MeansAgree ν fun φ => u (toAngle φ) := by
  let S : (Fin n → ℝ) → UnitAddTorus (Fin n) :=
    fun φ j => ((φ j / (2 * Real.pi) : ℝ) : UnitAddCircle)
  have hS : Continuous S := continuous_pi fun j =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_apply j).div_const _)
  have hspan : ∀ w ∈ Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin n))),
      MeansAgree ν fun φ => w (S φ) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨z, rfl⟩ := hw
      have h1 : (fun φ => UnitAddTorus.mFourier z (S φ)) = character z :=
        funext fun φ => mFourier_eq_character z φ
      rw [h1]
      exact meansAgree_character hν z
    | zero =>
      have h1 := (meansAgree_character hν (0 : Fin n → ℤ)).smul 0
      simp only [zero_mul] at h1
      exact h1
    | add w w' _ _ h1 h2 =>
      exact h1.add (w.continuous.comp hS) (w'.continuous.comp hS) h2
    | smul c w _ h1 => exact h1.smul c
  obtain ⟨w, hw⟩ := exists_unitTorus hu
  have h1 : (fun φ => u (toAngle φ)) = fun φ => w (S φ) := funext hw
  rw [h1]
  refine MeansAgree.of_approx (w.continuous.comp hS) fun ε hε => ?_
  have h2 : w ∈ closure (Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin n))) :
      Set C(UnitAddTorus (Fin n), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, UnitAddTorus.span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨w', hw', hd⟩ := Metric.mem_closure_iff.mp h2 ε hε
  refine ⟨fun φ => w' (S φ), w'.continuous.comp hS, hspan w' hw', fun φ => ?_⟩
  rw [← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (S φ)).trans hd.le

/-- A nonnegative continuous function on the torus that is positive at a point has a positive
integral. -/
theorem integral_angleBox_pos {f : (Fin n → Real.Angle) → ℝ} (hf : Continuous f)
    (h0 : ∀ x, 0 ≤ f x) {x₀ : Fin n → Real.Angle} (hx : 0 < f x₀) :
    0 < ∫ φ in angleBox n, f (toAngle φ) := by
  have hc : Continuous fun φ => f (toAngle φ) := hf.comp isOpenQuotientMap_toAngle.continuous
  obtain ⟨φ, rfl⟩ := isOpenQuotientMap_toAngle.surjective x₀
  let ψ : Fin n → ℝ := fun j => toIcoMod Real.two_pi_pos 0 (φ j)
  have hψ : ∀ j, ψ j ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := fun j =>
    toIcoMod_mem_Ico Real.two_pi_pos 0 (φ j)
  have hψφ : toAngle ψ = toAngle φ := funext fun j => Real.Angle.coe_toIcoMod (φ j) 0
  -- a point near `ψ` inside the box
  let γ : ℝ → Fin n → ℝ := fun s j => ψ j + s * (Real.pi - ψ j)
  have hγ : Continuous γ := by fun_prop
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f (toAngle (γ s)) := by
    have h2 : 0 < f (toAngle (γ 0)) := by
      have h3 : γ 0 = ψ := funext fun j => by
        change ψ j + 0 * (Real.pi - ψ j) = ψ j
        ring
      rw [h3, hψφ]
      exact hx
    have h3 : Continuous fun s => f (toAngle (γ s)) := hc.comp hγ
    exact ((h3.tendsto 0).eventually (lt_mem_nhds h2)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0, hs1⟩ := (h1.and (Ioo_mem_nhdsGT one_pos)).exists
  have hO : IsOpen ({φ | 0 < f (toAngle φ)} ∩ univ.pi fun _ : Fin n => Ioo 0 (2 * Real.pi)) :=
    (isOpen_lt continuous_const hc).inter (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
  have hne : ({φ | 0 < f (toAngle φ)} ∩
      univ.pi fun _ : Fin n => Ioo 0 (2 * Real.pi)).Nonempty := by
    refine ⟨γ s, hs, fun j _ => ?_⟩
    have h2 := (hψ j).1
    have h3 := (hψ j).2
    have hp := Real.pi_pos
    change 0 < ψ j + s * (Real.pi - ψ j) ∧ ψ j + s * (Real.pi - ψ j) < 2 * Real.pi
    constructor
    · nlinarith
    · nlinarith
  refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun φ => h0 _)
    (hc.continuousOn.integrableOn_compact isCompact_angleBox)).mpr ?_
  refine (hO.measure_pos volume hne).trans_le (measure_mono ?_)
  rintro χ ⟨h2, h3⟩
  exact ⟨(show 0 < f (toAngle χ) from h2).ne',
    fun j => (h3 j (mem_univ j)).1.le, fun j => (h3 j (mem_univ j)).2.le⟩

/-- **Proposition (time average and space average).** Let `ν ∈ ℝⁿ` be nonresonant and let
`u : Tⁿ → ℂ` be continuous. Then `(1/T)∫₀ᵀ u(φ + tν) dt` tends to `(2π)⁻ⁿ ∫ u dφ₁ ⋯ dφₙ` over the
box `[0, 2π]ⁿ` as `T → ∞`, uniformly in `φ`. In particular every orbit `{φ + tν | t ≥ 0}` is dense
in `Tⁿ`. -/
@[book "prop:larn-weyl"]
theorem time_average {ν : Fin n → ℝ} (hν : IsNonresonant ν) :
    (∀ u : (Fin n → Real.Angle) → ℂ, Continuous u → TendstoUniformly
      (fun (T : ℝ) (φ : Fin n → ℝ) => T⁻¹ • ∫ t in (0 : ℝ)..T, u (toAngle (φ + t • ν)))
      (fun _ => ((2 * Real.pi) ^ n)⁻¹ •
        ∫ φ in Icc (0 : Fin n → ℝ) fun _ => 2 * Real.pi, u (toAngle φ)) atTop) ∧
    ∀ φ : Fin n → ℝ, Dense ((fun t : ℝ => toAngle (φ + t • ν)) '' Ici 0) := by
  have hmain : ∀ u : (Fin n → Real.Angle) → ℂ, Continuous u → TendstoUniformly
      (fun (T : ℝ) (φ : Fin n → ℝ) => T⁻¹ • ∫ t in (0 : ℝ)..T, u (toAngle (φ + t • ν)))
      (fun _ => ((2 * Real.pi) ^ n)⁻¹ •
        ∫ φ in Icc (0 : Fin n → ℝ) fun _ => 2 * Real.pi, u (toAngle φ)) atTop := by
    intro u hu
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    obtain ⟨T₀, -, h1⟩ := meansAgree_of_continuous hν hu (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop T₀] with T hT φ
    rw [dist_comm, dist_eq_norm]
    exact (h1 T hT φ).trans_lt (half_lt_self hε)
  refine ⟨hmain, fun φ => dense_iff_inter_open.mpr fun O hO hOne => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hOne
  by_contra hempty
  have hdis : ∀ t : ℝ, 0 ≤ t → toAngle (φ + t • ν) ∉ O := fun t ht h1 =>
    hempty ⟨_, h1, t, ht, rfl⟩
  have hc : CompactSpace Real.Angle := compactSpace_angle
  have hT2 : T2Space Real.Angle := inferInstanceAs (T2Space (AddCircle (2 * Real.pi)))
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl
    (isClosed_singleton (x := x₀)) (disjoint_singleton_right.mpr fun h1 => h1 hx₀)
  have h1 : 0 < ∫ φ in angleBox n, f (toAngle φ) :=
    integral_angleBox_pos f.continuous (fun x => (hf x).1) (x₀ := x₀)
      (by rw [hf1 (mem_singleton x₀)]; exact one_pos)
  have h2 := (hmain (fun x => (f x : ℂ)) (Complex.continuous_ofReal.comp f.continuous)).tendsto_at φ
  have h3 : (fun T : ℝ => T⁻¹ • ∫ t in (0 : ℝ)..T, ((f (toAngle (φ + t • ν)) : ℝ) : ℂ))
      =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have h4 : ∫ t in (0 : ℝ)..T, ((f (toAngle (φ + t • ν)) : ℝ) : ℂ) = ∫ t in (0 : ℝ)..T, 0 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hT] at ht
      rw [hf0 (hdis t ht.1), Pi.zero_apply, Complex.ofReal_zero]
    rw [h4, intervalIntegral.integral_zero, smul_zero]
  have h5 := tendsto_nhds_unique (h2.congr' h3) tendsto_const_nhds
  have h6 : ∫ φ in angleBox n, ((f (toAngle φ) : ℝ) : ℂ) = 0 :=
    (smul_eq_zero.mp h5).resolve_left (inv_ne_zero (pow_pos Real.two_pi_pos n).ne')
  rw [integral_complex_ofReal] at h6
  exact h1.ne' (Complex.ofReal_eq_zero.mp h6)

end Weyl

end

section

open Set Filter Metric Matrix
open scoped Topology ContDiff

/-! ### The form pulled back by a map -/

section Pull

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The one-form `θ` pulled back by the map `c`: `(c*θ)_z(a) = θ_{c(z)}(c'(z)a)`. -/
noncomputable def pull (θ : Z → Z →L[ℝ] ℝ) (c : A → Z) (z : A) : A →L[ℝ] ℝ :=
  (θ (c z)).comp (fderiv ℝ c z)

theorem pull_apply (θ : Z → Z →L[ℝ] ℝ) (c : A → Z) (z a : A) :
    pull θ c z a = θ (c z) (fderiv ℝ c z a) := rfl

variable {θ : Z → Z →L[ℝ] ℝ} {P : Set Z} {c : A → Z} {O : Set A}

theorem contDiffOn_pull (hθ : ContDiffOn ℝ ∞ θ P) (hO : IsOpen O) (hc : ContDiffOn ℝ ∞ c O)
    (hcP : MapsTo c O P) : ContDiffOn ℝ ∞ (pull θ c) O :=
  (hθ.comp hc hcP).clm_comp (hc.fderiv_of_isOpen hO (by simp))

/-- The differential of the pulled back form is the pulled back differential. -/
theorem fderiv_pull (hP : IsOpen P) (hθ : ContDiffOn ℝ ∞ θ P) (hO : IsOpen O)
    (hc : ContDiffOn ℝ ∞ c O) (hcP : MapsTo c O P) {z : A} (hz : z ∈ O) (a b : A) :
    fderiv ℝ (pull θ c) z a b - fderiv ℝ (pull θ c) z b a =
      fderiv ℝ θ (c z) (fderiv ℝ c z a) (fderiv ℝ c z b) -
        fderiv ℝ θ (c z) (fderiv ℝ c z b) (fderiv ℝ c z a) := by
  have h1 : HasFDerivAt θ (fderiv ℝ θ (c z)) (c z) :=
    ((hθ.contDiffAt (hP.mem_nhds (hcP hz))).differentiableAt (by simp)).hasFDerivAt
  have hcz := hc.contDiffAt (hO.mem_nhds hz)
  have h2 : HasFDerivAt c (fderiv ℝ c z) z := (hcz.differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fderiv ℝ c) (fderiv ℝ (fderiv ℝ c) z) z :=
    ((hcz.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (fun y => θ (c y)) ((fderiv ℝ θ (c z)).comp (fderiv ℝ c z)) z :=
    HasFDerivAt.comp (g := θ) (f := c) z h1 h2
  have h5 := (h4.clm_comp h3).fderiv
  have key : ∀ a b, fderiv ℝ (pull θ c) z a b =
      θ (c z) (fderiv ℝ (fderiv ℝ c) z a b) +
        fderiv ℝ θ (c z) (fderiv ℝ c z a) (fderiv ℝ c z b) := fun a b =>
    congrArg (fun l : A →L[ℝ] A →L[ℝ] ℝ => l a b) h5
  have h6 : fderiv ℝ (fderiv ℝ c) z a b = fderiv ℝ (fderiv ℝ c) z b a :=
    hcz.isSymmSndFDerivAt (by simp) a b
  rw [key, key, h6]
  ring

end Pull

/-! ### The actions -/

section Actions

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {P : Set Z} {n : ℕ}
  {θ : Z → Z →L[ℝ] ℝ} {G : (Fin n → ℝ) → Z}

/-- The **actions** of a torus with the angles `φ` are the numbers `I_j = (2π)⁻¹ ∮ λ`, where the
integral is over a closed curve on which `φ_j` goes from `0` to `2π` and the other angles are
constant.

In Lean: `θ` is the one-form `λ`, the map `G` gives the point with the angles `φ`, and the curve
starts at the angles `φ`. By `actions_well_defined` the start plays no role.

Partial: Phase spaces that are not the image of one chart are left out. -/
@[book "def:larn-action"]
noncomputable def action (θ : Z → Z →L[ℝ] ℝ) (G : (Fin n → ℝ) → Z) (φ : Fin n → ℝ) (j : Fin n) :
    ℝ :=
  (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..2 * Real.pi,
    θ (G (φ + s • Pi.single j 1)) (deriv (fun r : ℝ => G (φ + r • Pi.single j 1)) s)

/-- The integral of `λ` over a curve on the torus is a difference of values of a primitive. -/
theorem integral_lift (hθ : ContinuousOn θ P) (hG : ContDiff ℝ ∞ G) (hGP : ∀ φ, G φ ∈ P)
    {h : (Fin n → ℝ) → ℝ} (hh : ∀ φ, HasFDerivAt h (pull θ G φ) φ) {χ χ' : ℝ → Fin n → ℝ}
    {a b : ℝ} (hχ : ∀ t ∈ uIcc a b, HasDerivAt χ (χ' t) t) (hc : ContinuousOn χ' (uIcc a b)) :
    ∫ t in a..b, θ (G (χ t)) (deriv (fun s => G (χ s)) t) = h (χ b) - h (χ a) := by
  have h1 : ∀ t ∈ uIcc a b, deriv (fun s => G (χ s)) t = fderiv ℝ G (χ t) (χ' t) := fun t ht =>
    (HasFDerivAt.comp_hasDerivAt t (l := G) (f := χ)
      ((hG.differentiable (by simp)).differentiableAt.hasFDerivAt) (hχ t ht)).deriv
  have h2 : ContinuousOn χ (uIcc a b) := fun t ht => (hχ t ht).continuousAt.continuousWithinAt
  have h3 : ContinuousOn (fun t => θ (G (χ t)) (fderiv ℝ G (χ t) (χ' t))) (uIcc a b) :=
    (hθ.comp (hG.continuous.comp_continuousOn h2) fun t _ => hGP (χ t)).clm_apply
      (((hG.continuous_fderiv (by simp)).comp_continuousOn h2).clm_apply hc)
  rw [intervalIntegral.integral_congr fun t ht =>
    congrArg (θ (G (χ t))) (h1 t ht)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => HasFDerivAt.comp_hasDerivAt t (l := h) (f := χ) (hh (χ t)) (hχ t ht))
    h3.intervalIntegrable

/-- If `λ` is closed on the torus, a closed curve on which `φ_j` grows by `2πm_j` has
`∮ λ = 2π ∑ m_j I_j`. -/
theorem integral_closed (hP : IsOpen P) (hθ : ContDiffOn ℝ ∞ θ P) (hG : ContDiff ℝ ∞ G)
    (hGP : ∀ φ, G φ ∈ P)
    (hper : ∀ φ (m : Fin n → ℤ), G (φ + (2 * Real.pi) • fun j => (m j : ℝ)) = G φ)
    (h0 : ∀ φ a b, fderiv ℝ θ (G φ) (fderiv ℝ G φ a) (fderiv ℝ G φ b) =
      fderiv ℝ θ (G φ) (fderiv ℝ G φ b) (fderiv ℝ G φ a))
    (φ : Fin n → ℝ) {χ χ' : ℝ → Fin n → ℝ} {a b : ℝ} (m : Fin n → ℤ)
    (hχ : ∀ t ∈ uIcc a b, HasDerivAt χ (χ' t) t) (hc : ContinuousOn χ' (uIcc a b))
    (hm : χ b = χ a + (2 * Real.pi) • fun j => (m j : ℝ)) :
    ∫ t in a..b, θ (G (χ t)) (deriv (fun s => G (χ s)) t) =
      2 * Real.pi * ∑ j, (m j : ℝ) * action θ G φ j := by
  have hmaps : MapsTo G univ P := fun φ _ => hGP φ
  have hs := contDiffOn_pull hθ isOpen_univ hG.contDiffOn hmaps
  obtain ⟨h, hh'⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (hs.differentiableOn (by simp)) fun φ _ x y => by
      have h1 := fderiv_pull hP hθ isOpen_univ hG.contDiffOn hmaps (mem_univ φ) x y
      rw [h0 φ x y, sub_self] at h1
      exact sub_eq_zero.mp h1
  have hh : ∀ φ, HasFDerivAt h (pull θ G φ) φ := fun φ => hh' φ (mem_univ φ)
  -- the growth of the primitive over a period
  have hpull : ∀ φ (m : Fin n → ℤ),
      pull θ G (φ + (2 * Real.pi) • fun j => (m j : ℝ)) = pull θ G φ := by
    intro φ m
    have h1 : fderiv ℝ G (φ + (2 * Real.pi) • fun j => (m j : ℝ)) = fderiv ℝ G φ := by
      rw [← fderiv_comp_add_right]
      exact congrArg (fun f => fderiv ℝ f φ) (funext fun ψ => hper ψ m)
    rw [pull, pull, h1, hper]
  have hgrow : ∀ (m : Fin n → ℤ) φ, h (φ + (2 * Real.pi) • fun j => (m j : ℝ)) - h φ =
      h ((2 * Real.pi) • fun j => (m j : ℝ)) - h 0 := by
    intro m φ
    have h1 : ∀ ψ, HasFDerivAt (fun ψ => h (ψ + (2 * Real.pi) • fun j => (m j : ℝ)) - h ψ)
        (0 : (Fin n → ℝ) →L[ℝ] ℝ) ψ := fun ψ => by
      have h2 := ((hasFDerivAt_comp_add_right ((2 * Real.pi) • fun j => (m j : ℝ))).mpr
        (hh (ψ + (2 * Real.pi) • fun j => (m j : ℝ)))).sub (hh ψ)
      rw [hpull, sub_self] at h2
      exact h2
    have h3 := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun ψ => (h1 ψ).differentiableAt)
      (fun ψ => (h1 ψ).fderiv) φ 0
    rw [zero_add] at h3
    exact h3
  let κ : (Fin n → ℤ) →+ ℝ :=
    { toFun := fun m => h ((2 * Real.pi) • fun j => (m j : ℝ)) - h 0
      map_zero' := by
        have h1 : ((2 * Real.pi) • fun j => (((0 : Fin n → ℤ) j : ℤ) : ℝ)) = 0 :=
          funext fun j => by simp
        rw [h1, sub_self]
      map_add' := fun m m' => by
        have h1 : ((2 * Real.pi) • fun j => (((m + m') j : ℤ) : ℝ)) =
            ((2 * Real.pi) • fun j => (m j : ℝ)) + (2 * Real.pi) • fun j => (m' j : ℝ) :=
          funext fun j => by simp [mul_add]
        have h2 := hgrow m' ((2 * Real.pi) • fun j => (m j : ℝ))
        rw [h1]
        linarith }
  have hκ : ∀ (m : Fin n → ℤ) φ, h (φ + (2 * Real.pi) • fun j => (m j : ℝ)) - h φ = κ m := hgrow
  -- the actions
  have hact : ∀ j, 2 * Real.pi * action θ G φ j = κ (Pi.single j 1) := by
    intro j
    have h1 : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s : ℝ => φ + s • (Pi.single j 1 : Fin n → ℝ)) (Pi.single j 1) t :=
      fun t _ => by
        have h2 := ((hasDerivAt_id t).smul_const (Pi.single j 1 : Fin n → ℝ)).const_add φ
        rw [one_smul] at h2
        exact h2
    have h2 := integral_lift hθ.continuousOn hG hGP hh h1 continuousOn_const
    have h3 : (fun i => (((Pi.single j 1 : Fin n → ℤ) i : ℤ) : ℝ)) = Pi.single j 1 := by
      funext i
      rcases eq_or_ne i j with rfl | hij
      · rw [Pi.single_eq_same, Pi.single_eq_same, Int.cast_one]
      · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, Int.cast_zero]
    have h4 := hκ (Pi.single j 1) φ
    rw [h3] at h4
    rw [action, h2, zero_smul, add_zero, h4, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  have hsum : κ m = ∑ j, (m j : ℝ) * κ (Pi.single j 1) := by
    have h1 : m = ∑ j, m j • (Pi.single j 1 : Fin n → ℤ) := pi_eq_sum_univ' m
    have h2 := congrArg κ h1
    rw [map_sum] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, zsmul_eq_mul]
  rw [integral_lift hθ.continuousOn hG hGP hh hχ hc, hm, hκ, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hact]
  ring

variable {σ : SymplecticForm P} {H : Z → ℝ} {F : Fin n → Z → ℝ} {f : Fin n → ℝ} {T : Set Z}

/-- The map `φ ↦ Ψ(φ)` has the periods `2πm` with `m ∈ ℤⁿ`. -/
theorem toAngle_add_period (φ : Fin n → ℝ) (m : Fin n → ℤ) :
    toAngle (φ + (2 * Real.pi) • fun j => (m j : ℝ)) = toAngle φ :=
  toAngle_eq_iff.mpr ⟨m, by rw [add_sub_cancel_left]; rfl⟩

variable [FiniteDimensional ℝ Z]

/-- The actions of a compact regular component `T` with angles `φ`, where `σ = -dλ`:

1. The number `I_j` does not depend on the constant values of the other angles. A closed curve on
   `T` on which each `φ_j` grows by `2πm_j`, with `m_j ∈ ℤ`, has `∮ λ = 2π ∑ m_j I_j`.
2. If the angles are changed to `φ' = Aφ + c` with `A ∈ GLₙ(ℤ)`, then the actions change to
   `I' = (A⁻¹)ᵀI`.

In Lean: `θ` is the one-form `λ`, and the angles are given by the map `Ψ` of `IsAngleChart`. The
closed curve is `t ↦ Ψ(χ(t))`, where the angles `χ(t)` are a function with a continuous derivative.
The compactness of `T` is not used, because a set with angles is compact.

Partial: Phase spaces that are not the image of one chart are left out. -/
@[book "prop:larn-action-well-defined"]
theorem actions_well_defined (h : InInvolution σ H F) (hdim : Module.finrank ℝ Z = 2 * n)
    (hT : IsRegularComponent P F f T) (hθ : ContDiffOn ℝ ∞ θ P)
    (hσ : ∀ z ∈ P, ∀ a b, σ.form z a b = -(fderiv ℝ θ z a b - fderiv ℝ θ z b a))
    {Ψ : (Fin n → Real.Angle) ≃ₜ T} {ν : Fin n → ℝ} (hΨ : IsAngleChart σ H T Ψ ν) :
    (∀ φ φ' : Fin n → ℝ,
      action θ (fun φ => (Ψ (toAngle φ) : Z)) φ = action θ (fun φ => (Ψ (toAngle φ) : Z)) φ') ∧
    (∀ (φ : Fin n → ℝ) (χ χ' : ℝ → Fin n → ℝ) (a b : ℝ) (m : Fin n → ℤ),
      (∀ t ∈ uIcc a b, HasDerivAt χ (χ' t) t) → ContinuousOn χ' (uIcc a b) →
      (χ b = χ a + (2 * Real.pi) • fun j => (m j : ℝ)) →
      ∫ t in a..b, θ (Ψ (toAngle (χ t))) (deriv (fun s => (Ψ (toAngle (χ s)) : Z)) t) =
        2 * Real.pi * ∑ j, (m j : ℝ) * action θ (fun φ => (Ψ (toAngle φ) : Z)) φ j) ∧
    ∀ (Ψ' : (Fin n → Real.Angle) ≃ₜ T) (A : GL (Fin n) ℤ) (c : Fin n → ℝ),
      (∀ φ, Ψ' (toAngle (A.val.map (Int.cast : ℤ → ℝ) *ᵥ φ + c)) = Ψ (toAngle φ)) →
      ∀ φ φ' : Fin n → ℝ, action θ (fun φ => (Ψ' (toAngle φ) : Z)) φ' =
        ((A⁻¹).val.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ action θ (fun φ => (Ψ (toAngle φ) : Z)) φ := by
  have hGP : ∀ φ : Fin n → ℝ, (Ψ (toAngle φ) : Z) ∈ T := fun φ => (Ψ (toAngle φ)).2
  have hTP : ∀ z ∈ T, z ∈ P := fun z hz => (hT.mem_regularSet hz).1
  have hker : ∀ φ a, fderiv ℝ (fun φ => (Ψ (toAngle φ) : Z)) φ a ∈ kerF F (Ψ (toAngle φ)) := by
    intro φ a
    refine mem_kerF.mpr fun i => ?_
    have h1 : HasFDerivAt (F i) (fderiv ℝ (F i) (Ψ (toAngle φ) : Z)) (Ψ (toAngle φ) : Z) :=
      (((h.smooth i).contDiffAt (σ.isOpen.mem_nhds (hTP _ (hGP φ)))).differentiableAt
        (by simp)).hasFDerivAt
    have h2 := HasFDerivAt.comp (g := F i) (f := fun φ => (Ψ (toAngle φ) : Z)) φ h1
      (hΨ.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h3 : (F i ∘ fun φ => (Ψ (toAngle φ) : Z)) = fun _ => f i := funext fun ψ =>
      (hT.subset (hGP ψ)).2 i
    rw [h3] at h2
    exact congrArg (fun l : (Fin n → ℝ) →L[ℝ] ℝ => l a) (h2.unique (hasFDerivAt_const (f i) φ))
  have h0 : ∀ φ a b, fderiv ℝ θ (Ψ (toAngle φ) : Z)
      (fderiv ℝ (fun φ => (Ψ (toAngle φ) : Z)) φ a) (fderiv ℝ (fun φ => (Ψ (toAngle φ) : Z)) φ b) =
      fderiv ℝ θ (Ψ (toAngle φ) : Z) (fderiv ℝ (fun φ => (Ψ (toAngle φ) : Z)) φ b)
        (fderiv ℝ (fun φ => (Ψ (toAngle φ) : Z)) φ a) := by
    intro φ a b
    have h1 := (((h.lagrangian hdim).1 f T hT _ (hGP φ)).1 _ (hker φ a)) _ (hker φ b)
    rw [hσ _ (hTP _ (hGP φ)), neg_eq_zero, sub_eq_zero] at h1
    exact h1
  have hper : ∀ φ (m : Fin n → ℤ),
      (Ψ (toAngle (φ + (2 * Real.pi) • fun j => (m j : ℝ))) : Z) = Ψ (toAngle φ) := fun φ m => by
    rw [toAngle_add_period]
  have key : ∀ (φ : Fin n → ℝ) (χ χ' : ℝ → Fin n → ℝ) (a b : ℝ) (m : Fin n → ℤ),
      (∀ t ∈ uIcc a b, HasDerivAt χ (χ' t) t) → ContinuousOn χ' (uIcc a b) →
      (χ b = χ a + (2 * Real.pi) • fun j => (m j : ℝ)) →
      ∫ t in a..b, θ (Ψ (toAngle (χ t))) (deriv (fun s => (Ψ (toAngle (χ s)) : Z)) t) =
        2 * Real.pi * ∑ j, (m j : ℝ) * action θ (fun φ => (Ψ (toAngle φ) : Z)) φ j :=
    fun φ χ χ' a b m hχ hc hm => integral_closed σ.isOpen hθ hΨ.smooth
      (fun φ => hTP _ (hGP φ)) hper h0 φ m hχ hc hm
  have hline : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (d φ : Fin n → ℝ) (j : Fin n) (t : ℝ),
      HasDerivAt (fun s : ℝ => M *ᵥ (φ + s • Pi.single j 1) + d) (M *ᵥ Pi.single j 1) t := by
    intro M d φ j t
    have h1 := (((hasDerivAt_id t).smul_const (M *ᵥ Pi.single j 1)).const_add (M *ᵥ φ)).add_const d
    rw [one_smul] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change M *ᵥ (φ + s • Pi.single j 1) + d = M *ᵥ φ + s • (M *ᵥ Pi.single j 1) + d
    rw [mulVec_add, mulVec_smul]
  have hsingle : ∀ j : Fin n, (fun i => (((Pi.single j 1 : Fin n → ℤ) i : ℤ) : ℝ)) =
      Pi.single j 1 := by
    intro j
    funext i
    rcases eq_or_ne i j with rfl | hij
    · rw [Pi.single_eq_same, Pi.single_eq_same, Int.cast_one]
    · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, Int.cast_zero]
  refine ⟨fun φ φ' => funext fun j => ?_, key, fun Ψ' A c hΨ' φ φ' => funext fun j => ?_⟩
  · have h1 : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s : ℝ => φ + s • (Pi.single j 1 : Fin n → ℝ)) (Pi.single j 1) t :=
      fun t _ => by
        have h2 := ((hasDerivAt_id t).smul_const (Pi.single j 1 : Fin n → ℝ)).const_add φ
        rw [one_smul] at h2
        exact h2
    have h2 := key φ' _ _ 0 (2 * Real.pi) (Pi.single j 1) h1 continuousOn_const (by
      rw [hsingle, zero_smul, add_zero])
    rw [Finset.sum_eq_single j (fun i _ hij => by
      rw [Pi.single_eq_of_ne hij, Int.cast_zero, zero_mul]) fun hj =>
        absurd (Finset.mem_univ j) hj, Pi.single_eq_same, Int.cast_one, one_mul] at h2
    rw [action, h2, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
  · -- the curve on which `φ'_j` grows has the angles `A⁻¹(φ' + s e_j - c)`
    have hinv : A.val.map (Int.cast : ℤ → ℝ) * (A⁻¹).val.map (Int.cast : ℤ → ℝ) = 1 := by
      have h1 := Matrix.map_mul (L := A.val) (M := (A⁻¹).val) (f := Int.castRingHom ℝ)
      have h2 : A.val * (A⁻¹).val = 1 := A.mul_inv
      rw [h2, Matrix.map_one _ (map_zero _) (map_one _)] at h1
      exact h1.symm
    have h1 : ∀ s : ℝ, (Ψ' (toAngle (φ' + s • Pi.single j 1)) : Z) =
        Ψ (toAngle ((A⁻¹).val.map (Int.cast : ℤ → ℝ) *ᵥ (φ' + s • Pi.single j 1) +
          -((A⁻¹).val.map (Int.cast : ℤ → ℝ) *ᵥ c))) := by
      intro s
      rw [← hΨ', mulVec_add, mulVec_neg, mulVec_mulVec, mulVec_mulVec, hinv, one_mulVec,
        one_mulVec, neg_add_cancel_right]
    have h2 := key φ _ _ 0 (2 * Real.pi) (fun i => (A⁻¹).val i j)
      (fun t _ => hline ((A⁻¹).val.map (Int.cast : ℤ → ℝ))
        (-((A⁻¹).val.map (Int.cast : ℤ → ℝ) *ᵥ c)) φ' j t) continuousOn_const (by
        rw [zero_smul, add_zero, mulVec_add, mulVec_smul, mulVec_single_one, add_right_comm]
        rfl)
    rw [action]
    simp only [h1]
    rw [h2, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
    rfl

end Actions

/-! ### Period and action -/

section Period

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {P : Set Z}
  {σ : SymplecticForm P} {θ : Z → Z →L[ℝ] ℝ} {H : Z → ℝ}

/-- The derivative of an integral over a fixed interval with a parameter. -/
theorem hasDerivAt_integral_param {f f' : ℝ → ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) {a b x : ℝ}
    (hx : x ∈ J) (hd : ∀ y ∈ J, ∀ u ∈ uIcc a b, HasDerivAt (fun s => f s u) (f' y u) y)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (J ×ˢ uIcc a b))
    (hf' : ContinuousOn (fun p : ℝ × ℝ => f' p.1 p.2) (J ×ˢ uIcc a b)) :
    HasDerivAt (fun y => ∫ u in a..b, f y u) (∫ u in a..b, f' x u) x := by
  have h0 : ∀ y ∈ J, ∀ u ∈ uIcc a b,
      fderiv ℝ (fun s => f s u) y = f' y u • (1 : ℝ →L[ℝ] ℝ) := fun y hy u hu =>
    ContinuousLinearMap.ext_ring (by
      change deriv (fun s => f s u) y = f' y u * 1
      rw [(hd y hy u hu).deriv, mul_one])
  have hg : ContinuousOn (fun p : ℝ × ℝ => f' p.1 p.2 • (1 : ℝ →L[ℝ] ℝ)) (J ×ˢ uIcc a b) :=
    hf'.smul (continuousOn_const (c := (1 : ℝ →L[ℝ] ℝ)))
  have h1 := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ)
    (μ := MeasureTheory.volume) (f := f) (hJ.mem_nhds hx) (a := a) (b := b) hf
    (fun u hu y hy => (hd y hy u hu).differentiableAt.differentiableWithinAt)
    (hg.congr fun p hp => h0 p.1 hp.1 p.2 hp.2)
  refine h1.hasDerivAt.congr_deriv ?_
  have h2 : ContinuousOn (fun u => f' x u) (uIcc a b) :=
    hf'.comp (continuousOn_const.prodMk continuousOn_id) fun u hu => ⟨hx, hu⟩
  have h3 : ContinuousOn (fun u => f' x u • (1 : ℝ →L[ℝ] ℝ)) (uIcc a b) :=
    h2.smul (continuousOn_const (c := (1 : ℝ →L[ℝ] ℝ)))
  have h4 : ∫ u in a..b, fderiv ℝ (fun s => f s u) x =
      ∫ u in a..b, f' x u • (1 : ℝ →L[ℝ] ℝ) :=
    intervalIntegral.integral_congr fun u hu => h0 x hx u hu
  rw [h4, ContinuousLinearMap.intervalIntegral_apply h3.intervalIntegrable]
  exact intervalIntegral.integral_congr fun u _ => mul_one (f' x u)

theorem hasDerivAt_apply_snd {s : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {D : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {u y : ℝ}
    (hs : HasFDerivAt s D (u, y)) (v : ℝ × ℝ) :
    HasDerivAt (fun y' => s (u, y') v) (D (0, 1) v) y := by
  have h1 := HasFDerivAt.comp_hasDerivAt y (l := s) (f := fun y' : ℝ => (u, y')) hs
    ((hasDerivAt_const y u).prodMk (hasDerivAt_id y))
  have h2 := h1.clm_apply (hasDerivAt_const y v)
  rw [map_zero, add_zero] at h2
  exact h2

/-- The derivative of the integral of `s_{(u, E)}(1, 0)` over `[0, 1]` in the parameter `E`. -/
theorem hasDerivAt_integral_pull {J : Set ℝ} (hJ : IsOpen J) {s : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hs : ContDiffOn ℝ ∞ s (univ ×ˢ J)) {E : ℝ} (hEJ : E ∈ J) :
    HasDerivAt (fun E' => ∫ u in (0 : ℝ)..1, s (u, E') (1, 0))
      (∫ u in (0 : ℝ)..1, fderiv ℝ s (u, E) (0, 1) (1, 0)) E := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ J) := isOpen_univ.prod hJ
  have hds : ∀ E' ∈ J, ∀ u ∈ uIcc (0 : ℝ) 1,
      HasFDerivAt s (fderiv ℝ s (u, E')) (u, E') := fun E' hE' u _ =>
    ((hs.contDiffAt (hO.mem_nhds ⟨mem_univ u, hE'⟩)).differentiableAt (by simp)).hasFDerivAt
  have hswap : MapsTo (fun p : ℝ × ℝ => (p.2, p.1)) (J ×ˢ uIcc (0 : ℝ) 1) (univ ×ˢ J) :=
    fun p hp => ⟨mem_univ _, hp.1⟩
  have hsw : ContinuousOn (fun p : ℝ × ℝ => (p.2, p.1)) (J ×ˢ uIcc (0 : ℝ) 1) :=
    (continuous_snd.prodMk continuous_fst).continuousOn
  have h1 : ContinuousOn (fun p : ℝ × ℝ => s (p.2, p.1)) (J ×ˢ uIcc (0 : ℝ) 1) :=
    hs.continuousOn.comp hsw hswap
  have h2 : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ s (p.2, p.1)) (J ×ˢ uIcc (0 : ℝ) 1) :=
    (hs.continuousOn_fderiv_of_isOpen hO (by simp)).comp hsw hswap
  exact hasDerivAt_integral_param (f := fun E' u => s (u, E') (1, 0))
    (f' := fun E' u => fderiv ℝ s (u, E') (0, 1) (1, 0)) hJ hEJ
    (fun E' hE' u hu => hasDerivAt_apply_snd (hds E' hE' u hu) (1, 0))
    (h1.clm_apply continuousOn_const)
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

/-- The integral of the mixed derivative over a closed curve: the boundary terms cancel. -/
theorem integral_mixed_eq {J : Set ℝ} (hJ : IsOpen J) {s : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hs : ContDiffOn ℝ ∞ s (univ ×ˢ J)) {E T : ℝ} (hEJ : E ∈ J)
    (h8 : ∀ u : ℝ, fderiv ℝ s (u, E) (0, 1) (1, 0) = fderiv ℝ s (u, E) (1, 0) (0, 1) + T)
    (h9 : s (1, E) (0, 1) = s (0, E) (0, 1)) :
    ∫ u in (0 : ℝ)..1, fderiv ℝ s (u, E) (0, 1) (1, 0) = T := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ J) := isOpen_univ.prod hJ
  have hds : ∀ p ∈ (univ : Set ℝ) ×ˢ J, HasFDerivAt s (fderiv ℝ s p) p :=
    fun p hp => ((hs.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hmem : ∀ (u : ℝ), ∀ E' ∈ J, ((u, E') : ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ J := fun u E' h =>
    ⟨mem_univ u, h⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ s p) (univ ×ˢ J) :=
    hs.continuousOn_fderiv_of_isOpen hO (by simp)
  have h5 : Continuous fun u : ℝ => fderiv ℝ s (u, E) :=
    hcont.comp_continuous (continuous_id.prodMk continuous_const) fun u => hmem u E hEJ
  have h6 : Continuous fun u : ℝ => fderiv ℝ s (u, E) (1, 0) (0, 1) :=
    (h5.clm_apply continuous_const).clm_apply continuous_const
  have h7 : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y => s (y, E) (0, 1))
      (fderiv ℝ s (u, E) (1, 0) (0, 1)) u := by
    intro u _
    have h1 := HasFDerivAt.comp_hasDerivAt u (l := s) (f := fun y : ℝ => (y, E))
      (hds _ (hmem u E hEJ)) ((hasDerivAt_id u).prodMk (hasDerivAt_const u E))
    have h2 := h1.clm_apply (hasDerivAt_const u ((0, 1) : ℝ × ℝ))
    rw [map_zero, add_zero] at h2
    exact h2
  simp only [h8]
  rw [intervalIntegral.integral_add (h6.intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt h7 (h6.intervalIntegrable 0 1), h9, sub_self,
    zero_add, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Let the level sets `H = E` be closed curves for each `E` in an open interval, in a smooth
family. Let `I(E)` be the action, with the curve oriented along the motion. Then the period is
`T(E) = 2π dI/dE (E)`.

In Lean: `x(t, E)` is the motion on the closed curve `H = E`, a smooth function of `t` and `E`, and
the period `T(E)` is a smooth function of `E`. The form is `σ = -dλ`, with `θ = λ`. It is not used
that the dimension is `2`.

Partial: Phase spaces that are not the image of one chart are left out. -/
@[book "cor:larn-period"]
theorem period_eq_deriv_action (hθ : ContDiffOn ℝ ∞ θ P)
    (hσ : ∀ z ∈ P, ∀ a b, σ.form z a b = -(fderiv ℝ θ z a b - fderiv ℝ θ z b a))
    (hH : ContDiffOn ℝ ∞ H P) {J : Set ℝ} (hJ : IsOpen J) {x : ℝ × ℝ → Z} {T : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x (univ ×ˢ J)) (hT : ContDiffOn ℝ ∞ T J)
    (hm : ∀ E ∈ J, σ.IsMotion (fun p => H p.2) univ fun t => x (t, E))
    (hE : ∀ E ∈ J, ∀ t, H (x (t, E)) = E) (hper : ∀ E ∈ J, ∀ t, x (t + T E, E) = x (t, E))
    {E : ℝ} (hEJ : E ∈ J) :
    HasDerivAt (fun E => (2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..T E, θ (x (t, E)) (deriv (fun s => x (s, E)) t)) ((2 * Real.pi)⁻¹ * T E) E ∧
    T E = 2 * Real.pi * deriv (fun E => (2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..T E, θ (x (t, E)) (deriv (fun s => x (s, E)) t)) E := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ J) := isOpen_univ.prod hJ
  -- the family with the parameter `u = t/T(E)`
  let c : ℝ × ℝ → Z := fun p => x (p.1 * T p.2, p.2)
  have hc : ContDiffOn ℝ ∞ c (univ ×ˢ J) :=
    hx.comp ((contDiffOn_fst.mul (hT.comp contDiffOn_snd mapsTo_snd_prod)).prodMk contDiffOn_snd)
      fun p hp => ⟨mem_univ _, hp.2⟩
  have hcP : MapsTo c (univ ×ˢ J) P := fun p hp => (hm p.2 hp.2 _ (mem_univ _)).1
  have hdc : ∀ p ∈ (univ : Set ℝ) ×ˢ J, HasFDerivAt c (fderiv ℝ c p) p := fun p hp =>
    ((hc.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hmem : ∀ (u : ℝ), ∀ E' ∈ J, ((u, E') : ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ J := fun u E' h =>
    ⟨mem_univ u, h⟩
  have hu : ∀ (u : ℝ), ∀ E' ∈ J, fderiv ℝ c (u, E') (1, 0) = T E' • σ.field H (c (u, E')) := by
    intro u E' hE'
    have h1 := HasFDerivAt.comp_hasDerivAt u (l := c) (f := fun s : ℝ => (s, E'))
      (hdc _ (hmem u E' hE')) ((hasDerivAt_id u).prodMk (hasDerivAt_const u E'))
    have h2 := HasDerivAt.scomp (g₁ := fun t => x (t, E')) (h := fun s : ℝ => s * T E') u
      (hm E' hE' (u * T E') (mem_univ _)).2 (((hasDerivAt_id u).mul_const (T E')))
    rw [one_mul] at h2
    exact h1.unique h2
  have hv : ∀ (u : ℝ), ∀ E' ∈ J,
      fderiv ℝ H (c (u, E')) (fderiv ℝ c (u, E') (0, 1)) = 1 := by
    intro u E' hE'
    have h1 := HasFDerivAt.comp_hasDerivAt E' (l := c) (f := fun s : ℝ => (u, s))
      (hdc _ (hmem u E' hE')) ((hasDerivAt_const E' u).prodMk (hasDerivAt_id E'))
    have h2 : HasFDerivAt H (fderiv ℝ H (c (u, E'))) (c (u, E')) :=
      ((hH.contDiffAt (σ.isOpen.mem_nhds (hcP (hmem u E' hE')))).differentiableAt
        (by simp)).hasFDerivAt
    have h3 := HasFDerivAt.comp_hasDerivAt E' (l := H) (f := fun s : ℝ => c (u, s)) h2 h1
    refine h3.unique ((hasDerivAt_id E').congr_of_eventuallyEq ?_)
    exact eventuallyEq_of_mem (hJ.mem_nhds hE') fun s hs => hE s hs _
  have hs := contDiffOn_pull hθ hO hc hcP
  -- the two mixed derivatives
  have hmix : ∀ (u : ℝ), ∀ E' ∈ J, fderiv ℝ (pull θ c) (u, E') (0, 1) (1, 0) =
      fderiv ℝ (pull θ c) (u, E') (1, 0) (0, 1) + T E' := by
    intro u E' hE'
    have h1 := fderiv_pull σ.isOpen hθ hO hc hcP (hmem u E' hE') (1, 0) (0, 1)
    have h2 := hσ _ (hcP (hmem u E' hE')) (fderiv ℝ c (u, E') (1, 0)) (fderiv ℝ c (u, E') (0, 1))
    rw [hu u E' hE', map_smul, smul_apply, σ.form_field (hcP (hmem u E' hE')), hv u E' hE',
      smul_eq_mul, mul_one, ← hu u E' hE'] at h2
    linarith
  have hleib := hasDerivAt_integral_pull hJ hs hEJ
  -- the boundary terms cancel
  have hbd : ∫ u in (0 : ℝ)..1, fderiv ℝ (pull θ c) (u, E) (0, 1) (1, 0) = T E := by
    have h9 : ∀ E' ∈ J, c (1, E') = c (0, E') := fun E' hE' => by
      change x (1 * T E', E') = x (0 * T E', E')
      rw [one_mul, zero_mul]
      have h10 := hper E' hE' 0
      rwa [zero_add] at h10
    have h11 : fderiv ℝ c (1, E) (0, 1) = fderiv ℝ c (0, E) (0, 1) := by
      have h12 : ∀ u : ℝ, HasDerivAt (fun s => c (u, s)) (fderiv ℝ c (u, E) (0, 1)) E := fun u =>
        HasFDerivAt.comp_hasDerivAt E (l := c) (f := fun s : ℝ => (u, s))
          (hdc _ (hmem u E hEJ)) ((hasDerivAt_const E u).prodMk (hasDerivAt_id E))
      exact (h12 1).unique ((h12 0).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hJ.mem_nhds hEJ) h9))
    refine integral_mixed_eq hJ hs hEJ (fun u => hmix u E hEJ) ?_
    rw [pull_apply, pull_apply, h9 E hEJ, h11]
  rw [hbd] at hleib
  -- the change of the variable
  have hsub : ∀ E' ∈ J, ∫ t in (0 : ℝ)..T E', θ (x (t, E')) (deriv (fun s => x (s, E')) t) =
      ∫ u in (0 : ℝ)..1, pull θ c (u, E') (1, 0) := by
    intro E' hE'
    have h1 := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
      (fun t => θ (x (t, E')) (deriv (fun s => x (s, E')) t)) (T E')
    rw [zero_mul, one_mul] at h1
    rw [← h1, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    change T E' • θ (x (u * T E', E')) (deriv (fun s => x (s, E')) (u * T E')) =
      pull θ c (u, E') (1, 0)
    rw [(hm E' hE' (u * T E') (mem_univ _)).2.deriv, pull_apply, hu u E' hE', map_smul]
  have hfin : HasDerivAt (fun E => (2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..T E, θ (x (t, E)) (deriv (fun s => x (s, E)) t))
      ((2 * Real.pi)⁻¹ * T E) E :=
    (hleib.congr_of_eventuallyEq (eventuallyEq_of_mem (hJ.mem_nhds hEJ) hsub)).const_mul _
  refine ⟨hfin, ?_⟩
  rw [hfin.deriv, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

end Period

end

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

/-! ### Action-angle variables -/

section ActionAngle

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {P : Set Z} {n : ℕ}

/-- **The frequency map** `ν(I) = ∂E/∂I` of a system with the energy `E(I)` in action-angle
variables. -/
@[book "def:larn-frequency-map"]
noncomputable def frequencyMap (E : Vec n → ℝ) (I : Vec n) : Vec n :=
  (InnerProductSpace.toDual ℝ (Vec n)).symm (fderiv ℝ E I)

theorem inner_frequencyMap (E : Vec n → ℝ) (I a : Vec n) :
    inner ℝ (frequencyMap E I) a = fderiv ℝ E I a :=
  InnerProductSpace.toDual_symm_apply

/-- The system with the energy `E(I)` is nondegenerate on `D` if the determinant of `∂ν/∂I`, the
matrix of the second derivatives of `E`, is not zero at each point of `D`. -/
@[book "def:larn-frequency-map"]
def IsNondegenerate (E : Vec n → ℝ) (D : Set (Vec n)) : Prop :=
  ∀ I ∈ D, (fderiv ℝ (frequencyMap E) I).det ≠ 0

/-- **Action-angle variables** `(φ, I)` near a torus `T`: coordinates with angles `φ_j` modulo
`2π` in which `σ = ∑ dφ_j ∧ dI_j`, the actions `I` are a function of the integrals `F`, and `H` is
a function `E(I)` of `I`.

In Lean: `Φ(φ, I)` is the point with the coordinates `(φ, I)`. The map `Φ` is smooth on `ℝⁿ × D`,
and it has the same value at two points if and only if these have the same `I` and their angles
differ by multiples of `2π`. The set `W` of the book is the image of `Φ`, and `T` is the part of
`W` with `I = I⁰`.

Partial: Phase spaces that are not the image of one chart are left out. -/
@[book "def:larn-action-angle"]
structure IsActionAngle (σ : SymplecticForm P) (H : Z → ℝ) (F : Fin n → Z → ℝ) (T : Set Z)
    (D : Set (Vec n)) (Φ : Vec n × Vec n → Z) (E : Vec n → ℝ) : Prop where
  isOpen : IsOpen D
  isOpen_image : IsOpen (Φ '' (univ ×ˢ D))
  mapsTo : MapsTo Φ (univ ×ˢ D) P
  smooth : ContDiffOn ℝ ∞ Φ (univ ×ˢ D)
  eq_iff : ∀ z ∈ (univ : Set (Vec n)) ×ˢ D, ∀ w ∈ (univ : Set (Vec n)) ×ˢ D,
    Φ z = Φ w ↔ z.2 = w.2 ∧ ∃ m : Fin n → ℤ, ∀ j, z.1 j = w.1 j + 2 * Real.pi * m j
  pull : ∀ z ∈ (univ : Set (Vec n)) ×ˢ D, ∀ a b,
    σ.form (Φ z) (fderiv ℝ Φ z a) (fderiv ℝ Φ z b) = euclidForm n a b
  actions : ∃ k : (Fin n → ℝ) → Vec n, ∀ z ∈ (univ : Set (Vec n)) ×ˢ D,
    k (fun i => F i (Φ z)) = z.2
  smooth_energy : ContDiffOn ℝ ∞ E D
  energy : ∀ z ∈ (univ : Set (Vec n)) ×ˢ D, H (Φ z) = E z.2
  torus : ∃ I₀ ∈ D, T = Φ '' (univ ×ˢ {I₀})

variable {σ : SymplecticForm P} {H : Z → ℝ} {F : Fin n → Z → ℝ} {T : Set Z} {D : Set (Vec n)}
  {Φ : Vec n × Vec n → Z} {E : Vec n → ℝ}

/-- The form `∑ dφ_j ∧ dI_j` is nondegenerate. -/
theorem euclidForm_nondeg {a : Vec n × Vec n} (h : ∀ b, euclidForm n a b = 0) : a = 0 := by
  have h1 := h (0, a.1)
  have h2 := h (a.2, 0)
  rw [euclidForm_apply, inner_zero_right, sub_zero] at h1
  rw [euclidForm_apply, inner_zero_right, zero_sub, neg_eq_zero] at h2
  exact Prod.ext (inner_self_eq_zero.mp h1) (inner_self_eq_zero.mp h2)

namespace IsActionAngle

theorem hasFDerivAt (h : IsActionAngle σ H F T D Φ E) {z : Vec n × Vec n}
    (hz : z ∈ (univ : Set (Vec n)) ×ˢ D) : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
  ((h.smooth.contDiffAt ((isOpen_univ.prod h.isOpen).mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt

/-- The coordinates have independent partial derivatives. -/
theorem eq_zero (h : IsActionAngle σ H F T D Φ E) {z : Vec n × Vec n}
    (hz : z ∈ (univ : Set (Vec n)) ×ˢ D) {a : Vec n × Vec n} (ha : fderiv ℝ Φ z a = 0) : a = 0 :=
  euclidForm_nondeg fun b => by
    rw [← h.pull z hz, ha, map_zero, zero_apply]

variable [FiniteDimensional ℝ Z]

/-- In action-angle variables the motions are `I = const`, `φ(t) = φ(0) + tν(I)`, where `ν` is the
frequency map. -/
theorem isMotion (h : IsActionAngle σ H F T D Φ E) (hdim : Module.finrank ℝ Z = 2 * n)
    (hH : ContDiffOn ℝ ∞ H P) (φ : Vec n) {I : Vec n} (hI : I ∈ D) :
    σ.IsMotion (fun p => H p.2) univ fun t : ℝ => Φ (φ + t • frequencyMap E I, I) := by
  intro t _
  have hz : ((φ + t • frequencyMap E I, I) : Vec n × Vec n) ∈ (univ : Set (Vec n)) ×ˢ D :=
    ⟨mem_univ _, hI⟩
  refine ⟨h.mapsTo hz, ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => φ + s • frequencyMap E I) (frequencyMap E I) t := by
    have h2 := ((hasDerivAt_id t).smul_const (frequencyMap E I)).const_add φ
    rw [one_smul] at h2
    exact h2
  have h3 := HasFDerivAt.comp_hasDerivAt t (l := Φ)
    (f := fun s : ℝ => (φ + s • frequencyMap E I, I)) (h.hasFDerivAt hz)
    (h1.prodMk (hasDerivAt_const t I))
  refine h3.congr_deriv (σ.eq_field (h.mapsTo hz) fun b => ?_)
  -- the derivative of `Φ` is onto
  have hinj : Function.Injective (fderiv ℝ Φ (φ + t • frequencyMap E I, I) :
      Vec n × Vec n →ₗ[ℝ] Z) :=
    (injective_iff_map_eq_zero _).mpr fun a ha => h.eq_zero hz ha
  have hfin : Module.finrank ℝ (Vec n × Vec n) = Module.finrank ℝ Z := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, hdim, two_mul]
  obtain ⟨b, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj b
  have h4 : HasFDerivAt H (fderiv ℝ H (Φ (φ + t • frequencyMap E I, I)))
      (Φ (φ + t • frequencyMap E I, I)) :=
    ((hH.contDiffAt (σ.isOpen.mem_nhds (h.mapsTo hz))).differentiableAt (by simp)).hasFDerivAt
  have h5 := HasFDerivAt.comp (g := H) (f := Φ) (φ + t • frequencyMap E I, I) h4 (h.hasFDerivAt hz)
  have h6 : HasFDerivAt E (fderiv ℝ E I) I :=
    ((h.smooth_energy.contDiffAt (h.isOpen.mem_nhds hI)).differentiableAt (by simp)).hasFDerivAt
  have h7 : HasFDerivAt (fun z : Vec n × Vec n => E z.2)
      ((fderiv ℝ E I).comp (ContinuousLinearMap.snd ℝ (Vec n) (Vec n)))
      (φ + t • frequencyMap E I, I) :=
    HasFDerivAt.comp (g := E) (f := Prod.snd) (φ + t • frequencyMap E I, I) h6 hasFDerivAt_snd
  have h8 := h5.unique (h7.congr_of_eventuallyEq
    (eventuallyEq_of_mem ((isOpen_univ.prod h.isOpen).mem_nhds hz) fun w hw => h.energy w hw))
  have h9 := congrArg (fun l : Vec n × Vec n →L[ℝ] ℝ => l b) h8
  refine (h.pull _ hz _ b).trans (Eq.trans ?_ h9.symm)
  rw [euclidForm_apply, inner_zero_left, sub_zero, inner_frequencyMap]
  rfl

end IsActionAngle

end ActionAngle

/-! ### The angles from a generating function -/

section Generating

variable {n : ℕ} {P : Set (Vec n × Vec n)} {hP : IsOpen P} {H : Vec n × Vec n → ℝ}
  {F : Fin n → Vec n × Vec n → ℝ} {T : Set (Vec n × Vec n)} {D : Set (Vec n)}
  {Φ : Vec n × Vec n → Vec n × Vec n} {E : Vec n → ℝ}

/-- Let `(φ, I)` be action-angle variables on a set of states `(q, p)`, and let `x` be a point
near which `(q, I)` are coordinates. Near `x` there is a smooth function `S(q, I)` with
`p_i = ∂S/∂qⁱ` and `φ_j = ∂S/∂I_j`. For fixed `I`, the differences of `S` are the integrals
`∫ p dq` along curves on the torus.

In Lean: the point is `x = Φ(φ₀, I₀)`, and `(q, I)` are coordinates near it if `∂q/∂φ` is
invertible there. The function `S` is defined on a ball around `(q₀, I₀)`. For a pair `(q, I)` of
this ball, the point with the angles `∂S/∂I` and the actions `I` is `(q, p)` with `p = ∂S/∂q`.

Partial: Phase spaces that are not the image of one chart are left out. -/
@[book "prop:larn-generating"]
theorem angles_from_generating (h : IsActionAngle (euclidSpace P hP) H F T D Φ E) {φ₀ I₀ : Vec n}
    (hI₀ : I₀ ∈ D) (hq : (fderiv ℝ (fun φ => (Φ (φ, I₀)).1) φ₀).det ≠ 0) :
    ∃ (r : ℝ) (S : Vec n × Vec n → ℝ), 0 < r ∧
      ContDiffOn ℝ ∞ S (ball ((Φ (φ₀, I₀)).1, I₀) r) ∧
      gradFst S ((Φ (φ₀, I₀)).1, I₀) = (Φ (φ₀, I₀)).2 ∧
      gradSnd S ((Φ (φ₀, I₀)).1, I₀) = φ₀ ∧
      (∀ z ∈ ball ((Φ (φ₀, I₀)).1, I₀) r, z.2 ∈ D ∧ Φ (gradSnd S z, z.2) = (z.1, gradFst S z)) ∧
      ∀ (I : Vec n) (q q' : ℝ → Vec n) (a b : ℝ),
        (∀ t ∈ uIcc a b, (q t, I) ∈ ball ((Φ (φ₀, I₀)).1, I₀) r ∧ HasDerivAt q (q' t) t) →
        ContinuousOn q' (uIcc a b) →
        ∫ t in a..b, inner ℝ (gradFst S (q t, I)) (q' t) = S (q b, I) - S (q a, I) := by
  have hz₀ : ((φ₀, I₀) : Vec n × Vec n) ∈ (univ : Set (Vec n)) ×ˢ D := ⟨mem_univ _, hI₀⟩
  obtain ⟨U, hU, hzU, hUO, G, hG⟩ := exists_local_isDiffeo (isOpen_univ.prod h.isOpen) h.smooth
    hz₀ fun a ha => h.eq_zero hz₀ ha
  -- the inverse map keeps the form
  have hinv : ∀ z ∈ U, HasFDerivAt G (fderiv ℝ G (Φ z)) (Φ z) ∧
      ∀ a, fderiv ℝ Φ z (fderiv ℝ G (Φ z) a) = a := by
    intro z hz
    have hzm : Φ z ∈ Φ '' U := mem_image_of_mem Φ hz
    have h1 : HasFDerivAt G (fderiv ℝ G (Φ z)) (Φ z) :=
      ((hG.smooth'.contDiffAt (hG.isOpen'.mem_nhds hzm)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt Φ (fderiv ℝ Φ z) (G (Φ z)) := by
      rw [hG.left_inv hz]
      exact h.hasFDerivAt (hUO hz)
    have h3 := HasFDerivAt.comp (g := Φ) (f := G) (Φ z) h2 h1
    have h4 := (h3.congr_of_eventuallyEq (eventuallyEq_of_mem (hG.isOpen'.mem_nhds hzm)
      fun y hy => (hG.right_inv hy).symm)).unique (hasFDerivAt_id (Φ z))
    exact ⟨h1, fun a => congrArg (fun l : Vec n × Vec n →L[ℝ] Vec n × Vec n => l a) h4⟩
  have hkeep : KeepsForm G (Φ '' U) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨fderiv ℝ G (Φ z), (hinv z hz).1, fun a b => ?_⟩
    rw [← h.pull z (hUO hz), (hinv z hz).2, (hinv z hz).2]
    rfl
  have hx : Φ (φ₀, I₀) ∈ Φ '' U := mem_image_of_mem Φ hzU
  have hGx : G (Φ (φ₀, I₀)) = (φ₀, I₀) := hG.left_inv hzU
  -- the coordinates `(q, I)` in the form that the theorem on generating functions needs
  have hd : (fderiv ℝ (fun p => (G ((Φ (φ₀, I₀)).1, p)).2) (Φ (φ₀, I₀)).2).det ≠ 0 := by
    refine (det_ne_zero_iff _).mpr fun a ha => ?_
    have h1 : HasFDerivAt (fun p => (G ((Φ (φ₀, I₀)).1, p)).2)
        (((ContinuousLinearMap.snd ℝ (Vec n) (Vec n)).comp (fderiv ℝ G (Φ (φ₀, I₀)))).comp
          (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))) (Φ (φ₀, I₀)).2 :=
      HasFDerivAt.comp (g := fun y => (G y).2) (f := fun p => ((Φ (φ₀, I₀)).1, p)) (Φ (φ₀, I₀)).2
        (HasFDerivAt.comp (g := Prod.snd) (f := G) (Φ (φ₀, I₀)) hasFDerivAt_snd (hinv _ hzU).1)
        (hasFDerivAt_prodMk_right (Φ (φ₀, I₀)).1 (Φ (φ₀, I₀)).2)
    have h2 : HasFDerivAt (fun φ => (Φ (φ, I₀)).1)
        (((ContinuousLinearMap.fst ℝ (Vec n) (Vec n)).comp (fderiv ℝ Φ (φ₀, I₀))).comp
          (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))) φ₀ :=
      HasFDerivAt.comp (g := fun y => (Φ y).1) (f := fun φ => (φ, I₀)) φ₀
        (HasFDerivAt.comp (g := Prod.fst) (f := Φ) (φ₀, I₀) hasFDerivAt_fst (h.hasFDerivAt hz₀))
        (hasFDerivAt_prodMk_left φ₀ I₀)
    rw [h1.fderiv] at ha
    have h3 : (fderiv ℝ G (Φ (φ₀, I₀)) (0, a)).2 = 0 := ha
    have h4 : ((fderiv ℝ G (Φ (φ₀, I₀)) (0, a)).1, (0 : Vec n)) =
        fderiv ℝ G (Φ (φ₀, I₀)) (0, a) := Prod.ext rfl h3.symm
    have h5 := (hinv _ hzU).2 (0, a)
    have h6 : (fderiv ℝ G (Φ (φ₀, I₀)) (0, a)).1 = 0 := by
      refine (det_ne_zero_iff _).mp hq _ ?_
      rw [h2.fderiv]
      change (fderiv ℝ Φ (φ₀, I₀) ((fderiv ℝ G (Φ (φ₀, I₀)) (0, a)).1, 0)).1 = 0
      rw [h4, h5]
    have h7 : fderiv ℝ G (Φ (φ₀, I₀)) (0, a) = 0 := Prod.ext h6 h3
    rw [h7, map_zero] at h5
    exact (congrArg Prod.snd h5).symm
  obtain ⟨V, r, S, -, -, hV, hr, hS, h1, h2, -⟩ :=
    exists_generating hG.isOpen' hG.smooth' hkeep hx hd
  rw [hGx] at hS h1 h2
  have h3 : ∀ z ∈ ball ((Φ (φ₀, I₀)).1, I₀) r,
      (gradSnd S z, z.2) ∈ U ∧ Φ (gradSnd S z, z.2) = (z.1, gradFst S z) := by
    intro z hz
    have h4 : G (oldState S z) = (gradSnd S z, z.2) := (h2 z hz).2
    rw [← h4]
    exact ⟨hG.mapsTo' (hV (h2 z hz).1), hG.right_inv (hV (h2 z hz).1)⟩
  refine ⟨r, S, hr, hS.smooth, h1, ?_, fun z hz => ⟨(hUO (h3 z hz).1).2, (h3 z hz).2⟩, ?_⟩
  · have h4 := (h2 _ (mem_ball_self hr)).2
    have h5 : oldState S ((Φ (φ₀, I₀)).1, I₀) = Φ (φ₀, I₀) := Prod.ext rfl h1
    rw [h5, hGx] at h4
    exact (congrArg Prod.fst h4).symm
  · intro I q q' a b hqt hq'
    have hdS : ∀ z ∈ ball ((Φ (φ₀, I₀)).1, I₀) r, HasFDerivAt S (fderiv ℝ S z) z := fun z hz =>
      ((hS.smooth.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h4 : ∀ t ∈ uIcc a b, HasDerivAt (fun s => S (q s, I)) (fderiv ℝ S (q t, I) (q' t, 0)) t :=
      fun t ht => HasFDerivAt.comp_hasDerivAt t (l := S) (f := fun s => (q s, I))
        (hdS _ (hqt t ht).1) ((hqt t ht).2.prodMk (hasDerivAt_const t I))
    have hcq : ContinuousOn q (uIcc a b) := fun t ht =>
      (hqt t ht).2.continuousAt.continuousWithinAt
    have h5 : ContinuousOn (fun t => fderiv ℝ S (q t, I) (q' t, 0)) (uIcc a b) :=
      ((hS.smooth.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).comp
        (hcq.prodMk continuousOn_const) fun t ht => (hqt t ht).1).clm_apply
          (hq'.prodMk continuousOn_const)
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt h4 h5.intervalIntegrable]
    exact intervalIntegral.integral_congr fun t ht =>
      inner_gradFst (hdS _ (hqt t ht).1).differentiableAt (q' t)

end Generating

/-! ### Resonant tori -/

section Resonant

variable {n : ℕ}

/-- A vector with rational components has a resonance if `n ≥ 2`. -/
theorem isResonant_ratCast (hn : 2 ≤ n) (r : Fin n → ℚ) : IsResonant fun j => (r j : ℝ) := by
  have h0 : 0 < n := by lia
  have h1 : 1 < n := by lia
  let i : Fin n := ⟨0, h0⟩
  let k : Fin n := ⟨1, h1⟩
  have hik : i ≠ k := fun h => by simpa [i, k] using congrArg Fin.val h
  have hsum : ∀ (c d : ℤ),
      ∑ j, (((Pi.single i c + Pi.single k d : Fin n → ℤ) j : ℤ) : ℝ) * (r j : ℝ) =
        c * r i + d * r k := by
    intro c d
    have h2 : ∀ (l : Fin n) (e : ℤ), ∑ j, (((Pi.single l e : Fin n → ℤ) j : ℤ) : ℝ) * (r j : ℝ) =
        e * r l := by
      intro l e
      rw [Finset.sum_eq_single l (fun j _ hj => by
        rw [Pi.single_eq_of_ne hj, Int.cast_zero, zero_mul]) fun hl =>
          absurd (Finset.mem_univ l) hl, Pi.single_eq_same]
    rw [← h2 i c, ← h2 k d, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, Int.cast_add, add_mul]
  have hnum : ∀ q : ℚ, (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := fun q => by
    exact_mod_cast Rat.mul_den_eq_num q
  by_cases hr : r i = 0
  · refine ⟨Pi.single i 1 + Pi.single k 0, fun h => ?_, ?_⟩
    · have h2 := congrFun h i
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hik, Pi.zero_apply] at h2
      exact absurd h2 (by norm_num)
    · rw [hsum, hr]
      simp
  · refine ⟨Pi.single i ((r k).num * (r i).den) + Pi.single k (-((r i).num * (r k).den)),
      fun h => ?_, ?_⟩
    · have h2 := congrFun h k
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hik.symm, Pi.zero_apply, zero_add,
        neg_eq_zero] at h2
      exact mul_ne_zero (Rat.num_ne_zero.mpr hr) (Int.natCast_ne_zero.mpr (r k).den_ne_zero) h2
    · rw [hsum]
      push_cast
      rw [← hnum (r i), ← hnum (r k)]
      ring

/-- The resonant vectors are dense in `ℝⁿ` if `n ≥ 2`. -/
theorem dense_isResonant (hn : 2 ≤ n) : Dense {y : Vec n | IsResonant fun j => y j} := by
  have h1 : DenseRange (Pi.map fun (_ : Fin n) (q : ℚ) => (q : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have h2 : DenseRange fun r : Fin n → ℚ =>
      (WithLp.toLp 2 (Pi.map (fun (_ : Fin n) (q : ℚ) => (q : ℝ)) r) : Vec n) :=
    (WithLp.toLp_surjective 2).denseRange.comp h1 (PiLp.continuous_toLp 2 _)
  refine h2.mono ?_
  rintro _ ⟨r, rfl⟩
  exact isResonant_ratCast hn r

/-- The vectors `y` with `∑ z_j y_j = 0`. -/
noncomputable def resonancePlane (z : Fin n → ℤ) : Submodule ℝ (Vec n) :=
  LinearMap.ker ((∑ j, (z j : ℝ) • (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ) : Vec n →L[ℝ] ℝ) :
    Vec n →ₗ[ℝ] ℝ)

theorem mem_resonancePlane {z : Fin n → ℤ} {y : Vec n} :
    y ∈ resonancePlane z ↔ ∑ j, (z j : ℝ) * y j = 0 := by
  have h1 : (∑ j, (z j : ℝ) • (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ) : Vec n →L[ℝ] ℝ) y =
      ∑ j, (z j : ℝ) * y j := by
    rw [sum_apply]
    rfl
  change (∑ j, (z j : ℝ) • (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ) : Vec n →L[ℝ] ℝ) y = 0 ↔ _
  rw [h1]

theorem volume_resonancePlane {z : Fin n → ℤ} (hz : z ≠ 0) :
    volume (resonancePlane z : Set (Vec n)) = 0 := by
  refine Measure.addHaar_submodule volume _ fun h => hz (funext fun i => ?_)
  have h1 : EuclideanSpace.single i (1 : ℝ) ∈ resonancePlane z := by
    rw [h]
    exact Submodule.mem_top
  rw [mem_resonancePlane, Finset.sum_eq_single i (fun j _ hj => by
    rw [PiLp.single_apply, ite_eq_right hj, mul_zero]) fun hi => absurd (Finset.mem_univ i) hi,
    PiLp.single_apply, ite_eq_left rfl, mul_one] at h1
  exact Int.cast_eq_zero.mp h1

/-- Let `n ≥ 2`, and let the system be nondegenerate on `D`. Then the set of the `I ∈ D` with
resonant `ν(I)` is dense in `D` and has measure zero. -/
@[book "prop:larn-resonant-dense"]
theorem resonant_dense (hn : 2 ≤ n) {E : Vec n → ℝ} {D : Set (Vec n)} (hD : IsOpen D)
    (hE : ContDiffOn ℝ ∞ E D) (hnd : IsNondegenerate E D) :
    D ⊆ closure {I | I ∈ D ∧ IsResonant fun j => frequencyMap E I j} ∧
      volume {I | I ∈ D ∧ IsResonant fun j => frequencyMap E I j} = 0 := by
  have hν : ContDiffOn ℝ ∞ (frequencyMap E) D :=
    (InnerProductSpace.toDual ℝ (Vec n)).symm.contDiff.comp_contDiffOn
      (hE.fderiv_of_isOpen hD (by simp))
  have hker : ∀ I ∈ D, ∀ a, fderiv ℝ (frequencyMap E) I a = 0 → a = 0 := fun I hI =>
    (det_ne_zero_iff _).mp (hnd I hI)
  refine ⟨fun I hI => mem_closure_iff.mpr fun O hO hIO => ?_, ?_⟩
  · obtain ⟨U, hU, hIU, hUO, g, hg⟩ := exists_local_isDiffeo (hD.inter hO)
      (hν.mono inter_subset_left) ⟨hI, hIO⟩ (hker I hI)
    obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := (dense_isResonant hn).inter_open_nonempty _ hg.isOpen'
      ⟨_, mem_image_of_mem _ hIU⟩
    exact ⟨w, (hUO hw).2, (hUO hw).1, hy⟩
  · refine measure_null_of_locally_null _ fun I hI => ?_
    obtain ⟨U, hU, hIU, hUO, g, hg⟩ := exists_local_isDiffeo hD hν hI.1 (hker I hI.1)
    refine ⟨⋃ z : Fin n → ℤ, ⋃ _ : z ≠ 0,
      g '' (frequencyMap E '' U ∩ (resonancePlane z : Set (Vec n))), ?_, ?_⟩
    · refine mem_of_superset (inter_mem_nhdsWithin _ (hU.mem_nhds hIU)) ?_
      rintro w ⟨⟨_, z, hz, hw⟩, hwU⟩
      refine mem_iUnion₂.mpr ⟨z, hz, frequencyMap E w, ⟨mem_image_of_mem _ hwU, ?_⟩,
        hg.left_inv hwU⟩
      exact mem_resonancePlane.mpr hw
    · refine measure_iUnion_null fun z => measure_iUnion_null fun hz => ?_
      exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((hg.smooth'.differentiableOn (by simp)).mono inter_subset_left)
        (measure_mono_null inter_subset_right (volume_resonancePlane hz))

end Resonant

end

section

open Set Filter MeasureTheory
open scoped Topology ContDiff

/-! ### The pendulum -/

section Pendulum

theorem integral_even {g : ℝ → ℝ} (hg : Continuous g) (he : ∀ x, g (-x) = g x) (A : ℝ) :
    ∫ q in (-A)..A, g q = 2 * ∫ q in (0 : ℝ)..A, g q := by
  have h1 : ∫ q in (-A)..0, g q = ∫ q in (0 : ℝ)..A, g q := by
    have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := A) g
    rw [neg_zero] at h2
    rw [← h2]
    exact intervalIntegral.integral_congr fun q _ => he q
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ 0)
    (hg.intervalIntegrable 0 _), h1, two_mul]

/-- The action of the oscillation of the pendulum `H = ½ p² - cos q` with the energy `E`, for
`-1 < E < 1`. The closed curve `H = E` runs along `p = √(2(E + cos q))` from `-A` to `A` and back
along `p = -√(2(E + cos q))`, where `cos A = -E`. -/
noncomputable def pendulumAction (E : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (2 * ∫ q in (-Real.arccos (-E))..Real.arccos (-E), √(2 * (E + Real.cos q)))

/-- The action of the rotation of the pendulum `H = ½ p² - cos q` with the energy `E > 1` and with
`p > 0`. -/
noncomputable def rotationAction (E : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ q in (-Real.pi)..Real.pi, √(2 * (E + Real.cos q))

/-- The function `m cos² u / √(1 - m sin² u)`. -/
noncomputable def pendulumKernel (m u : ℝ) : ℝ :=
  m * Real.cos u ^ 2 / √(1 - m * Real.sin u ^ 2)

theorem kernel_pos {m : ℝ} (h0 : 0 < m) (h1 : m < 1) (u : ℝ) : 0 < 1 - m * Real.sin u ^ 2 := by
  nlinarith [Real.sin_sq_le_one u, sq_nonneg (Real.sin u)]

theorem cos_two_arcsin {y : ℝ} (h1 : -1 ≤ y) (h2 : y ≤ 1) :
    Real.cos (2 * Real.arcsin y) = 1 - 2 * y ^ 2 := by
  have h3 := Real.sin_sq_add_cos_sq (Real.arcsin y)
  rw [Real.sin_arcsin h1 h2] at h3
  rw [Real.cos_two_mul]
  linarith

theorem arccos_neg_energy {k : ℝ} (h0 : 0 ≤ k) (h1 : k ≤ 1) :
    Real.arccos (-(2 * k ^ 2 - 1)) = 2 * Real.arcsin k := by
  have h2 : -(2 * k ^ 2 - 1) = Real.cos (2 * Real.arcsin k) := by
    rw [cos_two_arcsin (by linarith) h1]
    ring
  rw [h2]
  refine Real.arccos_cos ?_ ?_
  · linarith [Real.arcsin_nonneg.mpr h0]
  · linarith [Real.arcsin_le_pi_div_two k]

theorem continuous_kernel {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : Continuous (pendulumKernel m) :=
  Continuous.div₀ (by fun_prop) (by fun_prop) fun u => (Real.sqrt_pos.mpr (kernel_pos h0 h1 u)).ne'

/-- The substitution `sin(q/2) = k sin u`. -/
theorem pendulumAction_eq {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    pendulumAction (2 * k ^ 2 - 1) =
      8 / Real.pi * ∫ u in (0 : ℝ)..Real.pi / 2, pendulumKernel (k ^ 2) u := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hg : Continuous fun q : ℝ => √(2 * (2 * k ^ 2 - 1 + Real.cos q)) := by fun_prop
  have habs : ∀ u, |k * Real.sin u| < 1 := fun u => by
    rw [abs_mul, abs_of_pos h0]
    nlinarith [Real.abs_sin_le_one u, abs_nonneg (Real.sin u)]
  have hn : Continuous fun φ : ℝ => k * Real.cos φ := by fun_prop
  have hr : Continuous fun φ : ℝ => √(1 - k ^ 2 * Real.sin φ ^ 2) := by fun_prop
  have hq : Continuous fun φ : ℝ => k * Real.cos φ / √(1 - k ^ 2 * Real.sin φ ^ 2) :=
    hn.div₀ hr fun φ => (Real.sqrt_pos.mpr (one_sub_sq_mul_pos hk2 φ)).ne'
  have hc : Continuous fun φ : ℝ => 2 * (k * Real.cos φ / √(1 - k ^ 2 * Real.sin φ ^ 2)) :=
    continuous_const.mul hq
  have h2 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi / 2)
    (fun u _ => hasDerivAt_arcsin_mul_sin (habs u)) hc.continuousOn hg
  rw [Real.sin_zero, mul_zero, Real.arcsin_zero, mul_zero, Real.sin_pi_div_two, mul_one] at h2
  have h3 : ∫ u in (0 : ℝ)..Real.pi / 2,
      ((fun q : ℝ => √(2 * (2 * k ^ 2 - 1 + Real.cos q))) ∘ fun φ =>
        2 * Real.arcsin (k * Real.sin φ)) u *
          (2 * (k * Real.cos u / √(1 - k ^ 2 * Real.sin u ^ 2))) =
      ∫ u in (0 : ℝ)..Real.pi / 2, 4 * pendulumKernel (k ^ 2) u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le Real.pi_div_two_pos.le] at hu
    have h4 : 0 ≤ Real.cos u :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    have h5 : √(2 * (2 * k ^ 2 - 1 + Real.cos (2 * Real.arcsin (k * Real.sin u)))) =
        2 * k * Real.cos u := by
      rw [cos_two_arcsin (abs_lt.mp (habs u)).1.le (abs_lt.mp (habs u)).2.le]
      have h6 : 2 * (2 * k ^ 2 - 1 + (1 - 2 * (k * Real.sin u) ^ 2)) =
          (2 * k * Real.cos u) ^ 2 := by
        linear_combination (-4 * k ^ 2) * (Real.sin_sq_add_cos_sq u)
      rw [h6, Real.sqrt_sq (by positivity)]
    change √(2 * (2 * k ^ 2 - 1 + Real.cos (2 * Real.arcsin (k * Real.sin u)))) *
      (2 * (k * Real.cos u / √(1 - k ^ 2 * Real.sin u ^ 2))) = 4 * pendulumKernel (k ^ 2) u
    rw [h5, pendulumKernel]
    ring
  rw [h3, intervalIntegral.integral_const_mul] at h2
  rw [pendulumAction, arccos_neg_energy h0.le h1.le, integral_even hg fun q => by
    rw [Real.cos_neg], ← h2]
  field_simp
  ring

/-- The derivative of `pendulumKernel` in `m`. -/
noncomputable def pendulumKernel' (m u : ℝ) : ℝ :=
  Real.cos u ^ 2 * (2 - m * Real.sin u ^ 2) / (2 * √(1 - m * Real.sin u ^ 2) ^ 3)

theorem hasDerivAt_kernel {m : ℝ} (h0 : 0 < m) (h1 : m < 1) (u : ℝ) :
    HasDerivAt (fun m => pendulumKernel m u) (pendulumKernel' m u) m := by
  have hD := kernel_pos h0 h1 u
  have hr := Real.sqrt_pos.mpr hD
  have h2 : HasDerivAt (fun m : ℝ => 1 - m * Real.sin u ^ 2) (-(1 * Real.sin u ^ 2)) m :=
    ((hasDerivAt_id m).mul_const _).const_sub 1
  have h3 : HasDerivAt (fun m : ℝ => m * Real.cos u ^ 2) (1 * Real.cos u ^ 2) m :=
    (hasDerivAt_id m).mul_const _
  refine (h3.div (h2.sqrt hD.ne') hr.ne').congr_deriv ?_
  have h4 : 2 - m * Real.sin u ^ 2 =
      2 * √(1 - m * Real.sin u ^ 2) ^ 2 + m * Real.sin u ^ 2 := by
    rw [Real.sq_sqrt hD.le]
    ring
  rw [pendulumKernel', h4]
  field_simp
  ring

/-- The derivative of the action integral in `m = k²` is `K(k)/2`. -/
theorem integral_kernel' {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    ∫ u in (0 : ℝ)..Real.pi / 2, pendulumKernel' (k ^ 2) u = ellipticK k / 2 := by
  have hk0 : 0 < k ^ 2 := by positivity
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hr : ∀ u, 0 < √(1 - k ^ 2 * Real.sin u ^ 2) := fun u =>
    Real.sqrt_pos.mpr (kernel_pos hk0 hk2 u)
  have hd : ∀ u : ℝ, HasDerivAt
      (fun u => Real.sin u * Real.cos u / √(1 - k ^ 2 * Real.sin u ^ 2))
      (2 * pendulumKernel' (k ^ 2) u - 1 / √(1 - k ^ 2 * Real.sin u ^ 2)) u := by
    intro u
    have h2 : HasDerivAt (fun u : ℝ => 1 - k ^ 2 * Real.sin u ^ 2)
        (-(k ^ 2 * (2 * Real.sin u * Real.cos u))) u := by
      have h3 := (((Real.hasDerivAt_sin u).pow 2).const_mul (k ^ 2)).const_sub 1
      refine h3.congr_deriv ?_
      norm_num
    refine (((Real.hasDerivAt_sin u).mul (Real.hasDerivAt_cos u)).div
      (h2.sqrt (kernel_pos hk0 hk2 u).ne') (hr u).ne').congr_deriv ?_
    have h5 : √(1 - k ^ 2 * Real.sin u ^ 2) ^ 2 = 1 - k ^ 2 * Real.sin u ^ 2 :=
      Real.sq_sqrt (kernel_pos hk0 hk2 u).le
    have h4 : Real.cos u ^ 2 * (2 - k ^ 2 * Real.sin u ^ 2) =
        (Real.cos u ^ 2 - Real.sin u ^ 2) * √(1 - k ^ 2 * Real.sin u ^ 2) ^ 2 +
          k ^ 2 * Real.sin u ^ 2 * Real.cos u ^ 2 + √(1 - k ^ 2 * Real.sin u ^ 2) ^ 2 := by
      linear_combination (-(Real.cos u ^ 2 - Real.sin u ^ 2 + 1)) * h5 +
        (1 - k ^ 2 * Real.sin u ^ 2) * Real.sin_sq_add_cos_sq u
    have h6 := hr u
    rw [pendulumKernel', h4, Pi.mul_apply]
    field_simp
    ring
  have hc1 : Continuous fun u => pendulumKernel' (k ^ 2) u :=
    Continuous.div₀ (by fun_prop) (by fun_prop) fun u => by
      have := hr u
      positivity
  have hc2 : Continuous fun u => 1 / √(1 - k ^ 2 * Real.sin u ^ 2) :=
    Continuous.div₀ continuous_const (by fun_prop) fun u => (hr u).ne'
  have hc3 : Continuous fun u => 2 * pendulumKernel' (k ^ 2) u := continuous_const.mul hc1
  have hc4 : Continuous fun u =>
      2 * pendulumKernel' (k ^ 2) u - 1 / √(1 - k ^ 2 * Real.sin u ^ 2) := hc3.sub hc2
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi / 2)
    (fun u _ => hd u) (hc4.intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hc3.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul, Real.cos_pi_div_two,
    Real.sin_zero, mul_zero, zero_mul, zero_div, zero_div, sub_zero] at h2
  have h3 : ellipticK k = ∫ u in (0 : ℝ)..Real.pi / 2, 1 / √(1 - k ^ 2 * Real.sin u ^ 2) := rfl
  rw [h3]
  linarith

theorem continuousOn_kernel : ContinuousOn (fun p : ℝ × ℝ => pendulumKernel p.1 p.2)
    (Ioo (0 : ℝ) 1 ×ˢ uIcc 0 (Real.pi / 2)) := by
  have hn : Continuous fun p : ℝ × ℝ => p.1 * Real.cos p.2 ^ 2 := by fun_prop
  have hr : Continuous fun p : ℝ × ℝ => √(1 - p.1 * Real.sin p.2 ^ 2) := by fun_prop
  have h1 : ContinuousOn
      (fun p : ℝ × ℝ => p.1 * Real.cos p.2 ^ 2 / √(1 - p.1 * Real.sin p.2 ^ 2))
      (Ioo (0 : ℝ) 1 ×ˢ uIcc 0 (Real.pi / 2)) :=
    hn.continuousOn.div₀ hr.continuousOn fun p hp =>
      (Real.sqrt_pos.mpr (kernel_pos hp.1.1 hp.1.2 p.2)).ne'
  exact h1

theorem continuousOn_kernel' : ContinuousOn (fun p : ℝ × ℝ => pendulumKernel' p.1 p.2)
    (Ioo (0 : ℝ) 1 ×ˢ uIcc 0 (Real.pi / 2)) := by
  have hn : Continuous fun p : ℝ × ℝ => Real.cos p.2 ^ 2 * (2 - p.1 * Real.sin p.2 ^ 2) := by
    fun_prop
  have hr : Continuous fun p : ℝ × ℝ => 2 * √(1 - p.1 * Real.sin p.2 ^ 2) ^ 3 := by fun_prop
  have h1 : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2 ^ 2 * (2 - p.1 * Real.sin p.2 ^ 2) /
      (2 * √(1 - p.1 * Real.sin p.2 ^ 2) ^ 3)) (Ioo (0 : ℝ) 1 ×ˢ uIcc 0 (Real.pi / 2)) :=
    hn.continuousOn.div₀ hr.continuousOn fun p hp =>
      (mul_pos two_pos (pow_pos (Real.sqrt_pos.mpr (kernel_pos hp.1.1 hp.1.2 p.2)) 3)).ne'
  exact h1

theorem energy_eq {E : ℝ} (h0 : -1 < E) : 2 * √((1 + E) / 2) ^ 2 - 1 = E := by
  rw [Real.sq_sqrt (by linarith)]
  ring

theorem modulus_mem {E : ℝ} (h0 : -1 < E) (h1 : E < 1) :
    0 < √((1 + E) / 2) ∧ √((1 + E) / 2) < 1 := by
  refine ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩
  rw [Real.sqrt_lt' one_pos]
  linarith

theorem pendulumAction_eq' {E : ℝ} (h0 : -1 < E) (h1 : E < 1) : pendulumAction E =
    8 / Real.pi * ∫ u in (0 : ℝ)..Real.pi / 2, pendulumKernel ((1 + E) / 2) u := by
  have h2 := pendulumAction_eq (modulus_mem h0 h1).1 (modulus_mem h0 h1).2
  rw [energy_eq h0, Real.sq_sqrt (by linarith)] at h2
  exact h2

theorem tendsto_kernel : Tendsto (fun E : ℝ =>
    ∫ u in (0 : ℝ)..Real.pi / 2, pendulumKernel ((1 + E) / 2) u) (𝓝[<] 1) (𝓝 1) := by
  have hE : ∀ᶠ E : ℝ in 𝓝[<] 1, 0 < (1 + E) / 2 ∧ (1 + E) / 2 < 1 := by
    refine eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) fun E hE => ?_
    exact ⟨by linarith [hE.1], by linarith [hE.2]⟩
  have h1 : ∫ u in (0 : ℝ)..Real.pi / 2, Real.cos u = 1 := by
    rw [integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have hcos : ∀ u ∈ uIoc 0 (Real.pi / 2), 0 ≤ Real.cos u := fun u hu => by
    rw [uIoc_of_le Real.pi_div_two_pos.le] at hu
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
  have h2 := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := Real.pi / 2) (l := 𝓝[<] (1 : ℝ))
    (F := fun E u => pendulumKernel ((1 + E) / 2) u) (f := Real.cos) (fun _ => 1)
    (hE.mono fun E h => (continuous_kernel h.1 h.2).aestronglyMeasurable)
    (hE.mono fun E h => Eventually.of_forall fun u hu => ?_)
    (intervalIntegrable_const) (Eventually.of_forall fun u hu => ?_)
  · rw [h1] at h2
    exact h2
  · have h3 := hcos u hu
    have h4 := kernel_pos h.1 h.2 u
    have h5 : Real.cos u ≤ √(1 - (1 + E) / 2 * Real.sin u ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.sin u), h.2]
    have h6 := Real.sqrt_pos.mpr h4
    have h7 := Real.cos_le_one u
    rw [pendulumKernel, Real.norm_of_nonneg (by have := h.1; positivity), div_le_one h6]
    refine le_trans ?_ h5
    nlinarith [h.1, h.2, mul_nonneg h3 h3, mul_nonneg h3 (sub_nonneg.mpr h7)]
  · have h3 := hcos u hu
    rcases h3.eq_or_lt with h4 | h4
    · have h5 : (fun E : ℝ => pendulumKernel ((1 + E) / 2) u) = fun _ => Real.cos u := by
        funext E
        rw [pendulumKernel, ← h4]
        norm_num
      rw [h5]
      exact tendsto_const_nhds
    · have h5 : 1 - (1 + 1) / 2 * Real.sin u ^ 2 = Real.cos u ^ 2 := by
        linear_combination -(Real.sin_sq_add_cos_sq u)
      have h6 : pendulumKernel ((1 + 1) / 2) u = Real.cos u := by
        rw [pendulumKernel, h5, Real.sqrt_sq h3]
        field_simp
        norm_num
      have h7 : ContinuousAt (fun E : ℝ => pendulumKernel ((1 + E) / 2) u) 1 := by
        refine ContinuousAt.div₀ (by fun_prop) (by fun_prop) ?_
        change √(1 - (1 + 1) / 2 * Real.sin u ^ 2) ≠ 0
        rw [h5, Real.sqrt_sq h3]
        exact h4.ne'
      have h8 := h7.tendsto
      rw [h6] at h8
      exact h8.mono_left nhdsWithin_le_nhds

theorem rotationAction_one : rotationAction 1 = 4 / Real.pi := by
  have h1 : ∫ q in (-Real.pi)..Real.pi, √(2 * (1 + Real.cos q)) =
      ∫ q in (-Real.pi)..Real.pi, 2 * Real.cos (q / 2) := by
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hq
    have h2 : 0 ≤ Real.cos (q / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have h3 : 2 * (1 + Real.cos q) = (2 * Real.cos (q / 2)) ^ 2 := by
      have h4 := Real.cos_two_mul (q / 2)
      rw [mul_div_cancel₀ q two_ne_zero] at h4
      rw [h4]
      ring
    change √(2 * (1 + Real.cos q)) = 2 * Real.cos (q / 2)
    rw [h3, Real.sqrt_sq (by positivity)]
  have h2 : ∀ q : ℝ, HasDerivAt (fun q => 4 * Real.sin (q / 2)) (2 * Real.cos (q / 2)) q := by
    intro q
    have h3 := (((hasDerivAt_id q).div_const 2).sin).const_mul 4
    refine h3.congr_deriv ?_
    change 4 * (Real.cos (q / 2) * (1 / 2)) = _
    ring
  have hc : Continuous fun q : ℝ => 2 * Real.cos (q / 2) := by fun_prop
  rw [rotationAction, h1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => h2 q)
    (hc.intervalIntegrable _ _), neg_div, Real.sin_neg, Real.sin_pi_div_two]
  field_simp
  norm_num

/-- For `-1 < E < 1` the action of the oscillation of the pendulum is
`I(E) = (8/π) ∫_0^{π/2} κ² cos² u / √(1 - κ² sin² u) du` with `κ² = (1 + E)/2`, and
`T(E) = 2π dI/dE = 4K(κ)`. As `E → 1`, `I(E) → 8/π`. For `E > 1` each of the two rotations has the
action `(2π)⁻¹ ∫_{-π}^{π} √(2(E + cos q)) dq`, up to the sign, and it tends to `4/π` as `E → 1`.

In Lean: the actions are `pendulumAction` and `rotationAction`. The number `κ` is `sin(A/2)` for the
amplitude `A` with `cos A = -E`, so `4K(κ)` is the period of `pendulum_period`.

Partial: The decimal value of `8/π` is left out. -/
@[book "prop:larn-pendulum"]
theorem pendulum_action :
    (∀ E : ℝ, -1 < E → E < 1 →
      pendulumAction E = 8 / Real.pi * ∫ u in (0 : ℝ)..Real.pi / 2,
        √((1 + E) / 2) ^ 2 * Real.cos u ^ 2 / √(1 - √((1 + E) / 2) ^ 2 * Real.sin u ^ 2) ∧
      Real.sin (Real.arccos (-E) / 2) = √((1 + E) / 2) ∧
      HasDerivAt pendulumAction ((2 * Real.pi)⁻¹ * (4 * ellipticK √((1 + E) / 2))) E ∧
      2 * Real.pi * deriv pendulumAction E = 4 * ellipticK √((1 + E) / 2)) ∧
    Tendsto pendulumAction (𝓝[<] 1) (𝓝 (8 / Real.pi)) ∧
    (∀ E q p : ℝ, 1 < E → (1 / 2 * p ^ 2 - Real.cos q = E ↔
      p = √(2 * (E + Real.cos q)) ∨ p = -√(2 * (E + Real.cos q)))) ∧
    Tendsto rotationAction (𝓝[>] 1) (𝓝 (4 / Real.pi)) := by
  refine ⟨fun E h0 h1 => ?_, ?_, fun E q p hE => ?_, ?_⟩
  · have hm := modulus_mem h0 h1
    have hd : HasDerivAt pendulumAction ((2 * Real.pi)⁻¹ * (4 * ellipticK √((1 + E) / 2))) E := by
      have hs : √((1 + E) / 2) ^ 2 = (1 + E) / 2 := Real.sq_sqrt (by linarith)
      have h2 : HasDerivAt (fun m => ∫ u in (0 : ℝ)..Real.pi / 2, pendulumKernel m u)
          (∫ u in (0 : ℝ)..Real.pi / 2, pendulumKernel' ((1 + E) / 2) u) ((1 + E) / 2) :=
        hasDerivAt_integral_param isOpen_Ioo ⟨by linarith, by linarith⟩
          (fun y hy u _ => hasDerivAt_kernel hy.1 hy.2 u) continuousOn_kernel continuousOn_kernel'
      have h3 := integral_kernel' hm.1 hm.2
      rw [hs] at h3
      rw [h3] at h2
      have h4 : HasDerivAt (fun E : ℝ => (1 + E) / 2) (1 / 2) E :=
        ((hasDerivAt_id E).const_add 1).div_const 2
      have h5 := (HasDerivAt.comp (h₂ := fun m => ∫ u in (0 : ℝ)..Real.pi / 2, pendulumKernel m u)
        (h := fun E : ℝ => (1 + E) / 2) E h2 h4).const_mul (8 / Real.pi)
      refine (h5.congr_of_eventuallyEq (eventuallyEq_of_mem (Ioo_mem_nhds h0 h1) fun x hx =>
        pendulumAction_eq' hx.1 hx.2)).congr_deriv ?_
      field_simp
      ring
    refine ⟨?_, ?_, hd, ?_⟩
    · have h2 := pendulumAction_eq hm.1 hm.2
      rw [energy_eq h0] at h2
      exact h2
    · have h2 := arccos_neg_energy hm.1.le hm.2.le
      rw [energy_eq h0] at h2
      rw [h2, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith [hm.1]) hm.2.le]
    · rw [hd.deriv, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  · have h1 := tendsto_kernel.const_mul (8 / Real.pi)
    rw [mul_one] at h1
    refine h1.congr' ?_
    exact eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) fun E hE =>
      (pendulumAction_eq' hE.1 hE.2).symm
  · have h1 : 0 ≤ 2 * (E + Real.cos q) := by linarith [Real.neg_one_le_cos q]
    rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt h1]
    constructor <;> intro h <;> linarith
  · have h1 : Continuous rotationAction := by
      refine continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
      change Continuous fun p : ℝ × ℝ => √(2 * (p.1 + Real.cos p.2))
      fun_prop
    rw [← rotationAction_one]
    exact h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end Pendulum

/-! ### The Kepler problem -/

section Kepler

/-- The integral over the anomaly in the radial action. -/
theorem integral_radial {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    ∫ u in (0 : ℝ)..Real.pi, e ^ 2 * Real.sin u ^ 2 / (1 - e * Real.cos u) =
      Real.pi * (1 - √(1 - e ^ 2)) := by
  have hw2 : √(1 - e ^ 2) ^ 2 = 1 - e ^ 2 := Real.sq_sqrt (by nlinarith)
  obtain ⟨w, hw⟩ : ∃ w, w = √(1 - e ^ 2) := ⟨_, rfl⟩
  rw [← hw] at hw2 ⊢
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact Real.sqrt_nonneg _
  obtain ⟨β, hβ⟩ : ∃ β, β = e / (1 + w) := ⟨_, rfl⟩
  have hβw : β * (1 + w) = e := by
    rw [hβ]
    field_simp
  have hβ0 : 0 < β := by
    rw [hβ]
    positivity
  have hβ1 : β < 1 := by nlinarith
  have he : e * (1 + β ^ 2) = 2 * β := by
    have h2 : (1 + β ^ 2) * (1 + w) = 2 := by
      have h3 : (1 + w) ≠ 0 := by positivity
      refine mul_right_cancel₀ h3 ?_
      linear_combination (β * (1 + w) + e) * hβw + hw2
    rw [← hβw]
    linear_combination β * h2
  have hwβ : w * (1 + β ^ 2) = 1 - β ^ 2 := by
    have h2 : (1 + β ^ 2) * (1 + w) = 2 := by
      have h3 : (1 + w) ≠ 0 := by positivity
      refine mul_right_cancel₀ h3 ?_
      linear_combination (β * (1 + w) + e) * hβw + hw2
    linear_combination h2
  have hD : ∀ u, 0 < 1 - e * Real.cos u := fun u => by
    nlinarith [Real.cos_le_one u, Real.neg_one_le_cos u]
  have hB : ∀ u, 0 < 1 - β * Real.cos u := fun u => by
    nlinarith [Real.cos_le_one u, Real.neg_one_le_cos u]
  have hd : ∀ u : ℝ, HasDerivAt (fun u => u + e * Real.sin u -
      w * (u + 2 * Real.arctan (β * Real.sin u / (1 - β * Real.cos u))))
      (e ^ 2 * Real.sin u ^ 2 / (1 - e * Real.cos u)) u := by
    intro u
    have h2 : HasDerivAt (fun u => β * Real.sin u / (1 - β * Real.cos u))
        ((β * Real.cos u * (1 - β * Real.cos u) -
          β * Real.sin u * -(β * -Real.sin u)) / (1 - β * Real.cos u) ^ 2) u :=
      ((Real.hasDerivAt_sin u).const_mul β).div
        (((Real.hasDerivAt_cos u).const_mul β).const_sub 1) (hB u).ne'
    have h3 := ((hasDerivAt_id u).add ((Real.hasDerivAt_sin u).const_mul e)).sub
      (((hasDerivAt_id u).add (h2.arctan.const_mul 2)).const_mul w)
    refine h3.congr_deriv ?_
    have h4 := Real.sin_sq_add_cos_sq u
    have h5 : (1 - β * Real.cos u) ^ 2 + (β * Real.sin u) ^ 2 =
        (1 + β ^ 2) * (1 - e * Real.cos u) := by
      linear_combination β ^ 2 * h4 + Real.cos u * he
    have h6 : 1 / (1 + (β * Real.sin u / (1 - β * Real.cos u)) ^ 2) *
        ((β * Real.cos u * (1 - β * Real.cos u) -
          β * Real.sin u * -(β * -Real.sin u)) / (1 - β * Real.cos u) ^ 2) =
        (β * Real.cos u - β ^ 2) / ((1 + β ^ 2) * (1 - e * Real.cos u)) := by
      have h7 : 1 + (β * Real.sin u / (1 - β * Real.cos u)) ^ 2 =
          ((1 + β ^ 2) * (1 - e * Real.cos u)) / (1 - β * Real.cos u) ^ 2 := by
        rw [← h5, div_pow, add_div, div_self (pow_ne_zero 2 (hB u).ne')]
      have h8 : β * Real.cos u * (1 - β * Real.cos u) - β * Real.sin u * -(β * -Real.sin u) =
          β * Real.cos u - β ^ 2 := by
        linear_combination (-β ^ 2) * h4
      have h9 := (hB u).ne'
      have h10 := (hD u).ne'
      rw [h7, h8]
      field_simp
    have h10 : w * (1 + 2 * ((β * Real.cos u - β ^ 2) / ((1 + β ^ 2) * (1 - e * Real.cos u)))) =
        w ^ 2 / (1 - e * Real.cos u) := by
      have h11 := (hD u).ne'
      have h12 : 1 + β ^ 2 ≠ 0 := by positivity
      have h13 : 1 + 2 * ((β * Real.cos u - β ^ 2) / ((1 + β ^ 2) * (1 - e * Real.cos u))) =
          w / (1 - e * Real.cos u) := by
        have h14 : (1 + β ^ 2) * (1 - e * Real.cos u) + 2 * (β * Real.cos u - β ^ 2) =
            w * (1 + β ^ 2) := by
          linear_combination (-Real.cos u) * he - hwβ
        have h15 : 1 + 2 * ((β * Real.cos u - β ^ 2) / ((1 + β ^ 2) * (1 - e * Real.cos u))) =
            ((1 + β ^ 2) * (1 - e * Real.cos u) + 2 * (β * Real.cos u - β ^ 2)) /
              ((1 + β ^ 2) * (1 - e * Real.cos u)) := by
          rw [add_div, div_self (mul_ne_zero h12 h11), mul_div_assoc]
        rw [h15, h14, mul_comm w, mul_div_mul_left _ _ h12]
      rw [h13]
      ring
    rw [h6, h10, hw2, eq_div_iff (hD u).ne', sub_mul, div_mul_cancel₀ _ (hD u).ne']
    linear_combination (-e ^ 2) * h4
  have hc : Continuous fun u => e ^ 2 * Real.sin u ^ 2 / (1 - e * Real.cos u) :=
    Continuous.div₀ (by fun_prop) (by fun_prop) fun u => (hD u).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable _ _),
    Real.sin_pi, Real.sin_zero, mul_zero, mul_zero, zero_div, zero_div, Real.arctan_zero]
  ring

/-- The radial action `I_r = π⁻¹ ∫_{r₁}^{r₂} √(2m(E - U_eff(r))) dr` between two turning points. -/
noncomputable def radialAction (U : ℝ → ℝ) (m M E r₁ r₂ : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ r in r₁..r₂, √(2 * m * (E - effectivePotential U m M r))

/-- The energy `E(I_r, I_θ) = -mk²/(2(I_r + I_θ)²)` of the Kepler problem in the plane. -/
noncomputable def keplerEnergy (m k : ℝ) (I : Vec 2) : ℝ := -(m * k ^ 2) / (2 * (I 0 + I 1) ^ 2)

/-- Both frequencies are `mk²/(I_r + I_θ)³`. -/
theorem frequencyMap_kepler (m k : ℝ) {I : Vec 2} (hI : I 0 + I 1 ≠ 0) :
    frequencyMap (keplerEnergy m k) I = WithLp.toLp 2 fun _ => m * k ^ 2 / (I 0 + I 1) ^ 3 := by
  have h1 : HasFDerivAt (fun I : Vec 2 => I 0 + I 1)
      ((EuclideanSpace.proj 0 : Vec 2 →L[ℝ] ℝ) + EuclideanSpace.proj 1) I :=
    ((EuclideanSpace.proj 0 : Vec 2 →L[ℝ] ℝ) + EuclideanSpace.proj 1).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => -(m * k ^ 2) / (2 * s ^ 2)) (m * k ^ 2 / (I 0 + I 1) ^ 3)
      (I 0 + I 1) := by
    have h3 : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (2 * (2 * (I 0 + I 1))) (I 0 + I 1) := by
      refine ((hasDerivAt_pow 2 (I 0 + I 1)).const_mul 2).congr_deriv ?_
      norm_num
    refine ((hasDerivAt_const (I 0 + I 1) (-(m * k ^ 2))).div h3
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hI))).congr_deriv ?_
    field_simp
    ring
  have h4 : HasFDerivAt (keplerEnergy m k) ((m * k ^ 2 / (I 0 + I 1) ^ 3) •
      ((EuclideanSpace.proj 0 : Vec 2 →L[ℝ] ℝ) + EuclideanSpace.proj 1)) I :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun s : ℝ => -(m * k ^ 2) / (2 * s ^ 2)) I h2 h1
  refine ext_inner_right ℝ fun a => ?_
  rw [inner_frequencyMap, h4.fderiv, PiLp.inner_apply, Fin.sum_univ_two]
  change m * k ^ 2 / (I 0 + I 1) ^ 3 * (a 0 + a 1) =
    a 0 * (m * k ^ 2 / (I 0 + I 1) ^ 3) + a 1 * (m * k ^ 2 / (I 0 + I 1) ^ 3)
  ring

/-- The matrix of the second derivatives of the energy has the determinant `0`. -/
theorem det_kepler (m k : ℝ) {I : Vec 2} (hI : I 0 + I 1 ≠ 0) :
    (fderiv ℝ (frequencyMap (keplerEnergy m k)) I).det = 0 := by
  by_contra h
  have h1 : fderiv ℝ (frequencyMap (keplerEnergy m k)) I !₂[1, -1] = 0 := by
    by_cases hd : DifferentiableAt ℝ (frequencyMap (keplerEnergy m k)) I
    · have h2 : HasDerivAt (fun t : ℝ => frequencyMap (keplerEnergy m k) (I + t • !₂[1, -1]))
          (fderiv ℝ (frequencyMap (keplerEnergy m k)) I !₂[1, -1]) 0 :=
        hd.hasFDerivAt.hasLineDerivAt !₂[1, -1]
      have h3 : (fun t : ℝ => frequencyMap (keplerEnergy m k) (I + t • !₂[1, -1])) =
          fun _ => frequencyMap (keplerEnergy m k) I := by
        funext t
        have h4 : (I + t • !₂[(1 : ℝ), -1] : Vec 2) 0 + (I + t • !₂[(1 : ℝ), -1] : Vec 2) 1 =
            I 0 + I 1 := by
          change I 0 + t * 1 + (I 1 + t * -1) = I 0 + I 1
          ring
        rw [frequencyMap_kepler m k hI, frequencyMap_kepler m k (by rw [h4]; exact hI), h4]
      rw [h3] at h2
      exact h2.unique (hasDerivAt_const 0 _)
    · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]
  have h2 := congrArg (fun v : Vec 2 => v 0) ((det_ne_zero_iff _).mp h _ h1)
  exact one_ne_zero (α := ℝ) h2

/-- The function under the root of the radial action of the Kepler problem. -/
theorem kepler_radicand {m k M E a p e : ℝ} (hm : 0 < m) (hp : p ^ 2 = -(2 * m * E))
    (hmk : m * k = p ^ 2 * a) (hM2 : M ^ 2 = p ^ 2 * a ^ 2 * (1 - e ^ 2)) {r : ℝ} (hr : 0 < r) :
    2 * m * (E - effectivePotential (fun r => -k / r) m M r) =
      p ^ 2 * (a ^ 2 * e ^ 2 - (r - a) ^ 2) / r ^ 2 := by
  have h1 : 2 * m * (E - effectivePotential (fun r => -k / r) m M r) =
      (2 * m * E * r ^ 2 + 2 * (m * k) * r - M ^ 2) / r ^ 2 := by
    rw [effectivePotential]
    field_simp
    ring
  rw [h1]
  refine congrArg (· / r ^ 2) ?_
  linear_combination r ^ 2 * hp + 2 * r * hmk - hM2

/-- The radial action of the Kepler problem is `√(mk²/(-2E)) - M`. -/
theorem radialAction_kepler {m k M E a p e : ℝ} (hm : 0 < m) (ha0 : 0 < a) (hp0 : 0 < p)
    (he0 : 0 < e) (he1 : e < 1) (hw : √(1 - e ^ 2) = M / (p * a))
    (hkey : ∀ r, 0 < r → 2 * m * (E - effectivePotential (fun r => -k / r) m M r) =
      p ^ 2 * (a ^ 2 * e ^ 2 - (r - a) ^ 2) / r ^ 2) :
    radialAction (fun r => -k / r) m M E (a * (1 - e)) (a * (1 + e)) = p * a - M := by
  have hD : ∀ u, 0 < 1 - e * Real.cos u := fun u => by
    nlinarith [Real.cos_le_one u, Real.neg_one_le_cos u]
  have h1 : ∀ u ∈ uIcc 0 Real.pi, HasDerivAt (fun u => a * (1 - e * Real.cos u))
      (a * (e * Real.sin u)) u := fun u _ => by
    refine ((((Real.hasDerivAt_cos u).const_mul e).const_sub 1).const_mul a).congr_deriv ?_
    ring
  have h2 : ContinuousOn (fun r => √(2 * m * (E - effectivePotential (fun r => -k / r) m M r)))
      (Ioi 0) := by
    have h5 : ContinuousOn (fun r : ℝ => -k / r) (Ioi 0) :=
      ContinuousOn.div₀ continuousOn_const continuousOn_id fun r hr => (mem_Ioi.mp hr).ne'
    have h6 : ContinuousOn (fun r : ℝ => M ^ 2 / (2 * m * r ^ 2)) (Ioi 0) :=
      ContinuousOn.div₀ continuousOn_const (by fun_prop) fun r hr => by
        have := mem_Ioi.mp hr
        positivity
    have h7 : ContinuousOn (fun r : ℝ => 2 * m * (E - (-k / r + M ^ 2 / (2 * m * r ^ 2))))
        (Ioi 0) :=
      continuousOn_const.mul (continuousOn_const.sub (h5.add h6))
    exact h7.sqrt
  have h3 := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := Real.pi) h1
    (by fun_prop) (h2.mono (by
      rintro _ ⟨u, _, rfl⟩
      exact mul_pos ha0 (hD u)))
  rw [Real.cos_zero, Real.cos_pi, mul_one, mul_neg_one, sub_neg_eq_add] at h3
  have h4 : ∫ u in (0 : ℝ)..Real.pi,
      ((fun r => √(2 * m * (E - effectivePotential (fun r => -k / r) m M r))) ∘
        fun u => a * (1 - e * Real.cos u)) u * (a * (e * Real.sin u)) =
      ∫ u in (0 : ℝ)..Real.pi, p * a * (e ^ 2 * Real.sin u ^ 2 / (1 - e * Real.cos u)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le Real.pi_pos.le] at hu
    have h5 : 0 ≤ Real.sin u := Real.sin_nonneg_of_mem_Icc hu
    have h6 := hD u
    change √(2 * m * (E - effectivePotential (fun r => -k / r) m M
      (a * (1 - e * Real.cos u)))) * (a * (e * Real.sin u)) = _
    have h7 : p ^ 2 * (a ^ 2 * e ^ 2 - (a * (1 - e * Real.cos u) - a) ^ 2) /
        (a * (1 - e * Real.cos u)) ^ 2 =
        (p * e * Real.sin u / (1 - e * Real.cos u)) ^ 2 := by
      have h8 : p ^ 2 * (a ^ 2 * e ^ 2 - (a * (1 - e * Real.cos u) - a) ^ 2) =
          a ^ 2 * (p * e * Real.sin u) ^ 2 := by
        linear_combination (-(p ^ 2 * a ^ 2 * e ^ 2)) * Real.sin_sq_add_cos_sq u
      rw [h8, mul_pow a (1 - e * Real.cos u), mul_div_mul_left _ _ (pow_ne_zero 2 ha0.ne'),
        div_pow]
    rw [hkey _ (mul_pos ha0 h6), h7, Real.sqrt_sq (by positivity)]
    ring
  rw [h4, intervalIntegral.integral_const_mul, integral_radial he0 he1, hw] at h3
  rw [radialAction, ← h3]
  have := Real.pi_pos
  field_simp

/-- Let `U = -k/r` with `k > 0`, in the plane, and let `M > 0` and `-mk²/(2M²) < E < 0`. Then
`I_r + I_θ = √(mk²/(-2E))`, `E(I_r, I_θ) = -mk²/(2(I_r + I_θ)²)`, and `ν_r = ν_θ = 2π/T`. So all
motions on these tori are periodic, and the determinant of `∂²E/∂I_i ∂I_j` is `0`.

In Lean: `I_θ = M`, and `I_r` is the integral `radialAction` between the turning points `r₁ < r₂`.
The number `a = -k/(2E)` is the semi-major axis, and `T = 2π √(ma³/k)` is the period of
`kepler_third_law`, which also says that all these motions are periodic. -/
@[book "prop:larn-kepler-degenerate"]
theorem kepler_degenerate {m k M E a : ℝ} (hm : 0 < m) (hk : 0 < k) (hM : 0 < M)
    (hE : -(m * k ^ 2) / (2 * M ^ 2) < E) (hE0 : E < 0) (ha : a = -k / (2 * E)) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
      (∀ r, 0 < r → (effectivePotential (fun r => -k / r) m M r = E ↔ r = r₁ ∨ r = r₂)) ∧
      (∀ r ∈ Ioo r₁ r₂, effectivePotential (fun r => -k / r) m M r < E) ∧
      radialAction (fun r => -k / r) m M E r₁ r₂ + M = √(m * k ^ 2 / (-2 * E)) ∧
      keplerEnergy m k !₂[radialAction (fun r => -k / r) m M E r₁ r₂, M] = E ∧
      (∀ j, frequencyMap (keplerEnergy m k) !₂[radialAction (fun r => -k / r) m M E r₁ r₂, M] j =
        2 * Real.pi / (2 * Real.pi * √(m * a ^ 3 / k))) ∧
      (fderiv ℝ (frequencyMap (keplerEnergy m k))
        !₂[radialAction (fun r => -k / r) m M E r₁ r₂, M]).det = 0 := by
  have ha0 : 0 < a := by
    rw [ha]
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hka : 2 * E * a = -k := by
    rw [ha]
    exact mul_div_cancel₀ _ (by linarith)
  obtain ⟨p, hp0, hp⟩ : ∃ p, 0 < p ∧ p ^ 2 = -(2 * m * E) :=
    ⟨√(-(2 * m * E)), Real.sqrt_pos.mpr (by nlinarith), Real.sq_sqrt (by nlinarith)⟩
  have hmk : m * k = p ^ 2 * a := by
    linear_combination (-a) * hp + m * hka
  have hpa : 0 < p * a := mul_pos hp0 ha0
  have hMlt : M ^ 2 < (p * a) ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hE
    have h1 : (p * a) ^ 2 * (-(2 * E)) = m * k ^ 2 := by
      linear_combination (2 * E * a) * hmk - m * k * hka
    have h2 : 0 < -(2 * E) := by linarith
    refine lt_of_mul_lt_mul_right (a := -(2 * E)) ?_ h2.le
    rw [h1]
    linarith
  -- the eccentricity
  have hq : M / (p * a) < 1 := by
    rw [div_lt_one hpa]
    exact lt_of_pow_lt_pow_left₀ 2 hpa.le hMlt
  have hq0 : 0 < M / (p * a) := by positivity
  obtain ⟨e, he0, he⟩ : ∃ e, 0 < e ∧ e ^ 2 = 1 - (M / (p * a)) ^ 2 :=
    ⟨√(1 - (M / (p * a)) ^ 2), Real.sqrt_pos.mpr (by nlinarith), Real.sq_sqrt (by nlinarith)⟩
  have he1 : e < 1 := by nlinarith
  have hw : √(1 - e ^ 2) = M / (p * a) := by
    rw [he, sub_sub_cancel, Real.sqrt_sq hq0.le]
  have hM2 : M ^ 2 = p ^ 2 * a ^ 2 * (1 - e ^ 2) := by
    rw [he]
    field_simp
    ring
  -- the function under the root
  have hkey : ∀ r, 0 < r → 2 * m * (E - effectivePotential (fun r => -k / r) m M r) =
      p ^ 2 * (a ^ 2 * e ^ 2 - (r - a) ^ 2) / r ^ 2 := fun r hr => kepler_radicand hm hp hmk hM2 hr
  have hr1 : 0 < a * (1 - e) := mul_pos ha0 (by linarith)
  -- the radial action
  have hint : radialAction (fun r => -k / r) m M E (a * (1 - e)) (a * (1 + e)) = p * a - M :=
    radialAction_kepler hm ha0 hp0 he0 he1 hw hkey
  have hsum : radialAction (fun r => -k / r) m M E (a * (1 - e)) (a * (1 + e)) + M = p * a := by
    rw [hint, sub_add_cancel]
  have hsq : m * k ^ 2 / (-2 * E) = (p * a) ^ 2 := by
    rw [div_eq_iff (by linarith)]
    linear_combination (-(2 * E * a)) * hmk + m * k * hka
  have hI : (!₂[radialAction (fun r => -k / r) m M E (a * (1 - e)) (a * (1 + e)), M] : Vec 2) 0 +
      (!₂[radialAction (fun r => -k / r) m M E (a * (1 - e)) (a * (1 + e)), M] : Vec 2) 1 =
      p * a := hsum
  refine ⟨a * (1 - e), a * (1 + e), hr1, by nlinarith, fun r hr => ?_, fun r hr => ?_, ?_, ?_,
    fun j => ?_, det_kepler m k (by rw [hI]; exact hpa.ne')⟩
  · have h1 := hkey r hr
    constructor
    · intro h2
      rw [h2, sub_self, mul_zero, eq_comm, div_eq_zero_iff, or_iff_left (by positivity),
        mul_eq_zero, or_iff_right (by positivity), sub_eq_zero, ← mul_pow, eq_comm,
        sq_eq_sq_iff_eq_or_eq_neg] at h1
      rcases h1 with h1 | h1
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · intro h2
      have h3 : (r - a) ^ 2 = a ^ 2 * e ^ 2 := by
        rcases h2 with rfl | rfl <;> ring
      rw [h3, sub_self, mul_zero, zero_div, mul_eq_zero, or_iff_right (by positivity)] at h1
      linarith
  · have hr0 : 0 < r := hr1.trans hr.1
    have h1 := hkey r hr0
    have h2 : 0 < a ^ 2 * e ^ 2 - (r - a) ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)]
    have h3 : 0 < 2 * m * (E - effectivePotential (fun r => -k / r) m M r) := by
      rw [h1]
      positivity
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (mul_pos two_pos hm)).mp h3)
  · rw [hsum, hsq, Real.sqrt_sq hpa.le]
  · rw [keplerEnergy, hI, ← hsq]
    have hE1 := hE0.ne
    field_simp
  · rw [frequencyMap_kepler m k (by rw [hI]; exact hpa.ne'), hI]
    have h1 : m * a ^ 3 / k = ((p * a) ^ 3 / (m * k ^ 2)) ^ 2 := by
      have h2 : m = p ^ 2 * a / k := by
        rw [eq_div_iff hk.ne']
        exact hmk
      rw [h2]
      field_simp
    change m * k ^ 2 / (p * a) ^ 3 = _
    rw [h1, Real.sqrt_sq (by positivity)]
    have := Real.pi_pos
    field_simp

end Kepler

end

end Math3.C8
