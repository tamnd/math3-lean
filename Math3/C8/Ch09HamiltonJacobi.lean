/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Math3.Core
import Math3.C8.Ch07HamiltonianMechanics
import Math3.C8.Ch08CanonicalTransformations

/-!
# C8 Chapter 9: Hamilton-Jacobi theory

The statements of Chapter 9 of C8 Classical Mechanics. The chapter treats the generating functions
of canonical transformations, the Hamilton-Jacobi equation and Jacobi's theorem on its complete
integrals, Hamilton's principal and characteristic functions, the separation of the variables with
the start at a turning point, elliptic coordinates with the problem of two fixed centers, and the
fronts of the solutions with their rays.

In Lean the points and the covectors are vectors of `Vec n`, which is `EuclideanSpace ℝ (Fin n)`,
and all functions are given on open sets. The time stands before the other variables.

The book makes some of these statements for every manifold. Where Lean has only the case of an open
set of a vector space, the docstring says so, and the declaration has no `book` attribute.

Not stated here:

* `prop:hjac-kepler` (complete integral of the Kepler problem): the book adds three integrals from
  turning points with the signs of the momenta. The parts are here (`lem:hjac-turning` and
  `prop:hjac-separation`), but the evaluation of the three angles of the orbit is not done in Lean.
* `def:hjac-delaunay` and `prop:hjac-delaunay` (Delaunay variables): they rest on the angles of the
  orbit in space that come from this complete integral.
-/

namespace Math3.C8

open Set Filter
open scoped Topology ContDiff

/-! ### Tools -/

section Tools

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem det_ne_zero_iff (L : A →L[ℝ] A) : L.det ≠ 0 ↔ ∀ a, L a = 0 → a = 0 := by
  rw [← isUnit_iff_ne_zero]
  change IsUnit (LinearMap.det (L : A →ₗ[ℝ] A)) ↔ _
  rw [← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
  constructor
  · exact fun h => (injective_iff_map_eq_zero (L : A →ₗ[ℝ] A)).mp h.injective
  · intro h
    have h1 : Function.Injective (L : A →ₗ[ℝ] A) := (injective_iff_map_eq_zero _).mpr h
    exact ⟨h1, LinearMap.injective_iff_surjective.mp h1⟩

/-- The inverse function theorem: near a point where the derivative is one-to-one, a smooth map is
a diffeomorphism onto an open set. -/
theorem exists_local_isDiffeo_equiv {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} {O : Set A} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) {z : A} (hz : z ∈ O)
    (e : A ≃L[ℝ] B) (he : (e : A →L[ℝ] B) = fderiv ℝ f z) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ O ∧ ∃ g, IsDiffeo f g U (f '' U) := by
  have hc : CompleteSpace A := FiniteDimensional.completeSpace ℝ A
  have h1 := hf.contDiffAt (hO.mem_nhds hz)
  have h2 : HasStrictFDerivAt f (e : A →L[ℝ] B) z :=
    h1.hasStrictFDerivAt (by
      rw [he]
      exact (h1.differentiableAt (by simp)).hasFDerivAt) (by simp)
  have h3 : ∀ᶠ w in 𝓝 z, fderiv ℝ f w ∈ range ((↑) : (A ≃L[ℝ] B) → A →L[ℝ] B) := by
    have h4 : ContinuousAt (fderiv ℝ f) z := (h1.fderiv_right (m := ∞) (by simp)).continuousAt
    have h5 : range ((↑) : (A ≃L[ℝ] B) → A →L[ℝ] B) ∈ 𝓝 (fderiv ℝ f z) := by
      rw [← he]
      exact e.nhds
    exact h4 h5
  obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.mp (inter_mem (inter_mem (hO.mem_nhds hz) h3)
    ((h2.toOpenPartialHomeomorph f).open_source.mem_nhds h2.mem_toOpenPartialHomeomorph_source))
  have hUO : U ⊆ O := fun w hw => (hU hw).1.1
  refine ⟨U, hUo, hzU, hUO, exists_isDiffeo hUo (hf.mono hUO)
    ((h2.toOpenPartialHomeomorph f).injOn.mono fun w hw => (hU hw).2) fun w hw => ?_⟩
  obtain ⟨e', he'⟩ := (hU hw).1.2
  refine ⟨e', ?_⟩
  rw [he']
  exact ((hf.contDiffAt (hO.mem_nhds (hUO hw))).differentiableAt (by simp)).hasFDerivAt

theorem exists_local_isDiffeo {f : A → A} {O : Set A} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    {z : A} (hz : z ∈ O) (h : ∀ a, fderiv ℝ f z a = 0 → a = 0) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ O ∧ ∃ g, IsDiffeo f g U (f '' U) := by
  obtain ⟨e, he⟩ := exists_equiv_of_ker (fderiv ℝ f z) h
  exact exists_local_isDiffeo_equiv hO hf hz e he

end Tools

/-- The space `ℝⁿ` with its scalar product. Points and covectors are vectors of this space. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

section PartialGradient

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {i : Vec n →L[ℝ] V}
  {f : V → ℝ} {v : V}

/-- The gradient of `f` along the directions that `i` puts into `V`. -/
noncomputable def pgrad (i : Vec n →L[ℝ] V) (f : V → ℝ) (v : V) : Vec n :=
  (InnerProductSpace.toDual ℝ (Vec n)).symm ((fderiv ℝ f v).comp i)

theorem inner_pgrad (i : Vec n →L[ℝ] V) (f : V → ℝ) (v : V) (a : Vec n) :
    inner ℝ (pgrad i f v) a = fderiv ℝ f v (i a) :=
  InnerProductSpace.toDual_symm_apply

theorem gradient_comp_eq {g : Vec n → V} {x : Vec n} (hg : HasFDerivAt g i x)
    (hf : DifferentiableAt ℝ f (g x)) : gradient (fun y => f (g y)) x = pgrad i f (g x) := by
  have h : HasFDerivAt (fun y => f (g y)) ((fderiv ℝ f (g x)).comp i) x :=
    HasFDerivAt.comp (g := f) (f := g) x hf.hasFDerivAt hg
  rw [gradient, h.fderiv, pgrad]

theorem contDiffAt_pgrad (i : Vec n →L[ℝ] V) (hf : ContDiffAt ℝ ∞ f v) :
    ContDiffAt ℝ ∞ (pgrad i f) v :=
  (InnerProductSpace.toDual ℝ (Vec n)).symm.contDiff.contDiffAt.comp v
    ((hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const)

theorem hasFDerivAt_pgrad (i : Vec n →L[ℝ] V) (hf : ContDiffAt ℝ ∞ f v) :
    HasFDerivAt (pgrad i f) (fderiv ℝ (pgrad i f) v) v :=
  ((contDiffAt_pgrad i hf).differentiableAt (by simp)).hasFDerivAt

/-- The derivative of a partial gradient is given by the second derivative of the function. -/
theorem inner_fderiv_pgrad (i : Vec n →L[ℝ] V) (hf : ContDiffAt ℝ ∞ f v) (w : V) (a : Vec n) :
    inner ℝ (fderiv ℝ (pgrad i f) v w) a = fderiv ℝ (fderiv ℝ f) v w (i a) := by
  have h2 := (hasFDerivAt_pgrad i hf).inner ℝ (hasFDerivAt_const a v)
  have h3 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) v) v :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h4 := h3.clm_apply (hasFDerivAt_const (i a) v)
  have h5 : (fun u => inner ℝ (pgrad i f u) a) = fun u => fderiv ℝ f u (i a) :=
    funext fun u => inner_pgrad i f u a
  have h6 : HasFDerivAt (fun u => fderiv ℝ f u (i a)) _ v := h5 ▸ h2
  have h7 := congrArg (fun l : V →L[ℝ] ℝ => l w) (h6.unique h4)
  simpa [fderivInnerCLM_apply] using h7

theorem second_symm (hf : ContDiffAt ℝ ∞ f v) (a b : V) :
    fderiv ℝ (fderiv ℝ f) v a b = fderiv ℝ (fderiv ℝ f) v b a :=
  hf.isSymmSndFDerivAt (by simp) a b

end PartialGradient

/-! ### Generating functions -/

section Generating

variable {n : ℕ} {S : Vec n × Vec n → ℝ} {D : Set (Vec n × Vec n)} {z : Vec n × Vec n}

/-- The vector `∂S/∂q (q, P)`. -/
noncomputable def gradFst (S : Vec n × Vec n → ℝ) (z : Vec n × Vec n) : Vec n :=
  gradient (fun q => S (q, z.2)) z.1

/-- The vector `∂S/∂P (q, P)`. -/
noncomputable def gradSnd (S : Vec n × Vec n → ℝ) (z : Vec n × Vec n) : Vec n :=
  gradient (fun P => S (z.1, P)) z.2

/-- The mixed matrix `∂²S/∂qⁱ∂P_j`, as a linear map. -/
noncomputable def mixed (S : Vec n × Vec n → ℝ) (z : Vec n × Vec n) : Vec n →L[ℝ] Vec n :=
  fderiv ℝ (fun P => gradFst S (z.1, P)) z.2

/-- Let `D ⊆ ℝⁿ × ℝⁿ` be open, and let `S(q, P)` be a smooth function on `D` with
`det(∂²S/∂qⁱ∂P_j) ≠ 0` on `D`. Then `S` is a **generating function of a canonical transformation**.

In Lean: the vectors and the covectors are all in `ℝⁿ`, and the determinant is that of the linear
map that gives the change of `∂S/∂q` for a change of `P`. -/
@[book "def:hjac-generating-function"]
structure IsGenerating (S : Vec n × Vec n → ℝ) (D : Set (Vec n × Vec n)) : Prop where
  isOpen : IsOpen D
  smooth : ContDiffOn ℝ ∞ S D
  det_ne : ∀ z ∈ D, (mixed S z).det ≠ 0

/-- The map `(q, P) ↦ (q, p)` with `p = ∂S/∂q`. -/
noncomputable def oldState (S : Vec n × Vec n → ℝ) (z : Vec n × Vec n) : Vec n × Vec n :=
  (z.1, gradFst S z)

/-- The map `(q, P) ↦ (Q, P)` with `Q = ∂S/∂P`. -/
noncomputable def newState (S : Vec n × Vec n → ℝ) (z : Vec n × Vec n) : Vec n × Vec n :=
  (gradSnd S z, z.2)

/-- The relation between `(q, p)` and `(Q, P)` that `S` generates:
`p_i = ∂S/∂qⁱ (q, P)` and `Qⁱ = ∂S/∂P_i (q, P)`. -/
@[book "def:hjac-generating-function"]
def GeneratedRelation (S : Vec n × Vec n → ℝ) (D : Set (Vec n × Vec n))
    (x y : Vec n × Vec n) : Prop :=
  (x.1, y.2) ∈ D ∧ x.2 = gradFst S (x.1, y.2) ∧ y.1 = gradSnd S (x.1, y.2)

theorem gradFst_eq (h : DifferentiableAt ℝ S z) :
    gradFst S z = pgrad (ContinuousLinearMap.inl ℝ (Vec n) (Vec n)) S z :=
  gradient_comp_eq (g := fun q => (q, z.2)) (hasFDerivAt_prodMk_left z.1 z.2) h

theorem gradSnd_eq (h : DifferentiableAt ℝ S z) :
    gradSnd S z = pgrad (ContinuousLinearMap.inr ℝ (Vec n) (Vec n)) S z :=
  gradient_comp_eq (g := fun P => (z.1, P)) (hasFDerivAt_prodMk_right z.1 z.2) h

theorem inner_gradFst (h : DifferentiableAt ℝ S z) (a : Vec n) :
    inner ℝ (gradFst S z) a = fderiv ℝ S z (a, 0) := by
  rw [gradFst_eq h, inner_pgrad]
  rfl

theorem inner_gradSnd (h : DifferentiableAt ℝ S z) (b : Vec n) :
    inner ℝ (gradSnd S z) b = fderiv ℝ S z (0, b) := by
  rw [gradSnd_eq h, inner_pgrad]
  rfl

theorem eventually_differentiableAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {v : V} (h : ContDiffAt ℝ ∞ f v) : ∀ᶠ w in 𝓝 v, DifferentiableAt ℝ f w :=
  ((h.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hw =>
    hw.differentiableAt (by simp)

theorem surj_of_ker {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {L : A →L[ℝ] A} (h : ∀ a, L a = 0 → a = 0) (b : A) : ∃ a, L a = b := by
  obtain ⟨e, he⟩ := exists_equiv_of_ker L h
  refine ⟨e.symm b, ?_⟩
  rw [← he]
  exact e.apply_symm_apply b

theorem hasFDerivAt_gradFst (h : ContDiffAt ℝ ∞ S z) :
    HasFDerivAt (gradFst S)
      (fderiv ℝ (pgrad (ContinuousLinearMap.inl ℝ (Vec n) (Vec n)) S) z) z :=
  (hasFDerivAt_pgrad _ h).congr_of_eventuallyEq
    ((eventually_differentiableAt h).mono fun _ hw => gradFst_eq hw)

theorem hasFDerivAt_gradSnd (h : ContDiffAt ℝ ∞ S z) :
    HasFDerivAt (gradSnd S)
      (fderiv ℝ (pgrad (ContinuousLinearMap.inr ℝ (Vec n) (Vec n)) S) z) z :=
  (hasFDerivAt_pgrad _ h).congr_of_eventuallyEq
    ((eventually_differentiableAt h).mono fun _ hw => gradSnd_eq hw)

theorem contDiffAt_gradFst (h : ContDiffAt ℝ ∞ S z) : ContDiffAt ℝ ∞ (gradFst S) z :=
  (contDiffAt_pgrad _ h).congr_of_eventuallyEq
    ((eventually_differentiableAt h).mono fun _ hw => gradFst_eq hw)

theorem contDiffAt_gradSnd (h : ContDiffAt ℝ ∞ S z) : ContDiffAt ℝ ∞ (gradSnd S) z :=
  (contDiffAt_pgrad _ h).congr_of_eventuallyEq
    ((eventually_differentiableAt h).mono fun _ hw => gradSnd_eq hw)

theorem inner_mixed (h : ContDiffAt ℝ ∞ S z) (a b : Vec n) :
    inner ℝ (mixed S z b) a = fderiv ℝ (fderiv ℝ S) z (0, b) (a, 0) := by
  have h1 : HasFDerivAt (fun P => gradFst S (z.1, P))
      ((fderiv ℝ (pgrad (ContinuousLinearMap.inl ℝ (Vec n) (Vec n)) S) z).comp
        (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))) z.2 :=
    HasFDerivAt.comp (g := gradFst S) (f := fun P => (z.1, P)) z.2 (hasFDerivAt_gradFst h)
      (hasFDerivAt_prodMk_right z.1 z.2)
  rw [mixed, h1.fderiv]
  exact inner_fderiv_pgrad _ h (0, b) a

/-- The derivatives of the two maps `(q, P) ↦ (q, p)` and `(q, P) ↦ (Q, P)`. -/
theorem hasFDerivAt_oldState (h : ContDiffAt ℝ ∞ S z) :
    HasFDerivAt (oldState S) ((ContinuousLinearMap.fst ℝ (Vec n) (Vec n)).prod
      (fderiv ℝ (pgrad (ContinuousLinearMap.inl ℝ (Vec n) (Vec n)) S) z)) z :=
  hasFDerivAt_fst.prodMk (hasFDerivAt_gradFst h)

theorem hasFDerivAt_newState (h : ContDiffAt ℝ ∞ S z) :
    HasFDerivAt (newState S)
      ((fderiv ℝ (pgrad (ContinuousLinearMap.inr ℝ (Vec n) (Vec n)) S) z).prod
        (ContinuousLinearMap.snd ℝ (Vec n) (Vec n))) z :=
  (hasFDerivAt_gradSnd h).prodMk hasFDerivAt_snd

/-- The two maps take the form `∑ dqⁱ ∧ dpᵢ` back to the same form in the variables `(q, P)`. -/
theorem euclidForm_states (h : ContDiffAt ℝ ∞ S z) (a b : Vec n × Vec n) :
    euclidForm n (fderiv ℝ (oldState S) z a) (fderiv ℝ (oldState S) z b) =
      euclidForm n (fderiv ℝ (newState S) z a) (fderiv ℝ (newState S) z b) := by
  rw [(hasFDerivAt_oldState h).fderiv, (hasFDerivAt_newState h).fderiv, euclidForm_apply,
    euclidForm_apply]
  change inner ℝ a.1 (fderiv ℝ (pgrad (ContinuousLinearMap.inl ℝ (Vec n) (Vec n)) S) z b) -
      inner ℝ (fderiv ℝ (pgrad (ContinuousLinearMap.inl ℝ (Vec n) (Vec n)) S) z a) b.1 =
    inner ℝ (fderiv ℝ (pgrad (ContinuousLinearMap.inr ℝ (Vec n) (Vec n)) S) z a) b.2 -
      inner ℝ a.2 (fderiv ℝ (pgrad (ContinuousLinearMap.inr ℝ (Vec n) (Vec n)) S) z b)
  rw [real_inner_comm _ a.1, real_inner_comm _ a.2, inner_fderiv_pgrad _ h,
    inner_fderiv_pgrad _ h, inner_fderiv_pgrad _ h, inner_fderiv_pgrad _ h]
  have h1 : ∀ c d : Vec n × Vec n, fderiv ℝ (fderiv ℝ S) z c d =
      fderiv ℝ (fderiv ℝ S) z c (d.1, 0) + fderiv ℝ (fderiv ℝ S) z c (0, d.2) := by
    intro c d
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h2 := h1 a b
  have h3 := h1 b a
  rw [second_symm h a b, h3] at h2
  change fderiv ℝ (fderiv ℝ S) z b (a.1, 0) - fderiv ℝ (fderiv ℝ S) z a (b.1, 0) =
    fderiv ℝ (fderiv ℝ S) z a (0, b.2) - fderiv ℝ (fderiv ℝ S) z b (0, a.2)
  linarith

/-- `mixed S` is one-to-one, in the form that is used in the proofs. -/
theorem mixed_ker (h : ContDiffAt ℝ ∞ S z) (hd : (mixed S z).det ≠ 0) (b : Vec n)
    (hb : ∀ a, fderiv ℝ (fderiv ℝ S) z (0, b) (a, 0) = 0) : b = 0 :=
  (det_ne_zero_iff _).mp hd b (ext_inner_right ℝ fun a => by
    rw [inner_mixed h, hb, inner_zero_left])

/-- The transposed matrix is one-to-one as well. -/
theorem mixed_ker' (h : ContDiffAt ℝ ∞ S z) (hd : (mixed S z).det ≠ 0) (a : Vec n)
    (ha : ∀ b, fderiv ℝ (fderiv ℝ S) z (0, b) (a, 0) = 0) : a = 0 := by
  have h1 : Function.Injective (mixed S z : Vec n →ₗ[ℝ] Vec n) :=
    (injective_iff_map_eq_zero _).mpr ((det_ne_zero_iff _).mp hd)
  obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.mp h1 a
  have h2 := inner_mixed h a b
  have h3 : mixed S z b = a := hb
  rw [h3, ha b] at h2
  exact inner_self_eq_zero.mp h2

theorem oldState_ker (h : ContDiffAt ℝ ∞ S z) (hd : (mixed S z).det ≠ 0) (w : Vec n × Vec n)
    (hw : fderiv ℝ (oldState S) z w = 0) : w = 0 := by
  rw [(hasFDerivAt_oldState h).fderiv] at hw
  have h1 : w.1 = 0 := congrArg Prod.fst hw
  have h2 : fderiv ℝ (pgrad (ContinuousLinearMap.inl ℝ (Vec n) (Vec n)) S) z w = 0 :=
    congrArg Prod.snd hw
  refine Prod.ext h1 (mixed_ker h hd w.2 fun a => ?_)
  have h3 := inner_fderiv_pgrad (ContinuousLinearMap.inl ℝ (Vec n) (Vec n)) h w a
  rw [h2, inner_zero_left] at h3
  have h4 : ((0 : Vec n), w.2) = w := Prod.ext h1.symm rfl
  rw [h4]
  exact h3.symm

theorem newState_ker (h : ContDiffAt ℝ ∞ S z) (hd : (mixed S z).det ≠ 0) (w : Vec n × Vec n)
    (hw : fderiv ℝ (newState S) z w = 0) : w = 0 := by
  rw [(hasFDerivAt_newState h).fderiv] at hw
  have h1 : w.2 = 0 := congrArg Prod.snd hw
  have h2 : fderiv ℝ (pgrad (ContinuousLinearMap.inr ℝ (Vec n) (Vec n)) S) z w = 0 :=
    congrArg Prod.fst hw
  refine Prod.ext (mixed_ker' h hd w.1 fun b => ?_) h1
  have h3 := inner_fderiv_pgrad (ContinuousLinearMap.inr ℝ (Vec n) (Vec n)) h w b
  rw [h2, inner_zero_left] at h3
  have h4 : (w.1, (0 : Vec n)) = w := Prod.ext rfl h1.symm
  rw [h4, second_symm h]
  exact h3.symm

theorem IsGenerating.contDiffAt (h : IsGenerating S D) (hz : z ∈ D) : ContDiffAt ℝ ∞ S z :=
  h.smooth.contDiffAt (h.isOpen.mem_nhds hz)

theorem IsGenerating.contDiffOn_oldState (h : IsGenerating S D) :
    ContDiffOn ℝ ∞ (oldState S) D := fun _ hz =>
  (contDiffAt_fst.prodMk (contDiffAt_gradFst (h.contDiffAt hz))).contDiffWithinAt

theorem IsGenerating.contDiffOn_newState (h : IsGenerating S D) :
    ContDiffOn ℝ ∞ (newState S) D := fun _ hz =>
  ((contDiffAt_gradSnd (h.contDiffAt hz)).prodMk contDiffAt_snd).contDiffWithinAt

/-- When `(q, P) ↦ (q, p)` has a smooth inverse `G` on an open set, the map
`(q, p) ↦ (Q, P)` keeps the form. -/
theorem IsGenerating.isCanonicalMap (h : IsGenerating S D) {W O O' : Set (Vec n × Vec n)}
    (hWD : W ⊆ D) {G : Vec n × Vec n → Vec n × Vec n} (hG : IsDiffeo (oldState S) G W O)
    (hO' : IsOpen O') (hm : ∀ z ∈ W, newState S z ∈ O') :
    IsCanonicalMap (euclidSpace O hG.isOpen') (euclidSpace O' hO') fun x => newState S (G x) := by
  refine ⟨(h.contDiffOn_newState.mono hWD).comp hG.smooth' hG.mapsTo',
    fun x hx => hm _ (hG.mapsTo' hx), fun x hx a b => ?_⟩
  have hz : G x ∈ D := hWD (hG.mapsTo' hx)
  have h1 : HasFDerivAt G (fderiv ℝ G x) x :=
    ((hG.smooth'.contDiffAt (hG.isOpen'.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (newState S) (fderiv ℝ (newState S) (G x)) (G x) :=
    (hasFDerivAt_newState (h.contDiffAt hz)).differentiableAt.hasFDerivAt
  have h3 : HasFDerivAt (oldState S) (fderiv ℝ (oldState S) (G x)) (G x) :=
    (hasFDerivAt_oldState (h.contDiffAt hz)).differentiableAt.hasFDerivAt
  have h4 := HasFDerivAt.comp (g := newState S) (f := G) x h2 h1
  have h5 : HasFDerivAt (fun y => y) ((fderiv ℝ (oldState S) (G x)).comp (fderiv ℝ G x)) x :=
    (HasFDerivAt.comp (g := oldState S) (f := G) x h3 h1).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hG.isOpen'.mem_nhds hx) fun y hy => (hG.right_inv hy).symm)
  have h6 : ∀ c, fderiv ℝ (oldState S) (G x) (fderiv ℝ G x c) = c := fun c =>
    congrArg (fun l : Vec n × Vec n →L[ℝ] Vec n × Vec n => l c) (h5.unique (hasFDerivAt_id x))
  have h7 := euclidForm_states (h.contDiffAt hz) (fderiv ℝ G x a) (fderiv ℝ G x b)
  rw [h6, h6] at h7
  have h8 : fderiv ℝ (fun y => newState S (G y)) x =
      (fderiv ℝ (newState S) (G x)).comp (fderiv ℝ G x) := h4.fderiv
  rw [h8]
  exact h7.symm

/-- 1. Let `S` be a generating function on `D`, let `(q₀, P₀) ∈ D`, and let `p₀` and `Q₀` be given
by `p = ∂S/∂q` and `Q = ∂S/∂P`. Then these equations define a canonical diffeomorphism
`Φ(q, p) = (Q, P)` from a neighborhood of `(q₀, p₀)` onto a neighborhood of `(Q₀, P₀)`. In the
variables `(q, P)`, `p dq + Q dP = dS`.

In Lean: `W` is the neighborhood of `(q₀, P₀)` where the equations define `Φ`. -/
@[book "prop:hjac-generating"]
theorem generating_local (h : IsGenerating S D) (hz : z ∈ D) :
    (∃ (W O O' : Set (Vec n × Vec n)) (Φ Ψ : Vec n × Vec n → Vec n × Vec n)
      (hΦ : IsDiffeo Φ Ψ O O'), z ∈ W ∧ W ⊆ D ∧ oldState S z ∈ O ∧ newState S z ∈ O' ∧
      IsCanonicalMap (euclidSpace O hΦ.isOpen) (euclidSpace O' hΦ.isOpen') Φ ∧
      ∀ x ∈ O, ∀ y, (y = Φ x ↔ (x.1, y.2) ∈ W ∧ GeneratedRelation S D x y)) ∧
    ∀ w, fderiv ℝ S z w = inner ℝ (gradFst S z) w.1 + inner ℝ (gradSnd S z) w.2 := by
  have hs := h.contDiffAt hz
  constructor
  · obtain ⟨W₁, h1, h2, h3, G₁, h4⟩ := exists_local_isDiffeo h.isOpen h.contDiffOn_newState hz
      (newState_ker hs (h.det_ne z hz))
    obtain ⟨W, h5, h6, h7, G, h8⟩ := exists_local_isDiffeo h1 (h.contDiffOn_oldState.mono h3) h2
      (oldState_ker hs (h.det_ne z hz))
    have h9 : IsDiffeo (fun x => newState S (G x)) (fun y => oldState S (G₁ y))
        (oldState S '' W ∩ G ⁻¹' W₁) (newState S '' W₁ ∩ G₁ ⁻¹' W) := h4.comp h8.symm
    have h10 : oldState S '' W ∩ G ⁻¹' W₁ = oldState S '' W :=
      inter_eq_left.mpr fun x hx => h7 (h8.mapsTo' hx)
    rw [h10] at h9
    have hm : ∀ w ∈ W, newState S w ∈ newState S '' W₁ ∩ G₁ ⁻¹' W := fun w hw =>
      ⟨mem_image_of_mem _ (h7 hw), by
        rw [mem_preimage, h4.left_inv (h7 hw)]
        exact hw⟩
    refine ⟨W, _, _, _, _, h9, h6, h7.trans h3, mem_image_of_mem _ h6, hm z h6,
      h.isCanonicalMap (h7.trans h3) h8 h9.isOpen' hm, fun x hx y => ?_⟩
    have h11 : (G x).1 = x.1 := (Prod.ext_iff.mp (h8.right_inv hx)).1
    have h12 : gradFst S (G x) = x.2 := congrArg Prod.snd (h8.right_inv hx)
    constructor
    · rintro rfl
      have h13 : (x.1, (newState S (G x)).2) = G x := Prod.ext h11.symm rfl
      rw [GeneratedRelation, h13]
      exact ⟨h8.mapsTo' hx, h3 (h7 (h8.mapsTo' hx)), h12.symm, rfl⟩
    · rintro ⟨h13, -, h14, h15⟩
      have h16 : oldState S (x.1, y.2) = x := Prod.ext rfl h14.symm
      have h17 : G x = (x.1, y.2) := by
        rw [← h16]
        exact h8.left_inv h13
      change y = newState S (G x)
      rw [h17]
      exact Prod.ext h15 rfl
  · intro w
    have h1 : DifferentiableAt ℝ S z := hs.differentiableAt (by simp)
    rw [inner_gradFst h1, inner_gradSnd h1, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- 2. If `q` and the values `p = ∂S/∂q` determine `P` for all points of `D`, then `Φ` is a
canonical map on the whole open set of the points `(q, ∂S/∂q)`. -/
@[book "prop:hjac-generating"]
theorem generating_global (h : IsGenerating S D) (hinj : InjOn (oldState S) D) :
    ∃ (hO : IsOpen (oldState S '' D)) (Φ : Vec n × Vec n → Vec n × Vec n),
      IsCanonicalMap (euclidSpace (oldState S '' D) hO) (euclidSpace univ isOpen_univ) Φ ∧
      ∀ x ∈ oldState S '' D, ∀ y, (y = Φ x ↔ GeneratedRelation S D x y) := by
  obtain ⟨G, hG⟩ := exists_isDiffeo h.isOpen h.contDiffOn_oldState hinj fun w hw => by
    obtain ⟨e, he⟩ := exists_equiv_of_ker _ (oldState_ker (h.contDiffAt hw) (h.det_ne w hw))
    refine ⟨e, ?_⟩
    rw [he]
    exact (hasFDerivAt_oldState (h.contDiffAt hw)).differentiableAt.hasFDerivAt
  refine ⟨hG.isOpen', _, h.isCanonicalMap Subset.rfl hG isOpen_univ fun _ _ => mem_univ _,
    fun x hx y => ?_⟩
  have h11 : (G x).1 = x.1 := (Prod.ext_iff.mp (hG.right_inv hx)).1
  have h12 : gradFst S (G x) = x.2 := congrArg Prod.snd (hG.right_inv hx)
  constructor
  · rintro rfl
    have h13 : (x.1, (newState S (G x)).2) = G x := Prod.ext h11.symm rfl
    rw [GeneratedRelation, h13]
    exact ⟨hG.mapsTo' hx, h12.symm, rfl⟩
  · rintro ⟨h13, h14, h15⟩
    have h16 : oldState S (x.1, y.2) = x := Prod.ext rfl h14.symm
    have h17 : G x = (x.1, y.2) := by
      rw [← h16]
      exact hG.left_inv h13
    change y = newState S (G x)
    rw [h17]
    exact Prod.ext h15 rfl

end Generating

/-! ### The generating function of a canonical map -/

section Converse

variable {n : ℕ} {Φ : Vec n × Vec n → Vec n × Vec n} {O : Set (Vec n × Vec n)}

/-- The `1`-form `p dq + Q dP`, where `p` and `Q` are functions of `(q, P)`. -/
noncomputable def pqForm (p Q : Vec n × Vec n → Vec n) (z : Vec n × Vec n) :
    Vec n × Vec n →L[ℝ] ℝ :=
  (innerSL ℝ (p z)).comp (ContinuousLinearMap.fst ℝ (Vec n) (Vec n)) +
    (innerSL ℝ (Q z)).comp (ContinuousLinearMap.snd ℝ (Vec n) (Vec n))

theorem pqForm_apply (p Q : Vec n × Vec n → Vec n) (z w : Vec n × Vec n) :
    pqForm p Q z w = inner ℝ (p z) w.1 + inner ℝ (Q z) w.2 := rfl

theorem contDiffOn_pqForm {p Q : Vec n × Vec n → Vec n} {U : Set (Vec n × Vec n)}
    (hp : ContDiffOn ℝ ∞ p U) (hQ : ContDiffOn ℝ ∞ Q U) : ContDiffOn ℝ ∞ (pqForm p Q) U :=
  (((innerSL ℝ (E := Vec n)).contDiff.comp_contDiffOn hp).clm_comp contDiffOn_const).add
    (((innerSL ℝ (E := Vec n)).contDiff.comp_contDiffOn hQ).clm_comp contDiffOn_const)

theorem fderiv_pqForm {p Q : Vec n × Vec n → Vec n} {p' Q' : Vec n × Vec n →L[ℝ] Vec n}
    {z : Vec n × Vec n} (hp : HasFDerivAt p p' z) (hQ : HasFDerivAt Q Q' z)
    (hd : DifferentiableAt ℝ (pqForm p Q) z) (a b : Vec n × Vec n) :
    fderiv ℝ (pqForm p Q) z a b = inner ℝ (p' a) b.1 + inner ℝ (Q' a) b.2 := by
  have h1 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const b z)
  have h2 := (hp.inner ℝ (hasFDerivAt_const b.1 z)).add (hQ.inner ℝ (hasFDerivAt_const b.2 z))
  have h3 := congrArg (fun l : Vec n × Vec n →L[ℝ] ℝ => l a) (h1.unique h2)
  simpa [fderivInnerCLM_apply] using h3

/-- 3. Let `Φ(q, p) = (Q, P)` be canonical near `(q₀, p₀)`, and let the matrix `∂P/∂p` be invertible
there. Then `Φ` has a generating function `S(q, P)` near `(q₀, P₀)`. It is unique up to an added
constant on a ball.

In Lean: `Φ` is a smooth map on the open set `O` that keeps the form, and `U` is the neighborhood of
`(q₀, p₀)` in which the values `p = ∂S/∂q` are taken. -/
@[book "prop:hjac-generating"]
theorem exists_generating (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O) (hk : KeepsForm Φ O)
    {x : Vec n × Vec n} (hx : x ∈ O)
    (hd : (fderiv ℝ (fun p => (Φ (x.1, p)).2) x.2).det ≠ 0) :
    ∃ (U : Set (Vec n × Vec n)) (r : ℝ) (S : Vec n × Vec n → ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ 0 < r ∧
      IsGenerating S (Metric.ball (x.1, (Φ x).2) r) ∧ gradFst S (x.1, (Φ x).2) = x.2 ∧
      (∀ z ∈ Metric.ball (x.1, (Φ x).2) r, oldState S z ∈ U ∧ Φ (oldState S z) = newState S z) ∧
      ∀ S' : Vec n × Vec n → ℝ, DifferentiableOn ℝ S' (Metric.ball (x.1, (Φ x).2) r) →
        (∀ z ∈ Metric.ball (x.1, (Φ x).2) r,
          oldState S' z ∈ U ∧ Φ (oldState S' z) = newState S' z) →
        ∃ c, ∀ z ∈ Metric.ball (x.1, (Φ x).2) r, S' z = S z + c := by
  have hdΦ : ∀ y ∈ O, HasFDerivAt Φ (fderiv ℝ Φ y) y := fun y hy =>
    ((hΦ.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hform : ∀ y ∈ O, ∀ a b, euclidForm n (fderiv ℝ Φ y a) (fderiv ℝ Φ y b) =
      euclidForm n a b := fun y hy a b => by
    obtain ⟨L, h1, h2⟩ := hk y hy
    rw [h1.fderiv]
    exact h2 a b
  -- the map `(q, p) ↦ (q, P)`
  have hγ : ContDiffOn ℝ ∞ (fun y => (y.1, (Φ y).2)) O := contDiffOn_fst.prodMk hΦ.snd
  have hdγ : ∀ y ∈ O, HasFDerivAt (fun y => (y.1, (Φ y).2))
      ((ContinuousLinearMap.fst ℝ (Vec n) (Vec n)).prod
        ((ContinuousLinearMap.snd ℝ (Vec n) (Vec n)).comp (fderiv ℝ Φ y))) y := fun y hy =>
    hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := Prod.snd) (f := Φ) y hasFDerivAt_snd (hdΦ y hy))
  have hker : ∀ a, fderiv ℝ (fun y : Vec n × Vec n => (y.1, (Φ y).2)) x a = 0 → a = 0 := by
    intro a ha
    rw [(hdγ x hx).fderiv] at ha
    have h1 : a.1 = 0 := congrArg Prod.fst ha
    have h2 : (fderiv ℝ Φ x a).2 = 0 := congrArg Prod.snd ha
    have h3 : HasFDerivAt (fun p => (Φ (x.1, p)).2)
        (((ContinuousLinearMap.snd ℝ (Vec n) (Vec n)).comp (fderiv ℝ Φ x)).comp
          (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))) x.2 :=
      HasFDerivAt.comp (g := fun y => (Φ y).2) (f := fun p => (x.1, p)) x.2
        (HasFDerivAt.comp (g := Prod.snd) (f := Φ) x hasFDerivAt_snd (hdΦ x hx))
        (hasFDerivAt_prodMk_right x.1 x.2)
    refine Prod.ext h1 ((det_ne_zero_iff _).mp hd a.2 ?_)
    rw [h3.fderiv]
    have h4 : ((0 : Vec n), a.2) = a := Prod.ext h1.symm rfl
    change (fderiv ℝ Φ x (0, a.2)).2 = 0
    rw [h4]
    exact h2
  obtain ⟨U, hUo, hxU, hUO, G, hG⟩ := exists_local_isDiffeo hO hγ hx hker
  have hz₀ : (x.1, (Φ x).2) ∈ (fun y : Vec n × Vec n => (y.1, (Φ y).2)) '' U :=
    mem_image_of_mem _ hxU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG.isOpen' _ hz₀
  have hG1 : ∀ z ∈ Metric.ball (x.1, (Φ x).2) r, (G z).1 = z.1 := fun z hz =>
    (Prod.ext_iff.mp (hG.right_inv (hball hz))).1
  have hG2 : ∀ z ∈ Metric.ball (x.1, (Φ x).2) r, (Φ (G z)).2 = z.2 := fun z hz =>
    (Prod.ext_iff.mp (hG.right_inv (hball hz))).2
  have hGU : ∀ z ∈ Metric.ball (x.1, (Φ x).2) r, G z ∈ U := fun z hz => hG.mapsTo' (hball hz)
  have hdG : ∀ z ∈ Metric.ball (x.1, (Φ x).2) r, HasFDerivAt G (fderiv ℝ G z) z := fun z hz =>
    ((hG.smooth'.contDiffAt (hG.isOpen'.mem_nhds (hball hz))).differentiableAt
      (by simp)).hasFDerivAt
  have hdp : ∀ z ∈ Metric.ball (x.1, (Φ x).2) r, HasFDerivAt (fun z => (G z).2)
      ((ContinuousLinearMap.snd ℝ (Vec n) (Vec n)).comp (fderiv ℝ G z)) z := fun z hz =>
    HasFDerivAt.comp (g := Prod.snd) (f := G) z hasFDerivAt_snd (hdG z hz)
  have hdQ : ∀ z ∈ Metric.ball (x.1, (Φ x).2) r, HasFDerivAt (fun z => (Φ (G z)).1)
      ((ContinuousLinearMap.fst ℝ (Vec n) (Vec n)).comp
        ((fderiv ℝ Φ (G z)).comp (fderiv ℝ G z))) z := fun z hz =>
    HasFDerivAt.comp (g := Prod.fst) (f := fun z => Φ (G z)) z hasFDerivAt_fst
      (HasFDerivAt.comp (g := Φ) (f := G) z (hdΦ _ (hUO (hGU z hz))) (hdG z hz))
  -- the derivative of `G` is inverse to the derivative of `(q, p) ↦ (q, P)`
  have hid : ∀ z ∈ Metric.ball (x.1, (Φ x).2) r, ∀ a, (fderiv ℝ G z a).1 = a.1 ∧
      (fderiv ℝ Φ (G z) (fderiv ℝ G z a)).2 = a.2 := by
    intro z hz a
    have h1 := HasFDerivAt.comp (g := fun y : Vec n × Vec n => (y.1, (Φ y).2)) (f := G) z
      (hdγ _ (hUO (hGU z hz))) (hdG z hz)
    have h2 := (h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (hG.isOpen'.mem_nhds (hball hz)) fun y hy => (hG.right_inv hy).symm)).unique
        (hasFDerivAt_id z)
    have h3 := congrArg (fun l : Vec n × Vec n →L[ℝ] Vec n × Vec n => l a) h2
    exact Prod.ext_iff.mp h3
  have hsθ : ContDiffOn ℝ ∞ (pqForm (fun z => (G z).2) fun z => (Φ (G z)).1)
      (Metric.ball (x.1, (Φ x).2) r) :=
    contDiffOn_pqForm (hG.smooth'.mono hball).snd
      ((hΦ.comp (hG.smooth'.mono hball) fun z hz => hUO (hGU z hz))).fst
  have hdθ := hsθ.differentiableOn (by simp)
  have hθ : ∀ z ∈ Metric.ball (x.1, (Φ x).2) r, ∀ a b,
      fderiv ℝ (pqForm (fun z => (G z).2) fun z => (Φ (G z)).1) z a b =
        inner ℝ (fderiv ℝ G z a).2 b.1 +
          inner ℝ (fderiv ℝ Φ (G z) (fderiv ℝ G z a)).1 b.2 := fun z hz a b =>
    fderiv_pqForm (hdp z hz) (hdQ z hz) (hdθ.differentiableAt (Metric.isOpen_ball.mem_nhds hz)) a b
  obtain ⟨S, hS⟩ := (convex_ball (x.1, (Φ x).2) r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball hdθ fun z hz a b => by
      have h1 := hform (G z) (hUO (hGU z hz)) (fderiv ℝ G z a) (fderiv ℝ G z b)
      rw [euclidForm_apply, euclidForm_apply, (hid z hz a).1, (hid z hz b).1, (hid z hz a).2,
        (hid z hz b).2] at h1
      rw [hθ z hz, hθ z hz, real_inner_comm a.1, real_inner_comm a.2]
      linarith
  have hSs : ContDiffOn ℝ ∞ S (Metric.ball (x.1, (Φ x).2) r) :=
    (contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mpr
      ⟨fun z hz => (hS z hz).differentiableAt.differentiableWithinAt,
        hsθ.congr fun z hz => (hS z hz).fderiv⟩
  have hS1 : ∀ z ∈ Metric.ball (x.1, (Φ x).2) r, gradFst S z = (G z).2 := fun z hz =>
    ext_inner_right ℝ fun a => by
      rw [inner_gradFst (hS z hz).differentiableAt, (hS z hz).fderiv, pqForm_apply,
        inner_zero_right, add_zero]
  have hS2 : ∀ z ∈ Metric.ball (x.1, (Φ x).2) r, gradSnd S z = (Φ (G z)).1 := fun z hz =>
    ext_inner_right ℝ fun a => by
      rw [inner_gradSnd (hS z hz).differentiableAt, (hS z hz).fderiv, pqForm_apply,
        inner_zero_right, zero_add]
  have hold : ∀ z ∈ Metric.ball (x.1, (Φ x).2) r, oldState S z = G z := fun z hz =>
    Prod.ext (hG1 z hz).symm (hS1 z hz)
  refine ⟨U, r, S, hUo, hxU, hUO, hr, ⟨Metric.isOpen_ball, hSs, fun z hz => ?_⟩, ?_, ?_, ?_⟩
  · have hs := hSs.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    refine (det_ne_zero_iff _).mpr fun b hb => ?_
    have h1 : (fderiv ℝ G z (0, b)).2 = 0 := ext_inner_right ℝ fun a => by
      have h2 := inner_mixed hs a b
      have h3 : fderiv ℝ S =ᶠ[𝓝 z] pqForm (fun z => (G z).2) fun z => (Φ (G z)).1 :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun y hy => (hS y hy).fderiv
      rw [hb, h3.fderiv_eq, hθ z hz, inner_zero_right, add_zero] at h2
      exact h2.symm
    have h4 : fderiv ℝ G z (0, b) = 0 := Prod.ext (hid z hz (0, b)).1 h1
    have h5 := (hid z hz (0, b)).2
    rw [h4, map_zero] at h5
    exact h5.symm
  · rw [hS1 _ (Metric.mem_ball_self hr), hG.left_inv hxU]
  · intro z hz
    rw [hold z hz]
    exact ⟨hGU z hz, Prod.ext (hS2 z hz).symm (hG2 z hz)⟩
  · intro S' hS' h'
    have h1 : ∀ z ∈ Metric.ball (x.1, (Φ x).2) r, oldState S' z = G z := by
      intro z hz
      have h2 : ((oldState S' z).1, (Φ (oldState S' z)).2) = z := by
        rw [(h' z hz).2]
        rfl
      have h3 := hG.left_inv (h' z hz).1
      rw [← h3]
      exact congrArg G h2
    have h4 : ∀ z ∈ Metric.ball (x.1, (Φ x).2) r,
        HasFDerivAt (fun w => S' w - S w) (0 : Vec n × Vec n →L[ℝ] ℝ) z := by
      intro z hz
      have h5 := (hS'.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
      refine (h5.hasFDerivAt.sub (hS z hz)).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      have h6 : gradFst S' z = (G z).2 := congrArg Prod.snd (h1 z hz)
      have h7 : gradSnd S' z = (Φ (G z)).1 := by
        rw [← h1 z hz, (h' z hz).2]
        rfl
      have h8 : fderiv ℝ S' z w = inner ℝ (G z).2 w.1 + inner ℝ (Φ (G z)).1 w.2 := by
        rw [← h6, ← h7, inner_gradFst h5, inner_gradSnd h5, ← map_add, Prod.mk_add_mk, add_zero,
          zero_add]
      rw [sub_apply, h8, pqForm_apply, sub_self]
      rfl
    refine ⟨S' (x.1, (Φ x).2) - S (x.1, (Φ x).2), fun z hz => ?_⟩
    have h9 := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      (fun y hy => (h4 y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (h4 y hy).fderiv) hz (Metric.mem_ball_self hr)
    linarith

/-! ### The four types -/

/-- The map `(q, p) ↦ (p, -q)`, which keeps the form `∑ dqⁱ ∧ dpᵢ`. -/
noncomputable def swapState (n : ℕ) : Vec n × Vec n →L[ℝ] Vec n × Vec n :=
  (ContinuousLinearMap.snd ℝ (Vec n) (Vec n)).prod (-ContinuousLinearMap.fst ℝ (Vec n) (Vec n))

/-- The map `(q, p) ↦ (-p, q)`, the inverse of `swapState`. -/
noncomputable def swapState' (n : ℕ) : Vec n × Vec n →L[ℝ] Vec n × Vec n :=
  (-ContinuousLinearMap.snd ℝ (Vec n) (Vec n)).prod (ContinuousLinearMap.fst ℝ (Vec n) (Vec n))

theorem swapState_apply (z : Vec n × Vec n) : swapState n z = (z.2, -z.1) := rfl

theorem swapState'_apply (z : Vec n × Vec n) : swapState' n z = (-z.2, z.1) := rfl

theorem swapState'_swapState (z : Vec n × Vec n) : swapState' n (swapState n z) = z := by
  rw [swapState_apply, swapState'_apply, neg_neg]

theorem keepsForm_swapState' (A : Set (Vec n × Vec n)) : KeepsForm (swapState' n) A :=
  fun z _ => ⟨swapState' n, (swapState' n).hasFDerivAt, fun a b => by
    rw [euclidForm_apply, euclidForm_apply, swapState'_apply, swapState'_apply, inner_neg_left,
      inner_neg_right]
    ring⟩

/-- Let `Φ(q, p) = (Q, P)` be canonical near `(q₀, p₀)`. If one of the matrices `∂Q/∂p`, `∂P/∂p`,
`∂Q/∂q`, `∂P/∂q` is invertible at this point, then near it there is a function of the given
variables with the formulas of the table:

* `S₁(q, Q)` with `p = ∂S₁/∂q` and `P = -∂S₁/∂Q`, when `∂Q/∂p` is invertible,
* `S₂(q, P)` with `p = ∂S₂/∂q` and `Q = ∂S₂/∂P`, when `∂P/∂p` is invertible,
* `S₃(p, Q)` with `q = -∂S₃/∂p` and `P = -∂S₃/∂Q`, when `∂Q/∂q` is invertible,
* `S₄(p, P)` with `q = -∂S₄/∂p` and `Q = ∂S₄/∂P`, when `∂P/∂q` is invertible.

In Lean: the formulas hold on a ball around the values of the two variables at the point, and on
this ball they give the points `(q, p)` and `Φ(q, p)`; `x = (q₀, p₀)`. -/
@[book "prop:hjac-types"]
theorem four_types (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O) (hk : KeepsForm Φ O)
    {x : Vec n × Vec n} (hx : x ∈ O) :
    ((fderiv ℝ (fun p => (Φ (x.1, p)).1) x.2).det ≠ 0 →
      ∃ (r : ℝ) (S : Vec n × Vec n → ℝ), 0 < r ∧
        IsGenerating S (Metric.ball (x.1, (Φ x).1) r) ∧ gradFst S (x.1, (Φ x).1) = x.2 ∧
        ∀ z ∈ Metric.ball (x.1, (Φ x).1) r, (z.1, gradFst S z) ∈ O ∧
          Φ (z.1, gradFst S z) = (z.2, -gradSnd S z)) ∧
    ((fderiv ℝ (fun p => (Φ (x.1, p)).2) x.2).det ≠ 0 →
      ∃ (r : ℝ) (S : Vec n × Vec n → ℝ), 0 < r ∧
        IsGenerating S (Metric.ball (x.1, (Φ x).2) r) ∧ gradFst S (x.1, (Φ x).2) = x.2 ∧
        ∀ z ∈ Metric.ball (x.1, (Φ x).2) r, (z.1, gradFst S z) ∈ O ∧
          Φ (z.1, gradFst S z) = (gradSnd S z, z.2)) ∧
    ((fderiv ℝ (fun q => (Φ (q, x.2)).1) x.1).det ≠ 0 →
      ∃ (r : ℝ) (S : Vec n × Vec n → ℝ), 0 < r ∧
        IsGenerating S (Metric.ball (x.2, (Φ x).1) r) ∧ -gradFst S (x.2, (Φ x).1) = x.1 ∧
        ∀ z ∈ Metric.ball (x.2, (Φ x).1) r, (-gradFst S z, z.1) ∈ O ∧
          Φ (-gradFst S z, z.1) = (z.2, -gradSnd S z)) ∧
    ((fderiv ℝ (fun q => (Φ (q, x.2)).2) x.1).det ≠ 0 →
      ∃ (r : ℝ) (S : Vec n × Vec n → ℝ), 0 < r ∧
        IsGenerating S (Metric.ball (x.2, (Φ x).2) r) ∧ -gradFst S (x.2, (Φ x).2) = x.1 ∧
        ∀ z ∈ Metric.ball (x.2, (Φ x).2) r, (-gradFst S z, z.1) ∈ O ∧
          Φ (-gradFst S z, z.1) = (gradSnd S z, z.2)) := by
  -- the second type, for every canonical map
  have key : ∀ {Ψ : Vec n × Vec n → Vec n × Vec n} {A : Set (Vec n × Vec n)}, IsOpen A →
      ContDiffOn ℝ ∞ Ψ A → KeepsForm Ψ A → ∀ {y : Vec n × Vec n}, y ∈ A →
      (fderiv ℝ (fun p => (Ψ (y.1, p)).2) y.2).det ≠ 0 →
      ∃ (r : ℝ) (S : Vec n × Vec n → ℝ), 0 < r ∧
        IsGenerating S (Metric.ball (y.1, (Ψ y).2) r) ∧ gradFst S (y.1, (Ψ y).2) = y.2 ∧
        ∀ z ∈ Metric.ball (y.1, (Ψ y).2) r, (z.1, gradFst S z) ∈ A ∧
          Ψ (z.1, gradFst S z) = (gradSnd S z, z.2) := by
    intro Ψ A hA hΨ hkΨ y hy h
    obtain ⟨U, r, S, -, -, h1, h2, h3, h4, h5, -⟩ := exists_generating hA hΨ hkΨ hy h
    exact ⟨r, S, h2, h3, h4, fun z hz => ⟨h1 (h5 z hz).1, (h5 z hz).2⟩⟩
  -- the change of the pair `(Q, P)`
  have hout : ∀ {Ψ : Vec n × Vec n → Vec n × Vec n} {A : Set (Vec n × Vec n)},
      ContDiffOn ℝ ∞ Ψ A → KeepsForm Ψ A → ContDiffOn ℝ ∞ (fun z => swapState' n (Ψ z)) A ∧
        KeepsForm (fun z => swapState' n (Ψ z)) A := by
    intro Ψ A hΨ hkΨ
    have h1 := (keepsForm_swapState' univ).comp hkΨ
    rw [preimage_univ, inter_univ] at h1
    exact ⟨(swapState' n).contDiff.comp_contDiffOn hΨ, h1⟩
  -- the change of the pair `(q, p)`
  have hin : IsOpen (swapState' n ⁻¹' O) ∧
      ContDiffOn ℝ ∞ (fun z => Φ (swapState' n z)) (swapState' n ⁻¹' O) ∧
      KeepsForm (fun z => Φ (swapState' n z)) (swapState' n ⁻¹' O) := by
    have h1 := hk.comp (keepsForm_swapState' (univ : Set (Vec n × Vec n)))
    rw [univ_inter] at h1
    exact ⟨hO.preimage (swapState' n).continuous,
      hΦ.comp (swapState' n).contDiff.contDiffOn fun _ hz => hz, h1⟩
  have hx' : swapState n x ∈ swapState' n ⁻¹' O := by
    rw [mem_preimage, swapState'_swapState]
    exact hx
  have hneg : ∀ f : Vec n → Vec n, (fderiv ℝ f x.1).det ≠ 0 →
      (fderiv ℝ (fun p => f (-p)) (-x.1)).det ≠ 0 := by
    intro f hf
    have h1 : ∀ a, fderiv ℝ f x.1 a = 0 → a = 0 := (det_ne_zero_iff _).mp hf
    have h2 : fderiv ℝ (fun p => f (-p)) (-x.1) = -fderiv ℝ f x.1 := by
      have h3 := fderiv_comp_smul (𝕜 := ℝ) (f := f) (x := -x.1) (-1 : ℝ)
      simpa only [neg_smul, one_smul, neg_neg] using h3
    refine (det_ne_zero_iff _).mpr fun a ha => ?_
    rw [h2, neg_apply, neg_eq_zero] at ha
    exact h1 a ha
  refine ⟨fun h => ?_, fun h => key hO hΦ hk hx h, fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, S, h1, h2, h3, h4⟩ := key hO (hout hΦ hk).1 (hout hΦ hk).2 hx h
    refine ⟨r, S, h1, h2, h3, fun z hz => ⟨(h4 z hz).1, ?_⟩⟩
    have h5 := (h4 z hz).2
    rw [swapState'_apply] at h5
    exact Prod.ext (congrArg Prod.snd h5) (neg_eq_iff_eq_neg.mp (congrArg Prod.fst h5))
  · have h0 := hout hin.2.1 hin.2.2
    have h' : (fderiv ℝ (fun p => (swapState' n (Φ (swapState' n ((swapState n x).1, p)))).2)
        (swapState n x).2).det ≠ 0 := hneg (fun q => (Φ (q, x.2)).1) h
    obtain ⟨r, S, h1, h2, h3, h4⟩ := key hin.1 h0.1 h0.2 hx' h'
    rw [swapState'_swapState] at h2 h3 h4
    refine ⟨r, S, h1, h2, neg_eq_iff_eq_neg.mpr h3, fun z hz => ⟨(h4 z hz).1, ?_⟩⟩
    have h5 : swapState' n (Φ (-gradFst S z, z.1)) = (gradSnd S z, z.2) := (h4 z hz).2
    rw [swapState'_apply] at h5
    exact Prod.ext (congrArg Prod.snd h5) (neg_eq_iff_eq_neg.mp (congrArg Prod.fst h5))
  · have h' : (fderiv ℝ (fun p => (Φ (swapState' n ((swapState n x).1, p))).2)
        (swapState n x).2).det ≠ 0 := hneg (fun q => (Φ (q, x.2)).2) h
    obtain ⟨r, S, h1, h2, h3, h4⟩ := key hin.1 hin.2.1 hin.2.2 hx' h'
    rw [swapState'_swapState] at h2 h3 h4
    exact ⟨r, S, h1, h2, neg_eq_iff_eq_neg.mpr h3, fun z hz => h4 z hz⟩

end Converse

/-! ### Generating functions that depend on the time -/

section TimeDependent

variable {n : ℕ} {S : ℝ × Vec n × Vec n → ℝ} {D : Set (ℝ × Vec n × Vec n)} {t : ℝ}
  {z : Vec n × Vec n}

/-- The directions of `q` in the space of the points `(t, q, P)`. -/
noncomputable def dirQ (n : ℕ) : Vec n →L[ℝ] ℝ × Vec n × Vec n :=
  (ContinuousLinearMap.inr ℝ ℝ (Vec n × Vec n)).comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))

/-- The directions of `P` in the space of the points `(t, q, P)`. -/
noncomputable def dirP (n : ℕ) : Vec n →L[ℝ] ℝ × Vec n × Vec n :=
  (ContinuousLinearMap.inr ℝ ℝ (Vec n × Vec n)).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))

theorem dirQ_apply (a : Vec n) : dirQ n a = (0, a, 0) := rfl

theorem dirP_apply (b : Vec n) : dirP n b = (0, 0, b) := rfl

/-- A smooth function `S(t, q, P)` for which each `S(t, ·, ·)` is a generating function. -/
structure IsGeneratingFamily (S : ℝ × Vec n × Vec n → ℝ) (D : Set (ℝ × Vec n × Vec n)) :
    Prop where
  isOpen : IsOpen D
  smooth : ContDiffOn ℝ ∞ S D
  det_ne : ∀ p ∈ D, (mixed (fun w => S (p.1, w)) p.2).det ≠ 0

theorem IsGeneratingFamily.contDiffAt (h : IsGeneratingFamily S D) (hz : (t, z) ∈ D) :
    ContDiffAt ℝ ∞ S (t, z) := h.smooth.contDiffAt (h.isOpen.mem_nhds hz)

theorem IsGeneratingFamily.slice (h : IsGeneratingFamily S D) (t : ℝ) :
    IsGenerating (fun w => S (t, w)) {w | (t, w) ∈ D} where
  isOpen := h.isOpen.preimage (by fun_prop)
  smooth := h.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hw => hw
  det_ne := fun _ hw => h.det_ne _ hw

/-- A generating function gives a family that does not depend on the time. -/
theorem IsGenerating.family {S : Vec n × Vec n → ℝ} {D : Set (Vec n × Vec n)}
    (h : IsGenerating S D) :
    IsGeneratingFamily (fun p : ℝ × Vec n × Vec n => S p.2) (univ ×ˢ D) where
  isOpen := isOpen_univ.prod h.isOpen
  smooth := h.smooth.comp contDiffOn_snd fun _ hp => hp.2
  det_ne := fun p hp => h.det_ne p.2 hp.2

theorem gradFst_slice (h : DifferentiableAt ℝ S (t, z)) :
    gradFst (fun w => S (t, w)) z = pgrad (dirQ n) S (t, z) := by
  have h1 : HasFDerivAt (fun q => (t, q, z.2)) (dirQ n) z.1 :=
    HasFDerivAt.comp (g := fun w : Vec n × Vec n => (t, w)) (f := fun q => (q, z.2)) z.1
      (hasFDerivAt_prodMk_right t z) (hasFDerivAt_prodMk_left z.1 z.2)
  exact gradient_comp_eq (g := fun q => (t, q, z.2)) h1 h

theorem gradSnd_slice (h : DifferentiableAt ℝ S (t, z)) :
    gradSnd (fun w => S (t, w)) z = pgrad (dirP n) S (t, z) := by
  have h1 : HasFDerivAt (fun P => (t, z.1, P)) (dirP n) z.2 :=
    HasFDerivAt.comp (g := fun w : Vec n × Vec n => (t, w)) (f := fun P => (z.1, P)) z.2
      (hasFDerivAt_prodMk_right t z) (hasFDerivAt_prodMk_right z.1 z.2)
  exact gradient_comp_eq (g := fun P => (t, z.1, P)) h1 h

theorem gradFst_near (hs : ContDiffAt ℝ ∞ S (t, z)) :
    ∀ᶠ p in 𝓝 (t, z), gradFst (fun w => S (p.1, w)) p.2 = pgrad (dirQ n) S p :=
  (eventually_differentiableAt hs).mono fun _ hp => gradFst_slice hp

theorem gradSnd_near (hs : ContDiffAt ℝ ∞ S (t, z)) :
    ∀ᶠ p in 𝓝 (t, z), gradSnd (fun w => S (p.1, w)) p.2 = pgrad (dirP n) S p :=
  (eventually_differentiableAt hs).mono fun _ hp => gradSnd_slice hp

theorem continuousAt_slice (t : ℝ) (z : Vec n × Vec n) :
    ContinuousAt (fun w : Vec n × Vec n => (t, w)) z := by fun_prop

theorem hasFDerivAt_oldState_slice (hs : ContDiffAt ℝ ∞ S (t, z)) :
    HasFDerivAt (oldState fun w => S (t, w)) ((ContinuousLinearMap.fst ℝ (Vec n) (Vec n)).prod
      ((fderiv ℝ (pgrad (dirQ n) S) (t, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Vec n × Vec n)))) z := by
  have h1 : HasFDerivAt (fun w => pgrad (dirQ n) S (t, w))
      ((fderiv ℝ (pgrad (dirQ n) S) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ (Vec n × Vec n))) z :=
    HasFDerivAt.comp (g := pgrad (dirQ n) S) (f := fun w => (t, w)) z (hasFDerivAt_pgrad _ hs)
      (hasFDerivAt_prodMk_right t z)
  exact hasFDerivAt_fst.prodMk (h1.congr_of_eventuallyEq
    ((continuousAt_slice t z).eventually (gradFst_near hs)))

theorem hasFDerivAt_newState_slice (hs : ContDiffAt ℝ ∞ S (t, z)) :
    HasFDerivAt (newState fun w => S (t, w)) (((fderiv ℝ (pgrad (dirP n) S) (t, z)).comp
      (ContinuousLinearMap.inr ℝ ℝ (Vec n × Vec n))).prod
        (ContinuousLinearMap.snd ℝ (Vec n) (Vec n))) z := by
  have h1 : HasFDerivAt (fun w => pgrad (dirP n) S (t, w))
      ((fderiv ℝ (pgrad (dirP n) S) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ (Vec n × Vec n))) z :=
    HasFDerivAt.comp (g := pgrad (dirP n) S) (f := fun w => (t, w)) z (hasFDerivAt_pgrad _ hs)
      (hasFDerivAt_prodMk_right t z)
  exact (h1.congr_of_eventuallyEq
    ((continuousAt_slice t z).eventually (gradSnd_near hs))).prodMk hasFDerivAt_snd

/-- The curves `(q, p)` and `(Q, P)` that belong to a curve `(q, P)`. -/
theorem hasDerivAt_states {c : ℝ → Vec n × Vec n} {c' : Vec n × Vec n}
    (hs : ContDiffAt ℝ ∞ S (t, c t)) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => oldState (fun w => S (s, w)) (c s))
        (c'.1, fderiv ℝ (pgrad (dirQ n) S) (t, c t) (1, c')) t ∧
      HasDerivAt (fun s => newState (fun w => S (s, w)) (c s))
        (fderiv ℝ (pgrad (dirP n) S) (t, c t) (1, c'), c'.2) t := by
  have h1 : HasDerivAt (fun s => (s, c s)) ((1 : ℝ), c') t := (hasDerivAt_id t).prodMk hc
  have h2 : HasDerivAt (fun s => pgrad (dirQ n) S (s, c s))
      (fderiv ℝ (pgrad (dirQ n) S) (t, c t) (1, c')) t :=
    HasFDerivAt.comp_hasDerivAt t (l := pgrad (dirQ n) S) (f := fun s => (s, c s))
      (hasFDerivAt_pgrad _ hs) h1
  have h3 : HasDerivAt (fun s => pgrad (dirP n) S (s, c s))
      (fderiv ℝ (pgrad (dirP n) S) (t, c t) (1, c')) t :=
    HasFDerivAt.comp_hasDerivAt t (l := pgrad (dirP n) S) (f := fun s => (s, c s))
      (hasFDerivAt_pgrad _ hs) h1
  have h4 : HasDerivAt (fun s => (c s).1) c'.1 t :=
    HasFDerivAt.comp_hasDerivAt t (l := Prod.fst) (f := c) hasFDerivAt_fst hc
  have h5 : HasDerivAt (fun s => (c s).2) c'.2 t :=
    HasFDerivAt.comp_hasDerivAt t (l := Prod.snd) (f := c) hasFDerivAt_snd hc
  exact ⟨h4.prodMk (h2.congr_of_eventuallyEq (h1.continuousAt.eventually (gradFst_near hs))),
    (h3.congr_of_eventuallyEq (h1.continuousAt.eventually (gradSnd_near hs))).prodMk h5⟩

/-- The algebra of the change of the Hamiltonian function: only the symmetry of the second
derivative of `S` is used. -/
theorem motion_identity (hs : ContDiffAt ℝ ∞ S (t, z)) (c w : Vec n × Vec n) :
    euclidForm n (c.1, fderiv ℝ (pgrad (dirQ n) S) (t, z) (1, c))
        (w.1, fderiv ℝ (pgrad (dirQ n) S) (t, z) (0, w)) +
      fderiv ℝ (fderiv ℝ S) (t, z) (0, w) (1, 0) =
    euclidForm n (fderiv ℝ (pgrad (dirP n) S) (t, z) (1, c), c.2)
      (fderiv ℝ (pgrad (dirP n) S) (t, z) (0, w), w.2) := by
  rw [euclidForm_apply, euclidForm_apply]
  change inner ℝ c.1 (fderiv ℝ (pgrad (dirQ n) S) (t, z) (0, w)) -
      inner ℝ (fderiv ℝ (pgrad (dirQ n) S) (t, z) (1, c)) w.1 +
        fderiv ℝ (fderiv ℝ S) (t, z) (0, w) (1, 0) =
    inner ℝ (fderiv ℝ (pgrad (dirP n) S) (t, z) (1, c)) w.2 -
      inner ℝ c.2 (fderiv ℝ (pgrad (dirP n) S) (t, z) (0, w))
  rw [real_inner_comm _ c.1, real_inner_comm _ c.2, inner_fderiv_pgrad _ hs,
    inner_fderiv_pgrad _ hs, inner_fderiv_pgrad _ hs, inner_fderiv_pgrad _ hs]
  have h1 : ((0 : ℝ), w) = dirQ n w.1 + dirP n w.2 := by
    rw [dirQ_apply, dirP_apply, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero, zero_add]
  have h2 : ((1 : ℝ), c) = (1, 0) + (dirQ n c.1 + dirP n c.2) := by
    rw [dirQ_apply, dirP_apply, Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero,
      zero_add, add_zero, zero_add]
  have h3 : fderiv ℝ (fderiv ℝ S) (t, z) (0, w) (1, c) =
      fderiv ℝ (fderiv ℝ S) (t, z) (0, w) (1, 0) +
        (fderiv ℝ (fderiv ℝ S) (t, z) (0, w) (dirQ n c.1) +
          fderiv ℝ (fderiv ℝ S) (t, z) (0, w) (dirP n c.2)) := by
    rw [← map_add, ← map_add, ← h2]
  have h4 : fderiv ℝ (fderiv ℝ S) (t, z) (1, c) (0, w) =
      fderiv ℝ (fderiv ℝ S) (t, z) (1, c) (dirQ n w.1) +
        fderiv ℝ (fderiv ℝ S) (t, z) (1, c) (dirP n w.2) := by
    rw [← map_add, ← h1]
  rw [second_symm hs, h3] at h4
  linarith

/-- The derivative of `S` in the time. -/
theorem deriv_time_eq (h : DifferentiableAt ℝ S (t, z)) :
    deriv (fun s => S (s, z)) t = fderiv ℝ S (t, z) (1, 0) :=
  (HasFDerivAt.comp_hasDerivAt t (l := S) (f := fun s => (s, z)) h.hasFDerivAt
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))).deriv

/-- The new Hamiltonian function `K = H + ∂S/∂t` is differentiable, and its derivative is known in
the variables `(q, P)`. -/
theorem fderiv_newHamiltonian (h : IsGeneratingFamily S D) (hz : (t, z) ∈ D)
    {H K : ℝ × Vec n × Vec n → ℝ}
    (hH : DifferentiableAt ℝ (fun w => H (t, w)) (oldState (fun w => S (t, w)) z))
    (hK : ∀ w, (t, w) ∈ D → K (t, newState (fun w => S (t, w)) w) =
      H (t, oldState (fun w => S (t, w)) w) + deriv (fun s => S (s, w)) t) (w : Vec n × Vec n) :
    fderiv ℝ (fun w => K (t, w)) (newState (fun w => S (t, w)) z)
        (fderiv ℝ (pgrad (dirP n) S) (t, z) (0, w), w.2) =
      fderiv ℝ (fun w => H (t, w)) (oldState (fun w => S (t, w)) z)
        (w.1, fderiv ℝ (pgrad (dirQ n) S) (t, z) (0, w)) +
      fderiv ℝ (fderiv ℝ S) (t, z) (0, w) (1, 0) := by
  have hs := h.contDiffAt hz
  have hsl := h.slice t
  have hsz := hsl.contDiffAt (z := z) hz
  have hDt : {w | (t, w) ∈ D} ∈ 𝓝 z := hsl.isOpen.mem_nhds hz
  -- the right side as a function of `(q, P)`
  have h1 : HasFDerivAt (fun w => fderiv ℝ S (t, w) (1, 0))
      (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec n × Vec n))).comp
        (fderiv ℝ (fderiv ℝ S) (t, z))).comp (ContinuousLinearMap.inr ℝ ℝ (Vec n × Vec n))) z := by
    have h2 : HasFDerivAt (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S) (t, z)) (t, z) :=
      ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun p => fderiv ℝ S p (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec n × Vec n))).comp
          (fderiv ℝ (fderiv ℝ S) (t, z))) (t, z) :=
      HasFDerivAt.comp (g := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec n × Vec n)))
        (f := fderiv ℝ S) (t, z) (ContinuousLinearMap.hasFDerivAt _) h2
    exact HasFDerivAt.comp (g := fun p => fderiv ℝ S p (1, 0)) (f := fun w => (t, w)) z h3
      (hasFDerivAt_prodMk_right t z)
  have h4 := (HasFDerivAt.comp (g := fun w => H (t, w)) (f := oldState fun w => S (t, w)) z
    hH.hasFDerivAt (hasFDerivAt_oldState_slice hs)).add h1
  have h5 : HasFDerivAt (fun w => K (t, newState (fun w => S (t, w)) w)) _ z :=
    h4.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hDt fun w hw => by
      rw [hK w hw, deriv_time_eq ((h.contDiffAt hw).differentiableAt (by simp))]
      rfl)
  -- `K` is this function after the inverse of `(q, P) ↦ (Q, P)`
  obtain ⟨U, hU, hzU, hUD, G, hG⟩ := exists_local_isDiffeo hsl.isOpen hsl.contDiffOn_newState hz
    (newState_ker hsz (hsl.det_ne z hz))
  have hy : newState (fun w => S (t, w)) z ∈ newState (fun w => S (t, w)) '' U :=
    mem_image_of_mem _ hzU
  have h6 : HasFDerivAt G (fderiv ℝ G (newState (fun w => S (t, w)) z))
      (newState (fun w => S (t, w)) z) :=
    ((hG.smooth'.contDiffAt (hG.isOpen'.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have h7 : DifferentiableAt ℝ (fun w => K (t, w)) (newState (fun w => S (t, w)) z) := by
    have h8 : HasFDerivAt (fun w => K (t, newState (fun w => S (t, w)) w)) _
        (G (newState (fun w => S (t, w)) z)) := (hG.left_inv hzU).symm ▸ h5
    have h9 := HasFDerivAt.comp (g := fun w => K (t, newState (fun w => S (t, w)) w)) (f := G) _ h8
      h6
    refine (h9.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hG.isOpen'.mem_nhds hy)
      fun y hy' => ?_)).differentiableAt
    change K (t, y) = K (t, newState (fun w => S (t, w)) (G y))
    rw [hG.right_inv hy']
  have h10 := HasFDerivAt.comp (g := fun w => K (t, w)) (f := newState fun w => S (t, w)) z
    h7.hasFDerivAt (hasFDerivAt_newState_slice hs)
  exact congrArg (fun l : Vec n × Vec n →L[ℝ] ℝ => l w) (h10.unique h5)

/-- At each time, a curve `(q, P)` gives a solution of Hamilton's equations for `H` in the variables
`(q, p)` when it gives a solution for `K` in the variables `(Q, P)`, and conversely. -/
theorem motion_iff (h : IsGeneratingFamily S D) (hz : (t, z) ∈ D) {H K : ℝ × Vec n × Vec n → ℝ}
    (hH : DifferentiableAt ℝ (fun w => H (t, w)) (oldState (fun w => S (t, w)) z))
    (hK : ∀ w, (t, w) ∈ D → K (t, newState (fun w => S (t, w)) w) =
      H (t, oldState (fun w => S (t, w)) w) + deriv (fun s => S (s, w)) t) (c : Vec n × Vec n) :
    (∀ b, euclidForm n (c.1, fderiv ℝ (pgrad (dirQ n) S) (t, z) (1, c)) b =
        fderiv ℝ (fun w => H (t, w)) (oldState (fun w => S (t, w)) z) b) ↔
      ∀ b, euclidForm n (fderiv ℝ (pgrad (dirP n) S) (t, z) (1, c), c.2) b =
        fderiv ℝ (fun w => K (t, w)) (newState (fun w => S (t, w)) z) b := by
  have hs := h.contDiffAt hz
  have hsl := h.slice t
  have hsz := hsl.contDiffAt (z := z) hz
  have hd := hsl.det_ne z hz
  have key := fderiv_newHamiltonian h hz hH hK
  constructor
  · intro h1 b
    obtain ⟨w, hw⟩ := surj_of_ker (newState_ker hsz hd) b
    rw [(hasFDerivAt_newState_slice hs).fderiv] at hw
    have h2 : (fderiv ℝ (pgrad (dirP n) S) (t, z) (0, w), w.2) = b := hw
    rw [← h2, key w, ← h1, motion_identity hs]
  · intro h1 b
    obtain ⟨w, hw⟩ := surj_of_ker (oldState_ker hsz hd) b
    rw [(hasFDerivAt_oldState_slice hs).fderiv] at hw
    have h2 : (w.1, fderiv ℝ (pgrad (dirQ n) S) (t, z) (0, w)) = b := hw
    have h3 := motion_identity hs c w
    rw [h1, key w] at h3
    rw [← h2]
    exact add_right_cancel h3

/-- The solutions of Hamilton's equations in the variables `(q, p)` of `ℝⁿ × ℝⁿ`. -/
theorem isMotion_euclid_iff {O : Set (Vec n × Vec n)} (hO : IsOpen O) {H : ℝ × Vec n × Vec n → ℝ}
    {I : Set ℝ} {x : ℝ → Vec n × Vec n} : (euclidSpace O hO).IsMotion H I x ↔
      ∀ t ∈ I, x t ∈ O ∧ ∃ x', HasDerivAt x x' t ∧
        ∀ b, euclidForm n x' b = fderiv ℝ (fun w => H (t, w)) (x t) b := by
  constructor
  · intro h t ht
    exact ⟨(h t ht).1, _, (h t ht).2, fun b => (euclidSpace O hO).form_field (h t ht).1 _ b⟩
  · intro h t ht
    obtain ⟨h1, x', h2, h3⟩ := h t ht
    exact ⟨h1, h2.congr_deriv ((euclidSpace O hO).eq_field h1 h3)⟩

/-- The map `(t, q, P) ↦ (t, q, p)`. -/
noncomputable def oldPoint (S : ℝ × Vec n × Vec n → ℝ) (p : ℝ × Vec n × Vec n) :
    ℝ × Vec n × Vec n := (p.1, oldState (fun w => S (p.1, w)) p.2)

/-- The map `(t, q, P) ↦ (t, q, p)` is a diffeomorphism near each point. -/
theorem IsGeneratingFamily.exists_inverse (h : IsGeneratingFamily S D) {p : ℝ × Vec n × Vec n}
    (hp : p ∈ D) : ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ D ∧
      ∃ G, IsDiffeo (oldPoint S) G U (oldPoint S '' U) := by
  have hs : ∀ p ∈ D, ContDiffAt ℝ ∞ S p := fun p hp => h.contDiffAt hp
  have h1 : ContDiffOn ℝ ∞ (oldPoint S) D := fun q hq => by
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × Vec n × Vec n => gradFst (fun w => S (p.1, w)) p.2) q :=
      (contDiffAt_pgrad (dirQ n) (hs q hq)).congr_of_eventuallyEq (gradFst_near (hs q hq))
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × Vec n × Vec n => p.2.1) q := by fun_prop
    exact (contDiffAt_fst.prodMk (h3.prodMk h2)).contDiffWithinAt
  refine exists_local_isDiffeo h.isOpen h1 hp fun v hv => ?_
  have h4 : HasFDerivAt (oldPoint S) (fderiv ℝ (oldPoint S) p) p :=
    ((h1.contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h5 : HasFDerivAt (fun q => (oldPoint S q).1)
      ((ContinuousLinearMap.fst ℝ ℝ (Vec n × Vec n)).comp (fderiv ℝ (oldPoint S) p)) p :=
    HasFDerivAt.comp (g := Prod.fst) (f := oldPoint S) p hasFDerivAt_fst h4
  have h6 : v.1 = 0 := by
    have h7 := congrArg (fun l : ℝ × Vec n × Vec n →L[ℝ] ℝ => l v)
      (h5.unique (hasFDerivAt_fst (p := p)))
    change (fderiv ℝ (oldPoint S) p v).1 = v.1 at h7
    rw [← h7, hv]
    rfl
  have h8 : HasFDerivAt (oldState fun w => S (p.1, w)) ((ContinuousLinearMap.snd ℝ ℝ
      (Vec n × Vec n)).comp ((fderiv ℝ (oldPoint S) p).comp
        (ContinuousLinearMap.inr ℝ ℝ (Vec n × Vec n)))) p.2 :=
    HasFDerivAt.comp (g := Prod.snd) (f := fun w => oldPoint S (p.1, w)) p.2 hasFDerivAt_snd
      (HasFDerivAt.comp (g := oldPoint S) (f := fun w => (p.1, w)) p.2 h4
        (hasFDerivAt_prodMk_right p.1 p.2))
  have h9 : v.2 = 0 := by
    refine oldState_ker ((h.slice p.1).contDiffAt (z := p.2) hp) (h.det_ne p hp) v.2 ?_
    rw [h8.fderiv]
    have h10 : ((0 : ℝ), v.2) = v := Prod.ext h6.symm rfl
    change (fderiv ℝ (oldPoint S) p (0, v.2)).2 = 0
    rw [h10, hv]
    rfl
  exact Prod.ext h6 h9

/-- When `(q, p)` is differentiable in the time and `P` is continuous, `(q, P)` is differentiable
in the time. -/
theorem exists_hasDerivAt_lift (h : IsGeneratingFamily S D) {x c : ℝ → Vec n × Vec n}
    (hD : (t, c t) ∈ D) (hx : DifferentiableAt ℝ x t) (hc : ContinuousAt c t)
    (hxc : ∀ᶠ s in 𝓝 t, oldState (fun w => S (s, w)) (c s) = x s) : ∃ c', HasDerivAt c c' t := by
  obtain ⟨U, hU, hpU, -, G, hG⟩ := h.exists_inverse hD
  have h1 : ∀ᶠ s in 𝓝 t, c s = (G (s, x s)).2 := by
    have h2 : ContinuousAt (fun s => (s, c s)) t := continuousAt_id.prodMk hc
    filter_upwards [hxc, h2.eventually (hU.mem_nhds hpU)] with s h3 h4
    have h5 : oldPoint S (s, c s) = (s, x s) := Prod.ext rfl h3
    rw [← h5, hG.left_inv h4]
  have h6 : oldPoint S (t, c t) = (t, x t) := Prod.ext rfl hxc.self_of_nhds
  have h7 : DifferentiableAt ℝ G (t, x t) := by
    rw [← h6]
    exact (hG.smooth'.contDiffAt (hG.isOpen'.mem_nhds (mem_image_of_mem _ hpU))).differentiableAt
      (by simp)
  have h8 : HasDerivAt (fun s => (s, x s)) ((1 : ℝ), deriv x t) t :=
    (hasDerivAt_id t).prodMk hx.hasDerivAt
  have h9 : HasDerivAt (fun s => G (s, x s)) (fderiv ℝ G (t, x t) (1, deriv x t)) t :=
    HasFDerivAt.comp_hasDerivAt t (l := G) (f := fun s => (s, x s)) h7.hasFDerivAt h8
  have h10 : HasDerivAt (fun s => (G (s, x s)).2) (fderiv ℝ G (t, x t) (1, deriv x t)).2 t :=
    HasFDerivAt.comp_hasDerivAt t (l := Prod.snd) (f := fun s => G (s, x s)) hasFDerivAt_snd h9
  exact ⟨_, h10.congr_of_eventuallyEq h1⟩

/-- Near a time at which the state is `(q, ∂S/∂q)`, a curve of states has a continuous `P`. -/
theorem exists_lift (h : IsGeneratingFamily S D) {x : ℝ → Vec n × Vec n} (hz : (t, z) ∈ D)
    (hx : ∀ᶠ s in 𝓝 t, ContinuousAt x s) (hxt : x t = oldState (fun w => S (t, w)) z) :
    ∃ c : ℝ → Vec n × Vec n, c t = z ∧ ∀ᶠ s in 𝓝 t, ContinuousAt c s ∧ (s, c s) ∈ D ∧
      oldState (fun w => S (s, w)) (c s) = x s := by
  obtain ⟨U, hU, hpU, hUD, G, hG⟩ := h.exists_inverse hz
  have h1 : (t, x t) = oldPoint S (t, z) := Prod.ext rfl hxt
  have h2 : (t, x t) ∈ oldPoint S '' U := h1 ▸ mem_image_of_mem _ hpU
  refine ⟨fun s => (G (s, x s)).2, ?_, ?_⟩
  · change (G (t, x t)).2 = z
    rw [h1, hG.left_inv hpU]
  · have h3 : ContinuousAt (fun s => (s, x s)) t := continuousAt_id.prodMk hx.self_of_nhds
    filter_upwards [hx, h3.eventually (hG.isOpen'.mem_nhds h2)] with s h4 h5
    have h6 : oldPoint S (G (s, x s)) = (s, x s) := hG.right_inv h5
    have h7 : (G (s, x s)).1 = s := (Prod.ext_iff.mp h6).1
    have h8 : (s, (G (s, x s)).2) = G (s, x s) := Prod.ext h7.symm rfl
    have h9 : ContinuousAt (fun s => (s, x s)) s := continuousAt_id.prodMk h4
    have h10 : ContinuousAt (fun s => G (s, x s)) s :=
      ContinuousAt.comp (g := G) (f := fun s => (s, x s))
        (hG.smooth'.contDiffAt (hG.isOpen'.mem_nhds h5)).continuousAt h9
    refine ⟨continuousAt_snd.comp h10, ?_, ?_⟩
    · rw [h8]
      exact hUD (hG.mapsTo' h5)
    · have h11 := congrArg Prod.snd h6
      change oldState (fun w => S ((G (s, x s)).1, w)) (G (s, x s)).2 = x s at h11
      rwa [h7] at h11

/-- Let `S(q, P, t)` generate `Φ_t`, and let `H(q, p, t)` be a Hamiltonian function. Then `Φ_t`
carries the solutions of Hamilton's equations for `H` to the solutions for `K = H + ∂S/∂t`, where
the right side is taken at `(q, P, t)` and is then written in `(Q, P, t)`.

In Lean: `y(t) = Φ_t(x(t))` is given by the relation that `S(·, ·, t)` generates, and its component
`P` is continuous. The time is the first variable of `S`, `H` and `K`. -/
@[book "prop:hjac-time"]
theorem new_hamiltonian (h : IsGeneratingFamily S D) {I : Set ℝ} (hI : IsOpen I)
    {O : Set (Vec n × Vec n)} (hO : IsOpen O) {H K : ℝ × Vec n × Vec n → ℝ}
    (hH : ∀ t ∈ I, DifferentiableOn ℝ (fun w => H (t, w)) O)
    (hK : ∀ t w, (t, w) ∈ D → K (t, newState (fun w => S (t, w)) w) =
      H (t, oldState (fun w => S (t, w)) w) + deriv (fun s => S (s, w)) t)
    {x y : ℝ → Vec n × Vec n} (hx : (euclidSpace O hO).IsMotion H I x)
    (hxy : ∀ t ∈ I, GeneratedRelation (fun w => S (t, w)) {w | (t, w) ∈ D} (x t) (y t))
    (hy : ContinuousOn (fun t => (y t).2) I) :
    (euclidSpace univ isOpen_univ).IsMotion K I y := by
  rw [isMotion_euclid_iff] at hx ⊢
  intro t ht
  obtain ⟨h1, x', h2, h3⟩ := hx t ht
  have hold : ∀ s ∈ I, oldState (fun w => S (s, w)) ((x s).1, (y s).2) = x s := fun s hs =>
    Prod.ext rfl (hxy s hs).2.1.symm
  have hnew : ∀ s ∈ I, newState (fun w => S (s, w)) ((x s).1, (y s).2) = y s := fun s hs =>
    Prod.ext (hxy s hs).2.2.symm rfl
  have hzD : (t, (x t).1, (y t).2) ∈ D := (hxy t ht).1
  obtain ⟨c', hc⟩ := exists_hasDerivAt_lift h (c := fun s => ((x s).1, (y s).2)) hzD
    h2.differentiableAt ((continuousAt_fst.comp h2.continuousAt).prodMk
      (hy.continuousAt (hI.mem_nhds ht))) (Filter.eventually_of_mem (hI.mem_nhds ht) hold)
  obtain ⟨h4, h5⟩ := hasDerivAt_states (h.contDiffAt hzD) hc
  have h6 := h2.unique (h4.congr_of_eventuallyEq
    (Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs => (hold s hs).symm))
  have h7 := motion_iff h hzD (H := H) (K := K) (by
    rw [hold t ht]
    exact (hH t ht).differentiableAt (hO.mem_nhds h1)) (hK t) c'
  rw [hold t ht, hnew t ht] at h7
  rw [h6] at h3
  exact ⟨mem_univ _, _, h5.congr_of_eventuallyEq
    (Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs => (hnew s hs).symm), h7.mp h3⟩

end TimeDependent

/-! ### The equation of Hamilton and Jacobi -/

section Equation

variable {n : ℕ}

/-- Let `H(q, p, t)` be a Hamiltonian function. The **Hamilton-Jacobi equation** for a function
`S(q, t)` is `∂S/∂t + H(q, ∂S/∂q, t) = 0`.

In Lean: the time is the first variable of `S` and `H`, and the equation is required on a set
`D`. -/
@[book "def:hjac-equation"]
def IsHJSolution (H : ℝ × Vec n × Vec n → ℝ) (S : ℝ × Vec n → ℝ) (D : Set (ℝ × Vec n)) : Prop :=
  ∀ t q, (t, q) ∈ D →
    deriv (fun s => S (s, q)) t + H (t, q, gradient (fun q => S (t, q)) q) = 0

/-- If `H` does not depend on `t`, the stationary equation for a function `S(q)` and a number `E` is
`H(q, ∂S/∂q) = E`. -/
@[book "def:hjac-equation"]
def IsStationarySolution (H : Vec n × Vec n → ℝ) (S : Vec n → ℝ) (E : ℝ) (V : Set (Vec n)) :
    Prop := ∀ q ∈ V, H (q, gradient S q) = E

/-- A **complete integral** of the Hamilton-Jacobi equation is a smooth function `S(q, P, t)` on an
open set of `ℝⁿ × ℝⁿ × ℝ` that solves the equation for each fixed `P` and satisfies
`det(∂²S/∂qⁱ∂P_j) ≠ 0`. -/
@[book "def:hjac-complete-integral"]
structure IsCompleteIntegral (H : ℝ × Vec n × Vec n → ℝ) (S : ℝ × Vec n × Vec n → ℝ)
    (D : Set (ℝ × Vec n × Vec n)) : Prop extends IsGeneratingFamily S D where
  solves : ∀ P, IsHJSolution H (fun p => S (p.1, p.2, P)) {p | (p.1, p.2, P) ∈ D}

/-- A complete integral of the stationary equation is a smooth function `S(q, P)` with
`det(∂²S/∂qⁱ∂P_j) ≠ 0` and with a function `K` such that `H(q, ∂S/∂q(q, P)) = K(P)`. -/
@[book "def:hjac-complete-integral"]
structure IsStationaryCompleteIntegral (H : Vec n × Vec n → ℝ) (S : Vec n × Vec n → ℝ)
    (K : Vec n → ℝ) (D : Set (Vec n × Vec n)) : Prop extends IsGenerating S D where
  solves : ∀ P, IsStationarySolution H (fun q => S (q, P)) (K P) {q | (q, P) ∈ D}

theorem IsCompleteIntegral.zero_eq {H S : ℝ × Vec n × Vec n → ℝ} {D : Set (ℝ × Vec n × Vec n)}
    (h : IsCompleteIntegral H S D) (t : ℝ) (w : Vec n × Vec n) (hw : (t, w) ∈ D) :
    (0 : ℝ) = H (t, oldState (fun w => S (t, w)) w) + deriv (fun s => S (s, w)) t := by
  rw [add_comm]
  exact (h.solves w.2 t w.1 hw).symm

/-- **Jacobi's theorem.** 1. Let `S(q, P, t)` be a complete integral of the Hamilton-Jacobi
equation. Let `P` and `Q` be constant, and let `q(t)` be a `C¹` curve with
`∂S/∂P_i (q(t), P, t) = Qⁱ`. Then `q(t)` and `p(t) = ∂S/∂q (q(t), P, t)` solve Hamilton's equations.

In Lean: `q(t)` is only differentiable. -/
@[book "thm:hjac-jacobi"]
theorem jacobi_motion {H S : ℝ × Vec n × Vec n → ℝ} {D : Set (ℝ × Vec n × Vec n)}
    (h : IsCompleteIntegral H S D) {I : Set ℝ} (hI : IsOpen I) {O : Set (Vec n × Vec n)}
    (hO : IsOpen O) (hH : ∀ t ∈ I, DifferentiableOn ℝ (fun w => H (t, w)) O) {P Q : Vec n}
    {q : ℝ → Vec n} (hq : ∀ t ∈ I, DifferentiableAt ℝ q t) (hD : ∀ t ∈ I, (t, q t, P) ∈ D)
    (hqO : ∀ t ∈ I, (q t, gradFst (fun w => S (t, w)) (q t, P)) ∈ O)
    (hQ : ∀ t ∈ I, gradSnd (fun w => S (t, w)) (q t, P) = Q) :
    (euclidSpace O hO).IsMotion H I fun t => (q t, gradFst (fun w => S (t, w)) (q t, P)) := by
  rw [isMotion_euclid_iff]
  intro t ht
  have hc : HasDerivAt (fun s => (q s, P)) (deriv q t, (0 : Vec n)) t :=
    (hq t ht).hasDerivAt.prodMk (hasDerivAt_const t P)
  obtain ⟨h1, h2⟩ := hasDerivAt_states (h.contDiffAt (hD t ht)) hc
  refine ⟨hqO t ht, _, h1, ?_⟩
  have h3 : HasDerivAt (fun s => newState (fun w => S (s, w)) (q s, P)) 0 t :=
    (hasDerivAt_const t (Q, P)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs => Prod.ext (hQ s hs) rfl)
  refine (motion_iff h.toIsGeneratingFamily (hD t ht) (H := H) (K := fun _ => 0)
    ((hH t ht).differentiableAt (hO.mem_nhds (hqO t ht))) (h.zero_eq t) _).mpr fun b => ?_
  rw [h2.unique h3, map_zero, fderiv_fun_const]
  rfl

/-- A solution of Hamilton's equations for a function that is constant is constant. -/
theorem hasDerivAt_zero_of_isMotion {I : Set ℝ} {y : ℝ → Vec n × Vec n}
    (hy : (euclidSpace univ isOpen_univ).IsMotion (fun _ => (0 : ℝ)) I y) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt y 0 t := by
  obtain ⟨-, y', h1, h2⟩ := (isMotion_euclid_iff isOpen_univ).mp hy t ht
  refine h1.congr_deriv ((euclidSpace (n := n) univ isOpen_univ).nondeg 0 (mem_univ _) y'
    fun b => ?_)
  rw [fderiv_fun_const] at h2
  exact h2 b

/-- **Jacobi's theorem.** 2. Let `(q₀, P, t₀)` be a point where `S` is defined, and let
`p₀ = ∂S/∂q (q₀, P, t₀)`. Then the motion with `q(t₀) = q₀` and `p(t₀) = p₀` satisfies
`∂S/∂P_i (q(t), P, t) = Qⁱ` for `t` near `t₀`, with constants `Qⁱ`. -/
@[book "thm:hjac-jacobi"]
theorem jacobi_every_motion {H S : ℝ × Vec n × Vec n → ℝ} {D : Set (ℝ × Vec n × Vec n)}
    (h : IsCompleteIntegral H S D) {I : Set ℝ} (hI : IsOpen I) {O : Set (Vec n × Vec n)}
    (hO : IsOpen O) (hH : ∀ t ∈ I, DifferentiableOn ℝ (fun w => H (t, w)) O)
    {x : ℝ → Vec n × Vec n} (hx : (euclidSpace O hO).IsMotion H I x) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {q₀ P : Vec n} (hz : (t₀, q₀, P) ∈ D)
    (hx₀ : x t₀ = (q₀, gradFst (fun w => S (t₀, w)) (q₀, P))) :
    ∃ Q : Vec n, ∀ᶠ t in 𝓝 t₀, (t, (x t).1, P) ∈ D ∧
      gradSnd (fun w => S (t, w)) ((x t).1, P) = Q ∧
      gradFst (fun w => S (t, w)) ((x t).1, P) = (x t).2 := by
  have hxc : ∀ᶠ s in 𝓝 t₀, ContinuousAt x s :=
    Filter.eventually_of_mem (hI.mem_nhds ht₀) fun s hs => (hx s hs).2.continuousAt
  obtain ⟨c, hc₀, hc⟩ := exists_lift h.toIsGeneratingFamily hz hxc hx₀
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hc.and (hI.mem_nhds ht₀))
  have hbo : IsOpen (Metric.ball t₀ ε) := Metric.isOpen_ball
  have h1 : ∀ s ∈ Metric.ball t₀ ε, ((x s).1, (c s).2) = c s := fun s hs =>
    Prod.ext (congrArg Prod.fst (hb s hs).1.2.2).symm rfl
  have h2 := new_hamiltonian h.toIsGeneratingFamily hbo hO (K := fun _ => 0)
    (fun s hs => hH s (hb s hs).2) h.zero_eq (fun s hs => hx s (hb s hs).2)
    (y := fun s => newState (fun w => S (s, w)) (c s)) (fun s hs => by
      change ((x s).1, (c s).2) ∈ {w | (s, w) ∈ D} ∧
        (x s).2 = gradFst (fun w => S (s, w)) ((x s).1, (c s).2) ∧
        gradSnd (fun w => S (s, w)) (c s) = gradSnd (fun w => S (s, w)) ((x s).1, (c s).2)
      rw [h1 s hs]
      exact ⟨(hb s hs).1.2.1, (congrArg Prod.snd (hb s hs).1.2.2).symm, rfl⟩)
    (fun s hs => (continuousAt_snd.comp (hb s hs).1.1).continuousWithinAt)
  have h3 : ∀ s ∈ Metric.ball t₀ ε, newState (fun w => S (s, w)) (c s) =
      newState (fun w => S (t₀, w)) (c t₀) := fun s hs =>
    eq_of_hasDerivAt_zero hbo (convex_ball t₀ ε).isPreconnected
      (fun r hr => hasDerivAt_zero_of_isMotion h2 hr) hs (Metric.mem_ball_self hε)
  refine ⟨gradSnd (fun w => S (t₀, w)) (q₀, P),
    Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hε) fun s hs => ?_⟩
  have h4 : (c s).2 = P := by
    have h5 : (c s).2 = (c t₀).2 := (Prod.ext_iff.mp (h3 s hs)).2
    rw [h5, hc₀]
  have h6 : ((x s).1, P) = c s := by
    rw [← h4]
    exact h1 s hs
  have h7 : gradSnd (fun w => S (s, w)) (c s) = gradSnd (fun w => S (t₀, w)) (c t₀) :=
    congrArg Prod.fst (h3 s hs)
  rw [h6]
  refine ⟨(hb s hs).1.2.1, ?_, congrArg Prod.snd (hb s hs).1.2.2⟩
  rw [h7, hc₀]

/-- **Jacobi's theorem.** 3. Let `S(q, P)` be a complete integral of the stationary equation with
`K(P)`. Then the canonical maps generated by `S` carry `H` to `K(P)`. Along each motion `P` is
constant, and `∂S/∂P_i (q(t), P) = Qⁱ(0) + ∂K/∂P_i (P) t`.

In Lean: `y(t) = (Q(t), P(t))` is given by the relation that `S` generates, with a continuous
`P(t)`, and the initial time is any `s`. -/
@[book "thm:hjac-jacobi"]
theorem jacobi_stationary {H S : Vec n × Vec n → ℝ} {K : Vec n → ℝ} {D : Set (Vec n × Vec n)}
    (h : IsStationaryCompleteIntegral H S K D) :
    (∀ x y, GeneratedRelation S D x y → H x = K y.2) ∧
    ∀ (O : Set (Vec n × Vec n)) (hO : IsOpen O) (I : Set ℝ) (x y : ℝ → Vec n × Vec n),
      DifferentiableOn ℝ H O → IsOpen I → IsPreconnected I →
      (euclidSpace O hO).IsMotion (fun p => H p.2) I x →
      (∀ t ∈ I, GeneratedRelation S D (x t) (y t)) → ContinuousOn (fun t => (y t).2) I →
      ∀ s ∈ I, ∀ t ∈ I, (y t).2 = (y s).2 ∧
        gradSnd S ((x t).1, (y s).2) = (y s).1 + (t - s) • gradient K (y s).2 := by
  have hHK : ∀ w ∈ D, H (oldState S w) = K w.2 := fun w hw => h.solves w.2 w.1 hw
  refine ⟨fun x y hxy => ?_, ?_⟩
  · have h1 := hHK _ hxy.1
    have h2 : oldState S (x.1, y.2) = x := Prod.ext rfl hxy.2.1.symm
    rwa [h2] at h1
  · intro O hO I x y hH hI hc hx hxy hy s hs t ht
    have h1 := new_hamiltonian h.toIsGenerating.family hI hO (H := fun p => H p.2)
      (K := fun p => K p.2.2) (fun _ _ => hH) (fun r w hw => by
        change K w.2 = H (oldState S w) + deriv (fun _ => S w) r
        rw [deriv_const, add_zero, hHK w hw.2]) hx (y := y) (fun r hr =>
          ⟨⟨mem_univ _, (hxy r hr).1⟩, (hxy r hr).2⟩) hy
    have h2 : ∀ r ∈ I, HasDerivAt y (gradient K (y r).2, 0) r := by
      intro r hr
      obtain ⟨-, y', h3, h4⟩ := (isMotion_euclid_iff isOpen_univ).mp h1 r hr
      refine h3.congr_deriv ?_
      -- `K` is differentiable, because `K(P) = H(q, ∂S/∂q)`
      have hz := (hxy r hr).1
      have hKd : DifferentiableAt ℝ K (y r).2 := by
        have h5 : oldState S ((x r).1, (y r).2) = x r := Prod.ext rfl (hxy r hr).2.1.symm
        have h6 : DifferentiableAt ℝ (fun P => H (oldState S ((x r).1, P))) (y r).2 := by
          have h7 : HasFDerivAt H (fderiv ℝ H (x r)) (oldState S ((x r).1, (y r).2)) := by
            rw [h5]
            exact (hH.differentiableAt (hO.mem_nhds (hx r hr).1)).hasFDerivAt
          exact (HasFDerivAt.comp (g := H) (f := fun P => oldState S ((x r).1, P)) _ h7
            (HasFDerivAt.comp (g := oldState S) (f := fun P => ((x r).1, P)) _
              (hasFDerivAt_oldState (h.toIsGenerating.contDiffAt hz))
              (hasFDerivAt_prodMk_right _ _))).differentiableAt
        refine h6.congr_of_eventuallyEq ?_
        have h8 : ContinuousAt (fun P => ((x r).1, P)) (y r).2 := by fun_prop
        filter_upwards [h8.eventually (h.isOpen.mem_nhds hz)] with P hP
        exact (hHK _ hP).symm
      have h9 : HasFDerivAt (fun w : Vec n × Vec n => K w.2)
          ((fderiv ℝ K (y r).2).comp (ContinuousLinearMap.snd ℝ (Vec n) (Vec n))) (y r) :=
        HasFDerivAt.comp (g := K) (f := Prod.snd) (y r) hKd.hasFDerivAt hasFDerivAt_snd
      have h10 : ∀ b : Vec n × Vec n,
          inner ℝ y'.1 b.2 - inner ℝ y'.2 b.1 = fderiv ℝ K (y r).2 b.2 :=
        fun b => by
          have h11 := h4 b
          rw [euclidForm_apply] at h11
          rw [h11]
          exact congrArg (fun l : Vec n × Vec n →L[ℝ] ℝ => l b) h9.fderiv
      refine Prod.ext (ext_inner_right ℝ fun b => ?_) (ext_inner_right ℝ fun a => ?_)
      · have h12 := h10 (0, b)
        rw [inner_zero_right, sub_zero] at h12
        change inner ℝ y'.1 b = inner ℝ (gradient K (y r).2) b
        rw [h12, gradient, InnerProductSpace.toDual_symm_apply]
      · have h12 := h10 (a, 0)
        rw [inner_zero_right, map_zero, zero_sub, neg_eq_zero] at h12
        change inner ℝ y'.2 a = inner ℝ (0 : Vec n) a
        rw [h12, inner_zero_left]
    have h13 : ∀ r ∈ I, (y r).2 = (y s).2 := fun r hr =>
      eq_of_hasDerivAt_zero hI hc (f := fun r => (y r).2) (fun u hu =>
        HasFDerivAt.comp_hasDerivAt u (l := Prod.snd) (f := y) hasFDerivAt_snd (h2 u hu)) hr hs
    have h14 : ∀ r ∈ I, HasDerivAt (fun r => (y r).1) (gradient K (y s).2) r := fun r hr => by
      rw [← h13 r hr]
      exact HasFDerivAt.comp_hasDerivAt r (l := Prod.fst) (f := y) hasFDerivAt_fst (h2 r hr)
    have h15 := eq_add_of_hasDerivAt_const hI hc h14 hs ht
    refine ⟨h13 t ht, ?_⟩
    rw [← h13 t ht, ← (hxy t ht).2.2, h13 t ht]
    exact h15

end Equation

/-! ### Tools: an implicit function and an integral with a moving end -/

section Implicit

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ ψ : ℝ × Y → ℝ}
  {O N : Set (ℝ × Y)}

/-- Near a point with `∂φ/∂p ≠ 0` the equation `φ(p, y) = e` has a smooth solution
`p = ψ(e, y)`. -/
theorem exists_implicit [FiniteDimensional ℝ Y] (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O) {p₀ : ℝ}
    {y₀ : Y} (h₀ : (p₀, y₀) ∈ O) (hd : fderiv ℝ φ (p₀, y₀) (1, 0) ≠ 0) :
    ∃ (N : Set (ℝ × Y)) (ψ : ℝ × Y → ℝ), IsOpen N ∧ (φ (p₀, y₀), y₀) ∈ N ∧ ContDiffOn ℝ ∞ ψ N ∧
      ψ (φ (p₀, y₀), y₀) = p₀ ∧ ∀ x ∈ N, (ψ x, x.2) ∈ O ∧ φ (ψ x, x.2) = x.1 := by
  have hat : HasFDerivAt φ (fderiv ℝ φ (p₀, y₀)) (p₀, y₀) :=
    ((hφ.contDiffAt (hO.mem_nhds h₀)).differentiableAt (by simp)).hasFDerivAt
  have hΘ : HasFDerivAt (fun z : ℝ × Y => (φ z, z.2))
      ((fderiv ℝ φ (p₀, y₀)).prod (ContinuousLinearMap.snd ℝ ℝ Y)) (p₀, y₀) :=
    hat.prodMk hasFDerivAt_snd
  obtain ⟨U, hU, hzU, hUO, G, hG⟩ := exists_local_isDiffeo hO (f := fun z : ℝ × Y => (φ z, z.2))
    (hφ.prodMk contDiffOn_snd) h₀ (fun v hv => by
      rw [hΘ.fderiv] at hv
      have h1 : v.2 = 0 := congrArg Prod.snd hv
      have h2 : fderiv ℝ φ (p₀, y₀) v = 0 := congrArg Prod.fst hv
      have h3 : v = v.1 • ((1 : ℝ), (0 : Y)) := by
        refine Prod.ext ?_ ?_
        · change v.1 = v.1 * 1
          rw [mul_one]
        · change v.2 = v.1 • (0 : Y)
          rw [h1, smul_zero]
      rw [h3, map_smul, smul_eq_mul] at h2
      exact Prod.ext ((mul_eq_zero.mp h2).resolve_right hd) h1)
  refine ⟨_, fun x => (G x).1, hG.isOpen', mem_image_of_mem _ hzU,
    contDiff_fst.comp_contDiffOn hG.smooth', congrArg Prod.fst (hG.left_inv hzU), fun x hx => ?_⟩
  have h1 : (φ (G x), (G x).2) = x := hG.right_inv hx
  have h2 : ((G x).1, x.2) = G x := Prod.ext rfl (congrArg Prod.snd h1).symm
  rw [h2]
  exact ⟨hUO (hG.mapsTo' hx), congrArg Prod.fst h1⟩

/-- The derivative of an implicit function. -/
theorem implicit_deriv (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O) (hN : IsOpen N)
    (hψ : ContDiffOn ℝ ∞ ψ N) (h : ∀ x ∈ N, (ψ x, x.2) ∈ O ∧ φ (ψ x, x.2) = x.1) {x : ℝ × Y}
    (hx : x ∈ N) (e : ℝ) (η : Y) :
    fderiv ℝ ψ x (e, η) * fderiv ℝ φ (ψ x, x.2) (1, 0) + fderiv ℝ φ (ψ x, x.2) (0, η) = e := by
  have h0 : HasFDerivAt φ (fderiv ℝ φ (ψ x, x.2)) (ψ x, x.2) :=
    ((hφ.contDiffAt (hO.mem_nhds (h x hx).1)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
    ((hψ.contDiffAt (hN.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℝ × Y => (ψ x, x.2))
      ((fderiv ℝ ψ x).prod (ContinuousLinearMap.snd ℝ ℝ Y)) x := h1.prodMk hasFDerivAt_snd
  have h3 := HasFDerivAt.comp (g := φ) (f := fun x : ℝ × Y => (ψ x, x.2)) x h0 h2
  have h4 : HasFDerivAt (fun y : ℝ × Y => y.1) _ x :=
    h3.congr_of_eventuallyEq (eventuallyEq_of_mem (hN.mem_nhds hx) fun y hy => (h y hy).2.symm)
  have h5 : fderiv ℝ φ (ψ x, x.2) (fderiv ℝ ψ x (e, η), η) = e :=
    congrArg (fun l : ℝ × Y →L[ℝ] ℝ => l (e, η)) (h4.unique hasFDerivAt_fst)
  have h6 : (fderiv ℝ ψ x (e, η), η) = fderiv ℝ ψ x (e, η) • ((1 : ℝ), (0 : Y)) + (0, η) := by
    refine Prod.ext ?_ ?_
    · change fderiv ℝ ψ x (e, η) = fderiv ℝ ψ x (e, η) * 1 + 0
      rw [mul_one, add_zero]
    · change η = fderiv ℝ ψ x (e, η) • (0 : Y) + η
      rw [smul_zero, zero_add]
  rw [h6, map_add, map_smul, smul_eq_mul] at h5
  exact h5

end Implicit

section MovingEnd

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : X × ℝ → ℝ} {W : Set (X × ℝ)}
  {t₀ : ℝ} {z : X × ℝ}

/-- The integral of `g(x, s)` over `s` from `t₀` to `τ`, as a function of `(x, τ)`. -/
noncomputable def endInt (g : X × ℝ → ℝ) (t₀ : ℝ) (z : X × ℝ) : ℝ := ∫ s in t₀..z.2, g (z.1, s)

/-- The points `(x, τ)` for which the whole path of integration lies in `W`. -/
def pathSet (W : Set (X × ℝ)) (t₀ : ℝ) : Set (X × ℝ) :=
  {z | ∀ u ∈ Icc (0 : ℝ) 1, (z.1, t₀ + (z.2 - t₀) * u) ∈ W}

omit [NormedSpace ℝ X] in
theorem isOpen_pathSet (hW : IsOpen W) : IsOpen (pathSet W t₀) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have h1 : Continuous fun p : (X × ℝ) × ℝ => (p.1.1, t₀ + (p.1.2 - t₀) * p.2) := by fun_prop
  exact isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := z) (K := Icc (0 : ℝ) 1)
    (P := fun z u => (z.1, t₀ + (z.2 - t₀) * u) ∈ W) fun u hu =>
      h1.continuousAt.eventually (hW.mem_nhds (hz u hu))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem mem_pathSet_iff : z ∈ pathSet W t₀ ↔ ∀ s ∈ uIcc t₀ z.2, (z.1, s) ∈ W := by
  constructor
  · intro hz s hs
    rw [← segment_eq_uIcc, segment_eq_image'] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    have h1 := hz u hu
    rw [mul_comm] at h1
    exact h1
  · intro hz u hu
    refine hz _ ?_
    rw [← segment_eq_uIcc, segment_eq_image']
    refine ⟨u, hu, ?_⟩
    change t₀ + u * (z.2 - t₀) = _
    rw [mul_comm]

theorem contDiffOn_endInt (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) :
    ContDiffOn ℝ ∞ (endInt g t₀) (pathSet W t₀) := by
  have h1 : ContDiffOn ℝ ∞ (Function.uncurry fun (z : X × ℝ) (u : ℝ) =>
      g (z.1, t₀ + (z.2 - t₀) * u)) (pathSet W t₀ ×ˢ uIcc (0 : ℝ) 1) := by
    have h2 : ContDiff ℝ ∞ fun p : (X × ℝ) × ℝ => (p.1.1, t₀ + (p.1.2 - t₀) * p.2) := by fun_prop
    refine ContDiffOn.comp (g := g)
      (f := fun p : (X × ℝ) × ℝ => (p.1.1, t₀ + (p.1.2 - t₀) * p.2)) hg h2.contDiffOn ?_
    intro p hp
    have h3 := hp.2
    rw [uIcc_of_le zero_le_one] at h3
    exact hp.1 _ h3
  have h2 : ContDiffOn ℝ ∞ (fun z : X × ℝ => ∫ u in (0 : ℝ)..1, g (z.1, t₀ + (z.2 - t₀) * u))
      (pathSet W t₀) :=
    ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume) (isOpen_pathSet hW) h1
  have h3 : ContDiff ℝ ∞ fun z : X × ℝ => z.2 - t₀ := by fun_prop
  refine (h3.contDiffOn.mul h2).congr fun z _ => ?_
  have h4 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun s => g (z.1, s)) (z.2 - t₀) t₀
  rw [mul_zero, add_zero, mul_one, add_sub_cancel] at h4
  exact h4.symm

theorem hasFDerivAt_slice (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) {x : X} {s : ℝ}
    (h : (x, s) ∈ W) :
    HasFDerivAt (fun y => g (y, s)) ((fderiv ℝ g (x, s)).comp (ContinuousLinearMap.inl ℝ X ℝ)) x :=
  HasFDerivAt.comp (g := g) (f := fun y => (y, s)) x
    ((hg.contDiffAt (hW.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
    (hasFDerivAt_prodMk_left x s)

/-- The derivative of an integral with a parameter and with a moving end. -/
theorem fderiv_endInt (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) (hz : z ∈ pathSet W t₀) (h : X)
    (r : ℝ) : fderiv ℝ (endInt g t₀) z (h, r) =
      (∫ s in t₀..z.2, fderiv ℝ g (z.1, s) (h, 0)) + r * g z := by
  have hO := isOpen_pathSet (t₀ := t₀) hW
  have hF : HasFDerivAt (endInt g t₀) (fderiv ℝ (endInt g t₀) z) z :=
    (((contDiffOn_endInt hW hg).contDiffAt (hO.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have hd : ContinuousOn (fderiv ℝ g) W := hg.continuousOn_fderiv_of_isOpen hW (by simp)
  have hzW := mem_pathSet_iff.mp hz
  -- the parameter
  have hu : {x | (x, z.2) ∈ pathSet W t₀} ∈ 𝓝 z.1 := by
    have h1 : ContinuousAt (fun x : X => (x, z.2)) z.1 := by fun_prop
    exact h1.eventually (hO.mem_nhds hz)
  have hmem : ∀ p ∈ {x | (x, z.2) ∈ pathSet W t₀} ×ˢ uIcc t₀ z.2, p ∈ W := fun p hp =>
    mem_pathSet_iff.mp hp.1 p.2 hp.2
  have hcl : ContinuousOn (fun p : X × ℝ =>
      (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ X ℝ)) W := hd.clm_comp continuousOn_const
  have h2 : HasFDerivAt (fun x => ∫ s in t₀..z.2, g (x, s))
      (∫ s in t₀..z.2, fderiv ℝ (fun x => g (x, s)) z.1) z.1 :=
    intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ)
      (μ := MeasureTheory.volume) (f := fun x s => g (x, s)) hu (hg.continuousOn.mono hmem)
      (fun s hs x hx => (hasFDerivAt_slice hW hg
        (hmem (x, s) ⟨hx, hs⟩)).differentiableAt.differentiableWithinAt)
      ((hcl.mono hmem).congr fun p hp => (hasFDerivAt_slice hW hg (hmem p hp)).fderiv)
  have h3 : HasFDerivAt (fun x => endInt g t₀ (x, z.2))
      ((fderiv ℝ (endInt g t₀) z).comp (ContinuousLinearMap.inl ℝ X ℝ)) z.1 :=
    HasFDerivAt.comp (g := endInt g t₀) (f := fun x => (x, z.2)) z.1 hF
      (hasFDerivAt_prodMk_left z.1 z.2)
  have h4 : (∫ s in t₀..z.2, fderiv ℝ (fun x => g (x, s)) z.1) =
      ∫ s in t₀..z.2, (fderiv ℝ g (z.1, s)).comp (ContinuousLinearMap.inl ℝ X ℝ) :=
    intervalIntegral.integral_congr fun s hs => (hasFDerivAt_slice hW hg (hzW s hs)).fderiv
  have hline : ContinuousOn (fun s : ℝ => (z.1, s)) (uIcc t₀ z.2) := by fun_prop
  have h5 : IntervalIntegrable (fun s => (fderiv ℝ g (z.1, s)).comp
      (ContinuousLinearMap.inl ℝ X ℝ)) MeasureTheory.volume t₀ z.2 :=
    (hcl.comp hline hzW).intervalIntegrable
  have h6 : fderiv ℝ (endInt g t₀) z (h, 0) = ∫ s in t₀..z.2, fderiv ℝ g (z.1, s) (h, 0) := by
    have h7 := congrArg (fun l : X →L[ℝ] ℝ => l h) (h3.unique h2)
    change fderiv ℝ (endInt g t₀) z (h, 0) =
      (∫ s in t₀..z.2, fderiv ℝ (fun x => g (x, s)) z.1) h at h7
    rw [h7, h4, ContinuousLinearMap.intervalIntegral_apply h5]
    rfl
  -- the end
  have hWs : IsOpen {s | (z.1, s) ∈ W} := hW.preimage (by fun_prop)
  have h8 : ContinuousOn (fun s => g (z.1, s)) {s | (z.1, s) ∈ W} :=
    ContinuousOn.comp (g := g) (f := fun s => (z.1, s)) hg.continuousOn (by fun_prop)
      fun _ hs => hs
  have h9 : z.2 ∈ {s | (z.1, s) ∈ W} := hzW z.2 right_mem_uIcc
  have h10 : HasDerivAt (fun τ => endInt g t₀ (z.1, τ)) (g z) z.2 :=
    intervalIntegral.integral_hasDerivAt_right (h8.mono hzW).intervalIntegrable
      (h8.stronglyMeasurableAtFilter hWs z.2 h9) (h8.continuousAt (hWs.mem_nhds h9))
  have h11 : HasDerivAt (fun τ => endInt g t₀ (z.1, τ)) (fderiv ℝ (endInt g t₀) z (0, 1)) z.2 :=
    HasFDerivAt.comp_hasDerivAt z.2 (l := endInt g t₀) (f := fun τ => (z.1, τ)) hF
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  have h12 : (h, r) = (h, (0 : ℝ)) + r • ((0 : X), (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · change h = h + r • (0 : X)
      rw [smul_zero, add_zero]
    · change r = 0 + r * 1
      rw [mul_one, zero_add]
  rw [h12, map_add, map_smul, h6, h11.unique h10, smul_eq_mul]

end MovingEnd

/-! ### Hamilton's principal function -/

section Principal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The velocity `γ'(s)` of the curves `s ↦ γ(x, s)` of a family. -/
noncomputable def famVel {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (γ : X × ℝ → E)
    (p : X × ℝ) : E := fderiv ℝ γ p (0, 1)

/-- A family of motions as in the definition of Hamilton's principal function: for each `x = (q, t)`
in the open set `V` the curve `s ↦ γ(x, s)` is a motion on `[t₀, t]` from `q₀` to `q`. -/
structure IsMotionFamily (L : E × E × ℝ → ℝ) (Ω : Set E) (q₀ : E) (t₀ : ℝ) (V : Set (E × ℝ))
    (γ : (E × ℝ) × ℝ → E) : Prop where
  isOpen : IsOpen V
  lt : ∀ x ∈ V, t₀ < x.2
  smooth : ∃ W, IsOpen W ∧ ContDiffOn ℝ ∞ γ W ∧ ∀ x ∈ V, ∀ s ∈ Icc t₀ x.2, (x, s) ∈ W
  mem : ∀ x ∈ V, ∀ s ∈ Icc t₀ x.2, γ (x, s) ∈ Ω
  start : ∀ x ∈ V, γ (x, t₀) = q₀
  finish : ∀ x ∈ V, γ (x, x.2) = x.1
  motion : ∀ x ∈ V, IsMotion L (Ioo t₀ x.2) (fun s => γ (x, s)) fun s => famVel γ (x, s)

/-- Let `V` be an open set of points `(q, t)` with `t > t₀`. For each `(q, t) ∈ V` let `γ_{q, t}` be
a motion on `[t₀, t]` from `q₀` to `q` whose first momentum is a smooth function of `(q, t)`.
**Hamilton's principal function** of this family is
`S(q, t) = ∫ L(γ_{q, t}(s), γ_{q, t}'(s), s) ds` over `s` from `t₀` to `t`.

In Lean: the family is a function `γ` with the properties `IsMotionFamily`. There `γ` is smooth in
`(q, t, s)`, which follows from the smooth first momentum, because the flow is smooth. -/
@[book "def:hjac-principal-function"]
noncomputable def principalFunction (L : E × E × ℝ → ℝ) (t₀ : ℝ) (γ : (E × ℝ) × ℝ → E)
    (x : E × ℝ) : ℝ := ∫ s in t₀..x.2, L (γ (x, s), famVel γ (x, s), s)

section Family

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {γ : X × ℝ → E} {p : X × ℝ}
  {L : E × E × ℝ → ℝ}

theorem contDiffAt_famVel (hγ : ContDiffAt ℝ ∞ γ p) : ContDiffAt ℝ ∞ (famVel γ) p :=
  (hγ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- The Lagrangian along a family of curves. -/
noncomputable def famL (L : E × E × ℝ → ℝ) (γ : X × ℝ → E) (p : X × ℝ) : ℝ :=
  L (γ p, famVel γ p, p.2)

theorem contDiffAt_famL (hγ : ContDiffAt ℝ ∞ γ p) (hL : ContDiffAt ℝ ∞ L (γ p, famVel γ p, p.2)) :
    ContDiffAt ℝ ∞ (famL L γ) p :=
  ContDiffAt.comp (g := L) (f := fun p => (γ p, famVel γ p, p.2)) p hL
    (hγ.prodMk ((contDiffAt_famVel hγ).prodMk contDiffAt_snd))

theorem fderiv_famL (hγ : ContDiffAt ℝ ∞ γ p) (hL : ContDiffAt ℝ ∞ L (γ p, famVel γ p, p.2))
    (h : X) : fderiv ℝ (famL L γ) p (h, 0) =
      dq L (γ p, famVel γ p, p.2) (fderiv ℝ γ p (h, 0)) +
        dv L (γ p, famVel γ p, p.2) (fderiv ℝ (famVel γ) p (h, 0)) := by
  have h1 : HasFDerivAt (fun p => (γ p, famVel γ p, p.2)) ((fderiv ℝ γ p).prod
      ((fderiv ℝ (famVel γ) p).prod (ContinuousLinearMap.snd ℝ X ℝ))) p :=
    (hγ.differentiableAt (by simp)).hasFDerivAt.prodMk
      (((contDiffAt_famVel hγ).differentiableAt (by simp)).hasFDerivAt.prodMk hasFDerivAt_snd)
  have h2 : HasFDerivAt (famL L γ) ((fderiv ℝ L (γ p, famVel γ p, p.2)).comp ((fderiv ℝ γ p).prod
      ((fderiv ℝ (famVel γ) p).prod (ContinuousLinearMap.snd ℝ X ℝ)))) p :=
    HasFDerivAt.comp (g := L) (f := fun p => (γ p, famVel γ p, p.2)) p
      (hL.differentiableAt (by simp)).hasFDerivAt h1
  rw [h2.fderiv]
  change fderiv ℝ L (γ p, famVel γ p, p.2)
    (fderiv ℝ γ p (h, 0), fderiv ℝ (famVel γ) p (h, 0), 0) = _
  rw [fderiv_split, zero_mul, add_zero]

/-- The variation of a family of curves: the derivatives in `s` and in the parameter commute. -/
theorem hasDerivAt_variation {x : X} {s : ℝ} (hγ : ContDiffAt ℝ ∞ γ (x, s)) (h : X) :
    HasDerivAt (fun s => fderiv ℝ γ (x, s) (h, 0)) (fderiv ℝ (famVel γ) (x, s) (h, 0)) s := by
  have h1 : HasFDerivAt (fderiv ℝ γ) (fderiv ℝ (fderiv ℝ γ) (x, s)) (x, s) :=
    ((hγ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun s => fderiv ℝ γ (x, s))
      (fderiv ℝ (fderiv ℝ γ) (x, s) ((0 : X), (1 : ℝ))) s :=
    HasFDerivAt.comp_hasDerivAt s (l := fderiv ℝ γ) (f := fun s => (x, s)) h1
      ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
  have h3 := h2.clm_apply (hasDerivAt_const s ((h, 0) : X × ℝ))
  have h4 : HasFDerivAt (famVel γ) _ (x, s) :=
    h1.clm_apply (hasFDerivAt_const (((0 : X), (1 : ℝ)) : X × ℝ) (x, s))
  refine h3.congr_deriv ?_
  rw [h4.fderiv, map_zero, add_zero]
  change _ = fderiv ℝ γ (x, s) 0 + fderiv ℝ (fderiv ℝ γ) (x, s) (h, 0) (0, 1)
  rw [map_zero, zero_add]
  exact hγ.isSymmSndFDerivAt (by simp) _ _

end Family

variable {L : E × E × ℝ → ℝ} {Ω : Set E} {q₀ : E} {t₀ : ℝ} {V : Set (E × ℝ)}
  {γ : (E × ℝ) × ℝ → E}

/-- The first variation of the integral over a motion, with a moving end. -/
theorem IsMotionFamily.integral_eq (hγ : IsMotionFamily L Ω q₀ t₀ V γ) (hΩ : IsOpen Ω)
    (hL : ContDiffOn ℝ ∞ L (Ω ×ˢ univ)) {x : E × ℝ} (hx : x ∈ V) (a : E) (r : ℝ) :
    (∫ s in t₀..x.2, fderiv ℝ (famL L γ) (x, s) ((a, r), 0)) =
      dv L (x.1, famVel γ (x, x.2), x.2) a -
        r * dv L (x.1, famVel γ (x, x.2), x.2) (famVel γ (x, x.2)) := by
  obtain ⟨W, hW, hs, hVW⟩ := hγ.smooth
  have hlt := hγ.lt x hx
  have hg : ∀ s ∈ Icc t₀ x.2, ContDiffAt ℝ ∞ γ (x, s) := fun s hs' =>
    hs.contDiffAt (hW.mem_nhds (hVW x hx s hs'))
  have hLs : ∀ s ∈ Icc t₀ x.2, ContDiffAt ℝ ∞ L (γ (x, s), famVel γ (x, s), s) := fun s hs' =>
    hL.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hγ.mem x hx s hs', mem_univ _⟩)
  have hline : ∀ s : ℝ, ContinuousAt (fun s : ℝ => (x, s)) s := fun s => by fun_prop
  have hdv : ∀ s ∈ Icc t₀ x.2, ContinuousAt (fun s => dv L (γ (x, s), famVel γ (x, s), s)) s := by
    intro s hs'
    have h1 : ContinuousAt (fun s => (γ (x, s), famVel γ (x, s), s)) s :=
      (ContinuousAt.comp (g := γ) (f := fun s => (x, s)) (hg s hs').continuousAt (hline s)).prodMk
        ((ContinuousAt.comp (g := famVel γ) (f := fun s => (x, s))
          (contDiffAt_famVel (hg s hs')).continuousAt (hline s)).prodMk continuousAt_id)
    exact ContinuousAt.comp (g := dv L) (f := fun s => (γ (x, s), famVel γ (x, s), s))
      (contDiffAt_dv (hLs s hs')).continuousAt h1
  have hint : ContinuousOn (fun s => fderiv ℝ (famL L γ) (x, s) ((a, r), 0)) (Icc t₀ x.2) := by
    intro s hs'
    have h1 : ContinuousAt (fderiv ℝ (famL L γ)) (x, s) :=
      ((contDiffAt_famL (hg s hs') (hLs s hs')).fderiv_right (m := ∞) (by simp)).continuousAt
    have h2 : ContinuousAt (fun s => fderiv ℝ (famL L γ) (x, s)) s :=
      ContinuousAt.comp (g := fderiv ℝ (famL L γ)) (f := fun s => (x, s)) h1 (hline s)
    exact (h2.clm_apply continuousAt_const).continuousWithinAt
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
    (f := fun s => dv L (γ (x, s), famVel γ (x, s), s) (fderiv ℝ γ (x, s) ((a, r), 0)))
    (f' := fun s => fderiv ℝ (famL L γ) (x, s) ((a, r), 0))
    (fun s hs' => ((hdv s hs').clm_apply
      (hasDerivAt_variation (hg s hs') (a, r)).continuousAt).continuousWithinAt)
    (fun s hs' => by
      have hsI := Ioo_subset_Icc_self hs'
      rw [fderiv_famL (hg s hsI) (hLs s hsI)]
      exact (hγ.motion x hx s hs').2.2.clm_apply (hasDerivAt_variation (hg s hsI) (a, r)))
    (hint.intervalIntegrable_of_Icc hlt.le)
  rw [h1]
  -- the variation is `0` at the start
  have h2 : fderiv ℝ γ (x, t₀) ((a, r), 0) = 0 := by
    have h3 : HasFDerivAt (fun y => γ (y, t₀))
        ((fderiv ℝ γ (x, t₀)).comp (ContinuousLinearMap.inl ℝ (E × ℝ) ℝ)) x :=
      HasFDerivAt.comp (g := γ) (f := fun y => (y, t₀)) x
        ((hg t₀ ⟨le_rfl, hlt.le⟩).differentiableAt (by simp)).hasFDerivAt
        (hasFDerivAt_prodMk_left x t₀)
    have h4 : HasFDerivAt (fun y => γ (y, t₀)) (0 : E × ℝ →L[ℝ] E) x :=
      (hasFDerivAt_const q₀ x).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hγ.isOpen.mem_nhds hx) fun y hy => hγ.start y hy)
    exact congrArg (fun l : E × ℝ →L[ℝ] E => l (a, r)) (h3.unique h4)
  -- the variation at the end
  have h5 : fderiv ℝ γ (x, x.2) ((a, r), 0) = a - r • famVel γ (x, x.2) := by
    have h6 : HasFDerivAt (fun y : E × ℝ => γ (y, y.2)) ((fderiv ℝ γ (x, x.2)).comp
        ((ContinuousLinearMap.id ℝ (E × ℝ)).prod (ContinuousLinearMap.snd ℝ E ℝ))) x :=
      HasFDerivAt.comp (g := γ) (f := fun y : E × ℝ => (y, y.2)) x
        ((hg x.2 ⟨hlt.le, le_rfl⟩).differentiableAt (by simp)).hasFDerivAt
        ((hasFDerivAt_id x).prodMk hasFDerivAt_snd)
    have h7 : HasFDerivAt (fun y : E × ℝ => γ (y, y.2)) (ContinuousLinearMap.fst ℝ E ℝ) x :=
      hasFDerivAt_fst.congr_of_eventuallyEq
        (eventuallyEq_of_mem (hγ.isOpen.mem_nhds hx) fun y hy => hγ.finish y hy)
    have h8 : fderiv ℝ γ (x, x.2) ((a, r), r) = a :=
      congrArg (fun l : E × ℝ →L[ℝ] E => l (a, r)) (h6.unique h7)
    have h9 : (((a, r), r) : (E × ℝ) × ℝ) = ((a, r), 0) + r • ((0 : E × ℝ), (1 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · change (a, r) = (a, r) + r • (0 : E × ℝ)
        rw [smul_zero, add_zero]
      · change r = 0 + r * 1
        rw [mul_one, zero_add]
    rw [h9, map_add, map_smul] at h8
    exact eq_sub_of_add_eq h8
  change dv L (γ (x, x.2), famVel γ (x, x.2), x.2) (fderiv ℝ γ (x, x.2) ((a, r), 0)) -
    dv L (γ (x, t₀), famVel γ (x, t₀), t₀) (fderiv ℝ γ (x, t₀) ((a, r), 0)) = _
  rw [h2, h5, hγ.finish x hx, map_zero, sub_zero, map_sub, map_smul, smul_eq_mul]

/-- On `V` the principal function `S` is smooth, and `dS = p dq - H dt`, where `p` is the last
momentum of `γ_{q, t}`, and `H` is taken at `(q, p, t)`. So `S` solves the Hamilton-Jacobi equation.

In Lean: the momentum is the covector `∂L/∂v` at the end, and `H` is a function on the covectors.
The equation with vectors is `principalFunction_isHJSolution`. -/
@[book "thm:hjac-principal-function"]
theorem principal_function (hγ : IsMotionFamily L Ω q₀ t₀ V γ) (hΩ : IsOpen Ω)
    (hL : IsHyperregular Ω L) : ContDiffOn ℝ ∞ (principalFunction L t₀ γ) V ∧
    (∀ x ∈ V, ∀ (a : E) (r : ℝ), fderiv ℝ (principalFunction L t₀ γ) x (a, r) =
      dv L (x.1, famVel γ (x, x.2), x.2) a -
        r * hamiltonian L (x.2, (x.1, dv L (x.1, famVel γ (x, x.2), x.2)))) ∧
    ∀ q t, (q, t) ∈ V → deriv (fun s => principalFunction L t₀ γ (q, s)) t +
      hamiltonian L (t, (q, fderiv ℝ (fun q => principalFunction L t₀ γ (q, t)) q)) = 0 := by
  obtain ⟨W, hW, hs, hVW⟩ := hγ.smooth
  have hO : IsOpen (W ∩ γ ⁻¹' Ω) := hs.continuousOn.isOpen_inter_preimage hW hΩ
  have hF : ContDiffOn ℝ ∞ (famL L γ) (W ∩ γ ⁻¹' Ω) := fun p hp =>
    (contDiffAt_famL (hs.contDiffAt (hW.mem_nhds hp.1)) (hL.smooth.contDiffAt
      ((hΩ.prod isOpen_univ).mem_nhds ⟨hp.2, mem_univ _⟩))).contDiffWithinAt
  have hpath : ∀ x ∈ V, (x, x.2) ∈ pathSet (W ∩ γ ⁻¹' Ω) t₀ := fun x hx =>
    mem_pathSet_iff.mpr fun s hs' => by
      rw [uIcc_of_le (hγ.lt x hx).le] at hs'
      exact ⟨hVW x hx s hs', hγ.mem x hx s hs'⟩
  have hdiag : ContDiff ℝ ∞ fun x : E × ℝ => (x, x.2) := by fun_prop
  have hS := (contDiffOn_endInt (t₀ := t₀) hO hF)
  have h1 : ContDiffOn ℝ ∞ (principalFunction L t₀ γ) V :=
    ContDiffOn.comp (g := endInt (famL L γ) t₀) (f := fun x : E × ℝ => (x, x.2)) hS
      hdiag.contDiffOn hpath
  have h2 : ∀ x ∈ V, ∀ (a : E) (r : ℝ), fderiv ℝ (principalFunction L t₀ γ) x (a, r) =
      dv L (x.1, famVel γ (x, x.2), x.2) a -
        r * hamiltonian L (x.2, (x.1, dv L (x.1, famVel γ (x, x.2), x.2))) := by
    intro x hx a r
    have h3 : HasFDerivAt (principalFunction L t₀ γ)
        ((fderiv ℝ (endInt (famL L γ) t₀) (x, x.2)).comp
          ((ContinuousLinearMap.id ℝ (E × ℝ)).prod (ContinuousLinearMap.snd ℝ E ℝ))) x :=
      HasFDerivAt.comp (g := endInt (famL L γ) t₀) (f := fun x : E × ℝ => (x, x.2)) x
        ((hS.contDiffAt ((isOpen_pathSet hO).mem_nhds (hpath x hx))).differentiableAt
          (by simp)).hasFDerivAt ((hasFDerivAt_id x).prodMk hasFDerivAt_snd)
    rw [h3.fderiv]
    change fderiv ℝ (endInt (famL L γ) t₀) (x, x.2) ((a, r), r) = _
    have hxΩ : x.1 ∈ Ω := by
      have h4 := hγ.mem x hx x.2 ⟨(hγ.lt x hx).le, le_rfl⟩
      rwa [hγ.finish x hx] at h4
    rw [fderiv_endInt hO hF (hpath x hx)]
    change (∫ s in t₀..x.2, fderiv ℝ (famL L γ) (x, s) ((a, r), 0)) + r * famL L γ (x, x.2) = _
    rw [hγ.integral_eq hΩ hL.smooth hx, hL.hamiltonian_apply hxΩ rfl, famL]
    change _ + r * L (γ (x, x.2), famVel γ (x, x.2), x.2) = _
    rw [hγ.finish x hx]
    ring
  refine ⟨h1, h2, fun q t hx => ?_⟩
  have h5 : HasFDerivAt (principalFunction L t₀ γ) (fderiv ℝ (principalFunction L t₀ γ) (q, t))
      (q, t) :=
    ((h1.contDiffAt (hγ.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h6 : HasDerivAt (fun s => principalFunction L t₀ γ (q, s))
      (fderiv ℝ (principalFunction L t₀ γ) (q, t) (0, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t (l := principalFunction L t₀ γ) (f := fun s => (q, s)) h5
      ((hasDerivAt_const t q).prodMk (hasDerivAt_id t))
  have h7 : HasFDerivAt (fun q => principalFunction L t₀ γ (q, t))
      ((fderiv ℝ (principalFunction L t₀ γ) (q, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) q :=
    HasFDerivAt.comp (g := principalFunction L t₀ γ) (f := fun q => (q, t)) q h5
      (hasFDerivAt_prodMk_left q t)
  have h8 : fderiv ℝ (fun q => principalFunction L t₀ γ (q, t)) q =
      dv L (q, famVel γ ((q, t), t), t) := by
    rw [h7.fderiv]
    ext a
    change fderiv ℝ (principalFunction L t₀ γ) (q, t) (a, 0) = _
    rw [h2 _ hx, zero_mul, sub_zero]
  rw [h6.deriv, h8, h2 _ hx, map_zero, zero_sub, one_mul]
  exact neg_add_cancel _

/-- The principal function solves the Hamilton-Jacobi equation, with vectors as momenta. -/
theorem principalFunction_isHJSolution {n : ℕ} {L : Vec n × Vec n × ℝ → ℝ} {Ω : Set (Vec n)}
    {q₀ : Vec n} {t₀ : ℝ} {V : Set (Vec n × ℝ)} {γ : (Vec n × ℝ) × ℝ → Vec n}
    (hγ : IsMotionFamily L Ω q₀ t₀ V γ) (hΩ : IsOpen Ω) (hL : IsHyperregular Ω L) :
    IsHJSolution (fun x => hamiltonian L (x.1, (x.2.1, innerSL ℝ x.2.2)))
      (fun x => principalFunction L t₀ γ (x.2, x.1)) {x | (x.2, x.1) ∈ V} := by
  intro t q hx
  have h1 := (principal_function hγ hΩ hL).2.2 q t hx
  have h2 : innerSL ℝ (gradient (fun q => principalFunction L t₀ γ (q, t)) q) =
      fderiv ℝ (fun q => principalFunction L t₀ γ (q, t)) q := by
    ext a
    rw [innerSL_apply_apply, gradient, InnerProductSpace.toDual_symm_apply]
  change deriv (fun s => principalFunction L t₀ γ (q, s)) t + hamiltonian L (t, (q, innerSL ℝ
    (gradient (fun q => principalFunction L t₀ γ (q, t)) q))) = 0
  rw [h2]
  exact h1

/-! ### Hamilton's characteristic function -/

/-- Suppose that `∂²S/∂t² ≠ 0` at a point of `V`. Near it, solve `-∂S/∂t (q, t) = E` for
`t = t(q, E)`. **Hamilton's characteristic function** is `W(q, E) = S(q, t(q, E)) + E t(q, E)`.

In Lean: the function `t(q, E)` is the argument `T`. It exists by `exists_characteristic`, where
also `dW = p dq + t dE` is proved. -/
@[book "def:hjac-characteristic-function"]
def characteristicFunction (S T : E × ℝ → ℝ) (y : E × ℝ) : ℝ := S (y.1, T y) + y.2 * T y

theorem exists_characteristic [FiniteDimensional ℝ E] {S : E × ℝ → ℝ} {V : Set (E × ℝ)}
    (hV : IsOpen V) (hS : ContDiffOn ℝ ∞ S V) {q : E} {t : ℝ} (hx : (q, t) ∈ V)
    (hd : deriv (deriv fun s => S (q, s)) t ≠ 0) :
    ∃ (N : Set (E × ℝ)) (T : E × ℝ → ℝ), IsOpen N ∧ (q, -deriv (fun s => S (q, s)) t) ∈ N ∧
      ContDiffOn ℝ ∞ T N ∧ T (q, -deriv (fun s => S (q, s)) t) = t ∧
      ContDiffOn ℝ ∞ (characteristicFunction S T) N ∧
      ∀ y ∈ N, (y.1, T y) ∈ V ∧ -deriv (fun s => S (y.1, s)) (T y) = y.2 ∧
        ∀ (a : E) (e : ℝ), fderiv ℝ (characteristicFunction S T) y (a, e) =
          fderiv ℝ (fun x => S (x, T y)) y.1 a + T y * e := by
  have hat : ∀ x ∈ V, HasFDerivAt S (fderiv ℝ S x) x := fun x hx =>
    ((hS.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have htime : ∀ x ∈ V, deriv (fun s => S (x.1, s)) x.2 = fderiv ℝ S x (0, 1) := fun x hx =>
    (HasFDerivAt.comp_hasDerivAt x.2 (l := S) (f := fun s => (x.1, s)) (hat x hx)
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))).deriv
  -- the equation `φ(t, q) = e`
  have hO : IsOpen {p : ℝ × E | (p.2, p.1) ∈ V} := hV.preimage (by fun_prop)
  have hsw : ContDiff ℝ ∞ fun p : ℝ × E => (p.2, p.1) := by fun_prop
  have hφ : ContDiffOn ℝ ∞ (fun p : ℝ × E => -fderiv ℝ S (p.2, p.1) (0, 1))
      {p : ℝ × E | (p.2, p.1) ∈ V} := by
    have h1 : ContDiffOn ℝ ∞ (fderiv ℝ S) V := hS.fderiv_of_isOpen (m := ∞) hV (by simp)
    exact ((ContDiffOn.comp (g := fderiv ℝ S) (f := fun p : ℝ × E => (p.2, p.1)) h1
      hsw.contDiffOn fun _ hp => hp).clm_apply contDiffOn_const).neg
  have hd' : fderiv ℝ (fun p : ℝ × E => -fderiv ℝ S (p.2, p.1) (0, 1)) (t, q) (1, 0) ≠ 0 := by
    have h1 : HasDerivAt (fun s => -fderiv ℝ S (q, s) (0, 1))
        (fderiv ℝ (fun p : ℝ × E => -fderiv ℝ S (p.2, p.1) (0, 1)) (t, q) (1, 0)) t :=
      HasFDerivAt.comp_hasDerivAt t (l := fun p : ℝ × E => -fderiv ℝ S (p.2, p.1) (0, 1))
        (f := fun s => (s, q))
        ((hφ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t q))
    have h2 : (deriv fun s => S (q, s)) =ᶠ[𝓝 t] fun s => fderiv ℝ S (q, s) (0, 1) := by
      have h3 : ContinuousAt (fun s => (q, s)) t := by fun_prop
      filter_upwards [h3.eventually (hV.mem_nhds hx)] with s hs using htime (q, s) hs
    have h4 : HasDerivAt (fun s => fderiv ℝ S (q, s) (0, 1))
        (-fderiv ℝ (fun p : ℝ × E => -fderiv ℝ S (p.2, p.1) (0, 1)) (t, q) (1, 0)) t :=
      h1.neg.congr_of_eventuallyEq (Eventually.of_forall fun s => (neg_neg _).symm)
    rw [h2.deriv_eq, h4.deriv] at hd
    exact fun h5 => hd (by rw [h5, neg_zero])
  obtain ⟨N, ψ, hN, hmem, hψ, hψ₀, hsol⟩ := exists_implicit hO hφ (p₀ := t) (y₀ := q) hx hd'
  have h0 : -fderiv ℝ S (q, t) (0, 1) = -deriv (fun s => S (q, s)) t :=
    congrArg Neg.neg (htime (q, t) hx).symm
  change (-fderiv ℝ S (q, t) (0, 1), q) ∈ N at hmem
  change ψ (-fderiv ℝ S (q, t) (0, 1), q) = t at hψ₀
  rw [h0] at hmem hψ₀
  have hsw' : ContDiff ℝ ∞ fun y : E × ℝ => (y.2, y.1) := by fun_prop
  have hN' : IsOpen {y : E × ℝ | (y.2, y.1) ∈ N} := hN.preimage (by fun_prop)
  have hT : ContDiffOn ℝ ∞ (fun y : E × ℝ => ψ (y.2, y.1)) {y : E × ℝ | (y.2, y.1) ∈ N} :=
    ContDiffOn.comp (g := ψ) (f := fun y : E × ℝ => (y.2, y.1)) hψ hsw'.contDiffOn fun _ hy => hy
  have hVy : ∀ y ∈ {y : E × ℝ | (y.2, y.1) ∈ N}, (y.1, ψ (y.2, y.1)) ∈ V := fun y hy =>
    (hsol _ hy).1
  refine ⟨{y | (y.2, y.1) ∈ N}, fun y => ψ (y.2, y.1), hN', hmem, hT, hψ₀, ?_, fun y hy => ?_⟩
  · exact (ContDiffOn.comp (g := S) (f := fun y : E × ℝ => (y.1, ψ (y.2, y.1))) hS
      (contDiffOn_fst.prodMk hT) hVy).add (contDiffOn_snd.mul hT)
  · have h1 : -fderiv ℝ S (y.1, ψ (y.2, y.1)) (0, 1) = y.2 := (hsol _ hy).2
    refine ⟨hVy y hy, ?_, fun a e => ?_⟩
    · rw [htime (y.1, ψ (y.2, y.1)) (hVy y hy), h1]
    · have h2 : HasFDerivAt (fun y : E × ℝ => ψ (y.2, y.1))
          (fderiv ℝ (fun y : E × ℝ => ψ (y.2, y.1)) y) y :=
        ((hT.contDiffAt (hN'.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      have h3 := HasFDerivAt.comp (g := S) (f := fun y : E × ℝ => (y.1, ψ (y.2, y.1))) y
        (hat _ (hVy y hy)) (hasFDerivAt_fst.prodMk h2)
      have h4 : HasFDerivAt (characteristicFunction S fun y => ψ (y.2, y.1)) _ y :=
        h3.add (hasFDerivAt_snd.mul h2)
      obtain ⟨τ, hτ⟩ : ∃ τ, fderiv ℝ (fun y : E × ℝ => ψ (y.2, y.1)) y (a, e) = τ := ⟨_, rfl⟩
      rw [h4.fderiv]
      change fderiv ℝ S (y.1, ψ (y.2, y.1))
        (a, fderiv ℝ (fun y : E × ℝ => ψ (y.2, y.1)) y (a, e)) +
          (y.2 * fderiv ℝ (fun y : E × ℝ => ψ (y.2, y.1)) y (a, e) + ψ (y.2, y.1) * e) = _
      have h5 : ((a, τ) : E × ℝ) = (a, 0) + τ • ((0 : E), (1 : ℝ)) := by
        refine Prod.ext ?_ ?_
        · change a = a + τ • (0 : E)
          rw [smul_zero, add_zero]
        · change τ = 0 + τ * 1
          rw [mul_one, zero_add]
      have h6 : HasFDerivAt (fun x => S (x, ψ (y.2, y.1)))
          ((fderiv ℝ S (y.1, ψ (y.2, y.1))).comp (ContinuousLinearMap.inl ℝ E ℝ)) y.1 :=
        HasFDerivAt.comp (g := S) (f := fun x => (x, ψ (y.2, y.1))) y.1 (hat _ (hVy y hy))
          (hasFDerivAt_prodMk_left y.1 _)
      rw [hτ, h5, map_add, map_smul, smul_eq_mul, h6.fderiv]
      change fderiv ℝ S (y.1, ψ (y.2, y.1)) (a, 0) + τ * fderiv ℝ S (y.1, ψ (y.2, y.1)) (0, 1) +
        (y.2 * τ + ψ (y.2, y.1) * e) =
          fderiv ℝ S (y.1, ψ (y.2, y.1)) (a, 0) + ψ (y.2, y.1) * e
      linear_combination (-τ) * h1

end Principal

/-! ### Separation of variables -/

section SeparationTools

variable {n : ℕ}

theorem hasDerivAt_endInt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : X × ℝ → ℝ}
    {W : Set (X × ℝ)} {t₀ : ℝ} {z : X × ℝ} (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W)
    (hz : z ∈ pathSet W t₀) : HasDerivAt (fun τ => endInt g t₀ (z.1, τ)) (g z) z.2 := by
  have hF : HasFDerivAt (endInt g t₀) (fderiv ℝ (endInt g t₀) z) z :=
    (((contDiffOn_endInt hW hg).contDiffAt ((isOpen_pathSet hW).mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun τ => endInt g t₀ (z.1, τ)) (fderiv ℝ (endInt g t₀) z (0, 1)) z.2 :=
    HasFDerivAt.comp_hasDerivAt z.2 (l := endInt g t₀) (f := fun τ => (z.1, τ)) hF
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  have h2 : ∀ s, fderiv ℝ g (z.1, s) ((0 : X), (0 : ℝ)) = 0 := fun s =>
    map_zero (fderiv ℝ g (z.1, s))
  rw [fderiv_endInt hW hg hz] at h1
  simp only [h2, intervalIntegral.integral_zero, zero_add, one_mul] at h1
  exact h1

/-- A gradient in `ℝⁿ` from its components. -/
theorem gradient_eq_of_sum {f : Vec n → ℝ} {W x : Vec n}
    (h : HasFDerivAt f (∑ j, W j • (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ)) x) :
    gradient f x = W := by
  have h1 : ∑ j, W j • (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ) =
      InnerProductSpace.toDual ℝ (Vec n) W := by
    ext a
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change W j * a j = a j * W j
    rw [mul_comm]
  rw [h1] at h
  exact (hasGradientAt_iff_hasFDerivAt.mpr h).gradient

theorem apply_eq_sum_single (l : Vec n →L[ℝ] ℝ) (b : Vec n) :
    l b = ∑ j, l (EuclideanSpace.single j 1) * b j := by
  have h : b = ∑ j, b j • (EuclideanSpace.single j (1 : ℝ) : Vec n) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- A Jacobi matrix has a determinant different from `0` if and only if only the vector `0` is in
the kernels of all its rows. -/
theorem jacobi_det_ne_zero_iff (l : Fin n → Vec n →L[ℝ] ℝ) :
    (Matrix.of fun i j => l i (EuclideanSpace.single j 1)).det ≠ 0 ↔
      ∀ b : Vec n, (∀ i, l i b = 0) → b = 0 := by
  have h : ∀ (b : Vec n) (i : Fin n),
      (Matrix.of fun i j => l i (EuclideanSpace.single j 1)).mulVec b.ofLp i = l i b :=
    fun b i => (apply_eq_sum_single (l i) b).symm
  constructor
  · intro hd b hb
    have h1 := Matrix.eq_zero_of_mulVec_eq_zero hd (v := b.ofLp)
      (funext fun i => (h b i).trans (hb i))
    exact WithLp.ofLp_injective 2 h1
  · intro hk hd
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    refine hv ?_
    have h1 := hk (WithLp.toLp 2 v) fun i => (h _ i).symm.trans (congrFun hv0 i)
    exact congrArg WithLp.ofLp h1

theorem exists_box {T : Fin n → Set (ℝ × Vec n)} (hT : ∀ j, IsOpen (T j)) {q₀ P₀ : Vec n}
    (h : ∀ j, (q₀ j, P₀) ∈ T j) : ∃ (I : Fin n → Set ℝ) (V : Set (Vec n)),
      (∀ j, IsOpen (I j)) ∧ (∀ j, (I j).OrdConnected) ∧ IsOpen V ∧ (∀ j, q₀ j ∈ I j) ∧ P₀ ∈ V ∧
        ∀ j, ∀ s ∈ I j, ∀ P ∈ V, (s, P) ∈ T j := by
  choose ε hε hb using fun j => Metric.isOpen_iff.mp (hT j) _ (h j)
  refine ⟨fun j => Metric.ball (q₀ j) (ε j), ⋂ j, Metric.ball P₀ (ε j),
    fun j => Metric.isOpen_ball, fun j => (convex_ball _ _).ordConnected,
    isOpen_iInter_of_finite fun j => Metric.isOpen_ball, fun j => Metric.mem_ball_self (hε j),
    mem_iInter.mpr fun j => Metric.mem_ball_self (hε j), fun j s hs P hP => hb j ?_⟩
  rw [← ball_prod_same]
  exact ⟨hs, mem_iInter.mp hP j⟩

end SeparationTools

section Separation

variable {n : ℕ} {H : Vec n × Vec n → ℝ} {K : Vec n → ℝ} {I : Fin n → Set ℝ} {V : Set (Vec n)}
  {w : Fin n → ℝ × Vec n → ℝ} {c : Fin n → ℝ}

/-- The separated form of the equation `H(q, ∂S/∂q) = K(P)`: the functions `w_j(q^j, P)` are smooth
for `q^j` in the open interval `I_j` and `P` in the open set `V`, they satisfy
`H(q, w_1(q^1, P), …, w_n(q^n, P)) = K(P)`, and `det(∂w_i/∂P_j) ≠ 0`. -/
structure IsSeparated (H : Vec n × Vec n → ℝ) (K : Vec n → ℝ) (I : Fin n → Set ℝ)
    (V : Set (Vec n)) (w : Fin n → ℝ × Vec n → ℝ) : Prop where
  isOpen_interval : ∀ j, IsOpen (I j)
  ordConnected : ∀ j, (I j).OrdConnected
  isOpen : IsOpen V
  smooth : ∀ j, ContDiffOn ℝ ∞ (w j) (I j ×ˢ V)
  eq_const : ∀ q P : Vec n, (∀ j, q j ∈ I j) → P ∈ V →
    H (q, WithLp.toLp 2 fun j => w j (q j, P)) = K P
  det_ne : ∀ q P : Vec n, (∀ j, q j ∈ I j) → P ∈ V →
    (Matrix.of fun i j => fderiv ℝ (fun P => w i (q i, P)) P (EuclideanSpace.single j 1)).det ≠ 0

/-- The sum of the integrals of `w_j(s, P)` over `s` from `c_j` to `q^j`. -/
noncomputable def sepSum (c : Fin n → ℝ) (w : Fin n → ℝ × Vec n → ℝ) (z : Vec n × Vec n) : ℝ :=
  ∑ j, ∫ s in c j..z.1 j, w j (s, z.2)

/-- The points `(q, P)` with `q^j ∈ I_j` for all `j` and `P ∈ V`. -/
def sepBox (I : Fin n → Set ℝ) (V : Set (Vec n)) : Set (Vec n × Vec n) :=
  {z | (∀ j, z.1 j ∈ I j) ∧ z.2 ∈ V}

theorem IsSeparated.isOpen_box (h : IsSeparated H K I V w) : IsOpen (sepBox I V) := by
  have h1 : IsOpen (⋂ j, {z : Vec n × Vec n | z.1 j ∈ I j}) :=
    isOpen_iInter_of_finite fun j => (h.isOpen_interval j).preimage (by fun_prop)
  have h2 : IsOpen {z : Vec n × Vec n | z.2 ∈ V} := h.isOpen.preimage continuous_snd
  convert h1.inter h2 using 1
  ext z
  simp [sepBox]

theorem IsSeparated.smooth_swap (h : IsSeparated H K I V w) (j : Fin n) :
    ContDiffOn ℝ ∞ (fun x : Vec n × ℝ => w j (x.2, x.1)) (V ×ˢ I j) :=
  ContDiffOn.comp (g := w j) (f := fun x : Vec n × ℝ => (x.2, x.1)) (h.smooth j)
    (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hx => ⟨hx.2, hx.1⟩

theorem IsSeparated.mem_pathSet (h : IsSeparated H K I V w) (hc : ∀ j, c j ∈ I j)
    {z : Vec n × Vec n} (hz : z ∈ sepBox I V) (j : Fin n) :
    (z.2, z.1 j) ∈ pathSet (V ×ˢ I j) (c j) :=
  mem_pathSet_iff.mpr fun _ hs => ⟨hz.2, (h.ordConnected j).uIcc_subset (hc j) (hz.1 j) hs⟩

theorem IsSeparated.contDiffOn_sepSum (h : IsSeparated H K I V w) (hc : ∀ j, c j ∈ I j) :
    ContDiffOn ℝ ∞ (sepSum c w) (sepBox I V) := by
  refine ContDiffOn.sum (f := fun j (z : Vec n × Vec n) => ∫ s in c j..z.1 j, w j (s, z.2))
    fun j _ => ?_
  have h1 : ContDiff ℝ ∞ fun z : Vec n × Vec n => (z.2, z.1 j) := by fun_prop
  exact ContDiffOn.comp (g := endInt (fun x : Vec n × ℝ => w j (x.2, x.1)) (c j))
    (f := fun z : Vec n × Vec n => (z.2, z.1 j))
    (contDiffOn_endInt (h.isOpen.prod (h.isOpen_interval j)) (h.smooth_swap j)) h1.contDiffOn
    fun z hz => h.mem_pathSet hc hz j

/-- By the fundamental theorem of calculus `∂S/∂q^j = w_j`. -/
theorem IsSeparated.gradFst_sepSum (h : IsSeparated H K I V w) (hc : ∀ j, c j ∈ I j)
    {z : Vec n × Vec n} (hz : z ∈ sepBox I V) :
    gradFst (sepSum c w) z = WithLp.toLp 2 fun j => w j (z.1 j, z.2) := by
  refine gradient_eq_of_sum ?_
  refine HasFDerivAt.fun_sum (A := fun j (q : Vec n) => ∫ s in c j..q j, w j (s, z.2)) fun j _ => ?_
  have h1 : HasDerivAt (fun τ => ∫ s in c j..τ, w j (s, z.2)) (w j (z.1 j, z.2)) (z.1 j) :=
    hasDerivAt_endInt (z := (z.2, z.1 j)) (h.isOpen.prod (h.isOpen_interval j)) (h.smooth_swap j)
      (h.mem_pathSet hc hz j)
  exact HasDerivAt.comp_hasFDerivAt z.1 h1
    (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ).hasFDerivAt

/-- **Separation.** Let `I_1, …, I_n` be open intervals and `V ⊆ ℝⁿ` open. Let `w_j(q^j, P)` be
smooth on `I_j × V` with `H(q, w_1(q^1, P), …, w_n(q^n, P)) = K(P)` and `det(∂w_i/∂P_j) ≠ 0` for all
`q ∈ I_1 × … × I_n` and `P ∈ V`. Choose `c_j ∈ I_j`. Then `S(q, P) = ∑_j ∫ w_j(s, P) ds`, with the
integral from `c_j` to `q^j`, is a complete integral of the stationary equation. -/
@[book "prop:hjac-separation"]
theorem separation (h : IsSeparated H K I V w) (hc : ∀ j, c j ∈ I j) :
    IsStationaryCompleteIntegral H (sepSum c w) K (sepBox I V) where
  isOpen := h.isOpen_box
  smooth := h.contDiffOn_sepSum hc
  det_ne := by
    intro z hz
    rw [det_ne_zero_iff]
    intro b hb
    refine (jacobi_det_ne_zero_iff fun i => fderiv ℝ (fun P => w i (z.1 i, P)) z.2).mp
      (h.det_ne z.1 z.2 hz.1 hz.2) b fun i => ?_
    have h1 : DifferentiableAt ℝ (fun P => gradFst (sepSum c w) (z.1, P)) z.2 := by
      have h2 := contDiffAt_gradFst ((h.contDiffOn_sepSum hc).contDiffAt
        (h.isOpen_box.mem_nhds hz))
      exact DifferentiableAt.comp (g := gradFst (sepSum c w)) (f := fun P => (z.1, P)) z.2
        (h2.differentiableAt (by simp)) (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt
    have h3 : HasFDerivAt (fun P => gradFst (sepSum c w) (z.1, P) i)
        ((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).comp (mixed (sepSum c w) z)) z.2 :=
      (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).hasFDerivAt.comp z.2 h1.hasFDerivAt
    have h4 : (fun P => w i (z.1 i, P)) =ᶠ[𝓝 z.2]
        fun P => gradFst (sepSum c w) (z.1, P) i := by
      filter_upwards [h.isOpen.mem_nhds hz.2] with P hP
      rw [h.gradFst_sepSum hc (z := (z.1, P)) ⟨hz.1, hP⟩]
    rw [h4.fderiv_eq, h3.fderiv]
    change mixed (sepSum c w) z b i = 0
    rw [hb]
    rfl
  solves := by
    intro P q hq
    have h1 : gradient (fun q => sepSum c w (q, P)) q = WithLp.toLp 2 fun j => w j (q j, P) :=
      h.gradFst_sepSum hc (z := (q, P)) hq
    rw [h1]
    exact h.eq_const q P hq.1 hq.2

/-- The implicit functions of a separation: smooth solutions `w_j(s, P)` of the equations
`φ_j(w_j, s, b_j(P)) = a_j(P)` with linear functions `a_j` and `b_j` of the parameters. -/
theorem exists_separated_functions {φ : Fin n → ℝ × (ℝ × ℝ) → ℝ} {O : Fin n → Set (ℝ × (ℝ × ℝ))}
    (hO : ∀ j, IsOpen (O j)) (hφ : ∀ j, ContDiffOn ℝ ∞ (φ j) (O j)) (a b : Fin n → Vec n →L[ℝ] ℝ)
    {q₀ p₀ P₀ : Vec n} (h₀ : ∀ j, (p₀ j, (q₀ j, b j P₀)) ∈ O j)
    (he : ∀ j, φ j (p₀ j, (q₀ j, b j P₀)) = a j P₀)
    (hd : ∀ j, fderiv ℝ (φ j) (p₀ j, (q₀ j, b j P₀)) (1, 0) ≠ 0) {T : Fin n → Set ℝ}
    (hT : ∀ j, IsOpen (T j)) (hT₀ : ∀ j, q₀ j ∈ T j) :
    ∃ (I : Fin n → Set ℝ) (V : Set (Vec n)) (w : Fin n → ℝ × Vec n → ℝ),
      (∀ j, IsOpen (I j)) ∧ (∀ j, (I j).OrdConnected) ∧ IsOpen V ∧ (∀ j, q₀ j ∈ I j) ∧ P₀ ∈ V ∧
        (∀ j, I j ⊆ T j) ∧ (∀ j, ContDiffOn ℝ ∞ (w j) (I j ×ˢ V)) ∧
        (∀ j, w j (q₀ j, P₀) = p₀ j) ∧ ∀ j, ∀ s ∈ I j, ∀ P ∈ V,
          (w j (s, P), (s, b j P)) ∈ O j ∧ φ j (w j (s, P), (s, b j P)) = a j P ∧
          ∀ v, fderiv ℝ (fun P => w j (s, P)) P v = 0 →
            fderiv ℝ (φ j) (w j (s, P), (s, b j P)) (0, (0, b j v)) = a j v := by
  choose N ψ hN hN₀ hψ hψ₀ hsol using fun j => exists_implicit (hO j) (hφ j) (h₀ j) (hd j)
  have hθ : ∀ j, ContDiff ℝ ∞ fun x : ℝ × Vec n => (a j x.2, (x.1, b j x.2)) := fun j =>
    ((a j).contDiff.comp contDiff_snd).prodMk
      (contDiff_fst.prodMk ((b j).contDiff.comp contDiff_snd))
  obtain ⟨I, V, h1, h2, h3, h4, h5, h6⟩ := exists_box (q₀ := q₀) (P₀ := P₀)
    (T := fun j => {x | (a j x.2, (x.1, b j x.2)) ∈ N j} ∩ {x | x.1 ∈ T j})
    (fun j => ((hN j).preimage (hθ j).continuous).inter ((hT j).preimage continuous_fst))
    (fun j => ⟨by
      change (a j P₀, (q₀ j, b j P₀)) ∈ N j
      rw [← he j]
      exact hN₀ j, hT₀ j⟩)
  refine ⟨I, V, fun j x => ψ j (a j x.2, (x.1, b j x.2)), h1, h2, h3, h4, h5,
    fun j s hs => (h6 j s hs P₀ h5).2, fun j => ?_, fun j => ?_, fun j s hs P hP => ?_⟩
  · exact ContDiffOn.comp (g := ψ j) (f := fun x : ℝ × Vec n => (a j x.2, (x.1, b j x.2)))
      (hψ j) (hθ j).contDiffOn fun x hx => (h6 j x.1 hx.1 x.2 hx.2).1
  · change ψ j (a j P₀, (q₀ j, b j P₀)) = p₀ j
    rw [← he j]
    exact hψ₀ j
  · have hx : (a j P, (s, b j P)) ∈ N j := (h6 j s hs P hP).1
    refine ⟨(hsol j _ hx).1, (hsol j _ hx).2, fun v hv => ?_⟩
    have h7 := implicit_deriv (hO j) (hφ j) (hN j) (hψ j) (hsol j) hx (a j v) (0, b j v)
    have h8 : HasFDerivAt (fun P => (a j P, (s, b j P)))
        ((a j).prod ((0 : Vec n →L[ℝ] ℝ).prod (b j))) P :=
      (a j).hasFDerivAt.prodMk ((hasFDerivAt_const s P).prodMk (b j).hasFDerivAt)
    have h9 : HasFDerivAt (ψ j) (fderiv ℝ (ψ j) (a j P, (s, b j P))) (a j P, (s, b j P)) :=
      (((hψ j).contDiffAt ((hN j).mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h10 : HasFDerivAt (fun P => ψ j (a j P, (s, b j P)))
        ((fderiv ℝ (ψ j) (a j P, (s, b j P))).comp
          ((a j).prod ((0 : Vec n →L[ℝ] ℝ).prod (b j)))) P :=
      HasFDerivAt.comp (g := ψ j) (f := fun P => (a j P, (s, b j P))) P h9 h8
    have h11 : fderiv ℝ (ψ j) (a j P, (s, b j P)) (a j v, (0, b j v)) = 0 := by
      change fderiv ℝ (fun P => ψ j (a j P, (s, b j P))) P v = 0 at hv
      rw [h10.fderiv] at hv
      exact hv
    rw [h11, zero_mul, zero_add] at h7
    exact h7

end Separation

/-! ### The two cases of separation -/

section Chain

variable {m : ℕ}

/-- The functions `H_1, …, H_n` of a chain: `H_j = H_j(q^j, p_j, H_{j + 1})` for `j < n` and
`H_n = H_n(q^n, p_n)`.

In Lean: `h_j(q, p, f)` is a function of three numbers for each `j`, and the last one is used at
`f = 0`. -/
structure IsChain (h : Fin (m + 1) → ℝ × ℝ × ℝ → ℝ)
    (G : Fin (m + 1) → Vec (m + 1) × Vec (m + 1) → ℝ) : Prop where
  last : ∀ z, G (Fin.last m) z = h (Fin.last m) (z.1 (Fin.last m), z.2 (Fin.last m), 0)
  step : ∀ (j : Fin m) z,
    G j.castSucc z = h j.castSucc (z.1 j.castSucc, z.2 j.castSucc, G j.succ z)

/-- The parameter `P_{j + 1}`, and `0` for the last `j`. -/
noncomputable def nextProj (j : Fin (m + 1)) : Vec (m + 1) →L[ℝ] ℝ :=
  Fin.lastCases (motive := fun _ => Vec (m + 1) →L[ℝ] ℝ) 0
    (fun i => EuclideanSpace.proj i.succ) j

theorem nextProj_last (P : Vec (m + 1)) : nextProj (Fin.last m) P = 0 := by
  rw [nextProj, Fin.lastCases_last]
  rfl

theorem nextProj_castSucc (j : Fin m) (P : Vec (m + 1)) : nextProj j.castSucc P = P j.succ := by
  rw [nextProj, Fin.lastCases_castSucc]
  rfl

theorem IsChain.eq {h : Fin (m + 1) → ℝ × ℝ × ℝ → ℝ}
    {G : Fin (m + 1) → Vec (m + 1) × Vec (m + 1) → ℝ} (hG : IsChain h G) (j : Fin (m + 1))
    (z : Vec (m + 1) × Vec (m + 1)) :
    G j z = h j (z.1 j, z.2 j, nextProj j (WithLp.toLp 2 fun i => G i z)) := by
  refine Fin.lastCases (motive := fun j => G j z =
    h j (z.1 j, z.2 j, nextProj j (WithLp.toLp 2 fun i => G i z))) ?_ (fun i => ?_) j
  · rw [nextProj_last]
    exact hG.last z
  · rw [nextProj_castSucc]
    exact hG.step i z

/-- The change of the order of the variables: `(p, (q, f)) ↦ (q, (p, f))`. -/
noncomputable def swapPQ : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- **Separation, case 1.** Let `H` be a chain: `H = H_1` with `H_j = H_j(q^j, p_j, H_{j + 1})` for
`j < n` and `H_n = H_n(q^n, p_n)`, and let all the partial derivatives `∂H_j/∂p_j` be not `0` at the
point considered. Then functions `w_j` as in the proposition on separation exist, locally. The
parameters are the values `P_j` of `H_j`, and `K = P_1`. -/
@[book "prop:hjac-separation"]
theorem separation_chain {h : Fin (m + 1) → ℝ × ℝ × ℝ → ℝ}
    {G : Fin (m + 1) → Vec (m + 1) × Vec (m + 1) → ℝ} (hG : IsChain h G)
    {O : Fin (m + 1) → Set (ℝ × ℝ × ℝ)} (hO : ∀ j, IsOpen (O j))
    (hh : ∀ j, ContDiffOn ℝ ∞ (h j) (O j)) {q₀ p₀ P₀ : Vec (m + 1)}
    (hP₀ : ∀ j, P₀ j = G j (q₀, p₀)) (h₀ : ∀ j, (q₀ j, p₀ j, nextProj j P₀) ∈ O j)
    (hd : ∀ j, fderiv ℝ (h j) (q₀ j, p₀ j, nextProj j P₀) (0, 1, 0) ≠ 0) :
    ∃ I V w, IsSeparated (G 0) (fun P => P 0) I V w ∧ (∀ j, q₀ j ∈ I j) ∧ P₀ ∈ V ∧
      ∀ j, w j (q₀ j, P₀) = p₀ j := by
  have hP : P₀ = WithLp.toLp 2 fun i => G i (q₀, p₀) := by
    ext i
    exact hP₀ i
  have hder : ∀ j, ∀ x : ℝ × (ℝ × ℝ), swapPQ x ∈ O j → ∀ v,
      fderiv ℝ (fun x => h j (swapPQ x)) x v = fderiv ℝ (h j) (swapPQ x) (swapPQ v) := by
    intro j x hx v
    have h1 : HasFDerivAt (h j) (fderiv ℝ (h j) (swapPQ x)) (swapPQ x) :=
      (((hh j).contDiffAt ((hO j).mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun x => h j (swapPQ x)) ((fderiv ℝ (h j) (swapPQ x)).comp swapPQ) x :=
      HasFDerivAt.comp (g := h j) (f := swapPQ) x h1 swapPQ.hasFDerivAt
    rw [h2.fderiv]
    rfl
  obtain ⟨I, V, w, h1, h2, h3, h4, h5, -, h6, h7, h8⟩ := exists_separated_functions
    (φ := fun j x => h j (swapPQ x)) (O := fun j => swapPQ ⁻¹' O j) (T := fun _ => univ)
    (fun j => (hO j).preimage swapPQ.continuous)
    (fun j => (hh j).comp swapPQ.contDiff.contDiffOn fun _ hx => hx)
    (fun j => EuclideanSpace.proj j) nextProj (q₀ := q₀) (p₀ := p₀) (P₀ := P₀) h₀
    (fun j => by
      change h j (q₀ j, p₀ j, nextProj j P₀) = P₀ j
      rw [hP₀ j, hG.eq j (q₀, p₀), hP])
    (fun j => by
      rw [hder j _ (h₀ j)]
      exact hd j)
    (fun _ => isOpen_univ) (fun _ => mem_univ _)
  have key : ∀ q P : Vec (m + 1), (∀ j, q j ∈ I j) → P ∈ V → ∀ j,
      G j (q, WithLp.toLp 2 fun j => w j (q j, P)) = P j := by
    intro q P hq hPV j
    have h9 : ∀ j, h j (q j, w j (q j, P), nextProj j P) = P j := fun j =>
      (h8 j (q j) (hq j) P hPV).2.1
    refine Fin.reverseInduction
      (motive := fun j => G j (q, WithLp.toLp 2 fun j => w j (q j, P)) = P j) ?_ ?_ j
    · have h10 := h9 (Fin.last m)
      rw [nextProj_last] at h10
      exact (hG.last _).trans h10
    · intro i hi
      have h10 := h9 i.castSucc
      rw [nextProj_castSucc, ← hi] at h10
      exact (hG.step i _).trans h10
  refine ⟨I, V, w, ⟨h1, h2, h3, h6, fun q P hq hPV => key q P hq hPV 0, fun q P hq hPV => ?_⟩,
    h4, h5, h7⟩
  refine (jacobi_det_ne_zero_iff fun i => fderiv ℝ (fun P => w i (q i, P)) P).mpr fun v hv => ?_
  have h9 : ∀ j, nextProj j v = 0 → v j = 0 := by
    intro j hj
    have h10 := (h8 j (q j) (hq j) P hPV).2.2 v (hv j)
    rw [hj] at h10
    exact h10.symm.trans (map_zero (fderiv ℝ (fun x => h j (swapPQ x)) _))
  have h10 : ∀ j, v j = 0 := fun j =>
    Fin.reverseInduction (motive := fun j => v j = 0) (h9 _ (nextProj_last v))
      (fun i hi => h9 _ ((nextProj_castSucc i v).trans hi)) j
  ext j
  exact h10 j

end Chain

section Quotient

variable {A : ℝ × ℝ → ℝ} {B : ℝ → ℝ} {O : Set (ℝ × ℝ)} {U : Set ℝ}

/-- The function `A(q, p) - E B(q)` of `(p, (q, E))`. -/
def quotFun (A : ℝ × ℝ → ℝ) (B : ℝ → ℝ) (x : ℝ × (ℝ × ℝ)) : ℝ :=
  A (x.2.1, x.1) - x.2.2 * B x.2.1

theorem fderiv_quotFun (hO : IsOpen O) (hA : ContDiffOn ℝ ∞ A O) (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) {x : ℝ × (ℝ × ℝ)} (hx : (x.2.1, x.1) ∈ O) (hx' : x.2.1 ∈ U)
    (r e : ℝ) :
    fderiv ℝ (quotFun A B) x (r, (0, e)) = fderiv ℝ A (x.2.1, x.1) (0, r) - e * B x.2.1 := by
  have h1 : HasFDerivAt A (fderiv ℝ A (x.2.1, x.1)) (x.2.1, x.1) :=
    ((hA.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt B (fderiv ℝ B x.2.1) x.2.1 :=
    ((hB.contDiffAt (hU.mem_nhds hx')).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (x.1 + t * r, (x.2.1, x.2.2 + t * e)))
      ((r, (0, e)) : ℝ × (ℝ × ℝ)) 0 := by
    have h3 : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
      have h4 := ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
      rw [one_mul] at h4
      exact h4
    exact (h3 _ _).prodMk ((hasDerivAt_const _ _).prodMk (h3 _ _))
  have hx0 : (x.1 + 0 * r, (x.2.1, x.2.2 + 0 * e)) = x := by
    rw [zero_mul, zero_mul, add_zero, add_zero]
  have hdiff : HasFDerivAt (quotFun A B) (fderiv ℝ (quotFun A B) x) x := by
    refine DifferentiableAt.hasFDerivAt ?_
    have h4 : DifferentiableAt ℝ (fun x : ℝ × (ℝ × ℝ) => A (x.2.1, x.1)) x :=
      DifferentiableAt.comp (g := A) (f := fun x : ℝ × (ℝ × ℝ) => (x.2.1, x.1)) x
        h1.differentiableAt (by fun_prop)
    have h5 : DifferentiableAt ℝ (fun x : ℝ × (ℝ × ℝ) => B x.2.1) x :=
      DifferentiableAt.comp (g := B) (f := fun x : ℝ × (ℝ × ℝ) => x.2.1) x
        h2.differentiableAt (by fun_prop)
    have h6 : DifferentiableAt ℝ (fun x : ℝ × (ℝ × ℝ) => x.2.2) x := by fun_prop
    exact h4.sub (h6.mul h5)
  have h7 : HasDerivAt (fun t : ℝ => quotFun A B (x.1 + t * r, (x.2.1, x.2.2 + t * e)))
      (fderiv ℝ (quotFun A B) x (r, (0, e))) 0 := by
    have h8 : HasFDerivAt (quotFun A B) (fderiv ℝ (quotFun A B) x)
        (x.1 + 0 * r, (x.2.1, x.2.2 + 0 * e)) := by
      rw [hx0]
      exact hdiff
    exact HasFDerivAt.comp_hasDerivAt 0 (l := quotFun A B)
      (f := fun t : ℝ => (x.1 + t * r, (x.2.1, x.2.2 + t * e))) h8 hline
  have h9 : HasDerivAt (fun t : ℝ => A (x.2.1, x.1 + t * r)) (fderiv ℝ A (x.2.1, x.1) (0, r))
      0 := by
    have h10 : HasFDerivAt A (fderiv ℝ A (x.2.1, x.1)) (x.2.1, x.1 + 0 * r) := by
      rw [zero_mul, add_zero]
      exact h1
    have h11 : HasDerivAt (fun t : ℝ => x.1 + t * r) r 0 := by
      have h12 := ((hasDerivAt_id (0 : ℝ)).mul_const r).const_add x.1
      rw [one_mul] at h12
      exact h12
    exact HasFDerivAt.comp_hasDerivAt 0 (l := A) (f := fun t : ℝ => (x.2.1, x.1 + t * r)) h10
      ((hasDerivAt_const _ _).prodMk h11)
  have h13 : HasDerivAt (fun t : ℝ => (x.2.2 + t * e) * B x.2.1) (e * B x.2.1) 0 := by
    have h14 := (((hasDerivAt_id (0 : ℝ)).mul_const e).const_add x.2.2).mul_const (B x.2.1)
    rw [one_mul] at h14
    exact h14
  exact h7.unique (h9.sub h13)

/-- **Separation, case 2.** Let `n = 2` and `H = (A_1 + A_2)/(B_1 + B_2)` with functions
`A_j(q^j, p_j)` and `B_j(q^j)`, where `B_1 + B_2 ≠ 0` and `∂A_j/∂p_j ≠ 0` at the point considered.
Then functions `w_j` as in the proposition on separation exist, locally. The parameters are `E` and
a constant `β`, and `w_1`, `w_2` solve `A_1(q^1, w_1) - E B_1(q^1) = β` and
`A_2(q^2, w_2) - E B_2(q^2) = -β`. -/
@[book "prop:hjac-separation"]
theorem separation_quotient {A : Fin 2 → ℝ × ℝ → ℝ} {B : Fin 2 → ℝ → ℝ}
    {O : Fin 2 → Set (ℝ × ℝ)} {U : Fin 2 → Set ℝ} (hO : ∀ j, IsOpen (O j))
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) (O j)) (hU : ∀ j, IsOpen (U j))
    (hB : ∀ j, ContDiffOn ℝ ∞ (B j) (U j)) {q₀ p₀ : Vec 2} (h₀ : ∀ j, (q₀ j, p₀ j) ∈ O j)
    (h₀' : ∀ j, q₀ j ∈ U j) (hb : B 0 (q₀ 0) + B 1 (q₀ 1) ≠ 0)
    (hd : ∀ j, fderiv ℝ (A j) (q₀ j, p₀ j) (0, 1) ≠ 0) :
    ∃ I V w, IsSeparated (fun z : Vec 2 × Vec 2 => (A 0 (z.1 0, z.2 0) + A 1 (z.1 1, z.2 1)) /
        (B 0 (z.1 0) + B 1 (z.1 1))) (fun P => P 0) I V w ∧
      (∀ j, q₀ j ∈ I j) ∧ (∃ P₀ ∈ V, ∀ j, w j (q₀ j, P₀) = p₀ j) ∧
      ∀ q P : Vec 2, (∀ j, q j ∈ I j) → P ∈ V →
        A 0 (q 0, w 0 (q 0, P)) - P 0 * B 0 (q 0) = P 1 ∧
        A 1 (q 1, w 1 (q 1, P)) - P 0 * B 1 (q 1) = -P 1 := by
  obtain ⟨E₀, hE₀⟩ : ∃ E₀, E₀ * (B 0 (q₀ 0) + B 1 (q₀ 1)) =
      A 0 (q₀ 0, p₀ 0) + A 1 (q₀ 1, p₀ 1) := ⟨_, div_mul_cancel₀ _ hb⟩
  have hδ : 0 < |B 0 (q₀ 0) + B 1 (q₀ 1)| / 2 := half_pos (abs_pos.mpr hb)
  have hmem : ∀ j, ∀ x : ℝ × (ℝ × ℝ), x ∈ {x : ℝ × (ℝ × ℝ) | (x.2.1, x.1) ∈ O j} ∩
      {x | x.2.1 ∈ U j} → ∀ r e : ℝ, fderiv ℝ (quotFun (A j) (B j)) x (r, (0, e)) =
        fderiv ℝ (A j) (x.2.1, x.1) (0, r) - e * B j x.2.1 := fun j x hx =>
    fderiv_quotFun (hO j) (hA j) (hU j) (hB j) hx.1 hx.2
  obtain ⟨I, V, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_separated_functions
    (φ := fun j => quotFun (A j) (B j))
    (O := fun j => {x : ℝ × (ℝ × ℝ) | (x.2.1, x.1) ∈ O j} ∩ {x | x.2.1 ∈ U j})
    (T := fun j => U j ∩ B j ⁻¹' Metric.ball (B j (q₀ j)) (|B 0 (q₀ 0) + B 1 (q₀ 1)| / 2))
    (fun j => ((hO j).preimage (by fun_prop)).inter ((hU j).preimage (by fun_prop)))
    (fun j => by
      have h1 : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => (x.2.1, x.1) := by fun_prop
      have h2 : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => x.2.1 := by fun_prop
      have h3 : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => x.2.2 := by fun_prop
      have h4 : ContDiffOn ℝ ∞ (fun x : ℝ × (ℝ × ℝ) => A j (x.2.1, x.1))
          ({x : ℝ × (ℝ × ℝ) | (x.2.1, x.1) ∈ O j} ∩ {x | x.2.1 ∈ U j}) :=
        ContDiffOn.comp (g := A j) (hA j) h1.contDiffOn fun _ hx => hx.1
      have h5 : ContDiffOn ℝ ∞ (fun x : ℝ × (ℝ × ℝ) => B j x.2.1)
          ({x : ℝ × (ℝ × ℝ) | (x.2.1, x.1) ∈ O j} ∩ {x | x.2.1 ∈ U j}) :=
        ContDiffOn.comp (g := B j) (hB j) h2.contDiffOn fun _ hx => hx.2
      exact h4.sub (h3.contDiffOn.mul h5))
    (![EuclideanSpace.proj 1, -EuclideanSpace.proj 1]) (fun _ => EuclideanSpace.proj 0)
    (q₀ := q₀) (p₀ := p₀) (P₀ := WithLp.toLp 2 ![E₀, A 0 (q₀ 0, p₀ 0) - E₀ * B 0 (q₀ 0)])
    (fun j => ⟨h₀ j, h₀' j⟩)
    (fun j => by
      revert j
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rfl
      · change A 1 (q₀ 1, p₀ 1) - E₀ * B 1 (q₀ 1) = -(A 0 (q₀ 0, p₀ 0) - E₀ * B 0 (q₀ 0))
        linarith)
    (fun j => by
      have h1 := hmem j (p₀ j, (q₀ j, E₀)) ⟨h₀ j, h₀' j⟩ 1 0
      rw [zero_mul, sub_zero] at h1
      exact fun h2 => hd j (h1.symm.trans h2))
    (fun j => (hB j).continuousOn.isOpen_inter_preimage (hU j) Metric.isOpen_ball)
    (fun j => ⟨h₀' j, mem_preimage.mpr (Metric.mem_ball_self hδ)⟩)
  have hne : ∀ q : Vec 2, (∀ j, q j ∈ I j) → B 0 (q 0) + B 1 (q 1) ≠ 0 := by
    intro q hq h0
    have h10 : |B 0 (q 0) - B 0 (q₀ 0)| < |B 0 (q₀ 0) + B 1 (q₀ 1)| / 2 :=
      (h6 0 (hq 0)).2
    have h11 : |B 1 (q 1) - B 1 (q₀ 1)| < |B 0 (q₀ 0) + B 1 (q₀ 1)| / 2 :=
      (h6 1 (hq 1)).2
    have h12 := abs_add_le (B 0 (q 0) - B 0 (q₀ 0)) (B 1 (q 1) - B 1 (q₀ 1))
    have h13 : B 0 (q 0) - B 0 (q₀ 0) + (B 1 (q 1) - B 1 (q₀ 1)) =
        -(B 0 (q₀ 0) + B 1 (q₀ 1)) := by linarith
    rw [h13, abs_neg] at h12
    linarith
  have key : ∀ q P : Vec 2, (∀ j, q j ∈ I j) → P ∈ V →
      A 0 (q 0, w 0 (q 0, P)) - P 0 * B 0 (q 0) = P 1 ∧
      A 1 (q 1, w 1 (q 1, P)) - P 0 * B 1 (q 1) = -P 1 := fun q P hq hP =>
    ⟨(h9 0 (q 0) (hq 0) P hP).2.1, (h9 1 (q 1) (hq 1) P hP).2.1⟩
  refine ⟨I, V, w, ⟨h1, h2, h3, h7, fun q P hq hP => ?_, fun q P hq hP => ?_⟩, h4,
    ⟨_, h5, h8⟩, key⟩
  · obtain ⟨h10, h11⟩ := key q P hq hP
    change (A 0 (q 0, w 0 (q 0, P)) + A 1 (q 1, w 1 (q 1, P))) / (B 0 (q 0) + B 1 (q 1)) = P 0
    rw [div_eq_iff (hne q hq)]
    linarith
  · refine (jacobi_det_ne_zero_iff fun i => fderiv ℝ (fun P => w i (q i, P)) P).mpr fun v hv => ?_
    have h10 : ∀ j, -(v 0 * B j (q j)) =
        (![EuclideanSpace.proj 1, -EuclideanSpace.proj 1] : Fin 2 → Vec 2 →L[ℝ] ℝ) j v := by
      intro j
      have h11 := h9 j (q j) (hq j) P hP
      have h12 := h11.2.2 v (hv j)
      have h13 := hmem j _ h11.1 0 (v 0)
      have h14 : fderiv ℝ (A j) (q j, w j (q j, P)) ((0 : ℝ), (0 : ℝ)) = 0 :=
        map_zero (fderiv ℝ (A j) (q j, w j (q j, P)))
      have h15 := h13.symm.trans h12
      change fderiv ℝ (A j) (q j, w j (q j, P)) (0, 0) - v 0 * B j (q j) = _ at h15
      rw [h14, zero_sub] at h15
      exact h15
    have h11 : -(v 0 * B 0 (q 0)) = v 1 := h10 0
    have h12 : -(v 0 * B 1 (q 1)) = -v 1 := h10 1
    have h13 : v 0 * (B 0 (q 0) + B 1 (q 1)) = 0 := by linarith
    have h14 : v 0 = 0 := (mul_eq_zero.mp h13).resolve_right (hne q hq)
    rw [h14, zero_mul, neg_zero] at h11
    ext j
    revert j
    exact Fin.forall_fin_two.mpr ⟨h14, h11.symm⟩

end Quotient

/-! ### An integral that starts at a turning point -/

section Turning

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : ℝ × Y → ℝ} {ρ : Y → ℝ}
  {O : Set (ℝ × Y)} {V : Set Y} {R : ℝ}

/-- A turning point `ρ(P)` of `g(r, P)`: the functions `g` and `ρ` are smooth, `g(ρ(P), P) = 0`,
`∂g/∂r > 0` at `r = ρ(P)`, and `g > 0` for `ρ(P) < r < R`. -/
structure IsTurning (g : ℝ × Y → ℝ) (ρ : Y → ℝ) (O : Set (ℝ × Y)) (V : Set Y) (R : ℝ) : Prop where
  isOpen : IsOpen O
  smooth : ContDiffOn ℝ ∞ g O
  isOpen_param : IsOpen V
  smooth_point : ContDiffOn ℝ ∞ ρ V
  mem : ∀ P ∈ V, ∀ r, ρ P ≤ r → r < R → (r, P) ∈ O
  zero : ∀ P ∈ V, ρ P < R → g (ρ P, P) = 0
  deriv_pos : ∀ P ∈ V, ρ P < R → 0 < fderiv ℝ g (ρ P, P) (1, 0)
  pos : ∀ P ∈ V, ∀ r, ρ P < r → r < R → 0 < g (r, P)

/-- The points `(r, P)` with `P ∈ V` and `ρ(P) < r < R`. -/
def turnDom (ρ : Y → ℝ) (V : Set Y) (R : ℝ) : Set (ℝ × Y) :=
  {x | x.2 ∈ V ∧ ρ x.2 < x.1 ∧ x.1 < R}

/-- The point `ρ + (r - ρ) y²`. -/
def turnPt (ρ : Y → ℝ) (p : (ℝ × Y) × ℝ) : ℝ := ρ p.1.2 + (p.1.1 - ρ p.1.2) * p.2 ^ 2

/-- The points `((r, P), y)` for which `ρ + (r - ρ) y²` is less than `R`. -/
def turnSet (ρ : Y → ℝ) (V : Set Y) (R : ℝ) : Set ((ℝ × Y) × ℝ) :=
  {p | p.1 ∈ turnDom ρ V R ∧ turnPt ρ p < R}

/-- The quotient of `g(s, P)` and `s - ρ(P)` at the point `s = ρ + (r - ρ) y²`. -/
noncomputable def turnFac (g : ℝ × Y → ℝ) (ρ : Y → ℝ) (p : (ℝ × Y) × ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, fderiv ℝ g (ρ p.1.2 + (p.1.1 - ρ p.1.2) * p.2 ^ 2 * τ, p.1.2) (1, 0)

/-- The integrand `√g(s, P) ds/dy` after the substitution `s = ρ + (r - ρ) y²`. -/
noncomputable def turnInt (g : ℝ × Y → ℝ) (ρ : Y → ℝ) (p : (ℝ × Y) × ℝ) : ℝ :=
  √(p.1.1 - ρ p.1.2) * (p.1.1 - ρ p.1.2) * (2 * p.2 ^ 2) * √(turnFac g ρ p)

namespace IsTurning

theorem mem_dom_of_mem {p : (ℝ × Y) × ℝ} (hp : p ∈ turnSet ρ V R) {τ : ℝ}
    (h : IsTurning g ρ O V R) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (ρ p.1.2 + (p.1.1 - ρ p.1.2) * p.2 ^ 2 * τ, p.1.2) ∈ O := by
  have h1 : 0 ≤ (p.1.1 - ρ p.1.2) * p.2 ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hp.1.2.1.le) (sq_nonneg _)
  have h2 := mul_nonneg h1 hτ.1
  have h3 := mul_le_of_le_one_right h1 hτ.2
  have h4 : ρ p.1.2 + (p.1.1 - ρ p.1.2) * p.2 ^ 2 < R := hp.2
  exact h.mem _ hp.1.1 _ (by linarith) (by linarith)

theorem contDiffOn_rho (h : IsTurning g ρ O V R) :
    ContDiffOn ℝ ∞ (fun x : ℝ × Y => ρ x.2) (turnDom ρ V R) :=
  ContDiffOn.comp (g := ρ) (f := fun x : ℝ × Y => x.2) h.smooth_point contDiff_snd.contDiffOn
    fun _ hx => hx.1

theorem isOpen_dom (h : IsTurning g ρ O V R) : IsOpen (turnDom ρ V R) := by
  have h1 : IsOpen {x : ℝ × Y | x.2 ∈ V} := h.isOpen_param.preimage continuous_snd
  have h2 : ContinuousOn (fun x : ℝ × Y => ρ x.2 - x.1) {x | x.2 ∈ V} :=
    (h.smooth_point.continuousOn.comp continuousOn_snd fun _ hx => hx).sub continuousOn_fst
  have h3 := h2.isOpen_inter_preimage h1 (isOpen_Iio (a := (0 : ℝ)))
  have h4 : IsOpen {x : ℝ × Y | x.1 < R} := isOpen_lt continuous_fst continuous_const
  have h5 : turnDom ρ V R = ({x : ℝ × Y | x.2 ∈ V} ∩ (fun x : ℝ × Y => ρ x.2 - x.1) ⁻¹' Iio 0) ∩
      {x | x.1 < R} := by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, sub_neg.mpr hx.2.1⟩, hx.2.2⟩,
      fun hx => ⟨hx.1.1, sub_neg.mp hx.1.2, hx.2⟩⟩
  rw [h5]
  exact h3.inter h4

theorem contDiffOn_rho' (h : IsTurning g ρ O V R) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × Y) × ℝ => ρ p.1.2) {p | p.1 ∈ turnDom ρ V R} :=
  ContDiffOn.comp (g := fun x : ℝ × Y => ρ x.2) (f := fun p : (ℝ × Y) × ℝ => p.1)
    h.contDiffOn_rho contDiff_fst.contDiffOn fun _ hp => hp

theorem contDiffOn_sub (h : IsTurning g ρ O V R) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × Y) × ℝ => p.1.1 - ρ p.1.2) {p | p.1 ∈ turnDom ρ V R} := by
  have h1 : ContDiff ℝ ∞ fun p : (ℝ × Y) × ℝ => p.1.1 := by fun_prop
  exact h1.contDiffOn.sub h.contDiffOn_rho'

theorem isOpen_set (h : IsTurning g ρ O V R) : IsOpen (turnSet ρ V R) := by
  have h1 : ContDiff ℝ ∞ fun p : (ℝ × Y) × ℝ => p.2 ^ 2 := by fun_prop
  have h2 : ContDiffOn ℝ ∞ (turnPt ρ) {p | p.1 ∈ turnDom ρ V R} :=
    h.contDiffOn_rho'.add (h.contDiffOn_sub.mul h1.contDiffOn)
  exact h2.continuousOn.isOpen_inter_preimage (h.isOpen_dom.preimage continuous_fst)
    (isOpen_Iio (a := R))

theorem mem_set (h : IsTurning g ρ O V R) {x : ℝ × Y} (hx : x ∈ turnDom ρ V R) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : (x, y) ∈ turnSet ρ V R := by
  have _ := h
  refine ⟨hx, ?_⟩
  have h1 : 0 ≤ x.1 - ρ x.2 := sub_nonneg.mpr hx.2.1.le
  have h2 : y ^ 2 ≤ 1 := pow_le_one₀ hy.1 hy.2
  have h3 := mul_le_of_le_one_right h1 h2
  have h4 := hx.2.2
  change ρ x.2 + (x.1 - ρ x.2) * y ^ 2 < R
  linarith

theorem contDiffOn_integrand (h : IsTurning g ρ O V R) :
    ContDiffOn ℝ ∞ (Function.uncurry fun (p : (ℝ × Y) × ℝ) (τ : ℝ) =>
      fderiv ℝ g (ρ p.1.2 + (p.1.1 - ρ p.1.2) * p.2 ^ 2 * τ, p.1.2) (1, 0))
      (turnSet ρ V R ×ˢ uIcc (0 : ℝ) 1) := by
  have h1 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ g x (1, 0)) O :=
    (h.smooth.fderiv_of_isOpen (m := ∞) h.isOpen (by simp)).clm_apply contDiffOn_const
  have hs : MapsTo (fun q : ((ℝ × Y) × ℝ) × ℝ => q.1) (turnSet ρ V R ×ˢ uIcc (0 : ℝ) 1)
      {p | p.1 ∈ turnDom ρ V R} := fun q hq => hq.1.1
  have h2 := ContDiffOn.comp (f := fun q : ((ℝ × Y) × ℝ) × ℝ => q.1) h.contDiffOn_rho'
    contDiff_fst.contDiffOn hs
  have h3 := ContDiffOn.comp (f := fun q : ((ℝ × Y) × ℝ) × ℝ => q.1) h.contDiffOn_sub
    contDiff_fst.contDiffOn hs
  have h4 : ContDiff ℝ ∞ fun q : ((ℝ × Y) × ℝ) × ℝ => q.1.2 ^ 2 := by fun_prop
  have h5 : ContDiff ℝ ∞ fun q : ((ℝ × Y) × ℝ) × ℝ => q.2 := by fun_prop
  have h6 : ContDiff ℝ ∞ fun q : ((ℝ × Y) × ℝ) × ℝ => q.1.1.2 := by fun_prop
  refine ContDiffOn.comp (g := fun x => fderiv ℝ g x (1, 0))
    (f := fun q : ((ℝ × Y) × ℝ) × ℝ =>
      (ρ q.1.1.2 + (q.1.1.1 - ρ q.1.1.2) * q.1.2 ^ 2 * q.2, q.1.1.2)) h1
    ((h2.add ((h3.mul h4.contDiffOn).mul h5.contDiffOn)).prodMk h6.contDiffOn) fun q hq => ?_
  have h7 := hq.2
  rw [uIcc_of_le zero_le_one] at h7
  exact h.mem_dom_of_mem hq.1 h7

theorem contDiffOn_fac (h : IsTurning g ρ O V R) :
    ContDiffOn ℝ ∞ (turnFac g ρ) (turnSet ρ V R) :=
  ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume) h.isOpen_set
    h.contDiffOn_integrand

/-- The factorization `g(s, P) = (s - ρ) h` at the point `s = ρ + (r - ρ) y²`. -/
theorem mul_fac (h : IsTurning g ρ O V R) {p : (ℝ × Y) × ℝ} (hp : p ∈ turnSet ρ V R) :
    (p.1.1 - ρ p.1.2) * p.2 ^ 2 * turnFac g ρ p = g (turnPt ρ p, p.1.2) := by
  have h1 : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun τ => g (ρ p.1.2 + (p.1.1 - ρ p.1.2) * p.2 ^ 2 * τ, p.1.2))
      ((p.1.1 - ρ p.1.2) * p.2 ^ 2 *
        fderiv ℝ g (ρ p.1.2 + (p.1.1 - ρ p.1.2) * p.2 ^ 2 * τ, p.1.2) (1, 0)) τ := by
    intro τ hτ
    rw [uIcc_of_le zero_le_one] at hτ
    have h2 := ((h.smooth.contDiffAt (h.isOpen.mem_nhds (h.mem_dom_of_mem hp hτ))).differentiableAt
      (by simp)).hasFDerivAt
    have h3 : HasDerivAt (fun τ => ρ p.1.2 + (p.1.1 - ρ p.1.2) * p.2 ^ 2 * τ)
        ((p.1.1 - ρ p.1.2) * p.2 ^ 2) τ := by
      have h4 := ((hasDerivAt_id τ).const_mul ((p.1.1 - ρ p.1.2) * p.2 ^ 2)).const_add (ρ p.1.2)
      rw [mul_one] at h4
      exact h4
    have h5 := HasFDerivAt.comp_hasDerivAt τ (l := g)
      (f := fun τ => (ρ p.1.2 + (p.1.1 - ρ p.1.2) * p.2 ^ 2 * τ, p.1.2)) h2
      (h3.prodMk (hasDerivAt_const τ p.1.2))
    have h6 : (((p.1.1 - ρ p.1.2) * p.2 ^ 2, (0 : Y)) : ℝ × Y) =
        ((p.1.1 - ρ p.1.2) * p.2 ^ 2) • ((1 : ℝ), (0 : Y)) := by
      rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    rw [h6, map_smul, smul_eq_mul] at h5
    exact h5
  have h2 : ContinuousOn (fun τ => fderiv ℝ g
      (ρ p.1.2 + (p.1.1 - ρ p.1.2) * p.2 ^ 2 * τ, p.1.2) (1, 0)) (uIcc (0 : ℝ) 1) :=
    ContinuousOn.comp (f := fun τ : ℝ => (p, τ)) h.contDiffOn_integrand.continuousOn
      (by fun_prop) fun τ hτ => ⟨hp, hτ⟩
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    ((continuousOn_const.mul h2).intervalIntegrable)
  have h4 : ρ p.1.2 < R := hp.1.2.1.trans hp.1.2.2
  rw [intervalIntegral.integral_const_mul, mul_zero, add_zero, mul_one, h.zero _ hp.1.1 h4,
    sub_zero] at h3
  exact h3

theorem fac_pos (h : IsTurning g ρ O V R) {p : (ℝ × Y) × ℝ} (hp : p ∈ turnSet ρ V R) :
    0 < turnFac g ρ p := by
  have h0 : 0 < p.1.1 - ρ p.1.2 := sub_pos.mpr hp.1.2.1
  by_cases hy : p.2 = 0
  · have h1 : turnFac g ρ p = fderiv ℝ g (ρ p.1.2, p.1.2) (1, 0) := by
      rw [turnFac, hy]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
        add_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [h1]
    exact h.deriv_pos _ hp.1.1 (hp.1.2.1.trans hp.1.2.2)
  · have h1 : 0 < (p.1.1 - ρ p.1.2) * p.2 ^ 2 := mul_pos h0 (pow_pos' hy)
    refine pos_of_mul_pos_right (a := (p.1.1 - ρ p.1.2) * p.2 ^ 2) ?_ h1.le
    rw [h.mul_fac hp]
    exact h.pos _ hp.1.1 _ (lt_add_of_pos_right _ h1) hp.2
where
  pow_pos' {y : ℝ} (hy : y ≠ 0) : 0 < y ^ 2 := by positivity

theorem contDiffOn_int (h : IsTurning g ρ O V R) :
    ContDiffOn ℝ ∞ (turnInt g ρ) (turnSet ρ V R) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : (ℝ × Y) × ℝ => p.1.1 - ρ p.1.2) (turnSet ρ V R) :=
    h.contDiffOn_sub.mono fun _ hp => hp.1
  have h2 : ContDiff ℝ ∞ fun p : (ℝ × Y) × ℝ => 2 * p.2 ^ 2 := by fun_prop
  exact (((h1.sqrt fun p hp => (sub_pos.mpr hp.1.2.1).ne').mul h1).mul h2.contDiffOn).mul
    (h.contDiffOn_fac.sqrt fun p hp => (h.fac_pos hp).ne')

theorem sqrt_eq (h : IsTurning g ρ O V R) {p : (ℝ × Y) × ℝ} (hp : p ∈ turnSet ρ V R)
    (hy : 0 ≤ p.2) :
    √(g (turnPt ρ p, p.1.2)) = √(p.1.1 - ρ p.1.2) * p.2 * √(turnFac g ρ p) := by
  have h0 : 0 ≤ p.1.1 - ρ p.1.2 := (sub_pos.mpr hp.1.2.1).le
  rw [← h.mul_fac hp, Real.sqrt_mul (mul_nonneg h0 (sq_nonneg _)), Real.sqrt_mul h0,
    Real.sqrt_sq hy]

theorem int_eq (h : IsTurning g ρ O V R) {p : (ℝ × Y) × ℝ} (hp : p ∈ turnSet ρ V R)
    (hy : 0 ≤ p.2) :
    turnInt g ρ p = √(g (turnPt ρ p, p.1.2)) * ((p.1.1 - ρ p.1.2) * (2 * p.2)) := by
  rw [h.sqrt_eq hp hy, turnInt]
  ring

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem hasDerivAt_turnPt (x : ℝ × Y) (y : ℝ) :
    HasDerivAt (fun y => turnPt ρ (x, y)) ((x.1 - ρ x.2) * (2 * y)) y := by
  have h1 := (((hasDerivAt_id y).pow 2).const_mul (x.1 - ρ x.2)).const_add (ρ x.2)
  refine h1.congr_deriv ?_
  simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem turnPt_zero (x : ℝ × Y) : turnPt ρ (x, 0) = ρ x.2 := by
  simp [turnPt]

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem turnPt_one (x : ℝ × Y) : turnPt ρ (x, 1) = x.1 := by
  simp [turnPt]

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem strictMonoOn_turnPt {x : ℝ × Y} (hx : x ∈ turnDom ρ V R) :
    StrictMonoOn (fun y => turnPt ρ (x, y)) (Icc 0 1) := by
  intro y hy z _ hyz
  have h1 : y ^ 2 < z ^ 2 := pow_lt_pow_left₀ hyz hy.1 two_ne_zero
  have h2 := mul_lt_mul_of_pos_left h1 (sub_pos.mpr hx.2.1)
  change ρ x.2 + (x.1 - ρ x.2) * y ^ 2 < ρ x.2 + (x.1 - ρ x.2) * z ^ 2
  linarith

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem image_turnPt {x : ℝ × Y} (hx : x ∈ turnDom ρ V R) :
    (fun y => turnPt ρ (x, y)) '' Ioo 0 1 = Ioo (ρ x.2) x.1 := by
  have hc : ContinuousOn (fun y => turnPt ρ (x, y)) (Icc 0 1) := fun y _ =>
    (hasDerivAt_turnPt x y).continuousAt.continuousWithinAt
  have hm := strictMonoOn_turnPt hx
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    have h1 := hm (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hy) hy.1
    have h2 := hm (Ioo_subset_Icc_self hy) (right_mem_Icc.mpr zero_le_one) hy.2
    change turnPt ρ (x, 0) < turnPt ρ (x, y) at h1
    change turnPt ρ (x, y) < turnPt ρ (x, 1) at h2
    rw [turnPt_zero] at h1
    rw [turnPt_one] at h2
    exact ⟨h1, h2⟩
  · have h1 := intermediate_value_Ioo zero_le_one hc
    change Ioo (turnPt ρ (x, 0)) (turnPt ρ (x, 1)) ⊆ _ at h1
    rwa [turnPt_zero, turnPt_one] at h1

/-- The integral from the turning point, after the substitution. -/
theorem integral_eq (h : IsTurning g ρ O V R) {x : ℝ × Y} (hx : x ∈ turnDom ρ V R) :
    ∫ s in ρ x.2..x.1, √(g (s, x.2)) = endInt (turnInt g ρ) 0 (x, 1) := by
  have hc : ContinuousOn (fun s => √(g (s, x.2)))
      ((fun y => turnPt ρ (x, y)) '' uIcc (0 : ℝ) 1) := by
    refine Real.continuous_sqrt.comp_continuousOn (ContinuousOn.comp (g := g)
      (f := fun s => (s, x.2)) h.smooth.continuousOn (by fun_prop) ?_)
    rintro _ ⟨y, hy, rfl⟩
    rw [uIcc_of_le zero_le_one] at hy
    have h1 := h.mem_dom_of_mem (h.mem_set hx hy) (right_mem_Icc.mpr zero_le_one)
    rw [mul_one] at h1
    exact h1
  have h1 := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1)
    (f := fun y => turnPt ρ (x, y)) (f' := fun y => (x.1 - ρ x.2) * (2 * y))
    (g := fun s => √(g (s, x.2))) (fun y _ => hasDerivAt_turnPt x y) (by fun_prop) hc
  rw [turnPt_zero, turnPt_one] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le zero_le_one] at hy
  exact (h.int_eq (h.mem_set hx hy) hy.1).symm

theorem mem_path (h : IsTurning g ρ O V R) {x : ℝ × Y} (hx : x ∈ turnDom ρ V R) :
    (x, (1 : ℝ)) ∈ pathSet (turnSet ρ V R) 0 :=
  mem_pathSet_iff.mpr fun y hy => by
    rw [uIcc_of_le zero_le_one] at hy
    exact h.mem_set hx hy

/-- The derivative of the integrand in the direction `v` of the parameters. -/
theorem hasDerivAt_boundary (h : IsTurning g ρ O V R) {x : ℝ × Y} (hx : x ∈ turnDom ρ V R) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (v : Y) :
    HasDerivAt (fun y => √(g (turnPt ρ (x, y), x.2)) * (fderiv ℝ ρ x.2 v * (1 - y ^ 2)))
      (fderiv ℝ (turnInt g ρ) (x, y) ((0, v), 0) - fderiv ℝ g (turnPt ρ (x, y), x.2) (0, v) *
        ((x.1 - ρ x.2) * (2 * y)) / (2 * √(g (turnPt ρ (x, y), x.2)))) y := by
  have hy' := Ioo_subset_Icc_self hy
  have hpS := h.mem_set hx hy'
  have hpO : (turnPt ρ (x, y), x.2) ∈ O := by
    have h1 := h.mem_dom_of_mem hpS (right_mem_Icc.mpr zero_le_one)
    rw [mul_one] at h1
    exact h1
  have hgpos : 0 < g (turnPt ρ (x, y), x.2) := by
    refine h.pos _ hx.1 _ ?_ hpS.2
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hx.2.1) (pow_pos hy.1 2))
  have hG : HasFDerivAt g (fderiv ℝ g (turnPt ρ (x, y), x.2)) (turnPt ρ (x, y), x.2) :=
    ((h.smooth.contDiffAt (h.isOpen.mem_nhds hpO)).differentiableAt (by simp)).hasFDerivAt
  have hsplit : ∀ (r : ℝ) (u : Y), fderiv ℝ g (turnPt ρ (x, y), x.2) (r, u) =
      r * fderiv ℝ g (turnPt ρ (x, y), x.2) (1, 0) +
        fderiv ℝ g (turnPt ρ (x, y), x.2) (0, u) := by
    intro r u
    have h1 : ((r, u) : ℝ × Y) = r • ((1 : ℝ), (0 : Y)) + (0, u) := by
      rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero, zero_add]
    conv_lhs => rw [h1]
    rw [map_add, map_smul, smul_eq_mul]
  -- the derivative in `y`
  have h1 : HasDerivAt (fun y => g (turnPt ρ (x, y), x.2))
      (fderiv ℝ g (turnPt ρ (x, y), x.2) ((x.1 - ρ x.2) * (2 * y), 0)) y :=
    HasFDerivAt.comp_hasDerivAt y (l := g) (f := fun y => (turnPt ρ (x, y), x.2)) hG
      ((hasDerivAt_turnPt x y).prodMk (hasDerivAt_const y x.2))
  have h2 : HasDerivAt (fun y : ℝ => fderiv ℝ ρ x.2 v * (1 - y ^ 2))
      (fderiv ℝ ρ x.2 v * -(2 * y)) y := by
    have h3 := (((hasDerivAt_id y).pow 2).const_sub 1).const_mul (fderiv ℝ ρ x.2 v)
    refine h3.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  have h3 := (h1.sqrt hgpos.ne').mul h2
  -- the derivative in the parameters
  have hl : HasDerivAt (fun t : ℝ => x.2 + t • v) v 0 := by
    have h4 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x.2
    rw [one_smul] at h4
    exact h4
  have hl0 : x.2 + (0 : ℝ) • v = x.2 := by rw [zero_smul, add_zero]
  have hρ : HasDerivAt (fun t : ℝ => ρ (x.2 + t • v)) (fderiv ℝ ρ x.2 v) 0 := by
    have h4 : HasFDerivAt ρ (fderiv ℝ ρ x.2) (x.2 + (0 : ℝ) • v) := by
      rw [hl0]
      exact ((h.smooth_point.contDiffAt (h.isOpen_param.mem_nhds hx.1)).differentiableAt
        (by simp)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 (l := ρ) (f := fun t : ℝ => x.2 + t • v) h4 hl
  have hs : HasDerivAt (fun t : ℝ => turnPt ρ ((x.1, x.2 + t • v), y))
      (fderiv ℝ ρ x.2 v * (1 - y ^ 2)) 0 := by
    have h4 := hρ.add ((hρ.const_sub x.1).mul_const (y ^ 2))
    refine h4.congr_deriv ?_
    ring
  have h4 : HasDerivAt (fun t : ℝ => g (turnPt ρ ((x.1, x.2 + t • v), y), x.2 + t • v))
      (fderiv ℝ g (turnPt ρ (x, y), x.2) (fderiv ℝ ρ x.2 v * (1 - y ^ 2), v)) 0 := by
    have h5 : HasFDerivAt g (fderiv ℝ g (turnPt ρ (x, y), x.2))
        (turnPt ρ ((x.1, x.2 + (0 : ℝ) • v), y), x.2 + (0 : ℝ) • v) := by
      rw [hl0]
      exact hG
    exact HasFDerivAt.comp_hasDerivAt 0 (l := g)
      (f := fun t : ℝ => (turnPt ρ ((x.1, x.2 + t • v), y), x.2 + t • v)) h5 (hs.prodMk hl)
  have hg0 : g (turnPt ρ ((x.1, x.2 + (0 : ℝ) • v), y), x.2 + (0 : ℝ) • v) ≠ 0 := by
    rw [hl0]
    exact hgpos.ne'
  have h5 := (h4.sqrt hg0).mul ((hρ.const_sub x.1).mul_const (2 * y))
  have h6 : HasDerivAt (fun t : ℝ => turnInt g ρ ((x.1, x.2 + t • v), y))
      (fderiv ℝ (turnInt g ρ) (x, y) ((0, v), 0)) 0 := by
    have h7 : HasFDerivAt (turnInt g ρ) (fderiv ℝ (turnInt g ρ) (x, y))
        ((x.1, x.2 + (0 : ℝ) • v), y) := by
      rw [hl0]
      exact ((h.contDiffOn_int.contDiffAt (h.isOpen_set.mem_nhds hpS)).differentiableAt
        (by simp)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 (l := turnInt g ρ)
      (f := fun t : ℝ => ((x.1, x.2 + t • v), y)) h7
      (((hasDerivAt_const _ _).prodMk hl).prodMk (hasDerivAt_const _ _))
  have h7 : (fun t : ℝ => turnInt g ρ ((x.1, x.2 + t • v), y)) =ᶠ[𝓝 0] fun t : ℝ =>
      √(g (turnPt ρ ((x.1, x.2 + t • v), y), x.2 + t • v)) *
        ((x.1 - ρ (x.2 + t • v)) * (2 * y)) := by
    have h8 : ContinuousAt (fun t : ℝ => ((x.1, x.2 + t • v), y)) 0 := by fun_prop
    have h9 : turnSet ρ V R ∈ 𝓝 ((x.1, x.2 + (0 : ℝ) • v), y) := by
      rw [hl0]
      exact h.isOpen_set.mem_nhds hpS
    filter_upwards [h8.eventually h9] with t ht
    exact h.int_eq ht hy.1.le
  have h8 := (h6.congr_of_eventuallyEq h7.symm).unique h5
  refine h3.congr_deriv ?_
  rw [h8, hl0, hsplit ((x.1 - ρ x.2) * (2 * y)) 0,
    hsplit (fderiv ℝ ρ x.2 v * (1 - y ^ 2)) v]
  have h9 : fderiv ℝ g (turnPt ρ (x, y), x.2) ((0 : ℝ), (0 : Y)) = 0 :=
    map_zero (fderiv ℝ g (turnPt ρ (x, y), x.2))
  have h10 : √(g (turnPt ρ (x, y), x.2)) ≠ 0 := (Real.sqrt_pos.mpr hgpos).ne'
  rw [h9]
  change _ = (_ / (2 * √(g (turnPt ρ (x, y), x.2)))) * ((x.1 - ρ x.2) * (2 * y)) +
    √(g (turnPt ρ (x, y), x.2)) * (-fderiv ℝ ρ x.2 v * (2 * y)) - _
  field_simp
  ring

/-- The derivative of the integral in the direction `v` of the parameters. -/
theorem fderiv_integral (h : IsTurning g ρ O V R) {x : ℝ × Y} (hx : x ∈ turnDom ρ V R) (v : Y) :
    ∫ y in (0 : ℝ)..1, fderiv ℝ (turnInt g ρ) (x, y) ((0, v), 0) =
      ∫ s in ρ x.2..x.1, fderiv ℝ g (s, x.2) (0, v) / (2 * √(g (s, x.2))) := by
  have hline : ContinuousOn (fun y : ℝ => (x, y)) (Icc (0 : ℝ) 1) := by fun_prop
  have hS : MapsTo (fun y : ℝ => (x, y)) (Icc (0 : ℝ) 1) (turnSet ρ V R) := fun y hy =>
    h.mem_set hx hy
  have hO : ∀ y ∈ Icc (0 : ℝ) 1, (turnPt ρ (x, y), x.2) ∈ O := by
    intro y hy
    have h1 := h.mem_dom_of_mem (h.mem_set hx hy) (right_mem_Icc.mpr zero_le_one)
    rw [mul_one] at h1
    exact h1
  have hpt : ContinuousOn (fun y : ℝ => (turnPt ρ (x, y), x.2)) (Icc (0 : ℝ) 1) := fun y _ =>
    ((hasDerivAt_turnPt x y).continuousAt.prodMk continuousAt_const).continuousWithinAt
  have hfac : ContinuousOn (fun y : ℝ => √(turnFac g ρ (x, y))) (Icc (0 : ℝ) 1) :=
    Real.continuous_sqrt.comp_continuousOn (h.contDiffOn_fac.continuousOn.comp hline hS)
  -- the two integrands
  have h1 : ContinuousOn (fun y : ℝ => fderiv ℝ (turnInt g ρ) (x, y) ((0, v), 0))
      (Icc (0 : ℝ) 1) :=
    ((h.contDiffOn_int.continuousOn_fderiv_of_isOpen h.isOpen_set (by simp)).comp hline
      hS).clm_apply continuousOn_const
  have h2 : ContinuousOn (fun y : ℝ => fderiv ℝ g (turnPt ρ (x, y), x.2) (0, v) *
      √(x.1 - ρ x.2) / √(turnFac g ρ (x, y))) (Icc (0 : ℝ) 1) :=
    ((((h.smooth.continuousOn_fderiv_of_isOpen h.isOpen (by simp)).comp hpt hO).clm_apply
      continuousOn_const).mul continuousOn_const).div hfac fun y hy =>
        (Real.sqrt_pos.mpr (h.fac_pos (h.mem_set hx hy))).ne'
  have h3 : ∀ y ∈ Ioo (0 : ℝ) 1, fderiv ℝ g (turnPt ρ (x, y), x.2) (0, v) *
      ((x.1 - ρ x.2) * (2 * y)) / (2 * √(g (turnPt ρ (x, y), x.2))) =
      fderiv ℝ g (turnPt ρ (x, y), x.2) (0, v) * √(x.1 - ρ x.2) / √(turnFac g ρ (x, y)) := by
    intro y hy
    have h4 := h.mem_set hx (Ioo_subset_Icc_self hy)
    have h5 : √(g (turnPt ρ (x, y), x.2)) = √(x.1 - ρ x.2) * y * √(turnFac g ρ (x, y)) :=
      h.sqrt_eq h4 hy.1.le
    have h6 : 0 < x.1 - ρ x.2 := sub_pos.mpr hx.2.1
    have h7 : √(x.1 - ρ x.2) ≠ 0 := (Real.sqrt_pos.mpr h6).ne'
    have h8 : √(turnFac g ρ (x, y)) ≠ 0 := (Real.sqrt_pos.mpr (h.fac_pos h4)).ne'
    have h9 : √(x.1 - ρ x.2) * √(x.1 - ρ x.2) = x.1 - ρ x.2 := Real.mul_self_sqrt h6.le
    have h10 : y ≠ 0 := hy.1.ne'
    rw [h5, div_eq_div_iff (by positivity) h8]
    linear_combination (-fderiv ℝ g (turnPt ρ (x, y), x.2) (0, v) * (2 * y) *
      √(turnFac g ρ (x, y))) * h9
  have h4 : ContinuousOn (fun y => √(g (turnPt ρ (x, y), x.2)) *
      (fderiv ℝ ρ x.2 v * (1 - y ^ 2))) (Icc (0 : ℝ) 1) :=
    (Real.continuous_sqrt.comp_continuousOn (h.smooth.continuousOn.comp hpt hO)).mul
      (by fun_prop)
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one h4
    (f' := fun y => fderiv ℝ (turnInt g ρ) (x, y) ((0, v), 0) -
      fderiv ℝ g (turnPt ρ (x, y), x.2) (0, v) * √(x.1 - ρ x.2) / √(turnFac g ρ (x, y)))
    (fun y hy => by
      rw [← h3 y hy]
      exact h.hasDerivAt_boundary hx hy v)
    ((h1.sub h2).intervalIntegrable_of_Icc zero_le_one)
  have h6 : g (turnPt ρ (x, 0), x.2) = 0 := by
    rw [turnPt_zero]
    exact h.zero _ hx.1 (hx.2.1.trans hx.2.2)
  rw [h6, Real.sqrt_zero, zero_mul, one_pow, sub_self, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_sub (h1.intervalIntegrable_of_Icc zero_le_one)
      (h2.intervalIntegrable_of_Icc zero_le_one), sub_eq_zero] at h5
  rw [h5, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hx.2.1.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← image_turnPt hx, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun y _ => (hasDerivAt_turnPt x y).hasDerivWithinAt)
      ((strictMonoOn_turnPt hx).injOn.mono Ioo_subset_Icc_self)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  have h7 : 0 ≤ (x.1 - ρ x.2) * (2 * y) :=
    mul_nonneg (sub_nonneg.mpr hx.2.1.le) (mul_nonneg zero_le_two hy.1.le)
  change _ = |(x.1 - ρ x.2) * (2 * y)| * (fderiv ℝ g (turnPt ρ (x, y), x.2) (0, v) /
    (2 * √(g (turnPt ρ (x, y), x.2))))
  rw [← h3 y hy, abs_of_nonneg h7]
  ring

end IsTurning

/-- **Start at a turning point.** Let `g(r, P)` and `ρ(P)` be smooth with `g(ρ(P), P) = 0` and
`∂g/∂r > 0` at `r = ρ(P)`. Let `g > 0` for `ρ(P) < r < R`. Then `F(r, P) = ∫ √g(s, P) ds`, with the
integral over `s` from `ρ(P)` to `r`, is smooth for `ρ(P) < r < R`, and
`∂F/∂P_j = ∫ (∂g/∂P_j)/(2√g) ds`.

In Lean: the derivative is in any direction `v` of the space of the parameters. -/
@[book "lem:hjac-turning"]
theorem turning_point (h : IsTurning g ρ O V R) :
    ContDiffOn ℝ ∞ (fun x : ℝ × Y => ∫ s in ρ x.2..x.1, √(g (s, x.2))) (turnDom ρ V R) ∧
      ∀ x ∈ turnDom ρ V R, ∀ v : Y,
        fderiv ℝ (fun x : ℝ × Y => ∫ s in ρ x.2..x.1, √(g (s, x.2))) x (0, v) =
          ∫ s in ρ x.2..x.1, fderiv ℝ g (s, x.2) (0, v) / (2 * √(g (s, x.2))) := by
  have h1 : ContDiffOn ℝ ∞ (fun x : ℝ × Y => endInt (turnInt g ρ) 0 (x, 1)) (turnDom ρ V R) := by
    have h2 : ContDiff ℝ ∞ fun x : ℝ × Y => (x, (1 : ℝ)) := by fun_prop
    exact ContDiffOn.comp (g := endInt (turnInt g ρ) 0) (f := fun x : ℝ × Y => (x, (1 : ℝ)))
      (contDiffOn_endInt h.isOpen_set h.contDiffOn_int) h2.contDiffOn fun x hx => h.mem_path hx
  refine ⟨h1.congr fun x hx => h.integral_eq hx, fun x hx v => ?_⟩
  have h2 : (fun x : ℝ × Y => ∫ s in ρ x.2..x.1, √(g (s, x.2))) =ᶠ[𝓝 x]
      fun x : ℝ × Y => endInt (turnInt g ρ) 0 (x, 1) :=
    eventuallyEq_of_mem (h.isOpen_dom.mem_nhds hx) fun x hx => h.integral_eq hx
  have h3 : HasFDerivAt (endInt (turnInt g ρ) 0) (fderiv ℝ (endInt (turnInt g ρ) 0) (x, 1))
      (x, 1) :=
    (((contDiffOn_endInt h.isOpen_set h.contDiffOn_int).contDiffAt
      ((isOpen_pathSet h.isOpen_set).mem_nhds (h.mem_path hx))).differentiableAt
        (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (fun x : ℝ × Y => endInt (turnInt g ρ) 0 (x, 1))
      ((fderiv ℝ (endInt (turnInt g ρ) 0) (x, 1)).comp
        (ContinuousLinearMap.inl ℝ (ℝ × Y) ℝ)) x :=
    HasFDerivAt.comp (g := endInt (turnInt g ρ) 0) (f := fun x : ℝ × Y => (x, (1 : ℝ))) x h3
      (hasFDerivAt_prodMk_left x 1)
  rw [h2.fderiv_eq, h4.fderiv]
  change fderiv ℝ (endInt (turnInt g ρ) 0) (x, 1) ((0, v), 0) = _
  rw [fderiv_endInt h.isOpen_set h.contDiffOn_int (h.mem_path hx), zero_mul, add_zero]
  exact h.fderiv_integral hx v

end Turning

/-! ### Wave fronts and rays -/

section Fronts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U S : E → ℝ} {e : ℝ} {V : Set E}

/-- The gradient of `S` in the metric `G`: the vector `X` at `q` with `G(q)(X, ·) = dS(q)`. -/
noncomputable def metricGrad (G : E → E →L[ℝ] E →L[ℝ] ℝ) (S : E → ℝ) (q : E) : E :=
  (G q).inverse (fderiv ℝ S q)

/-- `S` is a smooth solution of `½|dS|² + U = e` on the open set `V`, with `U < e`. The metric `G`
and the potential `U` are smooth on `V`, and `|dS|²` is `dS(grad S)`. -/
structure IsFrontSolution (G : E → E →L[ℝ] E →L[ℝ] ℝ) (U : E → ℝ) (e : ℝ) (V : Set E)
    (S : E → ℝ) : Prop where
  isOpen : IsOpen V
  smoothG : ContDiffOn ℝ ∞ G V
  symm : ∀ q u w, G q u w = G q w u
  pos : ∀ q ∈ V, ∀ v ≠ 0, 0 < G q v v
  smoothU : ContDiffOn ℝ ∞ U V
  smooth : ContDiffOn ℝ ∞ S V
  solves : ∀ q ∈ V, 1 / 2 * fderiv ℝ S q (metricGrad G S q) + U q = e
  lt : ∀ q ∈ V, U q < e

namespace IsFrontSolution

variable [FiniteDimensional ℝ E] (h : IsFrontSolution G U e V S) {q : E}

include h

theorem exists_equiv (hq : q ∈ V) :
    ∃ A : E ≃L[ℝ] (E →L[ℝ] ℝ), (A : E →L[ℝ] E →L[ℝ] ℝ) = G q :=
  exists_equiv_of_injective (G q) (fun v hv => by
    by_contra hne
    have h1 := h.pos q hq v hne
    rw [hv, zero_apply] at h1
    exact lt_irrefl _ h1) (finrank_dual' E).symm

theorem apply_grad (hq : q ∈ V) : G q (metricGrad G S q) = fderiv ℝ S q := by
  obtain ⟨A, hA⟩ := h.exists_equiv hq
  rw [metricGrad, ← hA, ContinuousLinearMap.inverse_equiv]
  exact A.apply_symm_apply _

theorem contDiffAt_grad (hq : q ∈ V) : ContDiffAt ℝ ∞ (metricGrad G S) q := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨A, hA⟩ := h.exists_equiv hq
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (G q) := by
    rw [← hA]
    exact contDiffAt_map_inverse A
  have h2 : ContDiffAt ℝ ∞ (fun x => (G x).inverse) q :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) q h1
      (h.smoothG.contDiffAt (h.isOpen.mem_nhds hq))
  exact h2.clm_apply ((h.smooth.contDiffAt (h.isOpen.mem_nhds hq)).fderiv_right (m := ∞) (by simp))

/-- The square of the length of `grad S` is `2(e - U)`. -/
theorem grad_grad (hq : q ∈ V) :
    G q (metricGrad G S q) (metricGrad G S q) = 2 * (e - U q) := by
  rw [h.apply_grad hq]
  linarith [h.solves q hq]

/-- The derivative of the equation `H(q, dS(q)) = e`. -/
theorem second_fderiv (hq : q ∈ V) (w : E) :
    fderiv ℝ (fderiv ℝ S) q (metricGrad G S q) w =
      1 / 2 * fderiv ℝ G q w (metricGrad G S q) (metricGrad G S q) - fderiv ℝ U q w := by
  have hn := h.isOpen.mem_nhds hq
  have hS := h.smooth.contDiffAt hn
  have hD : HasFDerivAt (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S) q) q :=
    ((hS.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hX : HasFDerivAt (metricGrad G S) (fderiv ℝ (metricGrad G S) q) q :=
    ((h.contDiffAt_grad hq).differentiableAt (by simp)).hasFDerivAt
  have hG : HasFDerivAt G (fderiv ℝ G q) q :=
    ((h.smoothG.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hU : HasFDerivAt U (fderiv ℝ U q) q :=
    ((h.smoothU.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hs : IsSymmSndFDerivAt ℝ S q := hS.isSymmSndFDerivAt (by simp)
  -- the derivative of `G(q)(X(q)) = dS(q)`
  have e1 := (hG.clm_apply hX).unique (hD.congr_of_eventuallyEq
    (Filter.eventually_of_mem hn fun x hx => h.apply_grad hx))
  have e2 := congrArg (fun T : E →L[ℝ] E →L[ℝ] ℝ => T w (metricGrad G S q)) e1
  change G q (fderiv ℝ (metricGrad G S) q w) (metricGrad G S q) +
    fderiv ℝ G q w (metricGrad G S q) (metricGrad G S q) =
      fderiv ℝ (fderiv ℝ S) q w (metricGrad G S q) at e2
  -- the derivative of the equation
  have e3 := (((hD.clm_apply hX).const_mul (1 / 2)).add hU).unique
    ((hasFDerivAt_const e q).congr_of_eventuallyEq
      (Filter.eventually_of_mem hn fun x hx => h.solves x hx))
  have e4 := congrArg (fun T : E →L[ℝ] ℝ => T w) e3
  change 1 / 2 * (fderiv ℝ S q (fderiv ℝ (metricGrad G S) q w) +
    fderiv ℝ (fderiv ℝ S) q w (metricGrad G S q)) + fderiv ℝ U q w = 0 at e4
  rw [h.symm, h.apply_grad hq] at e2
  rw [hs.eq (metricGrad G S q) w]
  linarith

end IsFrontSolution

/-- **Fronts and rays.** Let `S` be a smooth solution of `½|dS|² + U = E` on an open set `V` with
`U < E`. 1. Each solution of `q' = grad S(q)` is a motion with the energy `E`, and its momentum is
`dS`.

In Lean: this is in a natural chart, where `G(q)` is the matrix of the metric as a bilinear map.
The motion is a solution of the Lagrange equations of `½G(q)(v, v) - U(q)`.

This is the case of a configuration space that is an open set of a vector space. -/
theorem fronts_rays [FiniteDimensional ℝ E] (h : IsFrontSolution G U e V S) {I : Set ℝ} {q : ℝ → E}
    (hq : ∀ t ∈ I, q t ∈ V ∧ HasDerivAt q (metricGrad G S (q t)) t) :
    IsMotion (naturalL G U) I q (fun t => metricGrad G S (q t)) ∧
      ∀ t ∈ I, dv (naturalL G U) (q t, metricGrad G S (q t), t) = fderiv ℝ S (q t) ∧
        energy (naturalL G U) (q t, metricGrad G S (q t), t) = e := by
  have hG : ∀ x ∈ V, DifferentiableAt ℝ G x := fun x hx =>
    (h.smoothG.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hU : ∀ x ∈ V, ∀ t : ℝ, HasFDerivAt (fun p : E × ℝ => U p.1)
      ((fderiv ℝ U x).comp (ContinuousLinearMap.fst ℝ E ℝ)) (x, t) := fun x hx t =>
    HasFDerivAt.comp (x, t) (g := U) (f := fun p : E × ℝ => p.1)
      ((h.smoothU.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      hasFDerivAt_fst
  have hdv : ∀ x ∈ V, ∀ t : ℝ, dv (naturalL G U) (x, metricGrad G S x, t) = fderiv ℝ S x := by
    intro x hx t
    rw [naturalL_eq, dv_mechL h.symm _ (hG x hx) (differentiableAt_const _)
      (hU x hx t).differentiableAt, add_zero, h.apply_grad hx]
  refine ⟨fun t ht => ?_, fun t ht => ⟨hdv _ (hq t ht).1 t, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hq t ht
    have hn := h.isOpen.mem_nhds h1
    have h3 : HasFDerivAt (metricGrad G S) (fderiv ℝ (metricGrad G S) (q t)) (q t) :=
      ((h.contDiffAt_grad h1).differentiableAt (by simp)).hasFDerivAt
    have h4 : HasDerivAt (fun s => metricGrad G S (q s)) _ t :=
      HasFDerivAt.comp_hasDerivAt t (l := metricGrad G S) (f := q) h3 h2
    refine ⟨h2, h4.differentiableAt, ?_⟩
    have h5 : HasFDerivAt (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S) (q t)) (q t) :=
      (((h.smooth.contDiffAt hn).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)).hasFDerivAt
    have h6 : HasDerivAt (fun s => fderiv ℝ S (q s))
        (fderiv ℝ (fderiv ℝ S) (q t) (metricGrad G S (q t))) t :=
      HasFDerivAt.comp_hasDerivAt t (l := fderiv ℝ S) (f := q) h5 h2
    have h7 : dq (naturalL G U) (q t, metricGrad G S (q t), t) =
        fderiv ℝ (fderiv ℝ S) (q t) (metricGrad G S (q t)) := by
      ext w
      rw [h.second_fderiv h1 w, naturalL_eq, dq_mechL _ (hG _ h1) (differentiableAt_const _)
        (hU _ h1 t).differentiableAt, (hU _ h1 t).fderiv]
      have h8 : fderiv ℝ (fun _ : E × ℝ => (0 : E →L[ℝ] ℝ)) (q t, t) = 0 :=
        (hasFDerivAt_const _ _).fderiv
      rw [h8]
      change 1 / 2 * fderiv ℝ G (q t) w (metricGrad G S (q t)) (metricGrad G S (q t)) + 0 -
        fderiv ℝ U (q t) w = _
      rw [add_zero]
    rw [h7]
    exact h6.congr_of_eventuallyEq
      ((h2.continuousAt.eventually hn).mono fun s hs => hdv _ hs s)
  · have h1 := (hq t ht).1
    rw [energy, hdv _ h1 t, naturalL]
    change fderiv ℝ S (q t) (metricGrad G S (q t)) -
      (1 / 2 * G (q t) (metricGrad G S (q t)) (metricGrad G S (q t)) - U (q t)) = e
    rw [h.apply_grad h1]
    linarith [h.solves _ h1]

/-- Fronts and rays, part 2: the levels of `S`, the fronts, are hypersurfaces, and the rays cross
them at right angles in the metric.

In Lean: `dS` is not `0` at each point of `V`, so that the implicit function theorem applies to the
level, and `G(q)(grad S, v) = 0` for each vector `v` with `dS(q)(v) = 0`.

This is the case of a configuration space that is an open set of a vector space. -/
theorem fronts_orthogonal [FiniteDimensional ℝ E] (h : IsFrontSolution G U e V S) {q : E}
    (hq : q ∈ V) :
    fderiv ℝ S q ≠ 0 ∧ ∀ v, fderiv ℝ S q v = 0 → G q (metricGrad G S q) v = 0 := by
  refine ⟨fun h0 => ?_, fun v hv => by rw [h.apply_grad hq, hv]⟩
  have h1 := h.solves q hq
  rw [h0, zero_apply, mul_zero, zero_add] at h1
  exact (h.lt q hq).ne h1

/-- The integrand of the length for the Jacobi metric `2(e - U)G`. -/
noncomputable def jacobiSpeed (G : E → E →L[ℝ] E →L[ℝ] ℝ) (U : E → ℝ) (e : ℝ) (q v : E) : ℝ :=
  √(2 * (e - U q) * G q v v)

/-- The inequality `dS(v) ≤ |v|` in the Jacobi metric, and the case of equality. -/
theorem fronts_calibration [FiniteDimensional ℝ E] (h : IsFrontSolution G U e V S) {q : E}
    (hq : q ∈ V) (v : E) :
    fderiv ℝ S q v ≤ jacobiSpeed G U e q v ∧
      (v ≠ 0 → (fderiv ℝ S q v = jacobiSpeed G U e q v ↔
        ∃ c > (0 : ℝ), v = c • metricGrad G S q)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = metricGrad G S q := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = 2 * (e - U q) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = fderiv ℝ S q v := ⟨_, rfl⟩
  have hαpos : 0 < α := by linarith [h.lt q hq]
  have h1 : G q X X = α := by rw [hX, hα, h.grad_grad hq]
  have h2 : G q X v = k := by rw [hX, hk, h.apply_grad hq]
  have h3 : G q v X = k := by rw [h.symm, h2]
  have h4 : G q (α • v - k • X) (α • v - k • X) = α * (α * G q v v - k ^ 2) := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, h1, h2, h3]
    ring
  have h5 : 0 ≤ G q (α • v - k • X) (α • v - k • X) := by
    by_cases h0 : α • v - k • X = 0
    · rw [h0, map_zero]
    · exact (h.pos q hq _ h0).le
  have h6 : k ^ 2 ≤ α * G q v v := by
    rw [h4] at h5
    linarith [nonneg_of_mul_nonneg_right h5 hαpos]
  rw [jacobiSpeed, ← hα, ← hk, ← hX]
  refine ⟨Real.le_sqrt_of_sq_le h6, fun hv => ⟨fun h7 => ?_, ?_⟩⟩
  · have h8 : k ^ 2 = α * G q v v := by
      rw [h7, Real.sq_sqrt ((sq_nonneg k).trans h6)]
    have h9 : 0 < G q v v := h.pos q hq v hv
    have h10 : 0 < k := by
      rw [h7]
      exact Real.sqrt_pos.mpr (mul_pos hαpos h9)
    have h11 : α • v - k • X = 0 := by
      by_contra h0
      have h12 := h.pos q hq _ h0
      rw [h4, h8, sub_self, mul_zero] at h12
      exact lt_irrefl _ h12
    refine ⟨k / α, div_pos h10 hαpos, ?_⟩
    rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.mp h11, smul_smul, inv_mul_cancel₀ hαpos.ne',
      one_smul]
  · rintro ⟨c, hc, hvc⟩
    have h7 : k = c * α := by rw [← h2, hvc, map_smul, smul_eq_mul, h1]
    have h8 : G q v v = c * k := by
      have h9 : G q v v = G q v (c • X) := congrArg (G q v) hvc
      rw [h9, map_smul, smul_eq_mul, h3]
    rw [h8, h7, show α * (c * (c * α)) = (c * α) ^ 2 by ring,
      Real.sqrt_sq (mul_pos hc hαpos).le]

/-- Fronts and rays, part 3: every curve in `V` from `q₀` to `q₁` has a length of at least
`S(q₁) - S(q₀)` in the Jacobi metric `g_E = 2(E - U)⟨·,·⟩`. A regular curve has exactly this length
if and only if it is a ray, up to its parameter.

In Lean: the curve `γ` is defined on `[a, b]`, with the velocity `γ'`, which is continuous. The last
condition says that the velocity is everywhere a positive multiple of `grad S`.

This is the case of a configuration space that is an open set of a vector space. -/
theorem fronts_length [FiniteDimensional ℝ E] (h : IsFrontSolution G U e V S) {a b : ℝ}
    (hab : a < b) {γ γ' : ℝ → E} (hV : ∀ t ∈ Icc a b, γ t ∈ V)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t)
    (hγ' : ContinuousOn γ' (Icc a b)) :
    S (γ b) - S (γ a) ≤ ∫ t in a..b, jacobiSpeed G U e (γ t) (γ' t) ∧
      ((∀ t ∈ Icc a b, γ' t ≠ 0) →
        ((∫ t in a..b, jacobiSpeed G U e (γ t) (γ' t)) = S (γ b) - S (γ a) ↔
          ∀ t ∈ Icc a b, ∃ c > (0 : ℝ), γ' t = c • metricGrad G S (γ t))) := by
  have hcγ : ContinuousOn γ (Icc a b) := fun t ht => (hγ t ht).continuousWithinAt
  have hcS : ContinuousOn (fun t => S (γ t)) (Icc a b) := h.smooth.continuousOn.comp hcγ hV
  have hcD : ContinuousOn (fun t => fderiv ℝ S (γ t) (γ' t)) (Icc a b) :=
    ((h.smooth.continuousOn_fderiv_of_isOpen h.isOpen (by simp)).comp hcγ hV).clm_apply hγ'
  have hcJ : ContinuousOn (fun t => jacobiSpeed G U e (γ t) (γ' t)) (Icc a b) := by
    have h1 : ContinuousOn (fun t => U (γ t)) (Icc a b) := h.smoothU.continuousOn.comp hcγ hV
    have h2 : ContinuousOn (fun t => G (γ t)) (Icc a b) := h.smoothG.continuousOn.comp hcγ hV
    exact ((continuousOn_const.mul (continuousOn_const.sub h1)).mul
      ((h2.clm_apply hγ').clm_apply hγ')).sqrt
  have hiD := hcD.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
  have hiJ := hcJ.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
  have h1 : ∫ t in a..b, fderiv ℝ S (γ t) (γ' t) = S (γ b) - S (γ a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcS (fun t ht => ?_) hiD
    have ht' := Ioo_subset_Icc_self ht
    exact HasFDerivAt.comp_hasDerivAt t (l := S) (f := γ)
      ((h.smooth.contDiffAt (h.isOpen.mem_nhds (hV t ht'))).differentiableAt (by simp)).hasFDerivAt
      ((hγ t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have h2 : ∀ t ∈ Icc a b, fderiv ℝ S (γ t) (γ' t) ≤ jacobiSpeed G U e (γ t) (γ' t) := fun t ht =>
    (fronts_calibration h (hV t ht) (γ' t)).1
  rw [← h1]
  refine ⟨intervalIntegral.integral_mono_on hab.le hiD hiJ h2, fun hne => ⟨fun h3 t ht => ?_,
    fun h3 => ?_⟩⟩
  · by_contra h4
    have h5 : fderiv ℝ S (γ t) (γ' t) ≠ jacobiSpeed G U e (γ t) (γ' t) := fun h6 =>
      h4 (((fronts_calibration h (hV t ht) (γ' t)).2 (hne t ht)).mp h6)
    have h6 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab hcD hcJ
      (fun s hs => h2 s (Ioc_subset_Icc_self hs)) ⟨t, ht, lt_of_le_of_ne (h2 t ht) h5⟩
    exact h6.ne h3.symm
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab.le] at ht
    exact (((fronts_calibration h (hV t ht) (γ' t)).2 (hne t ht)).mpr (h3 t ht)).symm

end Fronts

/-! ### Two fixed centers -/

section TwoCenters

/-- Let `c > 0`. The **elliptic coordinates** `(ξ, η)` of a point in the plane, with `ξ > 0` and `η`
modulo `2π`, are given by `x = c cosh ξ cos η` and `y = c sinh ξ sin η`.

In Lean: this is the map from `(ξ, η)` to `(x, y)`, defined for all numbers `ξ` and `η`. -/
@[book "def:hjac-elliptic-coordinates"]
noncomputable def ellipticPoint (c : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (c * Real.cosh u.1 * Real.cos u.2, c * Real.sinh u.1 * Real.sin u.2)

/-- The distance of the point `(x, y)` from the point `(-a, 0)`. -/
noncomputable def centerDist (a x y : ℝ) : ℝ := √((x + a) ^ 2 + y ^ 2)

/-- The function `H = ½(p_x² + p_y²) - k₁/r₁ - k₂/r₂` of a unit mass and two fixed centers. The
distances from `(-c, 0)` and from `(c, 0)` are `r₁` and `r₂`. -/
noncomputable def twoCentersH (c k₁ k₂ x y p r : ℝ) : ℝ :=
  1 / 2 * (p ^ 2 + r ^ 2) - k₁ / centerDist c x y - k₂ / centerDist (-c) x y

/-- The function `F = ½((x p_y - y p_x)² + c² p_x²) + c x (k₁/r₁ - k₂/r₂)`. -/
noncomputable def twoCentersF (c k₁ k₂ x y p r : ℝ) : ℝ :=
  1 / 2 * ((x * r - y * p) ^ 2 + c ^ 2 * p ^ 2) +
    c * x * (k₁ / centerDist c x y - k₂ / centerDist (-c) x y)

variable {c k₁ k₂ ξ η p r : ℝ}

theorem cosh_sub_cos_pos (hξ : 0 < ξ) (η : ℝ) :
    0 < Real.cosh ξ + Real.cos η ∧ 0 < Real.cosh ξ - Real.cos η := by
  have h1 := Real.one_lt_cosh.mpr hξ.ne'
  have h2 := Real.neg_one_le_cos η
  have h3 := Real.cos_le_one η
  exact ⟨by linarith, by linarith⟩

/-- In elliptic coordinates `r₁ = c(cosh ξ + cos η)`. -/
theorem centerDist_elliptic_left (hc : 0 < c) (hξ : 0 < ξ) (η : ℝ) :
    centerDist c (ellipticPoint c (ξ, η)).1 (ellipticPoint c (ξ, η)).2 =
      c * (Real.cosh ξ + Real.cos η) := by
  have h1 := Real.cosh_sq ξ
  have h2 := Real.sin_sq_add_cos_sq η
  have h3 : (c * Real.cosh ξ * Real.cos η + c) ^ 2 + (c * Real.sinh ξ * Real.sin η) ^ 2 =
      (c * (Real.cosh ξ + Real.cos η)) ^ 2 := by
    linear_combination (-c ^ 2 * Real.sin η ^ 2) * h1 + c ^ 2 * (Real.cosh ξ ^ 2 - 1) * h2
  change √((c * Real.cosh ξ * Real.cos η + c) ^ 2 + (c * Real.sinh ξ * Real.sin η) ^ 2) = _
  rw [h3, Real.sqrt_sq (mul_pos hc (cosh_sub_cos_pos hξ η).1).le]

/-- In elliptic coordinates `r₂ = c(cosh ξ - cos η)`. -/
theorem centerDist_elliptic_right (hc : 0 < c) (hξ : 0 < ξ) (η : ℝ) :
    centerDist (-c) (ellipticPoint c (ξ, η)).1 (ellipticPoint c (ξ, η)).2 =
      c * (Real.cosh ξ - Real.cos η) := by
  have h1 := Real.cosh_sq ξ
  have h2 := Real.sin_sq_add_cos_sq η
  have h3 : (c * Real.cosh ξ * Real.cos η + -c) ^ 2 + (c * Real.sinh ξ * Real.sin η) ^ 2 =
      (c * (Real.cosh ξ - Real.cos η)) ^ 2 := by
    linear_combination (-c ^ 2 * Real.sin η ^ 2) * h1 + c ^ 2 * (Real.cosh ξ ^ 2 - 1) * h2
  change √((c * Real.cosh ξ * Real.cos η + -c) ^ 2 + (c * Real.sinh ξ * Real.sin η) ^ 2) = _
  rw [h3, Real.sqrt_sq (mul_pos hc (cosh_sub_cos_pos hξ η).2).le]

/-- The momentum `p_ξ = p_x ∂x/∂ξ + p_y ∂y/∂ξ`. -/
noncomputable def ellipticP (c ξ η p r : ℝ) : ℝ :=
  p * (c * Real.sinh ξ * Real.cos η) + r * (c * Real.cosh ξ * Real.sin η)

/-- The momentum `p_η = p_x ∂x/∂η + p_y ∂y/∂η`. -/
noncomputable def ellipticR (c ξ η p r : ℝ) : ℝ :=
  p * -(c * Real.cosh ξ * Real.sin η) + r * (c * Real.sinh ξ * Real.cos η)

/-- The momenta of the elliptic coordinates are the components of the pulled back covector. -/
theorem hasDerivAt_ellipticPoint (c ξ η : ℝ) :
    HasDerivAt (fun s => ellipticPoint c (s, η))
      (c * Real.sinh ξ * Real.cos η, c * Real.cosh ξ * Real.sin η) ξ ∧
    HasDerivAt (fun s => ellipticPoint c (ξ, s))
      (-(c * Real.cosh ξ * Real.sin η), c * Real.sinh ξ * Real.cos η) η := by
  constructor
  · exact (((Real.hasDerivAt_cosh ξ).const_mul c).mul_const (Real.cos η)).prodMk
      (((Real.hasDerivAt_sinh ξ).const_mul c).mul_const (Real.sin η))
  · have h1 := (Real.hasDerivAt_cos η).const_mul (c * Real.cosh ξ)
    rw [mul_neg] at h1
    exact h1.prodMk ((Real.hasDerivAt_sin η).const_mul (c * Real.sinh ξ))

theorem elliptic_diff_pos (hξ : 0 < ξ) (η : ℝ) : 0 < Real.cosh ξ ^ 2 - Real.cos η ^ 2 := by
  have h1 := cosh_sub_cos_pos hξ η
  have h2 := mul_pos h1.1 h1.2
  linarith [sq_sub_sq (Real.cosh ξ) (Real.cos η)]

/-- **Two fixed centers.** 1. In elliptic coordinates, away from the segment between the centers,
`H = (p_ξ² + p_η² - 2c(k₁ + k₂) cosh ξ + 2c(k₁ - k₂) cos η)/(2c²(cosh² ξ - cos² η))`. -/
@[book "prop:hjac-two-centers"]
theorem two_centers_elliptic (hc : 0 < c) (hξ : 0 < ξ) (η k₁ k₂ p r : ℝ) :
    twoCentersH c k₁ k₂ (ellipticPoint c (ξ, η)).1 (ellipticPoint c (ξ, η)).2 p r =
      (ellipticP c ξ η p r ^ 2 + ellipticR c ξ η p r ^ 2 - 2 * c * (k₁ + k₂) * Real.cosh ξ +
        2 * c * (k₁ - k₂) * Real.cos η) / (2 * c ^ 2 * (Real.cosh ξ ^ 2 - Real.cos η ^ 2)) := by
  have h1 := Real.cosh_sq ξ
  have h2 := Real.sin_sq_add_cos_sq η
  have h3 : ellipticP c ξ η p r ^ 2 + ellipticR c ξ η p r ^ 2 =
      c ^ 2 * (Real.cosh ξ ^ 2 - Real.cos η ^ 2) * (p ^ 2 + r ^ 2) := by
    rw [ellipticP, ellipticR]
    linear_combination c ^ 2 * (p ^ 2 + r ^ 2) *
      ((-Real.cos η ^ 2) * h1 + Real.cosh ξ ^ 2 * h2)
  obtain ⟨h4, h5⟩ := cosh_sub_cos_pos hξ η
  have h6 : Real.cosh ξ ^ 2 - Real.cos η ^ 2 =
      (Real.cosh ξ + Real.cos η) * (Real.cosh ξ - Real.cos η) := sq_sub_sq _ _
  have h7 := h4.ne'
  have h8 := h5.ne'
  have h9 := hc.ne'
  rw [twoCentersH, centerDist_elliptic_left hc hξ, centerDist_elliptic_right hc hξ, h3, h6]
  field_simp
  ring

/-- Two fixed centers, part 2, the momenta: with `E` the value of `H` and `F` the value of the
function in part 3, `½p_ξ² = E c² cosh² ξ + c(k₁ + k₂) cosh ξ - F` and
`½p_η² = F - c(k₁ - k₂) cos η - E c² cos² η`. -/
@[book "prop:hjac-two-centers"]
theorem two_centers_momenta (hc : 0 < c) (hξ : 0 < ξ) (η k₁ k₂ p r : ℝ) :
    1 / 2 * ellipticP c ξ η p r ^ 2 =
      twoCentersH c k₁ k₂ (ellipticPoint c (ξ, η)).1 (ellipticPoint c (ξ, η)).2 p r *
        c ^ 2 * Real.cosh ξ ^ 2 + c * (k₁ + k₂) * Real.cosh ξ -
        twoCentersF c k₁ k₂ (ellipticPoint c (ξ, η)).1 (ellipticPoint c (ξ, η)).2 p r ∧
    1 / 2 * ellipticR c ξ η p r ^ 2 =
      twoCentersF c k₁ k₂ (ellipticPoint c (ξ, η)).1 (ellipticPoint c (ξ, η)).2 p r -
        c * (k₁ - k₂) * Real.cos η -
        twoCentersH c k₁ k₂ (ellipticPoint c (ξ, η)).1 (ellipticPoint c (ξ, η)).2 p r *
          c ^ 2 * Real.cos η ^ 2 := by
  have h1 := Real.cosh_sq ξ
  have h2 := Real.sin_sq_add_cos_sq η
  obtain ⟨h4, h5⟩ := cosh_sub_cos_pos hξ η
  have h7 := h4.ne'
  have h8 := h5.ne'
  have h9 := hc.ne'
  have hD := (elliptic_diff_pos hξ η).ne'
  -- the potential parts
  have e1 : c * (c * Real.cosh ξ * Real.cos η) * (k₁ / (c * (Real.cosh ξ + Real.cos η)) -
      k₂ / (c * (Real.cosh ξ - Real.cos η))) =
      (-(k₁ / (c * (Real.cosh ξ + Real.cos η))) - k₂ / (c * (Real.cosh ξ - Real.cos η))) *
        c ^ 2 * Real.cosh ξ ^ 2 + c * (k₁ + k₂) * Real.cosh ξ := by
    field_simp
    ring
  have e2 : c * (c * Real.cosh ξ * Real.cos η) * (k₁ / (c * (Real.cosh ξ + Real.cos η)) -
      k₂ / (c * (Real.cosh ξ - Real.cos η))) =
      (-(k₁ / (c * (Real.cosh ξ + Real.cos η))) - k₂ / (c * (Real.cosh ξ - Real.cos η))) *
        c ^ 2 * Real.cos η ^ 2 + c * (k₁ - k₂) * Real.cos η := by
    field_simp
    ring
  -- the kinetic parts
  have e3 : 1 / 2 * ellipticP c ξ η p r ^ 2 = 1 / 2 * (p ^ 2 + r ^ 2) * c ^ 2 * Real.cosh ξ ^ 2 -
      1 / 2 * ((c * Real.cosh ξ * Real.cos η * r - c * Real.sinh ξ * Real.sin η * p) ^ 2 +
        c ^ 2 * p ^ 2) := by
    rw [ellipticP]
    linear_combination (-(1 / 2) * c ^ 2 * p ^ 2) * h1 +
      (1 / 2 * c ^ 2 * (p ^ 2 * Real.sinh ξ ^ 2 + r ^ 2 * Real.cosh ξ ^ 2)) * h2
  have e4 : 1 / 2 * ellipticR c ξ η p r ^ 2 =
      1 / 2 * ((c * Real.cosh ξ * Real.cos η * r - c * Real.sinh ξ * Real.sin η * p) ^ 2 +
        c ^ 2 * p ^ 2) - 1 / 2 * (p ^ 2 + r ^ 2) * c ^ 2 * Real.cos η ^ 2 := by
    rw [ellipticR]
    linear_combination (1 / 2 * c ^ 2 * (p ^ 2 * Real.sin η ^ 2 - r ^ 2 * Real.cos η ^ 2)) * h1 +
      (1 / 2 * c ^ 2 * p ^ 2) * h2
  rw [twoCentersH, twoCentersF, centerDist_elliptic_left hc hξ, centerDist_elliptic_right hc hξ]
  change _ = _ - (1 / 2 * ((c * Real.cosh ξ * Real.cos η * r - c * Real.sinh ξ * Real.sin η * p) ^ 2
    + c ^ 2 * p ^ 2) + c * (c * Real.cosh ξ * Real.cos η) *
      (k₁ / (c * (Real.cosh ξ + Real.cos η)) - k₂ / (c * (Real.cosh ξ - Real.cos η)))) ∧
    _ = (1 / 2 * ((c * Real.cosh ξ * Real.cos η * r - c * Real.sinh ξ * Real.sin η * p) ^ 2
    + c ^ 2 * p ^ 2) + c * (c * Real.cosh ξ * Real.cos η) *
      (k₁ / (c * (Real.cosh ξ + Real.cos η)) - k₂ / (c * (Real.cosh ξ - Real.cos η)))) - _ - _
  exact ⟨by linear_combination e3 + e1, by linear_combination e4 - e2⟩

/-- The Hamiltonian function of the two centers in elliptic coordinates, as a function of
`((ξ, η), (p_ξ, p_η))`. -/
noncomputable def twoCentersElliptic (c k₁ k₂ : ℝ) (z : Vec 2 × Vec 2) : ℝ :=
  (z.2 0 ^ 2 + z.2 1 ^ 2 - 2 * c * (k₁ + k₂) * Real.cosh (z.1 0) +
    2 * c * (k₁ - k₂) * Real.cos (z.1 1)) /
      (2 * c ^ 2 * (Real.cosh (z.1 0) ^ 2 - Real.cos (z.1 1) ^ 2))

theorem fderiv_half_sq {h : ℝ → ℝ} (hh : Differentiable ℝ h) (q p : ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ => 1 / 2 * x.2 ^ 2 + h x.1) (q, p) (0, 1) = p := by
  have h1 : DifferentiableAt ℝ (fun x : ℝ × ℝ => 1 / 2 * x.2 ^ 2 + h x.1) (q, p) := by
    have h2 : DifferentiableAt ℝ (fun x : ℝ × ℝ => h x.1) (q, p) :=
      DifferentiableAt.comp (g := h) (f := fun x : ℝ × ℝ => x.1) (q, p) (hh q) (by fun_prop)
    have h3 : DifferentiableAt ℝ (fun x : ℝ × ℝ => 1 / 2 * x.2 ^ 2) (q, p) := by fun_prop
    exact h3.add h2
  have h2 := HasFDerivAt.comp_hasDerivAt p (l := fun x : ℝ × ℝ => 1 / 2 * x.2 ^ 2 + h x.1)
    (f := fun s => (q, s)) h1.hasFDerivAt ((hasDerivAt_const p q).prodMk (hasDerivAt_id p))
  have h3 : HasDerivAt (fun s : ℝ => 1 / 2 * s ^ 2 + h q) p p := by
    have h4 := (((hasDerivAt_id p).pow 2).const_mul (1 / 2)).add_const (h q)
    refine h4.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  exact h2.unique h3

/-- Two fixed centers, part 2: the Hamilton-Jacobi equation separates in elliptic coordinates, near
each point with `ξ > 0`, `p_ξ ≠ 0` and `p_η ≠ 0`. With the parameters `E` and `F` the momenta
satisfy `½p_ξ² = E c² cosh² ξ + c(k₁ + k₂) cosh ξ - F` and
`½p_η² = F - c(k₁ - k₂) cos η - E c² cos² η`.

In Lean: the parameters are `P = (E, -F)`, as in the proposition on separation with `β = -F`. -/
@[book "prop:hjac-two-centers"]
theorem two_centers_separation (hc : 0 < c) (k₁ k₂ : ℝ) {q₀ p₀ : Vec 2} (hq₀ : 0 < q₀ 0)
    (hp₀ : ∀ j, p₀ j ≠ 0) :
    ∃ I V w, IsSeparated (twoCentersElliptic c k₁ k₂) (fun P => P 0) I V w ∧ (∀ j, q₀ j ∈ I j) ∧
      (∃ P₀ ∈ V, ∀ j, w j (q₀ j, P₀) = p₀ j) ∧
      ∀ q P : Vec 2, (∀ j, q j ∈ I j) → P ∈ V →
        1 / 2 * w 0 (q 0, P) ^ 2 =
          P 0 * c ^ 2 * Real.cosh (q 0) ^ 2 + c * (k₁ + k₂) * Real.cosh (q 0) - -P 1 ∧
        1 / 2 * w 1 (q 1, P) ^ 2 =
          -P 1 - c * (k₁ - k₂) * Real.cos (q 1) - P 0 * c ^ 2 * Real.cos (q 1) ^ 2 := by
  have hA : ∀ j, ContDiff ℝ ∞ ((![fun x : ℝ × ℝ => 1 / 2 * x.2 ^ 2 +
        -(c * (k₁ + k₂)) * Real.cosh x.1,
      fun x : ℝ × ℝ => 1 / 2 * x.2 ^ 2 + c * (k₁ - k₂) * Real.cos x.1] :
        Fin 2 → ℝ × ℝ → ℝ) j) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change ContDiff ℝ ∞ fun x : ℝ × ℝ => 1 / 2 * x.2 ^ 2 + -(c * (k₁ + k₂)) * Real.cosh x.1
      fun_prop
    · change ContDiff ℝ ∞ fun x : ℝ × ℝ => 1 / 2 * x.2 ^ 2 + c * (k₁ - k₂) * Real.cos x.1
      fun_prop
  have hB : ∀ j, ContDiff ℝ ∞ ((![fun x : ℝ => c ^ 2 * Real.cosh x ^ 2,
      fun x : ℝ => -(c ^ 2 * Real.cos x ^ 2)] : Fin 2 → ℝ → ℝ) j) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change ContDiff ℝ ∞ fun x : ℝ => c ^ 2 * Real.cosh x ^ 2
      fun_prop
    · change ContDiff ℝ ∞ fun x : ℝ => -(c ^ 2 * Real.cos x ^ 2)
      fun_prop
  obtain ⟨I, V, w, h1, h2, h3, h4⟩ := separation_quotient (O := fun _ => univ) (U := fun _ => univ)
    (q₀ := q₀) (p₀ := p₀) (fun _ => isOpen_univ) (fun j => (hA j).contDiffOn)
    (fun _ => isOpen_univ) (fun j => (hB j).contDiffOn) (fun _ => mem_univ _) (fun _ => mem_univ _)
    (by
      change c ^ 2 * Real.cosh (q₀ 0) ^ 2 + -(c ^ 2 * Real.cos (q₀ 1) ^ 2) ≠ 0
      have h1 := mul_pos (pow_pos hc 2) (elliptic_diff_pos hq₀ (q₀ 1))
      rw [mul_sub, sub_eq_add_neg] at h1
      exact h1.ne')
    (by
      refine Fin.forall_fin_two.mpr ⟨fun h2 => ?_, fun h2 => ?_⟩
      · have h1 := fderiv_half_sq (h := fun s => -(c * (k₁ + k₂)) * Real.cosh s) (by fun_prop)
          (q₀ 0) (p₀ 0)
        exact hp₀ 0 (h1.symm.trans h2)
      · have h1 := fderiv_half_sq (h := fun s => c * (k₁ - k₂) * Real.cos s) (by fun_prop)
          (q₀ 1) (p₀ 1)
        exact hp₀ 1 (h1.symm.trans h2))
  have h5 : (fun z : Vec 2 × Vec 2 =>
      ((1 / 2 * z.2 0 ^ 2 + -(c * (k₁ + k₂)) * Real.cosh (z.1 0)) +
        (1 / 2 * z.2 1 ^ 2 + c * (k₁ - k₂) * Real.cos (z.1 1))) /
        (c ^ 2 * Real.cosh (z.1 0) ^ 2 + -(c ^ 2 * Real.cos (z.1 1) ^ 2))) =
      twoCentersElliptic c k₁ k₂ := by
    funext z
    rw [twoCentersElliptic, ← mul_div_mul_left _ _ (two_ne_zero (α := ℝ))]
    congr 1 <;> ring
  refine ⟨I, V, w, by rw [← h5]; exact h1, h2, h3, fun q P hq hP => ?_⟩
  obtain ⟨h6, h7⟩ := h4 q P hq hP
  change 1 / 2 * w 0 (q 0, P) ^ 2 + -(c * (k₁ + k₂)) * Real.cosh (q 0) -
    P 0 * (c ^ 2 * Real.cosh (q 0) ^ 2) = P 1 at h6
  change 1 / 2 * w 1 (q 1, P) ^ 2 + c * (k₁ - k₂) * Real.cos (q 1) -
    P 0 * -(c ^ 2 * Real.cos (q 1) ^ 2) = -P 1 at h7
  exact ⟨by linear_combination h6, by linear_combination h7⟩

theorem hasDerivAt_div_centerDist (k a : ℝ) {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) (h : centerDist a (x t) (y t) ≠ 0) :
    HasDerivAt (fun s => k / centerDist a (x s) (y s))
      (-(k * ((x t + a) * x' + y t * y')) / centerDist a (x t) (y t) ^ 3) t := by
  have h1 : (x t + a) ^ 2 + y t ^ 2 ≠ 0 := fun h0 => h (by rw [centerDist, h0, Real.sqrt_zero])
  have h2 : HasDerivAt (fun s => (x s + a) ^ 2 + y s ^ 2)
      (2 * ((x t + a) * x' + y t * y')) t := by
    refine (((hx.add_const a).pow 2).add (hy.pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have h3 : HasDerivAt (fun s => centerDist a (x s) (y s))
      (2 * ((x t + a) * x' + y t * y') / (2 * centerDist a (x t) (y t))) t := h2.sqrt h1
  have h4 : HasDerivAt (fun s => k / centerDist a (x s) (y s)) _ t :=
    (hasDerivAt_const t k).div h3 h
  refine h4.congr_deriv ?_
  field_simp
  ring

theorem div_centerDist_eq (k : ℝ) {a x y : ℝ} (h : centerDist a x y ≠ 0) :
    k / centerDist a x y = k * ((x + a) ^ 2 + y ^ 2) / centerDist a x y ^ 3 := by
  have h1 : centerDist a x y ^ 2 = (x + a) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  rw [← h1]
  field_simp

/-- Two fixed centers, part 3: the function
`F = ½((x p_y - y p_x)² + c² p_x²) + c x (k₁/r₁ - k₂/r₂)` is constant along every motion that does
not hit a center.

In Lean: the motion satisfies Hamilton's equations on an open interval, with the partial
derivatives of `H`. -/
@[book "prop:hjac-two-centers"]
theorem two_centers_constant {I : Set ℝ} (hI : IsOpen I) (hI' : Convex ℝ I) {x y p r : ℝ → ℝ}
    (h₁ : ∀ t ∈ I, centerDist c (x t) (y t) ≠ 0) (h₂ : ∀ t ∈ I, centerDist (-c) (x t) (y t) ≠ 0)
    (hx : ∀ t ∈ I, HasDerivAt x
      (deriv (fun u => twoCentersH c k₁ k₂ (x t) (y t) u (r t)) (p t)) t)
    (hy : ∀ t ∈ I, HasDerivAt y
      (deriv (fun u => twoCentersH c k₁ k₂ (x t) (y t) (p t) u) (r t)) t)
    (hp : ∀ t ∈ I, HasDerivAt p
      (-deriv (fun u => twoCentersH c k₁ k₂ u (y t) (p t) (r t)) (x t)) t)
    (hr : ∀ t ∈ I, HasDerivAt r
      (-deriv (fun u => twoCentersH c k₁ k₂ (x t) u (p t) (r t)) (y t)) t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    twoCentersF c k₁ k₂ (x t) (y t) (p t) (r t) = twoCentersF c k₁ k₂ (x s) (y s) (p s) (r s) := by
  have key : ∀ t ∈ I, HasDerivAt
      (fun t => twoCentersF c k₁ k₂ (x t) (y t) (p t) (r t)) 0 t := by
    intro t ht
    have hsq : ∀ a : ℝ, HasDerivAt (fun u : ℝ => u ^ 2) (2 * a) a := fun a => by
      refine (hasDerivAt_pow 2 a).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hx' : HasDerivAt x (p t) t := by
      have h3 : HasDerivAt (fun u => twoCentersH c k₁ k₂ (x t) (y t) u (r t)) (p t) (p t) := by
        refine (((((hsq (p t)).add_const (r t ^ 2)).const_mul (1 / 2)).sub_const
          (k₁ / centerDist c (x t) (y t))).sub_const
            (k₂ / centerDist (-c) (x t) (y t))).congr_deriv ?_
        ring
      have h4 := hx t ht
      rwa [h3.deriv] at h4
    have hy' : HasDerivAt y (r t) t := by
      have h3 : HasDerivAt (fun u => twoCentersH c k₁ k₂ (x t) (y t) (p t) u) (r t) (r t) := by
        refine (((((hsq (r t)).const_add (p t ^ 2)).const_mul (1 / 2)).sub_const
          (k₁ / centerDist c (x t) (y t))).sub_const
            (k₂ / centerDist (-c) (x t) (y t))).congr_deriv ?_
        ring
      have h4 := hy t ht
      rwa [h3.deriv] at h4
    have hp' : HasDerivAt p (-(k₁ * (x t + c)) / centerDist c (x t) (y t) ^ 3 +
        -(k₂ * (x t + -c)) / centerDist (-c) (x t) (y t) ^ 3) t := by
      have h5 := hasDerivAt_div_centerDist k₁ c (x := fun u => u) (y := fun _ => y t)
        (hasDerivAt_id (x t)) (hasDerivAt_const (x t) (y t)) (h₁ t ht)
      have h6 := hasDerivAt_div_centerDist k₂ (-c) (x := fun u => u) (y := fun _ => y t)
        (hasDerivAt_id (x t)) (hasDerivAt_const (x t) (y t)) (h₂ t ht)
      have h3 : HasDerivAt (fun u => twoCentersH c k₁ k₂ u (y t) (p t) (r t)) _ (x t) :=
        (h5.const_sub (1 / 2 * (p t ^ 2 + r t ^ 2))).sub h6
      have h4 := hp t ht
      rw [h3.deriv] at h4
      refine h4.congr_deriv ?_
      ring
    have hr' : HasDerivAt r (-(k₁ * y t) / centerDist c (x t) (y t) ^ 3 +
        -(k₂ * y t) / centerDist (-c) (x t) (y t) ^ 3) t := by
      have h5 := hasDerivAt_div_centerDist k₁ c (x := fun _ => x t) (y := fun u => u)
        (hasDerivAt_const (y t) (x t)) (hasDerivAt_id (y t)) (h₁ t ht)
      have h6 := hasDerivAt_div_centerDist k₂ (-c) (x := fun _ => x t) (y := fun u => u)
        (hasDerivAt_const (y t) (x t)) (hasDerivAt_id (y t)) (h₂ t ht)
      have h3 : HasDerivAt (fun u => twoCentersH c k₁ k₂ (x t) u (p t) (r t)) _ (y t) :=
        (h5.const_sub (1 / 2 * (p t ^ 2 + r t ^ 2))).sub h6
      have h4 := hr t ht
      rw [h3.deriv] at h4
      refine h4.congr_deriv ?_
      ring
    have h7 := hasDerivAt_div_centerDist k₁ c hx' hy' (h₁ t ht)
    have h8 := hasDerivAt_div_centerDist k₂ (-c) hx' hy' (h₂ t ht)
    have h9 : HasDerivAt (fun t => twoCentersF c k₁ k₂ (x t) (y t) (p t) (r t)) _ t :=
      ((((hx'.mul hr').sub (hy'.mul hp')).pow 2).add ((hp'.pow 2).const_mul (c ^ 2))).const_mul
        (1 / 2) |>.add ((hx'.const_mul c).mul (h7.sub h8))
    refine h9.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [div_centerDist_eq k₁ (h₁ t ht), div_centerDist_eq k₂ (h₂ t ht)]
    ring
  exact eq_of_hasDerivAt_zero hI hI'.isPreconnected key ht hs

end TwoCenters

end Math3.C8
