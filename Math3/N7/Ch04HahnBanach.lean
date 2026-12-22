/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Math3.N7.Ch03BoundedOperators

/-!
# N7 Chapter 4: The Hahn-Banach theorem

The statements of Chapter 4 of N7 Functional Analysis. The dual `X*` of a normed space `X` is
`StrongDual 𝕜 X`, and `𝕜` is `ℝ` or `ℂ`. In the part on separation the scalars are real.
All the statements of the chapter with a label are stated here.
-/

namespace Math3.N7

open Filter Topology Set
open scoped ENNReal Pointwise

universe u v

/-! ### Sublinear functionals and the analytic form -/

section Analytic

variable {X : Type v} [AddCommGroup X] [Module ℝ X]

/-- A map `p : X → ℝ` on a real vector space is a **sublinear functional** if
`p(x + y) ≤ p(x) + p(y)` and `p(t x) = t p(x)` for all `x`, `y` and all real `t ≥ 0`. -/
@[book "def:hahn-sublinear"]
structure HahnSublinear (p : X → ℝ) : Prop where
  /-- The value at a sum is at most the sum of the values. -/
  add_le : ∀ x y, p (x + y) ≤ p x + p y
  /-- A factor `t ≥ 0` goes out. -/
  smul : ∀ t : ℝ, 0 ≤ t → ∀ x, p (t • x) = t * p x

/-- The functional `F(m + t x₀) = f(m) + t c` on `M + ℝ x₀`, for a point `x₀` that is not in `M`. -/
noncomputable def hahnStep (M : Submodule ℝ X) (f : M →ₗ[ℝ] ℝ) {x₀ : X} (hx : x₀ ∉ M) (c : ℝ) :
    (M ⊔ Submodule.span ℝ {x₀} : Submodule ℝ X) →ₗ[ℝ] ℝ :=
  (LinearPMap.supSpanSingleton ⟨M, f⟩ x₀ c hx).toFun

/-- The formula for `hahnStep`. -/
theorem hahnStep_apply (M : Submodule ℝ X) (f : M →ₗ[ℝ] ℝ) {x₀ : X} (hx : x₀ ∉ M) (c : ℝ) (m : M)
    (t : ℝ) (h : (m : X) + t • x₀ ∈ M ⊔ Submodule.span ℝ {x₀}) :
    hahnStep M f hx c ⟨m + t • x₀, h⟩ = f m + t * c :=
  LinearPMap.supSpanSingleton_apply_mk ⟨M, f⟩ x₀ c hx m m.2 t

/-- **Proposition (one step).** Let `p` be a sublinear functional on `X`, let `f` be a linear
functional on a subspace `M` with `f ≤ p` on `M`, and let `x₀ ∉ M`. Let
`a = sup_{y ∈ M} (f(y) - p(y - x₀))` and `b = inf_{z ∈ M} (p(z + x₀) - f(z))`. Then `a` and `b` are
real numbers with `a ≤ b`. For real `c`, the functional `F(m + t x₀) = f(m) + t c` on `M + ℝ x₀` has
`F ≤ p` exactly when `a ≤ c ≤ b`.

In Lean: the first two parts say that the sets are bounded, so that the supremum and the infimum are
real numbers. -/
@[book "prop:hahn-one-step"]
theorem hahn_one_step {p : X → ℝ} (hp : HahnSublinear p) (M : Submodule ℝ X) (f : M →ₗ[ℝ] ℝ)
    (hf : ∀ y : M, f y ≤ p y) {x₀ : X} (hx : x₀ ∉ M) :
    BddAbove (range fun y : M => f y - p (y - x₀)) ∧
    BddBelow (range fun z : M => p (z + x₀) - f z) ∧
    (⨆ y : M, (f y - p (y - x₀))) ≤ ⨅ z : M, (p (z + x₀) - f z) ∧
    ∀ c : ℝ, (∀ x, hahnStep M f hx c x ≤ p x) ↔
      (⨆ y : M, (f y - p (y - x₀))) ≤ c ∧ c ≤ ⨅ z : M, (p (z + x₀) - f z) := by
  have key : ∀ y z : M, f y - p (y - x₀) ≤ p (z + x₀) - f z := fun y z => by
    have h1 := hf (y + z)
    have h2 := hp.add_le (y - x₀) (z + x₀)
    rw [show (y : X) - x₀ + (z + x₀) = ((y + z : M) : X) by push_cast; abel] at h2
    rw [map_add] at h1
    linarith
  have hA : BddAbove (range fun y : M => f y - p (y - x₀)) :=
    ⟨p ((0 : M) + x₀) - f 0, by rintro _ ⟨y, rfl⟩; exact key y 0⟩
  have hB : BddBelow (range fun z : M => p (z + x₀) - f z) :=
    ⟨f 0 - p ((0 : M) - x₀), by rintro _ ⟨z, rfl⟩; exact key 0 z⟩
  refine ⟨hA, hB, ciSup_le fun y => le_ciInf fun z => key y z, fun c => ⟨fun h => ⟨?_, ?_⟩, ?_⟩⟩
  · refine ciSup_le fun y => ?_
    have hm : (y : X) + (-1 : ℝ) • x₀ ∈ M ⊔ Submodule.span ℝ {x₀} :=
      Submodule.add_mem_sup y.2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x₀))
    have h1 := h ⟨_, hm⟩
    rw [hahnStep_apply] at h1
    change f y + -1 * c ≤ p ((y : X) + (-1 : ℝ) • x₀) at h1
    rw [show (y : X) + (-1 : ℝ) • x₀ = y - x₀ by rw [neg_one_smul, sub_eq_add_neg]] at h1
    linarith
  · refine le_ciInf fun z => ?_
    have hm : (z : X) + (1 : ℝ) • x₀ ∈ M ⊔ Submodule.span ℝ {x₀} :=
      Submodule.add_mem_sup z.2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x₀))
    have h1 := h ⟨_, hm⟩
    rw [hahnStep_apply] at h1
    change f z + 1 * c ≤ p ((z : X) + (1 : ℝ) • x₀) at h1
    rw [one_smul] at h1
    linarith
  · rintro ⟨ha, hb⟩ ⟨x, hxm⟩
    obtain ⟨m, hm, s, hs, rfl⟩ := Submodule.mem_sup.mp hxm
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hs
    have h0 : hahnStep M f hx c ⟨m + t • x₀, hxm⟩ = f ⟨m, hm⟩ + t * c :=
      hahnStep_apply M f hx c ⟨m, hm⟩ t hxm
    rw [h0]
    change f ⟨m, hm⟩ + t * c ≤ p (m + t • x₀)
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have hs : 0 < -t := neg_pos.mpr ht
      have h1 := (le_ciSup hA ((-t)⁻¹ • (⟨m, hm⟩ : M))).trans ha
      have h2 : m + t • x₀ = (-t) • ((((-t)⁻¹ • (⟨m, hm⟩ : M) : M) : X) - x₀) := by
        rw [Submodule.coe_smul, smul_sub, smul_inv_smul₀ hs.ne', neg_smul, sub_neg_eq_add]
      rw [h2, hp.smul _ hs.le]
      have h3 : f ⟨m, hm⟩ = -t * f ((-t)⁻¹ • (⟨m, hm⟩ : M)) := by
        rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hs.ne']
      rw [h3]
      nlinarith
    · subst ht
      simpa using hf ⟨m, hm⟩
    · have h1 := hb.trans (ciInf_le hB (t⁻¹ • (⟨m, hm⟩ : M)))
      have h2 : m + t • x₀ = t • (((t⁻¹ • (⟨m, hm⟩ : M) : M) : X) + x₀) := by
        rw [Submodule.coe_smul, smul_add, smul_inv_smul₀ ht.ne']
      rw [h2, hp.smul _ ht.le]
      have h3 : f ⟨m, hm⟩ = t * f (t⁻¹ • (⟨m, hm⟩ : M)) := by
        rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ ht.ne']
      rw [h3]
      nlinarith

/-- **Theorem (Hahn-Banach).** Let `p` be a sublinear functional on a real vector space `X`, and let
`f` be a linear functional on a subspace `M` with `f ≤ p` on `M`. Then there is a linear functional
`F` on `X` with `F = f` on `M` and `F ≤ p` on `X`. -/
@[book "thm:hahn-dominated"]
theorem hahn_dominated {p : X → ℝ} (hp : HahnSublinear p) (M : Submodule ℝ X) (f : M →ₗ[ℝ] ℝ)
    (hf : ∀ y : M, f y ≤ p y) :
    ∃ F : X →ₗ[ℝ] ℝ, (∀ y : M, F y = f y) ∧ ∀ x, F x ≤ p x :=
  exists_extension_of_le_sublinear ⟨M, f⟩ p (fun c hc x => hp.smul c hc.le x) hp.add_le hf

end Analytic

/-- **Proposition (separable spaces).** Let `X` be a separable normed space, let `M` be a subspace,
and let `f ∈ M*`. Then there is an `F ∈ X*` with `F = f` on `M` and `‖F‖ = ‖f‖`.

In Lean: the last sentence of the book is about its own proof, which uses no form of the axiom of
choice. It is not a part of the statement here. The proof here is that of the general case, and it
does not use that `X` is separable. -/
@[book "prop:hahn-separable-case"]
theorem hahn_separable_case {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [TopologicalSpace.SeparableSpace X] (M : Submodule 𝕜 X)
    (f : StrongDual 𝕜 M) : ∃ F : StrongDual 𝕜 X, (∀ y : M, F y = f y) ∧ ‖F‖ = ‖f‖ :=
  exists_extension_norm_eq M f

/-- **Theorem (complex Hahn-Banach).** Let `p` be a seminorm on a complex vector space `X`, and let
`f` be a complex linear functional on a subspace `M` with `|f| ≤ p` on `M`. Then there is a complex
linear functional `F` on `X` with `F = f` on `M` and `|F| ≤ p` on `X`. -/
@[book "thm:hahn-complex"]
theorem hahn_complex {X : Type v} [AddCommGroup X] [Module ℂ X] (p : Seminorm ℂ X)
    (M : Submodule ℂ X) (f : M →ₗ[ℂ] ℂ) (hf : ∀ y : M, ‖f y‖ ≤ p y) :
    ∃ F : X →ₗ[ℂ] ℂ, (∀ y : M, F y = f y) ∧ ∀ x, ‖F x‖ ≤ p x :=
  Module.Dual.exists_extension_of_le_seminorm M f hf

/-! ### Normed spaces -/

section Normed

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Theorem (extension and norming functionals).** Let `X` be a normed space.

1. For a subspace `M` and an `f ∈ M*` there is an `F ∈ X*` with `F = f` on `M` and `‖F‖ = ‖f‖`.
2. For `x₀ ≠ 0` there is an `f ∈ X*` with `‖f‖ = 1` and `f(x₀) = ‖x₀‖`. -/
@[book "thm:hahn-norming"]
theorem hahn_norming :
    (∀ (M : Submodule 𝕜 X) (f : StrongDual 𝕜 M),
      ∃ F : StrongDual 𝕜 X, (∀ y : M, F y = f y) ∧ ‖F‖ = ‖f‖) ∧
    ∀ x₀ : X, x₀ ≠ 0 → ∃ f : StrongDual 𝕜 X, ‖f‖ = 1 ∧ f x₀ = (‖x₀‖ : 𝕜) :=
  ⟨fun M f => exists_extension_norm_eq M f,
    fun x₀ h => exists_dual_vector 𝕜 x₀ (norm_ne_zero_iff.mpr h)⟩

/-- **Corollary (the dual separates points).** Let `X ≠ {0}` be a normed space.

1. The dual `X*` is not `{0}`.
2. If `x ≠ y`, then some `f ∈ X*` has `f(x) ≠ f(y)`.
3. For each `x`, `‖x‖ = max {|f(x)| : f ∈ X*, ‖f‖ ≤ 1}`, and the maximum is attained. -/
@[book "cor:hahn-separates-points"]
theorem hahn_separates_points [Nontrivial X] :
    (∃ f : StrongDual 𝕜 X, f ≠ 0) ∧
    (∀ x y : X, x ≠ y → ∃ f : StrongDual 𝕜 X, f x ≠ f y) ∧
    ∀ x : X, IsGreatest {r : ℝ | ∃ f : StrongDual 𝕜 X, ‖f‖ ≤ 1 ∧ r = ‖f x‖} ‖x‖ := by
  refine ⟨?_, fun x y h => ?_, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : X)
    obtain ⟨f, hf, -⟩ := (hahn_norming (𝕜 := 𝕜)).2 x hx
    exact ⟨f, fun h => by rw [h, norm_zero] at hf; exact zero_ne_one hf⟩
  · obtain ⟨f, -, hf⟩ := (hahn_norming (𝕜 := 𝕜)).2 (x - y) (sub_ne_zero.mpr h)
    refine ⟨f, fun h1 => ?_⟩
    rw [map_sub, h1, sub_self, eq_comm, RCLike.ofReal_eq_zero, norm_eq_zero] at hf
    exact h (sub_eq_zero.mp hf)
  · obtain ⟨f, h1, h2⟩ := exists_dual_vector'' 𝕜 x
    exact ⟨f, h1, by rw [h2, RCLike.norm_ofReal, abs_norm]⟩
  · rintro _ ⟨f, h1, rfl⟩
    exact (f.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) h1)

/-- **Proposition (distance to a subspace).** Let `M` be a subspace of a normed space `X`, and let
`x₀ ∈ X`. Then `dist(x₀, M) = max {f(x₀) : f ∈ M⁰, ‖f‖ ≤ 1}`, and the maximum is attained. Here `M⁰`
is the set of the `f ∈ X*` with `f = 0` on `M`.

In Lean: the scalars can be complex, so the second part bounds `|f(x₀)|`. -/
@[book "prop:hahn-distance"]
theorem hahn_distance (M : Submodule 𝕜 X) (x₀ : X) :
    (∃ f : StrongDual 𝕜 X, (∀ m ∈ M, f m = 0) ∧ ‖f‖ ≤ 1 ∧
      f x₀ = (Metric.infDist x₀ (M : Set X) : 𝕜)) ∧
    ∀ f : StrongDual 𝕜 X, (∀ m ∈ M, f m = 0) → ‖f‖ ≤ 1 →
      ‖f x₀‖ ≤ Metric.infDist x₀ (M : Set X) := by
  refine ⟨?_, fun f h0 h1 => ?_⟩
  · obtain ⟨g, hg1, hg2⟩ := exists_dual_vector'' 𝕜 (M.mkQ x₀)
    have h1 : ∀ x : X, ‖(g.toLinearMap ∘ₗ M.mkQ) x‖ ≤ 1 * ‖x‖ := fun x => by
      rw [one_mul]
      refine (g.le_opNorm (M.mkQ x)).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) hg1).trans (Submodule.Quotient.norm_mk_le M x)
    refine ⟨(g.toLinearMap ∘ₗ M.mkQ).mkContinuous 1 h1, fun m hm => ?_,
      LinearMap.mkContinuous_norm_le _ zero_le_one h1, ?_⟩
    · change g (M.mkQ m) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr hm, map_zero]
    · change g (M.mkQ x₀) = _
      rw [hg2]
      exact congrArg _ (QuotientAddGroup.norm_mk (S := M.toAddSubgroup) x₀)
  · refine (Metric.le_infDist ⟨0, M.zero_mem⟩).mpr fun m hm => ?_
    rw [dist_eq_norm]
    calc ‖f x₀‖ = ‖f (x₀ - m)‖ := by rw [map_sub, h0 m hm, sub_zero]
      _ ≤ ‖f‖ * ‖x₀ - m‖ := f.le_opNorm _
      _ ≤ ‖x₀ - m‖ := mul_le_of_le_one_left (norm_nonneg _) h1

/-- **Proposition (finite-dimensional subspaces).** Let `M` be a subspace of `X` of finite dimension
`n`, with a basis `e₁, …, e_n`. There are `f₁, …, f_n ∈ X*` with `f_i(e_j) = 1` for `i = j` and `0`
otherwise. The map `P x = ∑ f_i(x) e_i` is a bounded projection of `X` onto `M`. If `X` is a Banach
space, then `M` is complemented.

In Lean: `P` is a projection onto `M` for each choice of the `f_i`. -/
@[book "prop:hahn-finite-complemented"]
theorem hahn_finite_complemented (M : Submodule 𝕜 X) {n : ℕ} (e : Module.Basis (Fin n) 𝕜 M) :
    (∃ f : Fin n → StrongDual 𝕜 X, ∀ i j, f i (e j) = if i = j then 1 else 0) ∧
    (∀ f : Fin n → StrongDual 𝕜 X, (∀ i j, f i (e j) = if i = j then 1 else 0) →
      ∃ P : X →L[𝕜] X, (∀ x, P x = ∑ i, f i x • (e i : X)) ∧ (∀ x, P (P x) = P x) ∧
        P.range = M) ∧
    (CompleteSpace X → BspComplemented M) := by
  have hfin : FiniteDimensional 𝕜 M := e.finiteDimensional_of_finite
  have h1 : ∃ f : Fin n → StrongDual 𝕜 X, ∀ i j, f i (e j) = if i = j then 1 else 0 := by
    choose f hf _ using fun i => exists_extension_norm_eq M (e.coord i).toContinuousLinearMap
    refine ⟨f, fun i j => ?_⟩
    rw [hf i (e j)]
    change e.repr (e j) i = _
    rw [e.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  have h2 : ∀ f : Fin n → StrongDual 𝕜 X, (∀ i j, f i (e j) = if i = j then 1 else 0) →
      ∃ P : X →L[𝕜] X, (∀ x, P x = ∑ i, f i x • (e i : X)) ∧ (∀ x ∈ M, P x = x) ∧
        ∀ x, P x ∈ M := by
    intro f hf
    have hP : ∀ x, (∑ i, (f i).smulRight (e i : X)) x = ∑ i, f i x • (e i : X) := fun x => by
      simp
    refine ⟨∑ i, (f i).smulRight (e i : X), hP, fun x hx => ?_, fun x => ?_⟩
    · rw [hP]
      have h3 : (⟨x, hx⟩ : M) = ∑ j, e.repr ⟨x, hx⟩ j • e j := (e.sum_repr _).symm
      have h4 : x = ∑ j, e.repr ⟨x, hx⟩ j • (e j : X) :=
        (congrArg M.subtype h3).trans (map_sum M.subtype _ _)
      have h6 : ∀ i, f i x = e.repr ⟨x, hx⟩ i := fun i => by
        conv_lhs => rw [h4]
        simp [map_sum, hf]
      simp only [h6]
      exact h4.symm
    · rw [hP]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (e i).2
  refine ⟨h1, fun f hf => ?_, fun hX => ?_⟩
  · obtain ⟨P, hP1, hP2, hP3⟩ := h2 f hf
    refine ⟨P, hP1, fun x => hP2 _ (hP3 x), le_antisymm ?_ fun x hx => ⟨x, hP2 x hx⟩⟩
    rintro _ ⟨x, rfl⟩
    exact hP3 x
  · obtain ⟨f, hf⟩ := h1
    obtain ⟨P, -, hP2, hP3⟩ := h2 f hf
    exact (bspComplemented_iff M).mpr ⟨P.codRestrict M hP3, fun x => Subtype.ext (hP2 x x.2)⟩

/-- **Proposition (a separable dual).** If `X*` is separable, then `X` is separable. -/
@[book "prop:hahn-dual-separable"]
theorem hahn_dual_separable (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [TopologicalSpace.SeparableSpace (StrongDual 𝕜 X)] :
    TopologicalSpace.SeparableSpace X := by
  have h1 : ∀ f : StrongDual 𝕜 X, ∃ x : X, ‖x‖ ≤ 1 ∧ ‖f‖ / 2 ≤ ‖f x‖ := fun f => by
    by_cases hf : ‖f‖ = 0
    · exact ⟨0, by simp, by simp [hf]⟩
    · obtain ⟨x, hx1, hx2⟩ := f.exists_lt_apply_of_lt_opNorm
        (half_lt_self ((norm_nonneg f).lt_of_ne' hf))
      exact ⟨x, hx1.le, hx2.le⟩
  choose x hx1 hx2 using h1
  let g := TopologicalSpace.denseSeq (StrongDual 𝕜 X)
  let M : Submodule 𝕜 X := Submodule.span 𝕜 (range fun n => x (g n))
  have h2 : TopologicalSpace.IsSeparable (closure (M : Set X)) :=
    ((countable_range fun n => x (g n)).isSeparable.span (R := 𝕜)).closure
  have h3 : closure (M : Set X) = univ := by
    refine eq_univ_of_forall fun x₀ => ?_
    by_contra h4
    obtain ⟨⟨f, hf0, -, hf⟩, -⟩ := hahn_distance M x₀
    have h5 : f ≠ 0 := by
      rintro rfl
      rw [zero_apply, eq_comm, RCLike.ofReal_eq_zero] at hf
      exact h4 ((Metric.mem_closure_iff_infDist_zero ⟨0, M.zero_mem⟩).mpr hf)
    have h6 : 0 < ‖f‖ / 3 := div_pos (norm_pos_iff.mpr h5) (by norm_num)
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (StrongDual 𝕜 X)).exists_dist_lt f h6
    rw [dist_eq_norm] at hn
    have h7 : f (x (g n)) = 0 := hf0 _ (Submodule.subset_span (mem_range_self n))
    have h8 : ‖g n (x (g n))‖ ≤ ‖f - g n‖ := by
      have h9 := (f - g n).le_opNorm (x (g n))
      rw [sub_apply, h7, zero_sub, norm_neg] at h9
      exact h9.trans (mul_le_of_le_one_right (norm_nonneg _) (hx1 _))
    have h9 := hx2 (g n)
    have h10 : ‖f‖ ≤ ‖f - g n‖ + ‖g n‖ := by simpa using norm_add_le (f - g n) (g n)
    have h11 : ‖f - g n‖ < ‖f‖ / 3 := hn
    linarith
  rw [h3] at h2
  exact TopologicalSpace.isSeparable_univ_iff.mp h2

variable (𝕜 X) in
/-- The **bidual** of `X` is the dual `X** = (X*)*` of its dual. -/
@[book "def:hahn-bidual"]
abbrev HahnBidual := StrongDual 𝕜 (StrongDual 𝕜 X)

variable (𝕜 X) in
/-- The **canonical embedding** of `X` into `X**` is the map `J` with `(J x)(f) = f(x)`.

In Lean: `J` is a bounded linear map. -/
@[book "def:hahn-bidual"]
noncomputable def hahnJ : X →L[𝕜] HahnBidual 𝕜 X := NormedSpace.inclusionInDoubleDual 𝕜 X

/-- The formula for `J`. -/
theorem hahnJ_apply (x : X) (f : StrongDual 𝕜 X) : hahnJ 𝕜 X x f = f x := rfl

variable (𝕜 X) in
/-- **Proposition (the canonical embedding is an isometry).** The map `J` is linear, and
`‖J x‖ = ‖x‖` for each `x ∈ X`. So `J` is one to one, and it is an isometric isomorphism of `X` onto
the subspace `J(X)` of `X**`. If `X` is a Banach space, then `J(X)` is closed in `X**`. -/
@[book "prop:hahn-bidual-isometry"]
theorem hahn_bidual_isometry :
    (∀ x y, hahnJ 𝕜 X (x + y) = hahnJ 𝕜 X x + hahnJ 𝕜 X y) ∧
    (∀ (c : 𝕜) (x), hahnJ 𝕜 X (c • x) = c • hahnJ 𝕜 X x) ∧
    (∀ x, ‖hahnJ 𝕜 X x‖ = ‖x‖) ∧ Function.Injective (hahnJ 𝕜 X) ∧
    (∃ U : X ≃ₗᵢ[𝕜] (hahnJ 𝕜 X).range, ∀ x, (U x : HahnBidual 𝕜 X) = hahnJ 𝕜 X x) ∧
    (CompleteSpace X → IsClosed ((hahnJ 𝕜 X).range : Set (HahnBidual 𝕜 X))) := by
  have h1 : ∀ x, ‖hahnJ 𝕜 X x‖ = ‖x‖ := (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)).norm_map
  let J : X →ₗᵢ[𝕜] HahnBidual 𝕜 X := ⟨(hahnJ 𝕜 X).toLinearMap, h1⟩
  refine ⟨fun x y => map_add _ x y, fun c x => map_smul _ c x, h1, J.injective,
    ⟨J.equivRange, fun x => rfl⟩, fun hX => ?_⟩
  have h2 : IsClosed (range J) := J.isometry.isClosedEmbedding.isClosed_range
  exact h2

end Normed

/-! ### The Minkowski functional -/

section Gauge

variable {X : Type v} [AddCommGroup X] [Module ℝ X]

/-- A set `C` in a real vector space is **absorbing** if for each `x` there is a `t > 0` with
`x ∈ t C`. -/
@[book "def:hahn-absorbing"]
def HahnAbsorbing (C : Set X) : Prop := ∀ x, ∃ t : ℝ, 0 < t ∧ x ∈ t • C

/-- A set `C` in a real vector space is **balanced** if `l C ⊆ C` for each real `l` with
`|l| ≤ 1`. -/
@[book "def:hahn-absorbing"]
def HahnBalanced (C : Set X) : Prop := ∀ l : ℝ, |l| ≤ 1 → l • C ⊆ C

theorem HahnAbsorbing.zero_mem {C : Set X} (h : HahnAbsorbing C) : (0 : X) ∈ C := by
  obtain ⟨t, ht, y, hy, h0⟩ := h 0
  have h1 : t • y = 0 := h0
  rwa [(smul_eq_zero.mp h1).resolve_left ht.ne'] at hy

/-- For a convex set the notion of the book agrees with that of Mathlib. -/
theorem hahnAbsorbing_iff {C : Set X} (hC : Convex ℝ C) : HahnAbsorbing C ↔ Absorbent ℝ C := by
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · rw [absorbs_iff_eventually_nhds_zero h.zero_mem]
    obtain ⟨t, ht, y, hy, hx⟩ := h x
    obtain ⟨s, hs, z, hz, hx'⟩ := h (-x)
    have hx1 : t • y = x := hx
    have hx2 : s • z = -x := hx'
    have h1 : ∀ᶠ c : ℝ in 𝓝 0, c * t < 1 := by
      refine (((continuous_id.mul continuous_const).tendsto' 0 0 ?_).eventually_lt_const one_pos)
      simp
    have h2 : ∀ᶠ c : ℝ in 𝓝 0, -c * s < 1 := by
      refine (((continuous_neg.mul continuous_const).tendsto' 0 0 ?_).eventually_lt_const one_pos)
      simp
    filter_upwards [h1, h2] with c hc1 hc2
    rintro w hw
    rw [mem_singleton_iff.mp hw]
    change c • x ∈ C
    rcases le_total 0 c with h0 | h0
    · rw [← hx1, smul_smul]
      exact hC.smul_mem_of_zero_mem h.zero_mem hy ⟨mul_nonneg h0 ht.le, hc1.le⟩
    · have h3 : c • x = (-c * s) • z := by
        rw [mul_smul, hx2, smul_neg, neg_smul, neg_neg]
      rw [h3]
      exact hC.smul_mem_of_zero_mem h.zero_mem hz
        ⟨mul_nonneg (neg_nonneg.mpr h0) hs.le, hc2.le⟩
  · obtain ⟨t, ht1, ht2⟩ := h.gauge_set_nonempty (x := x)
    exact ⟨t, ht1, ht2⟩

/-- The **Minkowski functional** or gauge of a convex absorbing set `C` is
`p_C(x) = inf {t > 0 : x ∈ t C}`.

In Lean: the formula defines `p_C` for each set `C`, and it is `gauge C` of Mathlib. -/
@[book "def:hahn-gauge"]
noncomputable def hahnGauge (C : Set X) (x : X) : ℝ := sInf {t : ℝ | 0 < t ∧ x ∈ t • C}

theorem hahnGauge_eq (C : Set X) : hahnGauge C = gauge C := rfl

/-- **Proposition (properties of the Minkowski functional), parts 1, 2, 4 and 5.** Let `C` be a
convex absorbing subset of a real vector space `X`.

1. The functional `p_C` is sublinear, and `p_C ≥ 0`.
2. `{x : p_C(x) < 1} ⊆ C ⊆ {x : p_C(x) ≤ 1}`.
4. If `C` is balanced, then `p_C` is a seminorm.
5. If `C` is the open or the closed unit ball of a norm, then `p_C` is this norm.

In Lean: part 5 holds for each seminorm `N`. Part 3 is `hahn_gauge_normed`. -/
@[book "prop:hahn-gauge"]
theorem hahn_gauge {C : Set X} (hC : Convex ℝ C) (hA : HahnAbsorbing C) :
    HahnSublinear (hahnGauge C) ∧ (∀ x, 0 ≤ hahnGauge C x) ∧
    {x | hahnGauge C x < 1} ⊆ C ∧ C ⊆ {x | hahnGauge C x ≤ 1} ∧
    (HahnBalanced C → ∃ q : Seminorm ℝ X, ∀ x, q x = hahnGauge C x) ∧
    ∀ N : Seminorm ℝ X, C = N.ball 0 1 ∨ C = N.closedBall 0 1 → ∀ x, hahnGauge C x = N x := by
  have hA' : Absorbent ℝ C := (hahnAbsorbing_iff hC).mp hA
  refine ⟨⟨gauge_add_le hC hA', fun t ht x => gauge_smul_of_nonneg ht x⟩, gauge_nonneg,
    setOfPred_gauge_lt_one_subset_self hC hA.zero_mem hA',
    self_subset_setOfPred_gauge_le_one,
    fun hb => ⟨gaugeSeminorm (𝕜 := ℝ) (fun a ha => hb a ha) hC hA', fun x => rfl⟩, ?_⟩
  rintro N (rfl | rfl) x
  · exact congrFun N.gauge_ball x
  · refine le_antisymm ?_ ?_
    · have h1 : gauge (N.closedBall 0 1) x ≤ gauge (N.ball 0 1) x :=
        gauge_mono (N.absorbent_ball_zero one_pos) (N.ball_subset_closedBall 0 1) x
      exact h1.trans (congrFun N.gauge_ball x).le
    · obtain ⟨t, ht⟩ := hA x
      refine le_csInf ⟨t, ht⟩ ?_
      rintro s ⟨hs, y, hy, h1⟩
      have h2 : s • y = x := h1
      rw [N.mem_closedBall_zero] at hy
      rw [← h2, map_smul_eq_mul, Real.norm_of_nonneg hs.le]
      exact mul_le_of_le_one_right hs.le hy

/-- **Proposition (properties of the Minkowski functional), part 3.** Let `X` be a normed space, and
let `C` be convex and open with `B(0, r) ⊆ C`. Then `p_C(x) ≤ ‖x‖ / r`, the bound
`|p_C(x) - p_C(y)| ≤ ‖x - y‖ / r` holds, and `C = {x : p_C(x) < 1}`. -/
@[book "prop:hahn-gauge"]
theorem hahn_gauge_normed {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}
    (hC : Convex ℝ C) (hO : IsOpen C) {r : ℝ} (hr : 0 < r) (hB : Metric.ball 0 r ⊆ C) :
    (∀ x, hahnGauge C x ≤ ‖x‖ / r) ∧ (∀ x y, |hahnGauge C x - hahnGauge C y| ≤ ‖x - y‖ / r) ∧
    C = {x | hahnGauge C x < 1} := by
  have h0 : (0 : X) ∈ C := hB (Metric.mem_ball_self hr)
  have h1 : ∀ x, hahnGauge C x ≤ ‖x‖ / r := fun x => by
    rw [← gauge_ball hr.le]
    exact gauge_mono (absorbent_ball_zero hr) hB x
  have h2 : ∀ x y, hahnGauge C x - hahnGauge C y ≤ ‖x - y‖ / r := fun x y => by
    have h3 : gauge C (y + (x - y)) ≤ gauge C y + gauge C (x - y) :=
      gauge_add_le hC (absorbent_nhds_zero (hO.mem_nhds h0)) y (x - y)
    rw [add_sub_cancel] at h3
    have h4 := h1 (x - y)
    change gauge C x - gauge C y ≤ _
    change gauge C (x - y) ≤ _ at h4
    linarith
  refine ⟨h1, fun x y => abs_le.mpr ⟨?_, h2 x y⟩,
    (setOfPred_gauge_lt_one_eq_self_of_isOpen hC h0 hO).symm⟩
  have h3 := h2 y x
  rw [norm_sub_rev] at h3
  linarith

end Gauge

/-! ### Separation -/

section Separation

variable {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Lemma (a point outside an open convex set).** Let `C` be a nonempty open convex subset of a
normed space `X`, and let `x₀ ∉ C`. Then there is an `f ∈ X*` with `f(x) < f(x₀)` for all `x ∈ C`.

In Lean: `C` can be empty. -/
@[book "lem:hahn-point-open"]
theorem hahn_point_open {C : Set X} (hC : Convex ℝ C) (hO : IsOpen C) {x₀ : X} (hx : x₀ ∉ C) :
    ∃ f : StrongDual ℝ X, ∀ x ∈ C, f x < f x₀ :=
  geometric_hahn_banach_open_point hC hO hx

/-- **Theorem (separation, one set open).** Let `A` and `B` be nonempty disjoint convex subsets of a
normed space `X`, and let `A` be open. Then there are an `f ∈ X*` and a real number `c` with
`f(a) < c ≤ f(b)` for all `a ∈ A` and `b ∈ B`.

In Lean: the sets can be empty. -/
@[book "thm:hahn-separation-open"]
theorem hahn_separation_open {A B : Set X} (hA : Convex ℝ A) (hAo : IsOpen A) (hB : Convex ℝ B)
    (h : Disjoint A B) : ∃ (f : StrongDual ℝ X) (c : ℝ), (∀ a ∈ A, f a < c) ∧ ∀ b ∈ B, c ≤ f b :=
  geometric_hahn_banach_open hA hAo hB h

/-- **Theorem (strict separation).** Let `A` and `B` be nonempty disjoint convex subsets of a normed
space `X`, let `A` be closed, and let `B` be compact. Then there is an `f ∈ X*` with
`sup_A f < inf_B f`.

In Lean: the first two parts say that the supremum and the infimum are real numbers. -/
@[book "thm:hahn-separation-strict"]
theorem hahn_separation_strict {A B : Set X} (hA : Convex ℝ A) (hAc : IsClosed A)
    (hA0 : A.Nonempty) (hB : Convex ℝ B) (hBc : IsCompact B) (hB0 : B.Nonempty)
    (h : Disjoint A B) :
    ∃ f : StrongDual ℝ X, BddAbove (f '' A) ∧ BddBelow (f '' B) ∧
      sSup (f '' A) < sInf (f '' B) := by
  obtain ⟨f, s, t, h1, h2, h3⟩ := geometric_hahn_banach_closed_compact hA hAc hB hBc h
  have h4 : ∀ y ∈ f '' A, y ≤ s := by
    rintro _ ⟨a, ha, rfl⟩
    exact (h1 a ha).le
  have h5 : ∀ y ∈ f '' B, t ≤ y := by
    rintro _ ⟨b, hb, rfl⟩
    exact (h3 b hb).le
  exact ⟨f, ⟨s, h4⟩, ⟨t, h5⟩,
    ((csSup_le (hA0.image f) h4).trans_lt h2).trans_le (le_csInf (hB0.image f) h5)⟩

/-- **Corollary (closed convex sets).** Let `A` be a nonempty closed convex subset of a normed space
`X`. For each `x₀ ∉ A` there is an `f ∈ X*` with `sup_A f < f(x₀)`. So `A` is the intersection of
the closed half-spaces `{f ≤ c}` that contain it. -/
@[book "cor:hahn-closed-convex"]
theorem hahn_closed_convex {A : Set X} (hA : Convex ℝ A) (hAc : IsClosed A) (hA0 : A.Nonempty) :
    (∀ x₀ ∉ A, ∃ f : StrongDual ℝ X, BddAbove (f '' A) ∧ sSup (f '' A) < f x₀) ∧
    A = ⋂ (f : StrongDual ℝ X) (c : ℝ) (_ : A ⊆ {x | f x ≤ c}), {x | f x ≤ c} := by
  have h1 : ∀ x₀ ∉ A, ∃ f : StrongDual ℝ X, BddAbove (f '' A) ∧ sSup (f '' A) < f x₀ := by
    intro x₀ hx
    obtain ⟨f, h2, -, h3⟩ := hahn_separation_strict hA hAc hA0 (convex_singleton x₀)
      isCompact_singleton (singleton_nonempty x₀) (disjoint_singleton_right.mpr hx)
    rw [image_singleton, csInf_singleton] at h3
    exact ⟨f, h2, h3⟩
  refine ⟨h1, Subset.antisymm ?_ fun x hx => ?_⟩
  · exact subset_iInter fun f => subset_iInter fun c => subset_iInter fun h => h
  · by_contra hxA
    obtain ⟨f, h2, h3⟩ := h1 x hxA
    have h4 : A ⊆ {x | f x ≤ sSup (f '' A)} := fun a ha => le_csSup h2 (mem_image_of_mem f ha)
    have h5 : f x ≤ sSup (f '' A) := mem_iInter.mp (mem_iInter₂.mp hx f _) h4
    exact absurd h5 (not_le.mpr h3)

end Separation

/-! ### Banach limits -/

section BanachLimit

/-- A **Banach limit** is a linear functional `L` on `ℓ^∞` with these three properties:

1. `L(S* x) = L(x)` for each `x ∈ ℓ^∞`, where `S*` is the left shift;
2. `L(x) ≥ 0` for each `x ≥ 0`;
3. `L(1) = 1`. -/
@[book "def:hahn-banach-limit"]
structure HahnBanachLimit (L : lp (fun _ : ℕ => ℝ) ∞ →ₗ[ℝ] ℝ) : Prop where
  /-- The functional does not change under the left shift. -/
  shift : ∀ x, L (bopLeftShift ∞ x) = L x
  /-- The functional is nonnegative on nonnegative sequences. -/
  nonneg : ∀ x : lp (fun _ : ℕ => ℝ) ∞, (∀ k, 0 ≤ x k) → 0 ≤ L x
  /-- The value at the constant sequence `1` is `1`. -/
  one : L 1 = 1

variable {L : lp (fun _ : ℕ => ℝ) ∞ →ₗ[ℝ] ℝ}

private theorem hahn_abs_le (x : lp (fun _ : ℕ => ℝ) ∞) (k : ℕ) : |x k| ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero x k

/-- If almost all terms of `x` are at most `c`, then `L(x) ≤ c`. -/
private theorem hahn_limit_le (hL : HahnBanachLimit L) {x : lp (fun _ : ℕ => ℝ) ∞} {c : ℝ}
    (h : ∀ᶠ k in atTop, x k ≤ c) : L x ≤ c := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  have h1 : ∀ m : ℕ, ∃ y : lp (fun _ : ℕ => ℝ) ∞, (∀ k, y k = x (k + m)) ∧ L y = L x := by
    intro m
    induction m with
    | zero => exact ⟨x, fun k => rfl, rfl⟩
    | succ m ih =>
      obtain ⟨y, hy1, hy2⟩ := ih
      refine ⟨bopLeftShift ∞ y, fun k => ?_, (hL.shift y).trans hy2⟩
      change y (k + 1) = _
      rw [hy1, add_right_comm, add_assoc]
  obtain ⟨y, hy1, hy2⟩ := h1 n
  have h2 : 0 ≤ L (c • (1 : lp (fun _ : ℕ => ℝ) ∞) - y) := by
    refine hL.nonneg _ fun k => ?_
    change 0 ≤ c * 1 - y k
    rw [hy1, mul_one]
    exact sub_nonneg.mpr (hn _ (Nat.le_add_left n k))
  rw [map_sub, map_smul, hL.one, hy2, smul_eq_mul, mul_one] at h2
  exact sub_nonneg.mp h2

/-- If almost all terms of `x` are at least `c`, then `L(x) ≥ c`. -/
private theorem hahn_le_limit (hL : HahnBanachLimit L) {x : lp (fun _ : ℕ => ℝ) ∞} {c : ℝ}
    (h : ∀ᶠ k in atTop, c ≤ x k) : c ≤ L x := by
  have h1 : L (-x) ≤ -c := hahn_limit_le hL (h.mono fun k hk => neg_le_neg hk)
  rw [map_neg] at h1
  exact neg_le_neg_iff.mp h1

/-- The means `(x₀ + … + x_n) / (n + 1)`. -/
private noncomputable def hahnMean (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), x k) / (n + 1)

private theorem hahn_mean_exists :
    ∃ L : lp (fun _ : ℕ => ℝ) ∞ →ₗ[ℝ] ℝ, HahnBanachLimit L := by
  have h0 : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have h1 : ∀ (x : lp (fun _ : ℕ => ℝ) ∞) (n : ℕ), hahnMean x n ∈ Icc (-‖x‖) ‖x‖ := by
    intro x n
    refine abs_le.mp ?_
    rw [hahnMean, abs_div, abs_of_pos (h0 n), div_le_iff₀ (h0 n)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ‖x‖ fun k _ => hahn_abs_le x k).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul, mul_comm]
    push_cast
    rfl
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have h2 : ∀ x : lp (fun _ : ℕ => ℝ) ∞, ∃ l : ℝ, Tendsto (hahnMean x) U (𝓝 l) := by
    intro x
    obtain ⟨l, -, hl⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (hahnMean x))
      (Ultrafilter.mem_map.mpr (univ_mem' (h1 x)))
    exact ⟨l, hl⟩
  choose l hl using h2
  let L : lp (fun _ : ℕ => ℝ) ∞ →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := fun x y => by
        refine tendsto_nhds_unique (hl (x + y)) (((hl x).add (hl y)).congr fun n => ?_)
        change (∑ k ∈ Finset.range (n + 1), x k) / (n + 1) +
          (∑ k ∈ Finset.range (n + 1), y k) / (n + 1) =
          (∑ k ∈ Finset.range (n + 1), (x k + y k)) / (n + 1)
        rw [Finset.sum_add_distrib, add_div]
      map_smul' := fun c x => by
        refine tendsto_nhds_unique (hl (c • x)) (((hl x).const_mul c).congr fun n => ?_)
        change c * ((∑ k ∈ Finset.range (n + 1), x k) / (n + 1)) =
          (∑ k ∈ Finset.range (n + 1), c * x k) / (n + 1)
        rw [← Finset.mul_sum, mul_div_assoc] }
  refine ⟨L, fun x => ?_, fun x hx => ?_, ?_⟩
  · have h3 : Tendsto (fun n : ℕ => hahnMean (bopLeftShift ∞ x) n - hahnMean x n) atTop (𝓝 0) := by
      have h4 : Tendsto (fun n : ℕ => 2 * ‖x‖ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * ‖x‖)
      refine squeeze_zero_norm (fun n => ?_) h4
      have h5 : hahnMean (bopLeftShift ∞ x) n - hahnMean x n = (x (n + 1) - x 0) / (n + 1) := by
        change (∑ k ∈ Finset.range (n + 1), x (k + 1)) / (n + 1) -
          (∑ k ∈ Finset.range (n + 1), x k) / (n + 1) = _
        rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => x k)]
      rw [h5, Real.norm_eq_abs, abs_div, abs_of_pos (h0 n), div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_right ?_ (one_div_pos.mpr (h0 n)).le
      have h6 := abs_sub (x (n + 1)) (x 0)
      linarith [hahn_abs_le x (n + 1), hahn_abs_le x 0]
    have h7 := (hl (bopLeftShift ∞ x)).sub (hl x)
    exact sub_eq_zero.mp (tendsto_nhds_unique h7 (h3.mono_left hU))
  · refine ge_of_tendsto' (hl x) fun n => div_nonneg (Finset.sum_nonneg fun k _ => hx k) (h0 n).le
  · refine tendsto_nhds_unique (hl 1) (tendsto_const_nhds.congr fun n => ?_)
    change (1 : ℝ) = (∑ k ∈ Finset.range (n + 1), (1 : ℝ)) / (n + 1)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    exact (div_self (h0 n).ne').symm

/-- **Theorem (Banach limits exist).** There is a Banach limit. Each Banach limit `L` has
`liminf x_k ≤ L(x) ≤ limsup x_k` for each `x ∈ ℓ^∞`. So `L(x) = lim x_k` for each `x ∈ c`, `L` is
bounded, and `‖L‖ = 1`.

In Lean: the last part gives `L` as an element of the dual of `ℓ^∞` with norm `1`. -/
@[book "thm:hahn-banach-limit-exists"]
theorem hahn_banach_limit_exists :
    (∃ L : lp (fun _ : ℕ => ℝ) ∞ →ₗ[ℝ] ℝ, HahnBanachLimit L) ∧
    ∀ L : lp (fun _ : ℕ => ℝ) ∞ →ₗ[ℝ] ℝ, HahnBanachLimit L →
      (∀ x : lp (fun _ : ℕ => ℝ) ∞,
        liminf (fun k => x k) atTop ≤ L x ∧ L x ≤ limsup (fun k => x k) atTop) ∧
      (∀ x ∈ bspC, Tendsto (fun k => x k) atTop (𝓝 (L x))) ∧
      ∃ F : StrongDual ℝ (lp (fun _ : ℕ => ℝ) ∞), (∀ x, F x = L x) ∧ ‖F‖ = 1 := by
  refine ⟨hahn_mean_exists, fun L hL => ⟨fun x => ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · refine le_of_forall_lt fun c hc => ?_
    obtain ⟨d, hd1, hd2⟩ := exists_between hc
    have h1 : IsBoundedUnder (· ≥ ·) atTop fun k => x k :=
      isBoundedUnder_of ⟨-‖x‖, fun k => (abs_le.mp (hahn_abs_le x k)).1⟩
    exact hd1.trans_le
      (hahn_le_limit hL ((eventually_lt_of_lt_liminf hd2 h1).mono fun k hk => hk.le))
  · refine le_of_forall_gt fun c hc => ?_
    obtain ⟨d, hd1, hd2⟩ := exists_between hc
    have h1 : IsBoundedUnder (· ≤ ·) atTop fun k => x k :=
      isBoundedUnder_of ⟨‖x‖, fun k => (abs_le.mp (hahn_abs_le x k)).2⟩
    exact (hahn_limit_le hL
      ((eventually_lt_of_limsup_lt hd1 h1).mono fun k hk => hk.le)).trans_lt hd2
  · rintro x ⟨l, hl⟩
    have h1 : L x = l := by
      refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_of_forall_lt fun c hc => ?_)
      · obtain ⟨d, hd1, hd2⟩ := exists_between hc
        exact (hahn_limit_le hL ((hl.eventually_lt_const hd1).mono fun k hk => hk.le)).trans_lt hd2
      · obtain ⟨d, hd1, hd2⟩ := exists_between hc
        exact hd1.trans_le
          (hahn_le_limit hL ((hl.eventually_const_lt hd2).mono fun k hk => hk.le))
    rwa [h1]
  · have h1 : ∀ x, ‖L x‖ ≤ 1 * ‖x‖ := fun x => by
      rw [one_mul, Real.norm_eq_abs, abs_le]
      exact ⟨hahn_le_limit hL (Eventually.of_forall fun k => (abs_le.mp (hahn_abs_le x k)).1),
        hahn_limit_le hL (Eventually.of_forall fun k => (abs_le.mp (hahn_abs_le x k)).2)⟩
    refine ⟨L.mkContinuous 1 h1, fun x => rfl,
      le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one h1) ?_⟩
    have h2 := (L.mkContinuous 1 h1).le_opNorm 1
    rw [LinearMap.mkContinuous_apply, hL.one, norm_one, norm_one, mul_one] at h2
    exact h2

/-- **Corollary (the dual of `ℓ^∞` is larger than `ℓ¹`).** No Banach limit is of the form
`φ_b(x) = ∑ b_k x_k` with `b ∈ ℓ¹`. So the map `b ↦ φ_b` from `ℓ¹` into `(ℓ^∞)*` is not onto. -/
@[book "cor:hahn-ellinfty-dual"]
theorem hahn_ellinfty_dual :
    (∀ L : lp (fun _ : ℕ => ℝ) ∞ →ₗ[ℝ] ℝ, HahnBanachLimit L →
      ¬∃ b : lp (fun _ : ℕ => ℝ) 1, ∀ x, L x = ∑' k, b k * x k) ∧
    ∃ Φ : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ => ℝ) ∞),
      (∀ b x, Φ b x = ∑' k, b k * x k) ∧ ¬Function.Surjective Φ := by
  have h1 : ∀ L : lp (fun _ : ℕ => ℝ) ∞ →ₗ[ℝ] ℝ, HahnBanachLimit L →
      ¬∃ b : lp (fun _ : ℕ => ℝ) 1, ∀ x, L x = ∑' k, b k * x k := by
    rintro L hL ⟨b, hb⟩
    have h2 : ∀ k, b k = 0 := fun k => by
      have h3 := hb (lp.single ∞ k 1)
      rw [tsum_eq_single k fun i hi => by rw [lp.single_apply_ne ∞ k _ hi, mul_zero],
        lp.single_apply_self, mul_one] at h3
      have h4 : ∀ᶠ i in atTop, (lp.single ∞ k 1 : lp (fun _ : ℕ => ℝ) ∞) i = 0 :=
        (eventually_gt_atTop k).mono fun i hi => lp.single_apply_ne ∞ k _ hi.ne'
      rw [← h3]
      exact le_antisymm (hahn_limit_le hL (h4.mono fun i hi => hi.le))
        (hahn_le_limit hL (h4.mono fun i hi => hi.ge))
    have h5 := hb 1
    rw [hL.one] at h5
    simp [h2] at h5
  have hm : ∀ _ : ℕ, ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ (1 : NNReal) := fun _ => by simp
  let Φ := lp.dualPairing 1 ∞ (fun _ : ℕ => ContinuousLinearMap.mul ℝ ℝ) hm
  have h6 : ∀ b x, Φ b x = ∑' k, b k * x k := fun b x => lp.dualPairing_apply _ hm b x
  refine ⟨h1, Φ, h6, fun hs => ?_⟩
  obtain ⟨⟨L, hL⟩, h7⟩ := hahn_banach_limit_exists
  obtain ⟨-, -, F, hF, -⟩ := h7 L hL
  obtain ⟨b, hb⟩ := hs F
  exact h1 L hL ⟨b, fun x => by rw [← hF, ← hb, h6]⟩

end BanachLimit

end Math3.N7
