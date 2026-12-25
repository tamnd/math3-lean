/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Math3.Core

/-!
# C5 Chapter 8: Mixture Models and the EM Algorithm

The statements of Chapter 8 of C5 Data Analysis. A mixture has `k` components indexed by
`Fin k`. A point of `ℝ^p` is a vector `Fin p → ℝ`, and a covariance is a matrix
`Matrix (Fin p) (Fin p) ℝ`. A sample is a family `xs : ι → (Fin p → ℝ)` over a finite type `ι`
with `n` elements. For the EM algorithm the data `x` are fixed, the latent variable runs through a
finite type `Z`, and the model is the joint density `f θ z = f(x, z; θ)`, which is positive.

These statements are not stated here: `thm:gmm-wu` and `thm:gmm-missing-normal`. Of the partial
statements, the means and covariances in `thm:gmm-m-step` and part 2 of `thm:gmm-hard-limit` are
left out.
-/

namespace Math3.C5

open Finset Matrix Filter Topology

/-! ### Finite mixtures -/

/-- Finite mixture: let `f_1, …, f_k` be densities on `ℝ^p`, and let `π_1, …, π_k ≥ 0` with
`π_1 + ⋯ + π_k = 1`. The density `f(x) = ∑_j π_j f_j(x)` is a finite mixture with the
components `f_j` and the weights `π_j`. A mixture model is a family of such densities in which each
`f_j` runs through a parametric family.

In Lean: the mixture `∑_j π_j f_j(x)` of functions `f_j` on any type `X`, with the weights `w`.
The conditions on the weights are `GmmWeightsBook`. -/
@[book "def:gmm-mixture"]
noncomputable def gmmMixtureBook {X : Type*} {k : ℕ} (w : Fin k → ℝ) (f : Fin k → X → ℝ)
    (x : X) : ℝ :=
  ∑ j, w j * f j x

/-- Weights: `π_j ≥ 0` and `∑_j π_j = 1`. -/
def GmmWeightsBook {k : ℕ} (w : Fin k → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1

/-- The normal density
`f(x; μ, Σ) = exp(-½ (x - μ)ᵀ Σ⁻¹ (x - μ)) / ((2π)^{p/2} det(Σ)^{1/2})`. -/
noncomputable def gmmNormalBook {p : ℕ} (μ : Fin p → ℝ) (S : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) : ℝ :=
  Real.exp (-(1 / 2) * ((x - μ) ⬝ᵥ (S⁻¹ *ᵥ (x - μ)))) /
    ((2 * Real.pi) ^ ((p : ℝ) / 2) * Real.sqrt S.det)

/-- The parameter `θ = (π_1, …, π_k, μ_1, …, μ_k, Σ_1, …, Σ_k)` of a Gaussian mixture. -/
structure GmmParamBook (k p : ℕ) where
  /-- The weights `π_j`. -/
  weight : Fin k → ℝ
  /-- The means `μ_j`. -/
  mean : Fin k → Fin p → ℝ
  /-- The covariances `Σ_j`. -/
  cov : Fin k → Matrix (Fin p) (Fin p) ℝ

/-- A parameter of the Gaussian mixture model: the weights are weights, and every `Σ_j` is
symmetric and positive definite. -/
def GmmParamBook.IsValid {k p : ℕ} (θ : GmmParamBook k p) : Prop :=
  GmmWeightsBook θ.weight ∧ ∀ j, (θ.cov j).PosDef

/-- Gaussian mixture: a Gaussian mixture with `k` components on `ℝ^p` has the density
`f(x; θ) = ∑_j π_j f(x; μ_j, Σ_j)`, with
`f(x; μ, Σ) = exp(-½ (x - μ)ᵀ Σ⁻¹ (x - μ)) / ((2π)^{p/2} det(Σ)^{1/2})` and the parameter
`θ = (π_1, …, π_k, μ_1, …, μ_k, Σ_1, …, Σ_k)`, where each `μ_j ∈ ℝ^p` and each `Σ_j` is symmetric
and positive definite. The family of these densities is the Gaussian mixture model.

In Lean: the density `f(x; θ)`; the conditions on `θ` are `GmmParamBook.IsValid`. -/
@[book "def:gmm-gaussian-mixture"]
noncomputable def gmmDensityBook {k p : ℕ} (θ : GmmParamBook k p) (x : Fin p → ℝ) : ℝ :=
  gmmMixtureBook θ.weight (fun j => gmmNormalBook (θ.mean j) (θ.cov j)) x

/-- The log-likelihood `ℓ(θ) = ∑_i log f(x_i; θ)` of a sample. -/
noncomputable def gmmLogLikBook {k p : ℕ} {ι : Type*} [Fintype ι] (θ : GmmParamBook k p)
    (xs : ι → Fin p → ℝ) : ℝ :=
  ∑ i, Real.log (gmmDensityBook θ (xs i))

/-- The parameter `θ^σ`, with the weights `π_{σ(j)}`, the means `μ_{σ(j)}` and the covariances
`Σ_{σ(j)}`. -/
def GmmParamBook.perm {k p : ℕ} (θ : GmmParamBook k p) (σ : Equiv.Perm (Fin k)) :
    GmmParamBook k p :=
  ⟨θ.weight ∘ σ, θ.mean ∘ σ, θ.cov ∘ σ⟩

/-- For every permutation `σ`, `f(x; θ^σ) = f(x; θ)` for all `x`, so `ℓ(θ^σ) = ℓ(θ)`. If the
pairs `(μ_j, Σ_j)` are distinct, then `σ ↦ θ^σ` is injective. -/
theorem gmm_label_switching_book {k p : ℕ} {ι : Type*} [Fintype ι] (θ : GmmParamBook k p) :
    (∀ σ x, gmmDensityBook (θ.perm σ) x = gmmDensityBook θ x) ∧
      (∀ σ (xs : ι → Fin p → ℝ), gmmLogLikBook (θ.perm σ) xs = gmmLogLikBook θ xs) ∧
      (Function.Injective (fun j => (θ.mean j, θ.cov j)) → Function.Injective θ.perm) := by
  have h1 : ∀ σ x, gmmDensityBook (θ.perm σ) x = gmmDensityBook θ x := fun σ x =>
    Equiv.sum_comp σ (fun j => θ.weight j * gmmNormalBook (θ.mean j) (θ.cov j) x)
  refine ⟨h1, fun σ xs => ?_, fun hinj σ τ h => ?_⟩
  · simp only [gmmLogLikBook, h1]
  · refine Equiv.ext fun j => hinj ?_
    have hm := congrArg (fun θ' : GmmParamBook k p => θ'.mean j) h
    have hc := congrArg (fun θ' : GmmParamBook k p => θ'.cov j) h
    exact Prod.ext hm hc

/-- **Proposition (label switching).** For every permutation `σ`, `f(x; θ^σ) = f(x; θ)` for all
`x`, so `ℓ(θ^σ) = ℓ(θ)`. If the pairs `(μ_j, Σ_j)` are distinct, the `k!` parameters `θ^σ` are
distinct. So each maximizer of `ℓ` with distinct components is one of at least `k!` maximizers.

In Lean: a maximizer is a valid parameter `θ` with `ℓ(θ') ≤ ℓ(θ)` for every valid `θ'`. The last
claim gives a set of exactly `k!` maximizers, the `θ^σ`. -/
@[book "prop:gmm-label-switching"]
theorem gmm_label_switching_maximizers_book {k p : ℕ} {ι : Type*} [Fintype ι]
    (θ : GmmParamBook k p) (xs : ι → Fin p → ℝ) :
    (∀ σ x, gmmDensityBook (θ.perm σ) x = gmmDensityBook θ x) ∧
      (∀ σ, gmmLogLikBook (θ.perm σ) xs = gmmLogLikBook θ xs) ∧
      (Function.Injective (fun j => (θ.mean j, θ.cov j)) → Function.Injective θ.perm) ∧
      (θ.IsValid →
        (∀ θ' : GmmParamBook k p, θ'.IsValid → gmmLogLikBook θ' xs ≤ gmmLogLikBook θ xs) →
        Function.Injective (fun j => (θ.mean j, θ.cov j)) →
        ∃ S : Finset (GmmParamBook k p), S.card = k.factorial ∧ ∀ θ' ∈ S, θ'.IsValid ∧
          ∀ θ'' : GmmParamBook k p, θ''.IsValid → gmmLogLikBook θ'' xs ≤ gmmLogLikBook θ' xs) := by
  obtain ⟨h1, h2, h3⟩ := gmm_label_switching_book (ι := ι) θ
  refine ⟨h1, fun σ => h2 σ xs, h3, fun hv hmax hinj => ?_⟩
  have hvσ : ∀ σ, (θ.perm σ).IsValid := fun σ =>
    And.intro (And.intro (fun j => hv.1.1 (σ j)) ((Equiv.sum_comp σ θ.weight).trans hv.1.2))
      fun j => hv.2 (σ j)
  have hmσ : ∀ σ (θ'' : GmmParamBook k p), θ''.IsValid →
      gmmLogLikBook θ'' xs ≤ gmmLogLikBook (θ.perm σ) xs := fun σ θ'' h'' => by
    rw [h2 σ xs]
    exact hmax θ'' h''
  refine ⟨univ.map ⟨θ.perm, h3 hinj⟩, ?_, fun θ' hθ' => ?_⟩
  · rw [card_map, card_univ, Fintype.card_perm, Fintype.card_fin]
  · obtain ⟨σ, -, rfl⟩ := mem_map.mp hθ'
    exact ⟨hvσ σ, hmσ σ⟩

/-! ### The likelihood is unbounded -/

/-- The normal density is positive. -/
theorem gmm_normal_pos {p : ℕ} (μ : Fin p → ℝ) (S : Matrix (Fin p) (Fin p) ℝ) (hS : S.PosDef)
    (x : Fin p → ℝ) : 0 < gmmNormalBook μ S x := by
  have h := hS.det_pos
  rw [gmmNormalBook]
  positivity

/-- The normal density is at most `(2πε)^{-p/2}` when the eigenvalues of `Σ` are at least `ε`. -/
theorem gmm_normal_le {p : ℕ} (μ : Fin p → ℝ) (S : Matrix (Fin p) (Fin p) ℝ) (hS : S.PosDef)
    {ε : ℝ} (hε : 0 < ε) (hev : ∀ l, ε ≤ hS.1.eigenvalues l) (x : Fin p → ℝ) :
    gmmNormalBook μ S x ≤ 1 / (2 * Real.pi * ε) ^ ((p : ℝ) / 2) := by
  have hq : 0 ≤ (x - μ) ⬝ᵥ (S⁻¹ *ᵥ (x - μ)) := by
    simpa using hS.inv.posSemidef.dotProduct_mulVec_nonneg (x - μ)
  have hexp : Real.exp (-(1 / 2) * ((x - μ) ⬝ᵥ (S⁻¹ *ᵥ (x - μ)))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hdet : ε ^ p ≤ S.det := by
    rw [hS.1.det_eq_prod_eigenvalues]
    calc ε ^ p = ∏ _l : Fin p, ε := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ l, hS.1.eigenvalues l := by
        gcongr with l
        exact hev l
  have hsq : Real.sqrt (ε ^ p) = ε ^ ((p : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    congr 1
    ring
  have hB : (2 * Real.pi * ε) ^ ((p : ℝ) / 2) ≤
      (2 * Real.pi) ^ ((p : ℝ) / 2) * Real.sqrt S.det := by
    rw [Real.mul_rpow (by positivity) hε.le, ← hsq]
    gcongr
  rw [gmmNormalBook]
  calc _ ≤ 1 / ((2 * Real.pi) ^ ((p : ℝ) / 2) * Real.sqrt S.det) := by gcongr
    _ ≤ _ := by gcongr

/-- Each term of the mixture is at most the mixture density. -/
theorem gmm_density_ge {k p : ℕ} (θ : GmmParamBook k p) (hθ : θ.IsValid) (x : Fin p → ℝ)
    (j : Fin k) : θ.weight j * gmmNormalBook (θ.mean j) (θ.cov j) x ≤ gmmDensityBook θ x :=
  Finset.single_le_sum (f := fun l => θ.weight l * gmmNormalBook (θ.mean l) (θ.cov l) x)
    (fun l _ => mul_nonneg (hθ.1.1 l) (gmm_normal_pos _ _ (hθ.2 l) x).le) (mem_univ j)

/-- The mixture density is positive. -/
theorem gmm_density_pos {k p : ℕ} (θ : GmmParamBook k p) (hθ : θ.IsValid) (x : Fin p → ℝ) :
    0 < gmmDensityBook θ x := by
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := univ) (f := fun _ : Fin k => (0 : ℝ))
    (g := θ.weight) (by rw [hθ.1.2, Finset.sum_const_zero]; exact one_pos)
  exact (mul_pos hj (gmm_normal_pos _ _ (hθ.2 j) x)).trans_le (gmm_density_ge θ hθ x j)

/-- The parameter of the proof of `thm:gmm-unbounded`: the weights `½, ½, 0, …`, the second
component at `m` with the covariance `s I`, and the first at `0` with the covariance `I`. -/
noncomputable def gmmSpikeBook (k p : ℕ) (m : Fin p → ℝ) (s : ℝ) : GmmParamBook k p where
  weight j := if (j : ℕ) < 2 then 1 / 2 else 0
  mean j := if (j : ℕ) = 1 then m else 0
  cov j := if (j : ℕ) = 1 then s • 1 else 1

theorem gmmSpike_weight (k p : ℕ) (m : Fin p → ℝ) (s : ℝ) (j : Fin k) :
    (gmmSpikeBook k p m s).weight j = if (j : ℕ) < 2 then 1 / 2 else 0 := rfl

theorem gmmSpike_mean (k p : ℕ) (m : Fin p → ℝ) (s : ℝ) (j : Fin k) :
    (gmmSpikeBook k p m s).mean j = if (j : ℕ) = 1 then m else 0 := rfl

theorem gmmSpike_cov (k p : ℕ) (m : Fin p → ℝ) (s : ℝ) (j : Fin k) :
    (gmmSpikeBook k p m s).cov j = if (j : ℕ) = 1 then s • 1 else 1 := rfl

/-- The spike parameter is a parameter of the model. -/
theorem gmm_spike_valid {k p : ℕ} (hk : 2 ≤ k) (m : Fin p → ℝ) {s : ℝ} (hs : 0 < s) :
    (gmmSpikeBook k p m s).IsValid := by
  refine ⟨⟨fun j => ?_, ?_⟩, fun j => ?_⟩
  · rw [gmmSpike_weight]
    split_ifs <;> norm_num
  · simp only [gmmSpike_weight]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < 2 then (1 / 2 : ℝ) else 0) k]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Finset.sum_range_add, Finset.sum_eq_zero (s := range q) fun i _ =>
      ite_eq_right_iff.mpr fun h => absurd h (by omega)]
    norm_num [Finset.sum_range_succ]
  · rw [gmmSpike_cov]
    split_ifs
    · exact Matrix.PosDef.one.smul hs
    · exact Matrix.PosDef.one

/-- The normal density at its mean, for the covariance `s I`. -/
theorem gmm_normal_center {p : ℕ} (m : Fin p → ℝ) (s : ℝ) :
    gmmNormalBook m (s • 1) m = 1 / ((2 * Real.pi) ^ ((p : ℝ) / 2) * Real.sqrt (s ^ p)) := by
  rw [gmmNormalBook, sub_self, zero_dotProduct, mul_zero, Real.exp_zero, Matrix.det_smul,
    Matrix.det_one, mul_one, Fintype.card_fin]

/-- Part 1 of `thm:gmm-unbounded`. -/
theorem gmm_unbounded_above {k p : ℕ} {ι : Type*} [Fintype ι] (hk : 2 ≤ k) (hp : 0 < p)
    (xs : ι → Fin p → ℝ) (i₀ : ι) (C : ℝ) :
    ∃ θ : GmmParamBook k p, θ.IsValid ∧ C < gmmLogLikBook θ xs := by
  classical
  obtain ⟨j0, hj0⟩ : ∃ j : Fin k, (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j1, hj1⟩ : ∃ j : Fin k, (j : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hN0 : ∀ x : Fin p → ℝ, 0 < gmmNormalBook 0 1 x := gmm_normal_pos 0 1 Matrix.PosDef.one
  have low0 : ∀ s, 0 < s → ∀ x,
      1 / 2 * gmmNormalBook 0 1 x ≤ gmmDensityBook (gmmSpikeBook k p (xs i₀) s) x := by
    intro s hs x
    have h := gmm_density_ge _ (gmm_spike_valid hk (xs i₀) hs) x j0
    rwa [gmmSpike_weight, gmmSpike_mean, gmmSpike_cov, hj0] at h
  have low1 : ∀ s, 0 < s → 1 / 2 * (1 / ((2 * Real.pi) ^ ((p : ℝ) / 2) * Real.sqrt (s ^ p))) ≤
      gmmDensityBook (gmmSpikeBook k p (xs i₀) s) (xs i₀) := by
    intro s hs
    have h := gmm_density_ge _ (gmm_spike_valid hk (xs i₀) hs) (xs i₀) j1
    rw [gmmSpike_weight, gmmSpike_mean, gmmSpike_cov, hj1] at h
    simp only [show (1 : ℕ) < 2 by norm_num, ↓reduceIte] at h
    rwa [gmm_normal_center] at h
  obtain ⟨K, hK⟩ : ∃ K, (2 * Real.pi) ^ ((p : ℝ) / 2) = K := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    rw [← hK]
    positivity
  obtain ⟨c, hc⟩ : ∃ c,
      ∑ i ∈ univ.erase i₀, Real.log (1 / 2 * gmmNormalBook 0 1 (xs i)) = c := ⟨_, rfl⟩
  have hℓ : ∀ s, 0 < s → Real.log (1 / 2 * (1 / (K * Real.sqrt (s ^ p)))) + c ≤
      gmmLogLikBook (gmmSpikeBook k p (xs i₀) s) xs := by
    intro s hs
    have hr : 0 < Real.sqrt (s ^ p) := Real.sqrt_pos.mpr (pow_pos hs p)
    rw [gmmLogLikBook, ← Finset.add_sum_erase univ _ (mem_univ i₀), ← hc]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
    · rw [← hK]
      exact Real.log_le_log (by positivity) (low1 s hs)
    · exact Real.log_le_log (mul_pos (by norm_num) (hN0 _)) (low0 s hs _)
  obtain ⟨δ, hδ⟩ : ∃ δ, 1 / (2 * K * Real.exp (C - c)) = δ := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [← hδ]
    positivity
  obtain ⟨s, hs⟩ : ∃ s, min 1 ((δ / 2) ^ 2) = s := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [← hs]
    exact lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := hs ▸ min_le_left _ _
  have hs2 : s ≤ (δ / 2) ^ 2 := hs ▸ min_le_right _ _
  have hrδ : Real.sqrt (s ^ p) < δ := by
    calc Real.sqrt (s ^ p) ≤ Real.sqrt s := Real.sqrt_le_sqrt (pow_le_of_le_one hs0.le hs1 hp.ne')
      _ ≤ Real.sqrt ((δ / 2) ^ 2) := Real.sqrt_le_sqrt hs2
      _ = δ / 2 := Real.sqrt_sq (by positivity)
      _ < δ := half_lt_self hδpos
  have hr : 0 < Real.sqrt (s ^ p) := Real.sqrt_pos.mpr (pow_pos hs0 p)
  rw [← hδ, lt_div_iff₀ (by positivity)] at hrδ
  have hlog : C - c < Real.log (1 / 2 * (1 / (K * Real.sqrt (s ^ p)))) := by
    rw [Real.lt_log_iff_exp_lt (by positivity),
      show (1 / 2 : ℝ) * (1 / (K * Real.sqrt (s ^ p))) = 1 / (2 * K * Real.sqrt (s ^ p)) by ring,
      lt_div_iff₀ (by positivity)]
    have e : Real.exp (C - c) * (2 * K * Real.sqrt (s ^ p)) =
        Real.sqrt (s ^ p) * (2 * K * Real.exp (C - c)) := by ring
    linarith
  exact ⟨_, gmm_spike_valid hk (xs i₀) hs0, by linarith [hℓ s hs0]⟩

/-- The likelihood of a Gaussian mixture is unbounded: let `k ≥ 2` and let
`x_1, …, x_n ∈ ℝ^p`.
1. The log-likelihood `ℓ(θ)` has no upper bound over the parameters of the Gaussian mixture
model.
2. Let `ε > 0`. Over the parameters in which every eigenvalue of every `Σ_j` is at least `ε`,
`ℓ(θ) ≤ -(np/2) log(2πε)`.

In Lean: part 1 for `p ≥ 1` and `n ≥ 1` (for `p = 0` or `n = 0` the log-likelihood is constant);
part 2 holds for every `k`. -/
@[book "thm:gmm-unbounded"]
theorem gmm_unbounded_book {k p : ℕ} {ι : Type*} [Fintype ι] (xs : ι → Fin p → ℝ) :
    (2 ≤ k → 0 < p → Nonempty ι →
        ∀ C : ℝ, ∃ θ : GmmParamBook k p, θ.IsValid ∧ C < gmmLogLikBook θ xs) ∧
      ∀ (θ : GmmParamBook k p) (hθ : θ.IsValid) (ε : ℝ), 0 < ε →
        (∀ j l, ε ≤ (hθ.2 j).1.eigenvalues l) →
        gmmLogLikBook θ xs ≤ -((Fintype.card ι : ℝ) * p / 2) * Real.log (2 * Real.pi * ε) := by
  refine ⟨fun hk hp ⟨i₀⟩ C => gmm_unbounded_above hk hp xs i₀ C, fun θ hθ ε hε hev => ?_⟩
  have hle : ∀ x, gmmDensityBook θ x ≤ 1 / (2 * Real.pi * ε) ^ ((p : ℝ) / 2) := by
    intro x
    calc gmmDensityBook θ x ≤ ∑ j, θ.weight j * (1 / (2 * Real.pi * ε) ^ ((p : ℝ) / 2)) := by
          rw [gmmDensityBook, gmmMixtureBook]
          exact Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (gmm_normal_le _ _ (hθ.2 j) hε (hev j) x) (hθ.1.1 j)
      _ = _ := by rw [← Finset.sum_mul, hθ.1.2, one_mul]
  have hlog : Real.log (1 / (2 * Real.pi * ε) ^ ((p : ℝ) / 2)) =
      -((p : ℝ) / 2 * Real.log (2 * Real.pi * ε)) := by
    rw [one_div, Real.log_inv, Real.log_rpow (by positivity)]
  calc gmmLogLikBook θ xs ≤ ∑ _i : ι, -((p : ℝ) / 2 * Real.log (2 * Real.pi * ε)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← hlog]
        exact Real.log_le_log (gmm_density_pos θ hθ (xs i)) (hle (xs i))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Responsibility: `γ_j(x) = P(z = j | x) = π_j f_j(x) / ∑_l π_l f_l(x)`. -/
@[book "def:gmm-responsibility"]
noncomputable def gmmRespBook {X : Type*} {k : ℕ} (w : Fin k → ℝ) (f : Fin k → X → ℝ) (x : X)
    (j : Fin k) : ℝ :=
  w j * f j x / gmmMixtureBook w f x

/-! ### The EM algorithm -/

section EM

variable {Θ Z : Type*} [Fintype Z]

/-- The density of the data, `f(x; θ) = ∑_z f(x, z; θ)`. -/
noncomputable def gmmMargBook (f : Θ → Z → ℝ) (θ : Θ) : ℝ :=
  ∑ z, f θ z

/-- The log-likelihood `ℓ(θ) = log f(x; θ)`. -/
noncomputable def gmmEllBook (f : Θ → Z → ℝ) (θ : Θ) : ℝ :=
  Real.log (gmmMargBook f θ)

/-- The conditional law `f(z | x; θ) = f(x, z; θ) / f(x; θ)`. -/
noncomputable def gmmPostBook (f : Θ → Z → ℝ) (θ : Θ) (z : Z) : ℝ :=
  f θ z / gmmMargBook f θ

/-- Complete-data likelihood: the complete-data likelihood is `f(x, z; θ)`, the likelihood that
we could use if `z` were observed, and its logarithm `ℓ_c(θ; z) = log f(x, z; θ)` is the
complete-data log-likelihood.

In Lean: `ℓ_c(θ; z)` for the joint density `f θ z = f(x, z; θ)`. -/
@[book "def:gmm-complete-likelihood"]
noncomputable def gmmCompleteLogLikBook (f : Θ → Z → ℝ) (θ : Θ) (z : Z) : ℝ :=
  Real.log (f θ z)

/-- The function `Q(θ | θ') = ∑_z f(z | x; θ') log f(x, z; θ)`. -/
noncomputable def gmmQBook (f : Θ → Z → ℝ) (θ θ' : Θ) : ℝ :=
  ∑ z, gmmPostBook f θ' z * gmmCompleteLogLikBook f θ z

/-- The EM algorithm: for two parameters `θ` and `θ'`, let
`Q(θ | θ') = ∑_z f(z | x; θ') log f(x, z; θ)`. The EM algorithm starts from `θ_0` and repeats two
steps for `t = 0, 1, 2, …`. The E step computes the function `Q(· | θ_t)`. The M step sets
`θ_{t+1}` to a maximizer of `Q(θ | θ_t)` over `θ`. A generalized EM algorithm only asks for
`Q(θ_{t+1} | θ_t) ≥ Q(θ_t | θ_t)`.

In Lean: `Q` is `gmmQBook`, and a run `θ_0, θ_1, …` of EM is a sequence in which every `θ_{t+1}`
maximizes `Q(· | θ_t)`. A run of generalized EM is `GmmIsGemRunBook`. -/
@[book "def:gmm-em"]
def GmmIsEmRunBook (f : Θ → Z → ℝ) (θs : ℕ → Θ) : Prop :=
  ∀ t θ, gmmQBook f θ (θs t) ≤ gmmQBook f (θs (t + 1)) (θs t)

/-- A run of generalized EM: `Q(θ_{t+1} | θ_t) ≥ Q(θ_t | θ_t)` for every `t`. -/
def GmmIsGemRunBook (f : Θ → Z → ℝ) (θs : ℕ → Θ) : Prop :=
  ∀ t, gmmQBook f (θs t) (θs t) ≤ gmmQBook f (θs (t + 1)) (θs t)

/-- Gibbs' inequality in the form `∑ q log(r/q) ≤ ∑ r - ∑ q`, with equality only for `q = r`. -/
theorem gmm_gibbs (q r : Z → ℝ) (hq : ∀ z, 0 < q z) (hr : ∀ z, 0 < r z) :
    ∑ z, q z * Real.log (r z / q z) ≤ ∑ z, r z - ∑ z, q z ∧
      (∑ z, q z * Real.log (r z / q z) = ∑ z, r z - ∑ z, q z → q = r) := by
  have e : ∀ z, q z * (r z / q z - 1) = r z - q z := by
    intro z
    have := (hq z).ne'
    field_simp
  have key : ∀ z, q z * Real.log (r z / q z) ≤ r z - q z := fun z =>
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hr z) (hq z)))
      (hq z).le).trans_eq (e z)
  refine ⟨?_, fun heq => ?_⟩
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun z _ => key z
  · have h0 : ∑ z, (r z - q z - q z * Real.log (r z / q z)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, heq]
      ring
    rw [Finset.sum_eq_zero_iff_of_nonneg fun z _ => sub_nonneg.mpr (key z)] at h0
    funext z
    by_contra hne
    have hu : r z / q z ≠ 1 := fun h => hne ((div_eq_one_iff_eq (hq z).ne').mp h).symm
    have hlt := Real.log_lt_sub_one_of_pos (div_pos (hr z) (hq z)) hu
    have h1 : q z * Real.log (r z / q z) < r z - q z :=
      (mul_lt_mul_of_pos_left hlt (hq z)).trans_eq (e z)
    have h2 := h0 z (mem_univ z)
    linarith

variable [Nonempty Z]

theorem gmm_marg_pos (f : Θ → Z → ℝ) (hf : ∀ θ z, 0 < f θ z) (θ : Θ) : 0 < gmmMargBook f θ :=
  Finset.sum_pos (fun z _ => hf θ z) univ_nonempty

theorem gmm_post_pos (f : Θ → Z → ℝ) (hf : ∀ θ z, 0 < f θ z) (θ : Θ) (z : Z) :
    0 < gmmPostBook f θ z :=
  div_pos (hf θ z) (gmm_marg_pos f hf θ)

theorem gmm_post_sum (f : Θ → Z → ℝ) (hf : ∀ θ z, 0 < f θ z) (θ : Θ) :
    ∑ z, gmmPostBook f θ z = 1 := by
  simp only [gmmPostBook]
  rw [← Finset.sum_div, ← gmmMargBook, div_self (gmm_marg_pos f hf θ).ne']

/-- `log f(x, z; θ) = ℓ(θ) + log f(z | x; θ)`. -/
theorem gmm_log_joint (f : Θ → Z → ℝ) (hf : ∀ θ z, 0 < f θ z) (θ : Θ) (z : Z) :
    gmmCompleteLogLikBook f θ z = gmmEllBook f θ + Real.log (gmmPostBook f θ z) := by
  rw [gmmCompleteLogLikBook, gmmEllBook, gmmPostBook,
    Real.log_div (hf θ z).ne' (gmm_marg_pos f hf θ).ne']
  ring

/-- `Q(θ | θ') = ℓ(θ) + H(θ | θ')`, with `H(θ | θ') = ∑_z f(z | x; θ') log f(z | x; θ)`. -/
theorem gmm_q_split (f : Θ → Z → ℝ) (hf : ∀ θ z, 0 < f θ z) (θ θ' : Θ) :
    gmmQBook f θ θ' =
      gmmEllBook f θ + ∑ z, gmmPostBook f θ' z * Real.log (gmmPostBook f θ z) := by
  rw [gmmQBook]
  simp_rw [gmm_log_joint f hf θ, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, gmm_post_sum f hf θ', one_mul]

omit [Nonempty Z] in
/-- `∑ q log(r/q) = ∑ q log r - ∑ q log q` for positive `q` and `r`. -/
theorem gmm_sum_log_div (q r : Z → ℝ) (hq : ∀ z, 0 < q z) (hr : ∀ z, 0 < r z) :
    ∑ z, q z * Real.log (r z / q z) =
      ∑ z, q z * Real.log (r z) - ∑ z, q z * Real.log (q z) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Real.log_div (hr z).ne' (hq z).ne', mul_sub]

/-- EM does not decrease the likelihood: let `θ_{t+1}` satisfy
`Q(θ_{t+1} | θ_t) ≥ Q(θ_t | θ_t)`. Then
`ℓ(θ_{t+1}) - ℓ(θ_t) ≥ Q(θ_{t+1} | θ_t) - Q(θ_t | θ_t) ≥ 0`. Equality in the first inequality
needs `f(· | x; θ_{t+1}) = f(· | x; θ_t)`.

In Lean: for any sequence `θs`, with `f(x, z; θ) > 0` for all `z` and `θ`. -/
@[book "thm:gmm-em-ascent"]
theorem gmm_em_ascent_book (f : Θ → Z → ℝ) (hf : ∀ θ z, 0 < f θ z) (θs : ℕ → Θ) (t : ℕ)
    (hQ : gmmQBook f (θs t) (θs t) ≤ gmmQBook f (θs (t + 1)) (θs t)) :
    gmmQBook f (θs (t + 1)) (θs t) - gmmQBook f (θs t) (θs t) ≤
        gmmEllBook f (θs (t + 1)) - gmmEllBook f (θs t) ∧
      0 ≤ gmmQBook f (θs (t + 1)) (θs t) - gmmQBook f (θs t) (θs t) ∧
      (gmmEllBook f (θs (t + 1)) - gmmEllBook f (θs t) =
          gmmQBook f (θs (t + 1)) (θs t) - gmmQBook f (θs t) (θs t) →
        gmmPostBook f (θs (t + 1)) = gmmPostBook f (θs t)) := by
  have hG := gmm_gibbs (gmmPostBook f (θs t)) (gmmPostBook f (θs (t + 1)))
    (gmm_post_pos f hf _) (gmm_post_pos f hf _)
  rw [gmm_post_sum f hf, gmm_post_sum f hf, sub_self,
    gmm_sum_log_div _ _ (gmm_post_pos f hf _) (gmm_post_pos f hf _)] at hG
  have h1 := gmm_q_split f hf (θs (t + 1)) (θs t)
  have h0 := gmm_q_split f hf (θs t) (θs t)
  refine ⟨by linarith [hG.1], by linarith, fun heq => (hG.2 (by linarith)).symm⟩

/-- Evidence lower bound: the ELBO of `q` and `θ` is `F(q, θ) = ∑_z q(z) log(f(x, z; θ) / q(z))`.

In Lean: `q` is any function on `Z`; the statements ask for a positive mass function. -/
@[book "def:gmm-elbo"]
noncomputable def gmmElboBook (f : Θ → Z → ℝ) (q : Z → ℝ) (θ : Θ) : ℝ :=
  ∑ z, q z * Real.log (f θ z / q z)

/-- The ELBO is a lower bound: for every `q` and `θ`, `F(q, θ) ≤ ℓ(θ)`, with equality if and
only if `q = f(· | x; θ)`.

In Lean: for a mass function `q` with `q(z) > 0` for all `z`, and `f(x, z; θ) > 0`.

Partial: The mass functions `q` with `q(z) = 0` for some `z` are left out. -/
@[book "prop:gmm-elbo"]
theorem gmm_elbo_book (f : Θ → Z → ℝ) (hf : ∀ θ z, 0 < f θ z) (q : Z → ℝ)
    (hq : ∀ z, 0 < q z) (hq1 : ∑ z, q z = 1) (θ : Θ) :
    gmmElboBook f q θ ≤ gmmEllBook f θ ∧
      (gmmElboBook f q θ = gmmEllBook f θ ↔ q = gmmPostBook f θ) := by
  have hm := gmm_marg_pos f hf θ
  have hF : gmmElboBook f q θ =
      gmmEllBook f θ + ∑ z, q z * Real.log (gmmPostBook f θ z / q z) := by
    have h : ∀ z, Real.log (f θ z / q z) =
        gmmEllBook f θ + Real.log (gmmPostBook f θ z / q z) := by
      intro z
      have hqz := (hq z).ne'
      have hmz := hm.ne'
      rw [gmmEllBook, ← Real.log_mul hm.ne' (div_pos (gmm_post_pos f hf θ z) (hq z)).ne',
        gmmPostBook]
      congr 1
      field_simp
    simp_rw [gmmElboBook, h, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hq1, one_mul]
  have hG := gmm_gibbs q (gmmPostBook f θ) hq (gmm_post_pos f hf θ)
  rw [gmm_post_sum f hf θ, hq1, sub_self] at hG
  refine ⟨by linarith [hG.1], fun h => hG.2 (by linarith), fun h => ?_⟩
  have hone : ∀ z, gmmPostBook f θ z / gmmPostBook f θ z = 1 := fun z =>
    div_self (gmm_post_pos f hf θ z).ne'
  rw [hF, h]
  simp [hone]

/-- EM is coordinate ascent on the ELBO:
1. For fixed `θ`, the largest value of `F(q, θ)` over `q` is `ℓ(θ)`, at `q = f(· | x; θ)`.
2. For `q_t = f(· | x; θ_t)`, `F(q_t, θ) = Q(θ | θ_t) + c_t`, where `c_t` does not depend on `θ`.
3. So the E step maximizes `F` over `q` with `θ = θ_t`, the M step maximizes `F` over `θ` with
`q = q_t`, and `ℓ(θ_{t+1}) ≥ F(q_t, θ_{t+1}) ≥ F(q_t, θ_t) = ℓ(θ_t)`.

In Lean: `q` runs over the positive mass functions on `Z`, and part 3 is stated for a run of EM.
The E step part of part 3 is part 1 at `θ_t`.

Partial: In part 1, the mass functions `q` with `q(z) = 0` for some `z` are left out. -/
@[book "prop:gmm-coordinate-ascent"]
theorem gmm_coordinate_ascent_book (f : Θ → Z → ℝ) (hf : ∀ θ z, 0 < f θ z) :
    (∀ θ, (∀ q : Z → ℝ, (∀ z, 0 < q z) → ∑ z, q z = 1 → gmmElboBook f q θ ≤ gmmEllBook f θ) ∧
        gmmElboBook f (gmmPostBook f θ) θ = gmmEllBook f θ) ∧
      (∀ θ', ∃ c, ∀ θ, gmmElboBook f (gmmPostBook f θ') θ = gmmQBook f θ θ' + c) ∧
      ∀ θs : ℕ → Θ, GmmIsEmRunBook f θs → ∀ t,
        (∀ θ, gmmElboBook f (gmmPostBook f (θs t)) θ ≤
          gmmElboBook f (gmmPostBook f (θs t)) (θs (t + 1))) ∧
        gmmElboBook f (gmmPostBook f (θs t)) (θs (t + 1)) ≤ gmmEllBook f (θs (t + 1)) ∧
        gmmElboBook f (gmmPostBook f (θs t)) (θs t) ≤
          gmmElboBook f (gmmPostBook f (θs t)) (θs (t + 1)) ∧
        gmmElboBook f (gmmPostBook f (θs t)) (θs t) = gmmEllBook f (θs t) := by
  have h1 : ∀ θ, gmmElboBook f (gmmPostBook f θ) θ = gmmEllBook f θ := fun θ =>
    ((gmm_elbo_book f hf _ (gmm_post_pos f hf θ) (gmm_post_sum f hf θ) θ).2).mpr rfl
  have h2 : ∀ θ' θ, gmmElboBook f (gmmPostBook f θ') θ = gmmQBook f θ θ' +
      -∑ z, gmmPostBook f θ' z * Real.log (gmmPostBook f θ' z) := by
    intro θ' θ
    rw [gmmElboBook, gmmQBook, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [gmmCompleteLogLikBook, Real.log_div (hf θ z).ne' (gmm_post_pos f hf θ' z).ne', mul_sub]
  refine ⟨fun θ => ⟨fun q hq hq1 => (gmm_elbo_book f hf q hq hq1 θ).1, h1 θ⟩,
    fun θ' => ⟨_, h2 θ'⟩, fun θs hθs t => ?_⟩
  have hM : ∀ θ, gmmElboBook f (gmmPostBook f (θs t)) θ ≤
      gmmElboBook f (gmmPostBook f (θs t)) (θs (t + 1)) := by
    intro θ
    rw [h2, h2]
    linarith [hθs t θ]
  exact ⟨hM, (gmm_elbo_book f hf _ (gmm_post_pos f hf _) (gmm_post_sum f hf _) _).1, hM _, h1 _⟩

end EM

/-! ### The M step of a Gaussian mixture -/

/-- The M step of a Gaussian mixture: let `N_j > 0` for all `j`, and put `π̂_j = N_j / n`,
`μ̂_j = (1/N_j) ∑_i γ_{ij} x_i` and `Σ̂_j = (1/N_j) ∑_i γ_{ij} (x_i - μ̂_j)(x_i - μ̂_j)ᵀ`. If every
`Σ̂_j` is positive definite, then `θ̂` is the unique maximizer of
`Q(θ | θ') = ∑_i ∑_j γ_{ij}(θ') (log π_j + log f(x_i; μ_j, Σ_j))`.

In Lean: the weights. The part `∑_j N_j log π_j` of `Q` that depends on the weights is largest, over
the positive weights, exactly at `π̂_j = N_j / n`, where `n = ∑_j N_j` (since the responsibilities
of each point add to `1`).

Partial: The formulas for the means `μ̂_j` and the covariances `Σ̂_j`, and the maximum over all the
parameters together, are left out. -/
theorem gmm_m_step_book {k : ℕ} (N : Fin k → ℝ) (hN : ∀ j, 0 < N j) (w : Fin k → ℝ)
    (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) :
    ∑ j, N j * Real.log (w j) ≤ ∑ j, N j * Real.log (N j / ∑ l, N l) ∧
      (∑ j, N j * Real.log (w j) = ∑ j, N j * Real.log (N j / ∑ l, N l) →
        w = fun j => N j / ∑ l, N l) := by
  have hne : Nonempty (Fin k) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  set n := ∑ l, N l with hn_def
  have hn : 0 < n := Finset.sum_pos (fun j _ => hN j) univ_nonempty
  have hp : ∀ j, 0 < N j / n := fun j => div_pos (hN j) hn
  have hp1 : ∑ j, N j / n = 1 := by rw [← Finset.sum_div, div_self hn.ne']
  have hdiff : ∑ j, N j * Real.log (w j) - ∑ j, N j * Real.log (N j / n) =
      n * ∑ j, N j / n * Real.log (w j / (N j / n)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : n * (N j / n) = N j := by
      field_simp
    rw [Real.log_div (hw j).ne' (hp j).ne', ← mul_assoc, e, mul_sub]
  have hG := gmm_gibbs (fun j => N j / n) w hp hw
  rw [hw1, hp1, sub_self] at hG
  refine ⟨?_, fun heq => ?_⟩
  · have := mul_nonpos_of_nonneg_of_nonpos hn.le hG.1
    linarith
  · have h0 : n * ∑ j, N j / n * Real.log (w j / (N j / n)) = 0 := by linarith
    exact (hG.2 ((mul_eq_zero.mp h0).resolve_left hn.ne')).symm

/-! ### Soft and hard clusters -/

section Hard

variable {E : Type*} [NormedAddCommGroup E]

/-- The responsibilities
`γ_j = exp(-‖x - μ_j‖² / (2σ²)) / ∑_l exp(-‖x - μ_l‖² / (2σ²))` of the mixture with the equal
weights `1/k` and the covariances `σ² I`. -/
noncomputable def gmmSphericalRespBook {k : ℕ} (x : E) (μ : Fin k → E) (σ : ℝ) (j : Fin k) :
    ℝ :=
  Real.exp (-‖x - μ j‖ ^ 2 / (2 * σ ^ 2)) / ∑ l, Real.exp (-‖x - μ l‖ ^ 2 / (2 * σ ^ 2))

/-- The term `exp(-(d_l - d_c)/(2σ²))`, with `d_l = ‖x - μ_l‖²`. -/
noncomputable def gmmGapExpBook {k : ℕ} (x : E) (μ : Fin k → E) (c l : Fin k) (σ : ℝ) : ℝ :=
  Real.exp (-(‖x - μ l‖ ^ 2 - ‖x - μ c‖ ^ 2) / (2 * σ ^ 2))

/-- Lloyd's algorithm is the limit of EM:
1. Let `x_i` have a unique nearest centre `μ_c` in `M`. Then `γ_{ij} → [j = c]` as `σ → 0`.
2. Let `M^0` be a start, and let `M^{t+1} = L(M^t)` be the run of Lloyd's algorithm. Assume that
for `t < T`, each point has a unique nearest centre in `M^t` and no cluster is empty. Let
`M_σ^0 = M^0` and `M_σ^{t+1} = E_σ(M_σ^t)`. Then `M_σ^t → M^t` as `σ → 0`, for each `t ≤ T`.

In Lean: part 1, for a point `x` and centres `μ` in a normed group, as `σ → 0+`.

Partial: Part 2, that the run of EM tends to the run of Lloyd's algorithm as `σ → 0`, is left
out. -/
theorem gmm_hard_limit_book {k : ℕ} (x : E) (μ : Fin k → E) (c : Fin k)
    (hc : ∀ l, l ≠ c → ‖x - μ c‖ < ‖x - μ l‖) (j : Fin k) :
    Tendsto (fun σ => gmmSphericalRespBook x μ σ j) (𝓝[>] 0)
      (𝓝 (if j = c then 1 else 0)) := by
  have hsplit : ∀ l σ, Real.exp (-‖x - μ l‖ ^ 2 / (2 * σ ^ 2)) =
      Real.exp (-‖x - μ c‖ ^ 2 / (2 * σ ^ 2)) * gmmGapExpBook x μ c l σ := by
    intro l σ
    rw [gmmGapExpBook, ← Real.exp_add]
    congr 1
    ring
  have hγ : (fun σ => gmmSphericalRespBook x μ σ j) =
      fun σ => gmmGapExpBook x μ c j σ / ∑ l, gmmGapExpBook x μ c l σ := by
    funext σ
    have hs : ∑ l, Real.exp (-‖x - μ l‖ ^ 2 / (2 * σ ^ 2)) =
        Real.exp (-‖x - μ c‖ ^ 2 / (2 * σ ^ 2)) * ∑ l, gmmGapExpBook x μ c l σ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => hsplit l σ
    rw [gmmSphericalRespBook, hs, hsplit j σ]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  have hsq : Tendsto (fun σ : ℝ => σ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun σ : ℝ => σ ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) :=
        (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ using
      Set.mem_Ioi.mpr (pow_pos (Set.mem_Ioi.mp hσ) 2)
  have hinf : Tendsto (fun σ : ℝ => (σ ^ 2)⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.comp hsq
  have hg : ∀ l, Tendsto (fun σ => gmmGapExpBook x μ c l σ) (𝓝[>] 0)
      (𝓝 (if l = c then 1 else 0)) := by
    intro l
    by_cases hl : l = c
    · subst hl
      simp [gmmGapExpBook]
    · simp only [hl, ↓reduceIte]
      have hd := hc l hl
      have hpos : 0 < (‖x - μ l‖ ^ 2 - ‖x - μ c‖ ^ 2) / 2 := by
        have := norm_nonneg (x - μ c)
        nlinarith
      have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hinf.const_mul_atTop hpos)
      refine h2.congr fun σ => ?_
      simp only [Function.comp_apply, gmmGapExpBook]
      congr 1
      ring
  have hsum : Tendsto (fun σ => ∑ l, gmmGapExpBook x μ c l σ) (𝓝[>] 0) (𝓝 1) := by
    have h := tendsto_finsetSum univ fun l _ => hg l
    simpa using h
  rw [hγ]
  have h := (hg j).div hsum one_ne_zero
  rw [div_one] at h
  exact h

end Hard

end Math3.C5
