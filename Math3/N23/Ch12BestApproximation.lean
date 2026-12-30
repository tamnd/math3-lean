/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Basic.Real.Sign
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.TietzeExtension
import Math3.Core

/-!
# N23 Chapter 12: Best uniform approximation

The statements of Chapter 12 of N23 Special Functions, Asymptotics and Approximation that have a
Lean form: the existence of best approximations, Haar spaces and Haar's theorem, Kolmogorov's
criterion and the finite certificate, the weights with alternate signs, the lower bound of de la
Vallée Poussin, the alternation theorem, strong uniqueness, the leveled error and the duality
theorem.

`K` is a compact Hausdorff space, `C(K, ℝ)` has the maximum norm, and `V` is a linear subspace of
`C(K, ℝ)`. The book takes a compact metric space `K`.
-/

namespace Math3.N23

open Set Filter Topology Module
open scoped Matrix

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-! ## Best approximations -/

/-- `p` is a *best approximation* of `f` in `V`: `p ∈ V` and `‖f - p‖` is the distance from `f` to
`V`. -/
def IsBestApprox (V : Submodule ℝ C(K, ℝ)) (f p : C(K, ℝ)) : Prop :=
  p ∈ V ∧ ‖f - p‖ = Metric.infDist f V

/-- The distance is at most the error of each function of the space. -/
theorem infDist_le_norm_sub {V : Submodule ℝ C(K, ℝ)} (f : C(K, ℝ)) {u : C(K, ℝ)} (hu : u ∈ V) :
    Metric.infDist f V ≤ ‖f - u‖ := by
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hu

/-- A lower bound for all errors is a lower bound for the distance. -/
theorem le_infDist_of_forall {V : Submodule ℝ C(K, ℝ)} {f : C(K, ℝ)} {d : ℝ}
    (h : ∀ u ∈ V, d ≤ ‖f - u‖) : d ≤ Metric.infDist f V := by
  refine (Metric.le_infDist ⟨0, V.zero_mem⟩).2 fun {u} hu => ?_
  rw [dist_eq_norm]
  exact h u hu

/-- A function is a best approximation if and only if no function of the space has a smaller
error. -/
theorem isBestApprox_iff {V : Submodule ℝ C(K, ℝ)} {f p : C(K, ℝ)} (hp : p ∈ V) :
    IsBestApprox V f p ↔ ∀ u ∈ V, ‖f - p‖ ≤ ‖f - u‖ :=
  ⟨fun h _ hu => h.2.le.trans (infDist_le_norm_sub f hu),
    fun h => ⟨hp, le_antisymm (le_infDist_of_forall h) (infDist_le_norm_sub f hp)⟩⟩

/-- **Existence.** Let `V` be a linear subspace of `C(K)` of finite dimension. Each `f ∈ C(K)` has
a best approximation in `V`. -/
@[book "prop:chba-existence"]
theorem exists_isBestApprox (V : Submodule ℝ C(K, ℝ)) [FiniteDimensional ℝ V] (f : C(K, ℝ)) :
    ∃ p, IsBestApprox V f p := by
  have hc : IsCompact (Metric.closedBall (0 : V) (2 * ‖f‖)) := isCompact_closedBall _ _
  have hcont : Continuous fun v : V => ‖f - v‖ := by fun_prop
  have hz : (0 : V) ∈ Metric.closedBall (0 : V) (2 * ‖f‖) :=
    Metric.mem_closedBall_self (by positivity)
  obtain ⟨p, -, hp⟩ := hc.exists_isMinOn ⟨0, hz⟩ hcont.continuousOn
  have hmin (v : V) (hv : v ∈ Metric.closedBall (0 : V) (2 * ‖f‖)) :
      ‖f - (p : C(K, ℝ))‖ ≤ ‖f - (v : C(K, ℝ))‖ := isMinOn_iff.1 hp v hv
  refine ⟨p, (isBestApprox_iff p.2).2 fun u hu => ?_⟩
  by_cases h : ‖u‖ ≤ 2 * ‖f‖
  · exact hmin ⟨u, hu⟩ (mem_closedBall_zero_iff.2 h)
  · have h0 : ‖f - (p : C(K, ℝ))‖ ≤ ‖f‖ := by
      have := hmin 0 hz
      rwa [Submodule.coe_zero, sub_zero] at this
    have h1 : ‖u‖ ≤ ‖f - u‖ + ‖f‖ := by
      rw [norm_sub_rev]
      exact norm_le_norm_sub_add u f
    linarith

/-! ## Haar spaces -/

/-- Let `V ⊆ C(K)` be a linear space of dimension `n ≥ 1`, and let `K` have at least `n` points.
`V` is a *Haar space* if each `v ∈ V` with `v ≠ 0` has at most `n - 1` zeros in `K`. -/
@[book "def:chba-haar-space"]
structure IsHaarSpace (V : Submodule ℝ C(K, ℝ)) (n : ℕ) : Prop where
  /-- The dimension is at least 1. -/
  one_le : 1 ≤ n
  /-- The dimension of the space is `n`. -/
  finrank_eq : finrank ℝ V = n
  /-- There are at least `n` points. -/
  le_encard : (n : ℕ∞) ≤ (univ : Set K).encard
  /-- A nonzero function has at most `n - 1` zeros. -/
  encard_zeros_le : ∀ v ∈ V, v ≠ 0 → {x | v x = 0}.encard ≤ ((n - 1 : ℕ) : ℕ∞)

namespace IsHaarSpace

variable {V : Submodule ℝ C(K, ℝ)} {n : ℕ}

omit [CompactSpace K] in
theorem finiteDimensional (hV : IsHaarSpace V n) : FiniteDimensional ℝ V :=
  finite_of_finrank_pos (hV.finrank_eq ▸ hV.one_le)

omit [CompactSpace K] in
/-- A function of a Haar space of dimension `n` with `n` different zeros is 0. -/
theorem eq_zero (hV : IsHaarSpace V n) {v : C(K, ℝ)} (hv : v ∈ V) {ι : Type*} {t : Finset ι}
    {x : ι → K} (hx : InjOn x t) (ht : n ≤ t.card) (h0 : ∀ i ∈ t, v (x i) = 0) : v = 0 := by
  classical
  by_contra hne
  have h1 := hV.encard_zeros_le v hv hne
  have h2 : ((t.image x : Finset K) : Set K).encard ≤ {x | v x = 0}.encard :=
    encard_le_encard fun y hy => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact h0 i hi
  rw [encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hx] at h2
  have h3 : t.card ≤ n - 1 := by exact_mod_cast h2.trans h1
  have := hV.one_le
  lia

omit [CompactSpace K] in
/-- Interpolation at the points of a finite set. -/
theorem exists_interp_finset (hV : IsHaarSpace V n) (s : Finset K) (hs : s.card ≤ n) (y : K → ℝ) :
    ∃ v ∈ V, ∀ x ∈ s, v x = y x := by
  classical
  have := hV.finiteDimensional
  obtain ⟨r, hsr, -, hr⟩ := exists_superset_subset_encard_eq (subset_univ (s : Set K))
    (k := (n : ℕ∞)) (by rw [encard_coe_eq_coe_finsetCard]; exact_mod_cast hs) hV.le_encard
  have hfin : r.Finite := finite_of_encard_eq_coe hr
  lift r to Finset K using hfin
  rw [encard_coe_eq_coe_finsetCard] at hr
  have hr' : r.card = n := by exact_mod_cast hr
  let L : V →ₗ[ℝ] (r → ℝ) :=
    { toFun := fun v x => (v : C(K, ℝ)) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => Subtype.ext ?_
    refine hV.eq_zero v.2 (t := r) (x := id) (injOn_id _) hr'.ge fun x hx => ?_
    exact congrFun hv ⟨x, hx⟩
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hV.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_coe, hr'])).1 hinj
  obtain ⟨v, hv⟩ := hsurj fun x => y x
  exact ⟨v, v.2, fun x hx => congrFun hv ⟨x, by exact_mod_cast hsr hx⟩⟩

omit [CompactSpace K] in
/-- Interpolation at a finite family of different points. -/
theorem exists_interp (hV : IsHaarSpace V n) {ι : Type*} (t : Finset ι) {x : ι → K}
    (hx : InjOn x t) (ht : t.card ≤ n) (y : ι → ℝ) : ∃ v ∈ V, ∀ i ∈ t, v (x i) = y i := by
  classical
  have key (z : K) : ∃ a : ℝ, ∀ i ∈ t, x i = z → y i = a := by
    by_cases h : ∃ i ∈ t, x i = z
    · obtain ⟨i, hi, rfl⟩ := h
      exact ⟨y i, fun j hj hji => by rw [hx hj hi hji]⟩
    · exact ⟨0, fun i hi hiz => (h ⟨i, hi, hiz⟩).elim⟩
  choose Y hY using key
  obtain ⟨v, hv, hvY⟩ := hV.exists_interp_finset (t.image x) (Finset.card_image_le.trans ht) Y
  exact ⟨v, hv, fun i hi => (hvY _ (Finset.mem_image_of_mem x hi)).trans (hY _ i hi rfl).symm⟩

omit [CompactSpace K] in
/-- **Interpolation.** Let `V` be a Haar space of dimension `n` on `K`. Let `x_1, …, x_k` be
`k ≤ n` different points of `K`, and let `y_1, …, y_k` be real numbers. Then there is a `v ∈ V`
with `v(x_i) = y_i` for all `i`. For `k = n` there is exactly one. -/
@[book "lem:chba-interpolation"]
theorem interpolation (hV : IsHaarSpace V n) {k : ℕ} (hk : k ≤ n) {x : Fin k → K}
    (hx : Function.Injective x) (y : Fin k → ℝ) :
    (∃ v ∈ V, ∀ i, v (x i) = y i) ∧ (k = n → ∃! v, v ∈ V ∧ ∀ i, v (x i) = y i) := by
  obtain ⟨v, hv, hvy⟩ := hV.exists_interp Finset.univ hx.injOn (by simpa using hk) y
  refine ⟨⟨v, hv, fun i => hvy i (Finset.mem_univ i)⟩, fun hkn => ⟨v,
    ⟨hv, fun i => hvy i (Finset.mem_univ i)⟩, fun u ⟨hu, huy⟩ => sub_eq_zero.1 ?_⟩⟩
  refine hV.eq_zero (V.sub_mem hu hv) (t := Finset.univ) hx.injOn (by simp [hkn]) fun i _ => ?_
  simp [huy i, hvy i (Finset.mem_univ i)]

end IsHaarSpace

/-- **A step down.** Let `e ∈ C(K)` with `‖e‖ = d > 0`, and let `E = {x : |e(x)| = d}`. If
`v ∈ C(K)` and `e(x) v(x) > 0` for all `x ∈ E`, then `‖e - tv‖ < d` for all small `t > 0`. -/
@[book "lem:chba-descent"]
theorem descent {e v : C(K, ℝ)} {d : ℝ} (hd : 0 < d) (he : ‖e‖ = d)
    (hv : ∀ x, |e x| = d → 0 < e x * v x) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖e - t • v‖ < d := by
  have key : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set K), 0 < t → |e x - t * v x| < d := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have hle : |e x| ≤ d := he ▸ e.norm_coe_le_norm x
    rcases hle.lt_or_eq with h | h
    · have hc : ContinuousAt (fun z : ℝ × K => |e z.2 - z.1 * v z.2|) (0, x) := by fun_prop
      have := hc.eventually_lt_const (u := d) (by simpa using h)
      exact this.mono fun z hz _ => hz
    · have hc : ContinuousAt (fun z : ℝ × K => 2 * (e z.2 * v z.2) - z.1 * v z.2 ^ 2) (0, x) := by
        fun_prop
      have := hc.eventually_const_lt (u := 0) (by simpa using hv x h)
      refine this.mono fun z hz ht => ?_
      have hz2 : |e z.2| ≤ d := he ▸ e.norm_coe_le_norm z.2
      have h1 : (e z.2) ^ 2 ≤ d ^ 2 := sq_le_sq.2 (hz2.trans (le_abs_self d))
      refine abs_lt_of_sq_lt_sq ?_ hd.le
      nlinarith [mul_pos ht hz]
  filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht h0
  exact (ContinuousMap.norm_lt_iff _ hd).2 fun x => ht x (mem_univ x) h0

/-- If a function of `V` has the sign of the error at all extreme points of the error, then the
approximation is not best. -/
theorem not_isBestApprox_of_sign {V : Submodule ℝ C(K, ℝ)} {f p q : C(K, ℝ)} (hq : q ∈ V)
    (hd : 0 < ‖f - p‖) (h : ∀ x, |(f - p) x| = ‖f - p‖ → 0 < (f - p) x * q x) :
    ¬ IsBestApprox V f p := by
  intro hp
  obtain ⟨t, ht⟩ := (descent hd rfl h).exists
  have h1 := (isBestApprox_iff hp.1).1 hp (p + t • q) (V.add_mem hp.1 (V.smul_mem t hq))
  rw [← sub_sub] at h1
  exact absurd ht (not_lt.2 h1)

/-- The error of a best approximation is positive if the function is not in the space. -/
theorem norm_sub_pos {V : Submodule ℝ C(K, ℝ)} {f p : C(K, ℝ)} (hf : f ∉ V) (hp : p ∈ V) :
    0 < ‖f - p‖ :=
  norm_pos_iff.2 fun h => hf (sub_eq_zero.1 h ▸ hp)

/-- The first half of Haar's theorem: in a Haar space there is at most one best approximation. -/
theorem IsHaarSpace.isBestApprox_unique {V : Submodule ℝ C(K, ℝ)} {n : ℕ} (hV : IsHaarSpace V n)
    {f p q : C(K, ℝ)} (hp : IsBestApprox V f p) (hq : IsBestApprox V f q) : p = q := by
  classical
  rcases (Metric.infDist_nonneg (x := f) (s := (V : Set C(K, ℝ)))).eq_or_lt with h0 | hd
  · have h1 : f - p = 0 := norm_eq_zero.1 (hp.2.trans h0.symm)
    have h2 : f - q = 0 := norm_eq_zero.1 (hq.2.trans h0.symm)
    rw [← sub_eq_zero.1 h1, ← sub_eq_zero.1 h2]
  set d := Metric.infDist f V with hdd
  set m : C(K, ℝ) := (1 / 2 : ℝ) • (p + q) with hm
  have hmV : m ∈ V := V.smul_mem _ (V.add_mem hp.1 hq.1)
  have hpx (x : K) : |f x - p x| ≤ d := ((f - p).norm_coe_le_norm x).trans_eq hp.2
  have hqx (x : K) : |f x - q x| ≤ d := ((f - q).norm_coe_le_norm x).trans_eq hq.2
  have hmx (x : K) : (f - m) x = ((f x - p x) + (f x - q x)) / 2 := by
    simp only [hm, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.add_apply,
      smul_eq_mul]
    ring
  have hmd : ‖f - m‖ = d := by
    refine le_antisymm ((ContinuousMap.norm_le _ hd.le).2 fun x => ?_) (infDist_le_norm_sub f hmV)
    rw [hmx, Real.norm_eq_abs, abs_le]
    have h1 := abs_le.1 (hpx x)
    have h2 := abs_le.1 (hqx x)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hmb : IsBestApprox V f m := ⟨hmV, hmd⟩
  have hE (x : K) (hx : |(f - m) x| = d) : (p - q) x = 0 := by
    have h1 := abs_le.1 (hpx x)
    have h2 := abs_le.1 (hqx x)
    rw [hmx] at hx
    rw [ContinuousMap.sub_apply]
    rcases abs_cases (((f x - p x) + (f x - q x)) / 2) with h | h <;>
      linarith [h1.1, h1.2, h2.1, h2.2, h.1]
  by_contra hne
  have hz := hV.encard_zeros_le (p - q) (V.sub_mem hp.1 hq.1) (sub_ne_zero.2 hne)
  have hEz : {x | |(f - m) x| = d} ⊆ {x | (p - q) x = 0} := fun x hx => hE x hx
  have hfin : {x | |(f - m) x| = d}.Finite :=
    (finite_of_encard_le_coe hz).subset hEz
  have hcard : hfin.toFinset.card ≤ n := by
    have h1 := (encard_le_encard hEz).trans hz
    rw [← hfin.coe_toFinset, encard_coe_eq_coe_finsetCard] at h1
    have : hfin.toFinset.card ≤ n - 1 := by exact_mod_cast h1
    lia
  obtain ⟨v, hv, hve⟩ := hV.exists_interp_finset hfin.toFinset hcard fun x => (f - m) x
  refine not_isBestApprox_of_sign hv (hmd ▸ hd) (fun x hx => ?_) hmb
  rw [hmd] at hx
  rw [hve x (hfin.mem_toFinset.2 hx)]
  refine mul_self_pos.2 fun h => ?_
  rw [h, abs_zero] at hx
  exact hd.ne hx

omit [CompactSpace K] in
/-- A linear relation between the values at `n` common zeros of a nonzero function. -/
theorem exists_relation {V : Submodule ℝ C(K, ℝ)} [FiniteDimensional ℝ V] {s : Finset K}
    (hs : finrank ℝ V ≤ s.card) {v : C(K, ℝ)} (hv : v ∈ V) (hv0 : v ≠ 0)
    (hz : ∀ x ∈ s, v x = 0) :
    ∃ c : K → ℝ, (∃ x ∈ s, c x ≠ 0) ∧ ∀ u ∈ V, ∑ x ∈ s, c x * u x = 0 := by
  classical
  let L : V →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun v x => (v : C(K, ℝ)) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker L ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).2 ⟨⟨v, hv⟩, ?_, fun h => hv0 (congrArg Subtype.val h)⟩
    exact LinearMap.mem_ker.2 (funext fun x => hz x x.2)
  have hlt : LinearMap.range L < ⊤ := by
    refine Submodule.lt_top_of_finrank_lt_finrank ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : 0 < finrank ℝ (LinearMap.ker L) := finrank_pos_iff.2
      (Submodule.nontrivial_iff_ne_bot.2 hker)
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe]
    lia
  obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  refine ⟨fun x => if h : x ∈ s then g (Pi.single ⟨x, h⟩ 1) else 0, ?_, fun u hu => ?_⟩
  · by_contra! hcon
    refine hg0 (LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_)
    simpa using hcon x x.2
  · have h1 : g (L ⟨u, hu⟩) = 0 := hg (LinearMap.mem_range_self L ⟨u, hu⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h1
    rw [← Finset.sum_coe_sort, ← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : (Pi.single x 1 : s → ℝ) = fun j => if x = j then 1 else 0 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    simp only [x.2, dite_true, Subtype.coe_eta, h2, smul_eq_mul]
    exact mul_comm _ _

/-- **Haar's theorem.** Let `V ⊆ C(K)` be a linear space of dimension `n ≥ 1`, and let `K` have at
least `n` points. Then `V` is a Haar space if and only if every `f ∈ C(K)` has exactly one best
approximation in `V`. -/
@[book "thm:chba-haar"]
theorem haar [T2Space K] {V : Submodule ℝ C(K, ℝ)} {n : ℕ} (hn : 1 ≤ n) (hVn : finrank ℝ V = n)
    (hK : (n : ℕ∞) ≤ (univ : Set K).encard) :
    IsHaarSpace V n ↔ ∀ f : C(K, ℝ), ∃! p, IsBestApprox V f p := by
  classical
  have hfd : FiniteDimensional ℝ V := finite_of_finrank_pos (hVn ▸ hn)
  constructor
  · intro hV f
    obtain ⟨p, hp⟩ := exists_isBestApprox V f
    exact ⟨p, hp, fun q hq => hV.isBestApprox_unique hq hp⟩
  · intro huniq
    refine ⟨hn, hVn, hK, fun v hv hv0 => ?_⟩
    by_contra! hlt
    -- `n` zeros of `v`
    have hle : (n : ℕ∞) ≤ {x | v x = 0}.encard := by
      have := Order.add_one_le_of_lt hlt
      have h2 : ((n - 1 : ℕ) : ℕ∞) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
      rwa [h2] at this
    obtain ⟨r, hrz, hr⟩ := exists_subset_encard_eq hle
    lift r to Finset K using finite_of_encard_eq_coe hr
    rw [encard_coe_eq_coe_finsetCard] at hr
    have hr' : r.card = n := by exact_mod_cast hr
    obtain ⟨c, ⟨x0, hx0, hcx0⟩, hc⟩ :=
      exists_relation (s := r) (hVn.trans hr'.symm).le hv hv0 fun x hx => hrz hx
    -- the multiple of `v` with norm 1
    set w : C(K, ℝ) := ‖v‖⁻¹ • v with hw
    have hwV : w ∈ V := V.smul_mem _ hv
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
    have hwn : ‖w‖ = 1 := by rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
    have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hwn ▸ one_ne_zero)
    have hwz (x : K) (hx : x ∈ r) : w x = 0 := by
      have : v x = 0 := hrz hx
      simp [hw, this]
    have hw1 (x : K) : |w x| ≤ 1 := hwn ▸ w.norm_coe_le_norm x
    -- a function with the signs of `c`
    obtain ⟨g₀, hg₀⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) r.finite_toSet.isClosed
      ⟨fun x => Real.sign (c x), continuous_of_discreteTopology⟩
    have hg₀x (x : K) (hx : x ∈ r) : g₀ x = Real.sign (c x) := congrArg (fun F => F ⟨x, hx⟩) hg₀
    set g : C(K, ℝ) := ⟨fun x => max (-1) (min 1 (g₀ x)), by fun_prop⟩ with hg
    have hg1 (x : K) : |g x| ≤ 1 := by
      have h1 : (-1 : ℝ) ≤ max (-1) (min 1 (g₀ x)) := le_max_left _ _
      have h2 : max (-1) (min 1 (g₀ x)) ≤ (1 : ℝ) := max_le (by norm_num) (min_le_left _ _)
      exact abs_le.2 ⟨h1, h2⟩
    have hgx (x : K) (hx : x ∈ r) : g x = Real.sign (c x) := by
      change max (-1) (min 1 (g₀ x)) = _
      rw [hg₀x x hx]
      rcases Real.sign_apply_eq (c x) with h | h | h <;> rw [h] <;> norm_num
    set f : C(K, ℝ) := ⟨fun x => g x * (1 - |w x|), by fun_prop⟩ with hf
    have hfx (x : K) (hx : x ∈ r) : f x = Real.sign (c x) := by
      change g x * (1 - |w x|) = _
      rw [hgx x hx, hwz x hx, abs_zero, sub_zero, mul_one]
    have hlow (u : C(K, ℝ)) (hu : u ∈ V) : 1 ≤ ‖f - u‖ := by
      by_contra! h1
      have hpos (x : K) (hx : x ∈ r) : 0 ≤ c x * u x ∧ (c x ≠ 0 → 0 < c x * u x) := by
        have h2 : |f x - u x| < 1 := ((f - u).norm_coe_le_norm x).trans_lt h1
        rw [hfx x hx, abs_lt] at h2
        rcases lt_trichotomy (c x) 0 with h | h | h
        · rw [Real.sign_of_neg h] at h2
          have : 0 < c x * u x := mul_pos_of_neg_of_neg h (by linarith [h2.1])
          exact ⟨this.le, fun _ => this⟩
        · simp [h]
        · rw [Real.sign_of_pos h] at h2
          have : 0 < c x * u x := mul_pos h (by linarith [h2.2])
          exact ⟨this.le, fun _ => this⟩
      have := Finset.sum_pos' (fun x hx => (hpos x hx).1) ⟨x0, hx0, (hpos x0 hx0).2 hcx0⟩
      exact this.ne' (hc u hu)
    have hup (l : ℝ) (hl : |l| ≤ 1) : ‖f - l • w‖ ≤ 1 := by
      refine (ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_
      change |g x * (1 - |w x|) - l * w x| ≤ 1
      have h1 : |g x * (1 - |w x|)| ≤ 1 - |w x| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hw1 x))]
        exact mul_le_of_le_one_left (sub_nonneg.2 (hw1 x)) (hg1 x)
      have h2 : |l * w x| ≤ |w x| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hl
      linarith [abs_sub (g x * (1 - |w x|)) (l * w x)]
    have hbest (l : ℝ) (hl : |l| ≤ 1) : IsBestApprox V f (l • w) :=
      (isBestApprox_iff (V.smul_mem _ hwV)).2 fun u hu => (hup l hl).trans (hlow u hu)
    have heq := (huniq f).unique (hbest 0 (by simp)) (hbest 1 (by simp))
    rw [zero_smul, one_smul] at heq
    exact hw0 heq.symm

/-! ## Criteria -/

/-- The set of the points where the error is extreme is compact and nonempty. -/
theorem exists_abs_eq_norm [Nonempty K] (e : C(K, ℝ)) : ∃ x, |e x| = ‖e‖ := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (f := fun x => |e x|) (by fun_prop)
  refine ⟨x, le_antisymm (e.norm_coe_le_norm x) ((e.norm_le (abs_nonneg _)).2 fun y => ?_)⟩
  exact hx (mem_univ y)

/-- **Kolmogorov criterion.** Let `V ⊆ C(K)` be a linear space, `f ∈ C(K)` and `p ∈ V`. Let `E` be
the set of the `x ∈ K` with `|f(x) - p(x)| = ‖f - p‖`. Then `p` is a best approximation of `f` in
`V` if and only if the minimum of `(f(x) - p(x)) q(x)` over `x ∈ E` is at most 0 for each `q ∈ V`.
The set `E` is compact and nonempty, so the minimum exists, and it is at most 0 if and only if one
of the products is. -/
@[book "thm:chba-kolmogorov"]
theorem kolmogorov_criterion [Nonempty K] {V : Submodule ℝ C(K, ℝ)} {f p : C(K, ℝ)} (hp : p ∈ V) :
    IsBestApprox V f p ↔
      ∀ q ∈ V, ∃ x, |f x - p x| = ‖f - p‖ ∧ (f x - p x) * q x ≤ 0 := by
  constructor
  · intro h q hq
    rcases (norm_nonneg (f - p)).eq_or_lt with h0 | hd
    · obtain ⟨x, hx⟩ := exists_abs_eq_norm (f - p)
      refine ⟨x, hx, ?_⟩
      have h1 : f x - p x = 0 := abs_eq_zero.1 (hx.trans h0.symm)
      rw [h1, zero_mul]
    · by_contra! hcon
      exact not_isBestApprox_of_sign hq hd (fun x hx => hcon x hx) h
  · intro h
    refine (isBestApprox_iff hp).2 fun u hu => ?_
    obtain ⟨x, hx, hxq⟩ := h (u - p) (V.sub_mem hu hp)
    refine le_trans ?_ ((f - u).norm_coe_le_norm x)
    rw [← hx, Real.norm_eq_abs]
    refine sq_le_sq.1 ?_
    simp only [ContinuousMap.sub_apply] at hxq ⊢
    nlinarith [sq_nonneg (u x - p x)]

/-- The convex hull of a compact set in `ℝ^n` is compact. -/
theorem isCompact_convexHull_pi {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp
  have hc : IsCompact (((univ.pi fun _ : Fin (n + 1) => Icc (0 : ℝ) 1) ∩ {l | ∑ i, l i = 1}) ×ˢ
      (univ.pi fun _ : Fin (n + 1) => S)) :=
    ((isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (by fun_prop) continuous_const)).prod (isCompact_univ_pi fun _ => hS)
  have hcont : Continuous fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin n → ℝ) =>
      ∑ i, z.1 i • z.2 i := by fun_prop
  convert hc.image hcont using 1
  refine Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨ι, _, z, w, hzS, hai, hw0, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ Fintype.card (Fin (n + 1)) := by
      have h1 := AffineIndependent.card_le_finrank_succ hai
      have h2 := Submodule.finrank_le (vectorSpan ℝ (range z))
      rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
      rw [Fintype.card_fin]
      lia
    obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hcard
    have hφ := φ.injective
    refine ⟨(Function.extend φ w 0, Function.extend φ z fun _ => s₀), ⟨⟨fun i _ => ?_, ?_⟩,
      fun i _ => ?_⟩, ?_⟩
    · by_cases h : ∃ j, φ j = i
      · obtain ⟨j, rfl⟩ := h
        change Function.extend φ w 0 (φ j) ∈ Icc 0 1
        rw [hφ.extend_apply, ← hw1]
        exact ⟨(hw0 j).le, Finset.single_le_sum (fun i _ => (hw0 i).le) (Finset.mem_univ j)⟩
      · change Function.extend φ w 0 i ∈ Icc 0 1
        rw [Function.extend_apply' _ _ _ h]
        exact ⟨le_rfl, zero_le_one⟩
    · change ∑ i, Function.extend φ w 0 i = 1
      rw [← hw1]
      refine (Fintype.sum_of_injective φ hφ _ _ (fun i hi => ?_) fun i => ?_).symm
      · exact Function.extend_apply' _ _ _ hi
      · exact (hφ.extend_apply _ _ _).symm
    · by_cases h : ∃ j, φ j = i
      · obtain ⟨j, rfl⟩ := h
        change Function.extend φ z (fun _ => s₀) (φ j) ∈ S
        rw [hφ.extend_apply]
        exact hzS (mem_range_self j)
      · change Function.extend φ z (fun _ => s₀) i ∈ S
        rw [Function.extend_apply' _ _ _ h]
        exact hs₀
    · change ∑ i, Function.extend φ w 0 i • Function.extend φ z (fun _ => s₀) i = x
      rw [← hwz]
      refine (Fintype.sum_of_injective φ hφ _ _ (fun i hi => ?_) fun i => ?_).symm
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, zero_smul]
      · rw [hφ.extend_apply, hφ.extend_apply]
  · rintro _ ⟨⟨l, s⟩, ⟨⟨hl0, hl1⟩, hs⟩, rfl⟩
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => (hl0 i (mem_univ i)).1) hl1
      fun i _ => subset_convexHull ℝ S (hs i (mem_univ i))

/-- **A linear form or a combination.** Let `S ⊂ ℝ^n` be compact and nonempty. Then exactly one of
the following holds. Either there is a `y ∈ ℝ^n` with `y ⬝ s > 0` for all `s ∈ S`, or there are
`k ≤ n + 1` different points `s_1, …, s_k ∈ S` and numbers `λ_i > 0` with `∑ λ_i = 1` and
`∑ λ_i s_i = 0`. -/
@[book "lem:chba-hull"]
theorem hull_alternative {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S) (_hne : S.Nonempty) :
    Xor (∃ y : Fin n → ℝ, ∀ s ∈ S, 0 < y ⬝ᵥ s)
      (∃ k ≤ n + 1, ∃ s : Fin k → Fin n → ℝ, ∃ l : Fin k → ℝ, Function.Injective s ∧
        (∀ i, s i ∈ S) ∧ (∀ i, 0 < l i) ∧ ∑ i, l i = 1 ∧ ∑ i, l i • s i = 0) := by
  have hnot : ¬ ((∃ y : Fin n → ℝ, ∀ s ∈ S, 0 < y ⬝ᵥ s) ∧
      (∃ k ≤ n + 1, ∃ s : Fin k → Fin n → ℝ, ∃ l : Fin k → ℝ, Function.Injective s ∧
        (∀ i, s i ∈ S) ∧ (∀ i, 0 < l i) ∧ ∑ i, l i = 1 ∧ ∑ i, l i • s i = 0)) := by
    rintro ⟨⟨y, hy⟩, k, -, s, l, -, hs, hl, hl1, hls⟩
    have h1 : ∑ i, l i * (y ⬝ᵥ s i) = 0 := by
      have := congrArg (fun u => y ⬝ᵥ u) hls
      simpa [dotProduct_sum, dotProduct_smul] using this
    have hk : (Finset.univ : Finset (Fin k)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h, Finset.sum_empty] at hl1
      exact zero_ne_one hl1
    exact (Finset.sum_pos (fun i _ => mul_pos (hl i) (hy _ (hs i))) hk).ne' h1
  by_cases h0 : (0 : Fin n → ℝ) ∈ convexHull ℝ S
  · have h2 : ∃ k ≤ n + 1, ∃ s : Fin k → Fin n → ℝ, ∃ l : Fin k → ℝ, Function.Injective s ∧
        (∀ i, s i ∈ S) ∧ (∀ i, 0 < l i) ∧ ∑ i, l i = 1 ∧ ∑ i, l i • s i = 0 := by
      obtain ⟨ι, _, z, w, hzS, hai, hw0, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull h0
      have hcard := AffineIndependent.card_le_finrank_succ hai
      have h2 := Submodule.finrank_le (vectorSpan ℝ (range z))
      rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
      let φ := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, by lia, z ∘ φ, w ∘ φ,
        (AffineIndependent.injective hai).comp φ.injective,
        fun i => hzS (mem_range_self _), fun i => hw0 _, ?_, ?_⟩
      · rw [← hw1]
        exact Equiv.sum_comp φ w
      · rw [← hwz]
        exact Equiv.sum_comp φ fun i => w i • z i
    exact Or.inr ⟨h2, fun h1 => hnot ⟨h1, h2⟩⟩
  · have h1 : ∃ y : Fin n → ℝ, ∀ s ∈ S, 0 < y ⬝ᵥ s := by
      obtain ⟨g, u, hg0, hg⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ S)
        (isCompact_convexHull_pi hS).isClosed h0
      rw [map_zero] at hg0
      refine ⟨fun i => g fun j => if i = j then 1 else 0, fun s hs => ?_⟩
      have h1 := hg0.trans (hg s (subset_convexHull ℝ S hs))
      have h2 := LinearMap.pi_apply_eq_sum_univ (g : (Fin n → ℝ) →ₗ[ℝ] ℝ) s
      simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h2
      rw [h2] at h1
      rw [dotProduct_comm]
      exact h1
    exact Or.inl ⟨h1, fun h2 => hnot ⟨h1, h2⟩⟩

/-- A *certificate* for the approximation `p` of `f`: different points `x_i` where the error is
extreme, and numbers `λ_i > 0` with the sum 1 such that
`∑ λ_i sgn(f(x_i) - p(x_i)) v(x_i) = 0` for all `v ∈ V`. -/
structure IsCertificate (V : Submodule ℝ C(K, ℝ)) (f p : C(K, ℝ)) {k : ℕ} (x : Fin k → K)
    (l : Fin k → ℝ) : Prop where
  /-- The points are different. -/
  injective : Function.Injective x
  /-- The error is extreme at the points. -/
  extreme : ∀ i, |f (x i) - p (x i)| = ‖f - p‖
  /-- The numbers are positive. -/
  pos : ∀ i, 0 < l i
  /-- The sum of the numbers is 1. -/
  sum_eq_one : ∑ i, l i = 1
  /-- The weights with the signs of the error vanish on the space. -/
  sum_eq_zero : ∀ v ∈ V, ∑ i, l i * Real.sign (f (x i) - p (x i)) * v (x i) = 0

/-- `sgn(a) a = |a|`. -/
theorem sign_mul_self_eq_abs (a : ℝ) : Real.sign a * a = |a| := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h, neg_one_mul]
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

/-- `|sgn(a)| ≤ 1`. -/
theorem abs_sign_le_one (a : ℝ) : |Real.sign a| ≤ 1 := by
  rcases Real.sign_apply_eq a with h | h | h <;> rw [h] <;> norm_num

/-- `sgn(a) = a / |a|`. -/
theorem sign_eq_div_abs (a : ℝ) : Real.sign a = a / |a| := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h, div_neg, div_self h.ne]
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, div_self h.ne']

theorem IsCertificate.sum_mul_eq {V : Submodule ℝ C(K, ℝ)} {f p : C(K, ℝ)} {k : ℕ} {x : Fin k → K}
    {l : Fin k → ℝ} (h : IsCertificate V f p x l) (hp : p ∈ V) :
    ∑ i, l i * Real.sign (f (x i) - p (x i)) * f (x i) = ‖f - p‖ := by
  have h1 : ∑ i, l i * Real.sign (f (x i) - p (x i)) * (f (x i) - p (x i)) = ‖f - p‖ := by
    calc _ = ∑ i, l i * ‖f - p‖ := Finset.sum_congr rfl fun i _ => by
          rw [mul_assoc, sign_mul_self_eq_abs, h.extreme i]
      _ = ‖f - p‖ := by rw [← Finset.sum_mul, h.sum_eq_one, one_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, h.sum_eq_zero p hp, sub_zero] at h1
  exact h1

/-- A combination of point values with `∑ |c_i| = 1` that vanishes on `V` is at most the
distance. -/
theorem sum_mul_le_infDist {V : Submodule ℝ C(K, ℝ)} (f : C(K, ℝ)) {ι : Type*} [Fintype ι]
    (x : ι → K) (c : ι → ℝ) (hc : ∀ v ∈ V, ∑ i, c i * v (x i) = 0) :
    |∑ i, c i * f (x i)| ≤ (∑ i, |c i|) * Metric.infDist f V := by
  have key (u : C(K, ℝ)) (hu : u ∈ V) : |∑ i, c i * f (x i)| ≤ (∑ i, |c i|) * ‖f - u‖ := by
    have h1 : ∑ i, c i * f (x i) = ∑ i, c i * (f - u) (x i) := by
      simp only [ContinuousMap.sub_apply, mul_sub, Finset.sum_sub_distrib, hc u hu, sub_zero]
    rw [h1, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((f - u).norm_coe_le_norm _) (abs_nonneg _)
  rcases (Finset.sum_nonneg fun i _ => abs_nonneg (c i) : 0 ≤ ∑ i, |c i|).eq_or_lt with h0 | h0
  · have := key 0 V.zero_mem
    rw [← h0, zero_mul] at this ⊢
    exact this
  · rw [← div_le_iff₀' h0]
    exact le_infDist_of_forall fun u hu => (div_le_iff₀' h0).2 (key u hu)

/-- **A finite certificate.** Let `V ⊆ C(K)` be a linear space of dimension `n ≥ 1`, let `f ∈ C(K)`
with `f ∉ V`, and let `p ∈ V`. Let `e = f - p` and `d = ‖e‖`. Then `p` is a best approximation if
and only if there are `k ≤ n + 1` different points `x_1, …, x_k` with `|e(x_i)| = d` and numbers
`λ_i > 0` with `∑ λ_i = 1` and `∑ λ_i sgn e(x_i) v(x_i) = 0` for all `v ∈ V`. If `V` is a Haar
space, then `k = n + 1`. -/
@[book "prop:chba-certificate"]
theorem certificate {V : Submodule ℝ C(K, ℝ)} {n : ℕ} (hn : 1 ≤ n) (hVn : finrank ℝ V = n)
    {f p : C(K, ℝ)} (hf : f ∉ V) (hp : p ∈ V) :
    (IsBestApprox V f p ↔
      ∃ k ≤ n + 1, ∃ (x : Fin k → K) (l : Fin k → ℝ), IsCertificate V f p x l) ∧
    (IsHaarSpace V n → ∀ k ≤ n + 1, ∀ (x : Fin k → K) (l : Fin k → ℝ),
      IsCertificate V f p x l → k = n + 1) := by
  classical
  have hfd : FiniteDimensional ℝ V := finite_of_finrank_pos (hVn ▸ hn)
  have hd : 0 < ‖f - p‖ := norm_sub_pos hf hp
  have hK : Nonempty K := by
    by_contra hK
    rw [not_nonempty_iff] at hK
    exact hd.ne' (norm_eq_zero.2 (ContinuousMap.ext fun x => isEmptyElim x))
  refine ⟨⟨fun hb => ?_, ?_⟩, ?_⟩
  · let b : Basis (Fin n) ℝ V := (finBasis ℝ V).reindex (finCongr hVn)
    let F : K → Fin n → ℝ := fun x j => (f x - p x) * (b j : C(K, ℝ)) x
    have hF : Continuous F := by
      refine continuous_pi fun j => ?_
      fun_prop
    set E : Set K := {x | |f x - p x| = ‖f - p‖} with hE
    have hEc : IsCompact E := (isClosed_eq (by fun_prop) continuous_const).isCompact
    have hEne : E.Nonempty := by
      obtain ⟨x, hx⟩ := exists_abs_eq_norm (f - p)
      exact ⟨x, hx⟩
    rcases hull_alternative (hEc.image hF) (hEne.image F) with ⟨⟨y, hy⟩, -⟩ |
      ⟨⟨k, hk, s, l, hs, hsS, hl, hl1, hls⟩, -⟩
    · exfalso
      refine not_isBestApprox_of_sign (q := ((∑ j, y j • b j : V) : C(K, ℝ))) (Subtype.mem _) hd
        (fun x hx => ?_) hb
      have := hy _ (mem_image_of_mem F (show x ∈ E from hx))
      convert this using 1
      simp only [F, dotProduct, Submodule.coe_sum, Submodule.coe_smul, ContinuousMap.sub_apply,
        ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · choose x hxE hx using hsS
      refine ⟨k, hk, x, l, ⟨fun i j hij => hs ?_, hxE, hl, hl1, fun v hv => ?_⟩⟩
      · rw [← hx i, ← hx j, hij]
      · have h1 (j : Fin n) : ∑ i, l i * ((f (x i) - p (x i)) * (b j : C(K, ℝ)) (x i)) = 0 := by
          have := congrFun hls j
          simpa [← hx, F, Finset.sum_apply] using this
        have h2 : ∑ i, l i * ((f (x i) - p (x i)) * v (x i)) = 0 := by
          have hvb : v = ∑ j, b.repr ⟨v, hv⟩ j • (b j : C(K, ℝ)) := by
            have := congrArg (Subtype.val) (b.sum_repr ⟨v, hv⟩)
            rw [Submodule.coe_sum] at this
            exact this.symm
          rw [hvb]
          simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [← mul_zero (b.repr ⟨v, hv⟩ j), ← h1 j, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        have h3 : ∑ i, l i * Real.sign (f (x i) - p (x i)) * v (x i) =
            ‖f - p‖⁻¹ * ∑ i, l i * ((f (x i) - p (x i)) * v (x i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sign_eq_div_abs, show |f (x i) - p (x i)| = ‖f - p‖ from hxE i]
          ring
        rw [h3, h2, mul_zero]
  · rintro ⟨k, -, x, l, h⟩
    refine ⟨hp, le_antisymm ?_ (infDist_le_norm_sub f hp)⟩
    have h1 := sum_mul_le_infDist f x (fun i => l i * Real.sign (f (x i) - p (x i)))
      h.sum_eq_zero
    rw [h.sum_mul_eq hp, abs_of_nonneg (norm_nonneg _)] at h1
    refine h1.trans (mul_le_of_le_one_left Metric.infDist_nonneg ?_)
    rw [← h.sum_eq_one]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_pos (h.pos i)]
    exact mul_le_of_le_one_right (h.pos i).le (abs_sign_le_one _)
  · intro hV k hk x l h
    by_contra hne
    obtain ⟨v, hv, hvx⟩ := hV.exists_interp Finset.univ h.injective.injOn
      (by rw [Finset.card_fin]; lia) fun i => Real.sign (f (x i) - p (x i))
    have h1 := h.sum_eq_zero v hv
    have h2 : ∑ i, l i * Real.sign (f (x i) - p (x i)) * v (x i) = ∑ i, l i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h0 : f (x i) - p (x i) ≠ 0 := fun h0 => by
        have := h.extreme i
        rw [h0, abs_zero] at this
        exact hd.ne this
      rw [hvx i (Finset.mem_univ i), mul_assoc]
      rcases Real.sign_apply_eq_of_ne_zero _ h0 with h | h <;> rw [h] <;> ring
    rw [h2, h.sum_eq_one] at h1
    exact one_ne_zero h1

/-- **Duality.** Let `V ⊆ C(K)` be a linear space of dimension `n ≥ 1`, and let `f ∈ C(K)` with
`f ∉ V`. Then the distance from `f` to `V` is the maximum of `∑ c_i f(x_i)` over all choices of
`k ≤ n + 1` points `x_i ∈ K` and real numbers `c_i` with `∑ |c_i| = 1` and `∑ c_i v(x_i) = 0` for
all `v ∈ V`. -/
@[book "thm:chba-duality"]
theorem duality {V : Submodule ℝ C(K, ℝ)} {n : ℕ} (hn : 1 ≤ n) (hVn : finrank ℝ V = n)
    {f : C(K, ℝ)} (hf : f ∉ V) :
    IsGreatest {r : ℝ | ∃ k ≤ n + 1, ∃ (x : Fin k → K) (c : Fin k → ℝ), ∑ i, |c i| = 1 ∧
      (∀ v ∈ V, ∑ i, c i * v (x i) = 0) ∧ r = ∑ i, c i * f (x i)} (Metric.infDist f V) := by
  have hfd : FiniteDimensional ℝ V := finite_of_finrank_pos (hVn ▸ hn)
  constructor
  · obtain ⟨p, hp⟩ := exists_isBestApprox V f
    obtain ⟨k, hk, x, l, h⟩ := (certificate hn hVn hf hp.1).1.1 hp
    refine ⟨k, hk, x, fun i => l i * Real.sign (f (x i) - p (x i)), ?_, h.sum_eq_zero, ?_⟩
    · rw [← h.sum_eq_one]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h0 : f (x i) - p (x i) ≠ 0 := fun h0 => by
        have := h.extreme i
        rw [h0, abs_zero] at this
        exact (norm_sub_pos hf hp.1).ne this
      rw [abs_mul, abs_of_pos (h.pos i)]
      rcases Real.sign_apply_eq_of_ne_zero _ h0 with h | h <;> rw [h] <;> simp
    · rw [h.sum_mul_eq hp.1, hp.2]
  · rintro r ⟨k, -, x, c, hc1, hc, rfl⟩
    have h1 := sum_mul_le_infDist f x c hc
    rw [hc1, one_mul] at h1
    exact (le_abs_self _).trans h1

/-! ## Weights with alternate signs -/

/-- The *weights* of the points `x_0, …, x_n` for `V`: the space of the numbers `c_0, …, c_n` with
`∑ c_i v(x_i) = 0` for all `v ∈ V`. -/
def weights (V : Submodule ℝ C(K, ℝ)) {m : ℕ} (x : Fin m → K) : Submodule ℝ (Fin m → ℝ) where
  carrier := {c | ∀ v ∈ V, ∑ i, c i * v (x i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro c c' hc hc' v hv
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hc v hv, hc' v hv, add_zero]
  smul_mem' := by
    intro a c hc v hv
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hc v hv, mul_zero]

omit [CompactSpace K] in
theorem mem_weights {V : Submodule ℝ C(K, ℝ)} {m : ℕ} {x : Fin m → K} {c : Fin m → ℝ} :
    c ∈ weights V x ↔ ∀ v ∈ V, ∑ i, c i * v (x i) = 0 := Iff.rfl

/-- The space `K` with an order that comes from an interval: `γ` is a continuous bijection from the
real interval `I` to `K`. This covers the two cases of the book, the interval `K = [a, b]`
(`isOrdered_Icc`) and the circle, written as `[0, T)` (`isOrdered_addCircle`). -/
structure IsOrdered (I : Set ℝ) (γ : ℝ → K) : Prop where
  /-- `I` is an interval. -/
  ordConnected : I.OrdConnected
  /-- The map is continuous. -/
  continuousOn : ContinuousOn γ I
  /-- Different parameters give different points. -/
  injOn : InjOn γ I
  /-- Each point has a parameter. -/
  surjOn : SurjOn γ I univ

/-- The interval `[a, b]` with its order. -/
theorem isOrdered_Icc {a b : ℝ} (hab : a ≤ b) : IsOrdered (Icc a b) (projIcc a b hab) where
  ordConnected := ordConnected_Icc
  continuousOn := continuous_projIcc.continuousOn
  injOn := (strictMonoOn_projIcc hab).injOn
  surjOn := fun x _ => ⟨x, x.2, projIcc_val hab x⟩

/-- The circle of length `T`, written as `[0, T)`. -/
theorem isOrdered_addCircle {T : ℝ} [hT : Fact (0 < T)] :
    IsOrdered (K := AddCircle T) (Ico 0 T) (fun s => (s : AddCircle T)) where
  ordConnected := ordConnected_Ico
  continuousOn := (AddCircle.continuous_mk' T).continuousOn
  injOn := fun _ hx _ hy h =>
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using hx) (by simpa using hy)).1 h
  surjOn := fun x _ => by
    have := (AddCircle.coe_image_Ico_eq T 0).ge (mem_univ x)
    simpa using this

omit [CompactSpace K] in
/-- **Weights.** Let `V` be a Haar space of dimension `n` on `K`, and let `x_0, …, x_n` be
different points. The real numbers `c_0, …, c_n` with `∑ c_i v(x_i) = 0` for all `v ∈ V` form a
space of dimension 1, and if they are not all 0, then none of them is 0.

Partial: This is the first claim, for each `K`. The signs of the weights on an interval or a circle
are left out here, they are `IsHaarSpace.weights_mul_neg`. -/
@[book "lem:chba-weights"]
theorem IsHaarSpace.finrank_weights {V : Submodule ℝ C(K, ℝ)} {n : ℕ} (hV : IsHaarSpace V n)
    {x : Fin (n + 1) → K} (hx : Function.Injective x) :
    finrank ℝ (weights V x) = 1 ∧ ∀ c ∈ weights V x, c ≠ 0 → ∀ i, c i ≠ 0 := by
  classical
  have key (c : Fin (n + 1) → ℝ) (hc : c ∈ weights V x) (j : Fin (n + 1)) (hj : c j = 0) :
      c = 0 := by
    obtain ⟨v, hv, hvc⟩ := hV.exists_interp (Finset.univ.erase j) hx.injOn (by simp) c
    have h1 : ∑ i, c i * c i = 0 := by
      rw [← hc v hv]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · rw [hij, hj, zero_mul, zero_mul]
      · rw [hvc i (by simp [hij])]
    ext i
    exact mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (c i)).1 h1 i
        (Finset.mem_univ i))
  have hnz (c : Fin (n + 1) → ℝ) (hc : c ∈ weights V x) (h0 : c ≠ 0) (i : Fin (n + 1)) :
      c i ≠ 0 := fun h => h0 (key c hc i h)
  refine ⟨?_, hnz⟩
  -- a nonzero solution from the interpolation at the first `n` points
  have hx' : Function.Injective fun i : Fin n => x i.castSucc :=
    hx.comp (Fin.castSucc_injective n)
  have hbasis (i : Fin n) : ∃ v ∈ V, ∀ j ∈ (Finset.univ : Finset (Fin n)),
      v (x j.castSucc) = if j = i then 1 else 0 :=
    hV.exists_interp Finset.univ hx'.injOn (by simp) _
  choose ℓ hℓV hℓ using hbasis
  have hexp (v : C(K, ℝ)) (hv : v ∈ V) :
      v (x (Fin.last n)) = ∑ i, v (x i.castSucc) * ℓ i (x (Fin.last n)) := by
    have h0 : v - ∑ i, v (x i.castSucc) • ℓ i = 0 := by
      refine hV.eq_zero (V.sub_mem hv (V.sum_mem fun i _ => V.smul_mem _ (hℓV i)))
        (t := Finset.univ) hx'.injOn (by simp) fun j _ => ?_
      simp [ContinuousMap.sum_apply, hℓ _ j (Finset.mem_univ j)]
    have := congrArg (fun u : C(K, ℝ) => u (x (Fin.last n))) (sub_eq_zero.1 h0)
    simpa [ContinuousMap.sum_apply] using this
  let c₀ : Fin (n + 1) → ℝ := Fin.snoc (fun i => ℓ i (x (Fin.last n))) (-1)
  have hc₀ : c₀ ∈ weights V x := fun v hv => by
    rw [Fin.sum_univ_castSucc, hexp v hv]
    simp only [c₀, Fin.snoc_castSucc, Fin.snoc_last, neg_one_mul]
    rw [add_neg_eq_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hc₀0 : c₀ (Fin.last n) = -1 := by simp [c₀]
  refine finrank_eq_one_iff'.2 ⟨⟨c₀, hc₀⟩, fun h => ?_, fun w => ⟨-(w : Fin (n + 1) → ℝ)
    (Fin.last n), ?_⟩⟩
  · have : c₀ (Fin.last n) = 0 := congrFun (congrArg Subtype.val h) (Fin.last n)
    rw [hc₀0] at this
    norm_num at this
  · refine Subtype.ext (sub_eq_zero.1 (key _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hc₀) w.2)
      (Fin.last n) ?_))
    simp [hc₀0]

omit [CompactSpace K] in
/-- **Weights, the signs.** Let `V` be a Haar space of dimension `n` on `K`, where `K` is an
interval or a circle, and let `x_0, …, x_n` be points in order. If the weights `c_0, …, c_n` are
not all 0, then `c_i c_{i+1} < 0` for `0 ≤ i < n`.

Partial: This is the last claim, the signs. The dimension of the space of weights and the claim that
none of them is 0 are left out here, they are `IsHaarSpace.finrank_weights`. -/
@[book "lem:chba-weights"]
theorem IsHaarSpace.weights_mul_neg {V : Submodule ℝ C(K, ℝ)} {n : ℕ} (hV : IsHaarSpace V n)
    {I : Set ℝ} {γ : ℝ → K} (hγ : IsOrdered I γ) {s : Fin (n + 1) → ℝ} (hs : StrictMono s)
    (hsI : ∀ i, s i ∈ I) {c : Fin (n + 1) → ℝ} (hc : c ∈ weights V (γ ∘ s)) (hc0 : c ≠ 0)
    (i : Fin n) : c i.castSucc * c i.succ < 0 := by
  classical
  have hx : Function.Injective (γ ∘ s) := fun i j hij =>
    hs.injective (hγ.injOn (hsI i) (hsI j) hij)
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  obtain ⟨v, hv, hvx⟩ := hV.exists_interp (Finset.univ.erase i.succ) hx.injOn (by simp)
    fun j => if j = i.castSucc then 1 else 0
  have hvi : v (γ (s i.castSucc)) = 1 := by
    simpa using hvx i.castSucc (by simp [hlt.ne])
  have hvj (j : Fin (n + 1)) (h1 : j ≠ i.succ) (h2 : j ≠ i.castSucc) : v (γ (s j)) = 0 := by
    simpa [h2] using hvx j (by simp [h1])
  have hsub : Icc (s i.castSucc) (s i.succ) ⊆ I := hγ.ordConnected.out (hsI _) (hsI _)
  have hpos : 0 < v (γ (s i.succ)) := by
    by_contra! hle
    have hcont : ContinuousOn (fun r => v (γ r)) (Icc (s i.castSucc) (s i.succ)) :=
      v.continuous.comp_continuousOn (hγ.continuousOn.mono hsub)
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' (hs hlt).le hcont
      (show (0 : ℝ) ∈ Icc (v (γ (s i.succ))) (v (γ (s i.castSucc))) from
        ⟨hle, by rw [hvi]; exact zero_le_one⟩)
    have hz1 : s i.castSucc < z := by
      refine hz.1.lt_of_ne fun h => ?_
      rw [← h] at hz0
      exact one_ne_zero (hvi.symm.trans hz0)
    -- the points with `z` in the place of `x_i` and without `x_{i+1}`
    have hzne (j : Fin (n + 1)) (h1 : j ≠ i.succ) (h2 : j ≠ i.castSucc) : s j ≠ z := by
      rcases lt_or_gt_of_ne h2 with h | h
      · exact ((hs h).trans hz1).ne
      · have h3 : i.succ < j := lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.1 h) h1.symm
        exact (hz.2.trans_lt (hs h3)).ne'
    have hv0 : v = 0 := by
      refine hV.eq_zero hv (t := Finset.univ.erase i.succ)
        (x := fun j => γ (if j = i.castSucc then z else s j)) ?_ (by simp) fun j hj => ?_
      · intro j hj k hk hjk
        have hj' : j ≠ i.succ := by simpa using hj
        have hk' : k ≠ i.succ := by simpa using hk
        have hI (j : Fin (n + 1)) : (if j = i.castSucc then z else s j) ∈ I := by
          split_ifs
          · exact hsub hz
          · exact hsI j
        have h := hγ.injOn (hI j) (hI k) hjk
        by_cases h1 : j = i.castSucc <;> by_cases h2 : k = i.castSucc
        · rw [h1, h2]
        · rw [ite_eq_left h1, ite_eq_right h2] at h
          exact (hzne k hk' h2 h.symm).elim
        · rw [ite_eq_right h1, ite_eq_left h2] at h
          exact (hzne j hj' h1 h).elim
        · rw [ite_eq_right h1, ite_eq_right h2] at h
          exact hs.injective h
      · by_cases h1 : j = i.castSucc
        · simpa only [h1, ite_true] using hz0
        · simpa only [h1, ite_false] using hvj j (by simpa using hj) h1
    rw [hv0] at hvi
    exact zero_ne_one hvi
  have hsum := hc v hv
  have h2 : ∑ j, c j * v ((γ ∘ s) j) =
      c i.castSucc * v (γ (s i.castSucc)) + c i.succ * v (γ (s i.succ)) := by
    rw [← Finset.sum_pair hlt.ne (f := fun j => c j * v (γ (s j)))]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    change c j * v (γ (s j)) = 0
    rw [hvj j hj.2 hj.1, mul_zero]
  rw [h2, hvi, mul_one] at hsum
  have h3 := (hV.finrank_weights hx).2 c hc hc0 i.succ
  have h4 : c i.castSucc = -(c i.succ * v (γ (s i.succ))) := by linarith
  rw [h4]
  have : 0 < c i.succ * c i.succ := mul_self_pos.2 h3
  nlinarith

/-- Numbers with positive products of neighbors have all the same sign. -/
theorem exists_sign_of_mul_pos {n : ℕ} {a : Fin (n + 1) → ℝ}
    (h : ∀ i : Fin n, 0 < a i.castSucc * a i.succ) (h0 : a 0 ≠ 0) :
    (∀ i, 0 < a i) ∨ ∀ i, a i < 0 := by
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · refine Or.inr fun i => ?_
    induction i using Fin.induction with
    | zero => exact h1
    | succ i ih => exact neg_of_mul_pos_right (h i) ih.le
  · refine Or.inl fun i => ?_
    induction i using Fin.induction with
    | zero => exact h1
    | succ i ih => exact (pos_iff_pos_of_mul_pos (h i)).1 ih

omit [CompactSpace K] in
theorem IsHaarSpace.exists_weights {V : Submodule ℝ C(K, ℝ)} {n : ℕ} (hV : IsHaarSpace V n)
    {x : Fin (n + 1) → K} (hx : Function.Injective x) : ∃ c ∈ weights V x, c ≠ 0 := by
  obtain ⟨c, hc, -⟩ := finrank_eq_one_iff'.1 (hV.finrank_weights hx).1
  exact ⟨c, c.2, fun h => hc (Subtype.ext h)⟩

/-- *The last inequality of the lower bound.* For all points `x_i` and all weights `c_i`, not only
for those of a Haar space, the number `|∑ c_i f(x_i)| / ∑ |c_i|` is at most the distance from `f`
to `V`.

Partial: This is the last inequality, for all points. The other relations of the chain, for points
with alternate signs of `f - q`, are left out here, they are `IsHaarSpace.lower_bound`. -/
@[book "prop:chba-lower-bound"]
theorem abs_sum_weights_div_le_infDist {V : Submodule ℝ C(K, ℝ)} {m : ℕ} {x : Fin m → K}
    {c : Fin m → ℝ} (hc : c ∈ weights V x) (f : C(K, ℝ)) :
    |∑ i, c i * f (x i)| / ∑ i, |c i| ≤ Metric.infDist f V := by
  rcases (Finset.sum_nonneg fun i _ => abs_nonneg (c i) : 0 ≤ ∑ i, |c i|).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    exact Metric.infDist_nonneg
  · exact (div_le_iff₀' h0).2 (sum_mul_le_infDist f x c hc)

/-- **Lower bound.** Let `V` be a Haar space of dimension `n` on an interval or on a circle, let
`f ∈ C(K)` and `q ∈ V`. Suppose that `f - q` is not 0 at the points `x_0 < ⋯ < x_n` and has
alternate signs there. With weights `c_i` that are not all 0, the least of the numbers
`|f(x_i) - q(x_i)|` is at most `∑ |c_i| |f(x_i) - q(x_i)| / ∑ |c_i| = |∑ c_i f(x_i)| / ∑ |c_i|`, and
this is at most the distance from `f` to `V`.

Partial: This is the chain for points with alternate signs of `f - q`. The claim that its last
inequality holds for all points, also without a `q`, is left out here, it is
`abs_sum_weights_div_le_infDist`. -/
@[book "prop:chba-lower-bound"]
theorem IsHaarSpace.lower_bound {V : Submodule ℝ C(K, ℝ)} {n : ℕ} (hV : IsHaarSpace V n)
    {I : Set ℝ} {γ : ℝ → K} (hγ : IsOrdered I γ) {s : Fin (n + 1) → ℝ} (hs : StrictMono s)
    (hsI : ∀ i, s i ∈ I) {c : Fin (n + 1) → ℝ} (hc : c ∈ weights V (γ ∘ s)) (hc0 : c ≠ 0)
    {f q : C(K, ℝ)} (hq : q ∈ V)
    (halt : ∀ i : Fin n, (f (γ (s i.castSucc)) - q (γ (s i.castSucc))) *
      (f (γ (s i.succ)) - q (γ (s i.succ))) < 0) :
    (Finset.univ.inf' Finset.univ_nonempty fun i => |f (γ (s i)) - q (γ (s i))|) ≤
        (∑ i, |c i| * |f (γ (s i)) - q (γ (s i))|) / ∑ i, |c i| ∧
      (∑ i, |c i| * |f (γ (s i)) - q (γ (s i))|) / ∑ i, |c i| =
        |∑ i, c i * f (γ (s i))| / ∑ i, |c i| ∧
      |∑ i, c i * f (γ (s i))| / ∑ i, |c i| ≤ Metric.infDist f V := by
  have hx : Function.Injective (γ ∘ s) := fun i j hij =>
    hs.injective (hγ.injOn (hsI i) (hsI j) hij)
  have hcne := (hV.finrank_weights hx).2 c hc hc0
  have hSpos : 0 < ∑ i, |c i| :=
    Finset.sum_pos (fun i _ => abs_pos.2 (hcne i)) Finset.univ_nonempty
  refine ⟨?_, ?_, abs_sum_weights_div_le_infDist hc f⟩
  · rw [le_div_iff₀ hSpos, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) (abs_nonneg _)
  · congr 1
    have h1 : ∑ i, c i * f (γ (s i)) = ∑ i, c i * (f (γ (s i)) - q (γ (s i))) := by
      have : ∑ i, c i * q (γ (s i)) = 0 := hc q hq
      simp only [mul_sub, Finset.sum_sub_distrib, this, sub_zero]
    have h2 (i : Fin n) : 0 < (c i.castSucc * (f (γ (s i.castSucc)) - q (γ (s i.castSucc)))) *
        (c i.succ * (f (γ (s i.succ)) - q (γ (s i.succ)))) := by
      have := mul_pos_of_neg_of_neg (hV.weights_mul_neg hγ hs hsI hc hc0 i) (halt i)
      linarith
    have h0 : c 0 * (f (γ (s 0)) - q (γ (s 0))) ≠ 0 := by
      have hn : 0 < n := hV.one_le
      have := (h2 ⟨0, hn⟩).ne'
      exact (mul_ne_zero_iff.1 this).1
    rw [h1]
    simp only [← abs_mul]
    rcases exists_sign_of_mul_pos (a := fun i => c i * (f (γ (s i)) - q (γ (s i)))) h2 h0 with
      h | h
    · rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (h i).le)]
      exact Finset.sum_congr rfl fun i _ => abs_of_pos (h i)
    · rw [abs_of_nonpos (Finset.sum_nonpos fun i _ => (h i).le), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => abs_of_neg (h i)

/-- **Alternation.** Let `V` be a Haar space of dimension `n` on `K`, where `K` is `[a, b]` or a
circle. Let `f ∈ C(K)` with `f ∉ V`, and let `p ∈ V`. Then `p` is the best approximation of `f` if
and only if there are points `x_0 < x_1 < ⋯ < x_n` in `K` and a sign `σ ∈ {1, -1}` with
`f(x_i) - p(x_i) = σ (-1)^i ‖f - p‖` for `0 ≤ i ≤ n`. -/
@[book "thm:chba-alternation"]
theorem IsHaarSpace.alternation {V : Submodule ℝ C(K, ℝ)} {n : ℕ} (hV : IsHaarSpace V n)
    {I : Set ℝ} {γ : ℝ → K} (hγ : IsOrdered I γ) {f p : C(K, ℝ)} (hf : f ∉ V) (hp : p ∈ V) :
    IsBestApprox V f p ↔ ∃ s : Fin (n + 1) → ℝ, StrictMono s ∧ (∀ i, s i ∈ I) ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ i, f (γ (s i)) - p (γ (s i)) = σ * (-1) ^ (i : ℕ) * ‖f - p‖ := by
  have hd : 0 < ‖f - p‖ := norm_sub_pos hf hp
  constructor
  · intro hb
    obtain ⟨k, hk, x, l, h⟩ := (certificate hV.one_le hV.finrank_eq hf hp).1.1 hb
    obtain rfl := (certificate hV.one_le hV.finrank_eq hf hp).2 hV k hk x l h
    -- the parameters of the points in order
    have hpar (i : Fin (n + 1)) : ∃ r ∈ I, γ r = x i := hγ.surjOn (mem_univ (x i))
    choose r hrI hr using hpar
    have hrinj : Function.Injective r := fun i j hij => h.injective (by rw [← hr i, ← hr j, hij])
    let τ := Tuple.sort r
    have hs : StrictMono (r ∘ τ) :=
      (Tuple.monotone_sort r).strictMono_of_injective (hrinj.comp τ.injective)
    have hγs (i : Fin (n + 1)) : γ ((r ∘ τ) i) = x (τ i) := hr (τ i)
    have hext (i : Fin (n + 1)) : |f (γ ((r ∘ τ) i)) - p (γ ((r ∘ τ) i))| = ‖f - p‖ := by
      rw [hγs]
      exact h.extreme _
    let c : Fin (n + 1) → ℝ := fun i => l (τ i) * Real.sign (f (x (τ i)) - p (x (τ i)))
    have hc : c ∈ weights V (γ ∘ (r ∘ τ)) := fun v hv => by
      rw [← h.sum_eq_zero v hv]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Equiv.sum_comp τ _)
      change l (τ i) * Real.sign (f (x (τ i)) - p (x (τ i))) * v (γ (r (τ i))) = _
      rw [hr]
    have hne (i : Fin (n + 1)) : f (x (τ i)) - p (x (τ i)) ≠ 0 := fun h0 => by
      have := h.extreme (τ i)
      rw [h0, abs_zero] at this
      exact hd.ne this
    have hc0 : c ≠ 0 := fun h0 => by
      have := congrFun h0 0
      exact mul_ne_zero (h.pos _).ne' (mt Real.sign_eq_zero_iff.1 (hne 0)) this
    have hneg (i : Fin n) : (f (x (τ i.castSucc)) - p (x (τ i.castSucc))) *
        (f (x (τ i.succ)) - p (x (τ i.succ))) < 0 := by
      have h1 := hV.weights_mul_neg hγ hs (fun i => hrI (τ i)) hc hc0 i
      have h2 : c i.castSucc * c i.succ * ‖f - p‖ ^ 2 = l (τ i.castSucc) * l (τ i.succ) *
          ((f (x (τ i.castSucc)) - p (x (τ i.castSucc))) *
            (f (x (τ i.succ)) - p (x (τ i.succ)))) := by
        simp only [c, sign_eq_div_abs, h.extreme]
        field_simp
      have h3 : 0 < l (τ i.castSucc) * l (τ i.succ) := mul_pos (h.pos _) (h.pos _)
      have h4 := mul_neg_of_neg_of_pos h1 (pow_pos hd 2)
      rw [h2] at h4
      exact neg_of_mul_neg_right h4 h3.le
    refine ⟨r ∘ τ, hs, fun i => hrI (τ i), ?_⟩
    have h5 (i : Fin n) : 0 < ((-1) ^ (i.castSucc : ℕ) * (f (x (τ i.castSucc)) -
        p (x (τ i.castSucc)))) * ((-1) ^ (i.succ : ℕ) * (f (x (τ i.succ)) - p (x (τ i.succ)))) := by
      have h6 : ((-1 : ℝ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by
        rw [← mul_pow]
        simp
      rw [Fin.val_castSucc, Fin.val_succ, pow_succ]
      nlinarith [hneg i]
    have h7 (i : Fin (n + 1)) : ((-1 : ℝ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by
      rw [← mul_pow]
      simp
    rcases exists_sign_of_mul_pos (a := fun i : Fin (n + 1) => (-1) ^ (i : ℕ) *
      (f (x (τ i)) - p (x (τ i)))) h5 (mul_ne_zero (by simp) (hne 0)) with h8 | h8
    · refine ⟨1, Or.inl rfl, fun i => ?_⟩
      have h9 := abs_of_pos (h8 i)
      rw [abs_mul, abs_neg_one_pow, one_mul, h.extreme] at h9
      rw [hγs, h9]
      linear_combination (-(f (x (τ i)) - p (x (τ i)))) * h7 i
    · refine ⟨-1, Or.inr rfl, fun i => ?_⟩
      have h9 := abs_of_neg (h8 i)
      rw [abs_mul, abs_neg_one_pow, one_mul, h.extreme] at h9
      rw [hγs, h9]
      linear_combination (-(f (x (τ i)) - p (x (τ i)))) * h7 i
  · rintro ⟨s, hs, hsI, σ, hσ, hfs⟩
    have hx : Function.Injective (γ ∘ s) := fun i j hij =>
      hs.injective (hγ.injOn (hsI i) (hsI j) hij)
    obtain ⟨c, hc, hc0⟩ := hV.exists_weights hx
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have habs (i : Fin (n + 1)) : |f (γ (s i)) - p (γ (s i))| = ‖f - p‖ := by
      rw [hfs, abs_mul, abs_mul, abs_neg_one_pow, abs_of_pos hd]
      rcases hσ with rfl | rfl <;> simp
    have h1 := hV.lower_bound hγ hs hsI hc hc0 (f := f) hp fun i => by
      rw [hfs, hfs, Fin.val_castSucc, Fin.val_succ, pow_succ]
      have h6 : ((-1 : ℝ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by
        rw [← mul_pow]
        simp
      have : σ * (-1) ^ (i : ℕ) * ‖f - p‖ * (σ * ((-1) ^ (i : ℕ) * -1) * ‖f - p‖) =
          -‖f - p‖ ^ 2 := by
        linear_combination (-‖f - p‖ ^ 2 * (-1) ^ (i : ℕ) * (-1) ^ (i : ℕ)) * hσ2 -
          ‖f - p‖ ^ 2 * h6
      rw [this]
      exact neg_neg_of_pos (pow_pos hd 2)
    refine ⟨hp, le_antisymm ?_ (infDist_le_norm_sub f hp)⟩
    have h2 := h1.1.trans (h1.2.1.le.trans h1.2.2)
    simpa only [habs, Finset.inf'_const] using h2

/-! ## Strong uniqueness -/

/-- **Strong uniqueness.** Let `V ⊆ C(K)` be a Haar space, let `f ∈ C(K)`, and let `p` be its best
approximation in `V`. Then there is a number `γ > 0`, which depends on `f`, with
`‖f - q‖ ≥ ‖f - p‖ + γ ‖p - q‖` for all `q ∈ V`. -/
@[book "thm:chba-strong"]
theorem IsHaarSpace.strong_uniqueness {V : Submodule ℝ C(K, ℝ)} {n : ℕ} (hV : IsHaarSpace V n)
    {f p : C(K, ℝ)} (hp : IsBestApprox V f p) :
    ∃ g > 0, ∀ q ∈ V, ‖f - p‖ + g * ‖p - q‖ ≤ ‖f - q‖ := by
  by_cases hf : f ∈ V
  · have h0 : f - p = 0 := by
      have h1 := (isBestApprox_iff hp.1).1 hp f hf
      rw [sub_self, norm_zero] at h1
      exact norm_le_zero_iff.1 h1
    refine ⟨1, one_pos, fun q _ => ?_⟩
    rw [h0, norm_zero, zero_add, one_mul, sub_eq_zero.1 h0]
  have := hV.finiteDimensional
  have hd : 0 < ‖f - p‖ := norm_sub_pos hf hp.1
  obtain ⟨k, hk, x, l, h⟩ := (certificate hV.one_le hV.finrank_eq hf hp.1).1.1 hp
  obtain rfl := (certificate hV.one_le hV.finrank_eq hf hp.1).2 hV k hk x l h
  set σ : Fin (n + 1) → ℝ := fun i => Real.sign (f (x i) - p (x i)) with hσ
  let M : V → ℝ := fun v => Finset.univ.sup' Finset.univ_nonempty
    fun i => σ i * (v : C(K, ℝ)) (x i)
  have hMc : Continuous M := by
    refine Continuous.finset_sup'_apply _ fun i _ => ?_
    have h1 : Continuous fun v : V => (v : C(K, ℝ)) (x i) :=
      (continuous_eval_const (x i)).comp continuous_subtype_val
    fun_prop
  have hσ1 (i : Fin (n + 1)) : |σ i| ≤ 1 := abs_sign_le_one _
  have hσ0 (i : Fin (n + 1)) : σ i ≠ 0 := fun h0 => by
    have h2 := h.extreme i
    rw [Real.sign_eq_zero_iff.1 h0, abs_zero] at h2
    exact hd.ne h2
  have hMpos (v : V) (hv : v ≠ 0) : 0 < M v := by
    by_contra! hle
    have h1 (i : Fin (n + 1)) : σ i * (v : C(K, ℝ)) (x i) ≤ 0 :=
      (Finset.le_sup' (fun i => σ i * (v : C(K, ℝ)) (x i)) (Finset.mem_univ i)).trans hle
    have h2 := h.sum_eq_zero v v.2
    have h3 (i : Fin (n + 1)) : (v : C(K, ℝ)) (x i) = 0 := by
      have h4 := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => ?_).1 h2 i (Finset.mem_univ i)
      · rw [mul_assoc] at h4
        exact (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (h.pos i).ne')).resolve_left (hσ0 i)
      · rw [mul_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos (h.pos i).le (h1 i)
    exact hv (Subtype.ext (hV.eq_zero v.2 (t := Finset.univ) h.injective.injOn (by simp)
      fun i _ => h3 i))
  have hnt : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (hV.finrank_eq ▸ hV.one_le)
  obtain ⟨w, hw, hwmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hMc.continuousOn
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  refine ⟨M w, hMpos w hw0, fun q hq => ?_⟩
  by_cases hpq : p - q = 0
  · rw [sub_eq_zero.1 hpq, sub_self, norm_zero, mul_zero, add_zero]
  have hpq' : 0 < ‖p - q‖ := norm_pos_iff.2 hpq
  let u : V := ⟨‖p - q‖⁻¹ • (p - q), V.smul_mem _ (V.sub_mem hp.1 hq)⟩
  have hu : u ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖‖p - q‖⁻¹ • (p - q)‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpq'.ne']
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun i => σ i * (u : C(K, ℝ)) (x i)
  have h1 : M w ≤ σ i * (‖p - q‖⁻¹ * (p (x i) - q (x i))) := (hwmin hu).trans_eq hi
  have h2 : M w * ‖p - q‖ ≤ σ i * (p (x i) - q (x i)) := by
    calc M w * ‖p - q‖ ≤ σ i * (‖p - q‖⁻¹ * (p (x i) - q (x i))) * ‖p - q‖ :=
          mul_le_mul_of_nonneg_right h1 hpq'.le
      _ = σ i * (p (x i) - q (x i)) := by field_simp
  have h3 : σ i * (f (x i) - p (x i)) = ‖f - p‖ := by
    rw [hσ, sign_mul_self_eq_abs, h.extreme]
  have h4 : σ i * (f (x i) - q (x i)) ≤ ‖f - q‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hσ1 i)).trans ((f - q).norm_coe_le_norm (x i))
  linarith

/-- **The best approximation depends continuously on the function.** Let `V` be a Haar space and
`f ∈ C(K)`, and let `γ` be a number as in the theorem on strong uniqueness for this `f`. Then
`‖Pf - Pg‖ ≤ (2/γ) ‖f - g‖` for all `g ∈ C(K)`, where `Pf` is the best approximation of `f`. The
inequality needs only the number `γ`, for each linear space. -/
@[book "cor:chba-freud"]
theorem norm_bestApprox_sub_le {V : Submodule ℝ C(K, ℝ)} {f p : C(K, ℝ)} (hp : IsBestApprox V f p)
    {c : ℝ} (hc : 0 < c) (hstrong : ∀ q ∈ V, ‖f - p‖ + c * ‖p - q‖ ≤ ‖f - q‖)
    {g q : C(K, ℝ)} (hq : IsBestApprox V g q) : ‖p - q‖ ≤ 2 / c * ‖f - g‖ := by
  have h1 := hstrong q hq.1
  have h2 : ‖f - q‖ ≤ ‖f - g‖ + ‖g - q‖ := norm_sub_le_norm_sub_add_norm_sub f g q
  have h3 : ‖g - q‖ ≤ ‖g - p‖ := (isBestApprox_iff hq.1).1 hq p hp.1
  have h4 : ‖g - p‖ ≤ ‖f - g‖ + ‖f - p‖ := by
    rw [norm_sub_rev f g]
    exact norm_sub_le_norm_sub_add_norm_sub g f p
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- **The leveled error.** Let `V` be a Haar space of dimension `n` on an interval, and let
`x_0 < ⋯ < x_n` be points with the weights `c_i` and `c_0 > 0`. There are exactly one `p ∈ V` and
one `h ∈ ℝ` with `f(x_i) - p(x_i) = (-1)^i h` for `0 ≤ i ≤ n`, and `h = ∑ c_i f(x_i) / ∑ |c_i|`.
Moreover `|h| ≤ dist(f, V)`. -/
@[book "lem:chba-leveled"]
theorem IsHaarSpace.leveled {V : Submodule ℝ C(K, ℝ)} {n : ℕ} (hV : IsHaarSpace V n)
    {I : Set ℝ} {γ : ℝ → K} (hγ : IsOrdered I γ) {s : Fin (n + 1) → ℝ} (hs : StrictMono s)
    (hsI : ∀ i, s i ∈ I) {c : Fin (n + 1) → ℝ} (hc : c ∈ weights V (γ ∘ s)) (hc0 : 0 < c 0)
    (f : C(K, ℝ)) :
    (∃! ph : C(K, ℝ) × ℝ, ph.1 ∈ V ∧
      ∀ i, f (γ (s i)) - ph.1 (γ (s i)) = (-1) ^ (i : ℕ) * ph.2) ∧
    ∀ p ∈ V, ∀ h : ℝ, (∀ i, f (γ (s i)) - p (γ (s i)) = (-1) ^ (i : ℕ) * h) →
      h = (∑ i, c i * f (γ (s i))) / ∑ i, |c i| ∧ |h| ≤ Metric.infDist f V := by
  classical
  have hx : Function.Injective (γ ∘ s) := fun i j hij =>
    hs.injective (hγ.injOn (hsI i) (hsI j) hij)
  have hc0' : c ≠ 0 := fun h => hc0.ne' (congrFun h 0)
  have hcne := (hV.finrank_weights hx).2 c hc hc0'
  have hSpos : 0 < ∑ i, |c i| :=
    Finset.sum_pos (fun i _ => abs_pos.2 (hcne i)) Finset.univ_nonempty
  have hsq (i : ℕ) : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by
    rw [← mul_pow]
    simp
  have hcsign (i : Fin (n + 1)) : 0 < (-1) ^ (i : ℕ) * c i := by
    induction i using Fin.induction with
    | zero => simpa using hc0
    | succ i ih =>
      have h1 := hV.weights_mul_neg hγ hs hsI hc hc0' i
      rw [Fin.val_castSucc] at ih
      rw [Fin.val_succ, pow_succ]
      refine (pos_iff_pos_of_mul_pos ?_).1 ih
      nlinarith [hsq i]
  have hcabs (i : Fin (n + 1)) : c i * (-1) ^ (i : ℕ) = |c i| := by
    have := abs_of_pos (hcsign i)
    rw [abs_mul, abs_neg_one_pow, one_mul] at this
    rw [this, mul_comm]
  have hform (p : C(K, ℝ)) (hp : p ∈ V) (h : ℝ)
      (hph : ∀ i, f (γ (s i)) - p (γ (s i)) = (-1) ^ (i : ℕ) * h) :
      h = (∑ i, c i * f (γ (s i))) / ∑ i, |c i| := by
    rw [eq_div_iff hSpos.ne']
    have h1 : ∑ i, c i * p (γ (s i)) = 0 := hc p hp
    calc h * ∑ i, |c i| = ∑ i, c i * (f (γ (s i)) - p (γ (s i))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hph, ← hcabs]
          ring
      _ = ∑ i, c i * f (γ (s i)) := by
          simp only [mul_sub, Finset.sum_sub_distrib, h1, sub_zero]
  refine ⟨?_, fun p hp h hph => ⟨hform p hp h hph, ?_⟩⟩
  · set h₀ : ℝ := (∑ i, c i * f (γ (s i))) / ∑ i, |c i| with hh₀
    obtain ⟨p, hp, hpx⟩ := hV.exists_interp (Finset.univ.erase 0) hx.injOn (by simp)
      fun i => f (γ (s i)) - (-1) ^ (i : ℕ) * h₀
    have hpi (i : Fin (n + 1)) (hi : i ≠ 0) :
        f (γ (s i)) - p (γ (s i)) = (-1) ^ (i : ℕ) * h₀ := by
      have : p (γ (s i)) = f (γ (s i)) - (-1) ^ (i : ℕ) * h₀ := hpx i (by simp [hi])
      rw [this]
      ring
    have hp0 : f (γ (s 0)) - p (γ (s 0)) = (-1) ^ ((0 : Fin (n + 1)) : ℕ) * h₀ := by
      have h1 : ∑ i, c i * p (γ (s i)) = 0 := hc p hp
      have h2 : ∑ i, c i * (f (γ (s i)) - p (γ (s i)) - (-1) ^ (i : ℕ) * h₀) = 0 := by
        have h3 : (∑ i, |c i|) * h₀ = ∑ i, c i * f (γ (s i)) := by
          rw [hh₀, mul_div_cancel₀ _ hSpos.ne']
        have h4 : ∑ i, c i * ((-1) ^ (i : ℕ) * h₀) = (∑ i, |c i|) * h₀ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [← hcabs]; ring
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [h1, h4, h3]
        ring
      rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [hpi i hi]; ring) (by simp)] at h2
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (hcne 0))
    have hall (i : Fin (n + 1)) : f (γ (s i)) - p (γ (s i)) = (-1) ^ (i : ℕ) * h₀ := by
      by_cases hi : i = 0
      · rw [hi]
        exact hp0
      · exact hpi i hi
    refine ⟨(p, h₀), ⟨hp, hall⟩, ?_⟩
    rintro ⟨q, h⟩ ⟨hq, hqh⟩
    have hh : h = h₀ := hform q hq h hqh
    refine Prod.ext (sub_eq_zero.1 (hV.eq_zero (V.sub_mem hq hp) (t := Finset.univ) hx.injOn
      (by simp) fun i _ => ?_)) hh
    have h1 := hqh i
    have h2 := hall i
    simp only at h1
    rw [hh, ← h2] at h1
    change q (γ (s i)) - p (γ (s i)) = 0
    linarith
  · rw [hform p hp h hph, abs_div, abs_of_pos hSpos]
    exact abs_sum_weights_div_le_infDist hc f

end Math3.N23
