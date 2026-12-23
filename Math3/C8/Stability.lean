/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.C8.Basic

/-!
# C8: Tools for the stability of an equilibrium

This file has no statement of the book. It holds the notion of a stable equilibrium of a vector
field and two criteria that the chapters of C8 Classical Mechanics use.

* `IsStable`: the point `p` is a stable equilibrium of the field `V`.
* `isStable_of_lyapunov`: a function with a strict local minimum at `p` that does not grow along the
  solutions makes `p` stable.
* `exists_solution_of_trapped`: a solution that cannot leave a compact set exists for all times.
* `exists_maximal_solution`: the maximal solution with a given start.
* `exists_global_solution`: a solution that stays in one compact set exists for all times.
* `not_isStable_of_growth`: a function that grows at a fixed rate along solutions that start close
  to `p` makes `p` unstable.
-/

namespace Math3.C8

open Filter Set Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curve `x` solves `x' = V(x)` on the time interval `[0, T]`. -/
def SolvesOn (V : E → E) (T : ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivAt x (V (x t)) t

theorem SolvesOn.mono {V : E → E} {S T : ℝ} {x : ℝ → E} (h : SolvesOn V T x) (hST : S ≤ T) :
    SolvesOn V S x :=
  fun t ht => h t ⟨ht.1, ht.2.trans hST⟩

theorem SolvesOn.continuousOn {V : E → E} {T : ℝ} {x : ℝ → E} (h : SolvesOn V T x) :
    ContinuousOn x (Icc 0 T) :=
  fun t ht => (h t ht).continuousAt.continuousWithinAt

/-- The point `p` is a stable equilibrium of the field `V`: `V(p) = 0`, and each solution that
starts close to `p` stays close to `p` at all later times. -/
def IsStable (V : E → E) (p : E) : Prop :=
  V p = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T, ∀ x : ℝ → E, SolvesOn V T x → ‖x 0 - p‖ < δ →
    ∀ t ∈ Icc 0 T, ‖x t - p‖ < ε

/-- A function with a strict minimum at `p` on a closed ball that does not grow along the solutions
in this ball makes `p` a stable equilibrium. -/
theorem isStable_of_lyapunov [ProperSpace E] {V : E → E} {p : E} (hp : V p = 0) {F : E → ℝ}
    {r : ℝ} (hr : 0 < r) (hF : ContinuousOn F (closedBall p r))
    (hmin : ∀ x ∈ closedBall p r, x ≠ p → F p < F x)
    (hdec : ∀ T, 0 ≤ T → ∀ x : ℝ → E, SolvesOn V T x → (∀ t ∈ Icc 0 T, x t ∈ closedBall p r) →
      F (x T) ≤ F (x 0)) : IsStable V p := by
  refine ⟨hp, fun ε₀ hε₀ => ?_⟩
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ r :=
    ⟨min ε₀ r, lt_min hε₀ hr, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨m, hm, hm'⟩ : ∃ m, F p < m ∧ ∀ x ∈ sphere p ε, m ≤ F x := by
    rcases (sphere p ε).eq_empty_or_nonempty with h | h
    · exact ⟨F p + 1, by linarith, fun x hx => absurd (h ▸ hx) (notMem_empty x)⟩
    · have hsub : sphere p ε ⊆ closedBall p r :=
        sphere_subset_closedBall.trans (closedBall_subset_closedBall hε2)
      obtain ⟨y, hy, hy'⟩ := (isCompact_sphere p ε).exists_isMinOn h (hF.mono hsub)
      refine ⟨F y, hmin y (hsub hy) fun h0 => ?_, fun x hx => hy' hx⟩
      rw [h0, mem_sphere, dist_self] at hy
      exact hε.ne hy
  have hcp : ContinuousAt F p := hF.continuousAt (closedBall_mem_nhds p hr)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp (hcp.eventually (gt_mem_nhds hm))
  refine ⟨min δ ε, lt_min hδ hε, fun T x hx h0 t ht => ?_⟩
  refine lt_of_lt_of_le ?_ hε1
  by_contra hno
  rw [not_lt] at hno
  have hcn : ContinuousOn (fun s => ‖x s - p‖) (Icc 0 T) :=
    (hx.continuousOn.sub continuousOn_const).norm
  have hS : IsCompact (Icc 0 T ∩ (fun s => ‖x s - p‖) ⁻¹' Ici ε) :=
    isCompact_Icc.of_isClosed_subset (hcn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨s, ⟨hs, hsε⟩, hs'⟩ := hS.exists_isLeast ⟨t, ht, hno⟩
  have hsε' : ε ≤ ‖x s - p‖ := hsε
  have hlt : ∀ u, 0 ≤ u → u < s → ‖x u - p‖ < ε := fun u hu hus => by
    by_contra hge
    exact absurd (hs' ⟨⟨hu, hus.le.trans hs.2⟩, not_lt.mp hge⟩) (not_le.mpr hus)
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs.1 fun h => ?_
    rw [← h] at hsε'
    exact absurd (h0.trans_le (min_le_right _ _)) (not_lt.mpr hsε')
  have hle : ‖x s - p‖ ≤ ε := by
    have h1 : Tendsto (fun u => ‖x u - p‖) (𝓝[<] s) (𝓝 ‖x s - p‖) :=
      (((hx s hs).continuousAt.sub continuousAt_const).norm.tendsto).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT hs0] with u hu using (hlt u hu.1.le hu.2).le
  have hball : ∀ u ∈ Icc 0 s, x u ∈ closedBall p r := fun u hu => by
    rw [mem_closedBall_iff_norm]
    rcases hu.2.lt_or_eq with h | h
    · exact (hlt u hu.1 h).le.trans hε2
    · rw [h]
      exact hle.trans hε2
  have h1 := hdec s hs.1 x (hx.mono hs.2) hball
  have h2 := hm' (x s) (mem_sphere_iff_norm.mpr (le_antisymm hle hsε'))
  have h3 : F (x 0) < m := hδ' (by
    rw [dist_eq_norm]
    exact h0.trans_le (min_le_left _ _))
  linarith

/-- On a compact set in an open set `S` the solutions exist and stay in `S` for a common time. -/
theorem exists_uniform_time_on [CompleteSpace E] {V : E → E} {K S : Set E} (hK : IsCompact K)
    (hS : IsOpen S) (hKS : K ⊆ S) (hV : ∀ x ∈ K, ContDiffAt ℝ 1 V x) :
    ∃ ε > 0, ∀ y ∈ K, ∃ z : ℝ → E, z 0 = y ∧
      ∀ t ∈ Ioo (-ε) ε, z t ∈ S ∧ HasDerivAt z (V (z t)) t := by
  refine hK.induction_on (p := fun s => ∃ ε > 0, ∀ y ∈ s, ∃ z : ℝ → E, z 0 = y ∧
    ∀ t ∈ Ioo (-ε) ε, z t ∈ S ∧ HasDerivAt z (V (z t)) t) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
  · rintro s t hst ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun y hy => h y (hst hy)⟩
  · rintro s t ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
    have sub : ∀ e, min ε ε' ≤ e → Ioo (-min ε ε') (min ε ε') ⊆ Ioo (-e) e := fun e he =>
      Ioo_subset_Ioo (neg_le_neg he) he
    refine ⟨min ε ε', lt_min hε hε', fun y hy => ?_⟩
    rcases hy with hy | hy
    · obtain ⟨z, h0, hz⟩ := h y hy
      exact ⟨z, h0, fun t ht => hz t (sub ε (min_le_left _ _) ht)⟩
    · obtain ⟨z, h0, hz⟩ := h' y hy
      exact ⟨z, h0, fun t ht => hz t (sub ε' (min_le_right _ _) ht)⟩
  · intro x hx
    obtain ⟨ε, hε, a, r, _, _, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one (hV x hx)
    obtain ⟨α, hα, hαc⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
    simp only [zero_sub, zero_add] at hα hαc
    have hr' : (0 : ℝ) < r := hr
    have h1 : ContinuousAt α (x, 0) :=
      hαc.continuousAt (prod_mem_nhds (closedBall_mem_nhds x hr') (Icc_mem_nhds (by linarith) hε))
    have h2 : α (x, 0) = x := (hα x (mem_closedBall_self hr'.le)).1
    have h3 : α ⁻¹' S ∈ 𝓝 (x, (0 : ℝ)) :=
      h1.preimage_mem_nhds (by rw [h2]; exact hS.mem_nhds (hKS hx))
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp h3
    obtain ⟨δ, hδ, hδv⟩ := Metric.mem_nhds_iff.mp hv
    refine ⟨u ∩ closedBall x r, mem_nhdsWithin_of_mem_nhds
      (inter_mem hu (closedBall_mem_nhds x hr')), min δ ε, lt_min hδ hε, fun y hy => ?_⟩
    refine ⟨fun t => α (y, t), (hα y hy.2).1, fun t ht => ?_⟩
    have t1 : t < δ := ht.2.trans_le (min_le_left _ _)
    have t2 : t < ε := ht.2.trans_le (min_le_right _ _)
    have t3 : -δ < t := (neg_le_neg (min_le_left _ _)).trans_lt ht.1
    have t4 : -ε < t := (neg_le_neg (min_le_right _ _)).trans_lt ht.1
    refine ⟨huv ⟨hy.1, hδv ?_⟩, ?_⟩
    · rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨t3, t1⟩
    · exact ((hα y hy.2).2 t ⟨t4.le, t2.le⟩).hasDerivAt (Icc_mem_nhds t4 t2)

/-- On a compact set the solutions exist for a common time. -/
theorem exists_uniform_time [CompleteSpace E] {V : E → E} {K : Set E} (hK : IsCompact K)
    (hV : ∀ x ∈ K, ContDiffAt ℝ 1 V x) :
    ∃ ε > 0, ∀ y ∈ K, ∃ z : ℝ → E, z 0 = y ∧ ∀ t ∈ Ioo (-ε) ε, HasDerivAt z (V (z t)) t := by
  obtain ⟨ε, hε, h⟩ := exists_uniform_time_on hK isOpen_univ (subset_univ K) hV
  refine ⟨ε, hε, fun y hy => ?_⟩
  obtain ⟨z, h0, hz⟩ := h y hy
  exact ⟨z, h0, fun t ht => (hz t ht).2⟩

/-- Two solutions can be joined at a time `T` where the second one starts at the end of the
first one. -/
theorem SolvesOn.join {V : E → E} {T ε : ℝ} (hT : 0 ≤ T) {x z : ℝ → E} (hx : SolvesOn V T x)
    (h0 : z 0 = x T) (hz : ∀ t ∈ Ioo (-ε) ε, HasDerivAt z (V (z t)) t) (hε : 0 < ε) :
    ∃ w : ℝ → E, w 0 = x 0 ∧ SolvesOn V (T + ε / 2) w := by
  refine ⟨fun t => if t ≤ T then x t else z (t - T), ite_eq_left hT, fun t ht => ?_⟩
  have hshift : ∀ s, s - T ∈ Ioo (-ε) ε →
      HasDerivAt (fun s => z (s - T)) (V (z (s - T))) s := fun s hs => by
    have h1 := (hz _ hs).scomp s ((hasDerivAt_id s).sub_const T)
    rwa [one_smul] at h1
  change HasDerivAt _ (V (if t ≤ T then x t else z (t - T))) t
  rcases lt_trichotomy t T with h | h | h
  · rw [ite_eq_left h.le]
    refine (hx t ⟨ht.1, h.le⟩).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with s hs using ite_eq_left hs.le
  · subst h
    rw [ite_eq_left le_rfl]
    have h1 : HasDerivWithinAt (fun s => if s ≤ t then x s else z (s - t)) (V (x t)) (Iic t) t :=
      (hx t ⟨hT, le_rfl⟩).hasDerivWithinAt.congr (fun s hs => ite_eq_left hs) (ite_eq_left le_rfl)
    have h2 : HasDerivWithinAt (fun s => if s ≤ t then x s else z (s - t)) (V (x t)) (Ici t) t := by
      have h3 := hshift t (by rw [sub_self]; exact ⟨by linarith, hε⟩)
      rw [sub_self, h0] at h3
      refine h3.hasDerivWithinAt.congr (fun s hs => ?_) (by rw [ite_eq_left le_rfl, sub_self, h0])
      rcases (mem_Ici.mp hs).lt_or_eq with h4 | h4
      · exact ite_eq_right (not_le.mpr h4)
      · rw [← h4, ite_eq_left le_rfl, sub_self, h0]
    have h4 := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h4
  · rw [ite_eq_right (not_le.mpr h)]
    refine (hshift t ⟨by linarith, by linarith [ht.2]⟩).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with s hs using ite_eq_right (not_le.mpr hs)

/-- If no solution with the start `x₀` can leave the compact set `K`, then there is a solution with
this start on each interval `[0, T]`. -/
theorem exists_solution_of_trapped [CompleteSpace E] {V : E → E} {K : Set E} (hK : IsCompact K)
    (hV : ∀ x ∈ K, ContDiffAt ℝ 1 V x) {x₀ : E} (h₀ : x₀ ∈ K)
    (htrap : ∀ T, 0 ≤ T → ∀ x : ℝ → E, x 0 = x₀ → SolvesOn V T x → x T ∈ K) (T : ℝ) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ SolvesOn V T x := by
  obtain ⟨ε, hε, hloc⟩ := exists_uniform_time hK hV
  have key : ∀ n : ℕ, ∃ x : ℝ → E, x 0 = x₀ ∧ SolvesOn V (n * (ε / 2)) x := by
    intro n
    induction n with
    | zero =>
      obtain ⟨z, hz0, hz⟩ := hloc x₀ h₀
      refine ⟨z, hz0, fun t ht => hz t ?_⟩
      rw [Nat.cast_zero, zero_mul] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    | succ n ih =>
      obtain ⟨x, hx0, hx⟩ := ih
      have hT : 0 ≤ (n : ℝ) * (ε / 2) := by positivity
      obtain ⟨z, hz0, hz⟩ := hloc (x (n * (ε / 2))) (htrap _ hT x hx0 hx)
      obtain ⟨w, hw0, hw⟩ := hx.join hT hz0 hz hε
      refine ⟨w, hw0.trans hx0, ?_⟩
      rwa [Nat.cast_succ, add_one_mul]
  obtain ⟨n, hn⟩ := exists_nat_ge (T / (ε / 2))
  obtain ⟨x, hx0, hx⟩ := key n
  exact ⟨x, hx0, hx.mono ((div_le_iff₀ (by positivity)).mp hn)⟩

/-- If close to `p` there are starts from which a function `W` grows at a positive rate as long as
the solution is in the ball of radius `ε`, then `p` is not a stable equilibrium. -/
theorem not_isStable_of_growth [ProperSpace E] [CompleteSpace E] {V : E → E} {p : E} {ε : ℝ}
    (hε : 0 < ε) (hV : ∀ x ∈ closedBall p ε, ContDiffAt ℝ 1 V x) {W : E → ℝ} {W' : E → E →L[ℝ] ℝ}
    (hW : ∀ x ∈ closedBall p ε, HasFDerivAt W (W' x) x)
    (hgrow : ∀ δ > 0, ∃ x₀, ‖x₀ - p‖ < δ ∧ ∃ c > 0, ∀ T, 0 ≤ T → ∀ x : ℝ → E, x 0 = x₀ →
      SolvesOn V T x → (∀ t ∈ Icc 0 T, x t ∈ closedBall p ε) → c ≤ W' (x T) (V (x T))) :
    ¬IsStable V p := by
  rintro ⟨-, hst⟩
  obtain ⟨δ, hδ, hδ'⟩ := hst ε hε
  obtain ⟨x₀, hx₀, c, hc, hgr⟩ := hgrow (min δ ε) (lt_min hδ hε)
  have hK : IsCompact (closedBall p ε) := isCompact_closedBall p ε
  have hin : ∀ T, ∀ x : ℝ → E, x 0 = x₀ → SolvesOn V T x → ∀ t ∈ Icc 0 T, x t ∈ closedBall p ε :=
    fun T x h0 hx t ht => mem_closedBall_iff_norm.mpr
      (hδ' T x hx (by rw [h0]; exact hx₀.trans_le (min_le_left _ _)) t ht).le
  have hmem : x₀ ∈ closedBall p ε :=
    mem_closedBall_iff_norm.mpr (hx₀.trans_le (min_le_right _ _)).le
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (fun x hx => (hW x hx).continuousAt.continuousWithinAt)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀ hmem)
  set T := (2 * B + 1) / c with hT
  have hT0 : 0 ≤ T := by positivity
  obtain ⟨x, hx0, hx⟩ := exists_solution_of_trapped hK hV hmem
    (fun T hT x h0 hx => hin T x h0 hx T ⟨hT, le_rfl⟩) T
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => W (x t)) (W' (x t) (V (x t))) t := fun t ht =>
    (hW _ (hin T x hx0 hx t ht)).comp_hasDerivAt t (hx t ht)
  have h1 := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv (C := c)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      exact hgr t ht'.1 x hx0 (hx.mono ht'.2) fun s hs =>
        hin T x hx0 hx s ⟨hs.1, hs.2.trans ht'.2⟩) 0 ⟨le_rfl, hT0⟩ T ⟨hT0, le_rfl⟩ hT0
  have h2 : c * (T - 0) = 2 * B + 1 := by
    rw [sub_zero, hT]
    field_simp
  rw [h2] at h1
  have h3 := (abs_le.mp (hB _ (hin T x hx0 hx T ⟨hT0, le_rfl⟩))).2
  have h4 := (abs_le.mp (hB _ (hin T x hx0 hx 0 ⟨le_rfl, hT0⟩))).1
  linarith

/-- An autonomous equation with a field of class `C¹` on an open set `S` has a solution with the
start `x₀ ∈ S` that extends every other solution in `S` with this start. -/
theorem exists_maximal_solution [CompleteSpace E] {V : E → E} {S : Set E} (hS : IsOpen S)
    (hV : ∀ x ∈ S, ContDiffAt ℝ 1 V x) {x₀ : E} (h₀ : x₀ ∈ S) :
    ∃ I : Set ℝ, IsOpen I ∧ I.OrdConnected ∧ (0 : ℝ) ∈ I ∧ ∃ x : ℝ → E, x 0 = x₀ ∧
      (∀ t ∈ I, x t ∈ S ∧ HasDerivAt x (V (x t)) t) ∧
      ∀ (J : Set ℝ) (y : ℝ → E), IsOpen J → J.OrdConnected → (0 : ℝ) ∈ J → y 0 = x₀ →
        (∀ t ∈ J, y t ∈ S ∧ HasDerivAt y (V (y t)) t) → J ⊆ I ∧ EqOn y x J := by
  classical
  set P : Set ℝ → (ℝ → E) → Prop := fun J y => IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
    y 0 = x₀ ∧ ∀ t ∈ J, y t ∈ S ∧ HasDerivAt y (V (y t)) t with hP
  have huniq : ∀ J y J' y', P J y → P J' y' → ∀ t ∈ J, t ∈ J' → y t = y' t := by
    rintro J y J' y' ⟨hJ, hJc, h0, hy0, hy⟩ ⟨hJ', hJc', h0', hy0', hy'⟩ t ht ht'
    exact ode_unique (hJc.inter hJc').isPreconnected (fun s hs => hV _ (hy s hs.1).1)
      (hJ.inter hJ') (fun s hs => (hy s hs.1).2) (fun s hs => (hy' s hs.2).2) ⟨h0, h0'⟩
      (hy0.trans hy0'.symm) t ⟨ht, ht'⟩
  obtain ⟨J₀, y₀, hJ₀⟩ : ∃ J y, P J y := by
    obtain ⟨z, hz0, ε, hε, hz⟩ :=
      (hV x₀ h₀).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
    simp only [zero_sub, zero_add] at hz
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), z t ∈ S :=
      (hz 0 ⟨by linarith, hε⟩).continuousAt (hS.mem_nhds (by rw [hz0]; exact h₀))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp h1
    refine ⟨Ioo (-min ε δ) (min ε δ), z, isOpen_Ioo, ordConnected_Ioo,
      ⟨by linarith [lt_min hε hδ], lt_min hε hδ⟩, hz0, fun t ht => ⟨hball t ?_, hz t ?_⟩⟩
    · rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1, min_le_right ε δ], by linarith [ht.2, min_le_right ε δ]⟩
    · exact ⟨by linarith [ht.1, min_le_left ε δ], by linarith [ht.2, min_le_left ε δ]⟩
  set I : Set ℝ := {t | ∃ J y, P J y ∧ t ∈ J} with hI
  have hI0 : (0 : ℝ) ∈ I := ⟨J₀, y₀, hJ₀, hJ₀.2.2.1⟩
  choose! JJ yy hPP hmem using fun (t : ℝ) (ht : t ∈ I) => ht
  have hagree : ∀ J y, P J y → ∀ t ∈ J, y t = yy t t := fun J y h t ht =>
    huniq J y _ _ h (hPP t ⟨J, y, h, ht⟩) t ht (hmem t ⟨J, y, h, ht⟩)
  refine ⟨I, isOpen_iff_mem_nhds.mpr ?_, ⟨?_⟩, hI0, fun t => yy t t, ?_, ?_, ?_⟩
  · rintro t ⟨J, y, h, ht⟩
    filter_upwards [h.1.mem_nhds ht] with s hs using ⟨J, y, h, hs⟩
  · rintro a ⟨J, y, h, ha⟩ b ⟨J', y', h', hb⟩ t ht
    rcases le_total t 0 with h1 | h1
    · exact ⟨J, y, h, h.2.1.out ha h.2.2.1 ⟨ht.1, h1⟩⟩
    · exact ⟨J', y', h', h'.2.1.out h'.2.2.1 hb ⟨h1, ht.2⟩⟩
  · exact (hagree J₀ y₀ hJ₀ 0 hJ₀.2.2.1).symm.trans hJ₀.2.2.2.1
  · rintro t ⟨J, y, h, ht⟩
    have h1 := h.2.2.2.2 t ht
    rw [hagree J y h t ht] at h1
    refine ⟨h1.1, h1.2.congr_of_eventuallyEq ?_⟩
    filter_upwards [h.1.mem_nhds ht] with s hs using (hagree J y h s hs).symm
  · intro J y h1 h2 h3 h4 h5
    have h : P J y := ⟨h1, h2, h3, h4, h5⟩
    exact ⟨fun t ht => ⟨J, y, h, ht⟩, hagree J y h⟩

/-- If each solution with the start `x₀` stays in one compact set, then there is a solution with
this start for all times. -/
theorem exists_global_solution_on [CompleteSpace E] {V : E → E} {S : Set E} (hS : IsOpen S)
    (hV : ∀ x ∈ S, ContDiffAt ℝ 1 V x) {K : Set E} (hK : IsCompact K) (hKS : K ⊆ S) {x₀ : E}
    (hS₀ : x₀ ∈ S)
    (htrap : ∀ (I : Set ℝ) (x : ℝ → E), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → x 0 = x₀ →
      (∀ t ∈ I, x t ∈ S ∧ HasDerivAt x (V (x t)) t) → ∀ t ∈ I, x t ∈ K) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, x t ∈ S ∧ HasDerivAt x (V (x t)) t := by
  classical
  obtain ⟨I, hI, hIc, h0, x, hx0, hx, hmax⟩ :=
    exists_maximal_solution hS hV hS₀
  obtain ⟨ε, hε, hloc⟩ := exists_uniform_time_on hK hS hKS fun x hx => hV x (hKS hx)
  have hin := htrap I x hI hIc h0 hx0 hx
  have key : ∀ t ∈ I, Ioo (t - ε) (t + ε) ⊆ I := by
    intro t ht
    obtain ⟨z, hz0, hz⟩ := hloc (x t) (hin t ht)
    have htt : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
    have hz1 : ∀ s ∈ Ioo (t - ε) (t + ε), z (s - t) ∈ S := fun s hs =>
      (hz (s - t) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
    have hz' : ∀ s ∈ Ioo (t - ε) (t + ε),
        HasDerivAt (fun s => z (s - t)) (V (z (s - t))) s := fun s hs => by
      have h1 := (hz (s - t) ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.scomp s
        ((hasDerivAt_id s).sub_const t)
      rwa [one_smul] at h1
    have heq : ∀ s ∈ I ∩ Ioo (t - ε) (t + ε), x s = z (s - t) :=
      ode_unique (hIc.inter ordConnected_Ioo).isPreconnected (fun s hs => hV _ (hx s hs.1).1)
        (hI.inter isOpen_Ioo) (fun s hs => (hx s hs.1).2) (fun s hs => hz' s hs.2) ⟨ht, htt⟩
        (by rw [sub_self, hz0])
    have hunion : (I ∪ Ioo (t - ε) (t + ε)).OrdConnected :=
      (IsPreconnected.union t ht htt hIc.isPreconnected
        ordConnected_Ioo.isPreconnected).ordConnected
    have hy2 : ∀ s ∈ Ioo (t - ε) (t + ε), (if s ∈ I then x s else z (s - t)) = z (s - t) :=
      fun s hs => by
        by_cases h : s ∈ I
        · rw [ite_eq_left h, heq s ⟨h, hs⟩]
        · rw [ite_eq_right h]
    have h2 := hmax (I ∪ Ioo (t - ε) (t + ε)) (fun s => if s ∈ I then x s else z (s - t))
      (hI.union isOpen_Ioo) hunion (Or.inl h0) ((ite_eq_left h0).trans hx0) fun s hs => by
        rcases hs with hs | hs
        · rw [ite_eq_left hs]
          refine ⟨(hx s hs).1, (hx s hs).2.congr_of_eventuallyEq ?_⟩
          filter_upwards [hI.mem_nhds hs] with r hr using ite_eq_left hr
        · rw [hy2 s hs]
          refine ⟨hz1 s hs, (hz' s hs).congr_of_eventuallyEq ?_⟩
          filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using hy2 r hr
    exact subset_union_right.trans h2.1
  have hcl : IsClosed I := by
    refine isClosed_of_closure_subset fun t ht => ?_
    obtain ⟨s, hs, hst⟩ := Metric.mem_closure_iff.mp ht ε hε
    rw [Real.dist_eq, abs_lt] at hst
    exact key s hs ⟨by linarith [hst.1], by linarith [hst.2]⟩
  have huniv : I = univ := IsClopen.eq_univ ⟨hcl, hI⟩ ⟨0, h0⟩
  exact ⟨x, hx0, fun t => hx t (huniv ▸ mem_univ t)⟩

/-- A solution of a field on the whole space that cannot leave a compact set exists for all
times. -/
theorem exists_global_solution [CompleteSpace E] {V : E → E} (hV : ∀ x, ContDiffAt ℝ 1 V x)
    {K : Set E} (hK : IsCompact K) {x₀ : E}
    (htrap : ∀ (I : Set ℝ) (x : ℝ → E), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → x 0 = x₀ →
      (∀ t ∈ I, HasDerivAt x (V (x t)) t) → ∀ t ∈ I, x t ∈ K) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, HasDerivAt x (V (x t)) t := by
  obtain ⟨x, h0, hx⟩ := exists_global_solution_on isOpen_univ (fun x _ => hV x) hK
    (subset_univ K) (mem_univ x₀) fun I x hI hIc h0 hx0 hx =>
      htrap I x hI hIc h0 hx0 fun t ht => (hx t ht).2
  exact ⟨x, h0, fun t => (hx t).2⟩

end Math3.C8
