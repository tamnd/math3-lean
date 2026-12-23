/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Math3.Core

/-!
# C5 Chapter 7: k-Means and Hierarchical Clustering

The statements of Chapter 7 of C5 Data Analysis. The points `x_i` lie in a real inner product
space `E`, such as `ℝ^p`, and are indexed by a finite type `ι` with `n` elements. A cluster is a
`Finset ι`. A partition into at most `k` clusters is a labelling `c : ι → Fin k`: the cluster
`C_j` is the set of the points with the label `j`, and some clusters may be empty. Centres are
`M : Fin k → E`. The mean of the empty cluster is `0`, and it never matters, since `W(∅) = 0`.
Random choices (the seeding of k-means++) are modelled by their probabilities and by averages.

These statements are not stated here: `thm:kmc-plusplus` and `thm:kmc-single-mst`. Of the
partial statements, part 3 of `thm:kmc-lloyd-terminates` (the local minimum) is left out.
-/

namespace Math3.C5

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-! ### The k-means problem -/

/-- The mean `x̄_C = (1/|C|) ∑_{i ∈ C} x_i` of a cluster `C`. -/
noncomputable def kmcMeanBook (x : ι → E) (C : Finset ι) : E :=
  (C.card : ℝ)⁻¹ • ∑ i ∈ C, x i

/-- The sum of squares `W(C) = ∑_{i ∈ C} ‖x_i - x̄_C‖²` of a cluster. -/
noncomputable def kmcWBook (x : ι → E) (C : Finset ι) : ℝ :=
  ∑ i ∈ C, ‖x i - kmcMeanBook x C‖ ^ 2

/-- The cluster `C_j` of a labelling `c`. -/
def kmcClusterBook [Fintype ι] {k : ℕ} (c : ι → Fin k) (j : Fin k) : Finset ι :=
  univ.filter fun i => c i = j

/-- The within-cluster sum of squares `W(𝒞) = W(C_1) + ⋯ + W(C_k)` of a partition. -/
noncomputable def kmcWPartBook [Fintype ι] {k : ℕ} (x : ι → E) (c : ι → Fin k) : ℝ :=
  ∑ j, kmcWBook x (kmcClusterBook c j)

/-- The objective `W(𝒞, M) = ∑_j ∑_{i ∈ C_j} ‖x_i - m_j‖²` of a partition and centres. -/
noncomputable def kmcWCentresBook [Fintype ι] {k : ℕ} (x : ι → E) (c : ι → Fin k)
    (M : Fin k → E) : ℝ :=
  ∑ i, ‖x i - M (c i)‖ ^ 2

/-- The k-means problem: let `x_1, …, x_n ∈ ℝ^p` and `1 ≤ k ≤ n`. For a nonempty set `C` of
indices, the mean is `x̄_C = (1/|C|) ∑_{i ∈ C} x_i`, and `W(C) = ∑_{i ∈ C} ‖x_i - x̄_C‖²`, with
`W(∅) = 0`. The within-cluster sum of squares of a partition `𝒞 = {C_1, …, C_k}` into at most `k`
clusters is `W(𝒞) = W(C_1) + ⋯ + W(C_k)`. For centres `M = (m_1, …, m_k)` we also write
`W(𝒞, M) = ∑_j ∑_{i ∈ C_j} ‖x_i - m_j‖²`. The k-means problem asks for a partition into at most
`k` clusters with the least value `W_k` of `W(𝒞)`.

In Lean: the value `W_k`, the least `W(𝒞)` over the labellings `c : ι → Fin k`. The pieces are
`kmcMeanBook`, `kmcWBook`, `kmcWPartBook` and `kmcWCentresBook`. The least value is attained,
since there are finitely many labellings. -/
@[book "def:kmc-objective"]
noncomputable def kmcOptBook [Fintype ι] (x : ι → E) (k : ℕ) : ℝ :=
  ⨅ c : ι → Fin k, kmcWPartBook x c

/-- The deviations from the mean sum to `0`. -/
theorem kmc_sum_sub_mean (x : ι → E) (C : Finset ι) : ∑ i ∈ C, (x i - kmcMeanBook x C) = 0 := by
  rcases C.eq_empty_or_nonempty with h | h
  · simp [h]
  · have hc : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.card_pos.ne'
    rw [Finset.sum_sub_distrib, Finset.sum_const, kmcMeanBook, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_inv_cancel₀ hc, one_smul, sub_self]

/-- The sum of a nonempty cluster is `|C| x̄_C`. -/
theorem kmc_card_smul_mean (x : ι → E) {C : Finset ι} (h : C.Nonempty) :
    (C.card : ℝ) • kmcMeanBook x C = ∑ i ∈ C, x i := by
  have hc : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.card_pos.ne'
  rw [kmcMeanBook, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- The identity of `prop:kmc-mean`. -/
theorem kmc_mean_identity (y : ι → E) (C : Finset ι) (c : E) :
    ∑ i ∈ C, ‖y i - c‖ ^ 2 =
      ∑ i ∈ C, ‖y i - kmcMeanBook y C‖ ^ 2 + C.card * ‖kmcMeanBook y C - c‖ ^ 2 := by
  have h : ∀ i, ‖y i - c‖ ^ 2 = ‖y i - kmcMeanBook y C‖ ^ 2 +
      2 * inner ℝ (y i - kmcMeanBook y C) (kmcMeanBook y C - c) +
      ‖kmcMeanBook y C - c‖ ^ 2 := by
    intro i
    rw [← norm_add_sq_real, sub_add_sub_cancel]
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, kmc_sum_sub_mean,
    inner_zero_left, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- The mean minimizes the sum of squares: let `y_1, …, y_m ∈ ℝ^p` have the mean `ȳ`. For every
`c ∈ ℝ^p`, `∑_i ‖y_i - c‖² = ∑_i ‖y_i - ȳ‖² + m ‖ȳ - c‖²`. So `c = ȳ` is the only point where the
sum on the left is least.

In Lean: the points `y_i` with `i` in a finite set `C` of `m` indices. The identity holds for
every `C`; the minimality and its uniqueness are stated for `C` nonempty. -/
@[book "prop:kmc-mean"]
theorem kmc_mean_book (y : ι → E) (C : Finset ι) (c : E) :
    ∑ i ∈ C, ‖y i - c‖ ^ 2 =
        ∑ i ∈ C, ‖y i - kmcMeanBook y C‖ ^ 2 + C.card * ‖kmcMeanBook y C - c‖ ^ 2 ∧
      ∑ i ∈ C, ‖y i - kmcMeanBook y C‖ ^ 2 ≤ ∑ i ∈ C, ‖y i - c‖ ^ 2 ∧
      (C.Nonempty → ∑ i ∈ C, ‖y i - c‖ ^ 2 = ∑ i ∈ C, ‖y i - kmcMeanBook y C‖ ^ 2 →
        c = kmcMeanBook y C) := by
  have hid := kmc_mean_identity y C c
  have hnn : 0 ≤ (C.card : ℝ) * ‖kmcMeanBook y C - c‖ ^ 2 := by positivity
  refine ⟨hid, by linarith, fun hC heq => ?_⟩
  have hc : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have h0 : (C.card : ℝ) * ‖kmcMeanBook y C - c‖ ^ 2 = 0 := by linarith
  have h1 : ‖kmcMeanBook y C - c‖ = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hc.ne'
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  exact (sub_eq_zero.mp (norm_eq_zero.mp h1)).symm

/-! ### Voronoi partitions -/

/-- The Voronoi cell `V_j = {x : ‖x - m_j‖ ≤ ‖x - m_l‖ for all l}` of the centre `m_j`. -/
def kmcVoronoiCellBook {k : ℕ} (M : Fin k → E) (j : Fin k) : Set E :=
  {z | ∀ l, ‖z - M j‖ ≤ ‖z - M l‖}

omit [InnerProductSpace ℝ E] in
/-- Every point lies in some Voronoi cell. -/
theorem kmc_cells_nonempty {k : ℕ} [NeZero k] (M : Fin k → E) (z : E) :
    (univ.filter fun j : Fin k => ∀ l, ‖z - M j‖ ≤ ‖z - M l‖).Nonempty := by
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image univ (fun j => ‖z - M j‖) ⟨0, mem_univ 0⟩
  exact ⟨j, by simpa using fun l => hj l (mem_univ l)⟩

/-- Voronoi cells and partition: let `M = (m_1, …, m_k)` be centres in `ℝ^p`. The Voronoi cell of
`m_j` is `V_j = {x ∈ ℝ^p : ‖x - m_j‖ ≤ ‖x - m_l‖ for l = 1, …, k}`. The Voronoi partition of the
points for `M` puts `x_i` in the cluster `C_j` with the least `j` such that `x_i ∈ V_j`. So each
point goes to a nearest centre, with the least index on a tie. We write
`φ(M) = ∑_i min_j ‖x_i - m_j‖²`.

In Lean: the label `j` of a point `z`, the least `j` with `z ∈ V_j` (`kmcVoronoiCellBook`). The
Voronoi partition of the points is `i ↦ kmcVoronoiBook M (x i)`, and `φ` is `kmcPhiBook`. -/
@[book "def:kmc-voronoi"]
noncomputable def kmcVoronoiBook {k : ℕ} [NeZero k] (M : Fin k → E) (z : E) : Fin k :=
  (univ.filter fun j : Fin k => ∀ l, ‖z - M j‖ ≤ ‖z - M l‖).min' (kmc_cells_nonempty M z)

omit [InnerProductSpace ℝ E] in
/-- The Voronoi label of `z` is a nearest centre, and its cell contains `z`. -/
theorem kmcVoronoi_le {k : ℕ} [NeZero k] (M : Fin k → E) (z : E) (l : Fin k) :
    ‖z - M (kmcVoronoiBook M z)‖ ≤ ‖z - M l‖ := by
  have h := Finset.min'_mem _ (kmc_cells_nonempty M z)
  rw [Finset.mem_filter] at h
  exact h.2 l

/-- The function `φ(M) = ∑_i min_j ‖x_i - m_j‖²`. -/
noncomputable def kmcPhiBook [Fintype ι] {k : ℕ} [NeZero k] (x : ι → E) (M : Fin k → E) : ℝ :=
  ∑ i, univ.inf' ⟨0, mem_univ 0⟩ fun j => ‖x i - M j‖ ^ 2

omit [InnerProductSpace ℝ E] in
/-- The minimum in `φ` is attained at the Voronoi label. -/
theorem kmc_inf'_eq {k : ℕ} [NeZero k] (M : Fin k → E) (z : E) :
    (univ.inf' ⟨0, mem_univ 0⟩ fun j => ‖z - M j‖ ^ 2) = ‖z - M (kmcVoronoiBook M z)‖ ^ 2 := by
  refine le_antisymm (Finset.inf'_le _ (mem_univ _)) (Finset.le_inf' _ _ fun l _ => ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (kmcVoronoi_le M z l) 2

omit [InnerProductSpace ℝ E] in
/-- `W(𝒞, M)` as a sum over the clusters. -/
theorem kmc_wcentres_eq [Fintype ι] {k : ℕ} (x : ι → E) (c : ι → Fin k) (M : Fin k → E) :
    kmcWCentresBook x c M = ∑ j, ∑ i ∈ kmcClusterBook c j, ‖x i - M j‖ ^ 2 := by
  rw [kmcWCentresBook, ← Finset.sum_fiberwise univ c]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  rw [kmcClusterBook, Finset.mem_filter] at hi
  rw [hi.2]

/-- `W(𝒞) ≤ W(𝒞, M)` for all centres `M`. -/
theorem kmc_wpart_le [Fintype ι] {k : ℕ} (x : ι → E) (c : ι → Fin k) (M : Fin k → E) :
    kmcWPartBook x c ≤ kmcWCentresBook x c M := by
  rw [kmc_wcentres_eq, kmcWPartBook]
  exact Finset.sum_le_sum fun j _ => (kmc_mean_book x _ (M j)).2.1

/-- `W(𝒞, M) = W(𝒞)` when the centres are the means of the clusters. -/
theorem kmc_wcentres_means [Fintype ι] {k : ℕ} (x : ι → E) (c : ι → Fin k) :
    kmcWCentresBook x c (fun j => kmcMeanBook x (kmcClusterBook c j)) = kmcWPartBook x c := by
  rw [kmc_wcentres_eq]
  rfl

omit [InnerProductSpace ℝ E] in
/-- `φ(M) ≤ W(𝒞, M)` for every partition. -/
theorem kmc_phi_le [Fintype ι] {k : ℕ} [NeZero k] (x : ι → E) (c : ι → Fin k) (M : Fin k → E) :
    kmcPhiBook x M ≤ kmcWCentresBook x c M :=
  Finset.sum_le_sum fun i _ => Finset.inf'_le _ (mem_univ (c i))

omit [InnerProductSpace ℝ E] in
/-- `φ(M) = W(𝒞, M)` for the Voronoi partition. -/
theorem kmc_phi_eq [Fintype ι] {k : ℕ} [NeZero k] (x : ι → E) (M : Fin k → E) :
    kmcWCentresBook x (fun i => kmcVoronoiBook M (x i)) M = kmcPhiBook x M :=
  Finset.sum_congr rfl fun i _ => (kmc_inf'_eq M (x i)).symm

/-- `W_k ≤ φ(M)` for all centres. -/
theorem kmc_opt_le_phi [Fintype ι] {k : ℕ} [NeZero k] (x : ι → E) (M : Fin k → E) :
    kmcOptBook x k ≤ kmcPhiBook x M := by
  rw [← kmc_phi_eq]
  exact (ciInf_le (Set.finite_range _).bddBelow _).trans (kmc_wpart_le x _ M)

/-- The Voronoi partition is best for given centres: let `M = (m_1, …, m_k)` be centres.
1. Every partition `𝒞` into at most `k` clusters has `W(𝒞, M) ≥ φ(M)`, with equality for the
Voronoi partition of `M`.
2. The least value of `φ` over all `M ∈ (ℝ^p)^k` is `W_k`, and the means of the clusters of an
optimal partition attain it.

In Lean: for `k ≥ 1`. Part 2 says that `W_k` is the least element of the range of `φ`, and that
`φ` of the means of the clusters is `W_k` for every partition with `W(𝒞) = W_k`. -/
@[book "prop:kmc-voronoi"]
theorem kmc_voronoi_book [Fintype ι] {k : ℕ} [NeZero k] (x : ι → E) (M : Fin k → E) :
    (∀ c : ι → Fin k, kmcPhiBook x M ≤ kmcWCentresBook x c M) ∧
      kmcWCentresBook x (fun i => kmcVoronoiBook M (x i)) M = kmcPhiBook x M ∧
      IsLeast (Set.range (kmcPhiBook (k := k) x)) (kmcOptBook x k) ∧
      ∀ c : ι → Fin k, kmcWPartBook x c = kmcOptBook x k →
        kmcPhiBook x (fun j => kmcMeanBook x (kmcClusterBook c j)) = kmcOptBook x k := by
  have hmeans : ∀ c : ι → Fin k, kmcWPartBook x c = kmcOptBook x k →
      kmcPhiBook x (fun j => kmcMeanBook x (kmcClusterBook c j)) = kmcOptBook x k := by
    intro c hc
    refine le_antisymm ?_ (kmc_opt_le_phi x _)
    rw [← hc, ← kmc_wcentres_means]
    exact kmc_phi_le x c _
  have : Nonempty (Fin k) := ⟨0⟩
  obtain ⟨c₀, hc₀⟩ := exists_eq_ciInf_of_finite (f := fun c : ι → Fin k => kmcWPartBook x c)
  refine ⟨fun c => kmc_phi_le x c M, kmc_phi_eq x M, ⟨⟨_, hmeans c₀ hc₀⟩, ?_⟩, hmeans⟩
  rintro _ ⟨M', rfl⟩
  exact kmc_opt_le_phi x M'

/-! ### Lloyd's algorithm -/

/-- The assignment step: a point keeps its label when its old centre is among the nearest, and
otherwise takes the least index of a nearest centre. -/
noncomputable def kmcAssignBook {k : ℕ} [NeZero k] (x : ι → E) (M : Fin k → E)
    (c : ι → Fin k) : ι → Fin k :=
  fun i => if ∀ l, ‖x i - M (c i)‖ ≤ ‖x i - M l‖ then c i else kmcVoronoiBook M (x i)

/-- The update step: each centre moves to the mean of its cluster, and the centre of an empty
cluster stays where it is. -/
noncomputable def kmcUpdateBook [Fintype ι] {k : ℕ} (x : ι → E) (c : ι → Fin k)
    (M : Fin k → E) : Fin k → E :=
  fun j => if (kmcClusterBook c j).Nonempty then kmcMeanBook x (kmcClusterBook c j) else M j

/-- Lloyd's algorithm starts from centres `M = (m_1, …, m_k)` and repeats two steps. The
assignment step puts each point in the cluster of a nearest centre. A point keeps its old label
when its old centre is among the nearest ones, and otherwise it takes the least index of a nearest
centre. The update step moves each centre to the mean of its cluster, and the centre of an empty
cluster stays where it is. The algorithm stops when an assignment step changes no label.

In Lean: one round, an assignment step followed by an update step, on the state `(c, M)` of the
labels and the centres. A run from the centres `M` starts from any labels, for instance the
Voronoi partition of `M`; it stops at the first round whose assignment step returns `c`. -/
@[book "def:kmc-lloyd"]
noncomputable def kmcLloydStepBook [Fintype ι] {k : ℕ} [NeZero k] (x : ι → E)
    (s : (ι → Fin k) × (Fin k → E)) : (ι → Fin k) × (Fin k → E) :=
  (kmcAssignBook x s.2 s.1, kmcUpdateBook x (kmcAssignBook x s.2 s.1) s.2)

omit [InnerProductSpace ℝ E] in
/-- The assignment step does not move a point away from its centre, and it moves it strictly
closer when it changes its label. -/
theorem kmc_assign_le {k : ℕ} [NeZero k] (x : ι → E) (M : Fin k → E) (c : ι → Fin k) (i : ι) :
    ‖x i - M (kmcAssignBook x M c i)‖ ≤ ‖x i - M (c i)‖ ∧
      (kmcAssignBook x M c i ≠ c i →
        ‖x i - M (kmcAssignBook x M c i)‖ < ‖x i - M (c i)‖) := by
  unfold kmcAssignBook
  by_cases h : ∀ l, ‖x i - M (c i)‖ ≤ ‖x i - M l‖
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact ⟨le_rfl, fun h' => absurd rfl h'⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    obtain ⟨l, hl⟩ : ∃ l, ‖x i - M l‖ < ‖x i - M (c i)‖ := by
      by_contra hne
      exact h fun l => not_lt.mp fun hlt => hne ⟨l, hlt⟩
    have hlt := (kmcVoronoi_le M (x i) l).trans_lt hl
    exact ⟨hlt.le, fun _ => hlt⟩

/-- The update step does not raise the objective. -/
theorem kmc_update_le [Fintype ι] {k : ℕ} (x : ι → E) (c : ι → Fin k) (M : Fin k → E) :
    kmcWCentresBook x c (kmcUpdateBook x c M) ≤ kmcWCentresBook x c M := by
  rw [kmc_wcentres_eq, kmc_wcentres_eq]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : (kmcClusterBook c j).Nonempty
  · simp only [kmcUpdateBook, h, ↓reduceIte]
    exact (kmc_mean_book x _ (M j)).2.1
  · simp only [kmcUpdateBook, h, ↓reduceIte, le_refl]

/-- After an update step the objective is `W(𝒞)`. -/
theorem kmc_update_eq [Fintype ι] {k : ℕ} (x : ι → E) (c : ι → Fin k) (M : Fin k → E) :
    kmcWCentresBook x c (kmcUpdateBook x c M) = kmcWPartBook x c := by
  rw [kmc_wcentres_eq, kmcWPartBook]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (kmcClusterBook c j).Nonempty
  · simp only [kmcUpdateBook, h, ↓reduceIte, kmcWBook]
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h, kmcWBook]

/-- The objective `W(𝒞, M)` of a state `(c, M)`. -/
noncomputable def kmcWStateBook [Fintype ι] {k : ℕ} (x : ι → E)
    (s : (ι → Fin k) × (Fin k → E)) : ℝ :=
  kmcWCentresBook x s.1 s.2

/-- One round does not raise the objective, and lowers it when a label changes. -/
theorem kmc_step_le [Fintype ι] {k : ℕ} [NeZero k] (x : ι → E)
    (s : (ι → Fin k) × (Fin k → E)) :
    kmcWStateBook x (kmcLloydStepBook x s) ≤ kmcWStateBook x s ∧
      ((kmcLloydStepBook x s).1 ≠ s.1 →
        kmcWStateBook x (kmcLloydStepBook x s) < kmcWStateBook x s) := by
  have hup := kmc_update_le x (kmcAssignBook x s.2 s.1) s.2
  have hle : ∀ i, ‖x i - s.2 (kmcAssignBook x s.2 s.1 i)‖ ^ 2 ≤ ‖x i - s.2 (s.1 i)‖ ^ 2 :=
    fun i => pow_le_pow_left₀ (norm_nonneg _) (kmc_assign_le x s.2 s.1 i).1 2
  have hA : kmcWCentresBook x (kmcAssignBook x s.2 s.1) s.2 ≤ kmcWCentresBook x s.1 s.2 :=
    Finset.sum_le_sum fun i _ => hle i
  refine ⟨hup.trans hA, fun hne => hup.trans_lt ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, kmcAssignBook x s.2 s.1 i ≠ s.1 i := by
    by_contra hall
    exact hne (funext fun i => not_not.mp fun h => hall ⟨i, h⟩)
  refine Finset.sum_lt_sum (fun i _ => hle i) ⟨i, mem_univ i, ?_⟩
  exact pow_lt_pow_left₀ ((kmc_assign_le x s.2 s.1 i).2 hi) (norm_nonneg _) two_ne_zero

/-- A state just after an update step, whose next assignment step changes no label, is fixed. -/
theorem kmc_step_fixed [Fintype ι] {k : ℕ} [NeZero k] (x : ι → E) (c : ι → Fin k)
    (M₀ : Fin k → E) (h : (kmcLloydStepBook x (c, kmcUpdateBook x c M₀)).1 = c) :
    kmcLloydStepBook x (c, kmcUpdateBook x c M₀) = (c, kmcUpdateBook x c M₀) := by
  have h' : kmcAssignBook x (kmcUpdateBook x c M₀) c = c := h
  have hu : kmcUpdateBook x c (kmcUpdateBook x c M₀) = kmcUpdateBook x c M₀ := by
    funext j
    by_cases hj : (kmcClusterBook c j).Nonempty <;> simp [kmcUpdateBook, hj]
  simp only [kmcLloydStepBook, h', hu]

/-- The state of Lloyd's algorithm after `t` rounds from the state `s₀`. -/
noncomputable def kmcLloydRunBook [Fintype ι] {k : ℕ} [NeZero k] (x : ι → E)
    (s₀ : (ι → Fin k) × (Fin k → E)) (t : ℕ) : (ι → Fin k) × (Fin k → E) :=
  (kmcLloydStepBook x)^[t] s₀

theorem kmcLloydRun_succ [Fintype ι] {k : ℕ} [NeZero k] (x : ι → E)
    (s₀ : (ι → Fin k) × (Fin k → E)) (t : ℕ) :
    kmcLloydRunBook x s₀ (t + 1) = kmcLloydStepBook x (kmcLloydRunBook x s₀ t) :=
  Function.iterate_succ_apply' _ _ _

/-- After an update step the objective of the state is `W(𝒞)`. -/
theorem kmc_wstate_run [Fintype ι] {k : ℕ} [NeZero k] (x : ι → E)
    (s₀ : (ι → Fin k) × (Fin k → E)) (t : ℕ) :
    kmcWStateBook x (kmcLloydRunBook x s₀ (t + 1)) =
      kmcWPartBook x (kmcLloydRunBook x s₀ (t + 1)).1 := by
  rw [kmcLloydRun_succ]
  exact kmc_update_eq x _ _

/-- Lloyd's algorithm stops at a local minimum: run Lloyd's algorithm from any centres, and let
`W^t = W(𝒞^t, M^t)` be the objective after update step `t`.
1. `W^{t+1} ≤ W^t` for every `t`, and `W^{t+1} < W^t` when the assignment step between them
changes a label.
2. The algorithm stops after at most `k^n` steps, at a partition that no step changes.
3. Let `M` be the final centres. If no point has two nearest centres in `M`, then `M` is a local
minimum of `φ`, with the distance `max_j ‖m'_j - m_j‖`. If moreover no cluster is empty, then
`φ(M') > φ(M)` for all `M' ≠ M` near `M`.

In Lean: parts 1 and 2, for `k ≥ 1` and any start state `s₀ = (c, M)`. In part 2, for some `t ≤ k^n`
the state after round `t + 1` is fixed by a round.

Partial: Part 3, that the final centres are a local minimum of `φ` when no point has two nearest
centres, is left out. -/
@[book "thm:kmc-lloyd-terminates"]
theorem kmc_lloyd_terminates_book [Fintype ι] {k : ℕ} [NeZero k] (x : ι → E)
    (s₀ : (ι → Fin k) × (Fin k → E)) :
    (∀ t, kmcWStateBook x (kmcLloydRunBook x s₀ (t + 1)) ≤
        kmcWStateBook x (kmcLloydRunBook x s₀ t) ∧
      ((kmcLloydRunBook x s₀ (t + 1)).1 ≠ (kmcLloydRunBook x s₀ t).1 →
        kmcWStateBook x (kmcLloydRunBook x s₀ (t + 1)) <
          kmcWStateBook x (kmcLloydRunBook x s₀ t))) ∧
      ∃ t ≤ k ^ Fintype.card ι, kmcLloydStepBook x (kmcLloydRunBook x s₀ (t + 1)) =
        kmcLloydRunBook x s₀ (t + 1) := by
  refine ⟨fun t => ?_, ?_⟩
  · rw [kmcLloydRun_succ]
    exact kmc_step_le x _
  · classical
    by_contra hcon
    have hch : ∀ t ≤ k ^ Fintype.card ι, (kmcLloydStepBook x (kmcLloydRunBook x s₀ (t + 1))).1 ≠
        (kmcLloydRunBook x s₀ (t + 1)).1 := by
      intro t ht heq
      have hs : kmcLloydRunBook x s₀ (t + 1) = ((kmcLloydRunBook x s₀ (t + 1)).1,
          kmcUpdateBook x (kmcLloydRunBook x s₀ (t + 1)).1 (kmcLloydRunBook x s₀ t).2) := by
        rw [kmcLloydRun_succ]
        rfl
      apply hcon ⟨t, ht, ?_⟩
      rw [hs] at heq ⊢
      exact kmc_step_fixed x _ _ heq
    have hW : ∀ t ≤ k ^ Fintype.card ι, kmcWPartBook x (kmcLloydRunBook x s₀ (t + 1 + 1)).1 <
        kmcWPartBook x (kmcLloydRunBook x s₀ (t + 1)).1 := by
      intro t ht
      have h1 := (kmc_step_le x (kmcLloydRunBook x s₀ (t + 1))).2 (hch t ht)
      rw [← kmcLloydRun_succ, kmc_wstate_run, kmc_wstate_run] at h1
      exact h1
    let g : Fin (k ^ Fintype.card ι + 1) → ι → Fin k := fun i => (kmcLloydRunBook x s₀ (i + 1)).1
    have hanti : StrictAnti fun i => kmcWPartBook x (g i) := by
      rw [Fin.strictAnti_iff_succ_lt]
      intro i
      simp only [g, Fin.val_succ, Fin.val_castSucc]
      exact hW i i.isLt.le
    have hinj : Function.Injective g := fun a b hab =>
      hanti.injective (congrArg (kmcWPartBook x) hab)
    have hcard := Fintype.card_le_of_injective g hinj
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin] at hcard
    omega

/-! ### k-means++ seeding -/

/-- The distance `D(z) = min_{m ∈ M} ‖z - m‖` from a point to a nonempty set of centres. -/
noncomputable def kmcDBook (M : Finset E) (hM : M.Nonempty) (z : E) : ℝ :=
  M.inf' hM fun m => ‖z - m‖

/-- k-means++ seeding: let `M` be a nonempty set of centres. For a point `x` let
`D(x) = min_{m ∈ M} ‖x - m‖`. The seeding k-means++ chooses `k` centres from the points. The first
centre is a point chosen uniformly. While fewer than `k` centres are chosen, the next centre is
`x_i` with the probability `D(x_i)² / ∑_l D(x_l)²`, where `D` refers to the centres chosen so far.
This rule is called `D²` sampling.

In Lean: the probability of `x_i` under `D²` sampling from the centres `M` chosen so far
(`kmcDBook` is `D`). The random process of the seeding is not built. -/
@[book "def:kmc-plusplus"]
noncomputable def kmcD2ProbBook [Fintype ι] (x : ι → E) (M : Finset E) (hM : M.Nonempty)
    (i : ι) : ℝ :=
  kmcDBook M hM (x i) ^ 2 / ∑ l, kmcDBook M hM (x l) ^ 2

/-- The first centre: let `A` be a nonempty set of indices, and let `a` be chosen uniformly from
`A`. Then `E φ_A({x_a}) = 2 W(A)`.

In Lean: `φ_A(M) = ∑_{i ∈ A} D(x_i)²`, and the expectation over the uniform `a ∈ A` is the
average `(1/|A|) ∑_{a ∈ A}`. -/
@[book "lem:kmc-first-centre"]
theorem kmc_first_centre_book (x : ι → E) (A : Finset ι) (hA : A.Nonempty) :
    (A.card : ℝ)⁻¹ * ∑ a ∈ A, ∑ i ∈ A, kmcDBook {x a} (singleton_nonempty _) (x i) ^ 2 =
      2 * kmcWBook x A := by
  have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have h1 : ∀ a ∈ A, ∑ i ∈ A, kmcDBook {x a} (singleton_nonempty _) (x i) ^ 2 =
      kmcWBook x A + A.card * ‖x a - kmcMeanBook x A‖ ^ 2 := by
    intro a _
    simp only [kmcDBook, Finset.inf'_singleton]
    rw [kmc_mean_identity x A (x a), norm_sub_rev, kmcWBook]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← kmcWBook]
  field_simp
  ring

omit [InnerProductSpace ℝ E] in
/-- `D` is 1-Lipschitz: `D(y) ≤ ‖y - z‖ + D(z)`. -/
theorem kmc_D_le (M : Finset E) (hM : M.Nonempty) (y z : E) :
    kmcDBook M hM y ≤ ‖y - z‖ + kmcDBook M hM z := by
  have hm : ∀ m ∈ M, kmcDBook M hM y - ‖y - z‖ ≤ ‖z - m‖ := fun m hm => by
    have h1 : kmcDBook M hM y ≤ ‖y - m‖ := Finset.inf'_le (fun m => ‖y - m‖) hm
    have h2 := norm_sub_le_norm_sub_add_norm_sub y z m
    linarith
  have h : kmcDBook M hM y - ‖y - z‖ ≤ kmcDBook M hM z := Finset.le_inf' hM _ hm
  linarith

omit [InnerProductSpace ℝ E] in
theorem kmc_D_nonneg (M : Finset E) (hM : M.Nonempty) (z : E) : 0 ≤ kmcDBook M hM z :=
  Finset.le_inf' hM _ fun _ _ => norm_nonneg _

/-- The arithmetic step of `lem:kmc-uncovered-cluster` for one choice `a`. -/
theorem kmc_uncovered_aux {n Da S P Ea : ℝ} (hn : 0 < n) (hS : 0 < S) (hP0 : 0 ≤ P)
    (hE0 : 0 ≤ Ea) (htri : n * Da ≤ 2 * S + 2 * Ea) (hP1 : P ≤ Ea) (hP2 : P ≤ S) :
    Da / S * P ≤ 4 / n * Ea := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hS, show 4 / n * Ea * S = 4 * Ea * S / n by ring,
    le_div_iff₀ hn]
  nlinarith [mul_le_mul_of_nonneg_right htri hP0, mul_le_mul_of_nonneg_left hP1 hS.le,
    mul_le_mul_of_nonneg_left hP2 hE0]

/-- A cluster without a centre: let `M` be a set of centres and `A` a set of indices with
`∑_{i ∈ A} D(x_i)² > 0`. Choose `a ∈ A` with the probability `D(x_a)² / ∑_{i ∈ A} D(x_i)²`.
Then `E φ_A(M ∪ {x_a}) ≤ 8 W(A)`.

In Lean: `φ_A(M) = ∑_{i ∈ A} D(x_i)²`, and the expectation is the sum over `a ∈ A` weighted by
the probabilities of `D²` sampling. -/
@[book "lem:kmc-uncovered-cluster"]
theorem kmc_uncovered_cluster_book [DecidableEq E] (x : ι → E) (M : Finset E) (hM : M.Nonempty)
    (A : Finset ι) (hA : 0 < ∑ i ∈ A, kmcDBook M hM (x i) ^ 2) :
    ∑ a ∈ A, kmcDBook M hM (x a) ^ 2 / (∑ l ∈ A, kmcDBook M hM (x l) ^ 2) *
        ∑ i ∈ A, kmcDBook (insert (x a) M) (M.insert_nonempty _) (x i) ^ 2 ≤
      8 * kmcWBook x A := by
  have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rintro rfl; simp at hA)
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
  have hsing : ∀ a i, kmcDBook {x a} (singleton_nonempty _) (x i) = ‖x i - x a‖ := fun a i => by
    simp only [kmcDBook, Finset.inf'_singleton]
  have hterm : ∀ a ∈ A, kmcDBook M hM (x a) ^ 2 / (∑ l ∈ A, kmcDBook M hM (x l) ^ 2) *
      ∑ i ∈ A, kmcDBook (insert (x a) M) (M.insert_nonempty _) (x i) ^ 2 ≤
      4 / A.card * ∑ i ∈ A, kmcDBook {x a} (singleton_nonempty _) (x i) ^ 2 := by
    intro a _
    refine kmc_uncovered_aux hn hA (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (Finset.sum_nonneg fun i _ => sq_nonneg _) ?_ ?_ ?_
    · have h : ∀ i ∈ A, kmcDBook M hM (x a) ^ 2 ≤
          2 * kmcDBook M hM (x i) ^ 2 + 2 * kmcDBook {x a} (singleton_nonempty _) (x i) ^ 2 :=
        fun i _ => by
          have h1 := kmc_D_le M hM (x a) (x i)
          have h2 := pow_le_pow_left₀ (kmc_D_nonneg M hM (x a)) h1 2
          rw [hsing, norm_sub_rev (x i)]
          nlinarith [sq_nonneg (‖x a - x i‖ - kmcDBook M hM (x i))]
      have := Finset.sum_le_sum h
      rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum] at this
      exact this
    · refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (kmc_D_nonneg _ _ _) ?_ 2
      rw [hsing]
      exact Finset.inf'_le (fun m => ‖x i - m‖) (mem_insert_self _ _)
    · refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (kmc_D_nonneg _ _ _) ?_ 2
      exact Finset.le_inf' hM (fun m => ‖x i - m‖) fun m hm =>
        Finset.inf'_le (fun m => ‖x i - m‖) (mem_insert_of_mem hm)
  calc _ ≤ ∑ a ∈ A, 4 / A.card * ∑ i ∈ A, kmcDBook {x a} (singleton_nonempty _) (x i) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = 4 * ((A.card : ℝ)⁻¹ *
          ∑ a ∈ A, ∑ i ∈ A, kmcDBook {x a} (singleton_nonempty _) (x i) ^ 2) := by
      rw [← Finset.mul_sum]; ring
    _ = 8 * kmcWBook x A := by rw [kmc_first_centre_book x A hne]; ring

/-! ### Hierarchical clustering -/

/-- The four linkage criteria. -/
inductive KmcLinkageBook
  /-- Single linkage. -/
  | single
  /-- Complete linkage. -/
  | complete
  /-- Average linkage. -/
  | average
  /-- Ward linkage. -/
  | ward

/-- Linkage criteria: a linkage criterion gives the dissimilarity `d(A, B)` of two disjoint
nonempty clusters. With `e_{il} = ‖x_i - x_l‖`:
1. single linkage: `d(A, B) = min {e_{il} : i ∈ A, l ∈ B}`;
2. complete linkage: `d(A, B) = max {e_{il} : i ∈ A, l ∈ B}`;
3. average linkage: `d(A, B) = (1/(ab)) ∑_{i ∈ A} ∑_{l ∈ B} e_{il}`;
4. Ward linkage: `d(A, B) = W(A ∪ B) - W(A) - W(B)`, the increase of the within-cluster sum of
squares when `A` and `B` join.

In Lean: `a = |A|` and `b = |B|`. The minimum and the maximum are `0` when a cluster is empty;
the statements only use nonempty clusters. -/
@[book "def:kmc-linkage"]
noncomputable def kmcLinkBook [DecidableEq ι] (x : ι → E) : KmcLinkageBook → Finset ι → Finset ι → ℝ
  | .single, A, B =>
    if h : (A ×ˢ B).Nonempty then (A ×ˢ B).inf' h fun q => ‖x q.1 - x q.2‖ else 0
  | .complete, A, B =>
    if h : (A ×ˢ B).Nonempty then (A ×ˢ B).sup' h fun q => ‖x q.1 - x q.2‖ else 0
  | .average, A, B => ((A.card : ℝ) * B.card)⁻¹ * ∑ i ∈ A, ∑ l ∈ B, ‖x i - x l‖
  | .ward, A, B => kmcWBook x (A ∪ B) - kmcWBook x A - kmcWBook x B

/-- `‖r v‖² = r² ‖v‖²`. -/
theorem kmc_norm_smul_sq (r : ℝ) (v : E) : ‖r • v‖ ^ 2 = r ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The mean of a union of two disjoint nonempty clusters. -/
theorem kmc_mean_union [DecidableEq ι] (x : ι → E) {A B : Finset ι} (hAB : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ((A.card : ℝ) + B.card) • kmcMeanBook x (A ∪ B) =
      (A.card : ℝ) • kmcMeanBook x A + (B.card : ℝ) • kmcMeanBook x B := by
  have h := kmc_card_smul_mean x (hA.mono (subset_union_left (s₂ := B)))
  rw [card_union_of_disjoint hAB, Nat.cast_add, Finset.sum_union hAB] at h
  rw [h, kmc_card_smul_mean x hA, kmc_card_smul_mean x hB]

/-- The cost of a Ward merge: let `A` and `B` be disjoint nonempty clusters. Then
`W(A ∪ B) - W(A) - W(B) = (a b / (a + b)) ‖ā - b̄‖²`.

In Lean: `a = |A|`, `b = |B|`, and `ā`, `b̄` are the means of the clusters. -/
@[book "prop:kmc-ward"]
theorem kmc_ward_book [DecidableEq ι] (x : ι → E) {A B : Finset ι} (hAB : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    kmcWBook x (A ∪ B) - kmcWBook x A - kmcWBook x B =
      (A.card : ℝ) * B.card / (A.card + B.card) * ‖kmcMeanBook x A - kmcMeanBook x B‖ ^ 2 := by
  set a : ℝ := (A.card : ℝ) with ha_def
  set b : ℝ := (B.card : ℝ) with hb_def
  set m := kmcMeanBook x (A ∪ B) with hm_def
  set mA := kmcMeanBook x A
  set mB := kmcMeanBook x B
  have ha : 0 < a := Nat.cast_pos.mpr hA.card_pos
  have hb : 0 < b := Nat.cast_pos.mpr hB.card_pos
  have hab : a + b ≠ 0 := by positivity
  have hu := kmc_mean_union x hAB hA hB
  have e1 : mA - m = (b / (a + b)) • (mA - mB) := by
    have h : (a + b) • (mA - m) = b • (mA - mB) := by
      rw [smul_sub, hu, add_smul, smul_sub]
      abel
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hab, one_smul]
  have e2 : mB - m = (a / (a + b)) • (mB - mA) := by
    have h : (a + b) • (mB - m) = a • (mB - mA) := by
      rw [smul_sub, hu, add_smul, smul_sub]
      abel
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hab, one_smul]
  have hW : kmcWBook x (A ∪ B) = kmcWBook x A + a * ‖mA - m‖ ^ 2 +
      (kmcWBook x B + b * ‖mB - m‖ ^ 2) := by
    rw [kmcWBook, Finset.sum_union hAB, kmc_mean_identity x A m, kmc_mean_identity x B m]
    rfl
  rw [hW, e1, e2, kmc_norm_smul_sq, kmc_norm_smul_sq, norm_sub_rev mB mA]
  field_simp
  ring

/-- `min a b = (a + b)/2 - |a - b|/2`. -/
theorem kmc_min_eq (u v : ℝ) : min u v = u / 2 + v / 2 - |u - v| / 2 := by
  have h1 := min_add_max u v
  have h2 := max_sub_min_eq_abs' u v
  linarith

/-- `max a b = (a + b)/2 + |a - b|/2`. -/
theorem kmc_max_eq (u v : ℝ) : max u v = u / 2 + v / 2 + |u - v| / 2 := by
  have h1 := min_add_max u v
  have h2 := max_sub_min_eq_abs' u v
  linarith

/-- The Lance-Williams update: let `A`, `B` and `C` be disjoint nonempty clusters with `a`, `b`
and `c` points. For each linkage,
`d(A ∪ B, C) = α_A d(A, C) + α_B d(B, C) + β d(A, B) + γ |d(A, C) - d(B, C)|`, with the following
coefficients. Single linkage: `α_A = α_B = 1/2`, `β = 0`, `γ = -1/2`. Complete linkage:
`α_A = α_B = 1/2`, `β = 0`, `γ = 1/2`. Average linkage: `α_A = a/(a + b)`, `α_B = b/(a + b)`,
`β = γ = 0`. Ward linkage: `α_A = (a + c)/(a + b + c)`, `α_B = (b + c)/(a + b + c)`,
`β = -c/(a + b + c)`, `γ = 0`.

In Lean: the four identities. A term with the coefficient `0` is not written. -/
@[book "thm:kmc-lance-williams"]
theorem kmc_lance_williams_book [DecidableEq ι] (x : ι → E) {A B C : Finset ι} (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) :
    kmcLinkBook x .single (A ∪ B) C = 1 / 2 * kmcLinkBook x .single A C +
        1 / 2 * kmcLinkBook x .single B C -
        1 / 2 * |kmcLinkBook x .single A C - kmcLinkBook x .single B C| ∧
      kmcLinkBook x .complete (A ∪ B) C = 1 / 2 * kmcLinkBook x .complete A C +
        1 / 2 * kmcLinkBook x .complete B C +
        1 / 2 * |kmcLinkBook x .complete A C - kmcLinkBook x .complete B C| ∧
      kmcLinkBook x .average (A ∪ B) C =
        A.card / (A.card + B.card) * kmcLinkBook x .average A C +
          B.card / (A.card + B.card) * kmcLinkBook x .average B C ∧
      kmcLinkBook x .ward (A ∪ B) C =
        (A.card + C.card) / (A.card + B.card + C.card) * kmcLinkBook x .ward A C +
          (B.card + C.card) / (A.card + B.card + C.card) * kmcLinkBook x .ward B C -
          C.card / (A.card + B.card + C.card) * kmcLinkBook x .ward A B := by
  have hAC' : (A ×ˢ C).Nonempty := hA.product hC
  have hBC' : (B ×ˢ C).Nonempty := hB.product hC
  have hABC' : ((A ∪ B) ×ˢ C).Nonempty := (hA.mono subset_union_left).product hC
  have emin : ∀ u v : ℝ, u ⊓ v = min u v := fun _ _ => rfl
  have emax : ∀ u v : ℝ, u ⊔ v = max u v := fun _ _ => rfl
  have hU : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hAC, hBC⟩
  have ha : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hb : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hc : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [kmcLinkBook, hAC', hBC', hABC', ↓reduceDIte]
    rw [Finset.inf'_congr hABC' union_product (fun _ _ => rfl), Finset.inf'_union hAC' hBC',
      emin, kmc_min_eq]
    ring
  · simp only [kmcLinkBook, hAC', hBC', hABC', ↓reduceDIte]
    rw [Finset.sup'_congr hABC' union_product (fun _ _ => rfl), Finset.sup'_union hAC' hBC',
      emax, kmc_max_eq]
    ring
  · simp only [kmcLinkBook]
    rw [Finset.sum_union hAB, card_union_of_disjoint hAB, Nat.cast_add]
    field_simp
  · simp only [kmcLinkBook]
    rw [kmc_ward_book x hU (hA.mono subset_union_left) hC, kmc_ward_book x hAC hA hC,
      kmc_ward_book x hBC hB hC, kmc_ward_book x hAB hA hB, card_union_of_disjoint hAB,
      Nat.cast_add]
    set a : ℝ := (A.card : ℝ)
    set b : ℝ := (B.card : ℝ)
    set c : ℝ := (C.card : ℝ)
    have hab : a + b ≠ 0 := by positivity
    have hm : kmcMeanBook x (A ∪ B) - kmcMeanBook x C = (a + b)⁻¹ •
        (a • (kmcMeanBook x A - kmcMeanBook x C) + b • (kmcMeanBook x B - kmcMeanBook x C)) := by
      have hu := kmc_mean_union x hAB hA hB
      have h : (a + b) • (kmcMeanBook x (A ∪ B) - kmcMeanBook x C) =
          a • (kmcMeanBook x A - kmcMeanBook x C) + b • (kmcMeanBook x B - kmcMeanBook x C) := by
        rw [smul_sub, hu, add_smul, smul_sub, smul_sub]
        abel
      rw [← h, smul_smul, inv_mul_cancel₀ hab, one_smul]
    have hd : kmcMeanBook x A - kmcMeanBook x B =
        (kmcMeanBook x A - kmcMeanBook x C) - (kmcMeanBook x B - kmcMeanBook x C) :=
      (sub_sub_sub_cancel_right _ _ _).symm
    set u := kmcMeanBook x A - kmcMeanBook x C
    set v := kmcMeanBook x B - kmcMeanBook x C
    clear_value u v
    rw [hm, hd, kmc_norm_smul_sq, norm_add_sq_real, norm_sub_sq_real, kmc_norm_smul_sq,
      kmc_norm_smul_sq, real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring

/-- The average dissimilarity `(1/|C|) ∑_{l ∈ C} e_{il}` of a point to a cluster. -/
noncomputable def kmcAvgDistBook (x : ι → E) (i : ι) (C : Finset ι) : ℝ :=
  (C.card : ℝ)⁻¹ * ∑ l ∈ C, ‖x i - x l‖

/-- Silhouette: let `𝒞` be a partition with at least two nonempty clusters, and let `x_i` lie in
the cluster `C`. If `|C| = 1`, then `s(i) = 0`. Otherwise let
`a(i) = (1/(|C| - 1)) ∑_{l ∈ C, l ≠ i} e_{il}` and `b(i) = min_{C' ≠ C} (1/|C'|) ∑_{l ∈ C'} e_{il}`,
with the minimum over the other nonempty clusters, and `s(i) = (b(i) - a(i)) / max(a(i), b(i))`.
The number `s(i)` is the silhouette of `x_i`. The mean of the silhouettes of all points is the
silhouette coefficient of `𝒞`.

In Lean: the silhouette `s(i)` for a labelling `c`; the silhouette coefficient is
`kmcSilhouetteCoeffBook`. When there is no other nonempty cluster, `b(i)` is `0`. -/
@[book "def:kmc-silhouette"]
noncomputable def kmcSilhouetteBook [Fintype ι] [DecidableEq ι] {k : ℕ} (x : ι → E)
    (c : ι → Fin k) (i : ι) : ℝ :=
  if (kmcClusterBook c (c i)).card = 1 then 0 else
    let a := (((kmcClusterBook c (c i)).card : ℝ) - 1)⁻¹ *
      ∑ l ∈ (kmcClusterBook c (c i)).erase i, ‖x i - x l‖
    let others := univ.filter fun j => j ≠ c i ∧ (kmcClusterBook c j).Nonempty
    let b := if h : others.Nonempty then
      others.inf' h fun j => kmcAvgDistBook x i (kmcClusterBook c j) else 0
    (b - a) / max a b

/-- The silhouette coefficient, the mean of the silhouettes of all points. -/
noncomputable def kmcSilhouetteCoeffBook [Fintype ι] [DecidableEq ι] {k : ℕ} (x : ι → E)
    (c : ι → Fin k) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, kmcSilhouetteBook x c i

/-- Adjusted Rand index: let `𝒰 = {U_1, …, U_r}` and `𝒱 = {V_1, …, V_s}` be partitions of the same
`n` points, and let `n_{ab} = |U_a ∩ V_b|`, `u_a = |U_a|` and `v_b = |V_b|`. Let
`I = ∑_{a,b} C(n_{ab}, 2)`, `R = ∑_a C(u_a, 2)`, `K = ∑_b C(v_b, 2)` and `E = R K / C(n, 2)`. The
adjusted Rand index is `ARI(𝒰, 𝒱) = (I - E) / ((R + K)/2 - E)`, with `ARI = 1` when the
denominator is `0`.

In Lean: the partitions are labellings `u : ι → Fin r` and `v : ι → Fin s`; empty blocks add
nothing to the sums. -/
@[book "def:kmc-ari"]
noncomputable def kmcAriBook [Fintype ι] {r s : ℕ} (u : ι → Fin r) (v : ι → Fin s) : ℝ :=
  let I : ℝ := ∑ a, ∑ b, (((univ.filter fun i => u i = a ∧ v i = b).card.choose 2 : ℕ) : ℝ)
  let R : ℝ := ∑ a, (((univ.filter fun i => u i = a).card.choose 2 : ℕ) : ℝ)
  let K : ℝ := ∑ b, (((univ.filter fun i => v i = b).card.choose 2 : ℕ) : ℝ)
  let Ex : ℝ := R * K / ((Fintype.card ι).choose 2 : ℕ)
  if (R + K) / 2 - Ex = 0 then 1 else (I - Ex) / ((R + K) / 2 - Ex)

/-! ### The limits of clustering -/

/-- A distance function on a finite set `S`: `d(i, j) = d(j, i) ≥ 0`, with `d(i, j) = 0` exactly
when `i = j`. -/
def KmcIsDistBook {S : Type*} (d : S → S → ℝ) : Prop :=
  ∀ i j, d i j = d j i ∧ (d i j = 0 ↔ i = j) ∧ 0 ≤ d i j

/-- Kleinberg: for `n ≥ 2`, no clustering function on a set of `n` points is scale invariant,
rich and consistent.

In Lean: a clustering function `f` takes a distance function on `S` to a partition of `S`, a
`Setoid S`. It is scale invariant if `f(α d) = f(d)` for `α > 0`; rich if every partition is
`f(d)` for some distance `d`; consistent if `f(d') = f(d)` whenever `d'` is at most `d` within the
clusters of `f(d)` and at least `d` between them. -/
@[book "thm:kmc-kleinberg"]
theorem kmc_kleinberg_book {S : Type*} [Fintype S] (hS : 2 ≤ Fintype.card S)
    (f : (S → S → ℝ) → Setoid S) :
    ¬ ((∀ d, KmcIsDistBook d → ∀ α : ℝ, 0 < α → f (α • d) = f d) ∧
      (∀ Γ : Setoid S, ∃ d, KmcIsDistBook d ∧ f d = Γ) ∧
      ∀ d d', KmcIsDistBook d → KmcIsDistBook d' → (∀ i j, f d i j → d' i j ≤ d i j) →
        (∀ i j, ¬ f d i j → d i j ≤ d' i j) → f d' = f d) := by
  classical
  rintro ⟨hscale, hrich, hcons⟩
  let Γ1 : Setoid S := ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
  let Γ0 : Setoid S := ⟨Eq, eq_equivalence⟩
  obtain ⟨d1, hd1, hf1⟩ := hrich Γ1
  obtain ⟨d0, hd0, hf0⟩ := hrich Γ0
  obtain ⟨i0⟩ : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j0, hj0⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i0
  let P : Finset (S × S) := univ.filter fun q => q.1 ≠ q.2
  have hP : P.Nonempty := ⟨(j0, i0), by simp [P, hj0]⟩
  let α := P.inf' hP fun q => d1 q.1 q.2 / (d0 q.1 q.2 + 1)
  have hpos : ∀ q ∈ P, 0 < d1 q.1 q.2 / (d0 q.1 q.2 + 1) := by
    intro q hq
    have hne : q.1 ≠ q.2 := (mem_filter.mp hq).2
    have h1 : d1 q.1 q.2 ≠ 0 := fun h => hne ((hd1 q.1 q.2).2.1.mp h)
    have h2 := (hd1 q.1 q.2).2.2
    have h3 := (hd0 q.1 q.2).2.2
    exact div_pos (lt_of_le_of_ne h2 (Ne.symm h1)) (by linarith)
  have hα : 0 < α := (Finset.lt_inf'_iff hP).mpr hpos
  have hbound : ∀ i j, (α • d0) i j ≤ d1 i j := by
    intro i j
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · rw [(hd0 i j).2.1.mpr hij, (hd1 i j).2.1.mpr hij, mul_zero]
    · have hle : α ≤ d1 i j / (d0 i j + 1) :=
        Finset.inf'_le (fun q : S × S => d1 q.1 q.2 / (d0 q.1 q.2 + 1))
          (b := (i, j)) (by simp [P, hij])
      have h3 := (hd0 i j).2.2
      rw [le_div_iff₀ (by linarith)] at hle
      nlinarith
  have hdist : KmcIsDistBook (α • d0) := by
    intro i j
    simp only [Pi.smul_apply, smul_eq_mul]
    refine ⟨by rw [(hd0 i j).1], ?_, mul_nonneg hα.le (hd0 i j).2.2⟩
    rw [mul_eq_zero, (hd0 i j).2.1]
    exact ⟨fun h => h.resolve_left hα.ne', Or.inr⟩
  have e1 : f (α • d0) = Γ1 := by
    rw [← hf1]
    refine hcons d1 (α • d0) hd1 hdist (fun i j _ => hbound i j) fun i j h => ?_
    rw [hf1] at h
    exact absurd trivial h
  have e0 : f (α • d0) = Γ0 := by rw [hscale d0 hd0 α hα, hf0]
  have h := congrArg (fun s : Setoid S => s i0 j0) (e1.symm.trans e0)
  have hij : i0 = j0 := by
    change True = (i0 = j0) at h
    exact h ▸ trivial
  exact hj0 hij.symm

end Math3.C5
